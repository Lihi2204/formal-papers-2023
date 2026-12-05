module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Óscar Ciaurri, Luis M. Navas, Francisco J.
   Ruiz, Juan L. Varona, "The computation of $\zeta(2k)$, $\beta(2k+1)$ and beyond by using
   telescoping series", arXiv:2307.08063, https://arxiv.org/abs/2307.08063, DOI:
   https://doi.org/10.1007/978-3-031-69646-6_3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08063.ApostolDefs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Papers.arxiv_2307_08063.HerglotzPartialFraction
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Apostol–Euler Polynomials and Alternating Twisted Reciprocal Power Series

This module formalizes Section 6 (`\label{sec:mualt}`) of Óscar Ciaurri, Luis M. Navas,
Francisco J. Ruiz, and Juan L. Varona, *"The computation of $\zeta(2k)$, $\beta(2k+1)$ and beyond
by using telescoping series"* (`arXiv:2307.08063v1`) under standard Lean axioms.

## Main declarations

* `apostolAltZ`, `tendsto_symmSum_apostolAltZ_zero`, `apostolAltZ_zero`,
  `tendsto_twoSidedSum_apostolAltZ_zero`, `hasSum_apostolAltZ`, `tendsto_symmSum_apostolAltZ`:
  convergence and $k = 0$ evaluation of $\mathcal{Z}(k; \mu)$.
* `exp_neg_odd_pi_I_eq_add_div_two_cos`, `teo_summu`, `teo_summu_tendsto`, `teo_summu_hasSum`,
  `teo_summu_of_not_mem_odd_pi`: telescoping-series proof of closed forms for $\mathcal{Z}(k; \mu)$.
* `apostolSecantCoeff`, `apostolSecantFun`, `lem_Ekmu`, `cor_summu`, `cor_summu_of_not_mem_odd_pi`,
  `apostolAltZ_add_two_pi`, `hasDerivAt_apostolAltZ`, `apostolAltZ_one`–`apostolAltZ_six`:
  secant generating series, real-valuedness, differentiation recurrence, and $0 \le k \le 6$ values.

## Source correspondence (`main.tex`, `arXiv:2307.08063v1`)

* `\label{eq:calZ}`: `apostolAltZ`, `hasSum_apostolAltZ`, `tendsto_symmSum_apostolAltZ`.
* `\label{eq:telescospi}`: `exp_neg_odd_pi_I_eq_add_div_two_cos`.
* `\label{teo:summu}`, `\label{eq:summu}`: `teo_summu`, `teo_summu_tendsto`, `teo_summu_hasSum`.
* `\label{lem:Ekmu}`, `\label{eq:Ekmu}`: `lem_Ekmu`, `hasSum_apostolSecantFun_real`.
* `\label{cor:summu}` and Remarks 6.5–6.6: `cor_summu`, `cor_summu_of_not_mem_odd_pi`,
  `apostolAltZ_add_two_pi`, `hasDerivAt_apostolAltZ`, `apostolAltZ_zero`–`apostolAltZ_six`.
-/

@[expose] public section

namespace Papers.arxiv_2307_08063

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Topology Interval

private noncomputable abbrev oddPiSet : Set ℝ := Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi
private lemma nonempty_odd_pi_range : oddPiSet.Nonempty := ⟨Real.pi, 0, by simp⟩
private lemma cos_half_eq_zero_iff (u : ℝ) : Real.cos (u / 2) = 0 ↔ u ∈ oddPiSet := by
  rw [Real.cos_eq_zero_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩, fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩⟩
private lemma cos_half_ne_zero_of_not_mem_odd_pi {μ : ℝ} (hμ : μ ∉ oddPiSet) :
    Real.cos (μ / 2) ≠ 0 := fun h ↦ hμ ((cos_half_eq_zero_iff μ).mp h)
private lemma odd_pi_sub_ne_zero {μ : ℝ} (hμ : μ ∉ oddPiSet) (m : ℤ) :
    (2 * (m : ℝ) + 1) * Real.pi - μ ≠ 0 := fun h ↦ hμ ⟨m, sub_eq_zero.mp h⟩
private lemma not_mem_odd_pi_of_mem_Ioo {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi) :
    μ ∉ oddPiSet := by
  rintro ⟨m, rfl⟩; rcases le_or_gt 0 m with hm | hm
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [hm0, hμ.2, Real.pi_pos]
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [hm1, hμ.1, Real.pi_pos]
private lemma isClosed_odd_pi_range : IsClosed oddPiSet := by
  have heq : oddPiSet = (fun u : ℝ ↦ Real.cos (u / 2)) ⁻¹' {(0 : ℝ)} := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, cos_half_eq_zero_iff]
  exact heq ▸ isClosed_singleton.preimage (by fun_prop)

/-- For $\mu \notin (2\mathbb{Z} + 1)\pi$, the distance to $(2\mathbb{Z} + 1)\pi$ is positive. -/
theorem infDist_odd_pi_pos {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) :
    0 < Metric.infDist μ (Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) := by
  rwa [← Metric.infDist_pos_iff_notMem_closure nonempty_odd_pi_range,
    isClosed_odd_pi_range.closure_eq]

/-- Distance from $\mu \in (-\pi, \pi)$ to $(2\mathbb{Z} + 1)\pi$ is
$\min(\lvert \mu + \pi \rvert, \lvert \mu - \pi \rvert)$. -/
theorem infDist_odd_pi_eq_min {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Metric.infDist μ (Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) =
      min |μ + Real.pi| |μ - Real.pi| := by
  have hm1 : -Real.pi ∈ oddPiSet := ⟨-1, by push_cast; ring⟩
  have hm2 : Real.pi ∈ oddPiSet := ⟨0, by push_cast; ring⟩
  have h1 : Metric.infDist μ oddPiSet ≤ |μ + Real.pi| := by
    simpa [Real.dist_eq, sub_neg_eq_add] using Metric.infDist_le_dist_of_mem (x := μ) hm1
  have h2 : Metric.infDist μ oddPiSet ≤ |μ - Real.pi| := by
    simpa [Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := μ) hm2
  refine le_antisymm (le_min h1 h2) ?_; by_contra! hlt
  rcases (Metric.infDist_lt_iff nonempty_odd_pi_range).mp hlt with ⟨_, ⟨m, rfl⟩, hy⟩
  rw [Real.dist_eq] at hy; rcases le_or_gt 0 m with hm | hm
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [abs_of_neg (by nlinarith [hμ.2, Real.pi_pos])] at hy
    have habs : |μ - Real.pi| = Real.pi - μ := by rw [abs_of_neg (by linarith [hμ.2])]; ring
    nlinarith [min_le_right |μ + Real.pi| |μ - Real.pi|, Real.pi_pos]
  · have hm1' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    rw [abs_of_pos (by nlinarith [hμ.1, Real.pi_pos])] at hy
    have habs : |μ + Real.pi| = μ + Real.pi := abs_of_pos (by linarith [hμ.1])
    nlinarith [min_le_left |μ + Real.pi| |μ - Real.pi|, Real.pi_pos]

/-! ### Definition and Convergence of $\mathcal{Z}(k; \mu)$ -/

/-- The alternating twisted reciprocal power series $\mathcal{Z}(k; \mu)$ via symmetric sums. -/
noncomputable def apostolAltZ (k : ℕ) (μ : ℝ) : ℝ := limUnder atTop fun N : ℕ ↦
  ∑ m ∈ Finset.Icc (-(N : ℤ)) N, (-1 : ℝ) ^ m / (((2 * (m : ℝ) + 1) * Real.pi - μ) ^ (k + 1))
/-- Unapplied definitional equation for `apostolAltZ`. -/
theorem apostolAltZ_def : apostolAltZ = fun (k : ℕ) (μ : ℝ) ↦ limUnder atTop fun N : ℕ ↦
    ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      (-1 : ℝ) ^ m / (((2 * (m : ℝ) + 1) * Real.pi - μ) ^ (k + 1)) := rfl
/-- Evaluation formula for `apostolAltZ`. -/
@[simp] theorem apostolAltZ_apply (k : ℕ) (μ : ℝ) :
    apostolAltZ k μ = limUnder atTop fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      (-1 : ℝ) ^ m / (((2 * (m : ℝ) + 1) * Real.pi - μ) ^ (k + 1)) := rfl

/-- Symmetric partial-sum convergence at $k = 0$ for $\mu \notin (2\mathbb{Z} + 1)\pi$. -/
theorem tendsto_symmSum_apostolAltZ_zero {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      (-1 : ℝ) ^ m / (((2 * (m : ℝ) + 1) * Real.pi - μ) ^ (0 + 1)))
      atTop (𝓝 (1 / (2 * Real.cos (μ / 2)))) := by
  simpa [pow_one] using tendsto_symmSum_alternating_odd_pi hμ
/-- Closed-form value $\mathcal{Z}(0; \mu) = \frac{1}{2\cos(\mu/2)}$ away from odd $\pi$-poles. -/
theorem apostolAltZ_zero {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) :
    apostolAltZ 0 μ = 1 / (2 * Real.cos (μ / 2)) :=
  (tendsto_symmSum_apostolAltZ_zero hμ).limUnder_eq

/-- Cotangent-difference identity for $\frac{1}{2\cos(\mu/2)}$ away from odd $\pi$-poles. -/
theorem quarter_cot_sub_cot_eq_one_div_two_cos {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) :
    (1 / 4 : ℝ) * (Real.cot ((μ + Real.pi) / 4) - Real.cot ((μ - Real.pi) / 4)) =
      1 / (2 * Real.cos (μ / 2)) := by
  have hcos := cos_half_ne_zero_of_not_mem_odd_pi hμ; let β : ℝ := (μ - Real.pi) / 4
  have hα : (μ + Real.pi) / 4 = β + Real.pi / 2 := by dsimp [β]; ring
  have hcos2 : Real.cos (μ / 2) = -(2 * Real.sin β * Real.cos β) := by
    rw [show μ / 2 = 2 * β + Real.pi / 2 by dsimp [β]; ring, Real.cos_add_pi_div_two,
      Real.sin_two_mul]
  rw [hcos2] at hcos
  change (1 / 4 : ℝ) * (Real.cot ((μ + Real.pi) / 4) - Real.cot β) = 1 / (2 * Real.cos (μ / 2))
  rw [hα, hcos2, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  field_simp [show Real.sin β ≠ 0 from fun h ↦ hcos (by simp [h]),
    show Real.cos β ≠ 0 from fun h ↦ hcos (by simp [h])]
  nlinarith [Real.sin_sq_add_cos_sq β]
/-- Double-angle identity $\frac{\sin(\mu / 2)}{\sin \mu} = \frac{1}{2\cos(\mu / 2)}$. -/
theorem sin_half_div_sin_eq_one_div_two_cos {μ : ℝ} (hsin : Real.sin μ ≠ 0) :
    Real.sin (μ / 2) / Real.sin μ = 1 / (2 * Real.cos (μ / 2)) := by
  have h2 : Real.sin μ = 2 * Real.sin (μ / 2) * Real.cos (μ / 2) := by
    conv_lhs => rw [show μ = 2 * (μ / 2) by ring]
    exact Real.sin_two_mul (μ / 2)
  rw [h2] at hsin ⊢; field_simp [show Real.sin (μ / 2) ≠ 0 from fun h ↦ hsin (by simp [h]),
    show Real.cos (μ / 2) ≠ 0 from fun h ↦ hsin (by simp [h])]
private lemma tendsto_finset_Icc_intCast_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun _ hN z hz ↦ by
    have := le_trans (Finset.le_sup hz) hN; simp only [Finset.mem_Icc]; omega⟩

/-- Unconditional summability of the alternating twisted reciprocal power series for $1 \le k$. -/
theorem summable_apostolAltZ_term {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun m : ℤ ↦ (-1 : ℝ) ^ m / (((2 * (m : ℝ) + 1) * Real.pi - μ) ^ (k + 1)) := by
  let θ : ℝ := (Real.pi - μ) / (2 * Real.pi); have hθ : θ ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨m, hm⟩; refine hμ ⟨-m, ?_⟩; have h1 : (m : ℝ) * (2 * Real.pi) = Real.pi - μ := by
      dsimp [θ] at hm; rw [hm]; exact div_mul_cancel₀ _ Real.two_pi_pos.ne'
    push_cast; linarith
  let δ : ℝ := Metric.infDist μ oddPiSet; have hδ : 0 < δ := infDist_odd_pi_pos hμ
  refine Summable.of_norm_bounded
    ((summable_one_div_int_add_sq hθ).mul_left (1 / (4 * Real.pi ^ 2 * δ ^ (k - 1)))) fun m ↦ ?_
  have hmem : (2 * (m : ℝ) + 1) * Real.pi ∈ oddPiSet := ⟨m, rfl⟩
  have hm_dist : δ ≤ |(2 * (m : ℝ) + 1) * Real.pi - μ| := by
    simpa [Real.dist_eq, abs_sub_comm] using Metric.infDist_le_dist_of_mem (x := μ) hmem
  have hpow_le : δ ^ (k - 1) * ((2 * (m : ℝ) + 1) * Real.pi - μ) ^ 2 ≤
      |(2 * (m : ℝ) + 1) * Real.pi - μ| ^ (k + 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hm_dist (k - 1)) (sq_nonneg _)
  have hrel : (2 * (m : ℝ) + 1) * Real.pi - μ = 2 * Real.pi * ((m : ℝ) + θ) := by
    dsimp [θ]; field_simp [Real.pi_ne_zero]; ring
  rw [Real.norm_eq_abs, abs_div, abs_zpow, abs_neg, abs_one, one_zpow, abs_pow]
  refine (div_le_div_of_nonneg_left zero_le_one
    (mul_pos (pow_pos hδ _) (sq_pos_of_ne_zero (odd_pi_sub_ne_zero hμ m))) hpow_le).trans_eq ?_
  have hθm : (m : ℝ) + θ ≠ 0 := fun h ↦ odd_pi_sub_ne_zero hμ m (by rw [hrel, h, mul_zero])
  rw [hrel]; field_simp [Real.pi_ne_zero, hδ.ne', hθm]; ring
/-- For $1 \le k$ and $\mu \notin (2\mathbb{Z} + 1)\pi$, `apostolAltZ k μ` equals the `tsum`. -/
theorem apostolAltZ_eq_tsum {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    apostolAltZ k μ = ∑' m : ℤ, (-1 : ℝ) ^ m / (((2 * (m : ℝ) + 1) * Real.pi - μ) ^ (k + 1)) :=
  ((summable_apostolAltZ_term hμ hk).hasSum.comp tendsto_finset_Icc_intCast_atTop).limUnder_eq
/-- Unconditional `HasSum` over $\mathbb{Z}$ for $1 \le k$ away from odd $\pi$-poles. -/
theorem hasSum_apostolAltZ {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℤ ↦ (-1 : ℝ) ^ m / (((2 * (m : ℝ) + 1) * Real.pi - μ) ^ (k + 1)))
      (apostolAltZ k μ) :=
  apostolAltZ_eq_tsum hμ hk ▸ (summable_apostolAltZ_term hμ hk).hasSum
/-- Symmetric partial-sum convergence for all $k \in \mathbb{N}$ away from odd $\pi$-poles. -/
theorem tendsto_symmSum_apostolAltZ {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      (-1 : ℝ) ^ m / (((2 * (m : ℝ) + 1) * Real.pi - μ) ^ (k + 1)))
      atTop (𝓝 (apostolAltZ k μ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact apostolAltZ_zero hμ ▸ tendsto_symmSum_apostolAltZ_zero hμ
  · exact (hasSum_apostolAltZ hμ hk).comp tendsto_finset_Icc_intCast_atTop
private lemma exists_tendsto_range_alternating_odd_pi {μ : ℝ} (hμ : μ ∉ oddPiSet) :
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * Real.pi - μ)) atTop (𝓝 L) := by
  let a : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * Real.pi - μ)
  let b : ℕ → ℝ := fun k ↦ a (2 * k) + a (2 * k + 1)
  let f : ℤ → ℝ := fun m ↦ ‖(-1 : ℝ) ^ m / (((2 * (m : ℝ) + 1) * Real.pi - μ) ^ 2)‖
  have hsq : Summable f := (summable_apostolAltZ_term hμ le_rfl).norm
  have hb_sum : Summable b := by
    have hdom : Summable fun k : ℕ ↦ Real.pi * (f (2 * (k : ℤ)) + f (2 * (k : ℤ) + 1)) :=
      ((hsq.comp_injective fun _ _ h ↦ by omega).add
        (hsq.comp_injective fun _ _ h ↦ by omega)).mul_left Real.pi
    refine Summable.of_norm_bounded hdom fun k ↦ ?_; dsimp only [f]
    set x := (2 * ((2 * (k : ℤ) : ℤ) : ℝ) + 1) * Real.pi - μ
    set y := (2 * ((2 * (k : ℤ) + 1 : ℤ) : ℝ) + 1) * Real.pi - μ
    have hx : x ≠ 0 := odd_pi_sub_ne_zero hμ (2 * (k : ℤ))
    have hy : y ≠ 0 := odd_pi_sub_ne_zero hμ (2 * (k : ℤ) + 1)
    have hxy : y - x = 2 * Real.pi := by dsimp [x, y]; push_cast; ring
    have hb_k : b k = 2 * Real.pi / (x * y) := by
      dsimp [b, a]; rw [Even.neg_one_pow ⟨k, by omega⟩, Odd.neg_one_pow ⟨k, rfl⟩]
      have hx' : (2 * ((2 * k : ℕ) : ℝ) + 1) * Real.pi - μ = x := by dsimp [x]; push_cast; rfl
      have hy' : (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) * Real.pi - μ = y := by dsimp [y]; push_cast; rfl
      rw [hx', hy']; field_simp [hx, hy]; linarith
    have hn (z : ℝ) (m : ℤ) : ‖(-1 : ℝ) ^ m / (z ^ 2)‖ = (1 / |z|) ^ 2 := by
      rw [Real.norm_eq_abs, abs_div, abs_zpow, abs_neg, abs_one, one_zpow, div_pow, one_pow,
        abs_sq, sq_abs]
    rw [hb_k, hn, hn, Real.norm_eq_abs, abs_div, abs_of_pos Real.two_pi_pos, abs_mul,
      show 2 * Real.pi / (|x| * |y|) = Real.pi * (2 * ((1 / |x|) * (1 / |y|))) by
        rw [one_div_mul_one_div]; ring]
    nlinarith [sq_nonneg (1 / |x| - 1 / |y|), Real.pi_pos]
  refine ⟨∑' k : ℕ, b k, ?_⟩
  have hpair (K : ℕ) : ∑ n ∈ Finset.range (2 * K), a n = ∑ k ∈ Finset.range K, b k := by
    induction K with
    | zero => simp
    | succ K ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring
  have ha0 : Tendsto (fun K : ℕ ↦ a (2 * K)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun K : ℕ ↦ (4 * (K : ℝ) + 1) * Real.pi - μ) atTop atTop :=
      (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
        tendsto_const_nhds).atTop_mul_const Real.pi_pos).atTop_add tendsto_const_nhds
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlin).congr fun K ↦ ?_
    dsimp [a]; rw [Even.neg_one_pow ⟨K, by omega⟩]; congr 1; push_cast; ring
  have hev := hb_sum.hasSum.tendsto_sum_nat
  have hodd : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, b k) + a (2 * K))
      atTop (𝓝 (∑' k : ℕ, b k)) := by simpa using hev.add ha0
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hev ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hodd ε hε
  refine ⟨2 * max N₁ N₂, fun N hN ↦ ?_⟩; rcases Nat.even_or_odd N with ⟨K, rfl⟩ | ⟨K, rfl⟩
  · rw [← two_mul, hpair K]; exact hN₁ K (by omega)
  · rw [sum_range_succ, hpair K]; exact hN₂ K (by omega)

/-- Independent two-sided partial-sum convergence at $k = 0$ away from odd $\pi$-poles. -/
theorem tendsto_twoSidedSum_apostolAltZ_zero {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) :
    Tendsto (fun p : ℕ × ℕ ↦ ∑ m ∈ Finset.Icc (-(p.1 : ℤ)) (p.2 : ℤ),
      (-1 : ℝ) ^ m / ((2 * (m : ℝ) + 1) * Real.pi - μ))
      (atTop ×ˢ atTop) (𝓝 (1 / (2 * Real.cos (μ / 2)))) := by
  have hμ_neg : -μ ∉ oddPiSet := by rintro ⟨m, hm⟩; exact hμ ⟨-m - 1, by push_cast; linarith⟩
  obtain ⟨Lpos, hpos0⟩ := exists_tendsto_range_alternating_odd_pi hμ
  obtain ⟨Lneg, hneg⟩ := exists_tendsto_range_alternating_odd_pi hμ_neg
  have hpos := hpos0.comp (tendsto_add_atTop_nat 1)
  have hsplit (M N : ℕ) : (∑ m ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      (-1 : ℝ) ^ m / ((2 * (m : ℝ) + 1) * Real.pi - μ)) =
      (∑ n ∈ Finset.range M, (-1 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * Real.pi - -μ)) +
        ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * Real.pi - μ) := by
    have hdisj : Disjoint (Finset.Icc (-(M : ℤ)) (-1)) (Finset.Icc (0 : ℤ) (N : ℤ)) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦ by simp only [Finset.mem_Icc] at hx hy; omega
    have hunion : Finset.Icc (-(M : ℤ)) (N : ℤ) =
        Finset.Icc (-(M : ℤ)) (-1) ∪ Finset.Icc (0 : ℤ) (N : ℤ) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]; congr 1
    · refine Eq.symm (Finset.sum_bij (fun n _ ↦ -1 - (n : ℤ))
        (fun n hn ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega)
        (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ ⟨(-1 - m).toNat,
          by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega,
          by simp only [Finset.mem_Icc] at hm; omega⟩) fun n _ ↦ ?_)
      have hp : (-1 : ℝ) ^ (-1 - (n : ℤ)) = -((-1 : ℝ) ^ n) := by
        rw [show -1 - (n : ℤ) = -((n : ℤ) + 1) by ring, zpow_neg, zpow_add_one₀ (by norm_num),
          zpow_natCast, mul_neg_one, inv_neg, ← inv_pow, inv_neg, inv_one]
      rw [hp, show (2 * ((-1 - (n : ℤ) : ℤ) : ℝ) + 1) * Real.pi - μ =
        -((2 * (n : ℝ) + 1) * Real.pi - -μ) by push_cast; ring, neg_div_neg_eq]
    · exact Eq.symm (Finset.sum_bij (fun n _ ↦ (n : ℤ))
        (fun n hn ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega)
        (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ ⟨m.toNat,
          by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega,
          by simp only [Finset.mem_Icc] at hm; omega⟩)
        fun n _ ↦ by rw [zpow_natCast]; push_cast; rfl)
  have htwo := ((hneg.comp tendsto_fst).add (hpos.comp tendsto_snd)).congr
    fun p : ℕ × ℕ ↦ (hsplit p.1 p.2).symm
  have hdiag := (htwo.comp (tendsto_id.prodMk tendsto_id)).congr fun _ ↦ rfl
  rwa [tendsto_nhds_unique hdiag (tendsto_symmSum_alternating_odd_pi hμ)] at htwo

/-! ### Telescoping Proof of Theorem 6.1 -/

private lemma two_cos_pi_mul_odd_exp (x : ℝ) (m : ℤ) :
    2 * (Real.cos (Real.pi * x) : ℂ) * exp (-(2 * (m : ℂ) + 1) * Real.pi * I * x) =
      exp (-2 * ((m : ℂ) + 1) * Real.pi * I * x) + exp (-2 * (m : ℂ) * Real.pi * I * x) := by
  have h2cos : 2 * (Real.cos (Real.pi * x) : ℂ) =
      exp (Real.pi * (x : ℂ) * I) + exp (-(Real.pi * (x : ℂ)) * I) := by
    rw [ofReal_cos, show ((Real.pi * x : ℝ) : ℂ) = Real.pi * (x : ℂ) by push_cast; rfl, cos]; ring
  rw [h2cos, add_mul, ← exp_add, ← exp_add, add_comm]; congr 1 <;> · congr 1; ring

/-- Odd-harmonic cosine splitting identity whenever $\cos(\pi x) \ne 0$. -/
theorem exp_neg_odd_pi_I_eq_add_div_two_cos {x : ℝ} (hcos : Real.cos (Real.pi * x) ≠ 0) (m : ℤ) :
    Complex.exp (-(2 * (m : ℂ) + 1) * Real.pi * Complex.I * (x : ℂ)) =
      Complex.exp (-(2 * (m : ℂ) + 2) * Real.pi * Complex.I * (x : ℂ)) /
          (2 * (Real.cos (Real.pi * x) : ℂ)) +
        Complex.exp (-(2 * (m : ℂ)) * Real.pi * Complex.I * (x : ℂ)) /
          (2 * (Real.cos (Real.pi * x) : ℂ)) := by
  rw [← add_div, eq_div_iff (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hcos)), mul_comm,
    two_cos_pi_mul_odd_exp]
  congr 1 <;> · congr 1; ring
private lemma cos_pi_eq_neg_mul_sinc (x : ℝ) :
    Real.cos (Real.pi * x) = -Real.pi * (x - 1 / 2) * Real.sinc (Real.pi * (x - 1 / 2)) := by
  rw [show Real.pi * x = Real.pi * (x - 1 / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hd := sub_smul_dslope Real.sin 0 (Real.pi * (x - 1 / 2))
  rw [sub_zero, smul_eq_mul, Real.sin_zero, sub_zero, ← Real.sinc_eq_dslope] at hd
  rw [← hd]; ring
private lemma sum_Icc_telescope_sub (F : ℤ → ℂ) (N : ℕ) :
    ∑ m ∈ Finset.Icc (-(N : ℤ)) N, (F m - F (m + 1)) = F (-(N : ℤ)) - F ((N : ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hI : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      show -((N : ℤ) + 1) + 1 = -(N : ℤ) by ring, show ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 by omega]
    ring
private lemma exp_I_mul_ne_neg_one_of_not_mem_odd_pi {μ : ℝ} (hμ : μ ∉ oddPiSet) :
    exp (I * μ) ≠ -1 := by
  intro h; rcases (exp_add_one_eq_zero_iff _).mp
    (show exp ((μ : ℂ) * I) + 1 = 0 by rw [mul_comm, h]; ring) with ⟨m, hm⟩
  have hmR : μ = (2 * (m : ℝ) + 1) * Real.pi := by
    simpa using congr_arg re (mul_right_cancel₀ I_ne_zero hm)
  exact hμ ⟨m, hmR.symm⟩
private lemma exp_I_mul_add_one_eq (w : ℂ) :
    exp (I * w) + 1 = exp (I * w / 2) * (2 * cos (w / 2)) := by
  rw [cos]; have hmul : exp (I * w / 2) * (2 * ((exp (w / 2 * I) + exp (-(w / 2) * I)) / 2)) =
      exp (I * w / 2 + w / 2 * I) + exp (I * w / 2 + -(w / 2) * I) := by
    rw [exp_add, exp_add]; ring
  rw [hmul, show I * w / 2 + w / 2 * I = I * w by ring,
    show I * w / 2 + -(w / 2) * I = 0 by ring, exp_zero]

/-- General-domain complex symmetric-sum convergence for $\mu \notin (2\mathbb{Z} + 1)\pi$. -/
theorem teo_summu_tendsto_of_not_mem_odd_pi {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      ((-1 : ℂ) ^ m) / (((2 * (m : ℂ) + 1) * Real.pi - (μ : ℂ)) ^ (k + 1))) atTop
      (𝓝 ((1 / (2 * (k.factorial : ℂ))) * Complex.I ^ k * Complex.exp (Complex.I * (μ : ℂ) / 2) *
        (Polynomial.apostolEuler (Complex.exp (Complex.I * (μ : ℂ))) k).eval (1 / 2))) := by
  let lam : ℂ := exp (I * μ); let c₀ : ℂ := (apostolEuler lam k).eval (1 / 2)
  let E (m : ℤ) (x : ℝ) : ℂ := exp (-(2 * (m : ℂ) + 1) * Real.pi * I * x)
  have hlam : lam ≠ -1 := exp_I_mul_ne_neg_one_of_not_mem_odd_pi hμ
  have h1lam_ne : 1 + lam ≠ 0 := fun h ↦ hlam (by linear_combination h)
  have hIpow : I ^ (k + 1) ≠ 0 := pow_ne_zero _ I_ne_zero
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hshift_zero : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N, (-1 : ℂ) ^ m *
      ∫ x in (0 : ℝ)..1, exp (I * μ * x) * ((apostolEuler lam k).eval (x : ℂ) - c₀) * E m x)
      atTop (𝓝 0) := by
    let P : ℂ[X] := apostolEuler lam k - C c₀
    have hroot : P.IsRoot (1 / 2) := by simp [P, c₀, Polynomial.IsRoot]
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hroot
    let g : ℝ → ℝ := fun x ↦ 2 * Real.pi * Real.sinc (Real.pi * (x - 1 / 2))
    have hg_ne : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≠ 0 := fun x hx ↦ by
      refine mul_ne_zero Real.two_pi_pos.ne' (Real.sinc_pos ?_).ne'
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [abs_le.mpr ⟨show -(1 / 2 : ℝ) ≤ x - 1 / 2 by linarith [hx.1],
        show x - 1 / 2 ≤ 1 / 2 by linarith [hx.2]⟩, Real.pi_pos]
    have hsinc_cd : ContDiff ℝ 1 Real.sinc := by
      rw [Real.sinc_eq_dslope, contDiff_iff_contDiffAt]
      exact fun y ↦ ((Real.analyticAt_sin (x := y)).dslope 0).contDiffAt
    have hQ_cd : ContDiff ℝ 1 (fun x : ℝ ↦ Q.eval (x : ℂ)) := by
      have hsum : (fun x : ℝ ↦ Q.eval (x : ℂ)) =
          fun x : ℝ ↦ ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (x : ℂ) ^ i :=
        funext fun x ↦ Q.eval_eq_sum_range (x : ℂ)
      exact hsum ▸ ContDiff.sum fun i _ ↦ contDiff_const.mul (ofRealCLM.contDiff.pow i)
    let q : ℝ → ℂ := fun x ↦ (((g x)⁻¹ : ℝ) : ℂ) * (-exp (I * μ * x) * Q.eval (x : ℂ))
    have hq_cd : ContDiffOn ℝ 1 q (Set.Icc 0 1) := by
      have hg_cd : ContDiff ℝ 1 g :=
        contDiff_const.mul (hsinc_cd.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      have hnum_cd : ContDiff ℝ 1 (fun x : ℝ ↦ -exp (I * μ * x) * Q.eval (x : ℂ)) :=
        (contDiff_exp.comp (contDiff_const.mul ofRealCLM.contDiff)).neg.mul hQ_cd
      exact (ofRealCLM.contDiff.comp_contDiffOn (hg_cd.contDiffOn.inv hg_ne)).mul
        hnum_cd.contDiffOn
    have hq_mul : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2 * (Real.cos (Real.pi * x) : ℂ) * q x =
        exp (I * μ * x) * P.eval (x : ℂ) := fun x hx ↦ by
      have hgC : (g x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hg_ne x hx)
      have hcos : 2 * (Real.cos (Real.pi * x) : ℂ) = -(((x : ℂ) - 1 / 2) * g x) := by
        rw [cos_pi_eq_neg_mul_sinc]; dsimp [g]; push_cast; ring
      have hP_eval : P.eval (x : ℂ) = ((x : ℂ) - 1 / 2) * Q.eval (x : ℂ) := by
        simpa using congr_arg (Polynomial.eval (x : ℂ)) hPQ
      dsimp [q]; rw [ofReal_inv, hcos, hP_eval]; field_simp [hgC]
    let J : ℤ → ℂ := fun n ↦ ∫ x in (0 : ℝ)..1, q x * exp (-2 * (n : ℂ) * Real.pi * I * x)
    have hI'_eq (m : ℤ) : (∫ x in (0 : ℝ)..1, exp (I * μ * x) * P.eval (x : ℂ) * E m x) =
        J (m + 1) + J m := by
      have hint (n : ℤ) : IntervalIntegrable
          (fun x : ℝ ↦ q x * exp (-2 * (n : ℂ) * Real.pi * I * x)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        exact (hq_cd.continuousOn.mul (by fun_prop : Continuous _).continuousOn).integrableOn_Icc
      rw [← intervalIntegral.integral_add (hint (m + 1)) (hint m)]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_; rw [Set.uIcc_of_le zero_le_one] at hx
      calc exp (I * μ * x) * P.eval (x : ℂ) * E m x
          = q x * (2 * (Real.cos (Real.pi * x) : ℂ) * E m x) := by rw [← hq_mul x hx]; ring
        _ = q x * exp (-2 * (((m + 1 : ℤ) : ℂ)) * Real.pi * I * x) +
              q x * exp (-2 * (m : ℂ) * Real.pi * I * x) := by
            dsimp [E]; rw [two_cos_pi_mul_odd_exp x m]; push_cast; ring
    let F : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * J n
    have hJN_neg : Tendsto (fun N : ℕ ↦ F (-(N : ℤ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hR := (tendsto_natCast_atTop_atTop.const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)).atTop_mul_const Real.pi_pos
      refine (tendsto_zero_iff_norm_tendsto_zero.mp
        ((tendsto_integral_complex_mul_exp_atTop hq_cd).comp hR)).congr fun N ↦ ?_
      dsimp [F, J, Function.comp_apply]; rw [norm_mul, show ‖(-1 : ℂ) ^ (-(N : ℤ))‖ = 1 by simp,
        one_mul]
      exact congr_arg norm (intervalIntegral.integral_congr fun x _ ↦ by congr 2; push_cast; ring)
    have hJN_pos : Tendsto (fun N : ℕ ↦ F ((N : ℤ) + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hR := tendsto_neg_atTop_atBot.comp (((tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)).atTop_mul_const Real.pi_pos)
      refine (tendsto_zero_iff_norm_tendsto_zero.mp
        ((tendsto_integral_complex_mul_exp_atBot hq_cd).comp hR)).congr fun N ↦ ?_
      dsimp [F, J, Function.comp_apply]
      rw [norm_mul, show ‖(-1 : ℂ) ^ ((N : ℤ) + 1)‖ = 1 by simp, one_mul]
      exact congr_arg norm (intervalIntegral.integral_congr fun x _ ↦ by congr 2; push_cast; ring)
    have hdiff := hJN_neg.sub hJN_pos; rw [sub_zero] at hdiff; refine hdiff.congr fun N ↦ ?_
    rw [← sum_Icc_telescope_sub F N]; refine sum_congr rfl fun m _ ↦ ?_
    have hPE (x : ℝ) : (apostolEuler lam k).eval (x : ℂ) - c₀ = P.eval (x : ℂ) := by simp [P]
    simp_rw [hPE]; rw [hI'_eq m]; dsimp [F]; rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
  have hI_eq (n : ℕ) (m : ℤ) : (∫ x in (0 : ℝ)..1, exp (I * μ * x) *
      (apostolEuler lam n).eval (x : ℂ) * E m x) = (2 * (n.factorial : ℂ) / I ^ (n + 1)) *
        (1 / (((2 * (m : ℂ) + 1) * Real.pi - μ) ^ (n + 1))) := by
    dsimp [E]; rw [(integral_exp_apostolEuler_eq (lam := lam) (L := I * μ) rfl hlam n m).2,
      show (2 * (m : ℂ) + 1) * Real.pi * I - I * μ =
        I * ((2 * (m : ℂ) + 1) * Real.pi - μ) by ring, mul_pow]
    field_simp [pow_ne_zero (n + 1) I_ne_zero, pow_ne_zero (n + 1)
      (by exact_mod_cast odd_pi_sub_ne_zero hμ m : (2 * (m : ℂ) + 1) * Real.pi - μ ≠ 0)]
  have hsplit (m : ℤ) : (∫ x in (0 : ℝ)..1, exp (I * μ * x) *
      (apostolEuler lam k).eval (x : ℂ) * E m x) =
      (∫ x in (0 : ℝ)..1, exp (I * μ * x) * ((apostolEuler lam k).eval (x : ℂ) - c₀) * E m x) -
        ((1 + lam) * c₀ * I) / ((2 * (m : ℂ) + 1) * Real.pi - μ) := by
    have hc : Continuous (fun x : ℝ ↦ (apostolEuler lam k).eval (x : ℂ)) :=
      (apostolEuler lam k).continuous.comp continuous_ofReal
    have hf1 : IntervalIntegrable (fun x : ℝ ↦ exp (I * μ * x) *
        ((apostolEuler lam k).eval (x : ℂ) - c₀) * E m x) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hf2 : IntervalIntegrable (fun x : ℝ ↦ exp (I * μ * x) * c₀ * E m x) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hadd := (intervalIntegral.integral_congr fun x _ ↦
      show exp (I * μ * x) * (apostolEuler lam k).eval (x : ℂ) * E m x = _ + _ by ring).trans
      (intervalIntegral.integral_add hf1 hf2)
    have hc_int : (∫ x in (0 : ℝ)..1, exp (I * μ * x) * c₀ * E m x) =
        -((1 + lam) * c₀ * I) / ((2 * (m : ℂ) + 1) * Real.pi - μ) := by
      have hcongr : (∫ x in (0 : ℝ)..1, exp (I * μ * x) * c₀ * E m x) = (c₀ * (1 + lam) / 2) *
          ∫ x in (0 : ℝ)..1, exp (I * μ * x) * (apostolEuler lam 0).eval (x : ℂ) * E m x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [eval_apostolEuler_zero_deg hlam (x : ℂ)]; field_simp [h1lam_ne]
      have hdenC : (2 * (m : ℂ) + 1) * Real.pi - μ ≠ 0 := by
        exact_mod_cast odd_pi_sub_ne_zero hμ m
      rw [hcongr, hI_eq 0 m, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one, pow_one]
      field_simp [hdenC, I_ne_zero]; rw [I_sq]; ring
    rw [hadd, hc_int]; ring
  have hzero_C : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      (-1 : ℂ) ^ m / ((2 * (m : ℂ) + 1) * Real.pi - μ))
      atTop (𝓝 (1 / (2 * (Real.cos (μ / 2) : ℂ)))) := by
    have hR := continuous_ofReal.continuousAt.tendsto.comp (tendsto_symmSum_alternating_odd_pi hμ)
    rw [show ((1 / (2 * Real.cos (μ / 2)) : ℝ) : ℂ) = 1 / (2 * (Real.cos (μ / 2) : ℂ)) by
      push_cast; rfl] at hR
    exact hR.congr fun N ↦ by dsimp only [Function.comp_apply]; push_cast; rfl
  have hdiff := hshift_zero.sub (hzero_C.const_mul ((1 + lam) * c₀ * I)); rw [zero_sub] at hdiff
  have hfull : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N, (-1 : ℂ) ^ m *
      ∫ x in (0 : ℝ)..1, exp (I * μ * x) * (apostolEuler lam k).eval (x : ℂ) * E m x) atTop
      (𝓝 (-((1 + lam) * c₀ * I * (1 / (2 * (Real.cos (μ / 2) : ℂ)))))) := hdiff.congr fun N ↦ by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun m _ ↦ by rw [hsplit m]; ring
  have hRHS := hfull.const_mul (I ^ (k + 1) / (2 * (k.factorial : ℂ)))
  have hcosC : (Real.cos (μ / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (cos_half_ne_zero_of_not_mem_odd_pi hμ)
  have h1lam : 1 + lam = exp (I * μ / 2) * (2 * (Real.cos (μ / 2) : ℂ)) := by
    rw [add_comm, exp_I_mul_add_one_eq μ, ofReal_cos]; push_cast; rfl
  have hval : (I ^ (k + 1) / (2 * (k.factorial : ℂ))) *
      (-((1 + lam) * c₀ * I * (1 / (2 * (Real.cos (μ / 2) : ℂ))))) =
      (1 / (2 * (k.factorial : ℂ))) * I ^ k * exp (I * μ / 2) * c₀ := by
    rw [h1lam, pow_succ]; field_simp [hfac_ne, hcosC]; rw [I_sq]; ring
  rw [hval] at hRHS
  refine hRHS.congr fun N ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
  rw [← mul_assoc, mul_comm _ ((-1 : ℂ) ^ m), mul_assoc, hI_eq k m]; field_simp [hfac_ne, hIpow]
/-- General-domain closed formula for $\mathcal{Z}(k; \mu)$ away from odd multiples of $\pi$. -/
theorem teo_summu_of_not_mem_odd_pi {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) (k : ℕ) :
    (apostolAltZ k μ : ℂ) =
      (1 / (2 * (k.factorial : ℂ))) * Complex.I ^ k * Complex.exp (Complex.I * (μ : ℂ) / 2) *
        (Polynomial.apostolEuler (Complex.exp (Complex.I * (μ : ℂ))) k).eval (1 / 2) := by
  have hL : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      ((-1 : ℂ) ^ m) / (((2 * (m : ℂ) + 1) * Real.pi - μ) ^ (k + 1)))
      atTop (𝓝 (apostolAltZ k μ : ℂ)) :=
    (continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_symmSum_apostolAltZ hμ k)).congr fun N ↦ by
      dsimp only [Function.comp_apply]; push_cast; rfl
  exact tendsto_nhds_unique hL (teo_summu_tendsto_of_not_mem_odd_pi hμ k)
/-- Closed-form evaluation of $\mathcal{Z}(k; \mu)$ on $\mu \in (-\pi, \pi)$. -/
theorem teo_summu {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi) (k : ℕ) :
    (apostolAltZ k μ : ℂ) =
      (1 / (2 * (k.factorial : ℂ))) * Complex.I ^ k * Complex.exp (Complex.I * (μ : ℂ) / 2) *
        (Polynomial.apostolEuler (Complex.exp (Complex.I * (μ : ℂ))) k).eval (1 / 2) :=
  teo_summu_of_not_mem_odd_pi (not_mem_odd_pi_of_mem_Ioo hμ) k
/-- Symmetric partial-sum convergence form on $\mu \in (-\pi, \pi)$. -/
theorem teo_summu_tendsto {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      ((-1 : ℂ) ^ m) / (((2 * (m : ℂ) + 1) * Real.pi - (μ : ℂ)) ^ (k + 1))) atTop
      (𝓝 ((1 / (2 * (k.factorial : ℂ))) * Complex.I ^ k * Complex.exp (Complex.I * (μ : ℂ) / 2) *
        (Polynomial.apostolEuler (Complex.exp (Complex.I * (μ : ℂ))) k).eval (1 / 2))) :=
  teo_summu_tendsto_of_not_mem_odd_pi (not_mem_odd_pi_of_mem_Ioo hμ) k
/-- Unconditional two-sided `HasSum` over $\mathbb{Z}$ for $\mu \in (-\pi, \pi)$ and $1 \le k$. -/
theorem teo_summu_hasSum {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℤ ↦ ((-1 : ℂ) ^ m) / (((2 * (m : ℂ) + 1) * Real.pi - (μ : ℂ)) ^ (k + 1)))
      ((1 / (2 * (k.factorial : ℂ))) * Complex.I ^ k * Complex.exp (Complex.I * (μ : ℂ) / 2) *
        (Polynomial.apostolEuler (Complex.exp (Complex.I * (μ : ℂ))) k).eval (1 / 2)) := by
  rw [← teo_summu hμ k]
  simpa only [ofRealCLM_apply, ofReal_div, ofReal_zpow, ofReal_neg, ofReal_one, ofReal_pow,
    ofReal_sub, ofReal_mul, ofReal_add, ofReal_ofNat, ofReal_intCast] using
    ofRealCLM.hasSum (hasSum_apostolAltZ (not_mem_odd_pi_of_mem_Ioo hμ) hk)
/-- Principal-branch weighted integral formula on $\mu \in (-\pi, \pi)$. -/
theorem apostolEulerFourierIntegral_exp_I_mul {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi)
    (k : ℕ) (m : ℤ) : apostolEulerFourierIntegral (Complex.exp (Complex.I * (μ : ℂ))) k m =
      2 * (k.factorial : ℂ) /
        (((2 * (m : ℂ) + 1) * Real.pi * Complex.I - Complex.I * (μ : ℂ)) ^ (k + 1)) := by
  rw [prop_FC_AE (exp_ne_zero _) (exp_I_mul_ne_neg_one_of_not_mem_odd_pi
      (not_mem_odd_pi_of_mem_Ioo hμ)) k m,
    log_exp (by simpa using hμ.1) (by simpa using hμ.2.le)]

/-! ### Secant Generating Coefficients, Real Reformulation, and Explicit Values -/

/-- Complex coefficient $\mathbf{E}_k(\mu) := i^k e^{i\mu / 2} \mathcal{E}_k(1/2; e^{i\mu})$. -/
noncomputable def apostolSecantCoeff (k : ℕ) (μ : ℝ) : ℂ :=
  Complex.I ^ k * Complex.exp (Complex.I * (μ : ℂ) / 2) *
    (Polynomial.apostolEuler (Complex.exp (Complex.I * (μ : ℂ))) k).eval (1 / 2)
/-- Unapplied definitional equation for `apostolSecantCoeff`. -/
theorem apostolSecantCoeff_def : apostolSecantCoeff = fun (k : ℕ) (μ : ℝ) ↦ Complex.I ^ k *
    Complex.exp (Complex.I * (μ : ℂ) / 2) *
    (Polynomial.apostolEuler (Complex.exp (Complex.I * (μ : ℂ))) k).eval (1 / 2) := rfl
/-- Evaluation formula for `apostolSecantCoeff`. -/
@[simp] theorem apostolSecantCoeff_apply (k : ℕ) (μ : ℝ) :
    apostolSecantCoeff k μ = Complex.I ^ k * Complex.exp (Complex.I * (μ : ℂ) / 2) *
      (Polynomial.apostolEuler (Complex.exp (Complex.I * (μ : ℂ))) k).eval (1 / 2) := rfl

/-- The real $k$-th iterated derivative of $\mu \mapsto 1 / \cos(\mu / 2)$. -/
noncomputable def apostolSecantFun (k : ℕ) (μ : ℝ) : ℝ :=
  iteratedDeriv k (fun u : ℝ ↦ 1 / Real.cos (u / 2)) μ
/-- Unapplied definitional equation for `apostolSecantFun`. -/
theorem apostolSecantFun_def : apostolSecantFun = fun (k : ℕ) (μ : ℝ) ↦
    iteratedDeriv k (fun u : ℝ ↦ 1 / Real.cos (u / 2)) μ := rfl
/-- Evaluation formula for `apostolSecantFun`. -/
@[simp] theorem apostolSecantFun_apply (k : ℕ) (μ : ℝ) :
    apostolSecantFun k μ = iteratedDeriv k (fun u : ℝ ↦ 1 / Real.cos (u / 2)) μ := rfl
private lemma exp_I_mul_add_ne_zero_of_norm_lt_infDist {μ : ℝ} {v : ℂ}
    (hv : ‖v‖ < Metric.infDist μ oddPiSet) : exp (I * μ) * exp v + 1 ≠ 0 := by
  intro h0; rw [← exp_add] at h0; rcases (exp_add_one_eq_zero_iff _).mp h0 with ⟨m, hm⟩
  have hv_eq : v = (((2 * (m : ℝ) + 1) * Real.pi - μ : ℝ) : ℂ) * I := by
    push_cast; linear_combination hm
  have hnorm : ‖v‖ = dist μ ((2 * (m : ℝ) + 1) * Real.pi) := by
    rw [hv_eq, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, Real.dist_eq, abs_sub_comm]
  have hmem : (2 * (m : ℝ) + 1) * Real.pi ∈ oddPiSet := ⟨m, rfl⟩
  linarith [Metric.infDist_le_dist_of_mem (x := μ) hmem]

/-- Complex Taylor generating series for `apostolSecantCoeff` up to the nearest odd $\pi$-pole. -/
theorem hasSum_apostolSecantCoeff_complex_of_lt_infDist {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) {w : ℂ}
    (hw : ‖w - (μ : ℂ)‖ <
      Metric.infDist μ (Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi)) :
    HasSum (fun k : ℕ ↦ apostolSecantCoeff k μ * (w - (μ : ℂ)) ^ k / (k.factorial : ℂ))
      (1 / Complex.cos (w / 2)) := by
  let lam : ℂ := exp (I * μ)
  have hz : ‖I * (w - μ)‖ < Metric.infDist μ oddPiSet := by rwa [norm_mul, norm_I, one_mul]
  have hmul := (hasSum_apostolEuler_gen (exp_I_mul_ne_neg_one_of_not_mem_odd_pi hμ) (1 / 2)
    (infDist_odd_pi_pos hμ) (fun _ hv ↦ exp_I_mul_add_ne_zero_of_norm_lt_infDist hv) hz).mul_left
    (exp (I * μ / 2))
  have hnum : exp (I * μ / 2) * (2 * exp (1 / 2 * (I * (w - μ)))) = 2 * exp (I * w / 2) := by
    rw [← mul_left_comm (2 : ℂ), ← exp_add]; congr 2; ring
  have hden : lam * exp (I * (w - μ)) + 1 = exp (I * w) + 1 := by
    dsimp [lam]; rw [← exp_add]; congr 2; ring
  have hden_ne : exp (I * w) + 1 ≠ 0 := hden ▸ exp_I_mul_add_ne_zero_of_norm_lt_infDist hz
  have hsec : 2 * exp (I * w / 2) / (exp (I * w) + 1) = 1 / cos (w / 2) := by
    rw [exp_I_mul_add_one_eq w] at hden_ne ⊢
    field_simp [exp_ne_zero (I * w / 2), show cos (w / 2) ≠ 0 from fun h ↦ hden_ne (by simp [h])]
  rw [← mul_div_assoc, hnum, hden, hsec] at hmul
  exact hmul.congr_fun fun k ↦ by rw [apostolSecantCoeff_apply, mul_pow]; ring

/-- Reality and secant-derivative identification of `apostolSecantCoeff` away from odd poles. -/
theorem apostolSecantCoeff_eq_ofReal_apostolSecantFun {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) (k : ℕ) :
    (apostolSecantCoeff k μ).im = 0 ∧ apostolSecantCoeff k μ = (apostolSecantFun k μ : ℂ) := by
  let R : ℝ := Metric.infDist μ oddPiSet; have hR0 : 0 < R := infDist_odd_pi_pos hμ
  have hfps (L : ℂ →L[ℝ] ℝ) : HasFPowerSeriesAt (fun u : ℝ ↦ L ((1 / Real.cos (u / 2) : ℝ) : ℂ))
      (FormalMultilinearSeries.ofScalars ℝ
        fun n ↦ L (apostolSecantCoeff n μ) / (n.factorial : ℝ)) μ := by
    rw [hasFPowerSeriesAt_iff]; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR0] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hsub : ((μ + s : ℝ) : ℂ) - μ = s := by push_cast; ring
    have hw : ‖((μ + s : ℝ) : ℂ) - μ‖ < R := by rwa [hsub, norm_real, Real.norm_eq_abs]
    have hc := hasSum_apostolSecantCoeff_complex_of_lt_infDist hμ hw
    have hcos : (1 / cos (((μ + s : ℝ) : ℂ) / 2)) = ((1 / Real.cos ((μ + s) / 2) : ℝ) : ℂ) := by
      rw [ofReal_div, ofReal_one, ofReal_cos]; push_cast; rfl
    rw [hsub, hcos] at hc; refine (L.hasSum hc).congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul,
      show apostolSecantCoeff n μ * (s : ℂ) ^ n / (n.factorial : ℂ) =
        (s ^ n / (n.factorial : ℝ)) • apostolSecantCoeff n μ by rw [real_smul]; push_cast; ring,
      L.map_smul, smul_eq_mul]
    ring
  have hcIm_zero := (FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).mp
    ((hfps imCLM).eq_zero_of_eventually
      (Filter.Eventually.of_forall fun u ↦ ofReal_im (1 / Real.cos (u / 2))))
  have him_k : (apostolSecantCoeff k μ).im = 0 :=
    (div_eq_zero_iff.mp (congr_fun hcIm_zero k)).resolve_right
      (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  rcases hfps reCLM with ⟨r, hr⟩; have hfac_eq := hr.factorial_smul (1 : ℝ) k
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    nsmul_eq_mul, reCLM_apply] at hfac_eq
  have hre_k : (apostolSecantCoeff k μ).re = apostolSecantFun k μ := by
    rw [apostolSecantFun_apply]
    change _ = iteratedDeriv k (fun u : ℝ ↦ reCLM ((1 / Real.cos (u / 2) : ℝ) : ℂ)) μ
    rw [← hfac_eq]; exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).symm
  exact ⟨him_k, Complex.ext (by rw [hre_k, ofReal_re]) (by rw [him_k, ofReal_im])⟩
/-- Real Taylor generating series for `apostolSecantFun` up to the nearest odd $\pi$-pole. -/
theorem hasSum_apostolSecantFun_real_of_lt_infDist {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) {w : ℝ}
    (hw : |w - μ| < Metric.infDist μ (Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi)) :
    HasSum (fun k : ℕ ↦ apostolSecantFun k μ * (w - μ) ^ k / (k.factorial : ℝ))
      (1 / Real.cos (w / 2)) := by
  have hwC : ‖(w : ℂ) - μ‖ < Metric.infDist μ oddPiSet := by
    rwa [← ofReal_sub, norm_real, Real.norm_eq_abs]
  have hc := reCLM.hasSum (hasSum_apostolSecantCoeff_complex_of_lt_infDist hμ hwC)
  have hcos : (1 / cos ((w : ℂ) / 2)) = ((1 / Real.cos (w / 2) : ℝ) : ℂ) := by
    rw [ofReal_div, ofReal_one, ofReal_cos]; push_cast; rfl
  rw [hcos, reCLM_apply, ofReal_re] at hc; refine hc.congr_fun fun k ↦ ?_
  rw [(apostolSecantCoeff_eq_ofReal_apostolSecantFun hμ k).2,
    show (apostolSecantFun k μ : ℂ) * ((w : ℂ) - μ) ^ k / (k.factorial : ℂ) =
      ((apostolSecantFun k μ * (w - μ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    reCLM_apply, ofReal_re]
/-- Complex Taylor generating series for `apostolSecantCoeff` on $\mu \in (-\pi, \pi)$. -/
theorem hasSum_apostolSecantCoeff_complex {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi) {w : ℂ}
    (hw : ‖w - (μ : ℂ)‖ < min |μ + Real.pi| |μ - Real.pi|) :
    HasSum (fun k : ℕ ↦ apostolSecantCoeff k μ * (w - (μ : ℂ)) ^ k / (k.factorial : ℂ))
      (1 / Complex.cos (w / 2)) :=
  hasSum_apostolSecantCoeff_complex_of_lt_infDist (not_mem_odd_pi_of_mem_Ioo hμ)
    (infDist_odd_pi_eq_min hμ ▸ hw)
/-- Real Taylor generating series for `apostolSecantFun` on $\mu \in (-\pi, \pi)$. -/
theorem hasSum_apostolSecantFun_real {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi) {w : ℝ}
    (hw : |w - μ| < min |μ + Real.pi| |μ - Real.pi|) :
    HasSum (fun k : ℕ ↦ apostolSecantFun k μ * (w - μ) ^ k / (k.factorial : ℝ))
      (1 / Real.cos (w / 2)) :=
  hasSum_apostolSecantFun_real_of_lt_infDist (not_mem_odd_pi_of_mem_Ioo hμ)
    (infDist_odd_pi_eq_min hμ ▸ hw)
/-- Reality, iterated-derivative identification, and Taylor generating series on $(-\pi, \pi)$. -/
theorem lem_Ekmu {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (∀ k : ℕ, (apostolSecantCoeff k μ).im = 0 ∧
      apostolSecantCoeff k μ = (apostolSecantFun k μ : ℂ)) ∧
      ∀ w : ℝ, |w - μ| < min |μ + Real.pi| |μ - Real.pi| →
        HasSum (fun k : ℕ ↦ apostolSecantFun k μ * (w - μ) ^ k / (k.factorial : ℝ))
          (1 / Real.cos (w / 2)) :=
  ⟨apostolSecantCoeff_eq_ofReal_apostolSecantFun (not_mem_odd_pi_of_mem_Ioo hμ),
    fun _ hw ↦ hasSum_apostolSecantFun_real hμ hw⟩

/-- Real secant-derivative formula for `apostolAltZ` away from odd $\pi$-poles. -/
theorem cor_summu_of_not_mem_odd_pi {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) (k : ℕ) :
    apostolAltZ k μ = apostolSecantFun k μ / (2 * (k.factorial : ℝ)) := by
  have hc := teo_summu_of_not_mem_odd_pi hμ k
  have hsec : (1 / (2 * (k.factorial : ℂ))) * I ^ k * exp (I * μ / 2) *
      (apostolEuler (exp (I * μ)) k).eval (1 / 2) =
      ((apostolSecantFun k μ / (2 * (k.factorial : ℝ)) : ℝ) : ℂ) := by
    rw [show (1 / (2 * (k.factorial : ℂ))) * I ^ k * exp (I * μ / 2) *
        (apostolEuler (exp (I * μ)) k).eval (1 / 2) =
      apostolSecantCoeff k μ / (2 * (k.factorial : ℂ)) by rw [apostolSecantCoeff_apply]; ring,
      (apostolSecantCoeff_eq_ofReal_apostolSecantFun hμ k).2]
    push_cast; rfl
  exact ofReal_inj.mp (hc.trans hsec)
/-- Real secant-derivative formula for `apostolAltZ` on $\mu \in (-\pi, \pi)$. -/
theorem cor_summu {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi) (k : ℕ) :
    apostolAltZ k μ = apostolSecantFun k μ / (2 * (k.factorial : ℝ)) :=
  cor_summu_of_not_mem_odd_pi (not_mem_odd_pi_of_mem_Ioo hμ) k
/-- Real symmetric partial-sum convergence on $\mu \in (-\pi, \pi)$. -/
theorem cor_summu_tendsto {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      (-1 : ℝ) ^ m / (((2 * (m : ℝ) + 1) * Real.pi - μ) ^ (k + 1)))
      atTop (𝓝 (apostolSecantFun k μ / (2 * (k.factorial : ℝ)))) :=
  cor_summu hμ k ▸ tendsto_symmSum_apostolAltZ (not_mem_odd_pi_of_mem_Ioo hμ) k
/-- Real unconditional `HasSum` over $\mathbb{Z}$ on $\mu \in (-\pi, \pi)$ for $1 \le k$. -/
theorem cor_summu_hasSum {μ : ℝ} (hμ : μ ∈ Set.Ioo (-Real.pi) Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℤ ↦ (-1 : ℝ) ^ m / (((2 * (m : ℝ) + 1) * Real.pi - μ) ^ (k + 1)))
      (apostolSecantFun k μ / (2 * (k.factorial : ℝ))) :=
  cor_summu hμ k ▸ hasSum_apostolAltZ (not_mem_odd_pi_of_mem_Ioo hμ) hk

/-! ### Anti-Periodicity, Termwise Differentiation Recurrence, and Low-$k$ Closed Forms -/

/-- Anti-periodicity $\mathbf{E}_k(\mu + 2\pi) = -\mathbf{E}_k(\mu)$ of `apostolSecantCoeff`. -/
theorem apostolSecantCoeff_add_two_pi (k : ℕ) (μ : ℝ) :
    apostolSecantCoeff k (μ + 2 * Real.pi) = -apostolSecantCoeff k μ := by
  rw [apostolSecantCoeff_apply, apostolSecantCoeff_apply,
    show I * ((μ + 2 * Real.pi : ℝ) : ℂ) / 2 = I * μ / 2 + Real.pi * I by push_cast; ring,
    show I * ((μ + 2 * Real.pi : ℝ) : ℂ) = I * μ + 2 * Real.pi * I by push_cast; ring,
    exp_add, exp_pi_mul_I, exp_add, exp_two_pi_mul_I, mul_one]
  ring
/-- Anti-periodicity $\mathbf{E}_k(\mu + 2\pi) = -\mathbf{E}_k(\mu)$ away from odd $\pi$-poles. -/
theorem apostolSecantFun_add_two_pi {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) (k : ℕ) :
    apostolSecantFun k (μ + 2 * Real.pi) = -apostolSecantFun k μ := by
  have hμ2 : μ + 2 * Real.pi ∉ oddPiSet := by
    rintro ⟨m, hm⟩; exact hμ ⟨m - 1, by push_cast; linarith⟩
  have h3 := apostolSecantCoeff_add_two_pi k μ
  rw [(apostolSecantCoeff_eq_ofReal_apostolSecantFun hμ2 k).2,
    (apostolSecantCoeff_eq_ofReal_apostolSecantFun hμ k).2, ← ofReal_neg] at h3
  exact ofReal_inj.mp h3
/-- Anti-periodicity $\mathcal{Z}(k; \mu + 2\pi) = -\mathcal{Z}(k; \mu)$ away from odd poles. -/
theorem apostolAltZ_add_two_pi {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) (k : ℕ) :
    apostolAltZ k (μ + 2 * Real.pi) = -apostolAltZ k μ := by
  have hμ2 : μ + 2 * Real.pi ∉ oddPiSet := by
    rintro ⟨m, hm⟩; exact hμ ⟨m - 1, by push_cast; linarith⟩
  rw [cor_summu_of_not_mem_odd_pi hμ2 k, cor_summu_of_not_mem_odd_pi hμ k,
    apostolSecantFun_add_two_pi hμ k, neg_div]

/-- Derivative recurrence $\frac{d}{d\mu}\mathbf{E}_k(\mu) = \mathbf{E}_{k + 1}(\mu)$. -/
theorem hasDerivAt_apostolSecantFun {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) (k : ℕ) :
    HasDerivAt (apostolSecantFun k) (apostolSecantFun (k + 1) μ) μ := by
  have han0 : AnalyticOnNhd ℝ (fun u : ℝ ↦ 1 / Real.cos (u / 2)) oddPiSetᶜ := fun u hu ↦ by
    refine ⟨FormalMultilinearSeries.ofScalars ℝ
      (fun n ↦ apostolSecantFun n u / (n.factorial : ℝ)), hasFPowerSeriesAt_iff.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (infDist_odd_pi_pos hu)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    exact (hasSum_apostolSecantFun_real_of_lt_infDist hu (by simpa using hs)).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]; ring
  have han := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ
    (fun _ ↦ 1)).comp_analyticOnNhd (han0.iteratedFDeriv k)
  change HasDerivAt (iteratedDeriv k fun u : ℝ ↦ 1 / Real.cos (u / 2))
    (iteratedDeriv (k + 1) (fun u : ℝ ↦ 1 / Real.cos (u / 2)) μ) μ
  rw [iteratedDeriv_succ]; exact (han μ hμ).differentiableAt.hasDerivAt
/-- Derivative recurrence $\frac{d}{d\mu}\mathcal{Z}(k; \mu) = (k + 1)\mathcal{Z}(k + 1; \mu)$. -/
theorem hasDerivAt_apostolAltZ {μ : ℝ}
    (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) (k : ℕ) :
    HasDerivAt (apostolAltZ k) (((k : ℝ) + 1) * apostolAltZ (k + 1) μ) μ := by
  have hev : apostolAltZ k =ᶠ[𝓝 μ]
      fun u : ℝ ↦ apostolSecantFun k u / (2 * (k.factorial : ℝ)) := by
    filter_upwards [isClosed_odd_pi_range.isOpen_compl.mem_nhds hμ] with u hu
    exact cor_summu_of_not_mem_odd_pi hu k
  refine (((hasDerivAt_apostolSecantFun hμ k).div_const
    (2 * (k.factorial : ℝ))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [cor_summu_of_not_mem_odd_pi hμ (k + 1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity,
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k.factorial : ℝ) ≠ 0)]
private lemma apostolAltZ_succ_of_hasDerivAt {k : ℕ} {f f' : ℝ → ℝ}
    (hf : ∀ {u : ℝ}, u ∉ oddPiSet → apostolAltZ k u = f u)
    (hd : ∀ u : ℝ, u ∉ oddPiSet → HasDerivAt f (f' u) u) {μ : ℝ} (hμ : μ ∉ oddPiSet) :
    apostolAltZ (k + 1) μ = f' μ / ((k : ℝ) + 1) := by
  have hev : apostolAltZ k =ᶠ[𝓝 μ] f := by
    filter_upwards [isClosed_odd_pi_range.isOpen_compl.mem_nhds hμ] with u hu; exact hf hu
  have heq := (hasDerivAt_apostolAltZ hμ k).unique ((hd μ hμ).congr_of_eventuallyEq hev)
  exact eq_div_of_mul_eq (by positivity : ((k : ℝ) + 1) ≠ 0) (by linarith)
private lemma hasDerivAt_sin_half (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) ((1 / 2) * Real.cos (u / 2)) u :=
  (((hasDerivAt_id' u).div_const 2).sin).congr_deriv (by ring)
private lemma hasDerivAt_sin_mul_half (a u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (a * t / 2)) ((a / 2) * Real.cos (a * u / 2)) u :=
  ((((hasDerivAt_id' u).const_mul a).div_const (2 : ℝ)).sin).congr_deriv (by ring)
private lemma hasDerivAt_cos_half_pow (n : ℕ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2) ^ (n + 1))
      (-(((n : ℝ) + 1) / 2) * Real.cos (u / 2) ^ n * Real.sin (u / 2)) u :=
  ((((hasDerivAt_id' u).div_const (2 : ℝ)).cos).pow (n + 1)).congr_deriv (by push_cast; ring)
private lemma trig_half_chebyshev (u : ℝ) : let s := Real.sin (u / 2); let c := Real.cos (u / 2)
    Real.sin u = 2 * s * c ∧ Real.cos u = 2 * c ^ 2 - 1 ∧
      Real.sin (2 * u) = 4 * s * c * (2 * c ^ 2 - 1) ∧
      Real.cos (2 * u) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 ∧
      Real.cos (3 * u) = 4 * (2 * c ^ 2 - 1) ^ 3 - 3 * (2 * c ^ 2 - 1) ∧
      Real.sin (3 * u / 2) = s * (4 * c ^ 2 - 1) ∧ Real.cos (3 * u / 2) = 4 * c ^ 3 - 3 * c ∧
      Real.sin (5 * u / 2) = s * (16 * c ^ 4 - 12 * c ^ 2 + 1) ∧
      Real.cos (5 * u / 2) = 16 * c ^ 5 - 20 * c ^ 3 + 5 * c := by
  intro s c; have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (u / 2)
  have hsu : Real.sin u = 2 * s * c := by
    rw [show u = 2 * (u / 2) by ring, Real.sin_two_mul]
  have hcu : Real.cos u = 2 * c ^ 2 - 1 := by
    rw [show u = 2 * (u / 2) by ring, Real.cos_two_mul]
  have hs3 : Real.sin (3 * u / 2) = s * (4 * c ^ 2 - 1) := by
    rw [show 3 * u / 2 = 3 * (u / 2) by ring, Real.sin_three_mul]
    change 3 * s - 4 * s ^ 3 = s * (4 * c ^ 2 - 1); linear_combination -4 * s * hsc
  have hc3 : Real.cos (3 * u / 2) = 4 * c ^ 3 - 3 * c := by
    rw [show 3 * u / 2 = 3 * (u / 2) by ring, Real.cos_three_mul]
  refine ⟨hsu, hcu, by rw [Real.sin_two_mul, hsu, hcu]; ring, by rw [Real.cos_two_mul, hcu],
    by rw [Real.cos_three_mul, hcu], hs3, hc3, ?_, ?_⟩
  · rw [show 5 * u / 2 = 3 * u / 2 + u by ring, Real.sin_add, hs3, hc3, hsu, hcu]; ring
  · rw [show 5 * u / 2 = 3 * u / 2 + u by ring, Real.cos_add, hs3, hc3, hsu, hcu]
    linear_combination -2 * c * (4 * c ^ 2 - 1) * hsc

/-- Closed form $\mathcal{Z}(1; \mu) = \frac{\sin(\mu / 2)}{4\cos^2(\mu / 2)}$ away from poles. -/
theorem apostolAltZ_one {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) :
    apostolAltZ 1 μ = Real.sin (μ / 2) / (4 * Real.cos (μ / 2) ^ 2) := by
  simpa using apostolAltZ_succ_of_hasDerivAt apostolAltZ_zero
    (f' := fun u ↦ Real.sin (u / 2) / (4 * Real.cos (u / 2) ^ 2)) (fun u hu ↦ by
      have hc := cos_half_ne_zero_of_not_mem_odd_pi hu
      have hd_den := (hasDerivAt_cos_half_pow 0 u).const_mul (2 : ℝ)
      simp only [pow_one, Nat.cast_zero, zero_add, pow_zero, mul_one] at hd_den
      exact ((hasDerivAt_const u (1 : ℝ)).fun_div hd_den
        (mul_ne_zero two_ne_zero hc)).congr_deriv (by field_simp [hc]; ring)) hμ
/-- Closed form $\mathcal{Z}(2; \mu) = \frac{3 - \cos \mu}{32\cos^3(\mu / 2)}$ away from poles. -/
theorem apostolAltZ_two {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) :
    apostolAltZ 2 μ = (3 - Real.cos μ) / (32 * Real.cos (μ / 2) ^ 3) := by
  rw [apostolAltZ_succ_of_hasDerivAt apostolAltZ_one
    (f' := fun u ↦ (3 - Real.cos u) / (16 * Real.cos (u / 2) ^ 3)) (fun u hu ↦ by
      have hc := cos_half_ne_zero_of_not_mem_odd_pi hu
      refine ((hasDerivAt_sin_half u).fun_div ((hasDerivAt_cos_half_pow 1 u).const_mul 4)
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc))).congr_deriv ?_
      rw [(trig_half_chebyshev u).2.1]; set c := Real.cos (u / 2); field_simp [hc]
      linear_combination 32 * c ^ 4 * Real.sin_sq_add_cos_sq (u / 2)) hμ]
  field_simp [cos_half_ne_zero_of_not_mem_odd_pi hμ]; ring
/-- Closed form for $\mathcal{Z}(3; \mu)$ away from odd multiples of $\pi$. -/
theorem apostolAltZ_three {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) :
    apostolAltZ 3 μ =
      (23 * Real.sin (μ / 2) - Real.sin (3 * μ / 2)) / (384 * Real.cos (μ / 2) ^ 4) := by
  rw [apostolAltZ_succ_of_hasDerivAt apostolAltZ_two
    (f' := fun u ↦ (23 * Real.sin (u / 2) - Real.sin (3 * u / 2)) / (128 * Real.cos (u / 2) ^ 4))
    (fun u hu ↦ by
      have hc := cos_half_ne_zero_of_not_mem_odd_pi hu
      have hnum := ((hasDerivAt_const u (3 : ℝ)).fun_sub (Real.hasDerivAt_cos u)).congr_deriv
        (by ring : (0 : ℝ) - -Real.sin u = Real.sin u)
      refine (hnum.fun_div ((hasDerivAt_cos_half_pow 2 u).const_mul 32)
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 hc))).congr_deriv ?_
      obtain ⟨hsu, hcu, -, -, -, hs3, -⟩ := trig_half_chebyshev u
      rw [hsu, hcu, hs3]; field_simp [hc]; ring) hμ]
  field_simp [cos_half_ne_zero_of_not_mem_odd_pi hμ]; ring
/-- Closed form for $\mathcal{Z}(4; \mu)$ away from odd multiples of $\pi$. -/
theorem apostolAltZ_four {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) :
    apostolAltZ 4 μ =
      (115 - 76 * Real.cos μ + Real.cos (2 * μ)) / (6144 * Real.cos (μ / 2) ^ 5) := by
  rw [apostolAltZ_succ_of_hasDerivAt apostolAltZ_three
    (f' := fun u ↦ (115 - 76 * Real.cos u + Real.cos (2 * u)) / (1536 * Real.cos (u / 2) ^ 5))
    (fun u hu ↦ by
      have hc := cos_half_ne_zero_of_not_mem_odd_pi hu
      have hnum := ((hasDerivAt_sin_half u).const_mul 23).fun_sub (hasDerivAt_sin_mul_half 3 u)
      refine (hnum.fun_div ((hasDerivAt_cos_half_pow 3 u).const_mul 384)
        (mul_ne_zero (by norm_num) (pow_ne_zero 4 hc))).congr_deriv ?_
      obtain ⟨-, hcu, -, hc2u, -, hs3, hc3, -⟩ := trig_half_chebyshev u
      rw [hs3, hc3, hc2u, hcu]; set c := Real.cos (u / 2); field_simp [hc]
      linear_combination 24576 * c ^ 8 * (6 - c ^ 2) * Real.sin_sq_add_cos_sq (u / 2)) hμ]
  field_simp [cos_half_ne_zero_of_not_mem_odd_pi hμ]; ring
/-- Closed form for $\mathcal{Z}(5; \mu)$ away from odd multiples of $\pi$. -/
theorem apostolAltZ_five {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) :
    apostolAltZ 5 μ =
      (1682 * Real.sin (μ / 2) - 237 * Real.sin (3 * μ / 2) + Real.sin (5 * μ / 2)) /
        (122880 * Real.cos (μ / 2) ^ 6) := by
  rw [apostolAltZ_succ_of_hasDerivAt apostolAltZ_four
    (f' := fun u ↦ (1682 * Real.sin (u / 2) - 237 * Real.sin (3 * u / 2) + Real.sin (5 * u / 2)) /
      (24576 * Real.cos (u / 2) ^ 6)) (fun u hu ↦ by
      have hc := cos_half_ne_zero_of_not_mem_odd_pi hu
      have hcos2 : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-2 * Real.sin (2 * u)) u :=
        (((hasDerivAt_id' u).const_mul 2).cos).congr_deriv (by ring)
      have hnum := (((hasDerivAt_const u (115 : ℝ)).fun_sub
        ((Real.hasDerivAt_cos u).const_mul 76)).fun_add hcos2)
      refine (hnum.fun_div ((hasDerivAt_cos_half_pow 4 u).const_mul 6144)
        (mul_ne_zero (by norm_num) (pow_ne_zero 5 hc))).congr_deriv ?_
      obtain ⟨hsu, hcu, hs2u, hc2u, -, hs3, -, hs5, -⟩ := trig_half_chebyshev u
      rw [hs5, hs3, hs2u, hc2u, hsu, hcu]; field_simp [hc]; ring) hμ]
  field_simp [cos_half_ne_zero_of_not_mem_odd_pi hμ]; ring
/-- Closed form for $\mathcal{Z}(6; \mu)$ away from odd multiples of $\pi$. -/
theorem apostolAltZ_six {μ : ℝ} (hμ : μ ∉ Set.range fun m : ℤ ↦ (2 * (m : ℝ) + 1) * Real.pi) :
    apostolAltZ 6 μ = (11774 - 10543 * Real.cos μ + 722 * Real.cos (2 * μ) - Real.cos (3 * μ)) /
      (2949120 * Real.cos (μ / 2) ^ 7) := by
  rw [apostolAltZ_succ_of_hasDerivAt apostolAltZ_five
    (f' := fun u ↦ (11774 - 10543 * Real.cos u + 722 * Real.cos (2 * u) - Real.cos (3 * u)) /
      (491520 * Real.cos (u / 2) ^ 7)) (fun u hu ↦ by
      have hc := cos_half_ne_zero_of_not_mem_odd_pi hu
      have hnum := (((hasDerivAt_sin_half u).const_mul 1682).fun_sub
        ((hasDerivAt_sin_mul_half 3 u).const_mul 237)).fun_add (hasDerivAt_sin_mul_half 5 u)
      refine (hnum.fun_div ((hasDerivAt_cos_half_pow 5 u).const_mul 122880)
        (mul_ne_zero (by norm_num) (pow_ne_zero 6 hc))).congr_deriv ?_
      obtain ⟨-, hcu, -, hc2u, hc3u, hs3, hc3, hs5, hc5⟩ := trig_half_chebyshev u
      rw [hs5, hc5, hs3, hc3, hc3u, hc2u, hcu]; set c := Real.cos (u / 2)
      rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero 6 hc)))
        (mul_ne_zero (by norm_num) (pow_ne_zero 7 hc))]
      push_cast
      linear_combination (1682 - 237 * (4 * c ^ 2 - 1) + (16 * c ^ 4 - 12 * c ^ 2 + 1)) *
        (122880 * 3 * c ^ 5) * (491520 * c ^ 7) * Real.sin_sq_add_cos_sq (u / 2)) hμ]
  field_simp [cos_half_ne_zero_of_not_mem_odd_pi hμ]; ring

end Papers.arxiv_2307_08063
