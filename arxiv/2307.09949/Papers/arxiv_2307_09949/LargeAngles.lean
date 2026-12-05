module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Gerencsér, Julien M. Hendrickx,
   "Improved Mixing Rates of Directed Cycles with Additional Sparse Interconnections",
   arXiv:2307.09949, https://arxiv.org/abs/2307.09949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09949.Models

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Large-Angle Trace Polynomial Anti-Concentration and Exponential Tail Bounds

This module formalizes the probabilistic polynomial analysis for large-angle candidate eigenvalues
in $\mathcal{U}_\gamma$ (`largeAngleRegion`) under the independent geometric arc-length model
$G_L(A)$ (`arcLengthLaw`) from `arXiv:2307.09949`, proved completely in Lean under standard Lean
axioms.

Specifically, we prove the uniform positive-part cosine loss bound over blocks of size
$m_k = \lceil \log^\theta k \rceil$ via torus distance estimates, shifted-geometric translation
anti-concentration across three frequency regimes on $[\varphi_0, \pi]$, product-measure coordinate
independence, and a Lipschitz $\delta$-net covering of $[\varphi_0, \pi]$, followed by a
disjoint-block multiplicative Chernoff bound yielding the uniform upper bound
$\mathrm{Re}(P(\mu)) \le 1 - (\log k)^{-\eta}$ across all $\mu \in \mathcal{U}_\gamma$ with
probability at least $1 - \exp(-c_{\mathrm{exp}} k / \log^\theta k)$.

## Main declarations

* **Large-angle region non-vacuity and cosine positive-part bounds**:
  `neg_one_mem_largeAngleRegion`, `abs_cosPos_sub_cosPos_le`, `cosPos_mul_arg_eq_abs`,
  `pow_re_le_cosPos_mul_arg`, `exists_int_abs_sub_two_pi_mul_le_of_le_cosPos`.
* **Shifted geometric single-variable anti-concentration**:
  `shiftedGeometricMeasure_real_cosPos_ge_le`.
* **Uniform block cosine-loss bound**:
  `prp_cosloss_block`, `prp_cosloss`, `prp_cosloss_filter`, `prp_cosloss_seq`.
* **Large-angle trace polynomial real-part concentration**:
  `largeAngle_arcPoly_re_compl_bound`, `exists_largeAngle_arcPoly_re_bound`.

## Source correspondence

Source file: `main_arXiv.tex` (`arXiv:2307.09949`):

* Proposition 22 (`\label{prop:P_partial_from_paper}` / `\label{prp:cosloss}`, lines 798–807):
  `prp_cosloss_block`, `prp_cosloss`, `prp_cosloss_filter`, `prp_cosloss_seq`.
* Lemma 21 (`\label{lem:paper_polynomial}`, lines 788–794 and 809–839):
  `largeAngle_arcPoly_re_compl_bound`, `exists_largeAngle_arcPoly_re_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2307_09949

/-! ### 1. Large-Angle Witness, Cosine Positive-Part Lipschitz Bound, and Torus Distance -/

/-- Whenever $L > 0$, $k \ge 2$, and $M_\varphi L \log k > 1$, the point $\mu = -1$ belongs to
`largeAngleRegion M_φ L k γ`, witnessing non-emptiness of $\mathcal{U}_\gamma$ in the model scaling
regime. -/
theorem neg_one_mem_largeAngleRegion {M_φ L : ℝ} {k : ℕ} {γ : ℝ} (hL : 0 < L) (hk : 2 ≤ k)
    (hprod : 1 < M_φ * L * Real.log (k : ℝ)) : (-1 : ℂ) ∈ largeAngleRegion M_φ L k γ := by
  rw [mem_largeAngleRegion_iff, mem_forbiddenRegion_iff]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  have hden : 0 < L * Real.log (k : ℝ) ^ γ := mul_pos hL (Real.rpow_pos_of_pos hlog γ)
  have hinv_pos : 0 < 1 / (L * Real.log (k : ℝ) ^ γ) := div_pos zero_lt_one hden
  refine ⟨⟨by norm_num, by simp, ?_⟩, ?_⟩
  · rw [norm_neg, norm_one]
    linarith
  · rw [Complex.arg_neg_one, abs_of_pos Real.pi_pos]
    exact div_lt_self Real.pi_pos hprod

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [max_def, max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-- The positive-part cosine `cosPos` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem abs_cosPos_sub_cosPos_le (x y : ℝ) : |cosPos x - cosPos y| ≤ |x - y| := by
  rw [cosPos_def, cosPos_def]
  exact (abs_max_zero_sub_max_zero_le (Real.cos x) (Real.cos y)).trans
    (Real.abs_cos_sub_cos_le x y)

/-- Evenness identity $\cos^+(\ell \arg \mu) = \cos^+(\ell |\arg \mu|)$ for $\ell \in \mathbb{N}$
and $\mu \in \mathbb{C}$. -/
theorem cosPos_mul_arg_eq_abs (ℓ : ℕ) (μ : ℂ) :
    cosPos ((ℓ : ℝ) * Complex.arg μ) = cosPos ((ℓ : ℝ) * |Complex.arg μ|) := by
  rw [cosPos_def, cosPos_def, ← Real.cos_abs ((ℓ : ℝ) * Complex.arg μ), abs_mul,
    abs_of_nonneg (Nat.cast_nonneg ℓ)]

/-- For every $\mu \in \mathbb{C}$ with $\|\mu\| \le 1$ and every $\ell \in \mathbb{N}$,
$\mathrm{Re}(\mu^\ell) \le \cos^+(\ell \arg \mu)$. -/
theorem pow_re_le_cosPos_mul_arg {μ : ℂ} (hμ : ‖μ‖ ≤ 1) (ℓ : ℕ) :
    (μ ^ ℓ).re ≤ cosPos ((ℓ : ℝ) * Complex.arg μ) := by
  by_cases hμ0 : μ = 0
  · subst hμ0
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · rw [zero_pow hℓ.ne', Complex.zero_re]
      exact cosPos_nonneg _
  · have hpolar : μ = (‖μ‖ : ℂ) * Complex.exp (Complex.arg μ * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I μ).symm
    have hpow : μ ^ ℓ = ((‖μ‖ ^ ℓ : ℝ) : ℂ) *
        Complex.exp ((((ℓ : ℝ) * Complex.arg μ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hpolar]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hre : (μ ^ ℓ).re = ‖μ‖ ^ ℓ * Real.cos ((ℓ : ℝ) * Complex.arg μ) := by
      rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    have hpow_nn : 0 ≤ ‖μ‖ ^ ℓ := pow_nonneg (norm_nonneg μ) ℓ
    have hpow_le : ‖μ‖ ^ ℓ ≤ 1 := pow_le_one₀ (norm_nonneg μ) hμ
    calc (μ ^ ℓ).re
        = ‖μ‖ ^ ℓ * Real.cos ((ℓ : ℝ) * Complex.arg μ) := hre
      _ ≤ ‖μ‖ ^ ℓ * cosPos ((ℓ : ℝ) * Complex.arg μ) :=
          mul_le_mul_of_nonneg_left (cos_le_cosPos _) hpow_nn
      _ ≤ 1 * cosPos ((ℓ : ℝ) * Complex.arg μ) :=
          mul_le_mul_of_nonneg_right hpow_le (cosPos_nonneg _)
      _ = cosPos ((ℓ : ℝ) * Complex.arg μ) := one_mul _

/-- Torus distance bound for `cosPos`: if $0 \le s$, $3 s^2 < 1$, and $1 - 3 s^2 \le \cos^+(y)$,
then there exists $z \in \mathbb{Z}$ such that $|y - 2\pi z| \le 2\pi s$. -/
theorem exists_int_abs_sub_two_pi_mul_le_of_le_cosPos {y s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : 3 * s ^ 2 < 1) (hy : 1 - 3 * s ^ 2 ≤ cosPos y) :
    ∃ z : ℤ, |y - 2 * Real.pi * (z : ℝ)| ≤ 2 * Real.pi * s := by
  have hcos_pos : 0 < Real.cos y := by
    rw [cosPos_def] at hy
    by_contra! hle
    have hmax : max (Real.cos y) 0 = 0 := max_eq_right hle
    linarith
  have hcos_ge : 1 - 3 * s ^ 2 ≤ Real.cos y := by
    rw [cosPos_def, max_eq_left hcos_pos.le] at hy
    exact hy
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set z : ℤ := ⌊(y + Real.pi) / (2 * Real.pi)⌋
  have hz_le : (z : ℝ) * (2 * Real.pi) ≤ y + Real.pi :=
    (le_div_iff₀ h2pi_pos).mp (Int.floor_le _)
  have hz_gt : y + Real.pi < ((z : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one _)
  set t : ℝ := |y - 2 * Real.pi * (z : ℝ)|
  have ht_nn : 0 ≤ t := abs_nonneg _
  have ht_le_pi : t ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcos_t : Real.cos t = Real.cos y := by
    dsimp only [t]
    rw [Real.cos_abs, show y - 2 * Real.pi * (z : ℝ) = y - (z : ℝ) * (2 * Real.pi) by ring]
    simp
  have hhalf_sin : 2 * Real.sin (t / 2) ^ 2 = 1 - Real.cos t := by
    have h1 := Real.cos_two_mul (t / 2)
    have h2 := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h1
    linarith
  have hjordan : t / Real.pi ≤ Real.sin (t / 2) := by
    have h := Real.mul_le_sin (show 0 ≤ t / 2 by positivity)
      (show t / 2 ≤ Real.pi / 2 by linarith)
    rwa [show 2 / Real.pi * (t / 2) = t / Real.pi by field_simp [Real.pi_ne_zero]] at h
  have ht_div_nn : 0 ≤ t / Real.pi := div_nonneg ht_nn Real.pi_pos.le
  have hsq : 2 * (t / Real.pi) ^ 2 ≤ 3 * s ^ 2 := by
    have hsin_sq : (t / Real.pi) ^ 2 ≤ Real.sin (t / 2) ^ 2 :=
      pow_le_pow_left₀ ht_div_nn hjordan 2
    linarith
  have ht_div_le : t / Real.pi ≤ 2 * s := by
    have h4 : (t / Real.pi) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith
    nlinarith
  refine ⟨z, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left ht_div_le Real.pi_pos.le
  rwa [show Real.pi * (t / Real.pi) = t by field_simp [Real.pi_ne_zero],
    show Real.pi * (2 * s) = 2 * Real.pi * s by ring] at hmul

/-! ### 2. Shifted Geometric Translation Scaling and Single-Variable Anti-Concentration -/

private lemma one_sub_mul_le_pow_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_pow_of_mem_Icc hx0 hx1 n
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hnn : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    linarith [show (1 - (n : ℝ) * x) * (1 - x) = 1 - ((n : ℝ) + 1) * x + (n : ℝ) * x ^ 2 by ring]

private lemma shiftedGeometricMeasure_add_image {L : ℝ} (hL : 1 ≤ L) (d : ℕ) {A : Set ℕ}
    (hA : ∀ ℓ ∈ A, 1 ≤ ℓ) :
    (shiftedGeometricMeasure L).real ((· + d) '' A) =
      (1 - 1 / L) ^ d * (shiftedGeometricMeasure L).real A := by
  set μ := shiftedGeometricMeasure L
  set c : ℝ := (1 - 1 / L) ^ d
  have hc_nn : 0 ≤ c := pow_nonneg
    (by have : 1 / L ≤ 1 := div_le_one_of_le₀ hL (by positivity); linarith) d
  have hsing (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : μ {ℓ + d} = ENNReal.ofReal c * μ {ℓ} := by
    have h1 : μ.real {ℓ + d} = c * μ.real {ℓ} := by
      rw [shiftedGeometricMeasure_real_singleton hL (ℓ + d),
        shiftedGeometricMeasure_real_singleton hL ℓ]
      have hℓd : 1 ≤ ℓ + d := by omega
      simp only [hℓ, hℓd, ↓reduceIte, c]
      rw [show ℓ + d - 1 = (ℓ - 1) + d by omega, pow_add]
      ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ℓ + d}),
      ← ENNReal.ofReal_toReal (measure_ne_top μ {ℓ}), ← Measure.real, ← Measure.real, h1,
      ENNReal.ofReal_mul hc_nn]
  have hA_u : A = ⋃ x : A, {(x : ℕ)} := by
    ext m; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists, exists_prop,
      exists_eq_right']
  have hB_u : (· + d) '' A = ⋃ x : A, {(x : ℕ) + d} := by
    ext m; simp only [Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists,
      exists_prop]
    exact ⟨fun ⟨ℓ, hℓ, hm⟩ ↦ ⟨ℓ, hℓ, hm.symm⟩, fun ⟨ℓ, hℓ, hm⟩ ↦ ⟨ℓ, hℓ, hm.symm⟩⟩
  have hdisjA : Pairwise fun x y : A ↦ Disjoint ({(x : ℕ)} : Set ℕ) {(y : ℕ)} :=
    fun _ _ hxy ↦ Set.disjoint_singleton.mpr fun h ↦ hxy (Subtype.ext h)
  have hdisjB : Pairwise fun x y : A ↦ Disjoint ({(x : ℕ) + d} : Set ℕ) {(y : ℕ) + d} :=
    fun _ _ hxy ↦ Set.disjoint_singleton.mpr fun h ↦ hxy (Subtype.ext (Nat.add_right_cancel h))
  have hμA : μ A = ∑' x : A, μ {(x : ℕ)} := by
    conv_lhs => rw [hA_u]
    exact measure_iUnion hdisjA fun _ ↦ MeasurableSet.of_discrete
  have hμB : μ ((· + d) '' A) = ENNReal.ofReal c * μ A := by
    conv_lhs => rw [hB_u]
    rw [measure_iUnion hdisjB fun _ ↦ MeasurableSet.of_discrete]
    simp_rw [hsing _ (hA _ (Subtype.prop _)), ENNReal.tsum_mul_left, ← hμA]
  rw [Measure.real, Measure.real, hμB, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn]

private lemma shiftedGeometricMeasure_le_two_thirds_of_step_free {L : ℝ} (hL : 1 ≤ L) {d : ℕ}
    (hqd : 1 / 2 ≤ (1 - 1 / L) ^ d) {A : Set ℕ} (hA : ∀ ℓ ∈ A, 1 ≤ ℓ)
    (hfree : ∀ ℓ ≥ 1, ¬ (ℓ ∈ A ∧ ℓ + d ∈ A)) :
    (shiftedGeometricMeasure L).real A ≤ 2 / 3 := by
  have hdisj : Disjoint A ((· + d) '' A) := by
    rw [Set.disjoint_left]
    rintro m hmA ⟨ℓ, hℓA, rfl⟩
    exact hfree ℓ (hA ℓ hℓA) ⟨hℓA, hmA⟩
  have hunion : (shiftedGeometricMeasure L).real A +
      (shiftedGeometricMeasure L).real ((· + d) '' A) ≤ 1 := by
    rw [← measureReal_union hdisj MeasurableSet.of_discrete]
    exact measureReal_le_one
  rw [shiftedGeometricMeasure_add_image hL d hA] at hunion
  have hnn : 0 ≤ (shiftedGeometricMeasure L).real A := measureReal_nonneg
  nlinarith

private lemma not_both_mem_cosPos_set_of_step_bounds {φ s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 32)
    {d : ℕ} (hlo : 4 * Real.pi * s < (d : ℝ) * φ)
    (hhi : (d : ℝ) * φ < 2 * Real.pi - 4 * Real.pi * s) {ℓ : ℕ} :
    ¬ ((1 - 3 * s ^ 2 ≤ cosPos ((ℓ : ℝ) * φ)) ∧
      (1 - 3 * s ^ 2 ≤ cosPos (((ℓ + d : ℕ) : ℝ) * φ))) := by
  rintro ⟨h1, h2⟩
  have hs_sq : 3 * s ^ 2 < 1 := by nlinarith
  obtain ⟨z₁, hz₁⟩ := exists_int_abs_sub_two_pi_mul_le_of_le_cosPos hs0 hs_sq h1
  obtain ⟨z₂, hz₂⟩ := exists_int_abs_sub_two_pi_mul_le_of_le_cosPos hs0 hs_sq h2
  rw [Nat.cast_add] at hz₂
  set m : ℤ := z₂ - z₁
  have hdiff : |(d : ℝ) * φ - 2 * Real.pi * (m : ℝ)| ≤ 4 * Real.pi * s := by
    have heq : (d : ℝ) * φ - 2 * Real.pi * (m : ℝ) =
        (((ℓ : ℝ) + (d : ℝ)) * φ - 2 * Real.pi * (z₂ : ℝ)) -
          ((ℓ : ℝ) * φ - 2 * Real.pi * (z₁ : ℝ)) := by
      dsimp only [m]; push_cast; ring
    rw [heq]
    linarith [abs_sub (((ℓ : ℝ) + (d : ℝ)) * φ - 2 * Real.pi * (z₂ : ℝ))
      ((ℓ : ℝ) * φ - 2 * Real.pi * (z₁ : ℝ))]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rcases le_or_gt m 0 with hm0 | hm1
  · have hm_nonpos : 2 * Real.pi * (m : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2pi_pos.le (Int.cast_nonpos.mpr hm0)
    linarith [(abs_le.mp hdiff).2]
  · have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hm_ge : 2 * Real.pi ≤ 2 * Real.pi * (m : ℝ) := by nlinarith
    linarith [(abs_le.mp hdiff).1]

/-- Uniform single-variable anti-concentration on $[\varphi_0, \pi]$: whenever $L \ge 8$,
$0 \le s \le 1/32$, and $2\pi s < (L/4)\varphi_0$, for every $\varphi \in [\varphi_0, \pi]$ the set
$\{\ell \ge 1 : 1 - 3 s^2 \le \cos^+(\ell \varphi)\}$ has probability at most $11/12$ under
`shiftedGeometricMeasure L`. -/
theorem shiftedGeometricMeasure_real_cosPos_ge_le {L s φ₀ φ : ℝ} (hL : 8 ≤ L) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / 32) (hφ₀_lb : 2 * Real.pi * s < (L / 4) * φ₀) (hφ : φ ∈ Set.Icc φ₀ Real.pi) :
    (shiftedGeometricMeasure L).real
      {ℓ : ℕ | 1 ≤ ℓ ∧ 1 - 3 * s ^ 2 ≤ cosPos ((ℓ : ℝ) * φ)} ≤ 11 / 12 := by
  set A : Set ℕ := {ℓ : ℕ | 1 ≤ ℓ ∧ 1 - 3 * s ^ 2 ≤ cosPos ((ℓ : ℝ) * φ)}
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hφ₀_pos : 0 < φ₀ := by
    have hprod_pos : 0 < (L / 4) * φ₀ := lt_of_le_of_lt (by positivity) hφ₀_lb
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hprod_pos
  have hφ_pos : 0 < φ := lt_of_lt_of_le hφ₀_pos hφ.1
  have hpi_s : 4 * Real.pi * s ≤ Real.pi / 8 := by
    have h := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 4 * Real.pi by positivity)
    linarith
  by_cases hcase1 : 4 * Real.pi * s < φ
  · -- Case 1: `4 * π * s < φ` (`d = 1`).
    have hhi : (1 : ℝ) * φ < 2 * Real.pi - 4 * Real.pi * s := by
      linarith [hφ.2, Real.pi_pos]
    have hq1 : 1 / 2 ≤ (1 - 1 / L) ^ 1 := by
      rw [pow_one]
      have hinv : 1 / L ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hL
      linarith
    have hle := shiftedGeometricMeasure_le_two_thirds_of_step_free hL1 hq1 (A := A)
      (fun _ h ↦ h.1) fun ℓ _ hboth ↦
        not_both_mem_cosPos_set_of_step_bounds hs0 hs1 (d := 1) (by simpa using hcase1)
          (by simpa using hhi) ⟨hboth.1.2, hboth.2.2⟩
    linarith
  · push Not at hcase1
    by_cases hcase2 : Real.pi / L < φ
    · -- Case 2: `π / L < φ ≤ 4 * π * s` (`d = ⌊π / (2 * φ)⌋₊`).
      set d : ℕ := ⌊Real.pi / (2 * φ)⌋₊
      have h2φ_pos : 0 < 2 * φ := by positivity
      have hd_le_div : (d : ℝ) ≤ Real.pi / (2 * φ) :=
        Nat.floor_le (div_nonneg Real.pi_pos.le h2φ_pos.le)
      have hdiv_lt_d1 : Real.pi / (2 * φ) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdφ_hi : (d : ℝ) * φ ≤ Real.pi / 2 := by
        have h := (le_div_iff₀ h2φ_pos).mp hd_le_div
        linarith
      have hdφ_lo : 3 * Real.pi / 8 < (d : ℝ) * φ := by
        have h := (div_lt_iff₀ h2φ_pos).mp hdiv_lt_d1
        linarith [hφ.2, Real.pi_pos]
      have hd_lt_halfL : (d : ℝ) < L / 2 := by
        have h2 : Real.pi / (2 * φ) < L / 2 := by
          rw [div_lt_div_iff₀ h2φ_pos (by norm_num : (0 : ℝ) < 2)]
          have hmul := (div_lt_iff₀ hL_pos).mp hcase2
          linarith
        exact lt_of_le_of_lt hd_le_div h2
      have hqd : 1 / 2 ≤ (1 - 1 / L) ^ d := by
        have hbern := one_sub_mul_le_pow_of_mem_Icc (x := 1 / L) (by positivity)
          (div_le_one_of_le₀ hL1 (by positivity)) d
        have hdL : (d : ℝ) * (1 / L) < 1 / 2 := by
          rw [mul_one_div, div_lt_iff₀ hL_pos]
          linarith
        linarith
      have hle := shiftedGeometricMeasure_le_two_thirds_of_step_free hL1 hqd (A := A)
        (fun _ h ↦ h.1) fun ℓ _ hboth ↦
          not_both_mem_cosPos_set_of_step_bounds hs0 hs1 (d := d)
            (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ⟨hboth.1.2, hboth.2.2⟩
      linarith
    · -- Case 3: `φ ≤ π / L` (disjoint interval `[⌈L / 4⌉₊, ⌊L / 2⌋₊]`).
      push Not at hcase2
      set a : ℕ := ⌈L / 4⌉₊
      set b : ℕ := ⌊L / 2⌋₊
      have ha_lb : L / 4 ≤ (a : ℝ) := Nat.le_ceil _
      have ha_ge_two : 2 ≤ a :=
        Nat.cast_le.mp (show ((2 : ℕ) : ℝ) ≤ (a : ℝ) by push_cast; linarith)
      have ha1 : 1 ≤ a := by omega
      have ha_ub : (a : ℝ) < L / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hb_ub : (b : ℝ) ≤ L / 2 := Nat.floor_le (by positivity)
      have hb_lb : L / 2 - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
      have hab : a ≤ b := Nat.ceil_le.mpr (by linarith)
      set J : Set ℕ := {ℓ : ℕ | a ≤ ℓ ∧ ℓ ≤ b}
      have hdisjAJ : Disjoint A J := by
        rw [Set.disjoint_left]
        rintro ℓ hℓA ⟨haℓ, hℓb⟩
        have hs_sq : 3 * s ^ 2 < 1 := by nlinarith
        obtain ⟨z, hz⟩ := exists_int_abs_sub_two_pi_mul_le_of_le_cosPos hs0 hs_sq hℓA.2
        have hℓ_cast_lb : L / 4 ≤ (ℓ : ℝ) := ha_lb.trans (Nat.cast_le.mpr haℓ)
        have hℓ_cast_ub : (ℓ : ℝ) ≤ L / 2 := (Nat.cast_le.mpr hℓb).trans hb_ub
        have hℓφ_lb : 2 * Real.pi * s < (ℓ : ℝ) * φ := by
          calc 2 * Real.pi * s < (L / 4) * φ₀ := hφ₀_lb
            _ ≤ (ℓ : ℝ) * φ := mul_le_mul hℓ_cast_lb hφ.1 hφ₀_pos.le (Nat.cast_nonneg ℓ)
        have hℓφ_ub : (ℓ : ℝ) * φ ≤ Real.pi / 2 := by
          calc (ℓ : ℝ) * φ ≤ (L / 2) * (Real.pi / L) :=
                mul_le_mul hℓ_cast_ub hcase2 hφ_pos.le (by positivity)
            _ = Real.pi / 2 := by field_simp [hL_pos.ne']
        have h2pi_pos : 0 < 2 * Real.pi := by positivity
        rcases le_or_gt z 0 with hz0 | hz1
        · have hz_np : 2 * Real.pi * (z : ℝ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos h2pi_pos.le (Int.cast_nonpos.mpr hz0)
          linarith [(abs_le.mp hz).2]
        · have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
          have hz_ge : 2 * Real.pi ≤ 2 * Real.pi * (z : ℝ) := by nlinarith
          linarith [(abs_le.mp hz).1, Real.pi_pos]
      set q : ℝ := 1 - 1 / L
      have hq_nn : 0 ≤ q := by
        have : 1 / L ≤ 1 := div_le_one_of_le₀ hL1 (by positivity)
        linarith
      have hJ_eq : (shiftedGeometricMeasure L).real J = q ^ (a - 1) * (1 - q ^ (b + 1 - a)) := by
        have hpart : {ℓ : ℕ | a ≤ ℓ} = J ∪ {ℓ : ℕ | b + 1 ≤ ℓ} := by
          ext ℓ; simp only [J, Set.mem_ofPred_eq, Set.mem_union]; omega
        have hdisj : Disjoint J {ℓ : ℕ | b + 1 ≤ ℓ} := by
          rw [Set.disjoint_left]; intro ℓ h1 h2; simp only [J, Set.mem_ofPred_eq] at h1 h2; omega
        have hun := measureReal_union (μ := shiftedGeometricMeasure L) hdisj
          MeasurableSet.of_discrete
        rw [← hpart, shiftedGeometricMeasure_real_Ici hL1 a ha1,
          shiftedGeometricMeasure_real_Ici hL1 (b + 1) (by omega), Nat.add_sub_cancel] at hun
        have hpow_b : q ^ b = q ^ (a - 1) * q ^ (b + 1 - a) := by
          rw [← pow_add, show a - 1 + (b + 1 - a) = b by omega]
        dsimp only [q] at *
        linarith
      have hqa : 3 / 4 ≤ q ^ (a - 1) := by
        have hbern := one_sub_mul_le_pow_of_mem_Icc (x := 1 / L) (by positivity)
          (div_le_one_of_le₀ hL1 (by positivity)) (a - 1)
        have ha1_cast : ((a - 1 : ℕ) : ℝ) < L / 4 := by
          rw [Nat.cast_sub ha1, Nat.cast_one]; linarith
        have hmul : ((a - 1 : ℕ) : ℝ) * (1 / L) < 1 / 4 := by
          rw [mul_one_div, div_lt_iff₀ hL_pos]; linarith
        dsimp only [q]
        linarith
      have hqba : q ^ (b + 1 - a) ≤ 8 / 9 := by
        have hq_exp : q ≤ Real.exp (-(1 / L)) := by
          dsimp only [q]; linarith [Real.add_one_le_exp (-(1 / L))]
        have hpow_exp : q ^ (b + 1 - a) ≤ Real.exp (-(((b + 1 - a : ℕ) : ℝ) / L)) := by
          calc q ^ (b + 1 - a) ≤ (Real.exp (-(1 / L))) ^ (b + 1 - a) :=
                pow_le_pow_left₀ hq_nn hq_exp _
            _ = Real.exp (-(((b + 1 - a : ℕ) : ℝ) / L)) := by
                rw [← Real.exp_nat_mul]
                congr 1; ring
        have hba_cast : L / 8 ≤ ((b + 1 - a : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : a ≤ b + 1), Nat.cast_add, Nat.cast_one]
          linarith
        have hdiv_ge : 1 / 8 ≤ ((b + 1 - a : ℕ) : ℝ) / L := by
          rw [le_div_iff₀ hL_pos]; linarith
        have hexp_le : Real.exp (-(((b + 1 - a : ℕ) : ℝ) / L)) ≤ Real.exp (-(1 / 8 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hexp_eight : Real.exp (-(1 / 8 : ℝ)) ≤ 8 / 9 := by
          rw [Real.exp_neg]
          have h98 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by
            linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
          have h := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 8) h98
          norm_num at h
          exact h
        exact hpow_exp.trans (hexp_le.trans hexp_eight)
      have hJ_lb : 1 / 12 ≤ (shiftedGeometricMeasure L).real J := by
        rw [hJ_eq]
        have h1 : 1 / 9 ≤ 1 - q ^ (b + 1 - a) := by linarith
        calc (1 / 12 : ℝ) = (3 / 4) * (1 / 9) := by norm_num
          _ ≤ q ^ (a - 1) * (1 - q ^ (b + 1 - a)) :=
              mul_le_mul hqa h1 (by norm_num) (by linarith)
      have hunion :
          (shiftedGeometricMeasure L).real A + (shiftedGeometricMeasure L).real J ≤ 1 := by
        rw [← measureReal_union hdisjAJ MeasurableSet.of_discrete]
        exact measureReal_le_one
      linarith

/-! ### 3. Subtuple Projections, Lipschitz Net, and Uniform Block Cosine-Loss Bound -/

private lemma map_precomp_pi {α β : Type*} [Fintype α] [Fintype β] (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {e : α → β} (he : Function.Injective e) :
    (Measure.pi fun _ : β ↦ μ).map (fun (ω : β → ℕ) (a : α) ↦ ω (e a)) =
      Measure.pi fun _ : α ↦ μ := by
  classical
  symm
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  set s' : β → Set ℕ := fun b ↦ if hb : ∃ a : α, e a = b then s hb.choose else Set.univ
  have hs'_apply (a : α) : s' (e a) = s a := by
    have hex : ∃ a' : α, e a' = e a := ⟨a, rfl⟩
    simp only [s', hex, ↓reduceDIte]
    rw [he hex.choose_spec]
  have hpre : (fun (ω : β → ℕ) (a : α) ↦ ω (e a)) ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun h b ↦ ?_, fun h a ↦ by simpa [hs'_apply a] using h (e a)⟩
    by_cases hb : ∃ a : α, e a = b
    · simp only [s', hb, ↓reduceDIte]
      simpa [hb.choose_spec] using h hb.choose
    · simp only [s', hb, ↓reduceDIte, Set.mem_univ]
  rw [hpre, Measure.pi_pi, ← Finset.prod_compl_mul_prod (Finset.univ.image e)]
  have hcompl : ∏ b ∈ (Finset.univ.image e)ᶜ, μ (s' b) = 1 := by
    refine Finset.prod_eq_one fun b hb ↦ ?_
    have hnot : ¬ ∃ a : α, e a = b := by
      simpa [Finset.mem_compl, Finset.mem_image] using hb
    simp only [s', hnot, ↓reduceDIte, measure_univ]
  rw [hcompl, one_mul, Finset.prod_image fun a₁ _ a₂ _ h ↦ he h]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [hs'_apply]

private def blockIndex {k B m : ℕ} (hBm : B * m ≤ k) (p : Fin B × Fin m) : Fin k :=
  ⟨p.1.val * m + p.2.val, by
    have hb := p.1.isLt; have hi := p.2.isLt
    calc p.1.val * m + p.2.val < p.1.val * m + m := by omega
      _ = (p.1.val + 1) * m := by ring
      _ ≤ B * m := Nat.mul_le_mul_right m (by omega)
      _ ≤ k := hBm⟩

private lemma blockIndex_injective {k B m : ℕ} (hBm : B * m ≤ k) :
    Function.Injective (blockIndex hBm) := by
  rintro ⟨⟨b₁, hb₁⟩, ⟨i₁, hi₁⟩⟩ ⟨⟨b₂, hb₂⟩, ⟨i₂, hi₂⟩⟩ h
  have hval : b₁ * m + i₁ = b₂ * m + i₂ := Fin.mk.inj h
  have hm_pos : 0 < m := by omega
  have hb_eq : b₁ = b₂ := by
    have h1 : (b₁ * m + i₁) / m = b₁ := by
      rw [Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hi₁, Nat.add_zero]
    have h2 : (b₂ * m + i₂) / m = b₂ := by
      rw [Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hi₂, Nat.add_zero]
    rw [← h1, ← h2, hval]
  subst hb_eq
  have hi_eq : i₁ = i₂ := by omega
  subst hi_eq; rfl

private lemma map_blocks_arcLengthLaw {k B m : ℕ} (hBm : B * m ≤ k) (L : ℝ) :
    (arcLengthLaw k L).map
        (fun (ω : Fin k → ℕ) (b : Fin B) (i : Fin m) ↦ ω (blockIndex hBm (b, i))) =
      Measure.pi fun _ : Fin B ↦ arcLengthLaw m L := by
  have h1 := map_precomp_pi (shiftedGeometricMeasure L) (blockIndex_injective hBm)
  refine Measure.ext_of_singleton fun f ↦ ?_
  have hcomp :
      (fun (ω : Fin k → ℕ) (b : Fin B) (i : Fin m) ↦ ω (blockIndex hBm (b, i))) =
        (fun (g : Fin B × Fin m → ℕ) (b : Fin B) (i : Fin m) ↦ g (b, i)) ∘
          (fun (ω : Fin k → ℕ) (p : Fin B × Fin m) ↦ ω (blockIndex hBm p)) := rfl
  rw [arcLengthLaw_def, hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, h1,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton f)]
  have hpre : (fun (g : Fin B × Fin m → ℕ) (b : Fin B) (i : Fin m) ↦ g (b, i)) ⁻¹' {f} =
      Set.univ.pi (fun p : Fin B × Fin m ↦ {f p.1 p.2}) := by
    ext g; simp [funext_iff, Prod.forall]
  have hrhs_f : ({f} : Set (Fin B → Fin m → ℕ)) = Set.univ.pi fun b : Fin B ↦ {f b} := by
    ext h; simp [funext_iff]
  have hrhs_fb (b : Fin B) : ({f b} : Set (Fin m → ℕ)) =
      Set.univ.pi fun i : Fin m ↦ {f b i} := by
    ext u; simp [funext_iff]
  rw [hpre, Measure.pi_pi, hrhs_f, Measure.pi_pi]
  simp_rw [arcLengthLaw_def, hrhs_fb, Measure.pi_pi]
  exact Fintype.prod_prod_type fun p ↦ shiftedGeometricMeasure L {f p.1 p.2}

private lemma arcLengthLaw_real_sum_cosPos_ge_le {m : ℕ} {L s φ₀ ψ : ℝ} (hL : 8 ≤ L)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 32) (hφ₀_lb : 2 * Real.pi * s < (L / 4) * φ₀)
    (hψ : ψ ∈ Set.Icc φ₀ Real.pi) :
    (arcLengthLaw m L).real
      {ω : Fin m → ℕ | (m : ℝ) - 3 * s ^ 2 ≤ ∑ i : Fin m, cosPos ((ω i : ℝ) * ψ)} ≤
        (11 / 12 : ℝ) ^ m := by
  have hL1 : 1 ≤ L := by linarith
  set A : Set ℕ := {ℓ : ℕ | 1 ≤ ℓ ∧ 1 - 3 * s ^ 2 ≤ cosPos ((ℓ : ℝ) * ψ)}
  set E : Set (Fin m → ℕ) :=
    {ω : Fin m → ℕ | (m : ℝ) - 3 * s ^ 2 ≤ ∑ i : Fin m, cosPos ((ω i : ℝ) * ψ)}
  set G₁ : Set (Fin m → ℕ) := {ω : Fin m → ℕ | ∀ i : Fin m, 1 ≤ ω i}
  have hsub : E ∩ G₁ ⊆ Set.univ.pi fun _ : Fin m ↦ A := by
    rintro ω ⟨hE, hG₁⟩ i -
    refine ⟨hG₁ i, ?_⟩
    by_contra! hlt
    have hE' : (m : ℝ) - 3 * s ^ 2 ≤ ∑ j : Fin m, cosPos ((ω j : ℝ) * ψ) := hE
    have hrest : ∑ j ∈ Finset.univ.erase i, cosPos ((ω j : ℝ) * ψ) ≤ (m : ℝ) - 1 := by
      have hcard : (Finset.univ.erase i).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hm1 : 1 ≤ m := Fin.pos i
      calc ∑ j ∈ Finset.univ.erase i, cosPos ((ω j : ℝ) * ψ)
          ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ cosPos_le_one _
        _ = ((m - 1 : ℕ) : ℝ) := by simp [hcard]
        _ = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
    have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ cosPos ((ω j : ℝ) * ψ))
      (Finset.mem_univ i)).symm
    linarith
  have hG₁_compl : (arcLengthLaw m L) G₁ᶜ = 0 := by
    have hae := ae_one_le_arcLengthLaw m hL1
    rwa [ae_iff] at hae
  have hE_le : (arcLengthLaw m L).real E ≤
      (arcLengthLaw m L).real (Set.univ.pi fun _ : Fin m ↦ A) := by
    have hcov : E ⊆ (E ∩ G₁) ∪ G₁ᶜ := fun ω hω ↦
      if h : ω ∈ G₁ then Or.inl ⟨hω, h⟩ else Or.inr h
    calc (arcLengthLaw m L).real E
        ≤ (arcLengthLaw m L).real ((E ∩ G₁) ∪ G₁ᶜ) := measureReal_mono hcov
      _ ≤ (arcLengthLaw m L).real (E ∩ G₁) + (arcLengthLaw m L).real G₁ᶜ :=
          measureReal_union_le _ _
      _ = (arcLengthLaw m L).real (E ∩ G₁) := by simp [Measure.real, hG₁_compl]
      _ ≤ (arcLengthLaw m L).real (Set.univ.pi fun _ : Fin m ↦ A) := measureReal_mono hsub
  have hpi : (arcLengthLaw m L).real (Set.univ.pi fun _ : Fin m ↦ A) =
      ((shiftedGeometricMeasure L).real A) ^ m := by
    rw [Measure.real, arcLengthLaw_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp [Measure.real]
  rw [hpi] at hE_le
  exact hE_le.trans (pow_le_pow_left₀ measureReal_nonneg
    (shiftedGeometricMeasure_real_cosPos_ge_le hL hs0 hs1 hφ₀_lb hψ) m)

private lemma arcLengthLaw_real_exists_gt_le (m : ℕ) {L u : ℝ} (hL : 8 ≤ L) (hu : 1 ≤ u) :
    (arcLengthLaw m L).real {ω : Fin m → ℕ | ¬ ∀ i : Fin m, (ω i : ℝ) ≤ L * u ^ 2} ≤
      (m : ℝ) * (2 * Real.exp (-u ^ 2)) := by
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  set B : ℝ := L * u ^ 2
  have hB_nn : 0 ≤ B := by positivity
  set r : ℕ := ⌊B⌋₊ + 1
  have hsingle (i : Fin m) :
      (arcLengthLaw m L).real {ω : Fin m → ℕ | B < (ω i : ℝ)} ≤ 2 * Real.exp (-u ^ 2) := by
    have hpre : {ω : Fin m → ℕ | B < (ω i : ℝ)} =
        (fun ω : Fin m → ℕ ↦ ω i) ⁻¹' {ℓ : ℕ | r ≤ ℓ} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, r, ← Nat.floor_lt hB_nn]; omega
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
      (hasLaw_coord_arcLengthLaw m L i).map_eq,
      shiftedGeometricMeasure_real_Ici hL1 r (by omega), Nat.add_sub_cancel]
    set q : ℝ := 1 - 1 / L
    have hinv_le : 1 / L ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hL
    have hq_ge : 1 / 2 ≤ q := by dsimp only [q]; linarith
    have hq_nn : 0 ≤ q := by linarith
    have hq_exp : q ≤ Real.exp (-(1 / L)) := by
      dsimp only [q]; linarith [Real.add_one_le_exp (-(1 / L))]
    have hpow_step : q ^ ⌊B⌋₊ ≤ 2 * q ^ (⌊B⌋₊ + 1) := by
      rw [pow_succ]
      have hnn : 0 ≤ q ^ ⌊B⌋₊ := pow_nonneg hq_nn _
      nlinarith
    have hpow_exp : q ^ (⌊B⌋₊ + 1) ≤ Real.exp (-u ^ 2) := by
      have h1 : q ^ (⌊B⌋₊ + 1) ≤ Real.exp (-((((⌊B⌋₊ + 1 : ℕ) : ℝ) / L))) := by
        calc q ^ (⌊B⌋₊ + 1) ≤ (Real.exp (-(1 / L))) ^ (⌊B⌋₊ + 1) :=
              pow_le_pow_left₀ hq_nn hq_exp _
          _ = Real.exp (-((((⌊B⌋₊ + 1 : ℕ) : ℝ) / L))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have hfl : B < ((⌊B⌋₊ + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one B
      have hdiv : u ^ 2 < ((⌊B⌋₊ + 1 : ℕ) : ℝ) / L := by
        have hBu : B / L = u ^ 2 := by dsimp only [B]; field_simp [hL_pos.ne']
        rw [← hBu]
        exact div_lt_div_of_pos_right hfl hL_pos
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    dsimp only [q] at hpow_step hpow_exp
    linarith
  have hunion_eq : {ω : Fin m → ℕ | ¬ ∀ i : Fin m, (ω i : ℝ) ≤ B} =
      ⋃ i : Fin m, {ω : Fin m → ℕ | B < (ω i : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion]
  rw [hunion_eq]
  calc (arcLengthLaw m L).real (⋃ i : Fin m, {ω : Fin m → ℕ | B < (ω i : ℝ)})
      ≤ ∑ i : Fin m, (arcLengthLaw m L).real {ω : Fin m → ℕ | B < (ω i : ℝ)} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin m, 2 * Real.exp (-u ^ 2) := Finset.sum_le_sum fun i _ ↦ hsingle i
    _ = (m : ℝ) * (2 * Real.exp (-u ^ 2)) := by simp

private lemma exists_grid_point_Icc {φ₀ δ φ : ℝ} (hφ₀_pos : 0 < φ₀) (hφ₀_pi : φ₀ ≤ Real.pi)
    (hδ : 0 < δ) (hφ : φ ∈ Set.Icc φ₀ Real.pi) :
    ∃ j : Fin (⌈Real.pi / δ⌉₊ + 1),
      min Real.pi (φ₀ + (j.val : ℝ) * δ) ∈ Set.Icc φ₀ Real.pi ∧
        |φ - min Real.pi (φ₀ + (j.val : ℝ) * δ)| ≤ δ := by
  set j₀ : ℕ := ⌊(φ - φ₀) / δ⌋₊
  have hsub_nn : 0 ≤ φ - φ₀ := sub_nonneg.mpr hφ.1
  have hsub_le_pi : φ - φ₀ ≤ Real.pi := by linarith [hφ.2]
  have hdiv_le : (φ - φ₀) / δ ≤ (⌈Real.pi / δ⌉₊ : ℝ) :=
    (div_le_div_of_nonneg_right hsub_le_pi hδ.le).trans (Nat.le_ceil _)
  have hj₀_lt : j₀ < ⌈Real.pi / δ⌉₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_le_of_le hdiv_le)
  refine ⟨⟨j₀, hj₀_lt⟩, ?_, ?_⟩
  · exact ⟨le_min hφ₀_pi (by linarith [mul_nonneg (Nat.cast_nonneg j₀) hδ.le]), min_le_left _ _⟩
  · have hfl_le : φ₀ + (j₀ : ℝ) * δ ≤ φ := by
      have h := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hsub_nn hδ.le))
      linarith
    have hfl_gt : φ < φ₀ + ((j₀ : ℝ) + 1) * δ := by
      have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((φ - φ₀) / δ))
      linarith
    have hmin_eq : min Real.pi (φ₀ + (j₀ : ℝ) * δ) = φ₀ + (j₀ : ℝ) * δ :=
      min_eq_right (hfl_le.trans hφ.2)
    rw [Fin.val_mk, hmin_eq, abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma exists_rpow_gt_of_pos {p : ℝ} (hp : 0 < p) (M : ℝ) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u ≥ U, M < u ^ p := by
  set B : ℝ := max M 1
  have hB1 : 1 ≤ B := le_max_right M 1
  set U : ℝ := B ^ (1 / p) + 1
  have hBp_ge : 1 ≤ B ^ (1 / p) := Real.one_le_rpow hB1 (by positivity)
  refine ⟨U, by linarith, fun u hu ↦ ?_⟩
  have hlt : B ^ (1 / p) < u := by dsimp only [U] at hu; linarith
  have hrpow : (B ^ (1 / p)) ^ p < u ^ p :=
    Real.rpow_lt_rpow (by linarith) hlt hp
  rw [← Real.rpow_mul (by linarith : 0 ≤ B), one_div_mul_cancel hp.ne', Real.rpow_one] at hrpow
  exact lt_of_le_of_lt (le_max_left M 1) hrpow

private lemma rpow_le_exp_mul_of_one_le {u P : ℝ} (hu : 1 ≤ u) (hP : 0 ≤ P) :
    u ^ P ≤ Real.exp (P * u) := by
  have hu_pos : 0 < u := by linarith
  have hlog_le : Real.log u ≤ u := by
    have hexp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    exact (Real.log_le_log hu_pos hexp).trans_eq (Real.log_exp u)
  rw [Real.rpow_def_of_pos hu_pos]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma empty_largeAngleRegion_of_neg {M_φ L : ℝ} {k : ℕ} {γ : ℝ} (hk : 2 ≤ k)
    (hL : L < 0) : largeAngleRegion M_φ L k γ = ∅ := by
  ext μ
  simp only [mem_largeAngleRegion_iff, mem_forbiddenRegion_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  rintro ⟨_, hnorm_le, hnorm_ge⟩ _
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hden_neg : L * Real.log (k : ℝ) ^ γ < 0 :=
    mul_neg_of_neg_of_pos hL (Real.rpow_pos_of_pos (Real.log_pos hk1) γ)
  have hinv_neg : 1 / (L * Real.log (k : ℝ) ^ γ) < 0 := div_neg_of_pos_of_neg zero_lt_one hden_neg
  linarith

private lemma prp_cosloss_block_of_pos {ρ_l ρ_u M_φ γ θ β : ℝ} (hρ_l : 0 < ρ_l)
    (hρ_lu : ρ_l < ρ_u) (hM_φ : 0 < M_φ) (hθ : 1 < θ) (hβ : 1 < β) :
    ∃ U₀ : ℝ, 1 ≤ U₀ ∧ ∀ k : ℕ, U₀ ≤ Real.log (k : ℝ) → ∀ L : ℝ, 0 < L →
      ρ_l < Real.log L / Real.log (k : ℝ) →
      Real.log L / Real.log (k : ℝ) < ρ_u →
      1 / 3 ≤ (arcLengthLaw ⌈Real.log (k : ℝ) ^ θ⌉₊ L).real
        {ω : Fin ⌈Real.log (k : ℝ) ^ θ⌉₊ → ℕ |
          sSup ((fun μ : ℂ ↦
            ∑ i : Fin ⌈Real.log (k : ℝ) ^ θ⌉₊, cosPos ((ω i : ℝ) * Complex.arg μ)) ''
            largeAngleRegion M_φ L k γ) <
            (⌈Real.log (k : ℝ) ^ θ⌉₊ : ℝ) - (Real.log (k : ℝ) ^ (-β)) ^ 2} := by
  have hρ_u : 0 < ρ_u := hρ_l.trans hρ_lu
  obtain ⟨U₁, hU₁1, hU₁⟩ := exists_rpow_gt_of_pos (by linarith : 0 < β) 32
  obtain ⟨U₂, _, hU₂⟩ := exists_rpow_gt_of_pos (sub_pos.mpr hβ) (8 * M_φ)
  set A_exp : ℝ := ρ_u + θ + 2 + 2 * β
  obtain ⟨U₃, _, hU₃⟩ := exists_rpow_gt_of_pos (sub_pos.mpr hθ) (12 * (A_exp + 1))
  set U₀ : ℝ := max (max U₁ U₂)
    (max (max U₃ (Real.log 8 / ρ_l + 1)) (max (1 / (8 * M_φ) + 1) (max (θ + 1) 29)))
  refine ⟨U₀, le_trans hU₁1 ((le_max_left _ _).trans (le_max_left _ _)),
    fun k hu L hL_pos hL_lo hL_hi ↦ ?_⟩
  set u : ℝ := Real.log (k : ℝ)
  have hu_ge_U₁ : U₁ ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have hu_ge_U₂ : U₂ ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have hu_ge_U₃ : U₃ ≤ u :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hu
  have hu_ge_L8 : Real.log 8 / ρ_l + 1 ≤ u :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hu
  have hu_ge_M : 1 / (8 * M_φ) + 1 ≤ u :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hu
  have hu_ge_θ1 : θ + 1 ≤ u :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hu
  have hu_ge_29 : 29 ≤ u :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hu
  have hu1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hk_pos : 0 < (k : ℝ) := by
    by_contra! hk0
    have hk_eq0 : (k : ℝ) = 0 := le_antisymm hk0 (Nat.cast_nonneg k)
    have hlog0 : u = 0 := by dsimp only [u]; rw [hk_eq0, Real.log_zero]
    linarith
  -- Deduce `8 ≤ L` and `L < k ^ ρ_u`.
  have hL_ge8 : 8 ≤ L := by
    have hlogL : Real.log 8 < Real.log L := by
      have h1 : Real.log 8 < ρ_l * u := by
        have := (div_lt_iff₀ hρ_l).mp (show Real.log 8 / ρ_l < u by linarith)
        linarith
      exact h1.trans ((lt_div_iff₀ hu_pos).mp hL_lo)
    exact (Real.log_lt_log_iff (by norm_num) hL_pos).mp hlogL |>.le
  have hL_lt_ku : L < (k : ℝ) ^ ρ_u := by
    have hlogL : Real.log L < ρ_u * u := (div_lt_iff₀ hu_pos).mp hL_hi
    rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    exact (Real.exp_log hL_pos) ▸ Real.exp_lt_exp.mpr hlogL
  -- Parameters `m`, `s = σ_k`, `φ₀`.
  set m : ℕ := ⌈u ^ θ⌉₊
  set s : ℝ := u ^ (-β)
  set φ₀ : ℝ := Real.pi / (M_φ * L * u)
  have huθ_ge1 : 1 ≤ u ^ θ := Real.one_le_rpow hu1 (by linarith)
  have hm_ge1 : 1 ≤ m := Nat.cast_le.mp
    (show ((1 : ℕ) : ℝ) ≤ (m : ℝ) by push_cast; exact huθ_ge1.trans (Nat.le_ceil _))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
  have hm_le : (m : ℝ) ≤ 2 * u ^ θ := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ u ^ θ)
    linarith
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hu_pos (-β)
  have hs_le : s ≤ 1 / 32 := by
    have h32 : 32 < u ^ β := hU₁ u hu_ge_U₁
    rw [show s = (u ^ β)⁻¹ from Real.rpow_neg hu_pos.le β, one_div]
    exact (inv_anti₀ (by norm_num) h32.le)
  have hφ₀_pos : 0 < φ₀ := by dsimp only [φ₀]; positivity
  have hφ₀_pi : φ₀ ≤ Real.pi := by
    dsimp only [φ₀]
    refine div_le_self Real.pi_pos.le ?_
    have h1 : 1 / (8 * M_φ) < u := by linarith
    have h2 : 1 < 8 * M_φ * u := by
      have := (div_lt_iff₀ (by positivity : 0 < 8 * M_φ)).mp h1; linarith
    nlinarith
  have hφ₀_lb : 2 * Real.pi * s < (L / 4) * φ₀ := by
    have h8M : 8 * M_φ < u ^ (β - 1) := hU₂ u hu_ge_U₂
    have hprod : 8 * M_φ * u * s < 1 := by
      have heq : u * s = u ^ (1 - β) := by
        calc u * s = u ^ (1 : ℝ) * u ^ (-β) := by rw [Real.rpow_one]
          _ = u ^ (1 - β) := by rw [← Real.rpow_add hu_pos]; ring_nf
      rw [mul_assoc (8 * M_φ) u s, heq, show 1 - β = -(β - 1) by ring, Real.rpow_neg hu_pos.le]
      have hpos_r : 0 < u ^ (β - 1) := Real.rpow_pos_of_pos hu_pos (β - 1)
      calc 8 * M_φ * (u ^ (β - 1))⁻¹ < u ^ (β - 1) * (u ^ (β - 1))⁻¹ :=
            mul_lt_mul_of_pos_right h8M (inv_pos.mpr hpos_r)
        _ = 1 := mul_inv_cancel₀ hpos_r.ne'
    have hRHS : (L / 4) * φ₀ = Real.pi / (4 * M_φ * u) := by
      dsimp only [φ₀]; field_simp [hM_φ.ne', hL_pos.ne', hu_pos.ne']
    rw [hRHS, lt_div_iff₀ (by positivity : 0 < 4 * M_φ * u)]
    have hmul := mul_lt_mul_of_pos_left hprod Real.pi_pos
    linarith
  -- Construct `δ`-net on `[φ₀, π]` and good event `G_good`.
  set B : ℝ := L * u ^ 2
  have hB_pos : 0 < B := by positivity
  set δ : ℝ := s ^ 2 / ((m : ℝ) * B)
  have hδ_pos : 0 < δ := by positivity
  set N : ℕ := ⌈Real.pi / δ⌉₊ + 1
  set ψ : Fin N → ℝ := fun j ↦ min Real.pi (φ₀ + (j.val : ℝ) * δ)
  set Target : Set (Fin m → ℕ) :=
    {ω : Fin m → ℕ |
      sSup ((fun μ : ℂ ↦ ∑ i : Fin m, cosPos ((ω i : ℝ) * Complex.arg μ)) ''
        largeAngleRegion M_φ L k γ) < (m : ℝ) - s ^ 2}
  set BadLen : Set (Fin m → ℕ) := {ω : Fin m → ℕ | ¬ ∀ i : Fin m, (ω i : ℝ) ≤ B}
  set BadGrid : Fin N → Set (Fin m → ℕ) := fun j ↦
    {ω : Fin m → ℕ | (m : ℝ) - 3 * s ^ 2 ≤ ∑ i : Fin m, cosPos ((ω i : ℝ) * ψ j)}
  -- Pointwise inclusion `Targetᶜ ⊆ BadLen ∪ ⋃ j, BadGrid j`.
  have hcompl_sub : Targetᶜ ⊆ BadLen ∪ ⋃ j : Fin N, BadGrid j := by
    intro ω hω
    by_cases hlen : ω ∈ BadLen
    · exact Or.inl hlen
    · refine Or.inr ?_
      rw [Set.mem_iUnion]
      by_contra! hall
      have hlen_ok : ∀ i : Fin m, (ω i : ℝ) ≤ B := by
        simpa [BadLen] using hlen
      have hω_good : ω ∈ Target := by
        simp only [Target, Set.mem_ofPred_eq]
        set S : Set ℝ := (fun μ : ℂ ↦ ∑ i : Fin m, cosPos ((ω i : ℝ) * Complex.arg μ)) ''
          largeAngleRegion M_φ L k γ
        rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
        · rw [hS_emp, Real.sSup_empty]
          have hs2 : s ^ 2 < 1 := by nlinarith
          have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
          linarith
        · have hS_le : sSup S ≤ (m : ℝ) - 2 * s ^ 2 := by
            refine csSup_le hS_ne ?_
            rintro _ ⟨μ, hμ, rfl⟩
            have hφ_mem : |Complex.arg μ| ∈ Set.Icc φ₀ Real.pi :=
              ⟨(mem_largeAngleRegion_iff.mp hμ).2.le, Complex.abs_arg_le_pi μ⟩
            obtain ⟨j, _, hj_dist⟩ := exists_grid_point_Icc hφ₀_pos hφ₀_pi hδ_pos hφ_mem
            have hj_not : ¬ ((m : ℝ) - 3 * s ^ 2 ≤ ∑ i : Fin m, cosPos ((ω i : ℝ) * ψ j)) :=
              hall j
            have hj_lt : ∑ i : Fin m, cosPos ((ω i : ℝ) * ψ j) < (m : ℝ) - 3 * s ^ 2 :=
              lt_of_not_ge hj_not
            have hdiff_sum : ∑ i : Fin m, cosPos ((ω i : ℝ) * Complex.arg μ) -
                ∑ i : Fin m, cosPos ((ω i : ℝ) * ψ j) ≤ s ^ 2 := by
              rw [← Finset.sum_sub_distrib]
              calc ∑ i : Fin m, (cosPos ((ω i : ℝ) * Complex.arg μ) - cosPos ((ω i : ℝ) * ψ j))
                  ≤ ∑ i : Fin m, ((ω i : ℝ) * |(|Complex.arg μ| - ψ j)|) := by
                    refine Finset.sum_le_sum fun i _ ↦ ?_
                    rw [cosPos_mul_arg_eq_abs]
                    calc cosPos ((ω i : ℝ) * |Complex.arg μ|) - cosPos ((ω i : ℝ) * ψ j)
                        ≤ |cosPos ((ω i : ℝ) * |Complex.arg μ|) - cosPos ((ω i : ℝ) * ψ j)| :=
                          le_abs_self _
                      _ ≤ |(ω i : ℝ) * |Complex.arg μ| - (ω i : ℝ) * ψ j| :=
                          abs_cosPos_sub_cosPos_le _ _
                      _ = (ω i : ℝ) * |(|Complex.arg μ| - ψ j)| := by
                          rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                _ ≤ ∑ _i : Fin m, (B * δ) := Finset.sum_le_sum fun i _ ↦
                    mul_le_mul (hlen_ok i) hj_dist (abs_nonneg _) hB_pos.le
                _ = (m : ℝ) * (B * δ) := by simp
                _ = s ^ 2 := by dsimp only [δ]; field_simp [hm_pos.ne', hB_pos.ne']
            linarith
          have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
          linarith
      exact hω hω_good
  -- Bound `P(BadLen) ≤ 1 / 3`.
  have hBadLen_prob : (arcLengthLaw m L).real BadLen ≤ 1 / 3 := by
    have h1 := arcLengthLaw_real_exists_gt_le m hL_ge8 hu1
    have hm_exp : (m : ℝ) ≤ 2 * Real.exp (θ * u) :=
      hm_le.trans (mul_le_mul_of_nonneg_left (rpow_le_exp_mul_of_one_le hu1 (by linarith))
        (by norm_num))
    have hprod : (m : ℝ) * (2 * Real.exp (-u ^ 2)) ≤ 4 * Real.exp (-11) := by
      calc (m : ℝ) * (2 * Real.exp (-u ^ 2))
          ≤ (2 * Real.exp (θ * u)) * (2 * Real.exp (-u ^ 2)) :=
            mul_le_mul_of_nonneg_right hm_exp (by positivity)
        _ = 4 * Real.exp (u * (θ - u)) := by
            rw [show (2 * Real.exp (θ * u)) * (2 * Real.exp (-u ^ 2)) =
              4 * (Real.exp (θ * u) * Real.exp (-u ^ 2)) by ring, ← Real.exp_add]
            congr 2; ring
        _ ≤ 4 * Real.exp (-11) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hθu : θ - u ≤ -1 := by linarith
            have hmul := mul_le_mul_of_nonneg_left hθu hu_pos.le
            linarith
    have hexp11 : 4 * Real.exp (-11) ≤ 1 / 3 := by
      rw [Real.exp_neg]
      have h12 : (12 : ℝ) ≤ Real.exp 11 := by linarith [Real.add_one_le_exp (11 : ℝ)]
      have hinv : (Real.exp 11)⁻¹ ≤ (12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h12
      linarith
    exact h1.trans (hprod.trans hexp11)
  -- Bound `P(⋃ j, BadGrid j) ≤ 1 / 3`.
  have hBadGrid_prob : (arcLengthLaw m L).real (⋃ j : Fin N, BadGrid j) ≤ 1 / 3 := by
    have hpsi_mem (j : Fin N) : ψ j ∈ Set.Icc φ₀ Real.pi :=
      ⟨le_min hφ₀_pi (by linarith [mul_nonneg (Nat.cast_nonneg j.val) hδ_pos.le]),
        min_le_left _ _⟩
    have hunion : (arcLengthLaw m L).real (⋃ j : Fin N, BadGrid j) ≤
        (N : ℝ) * (11 / 12 : ℝ) ^ m := by
      calc (arcLengthLaw m L).real (⋃ j : Fin N, BadGrid j)
          ≤ ∑ j : Fin N, (arcLengthLaw m L).real (BadGrid j) :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _j : Fin N, (11 / 12 : ℝ) ^ m := Finset.sum_le_sum fun j _ ↦
            arcLengthLaw_real_sum_cosPos_ge_le hL_ge8 hs_pos.le hs_le hφ₀_lb (hpsi_mem j)
        _ = (N : ℝ) * (11 / 12 : ℝ) ^ m := by simp
    -- Bound `(N : ℝ) ≤ 10 * Real.exp (A_exp * u)`.
    have hN_le : (N : ℝ) ≤ 10 * Real.exp (A_exp * u) := by
      have hceil : (N : ℝ) ≤ Real.pi / δ + 2 := by
        dsimp only [N]
        rw [Nat.cast_add, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.pi / δ)]
      have hpi_δ : Real.pi / δ = Real.pi * (m : ℝ) * L * u ^ (2 + 2 * β) := by
        dsimp only [δ, B, s]
        have hs2_inv : (u ^ (-β)) ^ 2 = (u ^ (2 * β))⁻¹ := by
          rw [← Real.rpow_natCast (u ^ (-β)) 2, ← Real.rpow_mul hu_pos.le,
            show -β * ((2 : ℕ) : ℝ) = -(2 * β) by push_cast; ring, Real.rpow_neg hu_pos.le]
        have hu_add : u ^ 2 * u ^ (2 * β) = u ^ (2 + 2 * β) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]; push_cast; rfl
        have hu2b_ne : u ^ (2 * β) ≠ 0 := (Real.rpow_pos_of_pos hu_pos (2 * β)).ne'
        rw [hs2_inv, ← hu_add]
        field_simp [hu2b_ne]
      have hku_exp : (k : ℝ) ^ ρ_u = Real.exp (ρ_u * u) := by
        rw [Real.rpow_def_of_pos hk_pos, mul_comm]
      have hku_ge1 : 1 ≤ (k : ℝ) ^ ρ_u := by
        rw [hku_exp]; exact Real.one_le_exp (by positivity)
      have hm_exp : (m : ℝ) ≤ 2 * Real.exp (θ * u) :=
        hm_le.trans (mul_le_mul_of_nonneg_left (rpow_le_exp_mul_of_one_le hu1 (by linarith))
          (by norm_num))
      have hu_exp : u ^ (2 + 2 * β) ≤ Real.exp ((2 + 2 * β) * u) :=
        rpow_le_exp_mul_of_one_le hu1 (by linarith)
      have hterm : Real.pi / δ ≤ 8 * Real.exp (A_exp * u) := by
        rw [hpi_δ]
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        calc Real.pi * (m : ℝ) * L * u ^ (2 + 2 * β)
            ≤ 4 * (2 * Real.exp (θ * u)) * Real.exp (ρ_u * u) * Real.exp ((2 + 2 * β) * u) := by
              have h1 : Real.pi * (m : ℝ) ≤ 4 * (2 * Real.exp (θ * u)) :=
                mul_le_mul hpi4 hm_exp (Nat.cast_nonneg m) (by norm_num)
              have h2 : Real.pi * (m : ℝ) * L ≤
                  4 * (2 * Real.exp (θ * u)) * Real.exp (ρ_u * u) :=
                mul_le_mul h1 (hL_lt_ku.le.trans_eq hku_exp) hL_pos.le (by positivity)
              exact mul_le_mul h2 hu_exp (by positivity) (by positivity)
          _ = 8 * Real.exp (A_exp * u) := by
              rw [show 4 * (2 * Real.exp (θ * u)) * Real.exp (ρ_u * u) *
                  Real.exp ((2 + 2 * β) * u) =
                8 * (Real.exp (θ * u) * Real.exp (ρ_u * u) * Real.exp ((2 + 2 * β) * u)) by ring,
                ← Real.exp_add, ← Real.exp_add]
              congr 2; dsimp only [A_exp]; ring
      have hexp_ge1 : 1 ≤ Real.exp (A_exp * u) :=
        Real.one_le_exp (mul_nonneg (by dsimp only [A_exp]; linarith) hu_pos.le)
      linarith [hku_ge1]
    -- Bound `(11 / 12) ^ m ≤ Real.exp (- u ^ θ / 12)`.
    have hpow_11_12 : (11 / 12 : ℝ) ^ m ≤ Real.exp (-u ^ θ / 12) := by
      have hbase : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]
      calc (11 / 12 : ℝ) ^ m ≤ (Real.exp (-(1 / 12 : ℝ))) ^ m :=
            pow_le_pow_left₀ (by norm_num) hbase m
        _ = Real.exp (-(m : ℝ) / 12) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-u ^ θ / 12) := by
            refine Real.exp_le_exp.mpr ?_
            have hm_ge : u ^ θ ≤ (m : ℝ) := Nat.le_ceil _
            linarith
    have hprod_le : (N : ℝ) * (11 / 12 : ℝ) ^ m ≤ 10 * Real.exp (-29) := by
      calc (N : ℝ) * (11 / 12 : ℝ) ^ m
          ≤ (10 * Real.exp (A_exp * u)) * Real.exp (-u ^ θ / 12) :=
            mul_le_mul hN_le hpow_11_12 (by positivity) (by positivity)
        _ = 10 * Real.exp (u * (A_exp - u ^ (θ - 1) / 12)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            have huθ_split : u ^ θ = u * u ^ (θ - 1) := by
              conv_lhs => rw [show θ = 1 + (θ - 1) by ring, Real.rpow_add hu_pos, Real.rpow_one]
            rw [huθ_split]; ring
        _ ≤ 10 * Real.exp (-29) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hA : 12 * (A_exp + 1) < u ^ (θ - 1) := hU₃ u hu_ge_U₃
            have hdiff : A_exp - u ^ (θ - 1) / 12 ≤ -1 := by linarith
            have hmul := mul_le_mul_of_nonneg_left hdiff hu_pos.le
            linarith
    have hexp29 : 10 * Real.exp (-29) ≤ 1 / 3 := by
      rw [Real.exp_neg]
      have h30 : (30 : ℝ) ≤ Real.exp 29 := by linarith [Real.add_one_le_exp (29 : ℝ)]
      have hinv : (Real.exp 29)⁻¹ ≤ (30 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h30
      linarith
    exact hunion.trans (hprod_le.trans hexp29)
  -- Combine via complement probability.
  have hcompl_prob : (arcLengthLaw m L).real Targetᶜ ≤ 2 / 3 := by
    calc (arcLengthLaw m L).real Targetᶜ
        ≤ (arcLengthLaw m L).real (BadLen ∪ ⋃ j : Fin N, BadGrid j) :=
          measureReal_mono hcompl_sub
      _ ≤ (arcLengthLaw m L).real BadLen + (arcLengthLaw m L).real (⋃ j : Fin N, BadGrid j) :=
          measureReal_union_le _ _
      _ ≤ 1 / 3 + 1 / 3 := add_le_add hBadLen_prob hBadGrid_prob
      _ = 2 / 3 := by norm_num
  have hprob_eq : (arcLengthLaw m L).real Target = 1 - (arcLengthLaw m L).real Targetᶜ := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; ring
  linarith

private lemma exists_k0_log_and_poly_ceil_le (U : ℝ) (θ : ℝ) (hθ : 1 < θ) (C_mul : ℕ)
    (hC : 1 ≤ C_mul) :
    ∃ k₀ : ℕ, 3 ≤ k₀ ∧ ∀ k ≥ k₀,
      U ≤ Real.log (k : ℝ) ∧ C_mul * ⌈Real.log (k : ℝ) ^ θ⌉₊ ≤ k := by
  set n : ℕ := ⌈θ⌉₊ + 1
  set U' : ℝ := max (max U 1) (2 * (C_mul : ℝ) * (n.factorial : ℝ))
  have hU'1 : 1 ≤ U' := (le_max_right U 1).trans (le_max_left _ _)
  set k₀ : ℕ := max 3 (⌈Real.exp U'⌉₊ + 1)
  refine ⟨k₀, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk_gt : Real.exp U' < (k : ℝ) := by
    have h1 : ⌈Real.exp U'⌉₊ + 1 ≤ k := (le_max_right _ _).trans hk
    have h2 : Real.exp U' ≤ (⌈Real.exp U'⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈Real.exp U'⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    linarith
  have hk_pos : 0 < (k : ℝ) := lt_trans (Real.exp_pos U') hk_gt
  set u : ℝ := Real.log (k : ℝ)
  have hu_ge : U' ≤ u := by
    have := Real.log_le_log (Real.exp_pos U') hk_gt.le
    rwa [Real.log_exp] at this
  have hu1 : 1 ≤ u := hU'1.trans hu_ge
  refine ⟨((le_max_left U 1).trans (le_max_left _ _)).trans hu_ge, ?_⟩
  suffices hreal : ((C_mul * ⌈u ^ θ⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) from Nat.cast_le.mp hreal
  rw [Nat.cast_mul]
  have hceil : (⌈u ^ θ⌉₊ : ℝ) ≤ 2 * u ^ θ := by
    have hge1 : 1 ≤ u ^ θ := Real.one_le_rpow hu1 (by linarith)
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ u ^ θ)]
  have hθ_le : θ ≤ ((n - 1 : ℕ) : ℝ) := by
    dsimp only [n]; rw [Nat.add_sub_cancel]; exact Nat.le_ceil θ
  have hrpow_le : u ^ θ ≤ u ^ (n - 1) := by
    rw [← Real.rpow_natCast u (n - 1)]
    exact Real.rpow_le_rpow_of_exponent_le hu1 hθ_le
  have hu_ge_fac : 2 * (C_mul : ℝ) * (n.factorial : ℝ) ≤ u :=
    (le_max_right _ _).trans hu_ge
  have hpow_n : u ^ n = u * u ^ (n - 1) := by
    conv_lhs => rw [show n = 1 + (n - 1) by dsimp only [n]; omega, pow_add, pow_one]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hstep : (C_mul : ℝ) * (2 * u ^ (n - 1)) ≤ u ^ n / (n.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, hpow_n]
    have hnn : 0 ≤ u ^ (n - 1) := pow_nonneg (by linarith) _
    have hmul := mul_le_mul_of_nonneg_right hu_ge_fac hnn
    linarith
  have hexp_bound : u ^ n / (n.factorial : ℝ) ≤ (k : ℝ) := by
    calc u ^ n / (n.factorial : ℝ) ≤ Real.exp u :=
          Real.pow_div_factorial_le_exp u (by linarith) n
      _ = (k : ℝ) := Real.exp_log hk_pos
  have hC_pos : 0 < (C_mul : ℝ) := by exact_mod_cast hC
  calc (C_mul : ℝ) * (⌈u ^ θ⌉₊ : ℝ)
      ≤ (C_mul : ℝ) * (2 * u ^ θ) := mul_le_mul_of_nonneg_left hceil hC_pos.le
    _ ≤ (C_mul : ℝ) * (2 * u ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
    _ ≤ (k : ℝ) := hstep.trans hexp_bound

/-- Uniform block-level positive-part cosine loss bound: for fixed $0 < \rho_l < \rho_u$,
$M_\varphi > 0$, $\gamma \in \mathbb{R}$, and $\theta, \beta > 1$, for all sufficiently large $k$
and all $L$ satisfying $\rho_l < \log L / \log k < \rho_u$, with probability at least $1/3$ under
`arcLengthLaw ⌈Real.log (k : ℝ) ^ θ⌉₊ L`, the supremum over $\mu \in \mathcal{U}_\gamma$ of
$\sum_{i=1}^{m_k} \cos^+(L_i \arg \mu)$ is strictly less than $m_k - \sigma_k^2$. -/
theorem prp_cosloss_block {ρ_l ρ_u M_φ γ θ β : ℝ} (hρ_l : 0 < ρ_l) (hρ_lu : ρ_l < ρ_u)
    (hM_φ : 0 < M_φ) (hθ : 1 < θ) (hβ : 1 < β) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ L : ℝ,
      ρ_l < Real.log L / Real.log (k : ℝ) →
      Real.log L / Real.log (k : ℝ) < ρ_u →
      1 / 3 ≤ (arcLengthLaw ⌈Real.log (k : ℝ) ^ θ⌉₊ L).real
        {ω : Fin ⌈Real.log (k : ℝ) ^ θ⌉₊ → ℕ |
          sSup ((fun μ : ℂ ↦
            ∑ i : Fin ⌈Real.log (k : ℝ) ^ θ⌉₊, cosPos ((ω i : ℝ) * Complex.arg μ)) ''
            largeAngleRegion M_φ L k γ) <
            (⌈Real.log (k : ℝ) ^ θ⌉₊ : ℝ) - (Real.log (k : ℝ) ^ (-β)) ^ 2} := by
  obtain ⟨U₀, hU₀1, hcore⟩ := prp_cosloss_block_of_pos (γ := γ) hρ_l hρ_lu hM_φ hθ hβ
  obtain ⟨U₁, _, hU₁⟩ := exists_rpow_gt_of_pos (by linarith : 0 < β) 2
  obtain ⟨k₀, hk₀3, hk₀_prop⟩ :=
    exists_k0_log_and_poly_ceil_le (max U₀ U₁) θ hθ 1 le_rfl
  refine ⟨k₀, fun k hk L hL_lo hL_hi ↦ ?_⟩
  have hlog_ge := (hk₀_prop k hk).1
  have hu_U₀ : U₀ ≤ Real.log (k : ℝ) := (le_max_left _ _).trans hlog_ge
  have hu_U₁ : U₁ ≤ Real.log (k : ℝ) := (le_max_right _ _).trans hlog_ge
  have hu1 : 1 ≤ Real.log (k : ℝ) := hU₀1.trans hu_U₀
  rcases lt_trichotomy L 0 with hL_neg | rfl | hL_pos
  · -- When `L < 0`, `largeAngleRegion M_φ L k γ = ∅`, so `sSup ∅ = 0 < m_k - σ_k^2`.
    rw [empty_largeAngleRegion_of_neg (by omega : 2 ≤ k) hL_neg]
    simp only [Set.image_empty, Real.sSup_empty]
    have hm1 : (1 : ℝ) ≤ (⌈Real.log (k : ℝ) ^ θ⌉₊ : ℝ) :=
      (Real.one_le_rpow hu1 (by linarith)).trans (Nat.le_ceil _)
    have hs_half : Real.log (k : ℝ) ^ (-β) ≤ 1 / 2 := by
      have h2 : 2 < Real.log (k : ℝ) ^ β := hU₁ _ hu_U₁
      rw [Real.rpow_neg (by linarith), one_div]
      exact inv_anti₀ (by norm_num) h2.le
    have hs_nn : 0 ≤ Real.log (k : ℝ) ^ (-β) := Real.rpow_nonneg (by linarith) _
    have hgt0 : (0 : ℝ) < (⌈Real.log (k : ℝ) ^ θ⌉₊ : ℝ) - (Real.log (k : ℝ) ^ (-β)) ^ 2 := by
      nlinarith
    have hset : {ω : Fin ⌈Real.log (k : ℝ) ^ θ⌉₊ → ℕ |
        (0 : ℝ) < (⌈Real.log (k : ℝ) ^ θ⌉₊ : ℝ) - (Real.log (k : ℝ) ^ (-β)) ^ 2} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ hgt0
    rw [hset, probReal_univ]
    norm_num
  · -- `L = 0` contradicts `0 < ρ_l < log 0 / log k = 0`.
    rw [Real.log_zero, zero_div] at hL_lo
    linarith
  · exact hcore k hu_U₀ L hL_pos hL_lo hL_hi

/-- Positive-part cosine loss bound on `arcLengthLaw k L` summing the first
$m_k = \lceil \log^\theta k \rceil$ coordinates embedded into $\mathrm{Fin}\,k$. -/
theorem prp_cosloss {ρ_l ρ_u M_φ γ θ β : ℝ} (hρ_l : 0 < ρ_l) (hρ_lu : ρ_l < ρ_u)
    (hM_φ : 0 < M_φ) (hθ : 1 < θ) (hβ : 1 < β) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ hm : ⌈Real.log (k : ℝ) ^ θ⌉₊ ≤ k, ∀ L : ℝ,
      ρ_l < Real.log L / Real.log (k : ℝ) →
      Real.log L / Real.log (k : ℝ) < ρ_u →
      1 / 3 ≤ (arcLengthLaw k L).real
        {ω : Fin k → ℕ |
          sSup ((fun μ : ℂ ↦
            ∑ i : Fin ⌈Real.log (k : ℝ) ^ θ⌉₊,
              cosPos ((ω ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : ℝ) * Complex.arg μ)) ''
            largeAngleRegion M_φ L k γ) <
            (⌈Real.log (k : ℝ) ^ θ⌉₊ : ℝ) - (Real.log (k : ℝ) ^ (-β)) ^ 2} := by
  obtain ⟨k₁, hk₁⟩ := prp_cosloss_block (γ := γ) hρ_l hρ_lu hM_φ hθ hβ
  obtain ⟨k₂, _, hk₂⟩ := exists_k0_log_and_poly_ceil_le 1 θ hθ 1 le_rfl
  refine ⟨max k₁ k₂, fun k hk ↦ ?_⟩
  have hm : ⌈Real.log (k : ℝ) ^ θ⌉₊ ≤ k := by
    simpa using (hk₂ k ((le_max_right _ _).trans hk)).2
  refine ⟨hm, fun L hL_lo hL_hi ↦ ?_⟩
  set m : ℕ := ⌈Real.log (k : ℝ) ^ θ⌉₊
  set proj : (Fin k → ℕ) → (Fin m → ℕ) := fun ω i ↦ ω (Fin.castLE hm i)
  have hmap : (arcLengthLaw k L).map proj = arcLengthLaw m L := by
    rw [arcLengthLaw_def, arcLengthLaw_def]
    exact map_precomp_pi (shiftedGeometricMeasure L) (Fin.castLE_injective hm)
  set G : Set (Fin m → ℕ) :=
    {u : Fin m → ℕ |
      sSup ((fun μ : ℂ ↦ ∑ i : Fin m, cosPos ((u i : ℝ) * Complex.arg μ)) ''
        largeAngleRegion M_φ L k γ) <
        (m : ℝ) - (Real.log (k : ℝ) ^ (-β)) ^ 2}
  have heq : (arcLengthLaw k L).real (proj ⁻¹' G) = (arcLengthLaw m L).real G := by
    rw [← hmap, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  simpa only [proj, Fin.castLE, G, Set.preimage_ofPred_eq] using
    (hk₁ k ((le_max_left _ _).trans hk) L hL_lo hL_hi).trans_eq heq.symm

/-- Filter-indexed variant of `prp_cosloss` on `arcLengthLaw k L` summing over
$\{i \in \mathrm{Fin}\,k : i < \lceil \log^\theta k \rceil\}$. -/
theorem prp_cosloss_filter {ρ_l ρ_u M_φ γ θ β : ℝ} (hρ_l : 0 < ρ_l) (hρ_lu : ρ_l < ρ_u)
    (hM_φ : 0 < M_φ) (hθ : 1 < θ) (hβ : 1 < β) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ L : ℝ,
      ρ_l < Real.log L / Real.log (k : ℝ) →
      Real.log L / Real.log (k : ℝ) < ρ_u →
      1 / 3 ≤ (arcLengthLaw k L).real
        {ω : Fin k → ℕ |
          sSup ((fun μ : ℂ ↦
            ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < ⌈Real.log (k : ℝ) ^ θ⌉₊),
              cosPos ((ω i : ℝ) * Complex.arg μ)) ''
            largeAngleRegion M_φ L k γ) <
            (⌈Real.log (k : ℝ) ^ θ⌉₊ : ℝ) - (Real.log (k : ℝ) ^ (-β)) ^ 2} := by
  obtain ⟨k₀, hk₀⟩ := prp_cosloss (γ := γ) hρ_l hρ_lu hM_φ hθ hβ
  refine ⟨k₀, fun k hk L hL_lo hL_hi ↦ ?_⟩
  obtain ⟨hm, hprob⟩ := hk₀ k hk
  have hsum_eq (ω : Fin k → ℕ) (μ : ℂ) :
      (∑ i : Fin ⌈Real.log (k : ℝ) ^ θ⌉₊,
        cosPos ((ω ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : ℝ) * Complex.arg μ)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < ⌈Real.log (k : ℝ) ^ θ⌉₊),
        cosPos ((ω j : ℝ) * Complex.arg μ) := by
    refine Finset.sum_bij (fun i _ ↦ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  simpa only [hsum_eq] using hprob L hL_lo hL_hi

/-- Sequential parallel-divergence formulation of `prp_cosloss`: as $k_n, L_n \to \infty$ with
$\rho_l < \log L_n / \log k_n < \rho_u$ eventually, the positive-part cosine loss event on the
first $m_{k_n} = \lceil \log^\theta k_n \rceil$ coordinates holds with probability at least $1/3$
eventually. -/
theorem prp_cosloss_seq {ρ_l ρ_u M_φ γ θ β : ℝ} (hρ_l : 0 < ρ_l) (hρ_lu : ρ_l < ρ_u)
    (hM_φ : 0 < M_φ) (hθ : 1 < θ) (hβ : 1 < β) {k : ℕ → ℕ} {L : ℕ → ℝ}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
    (hratio : ∀ᶠ n in Filter.atTop,
      ρ_l < Real.log (L n) / Real.log (k n : ℝ) ∧
        Real.log (L n) / Real.log (k n : ℝ) < ρ_u) :
    ∀ᶠ n in Filter.atTop, ∃ hm : ⌈Real.log (k n : ℝ) ^ θ⌉₊ ≤ k n,
      1 / 3 ≤ (arcLengthLaw (k n) (L n)).real
        {ω : Fin (k n) → ℕ |
          sSup ((fun μ : ℂ ↦
            ∑ i : Fin ⌈Real.log (k n : ℝ) ^ θ⌉₊,
              cosPos ((ω ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : ℝ) * Complex.arg μ)) ''
            largeAngleRegion M_φ (L n) (k n) γ) <
            (⌈Real.log (k n : ℝ) ^ θ⌉₊ : ℝ) - (Real.log (k n : ℝ) ^ (-β)) ^ 2} := by
  obtain ⟨U₀, _, hcore⟩ := prp_cosloss_block_of_pos (γ := γ) hρ_l hρ_lu hM_φ hθ hβ
  obtain ⟨k₀, _, hk₀⟩ := exists_k0_log_and_poly_ceil_le U₀ θ hθ 1 le_rfl
  filter_upwards [hk.eventually_ge_atTop k₀, hL.eventually_gt_atTop 0, hratio] with n hkn hLn hr
  have hm : ⌈Real.log (k n : ℝ) ^ θ⌉₊ ≤ k n := by simpa using (hk₀ (k n) hkn).2
  refine ⟨hm, ?_⟩
  set m : ℕ := ⌈Real.log (k n : ℝ) ^ θ⌉₊
  set proj : (Fin (k n) → ℕ) → (Fin m → ℕ) := fun ω i ↦ ω (Fin.castLE hm i)
  have hmap : (arcLengthLaw (k n) (L n)).map proj = arcLengthLaw m (L n) := by
    rw [arcLengthLaw_def, arcLengthLaw_def]
    exact map_precomp_pi (shiftedGeometricMeasure (L n)) (Fin.castLE_injective hm)
  set G : Set (Fin m → ℕ) :=
    {u : Fin m → ℕ |
      sSup ((fun μ : ℂ ↦ ∑ i : Fin m, cosPos ((u i : ℝ) * Complex.arg μ)) ''
        largeAngleRegion M_φ (L n) (k n) γ) <
        (m : ℝ) - (Real.log (k n : ℝ) ^ (-β)) ^ 2}
  have heq : (arcLengthLaw (k n) (L n)).real (proj ⁻¹' G) = (arcLengthLaw m (L n)).real G := by
    rw [← hmap, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact (hcore (k n) (hk₀ (k n) hkn).1 (L n) hLn hr.1 hr.2).trans_eq heq.symm

/-! ### 4. Disjoint-Block Chernoff Concentration for the Large-Angle Trace Polynomial -/

/-- Exponential upper-tail bound on the complement of the uniform trace-polynomial real-part
separation event: for any $0 < \rho_l < \rho_u$, $M_\varphi > 0$, $\gamma \in \mathbb{R}$,
$\eta > 3$, and $\theta > 1$, there exist $c_{\mathrm{exp}} > 0$ and $k_0 \in \mathbb{N}$ such
that for all $k \ge k_0$ and all $L$ with $\rho_l < \log L / \log k < \rho_u$, the probability
under `arcLengthLaw k L` that some $\mu \in \mathcal{U}_\gamma$ violates
$\mathrm{Re}(P(\mu)) \le 1 - (\log k)^{-\eta}$ is at most
$\exp(-c_{\mathrm{exp}} k / \log^\theta k)$. -/
theorem largeAngle_arcPoly_re_compl_bound {ρ_l ρ_u M_φ γ η θ : ℝ} (hρ_l : 0 < ρ_l)
    (hρ_lu : ρ_l < ρ_u) (hM_φ : 0 < M_φ) (hη : 3 < η) (hθ : 1 < θ) :
    ∃ c_exp > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ L : ℝ,
      ρ_l < Real.log L / Real.log (k : ℝ) →
      Real.log L / Real.log (k : ℝ) < ρ_u →
      (arcLengthLaw k L).real
        ({ω : Fin k → ℕ | ∀ μ ∈ largeAngleRegion M_φ L k γ,
          (arcPoly ω μ).re ≤ 1 - 1 / Real.log (k : ℝ) ^ η})ᶜ ≤
        Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ θ) := by
  set θ' : ℝ := min θ (1 + (η - 3) / 4)
  set β : ℝ := 1 + (η - 3) / 4
  have hθ'_gt1 : 1 < θ' := lt_min hθ (by linarith)
  have hθ'_le_θ : θ' ≤ θ := min_le_left _ _
  have hθ'_le_β : θ' ≤ β := min_le_right _ _
  have hβ_gt1 : 1 < β := by dsimp only [β]; linarith
  have hexp_gap : 0 < η - (θ' + 2 * β) := by dsimp only [β] at hθ'_le_β ⊢; linarith
  obtain ⟨k₁, hk₁⟩ := prp_cosloss_block (γ := γ) hρ_l hρ_lu hM_φ hθ'_gt1 hβ_gt1
  obtain ⟨U_η, hU_η1, hU_η⟩ := exists_rpow_gt_of_pos hexp_gap 8
  obtain ⟨k₂, hk₂3, hk₂⟩ := exists_k0_log_and_poly_ceil_le U_η θ' hθ'_gt1 10 (by norm_num)
  refine ⟨1 / 480, by norm_num, max k₁ k₂, fun k hk L hL_lo hL_hi ↦ ?_⟩
  have hk_ge_k₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk_ge_k₂ : k₂ ≤ k := (le_max_right _ _).trans hk
  have hk_ge3 : 3 ≤ k := hk₂3.trans hk_ge_k₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  set u : ℝ := Real.log (k : ℝ)
  have hu_ge_U : U_η ≤ u := (hk₂ k hk_ge_k₂).1
  have hu1 : 1 ≤ u := hU_η1.trans hu_ge_U
  have hu_pos : 0 < u := by linarith
  rcases lt_trichotomy L 0 with hL_neg | rfl | hL_pos
  · -- When `L < 0`, `largeAngleRegion M_φ L k γ = ∅`, so the complement event is empty.
    rw [empty_largeAngleRegion_of_neg (by omega : 2 ≤ k) hL_neg]
    have hemp : ({ω : Fin k → ℕ | ∀ μ ∈ (∅ : Set ℂ),
        (arcPoly ω μ).re ≤ 1 - 1 / u ^ η})ᶜ = ∅ := by simp
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le
  · rw [Real.log_zero, zero_div] at hL_lo
    linarith
  · -- Main regime `0 < L`.
    set m : ℕ := ⌈u ^ θ'⌉₊
    set σ : ℝ := u ^ (-β)
    have h10m : 10 * m ≤ k := (hk₂ k hk_ge_k₂).2
    have hm1 : 1 ≤ m := Nat.cast_le.mp (show ((1 : ℕ) : ℝ) ≤ (m : ℝ) by
      push_cast; exact (Real.one_le_rpow hu1 (by linarith)).trans (Nat.le_ceil _))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm_le_θ' : (m : ℝ) ≤ 2 * u ^ θ' := by
      have hge1 : 1 ≤ u ^ θ' := Real.one_le_rpow hu1 (by linarith)
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ u ^ θ')]
    have hm_le_θ : (m : ℝ) ≤ 2 * u ^ θ :=
      hm_le_θ'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 hθ'_le_θ)
        (by norm_num))
    set B_cnt : ℕ := k / m
    have hBm_le : B_cnt * m ≤ k := Nat.div_mul_le_self k m
    have hB_ge10 : 10 ≤ B_cnt := (Nat.le_div_iff_mul_le hm1).mpr h10m
    have hB_lb : (9 / 10 : ℝ) * ((k : ℝ) / (m : ℝ)) ≤ (B_cnt : ℝ) := by
      have hlt : k < (B_cnt + 1) * m := by
        have hdiv := Nat.div_add_mod k m
        have hmod := Nat.mod_lt k hm1
        calc k = m * B_cnt + k % m := hdiv.symm
          _ < m * B_cnt + m := by omega
          _ = (B_cnt + 1) * m := by ring
      have hlt_r : (k : ℝ) < ((B_cnt : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hlt
      have hdiv_lt : (k : ℝ) / (m : ℝ) < (B_cnt : ℝ) + 1 := (div_lt_iff₀ hm_pos).mpr hlt_r
      have hB10 : (10 : ℝ) ≤ (B_cnt : ℝ) := by exact_mod_cast hB_ge10
      linarith
    -- Block projection and good block event `G`.
    set e : Fin B_cnt × Fin m → Fin k := blockIndex hBm_le
    have he_inj : Function.Injective e := blockIndex_injective hBm_le
    set blocks : (Fin k → ℕ) → (Fin B_cnt → Fin m → ℕ) :=
      fun ω b i ↦ ω (e (b, i))
    set G : Set (Fin m → ℕ) :=
      {v : Fin m → ℕ |
        sSup ((fun μ : ℂ ↦ ∑ i : Fin m, cosPos ((v i : ℝ) * Complex.arg μ)) ''
          largeAngleRegion M_φ L k γ) < (m : ℝ) - σ ^ 2}
    have hpG : 1 / 3 ≤ (arcLengthLaw m L).real G := hk₁ k hk_ge_k₁ L hL_lo hL_hi
    -- Deterministic reduction: if `k / (4 * m) ≤ ∑ b, G.indicator 1 (blocks ω b)`, then
    -- `∀ μ ∈ largeAngleRegion, (arcPoly ω μ).re ≤ 1 - 1 / u ^ η`.
    have hdet (ω : Fin k → ℕ)
        (hsum_good : (k : ℝ) / (4 * (m : ℝ)) ≤
          ∑ b : Fin B_cnt, G.indicator (1 : (Fin m → ℕ) → ℝ) (blocks ω b)) :
        ∀ μ ∈ largeAngleRegion M_φ L k γ, (arcPoly ω μ).re ≤ 1 - 1 / u ^ η := by
      intro μ hμ
      have hμ_norm : ‖μ‖ ≤ 1 := (mem_largeAngleRegion_iff.mp hμ).1.2.1
      have hterm_nonpos (j : Fin k) : (μ ^ ω j).re - 1 ≤ 0 := by
        linarith [pow_re_le_cosPos_mul_arg hμ_norm (ω j),
          cosPos_le_one ((ω j : ℝ) * Complex.arg μ)]
      have hpoly_re : (k : ℝ) * ((arcPoly ω μ).re - 1) = ∑ j : Fin k, ((μ ^ ω j).re - 1) := by
        rw [arcPoly_def]
        have h1 : (((1 / (k : ℂ)) * ∑ j : Fin k, μ ^ ω j)).re =
            (1 / (k : ℝ)) * ∑ j : Fin k, (μ ^ ω j).re := by
          rw [show (1 / (k : ℂ)) = (((1 / (k : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.re_sum]
        rw [h1, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp [hk_pos.ne']
      have hblock_bound (b : Fin B_cnt) :
          ∑ i : Fin m, ((μ ^ blocks ω b i).re - 1) ≤
            -σ ^ 2 * G.indicator (1 : (Fin m → ℕ) → ℝ) (blocks ω b) := by
        by_cases hbG : blocks ω b ∈ G
        · rw [Set.indicator_of_mem hbG, Pi.one_apply, mul_one]
          have hcos_le : ∑ i : Fin m, cosPos ((blocks ω b i : ℝ) * Complex.arg μ) ≤
              (m : ℝ) - σ ^ 2 := by
            set S_b := (fun ν : ℂ ↦ ∑ i : Fin m, cosPos ((blocks ω b i : ℝ) * Complex.arg ν)) ''
              largeAngleRegion M_φ L k γ
            have hbdd : BddAbove S_b := ⟨(m : ℝ), by
              rintro _ ⟨ν, _, rfl⟩
              calc ∑ i : Fin m, cosPos ((blocks ω b i : ℝ) * Complex.arg ν)
                  ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ cosPos_le_one _
                _ = (m : ℝ) := by simp⟩
            exact (le_csSup hbdd ⟨μ, hμ, rfl⟩).trans hbG.le
          have hle_cos : ∑ i : Fin m, ((μ ^ blocks ω b i).re - 1) ≤
              (∑ i : Fin m, cosPos ((blocks ω b i : ℝ) * Complex.arg μ)) - (m : ℝ) := by
            rw [Finset.sum_sub_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            exact sub_le_sub_right
              (Finset.sum_le_sum fun i _ ↦ pow_re_le_cosPos_mul_arg hμ_norm _) _
          linarith
        · rw [Set.indicator_of_notMem hbG, mul_zero]
          exact Finset.sum_nonpos fun i _ ↦ hterm_nonpos (e (b, i))
      have htotal_le : (k : ℝ) * ((arcPoly ω μ).re - 1) ≤
          -σ ^ 2 * ∑ b : Fin B_cnt, G.indicator (1 : (Fin m → ℕ) → ℝ) (blocks ω b) := by
        rw [hpoly_re, ← Finset.sum_compl_add_sum (Finset.univ.image e)]
        have hcompl_le : ∑ j ∈ (Finset.univ.image e)ᶜ, ((μ ^ ω j).re - 1) ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ hterm_nonpos j
        have himg_eq : ∑ j ∈ Finset.univ.image e, ((μ ^ ω j).re - 1) =
            ∑ b : Fin B_cnt, ∑ i : Fin m, ((μ ^ blocks ω b i).re - 1) := by
          rw [Finset.sum_image fun p₁ _ p₂ _ h ↦ he_inj h, Fintype.sum_prod_type]
        rw [himg_eq, Finset.mul_sum]
        linarith [Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hblock_bound b]
      have hre_le : (arcPoly ω μ).re ≤ 1 - σ ^ 2 / (4 * (m : ℝ)) := by
        have h1 : (k : ℝ) * ((arcPoly ω μ).re - 1) ≤ -σ ^ 2 * ((k : ℝ) / (4 * (m : ℝ))) :=
          htotal_le.trans (mul_le_mul_of_nonpos_left hsum_good (neg_nonpos.mpr (sq_nonneg σ)))
        have h2 : (arcPoly ω μ).re - 1 ≤ -(σ ^ 2 / (4 * (m : ℝ))) := by
          have h1' : ((arcPoly ω μ).re - 1) * (k : ℝ) ≤ -(σ ^ 2 / (4 * (m : ℝ))) * (k : ℝ) := by
            calc ((arcPoly ω μ).re - 1) * (k : ℝ) = (k : ℝ) * ((arcPoly ω μ).re - 1) := mul_comm _ _
              _ ≤ -σ ^ 2 * ((k : ℝ) / (4 * (m : ℝ))) := h1
              _ = -(σ ^ 2 / (4 * (m : ℝ))) * (k : ℝ) := by ring
          exact le_of_mul_le_mul_right h1' hk_pos
        linarith
      -- Show `1 / u ^ η ≤ σ ^ 2 / (4 * m)`.
      have hrate_gap : 1 / u ^ η ≤ σ ^ 2 / (4 * (m : ℝ)) := by
        have h8 : 8 < u ^ (η - (θ' + 2 * β)) := hU_η u hu_ge_U
        have hσ2 : σ ^ 2 = (u ^ (2 * β))⁻¹ := by
          dsimp only [σ]
          rw [← Real.rpow_natCast (u ^ (-β)) 2, ← Real.rpow_mul hu_pos.le,
            show -β * ((2 : ℕ) : ℝ) = -(2 * β) by push_cast; ring, Real.rpow_neg hu_pos.le]
        have hu_pos_η : 0 < u ^ η := Real.rpow_pos_of_pos hu_pos η
        have hu_pos_sum : 0 < u ^ (θ' + 2 * β) := Real.rpow_pos_of_pos hu_pos _
        have h8_mul : 8 * u ^ (θ' + 2 * β) ≤ u ^ η := by
          have hmul := mul_le_mul_of_nonneg_right h8.le hu_pos_sum.le
          rwa [← Real.rpow_add hu_pos, sub_add_cancel] at hmul
        calc 1 / u ^ η ≤ 1 / (8 * u ^ (θ' + 2 * β)) :=
              one_div_le_one_div_of_le (by positivity) h8_mul
          _ = (u ^ (2 * β))⁻¹ / (8 * u ^ θ') := by
              rw [Real.rpow_add hu_pos]
              have h1_ne : u ^ θ' ≠ 0 := (Real.rpow_pos_of_pos hu_pos θ').ne'
              have h2_ne : u ^ (2 * β) ≠ 0 := (Real.rpow_pos_of_pos hu_pos (2 * β)).ne'
              field_simp [h1_ne, h2_ne]
          _ ≤ σ ^ 2 / (4 * (m : ℝ)) := by
              rw [hσ2]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    -- Apply multiplicative Chernoff on `P' = Measure.pi (fun _ ↦ arcLengthLaw m L)`.
    set P' : Measure (Fin B_cnt → Fin m → ℕ) := Measure.pi fun _ : Fin B_cnt ↦ arcLengthLaw m L
    set X : Fin B_cnt → (Fin B_cnt → Fin m → ℕ) → ℝ :=
      fun b ω' ↦ G.indicator (1 : (Fin m → ℕ) → ℝ) (ω' b)
    have hindep : iIndepFun X P' :=
      iIndepFun_pi (X := fun _ : Fin B_cnt ↦ G.indicator (1 : (Fin m → ℕ) → ℝ))
        (fun _ ↦ Measurable.of_discrete.aemeasurable)
    have hX_meas : ∀ b ∈ (Finset.univ : Finset (Fin B_cnt)), AEMeasurable (X b) P' :=
      fun _ _ ↦ Measurable.of_discrete.aemeasurable
    have hX_01 : ∀ b ∈ (Finset.univ : Finset (Fin B_cnt)),
        ∀ᵐ ω' ∂P', X b ω' ∈ Set.Icc (0 : ℝ) 1 := by
      intro b _
      refine Filter.Eventually.of_forall fun ω' ↦ ?_
      dsimp only [X]
      by_cases h : ω' b ∈ G
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    have hX_exp (b : Fin B_cnt) : P'[X b] = (arcLengthLaw m L).real G := by
      have hind_eq : X b = ((fun ω' : Fin B_cnt → Fin m → ℕ ↦ ω' b) ⁻¹' G).indicator 1 := by
        ext ω'; dsimp only [X]
        by_cases h : ω' b ∈ G <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
      rw [hind_eq, integral_indicator_one MeasurableSet.of_discrete,
        ← map_measureReal_apply (measurable_pi_apply b) MeasurableSet.of_discrete,
        (measurePreserving_eval (fun _ : Fin B_cnt ↦ arcLengthLaw m L) b).map_eq]
    set M_sum : ℝ := ∑ b : Fin B_cnt, P'[X b]
    have hM_eq : M_sum = (B_cnt : ℝ) * (arcLengthLaw m L).real G := by
      dsimp only [M_sum]; simp_rw [hX_exp]; simp
    have hM_lb : (3 / 10 : ℝ) * ((k : ℝ) / (m : ℝ)) ≤ M_sum := by
      rw [hM_eq]
      calc (3 / 10 : ℝ) * ((k : ℝ) / (m : ℝ))
          = ((9 / 10 : ℝ) * ((k : ℝ) / (m : ℝ))) * (1 / 3) := by ring
        _ ≤ (B_cnt : ℝ) * (arcLengthLaw m L).real G :=
            mul_le_mul hB_lb hpG (by norm_num) (Nat.cast_nonneg B_cnt)
    have hthresh_le : (k : ℝ) / (4 * (m : ℝ)) ≤ (1 - (1 / 6 : ℝ)) * M_sum := by
      have hdiv_eq : (k : ℝ) / (4 * (m : ℝ)) = (1 / 4 : ℝ) * ((k : ℝ) / (m : ℝ)) := by ring
      rw [hdiv_eq]
      linarith
    have hchern := hindep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
      (δ := (1 / 6 : ℝ)) hX_meas hX_01 (by norm_num)
    -- Push back from `P'` to `arcLengthLaw k L` via `map_blocks_arcLengthLaw`.
    have hmap_blocks : (arcLengthLaw k L).map blocks = P' :=
      map_blocks_arcLengthLaw hBm_le L
    set BadSum : Set (Fin B_cnt → Fin m → ℕ) :=
      {ω' | ∑ b : Fin B_cnt, X b ω' ≤ (1 - (1 / 6 : ℝ)) * M_sum}
    have hcompl_sub : ({ω : Fin k → ℕ | ∀ μ ∈ largeAngleRegion M_φ L k γ,
        (arcPoly ω μ).re ≤ 1 - 1 / u ^ η})ᶜ ⊆ blocks ⁻¹' BadSum := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      have hlt : ∑ b : Fin B_cnt, G.indicator (1 : (Fin m → ℕ) → ℝ) (blocks ω b) <
          (k : ℝ) / (4 * (m : ℝ)) := by
        by_contra! hge
        exact hω (hdet ω hge)
      simp only [Set.mem_preimage, BadSum, Set.mem_ofPred_eq, X]
      exact hlt.le.trans hthresh_le
    have hrate : -(M_sum * (1 / 6 : ℝ) ^ 2 / 2) ≤ -(1 / 480 : ℝ) * (k : ℝ) / u ^ θ := by
      have hkm : (k : ℝ) / (2 * u ^ θ) ≤ (k : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_left hk_pos.le hm_pos hm_le_θ
      have hM_u : (3 / 20 : ℝ) * ((k : ℝ) / u ^ θ) ≤ M_sum := by
        have h1 : (3 / 20 : ℝ) * ((k : ℝ) / u ^ θ) =
            (3 / 10 : ℝ) * ((k : ℝ) / (2 * u ^ θ)) := by ring
        linarith
      have halg : -(1 / 480 : ℝ) * (k : ℝ) / u ^ θ =
          -(((3 / 20 : ℝ) * ((k : ℝ) / u ^ θ)) * (1 / 6 : ℝ) ^ 2 / 2) := by ring
      rw [halg]
      linarith
    calc (arcLengthLaw k L).real
          ({ω : Fin k → ℕ | ∀ μ ∈ largeAngleRegion M_φ L k γ,
            (arcPoly ω μ).re ≤ 1 - 1 / u ^ η})ᶜ
        ≤ (arcLengthLaw k L).real (blocks ⁻¹' BadSum) := measureReal_mono hcompl_sub
      _ = P'.real BadSum := by
          rw [← hmap_blocks, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
      _ ≤ Real.exp (-M_sum * (1 / 6 : ℝ) ^ 2 / 2) := hchern
      _ ≤ Real.exp (-(1 / 480 : ℝ) * (k : ℝ) / u ^ θ) := by
          refine Real.exp_le_exp.mpr ?_
          have hneg : -M_sum * (1 / 6 : ℝ) ^ 2 / 2 = -(M_sum * (1 / 6 : ℝ) ^ 2 / 2) := by ring
          linarith

/-- Uniform high-probability bound on the real part of the normalized trace polynomial $P(\mu)$
over the large-angle spectral region $\mathcal{U}_\gamma$: for any $0 < \rho_l < \rho_u$,
$M_\varphi > 0$, $\gamma \in \mathbb{R}$, $\eta > 3$, and $\theta > 1$, there exist
$c_{\mathrm{exp}} > 0$ and $k_0 \in \mathbb{N}$ such that for all $k \ge k_0$ and all $L$
satisfying $\rho_l < \log L / \log k < \rho_u$, with probability at least
$1 - \exp(-c_{\mathrm{exp}} k / \log^\theta k)$ under `arcLengthLaw k L`, every
$\mu \in \mathcal{U}_\gamma$ satisfies $\mathrm{Re}(P(\mu)) \le 1 - (\log k)^{-\eta}$. -/
theorem exists_largeAngle_arcPoly_re_bound {ρ_l ρ_u M_φ γ η θ : ℝ} (hρ_l : 0 < ρ_l)
    (hρ_lu : ρ_l < ρ_u) (hM_φ : 0 < M_φ) (hη : 3 < η) (hθ : 1 < θ) :
    ∃ c_exp > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ L : ℝ,
      ρ_l < Real.log L / Real.log (k : ℝ) →
      Real.log L / Real.log (k : ℝ) < ρ_u →
      1 - Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ θ) ≤
        (arcLengthLaw k L).real
          {ω : Fin k → ℕ | ∀ μ ∈ largeAngleRegion M_φ L k γ,
            (arcPoly ω μ).re ≤ 1 - 1 / Real.log (k : ℝ) ^ η} := by
  obtain ⟨c_exp, hc_exp, k₀, hk₀⟩ :=
    largeAngle_arcPoly_re_compl_bound (γ := γ) hρ_l hρ_lu hM_φ hη hθ
  refine ⟨c_exp, hc_exp, k₀, fun k hk L hL_lo hL_hi ↦ ?_⟩
  have hcompl := hk₀ k hk L hL_lo hL_hi
  have hprob_eq := probReal_compl_eq_one_sub (μ := arcLengthLaw k L)
    (s := {ω : Fin k → ℕ | ∀ μ ∈ largeAngleRegion M_φ L k γ,
      (arcPoly ω μ).re ≤ 1 - 1 / Real.log (k : ℝ) ^ η}) MeasurableSet.of_discrete
  linarith

end Papers.arxiv_2307_09949
