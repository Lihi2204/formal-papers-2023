module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Meghali Garg, "Infinite
   families of solutions for $A^3 + B^3 = C^3 + D^3$ and $A^4 + B^4 + C^4 + D^4 + E^4 = F^4$ in
   the spirit of Ramanujan", arXiv:2309.00427 (2023-09-01), https://arxiv.org/abs/2309.00427.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2309_00427.CubicFamilies

/-!
# $2 \cdot 6^n$ Cubic Family for Euler's Diophantine Equation

This module formalizes the $2 \cdot 6^n$ cubic family (generating denominator
$1 + 2x - 12x^2 - 216x^3$), its denominator-cleared integer negative-index sequences,
infinitude results, analytic and formal-series generating-function characterizations,
counterexamples for the unshifted stated exponent $\delta_n = 2 / 6^n$ and the misprinted
numerical examples for $n = 3, 4$, and the repaired identity with $\delta_n = 2 / 6^{n + 1}$ from
Archit Agarwal and Meghali Garg (`arXiv:2309.00427`).

## Main declarations

* `Papers.arxiv_2309_00427.twoSix_cassini`, `Papers.arxiv_2309_00427.twoSix_aux_powerSeries`,
  `Papers.arxiv_2309_00427.twoSix_aux_laurentSeries`,
  `Papers.arxiv_2309_00427.twoSix_aux_hasSum`: scaled Cassini relation and quadratic generating
  functions for $W = \mathrm{homBinaryRec}\, 2\, (-6)\, 1$.
* `Papers.arxiv_2309_00427.twoSixCubicA`, `Papers.arxiv_2309_00427.twoSixCubicB`,
  `Papers.arxiv_2309_00427.twoSixCubicC`, `Papers.arxiv_2309_00427.twoSixCubicAlpha`,
  `Papers.arxiv_2309_00427.twoSixCubicBeta`, `Papers.arxiv_2309_00427.twoSixCubicGamma`,
  `Papers.arxiv_2309_00427.twoSixCubicAlphaInt`, `Papers.arxiv_2309_00427.twoSixCubicBetaInt`,
  `Papers.arxiv_2309_00427.twoSixCubicGammaInt`: positive-index, negative-index rational, and
  cleared-denominator integer sequences.
* `Papers.arxiv_2309_00427.twoSixCubic_mul_pow_eq_int`,
  `Papers.arxiv_2309_00427.twoSixCubic_laurentSeries`,
  `Papers.arxiv_2309_00427.twoSixCubic_hasSum`,
  `Papers.arxiv_2309_00427.twoSixCubic_sum_pow_three`,
  `Papers.arxiv_2309_00427.twoSixCubic_negInt_sum_pow_three`,
  `Papers.arxiv_2309_00427.twoSixCubic_neg_sum_pow_three`,
  `Papers.arxiv_2309_00427.twoSixCubic_examples`,
  `Papers.arxiv_2309_00427.twoSixCubic_neg_examples`,
  `Papers.arxiv_2309_00427.twoSixCubic_infinite`,
  `Papers.arxiv_2309_00427.twoSixCubic_neg_infinite`,
  `Papers.arxiv_2309_00427.twoSixCubic_negInt_infinite`: concrete identities, examples, and
  infinitude.
* `Papers.arxiv_2309_00427.two_six_cubic_pos_powerSeries`,
  `Papers.arxiv_2309_00427.two_six_cubic_powerSeries`,
  `Papers.arxiv_2309_00427.two_six_cubic_laurentSeries`,
  `Papers.arxiv_2309_00427.two_six_cubic`, `Papers.arxiv_2309_00427.two_six_cubic_rat`: power
  series, Laurent series, and real-analytic generating function theorems.
* `Papers.arxiv_2309_00427.two_six_cubic_stated_delta_counterexample`,
  `Papers.arxiv_2309_00427.twoSixCubic_stated_l270_counterexample`: proofs that the stated
  unshifted formula $\alpha_n^3 + \beta_n^3 = \gamma_n^3 - (2 / 6^n)^3$ fails for every $n \ge 0$
  and that the third and fourth displayed numerical identities after `\label{gen 6^3n}` fail due to
  the omitted factor of $2$ in the last term.

## Source correspondence

* Section 2 (`\label{gen 6^3n}`, remark on multiplying by $6^{2(n + 1)}$, and
  displayed examples) and Section 3: all declarations in this
  module.

## Formalization Notes

In `arXiv:2309.00427`, `\eqref{2.6n}` of `\label{gen 6^3n}` claims
$\alpha_n^3 + \beta_n^3 = \gamma_n^3 - \delta_n^3$ with $\delta_n = 2 / 6^n$, which fails for
every $n \ge 0$ (`two_six_cubic_stated_delta_counterexample`); the true identity holds with
$\delta_n = 2 / 6^{n + 1}$ (`twoSixCubic_neg_sum_pow_three`, `two_six_cubic`). In addition, the
third and fourth positive-index numerical examples immediately following `\label{gen 6^3n}` omit the
factor of $2$ in $2 \cdot 6^n$, printing $216^3$ and $1296^3$ in place of $432^3$ and $2592^3$
(`twoSixCubic_stated_l270_counterexample`). Minor Section 3 display slips in the proof of
`\label{gen 6^3n}` (writing $-9 \omega_n^2$ instead of $-\omega_n^2$ in the second equality for
$b_n$, and missing an opening parenthesis in the formula for $\omega_n \omega_{n + 1}$) are noted in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2309_00427

/-! ### Private generating-function and rational-cast helpers -/

private lemma t6_cubic_rw {R : Type*} [CommRing R]
    {q₀ q₁ q₂ q₃ q₀' q₁' q₂' q₃' p₀ p₁ p₂ p₀' p₁' p₂' : R} {a : ℕ → R}
    (hq₀ : q₀ = q₀') (hq₁ : q₁ = q₁') (hq₂ : q₂ = q₂') (hq₃ : q₃ = q₃')
    (hp₀ : p₀ = p₀') (hp₁ : p₁ = p₁') (hp₂ : p₂ = p₂')
    (h : cubicSeries q₀' q₁' q₂' q₃' * PowerSeries.mk a = quadSeries p₀' p₁' p₂') :
    cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂ := by
  subst hq₀ hq₁ hq₂ hq₃ hp₀ hp₁ hp₂; exact h

private lemma t6_eq_quad_of_cubic_mk {R : Type*} [CommRing R] (u v c₁ c₂ c₃ : R) {a : ℕ → R}
    (ha : cubicSeries 1 (-(u ^ 2 + v)) (-(v * (u ^ 2 + v))) (v ^ 3) * PowerSeries.mk a =
      quadSeries c₁ (c₂ * u + c₃ - c₁ * v) (-(c₃ * v))) (n : ℕ) :
    a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) +
      c₃ * homBinaryRec u v 1 n ^ 2 := by
  have hstd := lucasQuadDenom_mul_mk_quad u v c₁ c₂ c₃
  rw [lucasQuadDenom_def] at hstd
  exact congrFun (eq_of_cubicSeries_mul_mk_eq isUnit_one ha hstd) n

private lemma t6_cubic_mk_of_quad {R : Type*} [CommRing R] (u v c₁ c₂ c₃ : R) {a : ℕ → R}
    (ha : ∀ n, a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) + c₃ * homBinaryRec u v 1 n ^ 2) :
    cubicSeries 1 (-(u ^ 2 + v)) (-(v * (u ^ 2 + v))) (v ^ 3) * PowerSeries.mk a =
      quadSeries c₁ (c₂ * u + c₃ - c₁ * v) (-(c₃ * v)) := by
  rw [funext ha, ← lucasQuadDenom_def]; exact lucasQuadDenom_mul_mk_quad u v c₁ c₂ c₃

private lemma t6_eq_quad_of_cubicRev_mk {K : Type*} [Field K] {u v : K} (hv : v ≠ 0)
    (c₁ c₂ c₃ : K) {α : ℕ → K}
    (hα : cubicSeries (v ^ 3) (-(v * (u ^ 2 + v))) (-(u ^ 2 + v)) 1 * PowerSeries.mk α =
      quadSeries (-(c₃ * v)) (c₂ * u + c₃ - c₁ * v) c₁) (n : ℕ) :
    α n = -(c₁ * bilateralBinaryRec u v (-(n : ℤ)) ^ 2 +
      c₂ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) * bilateralBinaryRec u v (-(n : ℤ)) +
      c₃ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) ^ 2) := by
  have hstd := lucasQuadDenomRev_mul_mk_quad_neg (u := u) hv c₁ c₂ c₃
  rw [lucasQuadDenomRev_def] at hstd
  exact congrFun (eq_of_cubicSeries_mul_mk_eq (pow_ne_zero 3 hv).isUnit hα hstd) n

private lemma t6_cubicRev_mk_of_quad {K : Type*} [Field K] {u v : K} (hv : v ≠ 0) (c₁ c₂ c₃ : K)
    {α : ℕ → K}
    (hα : ∀ n, α n = -(c₁ * bilateralBinaryRec u v (-(n : ℤ)) ^ 2 +
      c₂ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) * bilateralBinaryRec u v (-(n : ℤ)) +
      c₃ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) ^ 2)) :
    cubicSeries (v ^ 3) (-(v * (u ^ 2 + v))) (-(u ^ 2 + v)) 1 * PowerSeries.mk α =
      quadSeries (-(c₃ * v)) (c₂ * u + c₃ - c₁ * v) c₁ := by
  rw [funext hα, ← lucasQuadDenomRev_def]
  exact lucasQuadDenomRev_mul_mk_quad_neg (u := u) hv c₁ c₂ c₃

private lemma t6_laurent_of_quad {K : Type*} [Field K] (u v c₁ c₂ c₃ : K)
    {q₁ q₂ q₃ p₀ p₁ p₂ : K} {a : ℕ → K}
    (hq₁ : q₁ = -(u ^ 2 + v)) (hq₂ : q₂ = -(v * (u ^ 2 + v))) (hq₃ : q₃ = v ^ 3)
    (hp₀ : p₀ = c₁) (hp₁ : p₁ = c₂ * u + c₃ - c₁ * v) (hp₂ : p₂ = -(c₃ * v))
    (ha : ∀ n, a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) + c₃ * homBinaryRec u v 1 n ^ 2) :
    ((quadSeries p₀ p₁ p₂ : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) q₁ q₂ q₃ : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk a : LaurentSeries K) :=
  (laurentSeries_div_eq_mk_iff one_ne_zero q₁ q₂ q₃ p₀ p₁ p₂ a).2
    (t6_cubic_rw rfl hq₁ hq₂ hq₃ hp₀ hp₁ hp₂ (t6_cubic_mk_of_quad u v c₁ c₂ c₃ ha))

private lemma t6_laurentRev_of_quad {K : Type*} [Field K] (u v c₁ c₂ c₃ : K)
    {q₁ q₂ q₃ p₀ p₁ p₂ : K} (hv : v ≠ 0)
    (hq₁ : q₁ = -(u ^ 2 + v)) (hq₂ : q₂ = -(v * (u ^ 2 + v))) (hq₃ : q₃ = v ^ 3)
    (hp₀ : p₀ = c₁) (hp₁ : p₁ = c₂ * u + c₃ - c₁ * v) (hp₂ : p₂ = -(c₃ * v)) {α : ℕ → K}
    (hα : ∀ n, α n = -(c₁ * bilateralBinaryRec u v (-(n : ℤ)) ^ 2 +
      c₂ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) * bilateralBinaryRec u v (-(n : ℤ)) +
      c₃ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) ^ 2)) :
    let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    (HahnSeries.C p₀ + HahnSeries.C p₁ * X_L⁻¹ + HahnSeries.C p₂ * X_L⁻¹ ^ 2) /
        (HahnSeries.C 1 + HahnSeries.C q₁ * X_L⁻¹ + HahnSeries.C q₂ * X_L⁻¹ ^ 2 +
          HahnSeries.C q₃ * X_L⁻¹ ^ 3) =
      X_L * (PowerSeries.mk α : LaurentSeries K) :=
  (laurentSeries_inv_div_eq_X_mul_mk_iff (hq₃ ▸ pow_ne_zero 3 hv) 1 q₁ q₂ p₀ p₁ p₂ α).2
    (t6_cubic_rw hq₃ hq₂ hq₁ rfl hp₂ hp₁ hp₀ (t6_cubicRev_mk_of_quad hv c₁ c₂ c₃ hα))

private lemma t6_hasSum_int_of_quad (u v c₁ c₂ c₃ : ℤ) {a : ℕ → ℤ} {f : ℝ → ℝ}
    (ha : ∀ n, a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) + c₃ * homBinaryRec u v 1 n ^ 2)
    (hf : ∀ x : ℝ, f x =
      ((c₁ : ℝ) + ((c₂ * u + c₃ - c₁ * v : ℤ) : ℝ) * x + ((-(c₃ * v) : ℤ) : ℝ) * x ^ 2) /
        (1 + ((-(u ^ 2 + v) : ℤ) : ℝ) * x + ((-(v * (u ^ 2 + v)) : ℤ) : ℝ) * x ^ 2 +
          ((v ^ 3 : ℤ) : ℝ) * x ^ 3)) :
    ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (a n : ℝ) * x ^ n) (f x) := by
  have hreal := (cubicSeries_mul_mk_map_iff (Int.castRingHom ℝ) Int.cast_injective
    1 (-(u ^ 2 + v)) (-(v * (u ^ 2 + v))) (v ^ 3) c₁ (c₂ * u + c₃ - c₁ * v) (-(c₃ * v)) a).2
    (t6_cubic_mk_of_quad u v c₁ c₂ c₃ ha)
  have hsum := (hasSum_at_zero_iff_cubicSeries_mul_mk_eq one_ne_zero
    ((-(u ^ 2 + v) : ℤ) : ℝ) ((-(v * (u ^ 2 + v)) : ℤ) : ℝ) ((v ^ 3 : ℤ) : ℝ)
    (c₁ : ℝ) ((c₂ * u + c₃ - c₁ * v : ℤ) : ℝ) ((-(c₃ * v) : ℤ) : ℝ) (fun n ↦ (a n : ℝ))).2
    (by simpa using hreal)
  exact hsum.mono fun x hx ↦ (hf x).symm ▸ hx

private lemma t6_hasSum_rat_Ici_of_quad_neg (u v c₁ c₂ c₃ : ℤ) (hv : v ≠ 0) {α : ℕ → ℚ}
    {f : ℝ → ℝ}
    (hα : ∀ n, α n = -(c₁ * bilateralBinaryRec (u : ℚ) (v : ℚ) (-(n : ℤ)) ^ 2 +
      c₂ * bilateralBinaryRec (u : ℚ) (v : ℚ) (-((n + 1 : ℕ) : ℤ)) *
        bilateralBinaryRec (u : ℚ) (v : ℚ) (-(n : ℤ)) +
      c₃ * bilateralBinaryRec (u : ℚ) (v : ℚ) (-((n + 1 : ℕ) : ℤ)) ^ 2))
    (hf : ∀ x : ℝ, f x =
      ((c₁ : ℝ) + ((c₂ * u + c₃ - c₁ * v : ℤ) : ℝ) * x + ((-(c₃ * v) : ℤ) : ℝ) * x ^ 2) /
        (1 + ((-(u ^ 2 + v) : ℤ) : ℝ) * x + ((-(v * (u ^ 2 + v)) : ℤ) : ℝ) * x ^ 2 +
          ((v ^ 3 : ℤ) : ℝ) * x ^ 3)) :
    ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ (α ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ))) (f x) := by
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hvr3 : ((v ^ 3 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (pow_ne_zero 3 hv)
  have hq : cubicSeries ((v ^ 3 : ℤ) : ℚ) ((-(v * (u ^ 2 + v)) : ℤ) : ℚ)
      ((-(u ^ 2 + v) : ℤ) : ℚ) 1 * PowerSeries.mk α =
      quadSeries ((-(c₃ * v) : ℤ) : ℚ) ((c₂ * u + c₃ - c₁ * v : ℤ) : ℚ) (c₁ : ℚ) := by
    have hraw := t6_cubicRev_mk_of_quad (u := (u : ℚ)) (v := (v : ℚ)) hvq c₁ c₂ c₃ hα
    push_cast; exact hraw
  have hreal := (cubicSeries_mul_mk_map_iff (algebraMap ℚ ℝ) (RingHom.injective (algebraMap ℚ ℝ))
    ((v ^ 3 : ℤ) : ℚ) ((-(v * (u ^ 2 + v)) : ℤ) : ℚ) ((-(u ^ 2 + v) : ℤ) : ℚ) 1
    ((-(c₃ * v) : ℤ) : ℚ) ((c₂ * u + c₃ - c₁ * v : ℤ) : ℚ) (c₁ : ℚ) α).2 hq
  have htop := (hasSum_atTop_iff_cubicSeries_rev_mul_mk_eq hvr3 1
    ((-(u ^ 2 + v) : ℤ) : ℝ) ((-(v * (u ^ 2 + v)) : ℤ) : ℝ)
    (c₁ : ℝ) ((c₂ * u + c₃ - c₁ * v : ℤ) : ℝ) ((-(c₃ * v) : ℤ) : ℝ) (fun n ↦ (α n : ℝ))).2
    (by simpa [eq_ratCast] using hreal)
  exact htop.mono fun x hx ↦ (hasSum_Ici_one_zpow_neg_iff (fun n ↦ (α n : ℝ)) x (f x)).2
    ((hf x).symm ▸ hx)

private lemma t6_cubic_mk_of_hasSum {q₁ q₂ q₃ p₀ p₁ p₂ : ℝ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ x : ℝ, f x =
      (p₀ + p₁ * x + p₂ * x ^ 2) / (1 + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3))
    (ha : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ a n * x ^ n) (f x)) :
    cubicSeries 1 q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂ := by
  rw [← hasSum_at_zero_iff_cubicSeries_mul_mk_eq one_ne_zero q₁ q₂ q₃ p₀ p₁ p₂ a]
  exact ha.mono fun x hx ↦ (hf x) ▸ hx

private lemma t6_cubicRev_mk_of_hasSum_Ici {q₁ q₂ q₃ p₀ p₁ p₂ : ℝ} (hq₃ : q₃ ≠ 0) {f : ℝ → ℝ}
    {α : ℕ → ℝ}
    (hf : ∀ x : ℝ, f x =
      (p₀ + p₁ * x + p₂ * x ^ 2) / (1 + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3))
    (hα : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ α ((n : ℕ) - 1) * x ^ (-(n : ℤ))) (f x)) :
    cubicSeries q₃ q₂ q₁ 1 * PowerSeries.mk α = quadSeries p₂ p₁ p₀ := by
  rw [← hasSum_atTop_iff_cubicSeries_rev_mul_mk_eq hq₃ 1 q₁ q₂ p₀ p₁ p₂ α]
  exact hα.mono fun x hx ↦ (hasSum_Ici_one_zpow_neg_iff α x _).1 ((hf x) ▸ hx)

private lemma t6_bilateral_quad_cast {K : Type*} [Field K] (u v c₁ c₂ c₃ : ℤ) (hv : (v : K) ≠ 0)
    (n : ℕ) :
    -((c₁ : K) * bilateralBinaryRec (u : K) (v : K) (-(n : ℤ)) ^ 2 +
      (c₂ : K) * bilateralBinaryRec (u : K) (v : K) (-((n + 1 : ℕ) : ℤ)) *
        bilateralBinaryRec (u : K) (v : K) (-(n : ℤ)) +
      (c₃ : K) * bilateralBinaryRec (u : K) (v : K) (-((n + 1 : ℕ) : ℤ)) ^ 2) =
    (-(c₁ * v ^ 2 * homBinaryRec u v 1 n ^ 2 -
        c₂ * v * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) +
        c₃ * homBinaryRec u v 1 (n + 1) ^ 2 : ℤ) : K) / (v : K) ^ (2 * (n + 1)) := by
  rw [bilateralBinaryRec_neg_natCast (u : K) (v : K) n,
    bilateralBinaryRec_neg_natCast (u : K) (v : K) (n + 1)]
  have hmap : ∀ k, ((homBinaryRec u v 1 k : ℤ) : K) = homBinaryRec (u : K) (v : K) 1 k :=
    fun k ↦ by
      have hm := homBinaryRec_map (Int.castRingHom K) u v 1 k
      simp only [eq_intCast, Int.cast_one] at hm
      exact hm
  have hsign : ((-1 : K) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; ring
  have hstep : (-1 : K) ^ (n + 1 + 1) = -((-1 : K) ^ (n + 1)) := by rw [pow_succ]; ring
  have hpow2 : (v : K) ^ (2 * (n + 1)) = ((v : K) ^ n) ^ 2 * (v : K) ^ 2 := by
    rw [mul_add, mul_one, pow_add, pow_mul']
  have hvn : (v : K) ^ n ≠ 0 := pow_ne_zero n hv
  have hv2 : (v : K) ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ hv
  push_cast
  rw [hmap n, hmap (n + 1), hstep, eq_div_iff hv2, hpow2, pow_succ (v : K) n]
  field_simp [hv, hvn]
  linear_combination
    (-((c₁ : K) * (v : K) ^ 2 * homBinaryRec (u : K) (v : K) 1 n ^ 2) +
      (c₂ : K) * (v : K) * homBinaryRec (u : K) (v : K) 1 (n + 1) *
        homBinaryRec (u : K) (v : K) 1 n -
      (c₃ : K) * homBinaryRec (u : K) (v : K) 1 (n + 1) ^ 2) * hsign

private lemma t6_rat_cast_eq_div_of_mul_eq {K : Type*} [Field K] {d : ℕ} (hd : (d : K) ≠ 0)
    (k : ℕ) {q : ℚ} {z : ℤ} (hq : ((d : ℚ) ^ k) * q = (z : ℚ)) :
    (q : K) = (z : K) / (d : K) ^ k := by
  have hqdef : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  have hmul_int : ((d : ℤ) ^ k) * q.num = z * (q.den : ℤ) := by
    have hmul_q : (((d : ℤ) ^ k) * q.num : ℚ) = (z * (q.den : ℤ) : ℚ) := by
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have h1 : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden).mp hqdef
      push_cast
      rw [h1, ← mul_assoc, hq]
    exact_mod_cast hmul_q
  have hdvd : (q.den : ℤ) ∣ ((d : ℤ) ^ k) * q.num := ⟨z, by linarith⟩
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] using q.reduced.symm
  have hdvd_pow : (q.den : ℤ) ∣ (d : ℤ) ^ k := hcop.dvd_of_dvd_mul_right hdvd
  have hden_ne : (q.den : K) ≠ 0 := fun h0 ↦ by
    rcases hdvd_pow with ⟨t, ht⟩
    have htK := congrArg (Int.cast : ℤ → K) ht
    push_cast at htK
    rw [h0, zero_mul] at htK
    exact pow_ne_zero k hd htK
  rw [Rat.cast_def, div_eq_div_iff hden_ne (pow_ne_zero k hd)]
  have hcomm : q.num * (d : ℤ) ^ k = z * (q.den : ℤ) := by linarith
  have hK := congrArg (Int.cast : ℤ → K) hcomm
  push_cast at hK
  exact hK

/-! ### $2 \cdot 6^n$ cubic family ($1 + 2x - 12x^2 - 216x^3$) -/

private lemma homBinaryRec_two_negSix_cast {K : Type*} [Field K] (k : ℕ) :
    ((homBinaryRec (2 : ℤ) (-6) 1 k : ℤ) : K) = homBinaryRec (2 : K) (-6) 1 k := by
  have h := homBinaryRec_map (Int.castRingHom K) 2 (-6) 1 k
  simpa only [eq_intCast, Int.cast_neg, Int.cast_ofNat, Int.cast_one] using h

/-- Scaled Cassini and companion identities for $W = \mathrm{homBinaryRec}\, 2\, (-6)\, 1$ over
any commutative ring $R$: $2 W_{n + 1}^2 - 2 W_n W_{n + 2} = 2 \cdot 6^n$ and
$2 W_{n + 1}^2 - 4 W_n W_{n + 1} + 12 W_n^2 = 2 \cdot 6^n$. -/
theorem twoSix_cassini {R : Type*} [CommRing R] (n : ℕ) :
    (2 * homBinaryRec (2 : R) (-6) 1 (n + 1) ^ 2 -
        2 * homBinaryRec (2 : R) (-6) 1 n * homBinaryRec (2 : R) (-6) 1 (n + 2) =
      2 * (6 : R) ^ n) ∧
    (2 * homBinaryRec (2 : R) (-6) 1 (n + 1) ^ 2 -
        4 * homBinaryRec (2 : R) (-6) 1 n * homBinaryRec (2 : R) (-6) 1 (n + 1) +
        12 * homBinaryRec (2 : R) (-6) 1 n ^ 2 = 2 * (6 : R) ^ n) := by
  have hc := homBinaryRec_cassini (2 : R) (-6) n
  have hc' : 2 * homBinaryRec (2 : R) (-6) 1 (n + 1) ^ 2 -
      2 * homBinaryRec (2 : R) (-6) 1 n * homBinaryRec (2 : R) (-6) 1 (n + 2) =
      2 * (6 : R) ^ n := by
    rw [show (-(-6 : R)) = (6 : R) by ring] at hc
    linear_combination 2 * hc
  have h1 : 2 * homBinaryRec (2 : R) (-6) 1 (n + 1) ^ 2 -
      4 * homBinaryRec (2 : R) (-6) 1 n * homBinaryRec (2 : R) (-6) 1 (n + 1) +
      12 * homBinaryRec (2 : R) (-6) 1 n ^ 2 = 2 * (6 : R) ^ n := by
    rw [homBinaryRec_add_two] at hc'
    linear_combination hc'
  exact ⟨hc', h1⟩

/-- Formal power series identities for $W_n^2$ and $W_n W_{n + 1}$ where
$W = \mathrm{homBinaryRec}\, 2\, (-6)\, 1$ over any commutative ring $R$, with denominator
$1 + 2X - 12X^2 - 216X^3$. -/
theorem twoSix_aux_powerSeries {R : Type*} [CommRing R] :
    cubicSeries (1 : R) 2 (-12) (-216) *
        PowerSeries.mk (fun n ↦ homBinaryRec (2 : R) (-6) 1 n ^ 2) = quadSeries 0 1 6 ∧
    cubicSeries (1 : R) 2 (-12) (-216) *
        PowerSeries.mk (fun n ↦
          homBinaryRec (2 : R) (-6) 1 n * homBinaryRec (2 : R) (-6) 1 (n + 1)) =
      quadSeries 0 2 0 :=
  ⟨t6_cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (t6_cubic_mk_of_quad (2 : R) (-6) 0 0 1 fun _ ↦ by ring),
    t6_cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (t6_cubic_mk_of_quad (2 : R) (-6) 0 1 0 fun _ ↦ by ring)⟩

/-- Formal Laurent series identities for $W_n^2$ and $W_n W_{n + 1}$ where
$W = \mathrm{homBinaryRec}\, 2\, (-6)\, 1$ over any field $K$. -/
theorem twoSix_aux_laurentSeries {K : Type*} [Field K] :
    ((quadSeries (0 : K) 1 6 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) 2 (-12) (-216) : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ homBinaryRec (2 : K) (-6) 1 n ^ 2) : LaurentSeries K) ∧
    ((quadSeries (0 : K) 2 0 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) 2 (-12) (-216) : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦
        homBinaryRec (2 : K) (-6) 1 n * homBinaryRec (2 : K) (-6) 1 (n + 1)) : LaurentSeries K) :=
  ⟨t6_laurent_of_quad (2 : K) (-6) 0 0 1 (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun _ ↦ by ring),
    t6_laurent_of_quad (2 : K) (-6) 0 1 0 (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun _ ↦ by ring)⟩

/-- Real-analytic generating function expansions near $0$ for $W_n^2$ and $W_n W_{n + 1}$ where
$W = \mathrm{homBinaryRec}\, 2\, (-6)\, 1$ over $\mathbb{Z}$. -/
theorem twoSix_aux_hasSum :
    ∀ᶠ x : ℝ in nhds (0 : ℝ),
      HasSum (fun n ↦ ((homBinaryRec (2 : ℤ) (-6) 1 n ^ 2 : ℤ) : ℝ) * x ^ n)
        ((x + 6 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)) ∧
      HasSum (fun n ↦
          ((homBinaryRec (2 : ℤ) (-6) 1 n *
            homBinaryRec (2 : ℤ) (-6) 1 (n + 1) : ℤ) : ℝ) * x ^ n)
        ((2 * x) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)) := by
  simp only [Filter.eventually_and]
  exact ⟨
    t6_hasSum_int_of_quad 2 (-6) 0 0 1
      (f := fun x ↦ (x + 6 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))
      (fun _ ↦ by ring) (fun _ ↦ by push_cast; ring),
    t6_hasSum_int_of_quad 2 (-6) 0 1 0
      (f := fun x ↦ (2 * x) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))
      (fun _ ↦ by ring) (fun _ ↦ by push_cast; ring)⟩

/-- Positive-index sequence $a_n = 2 W_{n + 1}^2 + 10 W_n^2$ for
$W = \mathrm{homBinaryRec}\, 2\, (-6)\, 1$. -/
def twoSixCubicA (n : ℕ) : ℤ :=
  2 * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 + 10 * homBinaryRec (2 : ℤ) (-6) 1 n ^ 2

/-- Positive-index sequence $b_n = W_{n + 1}^2 - 9 W_n W_{n + 1} - W_n^2$ for
$W = \mathrm{homBinaryRec}\, 2\, (-6)\, 1$. -/
def twoSixCubicB (n : ℕ) : ℤ :=
  homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 -
    9 * homBinaryRec (2 : ℤ) (-6) 1 n * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) -
    homBinaryRec (2 : ℤ) (-6) 1 n ^ 2

/-- Positive-index sequence $c_n = W_{n + 1}^2 + 7 W_n W_{n + 1} - 9 W_n^2$ for
$W = \mathrm{homBinaryRec}\, 2\, (-6)\, 1$. -/
def twoSixCubicC (n : ℕ) : ℤ :=
  homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 +
    7 * homBinaryRec (2 : ℤ) (-6) 1 n * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) -
    9 * homBinaryRec (2 : ℤ) (-6) 1 n ^ 2

/-- Negative-index rational sequence $\alpha_n$ expanding $(2 + 22x + 60x^2) /
(1 + 2x - 12x^2 - 216x^3)$ at $\infty$. -/
def twoSixCubicAlpha (n : ℕ) : ℚ :=
  -(2 * bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) ^ 2 +
    0 * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) *
      bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) +
    10 * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) ^ 2)

/-- Negative-index rational sequence $\beta_n$ expanding $(1 - 13x - 6x^2) /
(1 + 2x - 12x^2 - 216x^3)$ at $\infty$. -/
def twoSixCubicBeta (n : ℕ) : ℚ :=
  -(1 * bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) ^ 2 +
    (-9) * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) *
      bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) +
    (-1) * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) ^ 2)

/-- Negative-index rational sequence $\gamma_n$ expanding $(1 + 11x - 54x^2) /
(1 + 2x - 12x^2 - 216x^3)$ at $\infty$. -/
def twoSixCubicGamma (n : ℕ) : ℚ :=
  -(1 * bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) ^ 2 +
    7 * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) *
      bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) +
    (-9) * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) ^ 2)

/-- Denominator-cleared integer sequence $6^{2(n + 1)} \alpha_n =
-10 W_{n + 1}^2 - 72 W_n^2$ for $W = \mathrm{homBinaryRec}\, 2\, (-6)\, 1$. -/
def twoSixCubicAlphaInt (n : ℕ) : ℤ :=
  -10 * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 - 72 * homBinaryRec (2 : ℤ) (-6) 1 n ^ 2

/-- Denominator-cleared integer sequence $6^{2(n + 1)} \beta_n =
W_{n + 1}^2 + 54 W_n W_{n + 1} - 36 W_n^2$ for $W = \mathrm{homBinaryRec}\, 2\, (-6)\, 1$. -/
def twoSixCubicBetaInt (n : ℕ) : ℤ :=
  homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 +
    54 * homBinaryRec (2 : ℤ) (-6) 1 n * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) -
    36 * homBinaryRec (2 : ℤ) (-6) 1 n ^ 2

/-- Denominator-cleared integer sequence $6^{2(n + 1)} \gamma_n =
9 W_{n + 1}^2 - 42 W_n W_{n + 1} - 36 W_n^2$ for $W = \mathrm{homBinaryRec}\, 2\, (-6)\, 1$. -/
def twoSixCubicGammaInt (n : ℕ) : ℤ :=
  9 * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 -
    42 * homBinaryRec (2 : ℤ) (-6) 1 n * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) -
    36 * homBinaryRec (2 : ℤ) (-6) 1 n ^ 2

lemma twoSixCubicA_def (n : ℕ) : twoSixCubicA n =
    2 * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 + 10 * homBinaryRec (2 : ℤ) (-6) 1 n ^ 2 := rfl
lemma twoSixCubicB_def (n : ℕ) : twoSixCubicB n = homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 -
    9 * homBinaryRec (2 : ℤ) (-6) 1 n * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) -
    homBinaryRec (2 : ℤ) (-6) 1 n ^ 2 := rfl
lemma twoSixCubicC_def (n : ℕ) : twoSixCubicC n = homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 +
    7 * homBinaryRec (2 : ℤ) (-6) 1 n * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) -
    9 * homBinaryRec (2 : ℤ) (-6) 1 n ^ 2 := rfl
lemma twoSixCubicAlpha_def (n : ℕ) : twoSixCubicAlpha n =
    -(2 * bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) ^ 2 +
      0 * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) *
        bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) +
      10 * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) ^ 2) := rfl
lemma twoSixCubicBeta_def (n : ℕ) : twoSixCubicBeta n =
    -(1 * bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) ^ 2 +
      (-9) * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) *
        bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) +
      (-1) * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) ^ 2) := rfl
lemma twoSixCubicGamma_def (n : ℕ) : twoSixCubicGamma n =
    -(1 * bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) ^ 2 +
      7 * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) *
        bilateralBinaryRec (2 : ℚ) (-6) (-(n : ℤ)) +
      (-9) * bilateralBinaryRec (2 : ℚ) (-6) (-((n + 1 : ℕ) : ℤ)) ^ 2) := rfl
lemma twoSixCubicAlphaInt_def (n : ℕ) : twoSixCubicAlphaInt n =
    -10 * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 - 72 * homBinaryRec (2 : ℤ) (-6) 1 n ^ 2 := rfl
lemma twoSixCubicBetaInt_def (n : ℕ) : twoSixCubicBetaInt n =
    homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 +
    54 * homBinaryRec (2 : ℤ) (-6) 1 n * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) -
    36 * homBinaryRec (2 : ℤ) (-6) 1 n ^ 2 := rfl
lemma twoSixCubicGammaInt_def (n : ℕ) : twoSixCubicGammaInt n =
    9 * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 -
    42 * homBinaryRec (2 : ℤ) (-6) 1 n * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) -
    36 * homBinaryRec (2 : ℤ) (-6) 1 n ^ 2 := rfl

@[simp, grind =] theorem twoSixCubicA_zero : twoSixCubicA 0 = 2 := rfl
@[simp, grind =] theorem twoSixCubicA_one : twoSixCubicA 1 = 18 := rfl
@[simp, grind =] theorem twoSixCubicB_zero : twoSixCubicB 0 = 1 := rfl
@[simp, grind =] theorem twoSixCubicB_one : twoSixCubicB 1 = -15 := rfl
@[simp, grind =] theorem twoSixCubicC_zero : twoSixCubicC 0 = 1 := rfl
@[simp, grind =] theorem twoSixCubicC_one : twoSixCubicC 1 = 9 := rfl
@[simp, grind =] theorem twoSixCubicAlphaInt_zero : twoSixCubicAlphaInt 0 = -10 := rfl
@[simp, grind =] theorem twoSixCubicAlphaInt_one : twoSixCubicAlphaInt 1 = -112 := rfl
@[simp, grind =] theorem twoSixCubicBetaInt_zero : twoSixCubicBetaInt 0 = 1 := rfl
@[simp, grind =] theorem twoSixCubicBetaInt_one : twoSixCubicBetaInt 1 = 76 := rfl
@[simp, grind =] theorem twoSixCubicGammaInt_zero : twoSixCubicGammaInt 0 = 9 := rfl
@[simp, grind =] theorem twoSixCubicGammaInt_one : twoSixCubicGammaInt 1 = -84 := rfl

/-- Multiplying the rational negative-index sequences `twoSixCubicAlpha`, `twoSixCubicBeta`,
`twoSixCubicGamma` by $6^{2(n + 1)}$ clears denominators to the integer sequences
`twoSixCubicAlphaInt`, `twoSixCubicBetaInt`, `twoSixCubicGammaInt`. -/
theorem twoSixCubic_mul_pow_eq_int (n : ℕ) :
    (6 : ℚ) ^ (2 * (n + 1)) * twoSixCubicAlpha n = (twoSixCubicAlphaInt n : ℚ) ∧
    (6 : ℚ) ^ (2 * (n + 1)) * twoSixCubicBeta n = (twoSixCubicBetaInt n : ℚ) ∧
    (6 : ℚ) ^ (2 * (n + 1)) * twoSixCubicGamma n = (twoSixCubicGammaInt n : ℚ) := by
  have hsq : (-6 : ℚ) ^ (2 * (n + 1)) = (6 : ℚ) ^ (2 * (n + 1)) := by
    rw [pow_mul, show (-6 : ℚ) ^ 2 = (6 : ℚ) ^ 2 by norm_num, ← pow_mul]
  refine ⟨?_, ?_, ?_⟩
  · have h := bilateralBinaryRec_quad_mul_pow_eq_int 2 (-6) 2 0 10 (by norm_num) n
    rw [twoSixCubicAlpha_def, twoSixCubicAlphaInt_def]
    push_cast at h ⊢
    rw [hsq] at h
    convert h using 1; ring
  · have h := bilateralBinaryRec_quad_mul_pow_eq_int 2 (-6) 1 (-9) (-1) (by norm_num) n
    rw [twoSixCubicBeta_def, twoSixCubicBetaInt_def]
    push_cast at h ⊢
    rw [hsq] at h
    convert h using 1; ring
  · have h := bilateralBinaryRec_quad_mul_pow_eq_int 2 (-6) 1 7 (-9) (by norm_num) n
    rw [twoSixCubicGamma_def, twoSixCubicGammaInt_def]
    push_cast at h ⊢
    rw [hsq] at h
    convert h using 1; ring

/-- Formal Laurent series identities at $0$ and $\infty$ over any field $K$ (with $(6 : K) \ne 0$
for the expansion at $\infty$) for the $2 \cdot 6^n$ cubic family. -/
theorem twoSixCubic_laurentSeries {K : Type*} [Field K] (h6 : (6 : K) ≠ 0) :
    let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    ((quadSeries (2 : K) 22 60 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) 2 (-12) (-216) : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (twoSixCubicA n : K)) : LaurentSeries K) ∧
    ((quadSeries (1 : K) (-13) (-6) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) 2 (-12) (-216) : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (twoSixCubicB n : K)) : LaurentSeries K) ∧
    ((quadSeries (1 : K) 11 (-54) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) 2 (-12) (-216) : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (twoSixCubicC n : K)) : LaurentSeries K) ∧
    (HahnSeries.C (2 : K) + HahnSeries.C 22 * X_L⁻¹ + HahnSeries.C 60 * X_L⁻¹ ^ 2) /
        (HahnSeries.C (1 : K) + HahnSeries.C 2 * X_L⁻¹ + HahnSeries.C (-12) * X_L⁻¹ ^ 2 +
          HahnSeries.C (-216) * X_L⁻¹ ^ 3) =
      X_L * (PowerSeries.mk (fun n ↦ (twoSixCubicAlpha n : K)) : LaurentSeries K) ∧
    (HahnSeries.C (1 : K) + HahnSeries.C (-13) * X_L⁻¹ + HahnSeries.C (-6) * X_L⁻¹ ^ 2) /
        (HahnSeries.C (1 : K) + HahnSeries.C 2 * X_L⁻¹ + HahnSeries.C (-12) * X_L⁻¹ ^ 2 +
          HahnSeries.C (-216) * X_L⁻¹ ^ 3) =
      X_L * (PowerSeries.mk (fun n ↦ (twoSixCubicBeta n : K)) : LaurentSeries K) ∧
    (HahnSeries.C (1 : K) + HahnSeries.C 11 * X_L⁻¹ + HahnSeries.C (-54) * X_L⁻¹ ^ 2) /
        (HahnSeries.C (1 : K) + HahnSeries.C 2 * X_L⁻¹ + HahnSeries.C (-12) * X_L⁻¹ ^ 2 +
          HahnSeries.C (-216) * X_L⁻¹ ^ 3) =
      X_L * (PowerSeries.mk (fun n ↦ (twoSixCubicGamma n : K)) : LaurentSeries K) := by
  have hneg6 : (-6 : K) ≠ 0 := neg_ne_zero.mpr h6
  have hsq : ∀ n, (-6 : K) ^ (2 * (n + 1)) = (6 : K) ^ (2 * (n + 1)) := fun n ↦ by
    rw [pow_mul, pow_mul, show (-6 : K) ^ 2 = (6 : K) ^ 2 by ring]
  refine ⟨
    t6_laurent_of_quad (2 : K) (-6) 2 0 10 (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun n ↦ by
        rw [twoSixCubicA_def]; push_cast
        rw [homBinaryRec_two_negSix_cast n, homBinaryRec_two_negSix_cast (n + 1)]; ring),
    t6_laurent_of_quad (2 : K) (-6) 1 (-9) (-1) (by ring) (by ring) (by ring) rfl (by ring)
      (by ring) (fun n ↦ by
        rw [twoSixCubicB_def]; push_cast
        rw [homBinaryRec_two_negSix_cast n, homBinaryRec_two_negSix_cast (n + 1)]; ring),
    t6_laurent_of_quad (2 : K) (-6) 1 7 (-9) (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun n ↦ by
        rw [twoSixCubicC_def]; push_cast
        rw [homBinaryRec_two_negSix_cast n, homBinaryRec_two_negSix_cast (n + 1)]; ring),
    t6_laurentRev_of_quad (2 : K) (-6) 2 0 10 hneg6 (by ring) (by ring) (by ring) rfl (by ring)
      (by ring) (α := fun n ↦ (twoSixCubicAlpha n : K)) (fun n ↦ by
        rw [t6_rat_cast_eq_div_of_mul_eq (by simpa using h6) (2 * (n + 1))
            (twoSixCubic_mul_pow_eq_int n).1,
          twoSixCubicAlphaInt_def]
        have hcast := t6_bilateral_quad_cast 2 (-6) 2 0 10 (by simpa using hneg6) n
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] at hcast
        rw [hcast, hsq n]
        push_cast; ring),
    t6_laurentRev_of_quad (2 : K) (-6) 1 (-9) (-1) hneg6 (by ring) (by ring) (by ring) rfl (by ring)
      (by ring) (α := fun n ↦ (twoSixCubicBeta n : K)) (fun n ↦ by
        rw [t6_rat_cast_eq_div_of_mul_eq (by simpa using h6) (2 * (n + 1))
            (twoSixCubic_mul_pow_eq_int n).2.1,
          twoSixCubicBetaInt_def]
        have hcast := t6_bilateral_quad_cast 2 (-6) 1 (-9) (-1) (by simpa using hneg6) n
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at hcast
        rw [hcast, hsq n]
        push_cast; ring),
    t6_laurentRev_of_quad (2 : K) (-6) 1 7 (-9) hneg6 (by ring) (by ring) (by ring) rfl (by ring)
      (by ring) (α := fun n ↦ (twoSixCubicGamma n : K)) (fun n ↦ by
        rw [t6_rat_cast_eq_div_of_mul_eq (by simpa using h6) (2 * (n + 1))
            (twoSixCubic_mul_pow_eq_int n).2.2,
          twoSixCubicGammaInt_def]
        have hcast := t6_bilateral_quad_cast 2 (-6) 1 7 (-9) (by simpa using hneg6) n
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at hcast
        rw [hcast, hsq n]
        push_cast; ring)⟩

/-- Real-analytic generating function expansions near $0$ and as $x \to +\infty$ for the
$2 \cdot 6^n$ cubic family. -/
theorem twoSixCubic_hasSum :
    (∀ᶠ x : ℝ in nhds (0 : ℝ),
      HasSum (fun n ↦ (twoSixCubicA n : ℝ) * x ^ n)
        ((2 + 22 * x + 60 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)) ∧
      HasSum (fun n ↦ (twoSixCubicB n : ℝ) * x ^ n)
        ((1 - 13 * x - 6 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)) ∧
      HasSum (fun n ↦ (twoSixCubicC n : ℝ) * x ^ n)
        ((1 + 11 * x - 54 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))) ∧
    (∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (twoSixCubicAlpha ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 + 22 * x + 60 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)) ∧
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (twoSixCubicBeta ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((1 - 13 * x - 6 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)) ∧
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (twoSixCubicGamma ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((1 + 11 * x - 54 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))) := by
  refine ⟨?_, ?_⟩
  · simp only [Filter.eventually_and]
    exact ⟨
      t6_hasSum_int_of_quad 2 (-6) 2 0 10
        (f := fun x ↦ (2 + 22 * x + 60 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))
        (fun n ↦ by rw [twoSixCubicA_def]; ring) (fun _ ↦ by push_cast; ring),
      t6_hasSum_int_of_quad 2 (-6) 1 (-9) (-1)
        (f := fun x ↦ (1 - 13 * x - 6 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))
        (fun n ↦ by rw [twoSixCubicB_def]; ring) (fun _ ↦ by push_cast; ring),
      t6_hasSum_int_of_quad 2 (-6) 1 7 (-9)
        (f := fun x ↦ (1 + 11 * x - 54 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))
        (fun n ↦ by rw [twoSixCubicC_def]; ring) (fun _ ↦ by push_cast; ring)⟩
  · simp only [Filter.eventually_and]
    exact ⟨
      t6_hasSum_rat_Ici_of_quad_neg 2 (-6) 2 0 10 (by norm_num)
        (α := twoSixCubicAlpha)
        (f := fun x ↦ (2 + 22 * x + 60 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))
        (fun n ↦ by
          rw [twoSixCubicAlpha_def]
          simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero])
        (fun _ ↦ by push_cast; ring),
      t6_hasSum_rat_Ici_of_quad_neg 2 (-6) 1 (-9) (-1) (by norm_num)
        (α := twoSixCubicBeta)
        (f := fun x ↦ (1 - 13 * x - 6 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))
        (fun n ↦ by
          rw [twoSixCubicBeta_def]
          simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one])
        (fun _ ↦ by push_cast; ring),
      t6_hasSum_rat_Ici_of_quad_neg 2 (-6) 1 7 (-9) (by norm_num)
        (α := twoSixCubicGamma)
        (f := fun x ↦ (1 + 11 * x - 54 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))
        (fun n ↦ by
          rw [twoSixCubicGamma_def]
          simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one])
        (fun _ ↦ by push_cast; ring)⟩

/-- Unconditional positive-index cubic identity $a_n^3 + b_n^3 = c_n^3 + (2 \cdot 6^n)^3$ for
the $2 \cdot 6^n$ cubic family. -/
theorem twoSixCubic_sum_pow_three (n : ℕ) :
    twoSixCubicA n ^ 3 + twoSixCubicB n ^ 3 = twoSixCubicC n ^ 3 + (2 * (6 : ℤ) ^ n) ^ 3 := by
  have hd := (twoSix_cassini (R := ℤ) n).2
  rw [twoSixCubicA_def, twoSixCubicB_def, twoSixCubicC_def, ← hd]
  linear_combination
    hirschhorn_craig_parametric_cubes (homBinaryRec (2 : ℤ) (-6) 1 (n + 1))
      (homBinaryRec (2 : ℤ) (-6) 1 n)

/-- Unconditional denominator-cleared negative-index cubic identity
$\tilde{\alpha}_n^3 + \tilde{\beta}_n^3 = \tilde{\gamma}_n^3 - (2 \cdot 6^{n + 1})^3$ over
$\mathbb{Z}$. -/
theorem twoSixCubic_negInt_sum_pow_three (n : ℕ) :
    twoSixCubicAlphaInt n ^ 3 + twoSixCubicBetaInt n ^ 3 =
      twoSixCubicGammaInt n ^ 3 - (2 * (6 : ℤ) ^ (n + 1)) ^ 3 := by
  have hc := homBinaryRec_cassini (2 : ℤ) (-6) n
  have hd : 12 * homBinaryRec (2 : ℤ) (-6) 1 n ^ 2 -
      4 * homBinaryRec (2 : ℤ) (-6) 1 n * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) +
      2 * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 = 2 * (6 : ℤ) ^ n := by
    rw [show (-(-6 : ℤ)) = 6 by norm_num] at hc
    rw [homBinaryRec_add_two] at hc
    linear_combination 2 * hc
  have hhc := hirschhorn_craig_parametric_cubes (6 * homBinaryRec (2 : ℤ) (-6) 1 n)
    (homBinaryRec (2 : ℤ) (-6) 1 (n + 1))
  have ha : -twoSixCubicAlphaInt n = 2 * (6 * homBinaryRec (2 : ℤ) (-6) 1 n) ^ 2 +
      10 * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 := by
    rw [twoSixCubicAlphaInt_def]; ring
  have hb : -twoSixCubicBetaInt n = (6 * homBinaryRec (2 : ℤ) (-6) 1 n) ^ 2 -
      9 * (6 * homBinaryRec (2 : ℤ) (-6) 1 n) * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) -
      homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 := by
    rw [twoSixCubicBetaInt_def]; ring
  have hc' : -twoSixCubicGammaInt n = (6 * homBinaryRec (2 : ℤ) (-6) 1 n) ^ 2 +
      7 * (6 * homBinaryRec (2 : ℤ) (-6) 1 n) * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) -
      9 * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 := by
    rw [twoSixCubicGammaInt_def]; ring
  have h4 : 2 * (6 : ℤ) ^ (n + 1) = 2 * (6 * homBinaryRec (2 : ℤ) (-6) 1 n) ^ 2 -
      4 * (6 * homBinaryRec (2 : ℤ) (-6) 1 n) * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) +
      12 * homBinaryRec (2 : ℤ) (-6) 1 (n + 1) ^ 2 := by
    rw [pow_succ]; linear_combination -6 * hd
  rw [← ha, ← hb, ← hc', ← h4] at hhc
  linear_combination hhc

/-- Repaired negative-index rational cubic identity
$\alpha_n^3 + \beta_n^3 = \gamma_n^3 - (2 / 6^{n + 1})^3$ for the $2 \cdot 6^n$ cubic family. -/
theorem twoSixCubic_neg_sum_pow_three (n : ℕ) :
    twoSixCubicAlpha n ^ 3 + twoSixCubicBeta n ^ 3 =
      twoSixCubicGamma n ^ 3 - (2 / (6 : ℚ) ^ (n + 1)) ^ 3 := by
  have hpow : (6 : ℚ) ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmul := twoSixCubic_mul_pow_eq_int n
  have hint := congrArg (Int.cast : ℤ → ℚ) (twoSixCubic_negInt_sum_pow_three n)
  push_cast at hint
  rw [← hmul.1, ← hmul.2.1, ← hmul.2.2] at hint
  have h6 : ((6 : ℚ) ^ (2 * (n + 1))) ^ 3 * (2 / (6 : ℚ) ^ (n + 1)) ^ 3 =
      (2 * (6 : ℚ) ^ (n + 1)) ^ 3 := by
    rw [← mul_pow, show (6 : ℚ) ^ (2 * (n + 1)) = ((6 : ℚ) ^ (n + 1)) ^ 2 by
      rw [mul_comm, pow_mul]]
    congr 1; field_simp
  apply mul_left_cancel₀ (pow_ne_zero 3 hpow)
  linear_combination hint + h6

/-- Numerical examples at $n = 1, 2, 3, 4$ for the positive-index $2 \cdot 6^n$ cubic family. -/
theorem twoSixCubic_examples :
    (twoSixCubicA 1, twoSixCubicB 1, twoSixCubicC 1, 2 * (6 : ℤ) ^ 1) = (18, -15, 9, 12) ∧
    (twoSixCubicA 2, twoSixCubicB 2, twoSixCubicC 2, 2 * (6 : ℤ) ^ 2) = (48, 36, -60, 72) ∧
    (twoSixCubicA 3, twoSixCubicB 3, twoSixCubicC 3, 2 * (6 : ℤ) ^ 3) = (552, -36, 444, 432) ∧
    (twoSixCubicA 4, twoSixCubicB 4, twoSixCubicC 4, 2 * (6 : ℤ) ^ 4) =
      (3360, -2736, 336, 2592) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;>
    simp [twoSixCubicA_def, twoSixCubicB_def, twoSixCubicC_def]

/-- Numerical examples at $n = 1, 2$ for the cleared-denominator negative-index $2 \cdot 6^n$
cubic family. -/
theorem twoSixCubic_neg_examples :
    (twoSixCubicAlphaInt 1, twoSixCubicBetaInt 1, twoSixCubicGammaInt 1,
        2 * (6 : ℤ) ^ (1 + 1)) = (-112, 76, -84, 72) ∧
    (twoSixCubicAlphaInt 2, twoSixCubicBetaInt 2, twoSixCubicGammaInt 2,
        2 * (6 : ℤ) ^ (2 + 1)) = (-328, -356, 60, 432) := by
  refine ⟨by norm_num, ?_⟩
  simp [twoSixCubicAlphaInt_def, twoSixCubicBetaInt_def, twoSixCubicGammaInt_def]

/-- The positive-index $2 \cdot 6^n$ cubic family produces infinitely many distinct $4$-tuple
integer solutions to $A^3 + B^3 = C^3 + D^3$. -/
theorem twoSixCubic_infinite :
    (Set.range fun n ↦ (twoSixCubicA n, twoSixCubicB n,
      twoSixCubicC n, 2 * (6 : ℤ) ^ n)).Infinite :=
  Set.infinite_range_of_injective fun m n h ↦ by
    have h4 := congrArg (fun t : ℤ × ℤ × ℤ × ℤ ↦ t.2.2.2) h
    have hpow : (6 : ℤ) ^ m = (6 : ℤ) ^ n := by dsimp only at h4; linarith
    exact pow_right_injective₀ (by norm_num : (0 : ℤ) < 6) (by norm_num : (6 : ℤ) ≠ 1) hpow

/-- The negative-index $2 \cdot 6^n$ cubic family produces infinitely many distinct $4$-tuple
rational solutions to $\alpha^3 + \beta^3 = \gamma^3 - \delta^3$. -/
theorem twoSixCubic_neg_infinite :
    (Set.range fun n ↦ (twoSixCubicAlpha n, twoSixCubicBeta n,
      twoSixCubicGamma n, 2 / (6 : ℚ) ^ (n + 1))).Infinite :=
  Set.infinite_range_of_injective fun m n h ↦ by
    have h4 := congrArg (fun t : ℚ × ℚ × ℚ × ℚ ↦ t.2.2.2) h
    have hpow : (6 : ℚ) ^ (m + 1) = (6 : ℚ) ^ (n + 1) := by
      have h' : (2 : ℚ) / (6 : ℚ) ^ (m + 1) = 2 / (6 : ℚ) ^ (n + 1) := h4
      have h'' : (2 : ℚ) * ((6 : ℚ) ^ (m + 1))⁻¹ = 2 * ((6 : ℚ) ^ (n + 1))⁻¹ := by
        simpa [div_eq_mul_inv] using h'
      have hinv : ((6 : ℚ) ^ (m + 1))⁻¹ = ((6 : ℚ) ^ (n + 1))⁻¹ := by linarith
      exact inv_inj.mp hinv
    have hinj := pow_right_injective₀ (by norm_num : (0 : ℚ) < 6) (by norm_num : (6 : ℚ) ≠ 1) hpow
    omega

/-- The cleared-denominator negative-index $2 \cdot 6^n$ cubic family produces infinitely many
distinct $4$-tuple integer solutions. -/
theorem twoSixCubic_negInt_infinite :
    (Set.range fun n ↦ (twoSixCubicAlphaInt n, twoSixCubicBetaInt n,
      twoSixCubicGammaInt n, 2 * (6 : ℤ) ^ (n + 1))).Infinite :=
  Set.infinite_range_of_injective fun m n h ↦ by
    have h4 := congrArg (fun t : ℤ × ℤ × ℤ × ℤ ↦ t.2.2.2) h
    have hpow : (6 : ℤ) ^ (m + 1) = (6 : ℤ) ^ (n + 1) := by dsimp only at h4; linarith
    have hinj := pow_right_injective₀ (by norm_num : (0 : ℤ) < 6) (by norm_num : (6 : ℤ) ≠ 1) hpow
    omega

/-- Positive-index formal power series formulation of the $2 \cdot 6^n$ cubic family over any
commutative ring $R$. -/
theorem two_six_cubic_pos_powerSeries {R : Type*} [CommRing R] {a b c : ℕ → R}
    (ha : cubicSeries 1 2 (-12) (-216) * PowerSeries.mk a = quadSeries 2 22 60)
    (hb : cubicSeries 1 2 (-12) (-216) * PowerSeries.mk b = quadSeries 1 (-13) (-6))
    (hc : cubicSeries 1 2 (-12) (-216) * PowerSeries.mk c = quadSeries 1 11 (-54)) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + (2 * (6 : R) ^ n) ^ 3 := by
  have ha' := t6_eq_quad_of_cubic_mk (2 : R) (-6) 2 0 10
    (t6_cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) ha) n
  have hb' := t6_eq_quad_of_cubic_mk (2 : R) (-6) 1 (-9) (-1)
    (t6_cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hb) n
  have hc' := t6_eq_quad_of_cubic_mk (2 : R) (-6) 1 7 (-9)
    (t6_cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hc) n
  have hd := (twoSix_cassini (R := R) n).2
  rw [ha', hb', hc', ← hd]
  linear_combination
    hirschhorn_craig_parametric_cubes (homBinaryRec (2 : R) (-6) 1 (n + 1))
      (homBinaryRec (2 : R) (-6) 1 n)

/-- Formal power series formulation of the $2 \cdot 6^n$ cubic family (positive-index and repaired
negative-index parts) over any field $K$ with $(6 : K) \ne 0$. -/
theorem two_six_cubic_powerSeries {K : Type*} [Field K] (h6 : (6 : K) ≠ 0)
    {a b c α β γ : ℕ → K}
    (ha : cubicSeries 1 2 (-12) (-216) * PowerSeries.mk a = quadSeries 2 22 60)
    (hb : cubicSeries 1 2 (-12) (-216) * PowerSeries.mk b = quadSeries 1 (-13) (-6))
    (hc : cubicSeries 1 2 (-12) (-216) * PowerSeries.mk c = quadSeries 1 11 (-54))
    (hα : cubicSeries (-216) (-12) 2 1 * PowerSeries.mk α = quadSeries 60 22 2)
    (hβ : cubicSeries (-216) (-12) 2 1 * PowerSeries.mk β = quadSeries (-6) (-13) 1)
    (hγ : cubicSeries (-216) (-12) 2 1 * PowerSeries.mk γ = quadSeries (-54) 11 1) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + (2 * (6 : K) ^ n) ^ 3 ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 - (2 / (6 : K) ^ (n + 1)) ^ 3 := by
  refine ⟨two_six_cubic_pos_powerSeries ha hb hc n, ?_⟩
  have hneg6 : (-6 : K) ≠ 0 := neg_ne_zero.mpr h6
  have hα' := t6_eq_quad_of_cubicRev_mk (u := (2 : K)) hneg6 2 0 10
    (t6_cubic_rw (by ring) (by ring) (by ring) rfl (by ring) (by ring) rfl hα) n
  have hβ' := t6_eq_quad_of_cubicRev_mk (u := (2 : K)) hneg6 1 (-9) (-1)
    (t6_cubic_rw (by ring) (by ring) (by ring) rfl (by ring) (by ring) rfl hβ) n
  have hγ' := t6_eq_quad_of_cubicRev_mk (u := (2 : K)) hneg6 1 7 (-9)
    (t6_cubic_rw (by ring) (by ring) (by ring) rfl (by ring) (by ring) rfl hγ) n
  have hαc := t6_bilateral_quad_cast 2 (-6) 2 0 10 (by simpa using hneg6) n
  have hβc := t6_bilateral_quad_cast 2 (-6) 1 (-9) (-1) (by simpa using hneg6) n
  have hγc := t6_bilateral_quad_cast 2 (-6) 1 7 (-9) (by simpa using hneg6) n
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero] at hαc hβc hγc
  rw [hα', hαc, hβ', hβc, hγ', hγc]
  have hint := congrArg (Int.cast : ℤ → K) (twoSixCubic_negInt_sum_pow_three n)
  rw [twoSixCubicAlphaInt_def, twoSixCubicBetaInt_def, twoSixCubicGammaInt_def] at hint
  push_cast at hint ⊢
  have hsq : (-6 : K) ^ (2 * (n + 1)) = (6 : K) ^ (2 * (n + 1)) := by
    rw [pow_mul, pow_mul, show (-6 : K) ^ 2 = (6 : K) ^ 2 by ring]
  have h6d : (2 : K) / (6 : K) ^ (n + 1) = (2 * (6 : K) ^ (n + 1)) / (6 : K) ^ (2 * (n + 1)) := by
    rw [show (6 : K) ^ (2 * (n + 1)) = ((6 : K) ^ (n + 1)) ^ 2 by rw [mul_comm, pow_mul]]
    field_simp [h6]
  have hpow : (6 : K) ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ h6
  rw [hsq, h6d]
  field_simp [hpow]
  linear_combination hint

/-- Formal Laurent series formulation of the $2 \cdot 6^n$ cubic family over any field $K$ with
$(6 : K) \ne 0$. -/
theorem two_six_cubic_laurentSeries {K : Type*} [Field K] (h6 : (6 : K) ≠ 0)
    {a b c α β γ : ℕ → K}
    (ha : ((quadSeries (2 : K) 22 60 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) 2 (-12) (-216) : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk a : LaurentSeries K))
    (hb : ((quadSeries (1 : K) (-13) (-6) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) 2 (-12) (-216) : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk b : LaurentSeries K))
    (hc : ((quadSeries (1 : K) 11 (-54) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) 2 (-12) (-216) : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk c : LaurentSeries K))
    (hα : let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (HahnSeries.C (2 : K) + HahnSeries.C 22 * X_L⁻¹ + HahnSeries.C 60 * X_L⁻¹ ^ 2) /
          (HahnSeries.C (1 : K) + HahnSeries.C 2 * X_L⁻¹ + HahnSeries.C (-12) * X_L⁻¹ ^ 2 +
            HahnSeries.C (-216) * X_L⁻¹ ^ 3) =
        X_L * (PowerSeries.mk α : LaurentSeries K))
    (hβ : let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (HahnSeries.C (1 : K) + HahnSeries.C (-13) * X_L⁻¹ + HahnSeries.C (-6) * X_L⁻¹ ^ 2) /
          (HahnSeries.C (1 : K) + HahnSeries.C 2 * X_L⁻¹ + HahnSeries.C (-12) * X_L⁻¹ ^ 2 +
            HahnSeries.C (-216) * X_L⁻¹ ^ 3) =
        X_L * (PowerSeries.mk β : LaurentSeries K))
    (hγ : let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (HahnSeries.C (1 : K) + HahnSeries.C 11 * X_L⁻¹ + HahnSeries.C (-54) * X_L⁻¹ ^ 2) /
          (HahnSeries.C (1 : K) + HahnSeries.C 2 * X_L⁻¹ + HahnSeries.C (-12) * X_L⁻¹ ^ 2 +
            HahnSeries.C (-216) * X_L⁻¹ ^ 3) =
        X_L * (PowerSeries.mk γ : LaurentSeries K)) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + (2 * (6 : K) ^ n) ^ 3 ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 - (2 / (6 : K) ^ (n + 1)) ^ 3 := by
  have hm216 : (-216 : K) ≠ 0 := by
    rw [show (-216 : K) = -((6 : K) ^ 3) by ring]
    exact neg_ne_zero.mpr (pow_ne_zero 3 h6)
  exact two_six_cubic_powerSeries h6
    ((laurentSeries_div_eq_mk_iff one_ne_zero 2 (-12) (-216) 2 22 60 a).1 ha)
    ((laurentSeries_div_eq_mk_iff one_ne_zero 2 (-12) (-216) 1 (-13) (-6) b).1 hb)
    ((laurentSeries_div_eq_mk_iff one_ne_zero 2 (-12) (-216) 1 11 (-54) c).1 hc)
    ((laurentSeries_inv_div_eq_X_mul_mk_iff hm216 1 2 (-12) 2 22 60 α).1 hα)
    ((laurentSeries_inv_div_eq_X_mul_mk_iff hm216 1 2 (-12) 1 (-13) (-6) β).1 hβ)
    ((laurentSeries_inv_div_eq_X_mul_mk_iff hm216 1 2 (-12) 1 11 (-54) γ).1 hγ) n

/-- Real-analytic generating function formulation of the $2 \cdot 6^n$ cubic family
(positive-index and repaired negative-index identities). -/
theorem two_six_cubic {a b c α β γ : ℕ → ℝ}
    (ha : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ a n * x ^ n)
      ((2 + 22 * x + 60 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)))
    (hb : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ b n * x ^ n)
      ((1 - 13 * x - 6 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)))
    (hc : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ c n * x ^ n)
      ((1 + 11 * x - 54 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)))
    (hα : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ α ((n : ℕ) - 1) * x ^ (-(n : ℤ)))
        ((2 + 22 * x + 60 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)))
    (hβ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ β ((n : ℕ) - 1) * x ^ (-(n : ℤ)))
        ((1 - 13 * x - 6 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)))
    (hγ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ γ ((n : ℕ) - 1) * x ^ (-(n : ℤ)))
        ((1 + 11 * x - 54 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + (2 * (6 : ℝ) ^ n) ^ 3 ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 - (2 / (6 : ℝ) ^ (n + 1)) ^ 3 :=
  two_six_cubic_powerSeries (by norm_num)
    (t6_cubic_mk_of_hasSum (fun _ ↦ by ring) ha)
    (t6_cubic_mk_of_hasSum (fun _ ↦ by ring) hb)
    (t6_cubic_mk_of_hasSum (fun _ ↦ by ring) hc)
    (t6_cubicRev_mk_of_hasSum_Ici (by norm_num) (fun _ ↦ by ring) hα)
    (t6_cubicRev_mk_of_hasSum_Ici (by norm_num) (fun _ ↦ by ring) hβ)
    (t6_cubicRev_mk_of_hasSum_Ici (by norm_num) (fun _ ↦ by ring) hγ) n

/-- Integer/rational formulation of the $2 \cdot 6^n$ cubic family. -/
theorem two_six_cubic_rat {a b c : ℕ → ℤ} {α β γ : ℕ → ℚ}
    (ha : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (a n : ℝ) * x ^ n)
      ((2 + 22 * x + 60 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)))
    (hb : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (b n : ℝ) * x ^ n)
      ((1 - 13 * x - 6 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)))
    (hc : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (c n : ℝ) * x ^ n)
      ((1 + 11 * x - 54 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)))
    (hα : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ (α ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 + 22 * x + 60 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)))
    (hβ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ (β ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((1 - 13 * x - 6 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)))
    (hγ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ (γ ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((1 + 11 * x - 54 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + (2 * (6 : ℤ) ^ n) ^ 3 ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 - (2 / (6 : ℚ) ^ (n + 1)) ^ 3 := by
  have h := two_six_cubic
    (a := fun m ↦ (a m : ℝ)) (b := fun m ↦ (b m : ℝ)) (c := fun m ↦ (c m : ℝ))
    (α := fun m ↦ (α m : ℝ)) (β := fun m ↦ (β m : ℝ)) (γ := fun m ↦ (γ m : ℝ))
    ha hb hc hα hβ hγ n
  exact ⟨by exact_mod_cast h.1, Rat.cast_injective (α := ℝ) (by push_cast; exact h.2)⟩

/-- Counterexample showing that the unshifted formula
$\alpha_n^3 + \beta_n^3 = \gamma_n^3 - (2 / 6^n)^3$ stated in `\eqref{2.6n}` of
`\label{gen 6^3n}` fails for every $n \ge 0$ on the concrete generating-function sequences
`twoSixCubicAlpha`, `twoSixCubicBeta`, `twoSixCubicGamma`. -/
theorem two_six_cubic_stated_delta_counterexample :
    (∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (twoSixCubicAlpha ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 + 22 * x + 60 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)) ∧
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (twoSixCubicBeta ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((1 - 13 * x - 6 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3)) ∧
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (twoSixCubicGamma ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((1 + 11 * x - 54 * x ^ 2) / (1 + 2 * x - 12 * x ^ 2 - 216 * x ^ 3))) ∧
    ∀ n : ℕ,
      twoSixCubicAlpha n ^ 3 + twoSixCubicBeta n ^ 3 ≠
        twoSixCubicGamma n ^ 3 - (2 / (6 : ℚ) ^ n) ^ 3 := by
  refine ⟨twoSixCubic_hasSum.2, fun n heq ↦ ?_⟩
  have htrue := twoSixCubic_neg_sum_pow_three n
  have hpow : (2 / (6 : ℚ) ^ n) ^ 3 = (2 / (6 : ℚ) ^ (n + 1)) ^ 3 := by linarith
  have h6 : (2 / (6 : ℚ) ^ (n + 1)) = (2 / (6 : ℚ) ^ n) * (1 / 6 : ℚ) := by
    rw [pow_succ]; ring
  rw [h6, mul_pow] at hpow
  have hdiff : (2 / (6 : ℚ) ^ n) ^ 3 * (1 - (1 / 6 : ℚ) ^ 3) = 0 := by linear_combination hpow
  have hnz1 : (2 / (6 : ℚ) ^ n) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (div_ne_zero (by norm_num) (pow_ne_zero n (by norm_num)))
  have hnz2 : (1 - (1 / 6 : ℚ) ^ 3) ≠ 0 := by norm_num
  exact mul_ne_zero hnz1 hnz2 hdiff

/-- Disproof of the third and fourth displayed numerical identities following `\label{gen 6^3n}`:
at $n = 3, 4$, the generating-function sequences `(a_3, b_3, c_3) = (552, -36, 444)` and
`(a_4, b_4, c_4) = (3360, -2736, 336)` satisfy `twoSixCubic_sum_pow_three` with `(2 * 6^n)^3`
($432^3$ and $2592^3$), whereas the displayed values `216^3` and `1296^3` (which omit the factor
of $2$) do not satisfy the cubic identity. -/
theorem twoSixCubic_stated_l270_counterexample :
    (twoSixCubicA 3, twoSixCubicB 3, twoSixCubicC 3, 2 * (6 : ℤ) ^ 3) = (552, -36, 444, 432) ∧
    (twoSixCubicA 4, twoSixCubicB 4, twoSixCubicC 4, 2 * (6 : ℤ) ^ 4) =
      (3360, -2736, 336, 2592) ∧
    (552 : ℤ) ^ 3 + (-36 : ℤ) ^ 3 ≠ 444 ^ 3 + 216 ^ 3 ∧
    (3360 : ℤ) ^ 3 + (-2736 : ℤ) ^ 3 ≠ 336 ^ 3 + 1296 ^ 3 := by
  refine ⟨twoSixCubic_examples.2.2.1, twoSixCubic_examples.2.2.2, ?_, ?_⟩ <;> norm_num

end Papers.arxiv_2309_00427
