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
# $(-9)^n$ Cubic Family for Euler's Diophantine Equation

This module formalizes the $(-9)^n$ cubic family (generating denominator
$1 - 58x - 522x^2 + 729x^3$), its denominator-cleared integer negative-index sequences,
infinitude results, analytic and formal-series generating-function characterizations, a
counterexample for the unshifted stated exponent $\delta_n = (-1/9)^n$, and the repaired identity
with $\delta_n = (-1/9)^{n + 1}$ from Archit Agarwal and Meghali Garg (`arXiv:2309.00427`).

## Main declarations

* `Papers.arxiv_2309_00427.negNine_cassini`, `Papers.arxiv_2309_00427.negNine_aux_powerSeries`,
  `Papers.arxiv_2309_00427.negNine_aux_laurentSeries`,
  `Papers.arxiv_2309_00427.negNine_aux_hasSum`: Cassini relation and quadratic generating
  functions for $W = \mathrm{homBinaryRec}\, (-7)\, 9\, 1$.
* `Papers.arxiv_2309_00427.negNineCubicA`, `Papers.arxiv_2309_00427.negNineCubicB`,
  `Papers.arxiv_2309_00427.negNineCubicC`, `Papers.arxiv_2309_00427.negNineCubicAlpha`,
  `Papers.arxiv_2309_00427.negNineCubicBeta`, `Papers.arxiv_2309_00427.negNineCubicGamma`,
  `Papers.arxiv_2309_00427.negNineCubicAlphaInt`,
  `Papers.arxiv_2309_00427.negNineCubicBetaInt`,
  `Papers.arxiv_2309_00427.negNineCubicGammaInt`: positive-index, negative-index rational, and
  cleared-denominator integer sequences.
* `Papers.arxiv_2309_00427.negNineCubic_mul_pow_eq_int`,
  `Papers.arxiv_2309_00427.negNineCubic_laurentSeries`,
  `Papers.arxiv_2309_00427.negNineCubic_hasSum`,
  `Papers.arxiv_2309_00427.negNineCubic_sum_pow_three`,
  `Papers.arxiv_2309_00427.negNineCubic_negInt_sum_pow_three`,
  `Papers.arxiv_2309_00427.negNineCubic_neg_sum_pow_three`,
  `Papers.arxiv_2309_00427.negNineCubic_examples`,
  `Papers.arxiv_2309_00427.negNineCubic_neg_examples`,
  `Papers.arxiv_2309_00427.negNineCubicC_strictMono`,
  `Papers.arxiv_2309_00427.negNineCubic_infinite`,
  `Papers.arxiv_2309_00427.negNineCubic_neg_infinite`,
  `Papers.arxiv_2309_00427.negNineCubic_negInt_infinite`:
  concrete identities, examples, strict monotonicity, and infinitude.
* `Papers.arxiv_2309_00427.neg_nine_cubic_pos_powerSeries`,
  `Papers.arxiv_2309_00427.neg_nine_cubic_powerSeries`,
  `Papers.arxiv_2309_00427.neg_nine_cubic_laurentSeries`,
  `Papers.arxiv_2309_00427.neg_nine_cubic`, `Papers.arxiv_2309_00427.neg_nine_cubic_rat`:
  power series, Laurent series, and real-analytic generating function theorems.
* `Papers.arxiv_2309_00427.neg_nine_cubic_stated_delta_counterexample`: proof that the stated
  unshifted formula $\alpha_n^3 + \beta_n^3 = \gamma_n^3 - ((-1/9)^n)^3$ fails for every $n \ge 0$.

## Source correspondence

* Section 2 (`\label{gen -9^3n}`, remark on
  multiplying by $9^{2(n + 1)}$) and Section 3: all declarations in this module.

## Formalization Notes

In `arXiv:2309.00427`, `\eqref{abc}` of `\label{gen -9^3n}` claims
$\alpha_n^3 + \beta_n^3 = \gamma_n^3 - \delta_n^3$ with $\delta_n = (-1/9)^n$, which fails for
every $n \ge 0$ (`neg_nine_cubic_stated_delta_counterexample`); the true identity holds with
$\delta_n = (-1/9)^{n + 1}$ (`negNineCubic_neg_sum_pow_three`, `neg_nine_cubic`). Minor Section 3
Binet prefactor slips ($-162, 648, -486$ instead of $-2, 8, -6$) are noted in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2309_00427

/-! ### Private generating-function and rational-cast helpers -/

private lemma n9_cubic_rw {R : Type*} [CommRing R]
    {q₀ q₁ q₂ q₃ q₀' q₁' q₂' q₃' p₀ p₁ p₂ p₀' p₁' p₂' : R} {a : ℕ → R}
    (hq₀ : q₀ = q₀') (hq₁ : q₁ = q₁') (hq₂ : q₂ = q₂') (hq₃ : q₃ = q₃')
    (hp₀ : p₀ = p₀') (hp₁ : p₁ = p₁') (hp₂ : p₂ = p₂')
    (h : cubicSeries q₀' q₁' q₂' q₃' * PowerSeries.mk a = quadSeries p₀' p₁' p₂') :
    cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂ := by
  subst hq₀ hq₁ hq₂ hq₃ hp₀ hp₁ hp₂; exact h

private lemma n9_eq_quad_of_cubic_mk {R : Type*} [CommRing R] (u v c₁ c₂ c₃ : R) {a : ℕ → R}
    (ha : cubicSeries 1 (-(u ^ 2 + v)) (-(v * (u ^ 2 + v))) (v ^ 3) * PowerSeries.mk a =
      quadSeries c₁ (c₂ * u + c₃ - c₁ * v) (-(c₃ * v))) (n : ℕ) :
    a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) +
      c₃ * homBinaryRec u v 1 n ^ 2 := by
  have hstd := lucasQuadDenom_mul_mk_quad u v c₁ c₂ c₃
  rw [lucasQuadDenom_def] at hstd
  exact congrFun (eq_of_cubicSeries_mul_mk_eq isUnit_one ha hstd) n

private lemma n9_cubic_mk_of_quad {R : Type*} [CommRing R] (u v c₁ c₂ c₃ : R) {a : ℕ → R}
    (ha : ∀ n, a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) + c₃ * homBinaryRec u v 1 n ^ 2) :
    cubicSeries 1 (-(u ^ 2 + v)) (-(v * (u ^ 2 + v))) (v ^ 3) * PowerSeries.mk a =
      quadSeries c₁ (c₂ * u + c₃ - c₁ * v) (-(c₃ * v)) := by
  rw [funext ha, ← lucasQuadDenom_def]; exact lucasQuadDenom_mul_mk_quad u v c₁ c₂ c₃

private lemma n9_eq_quad_of_cubicRev_mk {K : Type*} [Field K] {u v : K} (hv : v ≠ 0) (c₁ c₂ c₃ : K)
    {α : ℕ → K}
    (hα : cubicSeries (v ^ 3) (-(v * (u ^ 2 + v))) (-(u ^ 2 + v)) 1 * PowerSeries.mk α =
      quadSeries (-(c₃ * v)) (c₂ * u + c₃ - c₁ * v) c₁) (n : ℕ) :
    α n = -(c₁ * bilateralBinaryRec u v (-(n : ℤ)) ^ 2 +
      c₂ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) * bilateralBinaryRec u v (-(n : ℤ)) +
      c₃ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) ^ 2) := by
  have hstd := lucasQuadDenomRev_mul_mk_quad_neg (u := u) hv c₁ c₂ c₃
  rw [lucasQuadDenomRev_def] at hstd
  exact congrFun (eq_of_cubicSeries_mul_mk_eq (pow_ne_zero 3 hv).isUnit hα hstd) n

private lemma n9_cubicRev_mk_of_quad {K : Type*} [Field K] {u v : K} (hv : v ≠ 0) (c₁ c₂ c₃ : K)
    {α : ℕ → K}
    (hα : ∀ n, α n = -(c₁ * bilateralBinaryRec u v (-(n : ℤ)) ^ 2 +
      c₂ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) * bilateralBinaryRec u v (-(n : ℤ)) +
      c₃ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) ^ 2)) :
    cubicSeries (v ^ 3) (-(v * (u ^ 2 + v))) (-(u ^ 2 + v)) 1 * PowerSeries.mk α =
      quadSeries (-(c₃ * v)) (c₂ * u + c₃ - c₁ * v) c₁ := by
  rw [funext hα, ← lucasQuadDenomRev_def]
  exact lucasQuadDenomRev_mul_mk_quad_neg (u := u) hv c₁ c₂ c₃

private lemma n9_laurent_of_quad {K : Type*} [Field K] (u v c₁ c₂ c₃ : K)
    {q₁ q₂ q₃ p₀ p₁ p₂ : K} {a : ℕ → K}
    (hq₁ : q₁ = -(u ^ 2 + v)) (hq₂ : q₂ = -(v * (u ^ 2 + v))) (hq₃ : q₃ = v ^ 3)
    (hp₀ : p₀ = c₁) (hp₁ : p₁ = c₂ * u + c₃ - c₁ * v) (hp₂ : p₂ = -(c₃ * v))
    (ha : ∀ n, a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) + c₃ * homBinaryRec u v 1 n ^ 2) :
    ((quadSeries p₀ p₁ p₂ : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) q₁ q₂ q₃ : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk a : LaurentSeries K) :=
  (laurentSeries_div_eq_mk_iff one_ne_zero q₁ q₂ q₃ p₀ p₁ p₂ a).2
    (n9_cubic_rw rfl hq₁ hq₂ hq₃ hp₀ hp₁ hp₂ (n9_cubic_mk_of_quad u v c₁ c₂ c₃ ha))

private lemma n9_laurentRev_of_quad {K : Type*} [Field K] (u v c₁ c₂ c₃ : K)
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
    (n9_cubic_rw hq₃ hq₂ hq₁ rfl hp₂ hp₁ hp₀ (n9_cubicRev_mk_of_quad hv c₁ c₂ c₃ hα))

private lemma n9_hasSum_int_of_quad (u v c₁ c₂ c₃ : ℤ) {a : ℕ → ℤ} {f : ℝ → ℝ}
    (ha : ∀ n, a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) + c₃ * homBinaryRec u v 1 n ^ 2)
    (hf : ∀ x : ℝ, f x =
      ((c₁ : ℝ) + ((c₂ * u + c₃ - c₁ * v : ℤ) : ℝ) * x + ((-(c₃ * v) : ℤ) : ℝ) * x ^ 2) /
        (1 + ((-(u ^ 2 + v) : ℤ) : ℝ) * x + ((-(v * (u ^ 2 + v)) : ℤ) : ℝ) * x ^ 2 +
          ((v ^ 3 : ℤ) : ℝ) * x ^ 3)) :
    ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (a n : ℝ) * x ^ n) (f x) := by
  have hreal := (cubicSeries_mul_mk_map_iff (Int.castRingHom ℝ) Int.cast_injective
    1 (-(u ^ 2 + v)) (-(v * (u ^ 2 + v))) (v ^ 3) c₁ (c₂ * u + c₃ - c₁ * v) (-(c₃ * v)) a).2
    (n9_cubic_mk_of_quad u v c₁ c₂ c₃ ha)
  have hsum := (hasSum_at_zero_iff_cubicSeries_mul_mk_eq one_ne_zero
    ((-(u ^ 2 + v) : ℤ) : ℝ) ((-(v * (u ^ 2 + v)) : ℤ) : ℝ) ((v ^ 3 : ℤ) : ℝ)
    (c₁ : ℝ) ((c₂ * u + c₃ - c₁ * v : ℤ) : ℝ) ((-(c₃ * v) : ℤ) : ℝ) (fun n ↦ (a n : ℝ))).2
    (by simpa using hreal)
  exact hsum.mono fun x hx ↦ (hf x).symm ▸ hx

private lemma n9_hasSum_rat_Ici_of_quad_neg (u v c₁ c₂ c₃ : ℤ) (hv : v ≠ 0) {α : ℕ → ℚ}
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
    have hraw := n9_cubicRev_mk_of_quad (u := (u : ℚ)) (v := (v : ℚ)) hvq c₁ c₂ c₃ hα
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

private lemma n9_cubic_mk_of_hasSum {q₁ q₂ q₃ p₀ p₁ p₂ : ℝ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ x : ℝ, f x =
      (p₀ + p₁ * x + p₂ * x ^ 2) / (1 + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3))
    (ha : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ a n * x ^ n) (f x)) :
    cubicSeries 1 q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂ := by
  rw [← hasSum_at_zero_iff_cubicSeries_mul_mk_eq one_ne_zero q₁ q₂ q₃ p₀ p₁ p₂ a]
  exact ha.mono fun x hx ↦ (hf x) ▸ hx

private lemma n9_cubicRev_mk_of_hasSum_Ici {q₁ q₂ q₃ p₀ p₁ p₂ : ℝ} (hq₃ : q₃ ≠ 0) {f : ℝ → ℝ}
    {α : ℕ → ℝ}
    (hf : ∀ x : ℝ, f x =
      (p₀ + p₁ * x + p₂ * x ^ 2) / (1 + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3))
    (hα : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ α ((n : ℕ) - 1) * x ^ (-(n : ℤ))) (f x)) :
    cubicSeries q₃ q₂ q₁ 1 * PowerSeries.mk α = quadSeries p₂ p₁ p₀ := by
  rw [← hasSum_atTop_iff_cubicSeries_rev_mul_mk_eq hq₃ 1 q₁ q₂ p₀ p₁ p₂ α]
  exact hα.mono fun x hx ↦ (hasSum_Ici_one_zpow_neg_iff α x _).1 ((hf x) ▸ hx)

private lemma n9_bilateral_quad_cast {K : Type*} [Field K] (u v c₁ c₂ c₃ : ℤ) (hv : (v : K) ≠ 0)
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

private lemma rat_cast_eq_div_of_mul_eq {K : Type*} [Field K] {d : ℕ} (hd : (d : K) ≠ 0)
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

/-! ### $(-9)^n$ cubic family ($1 - 58x - 522x^2 + 729x^3$) -/

private lemma homBinaryRec_negSeven_nine_cast {K : Type*} [Field K] (k : ℕ) :
    ((homBinaryRec (-7 : ℤ) 9 1 k : ℤ) : K) = homBinaryRec (-7 : K) 9 1 k := by
  have h := homBinaryRec_map (Int.castRingHom K) (-7) 9 1 k
  simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat, Int.cast_one] at h
  exact h

/-- Cassini and companion identities for $W = \mathrm{homBinaryRec}\, (-7)\, 9\, 1$ over any
commutative ring $R$: $W_{n + 1}^2 - W_n W_{n + 2} = (-9)^n$ and
$W_{n + 1}^2 + 7 W_n W_{n + 1} - 9 W_n^2 = (-9)^n$. -/
theorem negNine_cassini {R : Type*} [CommRing R] (n : ℕ) :
    (homBinaryRec (-7 : R) 9 1 (n + 1) ^ 2 -
        homBinaryRec (-7 : R) 9 1 n * homBinaryRec (-7 : R) 9 1 (n + 2) = (-9 : R) ^ n) ∧
    (homBinaryRec (-7 : R) 9 1 (n + 1) ^ 2 +
        7 * homBinaryRec (-7 : R) 9 1 n * homBinaryRec (-7 : R) 9 1 (n + 1) -
        9 * homBinaryRec (-7 : R) 9 1 n ^ 2 = (-9 : R) ^ n) := by
  have hc := homBinaryRec_cassini (-7 : R) 9 n
  have h1 : homBinaryRec (-7 : R) 9 1 (n + 1) ^ 2 +
      7 * homBinaryRec (-7 : R) 9 1 n * homBinaryRec (-7 : R) 9 1 (n + 1) -
      9 * homBinaryRec (-7 : R) 9 1 n ^ 2 = (-9 : R) ^ n := by
    rw [homBinaryRec_add_two] at hc
    linear_combination hc
  exact ⟨hc, h1⟩

/-- Formal power series identities for $W_n^2$ and $W_n W_{n + 1}$ where
$W = \mathrm{homBinaryRec}\, (-7)\, 9\, 1$ over any commutative ring $R$, with denominator
$1 - 58X - 522X^2 + 729X^3$. -/
theorem negNine_aux_powerSeries {R : Type*} [CommRing R] :
    cubicSeries (1 : R) (-58) (-522) 729 *
        PowerSeries.mk (fun n ↦ homBinaryRec (-7 : R) 9 1 n ^ 2) = quadSeries 0 1 (-9) ∧
    cubicSeries (1 : R) (-58) (-522) 729 *
        PowerSeries.mk (fun n ↦
          homBinaryRec (-7 : R) 9 1 n * homBinaryRec (-7 : R) 9 1 (n + 1)) =
      quadSeries 0 (-7) 0 :=
  ⟨n9_cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (n9_cubic_mk_of_quad (-7 : R) 9 0 0 1 fun _ ↦ by ring),
    n9_cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (n9_cubic_mk_of_quad (-7 : R) 9 0 1 0 fun _ ↦ by ring)⟩

/-- Formal Laurent series identities for $W_n^2$ and $W_n W_{n + 1}$ where
$W = \mathrm{homBinaryRec}\, (-7)\, 9\, 1$ over any field $K$. -/
theorem negNine_aux_laurentSeries {K : Type*} [Field K] :
    ((quadSeries (0 : K) 1 (-9) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-58) (-522) 729 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ homBinaryRec (-7 : K) 9 1 n ^ 2) : LaurentSeries K) ∧
    ((quadSeries (0 : K) (-7) 0 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-58) (-522) 729 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦
        homBinaryRec (-7 : K) 9 1 n * homBinaryRec (-7 : K) 9 1 (n + 1)) : LaurentSeries K) :=
  ⟨n9_laurent_of_quad (-7 : K) 9 0 0 1 (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun _ ↦ by ring),
    n9_laurent_of_quad (-7 : K) 9 0 1 0 (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun _ ↦ by ring)⟩

/-- Real-analytic generating function expansions near $0$ for $W_n^2$ and $W_n W_{n + 1}$ where
$W = \mathrm{homBinaryRec}\, (-7)\, 9\, 1$ over $\mathbb{Z}$. -/
theorem negNine_aux_hasSum :
    ∀ᶠ x : ℝ in nhds (0 : ℝ),
      HasSum (fun n ↦ ((homBinaryRec (-7 : ℤ) 9 1 n ^ 2 : ℤ) : ℝ) * x ^ n)
        ((x - 9 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)) ∧
      HasSum (fun n ↦
          ((homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) : ℤ) : ℝ) * x ^ n)
        ((-7 * x) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)) := by
  simp only [Filter.eventually_and]
  exact ⟨
    n9_hasSum_int_of_quad (-7) 9 0 0 1
      (f := fun x ↦ (x - 9 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))
      (fun _ ↦ by ring) (fun _ ↦ by push_cast; ring),
    n9_hasSum_int_of_quad (-7) 9 0 1 0
      (f := fun x ↦ (-7 * x) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))
      (fun _ ↦ by ring) (fun _ ↦ by push_cast; ring)⟩

/-- Positive-index sequence $a_n = 2 W_{n + 1}^2 + 10 W_n^2$ for
$W = \mathrm{homBinaryRec}\, (-7)\, 9\, 1$. -/
def negNineCubicA (n : ℕ) : ℤ :=
  2 * homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 + 10 * homBinaryRec (-7 : ℤ) 9 1 n ^ 2

/-- Positive-index sequence $b_n = W_{n + 1}^2 - 9 W_n W_{n + 1} - W_n^2$ for
$W = \mathrm{homBinaryRec}\, (-7)\, 9\, 1$. -/
def negNineCubicB (n : ℕ) : ℤ :=
  homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 -
    9 * homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) -
    homBinaryRec (-7 : ℤ) 9 1 n ^ 2

/-- Positive-index sequence $c_n = 2 W_{n + 1}^2 - 4 W_n W_{n + 1} + 12 W_n^2$ for
$W = \mathrm{homBinaryRec}\, (-7)\, 9\, 1$. -/
def negNineCubicC (n : ℕ) : ℤ :=
  2 * homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 -
    4 * homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) +
    12 * homBinaryRec (-7 : ℤ) 9 1 n ^ 2

/-- Negative-index rational sequence $\alpha_n$ expanding $(2 - 8x - 90x^2) /
(1 - 58x - 522x^2 + 729x^3)$ at $\infty$. -/
def negNineCubicAlpha (n : ℕ) : ℚ :=
  -(2 * bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) ^ 2 +
    0 * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) *
      bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) +
    10 * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) ^ 2)

/-- Negative-index rational sequence $\beta_n$ expanding $(1 + 53x + 9x^2) /
(1 - 58x - 522x^2 + 729x^3)$ at $\infty$. -/
def negNineCubicBeta (n : ℕ) : ℚ :=
  -(1 * bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) ^ 2 +
    (-9) * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) *
      bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) +
    (-1) * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) ^ 2)

/-- Negative-index rational sequence $\gamma_n$ expanding $(2 + 22x - 108x^2) /
(1 - 58x - 522x^2 + 729x^3)$ at $\infty$. -/
def negNineCubicGamma (n : ℕ) : ℚ :=
  -(2 * bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) ^ 2 +
    (-4) * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) *
      bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) +
    12 * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) ^ 2)

/-- Denominator-cleared integer sequence $9^{2(n + 1)} \alpha_n =
-10 W_{n + 1}^2 - 162 W_n^2$ for $W = \mathrm{homBinaryRec}\, (-7)\, 9\, 1$. -/
def negNineCubicAlphaInt (n : ℕ) : ℤ :=
  -10 * homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 - 162 * homBinaryRec (-7 : ℤ) 9 1 n ^ 2

/-- Denominator-cleared integer sequence $9^{2(n + 1)} \beta_n =
W_{n + 1}^2 - 81 W_n W_{n + 1} - 81 W_n^2$ for $W = \mathrm{homBinaryRec}\, (-7)\, 9\, 1$. -/
def negNineCubicBetaInt (n : ℕ) : ℤ :=
  homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 -
    81 * homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) -
    81 * homBinaryRec (-7 : ℤ) 9 1 n ^ 2

/-- Denominator-cleared integer sequence $9^{2(n + 1)} \gamma_n =
-12 W_{n + 1}^2 - 36 W_n W_{n + 1} - 162 W_n^2$ for
$W = \mathrm{homBinaryRec}\, (-7)\, 9\, 1$. -/
def negNineCubicGammaInt (n : ℕ) : ℤ :=
  -12 * homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 -
    36 * homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) -
    162 * homBinaryRec (-7 : ℤ) 9 1 n ^ 2

lemma negNineCubicA_def (n : ℕ) : negNineCubicA n =
    2 * homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 + 10 * homBinaryRec (-7 : ℤ) 9 1 n ^ 2 := rfl
lemma negNineCubicB_def (n : ℕ) : negNineCubicB n = homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 -
    9 * homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) -
    homBinaryRec (-7 : ℤ) 9 1 n ^ 2 := rfl
lemma negNineCubicC_def (n : ℕ) : negNineCubicC n = 2 * homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 -
    4 * homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) +
    12 * homBinaryRec (-7 : ℤ) 9 1 n ^ 2 := rfl
lemma negNineCubicAlpha_def (n : ℕ) : negNineCubicAlpha n =
    -(2 * bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) ^ 2 +
      0 * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) *
        bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) +
      10 * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) ^ 2) := rfl
lemma negNineCubicBeta_def (n : ℕ) : negNineCubicBeta n =
    -(1 * bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) ^ 2 +
      (-9) * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) *
        bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) +
      (-1) * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) ^ 2) := rfl
lemma negNineCubicGamma_def (n : ℕ) : negNineCubicGamma n =
    -(2 * bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) ^ 2 +
      (-4) * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) *
        bilateralBinaryRec (-7 : ℚ) 9 (-(n : ℤ)) +
      12 * bilateralBinaryRec (-7 : ℚ) 9 (-((n + 1 : ℕ) : ℤ)) ^ 2) := rfl
lemma negNineCubicAlphaInt_def (n : ℕ) : negNineCubicAlphaInt n =
    -10 * homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 - 162 * homBinaryRec (-7 : ℤ) 9 1 n ^ 2 := rfl
lemma negNineCubicBetaInt_def (n : ℕ) : negNineCubicBetaInt n =
    homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 -
    81 * homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) -
    81 * homBinaryRec (-7 : ℤ) 9 1 n ^ 2 := rfl
lemma negNineCubicGammaInt_def (n : ℕ) : negNineCubicGammaInt n =
    -12 * homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 -
    36 * homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) -
    162 * homBinaryRec (-7 : ℤ) 9 1 n ^ 2 := rfl

@[simp, grind =] theorem negNineCubicA_zero : negNineCubicA 0 = 2 := rfl
@[simp, grind =] theorem negNineCubicA_one : negNineCubicA 1 = 108 := rfl
@[simp, grind =] theorem negNineCubicB_zero : negNineCubicB 0 = 1 := rfl
@[simp, grind =] theorem negNineCubicB_one : negNineCubicB 1 = 111 := rfl
@[simp, grind =] theorem negNineCubicC_zero : negNineCubicC 0 = 2 := rfl
@[simp, grind =] theorem negNineCubicC_one : negNineCubicC 1 = 138 := rfl
@[simp, grind =] theorem negNineCubicAlphaInt_zero : negNineCubicAlphaInt 0 = -10 := rfl
@[simp, grind =] theorem negNineCubicAlphaInt_one : negNineCubicAlphaInt 1 = -652 := rfl
@[simp, grind =] theorem negNineCubicBetaInt_zero : negNineCubicBetaInt 0 = 1 := rfl
@[simp, grind =] theorem negNineCubicBetaInt_one : negNineCubicBetaInt 1 = 535 := rfl
@[simp, grind =] theorem negNineCubicGammaInt_zero : negNineCubicGammaInt 0 = -12 := rfl
@[simp, grind =] theorem negNineCubicGammaInt_one : negNineCubicGammaInt 1 = -498 := rfl

/-- Multiplying the rational negative-index sequences `negNineCubicAlpha`, `negNineCubicBeta`,
`negNineCubicGamma` by $9^{2(n + 1)}$ clears denominators to the integer sequences
`negNineCubicAlphaInt`, `negNineCubicBetaInt`, `negNineCubicGammaInt`. -/
theorem negNineCubic_mul_pow_eq_int (n : ℕ) :
    (9 : ℚ) ^ (2 * (n + 1)) * negNineCubicAlpha n = (negNineCubicAlphaInt n : ℚ) ∧
    (9 : ℚ) ^ (2 * (n + 1)) * negNineCubicBeta n = (negNineCubicBetaInt n : ℚ) ∧
    (9 : ℚ) ^ (2 * (n + 1)) * negNineCubicGamma n = (negNineCubicGammaInt n : ℚ) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := bilateralBinaryRec_quad_mul_pow_eq_int (-7) 9 2 0 10 (by norm_num) n
    rw [negNineCubicAlpha_def, negNineCubicAlphaInt_def]
    push_cast at h ⊢
    convert h using 1; ring
  · have h := bilateralBinaryRec_quad_mul_pow_eq_int (-7) 9 1 (-9) (-1) (by norm_num) n
    rw [negNineCubicBeta_def, negNineCubicBetaInt_def]
    push_cast at h ⊢
    convert h using 1; ring
  · have h := bilateralBinaryRec_quad_mul_pow_eq_int (-7) 9 2 (-4) 12 (by norm_num) n
    rw [negNineCubicGamma_def, negNineCubicGammaInt_def]
    push_cast at h ⊢
    convert h using 1; ring

/-- Formal Laurent series identities at $0$ and $\infty$ over any field $K$ (with $(9 : K) \ne 0$
for the expansion at $\infty$) for the $(-9)^n$ cubic family. -/
theorem negNineCubic_laurentSeries {K : Type*} [Field K] (h9 : (9 : K) ≠ 0) :
    let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    ((quadSeries (2 : K) (-8) (-90) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-58) (-522) 729 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (negNineCubicA n : K)) : LaurentSeries K) ∧
    ((quadSeries (1 : K) 53 9 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-58) (-522) 729 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (negNineCubicB n : K)) : LaurentSeries K) ∧
    ((quadSeries (2 : K) 22 (-108) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-58) (-522) 729 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (negNineCubicC n : K)) : LaurentSeries K) ∧
    (HahnSeries.C (2 : K) + HahnSeries.C (-8) * X_L⁻¹ + HahnSeries.C (-90) * X_L⁻¹ ^ 2) /
        (HahnSeries.C (1 : K) + HahnSeries.C (-58) * X_L⁻¹ + HahnSeries.C (-522) * X_L⁻¹ ^ 2 +
          HahnSeries.C 729 * X_L⁻¹ ^ 3) =
      X_L * (PowerSeries.mk (fun n ↦ (negNineCubicAlpha n : K)) : LaurentSeries K) ∧
    (HahnSeries.C (1 : K) + HahnSeries.C 53 * X_L⁻¹ + HahnSeries.C 9 * X_L⁻¹ ^ 2) /
        (HahnSeries.C (1 : K) + HahnSeries.C (-58) * X_L⁻¹ + HahnSeries.C (-522) * X_L⁻¹ ^ 2 +
          HahnSeries.C 729 * X_L⁻¹ ^ 3) =
      X_L * (PowerSeries.mk (fun n ↦ (negNineCubicBeta n : K)) : LaurentSeries K) ∧
    (HahnSeries.C (2 : K) + HahnSeries.C 22 * X_L⁻¹ + HahnSeries.C (-108) * X_L⁻¹ ^ 2) /
        (HahnSeries.C (1 : K) + HahnSeries.C (-58) * X_L⁻¹ + HahnSeries.C (-522) * X_L⁻¹ ^ 2 +
          HahnSeries.C 729 * X_L⁻¹ ^ 3) =
      X_L * (PowerSeries.mk (fun n ↦ (negNineCubicGamma n : K)) : LaurentSeries K) := by
  refine ⟨
    n9_laurent_of_quad (-7 : K) 9 2 0 10 (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun n ↦ by
        rw [negNineCubicA_def]; push_cast
        rw [homBinaryRec_negSeven_nine_cast n, homBinaryRec_negSeven_nine_cast (n + 1)]; ring),
    n9_laurent_of_quad (-7 : K) 9 1 (-9) (-1) (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun n ↦ by
        rw [negNineCubicB_def]; push_cast
        rw [homBinaryRec_negSeven_nine_cast n, homBinaryRec_negSeven_nine_cast (n + 1)]; ring),
    n9_laurent_of_quad (-7 : K) 9 2 (-4) 12 (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun n ↦ by
        rw [negNineCubicC_def]; push_cast
        rw [homBinaryRec_negSeven_nine_cast n, homBinaryRec_negSeven_nine_cast (n + 1)]; ring),
    n9_laurentRev_of_quad (-7 : K) 9 2 0 10 h9 (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (α := fun n ↦ (negNineCubicAlpha n : K)) (fun n ↦ by
        rw [rat_cast_eq_div_of_mul_eq (by simpa using h9) (2 * (n + 1))
            (negNineCubic_mul_pow_eq_int n).1,
          negNineCubicAlphaInt_def]
        have hcast := n9_bilateral_quad_cast (-7) 9 2 0 10 (by simpa using h9) n
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero] at hcast
        rw [hcast]
        push_cast; ring),
    n9_laurentRev_of_quad (-7 : K) 9 1 (-9) (-1) h9 (by ring) (by ring) (by ring) rfl (by ring)
      (by ring) (α := fun n ↦ (negNineCubicBeta n : K)) (fun n ↦ by
        rw [rat_cast_eq_div_of_mul_eq (by simpa using h9) (2 * (n + 1))
            (negNineCubic_mul_pow_eq_int n).2.1,
          negNineCubicBetaInt_def]
        have hcast := n9_bilateral_quad_cast (-7) 9 1 (-9) (-1) (by simpa using h9) n
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at hcast
        rw [hcast]
        push_cast; ring),
    n9_laurentRev_of_quad (-7 : K) 9 2 (-4) 12 h9 (by ring) (by ring) (by ring) rfl (by ring)
      (by ring) (α := fun n ↦ (negNineCubicGamma n : K)) (fun n ↦ by
        rw [rat_cast_eq_div_of_mul_eq (by simpa using h9) (2 * (n + 1))
            (negNineCubic_mul_pow_eq_int n).2.2,
          negNineCubicGammaInt_def]
        have hcast := n9_bilateral_quad_cast (-7) 9 2 (-4) 12 (by simpa using h9) n
        simp only [Int.cast_ofNat, Int.cast_neg] at hcast
        rw [hcast]
        push_cast; ring)⟩

/-- Real-analytic generating function expansions near $0$ and as $x \to +\infty$ for the $(-9)^n$
cubic family. -/
theorem negNineCubic_hasSum :
    (∀ᶠ x : ℝ in nhds (0 : ℝ),
      HasSum (fun n ↦ (negNineCubicA n : ℝ) * x ^ n)
        ((2 - 8 * x - 90 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)) ∧
      HasSum (fun n ↦ (negNineCubicB n : ℝ) * x ^ n)
        ((1 + 53 * x + 9 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)) ∧
      HasSum (fun n ↦ (negNineCubicC n : ℝ) * x ^ n)
        ((2 + 22 * x - 108 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))) ∧
    (∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (negNineCubicAlpha ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 - 8 * x - 90 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)) ∧
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (negNineCubicBeta ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((1 + 53 * x + 9 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)) ∧
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (negNineCubicGamma ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 + 22 * x - 108 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))) := by
  refine ⟨?_, ?_⟩
  · simp only [Filter.eventually_and]
    exact ⟨
      n9_hasSum_int_of_quad (-7) 9 2 0 10
        (f := fun x ↦ (2 - 8 * x - 90 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))
        (fun n ↦ by rw [negNineCubicA_def]; ring) (fun _ ↦ by push_cast; ring),
      n9_hasSum_int_of_quad (-7) 9 1 (-9) (-1)
        (f := fun x ↦ (1 + 53 * x + 9 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))
        (fun n ↦ by rw [negNineCubicB_def]; ring) (fun _ ↦ by push_cast; ring),
      n9_hasSum_int_of_quad (-7) 9 2 (-4) 12
        (f := fun x ↦ (2 + 22 * x - 108 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))
        (fun n ↦ by rw [negNineCubicC_def]; ring) (fun _ ↦ by push_cast; ring)⟩
  · simp only [Filter.eventually_and]
    exact ⟨
      n9_hasSum_rat_Ici_of_quad_neg (-7) 9 2 0 10 (by norm_num)
        (α := negNineCubicAlpha)
        (f := fun x ↦ (2 - 8 * x - 90 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))
        (fun n ↦ by
          rw [negNineCubicAlpha_def]
          simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero])
        (fun _ ↦ by push_cast; ring),
      n9_hasSum_rat_Ici_of_quad_neg (-7) 9 1 (-9) (-1) (by norm_num)
        (α := negNineCubicBeta)
        (f := fun x ↦ (1 + 53 * x + 9 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))
        (fun n ↦ by
          rw [negNineCubicBeta_def]
          simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one])
        (fun _ ↦ by push_cast; ring),
      n9_hasSum_rat_Ici_of_quad_neg (-7) 9 2 (-4) 12 (by norm_num)
        (α := negNineCubicGamma)
        (f := fun x ↦ (2 + 22 * x - 108 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))
        (fun n ↦ by
          rw [negNineCubicGamma_def]
          simp only [Int.cast_ofNat, Int.cast_neg])
        (fun _ ↦ by push_cast; ring)⟩

/-- Unconditional positive-index cubic identity $a_n^3 + b_n^3 = c_n^3 + ((-9)^n)^3$ for
the $(-9)^n$ cubic family. -/
theorem negNineCubic_sum_pow_three (n : ℕ) :
    negNineCubicA n ^ 3 + negNineCubicB n ^ 3 = negNineCubicC n ^ 3 + ((-9 : ℤ) ^ n) ^ 3 := by
  have hd := (negNine_cassini (R := ℤ) n).2
  rw [negNineCubicA_def, negNineCubicB_def, negNineCubicC_def, ← hd]
  linear_combination
    hirschhorn_craig_parametric_cubes (homBinaryRec (-7 : ℤ) 9 1 (n + 1))
      (homBinaryRec (-7 : ℤ) 9 1 n)

/-- Unconditional denominator-cleared negative-index cubic identity
$\tilde{\alpha}_n^3 + \tilde{\beta}_n^3 = \tilde{\gamma}_n^3 - ((-9)^{n + 1})^3$ over
$\mathbb{Z}$. -/
theorem negNineCubic_negInt_sum_pow_three (n : ℕ) :
    negNineCubicAlphaInt n ^ 3 + negNineCubicBetaInt n ^ 3 =
      negNineCubicGammaInt n ^ 3 - ((-9 : ℤ) ^ (n + 1)) ^ 3 := by
  have hc := homBinaryRec_cassini (-7 : ℤ) 9 n
  have hd : (-9 : ℤ) * homBinaryRec (-7 : ℤ) 9 1 n ^ 2 +
      7 * homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) +
      homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 = (-9 : ℤ) ^ n := by
    rw [homBinaryRec_add_two] at hc; linear_combination hc
  have hhc := hirschhorn_craig_parametric_cubes (9 * homBinaryRec (-7 : ℤ) 9 1 n)
    (-homBinaryRec (-7 : ℤ) 9 1 (n + 1))
  have ha : -negNineCubicAlphaInt n = 2 * (9 * homBinaryRec (-7 : ℤ) 9 1 n) ^ 2 +
      10 * (-homBinaryRec (-7 : ℤ) 9 1 (n + 1)) ^ 2 := by
    rw [negNineCubicAlphaInt_def]; ring
  have hb : -negNineCubicBetaInt n = (9 * homBinaryRec (-7 : ℤ) 9 1 n) ^ 2 -
      9 * (9 * homBinaryRec (-7 : ℤ) 9 1 n) * (-homBinaryRec (-7 : ℤ) 9 1 (n + 1)) -
      (-homBinaryRec (-7 : ℤ) 9 1 (n + 1)) ^ 2 := by
    rw [negNineCubicBetaInt_def]; ring
  have hc' : -negNineCubicGammaInt n = 2 * (9 * homBinaryRec (-7 : ℤ) 9 1 n) ^ 2 -
      4 * (9 * homBinaryRec (-7 : ℤ) 9 1 n) * (-homBinaryRec (-7 : ℤ) 9 1 (n + 1)) +
      12 * (-homBinaryRec (-7 : ℤ) 9 1 (n + 1)) ^ 2 := by
    rw [negNineCubicGammaInt_def]; ring
  have h4 : (-9 : ℤ) ^ (n + 1) = (9 * homBinaryRec (-7 : ℤ) 9 1 n) ^ 2 +
      7 * (9 * homBinaryRec (-7 : ℤ) 9 1 n) * (-homBinaryRec (-7 : ℤ) 9 1 (n + 1)) -
      9 * (-homBinaryRec (-7 : ℤ) 9 1 (n + 1)) ^ 2 := by
    rw [pow_succ]; linear_combination 9 * hd
  rw [← ha, ← hb, ← hc', ← h4] at hhc
  linear_combination hhc

/-- Repaired negative-index rational cubic identity
$\alpha_n^3 + \beta_n^3 = \gamma_n^3 - ((-1/9)^{n + 1})^3$ for the $(-9)^n$ cubic family. -/
theorem negNineCubic_neg_sum_pow_three (n : ℕ) :
    negNineCubicAlpha n ^ 3 + negNineCubicBeta n ^ 3 =
      negNineCubicGamma n ^ 3 - ((-1 / 9 : ℚ) ^ (n + 1)) ^ 3 := by
  have hpow : (9 : ℚ) ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmul := negNineCubic_mul_pow_eq_int n
  have hint := congrArg (Int.cast : ℤ → ℚ) (negNineCubic_negInt_sum_pow_three n)
  push_cast at hint
  rw [← hmul.1, ← hmul.2.1, ← hmul.2.2] at hint
  have h9 : ((9 : ℚ) ^ (2 * (n + 1))) ^ 3 * ((-1 / 9 : ℚ) ^ (n + 1)) ^ 3 =
      ((-9 : ℚ) ^ (n + 1)) ^ 3 := by
    rw [← mul_pow, show (9 : ℚ) ^ (2 * (n + 1)) = ((9 : ℚ) ^ (n + 1)) ^ 2 by
      rw [mul_comm, pow_mul]]
    congr 1
    rw [pow_two, mul_assoc, ← mul_pow, show (9 : ℚ) * (-1 / 9 : ℚ) = -1 by norm_num,
      ← mul_pow, show (9 : ℚ) * (-1 : ℚ) = -9 by norm_num]
  apply mul_left_cancel₀ (pow_ne_zero 3 hpow)
  linear_combination hint + h9

/-- Numerical examples at $n = 1, 2, 3$ for the positive-index $(-9)^n$ cubic family. -/
theorem negNineCubic_examples :
    (negNineCubicA 1, negNineCubicB 1, negNineCubicC 1, (-9 : ℤ) ^ 1) = (108, 111, 138, -9) ∧
    (negNineCubicA 2, negNineCubicB 2, negNineCubicC 2, (-9 : ℤ) ^ 2) = (7218, 6969, 8940, 81) ∧
    (negNineCubicA 3, negNineCubicB 3, negNineCubicC 3, (-9 : ℤ) ^ 3) =
      (473562, 461415, 589098, -729) := by
  refine ⟨by norm_num, ?_, ?_⟩ <;>
    simp [negNineCubicA_def, negNineCubicB_def, negNineCubicC_def]

/-- Numerical examples at $n = 0, 1, 2$ for the negative-index rational and cleared-denominator
$(-9)^n$ cubic family. -/
theorem negNineCubic_neg_examples :
    (negNineCubicAlpha 0, negNineCubicBeta 0, negNineCubicGamma 0, (-1 / 9 : ℚ) ^ (0 + 1)) =
        (-10 / 81, 1 / 81, -4 / 27, -1 / 9) ∧
    (negNineCubicAlphaInt 0, negNineCubicBetaInt 0, negNineCubicGammaInt 0,
        (-9 : ℤ) ^ (0 + 1)) = (-10, 1, -12, -9) ∧
    (negNineCubicAlphaInt 1, negNineCubicBetaInt 1, negNineCubicGammaInt 1,
        (-9 : ℤ) ^ (1 + 1)) = (-652, 535, -498, 81) ∧
    (negNineCubicAlphaInt 2, negNineCubicBetaInt 2, negNineCubicGammaInt 2,
        (-9 : ℤ) ^ (2 + 1)) = (-41578, 32281, -33690, -729) := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · have hm1 : bilateralBinaryRec (-7 : ℚ) 9 (-1) = 1 / 9 := by
      rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, bilateralBinaryRec_neg_natCast]
      norm_num
    simp only [negNineCubicAlpha_def, negNineCubicBeta_def, negNineCubicGamma_def, Nat.cast_zero,
      neg_zero, zero_add, Nat.cast_one, bilateralBinaryRec_zero, hm1]
    norm_num
  · simp [negNineCubicAlphaInt_def, negNineCubicBetaInt_def, negNineCubicGammaInt_def]

private lemma negNine_alternating_nonneg (n : ℕ) :
    0 ≤ (-1 : ℤ) ^ (n + 1) * homBinaryRec (-7 : ℤ) 9 1 n ∧
      (-1 : ℤ) ^ (n + 1) * homBinaryRec (-7 : ℤ) 9 1 n <
        (-1 : ℤ) ^ (n + 2) * homBinaryRec (-7 : ℤ) 9 1 (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨le_trans ih.1 ih.2.le, ?_⟩
    rw [show n + 1 + 2 = n + 3 from rfl, homBinaryRec_add_two]
    have hrec : (-1 : ℤ) ^ (n + 3) * ((-7 : ℤ) * homBinaryRec (-7 : ℤ) 9 1 (n + 1) +
        9 * homBinaryRec (-7 : ℤ) 9 1 n) =
        7 * ((-1 : ℤ) ^ (n + 2) * homBinaryRec (-7 : ℤ) 9 1 (n + 1)) +
          9 * ((-1 : ℤ) ^ (n + 1) * homBinaryRec (-7 : ℤ) 9 1 n) := by
      simp only [pow_succ]; ring
    rw [hrec]
    nlinarith [ih.1, ih.2]

private lemma negNine_abs_sq_lt_succ (n : ℕ) :
    homBinaryRec (-7 : ℤ) 9 1 n ^ 2 < homBinaryRec (-7 : ℤ) 9 1 (n + 1) ^ 2 := by
  have h0 := negNine_alternating_nonneg n
  have hpos : 0 < (-1 : ℤ) ^ (n + 2) * homBinaryRec (-7 : ℤ) 9 1 (n + 1) :=
    lt_of_le_of_lt h0.1 h0.2
  have hlt := sq_lt_sq' (by linarith [h0.1, hpos]) h0.2
  have hsq_id : ∀ k : ℕ, ((-1 : ℤ) ^ (k + 1) * homBinaryRec (-7 : ℤ) 9 1 k) ^ 2 =
      homBinaryRec (-7 : ℤ) 9 1 k ^ 2 := fun k ↦ by
    rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul]; norm_num
  simpa only [hsq_id n, hsq_id (n + 1)] using hlt

private lemma negNineCubicA_strictMono : StrictMono negNineCubicA := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hsq0 := negNine_abs_sq_lt_succ n
  have hsq1 := negNine_abs_sq_lt_succ (n + 1)
  rw [negNineCubicA_def, negNineCubicA_def]
  nlinarith

/-- Strict monotonicity of the third component sequence `negNineCubicC`. -/
theorem negNineCubicC_strictMono : StrictMono negNineCubicC := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h0 := negNine_alternating_nonneg n
  have hrec0 : homBinaryRec (-7 : ℤ) 9 1 (n + 2) =
      -7 * homBinaryRec (-7 : ℤ) 9 1 (n + 1) + 9 * homBinaryRec (-7 : ℤ) 9 1 n :=
    homBinaryRec_add_two (-7 : ℤ) 9 1 n
  have h3 : 0 < (-1 : ℤ) ^ (n + 2) * homBinaryRec (-7 : ℤ) 9 1 (n + 1) :=
    lt_of_le_of_lt h0.1 h0.2
  have hsign : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 2) = -1 := by
    have hs : ((-1 : ℤ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [show n + 2 = n + 1 + 1 from rfl, pow_succ]; linear_combination -hs
  have hprod : 0 ≤ -homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) := by
    have hmul := mul_nonneg h0.1 h3.le
    nlinarith [hsign]
  have hsq0 := negNine_abs_sq_lt_succ n
  have hsq1 := negNine_abs_sq_lt_succ (n + 1)
  have hprod1 : -homBinaryRec (-7 : ℤ) 9 1 (n + 1) * homBinaryRec (-7 : ℤ) 9 1 (n + 2) >
      -homBinaryRec (-7 : ℤ) 9 1 n * homBinaryRec (-7 : ℤ) 9 1 (n + 1) := by
    rw [hrec0]
    nlinarith [hprod, sq_nonneg (homBinaryRec (-7 : ℤ) 9 1 (n + 1))]
  rw [negNineCubicC_def, negNineCubicC_def]
  nlinarith

/-- The positive-index $(-9)^n$ cubic family produces infinitely many distinct $4$-tuple integer
solutions to $A^3 + B^3 = C^3 + D^3$. -/
theorem negNineCubic_infinite :
    (Set.range fun n ↦ (negNineCubicA n, negNineCubicB n,
      negNineCubicC n, (-9 : ℤ) ^ n)).Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦
    negNineCubicA_strictMono.injective (congrArg (fun t ↦ t.1) h)

/-- The negative-index $(-9)^n$ cubic family produces infinitely many distinct $4$-tuple
rational solutions to $\alpha^3 + \beta^3 = \gamma^3 - \delta^3$. -/
theorem negNineCubic_neg_infinite :
    (Set.range fun n ↦ (negNineCubicAlpha n, negNineCubicBeta n,
      negNineCubicGamma n, (-1 / 9 : ℚ) ^ (n + 1))).Infinite :=
  Set.infinite_range_of_injective fun m n h ↦ by
    have h4 := congrArg (fun t : ℚ × ℚ × ℚ × ℚ ↦ t.2.2.2) h
    have habs : (9 : ℚ) ^ (m + 1) = (9 : ℚ) ^ (n + 1) := by
      have hpos : ∀ k : ℕ, |(-1 / 9 : ℚ) ^ (k + 1)| = ((9 : ℚ) ^ (k + 1))⁻¹ := fun k ↦ by
        rw [abs_pow, show |(-1 / 9 : ℚ)| = (9 : ℚ)⁻¹ by norm_num, inv_pow]
      have h' := congrArg abs h4
      rw [hpos m, hpos n] at h'
      exact inv_inj.mp h'
    have hinj := pow_right_injective₀ (by norm_num : (0 : ℚ) < 9) (by norm_num : (9 : ℚ) ≠ 1) habs
    omega

/-- The cleared-denominator negative-index $(-9)^n$ cubic family produces infinitely many
distinct $4$-tuple integer solutions. -/
theorem negNineCubic_negInt_infinite :
    (Set.range fun n ↦ (negNineCubicAlphaInt n, negNineCubicBetaInt n,
      negNineCubicGammaInt n, (-9 : ℤ) ^ (n + 1))).Infinite :=
  Set.infinite_range_of_injective fun m n h ↦ by
    have h4 := congrArg (fun t : ℤ × ℤ × ℤ × ℤ ↦ t.2.2.2) h
    have habs : (9 : ℤ) ^ (m + 1) = (9 : ℤ) ^ (n + 1) := by
      have hpos : ∀ k : ℕ, |(-9 : ℤ) ^ (k + 1)| = (9 : ℤ) ^ (k + 1) := fun k ↦ by
        rw [abs_pow, show |(-9 : ℤ)| = 9 by norm_num]
      have h' := congrArg abs h4
      rwa [hpos m, hpos n] at h'
    have hinj := pow_right_injective₀ (by norm_num : (0 : ℤ) < 9) (by norm_num : (9 : ℤ) ≠ 1) habs
    omega

/-- Positive-index formal power series formulation of the $(-9)^n$ cubic family over any
commutative ring $R$. -/
theorem neg_nine_cubic_pos_powerSeries {R : Type*} [CommRing R] {a b c : ℕ → R}
    (ha : cubicSeries 1 (-58) (-522) 729 * PowerSeries.mk a = quadSeries 2 (-8) (-90))
    (hb : cubicSeries 1 (-58) (-522) 729 * PowerSeries.mk b = quadSeries 1 53 9)
    (hc : cubicSeries 1 (-58) (-522) 729 * PowerSeries.mk c = quadSeries 2 22 (-108)) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + ((-9 : R) ^ n) ^ 3 := by
  have ha' := n9_eq_quad_of_cubic_mk (-7 : R) 9 2 0 10
    (n9_cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) ha) n
  have hb' := n9_eq_quad_of_cubic_mk (-7 : R) 9 1 (-9) (-1)
    (n9_cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hb) n
  have hc' := n9_eq_quad_of_cubic_mk (-7 : R) 9 2 (-4) 12
    (n9_cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hc) n
  have hd := (negNine_cassini (R := R) n).2
  rw [ha', hb', hc', ← hd]
  linear_combination
    hirschhorn_craig_parametric_cubes (homBinaryRec (-7 : R) 9 1 (n + 1))
      (homBinaryRec (-7 : R) 9 1 n)

/-- Formal power series formulation of the $(-9)^n$ cubic family (positive-index and repaired
negative-index parts) over any field $K$ with $(9 : K) \ne 0$. -/
theorem neg_nine_cubic_powerSeries {K : Type*} [Field K] (h9 : (9 : K) ≠ 0)
    {a b c α β γ : ℕ → K}
    (ha : cubicSeries 1 (-58) (-522) 729 * PowerSeries.mk a = quadSeries 2 (-8) (-90))
    (hb : cubicSeries 1 (-58) (-522) 729 * PowerSeries.mk b = quadSeries 1 53 9)
    (hc : cubicSeries 1 (-58) (-522) 729 * PowerSeries.mk c = quadSeries 2 22 (-108))
    (hα : cubicSeries 729 (-522) (-58) 1 * PowerSeries.mk α = quadSeries (-90) (-8) 2)
    (hβ : cubicSeries 729 (-522) (-58) 1 * PowerSeries.mk β = quadSeries 9 53 1)
    (hγ : cubicSeries 729 (-522) (-58) 1 * PowerSeries.mk γ = quadSeries (-108) 22 2) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + ((-9 : K) ^ n) ^ 3 ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 - ((-1 / 9 : K) ^ (n + 1)) ^ 3 := by
  refine ⟨neg_nine_cubic_pos_powerSeries ha hb hc n, ?_⟩
  have hα' := n9_eq_quad_of_cubicRev_mk (u := (-7 : K)) h9 2 0 10
    (n9_cubic_rw (by ring) (by ring) (by ring) rfl (by ring) (by ring) rfl hα) n
  have hβ' := n9_eq_quad_of_cubicRev_mk (u := (-7 : K)) h9 1 (-9) (-1)
    (n9_cubic_rw (by ring) (by ring) (by ring) rfl (by ring) (by ring) rfl hβ) n
  have hγ' := n9_eq_quad_of_cubicRev_mk (u := (-7 : K)) h9 2 (-4) 12
    (n9_cubic_rw (by ring) (by ring) (by ring) rfl (by ring) (by ring) rfl hγ) n
  have hαc := n9_bilateral_quad_cast (-7) 9 2 0 10 (by simpa using h9) n
  have hβc := n9_bilateral_quad_cast (-7) 9 1 (-9) (-1) (by simpa using h9) n
  have hγc := n9_bilateral_quad_cast (-7) 9 2 (-4) 12 (by simpa using h9) n
  simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero] at hαc hβc hγc
  rw [hα', hαc, hβ', hβc, hγ', hγc]
  have hint := congrArg (Int.cast : ℤ → K) (negNineCubic_negInt_sum_pow_three n)
  rw [negNineCubicAlphaInt_def, negNineCubicBetaInt_def, negNineCubicGammaInt_def] at hint
  push_cast at hint ⊢
  have hpow : (9 : K) ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ h9
  have h9d : ((-1 / 9 : K) ^ (n + 1)) = ((-9 : K) ^ (n + 1)) / (9 : K) ^ (2 * (n + 1)) := by
    rw [show (9 : K) ^ (2 * (n + 1)) = ((9 : K) ^ (n + 1)) ^ 2 by rw [mul_comm, pow_mul]]
    rw [pow_two, eq_div_iff (mul_ne_zero (pow_ne_zero _ h9) (pow_ne_zero _ h9)), ← mul_pow,
      ← mul_pow]
    congr 1; field_simp [h9]
  rw [h9d]
  field_simp [hpow]
  linear_combination hint

/-- Formal Laurent series formulation of the $(-9)^n$ cubic family over any field $K$ with
$(9 : K) \ne 0$. -/
theorem neg_nine_cubic_laurentSeries {K : Type*} [Field K] (h9 : (9 : K) ≠ 0)
    {a b c α β γ : ℕ → K}
    (ha : ((quadSeries (2 : K) (-8) (-90) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-58) (-522) 729 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk a : LaurentSeries K))
    (hb : ((quadSeries (1 : K) 53 9 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-58) (-522) 729 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk b : LaurentSeries K))
    (hc : ((quadSeries (2 : K) 22 (-108) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-58) (-522) 729 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk c : LaurentSeries K))
    (hα : let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (HahnSeries.C (2 : K) + HahnSeries.C (-8) * X_L⁻¹ + HahnSeries.C (-90) * X_L⁻¹ ^ 2) /
          (HahnSeries.C (1 : K) + HahnSeries.C (-58) * X_L⁻¹ + HahnSeries.C (-522) * X_L⁻¹ ^ 2 +
            HahnSeries.C 729 * X_L⁻¹ ^ 3) =
        X_L * (PowerSeries.mk α : LaurentSeries K))
    (hβ : let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (HahnSeries.C (1 : K) + HahnSeries.C 53 * X_L⁻¹ + HahnSeries.C 9 * X_L⁻¹ ^ 2) /
          (HahnSeries.C (1 : K) + HahnSeries.C (-58) * X_L⁻¹ + HahnSeries.C (-522) * X_L⁻¹ ^ 2 +
            HahnSeries.C 729 * X_L⁻¹ ^ 3) =
        X_L * (PowerSeries.mk β : LaurentSeries K))
    (hγ : let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (HahnSeries.C (2 : K) + HahnSeries.C 22 * X_L⁻¹ + HahnSeries.C (-108) * X_L⁻¹ ^ 2) /
          (HahnSeries.C (1 : K) + HahnSeries.C (-58) * X_L⁻¹ + HahnSeries.C (-522) * X_L⁻¹ ^ 2 +
            HahnSeries.C 729 * X_L⁻¹ ^ 3) =
        X_L * (PowerSeries.mk γ : LaurentSeries K)) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + ((-9 : K) ^ n) ^ 3 ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 - ((-1 / 9 : K) ^ (n + 1)) ^ 3 := by
  have h729 : (729 : K) ≠ 0 := by
    rw [show (729 : K) = (9 : K) ^ 3 by ring]
    exact pow_ne_zero 3 h9
  exact neg_nine_cubic_powerSeries h9
    ((laurentSeries_div_eq_mk_iff one_ne_zero (-58 : K) (-522) 729 2 (-8) (-90) a).1 ha)
    ((laurentSeries_div_eq_mk_iff one_ne_zero (-58 : K) (-522) 729 1 53 9 b).1 hb)
    ((laurentSeries_div_eq_mk_iff one_ne_zero (-58 : K) (-522) 729 2 22 (-108) c).1 hc)
    ((laurentSeries_inv_div_eq_X_mul_mk_iff h729 1 (-58 : K) (-522) 2 (-8) (-90) α).1 hα)
    ((laurentSeries_inv_div_eq_X_mul_mk_iff h729 1 (-58 : K) (-522) 1 53 9 β).1 hβ)
    ((laurentSeries_inv_div_eq_X_mul_mk_iff h729 1 (-58 : K) (-522) 2 22 (-108) γ).1 hγ) n

/-- Real-analytic generating function formulation of the $(-9)^n$ cubic family (positive-index
and repaired negative-index identities). -/
theorem neg_nine_cubic {a b c α β γ : ℕ → ℝ}
    (ha : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ a n * x ^ n)
      ((2 - 8 * x - 90 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)))
    (hb : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ b n * x ^ n)
      ((1 + 53 * x + 9 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)))
    (hc : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ c n * x ^ n)
      ((2 + 22 * x - 108 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)))
    (hα : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ α ((n : ℕ) - 1) * x ^ (-(n : ℤ)))
        ((2 - 8 * x - 90 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)))
    (hβ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ β ((n : ℕ) - 1) * x ^ (-(n : ℤ)))
        ((1 + 53 * x + 9 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)))
    (hγ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ γ ((n : ℕ) - 1) * x ^ (-(n : ℤ)))
        ((2 + 22 * x - 108 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + ((-9 : ℝ) ^ n) ^ 3 ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 - ((-1 / 9 : ℝ) ^ (n + 1)) ^ 3 :=
  neg_nine_cubic_powerSeries (by norm_num)
    (n9_cubic_mk_of_hasSum (fun _ ↦ by ring) ha)
    (n9_cubic_mk_of_hasSum (fun _ ↦ by ring) hb)
    (n9_cubic_mk_of_hasSum (fun _ ↦ by ring) hc)
    (n9_cubicRev_mk_of_hasSum_Ici (by norm_num) (fun _ ↦ by ring) hα)
    (n9_cubicRev_mk_of_hasSum_Ici (by norm_num) (fun _ ↦ by ring) hβ)
    (n9_cubicRev_mk_of_hasSum_Ici (by norm_num) (fun _ ↦ by ring) hγ) n

/-- Integer/rational formulation of the $(-9)^n$ cubic family. -/
theorem neg_nine_cubic_rat {a b c : ℕ → ℤ} {α β γ : ℕ → ℚ}
    (ha : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (a n : ℝ) * x ^ n)
      ((2 - 8 * x - 90 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)))
    (hb : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (b n : ℝ) * x ^ n)
      ((1 + 53 * x + 9 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)))
    (hc : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (c n : ℝ) * x ^ n)
      ((2 + 22 * x - 108 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)))
    (hα : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ (α ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 - 8 * x - 90 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)))
    (hβ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ (β ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((1 + 53 * x + 9 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)))
    (hγ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ (γ ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 + 22 * x - 108 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + ((-9 : ℤ) ^ n) ^ 3 ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 - ((-1 / 9 : ℚ) ^ (n + 1)) ^ 3 := by
  have h := neg_nine_cubic
    (a := fun m ↦ (a m : ℝ)) (b := fun m ↦ (b m : ℝ)) (c := fun m ↦ (c m : ℝ))
    (α := fun m ↦ (α m : ℝ)) (β := fun m ↦ (β m : ℝ)) (γ := fun m ↦ (γ m : ℝ))
    ha hb hc hα hβ hγ n
  exact ⟨by exact_mod_cast h.1, Rat.cast_injective (α := ℝ) (by push_cast; exact h.2)⟩

/-- Counterexample showing that the unshifted formula
$\alpha_n^3 + \beta_n^3 = \gamma_n^3 - ((-1/9)^n)^3$ stated in `\eqref{abc}` of
`\label{gen -9^3n}` fails for every $n \ge 0$ on the concrete generating-function sequences
`negNineCubicAlpha`, `negNineCubicBeta`, `negNineCubicGamma`. -/
theorem neg_nine_cubic_stated_delta_counterexample :
    (∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (negNineCubicAlpha ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 - 8 * x - 90 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)) ∧
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (negNineCubicBeta ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((1 + 53 * x + 9 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3)) ∧
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (negNineCubicGamma ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 + 22 * x - 108 * x ^ 2) / (1 - 58 * x - 522 * x ^ 2 + 729 * x ^ 3))) ∧
    ∀ n : ℕ,
      negNineCubicAlpha n ^ 3 + negNineCubicBeta n ^ 3 ≠
        negNineCubicGamma n ^ 3 - ((-1 / 9 : ℚ) ^ n) ^ 3 := by
  refine ⟨negNineCubic_hasSum.2, fun n heq ↦ ?_⟩
  have htrue := negNineCubic_neg_sum_pow_three n
  have hpow : ((-1 / 9 : ℚ) ^ n) ^ 3 = ((-1 / 9 : ℚ) ^ (n + 1)) ^ 3 := by linarith
  have hpow1 : ((-1 / 9 : ℚ) ^ (n + 1)) ^ 3 = ((-1 / 9 : ℚ) ^ n) ^ 3 * (-1 / 9 : ℚ) ^ 3 := by
    rw [pow_succ]; ring
  rw [hpow1] at hpow
  have hdiff : ((-1 / 9 : ℚ) ^ n) ^ 3 * (1 - (-1 / 9 : ℚ) ^ 3) = 0 := by
    linear_combination hpow
  have hnz1 : ((-1 / 9 : ℚ) ^ n) ^ 3 ≠ 0 := pow_ne_zero 3 (pow_ne_zero n (by norm_num))
  have hnz2 : (1 - (-1 / 9 : ℚ) ^ 3) ≠ 0 := by norm_num
  exact mul_ne_zero hnz1 hnz2 hdiff

end Papers.arxiv_2309_00427
