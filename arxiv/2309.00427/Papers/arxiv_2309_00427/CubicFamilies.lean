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

public import Papers.arxiv_2309_00427.GeneratingFunctions
public import Papers.arxiv_2309_00427.ParametricCubes

/-!
# Ramanujan and Fibonacci Cubic Families for Euler's Diophantine Equation

This module formalizes Ramanujan's lost-notebook generating-function identity for
$A^3 + B^3 = C^3 + D^3$ and the Fibonacci cubic family from Archit Agarwal and Meghali Garg,
*Infinite families of solutions for $A^3 + B^3 = C^3 + D^3$ and
$A^4 + B^4 + C^4 + D^4 + E^4 = F^4$ in the spirit of Ramanujan* (`arXiv:2309.00427`), including
both the positive-index and negative-index expansions of Ramanujan's identity and the shift
relations $d_n = -a_{n + 1}$ for the Fibonacci cubic family. The scaled power families for
$(-9)^n$ and $2 \cdot 6^n$ and cross-family distinctness are formalized in
`Papers/arxiv_2309_00427/NegNineCubicFamily.lean`, `Papers/arxiv_2309_00427/TwoSixCubicFamily.lean`,
and `Papers/arxiv_2309_00427/CubicFamilyDistinctness.lean`.

## Main declarations

* `Papers.arxiv_2309_00427.ramanujanCubic_cassini`, `Papers.arxiv_2309_00427.ramanujanCubicA`
  .. `Papers.arxiv_2309_00427.ramanujanCubicGamma`,
  `Papers.arxiv_2309_00427.ramanujanCubic_laurentSeries`,
  `Papers.arxiv_2309_00427.ramanujanCubic_hasSum`,
  `Papers.arxiv_2309_00427.ramanujanCubic_sum_pow_three`,
  `Papers.arxiv_2309_00427.ramanujanCubic_neg_sum_pow_three`,
  `Papers.arxiv_2309_00427.ramanujanCubic_examples`,
  `Papers.arxiv_2309_00427.ramanujanCubicC_strictMono`,
  `Papers.arxiv_2309_00427.ramanujanCubic_infinite`,
  `Papers.arxiv_2309_00427.ramanujanCubic_neg_infinite`,
  `Papers.arxiv_2309_00427.ramanujan_cubic_powerSeries`,
  `Papers.arxiv_2309_00427.ramanujan_cubic_laurentSeries`,
  `Papers.arxiv_2309_00427.ramanujan_cubic`, `Papers.arxiv_2309_00427.ramanujan_cubic_int`:
  Ramanujan's lost-notebook cubic family ($1 - 82x - 82x^2 + x^3$).
* `Papers.arxiv_2309_00427.fibCubic_aux_powerSeries`,
  `Papers.arxiv_2309_00427.fibCubic_aux_laurentSeries`,
  `Papers.arxiv_2309_00427.fibCubic_aux_hasSum`, `Papers.arxiv_2309_00427.fibCubicA` ..
  `Papers.arxiv_2309_00427.fibCubicD`, `Papers.arxiv_2309_00427.fibCubic_laurentSeries`,
  `Papers.arxiv_2309_00427.fibCubic_hasSum`, `Papers.arxiv_2309_00427.fibCubic_sum_pow_three`,
  `Papers.arxiv_2309_00427.fibCubic_d_eq_neg_a_succ`,
  `Papers.arxiv_2309_00427.fibCubic_examples`, `Papers.arxiv_2309_00427.fibCubicC_strictMono`,
  `Papers.arxiv_2309_00427.fibCubic_infinite`,
  `Papers.arxiv_2309_00427.fibonacci_cubic_powerSeries`,
  `Papers.arxiv_2309_00427.fibonacci_cubic_laurentSeries`,
  `Papers.arxiv_2309_00427.fibonacci_cubic`, `Papers.arxiv_2309_00427.fibonacci_cubic_int`:
  Fibonacci cubic family ($1 - 2x - 2x^2 + x^3$).

## Source correspondence

* Section 1 (`\label{ramanujan main result}`, Footnote 1): `ramanujanCubic*`,
  `Papers.arxiv_2309_00427.ramanujan_cubic*`.
* Section 2 (`\label{fibonacci}`, remark $d_n = -a_{n + 1}$) and Section 3: `fibCubic*`,
  `Papers.arxiv_2309_00427.fibonacci_cubic*`.

## Formalization Notes

Minor Section 3 display slips not affecting the main generating-function arguments occur in the
proof of `\label{fibonacci}` (displaying $-9 \omega_n^2$ instead of $-\omega_n^2$ in the second
equality for $d_n$ and writing $+$ instead of $-$ in Binet's formula for $\omega_n$; see
`README.md#formalization-notes`). Negative-index errata in `\label{gen -9^3n}` and
`\label{gen 6^3n}` are documented and repaired in `NegNineCubicFamily.lean` and
`TwoSixCubicFamily.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2309_00427

/-! ### Private generating-function, monotonicity, and separation helpers -/

private lemma cubic_rw {R : Type*} [CommRing R]
    {q₀ q₁ q₂ q₃ q₀' q₁' q₂' q₃' p₀ p₁ p₂ p₀' p₁' p₂' : R} {a : ℕ → R}
    (hq₀ : q₀ = q₀') (hq₁ : q₁ = q₁') (hq₂ : q₂ = q₂') (hq₃ : q₃ = q₃')
    (hp₀ : p₀ = p₀') (hp₁ : p₁ = p₁') (hp₂ : p₂ = p₂')
    (h : cubicSeries q₀' q₁' q₂' q₃' * PowerSeries.mk a = quadSeries p₀' p₁' p₂') :
    cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂ := by
  subst hq₀ hq₁ hq₂ hq₃ hp₀ hp₁ hp₂; exact h

private lemma eq_quad_of_cubic_mk {R : Type*} [CommRing R] (u v c₁ c₂ c₃ : R) {a : ℕ → R}
    (ha : cubicSeries 1 (-(u ^ 2 + v)) (-(v * (u ^ 2 + v))) (v ^ 3) * PowerSeries.mk a =
      quadSeries c₁ (c₂ * u + c₃ - c₁ * v) (-(c₃ * v))) (n : ℕ) :
    a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) +
      c₃ * homBinaryRec u v 1 n ^ 2 := by
  have hstd := lucasQuadDenom_mul_mk_quad u v c₁ c₂ c₃
  rw [lucasQuadDenom_def] at hstd
  exact congrFun (eq_of_cubicSeries_mul_mk_eq isUnit_one ha hstd) n

private lemma cubic_mk_of_quad {R : Type*} [CommRing R] (u v c₁ c₂ c₃ : R) {a : ℕ → R}
    (ha : ∀ n, a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) + c₃ * homBinaryRec u v 1 n ^ 2) :
    cubicSeries 1 (-(u ^ 2 + v)) (-(v * (u ^ 2 + v))) (v ^ 3) * PowerSeries.mk a =
      quadSeries c₁ (c₂ * u + c₃ - c₁ * v) (-(c₃ * v)) := by
  rw [funext ha, ← lucasQuadDenom_def]; exact lucasQuadDenom_mul_mk_quad u v c₁ c₂ c₃

private lemma eq_quad_of_cubicRev_mk {K : Type*} [Field K] {u v : K} (hv : v ≠ 0) (c₁ c₂ c₃ : K)
    {α : ℕ → K}
    (hα : cubicSeries (v ^ 3) (-(v * (u ^ 2 + v))) (-(u ^ 2 + v)) 1 * PowerSeries.mk α =
      quadSeries (-(c₃ * v)) (c₂ * u + c₃ - c₁ * v) c₁) (n : ℕ) :
    α n = -(c₁ * bilateralBinaryRec u v (-(n : ℤ)) ^ 2 +
      c₂ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) * bilateralBinaryRec u v (-(n : ℤ)) +
      c₃ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) ^ 2) := by
  have hstd := lucasQuadDenomRev_mul_mk_quad_neg (u := u) hv c₁ c₂ c₃
  rw [lucasQuadDenomRev_def] at hstd
  exact congrFun (eq_of_cubicSeries_mul_mk_eq (pow_ne_zero 3 hv).isUnit hα hstd) n

private lemma cubicRev_mk_of_quad {K : Type*} [Field K] {u v : K} (hv : v ≠ 0) (c₁ c₂ c₃ : K)
    {α : ℕ → K}
    (hα : ∀ n, α n = -(c₁ * bilateralBinaryRec u v (-(n : ℤ)) ^ 2 +
      c₂ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) * bilateralBinaryRec u v (-(n : ℤ)) +
      c₃ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) ^ 2)) :
    cubicSeries (v ^ 3) (-(v * (u ^ 2 + v))) (-(u ^ 2 + v)) 1 * PowerSeries.mk α =
      quadSeries (-(c₃ * v)) (c₂ * u + c₃ - c₁ * v) c₁ := by
  rw [funext hα, ← lucasQuadDenomRev_def]
  exact lucasQuadDenomRev_mul_mk_quad_neg (u := u) hv c₁ c₂ c₃

private lemma laurent_of_quad {K : Type*} [Field K] (u v c₁ c₂ c₃ : K) {q₁ q₂ q₃ p₀ p₁ p₂ : K}
    {a : ℕ → K} (hq₁ : q₁ = -(u ^ 2 + v)) (hq₂ : q₂ = -(v * (u ^ 2 + v))) (hq₃ : q₃ = v ^ 3)
    (hp₀ : p₀ = c₁) (hp₁ : p₁ = c₂ * u + c₃ - c₁ * v) (hp₂ : p₂ = -(c₃ * v))
    (ha : ∀ n, a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) + c₃ * homBinaryRec u v 1 n ^ 2) :
    ((quadSeries p₀ p₁ p₂ : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) q₁ q₂ q₃ : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk a : LaurentSeries K) :=
  (laurentSeries_div_eq_mk_iff one_ne_zero q₁ q₂ q₃ p₀ p₁ p₂ a).2
    (cubic_rw rfl hq₁ hq₂ hq₃ hp₀ hp₁ hp₂ (cubic_mk_of_quad u v c₁ c₂ c₃ ha))

private lemma laurentRev_of_quad {K : Type*} [Field K] (u v c₁ c₂ c₃ : K) {q₁ q₂ q₃ p₀ p₁ p₂ : K}
    (hv : v ≠ 0) (hq₁ : q₁ = -(u ^ 2 + v)) (hq₂ : q₂ = -(v * (u ^ 2 + v))) (hq₃ : q₃ = v ^ 3)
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
    (cubic_rw hq₃ hq₂ hq₁ rfl hp₂ hp₁ hp₀ (cubicRev_mk_of_quad hv c₁ c₂ c₃ hα))

private lemma hasSum_int_of_quad (u v c₁ c₂ c₃ : ℤ) {a : ℕ → ℤ} {f : ℝ → ℝ}
    (ha : ∀ n, a n = c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
      c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) + c₃ * homBinaryRec u v 1 n ^ 2)
    (hf : ∀ x : ℝ, f x =
      ((c₁ : ℝ) + ((c₂ * u + c₃ - c₁ * v : ℤ) : ℝ) * x + ((-(c₃ * v) : ℤ) : ℝ) * x ^ 2) /
        (1 + ((-(u ^ 2 + v) : ℤ) : ℝ) * x + ((-(v * (u ^ 2 + v)) : ℤ) : ℝ) * x ^ 2 +
          ((v ^ 3 : ℤ) : ℝ) * x ^ 3)) :
    ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (a n : ℝ) * x ^ n) (f x) := by
  have hreal := (cubicSeries_mul_mk_map_iff (Int.castRingHom ℝ) Int.cast_injective
    1 (-(u ^ 2 + v)) (-(v * (u ^ 2 + v))) (v ^ 3) c₁ (c₂ * u + c₃ - c₁ * v) (-(c₃ * v)) a).2
    (cubic_mk_of_quad u v c₁ c₂ c₃ ha)
  have hsum := (hasSum_at_zero_iff_cubicSeries_mul_mk_eq one_ne_zero
    ((-(u ^ 2 + v) : ℤ) : ℝ) ((-(v * (u ^ 2 + v)) : ℤ) : ℝ) ((v ^ 3 : ℤ) : ℝ)
    (c₁ : ℝ) ((c₂ * u + c₃ - c₁ * v : ℤ) : ℝ) ((-(c₃ * v) : ℤ) : ℝ) (fun n ↦ (a n : ℝ))).2
    (by simpa using hreal)
  exact hsum.mono fun x hx ↦ (hf x).symm ▸ hx

private lemma hasSum_rat_Ici_of_quad_neg (u v c₁ c₂ c₃ : ℤ) (hv : v ≠ 0) {α : ℕ → ℚ}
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
    have hraw := cubicRev_mk_of_quad (u := (u : ℚ)) (v := (v : ℚ)) hvq c₁ c₂ c₃ hα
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

private lemma cubic_mk_of_hasSum {q₁ q₂ q₃ p₀ p₁ p₂ : ℝ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ x : ℝ, f x =
      (p₀ + p₁ * x + p₂ * x ^ 2) / (1 + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3))
    (ha : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ a n * x ^ n) (f x)) :
    cubicSeries 1 q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂ := by
  rw [← hasSum_at_zero_iff_cubicSeries_mul_mk_eq one_ne_zero q₁ q₂ q₃ p₀ p₁ p₂ a]
  exact ha.mono fun x hx ↦ (hf x) ▸ hx

private lemma cubicRev_mk_of_hasSum_Ici {q₁ q₂ q₃ p₀ p₁ p₂ : ℝ} (hq₃ : q₃ ≠ 0) {f : ℝ → ℝ}
    {α : ℕ → ℝ}
    (hf : ∀ x : ℝ, f x =
      (p₀ + p₁ * x + p₂ * x ^ 2) / (1 + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3))
    (hα : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ α ((n : ℕ) - 1) * x ^ (-(n : ℤ))) (f x)) :
    cubicSeries q₃ q₂ q₁ 1 * PowerSeries.mk α = quadSeries p₂ p₁ p₀ := by
  rw [← hasSum_atTop_iff_cubicSeries_rev_mul_mk_eq hq₃ 1 q₁ q₂ p₀ p₁ p₂ α]
  exact hα.mono fun x hx ↦ (hasSum_Ici_one_zpow_neg_iff α x _).1 ((hf x) ▸ hx)

private lemma abs_homBinaryRec_lt_succ {u v : ℤ} (huv : |v| + 2 ≤ |u|) (n : ℕ) :
    |homBinaryRec u v 1 n| < |homBinaryRec u v 1 (n + 1)| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [homBinaryRec_add_two]
    have h1 : 1 ≤ |homBinaryRec u v 1 (n + 1)| := by
      have := abs_nonneg (homBinaryRec u v 1 n); omega
    have htri : |u| * |homBinaryRec u v 1 (n + 1)| - |v| * |homBinaryRec u v 1 n| ≤
        |u * homBinaryRec u v 1 (n + 1) + v * homBinaryRec u v 1 n| := by
      have hsub := abs_sub_abs_le_abs_sub (u * homBinaryRec u v 1 (n + 1))
        (-(v * homBinaryRec u v 1 n))
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul] at hsub; exact hsub
    nlinarith [abs_nonneg v]

private lemma strictMono_homBinaryRec_quad {u v a₁ a₃ : ℤ} (huv : |v| + 2 ≤ |u|)
    (ha₁ : 0 < a₁) (ha₃ : 0 < a₃) :
    StrictMono (fun n ↦ a₁ * homBinaryRec u v 1 (n + 1) ^ 2 + a₃ * homBinaryRec u v 1 n ^ 2) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h0 := sq_lt_sq.mpr (abs_homBinaryRec_lt_succ huv n)
  have h1 := sq_lt_sq.mpr (abs_homBinaryRec_lt_succ huv (n + 1))
  nlinarith

private lemma not_mem_range_of_strictMono_lt_zero {g : ℕ → ℤ} (hg : StrictMono g) {y : ℤ}
    (hy : y < g 0) : y ∉ Set.range g := by
  rintro ⟨n, rfl⟩; exact absurd (hg.monotone (Nat.zero_le n)) (not_le.mpr hy)

private lemma not_mem_range_of_strictMono_between {g : ℕ → ℤ} (hg : StrictMono g) {y : ℤ}
    (h0 : g 0 < y) (h1 : y < g 1) : y ∉ Set.range g := by
  rintro ⟨n, rfl⟩
  cases n with
  | zero => exact lt_irrefl _ h0
  | succ k => exact absurd (hg.monotone (Nat.succ_le_succ (Nat.zero_le k))) (not_le.mpr h1)

private lemma range_ne_of_proj_range_ne {α β : Type*} (π : α → β) {f g : ℕ → α}
    (h : Set.range (π ∘ f) ≠ Set.range (π ∘ g)) : Set.range f ≠ Set.range g :=
  fun heq ↦ h (by rw [Set.range_comp, Set.range_comp, heq])

/-! ### Ramanujan's lost-notebook cubic family ($1 - 82x - 82x^2 + x^3$) -/

/-- Cassini and companion identities for $W = \mathrm{homBinaryRec}\, 9\, 1\, 1$ over any
commutative ring $R$: $W_{n + 1}^2 - W_n W_{n + 2} = (-1)^n$ and
$W_{n + 1}^2 - 9 W_n W_{n + 1} - W_n^2 = (-1)^n$. -/
theorem ramanujanCubic_cassini {R : Type*} [CommRing R] (n : ℕ) :
    (homBinaryRec (9 : R) 1 1 (n + 1) ^ 2 -
        homBinaryRec (9 : R) 1 1 n * homBinaryRec (9 : R) 1 1 (n + 2) = (-1 : R) ^ n) ∧
    (homBinaryRec (9 : R) 1 1 (n + 1) ^ 2 -
        9 * homBinaryRec (9 : R) 1 1 n * homBinaryRec (9 : R) 1 1 (n + 1) -
        homBinaryRec (9 : R) 1 1 n ^ 2 = (-1 : R) ^ n) := by
  have hc := homBinaryRec_cassini (9 : R) 1 n
  have h1 : homBinaryRec (9 : R) 1 1 (n + 1) ^ 2 -
      9 * homBinaryRec (9 : R) 1 1 n * homBinaryRec (9 : R) 1 1 (n + 1) -
      homBinaryRec (9 : R) 1 1 n ^ 2 = (-1 : R) ^ n := by
    rw [homBinaryRec_add_two] at hc
    linear_combination hc
  exact ⟨hc, h1⟩

/-- Positive-index sequence $a_n = W_{n + 1}^2 + 7 W_n W_{n + 1} - 9 W_n^2$ for
$W = \mathrm{homBinaryRec}\, 9\, 1\, 1$. -/
def ramanujanCubicA (n : ℕ) : ℤ :=
  homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 +
    7 * homBinaryRec (9 : ℤ) 1 1 n * homBinaryRec (9 : ℤ) 1 1 (n + 1) -
    9 * homBinaryRec (9 : ℤ) 1 1 n ^ 2

/-- Positive-index sequence $b_n = 2 W_{n + 1}^2 - 4 W_n W_{n + 1} + 12 W_n^2$ for
$W = \mathrm{homBinaryRec}\, 9\, 1\, 1$. -/
def ramanujanCubicB (n : ℕ) : ℤ :=
  2 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 -
    4 * homBinaryRec (9 : ℤ) 1 1 n * homBinaryRec (9 : ℤ) 1 1 (n + 1) +
    12 * homBinaryRec (9 : ℤ) 1 1 n ^ 2

/-- Positive-index sequence $c_n = 2 W_{n + 1}^2 + 10 W_n^2$ for
$W = \mathrm{homBinaryRec}\, 9\, 1\, 1$. -/
def ramanujanCubicC (n : ℕ) : ℤ :=
  2 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 + 10 * homBinaryRec (9 : ℤ) 1 1 n ^ 2

/-- Negative-index sequence $\alpha_n = 9 W_{n + 1}^2 + 7 W_n W_{n + 1} - W_n^2$ for
$W = \mathrm{homBinaryRec}\, 9\, 1\, 1$. -/
def ramanujanCubicAlpha (n : ℕ) : ℤ :=
  9 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 +
    7 * homBinaryRec (9 : ℤ) 1 1 n * homBinaryRec (9 : ℤ) 1 1 (n + 1) -
    homBinaryRec (9 : ℤ) 1 1 n ^ 2

/-- Negative-index sequence $\beta_n = -12 W_{n + 1}^2 - 4 W_n W_{n + 1} - 2 W_n^2$ for
$W = \mathrm{homBinaryRec}\, 9\, 1\, 1$. -/
def ramanujanCubicBeta (n : ℕ) : ℤ :=
  -12 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 -
    4 * homBinaryRec (9 : ℤ) 1 1 n * homBinaryRec (9 : ℤ) 1 1 (n + 1) -
    2 * homBinaryRec (9 : ℤ) 1 1 n ^ 2

/-- Negative-index sequence $\gamma_n = -10 W_{n + 1}^2 - 2 W_n^2$ for
$W = \mathrm{homBinaryRec}\, 9\, 1\, 1$. -/
def ramanujanCubicGamma (n : ℕ) : ℤ :=
  -10 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 - 2 * homBinaryRec (9 : ℤ) 1 1 n ^ 2

lemma ramanujanCubicA_def (n : ℕ) : ramanujanCubicA n = homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 +
    7 * homBinaryRec (9 : ℤ) 1 1 n * homBinaryRec (9 : ℤ) 1 1 (n + 1) -
    9 * homBinaryRec (9 : ℤ) 1 1 n ^ 2 := rfl
lemma ramanujanCubicB_def (n : ℕ) : ramanujanCubicB n =
    2 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 -
    4 * homBinaryRec (9 : ℤ) 1 1 n * homBinaryRec (9 : ℤ) 1 1 (n + 1) +
    12 * homBinaryRec (9 : ℤ) 1 1 n ^ 2 := rfl
lemma ramanujanCubicC_def (n : ℕ) : ramanujanCubicC n =
    2 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 + 10 * homBinaryRec (9 : ℤ) 1 1 n ^ 2 := rfl
lemma ramanujanCubicAlpha_def (n : ℕ) : ramanujanCubicAlpha n =
    9 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 +
    7 * homBinaryRec (9 : ℤ) 1 1 n * homBinaryRec (9 : ℤ) 1 1 (n + 1) -
    homBinaryRec (9 : ℤ) 1 1 n ^ 2 := rfl
lemma ramanujanCubicBeta_def (n : ℕ) : ramanujanCubicBeta n =
    -12 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 -
    4 * homBinaryRec (9 : ℤ) 1 1 n * homBinaryRec (9 : ℤ) 1 1 (n + 1) -
    2 * homBinaryRec (9 : ℤ) 1 1 n ^ 2 := rfl
lemma ramanujanCubicGamma_def (n : ℕ) : ramanujanCubicGamma n =
    -10 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 - 2 * homBinaryRec (9 : ℤ) 1 1 n ^ 2 := rfl

@[simp, grind =] theorem ramanujanCubicA_zero : ramanujanCubicA 0 = 1 := rfl
@[simp, grind =] theorem ramanujanCubicA_one : ramanujanCubicA 1 = 135 := rfl
@[simp, grind =] theorem ramanujanCubicB_zero : ramanujanCubicB 0 = 2 := rfl
@[simp, grind =] theorem ramanujanCubicB_one : ramanujanCubicB 1 = 138 := rfl
@[simp, grind =] theorem ramanujanCubicC_zero : ramanujanCubicC 0 = 2 := rfl
@[simp, grind =] theorem ramanujanCubicC_one : ramanujanCubicC 1 = 172 := rfl
@[simp, grind =] theorem ramanujanCubicAlpha_zero : ramanujanCubicAlpha 0 = 9 := rfl
@[simp, grind =] theorem ramanujanCubicAlpha_one : ramanujanCubicAlpha 1 = 791 := rfl
@[simp, grind =] theorem ramanujanCubicBeta_zero : ramanujanCubicBeta 0 = -12 := rfl
@[simp, grind =] theorem ramanujanCubicBeta_one : ramanujanCubicBeta 1 = -1010 := rfl
@[simp, grind =] theorem ramanujanCubicGamma_zero : ramanujanCubicGamma 0 = -10 := rfl
@[simp, grind =] theorem ramanujanCubicGamma_one : ramanujanCubicGamma 1 = -812 := rfl

private lemma homBinaryRec_negNine_one_eq {R : Type*} [CommRing R] (n : ℕ) :
    homBinaryRec (-9 : R) 1 1 n = (-1 : R) ^ (n + 1) * homBinaryRec (9 : R) 1 1 n := by
  suffices h : ∀ k, homBinaryRec (-9 : R) 1 1 k = (-1 : R) ^ (k + 1) * homBinaryRec (9 : R) 1 1 k ∧
      homBinaryRec (-9 : R) 1 1 (k + 1) = (-1 : R) ^ (k + 2) * homBinaryRec (9 : R) 1 1 (k + 1) from
    (h n).1
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [homBinaryRec_add_two, homBinaryRec_add_two, ih.2, ih.1]
    simp only [pow_succ]; ring

private lemma ramanujan_neg_quad_eq_negNine {R : Type*} [CommRing R] (c₁ c₂ c₃ : R) (n : ℕ) :
    c₁ * homBinaryRec (9 : R) 1 1 (n + 1) ^ 2 +
        c₂ * homBinaryRec (9 : R) 1 1 n * homBinaryRec (9 : R) 1 1 (n + 1) +
        c₃ * homBinaryRec (9 : R) 1 1 n ^ 2 =
      c₁ * homBinaryRec (-9 : R) 1 1 (n + 1) ^ 2 -
        c₂ * homBinaryRec (-9 : R) 1 1 n * homBinaryRec (-9 : R) 1 1 (n + 1) +
        c₃ * homBinaryRec (-9 : R) 1 1 n ^ 2 := by
  rw [homBinaryRec_negNine_one_eq n, homBinaryRec_negNine_one_eq (n + 1)]
  have hsq : ((-1 : R) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; ring
  have hsq' : ((-1 : R) ^ (n + 1 + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; ring
  have hmul : (-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1 + 1) = -1 := by
    rw [pow_succ]; linear_combination -hsq
  linear_combination -(c₃ * homBinaryRec (9 : R) 1 1 n ^ 2) * hsq -
    (c₁ * homBinaryRec (9 : R) 1 1 (n + 1) ^ 2) * hsq' +
    (c₂ * homBinaryRec (9 : R) 1 1 n * homBinaryRec (9 : R) 1 1 (n + 1)) * hmul

private lemma homBinaryRec_9_cast {K : Type*} [Field K] (k : ℕ) :
    ((homBinaryRec (9 : ℤ) 1 1 k : ℤ) : K) = homBinaryRec (9 : K) 1 1 k := by
  have h := homBinaryRec_map (Int.castRingHom K) 9 1 1 k
  simpa only [eq_intCast, Int.cast_ofNat, Int.cast_one] using h

private lemma ramanujan_neg_bilateral_eq {K : Type*} [Field K] (c₁ c₂ c₃ : ℤ)
    {α : ℕ → ℤ}
    (hα : ∀ n, α n = -(c₁ * homBinaryRec (9 : ℤ) 1 1 n ^ 2 -
      c₂ * homBinaryRec (9 : ℤ) 1 1 n * homBinaryRec (9 : ℤ) 1 1 (n + 1) +
      c₃ * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2)) (n : ℕ) :
    (α n : K) = -((c₁ : K) * bilateralBinaryRec (9 : K) 1 (-(n : ℤ)) ^ 2 +
      (c₂ : K) * bilateralBinaryRec (9 : K) 1 (-((n + 1 : ℕ) : ℤ)) *
        bilateralBinaryRec (9 : K) 1 (-(n : ℤ)) +
      (c₃ : K) * bilateralBinaryRec (9 : K) 1 (-((n + 1 : ℕ) : ℤ)) ^ 2) := by
  rw [bilateralBinaryRec_neg_natCast (9 : K) 1 n, bilateralBinaryRec_neg_natCast (9 : K) 1 (n + 1)]
  rw [hα n]
  push_cast
  rw [homBinaryRec_9_cast n, homBinaryRec_9_cast (n + 1)]
  have hsq : ∀ k : ℕ, ((-1 : K) ^ k) ^ 2 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hmul : (-1 : K) ^ (n + 1 + 1) * (-1 : K) ^ (n + 1) = -1 := by
    rw [pow_succ', mul_assoc, ← sq, hsq (n + 1), mul_one]
  simp only [one_pow, div_one, mul_pow]
  rw [hsq (n + 1), hsq (n + 1 + 1)]
  have hcross : (c₂ : K) * ((-1 : K) ^ (n + 1 + 1) * homBinaryRec (9 : K) 1 1 (n + 1)) *
      ((-1 : K) ^ (n + 1) * homBinaryRec (9 : K) 1 1 n) =
      -((c₂ : K) * homBinaryRec (9 : K) 1 1 (n + 1) * homBinaryRec (9 : K) 1 1 n) := by
    calc
      (c₂ : K) * ((-1 : K) ^ (n + 1 + 1) * homBinaryRec (9 : K) 1 1 (n + 1)) *
          ((-1 : K) ^ (n + 1) * homBinaryRec (9 : K) 1 1 n)
        = ((-1 : K) ^ (n + 1 + 1) * (-1 : K) ^ (n + 1)) *
            ((c₂ : K) * homBinaryRec (9 : K) 1 1 (n + 1) * homBinaryRec (9 : K) 1 1 n) := by ring
      _ = -((c₂ : K) * homBinaryRec (9 : K) 1 1 (n + 1) * homBinaryRec (9 : K) 1 1 n) := by
          rw [hmul]; ring
  rw [hcross]
  ring

/-- Formal Laurent series identities at $0$ and $\infty$ over any field $K$ for the concrete
Ramanujan sequences `ramanujanCubicA` .. `ramanujanCubicGamma`. -/
theorem ramanujanCubic_laurentSeries {K : Type*} [Field K] :
    let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    ((quadSeries (1 : K) 53 9 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-82) (-82) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (ramanujanCubicA n : K)) : LaurentSeries K) ∧
    ((quadSeries (2 : K) (-26) (-12) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-82) (-82) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (ramanujanCubicB n : K)) : LaurentSeries K) ∧
    ((quadSeries (2 : K) 8 (-10) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-82) (-82) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (ramanujanCubicC n : K)) : LaurentSeries K) ∧
    (HahnSeries.C (1 : K) + HahnSeries.C 53 * X_L⁻¹ + HahnSeries.C 9 * X_L⁻¹ ^ 2) /
        (HahnSeries.C (1 : K) + HahnSeries.C (-82) * X_L⁻¹ + HahnSeries.C (-82) * X_L⁻¹ ^ 2 +
          HahnSeries.C 1 * X_L⁻¹ ^ 3) =
      X_L * (PowerSeries.mk (fun n ↦ (ramanujanCubicAlpha n : K)) : LaurentSeries K) ∧
    (HahnSeries.C (2 : K) + HahnSeries.C (-26) * X_L⁻¹ + HahnSeries.C (-12) * X_L⁻¹ ^ 2) /
        (HahnSeries.C (1 : K) + HahnSeries.C (-82) * X_L⁻¹ + HahnSeries.C (-82) * X_L⁻¹ ^ 2 +
          HahnSeries.C 1 * X_L⁻¹ ^ 3) =
      X_L * (PowerSeries.mk (fun n ↦ (ramanujanCubicBeta n : K)) : LaurentSeries K) ∧
    (HahnSeries.C (2 : K) + HahnSeries.C 8 * X_L⁻¹ + HahnSeries.C (-10) * X_L⁻¹ ^ 2) /
        (HahnSeries.C (1 : K) + HahnSeries.C (-82) * X_L⁻¹ + HahnSeries.C (-82) * X_L⁻¹ ^ 2 +
          HahnSeries.C 1 * X_L⁻¹ ^ 3) =
      X_L * (PowerSeries.mk (fun n ↦ (ramanujanCubicGamma n : K)) : LaurentSeries K) :=
  ⟨laurent_of_quad (9 : K) 1 1 7 (-9) (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun n ↦ by
        rw [ramanujanCubicA_def]; push_cast
        rw [homBinaryRec_9_cast n, homBinaryRec_9_cast (n + 1)]; ring),
    laurent_of_quad (9 : K) 1 2 (-4) 12 (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun n ↦ by
        rw [ramanujanCubicB_def]; push_cast
        rw [homBinaryRec_9_cast n, homBinaryRec_9_cast (n + 1)]; ring),
    laurent_of_quad (9 : K) 1 2 0 10 (by ring) (by ring) (by ring) rfl (by ring) (by ring)
      (fun n ↦ by
        rw [ramanujanCubicC_def]; push_cast
        rw [homBinaryRec_9_cast n, homBinaryRec_9_cast (n + 1)]; ring),
    laurentRev_of_quad (9 : K) 1 1 7 (-9) one_ne_zero (by ring) (by ring) (by ring)
      rfl (by ring) (by ring) (α := fun n ↦ (ramanujanCubicAlpha n : K))
      (fun n ↦ by
        simpa only [Int.cast_one, Int.cast_ofNat, Int.cast_neg] using
          ramanujan_neg_bilateral_eq (α := ramanujanCubicAlpha) 1 7 (-9)
            (fun m ↦ by rw [ramanujanCubicAlpha_def]; ring) n),
    laurentRev_of_quad (9 : K) 1 2 (-4) 12 one_ne_zero (by ring) (by ring) (by ring)
      rfl (by ring) (by ring) (α := fun n ↦ (ramanujanCubicBeta n : K))
      (fun n ↦ by
        simpa only [Int.cast_ofNat, Int.cast_neg] using
          ramanujan_neg_bilateral_eq (α := ramanujanCubicBeta) 2 (-4) 12
            (fun m ↦ by rw [ramanujanCubicBeta_def]; ring) n),
    laurentRev_of_quad (9 : K) 1 2 0 10 one_ne_zero (by ring) (by ring) (by ring)
      rfl (by ring) (by ring) (α := fun n ↦ (ramanujanCubicGamma n : K))
      (fun n ↦ by
        simpa only [Int.cast_ofNat, Int.cast_zero] using
          ramanujan_neg_bilateral_eq (α := ramanujanCubicGamma) 2 0 10
            (fun m ↦ by rw [ramanujanCubicGamma_def]; ring) n)⟩

/-- Real-analytic generating function expansions near $0$ and as $x \to +\infty$ for the concrete
Ramanujan sequences `ramanujanCubicA` .. `ramanujanCubicGamma`. -/
theorem ramanujanCubic_hasSum :
    (∀ᶠ x : ℝ in nhds (0 : ℝ),
      HasSum (fun n ↦ (ramanujanCubicA n : ℝ) * x ^ n)
        ((1 + 53 * x + 9 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)) ∧
      HasSum (fun n ↦ (ramanujanCubicB n : ℝ) * x ^ n)
        ((2 - 26 * x - 12 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)) ∧
      HasSum (fun n ↦ (ramanujanCubicC n : ℝ) * x ^ n)
        ((2 + 8 * x - 10 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3))) ∧
    (∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (ramanujanCubicAlpha ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((1 + 53 * x + 9 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)) ∧
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (ramanujanCubicBeta ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 - 26 * x - 12 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)) ∧
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦
          (ramanujanCubicGamma ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 + 8 * x - 10 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3))) := by
  have hα_eq : ∀ n, ((ramanujanCubicAlpha n : ℤ) : ℚ) =
      -((1 : ℚ) * bilateralBinaryRec (9 : ℚ) 1 (-(n : ℤ)) ^ 2 +
        7 * bilateralBinaryRec (9 : ℚ) 1 (-((n + 1 : ℕ) : ℤ)) *
          bilateralBinaryRec (9 : ℚ) 1 (-(n : ℤ)) +
        (-9) * bilateralBinaryRec (9 : ℚ) 1 (-((n + 1 : ℕ) : ℤ)) ^ 2) :=
    ramanujan_neg_bilateral_eq 1 7 (-9) fun m ↦ by rw [ramanujanCubicAlpha_def]; ring
  have hβ_eq : ∀ n, ((ramanujanCubicBeta n : ℤ) : ℚ) =
      -((2 : ℚ) * bilateralBinaryRec (9 : ℚ) 1 (-(n : ℤ)) ^ 2 +
        (-4) * bilateralBinaryRec (9 : ℚ) 1 (-((n + 1 : ℕ) : ℤ)) *
          bilateralBinaryRec (9 : ℚ) 1 (-(n : ℤ)) +
        12 * bilateralBinaryRec (9 : ℚ) 1 (-((n + 1 : ℕ) : ℤ)) ^ 2) :=
    ramanujan_neg_bilateral_eq 2 (-4) 12 fun m ↦ by rw [ramanujanCubicBeta_def]; ring
  have hγ_eq : ∀ n, ((ramanujanCubicGamma n : ℤ) : ℚ) =
      -((2 : ℚ) * bilateralBinaryRec (9 : ℚ) 1 (-(n : ℤ)) ^ 2 +
        0 * bilateralBinaryRec (9 : ℚ) 1 (-((n + 1 : ℕ) : ℤ)) *
          bilateralBinaryRec (9 : ℚ) 1 (-(n : ℤ)) +
        10 * bilateralBinaryRec (9 : ℚ) 1 (-((n + 1 : ℕ) : ℤ)) ^ 2) :=
    ramanujan_neg_bilateral_eq 2 0 10 fun m ↦ by rw [ramanujanCubicGamma_def]; ring
  refine ⟨?_, ?_⟩
  · simp only [Filter.eventually_and]
    exact ⟨
      hasSum_int_of_quad 9 1 1 7 (-9)
        (f := fun x ↦ (1 + 53 * x + 9 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3))
        (fun n ↦ by rw [ramanujanCubicA_def]; ring) (fun _ ↦ by push_cast; ring),
      hasSum_int_of_quad 9 1 2 (-4) 12
        (f := fun x ↦ (2 - 26 * x - 12 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3))
        (fun n ↦ by rw [ramanujanCubicB_def]; ring) (fun _ ↦ by push_cast; ring),
      hasSum_int_of_quad 9 1 2 0 10
        (f := fun x ↦ (2 + 8 * x - 10 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3))
        (fun n ↦ by rw [ramanujanCubicC_def]; ring) (fun _ ↦ by push_cast; ring)⟩
  · simp only [Filter.eventually_and]
    exact ⟨
      (hasSum_rat_Ici_of_quad_neg 9 1 1 7 (-9) one_ne_zero
        (α := fun n ↦ (ramanujanCubicAlpha n : ℚ))
        (f := fun x ↦ (1 + 53 * x + 9 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3))
        hα_eq (fun _ ↦ by push_cast; ring)).mono (fun x hx ↦ by simpa using hx),
      (hasSum_rat_Ici_of_quad_neg 9 1 2 (-4) 12 one_ne_zero
        (α := fun n ↦ (ramanujanCubicBeta n : ℚ))
        (f := fun x ↦ (2 - 26 * x - 12 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3))
        hβ_eq (fun _ ↦ by push_cast; ring)).mono (fun x hx ↦ by simpa using hx),
      (hasSum_rat_Ici_of_quad_neg 9 1 2 0 10 one_ne_zero
        (α := fun n ↦ (ramanujanCubicGamma n : ℚ))
        (f := fun x ↦ (2 + 8 * x - 10 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3))
        hγ_eq (fun _ ↦ by push_cast; ring)).mono (fun x hx ↦ by simpa using hx)⟩

/-- Unconditional positive-index cubic identity $a_n^3 + b_n^3 = c_n^3 + (-1)^n$ for the
concrete Ramanujan sequences. -/
theorem ramanujanCubic_sum_pow_three (n : ℕ) :
    ramanujanCubicA n ^ 3 + ramanujanCubicB n ^ 3 = ramanujanCubicC n ^ 3 + (-1 : ℤ) ^ n := by
  have hd := (ramanujanCubic_cassini (R := ℤ) n).2
  have hp : ((-1 : ℤ) ^ n) ^ 3 = (-1 : ℤ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, show (-1 : ℤ) ^ 3 = -1 by norm_num]
  rw [ramanujanCubicA_def, ramanujanCubicB_def, ramanujanCubicC_def, ← hp, ← hd]
  linear_combination
    hirschhorn_craig_parametric_cubes (homBinaryRec (9 : ℤ) 1 1 (n + 1))
      (homBinaryRec (9 : ℤ) 1 1 n)

/-- Unconditional negative-index cubic identity $\alpha_n^3 + \beta_n^3 = \gamma_n^3 + (-1)^n$
for the concrete Ramanujan sequences. -/
theorem ramanujanCubic_neg_sum_pow_three (n : ℕ) :
    ramanujanCubicAlpha n ^ 3 + ramanujanCubicBeta n ^ 3 =
      ramanujanCubicGamma n ^ 3 + (-1 : ℤ) ^ n := by
  have hd : homBinaryRec (-9 : ℤ) 1 1 n ^ 2 -
      9 * homBinaryRec (-9 : ℤ) 1 1 n * homBinaryRec (-9 : ℤ) 1 1 (n + 1) -
      homBinaryRec (-9 : ℤ) 1 1 (n + 1) ^ 2 = -((-1 : ℤ) ^ n) := by
    have hc := homBinaryRec_cassini (-9 : ℤ) 1 n
    rw [homBinaryRec_add_two] at hc
    linear_combination -hc
  have hp0 : ((-1 : ℤ) ^ n) ^ 3 = (-1 : ℤ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, show (-1 : ℤ) ^ 3 = -1 by norm_num]
  have hp : (-((-1 : ℤ) ^ n)) ^ 3 = -((-1 : ℤ) ^ n) := by
    rw [neg_pow, hp0]; ring
  have ha : -ramanujanCubicAlpha n =
      homBinaryRec (-9 : ℤ) 1 1 n ^ 2 +
        7 * homBinaryRec (-9 : ℤ) 1 1 n * homBinaryRec (-9 : ℤ) 1 1 (n + 1) -
        9 * homBinaryRec (-9 : ℤ) 1 1 (n + 1) ^ 2 := by
    rw [ramanujanCubicAlpha_def]
    linear_combination -ramanujan_neg_quad_eq_negNine (9 : ℤ) 7 (-1) n
  have hb : -ramanujanCubicBeta n =
      2 * homBinaryRec (-9 : ℤ) 1 1 n ^ 2 -
        4 * homBinaryRec (-9 : ℤ) 1 1 n * homBinaryRec (-9 : ℤ) 1 1 (n + 1) +
        12 * homBinaryRec (-9 : ℤ) 1 1 (n + 1) ^ 2 := by
    rw [ramanujanCubicBeta_def]
    linear_combination -ramanujan_neg_quad_eq_negNine (-12 : ℤ) (-4) (-2) n
  have hc : -ramanujanCubicGamma n =
      2 * homBinaryRec (-9 : ℤ) 1 1 n ^ 2 + 10 * homBinaryRec (-9 : ℤ) 1 1 (n + 1) ^ 2 := by
    rw [ramanujanCubicGamma_def]
    linear_combination -ramanujan_neg_quad_eq_negNine (-10 : ℤ) 0 (-2) n
  have hhc := hirschhorn_craig_parametric_cubes (homBinaryRec (-9 : ℤ) 1 1 n)
    (homBinaryRec (-9 : ℤ) 1 1 (n + 1))
  rw [← ha, ← hb, ← hc, hd, hp] at hhc
  linear_combination -hhc

/-- Numerical examples at $n = 1, 2$ for the positive-index Ramanujan cubic family and at
$n = 0, 1, 2$ for the negative-index Ramanujan cubic family. -/
theorem ramanujanCubic_examples :
    (ramanujanCubicA 1, ramanujanCubicB 1, ramanujanCubicC 1, (-1 : ℤ) ^ 1) =
        (135, 138, 172, -1) ∧
    (ramanujanCubicA 2, ramanujanCubicB 2, ramanujanCubicC 2, (-1 : ℤ) ^ 2) =
        (11161, 11468, 14258, 1) ∧
    (ramanujanCubicAlpha 0, ramanujanCubicBeta 0, ramanujanCubicGamma 0, (-1 : ℤ) ^ 0) =
        (9, -12, -10, 1) ∧
    (ramanujanCubicAlpha 1, ramanujanCubicBeta 1, ramanujanCubicGamma 1, (-1 : ℤ) ^ 1) =
        (791, -1010, -812, -1) ∧
    (ramanujanCubicAlpha 2, ramanujanCubicBeta 2, ramanujanCubicGamma 2, (-1 : ℤ) ^ 2) =
        (65601, -83802, -67402, 1) := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, ?_⟩ <;>
    simp [ramanujanCubicA_def, ramanujanCubicB_def, ramanujanCubicC_def,
      ramanujanCubicAlpha_def, ramanujanCubicBeta_def, ramanujanCubicGamma_def]

/-- Strict monotonicity of the third component sequence `ramanujanCubicC`. -/
theorem ramanujanCubicC_strictMono : StrictMono ramanujanCubicC := by
  have h : ramanujanCubicC = fun n ↦
      2 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 + 10 * homBinaryRec (9 : ℤ) 1 1 n ^ 2 :=
    funext ramanujanCubicC_def
  rw [h]; exact strictMono_homBinaryRec_quad (by norm_num) (by norm_num) (by norm_num)

private lemma ramanujanCubicNegGamma_strictMono : StrictMono (fun n ↦ -ramanujanCubicGamma n) := by
  have h : (fun n ↦ -ramanujanCubicGamma n) = fun n ↦
      10 * homBinaryRec (9 : ℤ) 1 1 (n + 1) ^ 2 + 2 * homBinaryRec (9 : ℤ) 1 1 n ^ 2 :=
    funext fun n ↦ by rw [ramanujanCubicGamma_def]; ring
  rw [h]; exact strictMono_homBinaryRec_quad (by norm_num) (by norm_num) (by norm_num)

/-- The positive-index Ramanujan cubic family produces infinitely many distinct $4$-tuple integer
solutions to $A^3 + B^3 = C^3 + D^3$. -/
theorem ramanujanCubic_infinite :
    (Set.range fun n ↦ (ramanujanCubicA n, ramanujanCubicB n,
      ramanujanCubicC n, (-1 : ℤ) ^ n)).Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦
    ramanujanCubicC_strictMono.injective (congrArg (fun t ↦ t.2.2.1) h)

/-- The negative-index Ramanujan cubic family produces infinitely many distinct $4$-tuple integer
solutions to $A^3 + B^3 = C^3 + D^3$. -/
theorem ramanujanCubic_neg_infinite :
    (Set.range fun n ↦ (ramanujanCubicAlpha n, ramanujanCubicBeta n,
      ramanujanCubicGamma n, (-1 : ℤ) ^ n)).Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦
    ramanujanCubicNegGamma_strictMono.injective
      (neg_inj.mpr (congrArg (fun t ↦ t.2.2.1) h))

/-- Formal power series formulation of Ramanujan's lost-notebook cubic identity over any
commutative ring $R$. -/
theorem ramanujan_cubic_powerSeries {R : Type*} [CommRing R] {a b c α β γ : ℕ → R}
    (ha : cubicSeries 1 (-82) (-82) 1 * PowerSeries.mk a = quadSeries 1 53 9)
    (hb : cubicSeries 1 (-82) (-82) 1 * PowerSeries.mk b = quadSeries 2 (-26) (-12))
    (hc : cubicSeries 1 (-82) (-82) 1 * PowerSeries.mk c = quadSeries 2 8 (-10))
    (hα : cubicSeries 1 (-82) (-82) 1 * PowerSeries.mk α = quadSeries 9 53 1)
    (hβ : cubicSeries 1 (-82) (-82) 1 * PowerSeries.mk β = quadSeries (-12) (-26) 2)
    (hγ : cubicSeries 1 (-82) (-82) 1 * PowerSeries.mk γ = quadSeries (-10) 8 2) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + (-1 : R) ^ n ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 + (-1 : R) ^ n := by
  have ha' := eq_quad_of_cubic_mk (9 : R) 1 1 7 (-9)
    (cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) ha) n
  have hb' := eq_quad_of_cubic_mk (9 : R) 1 2 (-4) 12
    (cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hb) n
  have hc' := eq_quad_of_cubic_mk (9 : R) 1 2 0 10
    (cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hc) n
  have hα' := eq_quad_of_cubic_mk (-9 : R) 1 9 (-7) (-1)
    (cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hα) n
  have hβ' := eq_quad_of_cubic_mk (-9 : R) 1 (-12) 4 (-2)
    (cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hβ) n
  have hγ' := eq_quad_of_cubic_mk (-9 : R) 1 (-10) 0 (-2)
    (cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hγ) n
  have hpos_d := (ramanujanCubic_cassini (R := R) n).2
  have hneg_d : homBinaryRec (-9 : R) 1 1 n ^ 2 -
      9 * homBinaryRec (-9 : R) 1 1 n * homBinaryRec (-9 : R) 1 1 (n + 1) -
      homBinaryRec (-9 : R) 1 1 (n + 1) ^ 2 = -((-1 : R) ^ n) := by
    have hcas := homBinaryRec_cassini (-9 : R) 1 n
    rw [homBinaryRec_add_two] at hcas
    linear_combination -hcas
  have hp : ((-1 : R) ^ n) ^ 3 = (-1 : R) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, show (-1 : R) ^ 3 = -1 by ring]
  have hp_neg : (-((-1 : R) ^ n)) ^ 3 = -((-1 : R) ^ n) := by
    rw [neg_pow, hp]; ring
  refine ⟨?_, ?_⟩
  · rw [ha', hb', hc', ← hp, ← hpos_d]
    linear_combination
      hirschhorn_craig_parametric_cubes (homBinaryRec (9 : R) 1 1 (n + 1))
        (homBinaryRec (9 : R) 1 1 n)
  · have hhc := hirschhorn_craig_parametric_cubes (homBinaryRec (-9 : R) 1 1 n)
      (homBinaryRec (-9 : R) 1 1 (n + 1))
    rw [hα', hβ', hγ']
    rw [show homBinaryRec (-9 : R) 1 1 n ^ 2 +
        7 * homBinaryRec (-9 : R) 1 1 n * homBinaryRec (-9 : R) 1 1 (n + 1) -
        9 * homBinaryRec (-9 : R) 1 1 (n + 1) ^ 2 =
        -(9 * homBinaryRec (-9 : R) 1 1 (n + 1) ^ 2 +
          (-7) * homBinaryRec (-9 : R) 1 1 n * homBinaryRec (-9 : R) 1 1 (n + 1) +
          (-1) * homBinaryRec (-9 : R) 1 1 n ^ 2) by ring,
      show 2 * homBinaryRec (-9 : R) 1 1 n ^ 2 -
        4 * homBinaryRec (-9 : R) 1 1 n * homBinaryRec (-9 : R) 1 1 (n + 1) +
        12 * homBinaryRec (-9 : R) 1 1 (n + 1) ^ 2 =
        -((-12) * homBinaryRec (-9 : R) 1 1 (n + 1) ^ 2 +
          4 * homBinaryRec (-9 : R) 1 1 n * homBinaryRec (-9 : R) 1 1 (n + 1) +
          (-2) * homBinaryRec (-9 : R) 1 1 n ^ 2) by ring,
      show 2 * homBinaryRec (-9 : R) 1 1 n ^ 2 + 10 * homBinaryRec (-9 : R) 1 1 (n + 1) ^ 2 =
        -((-10) * homBinaryRec (-9 : R) 1 1 (n + 1) ^ 2 +
          0 * homBinaryRec (-9 : R) 1 1 n * homBinaryRec (-9 : R) 1 1 (n + 1) +
          (-2) * homBinaryRec (-9 : R) 1 1 n ^ 2) by ring,
      hneg_d, hp_neg] at hhc
    linear_combination -hhc

/-- Formal Laurent series formulation of Ramanujan's lost-notebook cubic identity over any
field $K$. -/
theorem ramanujan_cubic_laurentSeries {K : Type*} [Field K] {a b c α β γ : ℕ → K}
    (ha : ((quadSeries (1 : K) 53 9 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-82) (-82) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk a : LaurentSeries K))
    (hb : ((quadSeries (2 : K) (-26) (-12) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-82) (-82) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk b : LaurentSeries K))
    (hc : ((quadSeries (2 : K) 8 (-10) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-82) (-82) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk c : LaurentSeries K))
    (hα : let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (HahnSeries.C (1 : K) + HahnSeries.C 53 * X_L⁻¹ + HahnSeries.C 9 * X_L⁻¹ ^ 2) /
          (HahnSeries.C (1 : K) + HahnSeries.C (-82) * X_L⁻¹ + HahnSeries.C (-82) * X_L⁻¹ ^ 2 +
            HahnSeries.C 1 * X_L⁻¹ ^ 3) =
        X_L * (PowerSeries.mk α : LaurentSeries K))
    (hβ : let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (HahnSeries.C (2 : K) + HahnSeries.C (-26) * X_L⁻¹ + HahnSeries.C (-12) * X_L⁻¹ ^ 2) /
          (HahnSeries.C (1 : K) + HahnSeries.C (-82) * X_L⁻¹ + HahnSeries.C (-82) * X_L⁻¹ ^ 2 +
            HahnSeries.C 1 * X_L⁻¹ ^ 3) =
        X_L * (PowerSeries.mk β : LaurentSeries K))
    (hγ : let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (HahnSeries.C (2 : K) + HahnSeries.C 8 * X_L⁻¹ + HahnSeries.C (-10) * X_L⁻¹ ^ 2) /
          (HahnSeries.C (1 : K) + HahnSeries.C (-82) * X_L⁻¹ + HahnSeries.C (-82) * X_L⁻¹ ^ 2 +
            HahnSeries.C 1 * X_L⁻¹ ^ 3) =
        X_L * (PowerSeries.mk γ : LaurentSeries K)) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + (-1 : K) ^ n ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 + (-1 : K) ^ n :=
  ramanujan_cubic_powerSeries
    ((laurentSeries_div_eq_mk_iff one_ne_zero (-82 : K) (-82) 1 1 53 9 a).1 ha)
    ((laurentSeries_div_eq_mk_iff one_ne_zero (-82 : K) (-82) 1 2 (-26) (-12) b).1 hb)
    ((laurentSeries_div_eq_mk_iff one_ne_zero (-82 : K) (-82) 1 2 8 (-10) c).1 hc)
    ((laurentSeries_inv_div_eq_X_mul_mk_iff one_ne_zero 1 (-82 : K) (-82) 1 53 9 α).1 hα)
    ((laurentSeries_inv_div_eq_X_mul_mk_iff one_ne_zero 1 (-82 : K) (-82) 2 (-26) (-12) β).1 hβ)
    ((laurentSeries_inv_div_eq_X_mul_mk_iff one_ne_zero 1 (-82 : K) (-82) 2 8 (-10) γ).1 hγ) n

/-- Real-analytic generating function formulation of Ramanujan's lost-notebook cubic identity
near $0$ and as $x \to +\infty$. -/
theorem ramanujan_cubic {a b c α β γ : ℕ → ℝ}
    (ha : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ a n * x ^ n)
      ((1 + 53 * x + 9 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)))
    (hb : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ b n * x ^ n)
      ((2 - 26 * x - 12 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)))
    (hc : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ c n * x ^ n)
      ((2 + 8 * x - 10 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)))
    (hα : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ α ((n : ℕ) - 1) * x ^ (-(n : ℤ)))
        ((1 + 53 * x + 9 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)))
    (hβ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ β ((n : ℕ) - 1) * x ^ (-(n : ℤ)))
        ((2 - 26 * x - 12 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)))
    (hγ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ γ ((n : ℕ) - 1) * x ^ (-(n : ℤ)))
        ((2 + 8 * x - 10 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3))) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + (-1 : ℝ) ^ n ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 + (-1 : ℝ) ^ n :=
  ramanujan_cubic_powerSeries
    (cubic_mk_of_hasSum (fun _ ↦ by ring) ha)
    (cubic_mk_of_hasSum (fun _ ↦ by ring) hb)
    (cubic_mk_of_hasSum (fun _ ↦ by ring) hc)
    (cubicRev_mk_of_hasSum_Ici one_ne_zero (fun _ ↦ by ring) hα)
    (cubicRev_mk_of_hasSum_Ici one_ne_zero (fun _ ↦ by ring) hβ)
    (cubicRev_mk_of_hasSum_Ici one_ne_zero (fun _ ↦ by ring) hγ) n

/-- Integer-sequence formulation of Ramanujan's lost-notebook cubic identity. -/
theorem ramanujan_cubic_int {a b c α β γ : ℕ → ℤ}
    (ha : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (a n : ℝ) * x ^ n)
      ((1 + 53 * x + 9 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)))
    (hb : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (b n : ℝ) * x ^ n)
      ((2 - 26 * x - 12 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)))
    (hc : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (c n : ℝ) * x ^ n)
      ((2 + 8 * x - 10 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)))
    (hα : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ (α ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((1 + 53 * x + 9 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)))
    (hβ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ (β ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 - 26 * x - 12 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3)))
    (hγ : ∀ᶠ x : ℝ in Filter.atTop,
      HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ (γ ((n : ℕ) - 1) : ℝ) * x ^ (-(n : ℤ)))
        ((2 + 8 * x - 10 * x ^ 2) / (1 - 82 * x - 82 * x ^ 2 + x ^ 3))) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + (-1 : ℤ) ^ n ∧
      α n ^ 3 + β n ^ 3 = γ n ^ 3 + (-1 : ℤ) ^ n := by
  have h := ramanujan_cubic
    (a := fun m ↦ (a m : ℝ)) (b := fun m ↦ (b m : ℝ)) (c := fun m ↦ (c m : ℝ))
    (α := fun m ↦ (α m : ℝ)) (β := fun m ↦ (β m : ℝ)) (γ := fun m ↦ (γ m : ℝ))
    ha hb hc hα hβ hγ n
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-! ### Fibonacci cubic family ($1 - 2x - 2x^2 + x^3$) -/

private lemma hasSum_fib_of_quad (c₁ c₂ c₃ : ℤ) {a : ℕ → ℤ} {f : ℝ → ℝ}
    (ha : ∀ n, a n = c₁ * (Nat.fib (n + 1) : ℤ) ^ 2 +
      c₂ * (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) + c₃ * (Nat.fib n : ℤ) ^ 2)
    (hf : ∀ x : ℝ, f x =
      ((c₁ : ℝ) + ((c₂ + c₃ - c₁ : ℤ) : ℝ) * x + ((-c₃ : ℤ) : ℝ) * x ^ 2) /
        (1 - 2 * x - 2 * x ^ 2 + x ^ 3)) :
    ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (a n : ℝ) * x ^ n) (f x) :=
  hasSum_int_of_quad 1 1 c₁ c₂ c₃
    (fun n ↦ by rw [ha n, homBinaryRec_one_one_eq_fib, homBinaryRec_one_one_eq_fib])
    (fun x ↦ by rw [hf x]; push_cast; ring)

private lemma fib_cubic_mk_of_quad {R : Type*} [CommRing R] (c₁ c₂ c₃ : R) {a : ℕ → R}
    (ha : ∀ n, a n = c₁ * (Nat.fib (n + 1) : R) ^ 2 +
      c₂ * (Nat.fib n : R) * (Nat.fib (n + 1) : R) + c₃ * (Nat.fib n : R) ^ 2) :
    cubicSeries 1 (-2) (-2) 1 * PowerSeries.mk a = quadSeries c₁ (c₂ + c₃ - c₁) (-c₃) :=
  cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring)
    (cubic_mk_of_quad (1 : R) 1 c₁ c₂ c₃ fun n ↦ by
      rw [ha n, homBinaryRec_one_one_eq_fib, homBinaryRec_one_one_eq_fib])

private lemma fib_laurent_of_quad {K : Type*} [Field K] (c₁ c₂ c₃ : K) {p₀ p₁ p₂ : K}
    {a : ℕ → K} (hp₀ : p₀ = c₁) (hp₁ : p₁ = c₂ + c₃ - c₁) (hp₂ : p₂ = -c₃)
    (ha : ∀ n, a n = c₁ * (Nat.fib (n + 1) : K) ^ 2 +
      c₂ * (Nat.fib n : K) * (Nat.fib (n + 1) : K) + c₃ * (Nat.fib n : K) ^ 2) :
    ((quadSeries p₀ p₁ p₂ : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-2) (-2) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk a : LaurentSeries K) :=
  laurent_of_quad (1 : K) 1 c₁ c₂ c₃ (by ring) (by ring) (by ring) hp₀ (by rw [hp₁]; ring)
    (by rw [hp₂]; ring) fun n ↦ by
      rw [ha n, homBinaryRec_one_one_eq_fib, homBinaryRec_one_one_eq_fib]

/-- Formal power series generating functions for $F_n^2$ and $F_n F_{n + 1}$ over any commutative
ring $R$, with denominator $1 - 2X - 2X^2 + X^3$. -/
theorem fibCubic_aux_powerSeries {R : Type*} [CommRing R] :
    cubicSeries (1 : R) (-2) (-2) 1 * PowerSeries.mk (fun n ↦ (Nat.fib n : R) ^ 2) =
      quadSeries 0 1 (-1) ∧
    cubicSeries (1 : R) (-2) (-2) 1 *
        PowerSeries.mk (fun n ↦ (Nat.fib n : R) * (Nat.fib (n + 1) : R)) =
      quadSeries 0 1 0 :=
  ⟨cubic_rw rfl rfl rfl rfl rfl (by ring) (by ring)
      (fib_cubic_mk_of_quad (0 : R) 0 1 fun _ ↦ by ring),
    cubic_rw rfl rfl rfl rfl rfl (by ring) (by ring)
      (fib_cubic_mk_of_quad (0 : R) 1 0 fun _ ↦ by ring)⟩

/-- Formal Laurent series generating functions for $F_n^2$ and $F_n F_{n + 1}$ over any field
$K$. -/
theorem fibCubic_aux_laurentSeries {K : Type*} [Field K] :
    ((quadSeries (0 : K) 1 (-1) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-2) (-2) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (Nat.fib n : K) ^ 2) : LaurentSeries K) ∧
    ((quadSeries (0 : K) 1 0 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-2) (-2) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (Nat.fib n : K) * (Nat.fib (n + 1) : K)) : LaurentSeries K) :=
  ⟨fib_laurent_of_quad (0 : K) 0 1 rfl (by ring) (by ring) (fun _ ↦ by ring),
    fib_laurent_of_quad (0 : K) 1 0 rfl (by ring) (by ring) (fun _ ↦ by ring)⟩

/-- Real-analytic generating function expansions near $0$ for $F_n^2$ and $F_n F_{n + 1}$. -/
theorem fibCubic_aux_hasSum :
    ∀ᶠ x : ℝ in nhds (0 : ℝ),
      HasSum (fun n ↦ ((Nat.fib n : ℝ) ^ 2) * x ^ n)
        ((x - x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)) ∧
      HasSum (fun n ↦ ((Nat.fib n : ℝ) * (Nat.fib (n + 1) : ℝ)) * x ^ n)
        (x / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)) := by
  simp only [Filter.eventually_and]
  exact ⟨
    (hasSum_fib_of_quad 0 0 1 (a := fun n ↦ (Nat.fib n : ℤ) ^ 2)
      (f := fun x ↦ (x - x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3))
      (fun _ ↦ by ring) (fun _ ↦ by push_cast; ring)).mono (fun x hx ↦ by simpa using hx),
    (hasSum_fib_of_quad 0 1 0 (a := fun n ↦ (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ))
      (f := fun x ↦ x / (1 - 2 * x - 2 * x ^ 2 + x ^ 3))
      (fun _ ↦ by ring) (fun _ ↦ by push_cast; ring)).mono (fun x hx ↦ by simpa using hx)⟩

/-- First Fibonacci cubic sequence $a_n = F_{n + 1}^2 + 7 F_n F_{n + 1} - 9 F_n^2$. -/
def fibCubicA (n : ℕ) : ℤ :=
  (Nat.fib (n + 1) : ℤ) ^ 2 + 7 * (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) -
    9 * (Nat.fib n : ℤ) ^ 2

/-- Second Fibonacci cubic sequence $b_n = 2 F_{n + 1}^2 - 4 F_n F_{n + 1} + 12 F_n^2$. -/
def fibCubicB (n : ℕ) : ℤ :=
  2 * (Nat.fib (n + 1) : ℤ) ^ 2 - 4 * (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) +
    12 * (Nat.fib n : ℤ) ^ 2

/-- Third Fibonacci cubic sequence $c_n = 2 F_{n + 1}^2 + 10 F_n^2$. -/
def fibCubicC (n : ℕ) : ℤ := 2 * (Nat.fib (n + 1) : ℤ) ^ 2 + 10 * (Nat.fib n : ℤ) ^ 2

/-- Fourth Fibonacci cubic sequence $d_n = F_{n + 1}^2 - 9 F_n F_{n + 1} - F_n^2$. -/
def fibCubicD (n : ℕ) : ℤ :=
  (Nat.fib (n + 1) : ℤ) ^ 2 - 9 * (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) -
    (Nat.fib n : ℤ) ^ 2

lemma fibCubicA_def (n : ℕ) : fibCubicA n = (Nat.fib (n + 1) : ℤ) ^ 2 +
    7 * (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) - 9 * (Nat.fib n : ℤ) ^ 2 := rfl
lemma fibCubicB_def (n : ℕ) : fibCubicB n = 2 * (Nat.fib (n + 1) : ℤ) ^ 2 -
    4 * (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) + 12 * (Nat.fib n : ℤ) ^ 2 := rfl
lemma fibCubicC_def (n : ℕ) :
    fibCubicC n = 2 * (Nat.fib (n + 1) : ℤ) ^ 2 + 10 * (Nat.fib n : ℤ) ^ 2 := rfl
lemma fibCubicD_def (n : ℕ) : fibCubicD n = (Nat.fib (n + 1) : ℤ) ^ 2 -
    9 * (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) ^ 2 := rfl

@[simp, grind =] theorem fibCubicA_zero : fibCubicA 0 = 1 := rfl
@[simp, grind =] theorem fibCubicA_one : fibCubicA 1 = -1 := rfl
@[simp, grind =] theorem fibCubicB_zero : fibCubicB 0 = 2 := rfl
@[simp, grind =] theorem fibCubicB_one : fibCubicB 1 = 10 := rfl
@[simp, grind =] theorem fibCubicC_zero : fibCubicC 0 = 2 := rfl
@[simp, grind =] theorem fibCubicC_one : fibCubicC 1 = 12 := rfl
@[simp, grind =] theorem fibCubicD_zero : fibCubicD 0 = 1 := rfl
@[simp, grind =] theorem fibCubicD_one : fibCubicD 1 = -9 := rfl

/-- Formal Laurent series identities over any field $K$ for `fibCubicA` .. `fibCubicD`. -/
theorem fibCubic_laurentSeries {K : Type*} [Field K] :
    ((quadSeries (1 : K) (-3) 9 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-2) (-2) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (fibCubicA n : K)) : LaurentSeries K) ∧
    ((quadSeries (2 : K) 6 (-12) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-2) (-2) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (fibCubicB n : K)) : LaurentSeries K) ∧
    ((quadSeries (2 : K) 8 (-10) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-2) (-2) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (fibCubicC n : K)) : LaurentSeries K) ∧
    ((quadSeries (1 : K) (-11) 1 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-2) (-2) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk (fun n ↦ (fibCubicD n : K)) : LaurentSeries K) :=
  ⟨fib_laurent_of_quad (1 : K) 7 (-9) rfl (by ring) (by ring)
      (fun n ↦ by rw [fibCubicA_def]; push_cast; ring),
    fib_laurent_of_quad (2 : K) (-4) 12 rfl (by ring) (by ring)
      (fun n ↦ by rw [fibCubicB_def]; push_cast; ring),
    fib_laurent_of_quad (2 : K) 0 10 rfl (by ring) (by ring)
      (fun n ↦ by rw [fibCubicC_def]; push_cast; ring),
    fib_laurent_of_quad (1 : K) (-9) (-1) rfl (by ring) (by ring)
      (fun n ↦ by rw [fibCubicD_def]; push_cast; ring)⟩

/-- Simultaneous real-analytic generating function expansions near $0$ for `fibCubicA` ..
`fibCubicD`. -/
theorem fibCubic_hasSum :
    ∀ᶠ x : ℝ in nhds (0 : ℝ),
      HasSum (fun n ↦ (fibCubicA n : ℝ) * x ^ n)
        ((1 - 3 * x + 9 * x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)) ∧
      HasSum (fun n ↦ (fibCubicB n : ℝ) * x ^ n)
        ((2 + 6 * x - 12 * x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)) ∧
      HasSum (fun n ↦ (fibCubicC n : ℝ) * x ^ n)
        ((2 + 8 * x - 10 * x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)) ∧
      HasSum (fun n ↦ (fibCubicD n : ℝ) * x ^ n)
        ((1 - 11 * x + x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)) := by
  simp only [Filter.eventually_and]
  exact ⟨
    hasSum_fib_of_quad 1 7 (-9) (fun n ↦ by rw [fibCubicA_def]; ring)
      (fun _ ↦ by push_cast; ring),
    hasSum_fib_of_quad 2 (-4) 12 (fun n ↦ by rw [fibCubicB_def]; ring)
      (fun _ ↦ by push_cast; ring),
    hasSum_fib_of_quad 2 0 10 (fun n ↦ by rw [fibCubicC_def]; ring)
      (fun _ ↦ by push_cast; ring),
    hasSum_fib_of_quad 1 (-9) (-1) (fun n ↦ by rw [fibCubicD_def]; ring)
      (fun _ ↦ by push_cast; ring)⟩

/-- Unconditional cubic identity $a_n^3 + b_n^3 = c_n^3 + d_n^3$ for the concrete Fibonacci
cubic family. -/
theorem fibCubic_sum_pow_three (n : ℕ) :
    fibCubicA n ^ 3 + fibCubicB n ^ 3 = fibCubicC n ^ 3 + fibCubicD n ^ 3 := by
  rw [fibCubicA_def, fibCubicB_def, fibCubicC_def, fibCubicD_def]
  linear_combination hirschhorn_craig_parametric_cubes (Nat.fib (n + 1) : ℤ) (Nat.fib n : ℤ)

/-- Shift relation $d_n = -a_{n + 1}$ for all $n \ge 0$ in the concrete Fibonacci cubic
family. -/
theorem fibCubic_d_eq_neg_a_succ (n : ℕ) : fibCubicD n = -fibCubicA (n + 1) := by
  rw [fibCubicD_def, fibCubicA_def, show n + 1 + 1 = n + 2 from rfl, Nat.fib_add_two, Nat.cast_add]
  ring

/-- Numerical examples at $n = 1, 2, 3, 4$ for the Fibonacci cubic family. -/
theorem fibCubic_examples :
    (fibCubicA 1, fibCubicB 1, fibCubicC 1, fibCubicD 1) = (-1, 10, 12, -9) ∧
    (fibCubicA 2, fibCubicB 2, fibCubicC 2, fibCubicD 2) = (9, 12, 18, -15) ∧
    (fibCubicA 3, fibCubicB 3, fibCubicC 3, fibCubicD 3) = (15, 42, 58, -49) ∧
    (fibCubicA 4, fibCubicB 4, fibCubicC 4, fibCubicD 4) = (49, 98, 140, -119) := by
  have hf3 : Nat.fib 3 = 2 := by rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.fib_add_two]; simp
  have hf4 : Nat.fib 4 = 3 := by rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.fib_add_two, hf3]; simp
  have hf5 : Nat.fib 5 = 5 := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, Nat.fib_add_two, hf3, hf4]
  refine ⟨by simp, ?_, ?_, ?_⟩ <;>
    simp [fibCubicA_def, fibCubicB_def, fibCubicC_def, fibCubicD_def, hf3, hf4, hf5]

/-- Strict monotonicity of the third component sequence `fibCubicC`. -/
theorem fibCubicC_strictMono : StrictMono fibCubicC := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hle := Int.ofNat_le.mpr (Nat.fib_mono (Nat.le_succ n))
  have hpos : (1 : ℤ) ≤ (Nat.fib (n + 1) : ℤ) := Int.ofNat_le.mpr (Nat.fib_pos.mpr (Nat.succ_pos n))
  have h0 : (0 : ℤ) ≤ (Nat.fib n : ℤ) := Nat.cast_nonneg _
  have hrec : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
    rw [Nat.fib_add_two, Nat.cast_add]
  rw [fibCubicC_def, fibCubicC_def]
  have hdiff : 2 * (Nat.fib (n + 2) : ℤ) ^ 2 + 10 * (Nat.fib (n + 1) : ℤ) ^ 2 -
      (2 * (Nat.fib (n + 1) : ℤ) ^ 2 + 10 * (Nat.fib n : ℤ) ^ 2) > 0 := by
    rw [hrec]; nlinarith
  linarith

/-- The Fibonacci cubic family produces infinitely many distinct $4$-tuple integer solutions to
$A^3 + B^3 = C^3 + D^3$. -/
theorem fibCubic_infinite :
    (Set.range fun n ↦ (fibCubicA n, fibCubicB n, fibCubicC n, fibCubicD n)).Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦
    fibCubicC_strictMono.injective (congrArg (fun t ↦ t.2.2.1) h)

/-- Formal power series formulation of the Fibonacci cubic family over any commutative ring $R$,
including the shift identity $d_n = -a_{n + 1}$. -/
theorem fibonacci_cubic_powerSeries {R : Type*} [CommRing R] {a b c d : ℕ → R}
    (ha : cubicSeries 1 (-2) (-2) 1 * PowerSeries.mk a = quadSeries 1 (-3) 9)
    (hb : cubicSeries 1 (-2) (-2) 1 * PowerSeries.mk b = quadSeries 2 6 (-12))
    (hc : cubicSeries 1 (-2) (-2) 1 * PowerSeries.mk c = quadSeries 2 8 (-10))
    (hd : cubicSeries 1 (-2) (-2) 1 * PowerSeries.mk d = quadSeries 1 (-11) 1) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + d n ^ 3 ∧ d n = -a (n + 1) := by
  have ha' := eq_quad_of_cubic_mk (1 : R) 1 1 7 (-9)
    (cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) ha) n
  have ha1 := eq_quad_of_cubic_mk (1 : R) 1 1 7 (-9)
    (cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) ha) (n + 1)
  have hb' := eq_quad_of_cubic_mk (1 : R) 1 2 (-4) 12
    (cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hb) n
  have hc' := eq_quad_of_cubic_mk (1 : R) 1 2 0 10
    (cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hc) n
  have hd' := eq_quad_of_cubic_mk (1 : R) 1 1 (-9) (-1)
    (cubic_rw rfl (by ring) (by ring) (by ring) rfl (by ring) (by ring) hd) n
  refine ⟨?_, ?_⟩
  · rw [ha', hb', hc', hd']
    linear_combination hirschhorn_craig_parametric_cubes
      (homBinaryRec (1 : R) 1 1 (n + 1)) (homBinaryRec (1 : R) 1 1 n)
  · rw [hd', ha1, show n + 1 + 1 = n + 2 from rfl, homBinaryRec_add_two]
    ring

/-- Formal Laurent series formulation of the Fibonacci cubic family over any field $K$. -/
theorem fibonacci_cubic_laurentSeries {K : Type*} [Field K] {a b c d : ℕ → K}
    (ha : ((quadSeries (1 : K) (-3) 9 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-2) (-2) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk a : LaurentSeries K))
    (hb : ((quadSeries (2 : K) 6 (-12) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-2) (-2) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk b : LaurentSeries K))
    (hc : ((quadSeries (2 : K) 8 (-10) : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-2) (-2) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk c : LaurentSeries K))
    (hd : ((quadSeries (1 : K) (-11) 1 : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries (1 : K) (-2) (-2) 1 : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk d : LaurentSeries K)) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + d n ^ 3 ∧ d n = -a (n + 1) :=
  fibonacci_cubic_powerSeries
    ((laurentSeries_div_eq_mk_iff one_ne_zero (-2 : K) (-2) 1 1 (-3) 9 a).1 ha)
    ((laurentSeries_div_eq_mk_iff one_ne_zero (-2 : K) (-2) 1 2 6 (-12) b).1 hb)
    ((laurentSeries_div_eq_mk_iff one_ne_zero (-2 : K) (-2) 1 2 8 (-10) c).1 hc)
    ((laurentSeries_div_eq_mk_iff one_ne_zero (-2 : K) (-2) 1 1 (-11) 1 d).1 hd) n

/-- Real-analytic generating function formulation of the Fibonacci cubic family near $0$. -/
theorem fibonacci_cubic {a b c d : ℕ → ℝ}
    (ha : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ a n * x ^ n)
      ((1 - 3 * x + 9 * x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)))
    (hb : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ b n * x ^ n)
      ((2 + 6 * x - 12 * x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)))
    (hc : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ c n * x ^ n)
      ((2 + 8 * x - 10 * x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)))
    (hd : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ d n * x ^ n)
      ((1 - 11 * x + x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3))) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + d n ^ 3 ∧ d n = -a (n + 1) :=
  fibonacci_cubic_powerSeries
    (cubic_mk_of_hasSum (fun _ ↦ by ring) ha)
    (cubic_mk_of_hasSum (fun _ ↦ by ring) hb)
    (cubic_mk_of_hasSum (fun _ ↦ by ring) hc)
    (cubic_mk_of_hasSum (fun _ ↦ by ring) hd) n

/-- Integer-sequence formulation of the Fibonacci cubic family. -/
theorem fibonacci_cubic_int {a b c d : ℕ → ℤ}
    (ha : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (a n : ℝ) * x ^ n)
      ((1 - 3 * x + 9 * x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)))
    (hb : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (b n : ℝ) * x ^ n)
      ((2 + 6 * x - 12 * x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)))
    (hc : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (c n : ℝ) * x ^ n)
      ((2 + 8 * x - 10 * x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3)))
    (hd : ∀ᶠ x : ℝ in nhds (0 : ℝ), HasSum (fun n ↦ (d n : ℝ) * x ^ n)
      ((1 - 11 * x + x ^ 2) / (1 - 2 * x - 2 * x ^ 2 + x ^ 3))) (n : ℕ) :
    a n ^ 3 + b n ^ 3 = c n ^ 3 + d n ^ 3 ∧ d n = -a (n + 1) := by
  exact_mod_cast fibonacci_cubic ha hb hc hd n

end Papers.arxiv_2309_00427
