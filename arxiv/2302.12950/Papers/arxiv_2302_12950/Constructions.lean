module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert A. Hearn, William Kretschmer, Tomas
   Rokicki, Benjamin Streeter, Eric Vergo, "Two-Disk Compound Symmetry Groups",
   arXiv:2302.12950, https://arxiv.org/abs/2302.12950. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12950.AlgebraicRadii
public import Papers.arxiv_2302_12950.BasicProperties

/-!
# Geometric Spiral Constructions and Three-Disk Counterexample

Geometric constructions in the complex plane for $n \in \{8, 10, 12\}$ and the three-disk half-turn
counterexample to the two-disk crystallographic finiteness criterion:

* **Decagonal ($n = 10$) construction**: primitive tenth root of unity `zetaTen` and chord
  difference `decPoint = \zeta_{10} - \zeta_{10}^2` satisfying `‖decPoint + 1‖ = algRadiusTen` and
  `‖decPoint - 1‖ = φ⁻¹ < algRadiusTen`.
* **Octagonal ($n = 8$) and dodecagonal ($n = 12$) self-similar spiral constructions**: summable
  geometric spiral series `octSpiralSeries` (scale factor $\sqrt{2} - 1$) and `dodecSpiralSeries`
  (scale factor $2 - \sqrt{3}$) starting at `-1 : ℂ` whose limit points `octLimitPoint` and
  `dodecLimitPoint` lie strictly inside the left disk and at distances `algRadiusEight` and
  `algRadiusTwelve` from `1 : ℂ`, together with conditional orbit-closure radius lower bounds.
* **Three-disk half-turn counterexample**: three-disk system `threeDiskCounterexample r` centered
  at `(0, 0)`, `(1, 0)`, and `(√2, 0)` with rotation orders `n₁ = n₂ = n₃ = 2`, proved infinite for
  every `r ≥ 2 * √2 - 1` (`threeDiskCounterexample_infinite_of_two_mul_sqrt_two_sub_one_le`) and
  for `r ≥ 5` (`threeDiskCounterexample_infinite`).

## Main declarations

* `Papers.arxiv_2302_12950.zetaTen`, `Papers.arxiv_2302_12950.decPoint`,
  `Papers.arxiv_2302_12950.norm_decPoint_add_one`,
  `Papers.arxiv_2302_12950.norm_decPoint_sub_one`.
* `Papers.arxiv_2302_12950.octSpiralSeries`, `Papers.arxiv_2302_12950.octLimitPoint`,
  `Papers.arxiv_2302_12950.norm_octLimitPoint_sub_one`,
  `Papers.arxiv_2302_12950.dodecSpiralSeries`, `Papers.arxiv_2302_12950.dodecLimitPoint`,
  `Papers.arxiv_2302_12950.norm_dodecLimitPoint_sub_one`.
* `Papers.arxiv_2302_12950.threeDiskCenters`, `Papers.arxiv_2302_12950.threeDiskOrders`,
  `Papers.arxiv_2302_12950.threeDiskCounterexample`,
  `Papers.arxiv_2302_12950.threeDiskCounterexample_infinite`.

## Source correspondence

* Section "Geometric Constructions": `zetaTen`, `decPoint`, `norm_decPoint_add_one`,
  `norm_decPoint_sub_one`, `octSpiralSeries`, `octLimitPoint`, `norm_octLimitPoint_sub_one`,
  `dodecSpiralSeries`, `dodecLimitPoint`, `norm_dodecLimitPoint_sub_one`.
* Section "Summary and Conclusions": `threeDiskCenters`, `threeDiskOrders`,
  `threeDiskCounterexample`, `threeDiskCounterexample_infinite`.

## Formalization Notes

None.
-/

public section

open scoped EuclideanSpace Real

namespace Papers.arxiv_2302_12950

open EuclideanGeometry

/-! ### Section 1: Geometric Constructions for $n = 10$, $n = 8$, and $n = 12$ -/

section GeometricConstructions

/-- Primitive tenth root of unity $\zeta_{10} = e^{2\pi i / 10} = e^{\pi i / 5}$ in `ℂ`. -/
noncomputable def zetaTen : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 10)

/-- Definitional unfolding of `zetaTen`. -/
theorem zetaTen_def : zetaTen = Complex.exp (2 * Real.pi * Complex.I / 10) := by
  rfl

/-- Tenth power of `zetaTen` equals `1`. -/
@[simp, grind =]
theorem zetaTen_pow_ten : zetaTen ^ 10 = 1 := by
  rw [zetaTen_def, ← Complex.exp_nat_mul]
  have h : ((10 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 10) = 2 * ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- Fifth power of `zetaTen` equals `-1`. -/
@[simp, grind =]
theorem zetaTen_pow_five : zetaTen ^ 5 = -1 := by
  rw [zetaTen_def, ← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 10) = ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- Decagonal chord-difference point $\zeta_{10} - \zeta_{10}^2$ in the complex plane. -/
noncomputable def decPoint : ℂ :=
  zetaTen - zetaTen ^ 2

/-- Definitional unfolding of `decPoint`. -/
theorem decPoint_def : decPoint = zetaTen - zetaTen ^ 2 := by
  rfl

private lemma zetaTen_eq_cos_add_sin :
    zetaTen = ↑(Real.cos (Real.pi / 5)) + ↑(Real.sin (Real.pi / 5)) * Complex.I := by
  rw [zetaTen_def, show 2 * ↑Real.pi * Complex.I / 10 = ↑(Real.pi / 5) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I]

private lemma zetaTen_sq_eq_cos_add_sin :
    zetaTen ^ 2 = ↑(Real.cos (2 * Real.pi / 5)) + ↑(Real.sin (2 * Real.pi / 5)) * Complex.I := by
  rw [zetaTen_def, ← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 10) = ↑(2 * Real.pi / 5) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I]

private lemma cos_pi_div_five_eq_half_goldenRatio :
    Real.cos (Real.pi / 5) = Real.goldenRatio / 2 := by
  rw [Real.cos_pi_div_five, Real.goldenRatio]
  ring

private lemma cos_two_pi_div_five_eq :
    Real.cos (2 * Real.pi / 5) = (Real.goldenRatio - 1) / 2 := by
  have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h2, Real.cos_two_mul, cos_pi_div_five_eq_half_goldenRatio]
  have hphi := Real.goldenRatio_sq
  nlinarith

/-- Real part of `decPoint` equals `1 / 2`. -/
theorem decPoint_re : decPoint.re = 1 / 2 := by
  rw [decPoint_def, Complex.sub_re, zetaTen_sq_eq_cos_add_sin, zetaTen_eq_cos_add_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  rw [cos_pi_div_five_eq_half_goldenRatio, cos_two_pi_div_five_eq]
  ring

private lemma normSq_decPoint : Complex.normSq decPoint = 2 - Real.goldenRatio := by
  have hnorm_zeta : ‖zetaTen‖ = 1 := by
    rw [zetaTen_def, show 2 * ↑Real.pi * Complex.I / 10 = ↑(Real.pi / 5) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hfac : decPoint = zetaTen * (1 - zetaTen) := by
    rw [decPoint_def]
    ring
  rw [hfac, map_mul, Complex.normSq_eq_norm_sq, hnorm_zeta, one_pow, one_mul,
    zetaTen_eq_cos_add_sin]
  have hsub : (1 : ℂ) - (↑(Real.cos (Real.pi / 5)) + ↑(Real.sin (Real.pi / 5)) * Complex.I) =
      ↑(1 - Real.cos (Real.pi / 5)) + ↑(-Real.sin (Real.pi / 5)) * Complex.I := by
    push_cast
    ring
  rw [hsub, Complex.normSq_add_mul_I]
  have hcs := Real.sin_sq_add_cos_sq (Real.pi / 5)
  calc (1 - Real.cos (Real.pi / 5)) ^ 2 + (-Real.sin (Real.pi / 5)) ^ 2
      = 1 - 2 * Real.cos (Real.pi / 5) +
          (Real.sin (Real.pi / 5) ^ 2 + Real.cos (Real.pi / 5) ^ 2) := by ring
    _ = 2 - 2 * Real.cos (Real.pi / 5) := by rw [hcs]; ring
    _ = 2 - Real.goldenRatio := by rw [cos_pi_div_five_eq_half_goldenRatio]; ring

/-- Distance from `decPoint` to the left disk center `-1 : ℂ` equals `algRadiusTen = √(4 - φ)`. -/
theorem norm_decPoint_add_one : ‖decPoint + 1‖ = algRadiusTen := by
  rw [algRadiusTen_def, Complex.norm_def]
  congr 1
  have hns : Complex.normSq (decPoint + 1) =
      Complex.normSq decPoint + 2 * decPoint.re + 1 := by
    simp [Complex.normSq_apply]
    ring
  rw [hns, normSq_decPoint, decPoint_re]
  ring

private lemma inv_goldenRatio_eq_sub_one : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
  ring

/-- Distance from `decPoint` to the right disk center `1 : ℂ` equals `φ⁻¹`. -/
theorem norm_decPoint_sub_one : ‖decPoint - 1‖ = Real.goldenRatio⁻¹ := by
  have hns : Complex.normSq (decPoint - 1) =
      Complex.normSq decPoint - 2 * decPoint.re + 1 := by
    simp [Complex.normSq_apply]
    ring
  rw [Complex.norm_def, hns, normSq_decPoint, decPoint_re]
  have hpos : 0 ≤ Real.goldenRatio - 1 := by linarith [Real.one_lt_goldenRatio]
  have hsq : 2 - Real.goldenRatio - 2 * (1 / 2) + 1 = (Real.goldenRatio - 1) ^ 2 := by
    have hphi := Real.goldenRatio_sq
    linarith
  rw [hsq, Real.sqrt_sq hpos, inv_goldenRatio_eq_sub_one]

/-- `decPoint` lies strictly closer to the right disk center `1 : ℂ` than `algRadiusTen`, so it
sits strictly inside the right disk and on the boundary of the left disk at radius `algRadiusTen`.
-/
theorem norm_decPoint_sub_one_lt_algRadiusTen : ‖decPoint - 1‖ < algRadiusTen := by
  rw [norm_decPoint_sub_one, algRadiusTen_def, inv_goldenRatio_eq_sub_one]
  have hpos : 0 ≤ Real.goldenRatio - 1 := by linarith [Real.one_lt_goldenRatio]
  rw [← Real.sqrt_sq hpos]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  have hphi := Real.goldenRatio_sq
  have hlt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  nlinarith

/-- Self-similar spiral step series for $n = 8$, with scale factor $\sqrt{2} - 1$, initial step
length $2(\sqrt{2} - 1)$, and alternating directions $\pi/4$ and $\pi/2$. -/
noncomputable def octSpiralSeries (k : ℕ) : ℂ :=
  (2 * (Real.sqrt 2 - 1) * (Real.sqrt 2 - 1) ^ k : ℝ) *
    Complex.exp ((if Even k then Real.pi / 4 else Real.pi / 2 : ℝ) * Complex.I)

/-- Definitional unfolding of `octSpiralSeries`. -/
theorem octSpiralSeries_def (k : ℕ) :
    octSpiralSeries k =
      (2 * (Real.sqrt 2 - 1) * (Real.sqrt 2 - 1) ^ k : ℝ) *
        Complex.exp ((if Even k then Real.pi / 4 else Real.pi / 2 : ℝ) * Complex.I) := by
  rfl

private lemma sqrt_two_sub_one_pos : 0 < Real.sqrt 2 - 1 := by
  have h : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt] <;> norm_num
  linarith

private lemma sqrt_two_sub_one_lt_one : Real.sqrt 2 - 1 < 1 := by
  have h : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt'] <;> norm_num
  linarith

/-- Each consecutive segment in `octSpiralSeries` scales in norm by `√2 - 1`. -/
theorem norm_octSpiralSeries_succ (k : ℕ) :
    ‖octSpiralSeries (k + 1)‖ = (Real.sqrt 2 - 1) * ‖octSpiralSeries k‖ := by
  have hs : 0 ≤ Real.sqrt 2 - 1 := sqrt_two_sub_one_pos.le
  have hnorm : ∀ m : ℕ, ‖octSpiralSeries m‖ = 2 * (Real.sqrt 2 - 1) * (Real.sqrt 2 - 1) ^ m := by
    intro m
    rw [octSpiralSeries_def, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hnorm (k + 1), hnorm k, pow_succ]
  ring

/-- `octSpiralSeries` is summable in `ℂ`. -/
theorem summable_octSpiralSeries : Summable octSpiralSeries := by
  have hs : 0 ≤ Real.sqrt 2 - 1 := sqrt_two_sub_one_pos.le
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hs sqrt_two_sub_one_lt_one).mul_left
      (2 * (Real.sqrt 2 - 1))) fun k ↦ ?_
  rw [octSpiralSeries_def, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Limit point `-1 + ∑' k, octSpiralSeries k` of the octagonal spiral starting at `-1 : ℂ`. -/
noncomputable def octLimitPoint : ℂ :=
  -1 + ∑' k : ℕ, octSpiralSeries k

/-- Definitional unfolding of `octLimitPoint`. -/
theorem octLimitPoint_def : octLimitPoint = -1 + ∑' k : ℕ, octSpiralSeries k := by
  rfl

private lemma tsum_alternating_spiral {s L₀ θ₀ θ₁ : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (∑' k : ℕ, (L₀ * s ^ k : ℝ) *
        Complex.exp ((if Even k then θ₀ else θ₁ : ℝ) * Complex.I)) =
      (L₀ / (1 - s ^ 2) : ℝ) *
        (Complex.exp (θ₀ * Complex.I) + (s : ℂ) * Complex.exp (θ₁ * Complex.I)) := by
  let f : ℕ → ℂ := fun k ↦
    (L₀ * s ^ k : ℝ) * Complex.exp ((if Even k then θ₀ else θ₁ : ℝ) * Complex.I)
  have hf : Summable f := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hs0 hs1).mul_left |L₀|) fun k ↦ ?_
    dsimp [f]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (pow_nonneg hs0 k)]
  have hs2_lt : s ^ 2 < 1 := by nlinarith
  have hs2_c : ‖((s : ℂ) ^ 2)‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact hs2_lt
  have hfe : Summable fun m : ℕ ↦ f (2 * m) :=
    hf.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have hfo : Summable fun m : ℕ ↦ f (2 * m + 1) :=
    hf.comp_injective fun _ _ h ↦ by omega
  have heven_odd : ∑' k : ℕ, f k = (∑' m : ℕ, f (2 * m)) + ∑' m : ℕ, f (2 * m + 1) :=
    (tsum_even_add_odd hfe hfo).symm
  change ∑' k : ℕ, f k = _
  rw [heven_odd]
  have heven : (fun m : ℕ ↦ f (2 * m)) =
      fun m : ℕ ↦ ((L₀ : ℂ) * Complex.exp (θ₀ * Complex.I)) * ((s : ℂ) ^ 2) ^ m := by
    ext m
    dsimp [f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul m) h, pow_mul]
    push_cast
    ring
  have hodd : (fun m : ℕ ↦ f (2 * m + 1)) =
      fun m : ℕ ↦ ((L₀ : ℂ) * (s : ℂ) * Complex.exp (θ₁ * Complex.I)) * ((s : ℂ) ^ 2) ^ m := by
    ext m
    dsimp [f]
    rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_two_mul_add_one m h).elim,
      pow_add, pow_mul, pow_one]
    push_cast
    ring
  rw [heven, hodd, tsum_mul_left, tsum_mul_left, tsum_geometric_of_norm_lt_one hs2_c]
  have hne : (1 : ℂ) - (s : ℂ) ^ 2 ≠ 0 := by
    have hre : (1 : ℝ) - s ^ 2 ≠ 0 := by linarith
    exact_mod_cast hre
  push_cast
  field_simp [hne]

/-- Closed-form evaluation of `octLimitPoint` in `ℂ`. -/
theorem octLimitPoint_eq :
    octLimitPoint =
      -1 + Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) +
        (Real.sqrt 2 - 1 : ℝ) * Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
  rw [octLimitPoint_def]
  have htsum := tsum_alternating_spiral (s := Real.sqrt 2 - 1) (L₀ := 2 * (Real.sqrt 2 - 1))
    (θ₀ := Real.pi / 4) (θ₁ := Real.pi / 2) sqrt_two_sub_one_pos.le sqrt_two_sub_one_lt_one
  simp only [← octSpiralSeries_def] at htsum
  rw [htsum]
  have hdiv : 2 * (Real.sqrt 2 - 1) / (1 - (Real.sqrt 2 - 1) ^ 2) = 1 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hden : 1 - (Real.sqrt 2 - 1) ^ 2 = 2 * (Real.sqrt 2 - 1) := by nlinarith
    rw [hden, div_self (by linarith [sqrt_two_sub_one_pos])]
  rw [hdiv, Complex.ofReal_one, one_mul, add_assoc]

/-- The octagonal spiral limit point `octLimitPoint` lies at distance `algRadiusEight`
($\sqrt{5(2 - \sqrt{2})}$) from the right disk center `1 : ℂ`. -/
theorem norm_octLimitPoint_sub_one : ‖octLimitPoint - 1‖ = algRadiusEight := by
  rw [octLimitPoint_eq, algRadiusEight_def, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hsub : (-1 : ℂ) + (↑(Real.sqrt 2 / 2) + ↑(Real.sqrt 2 / 2) * Complex.I) +
      ↑(Real.sqrt 2 - 1) * (↑(0 : ℝ) + ↑(1 : ℝ) * Complex.I) - 1 =
      ↑(Real.sqrt 2 / 2 - 2) + ↑(3 * Real.sqrt 2 / 2 - 1) * Complex.I := by
    push_cast
    ring
  rw [hsub, Complex.norm_def, Complex.normSq_add_mul_I]
  congr 1
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- `octLimitPoint` lies strictly inside the left disk `Metric.closedBall (-1) algRadiusEight`. -/
theorem norm_octLimitPoint_add_one_lt_algRadiusEight :
    ‖octLimitPoint + 1‖ < algRadiusEight := by
  rw [octLimitPoint_eq, algRadiusEight_def, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hadd : (-1 : ℂ) + (↑(Real.sqrt 2 / 2) + ↑(Real.sqrt 2 / 2) * Complex.I) +
      ↑(Real.sqrt 2 - 1) * (↑(0 : ℝ) + ↑(1 : ℝ) * Complex.I) + 1 =
      ↑(Real.sqrt 2 / 2) + ↑(3 * Real.sqrt 2 / 2 - 1) * Complex.I := by
    push_cast
    ring
  rw [hadd, Complex.norm_def, Complex.normSq_add_mul_I]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt'] <;> norm_num
  nlinarith

/-- Self-similar spiral step series for $n = 12$, with scale factor $2 - \sqrt{3}$, initial step
length $(\sqrt{3} - 1)(1 - (2 - \sqrt{3})^2) = 18 - 10\sqrt{3}$, and alternating directions
$\pi/6$ and $\pi/3$. -/
noncomputable def dodecSpiralSeries (k : ℕ) : ℂ :=
  ((18 - 10 * Real.sqrt 3) * (2 - Real.sqrt 3) ^ k : ℝ) *
    Complex.exp ((if Even k then Real.pi / 6 else Real.pi / 3 : ℝ) * Complex.I)

/-- Definitional unfolding of `dodecSpiralSeries`. -/
theorem dodecSpiralSeries_def (k : ℕ) :
    dodecSpiralSeries k =
      ((18 - 10 * Real.sqrt 3) * (2 - Real.sqrt 3) ^ k : ℝ) *
        Complex.exp ((if Even k then Real.pi / 6 else Real.pi / 3 : ℝ) * Complex.I) := by
  rfl

private lemma two_sub_sqrt_three_pos : 0 < 2 - Real.sqrt 3 := by
  have h : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt'] <;> norm_num
  linarith

private lemma two_sub_sqrt_three_lt_one : 2 - Real.sqrt 3 < 1 := by
  have h : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt] <;> norm_num
  linarith

private lemma eighteen_sub_ten_sqrt_three_pos : 0 < 18 - 10 * Real.sqrt 3 := by
  have hsq : (10 * Real.sqrt 3) ^ 2 < 18 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- Each consecutive segment in `dodecSpiralSeries` scales in norm by `2 - √3`. -/
theorem norm_dodecSpiralSeries_succ (k : ℕ) :
    ‖dodecSpiralSeries (k + 1)‖ = (2 - Real.sqrt 3) * ‖dodecSpiralSeries k‖ := by
  have hs : 0 ≤ 2 - Real.sqrt 3 := two_sub_sqrt_three_pos.le
  have hL : 0 ≤ 18 - 10 * Real.sqrt 3 := eighteen_sub_ten_sqrt_three_pos.le
  have hnorm : ∀ m : ℕ,
      ‖dodecSpiralSeries m‖ = (18 - 10 * Real.sqrt 3) * (2 - Real.sqrt 3) ^ m := by
    intro m
    rw [dodecSpiralSeries_def, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hnorm (k + 1), hnorm k, pow_succ]
  ring

/-- `dodecSpiralSeries` is summable in `ℂ`. -/
theorem summable_dodecSpiralSeries : Summable dodecSpiralSeries := by
  have hs : 0 ≤ 2 - Real.sqrt 3 := two_sub_sqrt_three_pos.le
  have hL : 0 ≤ 18 - 10 * Real.sqrt 3 := eighteen_sub_ten_sqrt_three_pos.le
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hs two_sub_sqrt_three_lt_one).mul_left
      (18 - 10 * Real.sqrt 3)) fun k ↦ ?_
  rw [dodecSpiralSeries_def, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Limit point `-1 + ∑' k, dodecSpiralSeries k` of the dodecagonal spiral starting at `-1 : ℂ`. -/
noncomputable def dodecLimitPoint : ℂ :=
  -1 + ∑' k : ℕ, dodecSpiralSeries k

/-- Definitional unfolding of `dodecLimitPoint`. -/
theorem dodecLimitPoint_def : dodecLimitPoint = -1 + ∑' k : ℕ, dodecSpiralSeries k := by
  rfl

/-- Closed-form evaluation of `dodecLimitPoint` in `ℂ`. -/
theorem dodecLimitPoint_eq :
    dodecLimitPoint =
      -1 + (Real.sqrt 3 - 1 : ℝ) *
        (Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) +
          (2 - Real.sqrt 3 : ℝ) * Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) := by
  rw [dodecLimitPoint_def]
  have htsum := tsum_alternating_spiral (s := 2 - Real.sqrt 3) (L₀ := 18 - 10 * Real.sqrt 3)
    (θ₀ := Real.pi / 6) (θ₁ := Real.pi / 3) two_sub_sqrt_three_pos.le two_sub_sqrt_three_lt_one
  simp only [← dodecSpiralSeries_def] at htsum
  rw [htsum]
  have hdiv : (18 - 10 * Real.sqrt 3) / (1 - (2 - Real.sqrt 3) ^ 2) = Real.sqrt 3 - 1 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hden_pos : 0 < 1 - (2 - Real.sqrt 3) ^ 2 := by
      nlinarith [two_sub_sqrt_three_pos, two_sub_sqrt_three_lt_one]
    rw [div_eq_iff hden_pos.ne']
    nlinarith
  rw [hdiv]

/-- The dodecagonal spiral limit point `dodecLimitPoint` lies at distance `algRadiusTwelve`
($\sqrt{2(20 - 11\sqrt{3})}$) from the right disk center `1 : ℂ`. -/
theorem norm_dodecLimitPoint_sub_one : ‖dodecLimitPoint - 1‖ = algRadiusTwelve := by
  rw [dodecLimitPoint_eq, algRadiusTwelve_def, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsub : (-1 : ℂ) + ↑(Real.sqrt 3 - 1) *
      ((↑(Real.sqrt 3 / 2) + ↑(1 / 2 : ℝ) * Complex.I) +
        ↑(2 - Real.sqrt 3) * (↑(1 / 2 : ℝ) + ↑(Real.sqrt 3 / 2) * Complex.I)) - 1 =
      ↑(Real.sqrt 3 - 3) + ↑(4 - 2 * Real.sqrt 3) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        zero_mul, add_zero, sub_self]
      nlinarith
    · simp only [Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.one_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        zero_mul, add_zero, zero_add, neg_zero, sub_zero]
      linear_combination ((3 - Real.sqrt 3) / 2) * hs3
  rw [hsub, Complex.norm_def, Complex.normSq_add_mul_I]
  congr 1
  nlinarith

/-- `dodecLimitPoint` lies strictly inside the left disk
`Metric.closedBall (-1) algRadiusTwelve`. -/
theorem norm_dodecLimitPoint_add_one_lt_algRadiusTwelve :
    ‖dodecLimitPoint + 1‖ < algRadiusTwelve := by
  rw [dodecLimitPoint_eq, algRadiusTwelve_def, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hadd : (-1 : ℂ) + ↑(Real.sqrt 3 - 1) *
      ((↑(Real.sqrt 3 / 2) + ↑(1 / 2 : ℝ) * Complex.I) +
        ↑(2 - Real.sqrt 3) * (↑(1 / 2 : ℝ) + ↑(Real.sqrt 3 / 2) * Complex.I)) + 1 =
      ↑(Real.sqrt 3 - 1) + ↑(4 - 2 * Real.sqrt 3) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        zero_mul, add_zero]
      nlinarith
    · simp only [Complex.add_im, Complex.neg_im, Complex.one_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        zero_mul, add_zero, zero_add, neg_zero]
      linear_combination ((3 - Real.sqrt 3) / 2) * hs3
  rw [hadd, Complex.norm_def, Complex.normSq_add_mul_I]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hlt : Real.sqrt 3 < 9 / 5 := by
    rw [Real.sqrt_lt'] <;> norm_num
  nlinarith

/-- If an orbit `twoDiskOrbitComplex n n r r z₀` has `octLimitPoint` in its topological closure and
every point of the orbit lies inside `Metric.closedBall 1 r`, then `algRadiusEight ≤ r`. -/
theorem algRadiusEight_le_of_octLimitPoint_mem_closure {n : ℕ} {r : ℝ} {z₀ : ℂ}
    (hsub : twoDiskOrbitComplex n n r r z₀ ⊆ Metric.closedBall (1 : ℂ) r)
    (hmem : octLimitPoint ∈ closure (twoDiskOrbitComplex n n r r z₀)) :
    algRadiusEight ≤ r := by
  have hcl : octLimitPoint ∈ Metric.closedBall (1 : ℂ) r :=
    Metric.isClosed_closedBall.closure_subset_iff.mpr hsub hmem
  rwa [Metric.mem_closedBall, dist_eq_norm, norm_octLimitPoint_sub_one] at hcl

/-- Under the analogous boundary-closure condition for `dodecLimitPoint`, `algRadiusTwelve ≤ r`. -/
theorem algRadiusTwelve_le_of_dodecLimitPoint_mem_closure {n : ℕ} {r : ℝ} {z₀ : ℂ}
    (hsub : twoDiskOrbitComplex n n r r z₀ ⊆ Metric.closedBall (1 : ℂ) r)
    (hmem : dodecLimitPoint ∈ closure (twoDiskOrbitComplex n n r r z₀)) :
    algRadiusTwelve ≤ r := by
  have hcl : dodecLimitPoint ∈ Metric.closedBall (1 : ℂ) r :=
    Metric.isClosed_closedBall.closure_subset_iff.mpr hsub hmem
  rwa [Metric.mem_closedBall, dist_eq_norm, norm_dodecLimitPoint_sub_one] at hcl

end GeometricConstructions

/-! ### Section 2: Three-Disk Counterexample with $n_1 = n_2 = n_3 = 2$ -/

section ThreeDiskCounterexample

/-- Disk centers `(0, 0)`, `(1, 0)`, and `(√2, 0)` on the real axis for the three-disk half-turn
counterexample. -/
noncomputable def threeDiskCenters : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[Real.sqrt 2, 0]]

/-- Definitional unfolding of `threeDiskCenters`. -/
theorem threeDiskCenters_def :
    threeDiskCenters = ![!₂[0, 0], !₂[1, 0], !₂[Real.sqrt 2, 0]] := by
  rfl

/-- Evaluation of `threeDiskCenters` at `0 : Fin 3`. -/
@[simp, grind =]
theorem threeDiskCenters_zero : threeDiskCenters 0 = !₂[0, 0] := by
  rfl

/-- Evaluation of `threeDiskCenters` at `1 : Fin 3`. -/
@[simp, grind =]
theorem threeDiskCenters_one : threeDiskCenters 1 = !₂[1, 0] := by
  rfl

/-- Evaluation of `threeDiskCenters` at `2 : Fin 3`. -/
@[simp, grind =]
theorem threeDiskCenters_two : threeDiskCenters 2 = !₂[Real.sqrt 2, 0] := by
  rfl

/-- Rotation order increments `![2, 2, 2]` (half-turns) for the three-disk counterexample. -/
def threeDiskOrders : Fin 3 → ℕ :=
  ![2, 2, 2]

/-- Definitional unfolding of `threeDiskOrders`. -/
theorem threeDiskOrders_def : threeDiskOrders = ![2, 2, 2] := by
  rfl

/-- Every disk in `threeDiskOrders` has order `2`. -/
@[simp, grind =]
theorem threeDiskOrders_apply (i : Fin 3) : threeDiskOrders i = 2 := by
  fin_cases i <;> rfl

/-- Three-disk compound symmetry group generated by half-turns (`n = 2`) of closed disks of common
radius `r` centered at `(0, 0)`, `(1, 0)`, and `(√2, 0)`. -/
noncomputable def threeDiskCounterexample (r : ℝ) :
    Subgroup ((Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ) :=
  multiDiskGroup threeDiskCenters (fun _ ↦ r) threeDiskOrders

/-- Definitional unfolding of `threeDiskCounterexample`. -/
theorem threeDiskCounterexample_def (r : ℝ) :
    threeDiskCounterexample r = multiDiskGroup threeDiskCenters (fun _ ↦ r) threeDiskOrders := by
  rfl

private noncomputable def realAxisPt (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, 0]

private lemma dist_realAxisPt (x y : ℝ) :
    dist (realAxisPt x) (realAxisPt y) = |x - y| := by
  rw [← planarComplexEquiv.isometry.dist_eq]
  have hx : planarComplexEquiv (realAxisPt x) = (x : ℂ) := by
    simp [realAxisPt, planarComplexEquiv_apply]
  have hy : planarComplexEquiv (realAxisPt y) = (y : ℂ) := by
    simp [realAxisPt, planarComplexEquiv_apply]
  rw [hx, hy, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma planarRot_neg_pi (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot (-Real.pi) v = -v := by
  rw [planarRot_neg, planarRot_pi]
  rfl

private lemma leftOpApply_halfTurn_realAxisPt {a r x : ℝ} (hx : |x - a| ≤ r) :
    leftOpApply (diskRotGen (realAxisPt a) r 2) (realAxisPt x) = realAxisPt (2 * a - x) := by
  have hmem : realAxisPt x ∈ Metric.closedBall (realAxisPt a) r := by
    rwa [Metric.mem_closedBall, dist_realAxisPt]
  rw [leftOpApply_diskRotGen_of_mem hmem,
    show (-2 * Real.pi / (2 : ℕ) : ℝ) = -Real.pi by push_cast; ring, planarRot_neg_pi]
  ext i
  fin_cases i
  · simp [realAxisPt]
    ring
  · simp [realAxisPt]

private noncomputable def threeDiskStep (x : ℝ) : ℝ :=
  if x < 2 * Real.sqrt 2 - 2 then x + (4 - 2 * Real.sqrt 2) else x - (2 * Real.sqrt 2 - 2)

private lemma sqrt_two_bounds : 1414 / 1000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma threeDiskStep_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    threeDiskStep x ∈ Set.Icc (0 : ℝ) 2 := by
  rcases hx with ⟨hx0, hx2⟩
  have hb := sqrt_two_bounds
  dsimp [threeDiskStep]
  split_ifs with hlt
  · constructor <;> linarith
  · constructor <;> linarith

private lemma threeDiskStep_mem_orbit {r : ℝ} (hr : 2 * Real.sqrt 2 - 1 ≤ r) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    realAxisPt (threeDiskStep x) ∈ leftOpOrbit (threeDiskCounterexample r) (realAxisPt x) := by
  rcases hx with ⟨hx0, hx2⟩
  have hb := sqrt_two_bounds
  let g₀ := diskRotGen (threeDiskCenters 0) r 2
  let g₁ := diskRotGen (threeDiskCenters 1) r 2
  let g₂ := diskRotGen (threeDiskCenters 2) r 2
  have hg₀ : g₀ ∈ threeDiskCounterexample r := by
    simpa [g₀, threeDiskCounterexample_def] using
      diskRotGen_mem_multiDiskGroup threeDiskCenters (fun _ ↦ r) threeDiskOrders 0
  have hg₁ : g₁ ∈ threeDiskCounterexample r := by
    simpa [g₁, threeDiskCounterexample_def] using
      diskRotGen_mem_multiDiskGroup threeDiskCenters (fun _ ↦ r) threeDiskOrders 1
  have hg₂ : g₂ ∈ threeDiskCounterexample r := by
    simpa [g₂, threeDiskCounterexample_def] using
      diskRotGen_mem_multiDiskGroup threeDiskCenters (fun _ ↦ r) threeDiskOrders 2
  have hc0 : threeDiskCenters 0 = realAxisPt 0 := rfl
  have hc1 : threeDiskCenters 1 = realAxisPt 1 := rfl
  have hc2 : threeDiskCenters 2 = realAxisPt (Real.sqrt 2) := rfl
  rw [mem_leftOpOrbit_iff]
  dsimp [threeDiskStep]
  split_ifs with hlt
  · refine ⟨g₂ * g₁ * g₀ * g₁,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hg₂ hg₁) hg₀) hg₁, ?_⟩
    simp only [leftOpApply_mul, g₀, g₁, g₂, hc0, hc1, hc2]
    have hd1 : |x - Real.sqrt 2| ≤ r := by
      rw [abs_le]
      constructor <;> linarith
    rw [leftOpApply_halfTurn_realAxisPt hd1]
    have hd2 : |(2 * Real.sqrt 2 - x) - 1| ≤ r := by
      rw [abs_le]
      constructor <;> linarith
    rw [leftOpApply_halfTurn_realAxisPt hd2]
    have hd3 : |(2 * (1 : ℝ) - (2 * Real.sqrt 2 - x)) - 0| ≤ r := by
      rw [abs_le]
      constructor <;> linarith
    rw [leftOpApply_halfTurn_realAxisPt hd3]
    have hd4 : |(2 * (0 : ℝ) - (2 * (1 : ℝ) - (2 * Real.sqrt 2 - x))) - 1| ≤ r := by
      rw [abs_le]
      constructor <;> linarith
    rw [leftOpApply_halfTurn_realAxisPt hd4]
    congr 1
    ring
  · refine ⟨g₂ * g₁, Subgroup.mul_mem _ hg₂ hg₁, ?_⟩
    simp only [leftOpApply_mul, g₁, g₂, hc1, hc2]
    have hd1 : |x - Real.sqrt 2| ≤ r := by
      rw [abs_le]
      constructor <;> linarith
    rw [leftOpApply_halfTurn_realAxisPt hd1]
    have hd2 : |(2 * Real.sqrt 2 - x) - 1| ≤ r := by
      rw [abs_le]
      constructor <;> linarith
    rw [leftOpApply_halfTurn_realAxisPt hd2]
    congr 1
    ring

private lemma iterate_threeDiskStep_mem_and_form :
    ∀ k : ℕ, (threeDiskStep^[k] 0) ∈ Set.Icc (0 : ℝ) 2 ∧
      ∃ a b : ℤ, a + b = k ∧ 0 ≤ a ∧ 0 ≤ b ∧
        threeDiskStep^[k] 0 = a * (4 - 2 * Real.sqrt 2) - b * (2 * Real.sqrt 2 - 2)
  | 0 => ⟨⟨by norm_num, by norm_num⟩, 0, 0, by simp, le_rfl, le_rfl, by simp⟩
  | k + 1 => by
    obtain ⟨hmem, a, b, hab, ha, hb, hform⟩ := iterate_threeDiskStep_mem_and_form k
    rw [Function.iterate_succ_apply']
    refine ⟨threeDiskStep_mem_Icc hmem, ?_⟩
    change ∃ a' b' : ℤ, a' + b' = (k + 1 : ℕ) ∧ 0 ≤ a' ∧ 0 ≤ b' ∧
      (if threeDiskStep^[k] 0 < 2 * Real.sqrt 2 - 2 then
        threeDiskStep^[k] 0 + (4 - 2 * Real.sqrt 2)
      else threeDiskStep^[k] 0 - (2 * Real.sqrt 2 - 2)) =
        a' * (4 - 2 * Real.sqrt 2) - b' * (2 * Real.sqrt 2 - 2)
    split_ifs with hlt
    · refine ⟨a + 1, b, by omega, by omega, hb, ?_⟩
      rw [hform]
      push_cast
      ring
    · refine ⟨a, b + 1, by omega, ha, by omega, ?_⟩
      rw [hform]
      push_cast
      ring

private lemma iterate_threeDiskStep_mem_orbit {r : ℝ} (hr : 2 * Real.sqrt 2 - 1 ≤ r) :
    ∀ k : ℕ, realAxisPt (threeDiskStep^[k] 0) ∈
      leftOpOrbit (threeDiskCounterexample r) (realAxisPt 0)
  | 0 => self_mem_leftOpOrbit _ _
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := iterate_threeDiskStep_mem_orbit hr k
    have hmem := (iterate_threeDiskStep_mem_and_form k).1
    have hstep := threeDiskStep_mem_orbit hr hmem
    rwa [leftOpOrbit_eq_of_mem ih] at hstep

private lemma injective_iterate_threeDiskStep :
    Function.Injective (fun k : ℕ ↦ realAxisPt (threeDiskStep^[k] 0)) := by
  intro j k hjk
  have heq : threeDiskStep^[j] 0 = threeDiskStep^[k] 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hjk
    simpa [realAxisPt] using h0
  obtain ⟨_, aj, bj, habj, _, _, hfj⟩ := iterate_threeDiskStep_mem_and_form j
  obtain ⟨_, ak, bk, habk, _, _, hfk⟩ := iterate_threeDiskStep_mem_and_form k
  rw [hfj, hfk] at heq
  set da : ℤ := aj - ak
  set db : ℤ := bj - bk
  have hrel : (4 * (da : ℝ) + 2 * (db : ℝ)) = (2 * (da : ℝ) + 2 * (db : ℝ)) * Real.sqrt 2 := by
    have h1 : (da : ℝ) = (aj : ℝ) - ak := by simp [da]
    have h2 : (db : ℝ) = (bj : ℝ) - bk := by simp [db]
    rw [h1, h2]
    linarith
  have hcoeff_zero : 2 * da + 2 * db = 0 := by
    by_contra hne
    have hrat : Real.sqrt 2 = ((4 * da + 2 * db : ℚ) / (2 * da + 2 * db : ℚ) : ℚ) := by
      have hne_r : 2 * (da : ℝ) + 2 * (db : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast
      rw [eq_div_iff hne_r, mul_comm]
      exact hrel.symm
    exact irrational_sqrt_two ⟨(4 * da + 2 * db) / (2 * da + 2 * db), hrat.symm⟩
  have hda : da = 0 := by
    have h4 : (4 * da + 2 * db : ℝ) = 0 := by
      have hc : (2 * da + 2 * db : ℝ) = 0 := by exact_mod_cast hcoeff_zero
      rw [hc, zero_mul] at hrel
      exact hrel
    have h4_int : 4 * da + 2 * db = 0 := by exact_mod_cast h4
    omega
  have hdb : db = 0 := by omega
  omega

/-- For every radius `r ≥ 2 * √2 - 1` (approx. `1.8284`), the three-disk half-turn system
`threeDiskCounterexample r` centered at `(0, 0)`, `(1, 0)`, `(√2, 0)` with `n₁ = n₂ = n₃ = 2` is
infinite. -/
theorem threeDiskCounterexample_infinite_of_two_mul_sqrt_two_sub_one_le {r : ℝ}
    (hr : 2 * Real.sqrt 2 - 1 ≤ r) :
    Infinite (threeDiskCounterexample r) := by
  refine infinite_of_infinite_leftOpOrbit (x := realAxisPt 0) ?_
  refine (Set.infinite_range_of_injective injective_iterate_threeDiskStep).mono ?_
  rintro _ ⟨k, rfl⟩
  exact iterate_threeDiskStep_mem_orbit hr k

/-- For every radius `r ≥ 5`, `threeDiskCounterexample r` is infinite, demonstrating that the
two-disk crystallographic finiteness criterion fails for three-disk compound symmetry groups with
all rotation increments equal to `2`. -/
theorem threeDiskCounterexample_infinite {r : ℝ} (hr : 5 ≤ r) :
    Infinite (threeDiskCounterexample r) := by
  refine threeDiskCounterexample_infinite_of_two_mul_sqrt_two_sub_one_le ?_
  have hb := sqrt_two_bounds
  linarith

/-- There exists a positive radius `r` for which `threeDiskCounterexample r` is infinite despite
all three disk rotation orders equaling `2`. -/
theorem exists_radius_infinite_threeDiskCounterexample :
    ∃ r : ℝ, 0 < r ∧ Infinite (threeDiskCounterexample r) :=
  ⟨5, by norm_num, threeDiskCounterexample_infinite le_rfl⟩

end ThreeDiskCounterexample

end Papers.arxiv_2302_12950
