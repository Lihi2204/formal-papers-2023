module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.ThetaDerivatives

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Small-`a` Rescaled Factors and Fourier Series Truncation Bounds (`0 < a ≤ π²`)

Formalizes the small-`a` rescaled 1D theta factors, six-point interpolant coefficients, exponential
sum monotonicity lemma, and Fourier series truncation bounds from Appendix C.1 and Lemma
`\label{smallaexponentialhelper}` of Hardin and Tenpas, *Universally Optimal Periodic
Configurations in the Plane* (`arXiv:2307.15822v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.f1Small`, `Papers.arxiv_2307_15822.f2Small`,
  `Papers.arxiv_2307_15822.potA2Small`: small-`a` rescaled 1D factors and `A₂` potential.
* `Papers.arxiv_2307_15822.a00Small`, `Papers.arxiv_2307_15822.a01Small`,
  `Papers.arxiv_2307_15822.a01Small_eq`, `Papers.arxiv_2307_15822.a10Small`,
  `Papers.arxiv_2307_15822.a02Small`, `Papers.arxiv_2307_15822.g6Small`,
  `Papers.arxiv_2307_15822.phiSmall`: six-point interpolant coefficients, interpolant, and
  critical-region slice function in small-`a` normalization.
* `Papers.arxiv_2307_15822.f1SmallTrunc`, `Papers.arxiv_2307_15822.f2SmallTrunc`,
  `Papers.arxiv_2307_15822.f1SmallDerivTrunc`, `Papers.arxiv_2307_15822.f2SmallDerivTrunc`,
  `Papers.arxiv_2307_15822.f2SmallSecondDerivTrunc`: Chebyshev-Fourier partial sums.
* `Papers.arxiv_2307_15822.exp_neg_one_div_three_bounds`,
  `Papers.arxiv_2307_15822.smallaexponentialhelper`: rational bounds on `exp (-1 / 3)` and
  monotonicity reduction to `d = 1` for exponential sums with a single sign change.
* `Papers.arxiv_2307_15822.f1Small_trunc_two_bounds`,
  `Papers.arxiv_2307_15822.f1Small_trunc_three_bounds`,
  `Papers.arxiv_2307_15822.f2Small_trunc_four_bounds`,
  `Papers.arxiv_2307_15822.f2Small_trunc_five_bounds`,
  `Papers.arxiv_2307_15822.deriv_f1Small_trunc_two_bounds`,
  `Papers.arxiv_2307_15822.deriv_f1Small_trunc_three_bounds`,
  `Papers.arxiv_2307_15822.deriv_f2Small_trunc_five_bounds`,
  `Papers.arxiv_2307_15822.iteratedDeriv_two_f2Small_half_bounds`,
  `Papers.arxiv_2307_15822.iteratedDeriv_two_f2Small_neg_half_bounds`: Fourier series truncation
  bounds for `f1Small`, `f2Small`, and their first and second derivatives for `0 < a ≤ π²`.
* `Papers.arxiv_2307_15822.f1SmallTrunc_eval_pm_one`,
  `Papers.arxiv_2307_15822.f2SmallTrunc_eval_nodes`,
  `Papers.arxiv_2307_15822.f2SmallSecondDerivTrunc_eval_pm_half`: explicit `q`-polynomial
  evaluations of the truncated Fourier sums.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Sections 4–5 (`\eqref{f1f2Def}`, `\eqref{Ff1f2}`, `\eqref{omega6aForm}`, lines 1194–1208,
  1480–1493, 1661): `f1Small`, `f2Small`, `potA2Small`, `a00Small`, `a01Small`, `a10Small`,
  `a02Small`, `g6Small`, `phiSmall`.
* Appendix C.1 (`\eqref{6ptsmallthetavalbounds}`, `\eqref{f1pf2p4ptlowerbounds}`,
  `\eqref{f2pp4ptlowerbound}`, lines 2071–2199): `f1Small_trunc_*`, `f2Small_trunc_*`,
  `deriv_f1Small_trunc_*`, `deriv_f2Small_trunc_five_bounds`,
  `iteratedDeriv_two_f2Small_*_bounds`.
* Appendix C.2 (Lemma `\label{smallaexponentialhelper}`, lines 2212–2225):
  `smallaexponentialhelper`.

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`):
* Line 1490 of `\eqref{omega6aForm}` prints `\tilde{f}_1(-1)\tilde{f}_2'(-1/2)` where
  `a_{0,1} = \tilde{f}_1(-1)\tilde{f}_2'(1/2) = \tilde{f}_1(1)\tilde{f}_2'(-1/2)` (matching lines
  1476, 2322, and 2367); `a01Small` and `a01Small_eq` formalize both equivalent forms.
* Line 2179 writes `2\pi k / 3` inside `\cos` and `\sin` in the series for the second derivative of
  `\tilde{\theta}` at `(d/3, 1/2)` where `\pi k / 3` (`x = 1/6`) holds.
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

open Filter Real Set Topology
open scoped ContDiff

/-! ### 1. Small-`a` Rescaled Factors, Potentials, and Six-Point Coefficients -/

/-- First 1D rescaled theta factor in the small-`a` normalization: `f̃₁(t₁) = θ̃(π / a; t₁)`. -/
noncomputable def f1Small (a t₁ : ℝ) : ℝ :=
  thetaTilde (Real.pi / a) t₁

/-- Unfolding formula for `f1Small`. -/
theorem f1Small_def (a t₁ : ℝ) : f1Small a t₁ = thetaTilde (Real.pi / a) t₁ :=
  rfl

/-- Second 1D rescaled theta factor in the small-`a` normalization: `f̃₂(t₂) = θ̃(π / (3a); t₂)`. -/
noncomputable def f2Small (a t₂ : ℝ) : ℝ :=
  thetaTilde (Real.pi / (3 * a)) t₂

/-- Unfolding formula for `f2Small`. -/
theorem f2Small_def (a t₂ : ℝ) : f2Small a t₂ = thetaTilde (Real.pi / (3 * a)) t₂ :=
  rfl

/-- Rescaled `A₂` Gaussian lattice potential in the small-`a` normalization:
`F̃(t₁, t₂) = f̃₁(t₁) f̃₂(t₂) + f̃₁(-t₁) f̃₂(-t₂)`. -/
noncomputable def potA2Small (a : ℝ) (t : ℝ × ℝ) : ℝ :=
  f1Small a t.1 * f2Small a t.2 + f1Small a (-t.1) * f2Small a (-t.2)

/-- Unfolding formula for `potA2Small`. -/
theorem potA2Small_def (a : ℝ) (t : ℝ × ℝ) :
    potA2Small a t = f1Small a t.1 * f2Small a t.2 + f1Small a (-t.1) * f2Small a (-t.2) :=
  rfl

/-- Constant-type coefficient `a_{0,0}` of the six-point polynomial interpolant in small-`a`
normalization. -/
noncomputable def a00Small (a : ℝ) : ℝ :=
  (f1Small a 1 * f2Small a (-1 / 2) + f1Small a (-1) * f2Small a (1 / 2)) / 2

/-- Unfolding formula for `a00Small`. -/
theorem a00Small_def (a : ℝ) :
    a00Small a = (f1Small a 1 * f2Small a (-1 / 2) + f1Small a (-1) * f2Small a (1 / 2)) / 2 :=
  rfl

/-- Coefficient `a_{0,1} = f̃₁(-1) f̃₂'(1/2)` of the six-point polynomial interpolant in small-`a`
normalization. -/
noncomputable def a01Small (a : ℝ) : ℝ :=
  f1Small a (-1) * deriv (f2Small a) (1 / 2)

/-- Unfolding formula for `a01Small`. -/
theorem a01Small_def (a : ℝ) : a01Small a = f1Small a (-1) * deriv (f2Small a) (1 / 2) :=
  rfl

/-- Equivalent symmetric expression `a01Small a = f1Small a 1 * deriv (f2Small a) (-1 / 2)` for
`0 < a`, via Baernstein's hexagonal derivative identity. -/
theorem a01Small_eq {a : ℝ} (ha : 0 < a) :
    a01Small a = f1Small a 1 * deriv (f2Small a) (-1 / 2) :=
  baernstein_deriv_eq ha

/-- Coefficient `a_{1,0}` of `t₁` in the six-point polynomial interpolant in small-`a`
normalization. -/
noncomputable def a10Small (a : ℝ) : ℝ :=
  (f1Small a 1 * f2Small a (-1 / 2) - f1Small a (-1) * f2Small a (1 / 2)) / 2 + a01Small a / 2

/-- Unfolding formula for `a10Small`. -/
theorem a10Small_def (a : ℝ) :
    a10Small a =
      (f1Small a 1 * f2Small a (-1 / 2) - f1Small a (-1) * f2Small a (1 / 2)) / 2 +
        a01Small a / 2 :=
  rfl

/-- Coefficient `a_{0,2}` of `t₁ t₂ + t₂² + 1/4` in the six-point polynomial interpolant in
small-`a` normalization. -/
noncomputable def a02Small (a : ℝ) : ℝ :=
  (4 / 9 : ℝ) * f1Small a (-1) *
    (f2Small a (-1) - f2Small a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Small a) (1 / 2))

/-- Unfolding formula for `a02Small`. -/
theorem a02Small_def (a : ℝ) :
    a02Small a =
      (4 / 9 : ℝ) * f1Small a (-1) *
        (f2Small a (-1) - f2Small a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Small a) (1 / 2)) :=
  rfl

/-- Six-point polynomial interpolant `g̃(t₁, t₂)` in small-`a` normalization:
`a_{0,0} + a_{1,0} t₁ + a_{0,1} t₂ + a_{0,2} (t₁ t₂ + t₂² + 1/4)`. -/
noncomputable def g6Small (a : ℝ) (t : ℝ × ℝ) : ℝ :=
  a00Small a + a10Small a * t.1 + a01Small a * t.2 +
    a02Small a * (t.1 * t.2 + t.2 ^ 2 + 1 / 4)

/-- Unfolding formula for `g6Small`. -/
theorem g6Small_def (a : ℝ) (t : ℝ × ℝ) :
    g6Small a t =
      a00Small a + a10Small a * t.1 + a01Small a * t.2 +
        a02Small a * (t.1 * t.2 + t.2 ^ 2 + 1 / 4) :=
  rfl

/-- Critical-region tangent slice `ϕ(t₂) = L₁(0, t₂)` for the six-point interpolant in small-`a`
normalization. -/
noncomputable def phiSmall (a t₂ : ℝ) : ℝ :=
  (f1Small a 1 - deriv (f1Small a) 1) * f2Small a t₂ -
    a00Small a - a01Small a * t₂ - a02Small a * (t₂ ^ 2 + 1 / 4)

/-- Unfolding formula for `phiSmall`. -/
theorem phiSmall_def (a t₂ : ℝ) :
    phiSmall a t₂ =
      (f1Small a 1 - deriv (f1Small a) 1) * f2Small a t₂ -
        a00Small a - a01Small a * t₂ - a02Small a * (t₂ ^ 2 + 1 / 4) :=
  rfl

/-- `j`-term Chebyshev-Fourier partial sum for `f1Small a t₁`. -/
noncomputable def f1SmallTrunc (a t₁ : ℝ) (j : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range j,
    2 * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2) *
      (Polynomial.Chebyshev.T ℝ (k + 1)).eval t₁

/-- `j`-term Chebyshev-Fourier partial sum for `f2Small a t₂`. -/
noncomputable def f2SmallTrunc (a t₂ : ℝ) (j : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range j,
    2 * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) *
      (Polynomial.Chebyshev.T ℝ (k + 1)).eval t₂

/-- `j`-term Chebyshev-Fourier partial sum for `deriv (f1Small a) t₁`. -/
noncomputable def f1SmallDerivTrunc (a t₁ : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j,
    2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2) *
      (Polynomial.Chebyshev.U ℝ k).eval t₁

/-- `j`-term Chebyshev-Fourier partial sum for `deriv (f2Small a) t₂`. -/
noncomputable def f2SmallDerivTrunc (a t₂ : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j,
    2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) *
      (Polynomial.Chebyshev.U ℝ k).eval t₂

/-- `j`-term Fourier partial sum for `iteratedDeriv 2 (f2Small a) t₂` on `(-1, 1)`. -/
noncomputable def f2SmallSecondDerivTrunc (a t₂ : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j,
    2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) *
      (Real.cot (Real.arccos t₂) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.arccos t₂) -
        ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.arccos t₂)) /
      Real.sin (Real.arccos t₂) ^ 2

/-! ### 2. Rational Bounds on `exp (-1 / 3)` and Exponential Sum Monotonicity -/

private lemma exp_neg_one_gt : (367879 / 1000000 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
  linarith [Real.exp_one_lt_d9]

private lemma exp_neg_one_lt : Real.exp (-1) < (367880 / 1000000 : ℝ) := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith [Real.exp_one_gt_d9]

/-- Tight rational enclosure `1433 / 2000 < exp (-1 / 3) < 3583 / 5000`. -/
theorem exp_neg_one_div_three_bounds :
    (1433 / 2000 : ℝ) < Real.exp (-1 / 3) ∧ Real.exp (-1 / 3) < (3583 / 5000 : ℝ) := by
  have hcubed : Real.exp (-1 / 3) ^ 3 = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  constructor
  · by_contra! h
    have h3 := pow_le_pow_left₀ (Real.exp_pos _).le h 3
    rw [hcubed] at h3; linarith [exp_neg_one_gt]
  · by_contra! h
    have h3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hcubed] at h3; linarith [exp_neg_one_lt]

private lemma exp_neg_nat_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (367880 / 1000000 : ℝ) ^ n := by
  rw [show -(n : ℝ) = (n : ℕ) * (-1 : ℝ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_lt.le n

private lemma exp_neg_eleven_div_three_le :
    Real.exp (-(11 / 3 : ℝ)) ≤ (367880 / 1000000 : ℝ) ^ 3 * (3583 / 5000 : ℝ) ^ 2 := by
  rw [show -(11 / 3 : ℝ) = -((3 : ℕ) : ℝ) + (2 : ℕ) * (-1 / 3 : ℝ) by norm_num,
    Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (exp_neg_nat_le 3)
    (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_div_three_bounds.2.le 2)
    (by positivity) (by positivity)

/-- Monotonicity reduction for exponential linear combinations `h(d) = ∑ i, a i * exp (c i * d)`
with monotone exponents `c` and a single sign-change index `j`: positivity for all `1 ≤ d` is
equivalent to positivity at `d = 1`. -/
theorem smallaexponentialhelper {n : ℕ} {c a : Fin n → ℝ} (hc : Monotone c) (j : Fin n)
    (ha_lt : ∀ i < j, a i ≤ 0) (ha_gt : ∀ i > j, 0 ≤ a i) :
    (∀ d : ℝ, 1 ≤ d → 0 < ∑ i : Fin n, a i * Real.exp (c i * d)) ↔
      0 < ∑ i : Fin n, a i * Real.exp (c i * 1) := by
  refine ⟨fun h ↦ h 1 le_rfl, fun h1 d hd ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ ∑ i : Fin n, a i * Real.exp ((c i - c j) * x)
  have hg_eq : ∀ x : ℝ, (∑ i : Fin n, a i * Real.exp (c i * x)) =
      Real.exp (c j * x) * g x := fun x ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hg_mono : g 1 ≤ g d := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hci : c i - c j ≤ 0 := sub_nonpos.mpr (hc hij.le)
      exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (by nlinarith)) (ha_lt i hij)
    · simp
    · have hci : 0 ≤ c i - c j := sub_nonneg.mpr (hc hij.le)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (ha_gt i hij)
  have hg1_pos : 0 < g 1 := by
    rw [hg_eq 1] at h1
    exact pos_of_mul_pos_right h1 (Real.exp_pos _).le
  rw [hg_eq d]
  exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le hg1_pos hg_mono)

/-! ### 3. Section C.1 — Fourier Series Truncation Bounds -/

private lemma poly_le_mul_exp {A B r : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : 1 / A + 1 / B ≤ r)
    (k : ℕ) : ((k : ℝ) + A) * ((k : ℝ) + B) ≤ A * B * Real.exp (r * (k : ℝ)) := by
  have h1 : 1 + (k : ℝ) / A ≤ Real.exp ((k : ℝ) / A) := by
    linarith [Real.add_one_le_exp ((k : ℝ) / A)]
  have h2 : 1 + (k : ℝ) / B ≤ Real.exp ((k : ℝ) / B) := by
    linarith [Real.add_one_le_exp ((k : ℝ) / B)]
  have hmul := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  have hexp : Real.exp ((k : ℝ) / A) * Real.exp ((k : ℝ) / B) ≤ Real.exp (r * (k : ℝ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hdiv : (k : ℝ) / A + (k : ℝ) / B = (1 / A + 1 / B) * (k : ℝ) := by ring
      rw [hdiv]; exact mul_le_mul_of_nonneg_right hAB hk)
  have heq : ((k : ℝ) + A) * ((k : ℝ) + B) = A * B * ((1 + (k : ℝ) / A) * (1 + (k : ℝ) / B)) := by
    field_simp [hA.ne', hB.ne']; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (le_trans hmul hexp) (by positivity)

private lemma abs_chebyshevT_le_one (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ n).eval t| ≤ 1 := by
  have hT := Polynomial.Chebyshev.T_real_cos (Real.arccos t) n
  rw [Real.cos_arccos ht.1 ht.2] at hT
  rw [hT]; exact Real.abs_cos_le_one _

private lemma abs_chebyshevU_le_succ (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ k).eval t| ≤ (k + 1 : ℝ) := by
  have hsin_le : ∀ m : ℕ, ∀ θ : ℝ, |Real.sin (m * θ)| ≤ m * |Real.sin θ| := fun m θ ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
      calc |Real.sin (↑m * θ) * Real.cos θ + Real.cos (↑m * θ) * Real.sin θ|
          ≤ |Real.sin (↑m * θ)| * |Real.cos θ| + |Real.cos (↑m * θ)| * |Real.sin θ| := by
            simpa only [abs_mul] using
              abs_add_le (Real.sin (↑m * θ) * Real.cos θ) (Real.cos (↑m * θ) * Real.sin θ)
        _ ≤ |Real.sin (↑m * θ)| * 1 + 1 * |Real.sin θ| := by
            gcongr <;> exact Real.abs_cos_le_one _
        _ ≤ (↑m + 1) * |Real.sin θ| := by linarith
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · rw [Polynomial.Chebyshev.U_eval_neg_one]
    simp only [Int.cast_negOnePow, Int.cast_natCast, abs_mul, abs_zpow, abs_neg, abs_one,
      one_zpow, one_mul]
    exact le_of_eq (abs_of_pos (by positivity))
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · rw [Polynomial.Chebyshev.U_eval_one, abs_of_pos (by positivity)]; push_cast; rfl
    · have hsin_pos : 0 < Real.sin (Real.arccos t) := by
        rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith)
      have hU := Polynomial.Chebyshev.U_real_cos (Real.arccos t) k
      rw [Real.cos_arccos ht.1 ht.2] at hU
      have hle : |(Polynomial.Chebyshev.U ℝ k).eval t| * Real.sin (Real.arccos t) ≤
          (k + 1 : ℝ) * Real.sin (Real.arccos t) := by
        rw [← abs_of_pos hsin_pos, ← abs_mul, hU]
        simpa only [Nat.cast_succ, Int.cast_add, Int.cast_natCast, Int.cast_one] using
          hsin_le (k + 1) (Real.arccos t)
      exact le_of_mul_le_mul_right hle hsin_pos

private lemma summable_exp_neg_sq_mul {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m * Real.exp (-β * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hs : Real.sqrt (1 / (2 * β)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hZ : Summable fun n : ℤ ↦ (n : ℝ) ^ m * Real.exp (-β * (n : ℝ) ^ 2) := by
    refine (Real.summable_pow_mul_exp_neg_sub_sq m 0 hs).congr fun n ↦ ?_
    rw [sub_zero, Real.sq_sqrt (by positivity)]; congr 2; field_simp [hβ.ne']
  have hinj : Function.Injective (fun k : ℕ ↦ (k + 1 : ℤ)) := fun _ _ h ↦ by dsimp only at h; omega
  exact (hZ.comp_injective hinj).congr fun k ↦ by simp only [Function.comp_def]; push_cast; rfl

private lemma abs_tsum_geom_tail_bound {term : ℕ → ℝ} (hterm : Summable term) (j : ℕ)
    {C A r : ℝ} (hr : 0 < r)
    (hle : ∀ k : ℕ, |term (k + j)| ≤ C * Real.exp A * Real.exp (-r * (k : ℝ))) :
    |∑' k : ℕ, term (k + j)| ≤ C * Real.exp A * (1 - Real.exp (-r))⁻¹ := by
  let maj : ℕ → ℝ := fun k ↦ C * Real.exp A * Real.exp (-r * (k : ℝ))
  have hmaj : Summable maj := by
    refine ((summable_geometric_of_lt_one (Real.exp_pos (-r)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (C * Real.exp A)).congr fun k ↦ ?_
    dsimp only [maj]; rw [← Real.exp_nat_mul]; congr 2; ring
  have hshift : Summable fun k : ℕ ↦ term (k + j) :=
    hterm.comp_injective fun _ _ h ↦ Nat.add_right_cancel h
  calc |∑' k : ℕ, term (k + j)|
      = ‖∑' k : ℕ, term (k + j)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖term (k + j)‖ := norm_tsum_le_tsum_norm hshift.norm
    _ ≤ ∑' k : ℕ, maj k :=
        hshift.norm.tsum_le_tsum (fun k ↦ by simpa only [Real.norm_eq_abs] using hle k) hmaj
    _ = C * Real.exp A * (1 - Real.exp (-r))⁻¹ := by
        dsimp only [maj]; rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos (-r)).le
          (Real.exp_lt_one_iff.mpr (by linarith)) |>.symm]; congr 1
        refine tsum_congr fun k ↦ ?_; rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_tail_le_one {d : ℝ} (hd : 1 ≤ d) (m k : ℕ) :
    -d * ((k + m + 1 : ℕ) : ℝ) ^ 2 ≤
      -(m : ℝ) ^ 2 * d - (2 * (m : ℝ) + 1) - (2 * (m : ℝ) + 3) * (k : ℝ) := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk2 : 0 ≤ (k : ℝ) ^ 2 - (k : ℝ) := by
    rcases k with _ | k'
    · simp
    · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k']
  have hmul : 0 ≤ (d - 1) * ((k : ℝ) ^ 2 + 2 * ((m : ℝ) + 1) * (k : ℝ) + (2 * (m : ℝ) + 1)) :=
    mul_nonneg (sub_nonneg.mpr hd) (by positivity)
  have hcast : ((k + m + 1 : ℕ) : ℝ) = (k : ℝ) + (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  nlinarith

private lemma f1Small_eq_trunc_add_tail {a t₁ : ℝ} (ha0 : 0 < a) (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1)
    (j : ℕ) :
    (Summable fun k : ℕ ↦ 2 * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2) *
        (Polynomial.Chebyshev.T ℝ (k + 1)).eval t₁) ∧
      f1Small a t₁ = f1SmallTrunc a t₁ j + ∑' k : ℕ,
        2 * Real.exp (-(Real.pi ^ 2 / a) * ((k + j + 1 : ℕ) : ℝ) ^ 2) *
          (Polynomial.Chebyshev.T ℝ ((k + j : ℕ) + 1)).eval t₁ := by
  have hd0 : 0 < Real.pi ^ 2 / a := by positivity
  have hc : 0 < Real.pi / a := div_pos Real.pi_pos ha0
  let term : ℕ → ℝ := fun k ↦
    2 * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2) *
      (Polynomial.Chebyshev.T ℝ (k + 1)).eval t₁
  have hsum : Summable term := by
    refine ((summable_exp_neg_sq_mul hd0 0).mul_left 2).of_norm_bounded fun k ↦ ?_
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _),
      pow_zero, one_mul]
    exact mul_le_of_le_one_right (by positivity) (abs_chebyshevT_le_one (k + 1) ht₁)
  refine ⟨hsum, ?_⟩
  rw [f1Small_def, thetaTilde_eq_chebyshev_tsum hc ht₁]
  have hcongr : 2 * (∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / a)) *
        (Polynomial.Chebyshev.T ℝ (k + 1)).eval t₁) = ∑' k : ℕ, term k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [term]
    have hexp : -Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / a) =
        -(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
    rw [hexp]; ring
  rw [hcongr, ← hsum.sum_add_tsum_nat_add j, f1SmallTrunc, add_assoc]

private lemma f2Small_eq_trunc_add_tail {a t₂ : ℝ} (ha0 : 0 < a) (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1)
    (j : ℕ) :
    (Summable fun k : ℕ ↦ 2 * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) *
        (Polynomial.Chebyshev.T ℝ (k + 1)).eval t₂) ∧
      f2Small a t₂ = f2SmallTrunc a t₂ j + ∑' k : ℕ,
        2 * Real.exp (-(Real.pi ^ 2 / a) * ((k + j + 1 : ℕ) : ℝ) ^ 2 / 3) *
          (Polynomial.Chebyshev.T ℝ ((k + j : ℕ) + 1)).eval t₂ := by
  have hd3 : 0 < (Real.pi ^ 2 / a) / 3 := by positivity
  have hc : 0 < Real.pi / (3 * a) := div_pos Real.pi_pos (by positivity)
  let term : ℕ → ℝ := fun k ↦
    2 * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) *
      (Polynomial.Chebyshev.T ℝ (k + 1)).eval t₂
  have hsum : Summable term := by
    refine ((summable_exp_neg_sq_mul hd3 0).mul_left 2).of_norm_bounded fun k ↦ ?_
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _),
      pow_zero, one_mul, show -((Real.pi ^ 2 / a) / 3) * ((k + 1 : ℕ) : ℝ) ^ 2 =
        -(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 / 3 by ring]
    exact mul_le_of_le_one_right (by positivity) (abs_chebyshevT_le_one (k + 1) ht₂)
  refine ⟨hsum, ?_⟩
  rw [f2Small_def, thetaTilde_eq_chebyshev_tsum hc ht₂]
  have hcongr : 2 * (∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / (3 * a))) *
        (Polynomial.Chebyshev.T ℝ (k + 1)).eval t₂) = ∑' k : ℕ, term k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [term]
    have hexp : -Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / (3 * a)) =
        -(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 / 3 := by ring
    rw [hexp]; ring
  rw [hcongr, ← hsum.sum_add_tsum_nat_add j, f2SmallTrunc, add_assoc]

private lemma deriv_f1Small_eq_trunc_add_tail {a t₁ : ℝ} (ha0 : 0 < a)
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (j : ℕ) :
    (Summable fun k : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ) *
        Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2) *
        (Polynomial.Chebyshev.U ℝ k).eval t₁) ∧
      deriv (f1Small a) t₁ = f1SmallDerivTrunc a t₁ j + ∑' k : ℕ,
        2 * ((k + j + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi ^ 2 / a) * ((k + j + 1 : ℕ) : ℝ) ^ 2) *
          (Polynomial.Chebyshev.U ℝ ((k + j : ℕ) : ℤ)).eval t₁ := by
  have hd0 : 0 < Real.pi ^ 2 / a := by positivity
  have hc : 0 < Real.pi / a := div_pos Real.pi_pos ha0
  let term : ℕ → ℝ := fun k ↦
    2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2) *
      (Polynomial.Chebyshev.U ℝ k).eval t₁
  have hsum : Summable term := by
    refine ((summable_exp_neg_sq_mul hd0 2).mul_left 2).of_norm_bounded fun k ↦ ?_
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
    calc 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2) *
          |(Polynomial.Chebyshev.U ℝ k).eval t₁|
        ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2) *
            ((k + 1 : ℕ) : ℝ) := by
          gcongr; simpa using abs_chebyshevU_le_succ k ht₁
      _ = 2 * (((k + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2)) := by ring
  refine ⟨hsum, ?_⟩
  change deriv (thetaTilde (Real.pi / a)) t₁ = _
  rw [deriv_thetaTilde_eq_chebyshevU_tsum hc ht₁]
  have hcongr : (∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / a)) *
        (Polynomial.Chebyshev.U ℝ k).eval t₁) = ∑' k : ℕ, term k := by
    refine tsum_congr fun k ↦ ?_
    dsimp only [term]
    have hexp : -Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / a) =
        -(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
    rw [hexp]
  rw [hcongr, ← hsum.sum_add_tsum_nat_add j, f1SmallDerivTrunc]

/-- Two-term Fourier truncation bound for `f1Small a t₁` (`0 < a ≤ π²`, `t₁ ∈ [-1, 1]`):
`f1SmallTrunc a t₁ 2 - exp (-4 d) / 50 < f1Small a t₁ < f1SmallTrunc a t₁ 2 + exp (-4 d) / 50`
with `d = π² / a`. -/
theorem f1Small_trunc_two_bounds {a t₁ : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2)
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) :
    f1SmallTrunc a t₁ 2 - Real.exp (-4 * (Real.pi ^ 2 / a)) / 50 < f1Small a t₁ ∧
      f1Small a t₁ < f1SmallTrunc a t₁ 2 + Real.exp (-4 * (Real.pi ^ 2 / a)) / 50 := by
  set d : ℝ := Real.pi ^ 2 / a
  have hd : 1 ≤ d := (one_le_div ha0).mpr ha
  obtain ⟨hsum, hf1⟩ := f1Small_eq_trunc_add_tail ha0 ht₁ 2
  have hle := abs_tsum_geom_tail_bound hsum 2 (C := 2 * Real.exp (-5)) (A := -4 * d) (r := 7)
    (by norm_num) fun k ↦ by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
      calc 2 * Real.exp (-d * ((k + 2 + 1 : ℕ) : ℝ) ^ 2) *
            |(Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) + 1)).eval t₁|
          ≤ 2 * Real.exp (-d * ((k + 2 + 1 : ℕ) : ℝ) ^ 2) * 1 := by
            gcongr; exact abs_chebyshevT_le_one (k + 2 + 1) ht₁
        _ ≤ 2 * Real.exp (-5) * Real.exp (-4 * d) * Real.exp (-7 * (k : ℝ)) := by
            rw [mul_one, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
            gcongr; have h := exp_tail_le_one hd 2 k; push_cast at h ⊢; linarith
  have hconst : 2 * Real.exp (-5) * (1 - Real.exp (-7))⁻¹ < 1 / 50 := by
    have he5 := exp_neg_nat_le 5; have he7 := exp_neg_nat_le 7
    norm_num at he5 he7
    rw [mul_inv_lt_iff₀ (by linarith)]; nlinarith
  have htail : |∑' k : ℕ, 2 * Real.exp (-d * ((k + 2 + 1 : ℕ) : ℝ) ^ 2) *
      (Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) + 1)).eval t₁| < Real.exp (-4 * d) / 50 := by
    calc _ ≤ 2 * Real.exp (-5) * Real.exp (-4 * d) * (1 - Real.exp (-7))⁻¹ := hle
      _ = Real.exp (-4 * d) * (2 * Real.exp (-5) * (1 - Real.exp (-7))⁻¹) := by ring
      _ < Real.exp (-4 * d) * (1 / 50) := mul_lt_mul_of_pos_left hconst (Real.exp_pos _)
      _ = Real.exp (-4 * d) / 50 := by ring
  rw [abs_lt] at htail
  exact ⟨by linarith, by linarith⟩

/-- Three-term Fourier truncation bound for `f1Small a t₁` (`0 < a ≤ π²`, `t₁ ∈ [-1, 1]`):
`f1SmallTrunc a t₁ 3 - exp (-9 d) / 50 < f1Small a t₁ < f1SmallTrunc a t₁ 3 + exp (-9 d) / 50`
with `d = π² / a`. -/
theorem f1Small_trunc_three_bounds {a t₁ : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2)
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) :
    f1SmallTrunc a t₁ 3 - Real.exp (-9 * (Real.pi ^ 2 / a)) / 50 < f1Small a t₁ ∧
      f1Small a t₁ < f1SmallTrunc a t₁ 3 + Real.exp (-9 * (Real.pi ^ 2 / a)) / 50 := by
  set d : ℝ := Real.pi ^ 2 / a
  have hd : 1 ≤ d := (one_le_div ha0).mpr ha
  obtain ⟨hsum, hf1⟩ := f1Small_eq_trunc_add_tail ha0 ht₁ 3
  have hle := abs_tsum_geom_tail_bound hsum 3 (C := 2 * Real.exp (-7)) (A := -9 * d) (r := 9)
    (by norm_num) fun k ↦ by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
      calc 2 * Real.exp (-d * ((k + 3 + 1 : ℕ) : ℝ) ^ 2) *
            |(Polynomial.Chebyshev.T ℝ ((k + 3 : ℕ) + 1)).eval t₁|
          ≤ 2 * Real.exp (-d * ((k + 3 + 1 : ℕ) : ℝ) ^ 2) * 1 := by
            gcongr; exact abs_chebyshevT_le_one (k + 3 + 1) ht₁
        _ ≤ 2 * Real.exp (-7) * Real.exp (-9 * d) * Real.exp (-9 * (k : ℝ)) := by
            rw [mul_one, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
            gcongr; have h := exp_tail_le_one hd 3 k; push_cast at h ⊢; linarith
  have hconst : 2 * Real.exp (-7) * (1 - Real.exp (-9))⁻¹ < 1 / 50 := by
    have he7 := exp_neg_nat_le 7; have he9 := exp_neg_nat_le 9
    norm_num at he7 he9
    rw [mul_inv_lt_iff₀ (by linarith)]; nlinarith
  have htail : |∑' k : ℕ, 2 * Real.exp (-d * ((k + 3 + 1 : ℕ) : ℝ) ^ 2) *
      (Polynomial.Chebyshev.T ℝ ((k + 3 : ℕ) + 1)).eval t₁| < Real.exp (-9 * d) / 50 := by
    calc _ ≤ 2 * Real.exp (-7) * Real.exp (-9 * d) * (1 - Real.exp (-9))⁻¹ := hle
      _ = Real.exp (-9 * d) * (2 * Real.exp (-7) * (1 - Real.exp (-9))⁻¹) := by ring
      _ < Real.exp (-9 * d) * (1 / 50) := mul_lt_mul_of_pos_left hconst (Real.exp_pos _)
      _ = Real.exp (-9 * d) / 50 := by ring
  rw [abs_lt] at htail
  exact ⟨by linarith, by linarith⟩

/-- Four-term Fourier truncation bound for `f2Small a t₂` (`0 < a ≤ π²`, `t₂ ∈ [-1, 1]`):
`f2SmallTrunc a t₂ 4 - exp (-16 d / 3) / 5 < f2Small a t₂` and
`f2Small a t₂ < f2SmallTrunc a t₂ 4 + exp (-16 d / 3) / 5` with `d = π² / a`. -/
theorem f2Small_trunc_four_bounds {a t₂ : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2)
    (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) :
    f2SmallTrunc a t₂ 4 - Real.exp (-16 * (Real.pi ^ 2 / a) / 3) / 5 < f2Small a t₂ ∧
      f2Small a t₂ < f2SmallTrunc a t₂ 4 + Real.exp (-16 * (Real.pi ^ 2 / a) / 3) / 5 := by
  set d : ℝ := Real.pi ^ 2 / a
  have hd : 1 ≤ d := (one_le_div ha0).mpr ha
  obtain ⟨hsum, hf2⟩ := f2Small_eq_trunc_add_tail ha0 ht₂ 4
  have hle := abs_tsum_geom_tail_bound hsum 4 (C := 2 * Real.exp (-3)) (A := -16 * d / 3)
    (r := 11 / 3) (by norm_num) fun k ↦ by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
      calc 2 * Real.exp (-d * ((k + 4 + 1 : ℕ) : ℝ) ^ 2 / 3) *
            |(Polynomial.Chebyshev.T ℝ ((k + 4 : ℕ) + 1)).eval t₂|
          ≤ 2 * Real.exp (-d * ((k + 4 + 1 : ℕ) : ℝ) ^ 2 / 3) * 1 := by
            gcongr; exact abs_chebyshevT_le_one (k + 4 + 1) ht₂
        _ ≤ 2 * Real.exp (-3) * Real.exp (-16 * d / 3) * Real.exp (-(11 / 3 : ℝ) * (k : ℝ)) := by
            rw [mul_one, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
            gcongr; have h := exp_tail_le_one hd 4 k; push_cast at h ⊢; linarith
  have hconst : 2 * Real.exp (-3) * (1 - Real.exp (-(11 / 3 : ℝ)))⁻¹ < 1 / 5 := by
    have he3 := exp_neg_nat_le 3; have he11 := exp_neg_eleven_div_three_le
    norm_num at he3 he11
    rw [mul_inv_lt_iff₀ (by linarith)]; nlinarith
  have htail : |∑' k : ℕ, 2 * Real.exp (-d * ((k + 4 + 1 : ℕ) : ℝ) ^ 2 / 3) *
      (Polynomial.Chebyshev.T ℝ ((k + 4 : ℕ) + 1)).eval t₂| < Real.exp (-16 * d / 3) / 5 := by
    calc _ ≤ 2 * Real.exp (-3) * Real.exp (-16 * d / 3) * (1 - Real.exp (-(11 / 3 : ℝ)))⁻¹ := hle
      _ = Real.exp (-16 * d / 3) * (2 * Real.exp (-3) * (1 - Real.exp (-(11 / 3 : ℝ)))⁻¹) := by
          ring
      _ < Real.exp (-16 * d / 3) * (1 / 5) := mul_lt_mul_of_pos_left hconst (Real.exp_pos _)
      _ = Real.exp (-16 * d / 3) / 5 := by ring
  rw [abs_lt] at htail
  exact ⟨by linarith, by linarith⟩

/-- Five-term Fourier truncation bound for `f2Small a t₂` (`0 < a ≤ π²`, `t₂ ∈ [-1, 1]`):
`f2SmallTrunc a t₂ 5 - exp (-25 d / 3) / 10 < f2Small a t₂` and
`f2Small a t₂ < f2SmallTrunc a t₂ 5 + exp (-25 d / 3) / 10` (hence within `exp (-25 d / 3)`) with
`d = π² / a`. -/
theorem f2Small_trunc_five_bounds {a t₂ : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2)
    (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) :
    f2SmallTrunc a t₂ 5 - Real.exp (-25 * (Real.pi ^ 2 / a) / 3) / 10 < f2Small a t₂ ∧
      f2Small a t₂ < f2SmallTrunc a t₂ 5 + Real.exp (-25 * (Real.pi ^ 2 / a) / 3) / 10 := by
  set d : ℝ := Real.pi ^ 2 / a
  have hd : 1 ≤ d := (one_le_div ha0).mpr ha
  obtain ⟨hsum, hf2⟩ := f2Small_eq_trunc_add_tail ha0 ht₂ 5
  have hle := abs_tsum_geom_tail_bound hsum 5 (C := 2 * Real.exp (-(11 / 3 : ℝ)))
    (A := -25 * d / 3) (r := 13 / 3) (by norm_num) fun k ↦ by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
      calc 2 * Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) *
            |(Polynomial.Chebyshev.T ℝ ((k + 5 : ℕ) + 1)).eval t₂|
          ≤ 2 * Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) * 1 := by
            gcongr; exact abs_chebyshevT_le_one (k + 5 + 1) ht₂
        _ ≤ 2 * Real.exp (-(11 / 3 : ℝ)) * Real.exp (-25 * d / 3) *
              Real.exp (-(13 / 3 : ℝ) * (k : ℝ)) := by
            rw [mul_one, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
            gcongr; have h := exp_tail_le_one hd 5 k; push_cast at h ⊢; linarith
  have hconst : 2 * Real.exp (-(11 / 3 : ℝ)) * (1 - Real.exp (-(13 / 3 : ℝ)))⁻¹ < 1 / 10 := by
    have he11 := exp_neg_eleven_div_three_le
    have he13 : Real.exp (-(13 / 3 : ℝ)) ≤ (367880 / 1000000 : ℝ) ^ 4 * (3583 / 5000 : ℝ) := by
      rw [show -(13 / 3 : ℝ) = -((4 : ℕ) : ℝ) + (-1 / 3 : ℝ) by norm_num, Real.exp_add]
      exact mul_le_mul (exp_neg_nat_le 4) exp_neg_one_div_three_bounds.2.le
        (by positivity) (by positivity)
    norm_num at he11 he13
    rw [mul_inv_lt_iff₀ (by linarith)]; nlinarith
  have htail : |∑' k : ℕ, 2 * Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) *
      (Polynomial.Chebyshev.T ℝ ((k + 5 : ℕ) + 1)).eval t₂| < Real.exp (-25 * d / 3) / 10 := by
    calc _ ≤ 2 * Real.exp (-(11 / 3 : ℝ)) * Real.exp (-25 * d / 3) *
            (1 - Real.exp (-(13 / 3 : ℝ)))⁻¹ := hle
      _ = Real.exp (-25 * d / 3) *
            (2 * Real.exp (-(11 / 3 : ℝ)) * (1 - Real.exp (-(13 / 3 : ℝ)))⁻¹) := by ring
      _ < Real.exp (-25 * d / 3) * (1 / 10) := mul_lt_mul_of_pos_left hconst (Real.exp_pos _)
      _ = Real.exp (-25 * d / 3) / 10 := by ring
  rw [abs_lt] at htail
  exact ⟨by linarith, by linarith⟩

/-- Two-term Fourier truncation bound for `deriv (f1Small a) t₁` (`0 < a ≤ π²`, `t₁ ∈ [-1, 1]`,
including `t₁ = ±1`):
`f1SmallDerivTrunc a t₁ 2 - exp (-4 d) / 8 < deriv (f1Small a) t₁` and
`deriv (f1Small a) t₁ < f1SmallDerivTrunc a t₁ 2 + exp (-4 d) / 8` with `d = π² / a`. -/
theorem deriv_f1Small_trunc_two_bounds {a t₁ : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2)
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) :
    f1SmallDerivTrunc a t₁ 2 - Real.exp (-4 * (Real.pi ^ 2 / a)) / 8 < deriv (f1Small a) t₁ ∧
      deriv (f1Small a) t₁ < f1SmallDerivTrunc a t₁ 2 + Real.exp (-4 * (Real.pi ^ 2 / a)) / 8 := by
  set d : ℝ := Real.pi ^ 2 / a
  have hd : 1 ≤ d := (one_le_div ha0).mpr ha
  obtain ⟨hsum, hf1'⟩ := deriv_f1Small_eq_trunc_add_tail ha0 ht₁ 2
  have hle := abs_tsum_geom_tail_bound hsum 2 (C := 18 * Real.exp (-5)) (A := -4 * d) (r := 6)
    (by norm_num) fun k ↦ by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (Real.exp_pos _)]
      have hsq : ((k : ℝ) + 3) ^ 2 ≤ 9 * Real.exp (k : ℝ) := by
        have h := poly_le_mul_exp (A := 3) (B := 3) (r := 1)
          (by norm_num) (by norm_num) (by norm_num) k
        simp only [one_mul] at h; nlinarith
      have hexp : Real.exp (k : ℝ) * Real.exp (-d * ((k + 2 + 1 : ℕ) : ℝ) ^ 2) ≤
          Real.exp (-5) * Real.exp (-4 * d) * Real.exp (-6 * (k : ℝ)) := by
        rw [← Real.exp_add, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := exp_tail_le_one hd 2 k; push_cast at h ⊢; linarith
      calc 2 * ((k + 2 + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 2 + 1 : ℕ) : ℝ) ^ 2) *
            |(Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ)).eval t₁|
          ≤ 2 * ((k + 2 + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 2 + 1 : ℕ) : ℝ) ^ 2) *
              ((k + 2 + 1 : ℕ) : ℝ) := by
            gcongr; simpa using abs_chebyshevU_le_succ (k + 2) ht₁
        _ = 2 * (((k : ℝ) + 3) ^ 2) * Real.exp (-d * ((k + 2 + 1 : ℕ) : ℝ) ^ 2) := by
            push_cast; ring
        _ ≤ 2 * (9 * Real.exp (k : ℝ)) * Real.exp (-d * ((k + 2 + 1 : ℕ) : ℝ) ^ 2) := by gcongr
        _ = 18 * (Real.exp (k : ℝ) * Real.exp (-d * ((k + 2 + 1 : ℕ) : ℝ) ^ 2)) := by ring
        _ ≤ 18 * (Real.exp (-5) * Real.exp (-4 * d) * Real.exp (-6 * (k : ℝ))) := by gcongr
        _ = 18 * Real.exp (-5) * Real.exp (-4 * d) * Real.exp (-6 * (k : ℝ)) := by ring
  have hconst : 18 * Real.exp (-5) * (1 - Real.exp (-6))⁻¹ < 1 / 8 := by
    have he5 := exp_neg_nat_le 5; have he6 := exp_neg_nat_le 6
    norm_num at he5 he6
    rw [mul_inv_lt_iff₀ (by linarith)]; nlinarith
  have htail : |∑' k : ℕ, 2 * ((k + 2 + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 2 + 1 : ℕ) : ℝ) ^ 2) *
      (Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ)).eval t₁| < Real.exp (-4 * d) / 8 := by
    calc _ ≤ 18 * Real.exp (-5) * Real.exp (-4 * d) * (1 - Real.exp (-6))⁻¹ := hle
      _ = Real.exp (-4 * d) * (18 * Real.exp (-5) * (1 - Real.exp (-6))⁻¹) := by ring
      _ < Real.exp (-4 * d) * (1 / 8) := mul_lt_mul_of_pos_left hconst (Real.exp_pos _)
      _ = Real.exp (-4 * d) / 8 := by ring
  rw [abs_lt] at htail
  exact ⟨by linarith, by linarith⟩

/-- Three-term Fourier truncation bound for `deriv (f1Small a) t₁` (`0 < a ≤ π²`, `t₁ ∈ [-1, 1]`):
`f1SmallDerivTrunc a t₁ 3 - exp (-9 d) / 25 < deriv (f1Small a) t₁` and
`deriv (f1Small a) t₁ < f1SmallDerivTrunc a t₁ 3 + exp (-9 d) / 25` with `d = π² / a`. -/
theorem deriv_f1Small_trunc_three_bounds {a t₁ : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2)
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) :
    f1SmallDerivTrunc a t₁ 3 - Real.exp (-9 * (Real.pi ^ 2 / a)) / 25 < deriv (f1Small a) t₁ ∧
      deriv (f1Small a) t₁ < f1SmallDerivTrunc a t₁ 3 + Real.exp (-9 * (Real.pi ^ 2 / a)) / 25 := by
  set d : ℝ := Real.pi ^ 2 / a
  have hd : 1 ≤ d := (one_le_div ha0).mpr ha
  obtain ⟨hsum, hf1'⟩ := deriv_f1Small_eq_trunc_add_tail ha0 ht₁ 3
  have hle := abs_tsum_geom_tail_bound hsum 3 (C := 32 * Real.exp (-7)) (A := -9 * d) (r := 8)
    (by norm_num) fun k ↦ by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (Real.exp_pos _)]
      have hsq : ((k : ℝ) + 4) ^ 2 ≤ 16 * Real.exp (k : ℝ) := by
        have h := poly_le_mul_exp (A := 4) (B := 4) (r := 1)
          (by norm_num) (by norm_num) (by norm_num) k
        simp only [one_mul] at h; nlinarith
      have hexp : Real.exp (k : ℝ) * Real.exp (-d * ((k + 3 + 1 : ℕ) : ℝ) ^ 2) ≤
          Real.exp (-7) * Real.exp (-9 * d) * Real.exp (-8 * (k : ℝ)) := by
        rw [← Real.exp_add, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := exp_tail_le_one hd 3 k; push_cast at h ⊢; linarith
      calc 2 * ((k + 3 + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 3 + 1 : ℕ) : ℝ) ^ 2) *
            |(Polynomial.Chebyshev.U ℝ ((k + 3 : ℕ) : ℤ)).eval t₁|
          ≤ 2 * ((k + 3 + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 3 + 1 : ℕ) : ℝ) ^ 2) *
              ((k + 3 + 1 : ℕ) : ℝ) := by
            gcongr; simpa using abs_chebyshevU_le_succ (k + 3) ht₁
        _ = 2 * (((k : ℝ) + 4) ^ 2) * Real.exp (-d * ((k + 3 + 1 : ℕ) : ℝ) ^ 2) := by
            push_cast; ring
        _ ≤ 2 * (16 * Real.exp (k : ℝ)) * Real.exp (-d * ((k + 3 + 1 : ℕ) : ℝ) ^ 2) := by gcongr
        _ = 32 * (Real.exp (k : ℝ) * Real.exp (-d * ((k + 3 + 1 : ℕ) : ℝ) ^ 2)) := by ring
        _ ≤ 32 * (Real.exp (-7) * Real.exp (-9 * d) * Real.exp (-8 * (k : ℝ))) := by gcongr
        _ = 32 * Real.exp (-7) * Real.exp (-9 * d) * Real.exp (-8 * (k : ℝ)) := by ring
  have hconst : 32 * Real.exp (-7) * (1 - Real.exp (-8))⁻¹ < 1 / 25 := by
    have he7 := exp_neg_nat_le 7; have he8 := exp_neg_nat_le 8
    norm_num at he7 he8
    rw [mul_inv_lt_iff₀ (by linarith)]; nlinarith
  have htail : |∑' k : ℕ, 2 * ((k + 3 + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 3 + 1 : ℕ) : ℝ) ^ 2) *
      (Polynomial.Chebyshev.U ℝ ((k + 3 : ℕ) : ℤ)).eval t₁| < Real.exp (-9 * d) / 25 := by
    calc _ ≤ 32 * Real.exp (-7) * Real.exp (-9 * d) * (1 - Real.exp (-8))⁻¹ := hle
      _ = Real.exp (-9 * d) * (32 * Real.exp (-7) * (1 - Real.exp (-8))⁻¹) := by ring
      _ < Real.exp (-9 * d) * (1 / 25) := mul_lt_mul_of_pos_left hconst (Real.exp_pos _)
      _ = Real.exp (-9 * d) / 25 := by ring
  rw [abs_lt] at htail
  exact ⟨by linarith, by linarith⟩

/-- Five-term Fourier truncation bound for `deriv (f2Small a) t₂` (`0 < a ≤ π²`, `t₂ ∈ [-1, 1]`,
including `t₂ ∈ {-1, -1/2, 1/2, 1}`):
`f2SmallDerivTrunc a t₂ 5 - 4 * exp (-25 d / 3) < deriv (f2Small a) t₂` and
`deriv (f2Small a) t₂ < f2SmallDerivTrunc a t₂ 5 + 4 * exp (-25 d / 3)` with `d = π² / a`. -/
theorem deriv_f2Small_trunc_five_bounds {a t₂ : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2)
    (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) :
    f2SmallDerivTrunc a t₂ 5 - 4 * Real.exp (-25 * (Real.pi ^ 2 / a) / 3) < deriv (f2Small a) t₂ ∧
      deriv (f2Small a) t₂ <
        f2SmallDerivTrunc a t₂ 5 + 4 * Real.exp (-25 * (Real.pi ^ 2 / a) / 3) := by
  set d : ℝ := Real.pi ^ 2 / a
  have hd : 1 ≤ d := (one_le_div ha0).mpr ha
  have hd3 : 0 < d / 3 := by positivity
  have hc : 0 < Real.pi / (3 * a) := div_pos Real.pi_pos (by positivity)
  let term : ℕ → ℝ := fun k ↦
    2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) *
      (Polynomial.Chebyshev.U ℝ k).eval t₂
  have hsum : Summable term := by
    refine ((summable_exp_neg_sq_mul hd3 2).mul_left 2).of_norm_bounded fun k ↦ ?_
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _),
      show -(d / 3) * ((k + 1 : ℕ) : ℝ) ^ 2 = -d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3 by ring]
    calc 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) *
          |(Polynomial.Chebyshev.U ℝ k).eval t₂|
        ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) *
            ((k + 1 : ℕ) : ℝ) := by
          gcongr; simpa using abs_chebyshevU_le_succ k ht₂
      _ = 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3)) := by ring
  have hf2' : deriv (f2Small a) t₂ = f2SmallDerivTrunc a t₂ 5 + ∑' k : ℕ, term (k + 5) := by
    change deriv (thetaTilde (Real.pi / (3 * a))) t₂ = _
    rw [deriv_thetaTilde_eq_chebyshevU_tsum hc ht₂]
    have hcongr : (∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) *
          Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / (3 * a))) *
          (Polynomial.Chebyshev.U ℝ k).eval t₂) = ∑' k : ℕ, term k := by
      refine tsum_congr fun k ↦ ?_
      dsimp only [term, d]
      have hexp : -Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / (3 * a)) =
          -(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 / 3 := by ring
      rw [hexp]
    rw [hcongr, ← hsum.sum_add_tsum_nat_add 5, f2SmallDerivTrunc]
  have hle := abs_tsum_geom_tail_bound hsum 5 (C := 72 * Real.exp (-(11 / 3 : ℝ)))
    (A := -25 * d / 3) (r := 4) (by norm_num) fun k ↦ by
      dsimp only [term]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (Real.exp_pos _)]
      have hsq : ((k : ℝ) + 6) ^ 2 ≤ 36 * Real.exp ((k : ℝ) / 3) := by
        have h := poly_le_mul_exp (A := 6) (B := 6) (r := 1 / 3)
          (by norm_num) (by norm_num) (by norm_num) k
        rw [show (1 / 3 : ℝ) * (k : ℝ) = (k : ℝ) / 3 by ring] at h; nlinarith
      have hexp : Real.exp ((k : ℝ) / 3) * Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) ≤
          Real.exp (-(11 / 3 : ℝ)) * Real.exp (-25 * d / 3) * Real.exp (-4 * (k : ℝ)) := by
        rw [← Real.exp_add, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := exp_tail_le_one hd 5 k; push_cast at h ⊢; linarith
      calc 2 * ((k + 5 + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) *
            |(Polynomial.Chebyshev.U ℝ ((k + 5 : ℕ) : ℤ)).eval t₂|
          ≤ 2 * ((k + 5 + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) *
              ((k + 5 + 1 : ℕ) : ℝ) := by
            gcongr; simpa using abs_chebyshevU_le_succ (k + 5) ht₂
        _ = 2 * (((k : ℝ) + 6) ^ 2) * Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) := by
            push_cast; ring
        _ ≤ 2 * (36 * Real.exp ((k : ℝ) / 3)) *
              Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) := by gcongr
        _ = 72 * (Real.exp ((k : ℝ) / 3) * Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3)) := by
            ring
        _ ≤ 72 * (Real.exp (-(11 / 3 : ℝ)) * Real.exp (-25 * d / 3) *
              Real.exp (-4 * (k : ℝ))) := by gcongr
        _ = 72 * Real.exp (-(11 / 3 : ℝ)) * Real.exp (-25 * d / 3) * Real.exp (-4 * (k : ℝ)) := by
            ring
  have hconst : 72 * Real.exp (-(11 / 3 : ℝ)) * (1 - Real.exp (-4))⁻¹ < 4 := by
    have he4 := exp_neg_nat_le 4; have he11 := exp_neg_eleven_div_three_le
    norm_num at he4 he11
    rw [mul_inv_lt_iff₀ (by linarith)]; nlinarith
  have htail : |∑' k : ℕ, term (k + 5)| < 4 * Real.exp (-25 * d / 3) := by
    calc _ ≤ 72 * Real.exp (-(11 / 3 : ℝ)) * Real.exp (-25 * d / 3) * (1 - Real.exp (-4))⁻¹ := hle
      _ = Real.exp (-25 * d / 3) * (72 * Real.exp (-(11 / 3 : ℝ)) * (1 - Real.exp (-4))⁻¹) := by
          ring
      _ < Real.exp (-25 * d / 3) * 4 := mul_lt_mul_of_pos_left hconst (Real.exp_pos _)
      _ = 4 * Real.exp (-25 * d / 3) := by ring
  rw [abs_lt] at htail
  exact ⟨by linarith, by linarith⟩

private lemma arccos_half : Real.arccos (1 / 2) = Real.pi / 3 :=
  Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) Real.cos_pi_div_three.symm

private lemma arccos_neg_half : Real.arccos (-1 / 2) = 2 * Real.pi / 3 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.arccos_neg, arccos_half]; ring

private lemma iteratedDeriv_two_f2Small_trunc_five_aux {a t₂ : ℝ} (ha0 : 0 < a)
    (ha : a ≤ Real.pi ^ 2) (ht₂ : t₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (hsin2 : Real.sin (Real.arccos t₂) ^ 2 = 3 / 4)
    (hcot : |Real.cot (Real.arccos t₂)| ≤ 1) :
    f2SmallSecondDerivTrunc a t₂ 5 - 5 * Real.exp (-25 * (Real.pi ^ 2 / a) / 3) <
        iteratedDeriv 2 (f2Small a) t₂ ∧
      iteratedDeriv 2 (f2Small a) t₂ <
        f2SmallSecondDerivTrunc a t₂ 5 + 5 * Real.exp (-25 * (Real.pi ^ 2 / a) / 3) := by
  set d : ℝ := Real.pi ^ 2 / a
  have hd : 1 ≤ d := (one_le_div ha0).mpr ha
  have hd3 : 0 < d / 3 := by positivity
  have hc : 0 < Real.pi / (3 * a) := div_pos Real.pi_pos (by positivity)
  set θ : ℝ := Real.arccos t₂
  let term : ℕ → ℝ := fun k ↦
    2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) *
      (Real.cot θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) -
        ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) /
      Real.sin θ ^ 2
  have hterm_bound : ∀ k : ℕ, |term k| ≤
      (8 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) *
        Real.exp (-d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) := fun k ↦ by
    dsimp only [term]
    rw [hsin2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_mul, abs_mul, abs_mul,
      abs_of_pos two_pos, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
    have htrig : |Real.cot θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) -
          ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)| ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
      calc |Real.cot θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) -
            ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)|
          ≤ |Real.cot θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ)| +
              |((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)| := abs_sub _ _
        _ = |Real.cot θ| * |Real.sin (((k + 1 : ℕ) : ℝ) * θ)| +
              ((k + 1 : ℕ) : ℝ) * |Real.cos (((k + 1 : ℕ) : ℝ) * θ)| := by
            have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg (k + 1)
            rw [abs_mul, abs_mul, abs_of_nonneg hk1]
        _ ≤ 1 * 1 + ((k + 1 : ℕ) : ℝ) * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_cos_le_one _
        _ = ((k + 1 : ℕ) : ℝ) + 1 := by ring
    calc 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) *
          |Real.cot θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) -
            ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)| / (3 / 4)
        ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) *
            (((k + 1 : ℕ) : ℝ) + 1) / (3 / 4) := by gcongr
      _ = (8 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) *
            Real.exp (-d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) := by ring
  have hsum : Summable term := by
    have h2 := summable_exp_neg_sq_mul hd3 2
    have h1 := summable_exp_neg_sq_mul hd3 1
    have hdom : Summable fun k : ℕ ↦
        (8 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) *
          Real.exp (-d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) := by
      refine ((h2.add h1).mul_left (8 / 3 : ℝ)).congr fun k ↦ ?_
      rw [pow_one, show -(d / 3) * ((k + 1 : ℕ) : ℝ) ^ 2 =
        -d * ((k + 1 : ℕ) : ℝ) ^ 2 / 3 by ring]; ring
    exact hdom.of_norm_bounded fun k ↦ by simpa only [Real.norm_eq_abs] using hterm_bound k
  have hf2'' : iteratedDeriv 2 (f2Small a) t₂ =
      f2SmallSecondDerivTrunc a t₂ 5 + ∑' k : ℕ, term (k + 5) := by
    change iteratedDeriv 2 (thetaTilde (Real.pi / (3 * a))) t₂ = _
    rw [iteratedDeriv_two_thetaTilde_eq_tsum_fourier hc ht₂, ← tsum_div_const]
    have hcongr : (∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) *
          Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / (3 * a))) *
          (Real.cot θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) -
            ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) / Real.sin θ ^ 2) =
        ∑' k : ℕ, term k := by
      refine tsum_congr fun k ↦ ?_
      dsimp only [term, d]
      have hexp : -Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / (3 * a)) =
          -(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 / 3 := by ring
      rw [hexp]
    rw [hcongr, ← hsum.sum_add_tsum_nat_add 5, f2SmallSecondDerivTrunc]
  have hle := abs_tsum_geom_tail_bound hsum 5 (C := 112 * Real.exp (-(11 / 3 : ℝ)))
    (A := -25 * d / 3) (r := 4) (by norm_num) fun k ↦ by
      have hkk : ((k : ℝ) + 6) * ((k : ℝ) + 7) ≤ 42 * Real.exp ((k : ℝ) / 3) := by
        have h := poly_le_mul_exp (A := 6) (B := 7) (r := 1 / 3)
          (by norm_num) (by norm_num) (by norm_num) k
        rw [show (1 / 3 : ℝ) * (k : ℝ) = (k : ℝ) / 3 by ring] at h; nlinarith
      have hexp : Real.exp ((k : ℝ) / 3) * Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) ≤
          Real.exp (-(11 / 3 : ℝ)) * Real.exp (-25 * d / 3) * Real.exp (-4 * (k : ℝ)) := by
        rw [← Real.exp_add, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := exp_tail_le_one hd 5 k; push_cast at h ⊢; linarith
      calc |term (k + 5)|
          ≤ (8 / 3 : ℝ) * ((k + 5 + 1 : ℕ) : ℝ) * (((k + 5 + 1 : ℕ) : ℝ) + 1) *
              Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) := hterm_bound (k + 5)
        _ = (8 / 3 : ℝ) * (((k : ℝ) + 6) * ((k : ℝ) + 7)) *
              Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) := by push_cast; ring
        _ ≤ (8 / 3 : ℝ) * (42 * Real.exp ((k : ℝ) / 3)) *
              Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3) := by gcongr
        _ = 112 * (Real.exp ((k : ℝ) / 3) * Real.exp (-d * ((k + 5 + 1 : ℕ) : ℝ) ^ 2 / 3)) := by
            ring
        _ ≤ 112 * (Real.exp (-(11 / 3 : ℝ)) * Real.exp (-25 * d / 3) *
              Real.exp (-4 * (k : ℝ))) := by gcongr
        _ = 112 * Real.exp (-(11 / 3 : ℝ)) * Real.exp (-25 * d / 3) * Real.exp (-4 * (k : ℝ)) := by
            ring
  have hconst : 112 * Real.exp (-(11 / 3 : ℝ)) * (1 - Real.exp (-4))⁻¹ < 5 := by
    have he4 := exp_neg_nat_le 4; have he11 := exp_neg_eleven_div_three_le
    norm_num at he4 he11
    rw [mul_inv_lt_iff₀ (by linarith)]; nlinarith
  have htail : |∑' k : ℕ, term (k + 5)| < 5 * Real.exp (-25 * d / 3) := by
    calc _ ≤ 112 * Real.exp (-(11 / 3 : ℝ)) * Real.exp (-25 * d / 3) * (1 - Real.exp (-4))⁻¹ := hle
      _ = Real.exp (-25 * d / 3) * (112 * Real.exp (-(11 / 3 : ℝ)) * (1 - Real.exp (-4))⁻¹) := by
          ring
      _ < Real.exp (-25 * d / 3) * 5 := mul_lt_mul_of_pos_left hconst (Real.exp_pos _)
      _ = 5 * Real.exp (-25 * d / 3) := by ring
  rw [abs_lt] at htail
  exact ⟨by linarith, by linarith⟩

/-- Five-term Fourier truncation bound for `iteratedDeriv 2 (f2Small a) (1 / 2)` (`0 < a ≤ π²`):
`f2SmallSecondDerivTrunc a (1 / 2) 5 - 5 * exp (-25 d / 3) < iteratedDeriv 2 (f2Small a) (1 / 2)`
and
`iteratedDeriv 2 (f2Small a) (1 / 2) < f2SmallSecondDerivTrunc a (1 / 2) 5 + 5 * exp (-25 d / 3)`
with `d = π² / a`. -/
theorem iteratedDeriv_two_f2Small_half_bounds {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    f2SmallSecondDerivTrunc a (1 / 2) 5 - 5 * Real.exp (-25 * (Real.pi ^ 2 / a) / 3) <
        iteratedDeriv 2 (f2Small a) (1 / 2) ∧
      iteratedDeriv 2 (f2Small a) (1 / 2) <
        f2SmallSecondDerivTrunc a (1 / 2) 5 + 5 * Real.exp (-25 * (Real.pi ^ 2 / a) / 3) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgt1 : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  refine iteratedDeriv_two_f2Small_trunc_five_aux ha0 ha ⟨by norm_num, by norm_num⟩ ?_ ?_
  · rw [arccos_half, Real.sin_pi_div_three]; linear_combination hsq3 / 4
  · rw [arccos_half, Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three,
      show (1 / 2 : ℝ) / (Real.sqrt 3 / 2) = 1 / Real.sqrt 3 by ring,
      abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ hgt1.le (by positivity)

/-- Five-term Fourier truncation bound for `iteratedDeriv 2 (f2Small a) (-1 / 2)` (`0 < a ≤ π²`):
`f2SmallSecondDerivTrunc a (-1 / 2) 5 - 5 * exp (-25 d / 3) < iteratedDeriv 2 (f2Small a) (-1 / 2)`
and
`iteratedDeriv 2 (f2Small a) (-1 / 2) < f2SmallSecondDerivTrunc a (-1 / 2) 5 + 5 * exp (-25 d / 3)`
with `d = π² / a`. -/
theorem iteratedDeriv_two_f2Small_neg_half_bounds {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    f2SmallSecondDerivTrunc a (-1 / 2) 5 - 5 * Real.exp (-25 * (Real.pi ^ 2 / a) / 3) <
        iteratedDeriv 2 (f2Small a) (-1 / 2) ∧
      iteratedDeriv 2 (f2Small a) (-1 / 2) <
        f2SmallSecondDerivTrunc a (-1 / 2) 5 + 5 * Real.exp (-25 * (Real.pi ^ 2 / a) / 3) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgt1 : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  refine iteratedDeriv_two_f2Small_trunc_five_aux ha0 ha ⟨by norm_num, by norm_num⟩ ?_ ?_
  · rw [arccos_neg_half, hsin]; linear_combination hsq3 / 4
  · rw [arccos_neg_half, Real.cot_eq_cos_div_sin, hcos, hsin,
      show -(1 / 2 : ℝ) / (Real.sqrt 3 / 2) = -(1 / Real.sqrt 3) by ring, abs_neg,
      abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ hgt1.le (by positivity)

/-! ### 4. Explicit Truncation Polynomial Formulas in `q = exp (-(π² / a) / 3)` -/

private lemma exp_small_f1 (a : ℝ) (k : ℕ) :
    Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2) =
      Real.exp (-(Real.pi ^ 2 / a) / 3) ^ (3 * (k + 1) ^ 2) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma exp_small_f2 (a : ℝ) (k : ℕ) :
    Real.exp (-(Real.pi ^ 2 / a) * ((k + 1 : ℕ) : ℝ) ^ 2 / 3) =
      Real.exp (-(Real.pi ^ 2 / a) / 3) ^ ((k + 1) ^ 2) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma chebT_eval_half_table :
    ((Polynomial.Chebyshev.T ℝ 1).eval (1 / 2) = 1 / 2) ∧
    ((Polynomial.Chebyshev.T ℝ 2).eval (1 / 2) = -1 / 2) ∧
    ((Polynomial.Chebyshev.T ℝ 3).eval (1 / 2) = -1) ∧
    ((Polynomial.Chebyshev.T ℝ 4).eval (1 / 2) = -1 / 2) ∧
    ((Polynomial.Chebyshev.T ℝ 5).eval (1 / 2) = 1 / 2) ∧
    ((Polynomial.Chebyshev.T ℝ 1).eval (-1 / 2) = -1 / 2) ∧
    ((Polynomial.Chebyshev.T ℝ 2).eval (-1 / 2) = -1 / 2) ∧
    ((Polynomial.Chebyshev.T ℝ 3).eval (-1 / 2) = 1) ∧
    ((Polynomial.Chebyshev.T ℝ 4).eval (-1 / 2) = -1 / 2) ∧
    ((Polynomial.Chebyshev.T ℝ 5).eval (-1 / 2) = -1 / 2) := by
  have hT3 : Polynomial.Chebyshev.T ℝ 3 =
      2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 2 - Polynomial.Chebyshev.T ℝ 1 := by
    simpa using Polynomial.Chebyshev.T_add_two ℝ 1
  have hT4 : Polynomial.Chebyshev.T ℝ 4 =
      2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 3 - Polynomial.Chebyshev.T ℝ 2 := by
    simpa using Polynomial.Chebyshev.T_add_two ℝ 2
  have hT5 : Polynomial.Chebyshev.T ℝ 5 =
      2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 4 - Polynomial.Chebyshev.T ℝ 3 := by
    simpa using Polynomial.Chebyshev.T_add_two ℝ 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hT5, hT4, hT3, Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one] <;>
    norm_num

private lemma chebU_eval_half_table :
    ((Polynomial.Chebyshev.U ℝ 0).eval (1 / 2) = 1) ∧
    ((Polynomial.Chebyshev.U ℝ 1).eval (1 / 2) = 1) ∧
    ((Polynomial.Chebyshev.U ℝ 2).eval (1 / 2) = 0) ∧
    ((Polynomial.Chebyshev.U ℝ 3).eval (1 / 2) = -1) ∧
    ((Polynomial.Chebyshev.U ℝ 4).eval (1 / 2) = -1) ∧
    ((Polynomial.Chebyshev.U ℝ 0).eval (-1 / 2) = 1) ∧
    ((Polynomial.Chebyshev.U ℝ 1).eval (-1 / 2) = -1) ∧
    ((Polynomial.Chebyshev.U ℝ 2).eval (-1 / 2) = 0) ∧
    ((Polynomial.Chebyshev.U ℝ 3).eval (-1 / 2) = 1) ∧
    ((Polynomial.Chebyshev.U ℝ 4).eval (-1 / 2) = -1) := by
  have hU2 : Polynomial.Chebyshev.U ℝ 2 =
      2 * Polynomial.X * Polynomial.Chebyshev.U ℝ 1 - Polynomial.Chebyshev.U ℝ 0 := by
    simpa using Polynomial.Chebyshev.U_add_two ℝ 0
  have hU3 : Polynomial.Chebyshev.U ℝ 3 =
      2 * Polynomial.X * Polynomial.Chebyshev.U ℝ 2 - Polynomial.Chebyshev.U ℝ 1 := by
    simpa using Polynomial.Chebyshev.U_add_two ℝ 1
  have hU4 : Polynomial.Chebyshev.U ℝ 4 =
      2 * Polynomial.X * Polynomial.Chebyshev.U ℝ 3 - Polynomial.Chebyshev.U ℝ 2 := by
    simpa using Polynomial.Chebyshev.U_add_two ℝ 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hU4, hU3, hU2, Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_zero] <;>
    norm_num

/-- Explicit `q`-polynomial evaluations for `f1SmallTrunc` and `f1SmallDerivTrunc` at `±1`, with
`q = exp (-(π² / a) / 3)`. -/
theorem f1SmallTrunc_eval_pm_one (a : ℝ) :
    let q := Real.exp (-(Real.pi ^ 2 / a) / 3)
    f1SmallTrunc a 1 2 = 1 + 2 * q ^ 3 + 2 * q ^ 12 ∧
    f1SmallTrunc a (-1) 2 = 1 - 2 * q ^ 3 + 2 * q ^ 12 ∧
    f1SmallTrunc a 1 3 = 1 + 2 * q ^ 3 + 2 * q ^ 12 + 2 * q ^ 27 ∧
    f1SmallTrunc a (-1) 3 = 1 - 2 * q ^ 3 + 2 * q ^ 12 - 2 * q ^ 27 ∧
    f1SmallDerivTrunc a 1 2 = 2 * q ^ 3 + 8 * q ^ 12 ∧
    f1SmallDerivTrunc a (-1) 2 = 2 * q ^ 3 - 8 * q ^ 12 ∧
    f1SmallDerivTrunc a 1 3 = 2 * q ^ 3 + 8 * q ^ 12 + 18 * q ^ 27 ∧
    f1SmallDerivTrunc a (-1) 3 = 2 * q ^ 3 - 8 * q ^ 12 + 18 * q ^ 27 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [f1SmallTrunc, f1SmallDerivTrunc, exp_small_f1, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Polynomial.Chebyshev.T_eval_one,
      Polynomial.Chebyshev.T_eval_neg_one, Polynomial.Chebyshev.U_eval_one,
      Polynomial.Chebyshev.U_eval_neg_one];
     generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q; norm_num; ring)

/-- Explicit `q`-polynomial evaluations for `f2SmallTrunc` (`j = 4, 5`) and `f2SmallDerivTrunc`
(`j = 5`) at `{-1, -1/2, 1/2, 1}`, with `q = exp (-(π² / a) / 3)`. -/
theorem f2SmallTrunc_eval_nodes (a : ℝ) :
    let q := Real.exp (-(Real.pi ^ 2 / a) / 3)
    f2SmallTrunc a 1 4 = 1 + 2 * q + 2 * q ^ 4 + 2 * q ^ 9 + 2 * q ^ 16 ∧
    f2SmallTrunc a (-1) 4 = 1 - 2 * q + 2 * q ^ 4 - 2 * q ^ 9 + 2 * q ^ 16 ∧
    f2SmallTrunc a (1 / 2) 4 = 1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 ∧
    f2SmallTrunc a (-1 / 2) 4 = 1 - q - q ^ 4 + 2 * q ^ 9 - q ^ 16 ∧
    f2SmallTrunc a (-1) 5 = 1 - 2 * q + 2 * q ^ 4 - 2 * q ^ 9 + 2 * q ^ 16 - 2 * q ^ 25 ∧
    f2SmallTrunc a (1 / 2) 5 = 1 + q - q ^ 4 - 2 * q ^ 9 - q ^ 16 + q ^ 25 ∧
    f2SmallTrunc a (-1 / 2) 5 = 1 - q - q ^ 4 + 2 * q ^ 9 - q ^ 16 - q ^ 25 ∧
    f2SmallDerivTrunc a 1 5 = 2 * q + 8 * q ^ 4 + 18 * q ^ 9 + 32 * q ^ 16 + 50 * q ^ 25 ∧
    f2SmallDerivTrunc a (-1) 5 = 2 * q - 8 * q ^ 4 + 18 * q ^ 9 - 32 * q ^ 16 + 50 * q ^ 25 ∧
    f2SmallDerivTrunc a (1 / 2) 5 = 2 * q + 4 * q ^ 4 - 8 * q ^ 16 - 10 * q ^ 25 ∧
    f2SmallDerivTrunc a (-1 / 2) 5 = 2 * q - 4 * q ^ 4 + 8 * q ^ 16 - 10 * q ^ 25 := by
  dsimp only
  obtain ⟨hT1p, hT2p, hT3p, hT4p, hT5p, _, _, _, _, _⟩ := chebT_eval_half_table
  obtain ⟨_, _, hU2p, hU3p, hU4p, _, _, hU2m, hU3m, hU4m⟩ := chebU_eval_half_table
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [f2SmallTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Polynomial.Chebyshev.T_eval_one]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q; norm_num; ring
  · simp only [f2SmallTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Polynomial.Chebyshev.T_eval_neg_one]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q; norm_num; ring
  · simp only [f2SmallTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q
    norm_num [hT1p, hT2p, hT3p, hT4p]; ring
  · simp only [f2SmallTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q
    norm_num [hT1p, hT2p, hT3p, hT4p]; ring
  · simp only [f2SmallTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Polynomial.Chebyshev.T_eval_neg_one]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q; norm_num; ring
  · simp only [f2SmallTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q
    norm_num [hT1p, hT2p, hT3p, hT4p, hT5p]; ring
  · simp only [f2SmallTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q
    norm_num [hT1p, hT2p, hT3p, hT4p, hT5p]; ring
  · simp only [f2SmallDerivTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Polynomial.Chebyshev.U_eval_one]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q; norm_num; ring
  · simp only [f2SmallDerivTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Polynomial.Chebyshev.U_eval_neg_one]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q; norm_num; ring
  · simp only [f2SmallDerivTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q
    norm_num; simp only [hU2p, hU3p, hU4p]; ring
  · simp only [f2SmallDerivTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring] at hU2m hU3m hU4m
    norm_num; simp only [hU2m, hU3m, hU4m]; ring

/-- Explicit `q`-polynomial evaluations for `f2SmallSecondDerivTrunc a (±1 / 2) 5`, with
`q = exp (-(π² / a) / 3)`. -/
theorem f2SmallSecondDerivTrunc_eval_pm_half (a : ℝ) :
    let q := Real.exp (-(Real.pi ^ 2 / a) / 3)
    f2SmallSecondDerivTrunc a (1 / 2) 5 =
      8 * q ^ 4 + 24 * q ^ 9 + 16 * q ^ 16 - 40 * q ^ 25 ∧
    f2SmallSecondDerivTrunc a (-1 / 2) 5 =
      8 * q ^ 4 - 24 * q ^ 9 + 16 * q ^ 16 + 40 * q ^ 25 := by
  dsimp only
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hsin_pi3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hcos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hsin_2pi3 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, hsin_pi3]
  have hcos_2pi3 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, hcos_pi3]
  have hsin_3pi3 : Real.sin (3 * (Real.pi / 3)) = 0 := by
    rw [show 3 * (Real.pi / 3) = Real.pi by ring, Real.sin_pi]
  have hcos_3pi3 : Real.cos (3 * (Real.pi / 3)) = -1 := by
    rw [show 3 * (Real.pi / 3) = Real.pi by ring, Real.cos_pi]
  have hsin_4pi3 : Real.sin (4 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, hsin_pi3]
  have hcos_4pi3 : Real.cos (4 * (Real.pi / 3)) = -(1 / 2) := by
    rw [show 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, hcos_pi3]
  have hsin_5pi3 : Real.sin (5 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub, hsin_pi3]
  have hcos_5pi3 : Real.cos (5 * (Real.pi / 3)) = 1 / 2 := by
    rw [show 5 * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, hcos_pi3]
  have hsin_6pi3 : Real.sin (3 * (2 * Real.pi / 3)) = 0 := by
    rw [show 3 * (2 * Real.pi / 3) = 2 * Real.pi by ring, Real.sin_two_pi]
  have hcos_6pi3 : Real.cos (3 * (2 * Real.pi / 3)) = 1 := by
    rw [show 3 * (2 * Real.pi / 3) = 2 * Real.pi by ring, Real.cos_two_pi]
  have hsin_8pi3 : Real.sin (4 * (2 * Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 4 * (2 * Real.pi / 3) = 2 * (Real.pi / 3) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, hsin_2pi3]
  have hcos_8pi3 : Real.cos (4 * (2 * Real.pi / 3)) = -(1 / 2) := by
    rw [show 4 * (2 * Real.pi / 3) = 2 * (Real.pi / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, hcos_2pi3]
  have hsin_10pi3 : Real.sin (5 * (2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * (2 * Real.pi / 3) = 4 * (Real.pi / 3) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, hsin_4pi3]
  have hcos_10pi3 : Real.cos (5 * (2 * Real.pi / 3)) = -(1 / 2) := by
    rw [show 5 * (2 * Real.pi / 3) = 4 * (Real.pi / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, hcos_4pi3]
  constructor
  · simp only [f2SmallSecondDerivTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, arccos_half, Real.cot_eq_cos_div_sin]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q
    norm_num [hsin_pi3, hcos_pi3, hsin_2pi3, hcos_2pi3, hsin_3pi3, hcos_3pi3, hsin_4pi3,
      hcos_4pi3, hsin_5pi3, hcos_5pi3]
    field_simp [hne3]; rw [hsq3]; ring
  · simp only [f2SmallSecondDerivTrunc, exp_small_f2, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, arccos_neg_half, Real.cot_eq_cos_div_sin]
    generalize Real.exp (-(Real.pi ^ 2 / a) / 3) = q
    have h2sin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      simpa only [mul_div_assoc] using hsin_2pi3
    have h2cos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      simpa only [mul_div_assoc] using hcos_2pi3
    have h4sin : Real.sin (2 * (2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
      rw [show 2 * (2 * Real.pi / 3) = 4 * (Real.pi / 3) by ring, hsin_4pi3]
    have h4cos : Real.cos (2 * (2 * Real.pi / 3)) = -(1 / 2) := by
      rw [show 2 * (2 * Real.pi / 3) = 4 * (Real.pi / 3) by ring, hcos_4pi3]
    norm_num [h2sin, h2cos, h4sin, h4cos, hsin_6pi3, hcos_6pi3, hsin_8pi3, hcos_8pi3,
      hsin_10pi3, hcos_10pi3]
    field_simp [hne3]; rw [hsq3]; ring

end Papers.arxiv_2307_15822
