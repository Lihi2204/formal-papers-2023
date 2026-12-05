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

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Parametric Cubic Identities of Ramanujan and Their Five-Cube Extension

This module formalizes the two-parameter cubic identities of Ramanujan and Hirschhorn–Craig,
Ramanujan's general parametric family for $A^3 + B^3 + C^3 = D^3$, and its three-parameter
five-cube counterpart for $A^3 + B^3 + C^3 + D^3 + E^3 = F^3$ from Archit Agarwal and Meghali
Garg (`arXiv:2309.00427`).

## Main declarations

- `Papers.arxiv_2309_00427.ramanujan_parametric_cubes`: Ramanujan's two-parameter identity for
  $A^3 + B^3 + C^3 = D^3$ over any commutative ring.
- `Papers.arxiv_2309_00427.ramanujan_to_hirschhorn_craig_substitution`: explicit variable-change
  identities substituting $a = A + B$ and $b = A - 2B$ into Ramanujan's four quadratic forms to
  obtain $\pm 3$ times the four quadratic forms in `hirschhorn_craig_parametric_cubes`.
- `Papers.arxiv_2309_00427.hirschhorn_craig_parametric_cubes`: Hirschhorn–Craig's transformed
  identity for $A^3 + B^3 = C^3 + D^3$ over any commutative ring.
- `Papers.arxiv_2309_00427.sum_three_cubes_parametric_poly`: cleared-denominator polynomial
  identity generating new solutions of $A^3 + B^3 + C^3 = D^3$ from a base solution $(p, q, r, s)$
  over any commutative ring.
- `Papers.arxiv_2309_00427.sum_three_cubes_parametric_field`: coherent square-root form of the
  four-variable parametric identity over any field.
- `Papers.arxiv_2309_00427.div_pos_of_sum_three_cubes_eq`: automatic sign agreement showing
  $s - q \neq 0$ and $(s - q) / (r + p) > 0$ for real solutions with $r + p \neq 0$.
- `Papers.arxiv_2309_00427.ramanujan_general_parametric_cubes`: real square-root form of
  Ramanujan's general four-variable parametric identity.
- `Papers.arxiv_2309_00427.ramanujan_general_parametric_cubes_three_four_five_six`: non-vacuity
  witness recovering `ramanujan_parametric_cubes` over `ℝ` at $(p, q, r, s) = (3, 4, 5, 6)$.
- `Papers.arxiv_2309_00427.sum_five_cubes_parametric_poly`: unconditional cleared-denominator
  polynomial identity generating new solutions of $A^3 + B^3 + C^3 + D^3 + E^3 = F^3$ from a base
  solution $(p, q, r, s, t, u)$ over any commutative ring.
- `Papers.arxiv_2309_00427.sum_five_cubes_parametric_field`: coherent square-root form of the
  six-variable parametric identity over any field.
- `Papers.arxiv_2309_00427.sum_five_cubes_parametric_complex`: complex specialization using the
  principal square roots $(p + s)^{1/2}$, $(q + t)^{1/2}$, $(r - u)^{1/2}$.
- `Papers.arxiv_2309_00427.sum_five_cubes_parametric_witness`: explicit complex non-vacuity
  witness at $(p, q, r, s, t, u) = (3, 4, 8, 1, 5, 9)$.
- `Papers.arxiv_2309_00427.not_all_pos_ratios_of_sum_five_cubes_eq_real`: proof that
  $(q + t) / (p + s)$ and $(p + s) / (r - u)$ cannot both be positive for real solutions with
  nonzero denominators.
- `Papers.arxiv_2309_00427.sum_five_cubes_any_sqrt_fn_counterexample`: branch-independent complex
  counterexample at $(p, q, r, s, t, u) = (-6, 5, 3, -1, 1, -4)$ and $(a, b, c) = (1, 0, 2)$ for
  every square-root function $\mathrm{sq} : \mathbb{C} \to \mathbb{C}$ satisfying
  $\mathrm{sq}(z)^2 = z$.
- `Papers.arxiv_2309_00427.sum_five_cubes_complex_ratio_cpow_counterexample`: complex
  counterexample at $(3, 4, 8, 1, 5, 9)$ and $(a, b, c) = (2, 3, 5)$ when evaluating each ratio
  independently with the principal complex square root.

## Source correspondence

- `\label{parametric_solution}`: `Papers.arxiv_2309_00427.ramanujan_parametric_cubes`.
- `\label{after_variable_change}` (variable change from `\label{parametric_solution}`):
  `Papers.arxiv_2309_00427.ramanujan_to_hirschhorn_craig_substitution`,
  `Papers.arxiv_2309_00427.hirschhorn_craig_parametric_cubes`.
- `\label{general parametric solution}`:
  `Papers.arxiv_2309_00427.sum_three_cubes_parametric_poly`,
  `Papers.arxiv_2309_00427.sum_three_cubes_parametric_field`,
  `Papers.arxiv_2309_00427.div_pos_of_sum_three_cubes_eq`,
  `Papers.arxiv_2309_00427.ramanujan_general_parametric_cubes`,
  `Papers.arxiv_2309_00427.ramanujan_general_parametric_cubes_three_four_five_six`.
- `\label{6_variable_parametric_solution}`:
  `Papers.arxiv_2309_00427.sum_five_cubes_parametric_poly`,
  `Papers.arxiv_2309_00427.sum_five_cubes_parametric_field`,
  `Papers.arxiv_2309_00427.sum_five_cubes_parametric_complex`,
  `Papers.arxiv_2309_00427.sum_five_cubes_parametric_witness`,
  `Papers.arxiv_2309_00427.not_all_pos_ratios_of_sum_five_cubes_eq_real`,
  `Papers.arxiv_2309_00427.sum_five_cubes_any_sqrt_fn_counterexample`,
  `Papers.arxiv_2309_00427.sum_five_cubes_complex_ratio_cpow_counterexample`.

## Formalization Notes

In `\label{6_variable_parametric_solution}` of `arXiv:2309.00427`, the six square-root ratios
$\sqrt{(q + t)/(p + s)}$, $\sqrt{(p + s)/(r - u)}$, $\sqrt{(p + s)/(q + t)}$,
$\sqrt{(q + t)/(r - u)}$, $\sqrt{(r - u)/(p + s)}$, and $\sqrt{(r - u)/(q + t)}$ require
nonzero denominators $p + s, q + t, r - u \neq 0$ and a single coherent choice of square roots
$\sigma_1^2 = p + s$, $\sigma_2^2 = q + t$, $\sigma_3^2 = r - u$ (forming ratios
$\sigma_i / \sigma_j$). Over `ℝ`, whenever $p^3 + q^3 + r^3 + s^3 + t^3 = u^3$ and all three
denominators are nonzero, the quantities $p + s$, $q + t$, and $r - u$ cannot all have the same
sign (`not_all_pos_ratios_of_sum_five_cubes_eq_real`), so not all six radicands are positive.
Even over `ℂ`, evaluating the six square-root ratios via any function
$\mathrm{sq} : \mathbb{C} \to \mathbb{C}$ satisfying $\mathrm{sq}(z)^2 = z$ breaks reciprocal
sign coherence on negative-real ratios (`sum_five_cubes_any_sqrt_fn_counterexample`, and
`sum_five_cubes_complex_ratio_cpow_counterexample` for the principal complex square root). The
polynomial identity (`sum_five_cubes_parametric_poly`) and coherent field/complex formulations
(`sum_five_cubes_parametric_field`, `sum_five_cubes_parametric_complex`) recover the intended
result. In addition, the Section 3 derivation of `\label{6_variable_parametric_solution}`
contains three minor typographical slips ($F = a\theta + u$ for $F = c\theta + u$, a missing
plus sign in the formula for $B$, and a missing factor $q$ in $b^2 q (q + t)$ in the formula
for $E$), none of which affect the final algebraic substitution.
-/

public section

namespace Papers.arxiv_2309_00427

/-! ### Section 1 parametric cube identities -/

/-- Ramanujan's two-parameter identity for $A^3 + B^3 + C^3 = D^3$ over any commutative ring. -/
theorem ramanujan_parametric_cubes {R : Type*} [CommRing R] (a b : R) :
    (3 * a ^ 2 + 5 * a * b - 5 * b ^ 2) ^ 3 +
      (4 * a ^ 2 - 4 * a * b + 6 * b ^ 2) ^ 3 +
      (5 * a ^ 2 - 5 * a * b - 3 * b ^ 2) ^ 3 =
    (6 * a ^ 2 - 4 * a * b + 4 * b ^ 2) ^ 3 := by
  ring

/-- Substituting $a = A + B$ and $b = A - 2B$ into the four quadratic forms of
`ramanujan_parametric_cubes` yields $3(A^2 + 7AB - 9B^2)$, $3(2A^2 - 4AB + 12B^2)$,
$-3(A^2 - 9AB - B^2)$, and $3(2A^2 + 10B^2)$, linking `ramanujan_parametric_cubes` to
`hirschhorn_craig_parametric_cubes`. -/
theorem ramanujan_to_hirschhorn_craig_substitution {R : Type*} [CommRing R] (A B : R) :
    (3 * (A + B) ^ 2 + 5 * (A + B) * (A - 2 * B) - 5 * (A - 2 * B) ^ 2 =
        3 * (A ^ 2 + 7 * A * B - 9 * B ^ 2)) ∧
      (4 * (A + B) ^ 2 - 4 * (A + B) * (A - 2 * B) + 6 * (A - 2 * B) ^ 2 =
        3 * (2 * A ^ 2 - 4 * A * B + 12 * B ^ 2)) ∧
      (5 * (A + B) ^ 2 - 5 * (A + B) * (A - 2 * B) - 3 * (A - 2 * B) ^ 2 =
        -3 * (A ^ 2 - 9 * A * B - B ^ 2)) ∧
      (6 * (A + B) ^ 2 - 4 * (A + B) * (A - 2 * B) + 4 * (A - 2 * B) ^ 2 =
        3 * (2 * A ^ 2 + 10 * B ^ 2)) := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Hirschhorn–Craig's two-parameter identity for Euler's equation $A^3 + B^3 = C^3 + D^3$ over
any commutative ring, obtained from Ramanujan's identity by $a = A + B$ and $b = A - 2B$. -/
theorem hirschhorn_craig_parametric_cubes {R : Type*} [CommRing R] (A B : R) :
    (A ^ 2 + 7 * A * B - 9 * B ^ 2) ^ 3 +
      (2 * A ^ 2 - 4 * A * B + 12 * B ^ 2) ^ 3 =
    (2 * A ^ 2 + 10 * B ^ 2) ^ 3 +
      (A ^ 2 - 9 * A * B - B ^ 2) ^ 3 := by
  ring

/-! ### Four-variable general parametric identity -/

/-- Cleared-denominator polynomial identity generating a two-parameter family of solutions to
$A^3 + B^3 + C^3 = D^3$ from any solution $(p, q, r, s)$ over a commutative ring. -/
theorem sum_three_cubes_parametric_poly {R : Type*} [CommRing R] {p q r s : R}
    (h : p ^ 3 + q ^ 3 + r ^ 3 = s ^ 3) (a b : R) :
    (a ^ 2 * r * (p + r) - a * b * (q ^ 2 - s ^ 2) - b ^ 2 * p * (s - q)) ^ 3 +
      (a ^ 2 * q * (p + r) - a * b * (p ^ 2 - r ^ 2) + b ^ 2 * s * (s - q)) ^ 3 +
      (a ^ 2 * p * (p + r) + a * b * (q ^ 2 - s ^ 2) - b ^ 2 * r * (s - q)) ^ 3 =
    (a ^ 2 * s * (p + r) - a * b * (p ^ 2 - r ^ 2) + b ^ 2 * q * (s - q)) ^ 3 := by
  set den : R := a ^ 2 * (p + r) + b ^ 2 * (q - s)
  set num : R := -(a * (p ^ 2 - r ^ 2) + b * (q ^ 2 - s ^ 2))
  have hA : a ^ 2 * r * (p + r) - a * b * (q ^ 2 - s ^ 2) - b ^ 2 * p * (s - q) =
      a * num + p * den := by
    simp only [den, num]; ring
  have hB : a ^ 2 * q * (p + r) - a * b * (p ^ 2 - r ^ 2) + b ^ 2 * s * (s - q) =
      b * num + q * den := by
    simp only [den, num]; ring
  have hC : a ^ 2 * p * (p + r) + a * b * (q ^ 2 - s ^ 2) - b ^ 2 * r * (s - q) =
      -a * num + r * den := by
    simp only [den, num]; ring
  have hD : a ^ 2 * s * (p + r) - a * b * (p ^ 2 - r ^ 2) + b ^ 2 * q * (s - q) =
      b * num + s * den := by
    simp only [den, num]; ring
  rw [hA, hB, hC, hD]
  have hline :
      (a * num + p * den) ^ 3 + (b * num + q * den) ^ 3 + (-a * num + r * den) ^ 3 -
        (b * num + s * den) ^ 3 =
      3 * num ^ 2 * den * (a ^ 2 * (p + r) + b ^ 2 * (q - s)) +
        3 * num * den ^ 2 * (a * (p ^ 2 - r ^ 2) + b * (q ^ 2 - s ^ 2)) +
        den ^ 3 * (p ^ 3 + q ^ 3 + r ^ 3 - s ^ 3) := by
    ring
  have hzero :
      (a * num + p * den) ^ 3 + (b * num + q * den) ^ 3 + (-a * num + r * den) ^ 3 -
        (b * num + s * den) ^ 3 = 0 := by
    rw [hline]
    have h1 : a ^ 2 * (p + r) + b ^ 2 * (q - s) = den := rfl
    have h2 : a * (p ^ 2 - r ^ 2) + b * (q ^ 2 - s ^ 2) = -num := by
      simp only [num]; ring
    rw [h1, h2, h]
    ring
  exact sub_eq_zero.mp hzero

/-- Coherent square-root form of Ramanujan's four-variable cubic identity over any field `K`:
given $p^3 + q^3 + r^3 = s^3$ and nonzero $\sigma_1, \sigma_2 \in K$ with
$\sigma_1^2 = r + p$ and $\sigma_2^2 = s - q$, setting $m = (s + q)(\sigma_2 / \sigma_1)$ and
$n = (r - p)(\sigma_1 / \sigma_2)$ yields a two-parameter family of solutions to
$A^3 + B^3 + C^3 = D^3$. -/
theorem sum_three_cubes_parametric_field {K : Type*} [Field K] {p q r s σ₁ σ₂ m n : K}
    (h : p ^ 3 + q ^ 3 + r ^ 3 = s ^ 3)
    (hσ₁ : σ₁ ^ 2 = r + p) (hσ₂ : σ₂ ^ 2 = s - q)
    (hσ₁_ne : σ₁ ≠ 0) (hσ₂_ne : σ₂ ≠ 0)
    (hm : m = (s + q) * (σ₂ / σ₁)) (hn : n = (r - p) * (σ₁ / σ₂)) (a b : K) :
    (p * a ^ 2 + m * a * b - r * b ^ 2) ^ 3 +
      (q * a ^ 2 - n * a * b + s * b ^ 2) ^ 3 +
      (r * a ^ 2 - m * a * b - p * b ^ 2) ^ 3 =
    (s * a ^ 2 - n * a * b + q * b ^ 2) ^ 3 := by
  have hswap : r ^ 3 + q ^ 3 + p ^ 3 = s ^ 3 := by linear_combination h
  have hpoly := sum_three_cubes_parametric_poly hswap (a / σ₁) (b / σ₂)
  have hA : (a / σ₁) ^ 2 * p * (r + p) - (a / σ₁) * (b / σ₂) * (q ^ 2 - s ^ 2) -
      (b / σ₂) ^ 2 * r * (s - q) = p * a ^ 2 + m * a * b - r * b ^ 2 := by
    rw [hm, ← hσ₁, ← hσ₂]
    have hqs : q ^ 2 - s ^ 2 = -(s + q) * σ₂ ^ 2 := by rw [hσ₂]; ring
    rw [hqs]
    field_simp
    ring
  have hB : (a / σ₁) ^ 2 * q * (r + p) - (a / σ₁) * (b / σ₂) * (r ^ 2 - p ^ 2) +
      (b / σ₂) ^ 2 * s * (s - q) = q * a ^ 2 - n * a * b + s * b ^ 2 := by
    rw [hn, ← hσ₁, ← hσ₂]
    have hrp : r ^ 2 - p ^ 2 = (r - p) * σ₁ ^ 2 := by rw [hσ₁]; ring
    rw [hrp]
    field_simp
  have hC : (a / σ₁) ^ 2 * r * (r + p) + (a / σ₁) * (b / σ₂) * (q ^ 2 - s ^ 2) -
      (b / σ₂) ^ 2 * p * (s - q) = r * a ^ 2 - m * a * b - p * b ^ 2 := by
    rw [hm, ← hσ₁, ← hσ₂]
    have hqs : q ^ 2 - s ^ 2 = -(s + q) * σ₂ ^ 2 := by rw [hσ₂]; ring
    rw [hqs]
    field_simp
    ring
  have hD : (a / σ₁) ^ 2 * s * (r + p) - (a / σ₁) * (b / σ₂) * (r ^ 2 - p ^ 2) +
      (b / σ₂) ^ 2 * q * (s - q) = s * a ^ 2 - n * a * b + q * b ^ 2 := by
    rw [hn, ← hσ₁, ← hσ₂]
    have hrp : r ^ 2 - p ^ 2 = (r - p) * σ₁ ^ 2 := by rw [hσ₁]; ring
    rw [hrp]
    field_simp
  rw [hA, hB, hC, hD] at hpoly
  exact hpoly

/-- For any real solution of $p^3 + q^3 + r^3 = s^3$ with $r + p \neq 0$, the difference
$s - q$ is nonzero and has the same sign as $r + p$, so $(s - q) / (r + p) > 0$. -/
theorem div_pos_of_sum_three_cubes_eq {p q r s : ℝ}
    (h : p ^ 3 + q ^ 3 + r ^ 3 = s ^ 3) (hpr : r + p ≠ 0) :
    s - q ≠ 0 ∧ 0 < (s - q) / (r + p) := by
  have hfac : (s - q) * (s ^ 2 + s * q + q ^ 2) = (r + p) * (r ^ 2 - r * p + p ^ 2) := by
    linear_combination -h
  have hquad_pr : 0 < r ^ 2 - r * p + p ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hpr, sq_nonneg (r - p)]
  have hprod_ne : (s - q) * (s ^ 2 + s * q + q ^ 2) ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero hpr hquad_pr.ne'
  have hsq_ne : s - q ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hquad_sq : 0 < s ^ 2 + s * q + q ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hsq_ne, sq_nonneg (s + q)]
  have hdiv : (s - q) / (r + p) = (r ^ 2 - r * p + p ^ 2) / (s ^ 2 + s * q + q ^ 2) := by
    rw [div_eq_div_iff hpr hquad_sq.ne']
    linear_combination -h
  exact ⟨hsq_ne, hdiv ▸ div_pos hquad_pr hquad_sq⟩

private lemma ramanujan_general_parametric_cubes_of_pos {p q r s m n : ℝ}
    (h : p ^ 3 + q ^ 3 + r ^ 3 = s ^ 3) (hpr_pos : 0 < r + p)
    (hm : m = (s + q) * Real.sqrt ((s - q) / (r + p)))
    (hn : n = (r - p) * Real.sqrt ((r + p) / (s - q))) (a b : ℝ) :
    (p * a ^ 2 + m * a * b - r * b ^ 2) ^ 3 +
      (q * a ^ 2 - n * a * b + s * b ^ 2) ^ 3 +
      (r * a ^ 2 - m * a * b - p * b ^ 2) ^ 3 =
    (s * a ^ 2 - n * a * b + q * b ^ 2) ^ 3 := by
  have ⟨_, hdiv_pos⟩ := div_pos_of_sum_three_cubes_eq h hpr_pos.ne'
  have hsq_pos : 0 < s - q := by
    have := mul_pos hdiv_pos hpr_pos
    rwa [div_mul_cancel₀ _ hpr_pos.ne'] at this
  exact sum_three_cubes_parametric_field
    (σ₁ := Real.sqrt (r + p)) (σ₂ := Real.sqrt (s - q))
    h (Real.sq_sqrt hpr_pos.le) (Real.sq_sqrt hsq_pos.le)
    (Real.sqrt_pos.mpr hpr_pos).ne' (Real.sqrt_pos.mpr hsq_pos).ne'
    (by rw [hm, Real.sqrt_div hsq_pos.le])
    (by rw [hn, Real.sqrt_div hpr_pos.le]) a b

/-- Ramanujan's general parametric family for $A^3 + B^3 + C^3 = D^3$ over `ℝ`: for any real
solution of $p^3 + q^3 + r^3 = s^3$ with $r + p \neq 0$, setting
$m = (s + q)\sqrt{(s - q)/(r + p)}$ and $n = (r - p)\sqrt{(r + p)/(s - q)}$ yields a
two-parameter family of real solutions. -/
theorem ramanujan_general_parametric_cubes {p q r s m n : ℝ}
    (h : p ^ 3 + q ^ 3 + r ^ 3 = s ^ 3) (hpr : r + p ≠ 0)
    (hm : m = (s + q) * Real.sqrt ((s - q) / (r + p)))
    (hn : n = (r - p) * Real.sqrt ((r + p) / (s - q))) (a b : ℝ) :
    (p * a ^ 2 + m * a * b - r * b ^ 2) ^ 3 +
      (q * a ^ 2 - n * a * b + s * b ^ 2) ^ 3 +
      (r * a ^ 2 - m * a * b - p * b ^ 2) ^ 3 =
    (s * a ^ 2 - n * a * b + q * b ^ 2) ^ 3 := by
  rcases lt_or_gt_of_ne hpr with hneg | hpos
  · have h' : (-p) ^ 3 + (-q) ^ 3 + (-r) ^ 3 = (-s) ^ 3 := by linear_combination -h
    have hpr' : 0 < -r + -p := by linarith
    have hdiv1 : (-s - -q) / (-r + -p) = (s - q) / (r + p) := by
      have : -s - -q = -(s - q) := by ring
      have : -r + -p = -(r + p) := by ring
      rw [‹-s - -q = -(s - q)›, ‹-r + -p = -(r + p)›, neg_div_neg_eq]
    have hdiv2 : (-r + -p) / (-s - -q) = (r + p) / (s - q) := by
      have : -s - -q = -(s - q) := by ring
      have : -r + -p = -(r + p) := by ring
      rw [‹-s - -q = -(s - q)›, ‹-r + -p = -(r + p)›, neg_div_neg_eq]
    have hm' : -m = (-s + -q) * Real.sqrt ((-s - -q) / (-r + -p)) := by
      rw [hdiv1, hm]; ring
    have hn' : -n = (-r - -p) * Real.sqrt ((-r + -p) / (-s - -q)) := by
      rw [hdiv2, hn]; ring
    have hres := ramanujan_general_parametric_cubes_of_pos h' hpr' hm' hn' a b
    linear_combination -hres
  · exact ramanujan_general_parametric_cubes_of_pos h hpos hm hn a b

/-- Non-vacuity witness instantiating `ramanujan_general_parametric_cubes` at
$(p, q, r, s) = (3, 4, 5, 6)$ to recover Ramanujan's two-parameter cubic identity over `ℝ`. -/
theorem ramanujan_general_parametric_cubes_three_four_five_six (a b : ℝ) :
    (3 * a ^ 2 + 5 * a * b - 5 * b ^ 2) ^ 3 +
      (4 * a ^ 2 - 4 * a * b + 6 * b ^ 2) ^ 3 +
      (5 * a ^ 2 - 5 * a * b - 3 * b ^ 2) ^ 3 =
    (6 * a ^ 2 - 4 * a * b + 4 * b ^ 2) ^ 3 := by
  have hm : (5 : ℝ) = (6 + 4) * Real.sqrt ((6 - 4) / (5 + 3)) := by
    have hsq : Real.sqrt ((6 - 4 : ℝ) / (5 + 3)) = 1 / 2 := by
      rw [show ((6 - 4 : ℝ) / (5 + 3)) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  have hn : (4 : ℝ) = (5 - 3) * Real.sqrt ((5 + 3) / (6 - 4)) := by
    have hsq : Real.sqrt ((5 + 3 : ℝ) / (6 - 4)) = 2 := by
      rw [show ((5 + 3 : ℝ) / (6 - 4)) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  exact ramanujan_general_parametric_cubes
    (p := 3) (q := 4) (r := 5) (s := 6) (m := 5) (n := 4)
    (by norm_num) (by norm_num) hm hn a b

/-! ### Six-variable parametric identity and sign-coherence analysis -/

/-- Cleared-denominator polynomial identity generating a three-parameter family of solutions to
$A^3 + B^3 + C^3 + D^3 + E^3 = F^3$ from any solution $(p, q, r, s, t, u)$ over a commutative
ring. -/
theorem sum_five_cubes_parametric_poly {R : Type*} [CommRing R] {p q r s t u : R}
    (h : p ^ 3 + q ^ 3 + r ^ 3 + s ^ 3 + t ^ 3 = u ^ 3) (a b c : R) :
    (s * (p + s) * a ^ 2 - (q ^ 2 - t ^ 2) * a * b - (r ^ 2 - u ^ 2) * a * c +
        p * (q + t) * b ^ 2 + p * (r - u) * c ^ 2) ^ 3 +
      (q * (p + s) * a ^ 2 - (p ^ 2 - s ^ 2) * a * b + t * (q + t) * b ^ 2 -
        (r ^ 2 - u ^ 2) * b * c + q * (r - u) * c ^ 2) ^ 3 +
      (r * (p + s) * a ^ 2 - (p ^ 2 - s ^ 2) * a * c + r * (q + t) * b ^ 2 -
        (q ^ 2 - t ^ 2) * b * c - u * (r - u) * c ^ 2) ^ 3 +
      (p * (p + s) * a ^ 2 + (q ^ 2 - t ^ 2) * a * b + (r ^ 2 - u ^ 2) * a * c +
        s * (q + t) * b ^ 2 + s * (r - u) * c ^ 2) ^ 3 +
      (t * (p + s) * a ^ 2 + (p ^ 2 - s ^ 2) * a * b + q * (q + t) * b ^ 2 +
        (r ^ 2 - u ^ 2) * b * c + t * (r - u) * c ^ 2) ^ 3 =
    (u * (p + s) * a ^ 2 - (p ^ 2 - s ^ 2) * a * c + u * (q + t) * b ^ 2 -
      (q ^ 2 - t ^ 2) * b * c - r * (r - u) * c ^ 2) ^ 3 := by
  set den : R := a ^ 2 * (p + s) + b ^ 2 * (q + t) + c ^ 2 * (r - u)
  set num : R := -(a * (p ^ 2 - s ^ 2) + b * (q ^ 2 - t ^ 2) + c * (r ^ 2 - u ^ 2))
  have hA : s * (p + s) * a ^ 2 - (q ^ 2 - t ^ 2) * a * b - (r ^ 2 - u ^ 2) * a * c +
      p * (q + t) * b ^ 2 + p * (r - u) * c ^ 2 = a * num + p * den := by
    simp only [den, num]; ring
  have hB : q * (p + s) * a ^ 2 - (p ^ 2 - s ^ 2) * a * b + t * (q + t) * b ^ 2 -
      (r ^ 2 - u ^ 2) * b * c + q * (r - u) * c ^ 2 = b * num + q * den := by
    simp only [den, num]; ring
  have hC : r * (p + s) * a ^ 2 - (p ^ 2 - s ^ 2) * a * c + r * (q + t) * b ^ 2 -
      (q ^ 2 - t ^ 2) * b * c - u * (r - u) * c ^ 2 = c * num + r * den := by
    simp only [den, num]; ring
  have hD : p * (p + s) * a ^ 2 + (q ^ 2 - t ^ 2) * a * b + (r ^ 2 - u ^ 2) * a * c +
      s * (q + t) * b ^ 2 + s * (r - u) * c ^ 2 = -a * num + s * den := by
    simp only [den, num]; ring
  have hE : t * (p + s) * a ^ 2 + (p ^ 2 - s ^ 2) * a * b + q * (q + t) * b ^ 2 +
      (r ^ 2 - u ^ 2) * b * c + t * (r - u) * c ^ 2 = -b * num + t * den := by
    simp only [den, num]; ring
  have hF : u * (p + s) * a ^ 2 - (p ^ 2 - s ^ 2) * a * c + u * (q + t) * b ^ 2 -
      (q ^ 2 - t ^ 2) * b * c - r * (r - u) * c ^ 2 = c * num + u * den := by
    simp only [den, num]; ring
  rw [hA, hB, hC, hD, hE, hF]
  have hline :
      (a * num + p * den) ^ 3 + (b * num + q * den) ^ 3 + (c * num + r * den) ^ 3 +
        (-a * num + s * den) ^ 3 + (-b * num + t * den) ^ 3 - (c * num + u * den) ^ 3 =
      3 * num ^ 2 * den * (a ^ 2 * (p + s) + b ^ 2 * (q + t) + c ^ 2 * (r - u)) +
        3 * num * den ^ 2 * (a * (p ^ 2 - s ^ 2) + b * (q ^ 2 - t ^ 2) + c * (r ^ 2 - u ^ 2)) +
        den ^ 3 * (p ^ 3 + q ^ 3 + r ^ 3 + s ^ 3 + t ^ 3 - u ^ 3) := by
    ring
  have hzero :
      (a * num + p * den) ^ 3 + (b * num + q * den) ^ 3 + (c * num + r * den) ^ 3 +
        (-a * num + s * den) ^ 3 + (-b * num + t * den) ^ 3 - (c * num + u * den) ^ 3 = 0 := by
    rw [hline]
    have h1 : a ^ 2 * (p + s) + b ^ 2 * (q + t) + c ^ 2 * (r - u) = den := rfl
    have h2 : a * (p ^ 2 - s ^ 2) + b * (q ^ 2 - t ^ 2) + c * (r ^ 2 - u ^ 2) = -num := by
      simp only [num]; ring
    rw [h1, h2, h]
    ring
  exact sub_eq_zero.mp hzero

/-- Coherent square-root form of the six-variable cubic identity over any field `K`: given
$p^3 + q^3 + r^3 + s^3 + t^3 = u^3$ and nonzero $\sigma_1, \sigma_2, \sigma_3 \in K$ with
$\sigma_1^2 = p + s$, $\sigma_2^2 = q + t$, $\sigma_3^2 = r - u$, forming the six cross-term
coefficients from the coherent ratios $\sigma_i / \sigma_j$ yields a three-parameter family of
solutions to $A^3 + B^3 + C^3 + D^3 + E^3 = F^3$. -/
theorem sum_five_cubes_parametric_field {K : Type*} [Field K]
    {p q r s t u σ₁ σ₂ σ₃ g h' k l m n : K}
    (h : p ^ 3 + q ^ 3 + r ^ 3 + s ^ 3 + t ^ 3 = u ^ 3)
    (hσ₁ : σ₁ ^ 2 = p + s) (hσ₂ : σ₂ ^ 2 = q + t) (hσ₃ : σ₃ ^ 2 = r - u)
    (hσ₁_ne : σ₁ ≠ 0) (hσ₂_ne : σ₂ ≠ 0) (hσ₃_ne : σ₃ ≠ 0)
    (hg : g = (q - t) * (σ₂ / σ₁)) (hh : h' = (p - s) * (σ₁ / σ₃))
    (hk : k = (p - s) * (σ₁ / σ₂)) (hl : l = (q - t) * (σ₂ / σ₃))
    (hm : m = (r + u) * (σ₃ / σ₁)) (hn : n = (r + u) * (σ₃ / σ₂))
    (a b c : K) :
    (s * a ^ 2 + p * b ^ 2 + p * c ^ 2 - g * a * b - m * a * c) ^ 3 +
      (q * a ^ 2 + t * b ^ 2 + q * c ^ 2 - k * a * b - n * b * c) ^ 3 +
      (r * a ^ 2 + r * b ^ 2 - u * c ^ 2 - h' * a * c - l * b * c) ^ 3 +
      (p * a ^ 2 + s * b ^ 2 + s * c ^ 2 + m * a * c + g * a * b) ^ 3 +
      (t * a ^ 2 + q * b ^ 2 + t * c ^ 2 + k * a * b + n * b * c) ^ 3 =
    (u * a ^ 2 + u * b ^ 2 - r * c ^ 2 - h' * a * c - l * b * c) ^ 3 := by
  have hpoly := sum_five_cubes_parametric_poly h (a / σ₁) (b / σ₂) (c / σ₃)
  have hps2 : p ^ 2 - s ^ 2 = (p - s) * σ₁ ^ 2 := by rw [hσ₁]; ring
  have hqt2 : q ^ 2 - t ^ 2 = (q - t) * σ₂ ^ 2 := by rw [hσ₂]; ring
  have hru2 : r ^ 2 - u ^ 2 = (r + u) * σ₃ ^ 2 := by rw [hσ₃]; ring
  have hA : s * (p + s) * (a / σ₁) ^ 2 - (q ^ 2 - t ^ 2) * (a / σ₁) * (b / σ₂) -
      (r ^ 2 - u ^ 2) * (a / σ₁) * (c / σ₃) + p * (q + t) * (b / σ₂) ^ 2 +
      p * (r - u) * (c / σ₃) ^ 2 =
      s * a ^ 2 + p * b ^ 2 + p * c ^ 2 - g * a * b - m * a * c := by
    rw [hg, hm, hqt2, hru2, ← hσ₁, ← hσ₂, ← hσ₃]
    field_simp
    ring
  have hB : q * (p + s) * (a / σ₁) ^ 2 - (p ^ 2 - s ^ 2) * (a / σ₁) * (b / σ₂) +
      t * (q + t) * (b / σ₂) ^ 2 - (r ^ 2 - u ^ 2) * (b / σ₂) * (c / σ₃) +
      q * (r - u) * (c / σ₃) ^ 2 =
      q * a ^ 2 + t * b ^ 2 + q * c ^ 2 - k * a * b - n * b * c := by
    rw [hk, hn, hps2, hru2, ← hσ₁, ← hσ₂, ← hσ₃]
    field_simp
    ring
  have hC : r * (p + s) * (a / σ₁) ^ 2 - (p ^ 2 - s ^ 2) * (a / σ₁) * (c / σ₃) +
      r * (q + t) * (b / σ₂) ^ 2 - (q ^ 2 - t ^ 2) * (b / σ₂) * (c / σ₃) -
      u * (r - u) * (c / σ₃) ^ 2 =
      r * a ^ 2 + r * b ^ 2 - u * c ^ 2 - h' * a * c - l * b * c := by
    rw [hh, hl, hps2, hqt2, ← hσ₁, ← hσ₂, ← hσ₃]
    field_simp
    ring
  have hD : p * (p + s) * (a / σ₁) ^ 2 + (q ^ 2 - t ^ 2) * (a / σ₁) * (b / σ₂) +
      (r ^ 2 - u ^ 2) * (a / σ₁) * (c / σ₃) + s * (q + t) * (b / σ₂) ^ 2 +
      s * (r - u) * (c / σ₃) ^ 2 =
      p * a ^ 2 + s * b ^ 2 + s * c ^ 2 + m * a * c + g * a * b := by
    rw [hg, hm, hqt2, hru2, ← hσ₁, ← hσ₂, ← hσ₃]
    field_simp
    ring
  have hE : t * (p + s) * (a / σ₁) ^ 2 + (p ^ 2 - s ^ 2) * (a / σ₁) * (b / σ₂) +
      q * (q + t) * (b / σ₂) ^ 2 + (r ^ 2 - u ^ 2) * (b / σ₂) * (c / σ₃) +
      t * (r - u) * (c / σ₃) ^ 2 =
      t * a ^ 2 + q * b ^ 2 + t * c ^ 2 + k * a * b + n * b * c := by
    rw [hk, hn, hps2, hru2, ← hσ₁, ← hσ₂, ← hσ₃]
    field_simp
    ring
  have hF : u * (p + s) * (a / σ₁) ^ 2 - (p ^ 2 - s ^ 2) * (a / σ₁) * (c / σ₃) +
      u * (q + t) * (b / σ₂) ^ 2 - (q ^ 2 - t ^ 2) * (b / σ₂) * (c / σ₃) -
      r * (r - u) * (c / σ₃) ^ 2 =
      u * a ^ 2 + u * b ^ 2 - r * c ^ 2 - h' * a * c - l * b * c := by
    rw [hh, hl, hps2, hqt2, ← hσ₁, ← hσ₂, ← hσ₃]
    field_simp
    ring
  rw [hA, hB, hC, hD, hE, hF] at hpoly
  exact hpoly

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = z := by
  rw [one_div]
  exact Complex.cpow_ofNat_inv_pow z 2

private lemma cpow_half_ne_zero {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h0
  have := cpow_half_sq z
  rw [h0, zero_pow two_ne_zero] at this
  exact hz this.symm

/-- Complex specialization of the six-variable cubic identity using the coherent principal square
roots $\sigma_1 = (p + s)^{1/2}$, $\sigma_2 = (q + t)^{1/2}$, and $\sigma_3 = (r - u)^{1/2}$
under the sole non-vanishing hypotheses $p + s \neq 0$, $q + t \neq 0$, and $r - u \neq 0$. -/
theorem sum_five_cubes_parametric_complex {p q r s t u g h' k l m n : ℂ}
    (h : p ^ 3 + q ^ 3 + r ^ 3 + s ^ 3 + t ^ 3 = u ^ 3)
    (hps : p + s ≠ 0) (hqt : q + t ≠ 0) (hru : r - u ≠ 0)
    (hg : g = (q - t) * ((q + t) ^ (1 / 2 : ℂ) / (p + s) ^ (1 / 2 : ℂ)))
    (hh : h' = (p - s) * ((p + s) ^ (1 / 2 : ℂ) / (r - u) ^ (1 / 2 : ℂ)))
    (hk : k = (p - s) * ((p + s) ^ (1 / 2 : ℂ) / (q + t) ^ (1 / 2 : ℂ)))
    (hl : l = (q - t) * ((q + t) ^ (1 / 2 : ℂ) / (r - u) ^ (1 / 2 : ℂ)))
    (hm : m = (r + u) * ((r - u) ^ (1 / 2 : ℂ) / (p + s) ^ (1 / 2 : ℂ)))
    (hn : n = (r + u) * ((r - u) ^ (1 / 2 : ℂ) / (q + t) ^ (1 / 2 : ℂ)))
    (a b c : ℂ) :
    (s * a ^ 2 + p * b ^ 2 + p * c ^ 2 - g * a * b - m * a * c) ^ 3 +
      (q * a ^ 2 + t * b ^ 2 + q * c ^ 2 - k * a * b - n * b * c) ^ 3 +
      (r * a ^ 2 + r * b ^ 2 - u * c ^ 2 - h' * a * c - l * b * c) ^ 3 +
      (p * a ^ 2 + s * b ^ 2 + s * c ^ 2 + m * a * c + g * a * b) ^ 3 +
      (t * a ^ 2 + q * b ^ 2 + t * c ^ 2 + k * a * b + n * b * c) ^ 3 =
    (u * a ^ 2 + u * b ^ 2 - r * c ^ 2 - h' * a * c - l * b * c) ^ 3 :=
  sum_five_cubes_parametric_field
    (σ₁ := (p + s) ^ (1 / 2 : ℂ)) (σ₂ := (q + t) ^ (1 / 2 : ℂ)) (σ₃ := (r - u) ^ (1 / 2 : ℂ))
    h (cpow_half_sq _) (cpow_half_sq _) (cpow_half_sq _)
    (cpow_half_ne_zero hps) (cpow_half_ne_zero hqt) (cpow_half_ne_zero hru)
    hg hh hk hl hm hn a b c

private lemma sq_cpow_half {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) ^ (2 : ℕ)) ^ (1 / 2 : ℂ) = (r : ℂ) := by
  rw [one_div]
  exact Complex.sq_cpow_two_inv (by simpa using hr)

private lemma neg_sq_cpow_half {r : ℝ} (hr : 0 ≤ r) :
    (-((r : ℂ) ^ (2 : ℕ))) ^ (1 / 2 : ℂ) = (r : ℂ) * Complex.I := by
  have hsq : ((r : ℂ) * Complex.I) ^ (2 : ℕ) = -((r : ℂ) ^ (2 : ℕ)) := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [← hsq, one_div]
  exact Complex.pow_cpow_ofNat_inv (n := 2)
    (Complex.neg_pi_div_two_lt_arg_iff.mpr (.inr (by simpa using hr)))
    (Complex.arg_le_pi_div_two_iff.mpr (.inl (by simp)))

/-- Explicit complex non-vacuity witness instantiating `sum_five_cubes_parametric_complex` at
$(p, q, r, s, t, u) = (3, 4, 8, 1, 5, 9)$, where $\sigma_1 = 2$, $\sigma_2 = 3$, and
$\sigma_3 = i$. -/
theorem sum_five_cubes_parametric_witness (a b c : ℂ) :
    (a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 + (3 / 2 : ℂ) * a * b -
        (17 / 2 : ℂ) * Complex.I * a * c) ^ 3 +
      (4 * a ^ 2 + 5 * b ^ 2 + 4 * c ^ 2 - (4 / 3 : ℂ) * a * b -
        (17 / 3 : ℂ) * Complex.I * b * c) ^ 3 +
      (8 * a ^ 2 + 8 * b ^ 2 - 9 * c ^ 2 + 4 * Complex.I * a * c -
        3 * Complex.I * b * c) ^ 3 +
      (3 * a ^ 2 + b ^ 2 + c ^ 2 + (17 / 2 : ℂ) * Complex.I * a * c -
        (3 / 2 : ℂ) * a * b) ^ 3 +
      (5 * a ^ 2 + 4 * b ^ 2 + 5 * c ^ 2 + (4 / 3 : ℂ) * a * b +
        (17 / 3 : ℂ) * Complex.I * b * c) ^ 3 =
    (9 * a ^ 2 + 9 * b ^ 2 - 8 * c ^ 2 + 4 * Complex.I * a * c -
      3 * Complex.I * b * c) ^ 3 := by
  have h4 : (3 + 1 : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    rw [show (3 + 1 : ℂ) = ((2 : ℝ) : ℂ) ^ (2 : ℕ) by norm_num]
    simpa using sq_cpow_half (r := 2) (by norm_num)
  have h9 : (4 + 5 : ℂ) ^ (1 / 2 : ℂ) = 3 := by
    rw [show (4 + 5 : ℂ) = ((3 : ℝ) : ℂ) ^ (2 : ℕ) by norm_num]
    simpa using sq_cpow_half (r := 3) (by norm_num)
  have hm1 : (8 - 9 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
    rw [show (8 - 9 : ℂ) = -(((1 : ℝ) : ℂ) ^ (2 : ℕ)) by norm_num]
    simpa using neg_sq_cpow_half (r := 1) (by norm_num)
  have hres := sum_five_cubes_parametric_complex
    (p := 3) (q := 4) (r := 8) (s := 1) (t := 5) (u := 9)
    (g := -3 / 2) (h' := -4 * Complex.I) (k := 4 / 3) (l := 3 * Complex.I)
    (m := (17 / 2) * Complex.I) (n := (17 / 3) * Complex.I)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [h4, h9]; ring)
    (by rw [h4, hm1]; field_simp; rw [Complex.I_sq]; ring)
    (by rw [h4, h9]; ring)
    (by rw [h9, hm1]; field_simp; rw [Complex.I_sq]; ring)
    (by rw [h4, hm1]; ring)
    (by rw [h9, hm1]; ring)
    a b c
  convert hres using 1 <;> ring

/-- Over `ℝ`, whenever $p^3 + q^3 + r^3 + s^3 + t^3 = u^3$ with $p + s \neq 0$, $q + t \neq 0$,
and $r - u \neq 0$, the ratios $(q + t) / (p + s)$ and $(p + s) / (r - u)$ cannot both be
positive; consequently not all six radicands in the six-variable square-root formula can be
simultaneously positive over `ℝ`. -/
theorem not_all_pos_ratios_of_sum_five_cubes_eq_real {p q r s t u : ℝ}
    (h : p ^ 3 + q ^ 3 + r ^ 3 + s ^ 3 + t ^ 3 = u ^ 3)
    (hps : p + s ≠ 0) (hqt : q + t ≠ 0) (hru : r - u ≠ 0) :
    ¬ (0 < (q + t) / (p + s) ∧ 0 < (p + s) / (r - u)) := by
  rintro ⟨h1, h2⟩
  have hsum : (p + s) * (p ^ 2 - p * s + s ^ 2) + (q + t) * (q ^ 2 - q * t + t ^ 2) +
      (r - u) * (r ^ 2 + r * u + u ^ 2) = 0 := by
    linear_combination h
  have hq1 : 0 < p ^ 2 - p * s + s ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hps, sq_nonneg (p - s)]
  have hq2 : 0 < q ^ 2 - q * t + t ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hqt, sq_nonneg (q - t)]
  have hq3 : 0 < r ^ 2 + r * u + u ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hru, sq_nonneg (r + u)]
  rcases lt_or_gt_of_ne hps with hneg | hpos
  · have hqt_neg : q + t < 0 := by
      have := mul_neg_of_pos_of_neg h1 hneg
      rwa [div_mul_cancel₀ _ hps] at this
    have hru_neg : r - u < 0 := by
      rcases lt_or_gt_of_ne hru with hlt | hgt
      · exact hlt
      · exfalso
        have := div_neg_of_neg_of_pos hneg hgt
        linarith
    nlinarith
  · have hqt_pos : 0 < q + t := by
      have := mul_pos h1 hpos
      rwa [div_mul_cancel₀ _ hps] at this
    have hru_pos : 0 < r - u := by
      rcases lt_or_gt_of_ne hru with hlt | hgt
      · exfalso
        have := div_neg_of_pos_of_neg hpos hlt
        linarith
      · exact hgt
    nlinarith

/-- Branch-independent counterexample over `ℂ` showing that for every square-root function
`sq : ℂ → ℂ` satisfying `∀ z, sq z ^ 2 = z`, evaluating the six square-root ratios at the
distinct nonzero integers $(p, q, r, s, t, u) = (-6, 5, 3, -1, 1, -4)$ (with $r > u$ and
nonzero denominators $p + s = -7$, $q + t = 6$, $r - u = 7$) and $(a, b, c) = (1, 0, 2)$
violates the five-cube identity. -/
theorem sum_five_cubes_any_sqrt_fn_counterexample (sq : ℂ → ℂ)
    (hsq : ∀ z : ℂ, sq z ^ 2 = z) :
    let p : ℂ := -6
    let q : ℂ := 5
    let r : ℂ := 3
    let s : ℂ := -1
    let t : ℂ := 1
    let u : ℂ := -4
    let g : ℂ := (q - t) * sq ((q + t) / (p + s))
    let h' : ℂ := (p - s) * sq ((p + s) / (r - u))
    let k : ℂ := (p - s) * sq ((p + s) / (q + t))
    let l : ℂ := (q - t) * sq ((q + t) / (r - u))
    let m : ℂ := (r + u) * sq ((r - u) / (p + s))
    let n : ℂ := (r + u) * sq ((r - u) / (q + t))
    let a : ℂ := 1
    let b : ℂ := 0
    let c : ℂ := 2
    p ^ 3 + q ^ 3 + r ^ 3 + s ^ 3 + t ^ 3 = u ^ 3 ∧
      p + s ≠ 0 ∧ q + t ≠ 0 ∧ r - u ≠ 0 ∧
      (s * a ^ 2 + p * b ^ 2 + p * c ^ 2 - g * a * b - m * a * c) ^ 3 +
        (q * a ^ 2 + t * b ^ 2 + q * c ^ 2 - k * a * b - n * b * c) ^ 3 +
        (r * a ^ 2 + r * b ^ 2 - u * c ^ 2 - h' * a * c - l * b * c) ^ 3 +
        (p * a ^ 2 + s * b ^ 2 + s * c ^ 2 + m * a * c + g * a * b) ^ 3 +
        (t * a ^ 2 + q * b ^ 2 + t * c ^ 2 + k * a * b + n * b * c) ^ 3 ≠
      (u * a ^ 2 + u * b ^ 2 - r * c ^ 2 - h' * a * c - l * b * c) ^ 3 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [mul_zero, zero_mul, sub_zero, add_zero, ne_eq]
  have harg1 : (-6 + -1 : ℂ) / (3 - -4) = -1 := by norm_num
  have harg2 : (3 - -4 : ℂ) / (-6 + -1) = -1 := by norm_num
  rw [harg1, harg2]
  set ι : ℂ := sq (-1)
  have hι2 : ι ^ 2 = -1 := hsq (-1)
  have hι_ne : ι ≠ 0 := by
    intro h0
    rw [h0] at hι2
    norm_num at hι2
  have hdiff :
      ((-1) * 1 ^ 2 + (-6) * 0 ^ 2 + (-6) * 2 ^ 2 - (3 + -4) * ι * 1 * 2) ^ 3 +
        (5 * 1 ^ 2 + 1 * 0 ^ 2 + 5 * 2 ^ 2) ^ 3 +
        (3 * 1 ^ 2 + 3 * 0 ^ 2 - (-4) * 2 ^ 2 - (-6 - -1) * ι * 1 * 2) ^ 3 +
        ((-6) * 1 ^ 2 + (-1) * 0 ^ 2 + (-1) * 2 ^ 2 + (3 + -4) * ι * 1 * 2) ^ 3 +
        (1 * 1 ^ 2 + 5 * 0 ^ 2 + 1 * 2 ^ 2) ^ 3 -
      ((-4) * 1 ^ 2 + (-4) * 0 ^ 2 - 3 * 2 ^ 2 - (-6 - -1) * ι * 1 * 2) ^ 3 = 6300 * ι := by
    linear_combination 10080 * hι2
  intro heq
  have hzero : 6300 * ι = 0 := by
    rw [← hdiff, heq, sub_self]
  exact mul_ne_zero (by norm_num) hι_ne hzero

/-- Counterexample over `ℂ` showing that at $(p, q, r, s, t, u) = (3, 4, 8, 1, 5, 9)$ and
parameters $(a, b, c) = (2, 3, 5)$, evaluating each of the six ratio square roots independently
using the principal complex square root `(·) ^ (1 / 2 : ℂ)` fails because sign coherence between
reciprocal negative-real ratios is broken. -/
theorem sum_five_cubes_complex_ratio_cpow_counterexample :
    let p : ℂ := 3
    let q : ℂ := 4
    let r : ℂ := 8
    let s : ℂ := 1
    let t : ℂ := 5
    let u : ℂ := 9
    let g : ℂ := (q - t) * ((q + t) / (p + s)) ^ (1 / 2 : ℂ)
    let h' : ℂ := (p - s) * ((p + s) / (r - u)) ^ (1 / 2 : ℂ)
    let k : ℂ := (p - s) * ((p + s) / (q + t)) ^ (1 / 2 : ℂ)
    let l : ℂ := (q - t) * ((q + t) / (r - u)) ^ (1 / 2 : ℂ)
    let m : ℂ := (r + u) * ((r - u) / (p + s)) ^ (1 / 2 : ℂ)
    let n : ℂ := (r + u) * ((r - u) / (q + t)) ^ (1 / 2 : ℂ)
    let a : ℂ := 2
    let b : ℂ := 3
    let c : ℂ := 5
    p ^ 3 + q ^ 3 + r ^ 3 + s ^ 3 + t ^ 3 = u ^ 3 ∧
      p + s ≠ 0 ∧ q + t ≠ 0 ∧ r - u ≠ 0 ∧
      (s * a ^ 2 + p * b ^ 2 + p * c ^ 2 - g * a * b - m * a * c) ^ 3 +
        (q * a ^ 2 + t * b ^ 2 + q * c ^ 2 - k * a * b - n * b * c) ^ 3 +
        (r * a ^ 2 + r * b ^ 2 - u * c ^ 2 - h' * a * c - l * b * c) ^ 3 +
        (p * a ^ 2 + s * b ^ 2 + s * c ^ 2 + m * a * c + g * a * b) ^ 3 +
        (t * a ^ 2 + q * b ^ 2 + t * c ^ 2 + k * a * b + n * b * c) ^ 3 ≠
      (u * a ^ 2 + u * b ^ 2 - r * c ^ 2 - h' * a * c - l * b * c) ^ 3 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hr1 : ((4 + 5 : ℂ) / (3 + 1)) ^ (1 / 2 : ℂ) = 3 / 2 := by
    rw [show ((4 + 5 : ℂ) / (3 + 1)) = ((3 / 2 : ℝ) : ℂ) ^ (2 : ℕ) by norm_num]
    simpa using sq_cpow_half (r := 3 / 2) (by norm_num)
  have hr2 : ((3 + 1 : ℂ) / (8 - 9)) ^ (1 / 2 : ℂ) = 2 * Complex.I := by
    rw [show ((3 + 1 : ℂ) / (8 - 9)) = -(((2 : ℝ) : ℂ) ^ (2 : ℕ)) by norm_num]
    simpa using neg_sq_cpow_half (r := 2) (by norm_num)
  have hr3 : ((3 + 1 : ℂ) / (4 + 5)) ^ (1 / 2 : ℂ) = 2 / 3 := by
    rw [show ((3 + 1 : ℂ) / (4 + 5)) = ((2 / 3 : ℝ) : ℂ) ^ (2 : ℕ) by norm_num]
    simpa using sq_cpow_half (r := 2 / 3) (by norm_num)
  have hr4 : ((4 + 5 : ℂ) / (8 - 9)) ^ (1 / 2 : ℂ) = 3 * Complex.I := by
    rw [show ((4 + 5 : ℂ) / (8 - 9)) = -(((3 : ℝ) : ℂ) ^ (2 : ℕ)) by norm_num]
    simpa using neg_sq_cpow_half (r := 3) (by norm_num)
  have hr5 : ((8 - 9 : ℂ) / (3 + 1)) ^ (1 / 2 : ℂ) = (1 / 2 : ℂ) * Complex.I := by
    rw [show ((8 - 9 : ℂ) / (3 + 1)) = -(((1 / 2 : ℝ) : ℂ) ^ (2 : ℕ)) by norm_num]
    simpa using neg_sq_cpow_half (r := 1 / 2) (by norm_num)
  have hr6 : ((8 - 9 : ℂ) / (4 + 5)) ^ (1 / 2 : ℂ) = (1 / 3 : ℂ) * Complex.I := by
    rw [show ((8 - 9 : ℂ) / (4 + 5)) = -(((1 / 3 : ℝ) : ℂ) ^ (2 : ℕ)) by norm_num]
    simpa using neg_sq_cpow_half (r := 1 / 3) (by norm_num)
  rw [hr1, hr2, hr3, hr4, hr5, hr6]
  intro heq
  have him := congr_arg Complex.im heq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have h1 : ((1 * 2 ^ 2 + 3 * 3 ^ 2 + 3 * 5 ^ 2 - (4 - 5) * (3 / 2) * 2 * 3 -
        (8 + 9) * ((1 / 2 : ℂ) * Complex.I) * 2 * 5) ^ 3 +
      (4 * 2 ^ 2 + 5 * 3 ^ 2 + 4 * 5 ^ 2 - (3 - 1) * (2 / 3) * 2 * 3 -
        (8 + 9) * ((1 / 3 : ℂ) * Complex.I) * 3 * 5) ^ 3 +
      (8 * 2 ^ 2 + 8 * 3 ^ 2 - 9 * 5 ^ 2 - (3 - 1) * (2 * Complex.I) * 2 * 5 -
        (4 - 5) * (3 * Complex.I) * 3 * 5) ^ 3 +
      (3 * 2 ^ 2 + 1 * 3 ^ 2 + 1 * 5 ^ 2 + (8 + 9) * ((1 / 2 : ℂ) * Complex.I) * 2 * 5 +
        (4 - 5) * (3 / 2) * 2 * 3) ^ 3 +
      (5 * 2 ^ 2 + 4 * 3 ^ 2 + 5 * 5 ^ 2 + (3 - 1) * (2 / 3) * 2 * 3 +
        (8 + 9) * ((1 / 3 : ℂ) * Complex.I) * 3 * 5) ^ 3 : ℂ) =
      (-565562 : ℂ) + 335770 * Complex.I := by
    ring_nf
    rw [Complex.I_sq, hI3]
    ring
  have h2 : ((9 * 2 ^ 2 + 9 * 3 ^ 2 - 8 * 5 ^ 2 - (3 - 1) * (2 * Complex.I) * 2 * 5 -
      (4 - 5) * (3 * Complex.I) * 3 * 5) ^ 3 : ℂ) = (-565562 : ℂ) + 103210 * Complex.I := by
    ring_nf
    rw [Complex.I_sq, hI3]
    ring
  rw [h1, h2] at him
  norm_num at him

end Papers.arxiv_2309_00427

end
