module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaurav Bhatnagar, Archna Kumari, and Michael J. Schlosser, "An esoteric identity with many
parameters and other elliptic extensions of elementary identities", arXiv:2310.20219 (v1),
https://arxiv.org/abs/2310.20219. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.EllipticHypergeometric.EllipticNumber

/-!
# Hypergeometric, $a;q$-, and $q$-Specializations of the Esoteric Identity

This module formalizes in Lean 4 under standard Lean axioms the rational ($q = 1$), $a;q$-, and
$q$-specializations of the multi-parameter esoteric identity from Sections 1 and 4 of Gaurav
Bhatnagar, Archna Kumari, and Michael J. Schlosser, *"An esoteric identity with many parameters and
other elliptic extensions of elementary identities"* (`arXiv:2310.20219v1`):

1. **Hypergeometric / $q = 1$ rational specialization and sum of cubes**:
   cleared-denominator polynomial form over arbitrary commutative rings, rational form over fields
   of characteristic $\ne 2$, and specialization at $c = d = 0$, $g = h = 1$ to
   $\sum_{k=0}^n k^3 = \bigl(\frac{n(n+1)}{2}\bigr)^2$.
2. **Section 4 special cases ($a;q$-analogue, $q$-analogue, and elementary $q$-sums)**:
   the $a;q$-analogue ($p = 0$, $b \to 0$), the general four-parameter $q$-analogue ($a \to 0$),
   the $q$-analogue $\sum_{k=1}^n q^{n-k} \frac{[2k]_q}{[2]_q} = \binom{n+1}{2}_q$ of the sum of
   the first $n$ positive integers ($c = d = g = 1$, $h = 0$), and the $q$-analogue
   $\sum_{k=1}^n q^{n^2-k^2+n-k} \frac{[2k^2]_q [2k]_q}{[2]_q^2} =
   \bigl(\frac{[n(n+1)]_q}{[2]_q}\bigr)^2$ of the sum of the first $n$ cubes
   ($c = d = g = h = 1$).
3. **Concrete joint intended-domain witnesses**:
   non-degenerate witnesses for the $a;q$-analogue at $a = 1/5$, $q = 1/3$, $n = 2$ and for the
   $q$-analogue at $q = 1/3$.

## Main declarations

* `Papers.arxiv_2310_20219.esoteric_polynomial_identity`,
  `Papers.arxiv_2310_20219.esoteric_rational_identity`,
  `Papers.arxiv_2310_20219.sum_cubes_formula`,
  `Papers.arxiv_2310_20219.sum_cubes_nat`: hypergeometric ($q = 1$) rational identity and sum of
  cubes.
* `Papers.arxiv_2310_20219.esoteric_aq_telescope_step`,
  `Papers.arxiv_2310_20219.esoteric_aq_identity`: $a;q$-analogue ($p = 0$, $b \to 0$).
* `Papers.arxiv_2310_20219.esoteric_q_identity_unnormalized`,
  `Papers.arxiv_2310_20219.esoteric_q_identity`: four-parameter $q$-analogue ($a \to 0$).
* `Papers.arxiv_2310_20219.q_sum_integers_double_index`,
  `Papers.arxiv_2310_20219.q_sum_cubes_esoteric`: elementary $q$-sum specializations.
* `Papers.arxiv_2310_20219.esoteric_aq_identity_witness`,
  `Papers.arxiv_2310_20219.esoteric_q_identity_witness`: concrete non-vacuity witnesses.

## Source correspondence

* Section 1:
  * Hypergeometric ($q = 1$) version and sum of cubes: `esoteric_polynomial_identity`,
    `esoteric_rational_identity`, `sum_cubes_formula`, `sum_cubes_nat`.
  * `\label{spc-4(i)}` and `\label{spc-4(ii)}`: `q_sum_integers_double_index`,
    `q_sum_cubes_esoteric`.
* Section 4:
  * `\label{spc-1}` ($a;q$-analogue): `esoteric_aq_telescope_step`, `esoteric_aq_identity`.
  * `\label{spc-2}` ($q$-analogue): `esoteric_q_identity_unnormalized`, `esoteric_q_identity`.
  * Special cases 3(a) and 3(b): `q_sum_integers_double_index`, `q_sum_cubes_esoteric`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_20219

open PaperLib.EllipticHypergeometric

/-! ### Hypergeometric ($q = 1$) rational identity and sum of the first $n$ cubes -/

section HypergeometricAndCubes

/-- Cleared-denominator polynomial form of the hypergeometric ($q = 1$) esoteric identity over any
commutative ring `R`. -/
theorem esoteric_polynomial_identity {R : Type*} [CommRing R] (c d g h : R) (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1),
        (g * (k : R) + c) * (h * (k : R) + d) * (2 * g * h * (k : R) + c * h + d * g) =
      (g * (n : R) + c) * (h * (n : R) + h + d) * (g * (n : R) + g + c) * (h * (n : R) + d) -
        c * d * (d - h) * (c - g) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- **Hypergeometric ($q = 1$) rational version** of the esoteric identity over any field `K` of
characteristic $\ne 2$ with $c \ne 0$, $d \ne 0$, and $c h + d g \ne 0$. -/
theorem esoteric_rational_identity {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {c d g h : K}
    (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c * h + d * g ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((g * (k : K) + c) * (h * (k : K) + d) * (2 * g * h * (k : K) + c * h + d * g)) /
          (c * d * (c * h + d * g)) =
      ((g * (n : K) + c) * (h * (n : K) + h + d) * (g * (n : K) + g + c) * (h * (n : K) + d)) /
          (2 * c * d * (c * h + d * g)) -
        ((d - h) * (c - g)) / (2 * (c * h + d * g)) := by
  have hpoly := esoteric_polynomial_identity c d g h n
  have hcd' : c * h + g * d ≠ 0 := by rwa [mul_comm g d]
  rw [← Finset.sum_div]
  set S := ∑ k ∈ Finset.range (n + 1),
    (g * (k : K) + c) * (h * (k : K) + d) * (2 * g * h * (k : K) + c * h + d * g)
  field_simp [h2, hc, hd, hcd, hcd']
  linear_combination hpoly

/-- **Sum of the first $n$ cubes** over any field `K` of characteristic $\ne 2$, obtained by
specializing `esoteric_polynomial_identity` at $c = 0$, $d = 0$, $g = 1$, $h = 1$. -/
theorem sum_cubes_formula {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : K) ^ 3 = ((n : K) * ((n : K) + 1) / 2) ^ 2 := by
  have h0 := esoteric_polynomial_identity (0 : K) 0 1 1 n
  have hsum : (2 : K) * ∑ k ∈ Finset.range (n + 1),
        ((1 : K) * (k : K) + 0) * (1 * (k : K) + 0) *
          (2 * 1 * 1 * (k : K) + 0 * 1 + 0 * 1) =
      4 * ∑ k ∈ Finset.range (n + 1), (k : K) ^ 3 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum] at h0
  field_simp [h2]
  linear_combination h0

/-- Natural-number form $4 \sum_{k=0}^n k^3 = (n(n+1))^2$ of the sum of cubes. -/
theorem sum_cubes_nat (n : ℕ) :
    4 * ∑ k ∈ Finset.range (n + 1), k ^ 3 = (n * (n + 1)) ^ 2 := by
  have h := sum_cubes_formula (K := ℚ) (by norm_num) n
  have hrat : (4 : ℚ) * ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ 3 = ((n : ℚ) * (n + 1)) ^ 2 := by
    rw [h]; ring
  exact_mod_cast hrat

end HypergeometricAndCubes

/-! ### Section 4 special cases: $a;q$-analogue, $q$-analogue, and elementary $q$-sums -/

section SpecialCases

private lemma cpow_ne_zero_sp {q : ℂ} (hq : q ≠ 0) (z : ℂ) : q ^ z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl hq)

private lemma mul_cpow_eq_sp {a q : ℂ} (hq : q ≠ 0) {u v w : ℂ} (h : u + v = w) :
    a * q ^ u * q ^ v = a * q ^ w := by
  rw [mul_assoc, ← Complex.cpow_add u v hq, h]

private lemma mul_cpow_one_eq_sp {a q : ℂ} (hq : q ≠ 0) {u w : ℂ} (h : u + 1 = w) :
    a * q ^ u * q = a * q ^ w := by
  rw [mul_assoc, ← h, Complex.cpow_add u 1 hq, Complex.cpow_one]

private lemma prod_ratio_shift_Icc_sp {K : Type*} [Field K] (Z Y Z1 : ℕ → K) (n : ℕ)
    (hY : ∀ j, Y (j + 1) = Z1 j) :
    Z n * (∏ j ∈ Finset.range n, Z j / Z1 j) =
      Z 0 * ∏ j ∈ Finset.Icc 1 n, Z j / Y j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (Nat.succ_pos n), ← hY n]
    calc
      Z (n + 1) * ((∏ j ∈ Finset.range n, Z j / Z1 j) * (Z n / Y (n + 1)))
        = (Z n * ∏ j ∈ Finset.range n, Z j / Z1 j) * (Z (n + 1) / Y (n + 1)) := by ring
      _ = (Z 0 * ∏ j ∈ Finset.Icc 1 n, Z j / Y j) * (Z (n + 1) / Y (n + 1)) := by rw [ih]
      _ = _ := by ring

private lemma prod_inv_shift_Icc_sp {K : Type*} [Field K] (W W1 : ℕ → K) (n : ℕ)
    (hW : ∀ j, W (j + 1) = W1 j) :
    ∏ j ∈ Finset.range n, (W1 j)⁻¹ = ∏ j ∈ Finset.Icc 1 n, (W j)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, hW n]

private lemma aq_abstract_telescoping {K : Type*} [Field K]
    (X0 x0 Z Y Z1 W W1 t : ℕ → K) (t0 x0_z Z_z Y_z W_z : K) (n : ℕ)
    (ht0 : t0 ≠ 0)
    (hx_shift : ∀ j, x0 (j + 1) = X0 j)
    (hY_shift : ∀ j, Y (j + 1) = Z1 j)
    (hW_shift : ∀ j, W (j + 1) = W1 j)
    (hx0 : x0 0 = x0_z) (hZ0 : Z 0 = Z_z) (hY0 : Y 0 = Y_z) (hW0 : W 0 = W_z)
    (hden_Y : ∀ j ∈ Finset.Icc 1 n, Y j ≠ 0)
    (hden_W : ∀ j ∈ Finset.Icc 1 n, W j ≠ 0)
    (hstep : ∀ k ≤ n, X0 k * Z k - x0 k * Y k * W k = t k) :
    ∑ k ∈ Finset.range (n + 1),
        (t k / t0 * (∏ j ∈ Finset.range k, Z j / Z1 j) *
          (∏ j ∈ Finset.range k, (W1 j)⁻¹)) =
      (X0 n * Z_z) / t0 * (∏ j ∈ Finset.Icc 1 n, Z j / Y j) *
          (∏ j ∈ Finset.Icc 1 n, (W j)⁻¹) -
        (x0_z * Y_z) / t0 * W_z := by
  let Q : ℕ → K := fun k ↦
    (∏ j ∈ Finset.range k, Z j / Z1 j) * (∏ j ∈ Finset.range k, (W1 j)⁻¹)
  let U : ℕ → K := fun k ↦ X0 k * Z k * Q k
  let V : ℕ → K := fun k ↦ x0 k * Y k * W k * Q k
  let T : ℕ → K := fun k ↦ t k * Q k
  have hT : ∀ k ≤ n, T k = U k - V k := fun k hk ↦ by
    dsimp only [T, U, V]; rw [← sub_mul, hstep k hk]
  have hV_shift : ∀ k < n, V (k + 1) = U k := fun k hk ↦ by
    have hk_mem : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    have hY_ne : Z1 k ≠ 0 := hY_shift k ▸ hden_Y (k + 1) hk_mem
    have hW_ne : W1 k ≠ 0 := hW_shift k ▸ hden_W (k + 1) hk_mem
    dsimp only [U, V, Q]
    rw [hx_shift k, hY_shift k, hW_shift k, Finset.prod_range_succ, Finset.prod_range_succ]
    field_simp [hY_ne, hW_ne]
  have htel := euler_telescoping_shift U V T n hT hV_shift
  have hUn : U n = X0 n * Z_z * (∏ j ∈ Finset.Icc 1 n, Z j / Y j) *
      (∏ j ∈ Finset.Icc 1 n, (W j)⁻¹) := by
    dsimp only [U, Q]
    rw [show X0 n * Z n * ((∏ j ∈ Finset.range n, Z j / Z1 j) *
        (∏ j ∈ Finset.range n, (W1 j)⁻¹)) =
      X0 n * (Z n * ∏ j ∈ Finset.range n, Z j / Z1 j) *
        (∏ j ∈ Finset.range n, (W1 j)⁻¹) by ring,
      prod_ratio_shift_Icc_sp Z Y Z1 n hY_shift, prod_inv_shift_Icc_sp W W1 n hW_shift, hZ0]
    ring
  have hV0 : V 0 = x0_z * Y_z * W_z := by
    dsimp only [V, Q]; simp [hx0, hY0, hW0]
  have hdiv : ∑ k ∈ Finset.range (n + 1),
      (t k / t0 * (∏ j ∈ Finset.range k, Z j / Z1 j) *
        (∏ j ∈ Finset.range k, (W1 j)⁻¹)) =
      t0⁻¹ * ∑ k ∈ Finset.range (n + 1), T k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [T, Q]; ring
  rw [hdiv, htel, hUn, hV0]
  field_simp [ht0]

/-- Single-step telescoping identity for the $a;q$-analogue ($p = 0$, $b \to 0$). -/
theorem esoteric_aq_telescope_step {a q : ℂ} (hq : q ≠ 0) (c d g h k : ℂ)
    (h1 : 1 - a * q ^ (2 * (g * k + c) * (h * k + h + d) + 1) ≠ 0) :
    aqNumber a q ((g * k + c) * (h * k + h + d)) *
        aqNumber (a * q ^ (2 * (g * k - g + c) * (h * k + d))) q
          ((g * k + g + c) * (h * k + d)) -
      aqNumber a q ((g * k - g + c) * (h * k + d)) *
        aqNumber (a * q ^ (2 * (g * k + c) * (h * k + h + d))) q
          ((g * k + c) * (h * k - h + d)) *
        aqWeight (a * q ^ (2 * (g * k - g + c) * (h * k + d))) q
          (2 * g * h * k + c * h + d * g) =
      aqNumber a q (2 * (g * k + c) * (h * k + d)) *
        aqNumber (a * q ^ (2 * (g * k - g + c) * (h * k + d))) q
          (2 * g * h * k + c * h + d * g) := by
  set x := (g * k - g + c) * (h * k + d)
  set X := (g * k + c) * (h * k + h + d)
  set Y := (g * k + c) * (h * k - h + d)
  set Z := (g * k + g + c) * (h * k + d)
  set r := 2 * g * h * k + c * h + d * g
  set S := 2 * (g * k + c) * (h * k + d)
  have h2x : 2 * (g * k - g + c) * (h * k + d) = 2 * x := by dsimp only [x]; ring
  have h2X : 2 * (g * k + c) * (h * k + h + d) = 2 * X := by dsimp only [X]; ring
  rw [h2X] at h1
  rw [h2x, h2X, aqNumber_def, aqNumber_def, aqNumber_def, aqNumber_def, aqWeight_def,
    aqNumber_def, aqNumber_def,
    mul_cpow_eq_sp (u := 2 * x) (v := Z) hq rfl, mul_cpow_one_eq_sp (u := 2 * x) hq rfl,
    mul_cpow_eq_sp (u := 2 * X) (v := Y) hq rfl, mul_cpow_one_eq_sp (u := 2 * X) hq rfl,
    mul_cpow_eq_sp hq (by dsimp only [x, r, X]; ring : 2 * x + (2 * r + 1) = 2 * X + 1),
    mul_cpow_eq_sp (u := 2 * x) (v := r) hq rfl]
  by_cases hq1 : 1 - q = 0
  · simp [hq1]
  by_cases haq1 : 1 - a * q = 0
  · simp [haq1]
  by_cases hax1 : 1 - a * q ^ (2 * x + 1) = 0
  · simp [hax1]
  have hqx : q ^ x ≠ 0 := cpow_ne_zero_sp hq x
  have hqY : q ^ Y ≠ 0 := cpow_ne_zero_sp hq Y
  have hqr : q ^ r ≠ 0 := cpow_ne_zero_sp hq r
  have eX : q ^ X = q ^ x * q ^ r := by
    rw [← Complex.cpow_add _ _ hq]; congr 1; dsimp only [X, x, r]; ring
  have eZ : q ^ Z = q ^ Y * q ^ r := by
    rw [← Complex.cpow_add _ _ hq]; congr 1; dsimp only [Z, Y, r]; ring
  have eS : q ^ S = q ^ x * q ^ Y * q ^ r := by
    rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
    congr 1; dsimp only [S, x, Y, r]; ring
  have e2xZ : q ^ (2 * x + Z) = q ^ x * q ^ x * q ^ Y * q ^ r := by
    rw [show 2 * x + Z = x + x + Y + r by dsimp only [Z, Y, r]; ring,
      Complex.cpow_add _ r hq, Complex.cpow_add _ Y hq, Complex.cpow_add x x hq]
  have e2XY : q ^ (2 * X + Y) = q ^ x * q ^ x * q ^ r * q ^ r * q ^ Y := by
    rw [show 2 * X + Y = x + x + r + r + Y by dsimp only [X, x, r]; ring,
      Complex.cpow_add _ Y hq, Complex.cpow_add _ r hq, Complex.cpow_add _ r hq,
      Complex.cpow_add x x hq]
  have e2xr : q ^ (2 * x + r) = q ^ x * q ^ x * q ^ r := by
    rw [show 2 * x + r = x + x + r by ring, Complex.cpow_add _ r hq, Complex.cpow_add x x hq]
  have p1 : ∀ w : ℂ, q ^ (1 - w) = q * (q ^ w)⁻¹ := fun w ↦ by
    rw [Complex.cpow_sub 1 w hq, Complex.cpow_one, div_eq_mul_inv]
  rw [p1 X, p1 Z, p1 x, p1 Y, Complex.cpow_neg q r, p1 S, p1 r,
    eX, eZ, eS, e2xZ, e2XY, e2xr]
  field_simp [hq1, haq1, hax1, h1, hqx, hqY, hqr]
  ring

/-- **$a;q$-analogue of the esoteric identity** ($p = 0$, $b \to 0$). -/
theorem esoteric_aq_identity {a q : ℂ} (hq : q ≠ 0) (c d g h : ℂ) (n : ℕ)
    (ht0_1 : aqNumber a q (2 * c * d) ≠ 0)
    (ht0_2 : aqNumber (a * q ^ (2 * (c - g) * d)) q (c * h + d * g) ≠ 0)
    (hden_num : ∀ j ∈ Finset.Icc 1 n,
      aqNumber (a * q ^ (2 * (g * (j : ℂ) + c) * (h * (j : ℂ) + h + d))) q
        ((g * (j : ℂ) + c) * (h * (j : ℂ) - h + d)) ≠ 0)
    (hden_wt : ∀ j ∈ Finset.Icc 1 n,
      aqWeight (a * q ^ (2 * (g * (j : ℂ) - g + c) * (h * (j : ℂ) + d))) q
        (2 * g * h * (j : ℂ) + c * h + d * g) ≠ 0)
    (hn_pole : 1 - a * q ^ (2 * (g * (n : ℂ) + c) * (h * (n : ℂ) + h + d) + 1) ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        ((aqNumber a q (2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + d)) *
            aqNumber (a * q ^ (2 * (g * (k : ℂ) - g + c) * (h * (k : ℂ) + d))) q
              (2 * g * h * (k : ℂ) + c * h + d * g)) /
          (aqNumber a q (2 * c * d) *
            aqNumber (a * q ^ (2 * (c - g) * d)) q (c * h + d * g)) *
          (∏ j ∈ Finset.range k,
            aqNumber (a * q ^ (2 * (g * (j : ℂ) - g + c) * (h * (j : ℂ) + d))) q
              ((g * (j : ℂ) + g + c) * (h * (j : ℂ) + d)) /
            aqNumber (a * q ^ (2 * (g * (j : ℂ) + g + c) * (h * (j : ℂ) + 2 * h + d))) q
              ((g * (j : ℂ) + g + c) * (h * (j : ℂ) + d))) *
          (∏ j ∈ Finset.range k,
            (aqWeight (a * q ^ (2 * (g * (j : ℂ) + c) * (h * (j : ℂ) + h + d))) q
              (2 * g * h * (j : ℂ) + 2 * g * h + c * h + d * g))⁻¹)) =
      (aqNumber a q ((g * (n : ℂ) + c) * (h * (n : ℂ) + h + d)) *
          aqNumber (a * q ^ (2 * (c - g) * d)) q ((g + c) * d)) /
        (aqNumber a q (2 * c * d) *
          aqNumber (a * q ^ (2 * (c - g) * d)) q (c * h + d * g)) *
        (∏ j ∈ Finset.Icc 1 n,
          aqNumber (a * q ^ (2 * (g * (j : ℂ) - g + c) * (h * (j : ℂ) + d))) q
            ((g * (j : ℂ) + g + c) * (h * (j : ℂ) + d)) /
          aqNumber (a * q ^ (2 * (g * (j : ℂ) + c) * (h * (j : ℂ) + h + d))) q
            ((g * (j : ℂ) + c) * (h * (j : ℂ) - h + d))) *
        (∏ j ∈ Finset.Icc 1 n,
          (aqWeight (a * q ^ (2 * (g * (j : ℂ) - g + c) * (h * (j : ℂ) + d))) q
            (2 * g * h * (j : ℂ) + c * h + d * g))⁻¹) -
      (aqNumber a q ((c - g) * d) *
          aqNumber (a * q ^ (2 * c * (h + d))) q (c * (d - h))) /
        (aqNumber a q (2 * c * d) *
          aqNumber (a * q ^ (2 * (c - g) * d)) q (c * h + d * g)) *
        aqWeight (a * q ^ (2 * (c - g) * d)) q (c * h + d * g) := by
  refine aq_abstract_telescoping
    (fun k ↦ aqNumber a q ((g * (k : ℂ) + c) * (h * (k : ℂ) + h + d)))
    (fun k ↦ aqNumber a q ((g * (k : ℂ) - g + c) * (h * (k : ℂ) + d)))
    (fun k ↦ aqNumber (a * q ^ (2 * (g * (k : ℂ) - g + c) * (h * (k : ℂ) + d))) q
      ((g * (k : ℂ) + g + c) * (h * (k : ℂ) + d)))
    (fun k ↦ aqNumber (a * q ^ (2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + h + d))) q
      ((g * (k : ℂ) + c) * (h * (k : ℂ) - h + d)))
    (fun j ↦ aqNumber (a * q ^ (2 * (g * (j : ℂ) + g + c) * (h * (j : ℂ) + 2 * h + d))) q
      ((g * (j : ℂ) + g + c) * (h * (j : ℂ) + d)))
    (fun k ↦ aqWeight (a * q ^ (2 * (g * (k : ℂ) - g + c) * (h * (k : ℂ) + d))) q
      (2 * g * h * (k : ℂ) + c * h + d * g))
    (fun j ↦ aqWeight (a * q ^ (2 * (g * (j : ℂ) + c) * (h * (j : ℂ) + h + d))) q
      (2 * g * h * (j : ℂ) + 2 * g * h + c * h + d * g))
    (fun k ↦ aqNumber a q (2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + d)) *
      aqNumber (a * q ^ (2 * (g * (k : ℂ) - g + c) * (h * (k : ℂ) + d))) q
        (2 * g * h * (k : ℂ) + c * h + d * g))
    _ _ _ _ _ n (mul_ne_zero ht0_1 ht0_2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hden_num hden_wt ?_
  · intro j; push_cast; congr 1; ring
  · intro j; push_cast; congr 1
    · congr 2; ring
    · ring
  · intro j; push_cast; congr 1
    · congr 2; ring
    · ring
  · push_cast; congr 1; ring
  · push_cast; congr 1
    · congr 2; ring
    · ring
  · push_cast; congr 1
    · congr 2; ring
    · ring
  · push_cast; congr 1
    · congr 2; ring
    · ring
  · intro k hk
    refine esoteric_aq_telescope_step hq c d g h (k : ℂ) ?_
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hn_pole
    · have hw := hden_wt (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hlt⟩)
      rw [aqWeight_def, mul_cpow_one_eq_sp hq
        (by push_cast; ring :
          2 * (g * ((k + 1 : ℕ) : ℂ) - g + c) * (h * ((k + 1 : ℕ) : ℂ) + d) + 1 =
            2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + h + d) + 1)] at hw
      intro h0
      rw [h0, div_zero, zero_mul] at hw
      exact hw rfl

private lemma esoteric_q_step {q : ℂ} (hq : q ≠ 0) (c d g h z : ℂ) :
    QCalculus.qNumber q ((g * z + c) * (h * z + h + d)) *
        QCalculus.qNumber q ((g * z + g + c) * (h * z + d)) *
        q ^ (-(g * h * z ^ 2 + (c * h + d * g + g * h) * z)) -
      QCalculus.qNumber q ((g * (z - 1) + c) * (h * (z - 1) + h + d)) *
        QCalculus.qNumber q ((g * (z - 1) + g + c) * (h * (z - 1) + d)) *
        q ^ (-(g * h * (z - 1) ^ 2 + (c * h + d * g + g * h) * (z - 1))) =
      QCalculus.qNumber q (2 * (g * z + c) * (h * z + d)) *
        QCalculus.qNumber q (2 * g * h * z + c * h + d * g) *
        q ^ (-(g * h * z ^ 2 + (c * h + d * g + g * h) * z)) := by
  by_cases hq1 : 1 - q = 0
  · simp [QCalculus.qNumber_def, hq1]
  set C := (g * (z - 1) + c) * (h * (z - 1) + h + d)
  set D := (g * (z - 1) + g + c) * (h * (z - 1) + d)
  set r := 2 * g * h * z + c * h + d * g
  set E := -(g * h * z ^ 2 + (c * h + d * g + g * h) * z)
  have eA : q ^ ((g * z + c) * (h * z + h + d)) = q ^ C * q ^ r := by
    rw [← Complex.cpow_add _ _ hq]; congr 1; dsimp only [C, r]; ring
  have eB : q ^ ((g * z + g + c) * (h * z + d)) = q ^ D * q ^ r := by
    rw [← Complex.cpow_add _ _ hq]; congr 1; dsimp only [D, r]; ring
  have eS : q ^ (2 * (g * z + c) * (h * z + d)) = q ^ C * q ^ D * q ^ r := by
    rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
    congr 1; dsimp only [C, D, r]; ring
  have eE : q ^ (-(g * h * (z - 1) ^ 2 + (c * h + d * g + g * h) * (z - 1))) = q ^ E * q ^ r := by
    rw [← Complex.cpow_add _ _ hq]; congr 1; dsimp only [E, r]; ring
  simp only [QCalculus.qNumber_def]
  rw [eA, eB, eS, eE]
  field_simp [hq1]
  ring

/-- Unnormalized four-parameter $q$-esoteric identity valid for all $q \ne 0$ and all
$c, d, g, h \in \mathbb{C}$ without denominator restrictions. -/
theorem esoteric_q_identity_unnormalized {q : ℂ} (hq : q ≠ 0) (c d g h : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        QCalculus.qNumber q (2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + d)) *
          QCalculus.qNumber q (2 * g * h * (k : ℂ) + c * h + d * g) *
          q ^ (-(g * h * (k : ℂ) ^ 2 + (c * h + d * g + g * h) * (k : ℂ))) =
      QCalculus.qNumber q ((g * (n : ℂ) + c) * (h * (n : ℂ) + h + d)) *
          QCalculus.qNumber q ((g * (n : ℂ) + g + c) * (h * (n : ℂ) + d)) *
          q ^ (-(g * h * (n : ℂ) ^ 2 + (c * h + d * g + g * h) * (n : ℂ))) -
        QCalculus.qNumber q (c * (d - h)) * QCalculus.qNumber q ((c - g) * d) *
          q ^ (c * h + d * g) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    have h0 := (esoteric_q_step hq c d g h 0).symm
    push_cast at h0 ⊢
    rw [h0]
    have hc1 : (g * (0 - 1) + c) * (h * (0 - 1) + h + d) = (c - g) * d := by ring
    have hc2 : (g * (0 - 1) + g + c) * (h * (0 - 1) + d) = c * (d - h) := by ring
    have hc3 : -(g * h * (0 - 1) ^ 2 + (c * h + d * g + g * h) * (0 - 1)) = c * h + d * g := by
      ring
    rw [hc1, hc2, hc3]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hs := (esoteric_q_step hq c d g h ((n : ℂ) + 1)).symm
    rw [add_sub_cancel_right] at hs
    push_cast
    linear_combination hs

/-- **Four-parameter $q$-analogue of the esoteric identity** ($p = 0$, $b \to 0$, $a \to 0$). -/
theorem esoteric_q_identity {q : ℂ} (hq : q ≠ 0) (c d g h : ℂ) (n : ℕ)
    (h2cd : QCalculus.qNumber q (2 * c * d) ≠ 0)
    (hchdg : QCalculus.qNumber q (c * h + d * g) ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (QCalculus.qNumber q (2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + d)) *
          QCalculus.qNumber q (2 * g * h * (k : ℂ) + c * h + d * g) /
          (QCalculus.qNumber q (2 * c * d) * QCalculus.qNumber q (c * h + d * g))) *
        q ^ (-(g * h * (k : ℂ) ^ 2 + (c * h + d * g + g * h) * (k : ℂ))) =
      (QCalculus.qNumber q ((g * (n : ℂ) + c) * (h * (n : ℂ) + h + d)) *
          QCalculus.qNumber q ((g * (n : ℂ) + g + c) * (h * (n : ℂ) + d)) /
          (QCalculus.qNumber q (2 * c * d) * QCalculus.qNumber q (c * h + d * g))) *
        q ^ (-(g * h * (n : ℂ) ^ 2 + (c * h + d * g + g * h) * (n : ℂ))) -
      (QCalculus.qNumber q (c * (d - h)) * QCalculus.qNumber q ((c - g) * d) /
          (QCalculus.qNumber q (2 * c * d) * QCalculus.qNumber q (c * h + d * g))) *
        q ^ (c * h + d * g) := by
  have hun := esoteric_q_identity_unnormalized hq c d g h n
  have hden : QCalculus.qNumber q (2 * c * d) * QCalculus.qNumber q (c * h + d * g) ≠ 0 :=
    mul_ne_zero h2cd hchdg
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (QCalculus.qNumber q (2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + d)) *
        QCalculus.qNumber q (2 * g * h * (k : ℂ) + c * h + d * g) /
        (QCalculus.qNumber q (2 * c * d) * QCalculus.qNumber q (c * h + d * g))) *
      q ^ (-(g * h * (k : ℂ) ^ 2 + (c * h + d * g + g * h) * (k : ℂ))) =
      (QCalculus.qNumber q (2 * c * d) * QCalculus.qNumber q (c * h + d * g))⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          QCalculus.qNumber q (2 * (g * (k : ℂ) + c) * (h * (k : ℂ) + d)) *
            QCalculus.qNumber q (2 * g * h * (k : ℂ) + c * h + d * g) *
            q ^ (-(g * h * (k : ℂ) ^ 2 + (c * h + d * g + g * h) * (k : ℂ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, hun]
  field_simp [hden]

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = ∑ k ∈ Finset.range (m + 1), f (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1)), Finset.sum_range_succ, ih]

/-- **$q$-analogue of the sum of the first $n$ positive integers**
$\sum_{k=1}^n q^{n-k} \frac{[2k]_q}{[2]_q} = \binom{n+1}{2}_q$, obtained by specializing
`esoteric_q_identity` at $c = 1$, $d = 1$, $g = 1$, $h = 0$. -/
theorem q_sum_integers_double_index {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hq2 : QCalculus.qNumber q 2 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (n - k) * (QCalculus.qNumber q (2 * (k : ℂ)) / QCalculus.qNumber q 2) =
      QAnalogue.qBinom q (n + 1) 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hq_one : QCalculus.qNumber q 1 = 1 := QCalculus.qNumber_one hq1
    have hsp := esoteric_q_identity hq0 1 1 1 0 m
      (by rwa [show (2 : ℂ) * 1 * 1 = 2 by norm_num])
      (by rw [show (1 : ℂ) * 0 + 1 * 1 = 1 by norm_num, hq_one]; exact one_ne_zero)
    rw [sum_Icc_one_eq_sum_range]
    have hlhs : ∑ k ∈ Finset.range (m + 1),
          q ^ (m + 1 - (k + 1)) *
            (QCalculus.qNumber q (2 * ((k + 1 : ℕ) : ℂ)) / QCalculus.qNumber q 2) =
        q ^ (m : ℂ) * ∑ k ∈ Finset.range (m + 1),
          (QCalculus.qNumber q (2 * (1 * (k : ℂ) + 1) * (0 * (k : ℂ) + 1)) *
            QCalculus.qNumber q (2 * 1 * 0 * (k : ℂ) + 1 * 0 + 1 * 1) /
            (QCalculus.qNumber q (2 * 1 * 1) * QCalculus.qNumber q (1 * 0 + 1 * 1))) *
          q ^ (-(1 * 0 * (k : ℂ) ^ 2 + (1 * 0 + 1 * 1 + 1 * 0) * (k : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : q ^ (m + 1 - (k + 1)) =
          q ^ (m : ℂ) * q ^ (-(1 * 0 * (k : ℂ) ^ 2 + (1 * 0 + 1 * 1 + 1 * 0) * (k : ℂ))) := by
        rw [Nat.succ_sub_succ, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_natCast,
          Nat.cast_sub hkm]
        congr 1; ring
      rw [hpow, show (2 : ℂ) * 1 * 0 * (k : ℂ) + 1 * 0 + 1 * 1 = 1 by ring,
        show (1 : ℂ) * 0 + 1 * 1 = 1 by norm_num, hq_one,
        show (2 : ℂ) * 1 * 1 = 2 by norm_num,
        show (2 : ℂ) * (1 * (k : ℂ) + 1) * (0 * (k : ℂ) + 1) = 2 * ((k + 1 : ℕ) : ℂ) by
          push_cast; ring]
      ring
    rw [hlhs, hsp]
    have hsub0 : QCalculus.qNumber q ((1 : ℂ) * (1 - 0)) *
        QCalculus.qNumber q ((1 - 1) * 1) /
        (QCalculus.qNumber q (2 * 1 * 1) * QCalculus.qNumber q (1 * 0 + 1 * 1)) *
        q ^ ((1 : ℂ) * 0 + 1 * 1) = 0 := by simp
    rw [hsub0, sub_zero,
      show -(1 * 0 * (m : ℂ) ^ 2 + (1 * 0 + 1 * 1 + 1 * 0) * (m : ℂ)) = -(m : ℂ) by ring,
      show (1 : ℂ) * 0 + 1 * 1 = 1 by norm_num, hq_one, mul_one,
      show (2 : ℂ) * 1 * 1 = 2 by norm_num,
      show ((1 : ℂ) * (m : ℂ) + 1) * (0 * (m : ℂ) + 0 + 1) = ((m + 1 : ℕ) : ℂ) by
        push_cast; ring,
      show ((1 : ℂ) * (m : ℂ) + 1 + 1) * (0 * (m : ℂ) + 1) = ((m + 2 : ℕ) : ℂ) by
        push_cast; ring]
    have hpm : q ^ (m : ℂ) * q ^ (-(m : ℂ)) = 1 := by
      rw [← Complex.cpow_add _ _ hq0, add_neg_cancel, Complex.cpow_zero]
    have habs := QAnalogue.qBinom_succ_mul_qInt q (m + 1) 1
    rw [QAnalogue.qBinom_one_right, ← QCalculus.qNumber_natCast hq1 2,
      ← QCalculus.qNumber_natCast hq1 (m + 2), ← QCalculus.qNumber_natCast hq1 (m + 1)] at habs
    have h2 : ((2 : ℕ) : ℂ) = 2 := by norm_num
    rw [h2] at habs
    calc
      q ^ (m : ℂ) * ((QCalculus.qNumber q ((m + 1 : ℕ) : ℂ) *
          QCalculus.qNumber q ((m + 2 : ℕ) : ℂ) / QCalculus.qNumber q 2) * q ^ (-(m : ℂ)))
        = (QCalculus.qNumber q ((m + 2 : ℕ) : ℂ) * QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) /
            QCalculus.qNumber q 2 * (q ^ (m : ℂ) * q ^ (-(m : ℂ))) := by ring
      _ = QAnalogue.qBinom q (m + 2) 2 := by
        rw [hpm, mul_one, ← habs, mul_div_cancel_right₀ _ hq2]

/-- **$q$-analogue of the sum of the first $n$ cubes**
$\sum_{k=1}^n q^{n^2 - k^2 + n - k} \frac{[2k^2]_q [2k]_q}{[2]_q^2} =
\bigl(\frac{[n(n+1)]_q}{[2]_q}\bigr)^2$, obtained by specializing `esoteric_q_identity` at
$c = 1$, $d = 1$, $g = 1$, $h = 1$. -/
theorem q_sum_cubes_esoteric {q : ℂ} (hq0 : q ≠ 0)
    (hq2 : QCalculus.qNumber q 2 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (n ^ 2 - k ^ 2 + n - k) *
          (QCalculus.qNumber q (2 * (k : ℂ) ^ 2) * QCalculus.qNumber q (2 * (k : ℂ)) /
            QCalculus.qNumber q 2 ^ 2) =
      (QCalculus.qNumber q ((n : ℂ) * ((n : ℂ) + 1)) / QCalculus.qNumber q 2) ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hsp := esoteric_q_identity hq0 1 1 1 1 m
      (by rwa [show (2 : ℂ) * 1 * 1 = 2 by norm_num])
      (by rwa [show (1 : ℂ) * 1 + 1 * 1 = 2 by norm_num])
    rw [sum_Icc_one_eq_sum_range]
    set E_m : ℂ := (m : ℂ) ^ 2 + 3 * (m : ℂ)
    have hlhs : ∑ k ∈ Finset.range (m + 1),
          q ^ ((m + 1) ^ 2 - (k + 1) ^ 2 + (m + 1) - (k + 1)) *
            (QCalculus.qNumber q (2 * ((k + 1 : ℕ) : ℂ) ^ 2) *
              QCalculus.qNumber q (2 * ((k + 1 : ℕ) : ℂ)) / QCalculus.qNumber q 2 ^ 2) =
        q ^ E_m * ∑ k ∈ Finset.range (m + 1),
          (QCalculus.qNumber q (2 * (1 * (k : ℂ) + 1) * (1 * (k : ℂ) + 1)) *
            QCalculus.qNumber q (2 * 1 * 1 * (k : ℂ) + 1 * 1 + 1 * 1) /
            (QCalculus.qNumber q (2 * 1 * 1) * QCalculus.qNumber q (1 * 1 + 1 * 1))) *
          q ^ (-(1 * 1 * (k : ℂ) ^ 2 + (1 * 1 + 1 * 1 + 1 * 1) * (k : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hsq : (k + 1) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left hkm 2
      have hsub2 : k + 1 ≤ (m + 1) ^ 2 - (k + 1) ^ 2 + (m + 1) := by omega
      have hpow : q ^ ((m + 1) ^ 2 - (k + 1) ^ 2 + (m + 1) - (k + 1)) =
          q ^ E_m * q ^ (-(1 * 1 * (k : ℂ) ^ 2 + (1 * 1 + 1 * 1 + 1 * 1) * (k : ℂ))) := by
        rw [← Complex.cpow_add _ _ hq0, ← Complex.cpow_natCast,
          Nat.cast_sub hsub2, Nat.cast_add, Nat.cast_sub hsq]
        congr 1; dsimp only [E_m]; push_cast; ring
      rw [hpow,
        show (2 : ℂ) * (1 * (k : ℂ) + 1) * (1 * (k : ℂ) + 1) = 2 * ((k + 1 : ℕ) : ℂ) ^ 2 by
          push_cast; ring,
        show (2 : ℂ) * 1 * 1 * (k : ℂ) + 1 * 1 + 1 * 1 = 2 * ((k + 1 : ℕ) : ℂ) by
          push_cast; ring,
        show (2 : ℂ) * 1 * 1 = 2 by norm_num, show (1 : ℂ) * 1 + 1 * 1 = 2 by norm_num, ← sq]
      ring
    rw [hlhs, hsp]
    have hsub0 : QCalculus.qNumber q ((1 : ℂ) * (1 - 1)) *
        QCalculus.qNumber q ((1 - 1) * 1) /
        (QCalculus.qNumber q (2 * 1 * 1) * QCalculus.qNumber q (1 * 1 + 1 * 1)) *
        q ^ ((1 : ℂ) * 1 + 1 * 1) = 0 := by simp
    have hpm : q ^ E_m * q ^ (-E_m) = 1 := by
      rw [← Complex.cpow_add _ _ hq0, add_neg_cancel, Complex.cpow_zero]
    rw [hsub0, sub_zero,
      show -(1 * 1 * (m : ℂ) ^ 2 + (1 * 1 + 1 * 1 + 1 * 1) * (m : ℂ)) = -E_m by
        dsimp only [E_m]; ring,
      show ((1 : ℂ) * (m : ℂ) + 1) * (1 * (m : ℂ) + 1 + 1) =
        ((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) + 1) by push_cast; ring,
      show ((1 : ℂ) * (m : ℂ) + 1 + 1) * (1 * (m : ℂ) + 1) =
        ((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) + 1) by push_cast; ring,
      show (2 : ℂ) * 1 * 1 = 2 by norm_num, show (1 : ℂ) * 1 + 1 * 1 = 2 by norm_num]
    calc
      q ^ E_m *
          ((QCalculus.qNumber q (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) + 1)) *
            QCalculus.qNumber q (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) + 1)) /
            (QCalculus.qNumber q 2 * QCalculus.qNumber q 2)) *
          q ^ (-E_m))
        = (QCalculus.qNumber q (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) + 1)) /
            QCalculus.qNumber q 2) ^ 2 *
          (q ^ E_m * q ^ (-E_m)) := by ring
      _ = _ := by rw [hpm, mul_one]

end SpecialCases

/-! ### Concrete joint intended-domain witnesses -/

section Witnesses

private lemma one_sub_fifth_third_pow_ne_zero (r : ℕ) :
    1 - (1 / 5 : ℂ) * (1 / 3 : ℂ) ^ r ≠ 0 := by
  intro h
  have hlt : ‖(1 / 5 : ℂ) * (1 / 3 : ℂ) ^ r‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (by norm_num)
  rw [sub_eq_zero.mp h |>.symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma witness_aqNumber_ne_zero (m z : ℕ) (hz : z ≠ 0) :
    aqNumber ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (m : ℂ)) (1 / 3) (z : ℂ) ≠ 0 := by
  have hq : (1 / 3 : ℂ) ≠ 0 := by norm_num
  rw [aqNumber_def,
    mul_cpow_eq_sp hq (by push_cast; ring : (m : ℂ) + (z : ℂ) = ((m + z : ℕ) : ℂ)),
    mul_cpow_one_eq_sp hq (by push_cast; ring : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ)),
    Complex.cpow_natCast, Complex.cpow_natCast, Complex.cpow_natCast]
  have h1 : 1 - (1 / 3 : ℂ) ^ z ≠ 0 := by
    intro h
    have hlt : ‖(1 / 3 : ℂ) ^ z‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (by norm_num) (by norm_num) hz
    rw [sub_eq_zero.mp h |>.symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  exact mul_ne_zero
    (div_ne_zero (mul_ne_zero h1 (one_sub_fifth_third_pow_ne_zero (m + z)))
      (mul_ne_zero (by norm_num) (one_sub_fifth_third_pow_ne_zero (m + 1))))
    (cpow_ne_zero_sp hq _)

private lemma witness_aqWeight_ne_zero (m k : ℕ) :
    aqWeight ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (m : ℂ)) (1 / 3) (k : ℂ) ≠ 0 := by
  have hq : (1 / 3 : ℂ) ≠ 0 := by norm_num
  rw [aqWeight_def,
    mul_cpow_eq_sp hq
      (by push_cast; ring : (m : ℂ) + (2 * (k : ℂ) + 1) = ((m + 2 * k + 1 : ℕ) : ℂ)),
    mul_cpow_one_eq_sp hq (by push_cast; ring : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ)),
    Complex.cpow_natCast, Complex.cpow_natCast]
  exact mul_ne_zero
    (div_ne_zero (one_sub_fifth_third_pow_ne_zero (m + 2 * k + 1))
      (one_sub_fifth_third_pow_ne_zero (m + 1)))
    (cpow_ne_zero_sp hq _)

/-- Concrete non-vacuity witness for `esoteric_aq_identity` at $a = 1/5$, $q = 1/3$,
$c = d = g = h = 1$, and $n = 2$. -/
theorem esoteric_aq_identity_witness :
    let a : ℂ := 1 / 5
    let q : ℂ := 1 / 3
    ∑ k ∈ Finset.range 3,
        ((aqNumber a q (2 * ((k : ℂ) + 1) * ((k : ℂ) + 1)) *
            aqNumber (a * q ^ (2 * (k : ℂ) * ((k : ℂ) + 1))) q (2 * (k : ℂ) + 2)) /
          (aqNumber a q 2 * aqNumber a q 2) *
          (∏ j ∈ Finset.range k,
            aqNumber (a * q ^ (2 * (j : ℂ) * ((j : ℂ) + 1))) q (((j : ℂ) + 2) * ((j : ℂ) + 1)) /
            aqNumber (a * q ^ (2 * ((j : ℂ) + 2) * ((j : ℂ) + 3))) q
              (((j : ℂ) + 2) * ((j : ℂ) + 1))) *
          (∏ j ∈ Finset.range k,
            (aqWeight (a * q ^ (2 * ((j : ℂ) + 1) * ((j : ℂ) + 2))) q (2 * (j : ℂ) + 4))⁻¹)) =
      (aqNumber a q 12 * aqNumber a q 2) / (aqNumber a q 2 * aqNumber a q 2) *
        (∏ j ∈ Finset.Icc (1 : ℕ) 2,
          aqNumber (a * q ^ (2 * (j : ℂ) * ((j : ℂ) + 1))) q (((j : ℂ) + 2) * ((j : ℂ) + 1)) /
          aqNumber (a * q ^ (2 * ((j : ℂ) + 1) * ((j : ℂ) + 2))) q (((j : ℂ) + 1) * (j : ℂ))) *
        (∏ j ∈ Finset.Icc (1 : ℕ) 2,
          (aqWeight (a * q ^ (2 * (j : ℂ) * ((j : ℂ) + 1))) q (2 * (j : ℂ) + 2))⁻¹) ∧
      aqNumber a q 12 ≠ 0 ∧ aqNumber a q 2 ≠ 0 := by
  have ha2 : aqNumber (1 / 5) (1 / 3) 2 ≠ 0 := by
    have h := witness_aqNumber_ne_zero 0 2 (by norm_num)
    rwa [Nat.cast_zero, Complex.cpow_zero, mul_one, show ((2 : ℕ) : ℂ) = 2 by norm_num] at h
  have ha12 : aqNumber (1 / 5) (1 / 3) 12 ≠ 0 := by
    have h := witness_aqNumber_ne_zero 0 12 (by norm_num)
    rwa [Nat.cast_zero, Complex.cpow_zero, mul_one, show ((12 : ℕ) : ℂ) = 12 by norm_num] at h
  have hmain := esoteric_aq_identity (a := (1 / 5 : ℂ)) (q := (1 / 3 : ℂ)) (by norm_num)
    1 1 1 1 2 (by rwa [show (2 : ℂ) * 1 * 1 = 2 by norm_num])
    (by
      rw [show (2 : ℂ) * (1 - 1) * 1 = 0 by norm_num, Complex.cpow_zero, mul_one,
        show (1 : ℂ) * 1 + 1 * 1 = 2 by norm_num]
      exact ha2)
    (fun j hj ↦ by
      rcases (by rw [Finset.mem_Icc] at hj; omega : j = 1 ∨ j = 2) with rfl | rfl
      · rw [show (2 : ℂ) * (1 * ((1 : ℕ) : ℂ) + 1) * (1 * ((1 : ℕ) : ℂ) + 1 + 1) = ((12 : ℕ) : ℂ)
            by norm_num,
          show (1 * ((1 : ℕ) : ℂ) + 1) * (1 * ((1 : ℕ) : ℂ) - 1 + 1) = ((2 : ℕ) : ℂ) by norm_num]
        exact witness_aqNumber_ne_zero 12 2 (by norm_num)
      · rw [show (2 : ℂ) * (1 * ((2 : ℕ) : ℂ) + 1) * (1 * ((2 : ℕ) : ℂ) + 1 + 1) = ((24 : ℕ) : ℂ)
            by norm_num,
          show (1 * ((2 : ℕ) : ℂ) + 1) * (1 * ((2 : ℕ) : ℂ) - 1 + 1) = ((6 : ℕ) : ℂ) by norm_num]
        exact witness_aqNumber_ne_zero 24 6 (by norm_num))
    (fun j hj ↦ by
      rcases (by rw [Finset.mem_Icc] at hj; omega : j = 1 ∨ j = 2) with rfl | rfl
      · rw [show (2 : ℂ) * (1 * ((1 : ℕ) : ℂ) - 1 + 1) * (1 * ((1 : ℕ) : ℂ) + 1) = ((4 : ℕ) : ℂ)
            by norm_num,
          show (2 : ℂ) * 1 * 1 * ((1 : ℕ) : ℂ) + 1 * 1 + 1 * 1 = ((4 : ℕ) : ℂ) by norm_num]
        exact witness_aqWeight_ne_zero 4 4
      · rw [show (2 : ℂ) * (1 * ((2 : ℕ) : ℂ) - 1 + 1) * (1 * ((2 : ℕ) : ℂ) + 1) = ((12 : ℕ) : ℂ)
            by norm_num,
          show (2 : ℂ) * 1 * 1 * ((2 : ℕ) : ℂ) + 1 * 1 + 1 * 1 = ((6 : ℕ) : ℂ) by norm_num]
        exact witness_aqWeight_ne_zero 12 6)
    (by
      rw [show (2 : ℂ) * (1 * ((2 : ℕ) : ℂ) + 1) * (1 * ((2 : ℕ) : ℂ) + 1 + 1) + 1 = ((25 : ℕ) : ℂ)
        by norm_num, Complex.cpow_natCast]
      exact one_sub_fifth_third_pow_ne_zero 25)
  refine ⟨?_, ha12, ha2⟩
  have n11 : (1 : ℂ) + 1 = 2 := by norm_num
  have n21 : (2 : ℂ) + 1 = 3 := by norm_num
  have n31 : (3 : ℂ) + 1 = 4 := by norm_num
  have n34 : (3 : ℂ) * 4 = 12 := by norm_num
  simpa only [Nat.cast_ofNat, one_mul, mul_one, sub_self, zero_mul, mul_zero, sub_add_cancel,
    aqNumber_zero, zero_div, sub_zero, Complex.cpow_zero, add_assoc,
    n11, n21, n31, n34] using hmain

/-- Concrete non-vacuity witness for `esoteric_q_identity` at $q = 1/3$, $c = d = g = h = 1$, and
$n = 1$, with explicit rational value. -/
theorem esoteric_q_identity_witness :
    let q : ℂ := 1 / 3
    ∑ k ∈ Finset.range 2,
        (QCalculus.qNumber q (2 * ((k : ℂ) + 1) ^ 2) * QCalculus.qNumber q (2 * ((k : ℂ) + 1)) /
          (QCalculus.qNumber q 2 * QCalculus.qNumber q 2)) *
        q ^ (-((k : ℂ) ^ 2 + 3 * (k : ℂ))) =
      (QCalculus.qNumber q 6 * QCalculus.qNumber q 6 /
        (QCalculus.qNumber q 2 * QCalculus.qNumber q 2)) * q ^ (-4 : ℂ) ∧
      (QCalculus.qNumber q 6 * QCalculus.qNumber q 6 /
        (QCalculus.qNumber q 2 * QCalculus.qNumber q 2)) * q ^ (-4 : ℂ) ≠ 0 := by
  have hq2 : QCalculus.qNumber (1 / 3 : ℂ) 2 ≠ 0 := by
    rw [QCalculus.qNumber_def, Complex.cpow_two]; norm_num
  have hq6 : QCalculus.qNumber (1 / 3 : ℂ) 6 ≠ 0 := by
    rw [QCalculus.qNumber_def, show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    norm_num
  have hmain := esoteric_q_identity (q := (1 / 3 : ℂ)) (by norm_num) 1 1 1 1 1
    (by rwa [show (2 : ℂ) * 1 * 1 = 2 by norm_num])
    (by rwa [show (1 : ℂ) * 1 + 1 * 1 = 2 by norm_num])
  refine ⟨?_, mul_ne_zero (div_ne_zero (mul_ne_zero hq6 hq6) (mul_ne_zero hq2 hq2))
    (cpow_ne_zero_sp (by norm_num) _)⟩
  have hlhs : ∑ k ∈ Finset.range 2,
        (QCalculus.qNumber (1 / 3 : ℂ) (2 * ((k : ℂ) + 1) ^ 2) *
          QCalculus.qNumber (1 / 3 : ℂ) (2 * ((k : ℂ) + 1)) /
          (QCalculus.qNumber (1 / 3 : ℂ) 2 * QCalculus.qNumber (1 / 3 : ℂ) 2)) *
        (1 / 3 : ℂ) ^ (-((k : ℂ) ^ 2 + 3 * (k : ℂ))) =
      ∑ k ∈ Finset.range 2,
        (QCalculus.qNumber (1 / 3 : ℂ) (2 * (1 * (k : ℂ) + 1) * (1 * (k : ℂ) + 1)) *
          QCalculus.qNumber (1 / 3 : ℂ) (2 * 1 * 1 * (k : ℂ) + 1 * 1 + 1 * 1) /
          (QCalculus.qNumber (1 / 3 : ℂ) (2 * 1 * 1) *
            QCalculus.qNumber (1 / 3 : ℂ) (1 * 1 + 1 * 1))) *
        (1 / 3 : ℂ) ^ (-(1 * 1 * (k : ℂ) ^ 2 + (1 * 1 + 1 * 1 + 1 * 1) * (k : ℂ))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    · congr 1
      · congr 1 <;> (congr 1; ring)
      · norm_num
    · congr 1; ring
  rw [hlhs, hmain]
  have h0 : QCalculus.qNumber (1 / 3 : ℂ) ((1 : ℂ) * (1 - 1)) = 0 := by simp
  rw [h0, zero_mul, zero_div, zero_mul, sub_zero]
  congr 1
  · congr 1 <;> norm_num
  · norm_num

end Witnesses

end Papers.arxiv_2310_20219
