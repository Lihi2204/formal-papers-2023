module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shraddha Rajkhowa, Nipen Saikia, "Some
   Identities of Ramanujan's q-Continued Fractions of Order Fourteen and Twenty-Eight, and
   Vanishing Coefficients", arXiv:2305.14988, https://arxiv.org/abs/2305.14988. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2305_14988.Entry12

/-!
# Order-14 and Order-28 $q$-Continued Fractions `(1.10)`--`(1.15)`

Derives the order-14 continued fractions $S_1(q), S_2(q), S_3(q)$ and order-28 continued fractions
$V_1(q), V_2(q), V_3(q)$ from Ramanujan's Entry 12 (`Papers/arxiv_2305_14988/Entry12.lean`),
formalizing `(1.10)`--`(1.15)` (`\eqref{S1q}`--`\eqref{V3q}`) and the shift simplifications in
Section 1 of Shraddha Rajkhowa and Nipen Saikia (`arXiv:2305.14988v1`), both analytically
(`Tendsto` over complete normed fields and over $\mathbb{R}$) and formally (`PowerSeries.cfLimit`)
under standard Lean axioms.

## Main declarations

* `qPochhammerInf_pow_{17,16,15}_14`, `qPochhammerInf_pow_{29,31,33}_28`: Section 1 shift lemmas.
* `{S1..S3,V1..V3}Cf{Den,Num}`, `*_eq_entry12{Den,Num}`: partial sequences for `(1.10)`--`(1.15)`.
* `{S1..S3}Root_tendsto_cf`, `{S1..S3}Real_tendsto_cf`, `{V1..V3}_tendsto_cf`,
  `{V1..V3}_tendsto_cfConv_real`: analytic convergent-limit theorems for `(1.10)`--`(1.15)`.
* `entry12_cfLimit`, `{S1..S3,V1..V3}Series`, `*_mul_cfLimit`, `*_eq_cfLimit`: formal power-series
  realizations of Entry 12 and `(1.10)`--`(1.15)` in `A⟦X⟧`.

## Source correspondence

* `main.tex` (`arXiv:2305.14988v1`), Section 1 (lines 171--187):
  * Line 171 shifts & `(1.10)`--`(1.12)` (`\eqref{S1q}`--`\eqref{S3q}`): `S1..S3` declarations.
  * Line 186 shifts & `(1.13)`--`(1.15)` (`\eqref{V1q}`--`\eqref{V3q}`): `V1..V3` declarations.

## Formalization Notes

None in `(1.10)`--`(1.15)` (see `Entry12.lean` and `README.md#formalization-notes` for line 166).
-/

public section

namespace Papers.arxiv_2305_14988

open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Part 1: Shift-Simplification Identities for Infinite $q$-Pochhammer Products -/

section ShiftSimplifications

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_of_pos' {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

omit [CompleteSpace 𝕜] in
private lemma one_sub_pow_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) {a : ℕ} (ha : 0 < a) :
    (1 : 𝕜) - q ^ a ≠ 0 := fun h0 ↦ by
  have hlt : ‖q ^ a‖ < 1 := norm_pow_lt_one_of_pos' hq ha
  rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma qPochhammerInf_pow_add_eq_div {q : 𝕜} (hq : ‖q‖ < 1) {a m : ℕ} (ha : 0 < a)
    (hm : 0 < m) :
    TauCeti.qPochhammerInf (q ^ (a + m)) (q ^ m) =
      TauCeti.qPochhammerInf (q ^ a) (q ^ m) / (1 - q ^ a) := by
  have hs := TauCeti.qPochhammerInf_eq_mul_shift (norm_pow_lt_one_of_pos' hq hm) (q ^ a)
  rw [← pow_add] at hs
  exact (eq_div_iff (one_sub_pow_ne_zero hq ha)).mpr (by rw [mul_comm, ← hs])

/-- Shift simplification $(q^{17}; q^{14})_\infty = (q^3; q^{14})_\infty / (1 - q^3)$. -/
theorem qPochhammerInf_pow_17_14 {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 17) (q ^ 14) =
      TauCeti.qPochhammerInf (q ^ 3) (q ^ 14) / (1 - q ^ 3) :=
  qPochhammerInf_pow_add_eq_div hq (a := 3) (m := 14) (by decide) (by decide)

/-- Shift simplification $(q^{16}; q^{14})_\infty = (q^2; q^{14})_\infty / (1 - q^2)$. -/
theorem qPochhammerInf_pow_16_14 {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 16) (q ^ 14) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 14) / (1 - q ^ 2) :=
  qPochhammerInf_pow_add_eq_div hq (a := 2) (m := 14) (by decide) (by decide)

/-- Shift simplification $(q^{15}; q^{14})_\infty = (q; q^{14})_\infty / (1 - q)$. -/
theorem qPochhammerInf_pow_15_14 {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 15) (q ^ 14) =
      TauCeti.qPochhammerInf q (q ^ 14) / (1 - q) := by
  simpa only [pow_one] using
    qPochhammerInf_pow_add_eq_div hq (a := 1) (m := 14) (by decide) (by decide)

/-- Shift simplification $(q^{29}; q^{28})_\infty = (q; q^{28})_\infty / (1 - q)$. -/
theorem qPochhammerInf_pow_29_28 {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 29) (q ^ 28) =
      TauCeti.qPochhammerInf q (q ^ 28) / (1 - q) := by
  simpa only [pow_one] using
    qPochhammerInf_pow_add_eq_div hq (a := 1) (m := 28) (by decide) (by decide)

/-- Shift simplification $(q^{31}; q^{28})_\infty = (q^3; q^{28})_\infty / (1 - q^3)$. -/
theorem qPochhammerInf_pow_31_28 {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 31) (q ^ 28) =
      TauCeti.qPochhammerInf (q ^ 3) (q ^ 28) / (1 - q ^ 3) :=
  qPochhammerInf_pow_add_eq_div hq (a := 3) (m := 28) (by decide) (by decide)

/-- Shift simplification $(q^{33}; q^{28})_\infty = (q^5; q^{28})_\infty / (1 - q^5)$. -/
theorem qPochhammerInf_pow_33_28 {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 33) (q ^ 28) =
      TauCeti.qPochhammerInf (q ^ 5) (q ^ 28) / (1 - q ^ 5) :=
  qPochhammerInf_pow_add_eq_div hq (a := 5) (m := 28) (by decide) (by decide)

end ShiftSimplifications

/-! ### Part 2: Partial Sequences for `(1.10)`--`(1.15)` and Identification with Entry 12 -/

section PartialSequences

variable {R : Type*} [CommRing R]

private lemma entry12Den_pow_sum_zero (r : R) (a b : ℕ) :
    entry12Den (r ^ a) (r ^ b) (r ^ (a + b)) 0 = 1 - r ^ (a + b) := by
  rw [entry12Den_zero, ← pow_add]

private lemma entry12Den_pow_sum_succ (r : R) (a b m : ℕ) :
    entry12Den (r ^ a) (r ^ b) (r ^ (a + b)) (m + 1) =
      (1 - r ^ (a + b)) * (1 + r ^ (2 * (a + b) * (m + 1))) := by
  rw [entry12Den_succ, ← pow_add, ← pow_mul, add_comm _ (1 : R)]
  congr 2; congr 1; ring

private lemma entry12Num_pow_sum (r : R) (a b k : ℕ) :
    entry12Num (r ^ a) (r ^ b) (r ^ (a + b)) k =
      r ^ (a + b) * (1 - r ^ (2 * (a + b) * k + 2 * a)) *
        (1 - r ^ (2 * (a + b) * k + 2 * b)) := by
  rw [entry12Num_def, ← pow_mul, ← pow_add, ← pow_add]
  have h1 : b + (a + b) * (2 * k + 1) = a + (2 * (a + b) * k + 2 * b) := by ring
  have h2 : a + (a + b) * (2 * k + 1) = b + (2 * (a + b) * k + 2 * a) := by ring
  rw [h1, h2, pow_add r a, pow_add r b, pow_add r a b]; ring

/-- Partial denominator sequence of the order-14 continued fraction $S_1(q)$ ($r = q^{1/4}$). -/
def S1CfDen (r : R) : ℕ → R
  | 0 => 1 - r ^ 14
  | k + 1 => (1 - r ^ 14) * (1 + r ^ (28 * (k + 1)))

/-- Explicit match formula for `S1CfDen`. -/
theorem S1CfDen_def (r : R) (k : ℕ) : S1CfDen r k =
    match k with | 0 => 1 - r ^ 14 | m + 1 => (1 - r ^ 14) * (1 + r ^ (28 * (m + 1))) := by rfl

/-- Zero-index value of `S1CfDen`. -/
@[simp, grind =] theorem S1CfDen_zero (r : R) : S1CfDen r 0 = 1 - r ^ 14 := by rfl

/-- Successor-index value of `S1CfDen`. -/
@[simp, grind =] theorem S1CfDen_succ (r : R) (k : ℕ) :
    S1CfDen r (k + 1) = (1 - r ^ 14) * (1 + r ^ (28 * (k + 1))) := by rfl

/-- Partial numerator sequence of the order-14 continued fraction $S_1(q)$ ($r = q^{1/4}$). -/
def S1CfNum (r : R) (k : ℕ) : R := r ^ 14 * (1 - r ^ (28 * k + 2)) * (1 - r ^ (28 * k + 26))

/-- Explicit formula for `S1CfNum`. -/
@[simp, grind =] theorem S1CfNum_def (r : R) (k : ℕ) :
    S1CfNum r k = r ^ 14 * (1 - r ^ (28 * k + 2)) * (1 - r ^ (28 * k + 26)) := by rfl

/-- Partial denominator sequence of the order-14 continued fraction $S_2(q)$ ($r = q^{1/4}$). -/
def S2CfDen (r : R) : ℕ → R
  | 0 => 1 - r ^ 14
  | k + 1 => (1 - r ^ 14) * (1 + r ^ (28 * (k + 1)))

/-- Explicit match formula for `S2CfDen`. -/
theorem S2CfDen_def (r : R) (k : ℕ) : S2CfDen r k =
    match k with | 0 => 1 - r ^ 14 | m + 1 => (1 - r ^ 14) * (1 + r ^ (28 * (m + 1))) := by rfl

/-- Zero-index value of `S2CfDen`. -/
@[simp, grind =] theorem S2CfDen_zero (r : R) : S2CfDen r 0 = 1 - r ^ 14 := by rfl

/-- Successor-index value of `S2CfDen`. -/
@[simp, grind =] theorem S2CfDen_succ (r : R) (k : ℕ) :
    S2CfDen r (k + 1) = (1 - r ^ 14) * (1 + r ^ (28 * (k + 1))) := by rfl

/-- Partial numerator sequence of the order-14 continued fraction $S_2(q)$ ($r = q^{1/4}$). -/
def S2CfNum (r : R) (k : ℕ) : R := r ^ 14 * (1 - r ^ (28 * k + 6)) * (1 - r ^ (28 * k + 22))

/-- Explicit formula for `S2CfNum`. -/
@[simp, grind =] theorem S2CfNum_def (r : R) (k : ℕ) :
    S2CfNum r k = r ^ 14 * (1 - r ^ (28 * k + 6)) * (1 - r ^ (28 * k + 22)) := by rfl

/-- Partial denominator sequence of the order-14 continued fraction $S_3(q)$ ($r = q^{1/4}$). -/
def S3CfDen (r : R) : ℕ → R
  | 0 => 1 - r ^ 14
  | k + 1 => (1 - r ^ 14) * (1 + r ^ (28 * (k + 1)))

/-- Explicit match formula for `S3CfDen`. -/
theorem S3CfDen_def (r : R) (k : ℕ) : S3CfDen r k =
    match k with | 0 => 1 - r ^ 14 | m + 1 => (1 - r ^ 14) * (1 + r ^ (28 * (m + 1))) := by rfl

/-- Zero-index value of `S3CfDen`. -/
@[simp, grind =] theorem S3CfDen_zero (r : R) : S3CfDen r 0 = 1 - r ^ 14 := by rfl

/-- Successor-index value of `S3CfDen`. -/
@[simp, grind =] theorem S3CfDen_succ (r : R) (k : ℕ) :
    S3CfDen r (k + 1) = (1 - r ^ 14) * (1 + r ^ (28 * (k + 1))) := by rfl

/-- Partial numerator sequence of the order-14 continued fraction $S_3(q)$ ($r = q^{1/4}$). -/
def S3CfNum (r : R) (k : ℕ) : R := r ^ 14 * (1 - r ^ (28 * k + 10)) * (1 - r ^ (28 * k + 18))

/-- Explicit formula for `S3CfNum`. -/
@[simp, grind =] theorem S3CfNum_def (r : R) (k : ℕ) :
    S3CfNum r k = r ^ 14 * (1 - r ^ (28 * k + 10)) * (1 - r ^ (28 * k + 18)) := by rfl

/-- Partial denominator sequence of the order-28 continued fraction $V_1(q)$. -/
def V1CfDen (q : R) : ℕ → R
  | 0 => 1 - q ^ 7
  | k + 1 => (1 - q ^ 7) * (1 + q ^ (14 * (k + 1)))

/-- Explicit match formula for `V1CfDen`. -/
theorem V1CfDen_def (q : R) (k : ℕ) : V1CfDen q k =
    match k with | 0 => 1 - q ^ 7 | m + 1 => (1 - q ^ 7) * (1 + q ^ (14 * (m + 1))) := by rfl

/-- Zero-index value of `V1CfDen`. -/
@[simp, grind =] theorem V1CfDen_zero (q : R) : V1CfDen q 0 = 1 - q ^ 7 := by rfl

/-- Successor-index value of `V1CfDen`. -/
@[simp, grind =] theorem V1CfDen_succ (q : R) (k : ℕ) :
    V1CfDen q (k + 1) = (1 - q ^ 7) * (1 + q ^ (14 * (k + 1))) := by rfl

/-- Partial numerator sequence of the order-28 continued fraction $V_1(q)$. -/
def V1CfNum (q : R) (k : ℕ) : R := q ^ 7 * (1 - q ^ (14 * k + 6)) * (1 - q ^ (14 * k + 8))

/-- Explicit formula for `V1CfNum`. -/
@[simp, grind =] theorem V1CfNum_def (q : R) (k : ℕ) :
    V1CfNum q k = q ^ 7 * (1 - q ^ (14 * k + 6)) * (1 - q ^ (14 * k + 8)) := by rfl

/-- Partial denominator sequence of the order-28 continued fraction $V_2(q)$. -/
def V2CfDen (q : R) : ℕ → R
  | 0 => 1 - q ^ 7
  | k + 1 => (1 - q ^ 7) * (1 + q ^ (14 * (k + 1)))

/-- Explicit match formula for `V2CfDen`. -/
theorem V2CfDen_def (q : R) (k : ℕ) : V2CfDen q k =
    match k with | 0 => 1 - q ^ 7 | m + 1 => (1 - q ^ 7) * (1 + q ^ (14 * (m + 1))) := by rfl

/-- Zero-index value of `V2CfDen`. -/
@[simp, grind =] theorem V2CfDen_zero (q : R) : V2CfDen q 0 = 1 - q ^ 7 := by rfl

/-- Successor-index value of `V2CfDen`. -/
@[simp, grind =] theorem V2CfDen_succ (q : R) (k : ℕ) :
    V2CfDen q (k + 1) = (1 - q ^ 7) * (1 + q ^ (14 * (k + 1))) := by rfl

/-- Partial numerator sequence of the order-28 continued fraction $V_2(q)$. -/
def V2CfNum (q : R) (k : ℕ) : R := q ^ 7 * (1 - q ^ (14 * k + 4)) * (1 - q ^ (14 * k + 10))

/-- Explicit formula for `V2CfNum`. -/
@[simp, grind =] theorem V2CfNum_def (q : R) (k : ℕ) :
    V2CfNum q k = q ^ 7 * (1 - q ^ (14 * k + 4)) * (1 - q ^ (14 * k + 10)) := by rfl

/-- Partial denominator sequence of the order-28 continued fraction $V_3(q)$. -/
def V3CfDen (q : R) : ℕ → R
  | 0 => 1 - q ^ 7
  | k + 1 => (1 - q ^ 7) * (1 + q ^ (14 * (k + 1)))

/-- Explicit match formula for `V3CfDen`. -/
theorem V3CfDen_def (q : R) (k : ℕ) : V3CfDen q k =
    match k with | 0 => 1 - q ^ 7 | m + 1 => (1 - q ^ 7) * (1 + q ^ (14 * (m + 1))) := by rfl

/-- Zero-index value of `V3CfDen`. -/
@[simp, grind =] theorem V3CfDen_zero (q : R) : V3CfDen q 0 = 1 - q ^ 7 := by rfl

/-- Successor-index value of `V3CfDen`. -/
@[simp, grind =] theorem V3CfDen_succ (q : R) (k : ℕ) :
    V3CfDen q (k + 1) = (1 - q ^ 7) * (1 + q ^ (14 * (k + 1))) := by rfl

/-- Partial numerator sequence of the order-28 continued fraction $V_3(q)$. -/
def V3CfNum (q : R) (k : ℕ) : R := q ^ 7 * (1 - q ^ (14 * k + 2)) * (1 - q ^ (14 * k + 12))

/-- Explicit formula for `V3CfNum`. -/
@[simp, grind =] theorem V3CfNum_def (q : R) (k : ℕ) :
    V3CfNum q k = q ^ 7 * (1 - q ^ (14 * k + 2)) * (1 - q ^ (14 * k + 12)) := by rfl

/-- `S1CfDen r` coincides with `entry12Den r (r ^ 13) (r ^ 14)`. -/
theorem S1CfDen_eq_entry12Den (r : R) : S1CfDen r = entry12Den r (r ^ 13) (r ^ 14) :=
  funext fun | 0 => by simpa [pow_one] using (entry12Den_pow_sum_zero r 1 13).symm
             | m + 1 => by simpa [pow_one] using (entry12Den_pow_sum_succ r 1 13 m).symm

/-- `S1CfNum r` coincides with `entry12Num r (r ^ 13) (r ^ 14)`. -/
theorem S1CfNum_eq_entry12Num (r : R) : S1CfNum r = entry12Num r (r ^ 13) (r ^ 14) :=
  funext fun k ↦ by simpa [pow_one] using (entry12Num_pow_sum r 1 13 k).symm

/-- `S2CfDen r` coincides with `entry12Den (r ^ 3) (r ^ 11) (r ^ 14)`. -/
theorem S2CfDen_eq_entry12Den (r : R) : S2CfDen r = entry12Den (r ^ 3) (r ^ 11) (r ^ 14) :=
  funext fun | 0 => (entry12Den_pow_sum_zero r 3 11).symm
             | m + 1 => (entry12Den_pow_sum_succ r 3 11 m).symm

/-- `S2CfNum r` coincides with `entry12Num (r ^ 3) (r ^ 11) (r ^ 14)`. -/
theorem S2CfNum_eq_entry12Num (r : R) : S2CfNum r = entry12Num (r ^ 3) (r ^ 11) (r ^ 14) :=
  funext fun k ↦ (entry12Num_pow_sum r 3 11 k).symm

/-- `S3CfDen r` coincides with `entry12Den (r ^ 5) (r ^ 9) (r ^ 14)`. -/
theorem S3CfDen_eq_entry12Den (r : R) : S3CfDen r = entry12Den (r ^ 5) (r ^ 9) (r ^ 14) :=
  funext fun | 0 => (entry12Den_pow_sum_zero r 5 9).symm
             | m + 1 => (entry12Den_pow_sum_succ r 5 9 m).symm

/-- `S3CfNum r` coincides with `entry12Num (r ^ 5) (r ^ 9) (r ^ 14)`. -/
theorem S3CfNum_eq_entry12Num (r : R) : S3CfNum r = entry12Num (r ^ 5) (r ^ 9) (r ^ 14) :=
  funext fun k ↦ (entry12Num_pow_sum r 5 9 k).symm

/-- `V1CfDen q` coincides with `entry12Den (q ^ 3) (q ^ 4) (q ^ 7)`. -/
theorem V1CfDen_eq_entry12Den (q : R) : V1CfDen q = entry12Den (q ^ 3) (q ^ 4) (q ^ 7) :=
  funext fun | 0 => (entry12Den_pow_sum_zero q 3 4).symm
             | m + 1 => (entry12Den_pow_sum_succ q 3 4 m).symm

/-- `V1CfNum q` coincides with `entry12Num (q ^ 3) (q ^ 4) (q ^ 7)`. -/
theorem V1CfNum_eq_entry12Num (q : R) : V1CfNum q = entry12Num (q ^ 3) (q ^ 4) (q ^ 7) :=
  funext fun k ↦ (entry12Num_pow_sum q 3 4 k).symm

/-- `V2CfDen q` coincides with `entry12Den (q ^ 2) (q ^ 5) (q ^ 7)`. -/
theorem V2CfDen_eq_entry12Den (q : R) : V2CfDen q = entry12Den (q ^ 2) (q ^ 5) (q ^ 7) :=
  funext fun | 0 => (entry12Den_pow_sum_zero q 2 5).symm
             | m + 1 => (entry12Den_pow_sum_succ q 2 5 m).symm

/-- `V2CfNum q` coincides with `entry12Num (q ^ 2) (q ^ 5) (q ^ 7)`. -/
theorem V2CfNum_eq_entry12Num (q : R) : V2CfNum q = entry12Num (q ^ 2) (q ^ 5) (q ^ 7) :=
  funext fun k ↦ (entry12Num_pow_sum q 2 5 k).symm

/-- `V3CfDen q` coincides with `entry12Den q (q ^ 6) (q ^ 7)`. -/
theorem V3CfDen_eq_entry12Den (q : R) : V3CfDen q = entry12Den q (q ^ 6) (q ^ 7) :=
  funext fun | 0 => by simpa [pow_one] using (entry12Den_pow_sum_zero q 1 6).symm
             | m + 1 => by simpa [pow_one] using (entry12Den_pow_sum_succ q 1 6 m).symm

/-- `V3CfNum q` coincides with `entry12Num q (q ^ 6) (q ^ 7)`. -/
theorem V3CfNum_eq_entry12Num (q : R) : V3CfNum q = entry12Num q (q ^ 6) (q ^ 7) :=
  funext fun k ↦ by simpa [pow_one] using (entry12Num_pow_sum q 1 6 k).symm

end PartialSequences

/-! ### Part 3: Analytic Convergent-Limit Theorems for `(1.10)`--`(1.15)` -/

section AnalyticLimits

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma entry12_pow_sum_hyps {a b : ℕ} (ha : 0 < a) {r : 𝕜} (hr : ‖r‖ < 1) :
    let c := a + b
    ‖r ^ a * r ^ b‖ < 1 ∧ ‖r ^ c‖ < 1 ∧
      TauCeti.qPochhammerInf ((r ^ a) ^ 2 * r ^ c) ((r ^ c) ^ 4) *
        TauCeti.qPochhammerInf ((r ^ b) ^ 2 * r ^ c) ((r ^ c) ^ 4) ≠ 0 := by
  intro c; have hc : 0 < c := by omega
  have hq : ‖r ^ c‖ < 1 := norm_pow_lt_one_of_pos' hr hc
  have h4c : ‖(r ^ c) ^ 4‖ < 1 := norm_pow_lt_one_of_pos' hq (by decide)
  refine ⟨by rw [← pow_add]; exact hq, hq, mul_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h4c <| by
      rw [← pow_mul, ← pow_add]; exact norm_pow_lt_one_of_pos' hr (by omega))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h4c <| by
      rw [← pow_mul, ← pow_add]; exact norm_pow_lt_one_of_pos' hr (by omega))⟩

private lemma entry12_pow_sum_limit_val {a b : ℕ} (ha : 0 < a) (hab : a < b) {r : 𝕜}
    (hr : ‖r‖ < 1) :
    let c := a + b
    r ^ a * (1 - r ^ (b - a)) *
        ((TauCeti.qPochhammerInf ((r ^ a) ^ 2 * (r ^ c) ^ 3) ((r ^ c) ^ 4) *
            TauCeti.qPochhammerInf ((r ^ b) ^ 2 * (r ^ c) ^ 3) ((r ^ c) ^ 4)) /
          (TauCeti.qPochhammerInf ((r ^ a) ^ 2 * r ^ c) ((r ^ c) ^ 4) *
            TauCeti.qPochhammerInf ((r ^ b) ^ 2 * r ^ c) ((r ^ c) ^ 4))) =
      r ^ a * (TauCeti.qPochhammerInf (r ^ (b - a)) (r ^ (4 * c)) *
          TauCeti.qPochhammerInf (r ^ (2 * a + 3 * c)) (r ^ (4 * c))) /
        (TauCeti.qPochhammerInf (r ^ (2 * a + c)) (r ^ (4 * c)) *
          TauCeti.qPochhammerInf (r ^ (2 * b + c)) (r ^ (4 * c))) := by
  intro c
  rw [show (r ^ a) ^ 2 * (r ^ c) ^ 3 = r ^ (2 * a + 3 * c) by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring,
    show (r ^ b) ^ 2 * (r ^ c) ^ 3 = r ^ ((b - a) + 4 * c) by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega,
    show (r ^ a) ^ 2 * r ^ c = r ^ (2 * a + c) by rw [← pow_mul, ← pow_add]; congr 1; ring,
    show (r ^ b) ^ 2 * r ^ c = r ^ (2 * b + c) by rw [← pow_mul, ← pow_add]; congr 1; ring,
    show (r ^ c) ^ 4 = r ^ (4 * c) by rw [← pow_mul]; congr 1; ring,
    qPochhammerInf_pow_add_eq_div hr (by omega) (by omega)]
  have hne : (1 : 𝕜) - r ^ (b - a) ≠ 0 := one_sub_pow_ne_zero hr (by omega)
  field_simp [hne]

private lemma entry12_pow_sum_tendsto_cfDen_div_cfNum {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {r : 𝕜} (hr : ‖r‖ < 1) :
    let c := a + b
    Filter.Tendsto (fun k ↦ r ^ a * (1 - r ^ (b - a)) *
        (PowerSeries.cfDen (entry12Den (r ^ a) (r ^ b) (r ^ c))
            (entry12Num (r ^ a) (r ^ b) (r ^ c)) k /
          PowerSeries.cfNum (entry12Den (r ^ a) (r ^ b) (r ^ c))
            (entry12Num (r ^ a) (r ^ b) (r ^ c)) k)) Filter.atTop
      (nhds (r ^ a * (TauCeti.qPochhammerInf (r ^ (b - a)) (r ^ (4 * c)) *
            TauCeti.qPochhammerInf (r ^ (2 * a + 3 * c)) (r ^ (4 * c))) /
        (TauCeti.qPochhammerInf (r ^ (2 * a + c)) (r ^ (4 * c)) *
          TauCeti.qPochhammerInf (r ^ (2 * b + c)) (r ^ (4 * c))))) := by
  intro c; obtain ⟨hab_lt, hq_lt, hden⟩ := entry12_pow_sum_hyps ha hr
  rw [← entry12_pow_sum_limit_val ha hab hr]
  exact tendsto_const_nhds.mul (entry12_tendsto_cfDen_div_cfNum hab_lt hq_lt hden)

private lemma entry12_pow_sum_tendsto_inv_cfConv_real {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let c := a + b
    Filter.Tendsto (fun k ↦ r ^ a * (1 - r ^ (b - a)) *
        (PowerSeries.cfConv (entry12Den (r ^ a) (r ^ b) (r ^ c))
          (entry12Num (r ^ a) (r ^ b) (r ^ c)) k)⁻¹) Filter.atTop
      (nhds (r ^ a * (TauCeti.qPochhammerInf (r ^ (b - a)) (r ^ (4 * c)) *
            TauCeti.qPochhammerInf (r ^ (2 * a + 3 * c)) (r ^ (4 * c))) /
        (TauCeti.qPochhammerInf (r ^ (2 * a + c)) (r ^ (4 * c)) *
          TauCeti.qPochhammerInf (r ^ (2 * b + c)) (r ^ (4 * c))))) := by
  intro c; have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  obtain ⟨hab_lt, hq_lt, hden⟩ := entry12_pow_sum_hyps ha hr
  have h1rc : 0 < 1 - r ^ c := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have hd : ∀ k, 0 < entry12Den (r ^ a) (r ^ b) (r ^ c) k := fun
    | 0 => by rw [entry12Den_pow_sum_zero]; exact h1rc
    | m + 1 => by rw [entry12Den_pow_sum_succ]; exact mul_pos h1rc (by positivity)
  have hn : ∀ k, 0 ≤ entry12Num (r ^ a) (r ^ b) (r ^ c) k := fun k ↦ by
    rw [entry12Num_pow_sum]
    exact mul_nonneg (mul_nonneg (pow_nonneg hr0 c) (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)))
      (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le))
  rw [← entry12_pow_sum_limit_val ha hab hr]
  exact tendsto_const_nhds.mul (entry12_tendsto_inv_cfConv_of_pos hab_lt hq_lt hden hd hn)

/-- Continued fraction convergence for `S1Root` over any complete normed field `𝕜` for
$\lVert r \rVert < 1$. -/
theorem S1Root_tendsto_cf {r : 𝕜} (hr : ‖r‖ < 1) :
    Filter.Tendsto (fun k ↦ r * (1 - r ^ 12) *
        (PowerSeries.cfDen (S1CfDen r) (S1CfNum r) k /
          PowerSeries.cfNum (S1CfDen r) (S1CfNum r) k))
      Filter.atTop (nhds (S1Root r)) := by
  rw [S1CfDen_eq_entry12Den, S1CfNum_eq_entry12Num, S1Root_def]
  simpa only [pow_one] using
    entry12_pow_sum_tendsto_cfDen_div_cfNum (a := 1) (b := 13) (by decide) (by decide) hr

/-- Continued fraction convergence for `S2Root` over any complete normed field `𝕜` for
$\lVert r \rVert < 1$. -/
theorem S2Root_tendsto_cf {r : 𝕜} (hr : ‖r‖ < 1) :
    Filter.Tendsto (fun k ↦ r ^ 3 * (1 - r ^ 8) *
        (PowerSeries.cfDen (S2CfDen r) (S2CfNum r) k /
          PowerSeries.cfNum (S2CfDen r) (S2CfNum r) k))
      Filter.atTop (nhds (S2Root r)) := by
  rw [S2CfDen_eq_entry12Den, S2CfNum_eq_entry12Num, S2Root_def]
  exact entry12_pow_sum_tendsto_cfDen_div_cfNum (a := 3) (b := 11) (by decide) (by decide) hr

/-- Continued fraction convergence for `S3Root` over any complete normed field `𝕜` for
$\lVert r \rVert < 1$. -/
theorem S3Root_tendsto_cf {r : 𝕜} (hr : ‖r‖ < 1) :
    Filter.Tendsto (fun k ↦ r ^ 5 * (1 - r ^ 4) *
        (PowerSeries.cfDen (S3CfDen r) (S3CfNum r) k /
          PowerSeries.cfNum (S3CfDen r) (S3CfNum r) k))
      Filter.atTop (nhds (S3Root r)) := by
  rw [S3CfDen_eq_entry12Den, S3CfNum_eq_entry12Num, S3Root_def]
  exact entry12_pow_sum_tendsto_cfDen_div_cfNum (a := 5) (b := 9) (by decide) (by decide) hr

/-- Continued fraction convergence for `V1` over any complete normed field `𝕜` for
$\lVert q \rVert < 1$. -/
theorem V1_tendsto_cf {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun k ↦ q ^ 3 * (1 - q) *
        (PowerSeries.cfDen (V1CfDen q) (V1CfNum q) k /
          PowerSeries.cfNum (V1CfDen q) (V1CfNum q) k))
      Filter.atTop (nhds (V1 q)) := by
  rw [V1CfDen_eq_entry12Den, V1CfNum_eq_entry12Num, V1_def]
  have h := entry12_pow_sum_tendsto_cfDen_div_cfNum (a := 3) (b := 4) (by decide) (by decide) hq
  norm_num only at h; simpa only [pow_one] using h

/-- Continued fraction convergence for `V2` over any complete normed field `𝕜` for
$\lVert q \rVert < 1$. -/
theorem V2_tendsto_cf {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun k ↦ q ^ 2 * (1 - q ^ 3) *
        (PowerSeries.cfDen (V2CfDen q) (V2CfNum q) k /
          PowerSeries.cfNum (V2CfDen q) (V2CfNum q) k))
      Filter.atTop (nhds (V2 q)) := by
  rw [V2CfDen_eq_entry12Den, V2CfNum_eq_entry12Num, V2_def]
  exact entry12_pow_sum_tendsto_cfDen_div_cfNum (a := 2) (b := 5) (by decide) (by decide) hq

/-- Continued fraction convergence for `V3` over any complete normed field `𝕜` for
$\lVert q \rVert < 1$. -/
theorem V3_tendsto_cf {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun k ↦ q * (1 - q ^ 5) *
        (PowerSeries.cfDen (V3CfDen q) (V3CfNum q) k /
          PowerSeries.cfNum (V3CfDen q) (V3CfNum q) k))
      Filter.atTop (nhds (V3 q)) := by
  rw [V3CfDen_eq_entry12Den, V3CfNum_eq_entry12Num, V3_def]
  simpa only [pow_one] using
    entry12_pow_sum_tendsto_cfDen_div_cfNum (a := 1) (b := 6) (by decide) (by decide) hq

private lemma rpow_quarter_pow_four_mul' {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    (q ^ (1 / 4 : ℝ)) ^ (4 * k) = q ^ k := by
  have h4 : (q ^ (1 / 4 : ℝ)) ^ 4 = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num
  rw [pow_mul, h4]

/-- Real continued fraction convergence for `S1Real` over $\mathbb{R}$ for $0 \le q < 1$. -/
theorem S1Real_tendsto_cf {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun k ↦ q ^ (1 / 4 : ℝ) * (1 - q ^ 3) *
        (PowerSeries.cfConv (S1CfDen (q ^ (1 / 4 : ℝ))) (S1CfNum (q ^ (1 / 4 : ℝ))) k)⁻¹)
      Filter.atTop (nhds (S1Real q)) := by
  set r : ℝ := q ^ (1 / 4 : ℝ); have hr0 : 0 ≤ r := Real.rpow_nonneg hq0 _
  have hr1 : r < 1 := Real.rpow_lt_one hq0 hq1 (by norm_num)
  have h12 : 1 - q ^ 3 = 1 - r ^ 12 := by rw [rpow_quarter_pow_four_mul' hq0 3]
  rw [S1CfDen_eq_entry12Den, S1CfNum_eq_entry12Num, S1Real_def, S1Root_def, h12]
  simpa only [pow_one] using
    entry12_pow_sum_tendsto_inv_cfConv_real (a := 1) (b := 13) (by decide) (by decide) hr0 hr1

/-- Real continued fraction convergence for `S2Real` over $\mathbb{R}$ for $0 \le q < 1$. -/
theorem S2Real_tendsto_cf {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun k ↦ q ^ (3 / 4 : ℝ) * (1 - q ^ 2) *
        (PowerSeries.cfConv (S2CfDen (q ^ (1 / 4 : ℝ))) (S2CfNum (q ^ (1 / 4 : ℝ))) k)⁻¹)
      Filter.atTop (nhds (S2Real q)) := by
  set r : ℝ := q ^ (1 / 4 : ℝ); have hr0 : 0 ≤ r := Real.rpow_nonneg hq0 _
  have hr1 : r < 1 := Real.rpow_lt_one hq0 hq1 (by norm_num)
  have h3 : q ^ (3 / 4 : ℝ) = r ^ 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
  have h8 : 1 - q ^ 2 = 1 - r ^ 8 := by rw [rpow_quarter_pow_four_mul' hq0 2]
  rw [S2CfDen_eq_entry12Den, S2CfNum_eq_entry12Num, S2Real_def, S2Root_def, h3, h8]
  exact entry12_pow_sum_tendsto_inv_cfConv_real (a := 3) (b := 11) (by decide) (by decide) hr0 hr1

/-- Real continued fraction convergence for `S3Real` over $\mathbb{R}$ for $0 \le q < 1$. -/
theorem S3Real_tendsto_cf {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun k ↦ q ^ (5 / 4 : ℝ) * (1 - q) *
        (PowerSeries.cfConv (S3CfDen (q ^ (1 / 4 : ℝ))) (S3CfNum (q ^ (1 / 4 : ℝ))) k)⁻¹)
      Filter.atTop (nhds (S3Real q)) := by
  set r : ℝ := q ^ (1 / 4 : ℝ); have hr0 : 0 ≤ r := Real.rpow_nonneg hq0 _
  have hr1 : r < 1 := Real.rpow_lt_one hq0 hq1 (by norm_num)
  have h5 : q ^ (5 / 4 : ℝ) = r ^ 5 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
  have h4 : 1 - q = 1 - r ^ 4 := by
    rw [show r ^ 4 = q by simpa only [pow_one] using rpow_quarter_pow_four_mul' hq0 1]
  rw [S3CfDen_eq_entry12Den, S3CfNum_eq_entry12Num, S3Real_def, S3Root_def, h5, h4]
  exact entry12_pow_sum_tendsto_inv_cfConv_real (a := 5) (b := 9) (by decide) (by decide) hr0 hr1

/-- Real continued fraction convergence for `V1` over $\mathbb{R}$ for $0 \le q < 1$. -/
theorem V1_tendsto_cfConv_real {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun k ↦ q ^ 3 * (1 - q) * (PowerSeries.cfConv (V1CfDen q) (V1CfNum q) k)⁻¹)
      Filter.atTop (nhds (V1 q)) := by
  rw [V1CfDen_eq_entry12Den, V1CfNum_eq_entry12Num, V1_def]
  have h := entry12_pow_sum_tendsto_inv_cfConv_real
    (a := 3) (b := 4) (by decide) (by decide) hq0 hq1
  norm_num only at h; simpa only [pow_one] using h

/-- Real continued fraction convergence for `V2` over $\mathbb{R}$ for $0 \le q < 1$. -/
theorem V2_tendsto_cfConv_real {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun k ↦ q ^ 2 * (1 - q ^ 3) * (PowerSeries.cfConv (V2CfDen q) (V2CfNum q) k)⁻¹)
      Filter.atTop (nhds (V2 q)) := by
  rw [V2CfDen_eq_entry12Den, V2CfNum_eq_entry12Num, V2_def]
  exact entry12_pow_sum_tendsto_inv_cfConv_real (a := 2) (b := 5) (by decide) (by decide) hq0 hq1

/-- Real continued fraction convergence for `V3` over $\mathbb{R}$ for $0 \le q < 1$. -/
theorem V3_tendsto_cfConv_real {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun k ↦ q * (1 - q ^ 5) * (PowerSeries.cfConv (V3CfDen q) (V3CfNum q) k)⁻¹)
      Filter.atTop (nhds (V3 q)) := by
  rw [V3CfDen_eq_entry12Den, V3CfNum_eq_entry12Num, V3_def]
  simpa only [pow_one] using
    entry12_pow_sum_tendsto_inv_cfConv_real (a := 1) (b := 6) (by decide) (by decide) hq0 hq1

end AnalyticLimits

/-! ### Part 4: Formal Power Series Entry 12 and `(1.10)`--`(1.15)` in `A⟦X⟧` -/

section FormalPowerSeries

private lemma map_qPochhammer {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a q : R)
    (n : ℕ) : φ (TauCeti.qPochhammer a q n) = TauCeti.qPochhammer (φ a) (φ q) n := by
  simp [TauCeti.qPochhammer_def]

private lemma map_entry12Den {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b q : R)
    (k : ℕ) : φ (entry12Den a b q k) = entry12Den (φ a) (φ b) (φ q) k := by cases k <;> simp

private lemma map_entry12Num {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b q : R)
    (k : ℕ) : φ (entry12Num a b q k) = entry12Num (φ a) (φ b) (φ q) k := by simp

private lemma entry12_isUnit_den_and_zero_num {R : Type*} [CommRing R] {α β γ : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    (∀ k, IsUnit (PowerSeries.constantCoeff
      (entry12Den ((PowerSeries.X : R⟦X⟧) ^ α) (PowerSeries.X ^ β) (PowerSeries.X ^ γ) k))) ∧
    (∀ k, PowerSeries.constantCoeff
      (entry12Num ((PowerSeries.X : R⟦X⟧) ^ α) (PowerSeries.X ^ β) (PowerSeries.X ^ γ) k) = 0) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · cases k with
    | zero =>
      simp only [entry12Den_zero, map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X,
        zero_pow hα.ne', zero_pow hβ.ne', mul_zero, sub_zero]; exact isUnit_one
    | succ k =>
      simp only [entry12Den_succ, map_mul, map_sub, map_add, map_one, map_pow,
        PowerSeries.constantCoeff_X, zero_pow hα.ne', zero_pow hβ.ne', zero_pow hγ.ne',
        zero_pow (by omega : 2 * (k + 1) ≠ 0), mul_zero, sub_zero, zero_add, mul_one]
      exact isUnit_one
  · simp only [entry12Num_def, map_mul, map_sub, map_pow, PowerSeries.constantCoeff_X,
      zero_pow hα.ne', zero_pow hβ.ne', zero_pow hγ.ne', zero_pow (by omega : 2 * k + 1 ≠ 0),
      mul_zero, sub_self]

private lemma X_pow_dvd_one_sub_mul_pow_sub_one {R : Type*} [CommRing R] {s d : ℕ}
    (n i : ℕ) (hi : n < d * i) :
    (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (1 - (PowerSeries.X : R⟦X⟧) ^ s * ((PowerSeries.X : R⟦X⟧) ^ d) ^ i) - 1 := by
  rw [sub_sub_cancel_left, ← pow_mul, ← pow_add]
  exact dvd_neg.mpr (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega))

private lemma coeff_tprod_one_sub_X_pow_eq_prod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {s d : ℕ} (hd : 0 < d) {M n : ℕ} (hn : n < d * M) :
    PowerSeries.coeff n (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ s * (PowerSeries.X ^ d) ^ k)) =
      PowerSeries.coeff n
        (∏ k ∈ Finset.range M, (1 - (PowerSeries.X : R⟦X⟧) ^ s * (PowerSeries.X ^ d) ^ k)) := by
  let g : ℕ → R⟦X⟧ := fun k ↦ 1 - PowerSeries.X ^ s * (PowerSeries.X ^ d) ^ k
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (g := g)
    (fun m ↦ Finset.range (m + 1)) fun m i hi ↦ by
      have hmi : m + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      exact X_pow_dvd_one_sub_mul_pow_sub_one m i (by nlinarith)
  rw [hp.tprod_eq, PowerSeries.coeff_mk]
  have h1 := PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (g := g)
    (Finset.range_mono (le_max_left (n + 1) M)) fun i hi ↦ by
      have hni : n + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
      exact X_pow_dvd_one_sub_mul_pow_sub_one n i (by nlinarith)
  have h2 := PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (g := g)
    (Finset.range_mono (le_max_right (n + 1) M)) fun i hi ↦ by
      have hMi : M ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
      exact X_pow_dvd_one_sub_mul_pow_sub_one n i (by nlinarith)
  exact h1.symm.trans h2

private lemma map_tprod_one_sub_X_pow {R S : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [CommRing S] [TopologicalSpace S] [T2Space S] (φ : R →+* S) {s d : ℕ} (hd : 0 < d) :
    PowerSeries.map φ (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ s * (PowerSeries.X ^ d) ^ k)) =
      ∏' k : ℕ, (1 - (PowerSeries.X : S⟦X⟧) ^ s * (PowerSeries.X ^ d) ^ k) := by
  ext n; have hn : n < d * (n + 1) := by nlinarith
  rw [PowerSeries.coeff_map, coeff_tprod_one_sub_X_pow_eq_prod hd hn,
    coeff_tprod_one_sub_X_pow_eq_prod hd hn, ← PowerSeries.coeff_map, map_prod]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by simp

private lemma one_sub_mul_tprod_one_sub_X_pow_shift {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {s d : ℕ} (hd : 0 < d) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ s) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (s + d) * (PowerSeries.X ^ d) ^ k)) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ s * (PowerSeries.X ^ d) ^ k) := by
  ext n; let x : R⟦X⟧ := PowerSeries.X
  let P1 : R⟦X⟧ := ∏' k : ℕ, (1 - x ^ (s + d) * (x ^ d) ^ k)
  let P0 : R⟦X⟧ := ∏' k : ℕ, (1 - x ^ s * (x ^ d) ^ k)
  let F1 : R⟦X⟧ := ∏ k ∈ Finset.range (n + 1), (1 - x ^ (s + d) * (x ^ d) ^ k)
  let F0 : R⟦X⟧ := ∏ k ∈ Finset.range (n + 2), (1 - x ^ s * (x ^ d) ^ k)
  have h1 : x ^ (n + 1) ∣ P1 - F1 := by
    rw [PowerSeries.X_pow_dvd_iff]; intro m hm
    rw [map_sub, coeff_tprod_one_sub_X_pow_eq_prod hd (M := n + 1) (by nlinarith), sub_self]
  have h2 : x ^ (n + 1) ∣ P0 - F0 := by
    rw [PowerSeries.X_pow_dvd_iff]; intro m hm
    rw [map_sub, coeff_tprod_one_sub_X_pow_eq_prod hd (M := n + 2) (by nlinarith), sub_self]
  have hprod : (1 - x ^ s) * F1 = F0 := by
    dsimp only [F1, F0]; symm; rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [pow_succ', pow_add, mul_assoc]
  have hdiff : x ^ (n + 1) ∣ (1 - x ^ s) * P1 - P0 := by
    rw [show (1 - x ^ s) * P1 - P0 = (1 - x ^ s) * (P1 - F1) - (P0 - F0) by
      linear_combination hprod]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) h2
  have hzero := (PowerSeries.X_pow_dvd_iff.mp hdiff) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hzero; exact hzero

private lemma real_qPochhammer_bounds {u w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) (M : ℕ) :
    0 ≤ TauCeti.qPochhammerInf u w ∧ TauCeti.qPochhammerInf u w ≤ 1 ∧
      0 ≤ TauCeti.qPochhammer u w M ∧ TauCeti.qPochhammer u w M ≤ 1 ∧
      |TauCeti.qPochhammer u w M - TauCeti.qPochhammerInf u w| ≤ 2 * u * w ^ M := by
  have hw_norm : ‖w‖ < 1 := by rw [Real.norm_of_nonneg hw0]; linarith
  have hmem : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ k : ℕ,
      0 ≤ TauCeti.qPochhammer a w k ∧ TauCeti.qPochhammer a w k ≤ 1 := fun a ha0 ha1 k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ]
      have hwk : 0 ≤ w ^ k := pow_nonneg hw0 k
      have hwk1 : w ^ k ≤ 1 := pow_le_one₀ hw0 (by linarith)
      have h1 : 0 ≤ a * w ^ k := mul_nonneg ha0 hwk
      have h2 : a * w ^ k ≤ 1 := (mul_le_mul_of_nonneg_left hwk1 ha0).trans (by linarith)
      exact ⟨mul_nonneg ih.1 (by linarith), by nlinarith only [ih.1, ih.2, h1, h2]⟩
  have hinf0 : 0 ≤ TauCeti.qPochhammerInf u w :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hw_norm u)
      (Filter.Eventually.of_forall fun k ↦ (hmem u hu0 (by linarith) k).1)
  have hinf1 : TauCeti.qPochhammerInf u w ≤ 1 :=
    le_of_tendsto (TauCeti.tendsto_qPochhammer hw_norm u)
      (Filter.Eventually.of_forall fun k ↦ (hmem u hu0 (by linarith) k).2)
  have hbern : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ k : ℕ,
      1 - a * ∑ j ∈ Finset.range k, w ^ j ≤ TauCeti.qPochhammer a w k := fun a ha0 ha1 k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, TauCeti.qPochhammer_succ]
      have hwk0 : 0 ≤ w ^ k := pow_nonneg hw0 k
      have hwk1 : w ^ k ≤ 1 := pow_le_one₀ hw0 (by linarith)
      have hfac : 0 ≤ 1 - a * w ^ k := by nlinarith only [ha0, ha1, hwk0, hwk1]
      have hs0 : 0 ≤ a * ∑ j ∈ Finset.range k, w ^ j :=
        mul_nonneg ha0 (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hw0 _)
      nlinarith only [ih, hfac, hs0, mul_nonneg ha0 hwk0]
  have huM0 : 0 ≤ u * w ^ M := mul_nonneg hu0 (pow_nonneg hw0 M)
  have huM1 : u * w ^ M ≤ 1 := by
    have h1 : w ^ M ≤ 1 := pow_le_one₀ hw0 (by linarith); nlinarith only [hu0, hu1, h1]
  have htail_ge : 1 - 2 * (u * w ^ M) ≤ TauCeti.qPochhammerInf (u * w ^ M) w := by
    refine ge_of_tendsto (TauCeti.tendsto_qPochhammer hw_norm (u * w ^ M))
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hsum_le : ∑ j ∈ Finset.range k, w ^ j ≤ 2 :=
      calc ∑ j ∈ Finset.range k, w ^ j
          ≤ ∑' j : ℕ, w ^ j := (summable_geometric_of_lt_one hw0 (by linarith)).sum_le_tsum _
            fun _ _ ↦ pow_nonneg hw0 _
        _ = (1 - w)⁻¹ := tsum_geometric_of_lt_one hw0 (by linarith)
        _ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hb := hbern (u * w ^ M) huM0 huM1 k; nlinarith only [hb, hsum_le, huM0]
  have htail_le : TauCeti.qPochhammerInf (u * w ^ M) w ≤ 1 :=
    le_of_tendsto (TauCeti.tendsto_qPochhammer hw_norm (u * w ^ M))
      (Filter.Eventually.of_forall fun k ↦ (hmem (u * w ^ M) huM0 huM1 k).2)
  have hM := hmem u hu0 (by linarith) M
  refine ⟨hinf0, hinf1, hM.1, hM.2, ?_⟩
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hw_norm u M,
    show TauCeti.qPochhammer u w M - TauCeti.qPochhammer u w M *
        TauCeti.qPochhammerInf (u * w ^ M) w =
      TauCeti.qPochhammer u w M * (1 - TauCeti.qPochhammerInf (u * w ^ M) w) by ring,
    abs_of_nonneg (mul_nonneg hM.1 (by linarith))]
  nlinarith only [hM.1, hM.2, htail_ge, htail_le, huM0]

private lemma real_cfNum_bounds {d n : ℕ → ℝ} (hd_lo : ∀ k, 3 / 4 ≤ d k) (hd_hi : ∀ k, d k ≤ 2)
    (hn : ∀ k, |n k| ≤ 1 / 16) :
    (∀ k, (1 / 2 : ℝ) ^ (k + 1) ≤ PowerSeries.cfNum d n k ∧
        (1 / 2 : ℝ) * PowerSeries.cfNum d n k ≤ PowerSeries.cfNum d n (k + 1)) ∧
      (∀ k, |PowerSeries.cfNum d n k| ≤ 3 ^ (k + 1)) ∧
      (∀ k, |PowerSeries.cfDen d n k| ≤ 3 ^ (k + 1)) := by
  have hlo : ∀ k, (1 / 2 : ℝ) ^ (k + 1) ≤ PowerSeries.cfNum d n k ∧
      (1 / 2 : ℝ) * PowerSeries.cfNum d n k ≤ PowerSeries.cfNum d n (k + 1) := fun k ↦ by
    induction k with
    | zero =>
      have hd0 := hd_lo 0; have hd1 := hd_lo 1; have hn0 := (abs_le.mp (hn 0)).1
      rw [PowerSeries.cfNum_zero, PowerSeries.cfNum_one]; constructor <;> nlinarith
    | succ k ih =>
      have hdk := hd_lo (k + 2); have hnk := (abs_le.mp (hn (k + 1))).1
      have hpos : 0 < PowerSeries.cfNum d n k := lt_of_lt_of_le (by positivity) ih.1
      refine ⟨by calc (1 / 2 : ℝ) ^ (k + 2) = (1 / 2) * (1 / 2) ^ (k + 1) := by ring
            _ ≤ (1 / 2) * PowerSeries.cfNum d n k := by linarith [ih.1]
            _ ≤ PowerSeries.cfNum d n (k + 1) := ih.2, ?_⟩
      rw [PowerSeries.cfNum_succ_succ]
      nlinarith only [ih.2, hdk, mul_le_mul_of_nonneg_right hnk hpos.le, hpos]
  have hup : ∀ X : ℕ → ℝ, |X 0| ≤ 3 → |X 1| ≤ 9 →
      (∀ k, X (k + 2) = d (k + 2) * X (k + 1) + n (k + 1) * X k) →
      ∀ k, |X k| ≤ 3 ^ (k + 1) := fun X h0 h1 hrec k ↦ by
    induction k using Nat.twoStepInduction with
    | zero => simpa using h0
    | one => norm_num; exact h1
    | more k ih0 ih1 =>
      rw [hrec k]
      have hda : |d (k + 2)| ≤ 2 := abs_le.mpr ⟨by linarith [hd_lo (k + 2)], hd_hi (k + 2)⟩
      calc |d (k + 2) * X (k + 1) + n (k + 1) * X k|
          ≤ |d (k + 2)| * |X (k + 1)| + |n (k + 1)| * |X k| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 2 * 3 ^ (k + 2) + (1 / 16) * 3 ^ (k + 1) := add_le_add
            (mul_le_mul hda ih1 (abs_nonneg _) (by norm_num))
            (mul_le_mul (hn (k + 1)) ih0 (abs_nonneg _) (by norm_num))
        _ ≤ 3 ^ (k + 3) := by
            have : (0 : ℝ) ≤ 3 ^ (k + 1) := by positivity
            rw [show (3 : ℝ) ^ (k + 3) = 9 * 3 ^ (k + 1) by ring,
              show (3 : ℝ) ^ (k + 2) = 3 * 3 ^ (k + 1) by ring]; linarith
  refine ⟨hlo, hup _ ?_ ?_ (PowerSeries.cfNum_succ_succ d n),
      hup _ (by simp) ?_ (PowerSeries.cfDen_succ_succ d n)⟩
  · rw [PowerSeries.cfNum_zero]
    exact (abs_le.mpr ⟨by linarith [hd_lo 0], hd_hi 0⟩).trans (by norm_num)
  · rw [PowerSeries.cfNum_one]
    have hd0 : |d 0| ≤ 2 := abs_le.mpr ⟨by linarith [hd_lo 0], hd_hi 0⟩
    have hd1 : |d 1| ≤ 2 := abs_le.mpr ⟨by linarith [hd_lo 1], hd_hi 1⟩
    calc |d 0 * d 1 + n 0| ≤ |d 0| * |d 1| + |n 0| := (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ 2 * 2 + 1 / 16 := add_le_add (mul_le_mul hd0 hd1 (abs_nonneg _) (by norm_num)) (hn 0)
      _ ≤ 9 := by norm_num
  · rw [PowerSeries.cfDen_one]
    exact (abs_le.mpr ⟨by linarith [hd_lo 1], hd_hi 1⟩).trans (by norm_num)

private lemma poly_coeff_eq_zero_of_eval_le (H : Polynomial ℤ) (M : ℕ)
    (hbound : ∃ C > (0 : ℝ), ∀ t : ℝ, 0 < t → t < 1 / 8 →
      |Polynomial.eval₂ (Int.castRingHom ℝ) t H| ≤ C * t ^ M) :
    ∀ j < M, H.coeff j = 0 := by
  obtain ⟨C, hC0, hC⟩ := hbound; intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjM
    by_cases hjdeg : j < H.natDegree + 1
    · let B : ℝ := ∑ i ∈ Finset.range (H.natDegree + 1), |(H.coeff i : ℝ)|
      have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hstep : ∀ t : ℝ, 0 < t → t < 1 / 8 → |(H.coeff j : ℝ)| ≤ (C + B) * t := by
        intro t ht0 ht8; have ht1 : t ≤ 1 := by linarith
        have heval : Polynomial.eval₂ (Int.castRingHom ℝ) t H =
            ∑ i ∈ Finset.range (H.natDegree + 1), (H.coeff i : ℝ) * t ^ i := by
          simpa only [eq_intCast] using Polynomial.eval₂_eq_sum_range (Int.castRingHom ℝ) t (p := H)
        have hsum_tail : |Polynomial.eval₂ (Int.castRingHom ℝ) t H - (H.coeff j : ℝ) * t ^ j| ≤
            B * t ^ (j + 1) := by
          rw [heval, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hjdeg), add_sub_cancel_left]
          calc |∑ i ∈ (Finset.range (H.natDegree + 1)).erase j, (H.coeff i : ℝ) * t ^ i|
              ≤ ∑ i ∈ (Finset.range (H.natDegree + 1)).erase j, |(H.coeff i : ℝ) * t ^ i| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ (Finset.range (H.natDegree + 1)).erase j,
                  |(H.coeff i : ℝ)| * t ^ (j + 1) := Finset.sum_le_sum fun i hi ↦ by
                rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hlt | hgt
                · rw [ih i hlt (by omega)]; simp
                · rw [abs_mul, abs_pow, abs_of_pos ht0]
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_of_le_one ht0.le ht1 hgt) (abs_nonneg _)
            _ = (∑ i ∈ (Finset.range (H.natDegree + 1)).erase j, |(H.coeff i : ℝ)|) *
                  t ^ (j + 1) := by rw [Finset.sum_mul]
            _ ≤ B * t ^ (j + 1) := mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _)
                  fun _ _ _ ↦ abs_nonneg _) (pow_nonneg ht0.le _)
        have htri : |(H.coeff j : ℝ)| * t ^ j ≤ (C + B) * t ^ (j + 1) := by
          have h1 := abs_sub_le (0 : ℝ) (Polynomial.eval₂ (Int.castRingHom ℝ) t H)
            ((H.coeff j : ℝ) * t ^ j)
          rw [zero_sub, abs_neg, zero_sub, abs_neg, abs_mul, abs_pow, abs_of_pos ht0] at h1
          have hpow_le : t ^ M ≤ t ^ (j + 1) := pow_le_pow_of_le_one ht0.le ht1 hjM
          nlinarith only [h1, hsum_tail, hC t ht0 ht8, hpow_le, hC0]
        rw [pow_succ, ← mul_assoc] at htri
        exact le_of_mul_le_mul_right (by linarith) (pow_pos ht0 j)
      let t0 : ℝ := min (1 / 16) (1 / (2 * (C + B + 1)))
      have hlt1 : |(H.coeff j : ℝ)| < 1 :=
        calc |(H.coeff j : ℝ)| ≤ (C + B) * t0 := hstep t0 (lt_min (by norm_num) (by positivity))
              (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
          _ ≤ (C + B) * (1 / (2 * (C + B + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
          _ < 1 := by rw [mul_one_div, div_lt_one (by linarith)]; linarith
      rw [← Int.cast_abs] at hlt1
      have hlt_int : |H.coeff j| < 1 := by exact_mod_cast hlt1
      rw [abs_lt] at hlt_int; omega
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma real_qPochhammer_pair_err {u1 u2 w t : ℝ} (hu10 : 0 ≤ u1) (hu11 : u1 ≤ 1 / 2)
    (hu20 : 0 ≤ u2) (hu21 : u2 ≤ 1 / 2) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) (ht0 : 0 ≤ t)
    {M : ℕ} (hwM : w ^ M ≤ t ^ M) :
    |TauCeti.qPochhammer u1 w M * TauCeti.qPochhammer u2 w M -
        TauCeti.qPochhammerInf u1 w * TauCeti.qPochhammerInf u2 w| ≤ 4 * t ^ M := by
  obtain ⟨hi10, hi11, _, _, he1⟩ := real_qPochhammer_bounds hu10 hu11 hw0 hw1 M
  obtain ⟨_, _, hm20, hm21, he2⟩ := real_qPochhammer_bounds hu20 hu21 hw0 hw1 M
  have hwM0 : 0 ≤ w ^ M := pow_nonneg hw0 M; have htM0 : 0 ≤ t ^ M := pow_nonneg ht0 M
  rw [show TauCeti.qPochhammer u1 w M * TauCeti.qPochhammer u2 w M -
        TauCeti.qPochhammerInf u1 w * TauCeti.qPochhammerInf u2 w =
      (TauCeti.qPochhammer u1 w M - TauCeti.qPochhammerInf u1 w) * TauCeti.qPochhammer u2 w M +
      TauCeti.qPochhammerInf u1 w *
        (TauCeti.qPochhammer u2 w M - TauCeti.qPochhammerInf u2 w) by ring]
  have h1 : |(TauCeti.qPochhammer u1 w M - TauCeti.qPochhammerInf u1 w) *
      TauCeti.qPochhammer u2 w M| ≤ 2 * t ^ M := by
    rw [abs_mul, abs_of_nonneg hm20]
    have h := mul_le_mul he1 hm21 hm20 (by positivity)
    nlinarith only [h, hu10, hu11, hwM, hwM0, htM0]
  have h2 : |TauCeti.qPochhammerInf u1 w *
      (TauCeti.qPochhammer u2 w M - TauCeti.qPochhammerInf u2 w)| ≤ 2 * t ^ M := by
    rw [abs_mul, abs_of_nonneg hi10]
    have h := mul_le_mul hi11 he2 (abs_nonneg _) zero_le_one
    nlinarith only [h, hu20, hu21, hwM, hwM0, htM0]
  exact (abs_add_le _ _).trans (by linarith)

private lemma entry12_poly_eval_bound {α β γ : ℕ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (M : ℕ) {t : ℝ} (ht0 : 0 < t) (ht8 : t < 1 / 8) :
    let dP : ℕ → Polynomial ℤ :=
      entry12Den (Polynomial.X ^ α) (Polynomial.X ^ β) (Polynomial.X ^ γ)
    let nP : ℕ → Polynomial ℤ :=
      entry12Num (Polynomial.X ^ α) (Polynomial.X ^ β) (Polynomial.X ^ γ)
    let PnumP : Polynomial ℤ :=
      TauCeti.qPochhammer (Polynomial.X ^ (2 * α + 3 * γ)) (Polynomial.X ^ (4 * γ)) M *
        TauCeti.qPochhammer (Polynomial.X ^ (2 * β + 3 * γ)) (Polynomial.X ^ (4 * γ)) M
    let PdenP : Polynomial ℤ :=
      TauCeti.qPochhammer (Polynomial.X ^ (2 * α + γ)) (Polynomial.X ^ (4 * γ)) M *
        TauCeti.qPochhammer (Polynomial.X ^ (2 * β + γ)) (Polynomial.X ^ (4 * γ)) M
    |Polynomial.eval₂ (Int.castRingHom ℝ) t
        (PnumP * PowerSeries.cfNum dP nP M - PdenP * PowerSeries.cfDen dP nP M)| ≤
      ((8 + 4 * 16 ^ (M + 1)) * 3 ^ (M + 1) + 1) * t ^ M := by
  intro dP nP PnumP PdenP
  let φ : Polynomial ℤ →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) t
  have hφX : φ Polynomial.X = t := Polynomial.eval₂_X _ _
  let aR : ℝ := t ^ α; let bR : ℝ := t ^ β; let qR : ℝ := t ^ γ
  let dR := entry12Den aR bR qR; let nR := entry12Num aR bR qR
  let NR := PowerSeries.cfNum dR nR; let DR := PowerSeries.cfDen dR nR
  let PnumI := TauCeti.qPochhammerInf (aR ^ 2 * qR ^ 3) (qR ^ 4) *
    TauCeti.qPochhammerInf (bR ^ 2 * qR ^ 3) (qR ^ 4)
  let PdenI := TauCeti.qPochhammerInf (aR ^ 2 * qR) (qR ^ 4) *
    TauCeti.qPochhammerInf (bR ^ 2 * qR) (qR ^ 4)
  have ht1 : t ≤ 1 := by linarith
  have hpow_le_t : ∀ s : ℕ, 0 < s → t ^ s ≤ t := fun s hs ↦ by
    simpa only [pow_one] using pow_le_pow_of_le_one ht0.le ht1 hs
  have ha_le : aR ≤ t := hpow_le_t α hα; have hb_le : bR ≤ t := hpow_le_t β hβ
  have hq_le : qR ≤ t := hpow_le_t γ hγ; have ha0 : 0 < aR := pow_pos ht0 α
  have hb0 : 0 < bR := pow_pos ht0 β; have hq0 : 0 < qR := pow_pos ht0 γ
  have hab64 : aR * bR ≤ 1 / 64 := by nlinarith only [ha0, hb0, ha_le, hb_le, ht8]
  have hd_lo : ∀ k, 3 / 4 ≤ dR k := fun
    | 0 => by simp only [dR, entry12Den_zero]; linarith
    | k + 1 => by
      simp only [dR, entry12Den_succ]
      have : 0 ≤ (1 - aR * bR) * qR ^ (2 * (k + 1)) := mul_nonneg (by linarith) (by positivity)
      linarith
  have hd_hi : ∀ k, dR k ≤ 2 := fun
    | 0 => by simp only [dR, entry12Den_zero]; linarith [mul_pos ha0 hb0]
    | k + 1 => by
      simp only [dR, entry12Den_succ]
      have hqk : qR ^ (2 * (k + 1)) ≤ 1 := pow_le_one₀ hq0.le (by linarith)
      nlinarith only [hqk, ha0, hb0, hab64]
  have hn_t : ∀ k, |nR k| ≤ 4 * t ^ 2 := fun k ↦ by
    simp only [nR, entry12Num_def, abs_mul]
    have hqk0 : 0 ≤ qR ^ (2 * k + 1) := pow_nonneg hq0.le _
    have hqk1 : qR ^ (2 * k + 1) ≤ 1 := pow_le_one₀ hq0.le (by linarith)
    have h1 : |aR - bR * qR ^ (2 * k + 1)| ≤ 2 * t := by
      rw [abs_le]; constructor <;> nlinarith only [ha0, hb0, ha_le, hb_le, hqk0, hqk1]
    have h2 : |bR - aR * qR ^ (2 * k + 1)| ≤ 2 * t := by
      rw [abs_le]; constructor <;> nlinarith only [ha0, hb0, ha_le, hb_le, hqk0, hqk1]
    nlinarith only [h1, h2, abs_nonneg (aR - bR * qR ^ (2 * k + 1)),
      abs_nonneg (bR - aR * qR ^ (2 * k + 1)), ht0]
  obtain ⟨hN_lo, hN_up, hD_up⟩ := real_cfNum_bounds hd_lo hd_hi
    (fun k ↦ (hn_t k).trans (by nlinarith only [ht0, ht8]))
  have hab_norm : ‖aR * bR‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; linarith
  have hq_norm : ‖qR‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; linarith
  have hq4_norm : ‖qR ^ 4‖ < 1 := norm_pow_lt_one_of_pos' hq_norm (by decide)
  have hq4_le_q : qR ^ 4 ≤ qR := by
    simpa only [pow_one] using pow_le_pow_of_le_one hq0.le (by linarith) (by decide : 1 ≤ 4)
  have hq4_le : qR ^ 4 ≤ 1 / 2 := by linarith
  have hq4M_le : (qR ^ 4) ^ M ≤ t ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
  have ha2q : aR ^ 2 * qR ≤ 1 / 2 := by
    have h1 : aR ^ 2 ≤ 1 := pow_le_one₀ ha0.le (by linarith); nlinarith only [h1, hq0, hq_le, ht8]
  have hb2q : bR ^ 2 * qR ≤ 1 / 2 := by
    have h1 : bR ^ 2 ≤ 1 := pow_le_one₀ hb0.le (by linarith); nlinarith only [h1, hq0, hq_le, ht8]
  have hq3_le : qR ^ 3 ≤ qR := by
    simpa only [pow_one] using pow_le_pow_of_le_one hq0.le (by linarith) (by decide : 1 ≤ 3)
  have ha2q3 : aR ^ 2 * qR ^ 3 ≤ 1 / 2 := by nlinarith only [ha2q, hq3_le, sq_nonneg aR]
  have hb2q3 : bR ^ 2 * qR ^ 3 ≤ 1 / 2 := by nlinarith only [hb2q, hq3_le, sq_nonneg bR]
  have hden_ne : PdenI ≠ 0 := mul_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4_norm <| by
      rw [Real.norm_of_nonneg (by positivity)]; linarith)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4_norm <| by
      rw [Real.norm_of_nonneg (by positivity)]; linarith)
  have hconv : Filter.Tendsto (fun k ↦ DR k / NR k) Filter.atTop (nhds (PnumI / PdenI)) :=
    entry12_tendsto_cfDen_div_cfNum hab_norm hq_norm hden_ne
  have hstep_diff : ∀ k, |DR (k + 1) / NR (k + 1) - DR k / NR k| ≤
      2 * (16 * t ^ 2) ^ (k + 1) := fun k ↦ by
    have hNk : 0 < NR k := lt_of_lt_of_le (by positivity) (hN_lo k).1
    have hNk1 : 0 < NR (k + 1) := lt_of_lt_of_le (by positivity) (hN_lo (k + 1)).1
    have hdiff_eq : DR (k + 1) / NR (k + 1) - DR k / NR k =
        -((-1 : ℝ) ^ k * ∏ j ∈ Finset.range (k + 1), nR j) / (NR k * NR (k + 1)) := by
      have hew := PowerSeries.cfNum_succ_mul_cfDen_sub dR nR k
      field_simp [hNk.ne', hNk1.ne']; linear_combination -hew
    rw [hdiff_eq, abs_div, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (mul_pos hNk hNk1), Finset.abs_prod]
    have hprod_le : ∀ m : ℕ, (∏ j ∈ Finset.range m, |nR j|) ≤ (4 * t ^ 2) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul ih (hn_t m) (abs_nonneg _) (by positivity)
    have hden_ge : (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 2) ≤ NR k * NR (k + 1) :=
      mul_le_mul (hN_lo k).1 (hN_lo (k + 1)).1 (by positivity) hNk.le
    calc (∏ j ∈ Finset.range (k + 1), |nR j|) / (NR k * NR (k + 1))
        ≤ (4 * t ^ 2) ^ (k + 1) / ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 2)) :=
          div_le_div₀ (by positivity) (hprod_le (k + 1)) (by positivity) hden_ge
      _ = 2 * (16 * t ^ 2) ^ (k + 1) := by
          rw [show (1 / 2 : ℝ) ^ (k + 2) = (1 / 2) * (1 / 2) ^ (k + 1) by ring,
            show (1 / 2 : ℝ) ^ (k + 1) * ((1 / 2) * (1 / 2) ^ (k + 1)) =
              (1 / 2) * ((1 / 4 : ℝ) ^ (k + 1)) by rw [mul_left_comm, ← mul_pow]; norm_num]
          field_simp; rw [← mul_pow]; ring
  have htail_cf : |PnumI / PdenI - DR M / NR M| ≤ 4 * 16 ^ (M + 1) * t ^ M := by
    have hlim_dist : Filter.Tendsto (fun j : ℕ ↦ |DR (M + j) / NR (M + j) - DR M / NR M|)
        Filter.atTop (nhds |PnumI / PdenI - DR M / NR M|) :=
      ((hconv.comp (Filter.tendsto_add_atTop_nat M)).sub tendsto_const_nhds).abs.congr
        fun j ↦ by simp [add_comm]
    have hpart : ∀ j : ℕ, |DR (M + j) / NR (M + j) - DR M / NR M| ≤
        4 * (16 * t ^ 2) ^ (M + 1) := fun j ↦ by
      have hsum_bd : |DR (M + j) / NR (M + j) - DR M / NR M| ≤
          ∑ i ∈ Finset.range j, 2 * (16 * t ^ 2) ^ (M + i + 1) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ]
          have htri := abs_sub_le (DR (M + (j + 1)) / NR (M + (j + 1)))
            (DR (M + j) / NR (M + j)) (DR M / NR M)
          have hs := hstep_diff (M + j)
          rw [show M + j + 1 = M + (j + 1) by omega] at hs ⊢; linarith
      have h16t : 16 * t ^ 2 ≤ 1 / 2 := by nlinarith only [ht0, ht8]
      have hgeom : ∑ i ∈ Finset.range j, (16 * t ^ 2) ^ i ≤ 2 :=
        calc ∑ i ∈ Finset.range j, (16 * t ^ 2) ^ i
            ≤ ∑' i : ℕ, (16 * t ^ 2) ^ i :=
              (summable_geometric_of_lt_one (by positivity) (by linarith)).sum_le_tsum _
                fun _ _ ↦ by positivity
          _ = (1 - 16 * t ^ 2)⁻¹ := tsum_geometric_of_lt_one (by positivity) (by linarith)
          _ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hfac : (∑ i ∈ Finset.range j, 2 * (16 * t ^ 2) ^ (M + i + 1)) =
          2 * (16 * t ^ 2) ^ (M + 1) * ∑ i ∈ Finset.range j, (16 * t ^ 2) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show M + i + 1 = (M + 1) + i by omega, pow_add]; ring
      nlinarith only [hsum_bd, hfac, hgeom, show (0 : ℝ) ≤ 2 * (16 * t ^ 2) ^ (M + 1) by positivity]
    have hle := le_of_tendsto hlim_dist (Filter.Eventually.of_forall hpart)
    have ht_pow : (t ^ 2) ^ (M + 1) ≤ t ^ M := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one ht0.le ht1 (by omega)
    calc |PnumI / PdenI - DR M / NR M| ≤ 4 * (16 * t ^ 2) ^ (M + 1) := hle
      _ = 4 * 16 ^ (M + 1) * (t ^ 2) ^ (M + 1) := by rw [mul_pow]; ring
      _ ≤ 4 * 16 ^ (M + 1) * t ^ M := by gcongr
  have hpow3 : ∀ s, t ^ (2 * s + 3 * γ) = (t ^ s) ^ 2 * (t ^ γ) ^ 3 := fun s ↦ by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hpow1 : ∀ s, t ^ (2 * s + γ) = (t ^ s) ^ 2 * t ^ γ := fun s ↦ by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have hpow4 : t ^ (4 * γ) = (t ^ γ) ^ 4 := by rw [← pow_mul]; congr 1; ring
  have hPnum_err : |φ PnumP - PnumI| ≤ 4 * t ^ M := by
    rw [show φ PnumP = TauCeti.qPochhammer (aR ^ 2 * qR ^ 3) (qR ^ 4) M *
        TauCeti.qPochhammer (bR ^ 2 * qR ^ 3) (qR ^ 4) M by
      simp only [PnumP, map_mul, map_qPochhammer, map_pow, hφX, hpow3, hpow4, aR, bR, qR]]
    exact real_qPochhammer_pair_err (by positivity) ha2q3 (by positivity) hb2q3 (by positivity)
      hq4_le ht0.le hq4M_le
  have hPden_err : |φ PdenP - PdenI| ≤ 4 * t ^ M := by
    rw [show φ PdenP = TauCeti.qPochhammer (aR ^ 2 * qR) (qR ^ 4) M *
        TauCeti.qPochhammer (bR ^ 2 * qR) (qR ^ 4) M by
      simp only [PdenP, map_mul, map_qPochhammer, map_pow, hφX, hpow1, hpow4, aR, bR, qR]]
    exact real_qPochhammer_pair_err (by positivity) ha2q (by positivity) hb2q (by positivity)
      hq4_le ht0.le hq4M_le
  have hPden_le : |PdenI| ≤ 1 := by
    obtain ⟨h10, h11, _, _, _⟩ :=
      real_qPochhammer_bounds (by positivity) ha2q (by positivity) hq4_le M
    obtain ⟨h20, h21, _, _, _⟩ :=
      real_qPochhammer_bounds (by positivity) hb2q (by positivity) hq4_le M
    rw [abs_of_nonneg (mul_nonneg h10 h20)]; nlinarith only [h10, h11, h20, h21]
  have hφH : φ (PnumP * PowerSeries.cfNum dP nP M - PdenP * PowerSeries.cfDen dP nP M) =
      (φ PnumP - PnumI) * NR M + (PdenI - φ PdenP) * DR M +
        PdenI * NR M * (PnumI / PdenI - DR M / NR M) := by
    have hNM_ne : NR M ≠ 0 := (lt_of_lt_of_le (by positivity) (hN_lo M).1).ne'
    have hφd : ∀ k, φ (dP k) = dR k := fun k ↦ by simp [dP, dR, map_entry12Den, hφX, aR, bR, qR]
    have hφn : ∀ k, φ (nP k) = nR k := fun k ↦ by simp [nP, nR, hφX, aR, bR, qR]
    have hbase : φ (PnumP * PowerSeries.cfNum dP nP M - PdenP * PowerSeries.cfDen dP nP M) =
        φ PnumP * NR M - φ PdenP * DR M := by
      simp only [map_sub, map_mul, PowerSeries.map_cfNum, PowerSeries.map_cfDen, hφd, hφn, NR, DR]
    rw [hbase]; field_simp [hden_ne, hNM_ne]; ring
  change |φ _| ≤ _; rw [hφH]
  have hT1 : |(φ PnumP - PnumI) * NR M| ≤ 4 * t ^ M * 3 ^ (M + 1) := by
    rw [abs_mul]; exact mul_le_mul hPnum_err (hN_up M) (abs_nonneg _) (by positivity)
  have hT2 : |(PdenI - φ PdenP) * DR M| ≤ 4 * t ^ M * 3 ^ (M + 1) := by
    rw [abs_mul, abs_sub_comm]; exact mul_le_mul hPden_err (hD_up M) (abs_nonneg _) (by positivity)
  have hT3 : |PdenI * NR M * (PnumI / PdenI - DR M / NR M)| ≤
      1 * 3 ^ (M + 1) * (4 * 16 ^ (M + 1) * t ^ M) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hPden_le (hN_up M) (abs_nonneg _) zero_le_one) htail_cf
      (abs_nonneg _) (by positivity)
  calc |(φ PnumP - PnumI) * NR M + (PdenI - φ PdenP) * DR M +
          PdenI * NR M * (PnumI / PdenI - DR M / NR M)|
      ≤ |(φ PnumP - PnumI) * NR M| + |(PdenI - φ PdenP) * DR M| +
          |PdenI * NR M * (PnumI / PdenI - DR M / NR M)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ((8 + 4 * 16 ^ (M + 1)) * 3 ^ (M + 1) + 1) * t ^ M := by
        have htM0 : 0 ≤ t ^ M := pow_nonneg ht0.le M; nlinarith only [hT1, hT2, hT3, htM0]

private lemma entry12_cfLimit_int {α β γ : ℕ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    let a : ℤ⟦X⟧ := PowerSeries.X ^ α; let b : ℤ⟦X⟧ := PowerSeries.X ^ β
    let q : ℤ⟦X⟧ := PowerSeries.X ^ γ
    ((∏' k : ℕ, (1 - (a ^ 2 * q ^ 3) * (q ^ 4) ^ k)) *
        (∏' k : ℕ, (1 - (b ^ 2 * q ^ 3) * (q ^ 4) ^ k))) *
      PowerSeries.cfLimit (entry12Den a b q) (entry12Num a b q) =
    (∏' k : ℕ, (1 - (a ^ 2 * q) * (q ^ 4) ^ k)) *
      (∏' k : ℕ, (1 - (b ^ 2 * q) * (q ^ 4) ^ k)) := by
  intro a b q; let dZ := entry12Den a b q; let nZ := entry12Num a b q
  let Pnum : ℤ⟦X⟧ := (∏' k : ℕ, (1 - (a ^ 2 * q ^ 3) * (q ^ 4) ^ k)) *
    (∏' k : ℕ, (1 - (b ^ 2 * q ^ 3) * (q ^ 4) ^ k))
  let Pden : ℤ⟦X⟧ := (∏' k : ℕ, (1 - (a ^ 2 * q) * (q ^ 4) ^ k)) *
    (∏' k : ℕ, (1 - (b ^ 2 * q) * (q ^ 4) ^ k))
  obtain ⟨hda, hnb0⟩ := entry12_isUnit_den_and_zero_num (R := ℤ) hα hβ hγ
  have hnb1 : ∀ k, ∀ i < 1, PowerSeries.coeff i (nZ k) = 0 := fun k i hi ↦ by
    have : i = 0 := by omega
    subst this; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hnb0 k
  ext N; set M := N + 1
  let ι : Polynomial ℤ →+* ℤ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  have hιX : ι Polynomial.X = PowerSeries.X := Polynomial.coe_X
  let dP := entry12Den ((Polynomial.X : Polynomial ℤ) ^ α) (Polynomial.X ^ β) (Polynomial.X ^ γ)
  let nP := entry12Num ((Polynomial.X : Polynomial ℤ) ^ α) (Polynomial.X ^ β) (Polynomial.X ^ γ)
  let PnumP : Polynomial ℤ :=
    TauCeti.qPochhammer (Polynomial.X ^ (2 * α + 3 * γ)) (Polynomial.X ^ (4 * γ)) M *
      TauCeti.qPochhammer (Polynomial.X ^ (2 * β + 3 * γ)) (Polynomial.X ^ (4 * γ)) M
  let PdenP : Polynomial ℤ :=
    TauCeti.qPochhammer (Polynomial.X ^ (2 * α + γ)) (Polynomial.X ^ (4 * γ)) M *
      TauCeti.qPochhammer (Polynomial.X ^ (2 * β + γ)) (Polynomial.X ^ (4 * γ)) M
  let H : Polynomial ℤ := PnumP * PowerSeries.cfNum dP nP M - PdenP * PowerSeries.cfDen dP nP M
  have hH_zero : ∀ j < M, H.coeff j = 0 := poly_coeff_eq_zero_of_eval_le H M
    ⟨(8 + 4 * 16 ^ (M + 1)) * 3 ^ (M + 1) + 1, by positivity,
      fun _ ht0 ht8 ↦ entry12_poly_eval_bound hα hβ hγ M ht0 ht8⟩
  have hdvd_H : (PowerSeries.X : ℤ⟦X⟧) ^ M ∣ ι H := by
    rw [PowerSeries.X_pow_dvd_iff]; intro j hj
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]; exact hH_zero j hj
  have hdvd_tprod : ∀ s : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ M ∣
      (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ s * (PowerSeries.X ^ (4 * γ)) ^ k)) -
        TauCeti.qPochhammer (PowerSeries.X ^ s) (PowerSeries.X ^ (4 * γ)) M := fun s ↦ by
    rw [PowerSeries.X_pow_dvd_iff]; intro j hj
    rw [map_sub, TauCeti.qPochhammer_def,
      coeff_tprod_one_sub_X_pow_eq_prod (by omega : 0 < 4 * γ) (M := M) (by nlinarith), sub_self]
  have hdvd_mul_sub : ∀ {f1 g1 f2 g2 : ℤ⟦X⟧},
      (PowerSeries.X : ℤ⟦X⟧) ^ M ∣ f1 - g1 → (PowerSeries.X : ℤ⟦X⟧) ^ M ∣ f2 - g2 →
      (PowerSeries.X : ℤ⟦X⟧) ^ M ∣ f1 * f2 - g1 * g2 := fun {f1 g1 f2 g2} h1 h2 ↦ by
    rw [show f1 * f2 - g1 * g2 = (f1 - g1) * f2 + g1 * (f2 - g2) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
  have hPnum_coe : ι PnumP =
      TauCeti.qPochhammer (PowerSeries.X ^ (2 * α + 3 * γ)) (PowerSeries.X ^ (4 * γ)) M *
        TauCeti.qPochhammer (PowerSeries.X ^ (2 * β + 3 * γ)) (PowerSeries.X ^ (4 * γ)) M := by
    simp only [PnumP, map_mul, map_qPochhammer, map_pow, hιX]
  have hPden_coe : ι PdenP =
      TauCeti.qPochhammer (PowerSeries.X ^ (2 * α + γ)) (PowerSeries.X ^ (4 * γ)) M *
        TauCeti.qPochhammer (PowerSeries.X ^ (2 * β + γ)) (PowerSeries.X ^ (4 * γ)) M := by
    simp only [PdenP, map_mul, map_qPochhammer, map_pow, hιX]
  have hιd : (fun k ↦ ι (dP k)) = dZ := funext fun k ↦ by
    simp only [dP, dZ, map_entry12Den, map_pow, hιX, a, b, q]
  have hιn : (fun k ↦ ι (nP k)) = nZ := funext fun k ↦ by
    simp only [nP, nZ, map_entry12Num, map_pow, hιX, a, b, q]
  have hq4 : q ^ 4 = (PowerSeries.X : ℤ⟦X⟧) ^ (4 * γ) := by simp only [q, ← pow_mul]; congr 1; ring
  have hdvd_Pnum : (PowerSeries.X : ℤ⟦X⟧) ^ M ∣ Pnum - ι PnumP := by
    dsimp only [Pnum]
    rw [show a ^ 2 * q ^ 3 = PowerSeries.X ^ (2 * α + 3 * γ) by
          simp only [a, q, ← pow_mul, ← pow_add]; congr 1; ring,
      show b ^ 2 * q ^ 3 = PowerSeries.X ^ (2 * β + 3 * γ) by
          simp only [b, q, ← pow_mul, ← pow_add]; congr 1; ring, hq4, hPnum_coe]
    exact hdvd_mul_sub (hdvd_tprod _) (hdvd_tprod _)
  have hdvd_Pden : (PowerSeries.X : ℤ⟦X⟧) ^ M ∣ Pden - ι PdenP := by
    dsimp only [Pden]
    rw [show a ^ 2 * q = PowerSeries.X ^ (2 * α + γ) by
          simp only [a, q, ← pow_mul, ← pow_add]; congr 1; ring,
      show b ^ 2 * q = PowerSeries.X ^ (2 * β + γ) by
          simp only [b, q, ← pow_mul, ← pow_add]; congr 1; ring, hq4, hPden_coe]
    exact hdvd_mul_sub (hdvd_tprod _) (hdvd_tprod _)
  have hdvd_cf : (PowerSeries.X : ℤ⟦X⟧) ^ M ∣
      PowerSeries.cfLimit dZ nZ - PowerSeries.cfConv dZ nZ M := by
    rw [PowerSeries.X_pow_dvd_iff]; intro j hj
    rw [map_sub, PowerSeries.coeff_cfLimit_eq_coeff_cfConv (r := 1) (m := M) (n := j) hda hnb1
      (by omega), sub_self]
  have hD_unit : IsUnit (PowerSeries.cfDen dZ nZ M) := PowerSeries.isUnit_cfDen hda hnb0 M
  have hconv_mul : PowerSeries.cfConv dZ nZ M * PowerSeries.cfDen dZ nZ M =
      PowerSeries.cfNum dZ nZ M := by
    rw [PowerSeries.cfConv_eq_cfNum_mul_inv_cfDen hda hnb0 M, mul_assoc,
      Ring.inverse_mul_cancel _ hD_unit, mul_one]
  have hH_ps : ι H = ι PnumP * PowerSeries.cfNum dZ nZ M - ι PdenP * PowerSeries.cfDen dZ nZ M := by
    simp only [H, map_sub, map_mul, PowerSeries.map_cfNum, PowerSeries.map_cfDen, hιd, hιn]
  have hdvd_LHS : (PowerSeries.X : ℤ⟦X⟧) ^ M ∣
      (Pnum * PowerSeries.cfLimit dZ nZ - Pden) * PowerSeries.cfDen dZ nZ M := by
    have hdvd_sub : (PowerSeries.X : ℤ⟦X⟧) ^ M ∣
        (Pnum * PowerSeries.cfLimit dZ nZ - Pden) * PowerSeries.cfDen dZ nZ M - ι H := by
      rw [hH_ps, ← hconv_mul, show
          (Pnum * PowerSeries.cfLimit dZ nZ - Pden) * PowerSeries.cfDen dZ nZ M -
            (ι PnumP * (PowerSeries.cfConv dZ nZ M * PowerSeries.cfDen dZ nZ M) -
              ι PdenP * PowerSeries.cfDen dZ nZ M) =
        (Pnum * PowerSeries.cfLimit dZ nZ - ι PnumP * PowerSeries.cfConv dZ nZ M) *
            PowerSeries.cfDen dZ nZ M - (Pden - ι PdenP) * PowerSeries.cfDen dZ nZ M by ring]
      exact dvd_sub (dvd_mul_of_dvd_left (hdvd_mul_sub hdvd_Pnum hdvd_cf) _)
        (dvd_mul_of_dvd_left hdvd_Pden _)
    simpa only [sub_add_cancel] using dvd_add hdvd_sub hdvd_H
  have hdvd_fin : (PowerSeries.X : ℤ⟦X⟧) ^ M ∣ Pnum * PowerSeries.cfLimit dZ nZ - Pden := by
    have hmul := dvd_mul_of_dvd_left hdvd_LHS (Ring.inverse (PowerSeries.cfDen dZ nZ M))
    rwa [mul_assoc, Ring.mul_inverse_cancel _ hD_unit, mul_one] at hmul
  have hN := (PowerSeries.X_pow_dvd_iff.mp hdvd_fin) N (Nat.lt_succ_self N)
  rw [map_sub, sub_eq_zero] at hN; exact hN

private lemma X_pow_sq_mul_X_pow_cube {R : Type*} [CommRing R] (s γ : ℕ) :
    ((PowerSeries.X : R⟦X⟧) ^ s) ^ 2 * (PowerSeries.X ^ γ) ^ 3 =
      PowerSeries.X ^ (2 * s + 3 * γ) := by
  rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring

private lemma X_pow_sq_mul_X_pow {R : Type*} [CommRing R] (s γ : ℕ) :
    ((PowerSeries.X : R⟦X⟧) ^ s) ^ 2 * PowerSeries.X ^ γ = PowerSeries.X ^ (2 * s + γ) := by
  rw [← pow_mul, ← pow_add]; congr 1; ring

private lemma X_pow_four {R : Type*} [CommRing R] (γ : ℕ) :
    ((PowerSeries.X : R⟦X⟧) ^ γ) ^ 4 = PowerSeries.X ^ (4 * γ) := by
  rw [← pow_mul]; congr 1; ring

/-- **Formal power-series Entry 12 identity**: over any commutative $T_2$ topological ring `A` and
positive exponents $\alpha, \beta, \gamma > 0$, with $a = X^\alpha$, $b = X^\beta$, $q = X^\gamma$,
$(a^2 q^3; q^4)_\infty (b^2 q^3; q^4)_\infty \cdot \mathrm{cfLimit}(d, n) =
(a^2 q; q^4)_\infty (b^2 q; q^4)_\infty$ in `A⟦X⟧`. -/
theorem entry12_cfLimit {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {α β γ : ℕ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    let a : A⟦X⟧ := PowerSeries.X ^ α
    let b : A⟦X⟧ := PowerSeries.X ^ β
    let q : A⟦X⟧ := PowerSeries.X ^ γ
    ((∏' k : ℕ, (1 - (a ^ 2 * q ^ 3) * (q ^ 4) ^ k)) *
        (∏' k : ℕ, (1 - (b ^ 2 * q ^ 3) * (q ^ 4) ^ k))) *
      PowerSeries.cfLimit (entry12Den a b q) (entry12Num a b q) =
    (∏' k : ℕ, (1 - (a ^ 2 * q) * (q ^ 4) ^ k)) *
      (∏' k : ℕ, (1 - (b ^ 2 * q) * (q ^ 4) ^ k)) := by
  intro a b q; obtain ⟨hda, hnb⟩ := entry12_isUnit_den_and_zero_num (R := ℤ) hα hβ hγ
  have hmap := congrArg (PowerSeries.map (Int.castRingHom A)) (entry12_cfLimit_int hα hβ hγ)
  simp only [map_mul, PowerSeries.map_cfLimit (Int.castRingHom A) hda hnb] at hmap
  have hmap_d : (fun k ↦ PowerSeries.map (Int.castRingHom A)
      (entry12Den ((PowerSeries.X : ℤ⟦X⟧) ^ α) (PowerSeries.X ^ β) (PowerSeries.X ^ γ) k)) =
      entry12Den a b q := funext fun k ↦ by rw [map_entry12Den]; simp [a, b, q]
  have hmap_n : (fun k ↦ PowerSeries.map (Int.castRingHom A)
      (entry12Num ((PowerSeries.X : ℤ⟦X⟧) ^ α) (PowerSeries.X ^ β) (PowerSeries.X ^ γ) k)) =
      entry12Num a b q := funext fun k ↦ by rw [map_entry12Num]; simp [a, b, q]
  rw [hmap_d, hmap_n, X_pow_sq_mul_X_pow_cube (R := ℤ) α γ, X_pow_sq_mul_X_pow_cube (R := ℤ) β γ,
    X_pow_sq_mul_X_pow (R := ℤ) α γ, X_pow_sq_mul_X_pow (R := ℤ) β γ, X_pow_four (R := ℤ) γ,
    map_tprod_one_sub_X_pow (Int.castRingHom A) (by omega : 0 < 4 * γ),
    map_tprod_one_sub_X_pow (Int.castRingHom A) (by omega : 0 < 4 * γ),
    map_tprod_one_sub_X_pow (Int.castRingHom A) (by omega : 0 < 4 * γ),
    map_tprod_one_sub_X_pow (Int.castRingHom A) (by omega : 0 < 4 * γ)] at hmap
  rw [show a ^ 2 * q ^ 3 = PowerSeries.X ^ (2 * α + 3 * γ) from X_pow_sq_mul_X_pow_cube α γ,
    show b ^ 2 * q ^ 3 = PowerSeries.X ^ (2 * β + 3 * γ) from X_pow_sq_mul_X_pow_cube β γ,
    show a ^ 2 * q = PowerSeries.X ^ (2 * α + γ) from X_pow_sq_mul_X_pow α γ,
    show b ^ 2 * q = PowerSeries.X ^ (2 * β + γ) from X_pow_sq_mul_X_pow β γ,
    show q ^ 4 = PowerSeries.X ^ (4 * γ) from X_pow_four γ]
  exact hmap

section SeriesDefs

variable (A : Type*) [CommRing A] [TopologicalSpace A]

/-- Formal power series of $S_1(q)$ in variable `X` (standing for $q^{1/4}$). -/
noncomputable def S1Series : A⟦X⟧ := PowerSeries.X *
  ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 12 * (PowerSeries.X ^ 56) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 44 * (PowerSeries.X ^ 56) ^ k))) *
  Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 16 * (PowerSeries.X ^ 56) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 40 * (PowerSeries.X ^ 56) ^ k)))

/-- Defining formula for `S1Series`. -/
theorem S1Series_def : S1Series A = PowerSeries.X *
    ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 12 * (PowerSeries.X ^ 56) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 44 * (PowerSeries.X ^ 56) ^ k))) *
    Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 16 * (PowerSeries.X ^ 56) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 40 * (PowerSeries.X ^ 56) ^ k))) := by rfl

/-- Formal power series of $S_2(q)$ in variable `X` (standing for $q^{1/4}$). -/
noncomputable def S2Series : A⟦X⟧ := PowerSeries.X ^ 3 *
  ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 8 * (PowerSeries.X ^ 56) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 48 * (PowerSeries.X ^ 56) ^ k))) *
  Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 20 * (PowerSeries.X ^ 56) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 36 * (PowerSeries.X ^ 56) ^ k)))

/-- Defining formula for `S2Series`. -/
theorem S2Series_def : S2Series A = PowerSeries.X ^ 3 *
    ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 8 * (PowerSeries.X ^ 56) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 48 * (PowerSeries.X ^ 56) ^ k))) *
    Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 20 * (PowerSeries.X ^ 56) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 36 * (PowerSeries.X ^ 56) ^ k))) := by rfl

/-- Formal power series of $S_3(q)$ in variable `X` (standing for $q^{1/4}$). -/
noncomputable def S3Series : A⟦X⟧ := PowerSeries.X ^ 5 *
  ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 4 * (PowerSeries.X ^ 56) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 52 * (PowerSeries.X ^ 56) ^ k))) *
  Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 24 * (PowerSeries.X ^ 56) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 32 * (PowerSeries.X ^ 56) ^ k)))

/-- Defining formula for `S3Series`. -/
theorem S3Series_def : S3Series A = PowerSeries.X ^ 5 *
    ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 4 * (PowerSeries.X ^ 56) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 52 * (PowerSeries.X ^ 56) ^ k))) *
    Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 24 * (PowerSeries.X ^ 56) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 32 * (PowerSeries.X ^ 56) ^ k))) := by rfl

/-- Formal power series of $V_1(q)$ in variable `X` (standing for $q$). -/
noncomputable def V1Series : A⟦X⟧ := PowerSeries.X ^ 3 *
  ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) * (PowerSeries.X ^ 28) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 27 * (PowerSeries.X ^ 28) ^ k))) *
  Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 13 * (PowerSeries.X ^ 28) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 15 * (PowerSeries.X ^ 28) ^ k)))

/-- Defining formula for `V1Series`. -/
theorem V1Series_def : V1Series A = PowerSeries.X ^ 3 *
    ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) * (PowerSeries.X ^ 28) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 27 * (PowerSeries.X ^ 28) ^ k))) *
    Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 13 * (PowerSeries.X ^ 28) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 15 * (PowerSeries.X ^ 28) ^ k))) := by rfl

/-- Formal power series of $V_2(q)$ in variable `X` (standing for $q$). -/
noncomputable def V2Series : A⟦X⟧ := PowerSeries.X ^ 2 *
  ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 3 * (PowerSeries.X ^ 28) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 25 * (PowerSeries.X ^ 28) ^ k))) *
  Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 11 * (PowerSeries.X ^ 28) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 17 * (PowerSeries.X ^ 28) ^ k)))

/-- Defining formula for `V2Series`. -/
theorem V2Series_def : V2Series A = PowerSeries.X ^ 2 *
    ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 3 * (PowerSeries.X ^ 28) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 25 * (PowerSeries.X ^ 28) ^ k))) *
    Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 11 * (PowerSeries.X ^ 28) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 17 * (PowerSeries.X ^ 28) ^ k))) := by rfl

/-- Formal power series of $V_3(q)$ in variable `X` (standing for $q$). -/
noncomputable def V3Series : A⟦X⟧ := PowerSeries.X *
  ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 5 * (PowerSeries.X ^ 28) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 23 * (PowerSeries.X ^ 28) ^ k))) *
  Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 9 * (PowerSeries.X ^ 28) ^ k)) *
    (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 19 * (PowerSeries.X ^ 28) ^ k)))

/-- Defining formula for `V3Series`. -/
theorem V3Series_def : V3Series A = PowerSeries.X *
    ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 5 * (PowerSeries.X ^ 28) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 23 * (PowerSeries.X ^ 28) ^ k))) *
    Ring.inverse ((∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 9 * (PowerSeries.X ^ 28) ^ k)) *
      (∏' k : ℕ, (1 - (PowerSeries.X : A⟦X⟧) ^ 19 * (PowerSeries.X ^ 28) ^ k))) := by rfl

end SeriesDefs

section SeriesIdentities

variable (A : Type*) [CommRing A] [TopologicalSpace A] [T2Space A]

private lemma entry12_pow_sum_cfLimit_pair {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let c := a + b; let x : A⟦X⟧ := PowerSeries.X
    let S : A⟦X⟧ := x ^ a *
      ((∏' k : ℕ, (1 - x ^ (b - a) * (x ^ (4 * c)) ^ k)) *
        (∏' k : ℕ, (1 - x ^ (2 * a + 3 * c) * (x ^ (4 * c)) ^ k))) *
      Ring.inverse ((∏' k : ℕ, (1 - x ^ (2 * a + c) * (x ^ (4 * c)) ^ k)) *
        (∏' k : ℕ, (1 - x ^ (2 * b + c) * (x ^ (4 * c)) ^ k)))
    let cf := PowerSeries.cfLimit (entry12Den (x ^ a) (x ^ b) (x ^ c))
      (entry12Num (x ^ a) (x ^ b) (x ^ c))
    S * cf = x ^ a * (1 - x ^ (b - a)) ∧ S = x ^ a * (1 - x ^ (b - a)) * Ring.inverse cf := by
  intro c x S cf; have hc : 0 < c := by omega
  have hE := entry12_cfLimit (A := A) (α := a) (β := b) (γ := c) ha (by omega) hc
  change ((∏' k : ℕ, (1 - ((x ^ a) ^ 2 * (x ^ c) ^ 3) * ((x ^ c) ^ 4) ^ k)) *
      (∏' k : ℕ, (1 - ((x ^ b) ^ 2 * (x ^ c) ^ 3) * ((x ^ c) ^ 4) ^ k))) * cf =
    (∏' k : ℕ, (1 - ((x ^ a) ^ 2 * x ^ c) * ((x ^ c) ^ 4) ^ k)) *
      (∏' k : ℕ, (1 - ((x ^ b) ^ 2 * x ^ c) * ((x ^ c) ^ 4) ^ k)) at hE
  rw [show (x ^ a) ^ 2 * (x ^ c) ^ 3 = x ^ (2 * a + 3 * c) by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring,
    show (x ^ b) ^ 2 * (x ^ c) ^ 3 = x ^ ((b - a) + 4 * c) by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega,
    show (x ^ a) ^ 2 * x ^ c = x ^ (2 * a + c) by rw [← pow_mul, ← pow_add]; congr 1; ring,
    show (x ^ b) ^ 2 * x ^ c = x ^ (2 * b + c) by rw [← pow_mul, ← pow_add]; congr 1; ring,
    show (x ^ c) ^ 4 = x ^ (4 * c) by rw [← pow_mul]; congr 1; ring] at hE
  have hshift := one_sub_mul_tprod_one_sub_X_pow_shift (R := A) (s := b - a) (d := 4 * c) (by omega)
  set D := (∏' k : ℕ, (1 - x ^ (2 * a + c) * (x ^ (4 * c)) ^ k)) *
    (∏' k : ℕ, (1 - x ^ (2 * b + c) * (x ^ (4 * c)) ^ k))
  have hden_unit : IsUnit D :=
    (PowerSeries.isUnit_tprod_one_sub_mul_pow
        (by simp [x, zero_pow (by omega : 2 * a + c ≠ 0)])
        (by simp [x, zero_pow (by omega : 4 * c ≠ 0)])).mul
      (PowerSeries.isUnit_tprod_one_sub_mul_pow
        (by simp [x, zero_pow (by omega : 2 * b + c ≠ 0)])
        (by simp [x, zero_pow (by omega : 4 * c ≠ 0)]))
  obtain ⟨hda, hnb⟩ := entry12_isUnit_den_and_zero_num (R := A) ha (by omega : 0 < b) hc
  have hcf_unit : IsUnit cf := PowerSeries.isUnit_cfLimit (hda 0) (hnb 0)
  have hmul : S * cf = x ^ a * (1 - x ^ (b - a)) := by
    dsimp only [S]
    have hnum_eq : ((∏' k : ℕ, (1 - x ^ (b - a) * (x ^ (4 * c)) ^ k)) *
        (∏' k : ℕ, (1 - x ^ (2 * a + 3 * c) * (x ^ (4 * c)) ^ k))) * cf =
        (1 - x ^ (b - a)) * D := by
      rw [← hshift]; linear_combination (1 - x ^ (b - a)) * hE
    calc x ^ a * ((∏' k : ℕ, (1 - x ^ (b - a) * (x ^ (4 * c)) ^ k)) *
            (∏' k : ℕ, (1 - x ^ (2 * a + 3 * c) * (x ^ (4 * c)) ^ k))) * Ring.inverse D * cf
        = x ^ a * (((∏' k : ℕ, (1 - x ^ (b - a) * (x ^ (4 * c)) ^ k)) *
            (∏' k : ℕ, (1 - x ^ (2 * a + 3 * c) * (x ^ (4 * c)) ^ k))) * cf) *
            Ring.inverse D := by ring
      _ = x ^ a * (1 - x ^ (b - a)) * (D * Ring.inverse D) := by rw [hnum_eq]; ring
      _ = x ^ a * (1 - x ^ (b - a)) := by rw [Ring.mul_inverse_cancel D hden_unit, mul_one]
  refine ⟨hmul, ?_⟩
  calc S = (S * cf) * Ring.inverse cf := by
        rw [mul_assoc, Ring.mul_inverse_cancel cf hcf_unit, mul_one]
    _ = x ^ a * (1 - x ^ (b - a)) * Ring.inverse cf := by rw [hmul]

/-- Formal power-series continued fraction identity for `S1Series` (product form). -/
theorem S1Series_mul_cfLimit :
    S1Series A * PowerSeries.cfLimit (S1CfDen PowerSeries.X) (S1CfNum PowerSeries.X) =
      PowerSeries.X * (1 - PowerSeries.X ^ 12) := by
  rw [S1Series_def, S1CfDen_eq_entry12Den, S1CfNum_eq_entry12Num]
  have h := (entry12_pow_sum_cfLimit_pair A (a := 1) (b := 13) (by decide) (by decide)).1
  simpa only [pow_one] using h

/-- Formal power-series continued fraction identity for `S1Series` (`cfLimit` reciprocal form). -/
theorem S1Series_eq_cfLimit :
    S1Series A = PowerSeries.X * (1 - PowerSeries.X ^ 12) *
      Ring.inverse (PowerSeries.cfLimit (S1CfDen PowerSeries.X) (S1CfNum PowerSeries.X)) := by
  rw [S1Series_def, S1CfDen_eq_entry12Den, S1CfNum_eq_entry12Num]
  have h := (entry12_pow_sum_cfLimit_pair A (a := 1) (b := 13) (by decide) (by decide)).2
  simpa only [pow_one] using h

/-- Formal power-series continued fraction identity for `S2Series` (product form). -/
theorem S2Series_mul_cfLimit :
    S2Series A * PowerSeries.cfLimit (S2CfDen PowerSeries.X) (S2CfNum PowerSeries.X) =
      PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 8) := by
  rw [S2Series_def, S2CfDen_eq_entry12Den, S2CfNum_eq_entry12Num]
  exact (entry12_pow_sum_cfLimit_pair A (a := 3) (b := 11) (by decide) (by decide)).1

/-- Formal power-series continued fraction identity for `S2Series` (`cfLimit` reciprocal form). -/
theorem S2Series_eq_cfLimit :
    S2Series A = PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 8) *
      Ring.inverse (PowerSeries.cfLimit (S2CfDen PowerSeries.X) (S2CfNum PowerSeries.X)) := by
  rw [S2Series_def, S2CfDen_eq_entry12Den, S2CfNum_eq_entry12Num]
  exact (entry12_pow_sum_cfLimit_pair A (a := 3) (b := 11) (by decide) (by decide)).2

/-- Formal power-series continued fraction identity for `S3Series` (product form). -/
theorem S3Series_mul_cfLimit :
    S3Series A * PowerSeries.cfLimit (S3CfDen PowerSeries.X) (S3CfNum PowerSeries.X) =
      PowerSeries.X ^ 5 * (1 - PowerSeries.X ^ 4) := by
  rw [S3Series_def, S3CfDen_eq_entry12Den, S3CfNum_eq_entry12Num]
  exact (entry12_pow_sum_cfLimit_pair A (a := 5) (b := 9) (by decide) (by decide)).1

/-- Formal power-series continued fraction identity for `S3Series` (`cfLimit` reciprocal form). -/
theorem S3Series_eq_cfLimit :
    S3Series A = PowerSeries.X ^ 5 * (1 - PowerSeries.X ^ 4) *
      Ring.inverse (PowerSeries.cfLimit (S3CfDen PowerSeries.X) (S3CfNum PowerSeries.X)) := by
  rw [S3Series_def, S3CfDen_eq_entry12Den, S3CfNum_eq_entry12Num]
  exact (entry12_pow_sum_cfLimit_pair A (a := 5) (b := 9) (by decide) (by decide)).2

/-- Formal power-series continued fraction identity for `V1Series` (product form). -/
theorem V1Series_mul_cfLimit :
    V1Series A * PowerSeries.cfLimit (V1CfDen PowerSeries.X) (V1CfNum PowerSeries.X) =
      PowerSeries.X ^ 3 * (1 - PowerSeries.X) := by
  rw [V1Series_def, V1CfDen_eq_entry12Den, V1CfNum_eq_entry12Num]
  have h := (entry12_pow_sum_cfLimit_pair A (a := 3) (b := 4) (by decide) (by decide)).1
  norm_num only at h; simpa only [pow_one] using h

/-- Formal power-series continued fraction identity for `V1Series` (`cfLimit` reciprocal form). -/
theorem V1Series_eq_cfLimit :
    V1Series A = PowerSeries.X ^ 3 * (1 - PowerSeries.X) *
      Ring.inverse (PowerSeries.cfLimit (V1CfDen PowerSeries.X) (V1CfNum PowerSeries.X)) := by
  rw [V1Series_def, V1CfDen_eq_entry12Den, V1CfNum_eq_entry12Num]
  have h := (entry12_pow_sum_cfLimit_pair A (a := 3) (b := 4) (by decide) (by decide)).2
  norm_num only at h; simpa only [pow_one] using h

/-- Formal power-series continued fraction identity for `V2Series` (product form). -/
theorem V2Series_mul_cfLimit :
    V2Series A * PowerSeries.cfLimit (V2CfDen PowerSeries.X) (V2CfNum PowerSeries.X) =
      PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 3) := by
  rw [V2Series_def, V2CfDen_eq_entry12Den, V2CfNum_eq_entry12Num]
  exact (entry12_pow_sum_cfLimit_pair A (a := 2) (b := 5) (by decide) (by decide)).1

/-- Formal power-series continued fraction identity for `V2Series` (`cfLimit` reciprocal form). -/
theorem V2Series_eq_cfLimit :
    V2Series A = PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 3) *
      Ring.inverse (PowerSeries.cfLimit (V2CfDen PowerSeries.X) (V2CfNum PowerSeries.X)) := by
  rw [V2Series_def, V2CfDen_eq_entry12Den, V2CfNum_eq_entry12Num]
  exact (entry12_pow_sum_cfLimit_pair A (a := 2) (b := 5) (by decide) (by decide)).2

/-- Formal power-series continued fraction identity for `V3Series` (product form). -/
theorem V3Series_mul_cfLimit :
    V3Series A * PowerSeries.cfLimit (V3CfDen PowerSeries.X) (V3CfNum PowerSeries.X) =
      PowerSeries.X * (1 - PowerSeries.X ^ 5) := by
  rw [V3Series_def, V3CfDen_eq_entry12Den, V3CfNum_eq_entry12Num]
  have h := (entry12_pow_sum_cfLimit_pair A (a := 1) (b := 6) (by decide) (by decide)).1
  simpa only [pow_one] using h

/-- Formal power-series continued fraction identity for `V3Series` (`cfLimit` reciprocal form). -/
theorem V3Series_eq_cfLimit :
    V3Series A = PowerSeries.X * (1 - PowerSeries.X ^ 5) *
      Ring.inverse (PowerSeries.cfLimit (V3CfDen PowerSeries.X) (V3CfNum PowerSeries.X)) := by
  rw [V3Series_def, V3CfDen_eq_entry12Den, V3CfNum_eq_entry12Num]
  have h := (entry12_pow_sum_cfLimit_pair A (a := 1) (b := 6) (by decide) (by decide)).2
  simpa only [pow_one] using h

end SeriesIdentities

end FormalPowerSeries

end Papers.arxiv_2305_14988
