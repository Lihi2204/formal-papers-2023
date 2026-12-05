module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Less than
   Equable Triangles on the Eisenstein lattice", arXiv:2312.10866,
   https://arxiv.org/abs/2312.10866. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Pell
public import Papers.arxiv_2312_10866.Defs

import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Classification of Perimeter-Dominant Eisenstein--Heron Triangles

Complete classification, geometric invariants, and Pell-equation parametrizations in Lean with
standard axioms for Section 2 of Christian Aebi and Grant Cairns, *Less than Equable Triangles on
the Eisenstein lattice* (`arXiv:2312.10866`):

* **Diophantine excess reduction and finite case elimination**: Under the excess change of
  variables $u = -a + b + c$, $v = a - b + c$, $w = a + b - c$ with $1 \le u \le v \le w$ of equal
  parity, Heron's identity and perimeter-dominance become $n^2 = 3(u + v + w)uvw$ and
  $\frac{1}{uv} + \frac{1}{vw} + \frac{1}{wu} > \frac{3}{16}$, forcing $u \le 3$ and eliminating
  every finite branch except $(u, v, w, n) = (3, 3, 3, 27)$ while reducing $(u, v) \in
  \{(1, 1), (2, 2), (1, 5)\}$ to three Pell-type equations (`diophantine_uvw_iff`).
* **Main classification theorem in arbitrary Euclidean spaces**: Equivalence
  `isPerimeterDominant_and_isEisensteinHeronTriangle_iff` characterizing `IsPerimeterDominant T ∧
  IsEisensteinHeronTriangle T` on any `T : Affine.Triangle ℝ P` as the exceptional equilateral
  triangle $(3\sqrt{3}, 3\sqrt{3}, 3\sqrt{3})$ or one of the three infinite families
  $(x\sqrt{3}, x\sqrt{3}, \sqrt{3})$ with $4x^2 - 3y^2 = 1$,
  $(x\sqrt{3}, x\sqrt{3}, 2\sqrt{3})$ with $x^2 - 3y^2 = 1$, and
  $((3x + 1)\sqrt{3}, (3x - 1)\sqrt{3}, 3\sqrt{3})$ with $4x^2 - 15y^2 = 1$, together with
  pairwise disjointness of the four branches, planar existence in `ℂ` and
  `EuclideanSpace ℝ (Fin 2)`, and the characterization of the three equilateral solutions.
* **Perimeters, areas, and integer-multiple-of-$\sqrt{3}$ area criterion**: Exact perimeter and
  area formulas for all four branches, oddness of $y$ in the first and third families, and the
  equivalence proving that the area is an integer multiple of $\sqrt{3}$ if and only if `T` lies in
  the $x^2 - 3y^2 = 1$ family (`exists_volume_eq_nat_mul_sqrt_three_iff`).
* **Pell generators, Chebyshev recurrences, initial terms, and infinitude**: Fundamental solutions
  `pellGenThree` and `pellGenFifteen` (`Pell.IsFundamental`), complete sequence parametrizations
  (`caseAX`/`caseAY`, `caseBX`/`caseBY`, `caseCX`/`caseCY`), second-order recurrences with
  coefficients $14$, $4$, and $62$, exact first five $x$-values, and `Set.Infinite` proofs for all
  three infinite families.

## Main declarations

* `Papers.arxiv_2312_10866.three_div_sixteen_lt_inv_sum_iff`,
  `Papers.arxiv_2312_10866.u_le_three_of_inv_sum`,
  `Papers.arxiv_2312_10866.diophantine_uvw_iff`.
* `Papers.arxiv_2312_10866.isPerimeterDominant_and_isEisensteinHeronTriangle_iff`,
  `Papers.arxiv_2312_10866.equilateral_and_isPerimeterDominant_and_isEisensteinHeronTriangle_iff`.
* `Papers.arxiv_2312_10866.exists_volume_eq_nat_mul_sqrt_three_iff`.
* `Papers.arxiv_2312_10866.pellGenThree`, `Papers.arxiv_2312_10866.pellGenFifteen`,
  `Papers.arxiv_2312_10866.isFundamental_pellGenThree`,
  `Papers.arxiv_2312_10866.isFundamental_pellGenFifteen`,
  `Papers.arxiv_2312_10866.caseAX`, `Papers.arxiv_2312_10866.caseAY`,
  `Papers.arxiv_2312_10866.caseBX`, `Papers.arxiv_2312_10866.caseBY`,
  `Papers.arxiv_2312_10866.caseCX`, `Papers.arxiv_2312_10866.caseCY`.

## Source correspondence

* `main.tex` (`arXiv:2312.10866`):
  - Section 2, The Main Theorem (`\label{T:main}`, lines 60--68):
    `isPerimeterDominant_and_isEisensteinHeronTriangle_iff`,
    `equilateral_and_isPerimeterDominant_and_isEisensteinHeronTriangle_iff`,
    planar realization theorems in `ℂ` and `EuclideanSpace ℝ (Fin 2)`, and branch disjointness.
  - Section 2, Proof of the Main Theorem, Equation `(2)` (`\label{E:xyz}`, lines 86--95), and
    Table 1 (`\label{T:poss}`, lines 104--131): `three_div_sixteen_lt_inv_sum_iff`,
    `u_le_three_of_inv_sum`, `not_isSquare_nine_mul_add_four_of_odd`,
    `w_le_twentyFive_and_not_isSquare_twentyOne`, `w_le_thirteen_and_not_isSquare_twentySeven`,
    `w_eq_eleven_and_not_isSquare_thirtyThree`, `w_le_ten_and_not_isSquare_twentyFour`,
    `w_eq_six_and_not_isSquare_six_cube_mul_fourteen`, `w_le_seven_and_isSquare_twentySeven_iff`,
    `sq_eq_three_mul_add_two_iff`, `sq_eq_twelve_mul_add_four_iff`,
    `sq_eq_fifteen_mul_add_six_iff`, `diophantine_uvw_iff`.
  - Section 2, Remark 1 and Table 2 (`\label{T}`, lines 137--153):
    `perimeter_and_volume_exceptional`, `odd_y_of_caseA`, `perimeter_and_volume_caseA`,
    `two_le_x_of_caseB`, `perimeter_and_volume_caseB`, `two_le_and_even_x_and_odd_y_of_caseC`,
    `perimeter_and_volume_caseC`, `exists_volume_eq_nat_mul_sqrt_three_iff`.
  - Section 2, Remark 2 (lines 155--161, OEIS A094347, A001075, A302329):
    `pellGenThree`, `pellGenFifteen`, `isFundamental_pellGenThree`,
    `isFundamental_pellGenFifteen`, `caseAX`, `caseAY`, `caseBX`, `caseBY`, `caseCX`, `caseCY`,
    `caseA_iff_exists_index`, `caseB_iff_exists_index`, `caseC_iff_exists_index`,
    `caseAX_add_two`, `caseBX_add_two`, `caseCX_add_two`, `map_caseAX_first_five`,
    `map_caseBX_first_five`, `map_caseCX_first_five`, `infinite_caseA_sideTriples`,
    `infinite_caseB_sideTriples`, `infinite_caseC_sideTriples`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10866

/-! ### Diophantine Excess Reduction and Finite Case Elimination -/

private lemma sq_mod_eight (k : ℕ) : (k * k) % 8 = 0 ∨ (k * k) % 8 = 1 ∨ (k * k) % 8 = 4 := by
  have hk : k % 8 < 8 := Nat.mod_lt k (by omega)
  rw [Nat.mul_mod]; interval_cases k % 8 <;> omega

private lemma not_isSquare_of_mod_eight_eq_five {m : ℕ} (hm : m % 8 = 5) : ¬ IsSquare m := by
  rintro ⟨k, rfl⟩; rcases sq_mod_eight k with h | h | h <;> omega

private lemma not_isSquare_of_lt_lt {n m : ℕ} (h1 : m * m < n) (h2 : n < (m + 1) * (m + 1)) :
    ¬ IsSquare n := by
  rintro ⟨k, rfl⟩
  rcases le_or_gt k m with hkm | hmk
  · nlinarith [Nat.mul_le_mul hkm hkm]
  · have hmk1 : m + 1 ≤ k := hmk
    nlinarith [Nat.mul_le_mul hmk1 hmk1]

private lemma odd_mul_add_four_mod_eight {w : ℕ} (hw : w % 2 = 1) : (w * (w + 4)) % 8 = 5 := by
  have h8 : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by omega
  rw [Nat.mul_mod, Nat.add_mod]; rcases h8 with h | h | h | h <;> rw [h]

private lemma odd_mul_add_eight_mod_eight {w : ℕ} (hw : w % 2 = 1) : (w * (w + 8)) % 8 = 1 := by
  have h8 : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by omega
  rw [Nat.mul_mod, Nat.add_mod]; rcases h8 with h | h | h | h <;> rw [h]

/-- Equivalence between the real reciprocal sum bound
$\frac{3}{16} < \frac{1}{uv} + \frac{1}{vw} + \frac{1}{wu}$ and the natural-number inequality
$3uvw < 16(u + v + w)$ for positive integers $u, v, w$. -/
theorem three_div_sixteen_lt_inv_sum_iff {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (3 : ℝ) / 16 < 1 / ((u : ℝ) * v) + 1 / ((v : ℝ) * w) + 1 / ((w : ℝ) * u) ↔
      3 * u * v * w < 16 * (u + v + w) := by
  have huR : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have huvw : (0 : ℝ) < (u : ℝ) * v * w := by positivity
  have hsum : 1 / ((u : ℝ) * v) + 1 / ((v : ℝ) * w) + 1 / ((w : ℝ) * u) =
      ((u : ℝ) + v + w) / ((u : ℝ) * v * w) := by field_simp; ring
  rw [hsum, div_lt_div_iff₀ (by norm_num) huvw]
  have hcast : 3 * ((u : ℝ) * v * w) < ((u : ℝ) + v + w) * 16 ↔
      ((3 * u * v * w : ℕ) : ℝ) < ((16 * (u + v + w) : ℕ) : ℝ) := by
    push_cast; constructor <;> intro h <;> linarith
  rw [hcast]; exact Nat.cast_lt

/-- If $1 \le u \le v \le w$, then $\frac{1}{uv} + \frac{1}{vw} + \frac{1}{wu} \le \frac{3}{u^2}$;
consequently $\frac{3}{16} < \frac{1}{uv} + \frac{1}{vw} + \frac{1}{wu}$ forces $u \le 3$. -/
theorem u_le_three_of_inv_sum {u v w : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hvw : v ≤ w)
    (h : (3 : ℝ) / 16 < 1 / ((u : ℝ) * v) + 1 / ((v : ℝ) * w) + 1 / ((w : ℝ) * u)) :
    u ≤ 3 := by
  have hnat : 3 * u * v * w < 16 * (u + v + w) :=
    (three_div_sixteen_lt_inv_sum_iff (by omega) (by omega) (by omega)).mp h
  by_contra! hu4
  have h1 : 4 * w ≤ u * w := Nat.mul_le_mul_right w (by omega)
  have h2 : 4 * (u * w) ≤ v * (u * w) := Nat.mul_le_mul_right (u * w) (by omega)
  nlinarith

private lemma u_le_three_of_mul_lt {u v w : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hvw : v ≤ w)
    (h : 3 * u * v * w < 16 * (u + v + w)) : u ≤ 3 :=
  u_le_three_of_inv_sum hu huv hvw
    ((three_div_sixteen_lt_inv_sum_iff (by omega) (by omega) (by omega)).mpr h)

/-- For $(u, v) = (1, 3)$ and odd $w$, $9w(w + 4)$ is congruent to $5$ modulo $8$ and hence is
never a square. -/
theorem not_isSquare_nine_mul_add_four_of_odd {w : ℕ} (hw : w % 2 = 1) :
    ¬ IsSquare (9 * w * (w + 4)) := by
  refine not_isSquare_of_mod_eight_eq_five ?_
  rw [mul_assoc, Nat.mul_mod, odd_mul_add_four_mod_eight hw]

private lemma not_isSquare_twentyOne_mul_add_eight_of_odd {w : ℕ} (hw : w % 2 = 1) :
    ¬ IsSquare (21 * w * (w + 8)) := by
  refine not_isSquare_of_mod_eight_eq_five ?_
  rw [mul_assoc, Nat.mul_mod, odd_mul_add_eight_mod_eight hw]

/-- For $(u, v) = (1, 7)$ and odd $w \ge 7$ with $3 \cdot 1 \cdot 7 \cdot w < 16(8 + w)$, one has
$7 \le w \le 25$ and $21w(w + 8)$ is not a square. -/
theorem w_le_twentyFive_and_not_isSquare_twentyOne {w : ℕ} (hw : w % 2 = 1) (hw7 : 7 ≤ w)
    (hlt : 3 * 1 * 7 * w < 16 * (8 + w)) : 7 ≤ w ∧ w ≤ 25 ∧ ¬ IsSquare (21 * w * (w + 8)) :=
  ⟨hw7, by omega, not_isSquare_twentyOne_mul_add_eight_of_odd hw⟩

/-- For $(u, v) = (1, 9)$ and odd $w \ge 9$ with $3 \cdot 1 \cdot 9 \cdot w < 16(10 + w)$, one has
$w \le 13$ and $27w(w + 10)$ is not a square. -/
theorem w_le_thirteen_and_not_isSquare_twentySeven {w : ℕ} (hw : w % 2 = 1) (hw9 : 9 ≤ w)
    (hlt : 3 * 1 * 9 * w < 16 * (10 + w)) : w ≤ 13 ∧ ¬ IsSquare (27 * w * (w + 10)) := by
  refine ⟨by omega, ?_⟩
  have hcases : w = 9 ∨ w = 11 ∨ w = 13 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact not_isSquare_of_lt_lt (m := 67) (by norm_num) (by norm_num)
  · exact not_isSquare_of_lt_lt (m := 78) (by norm_num) (by norm_num)
  · exact not_isSquare_of_lt_lt (m := 89) (by norm_num) (by norm_num)

/-- For $(u, v) = (1, 11)$ and $w \ge 11$ with $3 \cdot 1 \cdot 11 \cdot w < 16(12 + w)$, one has
$w = 11$ and $33 \cdot 11 \cdot 23$ is not a square. -/
theorem w_eq_eleven_and_not_isSquare_thirtyThree {w : ℕ} (hw11 : 11 ≤ w)
    (hlt : 3 * 1 * 11 * w < 16 * (12 + w)) : w = 11 ∧ ¬ IsSquare (33 * 11 * 23) :=
  ⟨by omega, not_isSquare_of_lt_lt (m := 91) (by norm_num) (by norm_num)⟩

/-- For $(u, v) = (2, 4)$ and even $w \ge 4$ with $3 \cdot 2 \cdot 4 \cdot w < 16(6 + w)$, one has
$w \le 10$ and $24w(w + 6)$ is not a square. -/
theorem w_le_ten_and_not_isSquare_twentyFour {w : ℕ} (hw : w % 2 = 0) (hw4 : 4 ≤ w)
    (hlt : 3 * 2 * 4 * w < 16 * (6 + w)) : w ≤ 10 ∧ ¬ IsSquare (24 * w * (w + 6)) := by
  refine ⟨by omega, ?_⟩
  have hcases : w = 4 ∨ w = 6 ∨ w = 8 ∨ w = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact not_isSquare_of_lt_lt (m := 30) (by norm_num) (by norm_num)
  · exact not_isSquare_of_lt_lt (m := 41) (by norm_num) (by norm_num)
  · exact not_isSquare_of_lt_lt (m := 51) (by norm_num) (by norm_num)
  · exact not_isSquare_of_lt_lt (m := 61) (by norm_num) (by norm_num)

/-- For $(u, v) = (2, 6)$ and $w \ge 6$ with $3 \cdot 2 \cdot 6 \cdot w < 16(8 + w)$, one has
$w = 6$ and $6^3 \cdot 14$ is not a square. -/
theorem w_eq_six_and_not_isSquare_six_cube_mul_fourteen {w : ℕ} (hw6 : 6 ≤ w)
    (hlt : 3 * 2 * 6 * w < 16 * (8 + w)) : w = 6 ∧ ¬ IsSquare (6 ^ 3 * 14) :=
  ⟨by omega, not_isSquare_of_lt_lt (m := 54) (by norm_num) (by norm_num)⟩

/-- For $(u, v) = (3, 3)$ and odd $w \ge 3$ with $3 \cdot 3 \cdot 3 \cdot w < 16(6 + w)$, one has
$w \le 7$, and $27w(w + 6)$ is a square if and only if $w = 3$. -/
theorem w_le_seven_and_isSquare_twentySeven_iff {w : ℕ} (hw : w % 2 = 1) (hw3 : 3 ≤ w)
    (hlt : 3 * 3 * 3 * w < 16 * (6 + w)) :
    w ≤ 7 ∧ (IsSquare (27 * w * (w + 6)) ↔ w = 3) := by
  refine ⟨by omega, ⟨fun hsq ↦ ?_, fun h3 ↦ h3 ▸ ⟨27, by norm_num⟩⟩⟩
  have hcases : w = 3 ∨ w = 5 ∨ w = 7 := by omega
  rcases hcases with rfl | rfl | rfl
  · rfl
  · exact absurd hsq (not_isSquare_of_lt_lt (m := 38) (by norm_num) (by norm_num))
  · exact absurd hsq (not_isSquare_of_lt_lt (m := 49) (by norm_num) (by norm_num))

/-- Diophantine parametrization for $(u, v) = (1, 1)$ and odd $w$: $n^2 = 3w(w + 2)$ with $n > 0$
holds iff $w = 2x - 1$, $n = 3y$, and $4x^2 - 3y^2 = 1$ for some positive $x, y \in \mathbb{N}$. -/
theorem sq_eq_three_mul_add_two_iff {w n : ℕ} (hw : w % 2 = 1) :
    n ^ 2 = 3 * w * (w + 2) ∧ 0 < n ↔
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ w = 2 * x - 1 ∧ n = 3 * y ∧
        4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 := by
  refine ⟨fun ⟨hn2, hn0⟩ ↦ ?_, fun ⟨x, y, hx0, hy0, hw_eq, hn_eq, hpell⟩ ↦ ?_⟩
  · have hdvd3 : 3 ∣ n ^ 2 := ⟨w * (w + 2), by linarith⟩
    obtain ⟨y, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow hdvd3
    let x : ℕ := (w + 1) / 2
    have hx0 : 0 < x := by omega
    have hw_eq : w = 2 * x - 1 := by omega
    have hw2 : 2 * x - 1 + 2 = 2 * x + 1 := by omega
    rw [hw_eq, hw2] at hn2
    have h3y2 : 3 * y ^ 2 = (2 * x - 1) * (2 * x + 1) := by nlinarith
    have hZ : 3 * (y : ℤ) ^ 2 = (2 * (x : ℤ) - 1) * (2 * (x : ℤ) + 1) := by
      have hcast : ((3 * y ^ 2 : ℕ) : ℤ) = (((2 * x - 1) * (2 * x + 1) : ℕ) : ℤ) :=
        congrArg Nat.cast h3y2
      have h1 : 1 ≤ 2 * x := by omega
      push_cast [h1] at hcast; exact hcast
    exact ⟨x, y, hx0, by omega, hw_eq, rfl, by linarith⟩
  · refine ⟨?_, by omega⟩
    have hZ : (n : ℤ) ^ 2 = ((3 * w * (w + 2) : ℕ) : ℤ) := by
      have hwZ : (w : ℤ) = 2 * (x : ℤ) - 1 := by omega
      push_cast; rw [hn_eq, hwZ]; push_cast; linear_combination -3 * hpell
    exact_mod_cast hZ

/-- Diophantine parametrization for $(u, v) = (2, 2)$ and even $w$: $n^2 = 12w(w + 4)$ with $n > 0$
holds iff $w = 2x - 2$, $n = 12y$, and $x^2 - 3y^2 = 1$ for some positive $x, y \in \mathbb{N}$. -/
theorem sq_eq_twelve_mul_add_four_iff {w n : ℕ} (hw : w % 2 = 0) :
    n ^ 2 = 12 * w * (w + 4) ∧ 0 < n ↔
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ w = 2 * x - 2 ∧ n = 12 * y ∧
        (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 := by
  refine ⟨fun ⟨hn2, hn0⟩ ↦ ?_, fun ⟨x, y, _, hy0, hw_eq, hn_eq, hpell⟩ ↦ ?_⟩
  · have hw0 : 0 < w := by
      by_contra! h0
      have hwz : w = 0 := by omega
      rw [hwz] at hn2; nlinarith
    let k : ℕ := w / 2
    have hwk : w = 2 * k := by omega
    rw [hwk] at hn2
    have hd1 : 2 ∣ n ^ 2 := ⟨12 * k * (2 * k + 4), by linarith⟩
    obtain ⟨n₁, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow hd1
    have hn₁ : n₁ ^ 2 = 12 * k * (k + 2) := by nlinarith
    have hd2 : 2 ∣ n₁ ^ 2 := ⟨6 * k * (k + 2), by linarith⟩
    obtain ⟨n₂, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow hd2
    have hn₂ : n₂ ^ 2 = 3 * k * (k + 2) := by nlinarith
    have hd3 : 3 ∣ n₂ ^ 2 := ⟨k * (k + 2), by linarith⟩
    obtain ⟨y, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow hd3
    have h3y2 : 3 * y ^ 2 = k * (k + 2) := by nlinarith
    let x : ℕ := k + 1
    have hZ : 3 * (y : ℤ) ^ 2 = ((x : ℤ) - 1) * ((x : ℤ) + 1) := by
      have hcast : ((3 * y ^ 2 : ℕ) : ℤ) = ((k * (k + 2) : ℕ) : ℤ) := congrArg Nat.cast h3y2
      dsimp [x]; push_cast at hcast ⊢; linarith
    exact ⟨x, y, by omega, by omega, by omega, by ring, by linarith⟩
  · have hx2 : 2 ≤ x := by nlinarith [show (1 : ℤ) ≤ y by omega]
    refine ⟨?_, by omega⟩
    have hZ : (n : ℤ) ^ 2 = ((12 * w * (w + 4) : ℕ) : ℤ) := by
      have hwZ : (w : ℤ) = 2 * (x : ℤ) - 2 := by omega
      push_cast; rw [hn_eq, hwZ]; push_cast; linear_combination -48 * hpell
    exact_mod_cast hZ

/-- Diophantine parametrization for $(u, v) = (1, 5)$ and odd $w$: $n^2 = 15w(w + 6)$ with $n > 0$
holds iff $w = 6x - 3$, $n = 45y$, and $4x^2 - 15y^2 = 1$ for some positive $x, y \in \mathbb{N}$.
-/
theorem sq_eq_fifteen_mul_add_six_iff {w n : ℕ} (hw : w % 2 = 1) :
    n ^ 2 = 15 * w * (w + 6) ∧ 0 < n ↔
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ w = 6 * x - 3 ∧ n = 45 * y ∧
        4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1 := by
  refine ⟨fun ⟨hn2, hn0⟩ ↦ ?_, fun ⟨x, y, _, hy0, hw_eq, hn_eq, hpell⟩ ↦ ?_⟩
  · have hd1 : 3 ∣ n ^ 2 := ⟨5 * w * (w + 6), by linarith⟩
    obtain ⟨n₁, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow hd1
    have hn₁ : 3 * n₁ ^ 2 = 5 * w * (w + 6) := by nlinarith
    have hdvd_prod : 3 ∣ 5 * w * (w + 6) := ⟨n₁ ^ 2, hn₁.symm⟩
    have hdvd_w : 3 ∣ w := by
      rcases Nat.prime_three.dvd_mul.mp hdvd_prod with h5w | hw6
      · rcases Nat.prime_three.dvd_mul.mp h5w with h5 | hw3 <;> omega
      · omega
    let x : ℕ := (w + 3) / 6
    have hx0 : 0 < x := by omega
    have hw_eq : w = 6 * x - 3 := by omega
    have hw6_eq : 6 * x - 3 + 6 = 6 * x + 3 := by omega
    rw [hw_eq, hw6_eq] at hn₁
    have hn₁_sq : n₁ ^ 2 = 15 * (2 * x - 1) * (2 * x + 1) := by
      have h1 : 6 * x - 3 = 3 * (2 * x - 1) := by omega
      have h2 : 6 * x + 3 = 3 * (2 * x + 1) := by omega
      rw [h1, h2] at hn₁; nlinarith
    have hd2 : 3 ∣ n₁ ^ 2 := ⟨5 * (2 * x - 1) * (2 * x + 1), by linarith⟩
    obtain ⟨n₂, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow hd2
    have hn₂ : 3 * n₂ ^ 2 = 5 * (2 * x - 1) * (2 * x + 1) := by nlinarith
    have hdvd5_prod : 5 ∣ 3 * n₂ ^ 2 := ⟨(2 * x - 1) * (2 * x + 1), by linarith⟩
    have hdvd5_sq : 5 ∣ n₂ ^ 2 := by
      rcases (by decide : Nat.Prime 5).dvd_mul.mp hdvd5_prod with h53 | h5n <;> [omega; exact h5n]
    obtain ⟨y, rfl⟩ := (by decide : Nat.Prime 5).dvd_of_dvd_pow hdvd5_sq
    have h15y2 : 15 * y ^ 2 = (2 * x - 1) * (2 * x + 1) := by nlinarith
    have hZ : 15 * (y : ℤ) ^ 2 = (2 * (x : ℤ) - 1) * (2 * (x : ℤ) + 1) := by
      have hcast : ((15 * y ^ 2 : ℕ) : ℤ) = (((2 * x - 1) * (2 * x + 1) : ℕ) : ℤ) :=
        congrArg Nat.cast h15y2
      have h1 : 1 ≤ 2 * x := by omega
      push_cast [h1] at hcast; exact hcast
    exact ⟨x, y, hx0, by omega, hw_eq, by ring, by linarith⟩
  · have hx2 : 2 ≤ x := by nlinarith [show (1 : ℤ) ≤ y by omega]
    refine ⟨?_, by omega⟩
    have hZ : (n : ℤ) ^ 2 = ((15 * w * (w + 6) : ℕ) : ℤ) := by
      have hwZ : (w : ℤ) = 6 * (x : ℤ) - 3 := by omega
      push_cast; rw [hn_eq, hwZ]; push_cast; linear_combination -135 * hpell
    exact_mod_cast hZ

/-- **Complete Diophantine classification in the sorted excess variables $(u, v, w, n)$**:
positive equal-parity integers $1 \le u \le v \le w$ and $n > 0$ satisfy
$n^2 = 3(u + v + w)uvw$ and $3uvw < 16(u + v + w)$ if and only if $(u, v, w, n) = (3, 3, 3, 27)$
or $(u, v, w, n)$ belongs to one of the three Pell-type families $(u, v) \in
\{(1, 1), (2, 2), (1, 5)\}$. -/
theorem diophantine_uvw_iff {u v w n : ℕ} :
    (1 ≤ u ∧ u ≤ v ∧ v ≤ w ∧ u % 2 = v % 2 ∧ v % 2 = w % 2 ∧ 0 < n ∧
      n ^ 2 = 3 * (u + v + w) * u * v * w ∧ 3 * u * v * w < 16 * (u + v + w)) ↔
      (u = 3 ∧ v = 3 ∧ w = 3 ∧ n = 27) ∨
      (u = 1 ∧ v = 1 ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ w = 2 * x - 1 ∧ n = 3 * y ∧
        4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) ∨
      (u = 2 ∧ v = 2 ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ w = 2 * x - 2 ∧ n = 12 * y ∧
        (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) ∨
      (u = 1 ∧ v = 5 ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ w = 6 * x - 3 ∧ n = 45 * y ∧
        4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1) := by
  refine ⟨fun ⟨hu1, huv, hvw, hp1, hp2, hn0, hn2, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hu3 : u ≤ 3 := u_le_three_of_mul_lt hu1 huv hvw hlt
    have hucases : u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases hucases with rfl | rfl | rfl
    · have hv11 : v ≤ 11 := by
        by_contra! hv12; nlinarith [Nat.mul_le_mul_right w (show 12 ≤ v by omega)]
      have hvcases : v = 1 ∨ v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 9 ∨ v = 11 := by omega
      have hw_odd : w % 2 = 1 := by omega
      rcases hvcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl, (sq_eq_three_mul_add_two_iff hw_odd).mp ⟨by linarith, hn0⟩⟩)
      · exact absurd ⟨n, by linarith⟩ (not_isSquare_nine_mul_add_four_of_odd hw_odd)
      · exact Or.inr (Or.inr (Or.inr
          ⟨rfl, rfl, (sq_eq_fifteen_mul_add_six_iff hw_odd).mp ⟨by linarith, hn0⟩⟩))
      · exact absurd ⟨n, by linarith⟩ (not_isSquare_twentyOne_mul_add_eight_of_odd hw_odd)
      · exact absurd ⟨n, by linarith⟩
          (w_le_thirteen_and_not_isSquare_twentySeven hw_odd hvw (by linarith)).2
      · obtain ⟨hw11, hnsq⟩ := w_eq_eleven_and_not_isSquare_thirtyThree hvw (by linarith)
        subst hw11; exact absurd ⟨n, by linarith⟩ hnsq
    · have hv6 : v ≤ 6 := by
        by_contra! hv7; nlinarith [Nat.mul_le_mul_right w (show 7 ≤ v by omega)]
      have hvcases : v = 2 ∨ v = 4 ∨ v = 6 := by omega
      have hw_even : w % 2 = 0 := by omega
      rcases hvcases with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, (sq_eq_twelve_mul_add_four_iff hw_even).mp ⟨by linarith, hn0⟩⟩))
      · exact absurd ⟨n, by linarith⟩
          (w_le_ten_and_not_isSquare_twentyFour hw_even hvw (by linarith)).2
      · obtain ⟨hw6, hnsq⟩ := w_eq_six_and_not_isSquare_six_cube_mul_fourteen hvw (by linarith)
        subst hw6; exact absurd ⟨n, by linarith⟩ hnsq
    · have hv3 : v = 3 := by
        have hv4 : v ≤ 4 := by
          by_contra! hv5; nlinarith [Nat.mul_le_mul_right w (show 5 ≤ v by omega)]
        omega
      subst hv3
      have hw_odd : w % 2 = 1 := by omega
      have hw3 : w = 3 :=
        (w_le_seven_and_isSquare_twentySeven_iff hw_odd hvw (by linarith)).2.mp ⟨n, by linarith⟩
      subst hw3; exact Or.inl ⟨rfl, rfl, rfl, by nlinarith⟩
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, x, y, hx0, hy0, hw_eq, hn_eq, hpell⟩ |
      ⟨rfl, rfl, x, y, hx0, hy0, hw_eq, hn_eq, hpell⟩ |
      ⟨rfl, rfl, x, y, hx0, hy0, hw_eq, hn_eq, hpell⟩
    · exact ⟨by omega, by omega, by omega, rfl, rfl, by omega, by norm_num, by norm_num⟩
    · have hw_odd : w % 2 = 1 := by omega
      obtain ⟨hn2, hn0⟩ := (sq_eq_three_mul_add_two_iff hw_odd).mpr
        ⟨x, y, hx0, hy0, hw_eq, hn_eq, hpell⟩
      exact ⟨by omega, by omega, by omega, rfl, by omega, hn0, by linarith, by omega⟩
    · have hx2 : 2 ≤ x := by nlinarith [show (1 : ℤ) ≤ y by omega]
      have hw_even : w % 2 = 0 := by omega
      obtain ⟨hn2, hn0⟩ := (sq_eq_twelve_mul_add_four_iff hw_even).mpr
        ⟨x, y, hx0, hy0, hw_eq, hn_eq, hpell⟩
      exact ⟨by omega, by omega, by omega, rfl, by omega, hn0, by linarith, by omega⟩
    · have hx2 : 2 ≤ x := by nlinarith [show (1 : ℤ) ≤ y by omega]
      have hw_odd : w % 2 = 1 := by omega
      obtain ⟨hn2, hn0⟩ := (sq_eq_fifteen_mul_add_six_iff hw_odd).mpr
        ⟨x, y, hx0, hy0, hw_eq, hn_eq, hpell⟩
      exact ⟨by omega, by omega, by omega, rfl, by omega, hn0, by linarith, by omega⟩

/-! ### Perimeters, Areas, and Parity Invariants of the Four Families -/

section InvariantsAndMainTheorem

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Converse Heron area evaluation for side lengths $a\sqrt{3}, b\sqrt{3}, c\sqrt{3}$: if
$n^2 = 3(a + b + c)(-a + b + c)(a - b + c)(a + b - c)$, then `T.volume = n * √3 / 4`. -/
theorem volume_eq_of_hasSideLengths_mul_sqrt_three {T : Affine.Triangle ℝ P} {a b c n : ℕ}
    (hS : HasSideLengths T ((a : ℝ) * Real.sqrt 3) ((b : ℝ) * Real.sqrt 3) ((c : ℝ) * Real.sqrt 3))
    (hn : (n : ℤ) ^ 2 =
      3 * ((a : ℤ) + b + c) * (-(a : ℤ) + b + c) * ((a : ℤ) - b + c) * ((a : ℤ) + b - c)) :
    T.volume = (n : ℝ) * Real.sqrt 3 / 4 := by
  have h16 := volume_sq_eq_of_hasSideLengths hS
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR : ((a : ℝ) * Real.sqrt 3 + (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 3) *
      (-((a : ℝ) * Real.sqrt 3) + (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 3) *
      ((a : ℝ) * Real.sqrt 3 - (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 3) *
      ((a : ℝ) * Real.sqrt 3 + (b : ℝ) * Real.sqrt 3 - (c : ℝ) * Real.sqrt 3) =
      ((a : ℝ) + b + c) * (-(a : ℝ) + b + c) * ((a : ℝ) - b + c) * ((a : ℝ) + b - c) *
        (Real.sqrt 3 ^ 2) ^ 2 := by ring
  have hnR : (n : ℝ) ^ 2 =
      3 * ((a : ℝ) + b + c) * (-(a : ℝ) + b + c) * ((a : ℝ) - b + c) * ((a : ℝ) + b - c) := by
    exact_mod_cast hn
  rw [hR, hs3_sq] at h16
  have hsq : (4 * T.volume) ^ 2 = ((n : ℝ) * Real.sqrt 3) ^ 2 := by
    linear_combination h16 - 3 * hnR - (n : ℝ) ^ 2 * hs3_sq
  have heq : 4 * T.volume = (n : ℝ) * Real.sqrt 3 :=
    (sq_eq_sq₀ (by positivity [T.volume_pos]) (by positivity)).mp hsq
  linarith

/-- Perimeter $9\sqrt{3}$ and area $\frac{27\sqrt{3}}{4}$ for the exceptional equilateral triangle
of side length $3\sqrt{3}$. -/
theorem perimeter_and_volume_exceptional {T : Affine.Triangle ℝ P}
    (hS : HasSideLengths T (3 * Real.sqrt 3) (3 * Real.sqrt 3) (3 * Real.sqrt 3)) :
    trianglePerimeter T = 9 * Real.sqrt 3 ∧ T.volume = 27 * Real.sqrt 3 / 4 := by
  have hS' : HasSideLengths T (((3 : ℕ) : ℝ) * Real.sqrt 3) (((3 : ℕ) : ℝ) * Real.sqrt 3)
      (((3 : ℕ) : ℝ) * Real.sqrt 3) := by simpa using hS
  refine ⟨by rw [trianglePerimeter_eq_of_hasSideLengths hS]; ring, ?_⟩
  simpa using volume_eq_of_hasSideLengths_mul_sqrt_three (n := 27) hS' (by norm_num)

/-- Every natural-number solution $(x, y)$ of $4x^2 - 3y^2 = 1$ has odd $y$. -/
theorem odd_y_of_caseA {x y : ℕ} (hpell : 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) : Odd y := by
  have hnat : 4 * (x * x) = 1 + 3 * (y * y) := by
    have hZ : ((4 * (x * x) : ℕ) : ℤ) = ((1 + 3 * (y * y) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast hZ
  rw [Nat.odd_iff]; by_contra h
  have hy0 : y % 2 = 0 := by omega
  have hmod : (4 * (x * x)) % 2 = (1 + 3 * (y * y)) % 2 := congrArg (· % 2) hnat
  rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod 3, Nat.mul_mod y, hy0] at hmod; omega

/-- Perimeter $(2x + 1)\sqrt{3}$ and area $\frac{3y}{4}\sqrt{3}$ for a triangle in the
$4x^2 - 3y^2 = 1$ family. -/
theorem perimeter_and_volume_caseA {T : Affine.Triangle ℝ P} {x y : ℕ}
    (hpell : 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1)
    (hS : HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (Real.sqrt 3)) :
    trianglePerimeter T = ((2 * x + 1 : ℕ) : ℝ) * Real.sqrt 3 ∧
      T.volume = (3 * (y : ℝ) / 4) * Real.sqrt 3 := by
  have hS' : HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3)
      (((1 : ℕ) : ℝ) * Real.sqrt 3) := by simpa using hS
  have hn : ((3 * y : ℕ) : ℤ) ^ 2 =
      3 * ((x : ℤ) + x + 1) * (-(x : ℤ) + x + 1) * ((x : ℤ) - x + 1) * ((x : ℤ) + x - 1) := by
    push_cast; linear_combination -3 * hpell
  have hV := volume_eq_of_hasSideLengths_mul_sqrt_three hS' hn
  exact ⟨by rw [trianglePerimeter_eq_of_hasSideLengths hS]; push_cast; ring,
    by rw [hV]; push_cast; ring⟩

/-- Every solution $(x, y)$ of $x^2 - 3y^2 = 1$ with $y > 0$ satisfies $x \ge 2$. -/
theorem two_le_x_of_caseB {x y : ℕ} (hy : 0 < y) (hpell : (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    2 ≤ x := by nlinarith [show (1 : ℤ) ≤ y by omega]

/-- Perimeter $(2x + 2)\sqrt{3}$ and area $3y\sqrt{3}$ for a triangle in the $x^2 - 3y^2 = 1$
family. -/
theorem perimeter_and_volume_caseB {T : Affine.Triangle ℝ P} {x y : ℕ}
    (hpell : (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1)
    (hS : HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (2 * Real.sqrt 3)) :
    trianglePerimeter T = ((2 * x + 2 : ℕ) : ℝ) * Real.sqrt 3 ∧
      T.volume = (3 * (y : ℝ)) * Real.sqrt 3 := by
  have hS' : HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3)
      (((2 : ℕ) : ℝ) * Real.sqrt 3) := by simpa using hS
  have hn : ((12 * y : ℕ) : ℤ) ^ 2 =
      3 * ((x : ℤ) + x + 2) * (-(x : ℤ) + x + 2) * ((x : ℤ) - x + 2) * ((x : ℤ) + x - 2) := by
    push_cast; linear_combination -48 * hpell
  have hV := volume_eq_of_hasSideLengths_mul_sqrt_three hS' hn
  exact ⟨by rw [trianglePerimeter_eq_of_hasSideLengths hS]; push_cast; ring,
    by rw [hV]; push_cast; ring⟩

/-- Every solution $(x, y)$ of $4x^2 - 15y^2 = 1$ with $y > 0$ satisfies $x \ge 2$, `Even x`, and
`Odd y`. -/
theorem two_le_and_even_x_and_odd_y_of_caseC {x y : ℕ} (hy : 0 < y)
    (hpell : 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1) : 2 ≤ x ∧ Even x ∧ Odd y := by
  have hx2 : 2 ≤ x := by nlinarith [show (1 : ℤ) ≤ y by omega]
  have hnat : 4 * (x * x) = 1 + 15 * (y * y) := by
    have hZ : ((4 * (x * x) : ℕ) : ℤ) = ((1 + 15 * (y * y) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast hZ
  have hy_odd : Odd y := by
    rw [Nat.odd_iff]; by_contra h
    have hy0 : y % 2 = 0 := by omega
    have hmod : (4 * (x * x)) % 2 = (1 + 15 * (y * y)) % 2 := congrArg (· % 2) hnat
    rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod 15, Nat.mul_mod y, hy0] at hmod; omega
  have hx_even : Even x := by
    rw [Nat.even_iff]; by_contra h
    have hy1 : y % 2 = 1 := Nat.odd_iff.mp hy_odd
    have hx8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    have hy8 : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
    have hmod : (4 * (x * x)) % 8 = (1 + 15 * (y * y)) % 8 := congrArg (· % 8) hnat
    rw [Nat.mul_mod, Nat.mul_mod x, Nat.add_mod, Nat.mul_mod 15, Nat.mul_mod y] at hmod
    rcases hx8 with hx' | hx' | hx' | hx' <;> rcases hy8 with hy' | hy' | hy' | hy' <;>
      rw [hx', hy'] at hmod <;> omega
  exact ⟨hx2, hx_even, hy_odd⟩

/-- Perimeter $(6x + 3)\sqrt{3}$ and area $\frac{45y}{4}\sqrt{3}$ for a triangle in the
$4x^2 - 15y^2 = 1$ family. -/
theorem perimeter_and_volume_caseC {T : Affine.Triangle ℝ P} {x y : ℕ} (hy : 0 < y)
    (hpell : 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1)
    (hS : HasSideLengths T (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3)
      (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3) (3 * Real.sqrt 3)) :
    trianglePerimeter T = ((6 * x + 3 : ℕ) : ℝ) * Real.sqrt 3 ∧
      T.volume = (45 * (y : ℝ) / 4) * Real.sqrt 3 := by
  have hx2 : 2 ≤ x := (two_le_and_even_x_and_odd_y_of_caseC hy hpell).1
  have h1 : 1 ≤ 3 * x := by omega
  have hS' : HasSideLengths T (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3)
      (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3) (((3 : ℕ) : ℝ) * Real.sqrt 3) := by simpa using hS
  have hn : ((45 * y : ℕ) : ℤ) ^ 2 =
      3 * (((3 * x + 1 : ℕ) : ℤ) + (3 * x - 1 : ℕ) + (3 : ℕ)) *
        (-((3 * x + 1 : ℕ) : ℤ) + (3 * x - 1 : ℕ) + (3 : ℕ)) *
        (((3 * x + 1 : ℕ) : ℤ) - (3 * x - 1 : ℕ) + (3 : ℕ)) *
        (((3 * x + 1 : ℕ) : ℤ) + (3 * x - 1 : ℕ) - (3 : ℕ)) := by
    push_cast [h1]; linear_combination -135 * hpell
  have hV := volume_eq_of_hasSideLengths_mul_sqrt_three hS' hn
  exact ⟨by rw [trianglePerimeter_eq_of_hasSideLengths hS]; push_cast [h1]; ring,
    by rw [hV]; push_cast; ring⟩

/-! ### The Main Classification Theorem in Arbitrary Euclidean Spaces -/

private lemma exists_sorted_hasSideLengths {T : Affine.Triangle ℝ P} {a₀ b₀ c₀ : ℕ}
    (hS : HasSideLengths T ((a₀ : ℝ) * Real.sqrt 3) ((b₀ : ℝ) * Real.sqrt 3)
      ((c₀ : ℝ) * Real.sqrt 3)) :
    ∃ a b c : ℕ, c ≤ b ∧ b ≤ a ∧
      HasSideLengths T ((a : ℝ) * Real.sqrt 3) ((b : ℝ) * Real.sqrt 3) ((c : ℝ) * Real.sqrt 3) := by
  rcases le_total a₀ b₀ with hab | hba
  · rcases le_total b₀ c₀ with hbc | hcb
    · exact ⟨c₀, b₀, a₀, hab, hbc, hS.rotate.rotate.swap_right⟩
    · rcases le_total a₀ c₀ with hac | hca
      · exact ⟨b₀, c₀, a₀, hac, hcb, hS.rotate⟩
      · exact ⟨b₀, a₀, c₀, hca, hab, hS.swap_left⟩
  · rcases le_total b₀ c₀ with hbc | hcb
    · rcases le_total a₀ c₀ with hac | hca
      · exact ⟨c₀, a₀, b₀, hba, hac, hS.rotate.rotate⟩
      · exact ⟨a₀, c₀, b₀, hbc, hca, hS.swap_right⟩
    · exact ⟨a₀, b₀, c₀, hcb, hba, hS⟩

/-- **Main classification of perimeter-dominant Eisenstein--Heron triangles**: a triangle
`T : Affine.Triangle ℝ P` in an arbitrary Euclidean affine space is both perimeter-dominant and an
Eisenstein--Heron triangle if and only if it is the equilateral triangle of side length $3\sqrt{3}$
or belongs to one of the three Pell-type infinite families. -/
theorem isPerimeterDominant_and_isEisensteinHeronTriangle_iff (T : Affine.Triangle ℝ P) :
    (IsPerimeterDominant T ∧ IsEisensteinHeronTriangle T) ↔
      HasSideLengths T (3 * Real.sqrt 3) (3 * Real.sqrt 3) (3 * Real.sqrt 3) ∨
      (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 ∧
        HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (Real.sqrt 3)) ∨
      (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 ∧
        HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3)
          (2 * Real.sqrt 3)) ∨
      (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1 ∧
        HasSideLengths T (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3)
          (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3) (3 * Real.sqrt 3)) := by
  refine ⟨fun ⟨hPD, hEH⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a₀, b₀, c₀, n, _, _, _, hn0, hS₀, hV⟩ :=
      (isEisensteinHeronTriangle_iff_hasSideLengths T).mp hEH
    obtain ⟨a, b, c, hcb, hba, hS⟩ := exists_sorted_hasSideLengths hS₀
    obtain ⟨habc₁, habc₂, habc₃⟩ := eisensteinHeron_nat_triangle_ineq hS
    let u : ℕ := b + c - a; let v : ℕ := a + c - b; let w : ℕ := a + b - c
    have hsum : u + v + w = a + b + c := by omega
    have hZ_eq := eisensteinHeron_area_sq_eq hS hV
    have hn2 : n ^ 2 = 3 * (u + v + w) * u * v * w := by
      have hZ' : (n : ℤ) ^ 2 = ((3 * (u + v + w) * u * v * w : ℕ) : ℤ) := by
        have huZ : (u : ℤ) = -(a : ℤ) + b + c := by omega
        have hvZ : (v : ℤ) = (a : ℤ) - b + c := by omega
        have hwZ : (w : ℤ) = (a : ℤ) + b - c := by omega
        have hsZ : ((u + v + w : ℕ) : ℤ) = (a : ℤ) + b + c := by omega
        push_cast [hsZ, huZ, hvZ, hwZ]; exact hZ_eq
      exact_mod_cast hZ'
    have hZ_lt := (isPerimeterDominant_iff_sq_lt_sixteen_mul_sq hS hV).mp hPD
    have hn2_lt : n ^ 2 < 16 * (u + v + w) ^ 2 := by
      have hlt_abc : n ^ 2 < 16 * (a + b + c) ^ 2 := by exact_mod_cast hZ_lt
      rwa [hsum]
    have hlt : 3 * u * v * w < 16 * (u + v + w) := by
      have hpos : 0 < u + v + w := by omega
      nlinarith
    rcases diophantine_uvw_iff.mp
        ⟨by omega, by omega, by omega, by omega, by omega, hn0, hn2, hlt⟩ with
      ⟨hu, hv, hw, _⟩ | ⟨hu, hv, x, y, hx0, hy0, hw, _, hpell⟩ |
      ⟨hu, hv, x, y, hx0, hy0, hw, _, hpell⟩ | ⟨hu, hv, x, y, hx0, hy0, hw, _, hpell⟩
    · have ha : a = 3 := by omega
      have hb : b = 3 := by omega
      have hc : c = 3 := by omega
      rw [ha, hb, hc] at hS; exact Or.inl (by simpa using hS)
    · have ha : a = x := by omega
      have hb : b = x := by omega
      have hc : c = 1 := by omega
      rw [ha, hb, hc] at hS; exact Or.inr (Or.inl ⟨x, y, hx0, hy0, hpell, by simpa using hS⟩)
    · have hx2 : 2 ≤ x := two_le_x_of_caseB hy0 hpell
      have ha : a = x := by omega
      have hb : b = x := by omega
      have hc : c = 2 := by omega
      rw [ha, hb, hc] at hS
      exact Or.inr (Or.inr (Or.inl ⟨x, y, hx0, hy0, hpell, by simpa using hS⟩))
    · have hx2 : 2 ≤ x := (two_le_and_even_x_and_odd_y_of_caseC hy0 hpell).1
      have ha : a = 3 * x + 1 := by omega
      have hb : b = 3 * x - 1 := by omega
      have hc : c = 3 := by omega
      rw [ha, hb, hc] at hS
      exact Or.inr (Or.inr (Or.inr ⟨x, y, hx0, hy0, hpell, by simpa using hS⟩))
  · rcases h with hS | ⟨x, y, hx0, hy0, hpell, hS⟩ | ⟨x, y, hx0, hy0, hpell, hS⟩ |
      ⟨x, y, hx0, hy0, hpell, hS⟩
    · obtain ⟨_, hV⟩ := perimeter_and_volume_exceptional hS
      have hS' : HasSideLengths T (((3 : ℕ) : ℝ) * Real.sqrt 3) (((3 : ℕ) : ℝ) * Real.sqrt 3)
          (((3 : ℕ) : ℝ) * Real.sqrt 3) := by simpa using hS
      have hV' : T.volume = ((27 : ℕ) : ℝ) * Real.sqrt 3 / 4 := by simpa using hV
      exact ⟨(isPerimeterDominant_iff_lt_four_mul_sum hS' hV').mpr (by omega),
        (isEisensteinHeronTriangle_iff_hasSideLengths T).mpr
          ⟨3, 3, 3, 27, by omega, by omega, by omega, by omega, hS', hV'⟩⟩
    · obtain ⟨_, hV⟩ := perimeter_and_volume_caseA hpell hS
      have hS' : HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3)
          (((1 : ℕ) : ℝ) * Real.sqrt 3) := by simpa using hS
      have hV' : T.volume = ((3 * y : ℕ) : ℝ) * Real.sqrt 3 / 4 := by rw [hV]; push_cast; ring
      have hlt : 3 * y < 4 * (x + x + 1) := by
        have hsq : ((3 * y : ℕ) : ℤ) ^ 2 < (4 * ((x : ℤ) + x + 1)) ^ 2 := by push_cast; nlinarith
        by_contra! hge
        nlinarith [show 4 * ((x : ℤ) + x + 1) ≤ 3 * (y : ℤ) by omega,
          show (0 : ℤ) ≤ 4 * ((x : ℤ) + x + 1) by positivity]
      exact ⟨(isPerimeterDominant_iff_lt_four_mul_sum hS' hV').mpr hlt,
        (isEisensteinHeronTriangle_iff_hasSideLengths T).mpr
          ⟨x, x, 1, 3 * y, hx0, hx0, by omega, by omega, hS', hV'⟩⟩
    · obtain ⟨_, hV⟩ := perimeter_and_volume_caseB hpell hS
      have hS' : HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3)
          (((2 : ℕ) : ℝ) * Real.sqrt 3) := by simpa using hS
      have hV' : T.volume = ((12 * y : ℕ) : ℝ) * Real.sqrt 3 / 4 := by rw [hV]; push_cast; ring
      have hlt : 12 * y < 4 * (x + x + 2) := by
        have hsq : (3 * (y : ℤ)) ^ 2 < (2 * (x : ℤ) + 2) ^ 2 := by nlinarith
        by_contra! hge
        nlinarith [show 2 * (x : ℤ) + 2 ≤ 3 * (y : ℤ) by omega,
          show (0 : ℤ) ≤ 2 * (x : ℤ) + 2 by positivity]
      exact ⟨(isPerimeterDominant_iff_lt_four_mul_sum hS' hV').mpr hlt,
        (isEisensteinHeronTriangle_iff_hasSideLengths T).mpr
          ⟨x, x, 2, 12 * y, hx0, hx0, by omega, by omega, hS', hV'⟩⟩
    · have hx2 : 2 ≤ x := (two_le_and_even_x_and_odd_y_of_caseC hy0 hpell).1
      obtain ⟨_, hV⟩ := perimeter_and_volume_caseC hy0 hpell hS
      have hS' : HasSideLengths T (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3)
          (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3) (((3 : ℕ) : ℝ) * Real.sqrt 3) := by simpa using hS
      have hV' : T.volume = ((45 * y : ℕ) : ℝ) * Real.sqrt 3 / 4 := by rw [hV]; push_cast; ring
      have hlt : 45 * y < 4 * ((3 * x + 1) + (3 * x - 1) + 3) := by
        have hsq : (15 * (y : ℤ)) ^ 2 < (8 * (x : ℤ) + 4) ^ 2 := by nlinarith
        by_contra! hge
        nlinarith [show 8 * (x : ℤ) + 4 ≤ 15 * (y : ℤ) by omega,
          show (0 : ℤ) ≤ 8 * (x : ℤ) + 4 by positivity]
      exact ⟨(isPerimeterDominant_iff_lt_four_mul_sum hS' hV').mpr hlt,
        (isEisensteinHeronTriangle_iff_hasSideLengths T).mpr
          ⟨3 * x + 1, 3 * x - 1, 3, 45 * y, by omega, by omega, by omega, by omega, hS', hV'⟩⟩

/-! ### Branch Disjointness, Equilateral Characterization, and Area Integrality Criterion -/

private lemma nat_sum_and_mem_of_hasSideLengths {T : Affine.Triangle ℝ P} {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h₁ : HasSideLengths T ((a₁ : ℝ) * Real.sqrt 3) ((b₁ : ℝ) * Real.sqrt 3)
      ((c₁ : ℝ) * Real.sqrt 3))
    (h₂ : HasSideLengths T ((a₂ : ℝ) * Real.sqrt 3) ((b₂ : ℝ) * Real.sqrt 3)
      ((c₂ : ℝ) * Real.sqrt 3)) :
    a₁ + b₁ + c₁ = a₂ + b₂ + c₂ ∧ (c₁ = a₂ ∨ c₁ = b₂ ∨ c₁ = c₂) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hP₁ := trianglePerimeter_eq_of_hasSideLengths h₁
  have hP₂ := trianglePerimeter_eq_of_hasSideLengths h₂
  have hsumR : ((a₁ + b₁ + c₁ : ℕ) : ℝ) * Real.sqrt 3 =
      ((a₂ + b₂ + c₂ : ℕ) : ℝ) * Real.sqrt 3 := by push_cast; linarith
  have hsum : a₁ + b₁ + c₁ = a₂ + b₂ + c₂ := Nat.cast_inj.mp (mul_right_cancel₀ hs3.ne' hsumR)
  obtain ⟨σ, -, -, hc₁⟩ := hasSideLengths_iff.mp h₁
  have hmemR := h₂.dist_points_eq_or (σ.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  rw [hc₁] at hmemR
  refine ⟨hsum, ?_⟩
  rcases hmemR with h | h | h
  · exact Or.inl (Nat.cast_inj.mp (mul_right_cancel₀ hs3.ne' h))
  · exact Or.inr (Or.inl (Nat.cast_inj.mp (mul_right_cancel₀ hs3.ne' h)))
  · exact Or.inr (Or.inr (Nat.cast_inj.mp (mul_right_cancel₀ hs3.ne' h)))

/-- **Mutual exclusivity of the four classification branches** on any `T : Affine.Triangle ℝ P`. -/
theorem branches_pairwise_disjoint (T : Affine.Triangle ℝ P) :
    let B₀ := HasSideLengths T (3 * Real.sqrt 3) (3 * Real.sqrt 3) (3 * Real.sqrt 3)
    let Bₐ := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 ∧
      HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (Real.sqrt 3)
    let B_b := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 ∧
      HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (2 * Real.sqrt 3)
    let B_c := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1 ∧
      HasSideLengths T (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3)
        (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3) (3 * Real.sqrt 3)
    ¬ (B₀ ∧ Bₐ) ∧ ¬ (B₀ ∧ B_b) ∧ ¬ (B₀ ∧ B_c) ∧
      ¬ (Bₐ ∧ B_b) ∧ ¬ (Bₐ ∧ B_c) ∧ ¬ (B_b ∧ B_c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h₀, x, _, _, _, _, hₐ⟩
    have h := (nat_sum_and_mem_of_hasSideLengths (a₁ := x) (b₁ := x) (c₁ := 1)
      (a₂ := 3) (b₂ := 3) (c₂ := 3) (by simpa using hₐ) (by simpa using h₀)).2
    omega
  · rintro ⟨h₀, x, _, _, _, _, h_b⟩
    have h := (nat_sum_and_mem_of_hasSideLengths (a₁ := x) (b₁ := x) (c₁ := 2)
      (a₂ := 3) (b₂ := 3) (c₂ := 3) (by simpa using h_b) (by simpa using h₀)).2
    omega
  · rintro ⟨h₀, x, y, _, hy, hpell, h_c⟩
    have hx2 := (two_le_and_even_x_and_odd_y_of_caseC hy hpell).1
    have h := (nat_sum_and_mem_of_hasSideLengths (a₁ := 3 * x + 1) (b₁ := 3 * x - 1) (c₁ := 3)
      (a₂ := 3) (b₂ := 3) (c₂ := 3) (by simpa using h_c) (by simpa using h₀)).1
    omega
  · rintro ⟨⟨x₁, _, _, _, _, hₐ⟩, ⟨x₂, _, _, _, _, h_b⟩⟩
    have h := (nat_sum_and_mem_of_hasSideLengths (a₁ := x₁) (b₁ := x₁) (c₁ := 1)
      (a₂ := x₂) (b₂ := x₂) (c₂ := 2) (by simpa using hₐ) (by simpa using h_b)).1
    omega
  · rintro ⟨⟨x₁, _, _, _, _, hₐ⟩, ⟨x₂, y₂, _, hy₂, hpell₂, h_c⟩⟩
    have hx2 := (two_le_and_even_x_and_odd_y_of_caseC hy₂ hpell₂).1
    have h := (nat_sum_and_mem_of_hasSideLengths (a₁ := x₁) (b₁ := x₁) (c₁ := 1)
      (a₂ := 3 * x₂ + 1) (b₂ := 3 * x₂ - 1) (c₂ := 3)
      (by simpa using hₐ) (by simpa using h_c)).2
    omega
  · rintro ⟨⟨x₁, _, _, _, _, h_b⟩, ⟨x₂, y₂, _, hy₂, hpell₂, h_c⟩⟩
    have hx2 := (two_le_and_even_x_and_odd_y_of_caseC hy₂ hpell₂).1
    have h := (nat_sum_and_mem_of_hasSideLengths (a₁ := x₁) (b₁ := x₁) (c₁ := 2)
      (a₂ := 3 * x₂ + 1) (b₂ := 3 * x₂ - 1) (c₂ := 3)
      (by simpa using h_b) (by simpa using h_c)).1
    omega

/-- A triangle with `HasSideLengths T x y z` is equilateral if and only if `x = y ∧ y = z`. -/
theorem HasSideLengths.equilateral_iff {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (hS : HasSideLengths T x y z) : T.Equilateral ↔ x = y ∧ y = z := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨hxy, hyz⟩ ↦ ⟨x, fun i j hij ↦ ?_⟩⟩
  · obtain ⟨σ, hx, hy, hz⟩ := hasSideLengths_iff.mp hS
    have h01 := hr (σ 0) (σ 1) (σ.injective.ne (by decide))
    have h12 := hr (σ 1) (σ 2) (σ.injective.ne (by decide))
    have h20 := hr (σ 2) (σ 0) (σ.injective.ne (by decide))
    exact ⟨by linarith, by linarith⟩
  · rcases hS.dist_points_eq_or hij with h | h | h <;> linarith

/-- Every triangle in the $4x^2 - 15y^2 = 1$ family is scalene (`T.Scalene`). -/
theorem scalene_of_caseC {T : Affine.Triangle ℝ P} {x y : ℕ} (hy : 0 < y)
    (hpell : 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1)
    (hS : HasSideLengths T (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3)
      (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3) (3 * Real.sqrt 3)) :
    T.Scalene := by
  have hx2 : 2 ≤ x := (two_le_and_even_x_and_odd_y_of_caseC hy hpell).1
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨σ, h01, h12, h20⟩ := hasSideLengths_iff.mp hS
  rw [← Affine.Simplex.scalene_reindex_iff σ.symm,
    Affine.Triangle.scalene_iff_dist_ne_and_dist_ne_and_dist_ne]
  have hd01 : dist ((T.reindex σ.symm).points 0) ((T.reindex σ.symm).points 1) =
      ((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3 := by simpa using h01
  have hd12 : dist ((T.reindex σ.symm).points 1) ((T.reindex σ.symm).points 2) =
      ((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3 := by simpa using h12
  have hd02 : dist ((T.reindex σ.symm).points 0) ((T.reindex σ.symm).points 2) =
      3 * Real.sqrt 3 := by rw [dist_comm]; simpa using h20
  rw [hd01, hd12, hd02]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have : 3 * x + 1 = 3 := Nat.cast_inj.mp (mul_right_cancel₀ hs3.ne' (by simpa using h))
    omega
  · have := Nat.cast_inj.mp (mul_right_cancel₀ hs3.ne' h); omega
  · have : 3 = 3 * x - 1 := Nat.cast_inj.mp (mul_right_cancel₀ hs3.ne' (by simpa using h))
    omega

/-- **Characterization of equilateral perimeter-dominant Eisenstein--Heron triangles**: the only
equilateral examples are those of side length $\sqrt{3}$ ($x = 1$ in the first family),
$2\sqrt{3}$ ($x = 2$ in the second family), and $3\sqrt{3}$ (the exceptional triangle). -/
theorem equilateral_and_isPerimeterDominant_and_isEisensteinHeronTriangle_iff
    (T : Affine.Triangle ℝ P) :
    (T.Equilateral ∧ IsPerimeterDominant T ∧ IsEisensteinHeronTriangle T) ↔
      HasSideLengths T (Real.sqrt 3) (Real.sqrt 3) (Real.sqrt 3) ∨
      HasSideLengths T (2 * Real.sqrt 3) (2 * Real.sqrt 3) (2 * Real.sqrt 3) ∨
      HasSideLengths T (3 * Real.sqrt 3) (3 * Real.sqrt 3) (3 * Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [isPerimeterDominant_and_isEisensteinHeronTriangle_iff]
  refine ⟨fun ⟨heq, hcls⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hcls with h3 | ⟨x, _, _, _, _, hS⟩ | ⟨x, _, _, _, _, hS⟩ | ⟨x, y, _, hy, hpell, hS⟩
    · exact Or.inr (Or.inr h3)
    · obtain ⟨_, h2⟩ := hS.equilateral_iff.mp heq
      have hx1 : (x : ℝ) = 1 := mul_right_cancel₀ hs3.ne' (by linarith)
      rw [hx1, one_mul] at hS; exact Or.inl hS
    · obtain ⟨_, h2⟩ := hS.equilateral_iff.mp heq
      have hx2 : (x : ℝ) = 2 := mul_right_cancel₀ hs3.ne' h2
      rw [hx2] at hS; exact Or.inr (Or.inl hS)
    · exfalso
      obtain ⟨h1, _⟩ := hS.equilateral_iff.mp heq
      have hx2 := (two_le_and_even_x_and_odd_y_of_caseC hy hpell).1
      have hnat := Nat.cast_inj.mp (mul_right_cancel₀ hs3.ne' h1); omega
  · rcases h with h1 | h2 | h3
    · refine ⟨h1.equilateral_iff.mpr ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨1, 1, by omega, by omega,
        by norm_num, by simpa using h1⟩)⟩
    · refine ⟨h2.equilateral_iff.mpr ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨2, 1, by omega, by omega,
        by norm_num, by simpa using h2⟩))⟩
    · exact ⟨h3.equilateral_iff.mpr ⟨rfl, rfl⟩, Or.inl h3⟩

/-- **Integer-multiple-of-$\sqrt{3}$ area criterion**: among all perimeter-dominant
Eisenstein--Heron triangles, the area `T.volume` is a positive integer multiple of $\sqrt{3}$ if
and only if `T` belongs to the $x^2 - 3y^2 = 1$ family. -/
theorem exists_volume_eq_nat_mul_sqrt_three_iff {T : Affine.Triangle ℝ P}
    (hPD : IsPerimeterDominant T) (hEH : IsEisensteinHeronTriangle T) :
    (∃ k : ℕ, 0 < k ∧ T.volume = (k : ℝ) * Real.sqrt 3) ↔
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 ∧
        HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (2 * Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun ⟨k, _, hk⟩ ↦ ?_, fun ⟨x, y, _, hy, hpell, hS⟩ ↦ ?_⟩
  · rcases (isPerimeterDominant_and_isEisensteinHeronTriangle_iff T).mp ⟨hPD, hEH⟩ with
      h3 | ⟨x, y, _, _, hpell, hS⟩ | hb | ⟨x, y, _, hy, hpell, hS⟩
    · exfalso
      have hV := (perimeter_and_volume_exceptional h3).2
      have hR : ((4 * k : ℕ) : ℝ) * Real.sqrt 3 = ((27 : ℕ) : ℝ) * Real.sqrt 3 := by
        push_cast; linarith
      have : 4 * k = 27 := Nat.cast_inj.mp (mul_right_cancel₀ hs3.ne' hR); omega
    · exfalso
      have hV := (perimeter_and_volume_caseA hpell hS).2
      obtain ⟨m, rfl⟩ := odd_y_of_caseA hpell
      have hR : ((4 * k : ℕ) : ℝ) * Real.sqrt 3 = ((3 * (2 * m + 1) : ℕ) : ℝ) * Real.sqrt 3 := by
        push_cast at hV ⊢; linarith
      have : 4 * k = 3 * (2 * m + 1) := Nat.cast_inj.mp (mul_right_cancel₀ hs3.ne' hR); omega
    · exact hb
    · exfalso
      have hV := (perimeter_and_volume_caseC hy hpell hS).2
      obtain ⟨m, rfl⟩ := (two_le_and_even_x_and_odd_y_of_caseC hy hpell).2.2
      have hR : ((4 * k : ℕ) : ℝ) * Real.sqrt 3 = ((45 * (2 * m + 1) : ℕ) : ℝ) * Real.sqrt 3 := by
        push_cast at hV ⊢; linarith
      have : 4 * k = 45 * (2 * m + 1) := Nat.cast_inj.mp (mul_right_cancel₀ hs3.ne' hR); omega
  · have hV := (perimeter_and_volume_caseB hpell hS).2
    exact ⟨3 * y, by omega, by rw [hV]; push_cast; ring⟩

end InvariantsAndMainTheorem

/-! ### Planar Existence in `ℂ` and `EuclideanSpace ℝ (Fin 2)` -/

/-- Planar realization in `ℂ` of the exceptional $(3\sqrt{3}, 3\sqrt{3}, 3\sqrt{3})$ triangle. -/
theorem exists_complex_triangle_exceptional :
    ∃ T : Affine.Triangle ℝ ℂ, IsPerimeterDominant T ∧ IsEisensteinHeronTriangle T ∧
      HasSideLengths T (3 * Real.sqrt 3) (3 * Real.sqrt 3) (3 * Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨T, hS⟩ := (exists_triangle_complex_hasSideLengths
    (x := 3 * Real.sqrt 3) (y := 3 * Real.sqrt 3) (z := 3 * Real.sqrt 3)).mpr
    ⟨by positivity, by positivity, by positivity, by linarith, by linarith, by linarith⟩
  obtain ⟨hPD, hEH⟩ := (isPerimeterDominant_and_isEisensteinHeronTriangle_iff T).mpr (Or.inl hS)
  exact ⟨T, hPD, hEH, hS⟩

/-- Planar realization in `ℂ` for every solution $(x, y)$ of $4x^2 - 3y^2 = 1$. -/
theorem exists_complex_triangle_caseA {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hpell : 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    ∃ T : Affine.Triangle ℝ ℂ, IsPerimeterDominant T ∧ IsEisensteinHeronTriangle T ∧
      HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  obtain ⟨T, hS⟩ := (exists_triangle_complex_hasSideLengths
    (x := (x : ℝ) * Real.sqrt 3) (y := (x : ℝ) * Real.sqrt 3) (z := Real.sqrt 3)).mpr
    ⟨by positivity, by positivity, hs3, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hPD, hEH⟩ := (isPerimeterDominant_and_isEisensteinHeronTriangle_iff T).mpr
    (Or.inr (Or.inl ⟨x, y, hx, hy, hpell, hS⟩))
  exact ⟨T, hPD, hEH, hS⟩

/-- Planar realization in `ℂ` for every solution $(x, y)$ of $x^2 - 3y^2 = 1$. -/
theorem exists_complex_triangle_caseB {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hpell : (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    ∃ T : Affine.Triangle ℝ ℂ, IsPerimeterDominant T ∧ IsEisensteinHeronTriangle T ∧
      HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (2 * Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast two_le_x_of_caseB hy hpell
  obtain ⟨T, hS⟩ := (exists_triangle_complex_hasSideLengths
    (x := (x : ℝ) * Real.sqrt 3) (y := (x : ℝ) * Real.sqrt 3) (z := 2 * Real.sqrt 3)).mpr
    ⟨by positivity, by positivity, by positivity, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hPD, hEH⟩ := (isPerimeterDominant_and_isEisensteinHeronTriangle_iff T).mpr
    (Or.inr (Or.inr (Or.inl ⟨x, y, hx, hy, hpell, hS⟩)))
  exact ⟨T, hPD, hEH, hS⟩

/-- Planar realization in `ℂ` for every solution $(x, y)$ of $4x^2 - 15y^2 = 1$. -/
theorem exists_complex_triangle_caseC {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hpell : 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1) :
    ∃ T : Affine.Triangle ℝ ℂ, IsPerimeterDominant T ∧ IsEisensteinHeronTriangle T ∧
      HasSideLengths T (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3)
        (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3) (3 * Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hx2 : 2 ≤ x := (two_le_and_even_x_and_odd_y_of_caseC hy hpell).1
  have h1 : 1 ≤ 3 * x := by omega
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hpos2 : (0 : ℝ) < ((3 * x - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : ((3 * x + 1 : ℕ) : ℝ) < ((3 * x - 1 : ℕ) : ℝ) + 3 := by push_cast [h1]; linarith
  have ht2 : ((3 * x - 1 : ℕ) : ℝ) < 3 + ((3 * x + 1 : ℕ) : ℝ) := by push_cast [h1]; linarith
  have ht3 : (3 : ℝ) < ((3 * x + 1 : ℕ) : ℝ) + ((3 * x - 1 : ℕ) : ℝ) := by push_cast [h1]; linarith
  obtain ⟨T, hS⟩ := (exists_triangle_complex_hasSideLengths
    (x := ((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3) (y := ((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3)
    (z := 3 * Real.sqrt 3)).mpr
    ⟨by positivity, by positivity, by positivity, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hPD, hEH⟩ := (isPerimeterDominant_and_isEisensteinHeronTriangle_iff T).mpr
    (Or.inr (Or.inr (Or.inr ⟨x, y, hx, hy, hpell, hS⟩)))
  exact ⟨T, hPD, hEH, hS⟩

/-- Planar realization in `EuclideanSpace ℝ (Fin 2)` for every solution $(x, y)$ in each of the
three infinite families. -/
theorem exists_euclideanPlane_triangles_of_pell_families :
    (∀ x y : ℕ, 0 < x → 0 < y → 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 →
      ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        IsPerimeterDominant T ∧ IsEisensteinHeronTriangle T ∧
          HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (Real.sqrt 3)) ∧
    (∀ x y : ℕ, 0 < x → 0 < y → (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 →
      ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        IsPerimeterDominant T ∧ IsEisensteinHeronTriangle T ∧
          HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (2 * Real.sqrt 3)) ∧
    (∀ x y : ℕ, 0 < x → 0 < y → 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1 →
      ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        IsPerimeterDominant T ∧ IsEisensteinHeronTriangle T ∧
          HasSideLengths T (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3)
            (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3) (3 * Real.sqrt 3)) := by
  refine ⟨fun x y hx hy hp ↦ ?_, fun x y hx hy hp ↦ ?_, fun x y hx hy hp ↦ ?_⟩
  · obtain ⟨T₀, _, _, hS₀⟩ := exists_complex_triangle_caseA hx hy hp
    obtain ⟨T, hS⟩ := exists_triangle_euclideanPlane_hasSideLengths.mpr
      (exists_triangle_complex_hasSideLengths.mp ⟨T₀, hS₀⟩)
    obtain ⟨hPD, hEH⟩ := (isPerimeterDominant_and_isEisensteinHeronTriangle_iff T).mpr
      (Or.inr (Or.inl ⟨x, y, hx, hy, hp, hS⟩))
    exact ⟨T, hPD, hEH, hS⟩
  · obtain ⟨T₀, _, _, hS₀⟩ := exists_complex_triangle_caseB hx hy hp
    obtain ⟨T, hS⟩ := exists_triangle_euclideanPlane_hasSideLengths.mpr
      (exists_triangle_complex_hasSideLengths.mp ⟨T₀, hS₀⟩)
    obtain ⟨hPD, hEH⟩ := (isPerimeterDominant_and_isEisensteinHeronTriangle_iff T).mpr
      (Or.inr (Or.inr (Or.inl ⟨x, y, hx, hy, hp, hS⟩)))
    exact ⟨T, hPD, hEH, hS⟩
  · obtain ⟨T₀, _, _, hS₀⟩ := exists_complex_triangle_caseC hx hy hp
    obtain ⟨T, hS⟩ := exists_triangle_euclideanPlane_hasSideLengths.mpr
      (exists_triangle_complex_hasSideLengths.mp ⟨T₀, hS₀⟩)
    obtain ⟨hPD, hEH⟩ := (isPerimeterDominant_and_isEisensteinHeronTriangle_iff T).mpr
      (Or.inr (Or.inr (Or.inr ⟨x, y, hx, hy, hp, hS⟩)))
    exact ⟨T, hPD, hEH, hS⟩

/-! ### Pell Generators, Chebyshev Recurrences, Initial Terms, and Infinitude -/

/-- Fundamental solution $(2, 1)$ of the Pell equation $x^2 - 3y^2 = 1$. -/
def pellGenThree : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by decide)

/-- Definitional unfolding of `pellGenThree`. -/
theorem pellGenThree_def : pellGenThree = Pell.Solution₁.mk 2 1 (by decide) := by rfl

/-- First coordinate of `pellGenThree`. -/
@[simp, grind =] theorem pellGenThree_x : pellGenThree.x = 2 := by rfl

/-- Second coordinate of `pellGenThree`. -/
@[simp, grind =] theorem pellGenThree_y : pellGenThree.y = 1 := by rfl

/-- `pellGenThree` is the fundamental solution of $x^2 - 3y^2 = 1$. -/
theorem isFundamental_pellGenThree : Pell.IsFundamental pellGenThree :=
  ⟨by decide, by decide, fun hb ↦ by rw [pellGenThree_x]; omega⟩

/-- Fundamental solution $(4, 1)$ of the Pell equation $x^2 - 15y^2 = 1$. -/
def pellGenFifteen : Pell.Solution₁ 15 := Pell.Solution₁.mk 4 1 (by decide)

/-- Definitional unfolding of `pellGenFifteen`. -/
theorem pellGenFifteen_def : pellGenFifteen = Pell.Solution₁.mk 4 1 (by decide) := by rfl

/-- First coordinate of `pellGenFifteen`. -/
@[simp, grind =] theorem pellGenFifteen_x : pellGenFifteen.x = 4 := by rfl

/-- Second coordinate of `pellGenFifteen`. -/
@[simp, grind =] theorem pellGenFifteen_y : pellGenFifteen.y = 1 := by rfl

/-- `pellGenFifteen` is the fundamental solution of $x^2 - 15y^2 = 1$. -/
theorem isFundamental_pellGenFifteen : Pell.IsFundamental pellGenFifteen := by
  refine ⟨by decide, by decide, fun {b} hb ↦ ?_⟩
  rw [pellGenFifteen_x]
  have hy_sq : 1 ≤ b.y ^ 2 := sq_pos_of_ne_zero (b.y_ne_zero_of_one_lt_x hb)
  nlinarith [b.prop]

private lemma pell_x_mul_sq {d : ℤ} (u g : Pell.Solution₁ d) :
    (u * g * g).x = 2 * g.x * (u * g).x - u.x := by
  simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]; linear_combination -u.x * g.prop

private lemma pell_pow_y_strictMono {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a) :
    StrictMono fun m : ℕ ↦ (a ^ m).y := fun m n hmn ↦ by
  simpa [zpow_natCast] using ha.y_strictMono (Int.ofNat_lt.mpr hmn)

private lemma pell_pow_x_strictMono {d : ℤ} {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a) :
    StrictMono fun m : ℕ ↦ (a ^ m).x := by
  intro m n hmn
  have hm_pos : 0 < (a ^ m).x := Pell.Solution₁.x_pow_pos ha.x_pos m
  have hn_pos : 0 < (a ^ n).x := Pell.Solution₁.x_pow_pos ha.x_pos n
  have hy_lt : (a ^ m).y < (a ^ n).y := pell_pow_y_strictMono ha hmn
  have hm_ynonneg : 0 ≤ (a ^ m).y := by
    rcases m with _ | m'
    · simp
    · exact (Pell.Solution₁.y_pow_succ_pos ha.x_pos ha.2.1 m').le
  have hy2 : (a ^ m).y ^ 2 < (a ^ n).y ^ 2 := by nlinarith
  have hdy2 : d * (a ^ m).y ^ 2 < d * (a ^ n).y ^ 2 := mul_lt_mul_of_pos_left hy2 ha.d_pos
  have hsq : (a ^ m).x ^ 2 < (a ^ n).x ^ 2 := by rw [(a ^ m).prop_x, (a ^ n).prop_x]; linarith
  nlinarith

private lemma pell_pow_parity {d : ℤ} (hd : d % 2 = 1) {a : Pell.Solution₁ d}
    (hx : a.x % 2 = 0) (hy : a.y % 2 = 1) (m : ℕ) :
    (a ^ m).x % 2 = (if m % 2 = 0 then 1 else 0) ∧
      (a ^ m).y % 2 = (if m % 2 = 0 then 0 else 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ihx, ihy⟩ := ih
    rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    have hx_next : ((a ^ m).x * a.x + d * ((a ^ m).y * a.y)) % 2 = (a ^ m).y % 2 := by
      rw [Int.add_emod, Int.mul_emod (a ^ m).x, hx, Int.mul_emod d, hd,
        Int.mul_emod (a ^ m).y, hy]; omega
    have hy_next : ((a ^ m).x * a.y + (a ^ m).y * a.x) % 2 = (a ^ m).x % 2 := by
      rw [Int.add_emod, Int.mul_emod (a ^ m).x, hy, Int.mul_emod (a ^ m).y, hx]; omega
    rw [hx_next, hy_next, ihx, ihy]; split_ifs <;> omega

/-- `(pellGenThree ^ m).x` is even if and only if `m` is odd. -/
theorem even_pellGenThree_pow_x_iff_odd (m : ℕ) : Even (pellGenThree ^ m).x ↔ Odd m := by
  have hp := (pell_pow_parity (a := pellGenThree) (by decide) (by decide) (by decide) m).1
  rw [Int.even_iff, Nat.odd_iff]; split_ifs at hp <;> omega

/-- `(pellGenFifteen ^ m).x` is even if and only if `m` is odd. -/
theorem even_pellGenFifteen_pow_x_iff_odd (m : ℕ) : Even (pellGenFifteen ^ m).x ↔ Odd m := by
  have hp := (pell_pow_parity (a := pellGenFifteen) (by decide) (by decide) (by decide) m).1
  rw [Int.even_iff, Nat.odd_iff]; split_ifs at hp <;> omega

/-! #### Parametrization and Recurrence for $x^2 - 3y^2 = 1$ (OEIS A001075) -/

/-- Zero-indexed positive $x$-sequence for $x^2 - 3y^2 = 1$ (`caseBX 0 = 2`, `caseBX 1 = 7`, ...).
-/
def caseBX (k : ℕ) : ℕ := ((pellGenThree ^ (k + 1)).x).toNat

/-- Definitional unfolding of `caseBX`. -/
theorem caseBX_def (k : ℕ) : caseBX k = ((pellGenThree ^ (k + 1)).x).toNat := by rfl

/-- Zero-indexed positive $y$-sequence for $x^2 - 3y^2 = 1$ (`caseBY 0 = 1`, `caseBY 1 = 4`, ...).
-/
def caseBY (k : ℕ) : ℕ := ((pellGenThree ^ (k + 1)).y).toNat

/-- Definitional unfolding of `caseBY`. -/
theorem caseBY_def (k : ℕ) : caseBY k = ((pellGenThree ^ (k + 1)).y).toNat := by rfl

/-- Integer cast of `caseBX k`. -/
@[simp, grind =] theorem coe_caseBX (k : ℕ) : (caseBX k : ℤ) = (pellGenThree ^ (k + 1)).x :=
  Int.toNat_of_nonneg (Pell.Solution₁.x_pow_pos isFundamental_pellGenThree.x_pos (k + 1)).le

/-- Integer cast of `caseBY k`. -/
@[simp, grind =] theorem coe_caseBY (k : ℕ) : (caseBY k : ℤ) = (pellGenThree ^ (k + 1)).y :=
  Int.toNat_of_nonneg
    (Pell.Solution₁.y_pow_succ_pos isFundamental_pellGenThree.x_pos (by decide) k).le

/-- Every pair `(caseBX k, caseBY k)` solves $x^2 - 3y^2 = 1$. -/
theorem caseB_pell_eq (k : ℕ) : (caseBX k : ℤ) ^ 2 - 3 * (caseBY k : ℤ) ^ 2 = 1 := by
  rw [coe_caseBX, coe_caseBY]; exact (pellGenThree ^ (k + 1)).prop

/-- Positivity of `caseBX k`. -/
theorem caseBX_pos (k : ℕ) : 0 < caseBX k := by
  have h : (0 : ℤ) < (caseBX k : ℤ) := by
    rw [coe_caseBX]; exact Pell.Solution₁.x_pow_pos isFundamental_pellGenThree.x_pos (k + 1)
  omega

/-- Positivity of `caseBY k`. -/
theorem caseBY_pos (k : ℕ) : 0 < caseBY k := by
  have h : (0 : ℤ) < (caseBY k : ℤ) := by
    rw [coe_caseBY]; exact Pell.Solution₁.y_pow_succ_pos isFundamental_pellGenThree.x_pos
      (by decide) k
  omega

/-- `caseBX` is strictly increasing. -/
theorem strictMono_caseBX : StrictMono caseBX := fun i j h ↦ by
  have hZ : (caseBX i : ℤ) < (caseBX j : ℤ) := by
    rw [coe_caseBX, coe_caseBX]; exact pell_pow_x_strictMono isFundamental_pellGenThree (by omega)
  omega

/-- `caseBY` is strictly increasing. -/
theorem strictMono_caseBY : StrictMono caseBY := fun i j h ↦ by
  have hZ : (caseBY i : ℤ) < (caseBY j : ℤ) := by
    rw [coe_caseBY, coe_caseBY]; exact pell_pow_y_strictMono isFundamental_pellGenThree (by omega)
  omega

/-- Complete positive-integer parametrization of $x^2 - 3y^2 = 1$. -/
theorem caseB_iff_exists_index {x y : ℕ} :
    (0 < x ∧ 0 < y ∧ (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) ↔
      ∃ k : ℕ, x = caseBX k ∧ y = caseBY k := by
  refine ⟨fun ⟨hx, hy, hpell⟩ ↦ ?_, fun ⟨k, hxk, hyk⟩ ↦
    hxk ▸ hyk ▸ ⟨caseBX_pos k, caseBY_pos k, caseB_pell_eq k⟩⟩
  let s : Pell.Solution₁ 3 := Pell.Solution₁.mk x y hpell
  obtain ⟨m, hm⟩ := isFundamental_pellGenThree.eq_pow_of_nonneg (a := s)
    (by change (0 : ℤ) < x; omega) (by change (0 : ℤ) ≤ y; omega)
  rcases m with _ | k
  · exfalso
    have hy0 : (y : ℤ) = 0 := by simpa [s] using congrArg Pell.Solution₁.y hm
    omega
  · have hx_eq : (x : ℤ) = (caseBX k : ℤ) := by
      rw [coe_caseBX]; simpa [s] using congrArg Pell.Solution₁.x hm
    have hy_eq : (y : ℤ) = (caseBY k : ℤ) := by
      rw [coe_caseBY]; simpa [s] using congrArg Pell.Solution₁.y hm
    exact ⟨k, Int.ofNat.inj hx_eq, Int.ofNat.inj hy_eq⟩

/-- Initial value `caseBX 0 = 2`. -/
@[simp, grind =] theorem caseBX_zero : caseBX 0 = 2 := by decide

/-- Second value `caseBX 1 = 7`. -/
@[simp, grind =] theorem caseBX_one : caseBX 1 = 7 := by decide

/-- Integer second-order recurrence `(caseBX (k + 2) : ℤ) = 4 * caseBX (k + 1) - caseBX k`. -/
theorem coe_caseBX_add_two (k : ℕ) :
    (caseBX (k + 2) : ℤ) = 4 * (caseBX (k + 1) : ℤ) - (caseBX k : ℤ) := by
  rw [coe_caseBX, coe_caseBX, coe_caseBX]
  have hp1 : pellGenThree ^ (k + 1 + 1) = pellGenThree ^ (k + 1) * pellGenThree :=
    pow_succ pellGenThree (k + 1)
  have hp2 : pellGenThree ^ (k + 2 + 1) =
      pellGenThree ^ (k + 1) * pellGenThree * pellGenThree := by
    rw [show k + 2 + 1 = (k + 1) + 1 + 1 by omega, pow_succ, pow_succ]
  rw [hp2, hp1, pell_x_mul_sq, pellGenThree_x]; ring

/-- Truncation-guard bound `caseBX k ≤ 4 * caseBX (k + 1)`. -/
theorem caseBX_le_four_mul_succ (k : ℕ) : caseBX k ≤ 4 * caseBX (k + 1) := by
  have h : caseBX k < caseBX (k + 1) := strictMono_caseBX (by omega)
  omega

/-- Natural-number second-order recurrence `caseBX (k + 2) = 4 * caseBX (k + 1) - caseBX k`. -/
theorem caseBX_add_two (k : ℕ) : caseBX (k + 2) = 4 * caseBX (k + 1) - caseBX k := by
  have hZ := coe_caseBX_add_two k; omega

/-- First five values `[2, 7, 26, 97, 362]` of `caseBX` (OEIS A001075). -/
theorem map_caseBX_first_five : List.map caseBX [0, 1, 2, 3, 4] = [2, 7, 26, 97, 362] := by
  have h2 : caseBX 2 = 26 := by rw [caseBX_add_two 0, caseBX_one, caseBX_zero]
  have h3 : caseBX 3 = 97 := by rw [caseBX_add_two 1, h2, caseBX_one]
  have h4 : caseBX 4 = 362 := by rw [caseBX_add_two 2, h3, h2]
  simp [caseBX_zero, caseBX_one, h2, h3, h4]

/-! #### Parametrization and Recurrence for $4x^2 - 3y^2 = 1$ (OEIS A094347) -/

/-- Zero-indexed positive $x$-sequence for $4x^2 - 3y^2 = 1$ (`caseAX 0 = 1`, `caseAX 1 = 13`, ...).
-/
def caseAX (k : ℕ) : ℕ := ((pellGenThree ^ (2 * k + 1)).x / 2).toNat

/-- Definitional unfolding of `caseAX`. -/
theorem caseAX_def (k : ℕ) : caseAX k = ((pellGenThree ^ (2 * k + 1)).x / 2).toNat := by rfl

/-- Zero-indexed positive $y$-sequence for $4x^2 - 3y^2 = 1$ (`caseAY 0 = 1`, `caseAY 1 = 15`, ...).
-/
def caseAY (k : ℕ) : ℕ := ((pellGenThree ^ (2 * k + 1)).y).toNat

/-- Definitional unfolding of `caseAY`. -/
theorem caseAY_def (k : ℕ) : caseAY k = ((pellGenThree ^ (2 * k + 1)).y).toNat := by rfl

/-- Doubled integer cast `2 * (caseAX k : ℤ) = (pellGenThree ^ (2 * k + 1)).x`. -/
@[simp, grind =] theorem two_mul_coe_caseAX (k : ℕ) :
    2 * (caseAX k : ℤ) = (pellGenThree ^ (2 * k + 1)).x := by
  obtain ⟨r, hr⟩ := (even_pellGenThree_pow_x_iff_odd (2 * k + 1)).mpr ⟨k, rfl⟩
  have hpos : 0 < (pellGenThree ^ (2 * k + 1)).x :=
    Pell.Solution₁.x_pow_pos isFundamental_pellGenThree.x_pos (2 * k + 1)
  rw [caseAX_def, hr]; omega

/-- Integer cast of `caseAY k`. -/
@[simp, grind =] theorem coe_caseAY (k : ℕ) :
    (caseAY k : ℤ) = (pellGenThree ^ (2 * k + 1)).y :=
  Int.toNat_of_nonneg
    (Pell.Solution₁.y_pow_succ_pos isFundamental_pellGenThree.x_pos (by decide) (2 * k)).le

/-- Every pair `(caseAX k, caseAY k)` solves $4x^2 - 3y^2 = 1$. -/
theorem caseA_pell_eq (k : ℕ) : 4 * (caseAX k : ℤ) ^ 2 - 3 * (caseAY k : ℤ) ^ 2 = 1 := by
  have hp := (pellGenThree ^ (2 * k + 1)).prop
  rw [← two_mul_coe_caseAX k, ← coe_caseAY k] at hp; linarith

/-- Positivity of `caseAX k`. -/
theorem caseAX_pos (k : ℕ) : 0 < caseAX k := by
  have h2 := two_mul_coe_caseAX k
  have hp := Pell.Solution₁.x_pow_pos isFundamental_pellGenThree.x_pos (2 * k + 1)
  omega

/-- Positivity of `caseAY k`. -/
theorem caseAY_pos (k : ℕ) : 0 < caseAY k := by
  have h : (0 : ℤ) < (caseAY k : ℤ) := by
    rw [coe_caseAY]
    exact Pell.Solution₁.y_pow_succ_pos isFundamental_pellGenThree.x_pos (by decide) (2 * k)
  omega

/-- `caseAX` is strictly increasing. -/
theorem strictMono_caseAX : StrictMono caseAX := fun i j h ↦ by
  have hZ : 2 * (caseAX i : ℤ) < 2 * (caseAX j : ℤ) := by
    rw [two_mul_coe_caseAX, two_mul_coe_caseAX]
    exact pell_pow_x_strictMono isFundamental_pellGenThree (by omega)
  omega

/-- `caseAY` is strictly increasing. -/
theorem strictMono_caseAY : StrictMono caseAY := fun i j h ↦ by
  have hZ : (caseAY i : ℤ) < (caseAY j : ℤ) := by
    rw [coe_caseAY, coe_caseAY]; exact pell_pow_y_strictMono isFundamental_pellGenThree (by omega)
  omega

/-- Complete positive-integer parametrization of $4x^2 - 3y^2 = 1$. -/
theorem caseA_iff_exists_index {x y : ℕ} :
    (0 < x ∧ 0 < y ∧ 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) ↔
      ∃ k : ℕ, x = caseAX k ∧ y = caseAY k := by
  refine ⟨fun ⟨hx, hy, hpell⟩ ↦ ?_, fun ⟨k, hxk, hyk⟩ ↦
    hxk ▸ hyk ▸ ⟨caseAX_pos k, caseAY_pos k, caseA_pell_eq k⟩⟩
  let s : Pell.Solution₁ 3 := Pell.Solution₁.mk (2 * x) y (by linarith)
  obtain ⟨m, hm⟩ := isFundamental_pellGenThree.eq_pow_of_nonneg (a := s)
    (by change (0 : ℤ) < 2 * x; omega) (by change (0 : ℤ) ≤ y; omega)
  have hev : Even (pellGenThree ^ m).x := by
    have hx_eq : (pellGenThree ^ m).x = 2 * (x : ℤ) := by
      simpa [s] using (congrArg Pell.Solution₁.x hm).symm
    exact ⟨x, by linarith⟩
  obtain ⟨k, rfl⟩ := (even_pellGenThree_pow_x_iff_odd m).mp hev
  have hx_eq : 2 * (x : ℤ) = 2 * (caseAX k : ℤ) := by
    rw [two_mul_coe_caseAX]; simpa [s] using congrArg Pell.Solution₁.x hm
  have hy_eq : (y : ℤ) = (caseAY k : ℤ) := by
    rw [coe_caseAY]; simpa [s] using congrArg Pell.Solution₁.y hm
  exact ⟨k, by omega, Int.ofNat.inj hy_eq⟩

/-- Initial value `caseAX 0 = 1`. -/
@[simp, grind =] theorem caseAX_zero : caseAX 0 = 1 := by decide

/-- Second value `caseAX 1 = 13`. -/
@[simp, grind =] theorem caseAX_one : caseAX 1 = 13 := by decide

/-- Integer second-order recurrence `(caseAX (k + 2) : ℤ) = 14 * caseAX (k + 1) - caseAX k`. -/
theorem coe_caseAX_add_two (k : ℕ) :
    (caseAX (k + 2) : ℤ) = 14 * (caseAX (k + 1) : ℤ) - (caseAX k : ℤ) := by
  let g : Pell.Solution₁ 3 := pellGenThree ^ 2
  have hgx : g.x = 7 := by decide
  have hp1 : pellGenThree ^ (2 * (k + 1) + 1) = pellGenThree ^ (2 * k + 1) * g := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
  have hp2 : pellGenThree ^ (2 * (k + 2) + 1) = pellGenThree ^ (2 * k + 1) * g * g := by
    rw [show 2 * (k + 2) + 1 = (2 * k + 1) + 2 + 2 by omega, pow_add, pow_add]
  have hid := pell_x_mul_sq (pellGenThree ^ (2 * k + 1)) g
  rw [← hp2, ← hp1, hgx, ← two_mul_coe_caseAX (k + 2), ← two_mul_coe_caseAX (k + 1),
    ← two_mul_coe_caseAX k] at hid
  omega

/-- Truncation-guard bound `caseAX k ≤ 14 * caseAX (k + 1)`. -/
theorem caseAX_le_fourteen_mul_succ (k : ℕ) : caseAX k ≤ 14 * caseAX (k + 1) := by
  have h : caseAX k < caseAX (k + 1) := strictMono_caseAX (by omega)
  omega

/-- Natural-number second-order recurrence `caseAX (k + 2) = 14 * caseAX (k + 1) - caseAX k`. -/
theorem caseAX_add_two (k : ℕ) : caseAX (k + 2) = 14 * caseAX (k + 1) - caseAX k := by
  have hZ := coe_caseAX_add_two k; omega

/-- First five values `[1, 13, 181, 2521, 35113]` of `caseAX` (OEIS A094347). -/
theorem map_caseAX_first_five : List.map caseAX [0, 1, 2, 3, 4] = [1, 13, 181, 2521, 35113] := by
  have h2 : caseAX 2 = 181 := by rw [caseAX_add_two 0, caseAX_one, caseAX_zero]
  have h3 : caseAX 3 = 2521 := by rw [caseAX_add_two 1, h2, caseAX_one]
  have h4 : caseAX 4 = 35113 := by rw [caseAX_add_two 2, h3, h2]
  simp [caseAX_zero, caseAX_one, h2, h3, h4]

/-! #### Parametrization and Recurrence for $4x^2 - 15y^2 = 1$ (OEIS A302329) -/

/-- Zero-indexed positive $x$-sequence for $4x^2 - 15y^2 = 1$ (`caseCX 0 = 2`, `caseCX 1 = 122`,
...). -/
def caseCX (k : ℕ) : ℕ := ((pellGenFifteen ^ (2 * k + 1)).x / 2).toNat

/-- Definitional unfolding of `caseCX`. -/
theorem caseCX_def (k : ℕ) : caseCX k = ((pellGenFifteen ^ (2 * k + 1)).x / 2).toNat := by rfl

/-- Zero-indexed positive $y$-sequence for $4x^2 - 15y^2 = 1$ (`caseCY 0 = 1`, `caseCY 1 = 63`,
...). -/
def caseCY (k : ℕ) : ℕ := ((pellGenFifteen ^ (2 * k + 1)).y).toNat

/-- Definitional unfolding of `caseCY`. -/
theorem caseCY_def (k : ℕ) : caseCY k = ((pellGenFifteen ^ (2 * k + 1)).y).toNat := by rfl

/-- Doubled integer cast `2 * (caseCX k : ℤ) = (pellGenFifteen ^ (2 * k + 1)).x`. -/
@[simp, grind =] theorem two_mul_coe_caseCX (k : ℕ) :
    2 * (caseCX k : ℤ) = (pellGenFifteen ^ (2 * k + 1)).x := by
  obtain ⟨r, hr⟩ := (even_pellGenFifteen_pow_x_iff_odd (2 * k + 1)).mpr ⟨k, rfl⟩
  have hpos : 0 < (pellGenFifteen ^ (2 * k + 1)).x :=
    Pell.Solution₁.x_pow_pos isFundamental_pellGenFifteen.x_pos (2 * k + 1)
  rw [caseCX_def, hr]; omega

/-- Integer cast of `caseCY k`. -/
@[simp, grind =] theorem coe_caseCY (k : ℕ) :
    (caseCY k : ℤ) = (pellGenFifteen ^ (2 * k + 1)).y :=
  Int.toNat_of_nonneg
    (Pell.Solution₁.y_pow_succ_pos isFundamental_pellGenFifteen.x_pos (by decide) (2 * k)).le

/-- Every pair `(caseCX k, caseCY k)` solves $4x^2 - 15y^2 = 1$. -/
theorem caseC_pell_eq (k : ℕ) : 4 * (caseCX k : ℤ) ^ 2 - 15 * (caseCY k : ℤ) ^ 2 = 1 := by
  have hp := (pellGenFifteen ^ (2 * k + 1)).prop
  rw [← two_mul_coe_caseCX k, ← coe_caseCY k] at hp; linarith

/-- Positivity of `caseCY k`. -/
theorem caseCY_pos (k : ℕ) : 0 < caseCY k := by
  have h : (0 : ℤ) < (caseCY k : ℤ) := by
    rw [coe_caseCY]
    exact Pell.Solution₁.y_pow_succ_pos isFundamental_pellGenFifteen.x_pos (by decide) (2 * k)
  omega

/-- Lower bound `2 ≤ caseCX k`. -/
theorem two_le_caseCX (k : ℕ) : 2 ≤ caseCX k :=
  (two_le_and_even_x_and_odd_y_of_caseC (caseCY_pos k) (caseC_pell_eq k)).1

/-- Positivity of `caseCX k`. -/
theorem caseCX_pos (k : ℕ) : 0 < caseCX k := by have h := two_le_caseCX k; omega

/-- Every `caseCX k` is even, so `caseCX k / 2` is an exact integer (OEIS A302329). -/
theorem even_caseCX (k : ℕ) : Even (caseCX k) :=
  (two_le_and_even_x_and_odd_y_of_caseC (caseCY_pos k) (caseC_pell_eq k)).2.1

/-- `caseCX` is strictly increasing. -/
theorem strictMono_caseCX : StrictMono caseCX := fun i j h ↦ by
  have hZ : 2 * (caseCX i : ℤ) < 2 * (caseCX j : ℤ) := by
    rw [two_mul_coe_caseCX, two_mul_coe_caseCX]
    exact pell_pow_x_strictMono isFundamental_pellGenFifteen (by omega)
  omega

/-- `caseCY` is strictly increasing. -/
theorem strictMono_caseCY : StrictMono caseCY := fun i j h ↦ by
  have hZ : (caseCY i : ℤ) < (caseCY j : ℤ) := by
    rw [coe_caseCY, coe_caseCY]; exact pell_pow_y_strictMono isFundamental_pellGenFifteen (by omega)
  omega

/-- Complete positive-integer parametrization of $4x^2 - 15y^2 = 1$. -/
theorem caseC_iff_exists_index {x y : ℕ} :
    (0 < x ∧ 0 < y ∧ 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1) ↔
      ∃ k : ℕ, x = caseCX k ∧ y = caseCY k := by
  refine ⟨fun ⟨hx, hy, hpell⟩ ↦ ?_, fun ⟨k, hxk, hyk⟩ ↦
    hxk ▸ hyk ▸ ⟨caseCX_pos k, caseCY_pos k, caseC_pell_eq k⟩⟩
  let s : Pell.Solution₁ 15 := Pell.Solution₁.mk (2 * x) y (by linarith)
  obtain ⟨m, hm⟩ := isFundamental_pellGenFifteen.eq_pow_of_nonneg (a := s)
    (by change (0 : ℤ) < 2 * x; omega) (by change (0 : ℤ) ≤ y; omega)
  have hev : Even (pellGenFifteen ^ m).x := by
    have hx_eq : (pellGenFifteen ^ m).x = 2 * (x : ℤ) := by
      simpa [s] using (congrArg Pell.Solution₁.x hm).symm
    exact ⟨x, by linarith⟩
  obtain ⟨k, rfl⟩ := (even_pellGenFifteen_pow_x_iff_odd m).mp hev
  have hx_eq : 2 * (x : ℤ) = 2 * (caseCX k : ℤ) := by
    rw [two_mul_coe_caseCX]; simpa [s] using congrArg Pell.Solution₁.x hm
  have hy_eq : (y : ℤ) = (caseCY k : ℤ) := by
    rw [coe_caseCY]; simpa [s] using congrArg Pell.Solution₁.y hm
  exact ⟨k, by omega, Int.ofNat.inj hy_eq⟩

/-- Initial value `caseCX 0 = 2`. -/
@[simp, grind =] theorem caseCX_zero : caseCX 0 = 2 := by decide

/-- Second value `caseCX 1 = 122`. -/
@[simp, grind =] theorem caseCX_one : caseCX 1 = 122 := by decide

/-- Integer second-order recurrence `(caseCX (k + 2) : ℤ) = 62 * caseCX (k + 1) - caseCX k`. -/
theorem coe_caseCX_add_two (k : ℕ) :
    (caseCX (k + 2) : ℤ) = 62 * (caseCX (k + 1) : ℤ) - (caseCX k : ℤ) := by
  let g : Pell.Solution₁ 15 := pellGenFifteen ^ 2
  have hgx : g.x = 31 := by decide
  have hp1 : pellGenFifteen ^ (2 * (k + 1) + 1) = pellGenFifteen ^ (2 * k + 1) * g := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
  have hp2 : pellGenFifteen ^ (2 * (k + 2) + 1) = pellGenFifteen ^ (2 * k + 1) * g * g := by
    rw [show 2 * (k + 2) + 1 = (2 * k + 1) + 2 + 2 by omega, pow_add, pow_add]
  have hid := pell_x_mul_sq (pellGenFifteen ^ (2 * k + 1)) g
  rw [← hp2, ← hp1, hgx, ← two_mul_coe_caseCX (k + 2), ← two_mul_coe_caseCX (k + 1),
    ← two_mul_coe_caseCX k] at hid
  omega

/-- Truncation-guard bound `caseCX k ≤ 62 * caseCX (k + 1)`. -/
theorem caseCX_le_sixtyTwo_mul_succ (k : ℕ) : caseCX k ≤ 62 * caseCX (k + 1) := by
  have h : caseCX k < caseCX (k + 1) := strictMono_caseCX (by omega)
  omega

/-- Natural-number second-order recurrence `caseCX (k + 2) = 62 * caseCX (k + 1) - caseCX k`. -/
theorem caseCX_add_two (k : ℕ) : caseCX (k + 2) = 62 * caseCX (k + 1) - caseCX k := by
  have hZ := coe_caseCX_add_two k; omega

/-- First five values `[2, 122, 7562, 468722, 29053202]` of `caseCX` (twice OEIS A302329). -/
theorem map_caseCX_first_five :
    List.map caseCX [0, 1, 2, 3, 4] = [2, 122, 7562, 468722, 29053202] := by
  have h2 : caseCX 2 = 7562 := by rw [caseCX_add_two 0, caseCX_one, caseCX_zero]
  have h3 : caseCX 3 = 468722 := by rw [caseCX_add_two 1, h2, caseCX_one]
  have h4 : caseCX 4 = 29053202 := by rw [caseCX_add_two 2, h3, h2]
  simp [caseCX_zero, caseCX_one, h2, h3, h4]

/-- First five values `[1, 61, 3781, 234361, 14526601]` of `fun k ↦ caseCX k / 2` (OEIS A302329). -/
theorem map_half_caseCX_first_five :
    List.map (fun k ↦ caseCX k / 2) [0, 1, 2, 3, 4] = [1, 61, 3781, 234361, 14526601] := by
  have h2 : caseCX 2 = 7562 := by rw [caseCX_add_two 0, caseCX_one, caseCX_zero]
  have h3 : caseCX 3 = 468722 := by rw [caseCX_add_two 1, h2, caseCX_one]
  have h4 : caseCX 4 = 29053202 := by rw [caseCX_add_two 2, h3, h2]
  simp [caseCX_zero, caseCX_one, h2, h3, h4]

/-! #### Countable Infinitude of Each Side-Length Triple Family -/

/-- The family of side-length triples $(x\sqrt{3}, x\sqrt{3}, \sqrt{3})$ with $4x^2 - 3y^2 = 1$
(`0 < x`, `0 < y`) is infinite. -/
theorem infinite_caseA_sideTriples :
    {s : ℝ × ℝ × ℝ | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 ∧
      s = ((x : ℝ) * Real.sqrt 3, (x : ℝ) * Real.sqrt 3, Real.sqrt 3)}.Infinite := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ((caseAX k : ℝ) * Real.sqrt 3, (caseAX k : ℝ) * Real.sqrt 3, Real.sqrt 3))
    (fun i j hij ↦ ?_) (fun k ↦ ⟨caseAX k, caseAY k, caseAX_pos k, caseAY_pos k,
      caseA_pell_eq k, rfl⟩)
  have h1 : (caseAX i : ℝ) * Real.sqrt 3 = (caseAX j : ℝ) * Real.sqrt 3 := congrArg Prod.fst hij
  exact strictMono_caseAX.injective (Nat.cast_inj.mp (mul_right_cancel₀ hs3 h1))

/-- The family of side-length triples $(x\sqrt{3}, x\sqrt{3}, 2\sqrt{3})$ with $x^2 - 3y^2 = 1$
(`0 < x`, `0 < y`) is infinite. -/
theorem infinite_caseB_sideTriples :
    {s : ℝ × ℝ × ℝ | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 ∧
      s = ((x : ℝ) * Real.sqrt 3, (x : ℝ) * Real.sqrt 3, 2 * Real.sqrt 3)}.Infinite := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ((caseBX k : ℝ) * Real.sqrt 3, (caseBX k : ℝ) * Real.sqrt 3,
      2 * Real.sqrt 3))
    (fun i j hij ↦ ?_) (fun k ↦ ⟨caseBX k, caseBY k, caseBX_pos k, caseBY_pos k,
      caseB_pell_eq k, rfl⟩)
  have h1 : (caseBX i : ℝ) * Real.sqrt 3 = (caseBX j : ℝ) * Real.sqrt 3 := congrArg Prod.fst hij
  exact strictMono_caseBX.injective (Nat.cast_inj.mp (mul_right_cancel₀ hs3 h1))

/-- The family of side-length triples $((3x + 1)\sqrt{3}, (3x - 1)\sqrt{3}, 3\sqrt{3})$ with
$4x^2 - 15y^2 = 1$ (`0 < x`, `0 < y`) is infinite. -/
theorem infinite_caseC_sideTriples :
    {s : ℝ × ℝ × ℝ | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1 ∧
      s = (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3,
        ((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3, 3 * Real.sqrt 3)}.Infinite := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ (((3 * caseCX k + 1 : ℕ) : ℝ) * Real.sqrt 3,
      ((3 * caseCX k - 1 : ℕ) : ℝ) * Real.sqrt 3, 3 * Real.sqrt 3))
    (fun i j hij ↦ ?_) (fun k ↦ ⟨caseCX k, caseCY k, caseCX_pos k, caseCY_pos k,
      caseC_pell_eq k, rfl⟩)
  have h1 : ((3 * caseCX i + 1 : ℕ) : ℝ) * Real.sqrt 3 =
      ((3 * caseCX j + 1 : ℕ) : ℝ) * Real.sqrt 3 := congrArg Prod.fst hij
  have hnat : 3 * caseCX i + 1 = 3 * caseCX j + 1 := Nat.cast_inj.mp (mul_right_cancel₀ hs3 h1)
  exact strictMono_caseCX.injective (by omega)

end Papers.arxiv_2312_10866
