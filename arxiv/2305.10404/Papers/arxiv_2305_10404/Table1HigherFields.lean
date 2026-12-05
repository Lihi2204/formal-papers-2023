module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, Shikha Patel, Habibul Islam,
   "$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes",
   arXiv:2305.10404 (v1), https://arxiv.org/abs/2305.10404. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10404.FiniteFieldCheckers

/-!
# Table 1 (Rows 5–7): Concrete $\mathbb{F}_{25}$ and $\mathbb{F}_{49}$ Quantum Codes and Errata

Formalization of Table 1 (`\label{tab2}`, lines 476–528), Rows 5 (`q = 25`, `(α, β) = (21, 30)`,
line 502), 6 (`q = 25`, `(α, β) = (55, 32)`, line 504), and 7 (`q = 49`, `(α, β) = (75, 36)`,
line 512) of Om Prakash, Shikha Patel, and Habibul Islam, *"$\mathbb{F}_q\mathcal{R}$-skew cyclic
codes and their application to quantum codes"* (`arXiv:2305.10404v1`), under standard Lean axioms:

1. **Row 5 (`q = 25`, `(α, β) = (21, 30)`)**:
   Verifies `qwt2Row5 * fRow5 = X ^ 7 - 1`, `fRow5 ∣ X ^ 21 - 1`,
   `(fRow5 * fRow5.reverse) * qffRow5 = X ^ 21 - 1`, the skew factorizations
   `h1Row5 * g1Row5 = X ^ 30 - 1` and `h2Row5 * g2Row5 = X ^ 30 - 1`, and the skew-adjoint
   right-divisibilities for `h1Row5` and `h2Row5`. Proves exact classical parameters
   `[81, 75, 2]_25` and CSS quantum parameters `[[81, 69, 2]]_25`, refuting distance `3` and
   `IsBetterQuantumCode 81 69 2 80 56 3`.
2. **Row 6 (`q = 25`, `(α, β) = (55, 32)`)**:
   Proves `fRow6 = (X - 1) ^ 2`, `(X - 1) ^ 5 = X ^ 5 - 1`, `fRow6 ∣ X ^ 5 - 1 ∣ X ^ 55 - 1`,
   `fRow6.reverse = fRow6`, `fRow6 * fRow6.reverse ∣ X ^ 55 - 1`, and the skew factorizations and
   adjoint right-divisibilities for `β = 32`. Proves exact `[119, 114, 2]_25` and
   `[[119, 109, 2]]_25`, refuting distance `3` and `IsBetterQuantumCode 119 109 2 120 106 3`.
3. **Row 7 (`q = 49`, `(α, β) = (75, 36)`)**:
   Verifies `qwt2Row7 * fRow7 = X ^ 25 - C 4`, deduces `fRow7 ∣ X ^ 75 - 1`,
   `fRow7.reverse ∣ X ^ 25 - C 2`, and `fRow7 * fRow7.reverse ∣ X ^ 75 - 1` via
   characteristic-`7` factorization, and verifies the skew factorizations and adjoint
   right-divisibilities for `β = 36`. Proves exact `[147, 140, 2]_49` and `[[147, 133, 2]]_49`,
   refuting distance `3` and `IsBetterQuantumCode 147 133 2 144 126 3`.

## Main declarations

* **Field bases**: `basisF25`, `basisF49`.
* **Row 5**: `fRow5`, `g1Row5`, `g2Row5`, `qwt2Row5`, `qffRow5`, `h1Row5`, `qd1Row5`, `h2Row5`,
  `qd2Row5`, `codeRow5`, `hasCodeParameters_mixedGrayCode_codeRow5`,
  `not_hasCodeParameters_mixedGrayCode_codeRow5_three`, `hasQuantumParameters_cssCode_codeRow5`,
  `not_hasQuantumParameters_cssCode_codeRow5_three`, `not_isBetterQuantumCode_row5`.
* **Row 6**: `fRow6`, `g1Row6`, `g2Row6`, `h1Row6`, `qd1Row6`, `h2Row6`, `qd2Row6`, `codeRow6`,
  `hasCodeParameters_mixedGrayCode_codeRow6`,
  `not_hasCodeParameters_mixedGrayCode_codeRow6_three`, `hasQuantumParameters_cssCode_codeRow6`,
  `not_hasQuantumParameters_cssCode_codeRow6_three`, `not_isBetterQuantumCode_row6`.
* **Row 7**: `fRow7`, `g1Row7`, `g2Row7`, `qwt2Row7`, `h1Row7`, `qd1Row7`, `h2Row7`, `qd2Row7`,
  `codeRow7`, `hasCodeParameters_mixedGrayCode_codeRow7`,
  `not_hasCodeParameters_mixedGrayCode_codeRow7_three`, `hasQuantumParameters_cssCode_codeRow7`,
  `not_hasQuantumParameters_cssCode_codeRow7_three`, `not_isBetterQuantumCode_row7`.

## Source correspondence & errata

* `Quantum_codes_from_FqR-skew_cyclic_codes.tex`:
  Table 1 (`\label{tab2}`, lines 476–528), Row 5 (line 502), Row 6 (line 504), Row 7 (line 512).
* **Errata**: In `arXiv:2305.10404v1`, Table 1 Rows 5, 6, and 7 claim classical and CSS quantum
  minimum distance `3` and claim the resulting quantum codes improve on `[[80, 56, 3]]_25`,
  `[[120, 106, 3]]_25`, and `[[144, 126, 3]]_49`. In fact `X ^ 7 - 1` (Row 5), `X ^ 5 - 1`
  (Row 6), and `X ^ 25 - C 4` (Row 7) produce weight-`2` codewords in `φ(C) \ φ(C)⊥`, so the
  exact classical and CSS minimum distance is `2` in all three rows, refuting `d = 3` and the
  `IsBetterQuantumCode` comparisons.
-/

public section

open Matrix TauCeti TauCeti.OreExtension
open scoped Polynomial Papers.arxiv_2305_10404

namespace Papers.arxiv_2305_10404

/-! ### 1. Field bases, polynomial helpers, Frobenius helpers, and normalized powers -/

section BasesAndHelpers

/-- Canonical $\mathbb{F}_5$-basis `(1, w)` of `F25`. -/
noncomputable def basisF25 : Module.Basis (Fin 2) (ZMod 5) F25 :=
  QuadraticAlgebra.basis (3 : ZMod 5) 1

/-- Definitional expansion of `basisF25`. -/
theorem basisF25_def : basisF25 = QuadraticAlgebra.basis (3 : ZMod 5) 1 := by rfl

/-- Canonical $\mathbb{F}_7$-basis `(1, w)` of `F49`. -/
noncomputable def basisF49 : Module.Basis (Fin 2) (ZMod 7) F49 :=
  QuadraticAlgebra.basis (4 : ZMod 7) 1

/-- Definitional expansion of `basisF49`. -/
theorem basisF49_def : basisF49 = QuadraticAlgebra.basis (4 : ZMod 7) 1 := by rfl

private lemma coeff_polyOfCoeff {F : Type*} [Field F] {p : F[X]} {D : ℕ} {c : ℕ → F}
    (hp : p = polyOfCoeff D c) (hc : ∀ k, D + 1 ≤ k → c k = 0) (k : ℕ) :
    p.coeff k = c k := by
  rw [hp, polyOfCoeff_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hk : k < D + 1
  · exact (Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
      (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)).trans (by simp)
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have := Finset.mem_range.mp hi; simp [show i ≠ k by omega]]
    exact (hc k (by omega)).symm

private lemma polyOfCoeff_two {F : Type*} [Field F] (c : ℕ → F) :
    polyOfCoeff 2 c =
      Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 1) * Polynomial.X +
        Polynomial.C (c 0) := by
  rw [polyOfCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  ring

private lemma polyOfCoeff_three {F : Type*} [Field F] (c : ℕ → F) :
    polyOfCoeff 3 c =
      Polynomial.C (c 3) * Polynomial.X ^ 3 + Polynomial.C (c 2) * Polynomial.X ^ 2 +
        Polynomial.C (c 1) * Polynomial.X + Polynomial.C (c 0) := by
  rw [polyOfCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  ring

private lemma polyOfCoeff_four {F : Type*} [Field F] (c : ℕ → F) :
    polyOfCoeff 4 c =
      Polynomial.C (c 4) * Polynomial.X ^ 4 + Polynomial.C (c 3) * Polynomial.X ^ 3 +
        Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 1) * Polynomial.X +
        Polynomial.C (c 0) := by
  rw [polyOfCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  ring

private lemma skewPolyOfCoeff_one {F : Type*} [Field F] (Θ : F →+* F) (c : ℕ → F) :
    skewPolyOfCoeff Θ 1 c = OreExtension.C (c 1) * OreExtension.X + OreExtension.C (c 0) := by
  rw [skewPolyOfCoeff_def, Finset.sum_range_succ, Finset.sum_range_one, monomial_zero_left,
    ← C_mul_X_pow_eq_monomial, pow_one, add_comm]

private lemma skewPolyOfCoeff_two {F : Type*} [Field F] (Θ : F →+* F) (c : ℕ → F) :
    skewPolyOfCoeff Θ 2 c =
      OreExtension.C (c 2) * OreExtension.X ^ 2 + OreExtension.C (c 1) * OreExtension.X +
        OreExtension.C (c 0) := by
  rw [skewPolyOfCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    monomial_zero_left]
  simp_rw [← C_mul_X_pow_eq_monomial]
  rw [pow_one]
  abel

private lemma frobF25_iterate_even {n : ℕ} (hn : n % 2 = 0) :
    frobF25.toRingHom^[n] = RingHom.id F25 := by
  ext a : 1
  rw [frobF25_iterate, hn, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), RingHom.id_apply]

private lemma frobF49_iterate_even {n : ℕ} (hn : n % 2 = 0) :
    frobF49.toRingHom^[n] = RingHom.id F49 := by
  ext a : 1
  rw [frobF49_iterate, hn, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), RingHom.id_apply]

private def frobF25Mk (a : F25) : F25 := ⟨a.re + a.im, -a.im⟩

private def frobF49Mk (a : F49) : F49 := ⟨a.re + a.im, -a.im⟩

private lemma frobF25_iterate_mk (m : ℕ) (a : F25) :
    frobF25.toRingHom^[m] a = if m % 2 = 0 then a else frobF25Mk a := by
  rw [frobF25_iterate]
  split_ifs
  · rfl
  · change star a = ⟨a.re + a.im, -a.im⟩
    ext <;> simp

private lemma frobF49_iterate_mk (m : ℕ) (a : F49) :
    frobF49.toRingHom^[m] a = if m % 2 = 0 then a else frobF49Mk a := by
  rw [frobF49_iterate]
  split_ifs
  · rfl
  · change star a = ⟨a.re + a.im, -a.im⟩
    ext <;> simp

private lemma f25_w_eq : F25.w = ⟨0, 1⟩ := rfl
private lemma f25_w2 : F25.w ^ 2 = ⟨3, 1⟩ := by decide
private lemma f25_w3 : F25.w ^ 3 = ⟨3, 4⟩ := by decide
private lemma f25_w4 : F25.w ^ 4 = ⟨2, 2⟩ := by decide
private lemma f25_w7 : F25.w ^ 7 = ⟨0, 2⟩ := by decide
private lemma f25_w8 : F25.w ^ 8 = ⟨1, 2⟩ := by decide
private lemma f25_w9 : F25.w ^ 9 = ⟨1, 3⟩ := by decide
private lemma f25_w13 : F25.w ^ 13 = ⟨0, 4⟩ := by decide
private lemma f25_w14 : F25.w ^ 14 = ⟨2, 4⟩ := by decide
private lemma f25_w15 : F25.w ^ 15 = ⟨2, 1⟩ := by decide
private lemma f25_w17 : F25.w ^ 17 = ⟨4, 1⟩ := by decide
private lemma f25_w20 : F25.w ^ 20 = ⟨4, 3⟩ := by decide
private lemma f25_w21 : F25.w ^ 21 = ⟨4, 2⟩ := by decide
private lemma f25_w23 : F25.w ^ 23 = ⟨3, 2⟩ := by decide

private lemma f49_w_eq : F49.w = ⟨0, 1⟩ := rfl
private lemma f49_w2 : F49.w ^ 2 = ⟨4, 1⟩ := by decide
private lemma f49_w3 : F49.w ^ 3 = ⟨4, 5⟩ := by decide
private lemma f49_w6 : F49.w ^ 6 = ⟨4, 2⟩ := by decide
private lemma f49_w8 : F49.w ^ 8 = ⟨3, 0⟩ := by decide
private lemma f49_w9 : F49.w ^ 9 = ⟨0, 3⟩ := by
  rw [show F49.w ^ 9 = F49.w ^ 8 * F49.w by ring, f49_w8]; decide
private lemma f49_w11 : F49.w ^ 11 = ⟨5, 1⟩ := by
  rw [show F49.w ^ 11 = F49.w ^ 8 * F49.w ^ 3 by ring, f49_w8, f49_w3]; decide
private lemma f49_w13 : F49.w ^ 13 = ⟨3, 3⟩ := by
  rw [show F49.w ^ 13 = F49.w ^ 8 * F49.w ^ 3 * F49.w ^ 2 by ring,
    f49_w8, f49_w3, f49_w2]; decide
private lemma f49_w14 : F49.w ^ 14 = ⟨5, 6⟩ := by
  rw [show F49.w ^ 14 = F49.w ^ 8 * F49.w ^ 6 by ring, f49_w8, f49_w6]; decide
private lemma f49_w15 : F49.w ^ 15 = ⟨3, 4⟩ := by
  rw [show F49.w ^ 15 = F49.w ^ 14 * F49.w by ring, f49_w14]; decide
private lemma f49_w16 : F49.w ^ 16 = ⟨2, 0⟩ := by
  rw [show F49.w ^ 16 = (F49.w ^ 8) ^ 2 by ring, f49_w8]; decide
private lemma f49_w18 : F49.w ^ 18 = ⟨1, 2⟩ := by
  rw [show F49.w ^ 18 = F49.w ^ 16 * F49.w ^ 2 by ring, f49_w16, f49_w2]; decide
private lemma f49_w19 : F49.w ^ 19 = ⟨1, 3⟩ := by
  rw [show F49.w ^ 19 = F49.w ^ 16 * F49.w ^ 3 by ring, f49_w16, f49_w3]; decide
private lemma f49_w20 : F49.w ^ 20 = ⟨5, 4⟩ := by
  rw [show F49.w ^ 20 = F49.w ^ 19 * F49.w by ring, f49_w19]; decide
private lemma f49_w21 : F49.w ^ 21 = ⟨2, 2⟩ := by
  rw [show F49.w ^ 21 = F49.w ^ 20 * F49.w by ring, f49_w20]; decide
private lemma f49_w24 : F49.w ^ 24 = ⟨6, 0⟩ := by
  rw [show F49.w ^ 24 = F49.w ^ 16 * F49.w ^ 8 by ring, f49_w16, f49_w8]; decide
private lemma f49_w25 : F49.w ^ 25 = ⟨0, 6⟩ := by
  rw [show F49.w ^ 25 = F49.w ^ 24 * F49.w by ring, f49_w24]; decide
private lemma f49_w27 : F49.w ^ 27 = ⟨3, 2⟩ := by
  rw [show F49.w ^ 27 = F49.w ^ 24 * F49.w ^ 3 by ring, f49_w24, f49_w3]; decide
private lemma f49_w28 : F49.w ^ 28 = ⟨1, 5⟩ := by
  rw [show F49.w ^ 28 = F49.w ^ 27 * F49.w by ring, f49_w27]; decide
private lemma f49_w29 : F49.w ^ 29 = ⟨6, 6⟩ := by
  rw [show F49.w ^ 29 = F49.w ^ 28 * F49.w by ring, f49_w28]; decide
private lemma f49_w30 : F49.w ^ 30 = ⟨3, 5⟩ := by
  rw [show F49.w ^ 30 = F49.w ^ 24 * F49.w ^ 6 by ring, f49_w24, f49_w6]; decide
private lemma f49_w31 : F49.w ^ 31 = ⟨6, 1⟩ := by
  rw [show F49.w ^ 31 = F49.w ^ 30 * F49.w by ring, f49_w30]; decide
private lemma f49_w33 : F49.w ^ 33 = ⟨0, 4⟩ := by
  rw [show F49.w ^ 33 = F49.w ^ 24 * F49.w ^ 9 by ring, f49_w24, f49_w9]; decide
private lemma f49_w37 : F49.w ^ 37 = ⟨4, 4⟩ := by
  rw [show F49.w ^ 37 = F49.w ^ 24 * F49.w ^ 13 by ring, f49_w24, f49_w13]; decide
private lemma f49_w38 : F49.w ^ 38 = ⟨2, 1⟩ := by
  rw [show F49.w ^ 38 = F49.w ^ 24 * F49.w ^ 14 by ring, f49_w24, f49_w14]; decide
private lemma f49_w39 : F49.w ^ 39 = ⟨4, 3⟩ := by
  rw [show F49.w ^ 39 = F49.w ^ 24 * F49.w ^ 15 by ring, f49_w24, f49_w15]; decide
private lemma f49_w41 : F49.w ^ 41 = ⟨0, 5⟩ := by
  rw [show F49.w ^ 41 = F49.w ^ 24 * F49.w ^ 16 * F49.w by ring, f49_w24, f49_w16]; decide
private lemma f49_w42 : F49.w ^ 42 = ⟨6, 5⟩ := by
  rw [show F49.w ^ 42 = F49.w ^ 24 * F49.w ^ 18 by ring, f49_w24, f49_w18]; decide
private lemma f49_w43 : F49.w ^ 43 = ⟨6, 4⟩ := by
  rw [show F49.w ^ 43 = F49.w ^ 24 * F49.w ^ 19 by ring, f49_w24, f49_w19]; decide
private lemma f49_w44 : F49.w ^ 44 = ⟨2, 3⟩ := by
  rw [show F49.w ^ 44 = F49.w ^ 24 * F49.w ^ 20 by ring, f49_w24, f49_w20]; decide
private lemma f49_w45 : F49.w ^ 45 = ⟨5, 5⟩ := by
  rw [show F49.w ^ 45 = F49.w ^ 24 * F49.w ^ 21 by ring, f49_w24, f49_w21]; decide
private lemma f49_w46 : F49.w ^ 46 = ⟨6, 3⟩ := by
  rw [show F49.w ^ 46 = F49.w ^ 45 * F49.w by ring, f49_w45]; decide
private lemma f49_w47 : F49.w ^ 47 = ⟨5, 2⟩ := by
  rw [show F49.w ^ 47 = F49.w ^ 46 * F49.w by ring, f49_w46]; decide

end BasesAndHelpers

/-! ### 2. Table 1 Rows 5 and 6 over $\mathbb{F}_{25}$ (`(21, 30)` and `(55, 32)`) -/

section FieldF25Rows

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

section Row5

/-- Cyclic generator polynomial $f(x) = x^3 + w x^2 + w^{17} x + 4 \in \mathbb{F}_{25}[x]$
(Table 1, Row 5, line 502). -/
noncomputable def fRow5 : F25[X] :=
  Polynomial.X ^ 3 + Polynomial.C F25.w * Polynomial.X ^ 2 +
    Polynomial.C (F25.w ^ 17) * Polynomial.X + Polynomial.C 4

/-- Definitional expansion of `fRow5`. -/
theorem fRow5_def :
    fRow5 = Polynomial.X ^ 3 + Polynomial.C F25.w * Polynomial.X ^ 2 +
      Polynomial.C (F25.w ^ 17) * Polynomial.X + Polynomial.C 4 := by
  rfl

/-- First skew component generator $g_1(x) = w^{15} x^2 + w^3 \in \mathbb{F}_{25}[x;\Theta]$
(Table 1, Row 5, line 502). -/
noncomputable def g1Row5 : SkewPoly F25 frobF25.toRingHom :=
  C (F25.w ^ 15) * X ^ 2 + C (F25.w ^ 3)

/-- Definitional expansion of `g1Row5`. -/
theorem g1Row5_def : g1Row5 = C (F25.w ^ 15) * X ^ 2 + C (F25.w ^ 3) := by rfl

/-- Second skew component generator $g_2(x) = w^8 x + 1 \in \mathbb{F}_{25}[x;\Theta]$
(Table 1, Row 5, line 502). -/
noncomputable def g2Row5 : SkewPoly F25 frobF25.toRingHom :=
  C (F25.w ^ 8) * X + 1

/-- Definitional expansion of `g2Row5`. -/
theorem g2Row5_def : g2Row5 = C (F25.w ^ 8) * X + 1 := by rfl

/-- Cofactor $x^4 + w^{13} x^3 + 4 x^2 + w^{17} x + 1 \in \mathbb{F}_{25}[x]$ witnessing
$f(x) \mid x^7 - 1$. -/
noncomputable def qwt2Row5 : F25[X] :=
  Polynomial.X ^ 4 + Polynomial.C (F25.w ^ 13) * Polynomial.X ^ 3 +
    Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C (F25.w ^ 17) * Polynomial.X + 1

/-- Definitional expansion of `qwt2Row5`. -/
theorem qwt2Row5_def :
    qwt2Row5 = Polynomial.X ^ 4 + Polynomial.C (F25.w ^ 13) * Polynomial.X ^ 3 +
      Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C (F25.w ^ 17) * Polynomial.X + 1 := by
  rfl

/-- Cofactor $4x^{15} + x^{14} + 4x^8 + x^7 + 4x + 1 \in \mathbb{F}_{25}[x]$ satisfying
$(f(x) f^*(x)) q(x) = x^{21} - 1$. -/
noncomputable def qffRow5 : F25[X] :=
  Polynomial.C 4 * Polynomial.X ^ 15 + Polynomial.X ^ 14 +
    Polynomial.C 4 * Polynomial.X ^ 8 + Polynomial.X ^ 7 +
    Polynomial.C 4 * Polynomial.X + 1

/-- Definitional expansion of `qffRow5`. -/
theorem qffRow5_def :
    qffRow5 = Polynomial.C 4 * Polynomial.X ^ 15 + Polynomial.X ^ 14 +
      Polynomial.C 4 * Polynomial.X ^ 8 + Polynomial.X ^ 7 +
      Polynomial.C 4 * Polynomial.X + 1 := by
  rfl

/-- Left cofactor $h_1(x)$ satisfying $h_1(x) g_1(x) = x^{30} - 1$ for Row 5. -/
noncomputable def h1Row5 : SkewPoly F25 frobF25.toRingHom :=
  skewPolyOfCoeff frobF25.toRingHom 28
    fun k ↦ if k < 29 then if k % 2 = 0 then F25.w ^ 9 else 0 else 0

/-- Definitional expansion of `h1Row5`. -/
theorem h1Row5_def :
    h1Row5 = skewPolyOfCoeff frobF25.toRingHom 28
      fun k ↦ if k < 29 then if k % 2 = 0 then F25.w ^ 9 else 0 else 0 := by
  rfl

/-- Left quotient $q_1^\dagger(x)$ satisfying $h_1^\dagger(x) h_1(x) = q_1^\dagger(x)(x^{30} - 1)$
for Row 5. -/
noncomputable def qd1Row5 : SkewPoly F25 frobF25.toRingHom :=
  skewPolyOfCoeff frobF25.toRingHom 26
    fun k ↦ if k < 27 then
      match k % 10 with | 0 => 2 | 2 => 4 | 4 => 1 | 6 => 3 | _ => 0
    else 0

/-- Definitional expansion of `qd1Row5`. -/
theorem qd1Row5_def :
    qd1Row5 = skewPolyOfCoeff frobF25.toRingHom 26
      fun k ↦ if k < 27 then
        match k % 10 with | 0 => 2 | 2 => 4 | 4 => 1 | 6 => 3 | _ => 0
      else 0 := by
  rfl

/-- Left cofactor $h_2(x)$ satisfying $h_2(x) g_2(x) = x^{30} - 1$ for Row 5. -/
noncomputable def h2Row5 : SkewPoly F25 frobF25.toRingHom :=
  skewPolyOfCoeff frobF25.toRingHom 29
    fun k ↦ if k < 30 then if k % 2 = 0 then 4 else F25.w ^ 8 else 0

/-- Definitional expansion of `h2Row5`. -/
theorem h2Row5_def :
    h2Row5 = skewPolyOfCoeff frobF25.toRingHom 29
      fun k ↦ if k < 30 then if k % 2 = 0 then 4 else F25.w ^ 8 else 0 := by
  rfl

/-- Left quotient $q_2^\dagger(x)$ satisfying $h_2^\dagger(x) h_2(x) = q_2^\dagger(x)(x^{30} - 1)$
for Row 5. -/
noncomputable def qd2Row5 : SkewPoly F25 frobF25.toRingHom :=
  skewPolyOfCoeff frobF25.toRingHom 28
    fun k ↦ if k < 29 then
      match k % 10 with
      | 0 => F25.w ^ 8 | 1 => F25.w ^ 8 | 2 => F25.w ^ 7 | 3 => F25.w ^ 14
      | 4 => F25.w ^ 21 | 5 => F25.w ^ 2 | 6 => F25.w ^ 23 | 7 => F25.w ^ 20
      | 8 => F25.w ^ 4 | _ => 0
    else 0

/-- Definitional expansion of `qd2Row5`. -/
theorem qd2Row5_def :
    qd2Row5 = skewPolyOfCoeff frobF25.toRingHom 28
      fun k ↦ if k < 29 then
        match k % 10 with
        | 0 => F25.w ^ 8 | 1 => F25.w ^ 8 | 2 => F25.w ^ 7 | 3 => F25.w ^ 14
        | 4 => F25.w ^ 21 | 5 => F25.w ^ 2 | 6 => F25.w ^ 23 | 7 => F25.w ^ 20
        | 8 => F25.w ^ 4 | _ => 0
      else 0 := by
  rfl

private def fRow5Norm (k : ℕ) : F25 :=
  if k < 4 then match k with | 3 => 1 | 2 => ⟨0, 1⟩ | 1 => ⟨4, 1⟩ | 0 => 4 | _ => 0 else 0

private def g1Row5Norm (k : ℕ) : F25 :=
  if k < 3 then match k with | 2 => ⟨2, 1⟩ | 0 => ⟨3, 4⟩ | _ => 0 else 0

private def g2Row5Norm (k : ℕ) : F25 :=
  if k < 2 then match k with | 1 => ⟨1, 2⟩ | 0 => 1 | _ => 0 else 0

private def qwt2Row5Norm (k : ℕ) : F25 :=
  if k < 5 then
    match k with | 4 => 1 | 3 => ⟨0, 4⟩ | 2 => 4 | 1 => ⟨4, 1⟩ | 0 => 1 | _ => 0
  else 0

private def h1Row5Norm (k : ℕ) : F25 :=
  if k < 29 then if k % 2 = 0 then ⟨1, 3⟩ else 0 else 0

private def h2Row5Norm (k : ℕ) : F25 :=
  if k < 30 then if k % 2 = 0 then 4 else ⟨1, 2⟩ else 0

private def qd2Row5Norm (k : ℕ) : F25 :=
  if k < 29 then
    match k % 10 with
    | 0 => ⟨1, 2⟩ | 1 => ⟨1, 2⟩ | 2 => ⟨0, 2⟩ | 3 => ⟨2, 4⟩ | 4 => ⟨4, 2⟩
    | 5 => ⟨3, 1⟩ | 6 => ⟨3, 2⟩ | 7 => ⟨4, 3⟩ | 8 => ⟨2, 2⟩ | _ => 0
  else 0

private lemma fRow5_eq_sum : fRow5 = polyOfCoeff 3 fRow5Norm := by
  rw [polyOfCoeff_three, fRow5_def, f25_w17, f25_w_eq]
  simp only [fRow5Norm, Nat.reduceLT, ↓reduceIte, map_one, one_mul, map_ofNat]

private lemma g1Row5_eq_sum : g1Row5 = skewPolyOfCoeff frobF25.toRingHom 2 g1Row5Norm := by
  rw [skewPolyOfCoeff_two, g1Row5_def, f25_w15, f25_w3]
  simp only [g1Row5Norm, Nat.reduceLT, ↓reduceIte, map_zero, zero_mul, add_zero]

private lemma g2Row5_eq_sum : g2Row5 = skewPolyOfCoeff frobF25.toRingHom 1 g2Row5Norm := by
  rw [skewPolyOfCoeff_one, g2Row5_def, f25_w8]
  simp only [g2Row5Norm, Nat.reduceLT, ↓reduceIte, C_one]

private lemma qwt2Row5_eq_sum : qwt2Row5 = polyOfCoeff 4 qwt2Row5Norm := by
  rw [polyOfCoeff_four, qwt2Row5_def, f25_w13, f25_w17]
  simp only [qwt2Row5Norm, Nat.reduceLT, ↓reduceIte, map_one, one_mul, map_ofNat]

private lemma h1Row5_eq_sum : h1Row5 = skewPolyOfCoeff frobF25.toRingHom 28 h1Row5Norm := by
  rw [h1Row5_def, f25_w9]; rfl

private lemma h2Row5_eq_sum : h2Row5 = skewPolyOfCoeff frobF25.toRingHom 29 h2Row5Norm := by
  rw [h2Row5_def, f25_w8]; rfl

private lemma qd2Row5_eq_sum : qd2Row5 = skewPolyOfCoeff frobF25.toRingHom 28 qd2Row5Norm := by
  rw [qd2Row5_def, f25_w23, f25_w21, f25_w20, f25_w14, f25_w8, f25_w7, f25_w4, f25_w2]; rfl

/-- Exact degree `3` for `fRow5`. -/
theorem natDegree_fRow5 : fRow5.natDegree = 3 :=
  natDegree_polyOfCoeff_eq fRow5_eq_sum
    (fun k hk ↦ by simp [fRow5Norm, show ¬ k < 4 by omega]) (by decide)

/-- Exact degree `2` for `g1Row5`. -/
theorem natDegree_g1Row5 : g1Row5.natDegree = 2 :=
  natDegree_skewPolyOfCoeff_eq g1Row5_eq_sum
    (fun k hk ↦ by simp [g1Row5Norm, show ¬ k < 3 by omega]) (by decide)

/-- Exact degree `1` for `g2Row5`. -/
theorem natDegree_g2Row5 : g2Row5.natDegree = 1 :=
  natDegree_skewPolyOfCoeff_eq g2Row5_eq_sum
    (fun k hk ↦ by simp [g2Row5Norm, show ¬ k < 2 by omega]) (by decide)

private lemma natDegree_h1Row5 : h1Row5.natDegree = 28 :=
  natDegree_skewPolyOfCoeff_eq h1Row5_eq_sum
    (fun k hk ↦ by simp [h1Row5Norm, show ¬ k < 29 by omega]) (by decide)

private lemma natDegree_h2Row5 : h2Row5.natDegree = 29 :=
  natDegree_skewPolyOfCoeff_eq h2Row5_eq_sum
    (fun k hk ↦ by simp [h2Row5Norm, show ¬ k < 30 by omega]) (by decide)

/-- Explicit factorization `qwt2Row5 * fRow5 = X ^ 7 - 1` over `F25`. -/
theorem qwt2Row5_mul_fRow5 : qwt2Row5 * fRow5 = Polynomial.X ^ 7 - 1 :=
  commPoly_mul_eq_X_pow_sub_one (M := 7) (Dp := 4) (Dq := 3)
    qwt2Row5_eq_sum (fun k hk ↦ by simp [qwt2Row5Norm, show ¬ k < 5 by omega])
    fRow5_eq_sum (fun k hk ↦ by simp [fRow5Norm, show ¬ k < 4 by omega]) (by decide) (by decide)

/-- `fRow5` divides `X ^ 7 - 1` in `F25[X]`. -/
theorem fRow5_dvd_X_pow_7_sub_one : fRow5 ∣ Polynomial.X ^ 7 - 1 :=
  ⟨qwt2Row5, by rw [mul_comm, qwt2Row5_mul_fRow5]⟩

/-- `fRow5` divides `X ^ 21 - 1` in `F25[X]`. -/
theorem fRow5_dvd_X_pow_21_sub_one : fRow5 ∣ Polynomial.X ^ 21 - 1 :=
  dvd_trans fRow5_dvd_X_pow_7_sub_one (X_pow_sub_one_dvd_of_dvd (by decide : 7 ∣ 21))

/-- Explicit reciprocal polynomial `fRow5.reverse = 4 * X ^ 3 + w ^ 17 * X ^ 2 + w * X + 1`. -/
theorem fRow5_reverse_eq :
    fRow5.reverse =
      Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C (F25.w ^ 17) * Polynomial.X ^ 2 +
        Polynomial.C F25.w * Polynomial.X + 1 := by
  let c : ℕ → F25 := fun k ↦
    if k < 4 then match k with | 3 => 4 | 2 => F25.w ^ 17 | 1 => F25.w | _ => 1 else 0
  have hq : Polynomial.C (4 : F25) * Polynomial.X ^ 3 + Polynomial.C (F25.w ^ 17) *
      Polynomial.X ^ 2 + Polynomial.C F25.w * Polynomial.X + 1 = polyOfCoeff 3 c := by
    rw [polyOfCoeff_three]; simp [c]
  have hfc := coeff_polyOfCoeff fRow5_eq_sum
    (fun k hk ↦ by simp [fRow5Norm, show ¬ k < 4 by omega])
  have hqc := coeff_polyOfCoeff hq (fun k hk ↦ by simp [c, show ¬ k < 4 by omega])
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [Polynomial.coeff_reverse, natDegree_fRow5]
  rcases k with _ | _ | _ | _ | k
  · rw [Polynomial.revAt_zero, hfc 3, hqc 0]; decide
  · rw [show Polynomial.revAt 3 1 = 2 by decide, hfc 2, hqc 1]; decide
  · rw [show Polynomial.revAt 3 2 = 1 by decide, hfc 1, hqc 2]; decide
  · rw [show Polynomial.revAt 3 3 = 0 by decide, hfc 0, hqc 3]; decide
  · rw [Polynomial.revAt_eq_self_of_lt (by omega), hfc (k + 4), hqc (k + 4)]
    simp [fRow5Norm, c, show ¬ k + 4 < 4 by omega]

private lemma fRow5_mul_reverse_eq :
    fRow5 * fRow5.reverse =
      Polynomial.C 4 * (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
        Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) := by
  have hc5 : (4 : F25) * F25.w + F25.w ^ 17 = 4 := by decide
  have hc4 : (4 : F25) * F25.w ^ 17 + F25.w * F25.w ^ 17 + F25.w = 4 := by decide
  have hc3 : (1 : F25) + F25.w ^ 2 + F25.w ^ 17 * F25.w ^ 17 + 4 * 4 = 4 := by decide
  rw [fRow5_reverse_eq, fRow5_def]
  calc (Polynomial.X ^ 3 + Polynomial.C F25.w * Polynomial.X ^ 2 +
          Polynomial.C (F25.w ^ 17) * Polynomial.X + Polynomial.C 4) *
        (Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C (F25.w ^ 17) * Polynomial.X ^ 2 +
          Polynomial.C F25.w * Polynomial.X + 1)
      = Polynomial.C (4 : F25) * Polynomial.X ^ 6 +
          Polynomial.C (4 * F25.w + F25.w ^ 17) * Polynomial.X ^ 5 +
          Polynomial.C (4 * F25.w ^ 17 + F25.w * F25.w ^ 17 + F25.w) * Polynomial.X ^ 4 +
          Polynomial.C (1 + F25.w ^ 2 + F25.w ^ 17 * F25.w ^ 17 + 4 * 4) *
            Polynomial.X ^ 3 +
          Polynomial.C (4 * F25.w ^ 17 + F25.w * F25.w ^ 17 + F25.w) * Polynomial.X ^ 2 +
          Polynomial.C (4 * F25.w + F25.w ^ 17) * Polynomial.X + Polynomial.C 4 := by
          simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
          ring
    _ = Polynomial.C 4 * (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
          Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) := by
          rw [hc5, hc4, hc3]; ring

/-- Explicit product `(fRow5 * fRow5.reverse) * qffRow5 = X ^ 21 - 1` in `F25[X]`. -/
theorem fRow5_mul_reverse_mul_qffRow5 :
    (fRow5 * fRow5.reverse) * qffRow5 = Polynomial.X ^ 21 - 1 := by
  have h44 : (Polynomial.C (4 : F25) : F25[X]) * Polynomial.C 4 = 1 := by
    rw [← Polynomial.C_mul, show (4 : F25) * 4 = 1 by decide, map_one]
  have h40 : (Polynomial.C (4 : F25) : F25[X]) = -1 := by
    rw [← Polynomial.C_1, ← Polynomial.C_neg, show (4 : F25) = -1 by decide]
  rw [fRow5_mul_reverse_eq, qffRow5_def]
  have hq :
      Polynomial.C (4 : F25) * Polynomial.X ^ 15 + Polynomial.X ^ 14 +
        Polynomial.C 4 * Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.C 4 * Polynomial.X + 1 =
      (Polynomial.C 4 * Polynomial.X + 1) * (Polynomial.X ^ 14 + Polynomial.X ^ 7 + 1) := by ring
  rw [hq]
  calc (Polynomial.C (4 : F25) * (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
          Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1)) *
        ((Polynomial.C 4 * Polynomial.X + 1) * (Polynomial.X ^ 14 + Polynomial.X ^ 7 + 1))
      = ((Polynomial.C 4 * Polynomial.C 4) * Polynomial.X + Polynomial.C 4) *
          (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
            Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
          (Polynomial.X ^ 14 + Polynomial.X ^ 7 + 1) := by ring
    _ = (Polynomial.X - 1) * (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
          Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
          (Polynomial.X ^ 14 + Polynomial.X ^ 7 + 1) := by
          rw [h44, one_mul, h40, sub_eq_add_neg]
    _ = Polynomial.X ^ 21 - 1 := by ring

/-- Dual-containing condition `fRow5 * fRow5.reverse ∣ X ^ 21 - 1` in `F25[X]`. -/
theorem fRow5_mul_reverse_dvd_X_pow_21_sub_one :
    fRow5 * fRow5.reverse ∣ Polynomial.X ^ 21 - 1 :=
  ⟨qffRow5, fRow5_mul_reverse_mul_qffRow5.symm⟩

/-- Skew factorization `h1Row5 * g1Row5 = X ^ 30 - 1` in `SkewPoly F25 frobF25.toRingHom`. -/
theorem h1Row5_mul_g1Row5 : h1Row5 * g1Row5 = OreExtension.X ^ 30 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one frobF25_iterate_mk (M := 30) (Dp := 28) (Dq := 2)
    h1Row5_eq_sum (fun k hk ↦ by simp [h1Row5Norm, show ¬ k < 29 by omega])
    g1Row5_eq_sum (fun k hk ↦ by simp [g1Row5Norm, show ¬ k < 3 by omega])
    (by decide) (by decide)

/-- Skew factorization `h2Row5 * g2Row5 = X ^ 30 - 1` in `SkewPoly F25 frobF25.toRingHom`. -/
theorem h2Row5_mul_g2Row5 : h2Row5 * g2Row5 = OreExtension.X ^ 30 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one frobF25_iterate_mk (M := 30) (Dp := 29) (Dq := 1)
    h2Row5_eq_sum (fun k hk ↦ by simp [h2Row5Norm, show ¬ k < 30 by omega])
    g2Row5_eq_sum (fun k hk ↦ by simp [g2Row5Norm, show ¬ k < 2 by omega])
    (by decide) (by decide)

/-- Skew-adjoint right-divisibility for `h1Row5` modulo `X ^ 30 - 1`. -/
theorem skewDagger_h1Row5_mul_h1Row5 :
    skewDagger frobF25.toRingHom h1Row5 * h1Row5 = qd1Row5 * (OreExtension.X ^ 30 - 1) :=
  skewDagger_mul_eq_mul_X_pow_sub_one frobF25_iterate_mk (M := 30) (Dh := 28) (Dq := 26)
    h1Row5_eq_sum (fun k hk ↦ by simp [h1Row5Norm, show ¬ k < 29 by omega]) natDegree_h1Row5
    qd1Row5_def (fun k hk ↦ by simp [show ¬ k < 27 by omega])
    (by decide) (by decide)

/-- Skew-adjoint right-divisibility for `h2Row5` modulo `X ^ 30 - 1`. -/
theorem skewDagger_h2Row5_mul_h2Row5 :
    skewDagger frobF25.toRingHom h2Row5 * h2Row5 = qd2Row5 * (OreExtension.X ^ 30 - 1) :=
  skewDagger_mul_eq_mul_X_pow_sub_one frobF25_iterate_mk (M := 30) (Dh := 29) (Dq := 28)
    h2Row5_eq_sum (fun k hk ↦ by simp [h2Row5Norm, show ¬ k < 30 by omega]) natDegree_h2Row5
    qd2Row5_eq_sum (fun k hk ↦ by simp [qd2Row5Norm, show ¬ k < 29 by omega])
    (by decide) (by decide)

/-- Cyclic first-block code of length `21` over `F25` in Table 1 Row 5. -/
noncomputable def codeRow5Alpha : LinearCode F25 (Fin 21) :=
  TauCeti.cyclicCodeOfGenPoly 21 fRow5

/-- Definitional expansion of `codeRow5Alpha`. -/
theorem codeRow5Alpha_def : codeRow5Alpha = TauCeti.cyclicCodeOfGenPoly 21 fRow5 := by rfl

/-- First skew-cyclic component of length `30` over `F25` in Table 1 Row 5. -/
noncomputable def codeRow5Beta1 : LinearCode F25 (Fin 30) :=
  skewCyclicCodeOfGenPoly frobF25.toRingHom 30 g1Row5

/-- Definitional expansion of `codeRow5Beta1`. -/
theorem codeRow5Beta1_def :
    codeRow5Beta1 = skewCyclicCodeOfGenPoly frobF25.toRingHom 30 g1Row5 := by rfl

/-- Second skew-cyclic component of length `30` over `F25` in Table 1 Row 5. -/
noncomputable def codeRow5Beta2 : LinearCode F25 (Fin 30) :=
  skewCyclicCodeOfGenPoly frobF25.toRingHom 30 g2Row5

/-- Definitional expansion of `codeRow5Beta2`. -/
theorem codeRow5Beta2_def :
    codeRow5Beta2 = skewCyclicCodeOfGenPoly frobF25.toRingHom 30 g2Row5 := by rfl

/-- Skew-cyclic ring component of length `30` over `IdempRing F25` in Table 1 Row 5. -/
noncomputable def codeRow5Beta : LinearCode (IdempRing F25) (Fin 30) :=
  ringCodeFromComps codeRow5Beta1 codeRow5Beta2

/-- Definitional expansion of `codeRow5Beta`. -/
theorem codeRow5Beta_def : codeRow5Beta = ringCodeFromComps codeRow5Beta1 codeRow5Beta2 := by rfl

/-- The mixed `F25`-`IdempRing F25` code of length `(21, 30)` in Table 1 Row 5. -/
noncomputable def codeRow5 : MixedLinearCode F25 21 30 :=
  mixedCodeProd codeRow5Alpha codeRow5Beta

/-- Definitional expansion of `codeRow5`. -/
theorem codeRow5_def : codeRow5 = mixedCodeProd codeRow5Alpha codeRow5Beta := by rfl

private lemma fRow5_dot_ne : fRow5.coeff 7 - (1 : F25) * fRow5.coeff 0 ≠ 0 := by
  have hfc := coeff_polyOfCoeff fRow5_eq_sum
    (fun k hk ↦ by simp [fRow5Norm, show ¬ k < 4 by omega])
  rw [hfc 7, hfc 0]; decide

/-- Exact classical parameters `[81, 75, 2]_25` for the Gray image of `codeRow5`. -/
theorem hasCodeParameters_mixedGrayCode_codeRow5 :
    HasCodeParameters (mixedGrayCode (benchmarkMatrix F25) codeRow5) 75 2 := by
  have h := hasCodeParameters_mixedGrayCode_cyclic_skew_of_weightTwo
    two_ne_zero_F25 fRow5_dvd_X_pow_21_sub_one (by rw [natDegree_fRow5]; decide)
    (by rw [natDegree_fRow5]; decide) ⟨h1Row5, h1Row5_mul_g1Row5⟩
    (by rw [natDegree_g1Row5]; decide) ⟨h2Row5, h2Row5_mul_g2Row5⟩
    (by rw [natDegree_g2Row5]) (by decide : 0 < 7) (by decide : 7 < 21)
    (one_ne_zero : (1 : F25) ≠ 0) (by simpa using fRow5_dvd_X_pow_7_sub_one) fRow5_dot_ne
  rw [natDegree_fRow5, natDegree_g1Row5, natDegree_g2Row5] at h
  simpa only [codeRow5_def, codeRow5Alpha_def, codeRow5Beta_def, codeRow5Beta1_def,
    codeRow5Beta2_def] using h

/-- Refutation of the claimed `[81, 75, 3]_25` parameters in Table 1 Row 5 of `arXiv:2305.10404v1`.
-/
theorem not_hasCodeParameters_mixedGrayCode_codeRow5_three :
    ¬ HasCodeParameters (mixedGrayCode (benchmarkMatrix F25) codeRow5) 75 3 := by
  intro h
  have h2 := hasCodeParameters_mixedGrayCode_codeRow5.2
  have h3 := h.2
  omega

/-- Exact CSS quantum parameters `[[81, 69, 2]]_25` (and `cssMinDist = 2`) for Table 1 Row 5. -/
theorem hasQuantumParameters_cssCode_codeRow5 :
    let φC := mixedGrayCode (benchmarkMatrix F25) codeRow5
    cssMinDist φC φC = 2 ∧
      HasQuantumParameters (cssCode basisF25 φC φC) basisF25
        (FiniteField.traceDualBasis 5 basisF25) 69 2 := by
  have h := hasQuantumParameters_cssCode_cyclic_skew_of_weightTwo
    (FiniteField.isTraceDualBasis_traceDualBasis 5 basisF25) two_ne_zero_F25 frobF25
    (frobF25_iterate_even (by decide)) fRow5_dvd_X_pow_21_sub_one
    (by rw [natDegree_fRow5]; decide) (by rw [natDegree_fRow5]; decide)
    fRow5_mul_reverse_dvd_X_pow_21_sub_one h1Row5_mul_g1Row5 (by rw [natDegree_g1Row5]; decide)
    h2Row5_mul_g2Row5 (by rw [natDegree_g2Row5])
    ⟨qd1Row5, skewDagger_h1Row5_mul_h1Row5.symm⟩
    ⟨qd2Row5, skewDagger_h2Row5_mul_h2Row5.symm⟩
    (by decide : 0 < 7) (by decide : 7 < 21) (one_ne_zero : (1 : F25) ≠ 0)
    (by simpa using fRow5_dvd_X_pow_7_sub_one) fRow5_dot_ne
    (by rw [natDegree_fRow5, natDegree_g1Row5, natDegree_g2Row5]; decide)
  rw [natDegree_fRow5, natDegree_g1Row5, natDegree_g2Row5] at h
  simpa only [codeRow5_def, codeRow5Alpha_def, codeRow5Beta_def, codeRow5Beta1_def,
    codeRow5Beta2_def] using h

/-- Refutation of the claimed `[[81, 69, 3]]_25` quantum parameters in Table 1 Row 5 of
`arXiv:2305.10404v1`. -/
theorem not_hasQuantumParameters_cssCode_codeRow5_three :
    let φC := mixedGrayCode (benchmarkMatrix F25) codeRow5
    ¬ HasQuantumParameters (cssCode basisF25 φC φC) basisF25
        (FiniteField.traceDualBasis 5 basisF25) 69 3 := by
  intro φC h
  have h2 := hasQuantumParameters_cssCode_codeRow5.2.2
  rw [h.2] at h2
  omega

/-- Refutation of the comparison claiming `[[81, 69, 2]]_25` improves upon `[[80, 56, 3]]_25`. -/
theorem not_isBetterQuantumCode_row5 : ¬ IsBetterQuantumCode 81 69 2 80 56 3 := by
  rintro ⟨_, _, ⟨_, hd⟩ | ⟨hd, _⟩⟩ <;> omega

end Row5

section Row6

/-- Cyclic generator polynomial $f(x) = x^2 + 3x + 1 \in \mathbb{F}_{25}[x]$
(Table 1, Row 6, line 504). -/
noncomputable def fRow6 : F25[X] :=
  Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + 1

/-- Definitional expansion of `fRow6`. -/
theorem fRow6_def : fRow6 = Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + 1 := by rfl

/-- First skew component generator $g_1(x) = w^9 x + 1 \in \mathbb{F}_{25}[x;\Theta]$
(Table 1, Row 6, line 504). -/
noncomputable def g1Row6 : SkewPoly F25 frobF25.toRingHom :=
  C (F25.w ^ 9) * X + 1

/-- Definitional expansion of `g1Row6`. -/
theorem g1Row6_def : g1Row6 = C (F25.w ^ 9) * X + 1 := by rfl

/-- Second skew component generator $g_2(x) = x^2 + w^{21} x + 1 \in \mathbb{F}_{25}[x;\Theta]$
(Table 1, Row 6, line 504). -/
noncomputable def g2Row6 : SkewPoly F25 frobF25.toRingHom :=
  X ^ 2 + C (F25.w ^ 21) * X + 1

/-- Definitional expansion of `g2Row6`. -/
theorem g2Row6_def : g2Row6 = X ^ 2 + C (F25.w ^ 21) * X + 1 := by rfl

/-- Left cofactor $h_1(x)$ satisfying $h_1(x) g_1(x) = x^{32} - 1$ for Row 6. -/
noncomputable def h1Row6 : SkewPoly F25 frobF25.toRingHom :=
  skewPolyOfCoeff frobF25.toRingHom 31
    fun k ↦ if k < 32 then
      match k % 8 with
      | 0 => 4 | 1 => F25.w ^ 9 | 2 => 3 | 3 => F25.w ^ 15
      | 4 => 1 | 5 => F25.w ^ 21 | 6 => 2 | 7 => F25.w ^ 3 | _ => 0
    else 0

/-- Definitional expansion of `h1Row6`. -/
theorem h1Row6_def :
    h1Row6 = skewPolyOfCoeff frobF25.toRingHom 31
      fun k ↦ if k < 32 then
        match k % 8 with
        | 0 => 4 | 1 => F25.w ^ 9 | 2 => 3 | 3 => F25.w ^ 15
        | 4 => 1 | 5 => F25.w ^ 21 | 6 => 2 | 7 => F25.w ^ 3 | _ => 0
      else 0 := by
  rfl

/-- Left quotient $q_1^\dagger(x)$ satisfying $h_1^\dagger(x) h_1(x) = q_1^\dagger(x)(x^{32} - 1)$
for Row 6. -/
noncomputable def qd1Row6 : SkewPoly F25 frobF25.toRingHom :=
  skewPolyOfCoeff frobF25.toRingHom 30
    fun k ↦ if k < 31 then
      match k % 8 with
      | 0 => F25.w ^ 3 | 1 => 3 | 2 => F25.w ^ 15
      | 4 => F25.w ^ 15 | 5 => 2 | 6 => F25.w ^ 3 | _ => 0
    else 0

/-- Definitional expansion of `qd1Row6`. -/
theorem qd1Row6_def :
    qd1Row6 = skewPolyOfCoeff frobF25.toRingHom 30
      fun k ↦ if k < 31 then
        match k % 8 with
        | 0 => F25.w ^ 3 | 1 => 3 | 2 => F25.w ^ 15
        | 4 => F25.w ^ 15 | 5 => 2 | 6 => F25.w ^ 3 | _ => 0
      else 0 := by
  rfl

/-- Left cofactor $h_2(x)$ satisfying $h_2(x) g_2(x) = x^{32} - 1$ for Row 6. -/
noncomputable def h2Row6 : SkewPoly F25 frobF25.toRingHom :=
  skewPolyOfCoeff frobF25.toRingHom 30
    fun k ↦ if k < 31 then
      match k % 8 with
      | 0 => 4 | 1 => F25.w ^ 21 | 2 => 4 | 4 => 1 | 5 => F25.w ^ 9 | 6 => 1 | _ => 0
    else 0

/-- Definitional expansion of `h2Row6`. -/
theorem h2Row6_def :
    h2Row6 = skewPolyOfCoeff frobF25.toRingHom 30
      fun k ↦ if k < 31 then
        match k % 8 with
        | 0 => 4 | 1 => F25.w ^ 21 | 2 => 4 | 4 => 1 | 5 => F25.w ^ 9 | 6 => 1 | _ => 0
      else 0 := by
  rfl

/-- Left quotient $q_2^\dagger(x)$ satisfying $h_2^\dagger(x) h_2(x) = q_2^\dagger(x)(x^{32} - 1)$
for Row 6. -/
noncomputable def qd2Row6 : SkewPoly F25 frobF25.toRingHom :=
  skewPolyOfCoeff frobF25.toRingHom 28
    fun k ↦ if k < 29 then match k % 8 with | 0 => 1 | 4 => 4 | _ => 0 else 0

/-- Definitional expansion of `qd2Row6`. -/
theorem qd2Row6_def :
    qd2Row6 = skewPolyOfCoeff frobF25.toRingHom 28
      fun k ↦ if k < 29 then match k % 8 with | 0 => 1 | 4 => 4 | _ => 0 else 0 := by
  rfl

private def fRow6Norm (k : ℕ) : F25 :=
  if k < 3 then match k with | 2 => 1 | 1 => 3 | 0 => 1 | _ => 0 else 0

private def g1Row6Norm (k : ℕ) : F25 :=
  if k < 2 then match k with | 1 => ⟨1, 3⟩ | 0 => 1 | _ => 0 else 0

private def g2Row6Norm (k : ℕ) : F25 :=
  if k < 3 then match k with | 2 => 1 | 1 => ⟨4, 2⟩ | 0 => 1 | _ => 0 else 0

private def h1Row6Norm (k : ℕ) : F25 :=
  if k < 32 then
    match k % 8 with
    | 0 => 4 | 1 => ⟨1, 3⟩ | 2 => 3 | 3 => ⟨2, 1⟩
    | 4 => 1 | 5 => ⟨4, 2⟩ | 6 => 2 | 7 => ⟨3, 4⟩ | _ => 0
  else 0

private def qd1Row6Norm (k : ℕ) : F25 :=
  if k < 31 then
    match k % 8 with
    | 0 => ⟨3, 4⟩ | 1 => 3 | 2 => ⟨2, 1⟩ | 4 => ⟨2, 1⟩ | 5 => 2 | 6 => ⟨3, 4⟩ | _ => 0
  else 0

private def h2Row6Norm (k : ℕ) : F25 :=
  if k < 31 then
    match k % 8 with
    | 0 => 4 | 1 => ⟨4, 2⟩ | 2 => 4 | 4 => 1 | 5 => ⟨1, 3⟩ | 6 => 1 | _ => 0
  else 0

private lemma fRow6_eq_sum : fRow6 = polyOfCoeff 2 fRow6Norm := by
  rw [polyOfCoeff_two, fRow6_def]
  simp only [fRow6Norm, Nat.reduceLT, ↓reduceIte, map_one, one_mul, map_ofNat]

private lemma g1Row6_eq_sum : g1Row6 = skewPolyOfCoeff frobF25.toRingHom 1 g1Row6Norm := by
  rw [skewPolyOfCoeff_one, g1Row6_def, f25_w9]
  simp only [g1Row6Norm, Nat.reduceLT, ↓reduceIte, C_one]

private lemma g2Row6_eq_sum : g2Row6 = skewPolyOfCoeff frobF25.toRingHom 2 g2Row6Norm := by
  rw [skewPolyOfCoeff_two, g2Row6_def, f25_w21]
  simp only [g2Row6Norm, Nat.reduceLT, ↓reduceIte, C_one, one_mul]

private lemma h1Row6_eq_sum : h1Row6 = skewPolyOfCoeff frobF25.toRingHom 31 h1Row6Norm := by
  rw [h1Row6_def, f25_w21, f25_w15, f25_w9, f25_w3]; rfl

private lemma qd1Row6_eq_sum : qd1Row6 = skewPolyOfCoeff frobF25.toRingHom 30 qd1Row6Norm := by
  rw [qd1Row6_def, f25_w15, f25_w3]; rfl

private lemma h2Row6_eq_sum : h2Row6 = skewPolyOfCoeff frobF25.toRingHom 30 h2Row6Norm := by
  rw [h2Row6_def, f25_w21, f25_w9]; rfl

/-- Exact degree `2` for `fRow6`. -/
theorem natDegree_fRow6 : fRow6.natDegree = 2 :=
  natDegree_polyOfCoeff_eq fRow6_eq_sum
    (fun k hk ↦ by simp [fRow6Norm, show ¬ k < 3 by omega]) (by decide)

/-- Exact degree `1` for `g1Row6`. -/
theorem natDegree_g1Row6 : g1Row6.natDegree = 1 :=
  natDegree_skewPolyOfCoeff_eq g1Row6_eq_sum
    (fun k hk ↦ by simp [g1Row6Norm, show ¬ k < 2 by omega]) (by decide)

/-- Exact degree `2` for `g2Row6`. -/
theorem natDegree_g2Row6 : g2Row6.natDegree = 2 :=
  natDegree_skewPolyOfCoeff_eq g2Row6_eq_sum
    (fun k hk ↦ by simp [g2Row6Norm, show ¬ k < 3 by omega]) (by decide)

private lemma natDegree_h1Row6 : h1Row6.natDegree = 31 :=
  natDegree_skewPolyOfCoeff_eq h1Row6_eq_sum
    (fun k hk ↦ by simp [h1Row6Norm, show ¬ k < 32 by omega]) (by decide)

private lemma natDegree_h2Row6 : h2Row6.natDegree = 30 :=
  natDegree_skewPolyOfCoeff_eq h2Row6_eq_sum
    (fun k hk ↦ by simp [h2Row6Norm, show ¬ k < 31 by omega]) (by decide)

/-- Identity `fRow6 = (X - 1) ^ 2` in `F25[X]`. -/
theorem fRow6_eq_X_sub_one_sq : fRow6 = (Polynomial.X - 1) ^ 2 := by
  rw [fRow6_def, show (3 : F25) = -2 by decide, map_neg, map_ofNat]
  ring

/-- Frobenius-characteristic identity `(X - 1) ^ 5 = X ^ 5 - 1` in `F25[X]`. -/
theorem X_sub_one_pow_5_F25 : (Polynomial.X - 1 : F25[X]) ^ 5 = Polynomial.X ^ 5 - 1 := by
  simpa using X_pow_sub_one_pow_char_pow (F := F25) (p := 5) 1 1

/-- `fRow6` divides `X ^ 5 - 1` in `F25[X]`. -/
theorem fRow6_dvd_X_pow_5_sub_one : fRow6 ∣ Polynomial.X ^ 5 - 1 := by
  rw [fRow6_eq_X_sub_one_sq, ← X_sub_one_pow_5_F25]
  exact pow_dvd_pow (Polynomial.X - 1) (by decide : 2 ≤ 5)

/-- `fRow6` divides `X ^ 55 - 1` in `F25[X]`. -/
theorem fRow6_dvd_X_pow_55_sub_one : fRow6 ∣ Polynomial.X ^ 55 - 1 :=
  dvd_trans fRow6_dvd_X_pow_5_sub_one (X_pow_sub_one_dvd_of_dvd (by decide : 5 ∣ 55))

/-- `fRow6` is self-reciprocal (`fRow6.reverse = fRow6`). -/
theorem fRow6_reverse : fRow6.reverse = fRow6 := by
  have hfc := coeff_polyOfCoeff fRow6_eq_sum
    (fun k hk ↦ by simp [fRow6Norm, show ¬ k < 3 by omega])
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [Polynomial.coeff_reverse, natDegree_fRow6]
  rcases k with _ | _ | _ | k
  · rw [Polynomial.revAt_zero, hfc 2, hfc 0]; decide
  · rw [show Polynomial.revAt 2 1 = 1 by decide]
  · rw [show Polynomial.revAt 2 2 = 0 by decide, hfc 0, hfc 2]; decide
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

/-- Dual-containing condition `fRow6 * fRow6.reverse ∣ X ^ 55 - 1` in `F25[X]`. -/
theorem fRow6_mul_reverse_dvd_X_pow_55_sub_one :
    fRow6 * fRow6.reverse ∣ Polynomial.X ^ 55 - 1 := by
  have hdvd5 : fRow6 * fRow6.reverse ∣ Polynomial.X ^ 5 - 1 := by
    rw [fRow6_reverse, fRow6_eq_X_sub_one_sq, ← pow_add, ← X_sub_one_pow_5_F25]
    exact pow_dvd_pow (Polynomial.X - 1) (by decide : 2 + 2 ≤ 5)
  exact dvd_trans hdvd5 (X_pow_sub_one_dvd_of_dvd (by decide : 5 ∣ 55))

/-- Skew factorization `h1Row6 * g1Row6 = X ^ 32 - 1` in `SkewPoly F25 frobF25.toRingHom`. -/
theorem h1Row6_mul_g1Row6 : h1Row6 * g1Row6 = OreExtension.X ^ 32 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one frobF25_iterate_mk (M := 32) (Dp := 31) (Dq := 1)
    h1Row6_eq_sum (fun k hk ↦ by simp [h1Row6Norm, show ¬ k < 32 by omega])
    g1Row6_eq_sum (fun k hk ↦ by simp [g1Row6Norm, show ¬ k < 2 by omega])
    (by decide) (by decide)

/-- Skew factorization `h2Row6 * g2Row6 = X ^ 32 - 1` in `SkewPoly F25 frobF25.toRingHom`. -/
theorem h2Row6_mul_g2Row6 : h2Row6 * g2Row6 = OreExtension.X ^ 32 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one frobF25_iterate_mk (M := 32) (Dp := 30) (Dq := 2)
    h2Row6_eq_sum (fun k hk ↦ by simp [h2Row6Norm, show ¬ k < 31 by omega])
    g2Row6_eq_sum (fun k hk ↦ by simp [g2Row6Norm, show ¬ k < 3 by omega])
    (by decide) (by decide)

/-- Skew-adjoint right-divisibility for `h1Row6` modulo `X ^ 32 - 1`. -/
theorem skewDagger_h1Row6_mul_h1Row6 :
    skewDagger frobF25.toRingHom h1Row6 * h1Row6 = qd1Row6 * (OreExtension.X ^ 32 - 1) :=
  skewDagger_mul_eq_mul_X_pow_sub_one frobF25_iterate_mk (M := 32) (Dh := 31) (Dq := 30)
    h1Row6_eq_sum (fun k hk ↦ by simp [h1Row6Norm, show ¬ k < 32 by omega]) natDegree_h1Row6
    qd1Row6_eq_sum (fun k hk ↦ by simp [qd1Row6Norm, show ¬ k < 31 by omega])
    (by decide) (by decide)

/-- Skew-adjoint right-divisibility for `h2Row6` modulo `X ^ 32 - 1`. -/
theorem skewDagger_h2Row6_mul_h2Row6 :
    skewDagger frobF25.toRingHom h2Row6 * h2Row6 = qd2Row6 * (OreExtension.X ^ 32 - 1) :=
  skewDagger_mul_eq_mul_X_pow_sub_one frobF25_iterate_mk (M := 32) (Dh := 30) (Dq := 28)
    h2Row6_eq_sum (fun k hk ↦ by simp [h2Row6Norm, show ¬ k < 31 by omega]) natDegree_h2Row6
    qd2Row6_def (fun k hk ↦ by simp [show ¬ k < 29 by omega])
    (by decide) (by decide)

/-- Cyclic first-block code of length `55` over `F25` in Table 1 Row 6. -/
noncomputable def codeRow6Alpha : LinearCode F25 (Fin 55) :=
  TauCeti.cyclicCodeOfGenPoly 55 fRow6

/-- Definitional expansion of `codeRow6Alpha`. -/
theorem codeRow6Alpha_def : codeRow6Alpha = TauCeti.cyclicCodeOfGenPoly 55 fRow6 := by rfl

/-- First skew-cyclic component of length `32` over `F25` in Table 1 Row 6. -/
noncomputable def codeRow6Beta1 : LinearCode F25 (Fin 32) :=
  skewCyclicCodeOfGenPoly frobF25.toRingHom 32 g1Row6

/-- Definitional expansion of `codeRow6Beta1`. -/
theorem codeRow6Beta1_def :
    codeRow6Beta1 = skewCyclicCodeOfGenPoly frobF25.toRingHom 32 g1Row6 := by rfl

/-- Second skew-cyclic component of length `32` over `F25` in Table 1 Row 6. -/
noncomputable def codeRow6Beta2 : LinearCode F25 (Fin 32) :=
  skewCyclicCodeOfGenPoly frobF25.toRingHom 32 g2Row6

/-- Definitional expansion of `codeRow6Beta2`. -/
theorem codeRow6Beta2_def :
    codeRow6Beta2 = skewCyclicCodeOfGenPoly frobF25.toRingHom 32 g2Row6 := by rfl

/-- Skew-cyclic ring component of length `32` over `IdempRing F25` in Table 1 Row 6. -/
noncomputable def codeRow6Beta : LinearCode (IdempRing F25) (Fin 32) :=
  ringCodeFromComps codeRow6Beta1 codeRow6Beta2

/-- Definitional expansion of `codeRow6Beta`. -/
theorem codeRow6Beta_def : codeRow6Beta = ringCodeFromComps codeRow6Beta1 codeRow6Beta2 := by rfl

/-- The mixed `F25`-`IdempRing F25` code of length `(55, 32)` in Table 1 Row 6. -/
noncomputable def codeRow6 : MixedLinearCode F25 55 32 :=
  mixedCodeProd codeRow6Alpha codeRow6Beta

/-- Definitional expansion of `codeRow6`. -/
theorem codeRow6_def : codeRow6 = mixedCodeProd codeRow6Alpha codeRow6Beta := by rfl

private lemma fRow6_dot_ne : fRow6.coeff 5 - (1 : F25) * fRow6.coeff 0 ≠ 0 := by
  have hfc := coeff_polyOfCoeff fRow6_eq_sum
    (fun k hk ↦ by simp [fRow6Norm, show ¬ k < 3 by omega])
  rw [hfc 5, hfc 0]; decide

/-- Exact classical parameters `[119, 114, 2]_25` for the Gray image of `codeRow6`. -/
theorem hasCodeParameters_mixedGrayCode_codeRow6 :
    HasCodeParameters (mixedGrayCode (benchmarkMatrix F25) codeRow6) 114 2 := by
  have h := hasCodeParameters_mixedGrayCode_cyclic_skew_of_weightTwo
    two_ne_zero_F25 fRow6_dvd_X_pow_55_sub_one (by rw [natDegree_fRow6]; decide)
    (by rw [natDegree_fRow6]; decide) ⟨h1Row6, h1Row6_mul_g1Row6⟩
    (by rw [natDegree_g1Row6]) ⟨h2Row6, h2Row6_mul_g2Row6⟩
    (by rw [natDegree_g2Row6]; decide) (by decide : 0 < 5) (by decide : 5 < 55)
    (one_ne_zero : (1 : F25) ≠ 0) (by simpa using fRow6_dvd_X_pow_5_sub_one) fRow6_dot_ne
  rw [natDegree_fRow6, natDegree_g1Row6, natDegree_g2Row6] at h
  simpa only [codeRow6_def, codeRow6Alpha_def, codeRow6Beta_def, codeRow6Beta1_def,
    codeRow6Beta2_def] using h

/-- Refutation of the claimed `[119, 114, 3]_25` parameters in Table 1 Row 6 of
`arXiv:2305.10404v1`. -/
theorem not_hasCodeParameters_mixedGrayCode_codeRow6_three :
    ¬ HasCodeParameters (mixedGrayCode (benchmarkMatrix F25) codeRow6) 114 3 := by
  intro h
  have h2 := hasCodeParameters_mixedGrayCode_codeRow6.2
  have h3 := h.2
  omega

/-- Exact CSS quantum parameters `[[119, 109, 2]]_25` (and `cssMinDist = 2`) for Table 1 Row 6. -/
theorem hasQuantumParameters_cssCode_codeRow6 :
    let φC := mixedGrayCode (benchmarkMatrix F25) codeRow6
    cssMinDist φC φC = 2 ∧
      HasQuantumParameters (cssCode basisF25 φC φC) basisF25
        (FiniteField.traceDualBasis 5 basisF25) 109 2 := by
  have h := hasQuantumParameters_cssCode_cyclic_skew_of_weightTwo
    (FiniteField.isTraceDualBasis_traceDualBasis 5 basisF25) two_ne_zero_F25 frobF25
    (frobF25_iterate_even (by decide)) fRow6_dvd_X_pow_55_sub_one
    (by rw [natDegree_fRow6]; decide) (by rw [natDegree_fRow6]; decide)
    fRow6_mul_reverse_dvd_X_pow_55_sub_one h1Row6_mul_g1Row6 (by rw [natDegree_g1Row6])
    h2Row6_mul_g2Row6 (by rw [natDegree_g2Row6]; decide)
    ⟨qd1Row6, skewDagger_h1Row6_mul_h1Row6.symm⟩
    ⟨qd2Row6, skewDagger_h2Row6_mul_h2Row6.symm⟩
    (by decide : 0 < 5) (by decide : 5 < 55) (one_ne_zero : (1 : F25) ≠ 0)
    (by simpa using fRow6_dvd_X_pow_5_sub_one) fRow6_dot_ne
    (by rw [natDegree_fRow6, natDegree_g1Row6, natDegree_g2Row6]; decide)
  rw [natDegree_fRow6, natDegree_g1Row6, natDegree_g2Row6] at h
  simpa only [codeRow6_def, codeRow6Alpha_def, codeRow6Beta_def, codeRow6Beta1_def,
    codeRow6Beta2_def] using h

/-- Refutation of the claimed `[[119, 109, 3]]_25` quantum parameters in Table 1 Row 6 of
`arXiv:2305.10404v1`. -/
theorem not_hasQuantumParameters_cssCode_codeRow6_three :
    let φC := mixedGrayCode (benchmarkMatrix F25) codeRow6
    ¬ HasQuantumParameters (cssCode basisF25 φC φC) basisF25
        (FiniteField.traceDualBasis 5 basisF25) 109 3 := by
  intro φC h
  have h2 := hasQuantumParameters_cssCode_codeRow6.2.2
  rw [h.2] at h2
  omega

/-- Refutation of the comparison claiming `[[119, 109, 2]]_25` improves upon `[[120, 106, 3]]_25`.
-/
theorem not_isBetterQuantumCode_row6 : ¬ IsBetterQuantumCode 119 109 2 120 106 3 := by
  rintro ⟨_, _, ⟨_, hd⟩ | ⟨hd, _⟩⟩ <;> omega

end Row6

end FieldF25Rows

/-! ### 3. Table 1 Row 7 over $\mathbb{F}_{49}$ (`(75, 36)`, line 512) -/

section Row7

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Cyclic generator polynomial $f(x) = x^3 + w x^2 + w^9 x + 6 \in \mathbb{F}_{49}[x]$
(Table 1, Row 7, line 512). -/
noncomputable def fRow7 : F49[X] :=
  Polynomial.X ^ 3 + Polynomial.C F49.w * Polynomial.X ^ 2 +
    Polynomial.C (F49.w ^ 9) * Polynomial.X + Polynomial.C 6

/-- Definitional expansion of `fRow7`. -/
theorem fRow7_def :
    fRow7 = Polynomial.X ^ 3 + Polynomial.C F49.w * Polynomial.X ^ 2 +
      Polynomial.C (F49.w ^ 9) * Polynomial.X + Polynomial.C 6 := by
  rfl

/-- First skew component generator $g_1(x) = w^{21} x^2 + 5 x + 1 \in \mathbb{F}_{49}[x;\Theta]$
(Table 1, Row 7, line 512). -/
noncomputable def g1Row7 : SkewPoly F49 frobF49.toRingHom :=
  C (F49.w ^ 21) * X ^ 2 + C 5 * X + 1

/-- Definitional expansion of `g1Row7`. -/
theorem g1Row7_def : g1Row7 = C (F49.w ^ 21) * X ^ 2 + C 5 * X + 1 := by rfl

/-- Second skew component generator $g_2(x) = w^{39} x^2 + 4 x + 1 \in \mathbb{F}_{49}[x;\Theta]$
(Table 1, Row 7, line 512). -/
noncomputable def g2Row7 : SkewPoly F49 frobF49.toRingHom :=
  C (F49.w ^ 39) * X ^ 2 + C 4 * X + 1

/-- Definitional expansion of `g2Row7`. -/
theorem g2Row7_def : g2Row7 = C (F49.w ^ 39) * X ^ 2 + C 4 * X + 1 := by rfl

/-- Degree-`22` cofactor witnessing `fRow7 ∣ X ^ 25 - C 4` in `F49[X]`. -/
noncomputable def qwt2Row7 : F49[X] :=
  polyOfCoeff 22
    fun k ↦ if k < 23 then
      match k with
      | 0 => 4 | 1 => F49.w ^ 41 | 2 => F49.w ^ 3 | 3 => F49.w ^ 33 | 4 => F49.w ^ 45
      | 5 => F49.w ^ 15 | 6 => 5 | 7 => F49.w ^ 25 | 8 => F49.w ^ 14 | 9 => F49.w ^ 15
      | 10 => F49.w ^ 44 | 11 => 1 | 12 => F49.w ^ 28 | 13 => F49.w ^ 31 | 14 => F49.w ^ 14
      | 15 => F49.w ^ 9 | 16 => 3 | 17 => F49.w ^ 15 | 18 => F49.w ^ 29 | 19 => F49.w
      | 20 => F49.w ^ 3 | 21 => F49.w ^ 25 | 22 => 1 | _ => 0
    else 0

/-- Definitional expansion of `qwt2Row7`. -/
theorem qwt2Row7_def :
    qwt2Row7 = polyOfCoeff 22
      fun k ↦ if k < 23 then
        match k with
        | 0 => 4 | 1 => F49.w ^ 41 | 2 => F49.w ^ 3 | 3 => F49.w ^ 33 | 4 => F49.w ^ 45
        | 5 => F49.w ^ 15 | 6 => 5 | 7 => F49.w ^ 25 | 8 => F49.w ^ 14 | 9 => F49.w ^ 15
        | 10 => F49.w ^ 44 | 11 => 1 | 12 => F49.w ^ 28 | 13 => F49.w ^ 31 | 14 => F49.w ^ 14
        | 15 => F49.w ^ 9 | 16 => 3 | 17 => F49.w ^ 15 | 18 => F49.w ^ 29 | 19 => F49.w
        | 20 => F49.w ^ 3 | 21 => F49.w ^ 25 | 22 => 1 | _ => 0
      else 0 := by
  rfl

/-- Left cofactor $h_1(x)$ satisfying $h_1(x) g_1(x) = x^{36} - 1$ for Row 7. -/
noncomputable def h1Row7 : SkewPoly F49 frobF49.toRingHom :=
  skewPolyOfCoeff frobF49.toRingHom 34
    fun k ↦ if k < 35 then
      match k % 12 with
      | 0 => 6 | 1 => 5 | 2 => F49.w ^ 47 | 3 => 4 | 4 => F49.w ^ 13 | 5 => 4
      | 6 => F49.w ^ 46 | 7 => 3 | 8 => F49.w ^ 20 | 9 => 5 | 10 => F49.w ^ 27 | _ => 0
    else 0

/-- Definitional expansion of `h1Row7`. -/
theorem h1Row7_def :
    h1Row7 = skewPolyOfCoeff frobF49.toRingHom 34
      fun k ↦ if k < 35 then
        match k % 12 with
        | 0 => 6 | 1 => 5 | 2 => F49.w ^ 47 | 3 => 4 | 4 => F49.w ^ 13 | 5 => 4
        | 6 => F49.w ^ 46 | 7 => 3 | 8 => F49.w ^ 20 | 9 => 5 | 10 => F49.w ^ 27 | _ => 0
      else 0 := by
  rfl

/-- Left quotient $q_1^\dagger(x)$ satisfying $h_1^\dagger(x) h_1(x) = q_1^\dagger(x)(x^{36} - 1)$
for Row 7. -/
noncomputable def qd1Row7 : SkewPoly F49 frobF49.toRingHom :=
  skewPolyOfCoeff frobF49.toRingHom 32
    fun k ↦ if k < 33 then
      match k % 12 with
      | 0 => F49.w ^ 27 | 1 => F49.w ^ 37 | 2 => F49.w ^ 45 | 3 => F49.w ^ 19
      | 5 => F49.w ^ 13 | 6 => F49.w ^ 21 | 7 => F49.w ^ 43 | 8 => F49.w ^ 3 | _ => 0
    else 0

/-- Definitional expansion of `qd1Row7`. -/
theorem qd1Row7_def :
    qd1Row7 = skewPolyOfCoeff frobF49.toRingHom 32
      fun k ↦ if k < 33 then
        match k % 12 with
        | 0 => F49.w ^ 27 | 1 => F49.w ^ 37 | 2 => F49.w ^ 45 | 3 => F49.w ^ 19
        | 5 => F49.w ^ 13 | 6 => F49.w ^ 21 | 7 => F49.w ^ 43 | 8 => F49.w ^ 3 | _ => 0
      else 0 := by
  rfl

/-- Left cofactor $h_2(x)$ satisfying $h_2(x) g_2(x) = x^{36} - 1$ for Row 7. -/
noncomputable def h2Row7 : SkewPoly F49 frobF49.toRingHom :=
  skewPolyOfCoeff frobF49.toRingHom 34
    fun k ↦ if k < 35 then
      match k % 12 with
      | 0 => 6 | 1 => 4 | 2 => F49.w ^ 44 | 3 => 6 | 4 => F49.w ^ 38 | 5 => 6
      | 6 => F49.w ^ 11 | 7 => 1 | 8 => F49.w ^ 29 | 9 => 4 | 10 => F49.w ^ 9 | _ => 0
    else 0

/-- Definitional expansion of `h2Row7`. -/
theorem h2Row7_def :
    h2Row7 = skewPolyOfCoeff frobF49.toRingHom 34
      fun k ↦ if k < 35 then
        match k % 12 with
        | 0 => 6 | 1 => 4 | 2 => F49.w ^ 44 | 3 => 6 | 4 => F49.w ^ 38 | 5 => 6
        | 6 => F49.w ^ 11 | 7 => 1 | 8 => F49.w ^ 29 | 9 => 4 | 10 => F49.w ^ 9 | _ => 0
      else 0 := by
  rfl

/-- Left quotient $q_2^\dagger(x)$ satisfying $h_2^\dagger(x) h_2(x) = q_2^\dagger(x)(x^{36} - 1)$
for Row 7. -/
noncomputable def qd2Row7 : SkewPoly F49 frobF49.toRingHom :=
  skewPolyOfCoeff frobF49.toRingHom 32
    fun k ↦ if k < 33 then
      match k % 12 with
      | 0 => F49.w ^ 9 | 1 => F49.w ^ 6 | 2 => F49.w ^ 30 | 3 => F49.w ^ 42
      | 5 => F49.w ^ 30 | 6 => F49.w ^ 6 | 7 => F49.w ^ 18 | 8 => F49.w ^ 33 | _ => 0
    else 0

/-- Definitional expansion of `qd2Row7`. -/
theorem qd2Row7_def :
    qd2Row7 = skewPolyOfCoeff frobF49.toRingHom 32
      fun k ↦ if k < 33 then
        match k % 12 with
        | 0 => F49.w ^ 9 | 1 => F49.w ^ 6 | 2 => F49.w ^ 30 | 3 => F49.w ^ 42
        | 5 => F49.w ^ 30 | 6 => F49.w ^ 6 | 7 => F49.w ^ 18 | 8 => F49.w ^ 33 | _ => 0
      else 0 := by
  rfl

private def fRow7Norm (k : ℕ) : F49 :=
  if k < 4 then match k with | 3 => 1 | 2 => ⟨0, 1⟩ | 1 => ⟨0, 3⟩ | 0 => 6 | _ => 0 else 0

private def g1Row7Norm (k : ℕ) : F49 :=
  if k < 3 then match k with | 2 => ⟨2, 2⟩ | 1 => 5 | 0 => 1 | _ => 0 else 0

private def g2Row7Norm (k : ℕ) : F49 :=
  if k < 3 then match k with | 2 => ⟨4, 3⟩ | 1 => 4 | 0 => 1 | _ => 0 else 0

private def qwt2Row7Norm (k : ℕ) : F49 :=
  if k < 23 then
    match k with
    | 0 => 4 | 1 => ⟨0, 5⟩ | 2 => ⟨4, 5⟩ | 3 => ⟨0, 4⟩ | 4 => ⟨5, 5⟩ | 5 => ⟨3, 4⟩
    | 6 => 5 | 7 => ⟨0, 6⟩ | 8 => ⟨5, 6⟩ | 9 => ⟨3, 4⟩ | 10 => ⟨2, 3⟩ | 11 => 1
    | 12 => ⟨1, 5⟩ | 13 => ⟨6, 1⟩ | 14 => ⟨5, 6⟩ | 15 => ⟨0, 3⟩ | 16 => 3
    | 17 => ⟨3, 4⟩ | 18 => ⟨6, 6⟩ | 19 => ⟨0, 1⟩ | 20 => ⟨4, 5⟩ | 21 => ⟨0, 6⟩
    | 22 => 1 | _ => 0
  else 0

private def h1Row7Norm (k : ℕ) : F49 :=
  if k < 35 then
    match k % 12 with
    | 0 => 6 | 1 => 5 | 2 => ⟨5, 2⟩ | 3 => 4 | 4 => ⟨3, 3⟩ | 5 => 4
    | 6 => ⟨6, 3⟩ | 7 => 3 | 8 => ⟨5, 4⟩ | 9 => 5 | 10 => ⟨3, 2⟩ | _ => 0
  else 0

private def qd1Row7Norm (k : ℕ) : F49 :=
  if k < 33 then
    match k % 12 with
    | 0 => ⟨3, 2⟩ | 1 => ⟨4, 4⟩ | 2 => ⟨5, 5⟩ | 3 => ⟨1, 3⟩
    | 5 => ⟨3, 3⟩ | 6 => ⟨2, 2⟩ | 7 => ⟨6, 4⟩ | 8 => ⟨4, 5⟩ | _ => 0
  else 0

private def h2Row7Norm (k : ℕ) : F49 :=
  if k < 35 then
    match k % 12 with
    | 0 => 6 | 1 => 4 | 2 => ⟨2, 3⟩ | 3 => 6 | 4 => ⟨2, 1⟩ | 5 => 6
    | 6 => ⟨5, 1⟩ | 7 => 1 | 8 => ⟨6, 6⟩ | 9 => 4 | 10 => ⟨0, 3⟩ | _ => 0
  else 0

private def qd2Row7Norm (k : ℕ) : F49 :=
  if k < 33 then
    match k % 12 with
    | 0 => ⟨0, 3⟩ | 1 => ⟨4, 2⟩ | 2 => ⟨3, 5⟩ | 3 => ⟨6, 5⟩
    | 5 => ⟨3, 5⟩ | 6 => ⟨4, 2⟩ | 7 => ⟨1, 2⟩ | 8 => ⟨0, 4⟩ | _ => 0
  else 0

private lemma fRow7_eq_sum : fRow7 = polyOfCoeff 3 fRow7Norm := by
  rw [polyOfCoeff_three, fRow7_def, f49_w9, f49_w_eq]
  simp only [fRow7Norm, Nat.reduceLT, ↓reduceIte, map_one, one_mul, map_ofNat]

private lemma g1Row7_eq_sum : g1Row7 = skewPolyOfCoeff frobF49.toRingHom 2 g1Row7Norm := by
  rw [skewPolyOfCoeff_two, g1Row7_def, f49_w21]
  simp only [g1Row7Norm, Nat.reduceLT, ↓reduceIte, C_one]

private lemma g2Row7_eq_sum : g2Row7 = skewPolyOfCoeff frobF49.toRingHom 2 g2Row7Norm := by
  rw [skewPolyOfCoeff_two, g2Row7_def, f49_w39]
  simp only [g2Row7Norm, Nat.reduceLT, ↓reduceIte, C_one]

private lemma qwt2Row7_eq_sum : qwt2Row7 = polyOfCoeff 22 qwt2Row7Norm := by
  rw [qwt2Row7_def, f49_w45, f49_w44, f49_w41, f49_w33, f49_w31, f49_w29, f49_w28, f49_w25,
    f49_w15, f49_w14, f49_w9, f49_w3, f49_w_eq]
  rfl

private lemma h1Row7_eq_sum : h1Row7 = skewPolyOfCoeff frobF49.toRingHom 34 h1Row7Norm := by
  rw [h1Row7_def, f49_w47, f49_w46, f49_w27, f49_w20, f49_w13]; rfl

private lemma qd1Row7_eq_sum : qd1Row7 = skewPolyOfCoeff frobF49.toRingHom 32 qd1Row7Norm := by
  rw [qd1Row7_def, f49_w45, f49_w43, f49_w37, f49_w27, f49_w21, f49_w19, f49_w13, f49_w3]; rfl

private lemma h2Row7_eq_sum : h2Row7 = skewPolyOfCoeff frobF49.toRingHom 34 h2Row7Norm := by
  rw [h2Row7_def, f49_w44, f49_w38, f49_w29, f49_w11, f49_w9]; rfl

private lemma qd2Row7_eq_sum : qd2Row7 = skewPolyOfCoeff frobF49.toRingHom 32 qd2Row7Norm := by
  rw [qd2Row7_def, f49_w42, f49_w33, f49_w30, f49_w18, f49_w9, f49_w6]; rfl

/-- Exact degree `3` for `fRow7`. -/
theorem natDegree_fRow7 : fRow7.natDegree = 3 :=
  natDegree_polyOfCoeff_eq fRow7_eq_sum
    (fun k hk ↦ by simp [fRow7Norm, show ¬ k < 4 by omega]) (by decide)

/-- Exact degree `2` for `g1Row7`. -/
theorem natDegree_g1Row7 : g1Row7.natDegree = 2 :=
  natDegree_skewPolyOfCoeff_eq g1Row7_eq_sum
    (fun k hk ↦ by simp [g1Row7Norm, show ¬ k < 3 by omega]) (by decide)

/-- Exact degree `2` for `g2Row7`. -/
theorem natDegree_g2Row7 : g2Row7.natDegree = 2 :=
  natDegree_skewPolyOfCoeff_eq g2Row7_eq_sum
    (fun k hk ↦ by simp [g2Row7Norm, show ¬ k < 3 by omega]) (by decide)

private lemma natDegree_h1Row7 : h1Row7.natDegree = 34 :=
  natDegree_skewPolyOfCoeff_eq h1Row7_eq_sum
    (fun k hk ↦ by simp [h1Row7Norm, show ¬ k < 35 by omega]) (by decide)

private lemma natDegree_h2Row7 : h2Row7.natDegree = 34 :=
  natDegree_skewPolyOfCoeff_eq h2Row7_eq_sum
    (fun k hk ↦ by simp [h2Row7Norm, show ¬ k < 35 by omega]) (by decide)

/-- Explicit factorization `qwt2Row7 * fRow7 = X ^ 25 - C 4` in `F49[X]`. -/
theorem qwt2Row7_mul_fRow7 : qwt2Row7 * fRow7 = Polynomial.X ^ 25 - Polynomial.C 4 :=
  commPoly_mul_eq_X_pow_sub_C (M := 25) (Dp := 22) (Dq := 3) (a := (4 : F49))
    qwt2Row7_eq_sum (fun k hk ↦ by simp [qwt2Row7Norm, show ¬ k < 23 by omega])
    fRow7_eq_sum (fun k hk ↦ by simp [fRow7Norm, show ¬ k < 4 by omega]) (by decide) (by decide)

/-- `fRow7` divides `X ^ 25 - C 4` in `F49[X]`. -/
theorem fRow7_dvd_X_pow_25_sub_four : fRow7 ∣ Polynomial.X ^ 25 - Polynomial.C 4 :=
  ⟨qwt2Row7, by rw [mul_comm, qwt2Row7_mul_fRow7]⟩

/-- `fRow7` divides `X ^ 75 - 1` in `F49[X]`. -/
theorem fRow7_dvd_X_pow_75_sub_one : fRow7 ∣ Polynomial.X ^ 75 - 1 := by
  refine dvd_trans fRow7_dvd_X_pow_25_sub_four ?_
  have hfac := X_pow_sub_four_mul_sub_two_mul_sub_one_char_seven (F := F49) 25
  rw [show 3 * 25 = 75 by decide] at hfac
  exact ⟨(Polynomial.X ^ 25 - Polynomial.C 2) * (Polynomial.X ^ 25 - 1),
    by rw [← hfac]; ring⟩

/-- `fRow7.reverse` divides `X ^ 25 - C 2` in `F49[X]`. -/
theorem fRow7_reverse_dvd_X_pow_25_sub_two :
    fRow7.reverse ∣ Polynomial.X ^ 25 - Polynomial.C 2 := by
  have hrev : qwt2Row7.reverse * fRow7.reverse =
      Polynomial.C (3 : F49) * (Polynomial.X ^ 25 - Polynomial.C 2) := by
    rw [← Polynomial.reverse_mul_of_domain, qwt2Row7_mul_fRow7]
    exact reverse_X_pow_sub_four_char_seven (F := F49) 25
  refine ⟨Polynomial.C 5 * qwt2Row7.reverse, ?_⟩
  calc Polynomial.X ^ 25 - Polynomial.C (2 : F49)
      = (Polynomial.C (5 : F49) * Polynomial.C 3) * (Polynomial.X ^ 25 - Polynomial.C 2) := by
          rw [← Polynomial.C_mul, show (5 : F49) * 3 = 1 by decide, Polynomial.C_1, one_mul]
    _ = Polynomial.C 5 * (Polynomial.C 3 * (Polynomial.X ^ 25 - Polynomial.C 2)) := by ring
    _ = Polynomial.C 5 * (qwt2Row7.reverse * fRow7.reverse) := by rw [hrev]
    _ = fRow7.reverse * (Polynomial.C 5 * qwt2Row7.reverse) := by ring

/-- Dual-containing condition `fRow7 * fRow7.reverse ∣ X ^ 75 - 1` in `F49[X]`. -/
theorem fRow7_mul_reverse_dvd_X_pow_75_sub_one :
    fRow7 * fRow7.reverse ∣ Polynomial.X ^ 75 - 1 := by
  have hdvd : fRow7 * fRow7.reverse ∣
      (Polynomial.X ^ 25 - Polynomial.C 4) * (Polynomial.X ^ 25 - Polynomial.C 2) :=
    mul_dvd_mul fRow7_dvd_X_pow_25_sub_four fRow7_reverse_dvd_X_pow_25_sub_two
  have hfac := X_pow_sub_four_mul_sub_two_mul_sub_one_char_seven (F := F49) 25
  rw [show 3 * 25 = 75 by decide] at hfac
  exact dvd_trans hdvd ⟨Polynomial.X ^ 25 - 1, hfac.symm⟩

/-- Skew factorization `h1Row7 * g1Row7 = X ^ 36 - 1` in `SkewPoly F49 frobF49.toRingHom`. -/
theorem h1Row7_mul_g1Row7 : h1Row7 * g1Row7 = OreExtension.X ^ 36 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one frobF49_iterate_mk (M := 36) (Dp := 34) (Dq := 2)
    h1Row7_eq_sum (fun k hk ↦ by simp [h1Row7Norm, show ¬ k < 35 by omega])
    g1Row7_eq_sum (fun k hk ↦ by simp [g1Row7Norm, show ¬ k < 3 by omega])
    (by decide) (by decide)

/-- Skew factorization `h2Row7 * g2Row7 = X ^ 36 - 1` in `SkewPoly F49 frobF49.toRingHom`. -/
theorem h2Row7_mul_g2Row7 : h2Row7 * g2Row7 = OreExtension.X ^ 36 - 1 :=
  skewPoly_mul_eq_X_pow_sub_one frobF49_iterate_mk (M := 36) (Dp := 34) (Dq := 2)
    h2Row7_eq_sum (fun k hk ↦ by simp [h2Row7Norm, show ¬ k < 35 by omega])
    g2Row7_eq_sum (fun k hk ↦ by simp [g2Row7Norm, show ¬ k < 3 by omega])
    (by decide) (by decide)

/-- Skew-adjoint right-divisibility for `h1Row7` modulo `X ^ 36 - 1`. -/
theorem skewDagger_h1Row7_mul_h1Row7 :
    skewDagger frobF49.toRingHom h1Row7 * h1Row7 = qd1Row7 * (OreExtension.X ^ 36 - 1) :=
  skewDagger_mul_eq_mul_X_pow_sub_one frobF49_iterate_mk (M := 36) (Dh := 34) (Dq := 32)
    h1Row7_eq_sum (fun k hk ↦ by simp [h1Row7Norm, show ¬ k < 35 by omega]) natDegree_h1Row7
    qd1Row7_eq_sum (fun k hk ↦ by simp [qd1Row7Norm, show ¬ k < 33 by omega])
    (by decide) (by decide)

/-- Skew-adjoint right-divisibility for `h2Row7` modulo `X ^ 36 - 1`. -/
theorem skewDagger_h2Row7_mul_h2Row7 :
    skewDagger frobF49.toRingHom h2Row7 * h2Row7 = qd2Row7 * (OreExtension.X ^ 36 - 1) :=
  skewDagger_mul_eq_mul_X_pow_sub_one frobF49_iterate_mk (M := 36) (Dh := 34) (Dq := 32)
    h2Row7_eq_sum (fun k hk ↦ by simp [h2Row7Norm, show ¬ k < 35 by omega]) natDegree_h2Row7
    qd2Row7_eq_sum (fun k hk ↦ by simp [qd2Row7Norm, show ¬ k < 33 by omega])
    (by decide) (by decide)

/-- Cyclic first-block code of length `75` over `F49` in Table 1 Row 7. -/
noncomputable def codeRow7Alpha : LinearCode F49 (Fin 75) :=
  TauCeti.cyclicCodeOfGenPoly 75 fRow7

/-- Definitional expansion of `codeRow7Alpha`. -/
theorem codeRow7Alpha_def : codeRow7Alpha = TauCeti.cyclicCodeOfGenPoly 75 fRow7 := by rfl

/-- First skew-cyclic component of length `36` over `F49` in Table 1 Row 7. -/
noncomputable def codeRow7Beta1 : LinearCode F49 (Fin 36) :=
  skewCyclicCodeOfGenPoly frobF49.toRingHom 36 g1Row7

/-- Definitional expansion of `codeRow7Beta1`. -/
theorem codeRow7Beta1_def :
    codeRow7Beta1 = skewCyclicCodeOfGenPoly frobF49.toRingHom 36 g1Row7 := by rfl

/-- Second skew-cyclic component of length `36` over `F49` in Table 1 Row 7. -/
noncomputable def codeRow7Beta2 : LinearCode F49 (Fin 36) :=
  skewCyclicCodeOfGenPoly frobF49.toRingHom 36 g2Row7

/-- Definitional expansion of `codeRow7Beta2`. -/
theorem codeRow7Beta2_def :
    codeRow7Beta2 = skewCyclicCodeOfGenPoly frobF49.toRingHom 36 g2Row7 := by rfl

/-- Skew-cyclic ring component of length `36` over `IdempRing F49` in Table 1 Row 7. -/
noncomputable def codeRow7Beta : LinearCode (IdempRing F49) (Fin 36) :=
  ringCodeFromComps codeRow7Beta1 codeRow7Beta2

/-- Definitional expansion of `codeRow7Beta`. -/
theorem codeRow7Beta_def : codeRow7Beta = ringCodeFromComps codeRow7Beta1 codeRow7Beta2 := by rfl

/-- The mixed `F49`-`IdempRing F49` code of length `(75, 36)` in Table 1 Row 7. -/
noncomputable def codeRow7 : MixedLinearCode F49 75 36 :=
  mixedCodeProd codeRow7Alpha codeRow7Beta

/-- Definitional expansion of `codeRow7`. -/
theorem codeRow7_def : codeRow7 = mixedCodeProd codeRow7Alpha codeRow7Beta := by rfl

private lemma fRow7_dot_ne : fRow7.coeff 25 - (4 : F49) * fRow7.coeff 0 ≠ 0 := by
  have hfc := coeff_polyOfCoeff fRow7_eq_sum
    (fun k hk ↦ by simp [fRow7Norm, show ¬ k < 4 by omega])
  rw [hfc 25, hfc 0]; decide

/-- Exact classical parameters `[147, 140, 2]_49` for the Gray image of `codeRow7`. -/
theorem hasCodeParameters_mixedGrayCode_codeRow7 :
    HasCodeParameters (mixedGrayCode (benchmarkMatrix F49) codeRow7) 140 2 := by
  have h := hasCodeParameters_mixedGrayCode_cyclic_skew_of_weightTwo
    two_ne_zero_F49 fRow7_dvd_X_pow_75_sub_one (by rw [natDegree_fRow7]; decide)
    (by rw [natDegree_fRow7]; decide) ⟨h1Row7, h1Row7_mul_g1Row7⟩
    (by rw [natDegree_g1Row7]; decide) ⟨h2Row7, h2Row7_mul_g2Row7⟩
    (by rw [natDegree_g2Row7]; decide) (by decide : 0 < 25) (by decide : 25 < 75)
    (by decide : (4 : F49) ≠ 0) fRow7_dvd_X_pow_25_sub_four fRow7_dot_ne
  rw [natDegree_fRow7, natDegree_g1Row7, natDegree_g2Row7] at h
  simpa only [codeRow7_def, codeRow7Alpha_def, codeRow7Beta_def, codeRow7Beta1_def,
    codeRow7Beta2_def] using h

/-- Refutation of the claimed `[147, 140, 3]_49` parameters in Table 1 Row 7 of
`arXiv:2305.10404v1`. -/
theorem not_hasCodeParameters_mixedGrayCode_codeRow7_three :
    ¬ HasCodeParameters (mixedGrayCode (benchmarkMatrix F49) codeRow7) 140 3 := by
  intro h
  have h2 := hasCodeParameters_mixedGrayCode_codeRow7.2
  have h3 := h.2
  omega

/-- Exact CSS quantum parameters `[[147, 133, 2]]_49` (and `cssMinDist = 2`) for Table 1 Row 7. -/
theorem hasQuantumParameters_cssCode_codeRow7 :
    let φC := mixedGrayCode (benchmarkMatrix F49) codeRow7
    cssMinDist φC φC = 2 ∧
      HasQuantumParameters (cssCode basisF49 φC φC) basisF49
        (FiniteField.traceDualBasis 7 basisF49) 133 2 := by
  have h := hasQuantumParameters_cssCode_cyclic_skew_of_weightTwo
    (FiniteField.isTraceDualBasis_traceDualBasis 7 basisF49) two_ne_zero_F49 frobF49
    (frobF49_iterate_even (by decide)) fRow7_dvd_X_pow_75_sub_one
    (by rw [natDegree_fRow7]; decide) (by rw [natDegree_fRow7]; decide)
    fRow7_mul_reverse_dvd_X_pow_75_sub_one h1Row7_mul_g1Row7 (by rw [natDegree_g1Row7]; decide)
    h2Row7_mul_g2Row7 (by rw [natDegree_g2Row7]; decide)
    ⟨qd1Row7, skewDagger_h1Row7_mul_h1Row7.symm⟩
    ⟨qd2Row7, skewDagger_h2Row7_mul_h2Row7.symm⟩
    (by decide : 0 < 25) (by decide : 25 < 75) (by decide : (4 : F49) ≠ 0)
    fRow7_dvd_X_pow_25_sub_four fRow7_dot_ne
    (by rw [natDegree_fRow7, natDegree_g1Row7, natDegree_g2Row7]; decide)
  rw [natDegree_fRow7, natDegree_g1Row7, natDegree_g2Row7] at h
  simpa only [codeRow7_def, codeRow7Alpha_def, codeRow7Beta_def, codeRow7Beta1_def,
    codeRow7Beta2_def] using h

/-- Refutation of the claimed `[[147, 133, 3]]_49` quantum parameters in Table 1 Row 7 of
`arXiv:2305.10404v1`. -/
theorem not_hasQuantumParameters_cssCode_codeRow7_three :
    let φC := mixedGrayCode (benchmarkMatrix F49) codeRow7
    ¬ HasQuantumParameters (cssCode basisF49 φC φC) basisF49
        (FiniteField.traceDualBasis 7 basisF49) 133 3 := by
  intro φC h
  have h2 := hasQuantumParameters_cssCode_codeRow7.2.2
  rw [h.2] at h2
  omega

/-- Refutation of the comparison claiming `[[147, 133, 2]]_49` improves upon `[[144, 126, 3]]_49`.
-/
theorem not_isBetterQuantumCode_row7 : ¬ IsBetterQuantumCode 147 133 2 144 126 3 := by
  rintro ⟨_, _, ⟨_, hd⟩ | ⟨hd, _⟩⟩ <;> omega

end Row7

end Papers.arxiv_2305_10404
