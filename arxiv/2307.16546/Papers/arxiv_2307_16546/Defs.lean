module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Siegele, Martin Pfurner, "An
   Overconstrained Vertical Darboux Mechanism", arXiv:2307.16546 (v1),
   https://arxiv.org/abs/2307.16546v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.DarbouxMotion
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Shared Definitions and APIs for the Overconstrained 4RC Vertical Darboux Mechanism

This module defines the dual quaternion polynomials, linkage factors, cylindrical closure
elements, and assembly-mode closure predicates from Sections 2–4 of Johannes Siegele and Martin
Pfurner, *An Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`), under standard
Lean axioms, together with coordinate and evaluation APIs so downstream modules never unfold
unexposed definitions.

## Main declarations

* `Papers.arxiv_2307_16546.dqMk`, `Papers.arxiv_2307_16546.dq_ext`: dual quaternion builder
  in `ℍ[ℝ[ε]]` with extensionality and coordinate API.
* `Papers.arxiv_2307_16546.P4Poly`, `Papers.arxiv_2307_16546.QPoly`,
  `Papers.arxiv_2307_16546.QPaperPoly`: repeated right factor `P₄` and degree-3 Darboux
  quotient `Q` (plus the literal printed formula `QPaperPoly`).
* `Papers.arxiv_2307_16546.y1Coeff`, `Papers.arxiv_2307_16546.y2Coeff`,
  `Papers.arxiv_2307_16546.P3Poly`, `Papers.arxiv_2307_16546.TPoly`: third revolute factor
  `P₃` and quadratic circular translation `T`.
* `Papers.arxiv_2307_16546.P2GenericPoly`, `Papers.arxiv_2307_16546.P1GenericPoly`,
  `Papers.arxiv_2307_16546.P2SpecialPoly`, `Papers.arxiv_2307_16546.P1SpecialPoly`:
  generic and special revolute factor pairs `(P₁, P₂)` splitting `T`.
* `Papers.arxiv_2307_16546.cJointElem`, `Papers.arxiv_2307_16546.chainEval`,
  `Papers.arxiv_2307_16546.couplerEval`, `Papers.arxiv_2307_16546.FirstClosureCondition`,
  `Papers.arxiv_2307_16546.SecondClosureCondition`: 4RC kinematic chain and closure predicates.

## Source correspondence

* `4rc.tex` (`arXiv:2307.16546v1`):
  * Lines 269–290: `P4Poly`, `QPoly`, `QPaperPoly`, `y1Coeff`, `y2Coeff`, `P3Poly`, `TPoly`.
  * Lines 295–319: `z3Generic`, `P2GenericPoly`, `P1GenericPoly`, `z1Special`, `z2Special`,
    `z1SpecialPaper`, `z2SpecialPaper`, `P2SpecialPoly`, `P1SpecialPoly`.
  * Lines 336–351, 434–441: `cJointElem`, `couplerEval`, `chainEval`, `FirstClosureCondition`,
    `SecondClosureCondition`.

## Formalization notes

* `4rc.tex:274`: `QPaperPoly` keeps the printed `- 2t(q₂ t + q₁) j` term for counterexamples,
  whereas `QPoly` carries the algebraically consistent `+ 2t(q₂ t - q₁) j` term.
* `4rc.tex:313,317,461`: `z1Special`/`z2Special` negate the `z` parameter relative to
  `z1SpecialPaper`/`z2SpecialPaper` (`4rc.tex:313`) so that the printed formulas for `P₁`
  (`4rc.tex:317`) and `s` (`4rc.tex:461`) hold simultaneously.
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion PaperLib.Quaternion

/-! ### 1. Dual quaternion constructor and evaluation helpers -/

/-- Construct an element of `ℍ[ℝ[ε]]` from primal coordinates `(p₀, p₁, p₂, p₃)` and dual
coordinates `(d₀, d₁, d₂, d₃)`. -/
def dqMk (p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃ : ℝ) : ℍ[ℝ[ε]] :=
  ⟨⟨p₀, d₀⟩, ⟨p₁, d₁⟩, ⟨p₂, d₂⟩, ⟨p₃, d₃⟩⟩

/-- Explicit definition of `dqMk`. -/
theorem dqMk_def (p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃ : ℝ) :
    dqMk p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃ = ⟨⟨p₀, d₀⟩, ⟨p₁, d₁⟩, ⟨p₂, d₂⟩, ⟨p₃, d₃⟩⟩ := by
  simp only [dqMk]

@[simp, grind =] theorem fst_dualNumberEquiv_dqMk (p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃ : ℝ) :
    (Quaternion.dualNumberEquiv (dqMk p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃)).fst = ⟨p₀, p₁, p₂, p₃⟩ := by
  simp only [dqMk_def]; rfl

@[simp, grind =] theorem snd_dualNumberEquiv_dqMk (p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃ : ℝ) :
    (Quaternion.dualNumberEquiv (dqMk p₀ p₁ p₂ p₃ d₀ d₁ d₂ d₃)).snd = ⟨d₀, d₁, d₂, d₃⟩ := by
  simp only [dqMk_def]; rfl

/-- Primal quaternion component of `algebraMap ℝ ℍ[ℝ[ε]] r`. -/
theorem fst_dualNumberEquiv_algebraMap_real (r : ℝ) :
    (Quaternion.dualNumberEquiv (algebraMap ℝ ℍ[ℝ[ε]] r)).fst = (r : ℍ[ℝ]) := by
  rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.fst_smul,
    TrivSqZeroExt.fst_one, Algebra.smul_def, mul_one]
  rfl

/-- Dual quaternion component of `algebraMap ℝ ℍ[ℝ[ε]] r`. -/
theorem snd_dualNumberEquiv_algebraMap_real (r : ℝ) :
    (Quaternion.dualNumberEquiv (algebraMap ℝ ℍ[ℝ[ε]] r)).snd = 0 := by
  rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.snd_smul,
    TrivSqZeroExt.snd_one, smul_zero]

/-- Embedding of `r : ℝ` into `ℍ[ℝ[ε]]` expressed via `dqMk`. -/
theorem algebraMap_real_eq_dqMk (r : ℝ) :
    algebraMap ℝ ℍ[ℝ[ε]] r = dqMk r 0 0 0 0 0 0 0 := by
  apply Quaternion.dualNumberEquiv.injective
  apply TrivSqZeroExt.ext
  · rw [fst_dualNumberEquiv_algebraMap_real, fst_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp
  · rw [snd_dualNumberEquiv_algebraMap_real, snd_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp

/-- Equality criterion in `ℍ[ℝ[ε]]` via primal and dual quaternion components. -/
theorem dq_ext {x y : ℍ[ℝ[ε]]}
    (hp : (Quaternion.dualNumberEquiv x).fst = (Quaternion.dualNumberEquiv y).fst)
    (hd : (Quaternion.dualNumberEquiv x).snd = (Quaternion.dualNumberEquiv y).snd) : x = y :=
  Quaternion.dualNumberEquiv.injective (TrivSqZeroExt.ext hp hd)

/-- Explicit dual-quaternion value of `verticalDarbouxPoly b c` at `t : ℝ`. -/
theorem evalPoly_verticalDarbouxPoly (b c t : ℝ) :
    evalPoly (verticalDarbouxPoly b c) t =
      dqMk (t * (t ^ 2 + 1)) 0 0 (-(t ^ 2 + 1)) (-b * t + c) 0 0 (-b * t ^ 2 + c * t) := by
  have ham : algebraMap ℝ ℍ[ℝ[ε]] t = dqMk t 0 0 0 0 0 0 0 := algebraMap_real_eq_dqMk t
  have hq1 : (⟨0, 0, 0, (⟨0, -b⟩ : ℝ[ε])⟩ : ℍ[ℝ[ε]]) = dqMk 0 0 0 0 0 0 0 (-b) := by
    apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp
  have hq2 : (⟨0, 0, 0, (⟨0, c⟩ : ℝ[ε])⟩ : ℍ[ℝ[ε]]) = dqMk 0 0 0 0 0 0 0 c := by
    apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp
  have hq3 : (⟨0, 0, 0, 1⟩ : ℍ[ℝ[ε]]) = dqMk 0 0 0 1 0 0 0 0 := by
    apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp
  rw [verticalDarbouxPoly_def, hq1, hq2, hq3]
  simp only [evalPoly_mul, evalPoly_add, evalPoly_pow, evalPoly_X, evalPoly_one, evalPoly_sub,
    evalPoly_C, ham]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp [sq] <;> ring

/-! ### 2. Factorization polynomials from Section 3.1 -/

/-- Repeated right linear factor `P₄(t) = t - k - ε(q₁ i + q₂ j)`. -/
noncomputable def P4Poly (q₁ q₂ : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  Polynomial.X - Polynomial.C (dqMk 0 0 0 1 0 q₁ q₂ 0)

/-- Explicit definition of `P4Poly`. -/
theorem P4Poly_def (q₁ q₂ : ℝ) :
    P4Poly q₁ q₂ = Polynomial.X - Polynomial.C (dqMk 0 0 0 1 0 q₁ q₂ 0) := by
  simp only [P4Poly]

@[simp, grind =] theorem primalPoly_P4Poly (q₁ q₂ : ℝ) :
    primalPoly (P4Poly q₁ q₂) = Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
  rw [P4Poly_def]; simp

@[simp, grind =] theorem dualPoly_P4Poly (q₁ q₂ : ℝ) :
    dualPoly (P4Poly q₁ q₂) = -Polynomial.C (⟨0, q₁, q₂, 0⟩ : ℍ[ℝ]) := by
  rw [P4Poly_def]; simp

@[simp, grind =] theorem evalPoly_P4Poly (q₁ q₂ t : ℝ) :
    evalPoly (P4Poly q₁ q₂) t = dqMk t 0 0 (-1) 0 (-q₁) (-q₂) 0 := by
  rw [P4Poly_def, evalPoly_sub, evalPoly_X, evalPoly_C, algebraMap_real_eq_dqMk]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

/-- Degree bound for `P4Poly`. -/
theorem degree_P4Poly_le (q₁ q₂ : ℝ) : (P4Poly q₁ q₂).degree ≤ 1 := by
  rw [P4Poly_def]
  exact Polynomial.degree_sub_le _ _ |>.trans
    (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))

/-- Degree-3 Darboux quotient `Q` with dual `j`-component `+ 2t(q₂ t - q₁) j`. -/
noncomputable def QPoly (b c q₁ q₂ : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  (Polynomial.X ^ 2 + 1) * (Polynomial.X + Polynomial.C (dqMk 0 0 0 1 0 0 0 0)) +
    Polynomial.C (dqMk 0 0 0 0 (-c) 0 0 0) +
    Polynomial.C (dqMk 0 0 0 0 b (2 * q₂) (-2 * q₁) c) * Polynomial.X +
    Polynomial.C (dqMk 0 0 0 0 0 (2 * q₁) (2 * q₂) (-b)) * Polynomial.X ^ 2

/-- Explicit definition of `QPoly`. -/
theorem QPoly_def (b c q₁ q₂ : ℝ) :
    QPoly b c q₁ q₂ =
      (Polynomial.X ^ 2 + 1) * (Polynomial.X + Polynomial.C (dqMk 0 0 0 1 0 0 0 0)) +
        Polynomial.C (dqMk 0 0 0 0 (-c) 0 0 0) +
        Polynomial.C (dqMk 0 0 0 0 b (2 * q₂) (-2 * q₁) c) * Polynomial.X +
        Polynomial.C (dqMk 0 0 0 0 0 (2 * q₁) (2 * q₂) (-b)) * Polynomial.X ^ 2 := by
  simp only [QPoly]

@[simp, grind =] theorem primalPoly_QPoly (b c q₁ q₂ : ℝ) :
    primalPoly (QPoly b c q₁ q₂) =
      (Polynomial.X ^ 2 + 1) * (Polynomial.X + Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) := by
  rw [QPoly_def]
  simp only [sq]
  apply poly_quat_ext <;> simp

@[simp, grind =] theorem dualPoly_QPoly (b c q₁ q₂ : ℝ) :
    dualPoly (QPoly b c q₁ q₂) =
      Polynomial.C (⟨-c, 0, 0, 0⟩ : ℍ[ℝ]) +
        Polynomial.C (⟨b, 2 * q₂, -2 * q₁, c⟩ : ℍ[ℝ]) * Polynomial.X +
        Polynomial.C (⟨0, 2 * q₁, 2 * q₂, -b⟩ : ℍ[ℝ]) * Polynomial.X ^ 2 := by
  rw [QPoly_def]
  simp only [sq]
  apply poly_quat_ext <;> simp

@[simp, grind =] theorem evalPoly_QPoly (b c q₁ q₂ t : ℝ) :
    evalPoly (QPoly b c q₁ q₂) t =
      dqMk (t * (t ^ 2 + 1)) 0 0 (t ^ 2 + 1) (b * t - c)
        (2 * t * (q₁ * t + q₂)) (2 * t * (q₂ * t - q₁)) (-t * (b * t - c)) := by
  rw [QPoly_def]
  simp only [evalPoly_add, evalPoly_mul, evalPoly_pow, evalPoly_X, evalPoly_one, evalPoly_C,
    algebraMap_real_eq_dqMk]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp [sq] <;> ring

/-- Literal printed expression for the degree-3 quotient `Q` with `- 2t(q₂ t + q₁) j`, retained
solely to witness the sign discrepancy when `q₂ ≠ 0`. -/
noncomputable def QPaperPoly (b c q₁ q₂ : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  (Polynomial.X ^ 2 + 1) * (Polynomial.X + Polynomial.C (dqMk 0 0 0 1 0 0 0 0)) +
    Polynomial.C (dqMk 0 0 0 0 (-c) 0 0 0) +
    Polynomial.C (dqMk 0 0 0 0 b (2 * q₂) (-2 * q₁) c) * Polynomial.X +
    Polynomial.C (dqMk 0 0 0 0 0 (2 * q₁) (-2 * q₂) (-b)) * Polynomial.X ^ 2

/-- Explicit definition of `QPaperPoly`. -/
theorem QPaperPoly_def (b c q₁ q₂ : ℝ) :
    QPaperPoly b c q₁ q₂ =
      (Polynomial.X ^ 2 + 1) * (Polynomial.X + Polynomial.C (dqMk 0 0 0 1 0 0 0 0)) +
        Polynomial.C (dqMk 0 0 0 0 (-c) 0 0 0) +
        Polynomial.C (dqMk 0 0 0 0 b (2 * q₂) (-2 * q₁) c) * Polynomial.X +
        Polynomial.C (dqMk 0 0 0 0 0 (2 * q₁) (-2 * q₂) (-b)) * Polynomial.X ^ 2 := by
  simp only [QPaperPoly]

@[simp, grind =] theorem evalPoly_QPaperPoly (b c q₁ q₂ t : ℝ) :
    evalPoly (QPaperPoly b c q₁ q₂) t =
      dqMk (t * (t ^ 2 + 1)) 0 0 (t ^ 2 + 1) (b * t - c)
        (2 * t * (q₁ * t + q₂)) (-2 * t * (q₂ * t + q₁)) (-t * (b * t - c)) := by
  rw [QPaperPoly_def]
  simp only [evalPoly_add, evalPoly_mul, evalPoly_pow, evalPoly_X, evalPoly_one, evalPoly_C,
    algebraMap_real_eq_dqMk]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp [sq] <;> ring

/-- Coordinate `y₁` of `P₃` ensuring circularity of `T = Q / P₃`. -/
noncomputable def y1Coeff (b c q₁ q₂ : ℝ) : ℝ :=
  (b ^ 2 * q₁ - 2 * b * c * q₂ - c ^ 2 * q₁ + 4 * q₁ ^ 3 + 4 * q₁ * q₂ ^ 2) /
    (4 * (q₁ ^ 2 + q₂ ^ 2))

/-- Explicit definition of `y1Coeff`. -/
theorem y1Coeff_def (b c q₁ q₂ : ℝ) :
    y1Coeff b c q₁ q₂ =
      (b ^ 2 * q₁ - 2 * b * c * q₂ - c ^ 2 * q₁ + 4 * q₁ ^ 3 + 4 * q₁ * q₂ ^ 2) /
        (4 * (q₁ ^ 2 + q₂ ^ 2)) := by
  simp only [y1Coeff]

/-- Coordinate `y₂` of `P₃` ensuring circularity of `T = Q / P₃`. -/
noncomputable def y2Coeff (b c q₁ q₂ : ℝ) : ℝ :=
  (b ^ 2 * q₂ + 2 * b * c * q₁ - c ^ 2 * q₂ + 4 * q₁ ^ 2 * q₂ + 4 * q₂ ^ 3) /
    (4 * (q₁ ^ 2 + q₂ ^ 2))

/-- Explicit definition of `y2Coeff`. -/
theorem y2Coeff_def (b c q₁ q₂ : ℝ) :
    y2Coeff b c q₁ q₂ =
      (b ^ 2 * q₂ + 2 * b * c * q₁ - c ^ 2 * q₂ + 4 * q₁ ^ 2 * q₂ + 4 * q₂ ^ 3) /
        (4 * (q₁ ^ 2 + q₂ ^ 2)) := by
  simp only [y2Coeff]

/-- Third revolute factor `P₃(t) = t + k + ε(y₁ i + y₂ j)`. -/
noncomputable def P3Poly (b c q₁ q₂ : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  Polynomial.X + Polynomial.C (dqMk 0 0 0 1 0 (y1Coeff b c q₁ q₂) (y2Coeff b c q₁ q₂) 0)

/-- Explicit definition of `P3Poly`. -/
theorem P3Poly_def (b c q₁ q₂ : ℝ) :
    P3Poly b c q₁ q₂ =
      Polynomial.X +
        Polynomial.C (dqMk 0 0 0 1 0 (y1Coeff b c q₁ q₂) (y2Coeff b c q₁ q₂) 0) := by
  simp only [P3Poly]

/-- Monic subtraction form `X - C h` of `P3Poly`. -/
theorem P3Poly_eq_X_sub_C (b c q₁ q₂ : ℝ) :
    P3Poly b c q₁ q₂ =
      Polynomial.X -
        Polynomial.C (dqMk 0 0 0 (-1) 0 (-y1Coeff b c q₁ q₂) (-y2Coeff b c q₁ q₂) 0) := by
  rw [P3Poly_def, ← sub_neg_eq_add, ← Polynomial.C_neg]
  congr 2
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

@[simp, grind =] theorem primalPoly_P3Poly (b c q₁ q₂ : ℝ) :
    primalPoly (P3Poly b c q₁ q₂) = Polynomial.X + Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
  rw [P3Poly_def]; simp

@[simp, grind =] theorem dualPoly_P3Poly (b c q₁ q₂ : ℝ) :
    dualPoly (P3Poly b c q₁ q₂) =
      Polynomial.C (⟨0, y1Coeff b c q₁ q₂, y2Coeff b c q₁ q₂, 0⟩ : ℍ[ℝ]) := by
  rw [P3Poly_def]; simp

@[simp, grind =] theorem evalPoly_P3Poly (b c q₁ q₂ t : ℝ) :
    evalPoly (P3Poly b c q₁ q₂) t =
      dqMk t 0 0 1 0 (y1Coeff b c q₁ q₂) (y2Coeff b c q₁ q₂) 0 := by
  rw [P3Poly_def, evalPoly_add, evalPoly_X, evalPoly_C, algebraMap_real_eq_dqMk]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

/-- Degree bound for `P3Poly`. -/
theorem degree_P3Poly_le (b c q₁ q₂ : ℝ) : (P3Poly b c q₁ q₂).degree ≤ 1 := by
  rw [P3Poly_def]
  exact Polynomial.degree_add_le _ _ |>.trans
    (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))

/-- Quadratic circular translation polynomial `T = Q / P₃`. -/
noncomputable def TPoly (b c q₁ q₂ : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  (Polynomial.X ^ 2 + 1) +
    Polynomial.C (dqMk 0 0 0 0 0 (y2Coeff b c q₁ q₂) (-y1Coeff b c q₁ q₂) c) +
    Polynomial.C
      (dqMk 0 0 0 0 0 (2 * q₁ - y1Coeff b c q₁ q₂) (2 * q₂ - y2Coeff b c q₁ q₂) (-b)) *
      Polynomial.X

/-- Explicit definition of `TPoly`. -/
theorem TPoly_def (b c q₁ q₂ : ℝ) :
    TPoly b c q₁ q₂ =
      (Polynomial.X ^ 2 + 1) +
        Polynomial.C (dqMk 0 0 0 0 0 (y2Coeff b c q₁ q₂) (-y1Coeff b c q₁ q₂) c) +
        Polynomial.C
          (dqMk 0 0 0 0 0 (2 * q₁ - y1Coeff b c q₁ q₂) (2 * q₂ - y2Coeff b c q₁ q₂) (-b)) *
          Polynomial.X := by
  simp only [TPoly]

@[simp, grind =] theorem primalPoly_TPoly (b c q₁ q₂ : ℝ) :
    primalPoly (TPoly b c q₁ q₂) = Polynomial.X ^ 2 + 1 := by
  rw [TPoly_def]
  simp only [sq]
  apply poly_quat_ext <;> simp

@[simp, grind =] theorem dualPoly_TPoly (b c q₁ q₂ : ℝ) :
    dualPoly (TPoly b c q₁ q₂) =
      Polynomial.C (⟨0, y2Coeff b c q₁ q₂, -y1Coeff b c q₁ q₂, c⟩ : ℍ[ℝ]) +
        Polynomial.C
          (⟨0, 2 * q₁ - y1Coeff b c q₁ q₂, 2 * q₂ - y2Coeff b c q₁ q₂, -b⟩ : ℍ[ℝ]) *
          Polynomial.X := by
  rw [TPoly_def]
  simp only [sq]
  apply poly_quat_ext <;> simp

@[simp, grind =] theorem evalPoly_TPoly (b c q₁ q₂ t : ℝ) :
    evalPoly (TPoly b c q₁ q₂) t =
      dqMk (t ^ 2 + 1) 0 0 0 0
        ((2 * q₁ - y1Coeff b c q₁ q₂) * t + y2Coeff b c q₁ q₂)
        ((2 * q₂ - y2Coeff b c q₁ q₂) * t - y1Coeff b c q₁ q₂)
        (-b * t + c) := by
  rw [TPoly_def]
  simp only [evalPoly_add, evalPoly_mul, evalPoly_pow, evalPoly_X, evalPoly_one, evalPoly_C,
    algebraMap_real_eq_dqMk]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp [sq] <;> ring

/-- Study-orthogonality value `z₃` for the generic second factor `P₂`. -/
noncomputable def z3Generic (b c q₁ q₂ z₁ z₂ : ℝ) : ℝ :=
  (4 * (b * q₁ - c * q₂) * z₁ + 4 * (b * q₂ + c * q₁) * z₂) /
    (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)

/-- Explicit definition of `z3Generic`. -/
theorem z3Generic_def (b c q₁ q₂ z₁ z₂ : ℝ) :
    z3Generic b c q₁ q₂ z₁ z₂ =
      (4 * (b * q₁ - c * q₂) * z₁ + 4 * (b * q₂ + c * q₁) * z₂) /
        (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) := by
  simp only [z3Generic]

/-- Second revolute factor `P₂` in the generic case `b^2 + c^2 - 4(q₁^2 + q₂^2) ≠ 0`. -/
noncomputable def P2GenericPoly (b c q₁ q₂ z₁ z₂ z₃ : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  let den := b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2
  Polynomial.X + Polynomial.C (dqMk 0 (4 * (b * q₁ - c * q₂) / den)
    (4 * (b * q₂ + c * q₁) / den) (-(b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) / den)
    0 (-z₁) (-z₂) (-z₃))

/-- Explicit definition of `P2GenericPoly`. -/
theorem P2GenericPoly_def (b c q₁ q₂ z₁ z₂ z₃ : ℝ) :
    P2GenericPoly b c q₁ q₂ z₁ z₂ z₃ =
      Polynomial.X + Polynomial.C (dqMk 0
        (4 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        (4 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        (-(b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        0 (-z₁) (-z₂) (-z₃)) := by
  simp only [P2GenericPoly]

/-- Monic subtraction form `X - C h` of `P2GenericPoly`. -/
theorem P2GenericPoly_eq_X_sub_C (b c q₁ q₂ z₁ z₂ z₃ : ℝ) :
    P2GenericPoly b c q₁ q₂ z₁ z₂ z₃ =
      Polynomial.X - Polynomial.C (dqMk 0
        (-(4 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)))
        (-(4 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)))
        (-(-(b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) /
          (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)))
        0 z₁ z₂ z₃) := by
  rw [P2GenericPoly_def, ← sub_neg_eq_add, ← Polynomial.C_neg]
  congr 2
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

@[simp, grind =] theorem evalPoly_P2GenericPoly (b c q₁ q₂ z₁ z₂ z₃ t : ℝ) :
    evalPoly (P2GenericPoly b c q₁ q₂ z₁ z₂ z₃) t =
      dqMk t
        (4 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        (4 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        (-(b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        0 (-z₁) (-z₂) (-z₃) := by
  rw [P2GenericPoly_def, evalPoly_add, evalPoly_X, evalPoly_C, algebraMap_real_eq_dqMk]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

/-- Degree bound for `P2GenericPoly`. -/
theorem degree_P2GenericPoly_le (b c q₁ q₂ z₁ z₂ z₃ : ℝ) :
    (P2GenericPoly b c q₁ q₂ z₁ z₂ z₃).degree ≤ 1 := by
  rw [P2GenericPoly_def]
  exact Polynomial.degree_add_le _ _ |>.trans
    (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))

/-- First revolute factor `P₁` in the generic case `b^2 + c^2 - 4(q₁^2 + q₂^2) ≠ 0`. -/
noncomputable def P1GenericPoly (b c q₁ q₂ z₁ z₂ : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  let den := b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2
  let d1 := (2 * q₂ * (b * c + 2 * q₁ * q₂ + 2 * z₁ * q₂) -
    q₁ * (b ^ 2 - c ^ 2 - 4 * q₁ ^ 2 - 4 * q₁ * z₁)) / (4 * q₁ ^ 2 + 4 * q₂ ^ 2)
  let d2 := -(2 * q₁ * (b * c - 2 * q₁ * q₂ - 2 * q₁ * z₂) +
    q₂ * (b ^ 2 - c ^ 2 - 4 * q₂ ^ 2 - 4 * q₂ * z₂)) / (4 * q₁ ^ 2 + 4 * q₂ ^ 2)
  let d3 := (4 * (b * q₁ - c * q₂) * z₁ + 4 * (b * q₂ + c * q₁) * z₂ -
    b * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) / (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)
  Polynomial.X + Polynomial.C (dqMk 0 (-(4 * (b * q₁ - c * q₂) / den))
    (-(4 * (b * q₂ + c * q₁) / den)) ((b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) / den)
    0 d1 d2 d3)

/-- Explicit definition of `P1GenericPoly`. -/
theorem P1GenericPoly_def (b c q₁ q₂ z₁ z₂ : ℝ) :
    P1GenericPoly b c q₁ q₂ z₁ z₂ =
      Polynomial.X + Polynomial.C (dqMk 0
        (-(4 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)))
        (-(4 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)))
        ((b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        0
        ((2 * q₂ * (b * c + 2 * q₁ * q₂ + 2 * z₁ * q₂) -
          q₁ * (b ^ 2 - c ^ 2 - 4 * q₁ ^ 2 - 4 * q₁ * z₁)) / (4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        (-(2 * q₁ * (b * c - 2 * q₁ * q₂ - 2 * q₁ * z₂) +
          q₂ * (b ^ 2 - c ^ 2 - 4 * q₂ ^ 2 - 4 * q₂ * z₂)) / (4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        ((4 * (b * q₁ - c * q₂) * z₁ + 4 * (b * q₂ + c * q₁) * z₂ -
          b * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) /
          (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2))) := by
  simp only [P1GenericPoly]

/-- Monic subtraction form `X - C h` of `P1GenericPoly`. -/
theorem P1GenericPoly_eq_X_sub_C (b c q₁ q₂ z₁ z₂ : ℝ) :
    P1GenericPoly b c q₁ q₂ z₁ z₂ =
      Polynomial.X - Polynomial.C (dqMk 0
        (4 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        (4 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        (-((b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)))
        0
        (-((2 * q₂ * (b * c + 2 * q₁ * q₂ + 2 * z₁ * q₂) -
          q₁ * (b ^ 2 - c ^ 2 - 4 * q₁ ^ 2 - 4 * q₁ * z₁)) / (4 * q₁ ^ 2 + 4 * q₂ ^ 2)))
        (-(-(2 * q₁ * (b * c - 2 * q₁ * q₂ - 2 * q₁ * z₂) +
          q₂ * (b ^ 2 - c ^ 2 - 4 * q₂ ^ 2 - 4 * q₂ * z₂)) / (4 * q₁ ^ 2 + 4 * q₂ ^ 2)))
        (-((4 * (b * q₁ - c * q₂) * z₁ + 4 * (b * q₂ + c * q₁) * z₂ -
          b * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) /
          (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)))) := by
  rw [P1GenericPoly_def, ← sub_neg_eq_add, ← Polynomial.C_neg]
  congr 2
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

@[simp, grind =] theorem evalPoly_P1GenericPoly (b c q₁ q₂ z₁ z₂ t : ℝ) :
    evalPoly (P1GenericPoly b c q₁ q₂ z₁ z₂) t =
      dqMk t
        (-(4 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)))
        (-(4 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)))
        ((b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        0
        ((2 * q₂ * (b * c + 2 * q₁ * q₂ + 2 * z₁ * q₂) -
          q₁ * (b ^ 2 - c ^ 2 - 4 * q₁ ^ 2 - 4 * q₁ * z₁)) / (4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        (-(2 * q₁ * (b * c - 2 * q₁ * q₂ - 2 * q₁ * z₂) +
          q₂ * (b ^ 2 - c ^ 2 - 4 * q₂ ^ 2 - 4 * q₂ * z₂)) / (4 * q₁ ^ 2 + 4 * q₂ ^ 2))
        ((4 * (b * q₁ - c * q₂) * z₁ + 4 * (b * q₂ + c * q₁) * z₂ -
          b * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) /
          (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) := by
  rw [P1GenericPoly_def, evalPoly_add, evalPoly_X, evalPoly_C, algebraMap_real_eq_dqMk]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

/-- Degree bound for `P1GenericPoly`. -/
theorem degree_P1GenericPoly_le (b c q₁ q₂ z₁ z₂ : ℝ) :
    (P1GenericPoly b c q₁ q₂ z₁ z₂).degree ≤ 1 := by
  rw [P1GenericPoly_def]
  exact Polynomial.degree_add_le _ _ |>.trans
    (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))

/-- Sign-consistent special-case parameter `z₁ = -z(bq₂ + cq₁)` with negated `z`. -/
def z1Special (b c q₁ q₂ z : ℝ) : ℝ := -z * (b * q₂ + c * q₁)

/-- Explicit definition of `z1Special`. -/
theorem z1Special_def (b c q₁ q₂ z : ℝ) :
    z1Special b c q₁ q₂ z = -z * (b * q₂ + c * q₁) := by
  simp only [z1Special]

/-- Sign-consistent special-case parameter `z₂ = -z(-bq₁ + cq₂)` with negated `z`. -/
def z2Special (b c q₁ q₂ z : ℝ) : ℝ := -z * (-b * q₁ + c * q₂)

/-- Explicit definition of `z2Special`. -/
theorem z2Special_def (b c q₁ q₂ z : ℝ) :
    z2Special b c q₁ q₂ z = -z * (-b * q₁ + c * q₂) := by
  simp only [z2Special]

/-- Literal printed parameter `z₁ = z(bq₂ + cq₁)`, retained to witness the sign discrepancy
in `z`. -/
def z1SpecialPaper (b c q₁ q₂ z : ℝ) : ℝ := z * (b * q₂ + c * q₁)

/-- Explicit definition of `z1SpecialPaper`. -/
theorem z1SpecialPaper_def (b c q₁ q₂ z : ℝ) :
    z1SpecialPaper b c q₁ q₂ z = z * (b * q₂ + c * q₁) := by
  simp only [z1SpecialPaper]

/-- Literal printed parameter `z₂ = z(-bq₁ + cq₂)`, retained to witness the sign discrepancy
in `z`. -/
def z2SpecialPaper (b c q₁ q₂ z : ℝ) : ℝ := z * (-b * q₁ + c * q₂)

/-- Explicit definition of `z2SpecialPaper`. -/
theorem z2SpecialPaper_def (b c q₁ q₂ z : ℝ) :
    z2SpecialPaper b c q₁ q₂ z = z * (-b * q₁ + c * q₂) := by
  simp only [z2SpecialPaper]

/-- Second revolute factor `P₂` in the special case `b^2 + c^2 - 4(q₁^2 + q₂^2) = 0`. -/
noncomputable def P2SpecialPoly (b c q₁ q₂ z₁ z₂ z₃ : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  Polynomial.X + Polynomial.C (dqMk 0
    (2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2))
    (2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2))
    0 0 (-z₁) (-z₂) (-z₃))

/-- Explicit definition of `P2SpecialPoly`. -/
theorem P2SpecialPoly_def (b c q₁ q₂ z₁ z₂ z₃ : ℝ) :
    P2SpecialPoly b c q₁ q₂ z₁ z₂ z₃ =
      Polynomial.X + Polynomial.C (dqMk 0
        (2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2))
        (2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2))
        0 0 (-z₁) (-z₂) (-z₃)) := by
  simp only [P2SpecialPoly]

/-- Monic subtraction form `X - C h` of `P2SpecialPoly`. -/
theorem P2SpecialPoly_eq_X_sub_C (b c q₁ q₂ z₁ z₂ z₃ : ℝ) :
    P2SpecialPoly b c q₁ q₂ z₁ z₂ z₃ =
      Polynomial.X - Polynomial.C (dqMk 0
        (-(2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2)))
        (-(2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2)))
        0 0 z₁ z₂ z₃) := by
  rw [P2SpecialPoly_def, ← sub_neg_eq_add, ← Polynomial.C_neg]
  congr 2
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

@[simp, grind =] theorem evalPoly_P2SpecialPoly (b c q₁ q₂ z₁ z₂ z₃ t : ℝ) :
    evalPoly (P2SpecialPoly b c q₁ q₂ z₁ z₂ z₃) t =
      dqMk t
        (2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2))
        (2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2))
        0 0 (-z₁) (-z₂) (-z₃) := by
  rw [P2SpecialPoly_def, evalPoly_add, evalPoly_X, evalPoly_C, algebraMap_real_eq_dqMk]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

/-- Degree bound for `P2SpecialPoly`. -/
theorem degree_P2SpecialPoly_le (b c q₁ q₂ z₁ z₂ z₃ : ℝ) :
    (P2SpecialPoly b c q₁ q₂ z₁ z₂ z₃).degree ≤ 1 := by
  rw [P2SpecialPoly_def]
  exact Polynomial.degree_add_le _ _ |>.trans
    (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))

/-- First revolute factor `P₁` in the special case `b^2 + c^2 - 4(q₁^2 + q₂^2) = 0`. -/
noncomputable def P1SpecialPoly (b c q₁ q₂ z z₃ : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  let den := b ^ 2 + c ^ 2
  let fac := (den * z - 2 * c) / den
  Polynomial.X + Polynomial.C (dqMk 0
    (-(2 * (b * q₁ - c * q₂) / den))
    (-(2 * (b * q₂ + c * q₁) / den))
    0 0
    (-fac * (b * q₂ + c * q₁))
    (fac * (b * q₁ - c * q₂))
    (z₃ - b))

/-- Explicit definition of `P1SpecialPoly`. -/
theorem P1SpecialPoly_def (b c q₁ q₂ z z₃ : ℝ) :
    P1SpecialPoly b c q₁ q₂ z z₃ =
      Polynomial.X + Polynomial.C (dqMk 0
        (-(2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2)))
        (-(2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2)))
        0 0
        (-(((b ^ 2 + c ^ 2) * z - 2 * c) / (b ^ 2 + c ^ 2)) * (b * q₂ + c * q₁))
        ((((b ^ 2 + c ^ 2) * z - 2 * c) / (b ^ 2 + c ^ 2)) * (b * q₁ - c * q₂))
        (z₃ - b)) := by
  simp only [P1SpecialPoly]

/-- Monic subtraction form `X - C h` of `P1SpecialPoly`. -/
theorem P1SpecialPoly_eq_X_sub_C (b c q₁ q₂ z z₃ : ℝ) :
    P1SpecialPoly b c q₁ q₂ z z₃ =
      Polynomial.X - Polynomial.C (dqMk 0
        (2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2))
        (2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2))
        0 0
        (-(-(((b ^ 2 + c ^ 2) * z - 2 * c) / (b ^ 2 + c ^ 2)) * (b * q₂ + c * q₁)))
        (-((((b ^ 2 + c ^ 2) * z - 2 * c) / (b ^ 2 + c ^ 2)) * (b * q₁ - c * q₂)))
        (-(z₃ - b))) := by
  rw [P1SpecialPoly_def, ← sub_neg_eq_add, ← Polynomial.C_neg]
  congr 2
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

@[simp, grind =] theorem evalPoly_P1SpecialPoly (b c q₁ q₂ z z₃ t : ℝ) :
    evalPoly (P1SpecialPoly b c q₁ q₂ z z₃) t =
      dqMk t
        (-(2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2)))
        (-(2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2)))
        0 0
        (-(((b ^ 2 + c ^ 2) * z - 2 * c) / (b ^ 2 + c ^ 2)) * (b * q₂ + c * q₁))
        ((((b ^ 2 + c ^ 2) * z - 2 * c) / (b ^ 2 + c ^ 2)) * (b * q₁ - c * q₂))
        (z₃ - b) := by
  rw [P1SpecialPoly_def, evalPoly_add, evalPoly_X, evalPoly_C, algebraMap_real_eq_dqMk]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

/-- Degree bound for `P1SpecialPoly`. -/
theorem degree_P1SpecialPoly_le (b c q₁ q₂ z z₃ : ℝ) :
    (P1SpecialPoly b c q₁ q₂ z z₃).degree ≤ 1 := by
  rw [P1SpecialPoly_def]
  exact Polynomial.degree_add_le _ _ |>.trans
    (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))

/-! ### 3. 4RC kinematic chain and assembly-mode closure conditions -/

/-- Dual quaternion representing the cylindrical joint `(τ - k)(1 - ε s k)`. -/
def cJointElem (τ s : ℝ) : ℍ[ℝ[ε]] :=
  dqMk τ 0 0 (-1) 0 0 0 0 * dqMk 1 0 0 0 0 0 0 (-s)

/-- Explicit definition of `cJointElem`. -/
theorem cJointElem_def (τ s : ℝ) :
    cJointElem τ s = dqMk τ 0 0 (-1) 0 0 0 0 * dqMk 1 0 0 0 0 0 0 (-s) := by
  simp only [cJointElem]

@[simp, grind =] theorem cJointElem_eq_dqMk (τ s : ℝ) :
    cJointElem τ s = dqMk τ 0 0 (-1) (-s) 0 0 (-τ * s) := by
  rw [cJointElem_def]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

/-- Open 4R coupler displacement `P₁(v₁) P₂(v₂) P₃(v₃) P₄(v₄)`. -/
noncomputable def couplerEval (P₁ P₂ P₃ P₄ : Polynomial ℍ[ℝ[ε]]) (v₁ v₂ v₃ v₄ : ℝ) : ℍ[ℝ[ε]] :=
  evalPoly P₁ v₁ * evalPoly P₂ v₂ * evalPoly P₃ v₃ * evalPoly P₄ v₄

/-- Explicit definition of `couplerEval`. -/
theorem couplerEval_def (P₁ P₂ P₃ P₄ : Polynomial ℍ[ℝ[ε]]) (v₁ v₂ v₃ v₄ : ℝ) :
    couplerEval P₁ P₂ P₃ P₄ v₁ v₂ v₃ v₄ =
      evalPoly P₁ v₁ * evalPoly P₂ v₂ * evalPoly P₃ v₃ * evalPoly P₄ v₄ := by
  simp only [couplerEval]

/-- Full closed-loop 4RC kinematic chain `P₁(v₁) P₂(v₂) P₃(v₃) P₄(v₄) (τ - k)(1 - ε s k)`. -/
noncomputable def chainEval (P₁ P₂ P₃ P₄ : Polynomial ℍ[ℝ[ε]]) (v₁ v₂ v₃ v₄ τ s : ℝ) :
    ℍ[ℝ[ε]] :=
  couplerEval P₁ P₂ P₃ P₄ v₁ v₂ v₃ v₄ * cJointElem τ s

/-- Explicit definition of `chainEval`. -/
theorem chainEval_def (P₁ P₂ P₃ P₄ : Polynomial ℍ[ℝ[ε]]) (v₁ v₂ v₃ v₄ τ s : ℝ) :
    chainEval P₁ P₂ P₃ P₄ v₁ v₂ v₃ v₄ τ s =
      couplerEval P₁ P₂ P₃ P₄ v₁ v₂ v₃ v₄ * cJointElem τ s := by
  simp only [chainEval]

/-- First assembly-mode closure condition: all coefficients of
`i, j, k, ε, εi, εj, εk` vanish, so `C` describes the identity rigid-body displacement. -/
def FirstClosureCondition (C : ℍ[ℝ[ε]]) : Prop :=
  let p := (Quaternion.dualNumberEquiv C).fst
  let d := (Quaternion.dualNumberEquiv C).snd
  p.imI = 0 ∧ p.imJ = 0 ∧ p.imK = 0 ∧ d.re = 0 ∧ d.imI = 0 ∧ d.imJ = 0 ∧ d.imK = 0

@[simp, grind =] theorem firstClosureCondition_iff (C : ℍ[ℝ[ε]]) :
    FirstClosureCondition C ↔
      (Quaternion.dualNumberEquiv C).fst.imI = 0 ∧
      (Quaternion.dualNumberEquiv C).fst.imJ = 0 ∧
      (Quaternion.dualNumberEquiv C).fst.imK = 0 ∧
      (Quaternion.dualNumberEquiv C).snd.re = 0 ∧
      (Quaternion.dualNumberEquiv C).snd.imI = 0 ∧
      (Quaternion.dualNumberEquiv C).snd.imJ = 0 ∧
      (Quaternion.dualNumberEquiv C).snd.imK = 0 := by
  simp only [FirstClosureCondition]

/-- Characterization of `FirstClosureCondition C` as `C` being a real scalar in `ℍ[ℝ[ε]]`. -/
theorem firstClosureCondition_iff_exists_algebraMap (C : ℍ[ℝ[ε]]) :
    FirstClosureCondition C ↔ ∃ r : ℝ, C = algebraMap ℝ ℍ[ℝ[ε]] r := by
  rw [firstClosureCondition_iff]
  constructor
  · rintro ⟨hi, hj, hk, hdr, hdi, hdj, hdk⟩
    refine ⟨(Quaternion.dualNumberEquiv C).fst.re, ?_⟩
    rw [algebraMap_real_eq_dqMk]
    apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp [hi, hj, hk, hdr, hdi, hdj, hdk]
  · rintro ⟨r, rfl⟩
    rw [algebraMap_real_eq_dqMk]
    simp

/-- Second assembly-mode closure condition: the coefficients of
`1, k, ε, εi, εj, εk` vanish and `(b q₁ - c q₂) cᵢ + (b q₂ + c q₁) cⱼ = 0`. -/
def SecondClosureCondition (b c q₁ q₂ : ℝ) (C : ℍ[ℝ[ε]]) : Prop :=
  let p := (Quaternion.dualNumberEquiv C).fst
  let d := (Quaternion.dualNumberEquiv C).snd
  p.re = 0 ∧ (b * q₁ - c * q₂) * p.imI + (b * q₂ + c * q₁) * p.imJ = 0 ∧ p.imK = 0 ∧
    d.re = 0 ∧ d.imI = 0 ∧ d.imJ = 0 ∧ d.imK = 0

@[simp, grind =] theorem secondClosureCondition_iff (b c q₁ q₂ : ℝ) (C : ℍ[ℝ[ε]]) :
    SecondClosureCondition b c q₁ q₂ C ↔
      (Quaternion.dualNumberEquiv C).fst.re = 0 ∧
      (b * q₁ - c * q₂) * (Quaternion.dualNumberEquiv C).fst.imI +
        (b * q₂ + c * q₁) * (Quaternion.dualNumberEquiv C).fst.imJ = 0 ∧
      (Quaternion.dualNumberEquiv C).fst.imK = 0 ∧
      (Quaternion.dualNumberEquiv C).snd.re = 0 ∧
      (Quaternion.dualNumberEquiv C).snd.imI = 0 ∧
      (Quaternion.dualNumberEquiv C).snd.imJ = 0 ∧
      (Quaternion.dualNumberEquiv C).snd.imK = 0 := by
  simp only [SecondClosureCondition]

end Papers.arxiv_2307_16546
