module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Korablev, "Homologically trivial
   part of the Turaev-Viro invariant order 7", arXiv:2310.05802,
   https://arxiv.org/abs/2310.05802v1, DOI: https://doi.org/10.33048/semi.2022.19.058. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LowDimTopology.QuantumInvariant.TuraevViro.RacahWigner
public import PaperLib.LowDimTopology.QuantumInvariant.TuraevViro.SixJSystem
public import Papers.arxiv_2310_05802.OrderSevenSymbols

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Order-4 $\gamma$-Invariant ($TH_4 = TV_{7,0}$)

This module formalizes Section 4 of Philipp G. Korablev,
*Homologically trivial part of the Turaev -- Viro invariant order 7* (`arXiv:2310.05802v1`), proving
that Korablev's order-4 $\gamma$-invariant defines a genuine Turaev--Viro type $6j$-system
(`IsTuraevViroSystem`) on `Fin 3` (and its homologically trivial zero-extension on `Fin 6`) for
every root $\gamma$ of $\mathcal{T}(x) = x^3 - 2x^2 - x + 1$ over any field `K` and any square
roots `sγ ^ 2 = γ`, `sγ1 ^ 2 = γ - 1`, and identifying it with `tv70TableSixJAlg`,
`evenRacahSixJAlg 7`, and `racahSixJ 7 (turaevViroRoot 7)`.

## Main declarations

* `Papers.arxiv_2310_05802.gammaWeight`, `Papers.arxiv_2310_05802.gammaOrbitVal`,
  `Papers.arxiv_2310_05802.gammaSixJ`, `Papers.arxiv_2310_05802.gammaSixJC`: colour weights
  and 17-orbit $6j$-symbols of the order-4 $\gamma$-invariant $TH_4$ in arbitrary fields and in
  `ℂ` (`realComplexSqrt`).
* `Papers.arxiv_2310_05802.isTetrahedrallySymmetric_gammaSixJ`,
  `Papers.arxiv_2310_05802.isBiedenharnElliott_gammaSixJ`,
  `Papers.arxiv_2310_05802.isTuraevViroSystem_gammaSixJ`,
  `Papers.arxiv_2310_05802.isTuraevViroSystem_homologicallyTrivial_gammaSixJ`:
  full `IsTuraevViroSystem` verification for the $\gamma$-invariant on `Fin 3` and `Fin 6`
  over any field `K` (`Theorem:GammaInvariant`).
* `Papers.arxiv_2310_05802.isTuraevViroSystem_gammaSixJC_of_root`,
  `Papers.arxiv_2310_05802.isTuraevViroSystem_gammaSixJC_gammaRoot1`,
  `Papers.arxiv_2310_05802.isTuraevViroSystem_gammaSixJC_gammaRoot2`,
  `Papers.arxiv_2310_05802.isTuraevViroSystem_gammaSixJC_gammaRoot3`: non-degenerate real/complex
  instantiations at all three roots $\gamma_1, \gamma_2, \gamma_3$ of $\mathcal{T}(x)$.
* `Papers.arxiv_2310_05802.tv70TableSixJAlg_eq_gammaSixJ`,
  `Papers.arxiv_2310_05802.evenRacahSixJAlg_seven_eq_gammaSixJ`,
  `Papers.arxiv_2310_05802.racahSixJ_seven_turaevViroRoot_eq_gammaSixJC`,
  `Papers.arxiv_2310_05802.isTuraevViroSystem_evenSixJ_racahSixJ_seven`,
  `Papers.arxiv_2310_05802.isTuraevViroSystem_homologicallyTrivial_racahSixJ_seven`: exact
  coincidence of `gammaSixJ` with $TV_{7,0}$ (over arbitrary fields, all 12 complex non-$\pm 1$
  14th roots of unity, and `turaevViroRoot 7`).

## Source correspondence

* Section 4 (`lines 285–351`, ): `gammaWeight`, `gammaOrbitVal`,
  `gammaSixJ`, `gammaSixJC`, `isBiedenharnElliott_gammaSixJ`, `isTuraevViroSystem_gammaSixJ`,
  `isTuraevViroSystem_homologicallyTrivial_gammaSixJ`, `tv70TableSixJAlg_eq_gammaSixJ`,
  `racahSixJ_seven_turaevViroRoot_eq_gammaSixJC`.

## Formalization Notes

See `README.md#formalization-notes` for square-root branch sensitivity in the proof of
 (`lines 322, 328, 332, 344`) and proof arithmetic typos
(`lines 324, 326, 330, 350`).
-/

public section

open scoped BigOperators
open PaperLib.TuraevViro Polynomial TauCeti

namespace Papers.arxiv_2310_05802

private lemma sixTupleOf_eq_iff {C : Type*} {a b c d e f a' b' c' d' e' f' : C} :
    sixTupleOf a b c d e f = sixTupleOf a' b' c' d' e' f' ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' :=
  ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
      by simpa using congrFun h 2, by simpa using congrFun h 3,
      by simpa using congrFun h 4, by simpa using congrFun h 5⟩,
    fun ⟨ha, hb, hc, hd, he, hf⟩ ↦ by subst ha hb hc hd he hf; rfl⟩

/-! ### 1. Colour weights and 17-orbit $6j$-symbol table for the $\gamma$-invariant $TH_4$ -/

section GammaDefinitions

/-- Colour weights `w'_0 = 1`, `w'_1 = γ`, `w'_2 = γ / (γ - 1)` for the order-4 $\gamma$-invariant
`TH_4` over any field `K`. -/
def gammaWeight {K : Type*} [Field K] (γ : K) : Fin 3 → K := ![1, γ, γ / (γ - 1)]

/-- Unfolding identity for `gammaWeight`. -/
theorem gammaWeight_def {K : Type*} [Field K] (γ : K) :
    gammaWeight γ = ![1, γ, γ / (γ - 1)] := by rfl

@[simp, grind =] theorem gammaWeight_zero {K : Type*} [Field K] (γ : K) :
    gammaWeight γ 0 = 1 := by rfl
@[simp, grind =] theorem gammaWeight_one {K : Type*} [Field K] (γ : K) :
    gammaWeight γ 1 = γ := by rfl
@[simp, grind =] theorem gammaWeight_two {K : Type*} [Field K] (γ : K) :
    gammaWeight γ 2 = γ / (γ - 1) := by rfl

/-- Explicit 17-orbit table lookup for the $\gamma$-invariant `TH_4` on `Equiv.Perm (Fin 4)`
orbit minima `x : Fin 6 → Fin 3`, parametrized by `(γ, sγ, sγ1)` (`sγ^2 = γ`, `sγ1^2 = γ - 1`). -/
def gammaOrbitVal {K : Type*} [Field K] (γ sγ sγ1 : K) (x : Fin 6 → Fin 3) : K :=
  if x = sixTupleOf 0 0 0 0 0 0 then 1
  else if x = sixTupleOf 0 0 0 1 1 1 then -1 / sγ
  else if x = sixTupleOf 0 0 0 2 2 2 then sγ1 / sγ
  else if x = sixTupleOf 0 1 1 0 1 1 then 1 / γ
  else if x = sixTupleOf 0 1 1 1 1 1 then 1 / γ
  else if x = sixTupleOf 0 1 1 1 2 2 then -sγ1 / γ
  else if x = sixTupleOf 0 1 1 2 1 1 then 1 / γ
  else if x = sixTupleOf 0 1 1 2 2 2 then -sγ1 / γ
  else if x = sixTupleOf 0 2 2 0 2 2 then (γ - 1) / γ
  else if x = sixTupleOf 0 2 2 1 2 2 then (γ - 1) / γ
  else if x = sixTupleOf 1 1 1 1 1 1 then 1 / γ ^ 3
  else if x = sixTupleOf 1 1 1 1 1 2 then -1 / (γ * (γ - 1))
  else if x = sixTupleOf 1 1 1 1 2 2 then -1 / (γ * sγ)
  else if x = sixTupleOf 1 1 1 2 2 2 then (γ - 1) / (γ * sγ)
  else if x = sixTupleOf 1 1 2 1 1 2 then 1 / γ ^ 2
  else if x = sixTupleOf 1 1 2 1 2 2 then 1 / γ
  else if x = sixTupleOf 1 2 2 1 2 2 then -(γ - 1) / γ ^ 2
  else 0

/-- Unfolding identity for `gammaOrbitVal`. -/
theorem gammaOrbitVal_def {K : Type*} [Field K] (γ sγ sγ1 : K) (x : Fin 6 → Fin 3) :
    gammaOrbitVal γ sγ sγ1 x =
      (if x = sixTupleOf 0 0 0 0 0 0 then 1
      else if x = sixTupleOf 0 0 0 1 1 1 then -1 / sγ
      else if x = sixTupleOf 0 0 0 2 2 2 then sγ1 / sγ
      else if x = sixTupleOf 0 1 1 0 1 1 then 1 / γ
      else if x = sixTupleOf 0 1 1 1 1 1 then 1 / γ
      else if x = sixTupleOf 0 1 1 1 2 2 then -sγ1 / γ
      else if x = sixTupleOf 0 1 1 2 1 1 then 1 / γ
      else if x = sixTupleOf 0 1 1 2 2 2 then -sγ1 / γ
      else if x = sixTupleOf 0 2 2 0 2 2 then (γ - 1) / γ
      else if x = sixTupleOf 0 2 2 1 2 2 then (γ - 1) / γ
      else if x = sixTupleOf 1 1 1 1 1 1 then 1 / γ ^ 3
      else if x = sixTupleOf 1 1 1 1 1 2 then -1 / (γ * (γ - 1))
      else if x = sixTupleOf 1 1 1 1 2 2 then -1 / (γ * sγ)
      else if x = sixTupleOf 1 1 1 2 2 2 then (γ - 1) / (γ * sγ)
      else if x = sixTupleOf 1 1 2 1 1 2 then 1 / γ ^ 2
      else if x = sixTupleOf 1 1 2 1 2 2 then 1 / γ
      else if x = sixTupleOf 1 2 2 1 2 2 then -(γ - 1) / γ ^ 2
      else 0) := by rfl

/-- Tetrahedrally symmetric $6j$-symbols of the order-4 $\gamma$-invariant `TH_4` over `K`,
defined via `tetrahedralOrbitMin` and `gammaOrbitVal`. -/
noncomputable def gammaSixJ {K : Type*} [Field K] (γ sγ sγ1 : K)
    (a b c d e f : Fin 3) : K :=
  gammaOrbitVal γ sγ sγ1 (tetrahedralOrbitMin (sixTupleOf a b c d e f))

/-- Unfolding identity for `gammaSixJ`. -/
theorem gammaSixJ_def {K : Type*} [Field K] (γ sγ sγ1 : K) (a b c d e f : Fin 3) :
    gammaSixJ γ sγ sγ1 a b c d e f =
      gammaOrbitVal γ sγ sγ1 (tetrahedralOrbitMin (sixTupleOf a b c d e f)) := by rfl

/-- `gammaSixJ` is tetrahedrally symmetric under `Equiv.Perm (Fin 4)`. -/
theorem isTetrahedrallySymmetric_gammaSixJ {K : Type*} [Field K] (γ sγ sγ1 : K) :
    IsTetrahedrallySymmetric (gammaSixJ γ sγ sγ1) :=
  isTetrahedrallySymmetric_of_orbitMin (gammaOrbitVal γ sγ sγ1)

/-- Canonical complex single-radical $\gamma$-invariant $6j$-symbols at a real root `γ : ℝ`,
evaluating square roots via `realComplexSqrt γ` and `realComplexSqrt (γ - 1)`. -/
noncomputable def gammaSixJC (γ : ℝ) (a b c d e f : Fin 3) : ℂ :=
  gammaSixJ (γ : ℂ) (realComplexSqrt γ) (realComplexSqrt (γ - 1)) a b c d e f

/-- Unfolding identity for `gammaSixJC`. -/
theorem gammaSixJC_def (γ : ℝ) (a b c d e f : Fin 3) :
    gammaSixJC γ a b c d e f =
      gammaSixJ (γ : ℂ) (realComplexSqrt γ) (realComplexSqrt (γ - 1)) a b c d e f := by rfl

/-- `gammaSixJC` is tetrahedrally symmetric under `Equiv.Perm (Fin 4)`. -/
theorem isTetrahedrallySymmetric_gammaSixJC (γ : ℝ) :
    IsTetrahedrallySymmetric (gammaSixJC γ) :=
  isTetrahedrallySymmetric_gammaSixJ _ _ _

private lemma gammaOrbitVal_eq_zero_of_not {K : Type*} [Field K] (γ sγ sγ1 : K)
    {m : Fin 6 → Fin 3} (hm : ¬ IsSevenEvenOrbitRep m) : gammaOrbitVal γ sγ sγ1 m = 0 := by
  rw [isSevenEvenOrbitRep_def] at hm; simp only [not_or] at hm
  rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  simp [gammaOrbitVal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

/-- Outside the 17 admissible even-colour orbits, `gammaSixJ` vanishes identically. -/
theorem gammaSixJ_eq_zero_of_not {K : Type*} [Field K] (γ sγ sγ1 : K)
    {a b c d e f : Fin 3}
    (h : ¬ IsAdmissibleTetrahedron 7 (2 * a.1) (2 * b.1) (2 * c.1)
      (2 * d.1) (2 * e.1) (2 * f.1)) :
    gammaSixJ γ sγ sγ1 a b c d e f = 0 := by
  rw [isAdmissibleTetrahedron_two_mul_fin3_iff] at h
  exact gammaOrbitVal_eq_zero_of_not γ sγ sγ1 h

section GammaEval

variable {K : Type*} [Field K] (γ sγ sγ1 : K)

private lemma gammaSixJ_rep {a b c d e f : Fin 3}
    (h : IsSevenEvenOrbitRep (sixTupleOf a b c d e f)) :
    gammaSixJ γ sγ sγ1 a b c d e f = gammaOrbitVal γ sγ sγ1 (sixTupleOf a b c d e f) := by
  rw [gammaSixJ_def, tetrahedralOrbitMin_eq_self_of_isSevenEvenOrbitRep h]

@[simp, grind =] theorem gammaSixJ_000_000 : gammaSixJ γ sγ sγ1 0 0 0 0 0 0 = 1 := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]; simp
@[simp, grind =] theorem gammaSixJ_000_111 : gammaSixJ γ sγ sγ1 0 0 0 1 1 1 = -1 / sγ := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_000_222 : gammaSixJ γ sγ sγ1 0 0 0 2 2 2 = sγ1 / sγ := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_011_011 : gammaSixJ γ sγ sγ1 0 1 1 0 1 1 = 1 / γ := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_011_111 : gammaSixJ γ sγ sγ1 0 1 1 1 1 1 = 1 / γ := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_011_122 : gammaSixJ γ sγ sγ1 0 1 1 1 2 2 = -sγ1 / γ := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_011_211 : gammaSixJ γ sγ sγ1 0 1 1 2 1 1 = 1 / γ := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_011_222 : gammaSixJ γ sγ sγ1 0 1 1 2 2 2 = -sγ1 / γ := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_022_022 : gammaSixJ γ sγ sγ1 0 2 2 0 2 2 = (γ - 1) / γ := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_022_122 : gammaSixJ γ sγ sγ1 0 2 2 1 2 2 = (γ - 1) / γ := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_111_111 : gammaSixJ γ sγ sγ1 1 1 1 1 1 1 = 1 / γ ^ 3 := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_111_112 :
    gammaSixJ γ sγ sγ1 1 1 1 1 1 2 = -1 / (γ * (γ - 1)) := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_111_122 :
    gammaSixJ γ sγ sγ1 1 1 1 1 2 2 = -1 / (γ * sγ) := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_111_222 :
    gammaSixJ γ sγ sγ1 1 1 1 2 2 2 = (γ - 1) / (γ * sγ) := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_112_112 : gammaSixJ γ sγ sγ1 1 1 2 1 1 2 = 1 / γ ^ 2 := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_112_122 : gammaSixJ γ sγ sγ1 1 1 2 1 2 2 = 1 / γ := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]
@[simp, grind =] theorem gammaSixJ_122_122 :
    gammaSixJ γ sγ sγ1 1 2 2 1 2 2 = -(γ - 1) / γ ^ 2 := by
  rw [gammaSixJ_rep γ sγ sγ1 (by simp [isSevenEvenOrbitRep_def]), gammaOrbitVal_def]
  simp [sixTupleOf_eq_iff]

end GammaEval

end GammaDefinitions

/-! ### 2. Biedenharn--Elliott equations for the $\gamma$-invariant (`Theorem:GammaInvariant`) -/

section GammaBiedenharnElliott

private structure G3 where
  p0 : ℕ
  n0 : ℕ
  p1 : ℕ
  n1 : ℕ
  p2 : ℕ
  n2 : ℕ

private def zeroG3 : G3 := ⟨0, 0, 0, 0, 0, 0⟩

private def isZeroG3 (x : G3) : Bool :=
  x.p0 == x.n0 && x.p1 == x.n1 && x.p2 == x.n2

private def eqG3 (x y : G3) : Bool :=
  x.p0 + y.n0 == x.n0 + y.p0 && x.p1 + y.n1 == x.n1 + y.p1 && x.p2 + y.n2 == x.n2 + y.p2

private def addG3 (x y : G3) : G3 :=
  ⟨x.p0 + y.p0, x.n0 + y.n0, x.p1 + y.p1, x.n1 + y.n1, x.p2 + y.p2, x.n2 + y.n2⟩

private def mulG3 (x y : G3) : G3 :=
  if isZeroG3 x || isZeroG3 y then zeroG3
  else
    let r0p := x.p0 * y.p0 + x.n0 * y.n0
    let r0n := x.p0 * y.n0 + x.n0 * y.p0
    let r1p := x.p0 * y.p1 + x.n0 * y.n1 + x.p1 * y.p0 + x.n1 * y.n0
    let r1n := x.p0 * y.n1 + x.n0 * y.p1 + x.p1 * y.n0 + x.n1 * y.p0
    let r2p := x.p0 * y.p2 + x.n0 * y.n2 + x.p1 * y.p1 + x.n1 * y.n1 + x.p2 * y.p0 + x.n2 * y.n0
    let r2n := x.p0 * y.n2 + x.n0 * y.p2 + x.p1 * y.n1 + x.n1 * y.p1 + x.p2 * y.n0 + x.n2 * y.p0
    let r3p := x.p1 * y.p2 + x.n1 * y.n2 + x.p2 * y.p1 + x.n2 * y.n1
    let r3n := x.p1 * y.n2 + x.n1 * y.p2 + x.p2 * y.n1 + x.n2 * y.p1
    let r4p := x.p2 * y.p2 + x.n2 * y.n2
    let r4n := x.p2 * y.n2 + x.n2 * y.p2
    ⟨r0p + r3n + 2 * r4n, r0n + r3p + 2 * r4p, r1p + r3p + r4p, r1n + r3n + r4n,
      r2p + 2 * r3p + 5 * r4p, r2n + 2 * r3n + 5 * r4n⟩

private def evalG3 {K : Type*} [Field K] (γ : K) (x : G3) : K :=
  ((x.p0 : K) - x.n0) + ((x.p1 : K) - x.n1) * γ + ((x.p2 : K) - x.n2) * γ ^ 2

private lemma evalG3_zero {K : Type*} [Field K] (γ : K) : evalG3 γ zeroG3 = 0 := by
  simp [evalG3, zeroG3]

private lemma evalG3_eq_zero_of_isZeroG3 {K : Type*} [Field K] (γ : K) {x : G3}
    (h : isZeroG3 x = true) : evalG3 γ x = 0 := by
  simp only [isZeroG3, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨h0, h1⟩, h2⟩
  simp [evalG3, h0, h1, h2]

private lemma evalG3_eq_of_eqG3 {K : Type*} [Field K] (γ : K) {x y : G3}
    (h : eqG3 x y = true) : evalG3 γ x = evalG3 γ y := by
  simp only [eqG3, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨h0, h1⟩, h2⟩
  have c0 : ((x.p0 + y.n0 : ℕ) : K) = ((x.n0 + y.p0 : ℕ) : K) := congrArg Nat.cast h0
  have c1 : ((x.p1 + y.n1 : ℕ) : K) = ((x.n1 + y.p1 : ℕ) : K) := congrArg Nat.cast h1
  have c2 : ((x.p2 + y.n2 : ℕ) : K) = ((x.n2 + y.p2 : ℕ) : K) := congrArg Nat.cast h2
  simp only [Nat.cast_add] at c0 c1 c2
  simp only [evalG3]
  linear_combination c0 + γ * c1 + γ ^ 2 * c2

private lemma evalG3_add {K : Type*} [Field K] (γ : K) (x y : G3) :
    evalG3 γ (addG3 x y) = evalG3 γ x + evalG3 γ y := by
  simp only [evalG3, addG3, Nat.cast_add]; ring

private lemma evalG3_mul {K : Type*} [Field K] {γ : K} (hγ : aeval γ korablevPoly = 0)
    (x y : G3) : evalG3 γ (mulG3 x y) = evalG3 γ x * evalG3 γ y := by
  rw [aeval_korablevPoly] at hγ
  by_cases hzx : isZeroG3 x = true
  · simp only [mulG3, hzx, Bool.true_or, ↓reduceIte, evalG3_zero]
    rw [evalG3_eq_zero_of_isZeroG3 γ hzx, zero_mul]
  · by_cases hzy : isZeroG3 y = true
    · simp only [mulG3, hzx, hzy, Bool.or_true, ↓reduceIte, evalG3_zero]
      rw [evalG3_eq_zero_of_isZeroG3 γ hzy, mul_zero]
    · rw [Bool.not_eq_true] at hzx hzy
      simp only [mulG3, hzx, hzy, Bool.or_self, Bool.false_eq_true, ↓reduceIte, evalG3,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination
        -((((x.p1 : K) - x.n1) * ((y.p2 : K) - y.n2) +
            ((x.p2 : K) - x.n2) * ((y.p1 : K) - y.n1)) +
            (((x.p2 : K) - x.n2) * ((y.p2 : K) - y.n2)) * (γ + 2)) * hγ

private structure GammaElem where
  a00 : G3
  a10 : G3
  a01 : G3
  a11 : G3

private def zeroGB : GammaElem := ⟨zeroG3, zeroG3, zeroG3, zeroG3⟩

private def isZeroGB (x : GammaElem) : Bool :=
  isZeroG3 x.a00 && isZeroG3 x.a10 && isZeroG3 x.a01 && isZeroG3 x.a11

private def eqGB (x y : GammaElem) : Bool :=
  eqG3 x.a00 y.a00 && eqG3 x.a10 y.a10 && eqG3 x.a01 y.a01 && eqG3 x.a11 y.a11

private def addGB (x y : GammaElem) : GammaElem :=
  ⟨addG3 x.a00 y.a00, addG3 x.a10 y.a10, addG3 x.a01 y.a01, addG3 x.a11 y.a11⟩

private def mulGB (x y : GammaElem) : GammaElem :=
  if isZeroGB x || isZeroGB y then zeroGB
  else
    let g3 : G3 := ⟨0, 0, 1, 0, 0, 0⟩
    let gm1 : G3 := ⟨0, 1, 1, 0, 0, 0⟩
    let r00 := addG3 (addG3 (mulG3 x.a00 y.a00) (mulG3 g3 (mulG3 x.a10 y.a10)))
      (addG3 (mulG3 gm1 (mulG3 x.a01 y.a01)) (mulG3 g3 (mulG3 gm1 (mulG3 x.a11 y.a11))))
    let r10 := addG3 (addG3 (mulG3 x.a00 y.a10) (mulG3 x.a10 y.a00))
      (mulG3 gm1 (addG3 (mulG3 x.a01 y.a11) (mulG3 x.a11 y.a01)))
    let r01 := addG3 (addG3 (mulG3 x.a00 y.a01) (mulG3 x.a01 y.a00))
      (mulG3 g3 (addG3 (mulG3 x.a10 y.a11) (mulG3 x.a11 y.a10)))
    let r11 := addG3 (addG3 (mulG3 x.a00 y.a11) (mulG3 x.a11 y.a00))
      (addG3 (mulG3 x.a10 y.a01) (mulG3 x.a01 y.a10))
    ⟨r00, r10, r01, r11⟩

private def evalGB {K : Type*} [Field K] (γ sγ sγ1 : K) (x : GammaElem) : K :=
  evalG3 γ x.a00 + evalG3 γ x.a10 * sγ + evalG3 γ x.a01 * sγ1 + evalG3 γ x.a11 * (sγ * sγ1)

private lemma evalGB_zero {K : Type*} [Field K] (γ sγ sγ1 : K) :
    evalGB γ sγ sγ1 zeroGB = 0 := by
  simp [evalGB, zeroGB, evalG3_zero]

private lemma evalGB_eq_zero_of_isZeroGB {K : Type*} [Field K] (γ sγ sγ1 : K) {x : GammaElem}
    (h : isZeroGB x = true) : evalGB γ sγ sγ1 x = 0 := by
  simp only [isZeroGB, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h00, h10⟩, h01⟩, h11⟩
  simp [evalGB, evalG3_eq_zero_of_isZeroG3 γ h00, evalG3_eq_zero_of_isZeroG3 γ h10,
    evalG3_eq_zero_of_isZeroG3 γ h01, evalG3_eq_zero_of_isZeroG3 γ h11]

private lemma evalGB_eq_of_eqGB {K : Type*} [Field K] (γ sγ sγ1 : K) {x y : GammaElem}
    (h : eqGB x y = true) : evalGB γ sγ sγ1 x = evalGB γ sγ sγ1 y := by
  simp only [eqGB, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h00, h10⟩, h01⟩, h11⟩
  simp only [evalGB, evalG3_eq_of_eqG3 γ h00, evalG3_eq_of_eqG3 γ h10,
    evalG3_eq_of_eqG3 γ h01, evalG3_eq_of_eqG3 γ h11]

private lemma evalGB_add {K : Type*} [Field K] (γ sγ sγ1 : K) (x y : GammaElem) :
    evalGB γ sγ sγ1 (addGB x y) = evalGB γ sγ sγ1 x + evalGB γ sγ sγ1 y := by
  simp only [evalGB, addGB, evalG3_add]; ring

private lemma evalGB_mul {K : Type*} [Field K] {γ sγ sγ1 : K}
    (hγ : aeval γ korablevPoly = 0) (hsγ : sγ ^ 2 = γ) (hsγ1 : sγ1 ^ 2 = γ - 1)
    (x y : GammaElem) :
    evalGB γ sγ sγ1 (mulGB x y) = evalGB γ sγ sγ1 x * evalGB γ sγ sγ1 y := by
  by_cases hzx : isZeroGB x = true
  · simp only [mulGB, hzx, Bool.true_or, ↓reduceIte, evalGB_zero]
    rw [evalGB_eq_zero_of_isZeroGB γ sγ sγ1 hzx, zero_mul]
  · by_cases hzy : isZeroGB y = true
    · simp only [mulGB, hzx, hzy, Bool.or_true, ↓reduceIte, evalGB_zero]
      rw [evalGB_eq_zero_of_isZeroGB γ sγ sγ1 hzy, mul_zero]
    · have hg3 : evalG3 γ ⟨0, 0, 1, 0, 0, 0⟩ = γ := by simp [evalG3]
      have hgm1 : evalG3 γ ⟨0, 1, 1, 0, 0, 0⟩ = γ - 1 := by simp [evalG3]; ring
      rw [Bool.not_eq_true] at hzx hzy
      simp only [mulGB, hzx, hzy, Bool.or_self, Bool.false_eq_true, ↓reduceIte, evalGB,
        evalG3_add, evalG3_mul hγ, hg3, hgm1]
      ring_nf; rw [hsγ, hsγ1]; ring

private def gammaWeightGB : Fin 3 → GammaElem
  | 0 => ⟨⟨1, 0, 0, 0, 0, 0⟩, zeroG3, zeroG3, zeroG3⟩
  | 1 => ⟨⟨0, 0, 1, 0, 0, 0⟩, zeroG3, zeroG3, zeroG3⟩
  | 2 => ⟨⟨0, 1, 0, 1, 1, 0⟩, zeroG3, zeroG3, zeroG3⟩

private lemma evalGB_gammaWeightGB {K : Type*} [Field K] {γ sγ sγ1 : K}
    (hγ : aeval γ korablevPoly = 0) (z : Fin 3) :
    evalGB γ sγ sγ1 (gammaWeightGB z) = gammaWeight γ z := by
  have hsub := sub_one_ne_zero_of_aeval_korablevPoly_eq_zero hγ
  have hpoly := hγ; rw [aeval_korablevPoly] at hpoly
  have hfin3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases hfin3 z with rfl | rfl | rfl
  · simp [gammaWeightGB, evalGB, evalG3, zeroG3]
  · simp [gammaWeightGB, evalGB, evalG3, zeroG3]
  · simp only [gammaWeightGB, gammaWeight_two, evalGB, evalG3, zeroG3, Nat.cast_zero,
      Nat.cast_one, sub_self, zero_mul, sub_zero, add_zero, one_mul]
    rw [eq_div_iff hsub]; linear_combination hpoly

private def adm3Fin3 (a b c : Fin 3) : Bool :=
  c.1.ble (a.1 + b.1) && a.1.ble (b.1 + c.1) && b.1.ble (c.1 + a.1) &&
    (a.1 + b.1 + c.1 + 2).ble 7

private lemma adm3Fin3_eq_true_iff (a b c : Fin 3) :
    adm3Fin3 a b c = true ↔ IsAdmissibleTriple 7 (2 * a.1) (2 * b.1) (2 * c.1) := by
  simp only [adm3Fin3, Bool.and_eq_true, Nat.ble_eq, isAdmissibleTriple_two_mul_iff, and_assoc]

private def pairCodeFin3 (x y : Fin 3) : ℕ := min x.1 y.1 * 3 + max x.1 y.1

private lemma pairCodeFin3_symm (x y : Fin 3) : pairCodeFin3 x y = pairCodeFin3 y x := by
  simp only [pairCodeFin3, min_comm, max_comm]

private def sort3Nat (x y z : ℕ) : ℕ × ℕ × ℕ :=
  let (x, y) := if x ≤ y then (x, y) else (y, x)
  let (y, z) := if y ≤ z then (y, z) else (z, y)
  if x ≤ y then (x, y, z) else (y, x, z)

private lemma sort3Nat_swap23 (x y z : ℕ) : sort3Nat x z y = sort3Nat x y z := by
  dsimp only [sort3Nat]; split_ifs <;> simp_all <;> omega

private lemma sort3Nat_swap13 (x y z : ℕ) : sort3Nat z y x = sort3Nat x y z := by
  dsimp only [sort3Nat]; split_ifs <;> simp_all <;> omega

private def gammaSixJFast (a b c d e f : Fin 3) : GammaElem :=
  if adm3Fin3 a b c && adm3Fin3 c d e && adm3Fin3 e f a && adm3Fin3 b d f then
    let z : G3 := zeroG3
    let invG : G3 := ⟨1, 0, 2, 0, 0, 1⟩
    let negInvG : G3 := ⟨0, 1, 0, 2, 1, 0⟩
    let invG2 : G3 := ⟨3, 0, 1, 0, 0, 1⟩
    match sort3Nat (pairCodeFin3 a d) (pairCodeFin3 b e) (pairCodeFin3 c f) with
    | (0, 0, 0) => ⟨⟨1, 0, 0, 0, 0, 0⟩, z, z, z⟩
    | (1, 1, 1) => ⟨z, negInvG, z, z⟩
    | (2, 2, 2) => ⟨z, z, z, invG⟩
    | (0, 4, 4) => ⟨invG, z, z, z⟩
    | (1, 4, 4) => ⟨invG, z, z, z⟩
    | (1, 5, 5) => ⟨z, z, negInvG, z⟩
    | (2, 4, 4) => ⟨invG, z, z, z⟩
    | (2, 5, 5) => ⟨z, z, negInvG, z⟩
    | (0, 8, 8) => ⟨⟨0, 0, 0, 2, 1, 0⟩, z, z, z⟩
    | (1, 8, 8) => ⟨⟨0, 0, 0, 2, 1, 0⟩, z, z, z⟩
    | (4, 4, 4) => ⟨⟨4, 0, 5, 0, 0, 3⟩, z, z, z⟩
    | (4, 4, 5) => ⟨⟨3, 0, 3, 0, 0, 2⟩, z, z, z⟩
    | (4, 5, 5) => ⟨z, ⟨0, 3, 0, 1, 1, 0⟩, z, z⟩
    | (5, 5, 5) => ⟨z, ⟨0, 2, 1, 0, 0, 0⟩, z, z⟩
    | (4, 4, 8) => ⟨invG2, z, z, z⟩
    | (4, 5, 8) => ⟨invG, z, z, z⟩
    | (4, 8, 8) => ⟨⟨2, 0, 0, 1, 0, 0⟩, z, z, z⟩
    | _ => zeroGB
  else zeroGB

private lemma adm6_eq_iff (a b c d e f : Fin 3) :
    (adm3Fin3 a b c && adm3Fin3 c d e && adm3Fin3 e f a && adm3Fin3 b d f) = true ↔
      IsAdmissibleTetrahedron 7 (2 * a.1) (2 * b.1) (2 * c.1)
        (2 * d.1) (2 * e.1) (2 * f.1) := by
  simp only [Bool.and_eq_true, adm3Fin3_eq_true_iff, isAdmissibleTetrahedron_def]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

private lemma isTetrahedrallySymmetric_gammaSixJFast :
    IsTetrahedrallySymmetric gammaSixJFast := by
  refine isTetrahedrallySymmetric_iff.mpr ⟨fun a b c d e f ↦ ?_, fun a b c d e f ↦ ?_,
    fun a b c d e f ↦ ?_⟩
  · have hadm : (adm3Fin3 a c b && adm3Fin3 b d f && adm3Fin3 f e a && adm3Fin3 c d e) =
        (adm3Fin3 a b c && adm3Fin3 c d e && adm3Fin3 e f a && adm3Fin3 b d f) :=
      Bool.eq_iff_iff.mpr (by
        simp only [adm6_eq_iff]
        exact isAdmissibleTetrahedron_swap23_iff)
    simp only [gammaSixJFast, hadm, sort3Nat_swap23]
  · have hadm : (adm3Fin3 c b a && adm3Fin3 a f e && adm3Fin3 e d c && adm3Fin3 b f d) =
        (adm3Fin3 a b c && adm3Fin3 c d e && adm3Fin3 e f a && adm3Fin3 b d f) :=
      Bool.eq_iff_iff.mpr (by
        simp only [adm6_eq_iff]
        exact isAdmissibleTetrahedron_swap13_iff)
    simp only [gammaSixJFast, hadm, sort3Nat_swap13]
  · have hadm : (adm3Fin3 a f e && adm3Fin3 e d c && adm3Fin3 c b a && adm3Fin3 f d b) =
        (adm3Fin3 a b c && adm3Fin3 c d e && adm3Fin3 e f a && adm3Fin3 b d f) :=
      Bool.eq_iff_iff.mpr (by
        simp only [adm6_eq_iff]
        exact isAdmissibleTetrahedron_flip23_iff)
    simp only [gammaSixJFast, hadm, pairCodeFin3_symm e b, pairCodeFin3_symm f c, sort3Nat_swap23]

private lemma evalGB_gammaSixJFast {K : Type*} [Field K] {γ sγ sγ1 : K}
    (hγ : aeval γ korablevPoly = 0) (hsγ : sγ ^ 2 = γ) (a b c d e f : Fin 3) :
    evalGB γ sγ sγ1 (gammaSixJFast a b c d e f) = gammaSixJ γ sγ sγ1 a b c d e f := by
  have hγ0 := ne_zero_of_aeval_korablevPoly_eq_zero hγ
  have hsub := sub_one_ne_zero_of_aeval_korablevPoly_eq_zero hγ
  have hsγ0 : sγ ≠ 0 := fun h ↦ hγ0 (by rw [← hsγ, h]; norm_num)
  have hpoly := hγ; rw [aeval_korablevPoly] at hpoly
  have hinvG : evalG3 γ ⟨1, 0, 2, 0, 0, 1⟩ = 1 / γ := by
    simp only [evalG3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, zero_sub]
    rw [eq_div_iff hγ0]; linear_combination -hpoly
  have hnegInvG : evalG3 γ ⟨0, 1, 0, 2, 1, 0⟩ = -(1 / γ) := by
    rw [← hinvG]; simp only [evalG3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  have hinvG2 : evalG3 γ ⟨3, 0, 1, 0, 0, 1⟩ = 1 / γ ^ 2 := by
    simp only [evalG3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, zero_sub]
    rw [eq_div_iff (pow_ne_zero 2 hγ0)]; linear_combination -(γ + 1) * hpoly
  have hnegInvG2 : evalG3 γ ⟨0, 3, 0, 1, 1, 0⟩ = -(1 / γ ^ 2) := by
    rw [← hinvG2]; simp only [evalG3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  have hinvG3 : evalG3 γ ⟨4, 0, 5, 0, 0, 3⟩ = 1 / γ ^ 3 := by
    simp only [evalG3, Nat.cast_zero, Nat.cast_ofNat, sub_zero, zero_sub]
    rw [eq_div_iff (pow_ne_zero 3 hγ0)]; linear_combination -(3 * γ ^ 2 + γ + 1) * hpoly
  have hgm1_invG : evalG3 γ ⟨0, 0, 0, 2, 1, 0⟩ = (γ - 1) / γ := by
    simp only [evalG3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, zero_sub]
    rw [eq_div_iff hγ0]; linear_combination hpoly
  have hinv_gm1 : evalG3 γ ⟨3, 0, 3, 0, 0, 2⟩ = -1 / (γ * (γ - 1)) := by
    simp only [evalG3, Nat.cast_zero, Nat.cast_ofNat, sub_zero, zero_sub]
    rw [eq_div_iff (mul_ne_zero hγ0 hsub)]; linear_combination (-2 * γ + 1) * hpoly
  have hgm1_invG2 : evalG3 γ ⟨0, 2, 1, 0, 0, 0⟩ = (γ - 1) / γ ^ 2 := by
    simp only [evalG3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
    rw [eq_div_iff (pow_ne_zero 2 hγ0)]; linear_combination hpoly
  have hneg_gm1_invG2 : evalG3 γ ⟨2, 0, 0, 1, 0, 0⟩ = -(γ - 1) / γ ^ 2 := by
    simp only [evalG3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, zero_sub]
    rw [eq_div_iff (pow_ne_zero 2 hγ0)]; linear_combination -hpoly
  have h1G3 : evalG3 γ ⟨1, 0, 0, 0, 0, 0⟩ = 1 := by simp [evalG3]
  have hz : evalG3 γ zeroG3 = 0 := evalG3_zero γ
  have hSym := isTetrahedrallySymmetric_gammaSixJFast
  have h1 := hSym.applySixTuple_tetrahedralOrbitMin (sixTupleOf a b c d e f)
  have h2 := (isTetrahedrallySymmetric_gammaSixJ γ sγ sγ1).applySixTuple_tetrahedralOrbitMin
    (sixTupleOf a b c d e f)
  simp only [applySixTuple_sixTupleOf] at h1 h2
  rw [← h1, ← h2]
  set m := tetrahedralOrbitMin (sixTupleOf a b c d e f)
  by_cases hadm : IsAdmissibleTetrahedron 7 (2 * (m 0).1) (2 * (m 1).1) (2 * (m 2).1)
      (2 * (m 3).1) (2 * (m 4).1) (2 * (m 5).1)
  · have hm_rep : IsSevenEvenOrbitRep m := by
      have h_iff := isAdmissibleTetrahedron_two_mul_fin3_iff (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)
      rw [sixTupleOf_eta, tetrahedralOrbitMin_idem] at h_iff
      exact h_iff.mp hadm
    rw [isSevenEvenOrbitRep_def] at hm_rep
    rw [applySixTuple_def, applySixTuple_def, gammaSixJ_def, sixTupleOf_eta,
      tetrahedralOrbitMin_idem]
    change _ = gammaOrbitVal γ sγ sγ1 m
    clear h1 h2 hadm
    clear_value m
    have ev {a' b' c' d' e' f' : Fin 3} (g : GammaElem)
        (h : eqGB (gammaSixJFast a' b' c' d' e' f') g = true) :
        evalGB γ sγ sγ1 (gammaSixJFast a' b' c' d' e' f') = evalGB γ sγ sγ1 g :=
      evalGB_eq_of_eqGB γ sγ sγ1 h
    rcases hm_rep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [sixTupleOf_zero, sixTupleOf_one, sixTupleOf_two, sixTupleOf_three,
        sixTupleOf_four, sixTupleOf_five]
    · rw [ev ⟨⟨1,0,0,0,0,0⟩, zeroG3, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, h1G3, hz]
    · rw [ev ⟨zeroG3, ⟨0,1,0,2,1,0⟩, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hnegInvG, hz, sixTupleOf_eq_iff]; field_simp [hsγ0]; rw [hsγ]
    · rw [ev ⟨zeroG3, zeroG3, zeroG3, ⟨1,0,2,0,0,1⟩⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hinvG, hz, sixTupleOf_eq_iff]; field_simp [hγ0, hsγ0]; rw [hsγ]
    · rw [ev ⟨⟨1,0,2,0,0,1⟩, zeroG3, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hinvG, hz, sixTupleOf_eq_iff]
    · rw [ev ⟨⟨1,0,2,0,0,1⟩, zeroG3, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hinvG, hz, sixTupleOf_eq_iff]
    · rw [ev ⟨zeroG3, zeroG3, ⟨0,1,0,2,1,0⟩, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hnegInvG, hz, sixTupleOf_eq_iff]; ring
    · rw [ev ⟨⟨1,0,2,0,0,1⟩, zeroG3, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hinvG, hz, sixTupleOf_eq_iff]
    · rw [ev ⟨zeroG3, zeroG3, ⟨0,1,0,2,1,0⟩, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hnegInvG, hz, sixTupleOf_eq_iff]; ring
    · rw [ev ⟨⟨0,0,0,2,1,0⟩, zeroG3, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hgm1_invG, hz, sixTupleOf_eq_iff]
    · rw [ev ⟨⟨0,0,0,2,1,0⟩, zeroG3, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hgm1_invG, hz, sixTupleOf_eq_iff]
    · rw [ev ⟨⟨4,0,5,0,0,3⟩, zeroG3, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hinvG3, hz, sixTupleOf_eq_iff]
    · rw [ev ⟨⟨3,0,3,0,0,2⟩, zeroG3, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hinv_gm1, hz, sixTupleOf_eq_iff]
    · rw [ev ⟨zeroG3, ⟨0,3,0,1,1,0⟩, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hnegInvG2, hz, sixTupleOf_eq_iff]; field_simp [hγ0, hsγ0]; rw [hsγ]
    · rw [ev ⟨zeroG3, ⟨0,2,1,0,0,0⟩, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hgm1_invG2, hz, sixTupleOf_eq_iff]; field_simp [hγ0, hsγ0]; rw [hsγ]
    · rw [ev ⟨⟨3,0,1,0,0,1⟩, zeroG3, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hinvG2, hz, sixTupleOf_eq_iff]
    · rw [ev ⟨⟨1,0,2,0,0,1⟩, zeroG3, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hinvG, hz, sixTupleOf_eq_iff]
    · rw [ev ⟨⟨2,0,0,1,0,0⟩, zeroG3, zeroG3, zeroG3⟩ (by decide), gammaOrbitVal_def]
      simp [evalGB, hneg_gm1_invG2, hz, sixTupleOf_eq_iff]
  · have hadm_f : (adm3Fin3 (m 0) (m 1) (m 2) && adm3Fin3 (m 2) (m 3) (m 4) &&
        adm3Fin3 (m 4) (m 5) (m 0) && adm3Fin3 (m 1) (m 3) (m 5)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hadm ((adm6_eq_iff _ _ _ _ _ _).mp ht)
    rw [applySixTuple_def, applySixTuple_def, gammaSixJFast]
    simp only [hadm_f, Bool.false_eq_true, ↓reduceIte]
    rw [evalGB_zero, gammaSixJ_eq_zero_of_not γ sγ sγ1 hadm]

private def goodApexFin3 (i j k : Fin 3) : List (Fin 3 × Fin 3 × Fin 3) :=
  (List.finRange 3).flatMap fun l ↦
    (List.finRange 3).flatMap fun m ↦
      (List.finRange 3).filterMap fun n ↦
        if adm3Fin3 k l m && adm3Fin3 m n i && adm3Fin3 j l n then some (l, m, n) else none

private def lexLeFin3 (a b : Fin 3 × Fin 3 × Fin 3) : Bool :=
  if a.1 != b.1 then decide (a.1 ≤ b.1)
  else if a.2.1 != b.2.1 then decide (a.2.1 ≤ b.2.1)
  else decide (a.2.2 ≤ b.2.2)

private lemma lexLeFin3_of_toLex {l m n l' m' n' : Fin 3}
    (h : toLex ![l, m, n] ≤ toLex ![l', m', n']) :
    lexLeFin3 (l, m, n) (l', m', n') = true := by
  rw [← not_lt] at h
  change ¬ ∃ k : Fin 3, (∀ j : Fin 3, j < k → ![l', m', n'] j = ![l, m, n] j) ∧
    ![l', m', n'] k < ![l, m, n] k at h
  by_contra hf
  have hlt : ∃ k : Fin 3, (∀ j : Fin 3, j < k → ![l', m', n'] j = ![l, m, n] j) ∧
      ![l', m', n'] k < ![l, m, n] k := by
    dsimp only [lexLeFin3] at hf
    by_cases hl : l = l'
    · subst hl
      have hbf : (l != l) = false := by simp
      rw [hbf] at hf; simp only [Bool.false_eq_true, ↓reduceIte] at hf
      by_cases hm : m = m'
      · subst hm
        have hbf2 : (m != m) = false := by simp
        rw [hbf2] at hf; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hf
        refine ⟨2, fun j hj ↦ ?_, by simpa using lt_of_not_ge hf⟩
        fin_cases j <;> first | exact rfl | exact absurd hj (by decide)
      · have hbt : (m != m') = true := bne_iff_ne.mpr hm
        rw [hbt] at hf; simp only [↓reduceIte, decide_eq_true_eq] at hf
        refine ⟨1, fun j hj ↦ ?_, by simpa using lt_of_not_ge hf⟩
        fin_cases j <;> first | exact rfl | exact absurd hj (by decide)
    · have hbt : (l != l') = true := bne_iff_ne.mpr hl
      rw [hbt] at hf; simp only [↓reduceIte, decide_eq_true_eq] at hf
      exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simpa using lt_of_not_ge hf⟩
  exact h hlt

private def lhsBE_GB (i j k l m n l' m' n' : Fin 3) : GammaElem :=
  mulGB (gammaSixJFast i j k l m n) (gammaSixJFast i j k l' m' n')

private def rhsBE_GB (i j k l m n l' m' n' : Fin 3) : GammaElem :=
  let t (z : Fin 3) : GammaElem :=
    mulGB (mulGB (mulGB (gammaWeightGB z) (gammaSixJFast i m n z n' m'))
      (gammaSixJFast j l n z n' l')) (gammaSixJFast k l m z m' l')
  addGB (addGB (t 0) (t 1)) (t 2)

private def beCheckIJK (i j k : Fin 3) : Bool :=
  let g := goodApexFin3 i j k
  g.all fun (l, m, n) ↦ g.all fun (l', m', n') ↦
    if lexLeFin3 (l, m, n) (l', m', n') then
      eqGB (lhsBE_GB i j k l m n l' m' n') (rhsBE_GB i j k l m n l' m' n')
    else true

private lemma goodApex_0 : ([(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)] : List (Fin 3 × Fin 3)).all
    (fun p ↦ (List.finRange 3).all fun l ↦ (List.finRange 3).all fun m ↦
      (List.finRange 3).all fun n ↦
        if adm3Fin3 p.2 l m && adm3Fin3 m n 0 && adm3Fin3 p.1 l n then
          (l, m, n) ∈ goodApexFin3 0 p.1 p.2
        else true) = true := by decide

private lemma goodApex_1 : ([(1,1), (1,2), (2,2)] : List (Fin 3 × Fin 3)).all
    (fun p ↦ (List.finRange 3).all fun l ↦ (List.finRange 3).all fun m ↦
      (List.finRange 3).all fun n ↦
        if adm3Fin3 p.2 l m && adm3Fin3 m n 1 && adm3Fin3 p.1 l n then
          (l, m, n) ∈ goodApexFin3 1 p.1 p.2
        else true) = true := by decide

private lemma goodApex_2 : ((List.finRange 3).all fun l ↦ (List.finRange 3).all fun m ↦
    (List.finRange 3).all fun n ↦
      if adm3Fin3 2 l m && adm3Fin3 m n 2 && adm3Fin3 2 l n then
        (l, m, n) ∈ goodApexFin3 2 2 2
      else true) = true := by decide

private lemma beCheck_000 : beCheckIJK 0 0 0 = true := by decide
private lemma beCheck_001 : beCheckIJK 0 0 1 = true := by decide
private lemma beCheck_002 : beCheckIJK 0 0 2 = true := by decide
private lemma beCheck_011 : beCheckIJK 0 1 1 = true := by decide
private lemma beCheck_012 : beCheckIJK 0 1 2 = true := by decide
private lemma beCheck_022 : beCheckIJK 0 2 2 = true := by decide
private lemma beCheck_111 : beCheckIJK 1 1 1 = true := by decide
private lemma beCheck_112 : beCheckIJK 1 1 2 = true := by decide
private lemma beCheck_122 : beCheckIJK 1 2 2 = true := by decide
private lemma beCheck_222 : beCheckIJK 2 2 2 = true := by decide

private lemma beCheckGB_reduced (i j k l m n l' m' n' : Fin 3)
    (hij : i ≤ j) (hjk : j ≤ k) (hlex : lexLeFin3 (l, m, n) (l', m', n') = true)
    (h1 : adm3Fin3 k l m = true) (h2 : adm3Fin3 m n i = true) (h3 : adm3Fin3 j l n = true)
    (h4 : adm3Fin3 k l' m' = true) (h5 : adm3Fin3 m' n' i = true) (h6 : adm3Fin3 j l' n' = true) :
    eqGB (lhsBE_GB i j k l m n l' m' n') (rhsBE_GB i j k l m n l' m' n') = true := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hsorted :
      (i = 0 ∧ (j, k) ∈ ([(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)] : List (Fin 3 × Fin 3))) ∨
      (i = 1 ∧ (j, k) ∈ ([(1,1), (1,2), (2,2)] : List (Fin 3 × Fin 3))) ∨
      (i = 2 ∧ j = 2 ∧ k = 2) := by
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
      rcases hfin3 k with rfl | rfl | rfl <;> simp at hij hjk ⊢
  have use_check {a b c : Fin 3} (hbe : beCheckIJK a b c = true)
      (hmem1 : (l, m, n) ∈ goodApexFin3 a b c) (hmem2 : (l', m', n') ∈ goodApexFin3 a b c) :
      eqGB (lhsBE_GB a b c l m n l' m' n') (rhsBE_GB a b c l m n l' m' n') = true := by
    have h1' := List.all_eq_true.mp hbe (l, m, n) hmem1
    have h2' := List.all_eq_true.mp h1' (l', m', n') hmem2
    simp only [hlex, ↓reduceIte] at h2'
    exact h2'
  rcases hsorted with ⟨rfl, hjk_mem⟩ | ⟨rfl, hjk_mem⟩ | ⟨rfl, rfl, rfl⟩
  · have hm_fn := List.all_eq_true.mp goodApex_0 (j, k) hjk_mem
    have mem_of {x y z : Fin 3} (hx : adm3Fin3 k x y = true) (hy : adm3Fin3 y z 0 = true)
        (hz : adm3Fin3 j x z = true) : (x, y, z) ∈ goodApexFin3 0 j k := by
      have s1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hm_fn
        x (List.mem_finRange x)) y (List.mem_finRange y)) z (List.mem_finRange z)
      simpa [hx, hy, hz] using s1
    have hbe : beCheckIJK 0 j k = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjk_mem
      rcases hjk_mem with h | h | h | h | h | h
      · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩; exact beCheck_000
      · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩; exact beCheck_001
      · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩; exact beCheck_002
      · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩; exact beCheck_011
      · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩; exact beCheck_012
      · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩; exact beCheck_022
    exact use_check hbe (mem_of h1 h2 h3) (mem_of h4 h5 h6)
  · have hm_fn := List.all_eq_true.mp goodApex_1 (j, k) hjk_mem
    have mem_of {x y z : Fin 3} (hx : adm3Fin3 k x y = true) (hy : adm3Fin3 y z 1 = true)
        (hz : adm3Fin3 j x z = true) : (x, y, z) ∈ goodApexFin3 1 j k := by
      have s1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hm_fn
        x (List.mem_finRange x)) y (List.mem_finRange y)) z (List.mem_finRange z)
      simpa [hx, hy, hz] using s1
    have hbe : beCheckIJK 1 j k = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjk_mem
      rcases hjk_mem with h | h | h
      · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩; exact beCheck_111
      · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩; exact beCheck_112
      · rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩; exact beCheck_122
    exact use_check hbe (mem_of h1 h2 h3) (mem_of h4 h5 h6)
  · have mem_of {x y z : Fin 3} (hx : adm3Fin3 2 x y = true) (hy : adm3Fin3 y z 2 = true)
        (hz : adm3Fin3 2 x z = true) : (x, y, z) ∈ goodApexFin3 2 2 2 := by
      have s1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp goodApex_2
        x (List.mem_finRange x)) y (List.mem_finRange y)) z (List.mem_finRange z)
      simpa [hx, hy, hz] using s1
    exact use_check beCheck_222 (mem_of h1 h2 h3) (mem_of h4 h5 h6)

/-- **Section 4 (`Theorem:GammaInvariant`, Biedenharn--Elliott identity over any field)**:
for any field `K`, any root `γ : K` of `korablevPoly`, and any `sγ, sγ1 : K` with `sγ ^ 2 = γ`
and `sγ1 ^ 2 = γ - 1`, `(gammaWeight γ, gammaSixJ γ sγ sγ1)` satisfies all Biedenharn--Elliott
pentagon equations on `Fin 3`. -/
theorem isBiedenharnElliott_gammaSixJ {K : Type*} [Field K] {γ sγ sγ1 : K}
    (hγ : aeval γ korablevPoly = 0) (hsγ : sγ ^ 2 = γ) (hsγ1 : sγ1 ^ 2 = γ - 1) :
    IsBiedenharnElliott (gammaWeight γ) (gammaSixJ γ sγ sγ1) := by
  refine isBiedenharnElliott_of_reduced (isTetrahedrallySymmetric_gammaSixJ γ sγ sγ1)
    (Adm := fun a b c : Fin 3 ↦ IsAdmissibleTriple 7 (2 * a.1) (2 * b.1) (2 * c.1))
    (fun a b c h ↦ h.swap12) (fun a b c h ↦ h.swap23)
    (fun a b c d e f h ↦ gammaSixJ_eq_zero_of_not γ sγ sγ1 fun hadm ↦
      h ((isAdmissibleTetrahedron_def 7 (2 * a.1) (2 * b.1) (2 * c.1)
        (2 * d.1) (2 * e.1) (2 * f.1)).mp hadm).1) ?_
  intro i j k l m n l' m' n' hij hjk hlex h1 h2 h3 h4 h5 h6
  have hgb := beCheckGB_reduced i j k l m n l' m' n' hij hjk (lexLeFin3_of_toLex hlex)
    ((adm3Fin3_eq_true_iff _ _ _).mpr h1) ((adm3Fin3_eq_true_iff _ _ _).mpr h2)
    ((adm3Fin3_eq_true_iff _ _ _).mpr h3) ((adm3Fin3_eq_true_iff _ _ _).mpr h4)
    ((adm3Fin3_eq_true_iff _ _ _).mpr h5) ((adm3Fin3_eq_true_iff _ _ _).mpr h6)
  have hev := evalGB_eq_of_eqGB γ sγ sγ1 hgb
  simpa only [lhsBE_GB, rhsBE_GB, evalGB_add, evalGB_mul hγ hsγ hsγ1, evalGB_gammaWeightGB hγ,
    evalGB_gammaSixJFast hγ hsγ, biedenharnElliottLHS_def, biedenharnElliottRHS_def,
    Fin.sum_univ_three] using hev

/-- **Section 4 (`Theorem:GammaInvariant`, full `IsTuraevViroSystem` on `Fin 3`)**: over any field
`K`, `(gammaWeight γ, gammaSixJ γ sγ sγ1)` is a Turaev--Viro type $6j$-system on `Fin 3` whenever
`aeval γ korablevPoly = 0`, `sγ ^ 2 = γ`, and `sγ1 ^ 2 = γ - 1`. -/
theorem isTuraevViroSystem_gammaSixJ {K : Type*} [Field K] {γ sγ sγ1 : K}
    (hγ : aeval γ korablevPoly = 0) (hsγ : sγ ^ 2 = γ) (hsγ1 : sγ1 ^ 2 = γ - 1) :
    IsTuraevViroSystem (gammaWeight γ) (gammaSixJ γ sγ sγ1) :=
  (isTuraevViroSystem_def _ _).mpr
    ⟨isTetrahedrallySymmetric_gammaSixJ γ sγ sγ1, isBiedenharnElliott_gammaSixJ hγ hsγ hsγ1⟩

/-- **Section 4 (`Theorem:GammaInvariant`, homologically trivial extension on `C_7 = Fin 6`)**:
the zero-extended pair `(homologicallyTrivialWeight (gammaWeight γ),
homologicallyTrivialSixJ (gammaSixJ γ sγ sγ1))` is a Turaev--Viro type $6j$-system on `Fin 6`. -/
theorem isTuraevViroSystem_homologicallyTrivial_gammaSixJ {K : Type*} [Field K] {γ sγ sγ1 : K}
    (hγ : aeval γ korablevPoly = 0) (hsγ : sγ ^ 2 = γ) (hsγ1 : sγ1 ^ 2 = γ - 1) :
    IsTuraevViroSystem (homologicallyTrivialWeight (gammaWeight γ))
      (homologicallyTrivialSixJ (gammaSixJ γ sγ sγ1)) :=
  isTuraevViroSystem_homologicallyTrivial_iff.mpr (isTuraevViroSystem_gammaSixJ hγ hsγ hsγ1)

/-- Complex single-radical specialization: for any real root `γ : ℝ` of `korablevPoly`,
`(gammaWeight (γ : ℂ), gammaSixJC γ)` is a genuine `IsTuraevViroSystem` on `Fin 3` over `ℂ`. -/
theorem isTuraevViroSystem_gammaSixJC_of_root {γ : ℝ} (hγ : aeval γ korablevPoly = 0) :
    IsTuraevViroSystem (gammaWeight (γ : ℂ)) (gammaSixJC γ) := by
  have hc : aeval (γ : ℂ) korablevPoly = 0 := by
    rw [aeval_korablevPoly] at hγ ⊢; exact_mod_cast hγ
  have hsγ : realComplexSqrt γ ^ 2 = (γ : ℂ) := sq_realComplexSqrt γ
  have hsγ1 : realComplexSqrt (γ - 1) ^ 2 = (γ : ℂ) - 1 := by
    rw [sq_realComplexSqrt, Complex.ofReal_sub, Complex.ofReal_one]
  exact isTuraevViroSystem_gammaSixJ hc hsγ hsγ1

/-- Concrete intended-domain witness at the largest real root $\gamma_1 \in (2, 3)$. -/
theorem isTuraevViroSystem_gammaSixJC_gammaRoot1 :
    IsTuraevViroSystem (gammaWeight (gammaRoot1 : ℂ)) (gammaSixJC gammaRoot1) :=
  isTuraevViroSystem_gammaSixJC_of_root aeval_gammaRoot1_korablevPoly

/-- Concrete intended-domain witness at the middle real root $\gamma_2 \in (0, 1)$. -/
theorem isTuraevViroSystem_gammaSixJC_gammaRoot2 :
    IsTuraevViroSystem (gammaWeight (gammaRoot2 : ℂ)) (gammaSixJC gammaRoot2) :=
  isTuraevViroSystem_gammaSixJC_of_root aeval_gammaRoot2_korablevPoly

/-- Concrete intended-domain witness at the negative real root $\gamma_3 \in (-1, 0)$. -/
theorem isTuraevViroSystem_gammaSixJC_gammaRoot3 :
    IsTuraevViroSystem (gammaWeight (gammaRoot3 : ℂ)) (gammaSixJC gammaRoot3) :=
  isTuraevViroSystem_gammaSixJC_of_root aeval_gammaRoot3_korablevPoly

end GammaBiedenharnElliott

/-! ### 3. Exact identification between $TV_{7,0}$ and the $\gamma$-invariant $TH_4$ -/

section GammaIdentification

/-- Under any primitive `7`-th root `q ^ 2` in a field `K` and any factorwise square roots `s`
satisfying `[4]_q * (s 2 * s 6) = [3]_q * s 5`, `tv70TableSixJAlg q s` coincides identically with
`gammaSixJ ([3]_q) (s 3) (s 3 / s 5)`. -/
theorem tv70TableSixJAlg_eq_gammaSixJ {K : Type*} [Field K] {q : K} {s : ℕ → K}
    (hq : IsPrimitiveRoot (q ^ 2) 7)
    (hs : ∀ k, 0 < k → k < 7 → s k ^ 2 = quantumInteger q k)
    (hsign : quantumInteger q 4 * (s 2 * s 6) = quantumInteger q 3 * s 5)
    (a b c d e f : Fin 3) :
    tv70TableSixJAlg q s a b c d e f =
      gammaSixJ (quantumInteger q 3) (s 3) (s 3 / s 5) a b c d e f := by
  have hne : ∀ k : ℕ, 0 < k → k < 7 → quantumInteger q k ≠ 0 := fun k hk0 hk7 ↦ by
    have hf := quantumFactorial_ne_zero_of_isPrimitiveRoot_sq hq hk7
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    rw [quantumFactorial_succ] at hf; exact right_ne_zero_of_mul hf
  have h2 : quantumInteger q 2 ≠ 0 := hne 2 (by decide) (by decide)
  have h3 : quantumInteger q 3 ≠ 0 := hne 3 (by decide) (by decide)
  have h4 : quantumInteger q 4 ≠ 0 := hne 4 (by decide) (by decide)
  have h5 : quantumInteger q 5 ≠ 0 := hne 5 (by decide) (by decide)
  have h6 : quantumInteger q 6 ≠ 0 := hne 6 (by decide) (by decide)
  have sq2 : s 2 ^ 2 = quantumInteger q 2 := hs 2 (by decide) (by decide)
  have sq3 : s 3 ^ 2 = quantumInteger q 3 := hs 3 (by decide) (by decide)
  have sq5 : s 5 ^ 2 = quantumInteger q 5 := hs 5 (by decide) (by decide)
  have sq6 : s 6 ^ 2 = quantumInteger q 6 := hs 6 (by decide) (by decide)
  have s2 : s 2 ≠ 0 := fun h0 ↦ h2 (by rw [← sq2, h0]; norm_num)
  have s3 : s 3 ≠ 0 := fun h0 ↦ h3 (by rw [← sq3, h0]; norm_num)
  have s5 : s 5 ≠ 0 := fun h0 ↦ h5 (by rw [← sq5, h0]; norm_num)
  have s6 : s 6 ≠ 0 := fun h0 ↦ h6 (by rw [← sq6, h0]; norm_num)
  obtain ⟨_, h24_35, h23_45, h26_5, h46_3, h3sq⟩ := quantumInteger_seven_identities hq
  obtain ⟨hsub, h5div⟩ := quantumInteger_five_eq_div_seven hq rfl
  by_cases hrep : IsSevenEvenOrbitRep (tetrahedralOrbitMin (sixTupleOf a b c d e f))
  · rw [tv70TableSixJAlg_def, gammaSixJ_def]
    rw [isSevenEvenOrbitRep_def] at hrep
    generalize tetrahedralOrbitMin (sixTupleOf a b c d e f) = m at hrep ⊢
    rcases hrep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [tv70OrbitValAlg_def, gammaOrbitVal_def, sixTupleOf_eq_iff,
        Fin.reduceEq, and_true, and_self, and_false, ↓reduceIte]
    · field_simp [s3, s5]
    · field_simp [h3, s3, s5]; rw [sq3]
    · field_simp [h3, s3, s5]; rw [sq3]
    · rw [h5div]; field_simp [h3, hsub]
    · rw [h5div]; field_simp [h3, hsub]
    · field_simp [h2, h3, h4, hsub]
      rw [h24_35, h5div]; field_simp [hsub]; ring
    · field_simp [h3, h4, hsub]
      have h2_3_4 : quantumInteger q 2 * (quantumInteger q 3 - 1) = quantumInteger q 4 := by
        apply mul_right_cancel₀ h3
        rw [mul_right_comm (quantumInteger q 2), h23_45, h5div]; field_simp [hsub]
      linear_combination -h2_3_4
    · field_simp [h3, h4, s3, s5]
      apply mul_left_cancel₀ h4
      calc quantumInteger q 4 * -(s 2 * s 6 * quantumInteger q 3)
          = -((quantumInteger q 4 * (s 2 * s 6)) * quantumInteger q 3) := by ring
        _ = -(quantumInteger q 3 ^ 2 * s 5) := by rw [hsign]; ring
        _ = -(quantumInteger q 4 ^ 2 * s 5) := by rw [h3sq]
        _ = quantumInteger q 4 * -(quantumInteger q 4 * s 5) := by ring
    · field_simp [h3, h4, s2, s3, s5, s6, hsub]
      calc quantumInteger q 3 ^ 2
          = quantumInteger q 3 * (quantumInteger q 3 / (quantumInteger q 3 - 1)) *
              (quantumInteger q 3 - 1) := by field_simp [hsub]
        _ = quantumInteger q 3 * s 5 * s 5 * (quantumInteger q 3 - 1) := by
              rw [← h5div, ← sq5]; ring
        _ = quantumInteger q 4 * s 2 * s 5 * s 6 * (quantumInteger q 3 - 1) := by
              linear_combination -s 5 * (quantumInteger q 3 - 1) * hsign
    · field_simp [h3, h4, h5]
      exact h23_45
    · field_simp [h3, h4, h5]
      exact h23_45
    · field_simp [h3, h4, h5, h6, hsub]
      calc -(quantumInteger q 3 ^ 2)
          = -(quantumInteger q 3 * (quantumInteger q 3 / (quantumInteger q 3 - 1)) *
              (quantumInteger q 3 - 1)) := by field_simp [hsub]
        _ = -(quantumInteger q 3 * quantumInteger q 5 * (quantumInteger q 3 - 1)) := by
              rw [← h5div]
        _ = -(quantumInteger q 4 * quantumInteger q 5 * quantumInteger q 6 *
              (quantumInteger q 3 - 1)) := by rw [← h46_3]; ring
  · have hadm : ¬ IsAdmissibleTetrahedron 7 (2 * a.1) (2 * b.1) (2 * c.1)
        (2 * d.1) (2 * e.1) (2 * f.1) := by
      rwa [isAdmissibleTetrahedron_two_mul_fin3_iff]
    rw [tv70TableSixJAlg_eq_zero_of_not q s hadm,
      gammaSixJ_eq_zero_of_not (quantumInteger q 3) (s 3) (s 3 / s 5) hadm]

/-- Exact algebraic bridge from `evenRacahSixJAlg 7 q s` to
`gammaSixJ ([3]_q) (s 3) (s 3 / s 5)`. -/
theorem evenRacahSixJAlg_seven_eq_gammaSixJ {K : Type*} [Field K] {q : K} {s : ℕ → K}
    (hq : IsPrimitiveRoot (q ^ 2) 7) (hs1 : s 1 = 1)
    (hs : ∀ k, 0 < k → k < 7 → s k ^ 2 = quantumInteger q k)
    (hsign : quantumInteger q 4 * (s 2 * s 6) = quantumInteger q 3 * s 5)
    (a b c d e f : Fin 3) :
    evenRacahSixJAlg 7 q s a.1 b.1 c.1 d.1 e.1 f.1 =
      gammaSixJ (quantumInteger q 3) (s 3) (s 3 / s 5) a b c d e f := by
  rw [evenRacahSixJAlg_seven_eq_tv70TableSixJAlg hq hs1 hs,
    tv70TableSixJAlg_eq_gammaSixJ hq hs hsign]

/-- Over any field `K` and any `q : K` with `IsPrimitiveRoot (q ^ 2) 7`,
`(evenWeight (tv70Weight q), tv70TableSixJAlg q s)` (hence `evenRacahSixJAlg 7 q s`) is a
Turaev--Viro type $6j$-system on `Fin 3` whenever `[4]_q * (s 2 * s 6) = [3]_q * s 5`. -/
theorem isTuraevViroSystem_tv70TableSixJAlg {K : Type*} [Field K] {q : K} {s : ℕ → K}
    (hq : IsPrimitiveRoot (q ^ 2) 7)
    (hs : ∀ k, 0 < k → k < 7 → s k ^ 2 = quantumInteger q k)
    (hsign : quantumInteger q 4 * (s 2 * s 6) = quantumInteger q 3 * s 5) :
    IsTuraevViroSystem (evenWeight (tv70Weight q)) (tv70TableSixJAlg q s) := by
  have hd := sub_inv_ne_zero_of_isPrimitiveRoot_sq hq (by decide : 2 ≤ 7)
  have hγ : aeval (quantumInteger q 3) korablevPoly = 0 :=
    aeval_quantumInteger_three_korablevPoly hq
  have h5 := (quantumInteger_five_eq_div_seven hq rfl).2
  have hw : evenWeight (tv70Weight q) = gammaWeight (quantumInteger q 3) := by
    ext a
    rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a with rfl | rfl | rfl
    · rw [evenWeight_apply, tv70Weight_evenFinEmbed, gammaWeight_zero]
      simpa using quantumInteger_one hd
    · simp [evenWeight_apply]
    · simp [evenWeight_apply, h5]
  have hT : tv70TableSixJAlg q s =
      gammaSixJ (quantumInteger q 3) (s 3) (s 3 / s 5) := by
    ext a b c d e f; exact tv70TableSixJAlg_eq_gammaSixJ hq hs hsign a b c d e f
  have hs5sq : s 5 ^ 2 = quantumInteger q 5 := hs 5 (by decide) (by decide)
  have hsγ : s 3 ^ 2 = quantumInteger q 3 := hs 3 (by decide) (by decide)
  have hsγ1 : (s 3 / s 5) ^ 2 = quantumInteger q 3 - 1 := by
    rw [div_pow, hsγ, hs5sq, h5]
    have hsub := sub_one_ne_zero_of_aeval_korablevPoly_eq_zero hγ
    have hγ0 := ne_zero_of_aeval_korablevPoly_eq_zero hγ
    field_simp [hγ0, hsub]
  rw [hw, hT]
  exact isTuraevViroSystem_gammaSixJ hγ hsγ hsγ1

/-- **Main Bridge (`Theorem:Symbols` = `Theorem:GammaInvariant` at `q = exp(π i / 7)`)**:
the even-colour Racah--Wigner quantum $6j$-symbols `racahSixJ 7 (turaevViroRoot 7)` agree
identically with `gammaSixJC gammaRoot1`. -/
theorem racahSixJ_seven_turaevViroRoot_eq_gammaSixJC (a b c d e f : Fin 3) :
    racahSixJ 7 (turaevViroRoot 7) (2 * a.1) (2 * b.1) (2 * c.1) (2 * d.1) (2 * e.1) (2 * f.1) =
      gammaSixJC gammaRoot1 a b c d e f := by
  let q := turaevViroRoot 7
  let s : ℕ → ℂ := fun k ↦ realComplexSqrt (quantumInteger q k).re
  have hqNorm : ‖q‖ = 1 := norm_turaevViroRoot 7
  have hqPrim : IsPrimitiveRoot (q ^ 2) 7 := isPrimitiveRoot_turaevViroRoot_sq (by decide : 2 ≤ 7)
  have hpos : ∀ k : ℕ, 0 < k → k < 7 → 0 < (quantumInteger q k).re :=
    @quantumInteger_turaevViroRoot_re_pos 7
  have hq7 : q ^ 7 = -1 := turaevViroRoot_pow_self (by decide : 2 ≤ 7)
  have hs : ∀ k : ℕ, 0 < k → k < 7 → s k ^ 2 = quantumInteger q k := fun k _ _ ↦ by
    simp [s, sq_realComplexSqrt, ofReal_re_quantumInteger_of_norm_eq_one hqNorm]
  have hq3 : quantumInteger q 3 = (gammaRoot1 : ℂ) := by
    have heq : q = fourteenthRoot 1 := by
      simp only [q, turaevViroRoot_def, fourteenthRoot_def]; congr 1; push_cast; ring
    rw [heq]; exact quantumInteger_fourteenthRoot_three_eq_gammaRoot1 (by decide)
  have h26_5 : s 2 * s 6 = s 5 := by
    have p2 := hpos 2 (by decide) (by decide)
    have p6 := hpos 6 (by decide) (by decide)
    have hmul : (quantumInteger q 2).re * (quantumInteger q 6).re =
        (quantumInteger q 5).re := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul, ofReal_re_quantumInteger_of_norm_eq_one hqNorm,
        ofReal_re_quantumInteger_of_norm_eq_one hqNorm,
        ofReal_re_quantumInteger_of_norm_eq_one hqNorm]
      exact quantumInteger_two_mul_six_seven hqPrim
    dsimp only [s]
    have hmul' : (quantumInteger q (2 : ℕ)).re * (quantumInteger q (6 : ℕ)).re =
        (quantumInteger q (5 : ℕ)).re := by simpa using hmul
    rw [← realComplexSqrt_mul_of_nonneg p2.le p6.le, hmul']
  have hsign : quantumInteger q 4 * (s 2 * s 6) = quantumInteger q 3 * s 5 := by
    rw [h26_5, quantumInteger_four_of_pow_seven_eq_neg_one hq7]
  have hs3 : s 3 = realComplexSqrt gammaRoot1 := by
    dsimp only [s]; rw [show (3 : ℕ) = ((3 : ℤ) : ℤ) from rfl, hq3, Complex.ofReal_re]
  have hs35 : s 3 / s 5 = realComplexSqrt (gammaRoot1 - 1) := by
    have hb := gammaRoot1_bounds
    have h5c : quantumInteger q 5 = ((gammaRoot1 / (gammaRoot1 - 1) : ℝ) : ℂ) := by
      rw [(quantumInteger_five_eq_div_seven hqPrim hq3).2]; push_cast; ring
    have h5re : (quantumInteger q (5 : ℕ)).re = gammaRoot1 / (gammaRoot1 - 1) :=
      (congrArg Complex.re h5c).trans (Complex.ofReal_re _)
    have hpos1 : (0 : ℝ) ≤ gammaRoot1 - 1 := by linarith
    have hposg : (0 : ℝ) ≤ gammaRoot1 := by linarith
    rw [hs3]; dsimp only [s]; rw [h5re, realComplexSqrt_div_of_nonneg hposg hpos1]
    have hne : realComplexSqrt gammaRoot1 ≠ 0 := by
      rw [realComplexSqrt_of_nonneg hposg]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
    have hne1 : realComplexSqrt (gammaRoot1 - 1) ≠ 0 := by
      rw [realComplexSqrt_of_nonneg hpos1]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hne, hne1]
  rw [racahSixJ_seven_turaevViroRoot_eq_tv70TableSixJ,
    tv70TableSixJ_eq_tv70TableSixJAlg_of_pos hqNorm hpos,
    tv70TableSixJAlg_eq_gammaSixJ hqPrim hs hsign, hq3, hs35, hs3, gammaSixJC_def]

/-- `racahSixJ 7 (turaevViroRoot 7)` restricted to even colours `Fin 3` is a genuine
`IsTuraevViroSystem`. -/
theorem isTuraevViroSystem_evenSixJ_racahSixJ_seven :
    IsTuraevViroSystem
      (evenWeight (fun i : Fin (2 * 3) ↦ turaevViroWeight (turaevViroRoot 7) i.1))
      (evenSixJ (fun a b c d e f : Fin (2 * 3) ↦
        racahSixJ 7 (turaevViroRoot 7) a.1 b.1 c.1 d.1 e.1 f.1)) := by
  have hd := sub_inv_ne_zero_turaevViroRoot (by decide : 2 ≤ 7)
  have hprim := isPrimitiveRoot_turaevViroRoot_sq (by decide : 2 ≤ 7)
  have hq3 : quantumInteger (turaevViroRoot 7) 3 = (gammaRoot1 : ℂ) := by
    have heq : turaevViroRoot 7 = fourteenthRoot 1 := by
      simp only [turaevViroRoot_def, fourteenthRoot_def]; congr 1; push_cast; ring
    rw [heq]; exact quantumInteger_fourteenthRoot_three_eq_gammaRoot1 (by decide)
  have h5 := (quantumInteger_five_eq_div_seven hprim hq3).2
  have hw : evenWeight (fun i : Fin (2 * 3) ↦ turaevViroWeight (turaevViroRoot 7) i.1) =
      gammaWeight (gammaRoot1 : ℂ) := by
    ext a
    rw [evenWeight_apply, val_evenFinEmbed, turaevViroWeight_two_mul]
    rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a with rfl | rfl | rfl
    · simp [quantumInteger_one hd]
    · simp [hq3]
    · simp [h5]
  have hT : evenSixJ (fun a b c d e f : Fin (2 * 3) ↦
        racahSixJ 7 (turaevViroRoot 7) a.1 b.1 c.1 d.1 e.1 f.1) = gammaSixJC gammaRoot1 := by
    ext a b c d e f
    simp only [evenSixJ_apply, val_evenFinEmbed]
    exact racahSixJ_seven_turaevViroRoot_eq_gammaSixJC a b c d e f
  rw [hw, hT]; exact isTuraevViroSystem_gammaSixJC_gammaRoot1

/-- Homologically trivial zero-extension of `evenSixJ (racahSixJ 7 (turaevViroRoot 7))` is a
genuine `IsTuraevViroSystem` on `C_7 = Fin 6`. -/
theorem isTuraevViroSystem_homologicallyTrivial_racahSixJ_seven :
    IsTuraevViroSystem
      (homologicallyTrivialWeight
        (evenWeight (fun i : Fin (2 * 3) ↦ turaevViroWeight (turaevViroRoot 7) i.1)))
      (homologicallyTrivialSixJ (evenSixJ (fun a b c d e f : Fin (2 * 3) ↦
        racahSixJ 7 (turaevViroRoot 7) a.1 b.1 c.1 d.1 e.1 f.1))) :=
  isTuraevViroSystem_homologicallyTrivial_iff.mpr isTuraevViroSystem_evenSixJ_racahSixJ_seven

end GammaIdentification

end Papers.arxiv_2310_05802
