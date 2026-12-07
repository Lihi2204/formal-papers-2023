module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Jiang, "The doubly asymmetric simple
   exclusion process, the colored Boolean process, and the restricted random growth model",
   arXiv:2312.09427 (arXiv:2312.09427v2), https://arxiv.org/abs/2312.09427v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.AlgebraicChain
public import Papers.arxiv_2312_09427.Defs

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Stochasticity, Irreducibility, and Primitive Stationary Polynomials for DASEP, CBP, and RRG

This module establishes the foundational Markov-chain properties and polynomial stationary vectors
for $\mathrm{DASEP}(n, p, q)$, $\mathrm{CBP}(n, p, q)$, and $\mathrm{RRG}(n, p, q)$ from
`dasep.tex` (`arXiv:2312.09427v2`):

1. **Polynomial parameters and functoriality**: `dasepUℚ`, `dasepTℚ`, `dasepUℤ`, `dasepTℤ`,
   polynomial transition matrices `dasepMatrixPoly`, `cbpMatrixPoly`, `rrgMatrixPoly`, and
   $\mathbb{Q}$-algebra functoriality (`map_dasepMatrix`, `map_cbpMatrix`, `map_rrgMatrix`, and
   `MvPolynomial.aeval` specializations).
2. **Row-stochasticity and diagonal positivity**: for all $q < n$ and $(u, t) \in [0, 1]^2$,
   `dasepMatrix`, `cbpMatrix`, and `rrgMatrix` are row-stochastic with strictly positive diagonal
   entries (`isStochasticMatrix_dasepMatrix`, `isStochasticMatrix_cbpMatrix`,
   `isStochasticMatrix_rrgMatrix`).
3. **Irreducibility**: for all $1 \le p$, $q < n$, and $(u, t) \in (0, 1]^2$, `dasepMatrix`,
   `cbpMatrix`, and `rrgMatrix` are irreducible (`isIrreducible_dasepMatrix`,
   `isIrreducible_cbpMatrix`, `isIrreducible_rrgMatrix`), including the overlapping-bond case
   $n = 2, q = 1$ and the $q = 0$ singleton boundary.
4. **Primitive integer-polynomial stationary vectors and cyclic invariance**: existence and
   uniqueness of the primitive ($\gcd = 1$) stationary vectors `dasepStationaryPoly`,
   `cbpStationaryPoly`, `rrgStationaryPoly` in $\mathbb{Z}[u, t]$, strict positivity of every
   component throughout $(0, 1]^2$ (`dasepStationaryPoly_eval_pos`,
   `cbpStationaryPoly_eval_pos`, `rrgStationaryPoly_eval_pos`), and cyclic-shift invariance
   (`dasepStationaryPoly_cycShift`).

## Main declarations (in `Papers.arxiv_2312_09427`)

* `dasepUℚ`, `dasepTℚ`, `dasepUℤ`, `dasepTℤ`, `dasepUℚ_def`, `dasepTℚ_def`, `dasepUℤ_def`,
  `dasepTℤ_def`, `dasepMatrixPoly`, `cbpMatrixPoly`, `rrgMatrixPoly`, `map_dasepMatrix`,
  `map_cbpMatrix`, `map_rrgMatrix`.
* `isStochasticMatrix_dasepMatrix`, `dasepMatrix_diag_pos`, `isStochasticMatrix_rrgMatrix`,
  `rrgMatrix_diag_pos`, `isStochasticMatrix_cbpMatrix`, `cbpMatrix_diag_pos`.
* `isIrreducible_rrgMatrix`, `isIrreducible_dasepMatrix`, `isIrreducible_cbpMatrix`.
* `dasepBoxLo`, `dasepBoxHi`, `dasepBasePt`, `exists_dasepStationaryPoly`,
  `dasepStationaryPoly`, `dasepStationaryPoly_spec`, `dasepStationaryPoly_eq_of`,
  `dasepStationaryPoly_eval_pos`, `exists_cbpStationaryPoly`, `cbpStationaryPoly`,
  `cbpStationaryPoly_spec`, `cbpStationaryPoly_eq_of`, `cbpStationaryPoly_eval_pos`,
  `exists_rrgStationaryPoly`, `rrgStationaryPoly`, `rrgStationaryPoly_spec`,
  `rrgStationaryPoly_eq_of`, `rrgStationaryPoly_eval_pos`, `dasepStationaryPoly_cycShift`.

## Source correspondence

`dasep.tex` (`arXiv:2312.09427v2`):
* Section 1 (Definition 1.1): `isStochasticMatrix_dasepMatrix`, `isIrreducible_dasepMatrix`,
  `exists_dasepStationaryPoly`, `dasepStationaryPoly`, `dasepStationaryPoly_spec`,
  `dasepStationaryPoly_eq_of`, `dasepStationaryPoly_eval_pos`.
* Section 1: `dasepStationaryPoly_cycShift`.
* Section 2: `isStochasticMatrix_cbpMatrix`, `isIrreducible_cbpMatrix`,
  `exists_cbpStationaryPoly`, `cbpStationaryPoly`, `cbpStationaryPoly_spec`,
  `cbpStationaryPoly_eq_of`, `cbpStationaryPoly_eval_pos`.
* Section 3 (Definition 3.2): `isStochasticMatrix_rrgMatrix`, `isIrreducible_rrgMatrix`,
  `exists_rrgStationaryPoly`, `rrgStationaryPoly`, `rrgStationaryPoly_spec`,
  `rrgStationaryPoly_eq_of`, `rrgStationaryPoly_eval_pos`.

## Formalization Notes

In `dasep.tex`, Definition 1.1 and Definition 2.1 assume $p, q, n$
are positive integers with $q < n$. Row-stochasticity and diagonal positivity hold for all $q < n$
(and irreducibility together with primitive stationary polynomial vectors hold for all $1 \le p$
and $q < n$, including the singleton boundary $q = 0$ and the overlapping-bond case $n = 2, q = 1$),
so the redundant $1 \le q$ hypothesis is omitted.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2312_09427

/-! ### 1. Polynomial parameters and functoriality -/

section PolyParams

/-- Polynomial indeterminate $u = X_0$ in $\mathbb{Q}[u, t]$. -/
noncomputable def dasepUℚ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0

/-- Polynomial indeterminate $t = X_1$ in $\mathbb{Q}[u, t]$. -/
noncomputable def dasepTℚ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1

/-- Polynomial indeterminate $u = X_0$ in $\mathbb{Z}[u, t]$. -/
noncomputable def dasepUℤ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0

/-- Polynomial indeterminate $t = X_1$ in $\mathbb{Z}[u, t]$. -/
noncomputable def dasepTℤ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1

lemma dasepUℚ_def : dasepUℚ = MvPolynomial.X 0 := rfl
lemma dasepTℚ_def : dasepTℚ = MvPolynomial.X 1 := rfl
lemma dasepUℤ_def : dasepUℤ = MvPolynomial.X 0 := rfl
lemma dasepTℤ_def : dasepTℤ = MvPolynomial.X 1 := rfl

@[simp, grind =]
lemma eval_dasepUℚ (x : Fin 2 → ℚ) : MvPolynomial.eval x dasepUℚ = x 0 := by
  rw [dasepUℚ_def, MvPolynomial.eval_X]

@[simp, grind =]
lemma eval_dasepTℚ (x : Fin 2 → ℚ) : MvPolynomial.eval x dasepTℚ = x 1 := by
  rw [dasepTℚ_def, MvPolynomial.eval_X]

@[simp, grind =]
lemma aeval_dasepUℚ {R : Type*} [CommSemiring R] [Algebra ℚ R] (x : Fin 2 → R) :
    MvPolynomial.aeval x dasepUℚ = x 0 := by
  rw [dasepUℚ_def, MvPolynomial.aeval_X]

@[simp, grind =]
lemma aeval_dasepTℚ {R : Type*} [CommSemiring R] [Algebra ℚ R] (x : Fin 2 → R) :
    MvPolynomial.aeval x dasepTℚ = x 1 := by
  rw [dasepTℚ_def, MvPolynomial.aeval_X]

@[grind =]
lemma map_dasepUℤ : dasepUℤ.map (algebraMap ℤ ℚ) = dasepUℚ := by
  rw [dasepUℤ_def, dasepUℚ_def, MvPolynomial.map_X]

@[grind =]
lemma map_dasepTℤ : dasepTℤ.map (algebraMap ℤ ℚ) = dasepTℚ := by
  rw [dasepTℤ_def, dasepTℚ_def, MvPolynomial.map_X]

@[simp, grind =]
lemma map_intCast_dasepUℤ : dasepUℤ.map (Int.castRingHom ℚ) = dasepUℚ := by
  rw [dasepUℤ_def, dasepUℚ_def, MvPolynomial.map_X]

@[simp, grind =]
lemma map_intCast_dasepTℤ : dasepTℤ.map (Int.castRingHom ℚ) = dasepTℚ := by
  rw [dasepTℤ_def, dasepTℚ_def, MvPolynomial.map_X]

/-- Parametric transition matrix of $\mathrm{DASEP}(n, p, q)$ over $\mathbb{Q}[u, t]$. -/
noncomputable def dasepMatrixPoly (n p q : ℕ) :
    Matrix (DASEPState n p q) (DASEPState n p q) (MvPolynomial (Fin 2) ℚ) :=
  dasepMatrix (MvPolynomial (Fin 2) ℚ) dasepUℚ dasepTℚ n p q

/-- Parametric transition matrix of $\mathrm{CBP}(n, p, q)$ over $\mathbb{Q}[u, t]$. -/
noncomputable def cbpMatrixPoly (n p q : ℕ) :
    Matrix (CBPState n p q) (CBPState n p q) (MvPolynomial (Fin 2) ℚ) :=
  cbpMatrix (MvPolynomial (Fin 2) ℚ) dasepUℚ dasepTℚ n p q

/-- Parametric transition matrix of $\mathrm{RRG}(n, p, q)$ over $\mathbb{Q}[u, t]$. -/
noncomputable def rrgMatrixPoly (n p q : ℕ) :
    Matrix (RectDiagram p q) (RectDiagram p q) (MvPolynomial (Fin 2) ℚ) :=
  rrgMatrix (MvPolynomial (Fin 2) ℚ) dasepUℚ n p q

lemma dasepMatrixPoly_def (n p q : ℕ) :
    dasepMatrixPoly n p q = dasepMatrix (MvPolynomial (Fin 2) ℚ) dasepUℚ dasepTℚ n p q := rfl
lemma cbpMatrixPoly_def (n p q : ℕ) :
    cbpMatrixPoly n p q = cbpMatrix (MvPolynomial (Fin 2) ℚ) dasepUℚ dasepTℚ n p q := rfl
lemma rrgMatrixPoly_def (n p q : ℕ) :
    rrgMatrixPoly n p q = rrgMatrix (MvPolynomial (Fin 2) ℚ) dasepUℚ n p q := rfl

end PolyParams

section Functoriality

private lemma trivialBinaryWord_val {n q : ℕ} (hq : q ≤ n) (i : Fin n) :
    (trivialBinaryWord n q hq).1 i = if (i : ℕ) < q then 1 else 0 := rfl

private lemma swapAdj_apply {n : ℕ} (r i : Fin n) :
    swapAdj r i = Equiv.swap r (cycNext r) i := rfl

private lemma dasepOffDiag_eq (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R) (n p q : ℕ)
    (μ ν : DASEPState n p q) :
    dasepOffDiag R u t n p q μ ν = stepScale R n *
      ((∑ r : Fin n, if ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
          if μ.1 (cycNext r) < μ.1 r then t else 1 else 0) +
        (∑ r : Fin n, if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
            ν = upgradeSiteDASEP r μ hpos hle then u else 0) +
        (∑ r : Fin n,
          if ∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge then 1 else 0)) := rfl

private lemma rrgOffDiag_eq (R : Type*) [CommRing R] [Algebra ℚ R] (u : R) (n p q : ℕ)
    (ν lam : RectDiagram p q) :
    rrgOffDiag R u n p q ν lam = stepScale R n *
      ((∑ i ∈ Icc 1 p, if partCoverUp ν lam i then (partMult ν.1 i : R) * u else 0) +
        (∑ i ∈ Icc 1 p, if partCoverDown ν lam i then (partMult ν.1 i : R) else 0)) := rfl

private lemma cbpOffDiag_eq (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R) (n p q : ℕ)
    (x y : CBPState n p q) :
    cbpOffDiag R u t n p q x y =
      if x.1 = y.1 then rrgOffDiag R u n p q x.2 y.2
      else if x.2 = y.2 then stepScale R n * ∑ r : Fin n,
        if y.1 = swapBondWord r x.1 ∧ x.1.1 r ≠ x.1.1 (cycNext r) then
          if x.1.1 (cycNext r) < x.1.1 r then t else 1 else 0
      else 0 := rfl

private lemma map_stepScale {R R' : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing R'] [Algebra ℚ R'] (φ : R →ₐ[ℚ] R') (n : ℕ) :
    φ (stepScale R n) = stepScale R' n := by
  rw [stepScale_def, stepScale_def, φ.commutes]

private lemma map_dasepOffDiag {R R' : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing R'] [Algebra ℚ R'] (φ : R →ₐ[ℚ] R') (u t : R) (n p q : ℕ)
    (μ ν : DASEPState n p q) :
    φ (dasepOffDiag R u t n p q μ ν) = dasepOffDiag R' (φ u) (φ t) n p q μ ν := by
  rw [dasepOffDiag_eq, dasepOffDiag_eq]
  simp only [map_mul, map_add, map_sum, apply_ite φ, map_one, map_zero, map_stepScale]

private lemma map_rrgOffDiag {R R' : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing R'] [Algebra ℚ R'] (φ : R →ₐ[ℚ] R') (u : R) (n p q : ℕ)
    (ν lam : RectDiagram p q) :
    φ (rrgOffDiag R u n p q ν lam) = rrgOffDiag R' (φ u) n p q ν lam := by
  rw [rrgOffDiag_eq, rrgOffDiag_eq]
  simp only [map_mul, map_add, map_sum, apply_ite φ, map_natCast, map_zero, map_stepScale]

private lemma map_cbpOffDiag {R R' : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing R'] [Algebra ℚ R'] (φ : R →ₐ[ℚ] R') (u t : R) (n p q : ℕ)
    (x y : CBPState n p q) :
    φ (cbpOffDiag R u t n p q x y) = cbpOffDiag R' (φ u) (φ t) n p q x y := by
  rw [cbpOffDiag_eq, cbpOffDiag_eq]
  simp only [apply_ite φ, map_rrgOffDiag, map_mul, map_sum, map_one, map_zero, map_stepScale]

/-- Functoriality of `dasepMatrix` under $\mathbb{Q}$-algebra homomorphisms. -/
theorem map_dasepMatrix {R R' : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing R'] [Algebra ℚ R'] (φ : R →ₐ[ℚ] R') (u t : R) (n p q : ℕ) :
    (dasepMatrix R u t n p q).map φ = dasepMatrix R' (φ u) (φ t) n p q := by
  ext μ ν; rw [Matrix.map_apply, dasepMatrix_def, dasepMatrix_def]
  simp only [apply_ite φ, map_sub, map_one, map_sum, map_dasepOffDiag]

/-- Functoriality of `rrgMatrix` under $\mathbb{Q}$-algebra homomorphisms. -/
theorem map_rrgMatrix {R R' : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing R'] [Algebra ℚ R'] (φ : R →ₐ[ℚ] R') (u : R) (n p q : ℕ) :
    (rrgMatrix R u n p q).map φ = rrgMatrix R' (φ u) n p q := by
  ext ν lam; rw [Matrix.map_apply, rrgMatrix_def, rrgMatrix_def]
  simp only [apply_ite φ, map_sub, map_one, map_sum, map_rrgOffDiag]

/-- Functoriality of `cbpMatrix` under $\mathbb{Q}$-algebra homomorphisms. -/
theorem map_cbpMatrix {R R' : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing R'] [Algebra ℚ R'] (φ : R →ₐ[ℚ] R') (u t : R) (n p q : ℕ) :
    (cbpMatrix R u t n p q).map φ = cbpMatrix R' (φ u) (φ t) n p q := by
  ext x y; rw [Matrix.map_apply, cbpMatrix_def, cbpMatrix_def]
  simp only [apply_ite φ, map_sub, map_one, map_sum, map_cbpOffDiag]

@[simp, grind =]
theorem map_aeval_dasepMatrixPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : Fin 2 → R) (n p q : ℕ) :
    (dasepMatrixPoly n p q).map (MvPolynomial.aeval x) = dasepMatrix R (x 0) (x 1) n p q := by
  rw [dasepMatrixPoly_def, map_dasepMatrix (MvPolynomial.aeval x)]
  simp only [aeval_dasepUℚ, aeval_dasepTℚ]

@[simp, grind =]
theorem map_aeval_cbpMatrixPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : Fin 2 → R) (n p q : ℕ) :
    (cbpMatrixPoly n p q).map (MvPolynomial.aeval x) = cbpMatrix R (x 0) (x 1) n p q := by
  rw [cbpMatrixPoly_def, map_cbpMatrix (MvPolynomial.aeval x)]
  simp only [aeval_dasepUℚ, aeval_dasepTℚ]

@[simp, grind =]
theorem map_aeval_rrgMatrixPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : Fin 2 → R) (n p q : ℕ) :
    (rrgMatrixPoly n p q).map (MvPolynomial.aeval x) = rrgMatrix R (x 0) n p q := by
  rw [rrgMatrixPoly_def, map_rrgMatrix (MvPolynomial.aeval x)]
  simp only [aeval_dasepUℚ]

end Functoriality

/-! ### 2. Row-stochasticity and diagonal positivity on `[0, 1]^2` for `q < n` -/

section Stochasticity

private lemma stepScale_real_nonneg (n : ℕ) : (0 : ℝ) ≤ stepScale ℝ n := by
  rw [stepScale_def]
  simp only [eq_ratCast, Rat.cast_inv, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  positivity

private lemma stepScale_real_pos {n : ℕ} (hn : 0 < n) : (0 : ℝ) < stepScale ℝ n := by
  rw [stepScale_def]
  simp only [eq_ratCast, Rat.cast_inv, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  positivity

private lemma stepScale_mul_lt_one {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s < 3 * (n : ℝ)) :
    stepScale ℝ n * s < 1 := by
  rw [stepScale_def]
  simp only [eq_ratCast, Rat.cast_inv, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rwa [inv_mul_lt_iff₀ (by positivity), mul_one]

private lemma sum_ite_unique_le {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    (huniq : ∀ a b, P a → P b → a = b) {c d : ℝ} (hc : c ≤ d) (hd : 0 ≤ d) :
    (∑ a : α, if P a then c else 0) ≤ d := by
  by_cases hex : ∃ a₀ : α, P a₀
  · rcases hex with ⟨a₀, ha₀⟩
    rw [Finset.sum_eq_single a₀
      (fun a _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (huniq a a₀ h ha₀) hne) (by simp),
      ite_eq_left_iff.mpr fun h ↦ absurd ha₀ h]
    exact hc
  · rw [Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨a, h⟩ hex]
    exact hd

/-- Nonnegativity of `dasepOffDiag` over $\mathbb{R}$ for $u, t \ge 0$. -/
lemma dasepOffDiag_nonneg {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (n p q : ℕ)
    (μ ν : DASEPState n p q) : 0 ≤ dasepOffDiag ℝ u t n p q μ ν := by
  rw [dasepOffDiag_eq]
  refine mul_nonneg (stepScale_real_nonneg n) (add_nonneg (add_nonneg ?_ ?_) ?_)
  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- Nonnegativity of `rrgOffDiag` over $\mathbb{R}$ for $u \ge 0$. -/
lemma rrgOffDiag_nonneg {u : ℝ} (hu : 0 ≤ u) (n p q : ℕ) (ν lam : RectDiagram p q) :
    0 ≤ rrgOffDiag ℝ u n p q ν lam := by
  rw [rrgOffDiag_eq]
  refine mul_nonneg (stepScale_real_nonneg n) (add_nonneg ?_ ?_)
  · exact sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) hu; exact le_rfl]
  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]

/-- Nonnegativity of `cbpOffDiag` over $\mathbb{R}$ for $u, t \ge 0$. -/
lemma cbpOffDiag_nonneg {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (n p q : ℕ)
    (x y : CBPState n p q) : 0 ≤ cbpOffDiag ℝ u t n p q x y := by
  rw [cbpOffDiag_eq]; split_ifs
  · exact rrgOffDiag_nonneg hu n p q x.2 y.2
  · exact mul_nonneg (stepScale_real_nonneg n) (sum_nonneg fun _ _ ↦ by split_ifs <;> linarith)
  · exact le_rfl

private lemma sum_swapBond_le {n p q : ℕ} {t : ℝ} (ht1 : t ≤ 1) (μ : DASEPState n p q) :
    (∑ ν' : DASEPState n p q, ∑ r : Fin n,
      if ν' = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
        if μ.1 (cycNext r) < μ.1 r then t else 1 else 0) ≤ (n : ℝ) := by
  rw [sum_comm]
  calc ∑ r : Fin n, ∑ ν' : DASEPState n p q,
        (if ν' = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
          if μ.1 (cycNext r) < μ.1 r then t else 1 else 0)
      ≤ ∑ _r : Fin n, (1 : ℝ) := sum_le_sum fun r _ ↦ sum_ite_unique_le
        (fun _ _ h₁ h₂ ↦ h₁.1.trans h₂.1.symm) (by split_ifs <;> linarith) zero_le_one
    _ = (n : ℝ) := by simp

private lemma sum_dasepOffDiag_le {u t : ℝ} (hu1 : u ≤ 1) (ht1 : t ≤ 1)
    {n p q : ℕ} (μ : DASEPState n p q) :
    ∑ ν' : DASEPState n p q, dasepOffDiag ℝ u t n p q μ ν' ≤
      stepScale ℝ n * ((n : ℝ) + q + q) := by
  simp_rw [dasepOffDiag_eq, ← mul_sum, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (sum_swapBond_le ht1 μ) ?_) ?_)
    (stepScale_real_nonneg n)
  · rw [sum_comm]
    have hterm (r : Fin n) :
        (∑ ν' : DASEPState n p q,
          if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
              ν' = upgradeSiteDASEP r μ hpos hle then u else 0) ≤
          if 0 < μ.1 r then (1 : ℝ) else 0 := by
      by_cases hcond : 0 < μ.1 r ∧ μ.1 r ≤ p - 1
      · exact sum_ite_unique_le (fun _ _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦ h₁.trans h₂.symm)
          (by simp [hcond.1, hu1]) (by split_ifs <;> norm_num)
      · rw [Finset.sum_eq_zero fun ν' _ ↦ ite_eq_right_iff.mpr fun ⟨hp', hl', _⟩ ↦
          absurd ⟨hp', hl'⟩ hcond]
        split_ifs <;> norm_num
    exact (sum_le_sum fun r _ ↦ hterm r).trans_eq (by rw [Finset.sum_boole, μ.2.2])
  · rw [sum_comm]
    have hterm (r : Fin n) :
        (∑ ν' : DASEPState n p q,
          if ∃ (hge : 2 ≤ μ.1 r), ν' = downgradeSiteDASEP r μ hge then (1 : ℝ) else 0) ≤
          if 0 < μ.1 r then (1 : ℝ) else 0 := by
      by_cases hge : 2 ≤ μ.1 r
      · have hpos : 0 < μ.1 r := by omega
        exact sum_ite_unique_le (fun _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ h₁.trans h₂.symm)
          (by simp [hpos]) (by simp [hpos])
      · rw [Finset.sum_eq_zero fun ν' _ ↦ ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ absurd h hge]
        split_ifs <;> norm_num
    exact (sum_le_sum fun r _ ↦ hterm r).trans_eq (by rw [Finset.sum_boole, μ.2.2])

/-- Strictly positive diagonal entry of `dasepMatrix` on $[0, 1]^2$ for $q < n$. -/
theorem dasepMatrix_diag_pos {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {n p q : ℕ} (hqn : q < n) (μ : DASEPState n p q) :
    0 < dasepMatrix ℝ u t n p q μ μ := by
  rw [dasepMatrix_apply_self, sub_pos]
  have herase : ∑ ν' ∈ univ.erase μ, dasepOffDiag ℝ u t n p q μ ν' ≤
      ∑ ν' : DASEPState n p q, dasepOffDiag ℝ u t n p q μ ν' :=
    Finset.sum_le_univ_sum_of_nonneg fun ν' ↦ dasepOffDiag_nonneg hu0 ht0 n p q μ ν'
  refine herase.trans_lt ((sum_dasepOffDiag_le hu1 ht1 μ).trans_lt ?_)
  exact stepScale_mul_lt_one (by omega) (by have : (q : ℝ) < n := Nat.cast_lt.mpr hqn; linarith)

/-- Entrywise nonnegativity of `dasepMatrix` on $[0, 1]^2$ for $q < n$. -/
lemma dasepMatrix_nonneg {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {n p q : ℕ} (hqn : q < n) (μ ν : DASEPState n p q) :
    0 ≤ dasepMatrix ℝ u t n p q μ ν := by
  by_cases hμν : μ = ν
  · subst hμν; exact (dasepMatrix_diag_pos hu0 hu1 ht0 ht1 hqn μ).le
  · rw [dasepMatrix_apply_ne ℝ hμν]; exact dasepOffDiag_nonneg hu0 ht0 n p q μ ν

/-- Row-stochasticity of `dasepMatrix` on $[0, 1]^2$ for $q < n$. -/
theorem isStochasticMatrix_dasepMatrix {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {n p q : ℕ} (hqn : q < n) :
    IsStochasticMatrix (dasepMatrix ℝ u t n p q) :=
  ⟨dasepMatrix_nonneg hu0 hu1 ht0 ht1 hqn, sum_dasepMatrix_row ℝ u t n p q⟩

private lemma partCoverUp_unique_target {p q : ℕ} {ν lam₁ lam₂ : RectDiagram p q} {i : ℕ}
    (h₁ : partCoverUp ν lam₁ i) (h₂ : partCoverUp ν lam₂ i) : lam₁ = lam₂ := by
  obtain ⟨j₁, ⟨hj₁ν, hj₁l, ho₁⟩, _⟩ := h₁
  obtain ⟨j₂, ⟨hj₂ν, hj₂l, ho₂⟩, _⟩ := h₂
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := lam₂.1.rowLen_anti _ _ hlt.le; rw [hj₂l, ho₂ j₁ hne, hj₁ν] at this; omega
    · have := lam₁.1.rowLen_anti _ _ hgt.le; rw [hj₁l, ho₁ j₂ (Ne.symm hne), hj₂ν] at this; omega
  subst hj_eq
  apply (RectDiagram.equivAntitoneTuple p q).injective; apply Subtype.ext; funext r
  rw [RectDiagram.equivAntitoneTuple_apply, RectDiagram.equivAntitoneTuple_apply]
  by_cases hr : r = j₁
  · subst hr; rw [hj₁l, hj₂l]
  · rw [ho₁ r hr, ho₂ r hr]

private lemma partCoverDown_unique_target {p q : ℕ} {ν lam₁ lam₂ : RectDiagram p q} {i : ℕ}
    (h₁ : partCoverDown ν lam₁ i) (h₂ : partCoverDown ν lam₂ i) : lam₁ = lam₂ := by
  obtain ⟨j₁, ⟨hj₁ν, hj₁l, ho₁⟩, _⟩ := h₁
  obtain ⟨j₂, ⟨hj₂ν, hj₂l, ho₂⟩, _⟩ := h₂
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := lam₁.1.rowLen_anti _ _ hlt.le; rw [ho₁ j₂ (Ne.symm hne), hj₂ν] at this; omega
    · have := lam₂.1.rowLen_anti _ _ hgt.le; rw [ho₂ j₁ hne, hj₁ν] at this; omega
  subst hj_eq
  apply (RectDiagram.equivAntitoneTuple p q).injective; apply Subtype.ext; funext r
  rw [RectDiagram.equivAntitoneTuple_apply, RectDiagram.equivAntitoneTuple_apply]
  by_cases hr : r = j₁
  · subst hr; omega
  · rw [ho₁ r hr, ho₂ r hr]

private lemma sum_rrgOffDiag_le {u : ℝ} (hu1 : u ≤ 1) {n p q : ℕ} (ν : RectDiagram p q) :
    ∑ lam : RectDiagram p q, rrgOffDiag ℝ u n p q ν lam ≤ stepScale ℝ n * ((q : ℝ) + q) := by
  simp_rw [rrgOffDiag_eq, ← mul_sum, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (stepScale_real_nonneg n)
  · rw [sum_comm]
    refine (sum_le_sum fun i _ ↦ sum_ite_unique_le
      (fun _ _ h₁ h₂ ↦ partCoverUp_unique_target h₁ h₂)
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hu1) (Nat.cast_nonneg _)).trans_eq ?_
    norm_cast; exact sum_partMult_Icc ν
  · rw [sum_comm]
    refine (sum_le_sum fun i _ ↦ sum_ite_unique_le
      (fun _ _ h₁ h₂ ↦ partCoverDown_unique_target h₁ h₂)
      le_rfl (Nat.cast_nonneg _)).trans_eq ?_
    norm_cast; exact sum_partMult_Icc ν

/-- Strictly positive diagonal entry of `rrgMatrix` for $u \in [0, 1]$ and $q < n$. -/
theorem rrgMatrix_diag_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {n p q : ℕ} (hqn : q < n)
    (ν : RectDiagram p q) : 0 < rrgMatrix ℝ u n p q ν ν := by
  rw [rrgMatrix_apply_self, sub_pos]
  have herase : ∑ lam' ∈ univ.erase ν, rrgOffDiag ℝ u n p q ν lam' ≤
      ∑ lam' : RectDiagram p q, rrgOffDiag ℝ u n p q ν lam' :=
    Finset.sum_le_univ_sum_of_nonneg fun lam' ↦ rrgOffDiag_nonneg hu0 n p q ν lam'
  refine herase.trans_lt ((sum_rrgOffDiag_le hu1 ν).trans_lt ?_)
  exact stepScale_mul_lt_one (by omega) (by have : (q : ℝ) < n := Nat.cast_lt.mpr hqn; linarith)

/-- Entrywise nonnegativity of `rrgMatrix` for $u \in [0, 1]$ and $q < n$. -/
lemma rrgMatrix_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {n p q : ℕ} (hqn : q < n)
    (ν lam : RectDiagram p q) : 0 ≤ rrgMatrix ℝ u n p q ν lam := by
  by_cases hνlam : ν = lam
  · subst hνlam; exact (rrgMatrix_diag_pos hu0 hu1 hqn ν).le
  · rw [rrgMatrix_apply_ne ℝ hνlam]; exact rrgOffDiag_nonneg hu0 n p q ν lam

/-- Row-stochasticity of `rrgMatrix` for $u \in [0, 1]$ and $q < n$. -/
theorem isStochasticMatrix_rrgMatrix {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {n p q : ℕ}
    (hqn : q < n) : IsStochasticMatrix (rrgMatrix ℝ u n p q) :=
  ⟨rrgMatrix_nonneg hu0 hu1 hqn, sum_rrgMatrix_row ℝ u n p q⟩

/-- Strictly positive diagonal entry of `cbpMatrix` on $[0, 1]^2$ for $q < n$. -/
theorem cbpMatrix_diag_pos {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {n p q : ℕ} (hqn : q < n) (x : CBPState n p q) :
    0 < cbpMatrix ℝ u t n p q x x := by
  rw [cbpMatrix_apply_self, sub_pos]
  have herase : ∑ y' ∈ univ.erase x, cbpOffDiag ℝ u t n p q x y' ≤
      ∑ y' : CBPState n p q, cbpOffDiag ℝ u t n p q x y' :=
    Finset.sum_le_univ_sum_of_nonneg fun y' ↦ cbpOffDiag_nonneg hu0 ht0 n p q x y'
  have hpt (y' : CBPState n p q) : cbpOffDiag ℝ u t n p q x y' ≤
      (if x.1 = y'.1 then rrgOffDiag ℝ u n p q x.2 y'.2 else 0) +
        (if x.2 = y'.2 then stepScale ℝ n * ∑ r : Fin n,
          if y'.1 = swapBondWord r x.1 ∧ x.1.1 r ≠ x.1.1 (cycNext r) then
            if x.1.1 (cycNext r) < x.1.1 r then t else 1 else 0 else 0) := by
    rw [cbpOffDiag_eq]
    have h1 := rrgOffDiag_nonneg hu0 n p q x.2 y'.2
    have h2 : 0 ≤ stepScale ℝ n * ∑ r : Fin n,
        if y'.1 = swapBondWord r x.1 ∧ x.1.1 r ≠ x.1.1 (cycNext r) then
          if x.1.1 (cycNext r) < x.1.1 r then t else 1 else 0 :=
      mul_nonneg (stepScale_real_nonneg n) (sum_nonneg fun _ _ ↦ by split_ifs <;> linarith)
    split_ifs <;> linarith
  have hsum_bd : ∑ y' : CBPState n p q, cbpOffDiag ℝ u t n p q x y' ≤
      stepScale ℝ n * ((q : ℝ) + q + n) := by
    refine (sum_le_sum fun y' _ ↦ hpt y').trans ?_
    rw [sum_add_distrib, show stepScale ℝ n * ((q : ℝ) + q + n) =
      stepScale ℝ n * ((q : ℝ) + q) + stepScale ℝ n * (n : ℝ) by ring]
    refine add_le_add ?_ ?_
    · rw [Fintype.sum_prod_type]
      have hite (w' : BinaryWord n q) :
          (∑ lam' : RectDiagram p q, if x.1 = w' then rrgOffDiag ℝ u n p q x.2 lam' else 0) =
            if x.1 = w' then ∑ lam' : RectDiagram p q, rrgOffDiag ℝ u n p q x.2 lam' else 0 := by
        split_ifs <;> simp
      simp only [hite, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
      exact sum_rrgOffDiag_le hu1 x.2
    · rw [Fintype.sum_prod_type, sum_comm]
      have hite (lam' : RectDiagram p q) :
          (∑ w' : BinaryWord n q, if x.2 = lam' then stepScale ℝ n * ∑ r : Fin n,
              if w' = swapBondWord r x.1 ∧ x.1.1 r ≠ x.1.1 (cycNext r) then
                if x.1.1 (cycNext r) < x.1.1 r then t else 1 else 0 else 0) =
            if x.2 = lam' then stepScale ℝ n * ∑ w' : BinaryWord n q, ∑ r : Fin n,
              if w' = swapBondWord r x.1 ∧ x.1.1 r ≠ x.1.1 (cycNext r) then
                if x.1.1 (cycNext r) < x.1.1 r then t else 1 else 0 else 0 := by
        split_ifs <;> simp [mul_sum]
      simp only [hite, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (sum_swapBond_le (p := 1) ht1 x.1) (stepScale_real_nonneg n)
  refine herase.trans_lt (hsum_bd.trans_lt ?_)
  exact stepScale_mul_lt_one (by omega) (by have : (q : ℝ) < n := Nat.cast_lt.mpr hqn; linarith)

/-- Entrywise nonnegativity of `cbpMatrix` on $[0, 1]^2$ for $q < n$. -/
lemma cbpMatrix_nonneg {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {n p q : ℕ} (hqn : q < n) (x y : CBPState n p q) :
    0 ≤ cbpMatrix ℝ u t n p q x y := by
  by_cases hxy : x = y
  · subst hxy; exact (cbpMatrix_diag_pos hu0 hu1 ht0 ht1 hqn x).le
  · rw [cbpMatrix_apply_ne ℝ hxy]; exact cbpOffDiag_nonneg hu0 ht0 n p q x y

/-- Row-stochasticity of `cbpMatrix` on $[0, 1]^2$ for $q < n$. -/
theorem isStochasticMatrix_cbpMatrix {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {n p q : ℕ} (hqn : q < n) :
    IsStochasticMatrix (cbpMatrix ℝ u t n p q) :=
  ⟨cbpMatrix_nonneg hu0 hu1 ht0 ht1 hqn, sum_cbpMatrix_row ℝ u t n p q⟩

end Stochasticity

/-! ### 3. Irreducibility on `(0, 1]^2` for `1 ≤ p` and `q < n` -/

section Irreducibility

private lemma partMult_pos_of_exists_rowLen {p q : ℕ} {ν : RectDiagram p q} {i : ℕ}
    (h : ∃ j : Fin q, ν.1.rowLen j = i) : 0 < partMult ν.1 i := by
  rw [partMult_eq_card_filter, Finset.card_pos]
  rcases h with ⟨j, hj⟩; exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩

private lemma rrgMatrix_partCoverUp_pos {u : ℝ} (hu0 : 0 < u) {n p q : ℕ} (hn : 0 < n)
    {ν lam : RectDiagram p q} {i : ℕ} (h : partCoverUp ν lam i) :
    0 < rrgMatrix ℝ u n p q ν lam := by
  rw [rrgMatrix_apply_of_partCoverUp ℝ h]
  rcases h with ⟨j, ⟨hjν, _, _⟩, _⟩
  exact mul_pos (stepScale_real_pos hn)
    (mul_pos (Nat.cast_pos.mpr (partMult_pos_of_exists_rowLen ⟨j, hjν⟩)) hu0)

private lemma rrgMatrix_partCoverDown_pos {u : ℝ} {n p q : ℕ} (hn : 0 < n)
    {ν lam : RectDiagram p q} {i : ℕ} (h : partCoverDown ν lam i) :
    0 < rrgMatrix ℝ u n p q ν lam := by
  rw [rrgMatrix_apply_of_partCoverDown ℝ h]
  rcases h with ⟨j, ⟨hjν, _, _⟩, _⟩
  exact mul_pos (stepScale_real_pos hn) (Nat.cast_pos.mpr (partMult_pos_of_exists_rowLen ⟨j, hjν⟩))

private lemma exists_partCoverDown_of_ne {p q : ℕ} (hp : 1 ≤ p) {lam : RectDiagram p q}
    (hne : lam ≠ trivialRectDiagram p q hp) :
    ∃ (lam' : RectDiagram p q) (i : ℕ),
      partCoverDown lam lam' i ∧ lam'.1.card + 1 = lam.1.card := by
  classical
  let S : Finset (Fin q) := univ.filter fun j : Fin q ↦ 2 ≤ lam.1.rowLen j
  have hS : S.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE; apply hne
    apply (RectDiagram.equivAntitoneTuple p q).injective; apply Subtype.ext; funext r
    rw [RectDiagram.equivAntitoneTuple_apply, RectDiagram.equivAntitoneTuple_apply,
      rowLen_trivialRectDiagram]
    have h1 := RectDiagram.one_le_rowLen lam r
    have h2 : ¬ 2 ≤ lam.1.rowLen r := fun hle ↦ by
      have : r ∈ S := mem_filter.mpr ⟨mem_univ r, hle⟩; rw [hE] at this; simp at this
    omega
  let j₀ : Fin q := S.max' hS
  have hj₀ : 2 ≤ lam.1.rowLen j₀ := (mem_filter.mp (S.max'_mem hS)).2
  let f : Fin q → ℕ := Function.update (fun r : Fin q ↦ lam.1.rowLen r) j₀ (lam.1.rowLen j₀ - 1)
  have hf_anti : Antitone f := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · by_cases ha : a = j₀
      · subst ha
        have hbnot : b ∉ S := fun hbS ↦ (S.le_max' b hbS).not_gt hlt
        have hb1 : lam.1.rowLen b = 1 := by
          have := RectDiagram.one_le_rowLen lam b
          have : lam.1.rowLen b < 2 := by
            by_contra! hge; exact hbnot (mem_filter.mpr ⟨mem_univ b, hge⟩)
          omega
        simp only [f, Function.update_self, Function.update_of_ne hlt.ne', hb1]; omega
      · by_cases hb : b = j₀
        · subst hb; simp only [f, Function.update_self, Function.update_of_ne ha]
          exact (Nat.sub_le _ 1).trans (lam.1.rowLen_anti _ _ hlt.le)
        · simp only [f, Function.update_of_ne ha, Function.update_of_ne hb]
          exact lam.1.rowLen_anti _ _ hlt.le
  have hf_bd : ∀ r : Fin q, 1 ≤ f r ∧ f r ≤ p := fun r ↦ by
    by_cases hr : r = j₀
    · subst hr; have := RectDiagram.rowLen_le lam j₀; simp only [f, Function.update_self]; omega
    · simp only [f, Function.update_of_ne hr]
      exact ⟨RectDiagram.one_le_rowLen lam r, RectDiagram.rowLen_le lam r⟩
  let lam' : RectDiagram p q := (RectDiagram.equivAntitoneTuple p q).symm ⟨f, hf_anti, hf_bd⟩
  have hrow' (r : Fin q) : lam'.1.rowLen r = f r := by
    rw [← RectDiagram.equivAntitoneTuple_apply p q lam' r]; simp [lam']
  have hcov : partCoverDown lam lam' (lam.1.rowLen j₀) := by
    refine ⟨j₀, ⟨rfl, ?_, fun k hk ↦ ?_⟩, ?_⟩
    · rw [hrow' j₀]; simp only [f, Function.update_self]; omega
    · rw [hrow' k]; simp only [f, Function.update_of_ne hk]
    · rintro y ⟨hy1, hy2, _⟩; by_contra hne'
      have : lam'.1.rowLen y = lam.1.rowLen y := by
        rw [hrow' y]; simp only [f, Function.update_of_ne hne']
      omega
  exact ⟨lam', lam.1.rowLen j₀, hcov, (partMult_of_partCoverDown hcov).2.2.1.symm⟩

private lemma rectDiagram_reach_trivial {p q : ℕ} (hp : 1 ≤ p)
    {R_rel : RectDiagram p q → RectDiagram p q → Prop}
    (hdn : ∀ {ν lam : RectDiagram p q} {i : ℕ}, partCoverDown ν lam i → R_rel ν lam)
    (hup : ∀ {ν lam : RectDiagram p q} {i : ℕ}, partCoverUp ν lam i → R_rel ν lam)
    (hrefl : ∀ lam, R_rel lam lam)
    (htrans : ∀ {a b c}, R_rel a b → R_rel b c → R_rel a c)
    (lam : RectDiagram p q) :
    R_rel lam (trivialRectDiagram p q hp) ∧ R_rel (trivialRectDiagram p q hp) lam := by
  let triv := trivialRectDiagram p q hp
  have aux : ∀ k : ℕ, ∀ x : RectDiagram p q, x.1.card ≤ k → R_rel x triv ∧ R_rel triv x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have heq : x = triv := by
        by_contra h; obtain ⟨_, _, _, hlt⟩ := exists_partCoverDown_of_ne hp h; omega
      subst heq; exact ⟨hrefl triv, hrefl triv⟩
    | succ k ih =>
      intro x hx
      by_cases heq : x = triv
      · subst heq; exact ⟨hrefl triv, hrefl triv⟩
      · obtain ⟨x', i, hcov, hcard'⟩ := exists_partCoverDown_of_ne hp heq
        obtain ⟨_, hcov_up⟩ := (partCoverDown_iff_partCoverUp x x' i).mp hcov
        obtain ⟨ih1, ih2⟩ := ih x' (by omega)
        exact ⟨htrans (hdn hcov) ih1, htrans ih2 (hup hcov_up)⟩
  exact aux lam.1.card lam le_rfl

/-- Irreducibility of `rrgMatrix` for $u \in (0, 1]$, $1 \le p$, and $q < n$. -/
theorem isIrreducible_rrgMatrix {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) {n p q : ℕ} (hp : 1 ≤ p)
    (hqn : q < n) : (rrgMatrix ℝ u n p q).IsIrreducible := by
  have hn0 : 0 < n := by omega
  have hnn : ∀ ν lam, 0 ≤ rrgMatrix ℝ u n p q ν lam := rrgMatrix_nonneg hu0.le hu1 hqn
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  have hreach := rectDiagram_reach_trivial hp
    (R_rel := fun ν lam ↦ Matrix.HasAccess (rrgMatrix ℝ u n p q) ν lam)
    (fun h ↦ Matrix.hasAccess_of_pos (rrgMatrix_partCoverDown_pos hn0 h))
    (fun h ↦ Matrix.hasAccess_of_pos (rrgMatrix_partCoverUp_pos hu0 hn0 h))
    (fun lam ↦ Matrix.hasAccess_of_pos (rrgMatrix_diag_pos hu0.le hu1 hqn lam))
    (fun hab hbc ↦ hab.trans hnn hbc)
  intro ν lam
  exact (hreach ν).1.trans hnn (hreach lam).2

private lemma exists_swap_zero_one_of_ne_trivialBinaryWord {n q : ℕ} (hq : q ≤ n)
    {w : BinaryWord n q} (hne : w ≠ trivialBinaryWord n q hq) :
    ∃ r : Fin n, r.1 + 1 < n ∧ w.1 r = 0 ∧ w.1 (cycNext r) = 1 := by
  by_contra hno; push Not at hno
  have hstep : ∀ d (a : Fin n) (h : a.1 + d < n), w.1 ⟨a.1 + d, h⟩ ≤ w.1 a := by
    intro d; induction d with
    | zero => intro a _; exact le_rfl
    | succ d ih =>
      intro a h
      let prev : Fin n := ⟨a.1 + d, by omega⟩
      have hcyc : cycNext prev = ⟨a.1 + (d + 1), h⟩ := by
        ext; simp [prev, val_cycNext, Nat.mod_eq_of_lt h, add_assoc]
      have h01 := hno prev (by dsimp [prev]; omega)
      have hbd1 := w.2.1 prev; have hbd2 := w.2.1 ⟨a.1 + (d + 1), h⟩
      rw [hcyc] at h01
      dsimp [prev] at h01 hbd1
      exact le_trans (by omega) (ih a (by omega))
  have hanti : Antitone (fun i : Fin n ↦ w.1 i) := fun a b hab ↦ by
    have hab' : a.1 ≤ b.1 := Fin.le_def.mp hab
    have h : a.1 + (b.1 - a.1) < n := by have := b.isLt; omega
    have heq : (⟨a.1 + (b.1 - a.1), h⟩ : Fin n) = b := Fin.ext (Nat.add_sub_of_le hab')
    exact heq ▸ hstep (b.1 - a.1) a h
  apply hne
  let S : Finset (Fin n) := univ.filter fun i : Fin n ↦ 0 < w.1 i
  let T : Finset (Fin n) := univ.filter fun i : Fin n ↦ (i : ℕ) < q
  have hST : S ⊆ T := fun i hi ↦ mem_filter.mpr ⟨mem_univ i, by
    by_contra! hge
    have hsub : ∀ j : Fin n, (j : ℕ) ≤ (i : ℕ) → j ∈ S := fun j hji ↦
      mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hi).2.trans_le (hanti hji)⟩
    have hcard_le : (univ.filter fun j : Fin n ↦ (j : ℕ) ≤ (i : ℕ)).card ≤ S.card :=
      Finset.card_le_card fun j hj ↦ hsub j (mem_filter.mp hj).2
    have hcard_rng : (univ.filter fun j : Fin n ↦ (j : ℕ) ≤ (i : ℕ)).card = (i : ℕ) + 1 := by
      rw [← Finset.card_range ((i : ℕ) + 1)]
      refine Finset.card_bij (fun (j : Fin n) _ ↦ (j : ℕ)) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ?_)
      · rw [mem_filter] at hj; exact mem_range.mpr (by omega)
      · have halt : a < (i : ℕ) + 1 := mem_range.mp ha
        exact ⟨⟨a, halt.trans_le i.isLt⟩, mem_filter.mpr ⟨mem_univ _, by simp; omega⟩, rfl⟩
    have hSw : S.card = q := w.2.2; omega⟩
  have hS_eq : S = T := by
    refine Finset.eq_of_subset_of_card_le hST ?_
    have hTc : T.card = q := by
      rw [← Finset.card_range q]
      refine Finset.card_bij (fun (j : Fin n) _ ↦ (j : ℕ)) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ?_)
      · rw [mem_filter] at hj; exact mem_range.mpr hj.2
      · exact ⟨⟨a, (mem_range.mp ha).trans_le hq⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp ha⟩, rfl⟩
    rw [hTc, w.2.2]
  ext i; rw [trivialBinaryWord_val]; have hbd := w.2.1 i
  by_cases hi : (i : ℕ) < q
  · have hiT : i ∈ T := mem_filter.mpr ⟨mem_univ i, hi⟩
    have hiS : i ∈ S := hS_eq ▸ hiT
    have := (mem_filter.mp hiS).2; simp only [hi, ↓reduceIte]; omega
  · have hiT : i ∉ T := fun h ↦ hi (mem_filter.mp h).2
    have hiS : i ∉ S := fun h ↦ hiT (hS_eq ▸ h)
    have : ¬ 0 < w.1 i := fun h ↦ hiS (mem_filter.mpr ⟨mem_univ i, h⟩)
    simp only [hi, ↓reduceIte]; omega

private lemma invWeight_swapBondWord_lt {n q : ℕ} {w : BinaryWord n q} {r : Fin n}
    (hr : r.1 + 1 < n) (h0 : w.1 r = 0) (h1 : w.1 (cycNext r) = 1) :
    (∑ i : Fin n, if 0 < (swapBondWord r w).1 i then (i : ℕ) else 0) <
      ∑ i : Fin n, if 0 < w.1 i then (i : ℕ) else 0 := by
  let r' := cycNext r
  have hne : r ≠ r' := fun h ↦ by
    have := congrArg Fin.val h; simp [r', val_cycNext, Nat.mod_eq_of_lt hr] at this
  let f : BinaryWord n q → Fin n → ℕ := fun x i ↦ if 0 < x.1 i then (i : ℕ) else 0
  have hsplit (x : BinaryWord n q) : ∑ i : Fin n, f x i =
      f x r + f x r' + ∑ i ∈ (univ.erase r).erase r', f x i := by
    rw [← add_sum_erase (univ : Finset (Fin n)) (f x) (mem_univ r),
      ← add_sum_erase ((univ : Finset (Fin n)).erase r) (f x)
        (mem_erase.mpr ⟨hne.symm, mem_univ r'⟩)]
    ring
  have hrest : ∑ i ∈ (univ.erase r).erase r', f (swapBondWord r w) i =
      ∑ i ∈ (univ.erase r).erase r', f w i := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hir' : i ≠ r' := (mem_erase.mp hi).1
    have hir : i ≠ r := (mem_erase.mp (mem_erase.mp hi).2).1
    simp only [f, swapBondWord_val, swapAdj_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hir (show i ≠ cycNext r from hir')]
  have hfr : f (swapBondWord r w) r = r.1 := by
    simp [f, swapBondWord_val, swapAdj_apply, h1]
  have hfr' : f (swapBondWord r w) r' = 0 := by
    simp [f, r', swapBondWord_val, swapAdj_apply, h0]
  have hwr : f w r = 0 := by simp [f, h0]
  have hwr' : f w r' = r.1 + 1 := by simp [f, r', h1, val_cycNext, Nat.mod_eq_of_lt hr]
  change ∑ i : Fin n, f (swapBondWord r w) i < ∑ i : Fin n, f w i
  rw [hsplit (swapBondWord r w), hsplit w, hrest, hfr, hfr', hwr, hwr']
  omega

private lemma binaryWord_reach_trivial {n q : ℕ} (hq : q ≤ n)
    {R_rel : BinaryWord n q → BinaryWord n q → Prop}
    (hswap : ∀ (w : BinaryWord n q) (r : Fin n),
      w.1 r ≠ w.1 (cycNext r) → R_rel w (swapBondWord r w))
    (hrefl : ∀ w, R_rel w w)
    (htrans : ∀ {a b c}, R_rel a b → R_rel b c → R_rel a c)
    (w : BinaryWord n q) :
    R_rel w (trivialBinaryWord n q hq) ∧ R_rel (trivialBinaryWord n q hq) w := by
  let weight : BinaryWord n q → ℕ := fun x ↦ ∑ i : Fin n, if 0 < x.1 i then (i : ℕ) else 0
  have aux : ∀ k : ℕ, ∀ x : BinaryWord n q, weight x ≤ k →
      R_rel x (trivialBinaryWord n q hq) ∧ R_rel (trivialBinaryWord n q hq) x := by
    intro k; induction k with
    | zero =>
      intro x hk; by_cases heq : x = trivialBinaryWord n q hq
      · subst heq; exact ⟨hrefl _, hrefl _⟩
      · obtain ⟨r, hr, h0, h1⟩ := exists_swap_zero_one_of_ne_trivialBinaryWord hq heq
        have hlt := invWeight_swapBondWord_lt hr h0 h1
        change weight (swapBondWord r x) < weight x at hlt; omega
    | succ k ih =>
      intro x hk; by_cases heq : x = trivialBinaryWord n q hq
      · subst heq; exact ⟨hrefl _, hrefl _⟩
      · obtain ⟨r, hr, h0, h1⟩ := exists_swap_zero_one_of_ne_trivialBinaryWord hq heq
        have hlt := invWeight_swapBondWord_lt hr h0 h1
        change weight (swapBondWord r x) < weight x at hlt
        obtain ⟨ih1, ih2⟩ := ih (swapBondWord r x) (by omega)
        have hne' : (swapBondWord r x).1 r ≠ (swapBondWord r x).1 (cycNext r) := by
          simp [swapBondWord_val, swapAdj_apply, h0, h1]
        have hinv : swapBondWord r (swapBondWord r x) = x := by
          ext i; simp [swapBondWord_val, swapAdj_apply]
        have hb : R_rel (swapBondWord r x) x := by
          have h := hswap (swapBondWord r x) r hne'
          rwa [hinv] at h
        exact ⟨htrans (hswap x r (by omega)) ih1, htrans ih2 hb⟩
  exact aux (weight w) w le_rfl

private lemma dasepMatrix_swapBond_pos {u t : ℝ} (hu0 : 0 ≤ u) (ht0 : 0 < t) {n p q : ℕ}
    (hn : 0 < n) {μ : DASEPState n p q} {r₀ : Fin n} (hne : μ.1 r₀ ≠ μ.1 (cycNext r₀)) :
    0 < dasepMatrix ℝ u t n p q μ (swapBondDASEP r₀ μ) := by
  have hst : μ ≠ swapBondDASEP r₀ μ := fun h ↦ hne <| by
    simpa [swapBondDASEP_val, swapAdj_apply] using congrArg (fun x : DASEPState n p q ↦ x.1 r₀) h
  rw [dasepMatrix_apply_ne ℝ hst, dasepOffDiag_eq]
  refine mul_pos (stepScale_real_pos hn)
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ?_ ?_) ?_)
  · refine Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> linarith) ⟨r₀, mem_univ r₀, ?_⟩
    simp only [hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; split_ifs <;> linarith
  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma dasepMatrix_upgradeSite_pos {u t : ℝ} (hu0 : 0 < u) (ht0 : 0 ≤ t) {n p q : ℕ}
    (hn : 0 < n) (μ : DASEPState n p q) (r₀ : Fin n) (hpos : 0 < μ.1 r₀)
    (hle : μ.1 r₀ ≤ p - 1) :
    0 < dasepMatrix ℝ u t n p q μ (upgradeSiteDASEP r₀ μ hpos hle) := by
  have hst : μ ≠ upgradeSiteDASEP r₀ μ hpos hle := fun h ↦ by
    have := congrArg (fun x : DASEPState n p q ↦ x.1 r₀) h; simp at this
  rw [dasepMatrix_apply_ne ℝ hst, dasepOffDiag_eq]
  refine mul_pos (stepScale_real_pos hn)
    (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos ?_ ?_) ?_)
  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
  · refine Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> linarith) ⟨r₀, mem_univ r₀, ?_⟩
    rw [ite_eq_left_iff.mpr fun hn' ↦ absurd ⟨hpos, hle, rfl⟩ hn']; exact hu0
  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma dasepMatrix_downgradeSite_pos {u t : ℝ} (hu0 : 0 ≤ u) (ht0 : 0 ≤ t) {n p q : ℕ}
    (hn : 0 < n) (μ : DASEPState n p q) (r₀ : Fin n) (hge : 2 ≤ μ.1 r₀) :
    0 < dasepMatrix ℝ u t n p q μ (downgradeSiteDASEP r₀ μ hge) := by
  have hst : μ ≠ downgradeSiteDASEP r₀ μ hge := fun h ↦ by
    have := congrArg (fun x : DASEPState n p q ↦ x.1 r₀) h; simp at this; omega
  rw [dasepMatrix_apply_ne ℝ hst, dasepOffDiag_eq]
  refine mul_pos (stepScale_real_pos hn) (add_pos_of_nonneg_of_pos (add_nonneg ?_ ?_) ?_)
  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
  · exact sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
  · refine Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num) ⟨r₀, mem_univ r₀, ?_⟩
    rw [ite_eq_left_iff.mpr fun hn' ↦ absurd ⟨hge, rfl⟩ hn']; norm_num

private lemma sum_downgradeSiteDASEP_val {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q)
    (hge : 2 ≤ μ.1 r) :
    ∑ i : Fin n, (downgradeSiteDASEP r μ hge).1 i + 1 = ∑ i : Fin n, μ.1 i := by
  rw [← add_sum_erase univ (fun i ↦ (downgradeSiteDASEP r μ hge).1 i) (mem_univ r),
    ← add_sum_erase univ (fun i ↦ μ.1 i) (mem_univ r)]
  simp only [downgradeSiteDASEP_val, ↓reduceIte]
  have hc : ∑ i ∈ univ.erase r, (if i = r then μ.1 r - 1 else μ.1 i) =
      ∑ i ∈ univ.erase r, μ.1 i :=
    sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_mem_erase hi)
  rw [hc]
  omega

/-- Irreducibility of `dasepMatrix` on $(0, 1]^2$ for $1 \le p$ and $q < n$. -/
theorem isIrreducible_dasepMatrix {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (ht0 : 0 < t)
    (ht1 : t ≤ 1) {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    (dasepMatrix ℝ u t n p q).IsIrreducible := by
  have hn0 : 0 < n := by omega
  have hnn : ∀ μ ν, 0 ≤ dasepMatrix ℝ u t n p q μ ν :=
    dasepMatrix_nonneg hu0.le hu1 ht0.le ht1 hqn
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  let M := dasepMatrix ℝ u t n p q
  have hword_reach : ∀ k : ℕ, ∀ μ : DASEPState n p q, (∑ i : Fin n, μ.1 i) ≤ k →
      Matrix.HasAccess M μ ((dasepToWord μ).toDASEPState hp) ∧
        Matrix.HasAccess M ((dasepToWord μ).toDASEPState hp) μ := by
    intro k; induction k with
    | zero =>
      intro μ hk
      have heq : μ = (dasepToWord μ).toDASEPState hp := by
        ext r; have hle := single_le_sum (f := fun i : Fin n ↦ μ.1 i) (fun _ _ ↦ Nat.zero_le _)
          (mem_univ r)
        simp only [BinaryWord.toDASEPState_val, dasepToWord_val]; split_ifs <;> omega
      rw [← heq]
      have hs := Matrix.hasAccess_of_pos (dasepMatrix_diag_pos hu0.le hu1 ht0.le ht1 hqn μ)
      exact ⟨hs, hs⟩
    | succ k ih =>
      intro μ hk; by_cases hle1 : ∀ r : Fin n, μ.1 r ≤ 1
      · have heq : μ = (dasepToWord μ).toDASEPState hp := by
          ext r; have := hle1 r; simp only [BinaryWord.toDASEPState_val, dasepToWord_val]
          split_ifs <;> omega
        rw [← heq]
        have hs := Matrix.hasAccess_of_pos (dasepMatrix_diag_pos hu0.le hu1 ht0.le ht1 hqn μ)
        exact ⟨hs, hs⟩
      · push Not at hle1; rcases hle1 with ⟨r, hr⟩
        have hge : 2 ≤ μ.1 r := hr
        let μ' := downgradeSiteDASEP r μ hge
        have hsum' := sum_downgradeSiteDASEP_val r μ hge
        change ∑ i : Fin n, μ'.1 i + 1 = ∑ i : Fin n, μ.1 i at hsum'
        have hw_eq : dasepToWord μ' = dasepToWord μ := by
          ext i; by_cases hir : i = r
          · subst hir; simp only [dasepToWord_val, μ', downgradeSiteDASEP_val, ↓reduceIte]
            have h1 : 0 < μ.1 i - 1 := by omega
            have h2 : 0 < μ.1 i := by omega
            simp [h1, h2]
          · simp only [dasepToWord_val, μ', downgradeSiteDASEP_val, hir, ↓reduceIte]
        have hpos' : 0 < μ'.1 r := by simp [μ', downgradeSiteDASEP_val]; omega
        have hle' : μ'.1 r ≤ p - 1 := by
          have := μ.2.1 r; simp only [μ', downgradeSiteDASEP_val, ↓reduceIte]; omega
        have hup_eq : upgradeSiteDASEP r μ' hpos' hle' = μ := by
          ext i; by_cases hir : i = r
          · subst hir
            simp only [upgradeSiteDASEP_val, μ', downgradeSiteDASEP_val, ↓reduceIte]; omega
          · simp only [upgradeSiteDASEP_val, μ', downgradeSiteDASEP_val, hir, ↓reduceIte]
        have hs1 :=
          Matrix.hasAccess_of_pos (dasepMatrix_downgradeSite_pos hu0.le ht0.le hn0 μ r hge)
        have hs2 : Matrix.HasAccess M μ' μ := by
          have h := dasepMatrix_upgradeSite_pos hu0 ht0.le hn0 μ' r hpos' hle'
          rw [hup_eq] at h; exact Matrix.hasAccess_of_pos h
        obtain ⟨ih1, ih2⟩ := ih μ' (by omega)
        rw [hw_eq] at ih1 ih2
        exact ⟨hs1.trans hnn ih1, ih2.trans hnn hs2⟩
  have htriv_reach : ∀ w : BinaryWord n q,
      Matrix.HasAccess M (w.toDASEPState hp) ((trivialBinaryWord n q hqn.le).toDASEPState hp) ∧
        Matrix.HasAccess M ((trivialBinaryWord n q hqn.le).toDASEPState hp) (w.toDASEPState hp) :=
    binaryWord_reach_trivial hqn.le
      (R_rel := fun w₁ w₂ ↦ Matrix.HasAccess M (w₁.toDASEPState hp) (w₂.toDASEPState hp))
      (fun w r hne ↦ by
        have hsw : swapBondDASEP r (w.toDASEPState hp) = (swapBondWord r w).toDASEPState hp := by
          ext i; simp [swapBondDASEP_val, swapBondWord_val]
        have hpos : 0 < M (w.toDASEPState hp) (swapBondDASEP r (w.toDASEPState hp)) :=
          dasepMatrix_swapBond_pos hu0.le ht0 hn0 (by simpa [M] using hne)
        rw [hsw] at hpos; exact Matrix.hasAccess_of_pos hpos)
      (fun w ↦ Matrix.hasAccess_of_pos (dasepMatrix_diag_pos hu0.le hu1 ht0.le ht1 hqn _))
      (fun hab hbc ↦ hab.trans hnn hbc)
  intro μ ν
  obtain ⟨h1, _⟩ := hword_reach (∑ i : Fin n, μ.1 i) μ le_rfl
  obtain ⟨_, h2⟩ := hword_reach (∑ i : Fin n, ν.1 i) ν le_rfl
  obtain ⟨ht1, _⟩ := htriv_reach (dasepToWord μ)
  obtain ⟨_, ht2⟩ := htriv_reach (dasepToWord ν)
  exact ((h1.trans hnn ht1).trans hnn ht2).trans hnn h2

private lemma cbpMatrix_partCoverUp_pos {u t : ℝ} (hu0 : 0 < u) {n p q : ℕ} (hn : 0 < n)
    (w : BinaryWord n q) {ν lam : RectDiagram p q} {i : ℕ} (h : partCoverUp ν lam i) :
    0 < cbpMatrix ℝ u t n p q (w, ν) (w, lam) := by
  have hne_lam : ν ≠ lam := fun heq ↦ by
    have := (partMult_of_partCoverUp h).2.2.1; rw [heq] at this; omega
  have hne : (w, ν) ≠ (w, lam) := fun heq ↦ hne_lam (congrArg Prod.snd heq)
  rw [cbpMatrix_apply_ne ℝ hne, cbpOffDiag_eq, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]
  have hrrg := rrgMatrix_partCoverUp_pos (u := u) hu0 hn h
  rwa [rrgMatrix_apply_ne ℝ hne_lam] at hrrg

private lemma cbpMatrix_partCoverDown_pos {u t : ℝ} {n p q : ℕ} (hn : 0 < n)
    (w : BinaryWord n q) {ν lam : RectDiagram p q} {i : ℕ} (h : partCoverDown ν lam i) :
    0 < cbpMatrix ℝ u t n p q (w, ν) (w, lam) := by
  have hne_lam : ν ≠ lam := fun heq ↦ by
    have := (partMult_of_partCoverDown h).2.2.1; rw [heq] at this; omega
  have hne : (w, ν) ≠ (w, lam) := fun heq ↦ hne_lam (congrArg Prod.snd heq)
  rw [cbpMatrix_apply_ne ℝ hne, cbpOffDiag_eq, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]
  have hrrg := rrgMatrix_partCoverDown_pos (u := u) hn h
  rwa [rrgMatrix_apply_ne ℝ hne_lam] at hrrg

private lemma cbpMatrix_swapBond_pos {u t : ℝ} (ht0 : 0 < t) {n p q : ℕ} (hn : 0 < n)
    {w : BinaryWord n q} (lam : RectDiagram p q) {r₀ : Fin n}
    (hne : w.1 r₀ ≠ w.1 (cycNext r₀)) :
    0 < cbpMatrix ℝ u t n p q (w, lam) (swapBondWord r₀ w, lam) := by
  have hne_w : w ≠ swapBondWord r₀ w := fun h ↦ hne <| by
    simpa [swapBondWord_val, swapAdj_apply] using congrArg (fun x : BinaryWord n q ↦ x.1 r₀) h
  have hne_st : (w, lam) ≠ (swapBondWord r₀ w, lam) := fun h ↦ hne_w (congrArg Prod.fst h)
  rw [cbpMatrix_apply_ne ℝ hne_st, cbpOffDiag_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_w),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  refine mul_pos (stepScale_real_pos hn)
    (Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> linarith) ⟨r₀, mem_univ r₀, ?_⟩)
  simp only [hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; split_ifs <;> linarith

/-- Irreducibility of `cbpMatrix` on $(0, 1]^2$ for $1 \le p$ and $q < n$. -/
theorem isIrreducible_cbpMatrix {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    (cbpMatrix ℝ u t n p q).IsIrreducible := by
  have hn0 : 0 < n := by omega
  have hnn : ∀ x y, 0 ≤ cbpMatrix ℝ u t n p q x y :=
    cbpMatrix_nonneg hu0.le hu1 ht0.le ht1 hqn
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  let M := cbpMatrix ℝ u t n p q
  let trivLam := trivialRectDiagram p q hp
  have hlam_reach (w : BinaryWord n q) : ∀ lam : RectDiagram p q,
      Matrix.HasAccess M (w, lam) (w, trivLam) ∧ Matrix.HasAccess M (w, trivLam) (w, lam) :=
    rectDiagram_reach_trivial hp
      (R_rel := fun ν lam ↦ Matrix.HasAccess M (w, ν) (w, lam))
      (fun h ↦ Matrix.hasAccess_of_pos (cbpMatrix_partCoverDown_pos hn0 w h))
      (fun h ↦ Matrix.hasAccess_of_pos (cbpMatrix_partCoverUp_pos hu0 hn0 w h))
      (fun lam ↦ Matrix.hasAccess_of_pos (cbpMatrix_diag_pos hu0.le hu1 ht0.le ht1 hqn (w, lam)))
      (fun hab hbc ↦ hab.trans hnn hbc)
  have hw_reach : ∀ w : BinaryWord n q,
      Matrix.HasAccess M (w, trivLam) (trivialBinaryWord n q hqn.le, trivLam) ∧
        Matrix.HasAccess M (trivialBinaryWord n q hqn.le, trivLam) (w, trivLam) :=
    binaryWord_reach_trivial hqn.le
      (R_rel := fun w₁ w₂ ↦ Matrix.HasAccess M (w₁, trivLam) (w₂, trivLam))
      (fun w r hne ↦ Matrix.hasAccess_of_pos (cbpMatrix_swapBond_pos ht0 hn0 trivLam hne))
      (fun w ↦ Matrix.hasAccess_of_pos (cbpMatrix_diag_pos hu0.le hu1 ht0.le ht1 hqn (w, trivLam)))
      (fun hab hbc ↦ hab.trans hnn hbc)
  rintro ⟨w₁, lam₁⟩ ⟨w₂, lam₂⟩
  exact (((hlam_reach w₁ lam₁).1.trans hnn (hw_reach w₁).1).trans hnn
    (hw_reach w₂).2).trans hnn (hlam_reach w₂ lam₂).2

end Irreducibility

/-! ### 4. Primitive integer-polynomial stationary vectors and cyclic invariance -/

section StationaryPoly

/-- Lower endpoint `(0, 0)` of the parameter box $(0, 1)^2$. -/
def dasepBoxLo : Fin 2 → ℝ := ![0, 0]

/-- Upper endpoint `(1, 1)` of the parameter box $(0, 1)^2$. -/
def dasepBoxHi : Fin 2 → ℝ := ![1, 1]

/-- Interior base point `(1 / 2, 1 / 2)` in $(0, 1)^2$ for normalizing stationary polynomials. -/
noncomputable def dasepBasePt : Fin 2 → ℝ := ![1 / 2, 1 / 2]

lemma dasepBoxLo_def : dasepBoxLo = ![(0 : ℝ), 0] := rfl
lemma dasepBoxHi_def : dasepBoxHi = ![(1 : ℝ), 1] := rfl
lemma dasepBasePt_def : dasepBasePt = ![(1 / 2 : ℝ), 1 / 2] := rfl

@[simp, grind =] lemma dasepBoxLo_apply (i : Fin 2) : dasepBoxLo i = 0 := by fin_cases i <;> rfl
@[simp, grind =] lemma dasepBoxHi_apply (i : Fin 2) : dasepBoxHi i = 1 := by fin_cases i <;> rfl
@[simp, grind =]
lemma dasepBasePt_apply (i : Fin 2) : dasepBasePt i = 1 / 2 := by
  fin_cases i <;> norm_num [dasepBasePt_def]

private lemma dasepBoxLo_lt_dasepBoxHi (i : Fin 2) : dasepBoxLo i < dasepBoxHi i := by
  simp only [dasepBoxLo_apply, dasepBoxHi_apply]; norm_num

private lemma dasepBasePt_mem_box (i : Fin 2) :
    dasepBoxLo i < dasepBasePt i ∧ dasepBasePt i < dasepBoxHi i := by
  simp only [dasepBoxLo_apply, dasepBoxHi_apply, dasepBasePt_apply]; constructor <;> norm_num

/-- Existence of a primitive integer-polynomial stationary vector for $\mathrm{DASEP}(n, p, q)$
positive at `(1 / 2, 1 / 2)` for $1 \le p$ and $q < n$. -/
theorem exists_dasepStationaryPoly {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    ∃ π : DASEPState n p q → MvPolynomial (Fin 2) ℤ,
      MvPolynomial.IsPrimitiveStationaryPoly (dasepMatrixPoly n p q) dasepBasePt π := by
  have : Nonempty (DASEPState n p q) := nonempty_dasepState hp hqn.le
  refine MvPolynomial.exists_isPrimitiveStationaryPoly dasepBoxLo_lt_dasepBoxHi
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) dasepBasePt_mem_box
  · rw [map_aeval_dasepMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isStochasticMatrix_dasepMatrix (hx 0).1.le (hx 0).2.le (hx 1).1.le (hx 1).2.le hqn
  · rw [map_aeval_dasepMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isIrreducible_dasepMatrix (hx 0).1 (hx 0).2.le (hx 1).1 (hx 1).2.le hp hqn

/-- Existence of a primitive integer-polynomial stationary vector for $\mathrm{CBP}(n, p, q)$
positive at `(1 / 2, 1 / 2)` for $1 \le p$ and $q < n$. -/
theorem exists_cbpStationaryPoly {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    ∃ π : CBPState n p q → MvPolynomial (Fin 2) ℤ,
      MvPolynomial.IsPrimitiveStationaryPoly (cbpMatrixPoly n p q) dasepBasePt π := by
  have : Nonempty (CBPState n p q) := nonempty_cbpState hp hqn.le
  refine MvPolynomial.exists_isPrimitiveStationaryPoly dasepBoxLo_lt_dasepBoxHi
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) dasepBasePt_mem_box
  · rw [map_aeval_cbpMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isStochasticMatrix_cbpMatrix (hx 0).1.le (hx 0).2.le (hx 1).1.le (hx 1).2.le hqn
  · rw [map_aeval_cbpMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isIrreducible_cbpMatrix (hx 0).1 (hx 0).2.le (hx 1).1 (hx 1).2.le hp hqn

/-- Existence of a primitive integer-polynomial stationary vector for $\mathrm{RRG}(n, p, q)$
positive at `(1 / 2, 1 / 2)` for $1 \le p$ and $q < n$. -/
theorem exists_rrgStationaryPoly {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    ∃ π : RectDiagram p q → MvPolynomial (Fin 2) ℤ,
      MvPolynomial.IsPrimitiveStationaryPoly (rrgMatrixPoly n p q) dasepBasePt π := by
  have : Nonempty (RectDiagram p q) := nonempty_rectDiagram hp
  refine MvPolynomial.exists_isPrimitiveStationaryPoly dasepBoxLo_lt_dasepBoxHi
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) dasepBasePt_mem_box
  · rw [map_aeval_rrgMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isStochasticMatrix_rrgMatrix (hx 0).1.le (hx 0).2.le hqn
  · rw [map_aeval_rrgMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isIrreducible_rrgMatrix (hx 0).1 (hx 0).2.le hp hqn

/-- Canonical primitive integer-polynomial stationary vector $\pi_{\mathrm{DASEP}}$ for
$\mathrm{DASEP}(n, p, q)$ in $\mathbb{Z}[u, t]$, normalized to be positive at `(1 / 2, 1 / 2)`. -/
noncomputable def dasepStationaryPoly {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    DASEPState n p q → MvPolynomial (Fin 2) ℤ :=
  Classical.choose (exists_dasepStationaryPoly hp hqn)

/-- Canonical primitive integer-polynomial stationary vector $\pi_{\mathrm{CBP}}$ for
$\mathrm{CBP}(n, p, q)$ in $\mathbb{Z}[u, t]$, normalized to be positive at `(1 / 2, 1 / 2)`. -/
noncomputable def cbpStationaryPoly {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    CBPState n p q → MvPolynomial (Fin 2) ℤ :=
  Classical.choose (exists_cbpStationaryPoly hp hqn)

/-- Canonical primitive integer-polynomial stationary vector $\pi_{\mathrm{RRG}}$ for
$\mathrm{RRG}(n, p, q)$ in $\mathbb{Z}[u, t]$, normalized to be positive at `(1 / 2, 1 / 2)`. -/
noncomputable def rrgStationaryPoly {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    RectDiagram p q → MvPolynomial (Fin 2) ℤ :=
  Classical.choose (exists_rrgStationaryPoly hp hqn)

/-- Defining specification of `dasepStationaryPoly`. -/
theorem dasepStationaryPoly_spec {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    MvPolynomial.IsPrimitiveStationaryPoly (dasepMatrixPoly n p q) dasepBasePt
      (dasepStationaryPoly hp hqn) :=
  Classical.choose_spec (exists_dasepStationaryPoly hp hqn)

/-- Defining specification of `cbpStationaryPoly`. -/
theorem cbpStationaryPoly_spec {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    MvPolynomial.IsPrimitiveStationaryPoly (cbpMatrixPoly n p q) dasepBasePt
      (cbpStationaryPoly hp hqn) :=
  Classical.choose_spec (exists_cbpStationaryPoly hp hqn)

/-- Defining specification of `rrgStationaryPoly`. -/
theorem rrgStationaryPoly_spec {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    MvPolynomial.IsPrimitiveStationaryPoly (rrgMatrixPoly n p q) dasepBasePt
      (rrgStationaryPoly hp hqn) :=
  Classical.choose_spec (exists_rrgStationaryPoly hp hqn)

/-- Uniqueness of `dasepStationaryPoly` among primitive stationary polynomial vectors positive at
`(1 / 2, 1 / 2)`. -/
theorem dasepStationaryPoly_eq_of {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    {π : DASEPState n p q → MvPolynomial (Fin 2) ℤ}
    (hπ : MvPolynomial.IsPrimitiveStationaryPoly (dasepMatrixPoly n p q) dasepBasePt π) :
    π = dasepStationaryPoly hp hqn := by
  refine MvPolynomial.eq_of_isPrimitiveStationaryPoly dasepBoxLo_lt_dasepBoxHi
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hπ (dasepStationaryPoly_spec hp hqn)
  · rw [map_aeval_dasepMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isStochasticMatrix_dasepMatrix (hx 0).1.le (hx 0).2.le (hx 1).1.le (hx 1).2.le hqn
  · rw [map_aeval_dasepMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isIrreducible_dasepMatrix (hx 0).1 (hx 0).2.le (hx 1).1 (hx 1).2.le hp hqn

/-- Uniqueness of `cbpStationaryPoly` among primitive stationary polynomial vectors positive at
`(1 / 2, 1 / 2)`. -/
theorem cbpStationaryPoly_eq_of {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    {π : CBPState n p q → MvPolynomial (Fin 2) ℤ}
    (hπ : MvPolynomial.IsPrimitiveStationaryPoly (cbpMatrixPoly n p q) dasepBasePt π) :
    π = cbpStationaryPoly hp hqn := by
  refine MvPolynomial.eq_of_isPrimitiveStationaryPoly dasepBoxLo_lt_dasepBoxHi
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hπ (cbpStationaryPoly_spec hp hqn)
  · rw [map_aeval_cbpMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isStochasticMatrix_cbpMatrix (hx 0).1.le (hx 0).2.le (hx 1).1.le (hx 1).2.le hqn
  · rw [map_aeval_cbpMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isIrreducible_cbpMatrix (hx 0).1 (hx 0).2.le (hx 1).1 (hx 1).2.le hp hqn

/-- Uniqueness of `rrgStationaryPoly` among primitive stationary polynomial vectors positive at
`(1 / 2, 1 / 2)`. -/
theorem rrgStationaryPoly_eq_of {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    {π : RectDiagram p q → MvPolynomial (Fin 2) ℤ}
    (hπ : MvPolynomial.IsPrimitiveStationaryPoly (rrgMatrixPoly n p q) dasepBasePt π) :
    π = rrgStationaryPoly hp hqn := by
  refine MvPolynomial.eq_of_isPrimitiveStationaryPoly dasepBoxLo_lt_dasepBoxHi
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hπ (rrgStationaryPoly_spec hp hqn)
  · rw [map_aeval_rrgMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isStochasticMatrix_rrgMatrix (hx 0).1.le (hx 0).2.le hqn
  · rw [map_aeval_rrgMatrixPoly]; simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx
    exact isIrreducible_rrgMatrix (hx 0).1 (hx 0).2.le hp hqn

private lemma eval_map_int_alg {R : Type*} [CommRing R] [Algebra ℚ R] (x : Fin 2 → R)
    (p : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval x (p.map (algebraMap ℤ R)) =
      MvPolynomial.aeval x (p.map (algebraMap ℤ ℚ)) := by
  rw [← RingHom.ext_int ((algebraMap ℚ R).comp (algebraMap ℤ ℚ)) (algebraMap ℤ R),
    ← MvPolynomial.map_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]

/-- Evaluated stationarity of `dasepStationaryPoly` over any commutative $\mathbb{Q}$-algebra
$R$. -/
theorem dasepStationaryPoly_isStationaryMeasure_eval {R : Type*} [CommRing R] [Algebra ℚ R]
    {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) (u t : R) :
    IsStationaryMeasure (dasepMatrix R u t n p q)
      (fun μ ↦ MvPolynomial.eval ![u, t]
        ((dasepStationaryPoly hp hqn μ).map (algebraMap ℤ R))) := by
  have hmap := (MvPolynomial.aeval ![u, t]).toRingHom.map_isStationaryMeasure
    (dasepStationaryPoly_spec hp hqn).1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_aeval_dasepMatrixPoly,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hmap
  convert hmap using 1; funext μ; exact eval_map_int_alg ![u, t] _

/-- Evaluated stationarity of `cbpStationaryPoly` over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem cbpStationaryPoly_isStationaryMeasure_eval {R : Type*} [CommRing R] [Algebra ℚ R]
    {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) (u t : R) :
    IsStationaryMeasure (cbpMatrix R u t n p q)
      (fun x ↦ MvPolynomial.eval ![u, t]
        ((cbpStationaryPoly hp hqn x).map (algebraMap ℤ R))) := by
  have hmap := (MvPolynomial.aeval ![u, t]).toRingHom.map_isStationaryMeasure
    (cbpStationaryPoly_spec hp hqn).1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_aeval_cbpMatrixPoly,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hmap
  convert hmap using 1; funext x; exact eval_map_int_alg ![u, t] _

/-- Evaluated stationarity of `rrgStationaryPoly` over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem rrgStationaryPoly_isStationaryMeasure_eval {R : Type*} [CommRing R] [Algebra ℚ R]
    {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) (u t : R) :
    IsStationaryMeasure (rrgMatrix R u n p q)
      (fun lam ↦ MvPolynomial.eval ![u, t]
        ((rrgStationaryPoly hp hqn lam).map (algebraMap ℤ R))) := by
  have hmap := (MvPolynomial.aeval ![u, t]).toRingHom.map_isStationaryMeasure
    (rrgStationaryPoly_spec hp hqn).1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_aeval_rrgMatrixPoly,
    Matrix.cons_val_zero] at hmap
  convert hmap using 1; funext lam; exact eval_map_int_alg ![u, t] _

private lemma clear_denominators_mvPoly {S : Type*} [Finite S]
    (τ : S → MvPolynomial (Fin 2) ℚ) :
    ∃ (D : ℕ) (τInt : S → MvPolynomial (Fin 2) ℤ), 0 < D ∧
      ∀ s : S, (τInt s).map (algebraMap ℤ ℚ) = MvPolynomial.C (D : ℚ) * τ s := by
  classical
  let _ := Fintype.ofFinite S
  let D : ℕ := ∏ s : S, ∏ e ∈ (τ s).support, ((τ s).coeff e).den
  have hDpos : 0 < D := prod_pos fun s _ ↦ prod_pos fun e _ ↦ ((τ s).coeff e).pos
  have hdvd (s : S) {e : Fin 2 →₀ ℕ} (he : e ∈ (τ s).support) : ((τ s).coeff e).den ∣ D :=
    dvd_trans (dvd_prod_of_mem (fun x ↦ ((τ s).coeff x).den) he)
      (dvd_prod_of_mem (fun u ↦ ∏ x ∈ (τ u).support, ((τ u).coeff x).den) (mem_univ s))
  let τInt : S → MvPolynomial (Fin 2) ℤ := fun s ↦ ∑ e ∈ (τ s).support,
    MvPolynomial.monomial e (((τ s).coeff e).num * ((D / ((τ s).coeff e).den : ℕ) : ℤ))
  refine ⟨D, τInt, hDpos, fun s ↦ ?_⟩
  rw [MvPolynomial.as_sum (τ s), MvPolynomial.C_mul', Finset.smul_sum]
  simp only [τInt, map_sum, MvPolynomial.map_monomial, MvPolynomial.smul_monomial, smul_eq_mul,
    eq_intCast, Int.cast_mul, Int.cast_natCast]
  refine sum_congr rfl fun e he ↦ congrArg (MvPolynomial.monomial e) ?_
  have hden_ne : (((τ s).coeff e).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ((τ s).coeff e).pos.ne'
  rw [Nat.cast_div (hdvd s he) hden_ne]
  calc (((τ s).coeff e).num : ℚ) * ((D : ℚ) / (((τ s).coeff e).den : ℚ))
      = (D : ℚ) * ((((τ s).coeff e).num : ℚ) / (((τ s).coeff e).den : ℚ)) := by ring
    _ = (D : ℚ) * (τ s).coeff e := by rw [Rat.num_div_den]

private lemma eval_pos_of_isPrimitiveStationaryPoly {S : Type*} [Fintype S] [Nonempty S]
    {P : Matrix S S (MvPolynomial (Fin 2) ℚ)} (hrow : ∀ i : S, ∑ j : S, P i j = 1)
    {C : Set (Fin 2 → ℝ)}
    (hC_box : ∀ x : Fin 2 → ℝ, (∀ i, dasepBoxLo i < x i ∧ x i < dasepBoxHi i) → x ∈ C)
    (hC_seg : ∀ x ∈ C, ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • dasepBasePt + r • x ∈ C)
    (hst : ∀ x ∈ C, IsStochasticMatrix (P.map (MvPolynomial.aeval x)))
    (hIrr : ∀ x ∈ C, (P.map (MvPolynomial.aeval x)).IsIrreducible)
    {π : S → MvPolynomial (Fin 2) ℤ}
    (hπ : MvPolynomial.IsPrimitiveStationaryPoly P dasepBasePt π) :
    ∀ x ∈ C, ∀ s : S, 0 < MvPolynomial.eval x ((π s).map (algebraMap ℤ ℝ)) := by
  classical
  let τ : S → MvPolynomial (Fin 2) ℚ := Matrix.ringTreeWeightSum P
  have hτstat : IsStationaryMeasure P τ := Matrix.isStationaryMeasure_ringTreeWeightSum hrow
  obtain ⟨D, τInt, hDpos, hτInt⟩ := clear_denominators_mvPoly τ
  have hDreal : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hτInt_pos : ∀ x ∈ C, ∀ s : S,
      0 < MvPolynomial.eval x ((τInt s).map (algebraMap ℤ ℝ)) := fun x hx s ↦ by
    have hmap := (MvPolynomial.aeval x).toRingHom.map_ringTreeWeightSum P s
    change MvPolynomial.aeval x (τ s) =
      Matrix.ringTreeWeightSum (P.map (MvPolynomial.aeval x)) s at hmap
    rw [eval_map_int_alg x (τInt s), hτInt s, map_mul, MvPolynomial.aeval_C, eq_ratCast,
      Rat.cast_natCast, hmap, Matrix.ringTreeWeightSum_eq_treeWeightSum]
    exact mul_pos hDreal (Matrix.treeWeightSum_pos_of_isIrreducible (hIrr x hx) s)
  let _ : StrongNormalizationMonoid (MvPolynomial (Fin 2) ℤ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin 2) ℤ) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  obtain ⟨π₀, hfac, hgcd⟩ := Finset.extract_gcd τInt Finset.univ_nonempty
  set g : MvPolynomial (Fin 2) ℤ := Finset.univ.gcd τInt
  have hprim₀ : ∀ d : MvPolynomial (Fin 2) ℤ, (∀ s, d ∣ π₀ s) → IsUnit d := fun d hd ↦
    isUnit_of_dvd_one (hgcd ▸ Finset.dvd_gcd fun s _ ↦ hd s)
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hbase_mem : dasepBasePt ∈ C := hC_box dasepBasePt dasepBasePt_mem_box
  set g0 : ℝ := MvPolynomial.eval dasepBasePt (g.map (algebraMap ℤ ℝ))
  have hg_prod : ∀ x : Fin 2 → ℝ, ∀ s : S,
      MvPolynomial.eval x ((τInt s).map (algebraMap ℤ ℝ)) =
        MvPolynomial.eval x (g.map (algebraMap ℤ ℝ)) *
          MvPolynomial.eval x ((π₀ s).map (algebraMap ℤ ℝ)) := fun x s ↦ by
    simpa only [map_mul] using congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦
      MvPolynomial.eval x (p.map (algebraMap ℤ ℝ))) (hfac s (mem_univ s))
  have hg0_ne : g0 ≠ 0 := fun hg0 ↦ by
    have h0 := hg_prod dasepBasePt s₀
    change MvPolynomial.eval dasepBasePt ((τInt s₀).map (algebraMap ℤ ℝ)) =
      g0 * MvPolynomial.eval dasepBasePt ((π₀ s₀).map (algebraMap ℤ ℝ)) at h0
    rw [hg0, zero_mul] at h0; exact (hτInt_pos dasepBasePt hbase_mem s₀).ne' h0
  have hgQ_ne : g.map (algebraMap ℤ ℚ) ≠ 0 := fun hgQ0 ↦ by
    have hev := eval_map_int_alg dasepBasePt g; rw [hgQ0, map_zero] at hev; exact hg0_ne hev
  have hτInt_stat : IsStationaryMeasure P (fun s ↦ (τInt s).map (algebraMap ℤ ℚ)) := by
    have heq : (fun s ↦ (τInt s).map (algebraMap ℤ ℚ)) = (D : ℚ) • τ := by
      funext s; rw [hτInt s, Pi.smul_apply, MvPolynomial.smul_eq_C_mul]
    rw [isStationaryMeasure_iff, heq, Matrix.smul_vecMul, (isStationaryMeasure_iff P τ).mp hτstat]
  have hπ₀_stat : IsStationaryMeasure P (fun s ↦ (π₀ s).map (algebraMap ℤ ℚ)) := by
    rw [isStationaryMeasure_iff] at hτInt_stat ⊢; funext j
    have hj := congrFun hτInt_stat j; simp only [Matrix.vecMul, dotProduct] at hj ⊢
    have hfacQ (s : S) : (τInt s).map (algebraMap ℤ ℚ) =
        g.map (algebraMap ℤ ℚ) * (π₀ s).map (algebraMap ℤ ℚ) := by
      rw [← map_mul, hfac s (mem_univ s)]
    simp_rw [hfacQ, mul_assoc, ← mul_sum] at hj
    exact mul_left_cancel₀ hgQ_ne hj
  have hg'_exists : ∃ g' : MvPolynomial (Fin 2) ℤ,
      0 < MvPolynomial.eval dasepBasePt (g'.map (algebraMap ℤ ℝ)) ∧
        ∀ s : S, τInt s = g' * π s := by
    rcases lt_or_gt_of_ne hg0_ne with hg0_neg | hg0_pos
    · have hprim_neg : MvPolynomial.IsPrimitiveStationaryPoly P dasepBasePt (fun s ↦ -π₀ s) := by
        refine ⟨?_, fun d hd ↦ hprim₀ d fun s ↦ dvd_neg.mp (hd s), fun s ↦ ?_⟩
        · rw [isStationaryMeasure_iff]; funext j
          have hj := congrFun ((isStationaryMeasure_iff P _).mp hπ₀_stat) j
          simp only [Matrix.vecMul, dotProduct, map_neg, neg_mul, sum_neg_distrib] at hj ⊢
          exact congrArg Neg.neg hj
        · have hpos := hτInt_pos dasepBasePt hbase_mem s; rw [hg_prod dasepBasePt s] at hpos
          have hneg : 0 < (-g0) * (-MvPolynomial.eval dasepBasePt ((π₀ s).map (algebraMap ℤ ℝ))) :=
            by linarith
          simpa only [map_neg] using pos_of_mul_pos_right hneg (neg_nonneg.mpr hg0_neg.le)
      have hπ_eq := MvPolynomial.eq_of_isPrimitiveStationaryPoly dasepBoxLo_lt_dasepBoxHi
        (fun x hx ↦ hst x (hC_box x hx)) (fun x hx ↦ hIrr x (hC_box x hx)) hprim_neg hπ
      refine ⟨-g, by simpa only [map_neg, neg_pos] using hg0_neg, fun s ↦ ?_⟩
      rw [← hπ_eq, neg_mul_neg]; exact hfac s (mem_univ s)
    · have hprim_pos : MvPolynomial.IsPrimitiveStationaryPoly P dasepBasePt π₀ := by
        refine ⟨hπ₀_stat, hprim₀, fun s ↦ ?_⟩
        have hpos := hτInt_pos dasepBasePt hbase_mem s; rw [hg_prod dasepBasePt s] at hpos
        exact pos_of_mul_pos_right hpos hg0_pos.le
      have hπ_eq := MvPolynomial.eq_of_isPrimitiveStationaryPoly dasepBoxLo_lt_dasepBoxHi
        (fun x hx ↦ hst x (hC_box x hx)) (fun x hx ↦ hIrr x (hC_box x hx)) hprim_pos hπ
      exact ⟨g, hg0_pos, fun s ↦ by rw [← hπ_eq]; exact hfac s (mem_univ s)⟩
  rcases hg'_exists with ⟨g', hg'0_pos, hfac'⟩
  have hg'_prod : ∀ x : Fin 2 → ℝ, ∀ s : S,
      MvPolynomial.eval x ((τInt s).map (algebraMap ℤ ℝ)) =
        MvPolynomial.eval x (g'.map (algebraMap ℤ ℝ)) *
          MvPolynomial.eval x ((π s).map (algebraMap ℤ ℝ)) := fun x s ↦ by
    simpa only [map_mul] using congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦
      MvPolynomial.eval x (p.map (algebraMap ℤ ℝ))) (hfac' s)
  intro x hx s
  have hg'_pos : 0 < MvPolynomial.eval x (g'.map (algebraMap ℤ ℝ)) := by
    let path : ℝ → Fin 2 → ℝ := fun r ↦ (1 - r) • dasepBasePt + r • x
    let f : ℝ → ℝ := fun r ↦ MvPolynomial.eval (path r) (g'.map (algebraMap ℤ ℝ))
    have hf_cont : Continuous f := (MvPolynomial.continuous_eval _).comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hf0 : 0 < f 0 := by simpa [f, path] using hg'0_pos
    have hf_ne : ∀ r ∈ Set.Icc (0 : ℝ) 1, f r ≠ 0 := fun r hr hfr0 ↦ by
      have h0 := hg'_prod (path r) s₀
      change MvPolynomial.eval (path r) ((τInt s₀).map (algebraMap ℤ ℝ)) =
        f r * MvPolynomial.eval (path r) ((π s₀).map (algebraMap ℤ ℝ)) at h0
      rw [hfr0, zero_mul] at h0; exact (hτInt_pos (path r) (hC_seg x hx r hr) s₀).ne' h0
    have hf1_ne : f 1 ≠ 0 := hf_ne 1 (Set.right_mem_Icc.mpr zero_le_one)
    by_contra! hle
    have hf1_le : f 1 ≤ 0 := by simpa [f, path] using hle
    have hivt := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one hf_cont.continuousOn
    obtain ⟨r, hr, hfr0⟩ := hivt (Set.mem_Icc.mpr ⟨(lt_of_le_of_ne hf1_le hf1_ne).le, hf0.le⟩)
    exact hf_ne r hr hfr0
  have hprod_pos := hτInt_pos x hx s; rw [hg'_prod x s] at hprod_pos
  exact pos_of_mul_pos_right hprod_pos hg'_pos.le

private lemma seg_in_halfOpenUnitSquare {x : Fin 2 → ℝ} (hx : ∀ i : Fin 2, 0 < x i ∧ x i ≤ 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    0 < ((1 - r) • dasepBasePt + r • x) i ∧ ((1 - r) • dasepBasePt + r • x) i ≤ 1 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dasepBasePt_apply]
  have hxi := hx i
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · norm_num
  · refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) (by norm_num))
      (mul_pos hr_pos hxi.1), ?_⟩
    nlinarith [hr.2, hxi.2]

/-- Positivity of every evaluated component of `dasepStationaryPoly` on $(0, 1]^2$. -/
theorem dasepStationaryPoly_eval_pos {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) {u t : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) (μ : DASEPState n p q) :
    0 < MvPolynomial.eval ![u, t] ((dasepStationaryPoly hp hqn μ).map (algebraMap ℤ ℝ)) := by
  have : Nonempty (DASEPState n p q) := nonempty_dasepState hp hqn.le
  let C : Set (Fin 2 → ℝ) := {x | ∀ i, 0 < x i ∧ x i ≤ 1}
  have hrow : ∀ i : DASEPState n p q, ∑ j, dasepMatrixPoly n p q i j = 1 :=
    fun i ↦ by rw [dasepMatrixPoly_def]; exact sum_dasepMatrix_row _ dasepUℚ dasepTℚ n p q i
  have hres := eval_pos_of_isPrimitiveStationaryPoly hrow (C := C)
    (fun x hx i ↦ by
      simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hx; exact ⟨(hx i).1, (hx i).2.le⟩)
    (fun x hx r hr i ↦ seg_in_halfOpenUnitSquare hx hr i)
    (fun x hx ↦ by
      rw [map_aeval_dasepMatrixPoly]
      exact isStochasticMatrix_dasepMatrix (hx 0).1.le (hx 0).2 (hx 1).1.le (hx 1).2 hqn)
    (fun x hx ↦ by
      rw [map_aeval_dasepMatrixPoly]
      exact isIrreducible_dasepMatrix (hx 0).1 (hx 0).2 (hx 1).1 (hx 1).2 hp hqn)
    (dasepStationaryPoly_spec hp hqn)
  exact hres ![u, t] (fun i ↦ by fin_cases i <;> simp [hu0, hu1, ht0, ht1]) μ

/-- Positivity of every evaluated component of `cbpStationaryPoly` on $(0, 1]^2$. -/
theorem cbpStationaryPoly_eval_pos {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) {u t : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) (x : CBPState n p q) :
    0 < MvPolynomial.eval ![u, t] ((cbpStationaryPoly hp hqn x).map (algebraMap ℤ ℝ)) := by
  have : Nonempty (CBPState n p q) := nonempty_cbpState hp hqn.le
  let C : Set (Fin 2 → ℝ) := {y | ∀ i, 0 < y i ∧ y i ≤ 1}
  have hrow : ∀ i : CBPState n p q, ∑ j, cbpMatrixPoly n p q i j = 1 :=
    fun i ↦ by rw [cbpMatrixPoly_def]; exact sum_cbpMatrix_row _ dasepUℚ dasepTℚ n p q i
  have hres := eval_pos_of_isPrimitiveStationaryPoly hrow (C := C)
    (fun y hy i ↦ by
      simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hy; exact ⟨(hy i).1, (hy i).2.le⟩)
    (fun y hy r hr i ↦ seg_in_halfOpenUnitSquare hy hr i)
    (fun y hy ↦ by
      rw [map_aeval_cbpMatrixPoly]
      exact isStochasticMatrix_cbpMatrix (hy 0).1.le (hy 0).2 (hy 1).1.le (hy 1).2 hqn)
    (fun y hy ↦ by
      rw [map_aeval_cbpMatrixPoly]
      exact isIrreducible_cbpMatrix (hy 0).1 (hy 0).2 (hy 1).1 (hy 1).2 hp hqn)
    (cbpStationaryPoly_spec hp hqn)
  exact hres ![u, t] (fun i ↦ by fin_cases i <;> simp [hu0, hu1, ht0, ht1]) x

/-- Positivity of every evaluated component of `rrgStationaryPoly` on $(0, 1] \times \mathbb{R}$. -/
theorem rrgStationaryPoly_eval_pos {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (t : ℝ) (lam : RectDiagram p q) :
    0 < MvPolynomial.eval ![u, t] ((rrgStationaryPoly hp hqn lam).map (algebraMap ℤ ℝ)) := by
  have : Nonempty (RectDiagram p q) := nonempty_rectDiagram hp
  let C : Set (Fin 2 → ℝ) := {y | 0 < y 0 ∧ y 0 ≤ 1}
  have hrow : ∀ i : RectDiagram p q, ∑ j, rrgMatrixPoly n p q i j = 1 :=
    fun i ↦ by rw [rrgMatrixPoly_def]; exact sum_rrgMatrix_row _ dasepUℚ n p q i
  have hres := eval_pos_of_isPrimitiveStationaryPoly hrow (C := C)
    (fun y hy ↦ by
      simp only [dasepBoxLo_apply, dasepBoxHi_apply] at hy; exact ⟨(hy 0).1, (hy 0).2.le⟩)
    (fun y hy r hr ↦ by
      simp only [C, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dasepBasePt_apply] at hy ⊢
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · norm_num
      · refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) (by norm_num))
          (mul_pos hr_pos hy.1), ?_⟩
        nlinarith [hr.2, hy.2])
    (fun y hy ↦ by
      rw [map_aeval_rrgMatrixPoly]; exact isStochasticMatrix_rrgMatrix hy.1.le hy.2 hqn)
    (fun y hy ↦ by rw [map_aeval_rrgMatrixPoly]; exact isIrreducible_rrgMatrix hy.1 hy.2 hp hqn)
    (rrgStationaryPoly_spec hp hqn)
  exact hres ![u, t] ⟨hu0, hu1⟩ lam

/-- Cyclic shift invariance of the primitive stationary polynomial vector of
$\mathrm{DASEP}(n, p, q)$: $\pi_{\mathrm{DASEP}}(\mathrm{cycShift}\,\mu) =
\pi_{\mathrm{DASEP}}(\mu)$. -/
theorem dasepStationaryPoly_cycShift {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (μ : DASEPState n p q) :
    dasepStationaryPoly hp hqn (cycShift μ) = dasepStationaryPoly hp hqn μ := by
  let π := dasepStationaryPoly hp hqn
  let π' : DASEPState n p q → MvPolynomial (Fin 2) ℤ := fun ν ↦ π (cycShift ν)
  have hspec := dasepStationaryPoly_spec hp hqn
  have hstat' : IsStationaryMeasure (dasepMatrixPoly n p q)
      (fun ν ↦ (π' ν).map (algebraMap ℤ ℚ)) := by
    rw [isStationaryMeasure_iff]; funext ν; simp only [Matrix.vecMul, dotProduct]
    calc ∑ x : DASEPState n p q,
          (π' x).map (algebraMap ℤ ℚ) * dasepMatrixPoly n p q x ν
        = ∑ x : DASEPState n p q,
            (π (cycShift x)).map (algebraMap ℤ ℚ) *
              dasepMatrixPoly n p q (cycShift x) (cycShift ν) :=
          sum_congr rfl fun x _ ↦ congrArg _ (by rw [dasepMatrixPoly_def, dasepMatrix_cycShift])
      _ = ∑ y : DASEPState n p q,
            (π y).map (algebraMap ℤ ℚ) * dasepMatrixPoly n p q y (cycShift ν) :=
          Fintype.sum_bijective cycShift (cycShift_bijective n p q) _ _ (fun _ ↦ rfl)
      _ = (π (cycShift ν)).map (algebraMap ℤ ℚ) :=
          congrFun ((isStationaryMeasure_iff _ _).mp hspec.1) (cycShift ν)
  have hprim' : ∀ d : MvPolynomial (Fin 2) ℤ, (∀ ν, d ∣ π' ν) → IsUnit d := fun d hd ↦ by
    refine hspec.2.1 d fun ν ↦ ?_
    obtain ⟨ν₀, hν₀⟩ := (cycShift_bijective n p q).surjective ν
    simpa only [π', hν₀] using hd ν₀
  have hpos' : ∀ ν : DASEPState n p q,
      0 < MvPolynomial.eval dasepBasePt ((π' ν).map (algebraMap ℤ ℝ)) :=
    fun ν ↦ hspec.2.2 (cycShift ν)
  exact congrFun (dasepStationaryPoly_eq_of hp hqn ⟨hstat', hprim', hpos'⟩) μ

end StationaryPoly

end Papers.arxiv_2312_09427
