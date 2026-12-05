module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00892.Defs
public import Papers.arxiv_2311_00892.MultiplicativePTAS
public import TauCeti.Algebra.Polynomial.Rolle
public import TauCeti.Algebra.Polynomial.Thom.Roots
public import CslibFrontier.Foundations.Analysis.MvPolynomial.CoordinateCriticalLimit
public import CslibFrontier.Foundations.Analysis.MvPolynomial.CriticalRootFeasibility
public import CslibFrontier.Computability.Complexity.RealAlgebraic.RootIsolation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Algebraic System Solving and Thom-Encoded Factorizations (`main.tex` §2.2, `thm:ETR`)

Formalizes the real-algebraic backend invoked in Section 2.2 (`thm:ETR`, `main.tex:591–600`),
Figure 2 Steps (1)(a)–(b) (`main.tex:654–667`), and Theorem `thm:main` (`main.tex:214`) by
connecting `TauCeti`'s Thom encodings and `CslibFrontier`'s critical-point algebraic-feasibility
and polynomial-time Sturm root-isolation machinery:

* `polynomialRolle_real` & `ThomReal.unique_val`: Rolle's theorem for `ℝ[X]` and uniqueness of the
  real root encoded by a `ThomReal` (`Polynomial.thomEncoding`).
* `exists_thomReal_solution_of_nonneg` & `exists_thomReal_solution_of_polySystem`: any feasible
  finite system of integer polynomial equations and inequations over `ℝ^n` admits a `ThomReal`
  solution with explicit degree (`≤ ell ^ N`) and coefficient-norm bounds.
* `exists_zero_iff_univariate_root_lt_of_polySystem` & `univariate_root_isolation_polyTime`:
  reduces existential feasibility of a real polynomial system to existence of a real root below an
  explicit power-of-two cutoff of a single univariate integer polynomial (`thm:ETR`), paired with
  certified polynomial-time root isolation (`isolateRootsTotal_computableInPolyTime`).
* `exists_thomEncoded_supercore_solution`: any feasible `Supercore` system over a rational matrix
  and rational projection constraints admits a `ThomEncodedFactorization` solution (Figure 2,
  Step (1)(a)–(b)).
* `exists_thomEncoded_l0Opt_factorization` & `exists_thomEncoded_multiplicative_l0_approx`: every
  rational matrix admits Thom-encoded optimal and `(1 + ε)`-approximate rank-`k` factorizations
  (`main.tex:214`).

## Main definitions

* `ThomReal.ofRat`: canonical `ThomReal` encoding of a rational number.
* `sumSqPolySystem`: Rabinowitsch sum-of-squares integer polynomial for a system of equations and
  inequations.
* `RationalProjectionConstraints`: rational-entry version of `ProjectionConstraints`.

## Main results

* `ThomReal.unique_val`: uniqueness of the real root represented by a `ThomReal`.
* `exists_thomReal_solution_of_polySystem`: Thom-encoded real solutions with degree/norm bounds.
* `exists_zero_iff_univariate_root_lt_of_polySystem`: univariate reduction for `thm:ETR`.
* `exists_thomEncoded_supercore_solution`: Thom-encoded solution to `Ξ_1` (`main.tex:654–667`).
* `exists_thomEncoded_l0Opt_factorization`, `exists_thomEncoded_multiplicative_l0_approx`:
  Thom-encoded factorizations for rational matrices (`main.tex:214`).
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix Polynomial MvPolynomial
open scoped BigOperators

/-! ### Rolle's theorem on `ℝ` and uniqueness of `ThomReal` (`main.tex:599`) -/

/-- Rolle's theorem for `ℝ[X]` as an instance of `TauCeti.PolynomialRolle ℝ`. -/
theorem polynomialRolle_real : TauCeti.PolynomialRolle ℝ :=
  TauCeti.PolynomialRolle.of_forall fun p a b hab heq => by
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hab p.continuous.continuousOn heq
    exact ⟨c, hc, by rwa [(p.hasDerivAt c).deriv] at hderiv⟩

/-- A `ThomReal`'s defining integer polynomial and derivative-sign word uniquely determine its
real value (`main.tex:599`). -/
theorem ThomReal.unique_val (t : ThomReal) {y : ℝ}
    (hyRoot : (t.poly.map (Int.castRingHom ℝ)).IsRoot y)
    (hySigns : Polynomial.thomEncoding (t.poly.map (Int.castRingHom ℝ)) y = t.signs) :
    y = t.val := by
  have hpNe : t.poly.map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).2 t.poly_ne_zero
  have hmem : t.signs ∈ (t.poly.map (Int.castRingHom ℝ)).thomEncodings := by
    rw [t.signs_eq]
    exact Polynomial.thomEncoding_mem_thomEncodings hpNe t.isRoot
  obtain ⟨z, _, hzUniq⟩ :=
    Polynomial.existsUnique_eval_eq_zero_thomEncoding_eq polynomialRolle_real hmem
  have hyEq : y = z := hzUniq y ⟨hyRoot, hySigns⟩
  have htEq : t.val = z := hzUniq t.val ⟨t.isRoot, t.signs_eq.symm⟩
  exact hyEq.trans htEq.symm

/-- Construct a `ThomReal` from any nonzero integer polynomial `p` and real root `x`. -/
noncomputable def ThomReal.mkOfRoot (p : Polynomial ℤ) (hp : p ≠ 0) (x : ℝ)
    (hx : (p.map (Int.castRingHom ℝ)).IsRoot x) : ThomReal where
  poly := p
  poly_ne_zero := hp
  val := x
  isRoot := hx
  signs := Polynomial.thomEncoding (p.map (Int.castRingHom ℝ)) x
  signs_eq := rfl

/-- Value of `ThomReal.mkOfRoot`. -/
theorem ThomReal.mkOfRoot_val (p : Polynomial ℤ) (hp : p ≠ 0) (x : ℝ)
    (hx : (p.map (Int.castRingHom ℝ)).IsRoot x) :
    (ThomReal.mkOfRoot p hp x hx).val = x := by rfl

/-- Canonical `ThomReal` representation of a rational number `q` via `q.den * X - q.num`. -/
noncomputable def ThomReal.ofRat (q : ℚ) : ThomReal :=
  ThomReal.mkOfRoot (Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num)
    (by
      intro h0
      have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero, Int.natCast_eq_zero] at hc
      exact q.den_nz hc)
    (q : ℝ)
    (by
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp only [Int.coe_castRingHom, Int.cast_natCast, Rat.cast_def]
      have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
      field_simp [hden]
      ring)

/-- Value of `ThomReal.ofRat q` is `(q : ℝ)`. -/
theorem ThomReal.ofRat_val (q : ℚ) : (ThomReal.ofRat q).val = (q : ℝ) := by rfl

/-! ### Thom-encoded solutions and univariate reduction for polynomial systems (`thm:ETR`) -/

/-- Any feasible nonnegative integer polynomial `F` of degree `≤ ell` (`2 ≤ ell`, `Even (ell + 1)`)
and `coeffNorm1 ≤ 2 ^ b` admits a real zero whose every coordinate is a `ThomReal` of degree
`≤ ell ^ n` and `coeffNorm1 ≤ 2 ^ parametricCoordinateCoeffNormExponent n ell b`. -/
theorem exists_thomReal_solution_of_nonneg {n ell b : ℕ}
    (hell : 2 ≤ ell) (he : Even (ell + 1)) (F : MvPolynomial (Fin n) ℤ)
    (hF : F.totalDegree ≤ ell) (hb : F.coeffNorm1 ≤ 2 ^ b)
    (hFn : ∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x (F.map (Int.castRingHom ℝ)))
    (hex : ∃ x : Fin n → ℝ, MvPolynomial.eval x (F.map (Int.castRingHom ℝ)) = 0) :
    ∃ sol : Fin n → ThomReal,
      MvPolynomial.eval (fun i => (sol i).val) (F.map (Int.castRingHom ℝ)) = 0 ∧
      (∀ i, (sol i).poly.natDegree ≤ ell ^ n) ∧
      (∀ i, (sol i).poly.coeffNorm1 ≤
        2 ^ MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent n ell b) := by
  have hell1 : 1 ≤ ell := by omega
  obtain ⟨x₀, hx₀⟩ := hex
  let C : Set {x : Fin n → ℝ // MvPolynomial.eval x (F.map (Int.castRingHom ℝ)) = 0} := Set.univ
  have hCne : C.Nonempty := ⟨⟨x₀, hx₀⟩, Set.mem_univ _⟩
  obtain ⟨z, _, hzGrid⟩ :=
    MvPolynomial.CriticalSystem.exists_mem_coordinateRootGrid_of_isClopen hell1 he F hF hFn
      C isClopen_univ hCne
  have hzRoot := MvPolynomial.CriticalSystem.mem_coordinateRootGrid.1 hzGrid
  let Q (i : Fin n) : Polynomial ℤ :=
    (Polynomial.Bivariate.swap
      (MvPolynomial.CriticalSystem.parametricCoordinatePolynomial hell1 F hF i)).leadingCoeff
  have hQne (i : Fin n) : Q i ≠ 0 :=
    MvPolynomial.CriticalSystem.leadingCoeff_swap_parametricCoordinatePolynomial_ne_zero
      hell1 F hF i
  let sol (i : Fin n) : ThomReal := ThomReal.mkOfRoot (Q i) (hQne i) (z.val i) (hzRoot i)
  refine ⟨sol, z.property, fun i => ?_, fun i => ?_⟩
  · exact (MvPolynomial.CriticalSystem.leadingCoeff_swap_parametricCoordinatePolynomial_bounds
      hell F hF hb i).1
  · exact (MvPolynomial.CriticalSystem.leadingCoeff_swap_parametricCoordinatePolynomial_bounds
      hell F hF hb i).2

/-- Lift an integer polynomial in `n` variables to `n + m` variables via `Fin.castAdd m`. -/
noncomputable def liftLeftPoly {n m : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial (Fin (n + m)) ℤ :=
  MvPolynomial.rename (Fin.castAdd m) p

/-- Evaluation of `liftLeftPoly p` depends only on the first `n` coordinates. -/
theorem eval_liftLeftPoly {n m : ℕ} (p : MvPolynomial (Fin n) ℤ) (z : Fin (n + m) → ℝ) :
    MvPolynomial.eval z ((liftLeftPoly p).map (Int.castRingHom ℝ)) =
      MvPolynomial.eval (fun i : Fin n => z (Fin.castAdd m i)) (p.map (Int.castRingHom ℝ)) := by
  unfold liftLeftPoly
  rw [MvPolynomial.map_rename, MvPolynomial.eval_rename]
  rfl

/-- Rabinowitsch sum-of-squares nonnegative integer polynomial encoding a finite list of polynomial
equations `eqs` (`g = 0`) and inequations `neqs` (`h ≠ 0`) over `ℝ^n` via auxiliary variables
`y_j` (`(y_j * h_j - 1)^2`). -/
noncomputable def sumSqPolySystem {n : ℕ} (eqs neqs : List (MvPolynomial (Fin n) ℤ)) :
    MvPolynomial (Fin (n + neqs.length)) ℤ :=
  (eqs.map fun g => (liftLeftPoly (m := neqs.length) g) ^ 2).sum +
    ∑ j : Fin neqs.length,
      (MvPolynomial.X (Fin.natAdd n j) * liftLeftPoly (m := neqs.length) neqs[j] - 1) ^ 2

/-- `sumSqPolySystem eqs neqs` is everywhere nonnegative on `ℝ^(n + neqs.length)`. -/
theorem eval_sumSqPolySystem_nonneg {n : ℕ} (eqs neqs : List (MvPolynomial (Fin n) ℤ))
    (z : Fin (n + neqs.length) → ℝ) :
    0 ≤ MvPolynomial.eval z ((sumSqPolySystem eqs neqs).map (Int.castRingHom ℝ)) := by
  unfold sumSqPolySystem
  rw [map_add, map_list_sum, map_sum, MvPolynomial.eval_add]
  have h1 : 0 ≤ MvPolynomial.eval z
      ((eqs.map fun g => (liftLeftPoly (m := neqs.length) g) ^ 2).map
        (MvPolynomial.map (Int.castRingHom ℝ))).sum := by
    rw [map_list_sum]
    refine List.sum_nonneg ?_
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hq
    rw [map_pow, MvPolynomial.eval_pow]
    exact sq_nonneg _
  have h2 : 0 ≤ MvPolynomial.eval z
      (∑ j : Fin neqs.length,
        ((MvPolynomial.X (Fin.natAdd n j) * liftLeftPoly (m := neqs.length) neqs[j] - 1) ^ 2).map
          (Int.castRingHom ℝ)) := by
    rw [map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [map_pow, MvPolynomial.eval_pow]
    exact sq_nonneg _
  linarith

private theorem list_sum_eq_zero_mem {l : List ℝ} (hnn : ∀ x ∈ l, 0 ≤ x) (h0 : l.sum = 0)
    {x : ℝ} (hx : x ∈ l) : x = 0 := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    have ha : 0 ≤ a := hnn a List.mem_cons_self
    have has : ∀ y ∈ as, 0 ≤ y := fun y hy => hnn y (List.mem_cons_of_mem a hy)
    have hsum : 0 ≤ as.sum := List.sum_nonneg has
    rw [List.sum_cons] at h0
    rcases List.mem_cons.1 hx with rfl | hmem
    · linarith
    · exact ih has (by linarith) hmem

/-- Evaluation of `sumSqPolySystem eqs neqs` at `z` vanishes iff the prefix `x = z ∘ Fin.castAdd`
satisfies all equations `eqs` and each Rabinowitsch variable `z (Fin.natAdd n j)` inverts
`neqs[j](x)`. -/
theorem eval_sumSqPolySystem_eq_zero_iff {n : ℕ} (eqs neqs : List (MvPolynomial (Fin n) ℤ))
    (z : Fin (n + neqs.length) → ℝ) :
    MvPolynomial.eval z ((sumSqPolySystem eqs neqs).map (Int.castRingHom ℝ)) = 0 ↔
      (∀ g ∈ eqs, MvPolynomial.eval (fun i => z (Fin.castAdd neqs.length i))
          (g.map (Int.castRingHom ℝ)) = 0) ∧
      (∀ j : Fin neqs.length,
          z (Fin.natAdd n j) *
            MvPolynomial.eval (fun i => z (Fin.castAdd neqs.length i))
              (neqs[j].map (Int.castRingHom ℝ)) = 1) := by
  unfold sumSqPolySystem
  rw [map_add, map_list_sum, map_sum, MvPolynomial.eval_add]
  have h1nn : 0 ≤ MvPolynomial.eval z
      ((eqs.map fun g => (liftLeftPoly (m := neqs.length) g) ^ 2).map
        (MvPolynomial.map (Int.castRingHom ℝ))).sum := by
    rw [map_list_sum]
    refine List.sum_nonneg ?_
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hq
    rw [map_pow, MvPolynomial.eval_pow]
    exact sq_nonneg _
  have h2nn : 0 ≤ MvPolynomial.eval z
      (∑ j : Fin neqs.length,
        ((MvPolynomial.X (Fin.natAdd n j) * liftLeftPoly (m := neqs.length) neqs[j] - 1) ^ 2).map
          (Int.castRingHom ℝ)) := by
    rw [map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [map_pow, MvPolynomial.eval_pow]
    exact sq_nonneg _
  constructor
  · intro h0
    have h1z : MvPolynomial.eval z
        ((eqs.map fun g => (liftLeftPoly (m := neqs.length) g) ^ 2).map
          (MvPolynomial.map (Int.castRingHom ℝ))).sum = 0 := by linarith
    have h2z : MvPolynomial.eval z
        (∑ j : Fin neqs.length,
          ((MvPolynomial.X (Fin.natAdd n j) * liftLeftPoly (m := neqs.length) neqs[j] - 1) ^ 2).map
            (Int.castRingHom ℝ)) = 0 := by linarith
    constructor
    · intro g hg
      rw [map_list_sum] at h1z
      have hmem : MvPolynomial.eval z
          (((liftLeftPoly (m := neqs.length) g) ^ 2).map (Int.castRingHom ℝ)) ∈
          (((eqs.map fun g => (liftLeftPoly (m := neqs.length) g) ^ 2).map
            (MvPolynomial.map (Int.castRingHom ℝ))).map (MvPolynomial.eval z)) :=
        List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      have hsq := list_sum_eq_zero_mem (fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        obtain ⟨g', _, rfl⟩ := List.mem_map.1 hq
        rw [map_pow, MvPolynomial.eval_pow]
        exact sq_nonneg _) h1z hmem
      rw [map_pow, MvPolynomial.eval_pow, eval_liftLeftPoly] at hsq
      exact sq_eq_zero_iff.1 hsq
    · intro j
      rw [map_sum, Finset.sum_eq_zero_iff_of_nonneg] at h2z
      · have hsq := h2z j (Finset.mem_univ j)
        rw [map_pow, map_sub, map_mul, map_one, MvPolynomial.map_X, MvPolynomial.eval_pow,
          MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X,
          map_one, eval_liftLeftPoly] at hsq
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
      · intro i _
        rw [map_pow, MvPolynomial.eval_pow]
        exact sq_nonneg _
  · rintro ⟨heqs, hneqs⟩
    have h1z : MvPolynomial.eval z
        ((eqs.map fun g => (liftLeftPoly (m := neqs.length) g) ^ 2).map
          (MvPolynomial.map (Int.castRingHom ℝ))).sum = 0 := by
      rw [map_list_sum]
      refine List.sum_eq_zero ?_
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
      rw [map_pow, MvPolynomial.eval_pow, eval_liftLeftPoly, heqs g hg, zero_pow two_ne_zero]
    have h2z : MvPolynomial.eval z
        (∑ j : Fin neqs.length,
          ((MvPolynomial.X (Fin.natAdd n j) * liftLeftPoly (m := neqs.length) neqs[j] - 1) ^ 2).map
            (Int.castRingHom ℝ)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_pow, map_sub, map_mul, map_one, MvPolynomial.map_X, MvPolynomial.eval_pow,
        MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        map_one, eval_liftLeftPoly, hneqs j, sub_self, zero_pow two_ne_zero]
    rw [h1z, h2z, add_zero]

/-- A real polynomial system `(eqs, neqs)` has a real solution iff `sumSqPolySystem eqs neqs` has a
real zero. -/
theorem exists_zero_sumSqPolySystem_iff {n : ℕ} (eqs neqs : List (MvPolynomial (Fin n) ℤ)) :
    (∃ z : Fin (n + neqs.length) → ℝ,
        MvPolynomial.eval z ((sumSqPolySystem eqs neqs).map (Int.castRingHom ℝ)) = 0) ↔
      ∃ x : Fin n → ℝ,
        (∀ g ∈ eqs, MvPolynomial.eval x (g.map (Int.castRingHom ℝ)) = 0) ∧
        (∀ h ∈ neqs, MvPolynomial.eval x (h.map (Int.castRingHom ℝ)) ≠ 0) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨heqs, hneqs⟩ := (eval_sumSqPolySystem_eq_zero_iff eqs neqs z).1 hz
    refine ⟨fun i => z (Fin.castAdd neqs.length i), heqs, fun h hh => ?_⟩
    obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.1 hh
    let jFin : Fin neqs.length := ⟨j, hjLt⟩
    have h1 := hneqs jFin
    intro h0
    have h0' : MvPolynomial.eval (fun i => z (Fin.castAdd neqs.length i))
        (neqs[jFin].map (Int.castRingHom ℝ)) = 0 := h0
    rw [h0', mul_zero] at h1
    exact zero_ne_one h1
  · rintro ⟨x, heqs, hneqs⟩
    let z : Fin (n + neqs.length) → ℝ := fun idx =>
      if h : idx.val < n then x ⟨idx.val, h⟩
      else (MvPolynomial.eval x ((neqs[idx.val - n]'(by omega)).map (Int.castRingHom ℝ)))⁻¹
    refine ⟨z, (eval_sumSqPolySystem_eq_zero_iff eqs neqs z).2 ⟨?_, ?_⟩⟩
    · have hpref : (fun i : Fin n => z (Fin.castAdd neqs.length i)) = x := by
        ext i; simp [z, Fin.castAdd]
      rw [hpref]; exact heqs
    · intro j
      have hpref : (fun i : Fin n => z (Fin.castAdd neqs.length i)) = x := by
        ext i; simp [z, Fin.castAdd]
      rw [hpref]
      have hz : z (Fin.natAdd n j) =
          (MvPolynomial.eval x (neqs[j].map (Int.castRingHom ℝ)))⁻¹ := by
        have hnot : ¬ (n + j.val < n) := by omega
        have hsub : n + j.val - n = j.val := by omega
        simp [z, Fin.natAdd, hnot, hsub]
      rw [hz]
      exact inv_mul_cancel₀ (hneqs neqs[j] (List.getElem_mem j.isLt))

/-- **Thom-encoded real solution theorem (`main.tex:599–600`, Basu–Pollack–Roy Theorem 3.10)**:
every feasible finite system of integer polynomial equations `eqs` and inequations `neqs` over
`ℝ^n` admits a real solution whose every coordinate is represented by a `ThomReal` with explicit
degree and coefficient-norm bounds. -/
theorem exists_thomReal_solution_of_polySystem {n : ℕ}
    (eqs neqs : List (MvPolynomial (Fin n) ℤ))
    (hex : ∃ x : Fin n → ℝ,
      (∀ g ∈ eqs, MvPolynomial.eval x (g.map (Int.castRingHom ℝ)) = 0) ∧
      (∀ h ∈ neqs, MvPolynomial.eval x (h.map (Int.castRingHom ℝ)) ≠ 0)) :
    let F := sumSqPolySystem eqs neqs
    let ell := 2 * F.totalDegree + 3
    let b := F.coeffNorm1.size
    ∃ sol : Fin n → ThomReal,
      (∀ g ∈ eqs, MvPolynomial.eval (fun i => (sol i).val) (g.map (Int.castRingHom ℝ)) = 0) ∧
      (∀ h ∈ neqs, MvPolynomial.eval (fun i => (sol i).val) (h.map (Int.castRingHom ℝ)) ≠ 0) ∧
      (∀ i, (sol i).poly.natDegree ≤ ell ^ (n + neqs.length)) ∧
      (∀ i, (sol i).poly.coeffNorm1 ≤
        2 ^ MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent
          (n + neqs.length) ell b) := by
  intro F ell b
  have hell : 2 ≤ ell := by omega
  have he : Even (ell + 1) := ⟨F.totalDegree + 2, by omega⟩
  have hF : F.totalDegree ≤ ell := by omega
  have hb : F.coeffNorm1 ≤ 2 ^ b := (Nat.lt_size_self F.coeffNorm1).le
  have hFn := eval_sumSqPolySystem_nonneg eqs neqs
  have hexF := (exists_zero_sumSqPolySystem_iff eqs neqs).2 hex
  obtain ⟨solFull, hzero, hdeg, hnorm⟩ :=
    exists_thomReal_solution_of_nonneg hell he F hF hb hFn hexF
  obtain ⟨heqs, hneqs⟩ := (eval_sumSqPolySystem_eq_zero_iff eqs neqs
    (fun idx => (solFull idx).val)).1 hzero
  refine ⟨fun i => solFull (Fin.castAdd neqs.length i), heqs, fun h hh => ?_,
    fun i => hdeg (Fin.castAdd neqs.length i), fun i => hnorm (Fin.castAdd neqs.length i)⟩
  obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.1 hh
  let jFin : Fin neqs.length := ⟨j, hjLt⟩
  have h1 := hneqs jFin
  intro h0
  have h0' : MvPolynomial.eval (fun i => (solFull (Fin.castAdd neqs.length i)).val)
      (neqs[jFin].map (Int.castRingHom ℝ)) = 0 := h0
  rw [h0', mul_zero] at h1
  exact zero_ne_one h1

/-- **Existential Theory of the Reals univariate reduction (`thm:ETR`, `main.tex:591–593`)**:
feasibility of any finite integer polynomial system `(eqs, neqs)` over `ℝ^n` is equivalent to
existence of a real root strictly below `2 ^ (H + 1)` of an explicit univariate integer polynomial
`q`, whose real roots are certifiedly isolable in polynomial time by
`Cslib.Complexity.RealAlgebraic.isolateRootsTotal_computableInPolyTime`. -/
theorem exists_zero_iff_univariate_root_lt_of_polySystem {n : ℕ}
    (eqs neqs : List (MvPolynomial (Fin n) ℤ)) :
    let F := sumSqPolySystem eqs neqs
    let ell := 2 * F.totalDegree + 3
    let b := F.coeffNorm1.size
    let H := MvPolynomial.CriticalSystem.parametricValueCoeffNormExponent (n + neqs.length) ell b
    let q := MvPolynomial.CriticalSystem.valuePolynomial (by omega : 1 ≤ ell)
      (fun i => (MvPolynomial.CriticalSystem.separatedCenters ell i : ℤ))
      (2 ^ MvPolynomial.CriticalSystem.criticalParameterExponent (n + neqs.length) ell b)
      F (by omega : F.totalDegree ≤ ell)
    (∃ x : Fin n → ℝ,
      (∀ g ∈ eqs, MvPolynomial.eval x (g.map (Int.castRingHom ℝ)) = 0) ∧
      (∀ h ∈ neqs, MvPolynomial.eval x (h.map (Int.castRingHom ℝ)) ≠ 0)) ↔
    ∃ η : ℝ, η < 2 ^ (H + 1) ∧ (q.map (Int.castRingHom ℝ)).IsRoot η := by
  intro F ell b H q
  have hell : 2 ≤ ell := by omega
  have he : Even (ell + 1) := ⟨F.totalDegree + 2, by omega⟩
  have hF : F.totalDegree ≤ ell := by omega
  have hb : F.coeffNorm1 ≤ 2 ^ b := (Nat.lt_size_self F.coeffNorm1).le
  rw [← exists_zero_sumSqPolySystem_iff]
  exact MvPolynomial.CriticalSystem.exists_zero_iff_exists_root_lt_at_integerParameterExclusion
    hell he F hF hb (eval_sumSqPolySystem_nonneg eqs neqs)

/-- Upstream recall (`CslibFrontier`): certified polynomial-time Sturm-bisection real-root
isolation for rational univariate polynomials (`main.tex:591–600`). -/
theorem univariate_root_isolation_polyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      Cslib.RealRoot.isolateRootsTotal
      Cslib.Complexity.RealAlgebraic.encRatPoly
      Cslib.Complexity.RealAlgebraic.encRootIntervals :=
  Cslib.Complexity.RealAlgebraic.isolateRootsTotal_computableInPolyTime

/-! ### Gram determinant criterion and rational supercore encoding (`main.tex:654–667`) -/

/-- A finite family of vectors `v : Fin m → Fin k → ℝ` is linearly independent over `ℝ` iff its
`m × m` Gram matrix `(Matrix.of v) * (Matrix.of v)ᵀ` has nonzero determinant. -/
theorem linearIndependent_iff_det_gram_ne_zero {m k : ℕ} (v : Fin m → Fin k → ℝ) :
    LinearIndependent ℝ v ↔ (Matrix.of v * (Matrix.of v)ᵀ).det ≠ 0 := by
  let M : Matrix (Fin m) (Fin k) ℝ := Matrix.of v
  let G : Matrix (Fin m) (Fin m) ℝ := M * Mᵀ
  have hker : ∀ c : Fin m → ℝ, G.mulVec c = 0 ↔ Mᵀ.mulVec c = 0 := fun c => by
    constructor
    · intro hG
      have hdot : dotProduct (Mᵀ.mulVec c) (Mᵀ.mulVec c) = 0 := by
        have h1 : dotProduct c (G.mulVec c) = 0 := by rw [hG, dotProduct_zero]
        have h2 : dotProduct c (G.mulVec c) = dotProduct (Mᵀ.mulVec c) (Mᵀ.mulVec c) := by
          simp only [G, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun a _ => by ring
        linarith
      ext t
      have hsum : ∑ s : Fin k, (Mᵀ.mulVec c s) ^ 2 = 0 := by
        simpa only [dotProduct, sq] using hdot
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).1 hsum t
        (Finset.mem_univ t)
      exact sq_eq_zero_iff.1 hsq
    · intro hM
      simp only [G, ← Matrix.mulVec_mulVec, hM, Matrix.mulVec_zero]
  have hvec : ∀ c : Fin m → ℝ, Mᵀ.mulVec c = 0 ↔ ∑ a : Fin m, c a • v a = 0 := fun c => by
    constructor <;> intro h
    · ext t
      have ht := congrFun h t
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using ht
    · ext t
      have ht := congrFun h t
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using ht
  rw [Fintype.linearIndependent_iff, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro hli ⟨c, hcne, hc0⟩
    apply hcne
    ext a
    exact hli c ((hvec c).1 ((hker c).1 hc0)) a
  · intro hno c hc
    by_contra hne
    have hcne : c ≠ 0 := fun h0 => hne (fun _ => by rw [h0]; rfl)
    exact hno ⟨c, hcne, (hker c).2 ((hvec c).2 hc)⟩

/-- Clear denominator `q.den` inside a common multiple `D`: `(D / q.den) * q.num ∈ ℤ`. -/
private def scaleRatByDenom (D : ℕ) (q : ℚ) : ℤ :=
  ((D / q.den : ℕ) : ℤ) * q.num

private theorem scaleRatByDenom_cast {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    ((scaleRatByDenom D q : ℤ) : ℝ) = (D : ℝ) * (q : ℝ) := by
  unfold scaleRatByDenom
  have hmul : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  rw [Int.cast_mul, Int.cast_natCast, Rat.cast_def]
  field_simp [hden]
  calc ((D / q.den : ℕ) : ℝ) * (q.num : ℝ) * (q.den : ℝ)
      = (((D / q.den : ℕ) : ℝ) * (q.den : ℝ)) * (q.num : ℝ) := by ring
    _ = (D : ℝ) * (q.num : ℝ) := by rw [hmul]
    _ = (q.num : ℝ) * (D : ℝ) := mul_comm _ _

/-- Rational-coefficient projection constraints (the rational inputs solved in Step (1)(a)–(b) of
Figure 2, `main.tex:654–667`). -/
@[ext]
structure RationalProjectionConstraints (nR nC k tR tC : ℕ) where
  /-- Rational linear projection matrix for rows. -/
  rowProj : Matrix (Fin tR) (Fin k) ℚ
  /-- Rational linear projection matrix for columns. -/
  colProj : Matrix (Fin tC) (Fin k) ℚ
  /-- Rational target projection vector for each row. -/
  rowTarget : Fin nR → Fin tR → ℚ
  /-- Rational target projection vector for each column. -/
  colTarget : Fin nC → Fin tC → ℚ

/-- Cast `RationalProjectionConstraints` entrywise to real `ProjectionConstraints`. -/
def RationalProjectionConstraints.toReal {nR nC k tR tC : ℕ}
    (rpc : RationalProjectionConstraints nR nC k tR tC) :
    ProjectionConstraints nR nC k tR tC where
  rowProj := rpc.rowProj.map Rat.cast
  colProj := rpc.colProj.map Rat.cast
  rowTarget := fun i r => (rpc.rowTarget i r : ℝ)
  colTarget := fun j c => (rpc.colTarget j c : ℝ)

/-- **Thom-encoded supercore solution (`main.tex:654–667`)**: for any rational matrix `A`, rational
projection constraints `rpc`, and supercore `sc`, if `Ξ_1(sc)` admits a real solution `(uS, wS)`,
then `Ξ_1(sc)` admits a `ThomEncodedFactorization` solution whose entries are Thom-encoded
algebraic real numbers. -/
theorem exists_thomEncoded_supercore_solution {nR nC k tR tC : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℚ)
    (rpc : RationalProjectionConstraints nR nC k tR tC)
    (sc : Supercore nR nC)
    (hFeas : ∃ (uS : Fin nR → Fin k → ℝ) (wS : Fin nC → Fin k → ℝ),
      sc.IsSolution (A.map Rat.cast) rpc.toReal uS wS) :
    ∃ F : ThomEncodedFactorization nR nC k,
      sc.IsSolution (A.map Rat.cast) rpc.toReal (fun i => F.matU i) (fun j => F.matW j) := by
  classical
  let α := (Fin nR × Fin k) ⊕ (Fin nC × Fin k)
  let N := Fintype.card α
  let e : α ≃ Fin N := Fintype.equivFin α
  let uVar (i : Fin nR) (t : Fin k) : MvPolynomial (Fin N) ℤ :=
    MvPolynomial.X (e (Sum.inl (i, t)))
  let wVar (j : Fin nC) (t : Fin k) : MvPolynomial (Fin N) ℤ :=
    MvPolynomial.X (e (Sum.inr (j, t)))
  let pack (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ) : Fin N → ℝ :=
    fun idx => Sum.elim (fun p => u p.1 p.2) (fun q => w q.1 q.2) (e.symm idx)
  have hEvalU : ∀ (x : Fin N → ℝ) (i : Fin nR) (t : Fin k),
      MvPolynomial.eval x ((uVar i t).map (Int.castRingHom ℝ)) = x (e (Sum.inl (i, t))) := by
    intro x i t; simp [uVar]
  have hEvalW : ∀ (x : Fin N → ℝ) (j : Fin nC) (t : Fin k),
      MvPolynomial.eval x ((wVar j t).map (Int.castRingHom ℝ)) = x (e (Sum.inr (j, t))) := by
    intro x j t; simp [wVar]
  -- 1. Agreement equations `A.den * (u_i ⬝ w_j) - A.num = 0` for `(i, j) ∈ sc.edges`.
  let edgePoly (p : Fin nR × Fin nC) : MvPolynomial (Fin N) ℤ :=
    MvPolynomial.C ((A p.1 p.2).den : ℤ) * (∑ t : Fin k, uVar p.1 t * wVar p.2 t) -
      MvPolynomial.C (A p.1 p.2).num
  have hEdgePoly : ∀ (x : Fin N → ℝ) (p : Fin nR × Fin nC),
      MvPolynomial.eval x ((edgePoly p).map (Int.castRingHom ℝ)) = 0 ↔
        dotProduct (fun t => x (e (Sum.inl (p.1, t)))) (fun t => x (e (Sum.inr (p.2, t)))) =
          (A p.1 p.2 : ℝ) := by
    intro x p
    have hden : ((A p.1 p.2).den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (A p.1 p.2).den_nz
    simp only [edgePoly, map_sub, map_mul, MvPolynomial.map_C, map_sum,
      MvPolynomial.eval_C, MvPolynomial.eval_X, uVar, wVar,
      MvPolynomial.map_X, Int.coe_castRingHom, Int.cast_natCast, sub_eq_zero, dotProduct]
    rw [Rat.cast_def, eq_div_iff hden, mul_comm]
  -- 2. Gram determinant polynomials for row/column subsets.
  let rowGramPoly (I : Finset (Fin nR)) : MvPolynomial (Fin N) ℤ :=
    let eI : Fin I.card ≃ I := I.equivFin.symm
    (Matrix.of fun (a b : Fin I.card) =>
      ∑ t : Fin k, uVar (eI a).1 t * uVar (eI b).1 t).det
  let colGramPoly (J : Finset (Fin nC)) : MvPolynomial (Fin N) ℤ :=
    let eJ : Fin J.card ≃ J := J.equivFin.symm
    (Matrix.of fun (a b : Fin J.card) =>
      ∑ t : Fin k, wVar (eJ a).1 t * wVar (eJ b).1 t).det
  have hRowGram : ∀ (x : Fin N → ℝ) (I : Finset (Fin nR)),
      MvPolynomial.eval x ((rowGramPoly I).map (Int.castRingHom ℝ)) ≠ 0 ↔
        IsIndepSubset (fun i t => x (e (Sum.inl (i, t)))) I := by
    intro x I
    let eI : Fin I.card ≃ I := I.equivFin.symm
    let φ : MvPolynomial (Fin N) ℤ →+* ℝ := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x
    have hmap : MvPolynomial.eval x ((rowGramPoly I).map (Int.castRingHom ℝ)) =
        φ (rowGramPoly I) := by
      rw [MvPolynomial.eval_map]; rfl
    rw [hmap]
    dsimp only [rowGramPoly]
    rw [RingHom.map_det]
    let vI : Fin I.card → Fin k → ℝ := fun a t => x (e (Sum.inl ((eI a).1, t)))
    have hMat : φ.mapMatrix (Matrix.of fun (a b : Fin I.card) =>
        ∑ t : Fin k, uVar (eI a).1 t * uVar (eI b).1 t) =
        Matrix.of vI * (Matrix.of vI)ᵀ := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
        Matrix.transpose_apply, map_sum, map_mul, φ, uVar, MvPolynomial.eval₂Hom_X', vI]
    rw [hMat, ← linearIndependent_iff_det_gram_ne_zero vI, isIndepSubset_iff]
    exact ⟨fun h => by
        simpa only [Function.comp_def, vI, Equiv.apply_symm_apply] using
          h.comp eI.symm eI.symm.injective,
      fun h => h.comp eI eI.injective⟩
  have hColGram : ∀ (x : Fin N → ℝ) (J : Finset (Fin nC)),
      MvPolynomial.eval x ((colGramPoly J).map (Int.castRingHom ℝ)) ≠ 0 ↔
        IsIndepSubset (fun j t => x (e (Sum.inr (j, t)))) J := by
    intro x J
    let eJ : Fin J.card ≃ J := J.equivFin.symm
    let φ : MvPolynomial (Fin N) ℤ →+* ℝ := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x
    have hmap : MvPolynomial.eval x ((colGramPoly J).map (Int.castRingHom ℝ)) =
        φ (colGramPoly J) := by
      rw [MvPolynomial.eval_map]; rfl
    rw [hmap]
    dsimp only [colGramPoly]
    rw [RingHom.map_det]
    let vJ : Fin J.card → Fin k → ℝ := fun a t => x (e (Sum.inr ((eJ a).1, t)))
    have hMat : φ.mapMatrix (Matrix.of fun (a b : Fin J.card) =>
        ∑ t : Fin k, wVar (eJ a).1 t * wVar (eJ b).1 t) =
        Matrix.of vJ * (Matrix.of vJ)ᵀ := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
        Matrix.transpose_apply, map_sum, map_mul, φ, wVar, MvPolynomial.eval₂Hom_X', vJ]
    rw [hMat, ← linearIndependent_iff_det_gram_ne_zero vJ, isIndepSubset_iff]
    exact ⟨fun h => by
        simpa only [Function.comp_def, vJ, Equiv.apply_symm_apply] using
          h.comp eJ.symm eJ.symm.injective,
      fun h => h.comp eJ eJ.injective⟩
  -- 3. Rational projection constraint equations for `i ∈ sc.rows`, `j ∈ sc.cols`.
  let rowProjPoly (i : Fin nR) (r : Fin tR) : MvPolynomial (Fin N) ℤ :=
    let D : ℕ := (rpc.rowTarget i r).den * ∏ t : Fin k, (rpc.rowProj r t).den
    (∑ t : Fin k, MvPolynomial.C (scaleRatByDenom D (rpc.rowProj r t)) * uVar i t) -
      MvPolynomial.C (scaleRatByDenom D (rpc.rowTarget i r))
  let colProjPoly (j : Fin nC) (c : Fin tC) : MvPolynomial (Fin N) ℤ :=
    let D : ℕ := (rpc.colTarget j c).den * ∏ t : Fin k, (rpc.colProj c t).den
    (∑ t : Fin k, MvPolynomial.C (scaleRatByDenom D (rpc.colProj c t)) * wVar j t) -
      MvPolynomial.C (scaleRatByDenom D (rpc.colTarget j c))
  have hRowProjPoly : ∀ (x : Fin N → ℝ) (i : Fin nR) (r : Fin tR),
      MvPolynomial.eval x ((rowProjPoly i r).map (Int.castRingHom ℝ)) = 0 ↔
        (rpc.toReal.rowProj.mulVec (fun t => x (e (Sum.inl (i, t))))) r =
          rpc.toReal.rowTarget i r := by
    intro x i r
    let D : ℕ := (rpc.rowTarget i r).den * ∏ t : Fin k, (rpc.rowProj r t).den
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (Nat.mul_pos (rpc.rowTarget i r).pos
      (Finset.prod_pos fun t _ => (rpc.rowProj r t).pos))
    have hdvdT : (rpc.rowTarget i r).den ∣ D := dvd_mul_right _ _
    have hdvdM : ∀ t : Fin k, (rpc.rowProj r t).den ∣ D := fun t =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) _
    have hev : MvPolynomial.eval x ((rowProjPoly i r).map (Int.castRingHom ℝ)) =
        (D : ℝ) * ((rpc.toReal.rowProj.mulVec (fun t => x (e (Sum.inl (i, t))))) r -
          rpc.toReal.rowTarget i r) := by
      simp only [rowProjPoly, map_sub, map_sum, map_mul, MvPolynomial.map_C,
        MvPolynomial.eval_C, uVar, MvPolynomial.map_X, MvPolynomial.eval_X, Int.coe_castRingHom,
        RationalProjectionConstraints.toReal, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [scaleRatByDenom_cast hdvdT]
      have hsum : ∑ t : Fin k,
          ((scaleRatByDenom D (rpc.rowProj r t) : ℤ) : ℝ) * x (e (Sum.inl (i, t))) =
          (D : ℝ) * ∑ t : Fin k, (rpc.rowProj r t : ℝ) * x (e (Sum.inl (i, t))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [scaleRatByDenom_cast (hdvdM t), mul_assoc]
      rw [hsum, ← mul_sub]
    rw [hev, mul_eq_zero, or_iff_right hDpos.ne', sub_eq_zero]
  have hColProjPoly : ∀ (x : Fin N → ℝ) (j : Fin nC) (c : Fin tC),
      MvPolynomial.eval x ((colProjPoly j c).map (Int.castRingHom ℝ)) = 0 ↔
        (rpc.toReal.colProj.mulVec (fun t => x (e (Sum.inr (j, t))))) c =
          rpc.toReal.colTarget j c := by
    intro x j c
    let D : ℕ := (rpc.colTarget j c).den * ∏ t : Fin k, (rpc.colProj c t).den
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (Nat.mul_pos (rpc.colTarget j c).pos
      (Finset.prod_pos fun t _ => (rpc.colProj c t).pos))
    have hdvdT : (rpc.colTarget j c).den ∣ D := dvd_mul_right _ _
    have hdvdM : ∀ t : Fin k, (rpc.colProj c t).den ∣ D := fun t =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) _
    have hev : MvPolynomial.eval x ((colProjPoly j c).map (Int.castRingHom ℝ)) =
        (D : ℝ) * ((rpc.toReal.colProj.mulVec (fun t => x (e (Sum.inr (j, t))))) c -
          rpc.toReal.colTarget j c) := by
      simp only [colProjPoly, map_sub, map_sum, map_mul, MvPolynomial.map_C,
        MvPolynomial.eval_C, wVar, MvPolynomial.map_X, MvPolynomial.eval_X, Int.coe_castRingHom,
        RationalProjectionConstraints.toReal, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [scaleRatByDenom_cast hdvdT]
      have hsum : ∑ t : Fin k,
          ((scaleRatByDenom D (rpc.colProj c t) : ℤ) : ℝ) * x (e (Sum.inr (j, t))) =
          (D : ℝ) * ∑ t : Fin k, (rpc.colProj c t : ℝ) * x (e (Sum.inr (j, t))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [scaleRatByDenom_cast (hdvdM t), mul_assoc]
      rw [hsum, ← mul_sub]
    rw [hev, mul_eq_zero, or_iff_right hDpos.ne', sub_eq_zero]
  -- Assemble the finite lists `eqs` and `neqs` of integer polynomials.
  let depR := sc.rows.powerset.filter fun I => I ∉ sc.indepR
  let depC := sc.cols.powerset.filter fun J => J ∉ sc.indepC
  let indR := sc.rows.powerset.filter fun I => I ∈ sc.indepR
  let indC := sc.cols.powerset.filter fun J => J ∈ sc.indepC
  let eqs : List (MvPolynomial (Fin N) ℤ) :=
    sc.edges.toList.map edgePoly ++
    depR.toList.map rowGramPoly ++
    depC.toList.map colGramPoly ++
    (sc.rows ×ˢ (Finset.univ : Finset (Fin tR))).toList.map (fun ir => rowProjPoly ir.1 ir.2) ++
    (sc.cols ×ˢ (Finset.univ : Finset (Fin tC))).toList.map (fun jc => colProjPoly jc.1 jc.2)
  let neqs : List (MvPolynomial (Fin N) ℤ) :=
    indR.toList.map rowGramPoly ++ indC.toList.map colGramPoly
  -- Verify feasibility of `(eqs, neqs)` from `(uS, wS)`.
  obtain ⟨uS, wS, hSol⟩ := hFeas
  obtain ⟨hE, hIR, hIC, hPR, hPC⟩ := Supercore.isSolution_iff.1 hSol
  have hexSys : ∃ x : Fin N → ℝ,
      (∀ g ∈ eqs, MvPolynomial.eval x (g.map (Int.castRingHom ℝ)) = 0) ∧
      (∀ h ∈ neqs, MvPolynomial.eval x (h.map (Int.castRingHom ℝ)) ≠ 0) := by
    refine ⟨pack uS wS, ?_, ?_⟩
    · intro g hg
      have hU : ∀ i t, pack uS wS (e (Sum.inl (i, t))) = uS i t := fun i t => by simp [pack]
      have hW : ∀ j t, pack uS wS (e (Sum.inr (j, t))) = wS j t := fun j t => by simp [pack]
      simp only [eqs, List.mem_append, List.mem_map, Finset.mem_toList] at hg
      rcases hg with ((((⟨p, hp, rfl⟩ | ⟨I, hI, rfl⟩) | ⟨J, hJ, rfl⟩) | ⟨ir, hir, rfl⟩) |
          ⟨jc, hjc, rfl⟩)
      · rw [hEdgePoly]
        simpa only [hU, hW, Matrix.map_apply] using hE p hp
      · by_contra hne
        have hInd := (hRowGram (pack uS wS) I).1 hne
        have hSub : I ⊆ sc.rows := Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1
        have hNot : I ∉ sc.indepR := (Finset.mem_filter.1 hI).2
        have hInd' : IsIndepSubset uS I := by simpa only [hU] using hInd
        exact hNot ((hIR I hSub).1 hInd')
      · by_contra hne
        have hInd := (hColGram (pack uS wS) J).1 hne
        have hSub : J ⊆ sc.cols := Finset.mem_powerset.1 (Finset.mem_filter.1 hJ).1
        have hNot : J ∉ sc.indepC := (Finset.mem_filter.1 hJ).2
        have hInd' : IsIndepSubset wS J := by simpa only [hW] using hInd
        exact hNot ((hIC J hSub).1 hInd')
      · rw [hRowProjPoly]
        have hi := (Finset.mem_product.1 hir).1
        have h1 := congrFun (ProjectionConstraints.satisfiesRow_iff.1 (hPR ir.1 hi)) ir.2
        simpa only [hU] using h1
      · rw [hColProjPoly]
        have hj := (Finset.mem_product.1 hjc).1
        have h1 := congrFun (ProjectionConstraints.satisfiesCol_iff.1 (hPC jc.1 hj)) jc.2
        simpa only [hW] using h1
    · intro h hh
      have hU : ∀ i t, pack uS wS (e (Sum.inl (i, t))) = uS i t := fun i t => by simp [pack]
      have hW : ∀ j t, pack uS wS (e (Sum.inr (j, t))) = wS j t := fun j t => by simp [pack]
      simp only [neqs, List.mem_append, List.mem_map, Finset.mem_toList] at hh
      rcases hh with ⟨I, hI, rfl⟩ | ⟨J, hJ, rfl⟩
      · rw [hRowGram]
        have hSub := Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1
        have hMem := (Finset.mem_filter.1 hI).2
        simpa only [hU] using (hIR I hSub).2 hMem
      · rw [hColGram]
        have hSub := Finset.mem_powerset.1 (Finset.mem_filter.1 hJ).1
        have hMem := (Finset.mem_filter.1 hJ).2
        simpa only [hW] using (hIC J hSub).2 hMem
  -- Extract a `ThomReal` solution and unpack into `ThomEncodedFactorization`.
  obtain ⟨sol, hSolEqs, hSolNeqs, _, _⟩ := exists_thomReal_solution_of_polySystem eqs neqs hexSys
  let F : ThomEncodedFactorization nR nC k :=
    { entryU := fun i t => sol (e (Sum.inl (i, t)))
      entryW := fun j t => sol (e (Sum.inr (j, t))) }
  have hmatU : ∀ i : Fin nR, F.matU i = fun t => (sol (e (Sum.inl (i, t)))).val :=
    fun i => funext fun t => F.matU_apply i t
  have hmatW : ∀ j : Fin nC, F.matW j = fun t => (sol (e (Sum.inr (j, t)))).val :=
    fun j => funext fun t => F.matW_apply j t
  refine ⟨F, Supercore.isSolution_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    have hmem : edgePoly p ∈ eqs := by
      simp only [eqs, List.mem_append, List.mem_map, Finset.mem_toList]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
    have h1 := (hEdgePoly (fun idx => (sol idx).val) p).1 (hSolEqs _ hmem)
    rw [hmatU p.1, hmatW p.2, Matrix.map_apply]
    exact h1
  · intro I hIsub
    rw [funext hmatU]
    constructor
    · intro hInd
      by_contra hNot
      have hIdep : I ∈ depR := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hIsub, hNot⟩
      have hmem : rowGramPoly I ∈ eqs := by
        simp only [eqs, List.mem_append, List.mem_map, Finset.mem_toList]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨I, hIdep, rfl⟩)))
      have h0 := hSolEqs _ hmem
      have hne := (hRowGram (fun idx => (sol idx).val) I).2 hInd
      exact hne h0
    · intro hMem
      have hIind : I ∈ indR := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hIsub, hMem⟩
      have hmem : rowGramPoly I ∈ neqs := by
        simp only [neqs, List.mem_append, List.mem_map, Finset.mem_toList]
        exact Or.inl ⟨I, hIind, rfl⟩
      exact (hRowGram (fun idx => (sol idx).val) I).1 (hSolNeqs _ hmem)
  · intro J hJsub
    rw [funext hmatW]
    constructor
    · intro hInd
      by_contra hNot
      have hJdep : J ∈ depC := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hJsub, hNot⟩
      have hmem : colGramPoly J ∈ eqs := by
        simp only [eqs, List.mem_append, List.mem_map, Finset.mem_toList]
        exact Or.inl (Or.inl (Or.inr ⟨J, hJdep, rfl⟩))
      have h0 := hSolEqs _ hmem
      have hne := (hColGram (fun idx => (sol idx).val) J).2 hInd
      exact hne h0
    · intro hMem
      have hJind : J ∈ indC := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hJsub, hMem⟩
      have hmem : colGramPoly J ∈ neqs := by
        simp only [neqs, List.mem_append, List.mem_map, Finset.mem_toList]
        exact Or.inr ⟨J, hJind, rfl⟩
      exact (hColGram (fun idx => (sol idx).val) J).1 (hSolNeqs _ hmem)
  · intro i hi
    rw [ProjectionConstraints.satisfiesRow_iff]
    ext r
    have hmem : rowProjPoly i r ∈ eqs := by
      simp only [eqs, List.mem_append, List.mem_map, Finset.mem_toList]
      exact Or.inl (Or.inr ⟨(i, r), Finset.mem_product.2 ⟨hi, Finset.mem_univ r⟩, rfl⟩)
    have h1 := (hRowProjPoly (fun idx => (sol idx).val) i r).1 (hSolEqs _ hmem)
    rw [hmatU i]
    exact h1
  · intro j hj
    rw [ProjectionConstraints.satisfiesCol_iff]
    ext c
    have hmem : colProjPoly j c ∈ eqs := by
      simp only [eqs, List.mem_append, List.mem_map, Finset.mem_toList]
      exact Or.inr ⟨(j, c), Finset.mem_product.2 ⟨hj, Finset.mem_univ c⟩, rfl⟩
    have h1 := (hColProjPoly (fun idx => (sol idx).val) j c).1 (hSolEqs _ hmem)
    rw [hmatW j]
    exact h1

/-! ### Thom-encoded factorizations for rational matrices (`main.tex:214`) -/

/-- Any real rank-`k` factorization `(U, W)` of a rational matrix `A` can be replaced by a
`ThomEncodedFactorization` with no larger `l0Error` (preserving every matched entry of `A`). -/
theorem exists_thomEncoded_of_real_factorization {nR nC k : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℚ)
    (U : Matrix (Fin nR) (Fin k) ℝ) (W : Matrix (Fin nC) (Fin k) ℝ) :
    ∃ F : ThomEncodedFactorization nR nC k,
      l0Error (A.map Rat.cast) F.matU F.matW ≤ l0Error (A.map Rat.cast) U W := by
  classical
  let E := agreementGraph (A.map Rat.cast) Finset.univ Finset.univ (fun i => U i) (fun j => W j)
  let α := (Fin nR × Fin k) ⊕ (Fin nC × Fin k)
  let N := Fintype.card α
  let e : α ≃ Fin N := Fintype.equivFin α
  let edgePoly (p : Fin nR × Fin nC) : MvPolynomial (Fin N) ℤ :=
    MvPolynomial.C ((A p.1 p.2).den : ℤ) *
      (∑ t : Fin k, MvPolynomial.X (e (Sum.inl (p.1, t))) *
        MvPolynomial.X (e (Sum.inr (p.2, t)))) -
      MvPolynomial.C (A p.1 p.2).num
  let eqs : List (MvPolynomial (Fin N) ℤ) := E.toList.map edgePoly
  have hEdge : ∀ (x : Fin N → ℝ) (p : Fin nR × Fin nC),
      MvPolynomial.eval x ((edgePoly p).map (Int.castRingHom ℝ)) = 0 ↔
        dotProduct (fun t => x (e (Sum.inl (p.1, t)))) (fun t => x (e (Sum.inr (p.2, t)))) =
          (A p.1 p.2 : ℝ) := by
    intro x p
    have hden : ((A p.1 p.2).den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (A p.1 p.2).den_nz
    simp only [edgePoly, map_sub, map_mul, MvPolynomial.map_C, map_sum,
      MvPolynomial.eval_C, MvPolynomial.map_X, MvPolynomial.eval_X,
      Int.coe_castRingHom, Int.cast_natCast, sub_eq_zero, dotProduct]
    rw [Rat.cast_def, eq_div_iff hden, mul_comm]
  have hex : ∃ x : Fin N → ℝ,
      (∀ g ∈ eqs, MvPolynomial.eval x (g.map (Int.castRingHom ℝ)) = 0) ∧
      (∀ h ∈ ([] : List (MvPolynomial (Fin N) ℤ)),
        MvPolynomial.eval x (h.map (Int.castRingHom ℝ)) ≠ 0) := by
    let x₀ : Fin N → ℝ := fun idx => Sum.elim (fun p => U p.1 p.2) (fun q => W q.1 q.2) (e.symm idx)
    refine ⟨x₀, ?_, fun _ h => by cases h⟩
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
    rw [hEdge]
    have hmem := (mem_agreementGraph.1 (Finset.mem_toList.1 hp)).2.2
    simpa only [x₀, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.map_apply] using hmem
  obtain ⟨sol, hSolEqs, _, _, _⟩ := exists_thomReal_solution_of_polySystem eqs [] hex
  let F : ThomEncodedFactorization nR nC k :=
    { entryU := fun i t => sol (e (Sum.inl (i, t)))
      entryW := fun j t => sol (e (Sum.inr (j, t))) }
  have hmatU : ∀ i, F.matU i = fun t => (sol (e (Sum.inl (i, t)))).val :=
    fun i => funext fun t => F.matU_apply i t
  have hmatW : ∀ j, F.matW j = fun t => (sol (e (Sum.inr (j, t)))).val :=
    fun j => funext fun t => F.matW_apply j t
  refine ⟨F, ?_⟩
  rw [l0Error_eq_card_filter, l0Error_eq_card_filter]
  refine Finset.card_le_card fun ⟨i, j⟩ hij => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
  intro hEq
  apply hij
  have hpE : (i, j) ∈ E := mem_agreementGraph.2 ⟨Finset.mem_univ _, Finset.mem_univ _, by
    simpa only [Matrix.map_apply] using hEq.symm⟩
  have hmem : edgePoly (i, j) ∈ eqs := List.mem_map.2 ⟨(i, j), Finset.mem_toList.2 hpE, rfl⟩
  have h1 := (hEdge (fun idx => (sol idx).val) (i, j)).1 (hSolEqs _ hmem)
  rw [hmatU i, hmatW j, Matrix.map_apply]
  exact h1.symm

/-- Every rational matrix `A` admits a Thom-encoded optimal rank-`k` factorization attaining
`l0Opt (A.map Rat.cast) k`. -/
theorem exists_thomEncoded_l0Opt_factorization {nR nC k : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℚ) :
    ∃ F : ThomEncodedFactorization nR nC k,
      l0Error (A.map Rat.cast) F.matU F.matW = l0Opt (A.map Rat.cast) k := by
  obtain ⟨U, W, hOpt⟩ := exists_l0Error_eq_l0Opt (A.map Rat.cast) k
  obtain ⟨F, hle⟩ := exists_thomEncoded_of_real_factorization A U W
  exact ⟨F, le_antisymm (hle.trans hOpt.le) (l0Opt_le_l0Error (A.map Rat.cast) F.matU F.matW)⟩

/-- **Theorem `thm:main` with Thom-encoded output (`main.tex:214`)**: for every rational matrix
`A ∈ ℚ^{nR × nC}`, rank `k`, and `ε > 0`, there exists a `ThomEncodedFactorization` `(U, W)`
achieving a `(1 + ε)`-multiplicative approximation to `l0Opt (A.map Rat.cast) k`. -/
theorem exists_thomEncoded_multiplicative_l0_approx {nR nC k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A : Matrix (Fin nR) (Fin nC) ℚ) :
    ∃ F : ThomEncodedFactorization nR nC k,
      (l0Error (A.map Rat.cast) F.matU F.matW : ℝ) ≤
        (1 + ε) * (l0Opt (A.map Rat.cast) k : ℝ) := by
  obtain ⟨U, W, hApprox⟩ := exists_multiplicative_l0_approx hε (A.map Rat.cast)
  obtain ⟨F, hle⟩ := exists_thomEncoded_of_real_factorization A U W
  exact ⟨F, (Nat.cast_le.2 hle).trans hApprox⟩

end Papers.arxiv_2311_00892
