module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.MvPolynomial.CriticalRootFeasibility
public import Mathlib.Algebra.MvPolynomial.CommRing

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sparse Integer Polynomials, Base-5 Normal Indices, and Column-Major Matrices

Foundation for the explicit pure-power quotient real-feasibility decider (`RealFeasibilityAlg`)
and its `2 ^ O(n) * poly(b)` Turing-machine runtime proof (`RealFeasibilityTime`).

## Main definitions

* `SparseTerm`, `SparsePoly`, `termToMvPoly`, `sparseToMvPoly`: sparse integer polynomials.
* `sparseMul`, `sparseSumSquares`, `sparsePDerivTerm`, `sparsePDeriv`, `sparseCriticalLower`:
  non-recursive list-level polynomial operations.
* `base5Digit`, `base5Deg`, `normalIndexOfNat`, `natOfNormalIndex`, `normalIndexEquiv`:
  explicit base-`5` bijection `NormalIndex n 5 ≃ Fin (5 ^ n)`.
* `IntMat`, `vecZero`, `vecUnit`, `vecAdd`, `vecScale`, `matApply`, `matZero`, `matId`,
  `matAdd`, `matScale`, `matMul`, `matTrace`, `matRepresents`, `vecRepresents`:
  column-major integer matrix operations.

## Main results

* `normalBasis_repr_degree_and_norm`: simultaneous normal-form degree support and `ℓ¹` bound
  for pure-power quotient reduction over `ℤ`.
* `matId_represents`, `matAdd_represents`, `matScale_represents`, `matApply_represents`,
  `matMul_represents`, `matTrace_eq`, `getD_map_range`: correspondence between `IntMat` and
  `Matrix`.
-/

public section

namespace Papers.arxiv_2308_10600

open MvPolynomial MvPolynomial.PurePower MvPolynomial.CriticalSystem
open scoped BigOperators

/-! ### 1. Sparse Integer Polynomial Representation -/

/-- A single sparse monomial term `(c, vs)` representing `C c * ∏_{v ∈ vs} X v`. -/
abbrev SparseTerm := ℤ × List ℕ

/-- A sparse multivariate integer polynomial represented as a list of `SparseTerm`s. -/
abbrev SparsePoly := List SparseTerm

/-- Evaluates a `SparseTerm` as an element of `MvPolynomial (Fin n) ℤ`. -/
@[expose] noncomputable def termToMvPoly (n : ℕ) (t : SparseTerm) : MvPolynomial (Fin n) ℤ :=
  MvPolynomial.C t.1 *
    (t.2.map fun v =>
      if h : v < n then MvPolynomial.X ⟨v, h⟩ else (0 : MvPolynomial (Fin n) ℤ)).prod

/-- Evaluates a `SparsePoly` as an element of `MvPolynomial (Fin n) ℤ`. -/
@[expose] noncomputable def sparseToMvPoly (n : ℕ) (P : SparsePoly) : MvPolynomial (Fin n) ℤ :=
  (P.map (termToMvPoly n)).sum

/-- Evaluation of a single `SparseTerm` pair `(c, vs)`. -/
theorem termToMvPoly_mk (n : ℕ) (c : ℤ) (vs : List ℕ) :
    termToMvPoly n (c, vs) = MvPolynomial.C c *
      (vs.map fun v =>
        if h : v < n then MvPolynomial.X ⟨v, h⟩ else (0 : MvPolynomial (Fin n) ℤ)).prod := by
  rfl

/-- Evaluation of the empty `SparsePoly`. -/
theorem sparseToMvPoly_nil (n : ℕ) : sparseToMvPoly n [] = 0 := by
  simp [sparseToMvPoly]

/-- Evaluation of a cons `SparsePoly`. -/
theorem sparseToMvPoly_cons (n : ℕ) (t : SparseTerm) (P : SparsePoly) :
    sparseToMvPoly n (t :: P) = termToMvPoly n t + sparseToMvPoly n P := by
  simp [sparseToMvPoly]

/-- Evaluation of a `SparsePoly` as the sum of its mapped terms. -/
theorem sparseToMvPoly_eq_sum (n : ℕ) (P : SparsePoly) :
    sparseToMvPoly n P = (P.map (termToMvPoly n)).sum := by
  rfl

/-- Total degree of `termToMvPoly n t` is at most `t.2.length`. -/
theorem totalDegree_termToMvPoly_le (n : ℕ) (t : SparseTerm) :
    (termToMvPoly n t).totalDegree ≤ t.2.length := by
  unfold termToMvPoly
  have hprod : ∀ l : List ℕ,
      (l.map fun v => if h : v < n then MvPolynomial.X ⟨v, h⟩ else
        (0 : MvPolynomial (Fin n) ℤ)).prod.totalDegree ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hv : (if h : v < n then MvPolynomial.X ⟨v, h⟩ else
          (0 : MvPolynomial (Fin n) ℤ)).totalDegree ≤ 1 := by
        split_ifs
        · exact MvPolynomial.totalDegree_X_le _
        · simp
      omega
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact hprod t.2

/-- Total degree of `sparseToMvPoly n P` is at most `d` when every term has `≤ d` variables. -/
theorem totalDegree_sparseToMvPoly_le {n d : ℕ} {P : SparsePoly}
    (hP : ∀ t ∈ P, t.2.length ≤ d) : (sparseToMvPoly n P).totalDegree ≤ d := by
  unfold sparseToMvPoly
  induction P with
  | nil => simp
  | cons t P ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_termToMvPoly_le n t).trans (hP t List.mem_cons_self)
    · exact ih fun t' ht' => hP t' (List.mem_cons_of_mem t ht')

/-- Coefficient `ℓ¹` norm of `sparseToMvPoly n P` is at most the sum of `t.1.natAbs`. -/
theorem coeffNorm1_sparseToMvPoly_le (n : ℕ) (P : SparsePoly) :
    (sparseToMvPoly n P).coeffNorm1 ≤ (P.map fun t => t.1.natAbs).sum := by
  unfold sparseToMvPoly
  have hterm : ∀ t : SparseTerm, (termToMvPoly n t).coeffNorm1 ≤ t.1.natAbs := by
    intro t
    unfold termToMvPoly
    have hprod : ∀ l : List ℕ,
        (l.map fun v => if h : v < n then MvPolynomial.X ⟨v, h⟩ else
          (0 : MvPolynomial (Fin n) ℤ)).prod.coeffNorm1 ≤ 1 := by
      intro l
      induction l with
      | nil => simp [MvPolynomial.coeffNorm1_one]
      | cons v l ih =>
        simp only [List.map_cons, List.prod_cons]
        refine (MvPolynomial.coeffNorm1_mul_le _ _).trans ?_
        have hv : (if h : v < n then MvPolynomial.X ⟨v, h⟩ else
            (0 : MvPolynomial (Fin n) ℤ)).coeffNorm1 ≤ 1 := by
          split_ifs
          · simp [MvPolynomial.coeffNorm1_X]
          · simp [MvPolynomial.coeffNorm1_zero]
        exact (Nat.mul_le_mul hv ih).trans (by simp)
    refine (MvPolynomial.coeffNorm1_mul_le _ _).trans ?_
    rw [MvPolynomial.coeffNorm1_C]
    exact (Nat.mul_le_mul_left _ (hprod t.2)).trans (by simp)
  induction P with
  | nil => simp [MvPolynomial.coeffNorm1_zero]
  | cons t P ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (MvPolynomial.coeffNorm1_add_le _ _).trans (Nat.add_le_add (hterm t) ih)

/-- Sparse polynomial multiplication. -/
@[expose] def sparseMul (P Q : SparsePoly) : SparsePoly :=
  P.flatMap fun t₁ => Q.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)

/-- Sparse sum of squares `∑ P ∈ eqs, P ^ 2`. -/
@[expose] def sparseSumSquares (eqs : List SparsePoly) : SparsePoly :=
  eqs.flatMap fun P => sparseMul P P

/-- `sparseMul` on an empty left factor. -/
theorem sparseMul_nil (Q : SparsePoly) : sparseMul [] Q = [] := by
  rfl

/-- `sparseMul` on a cons left factor. -/
theorem sparseMul_cons (t₁ : SparseTerm) (P Q : SparsePoly) :
    sparseMul (t₁ :: P) Q =
      (Q.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)) ++ sparseMul P Q := by
  rfl

/-- Membership characterization for `sparseMul`. -/
theorem mem_sparseMul_iff {P Q : SparsePoly} {t : SparseTerm} :
    t ∈ sparseMul P Q ↔ ∃ t₁ ∈ P, ∃ t₂ ∈ Q, (t₁.1 * t₂.1, t₁.2 ++ t₂.2) = t := by
  simp [sparseMul]

/-- `sparseSumSquares` on the empty list. -/
theorem sparseSumSquares_nil : sparseSumSquares [] = [] := by
  rfl

/-- `sparseSumSquares` on a cons list. -/
theorem sparseSumSquares_cons (P : SparsePoly) (eqs : List SparsePoly) :
    sparseSumSquares (P :: eqs) = sparseMul P P ++ sparseSumSquares eqs := by
  rfl

/-- `sparseToMvPoly` respects `++`. -/
theorem sparseToMvPoly_append (n : ℕ) (P Q : SparsePoly) :
    sparseToMvPoly n (P ++ Q) = sparseToMvPoly n P + sparseToMvPoly n Q := by
  simp [sparseToMvPoly]

/-- `sparseToMvPoly` respects `sparseMul`. -/
theorem sparseToMvPoly_mul (n : ℕ) (P Q : SparsePoly) :
    sparseToMvPoly n (sparseMul P Q) = sparseToMvPoly n P * sparseToMvPoly n Q := by
  have hsingle : ∀ (t₁ : SparseTerm),
      sparseToMvPoly n (Q.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)) =
        termToMvPoly n t₁ * sparseToMvPoly n Q := by
    intro t₁
    induction Q with
    | nil => simp [sparseToMvPoly]
    | cons t₂ Q ih =>
      simp only [List.map_cons, sparseToMvPoly, List.sum_cons] at ih ⊢
      rw [ih, mul_add]
      congr 1
      simp only [termToMvPoly, map_mul, List.map_append, List.prod_append]
      ring
  induction P with
  | nil => simp [sparseMul, sparseToMvPoly]
  | cons t₁ P ih =>
    simp only [sparseMul, List.flatMap_cons] at ih ⊢
    rw [sparseToMvPoly_append, hsingle t₁, ih]
    simp only [sparseToMvPoly, List.map_cons, List.sum_cons, add_mul]

/-- `sparseToMvPoly` of `sparseSumSquares`. -/
theorem sparseToMvPoly_sumSquares (n : ℕ) (eqs : List SparsePoly) :
    sparseToMvPoly n (sparseSumSquares eqs) =
      (eqs.map fun P => sparseToMvPoly n P ^ 2).sum := by
  induction eqs with
  | nil => simp [sparseSumSquares, sparseToMvPoly]
  | cons P eqs ih =>
    simp only [sparseSumSquares, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [sparseToMvPoly_append, sparseToMvPoly_mul, sq, ih]

/-- Real evaluation of `sparseSumSquares` is always nonnegative. -/
theorem eval_sparseSumSquares_nonneg (n : ℕ) (eqs : List SparsePoly) (x : Fin n → ℝ) :
    0 ≤ MvPolynomial.eval x
      ((sparseToMvPoly n (sparseSumSquares eqs)).map (Int.castRingHom ℝ)) := by
  rw [sparseToMvPoly_sumSquares]
  induction eqs with
  | nil => simp
  | cons P eqs ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_pow]
    exact add_nonneg (sq_nonneg _) ih

/-- Real evaluation of `sparseSumSquares eqs` vanishes iff every polynomial in `eqs` vanishes. -/
theorem eval_sparseSumSquares_eq_zero_iff (n : ℕ) (eqs : List SparsePoly) (x : Fin n → ℝ) :
    MvPolynomial.eval x ((sparseToMvPoly n (sparseSumSquares eqs)).map (Int.castRingHom ℝ)) = 0 ↔
      ∀ P ∈ eqs, MvPolynomial.eval x ((sparseToMvPoly n P).map (Int.castRingHom ℝ)) = 0 := by
  rw [sparseToMvPoly_sumSquares]
  induction eqs with
  | nil => simp
  | cons P eqs ih =>
    have hrest_nn : 0 ≤ MvPolynomial.eval x
        (((eqs.map fun Q => sparseToMvPoly n Q ^ 2).sum).map (Int.castRingHom ℝ)) := by
      simpa only [sparseToMvPoly_sumSquares] using eval_sparseSumSquares_nonneg n eqs x
    simp only [List.map_cons, List.sum_cons, map_add, map_pow, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have hsq : (MvPolynomial.eval x ((sparseToMvPoly n P).map (Int.castRingHom ℝ))) ^ 2 = 0 := by
        nlinarith [sq_nonneg (MvPolynomial.eval x ((sparseToMvPoly n P).map (Int.castRingHom ℝ)))]
      have htail : MvPolynomial.eval x
          (((eqs.map fun Q => sparseToMvPoly n Q ^ 2).sum).map (Int.castRingHom ℝ)) = 0 := by
        linarith
      exact ⟨sq_eq_zero_iff.mp hsq, ih.mp htail⟩
    · rintro ⟨h1, h2⟩
      rw [h1, ih.mpr h2]; norm_num

/-- Non-recursive sparse partial derivative of a single term w.r.t. variable `k`. -/
@[expose] def sparsePDerivTerm (k : ℕ) (t : SparseTerm) : SparsePoly :=
  (List.range t.2.length).flatMap fun pos =>
    if t.2.getD pos 0 = k then [(t.1, t.2.take pos ++ t.2.drop (pos + 1))] else []

/-- Sparse partial derivative of a `SparsePoly` w.r.t. variable `k`. -/
@[expose] def sparsePDeriv (k : ℕ) (P : SparsePoly) : SparsePoly :=
  P.flatMap (sparsePDerivTerm k)

/-- Membership characterization for `sparsePDeriv`. -/
theorem mem_sparsePDeriv_iff {k : ℕ} {P : SparsePoly} {t : SparseTerm} :
    t ∈ sparsePDeriv k P ↔ ∃ t₀ ∈ P, t ∈ sparsePDerivTerm k t₀ := by
  simp [sparsePDeriv]

/-- Every variable in `sparsePDerivTerm k t` already appeared in `t.2`, and length drops by 1. -/
theorem sparsePDerivTerm_mem {k : ℕ} {t t' : SparseTerm} (h : t' ∈ sparsePDerivTerm k t) :
    t'.1 = t.1 ∧ t'.2.length + 1 = t.2.length ∧ ∀ v ∈ t'.2, v ∈ t.2 := by
  simp only [sparsePDerivTerm, List.mem_flatMap, List.mem_range] at h
  obtain ⟨pos, hpos, hmem⟩ := h
  split_ifs at hmem with heq
  · simp only [List.mem_singleton] at hmem
    subst hmem
    refine ⟨rfl, ?_, fun v hv => ?_⟩
    · simp only [List.length_append, List.length_take, List.length_drop]; omega
    · rcases List.mem_append.mp hv with h1 | h2
      · exact List.mem_of_mem_take h1
      · exact List.mem_of_mem_drop h2
  · simp at hmem

/-- `sparseToMvPoly` of `sparsePDerivTerm k t` equals `pderiv ⟨k, hk⟩ (termToMvPoly n t)`. -/
theorem sparseToMvPoly_pderivTerm {n k : ℕ} (hk : k < n) (t : SparseTerm) :
    sparseToMvPoly n (sparsePDerivTerm k t) =
      MvPolynomial.pderiv ⟨k, hk⟩ (termToMvPoly n t) := by
  rcases t with ⟨c, vs⟩
  have hprod : ∀ l : List ℕ,
      sparseToMvPoly n ((List.range l.length).flatMap fun pos =>
        if l.getD pos 0 = k then [(c, l.take pos ++ l.drop (pos + 1))] else []) =
      MvPolynomial.C c * MvPolynomial.pderiv ⟨k, hk⟩
        ((l.map fun v => if h : v < n then MvPolynomial.X ⟨v, h⟩ else
          (0 : MvPolynomial (Fin n) ℤ)).prod) := by
    intro l
    induction l with
    | nil => simp [sparseToMvPoly]
    | cons v l ih =>
      simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.getD_cons_zero, List.getD_cons_succ, List.take_zero, List.drop_succ_cons,
        List.drop_zero, List.nil_append, List.take_succ_cons, List.cons_append,
        List.map_cons, List.prod_cons, Derivation.leibniz]
      rw [sparseToMvPoly_append]
      have hhead : sparseToMvPoly n (if v = k then [(c, l)] else []) =
          MvPolynomial.C c *
            ((l.map fun w => if h : w < n then MvPolynomial.X ⟨w, h⟩ else 0).prod *
              MvPolynomial.pderiv ⟨k, hk⟩ (if h : v < n then MvPolynomial.X ⟨v, h⟩ else 0)) := by
        by_cases hvk : v = k
        · subst hvk
          simp only [↓reduceIte, hk, ↓reduceDIte, MvPolynomial.pderiv_X_self, mul_one,
            sparseToMvPoly, List.map_singleton, List.sum_singleton, termToMvPoly]
        · have hp0 : MvPolynomial.pderiv ⟨k, hk⟩
              (if h : v < n then MvPolynomial.X ⟨v, h⟩ else
                (0 : MvPolynomial (Fin n) ℤ)) = 0 := by
            split_ifs with hv
            · exact MvPolynomial.pderiv_X_of_ne (fun h => hvk (congrArg Fin.val h))
            · simp
          simp [hvk, hp0, sparseToMvPoly]
      have htail : sparseToMvPoly n ((List.range l.length).flatMap fun pos =>
            if l.getD pos 0 = k then [(c, v :: (l.take pos ++ l.drop (pos + 1)))] else []) =
          (if h : v < n then MvPolynomial.X ⟨v, h⟩ else (0 : MvPolynomial (Fin n) ℤ)) *
            sparseToMvPoly n ((List.range l.length).flatMap fun pos =>
              if l.getD pos 0 = k then [(c, l.take pos ++ l.drop (pos + 1))] else []) := by
        have hlift : ∀ (L : List ℕ),
            sparseToMvPoly n (L.flatMap fun pos =>
              if l.getD pos 0 = k then [(c, v :: (l.take pos ++ l.drop (pos + 1)))] else []) =
            (if h : v < n then MvPolynomial.X ⟨v, h⟩ else (0 : MvPolynomial (Fin n) ℤ)) *
              sparseToMvPoly n (L.flatMap fun pos =>
                if l.getD pos 0 = k then [(c, l.take pos ++ l.drop (pos + 1))] else []) := by
          intro L
          induction L with
          | nil => simp [sparseToMvPoly]
          | cons pos L ihL =>
            simp only [List.flatMap_cons]
            rw [sparseToMvPoly_append, sparseToMvPoly_append, ihL, mul_add]
            congr 1
            by_cases hpk : l.getD pos 0 = k
            · simp only [hpk, ↓reduceIte, sparseToMvPoly, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, add_zero, termToMvPoly, List.prod_cons]
              ring
            · simp only [hpk, ↓reduceIte, sparseToMvPoly, List.map_nil, List.sum_nil, mul_zero]
        exact hlift (List.range l.length)
      rw [hhead, htail, ih]
      simp only [smul_eq_mul]
      ring
  unfold sparsePDerivTerm termToMvPoly
  rw [hprod vs, MvPolynomial.pderiv_C_mul]

/-- `sparseToMvPoly` of `sparsePDeriv k P` equals `pderiv ⟨k, hk⟩ (sparseToMvPoly n P)`. -/
theorem sparseToMvPoly_pderiv {n k : ℕ} (hk : k < n) (P : SparsePoly) :
    sparseToMvPoly n (sparsePDeriv k P) = MvPolynomial.pderiv ⟨k, hk⟩ (sparseToMvPoly n P) := by
  induction P with
  | nil => simp [sparsePDeriv, sparseToMvPoly]
  | cons t P ih =>
    have h1 : sparsePDeriv k (t :: P) = sparsePDerivTerm k t ++ sparsePDeriv k P := rfl
    have h2 : sparseToMvPoly n (t :: P) = termToMvPoly n t + sparseToMvPoly n P := rfl
    rw [h1, h2, sparseToMvPoly_append, map_add, sparseToMvPoly_pderivTerm hk t, ih]

/-- Sparse representation of `criticalLower 5 (fun i => separatedCenters 5 i) u F k`. -/
@[expose] def sparseCriticalLower (F : SparsePoly) (u : ℤ) (k : ℕ) : SparsePoly :=
  (((20 : ℤ) ^ (k + 1)) ^ 5, []) :: (sparsePDeriv k F).map fun t => (-u * t.1, t.2)

/-- Membership characterization for `sparseCriticalLower`. -/
theorem mem_sparseCriticalLower_iff {F : SparsePoly} {u : ℤ} {k : ℕ} {t : SparseTerm} :
    t ∈ sparseCriticalLower F u k ↔
      t = (((20 : ℤ) ^ (k + 1)) ^ 5, []) ∨
        ∃ t₀ ∈ sparsePDeriv k F, (-u * t₀.1, t₀.2) = t := by
  simp [sparseCriticalLower]

/-- `sparseCriticalLower` evaluates exactly to `MvPolynomial.CriticalSystem.criticalLower`. -/
theorem sparseToMvPoly_criticalLower {n k : ℕ} (hk : k < n) (F : SparsePoly) (u : ℤ) :
    sparseToMvPoly n (sparseCriticalLower F u k) =
      criticalLower 5 (fun i : Fin n => (separatedCenters 5 i : ℤ)) u (sparseToMvPoly n F)
        ⟨k, hk⟩ := by
  have hscale : ∀ (L : SparsePoly),
      sparseToMvPoly n (L.map fun t => (-u * t.1, t.2)) =
        MvPolynomial.C (-u) * sparseToMvPoly n L := by
    intro L
    induction L with
    | nil => simp [sparseToMvPoly]
    | cons t L ih =>
      simp only [List.map_cons, sparseToMvPoly, List.sum_cons] at ih ⊢
      rw [ih, mul_add]
      congr 1
      simp only [termToMvPoly, map_mul]
      ring
  unfold sparseCriticalLower criticalLower
  have hcons : sparseToMvPoly n ((((20 : ℤ) ^ (k + 1)) ^ 5, []) ::
      (sparsePDeriv k F).map fun t => (-u * t.1, t.2)) =
      termToMvPoly n (((20 : ℤ) ^ (k + 1)) ^ 5, []) +
      sparseToMvPoly n ((sparsePDeriv k F).map fun t => (-u * t.1, t.2)) := rfl
  rw [hcons, hscale, sparseToMvPoly_pderiv hk F]
  simp only [termToMvPoly, List.map_nil, List.prod_nil, mul_one, separatedCenters,
    show 4 * 5 = 20 by decide, Nat.cast_pow, Nat.cast_ofNat, map_neg, neg_mul]
  ring

/-! ### 2. Base-5 Normal-Index Bijection -/

/-- The `k`-th base-`5` digit of `idx`. -/
@[expose] def base5Digit (idx k : ℕ) : ℕ :=
  (idx / 5 ^ k) % 5

/-- The sum of the first `n` base-`5` digits of `idx`. -/
@[expose] def base5Deg (n idx : ℕ) : ℕ :=
  ((List.range n).map fun k => base5Digit idx k).sum

/-- Decodes `idx : ℕ` into `NormalIndex n 5 = Fin n → Fin 5`. -/
@[expose] def normalIndexOfNat (n idx : ℕ) : NormalIndex n 5 :=
  fun i => ⟨base5Digit idx i.val, Nat.mod_lt _ (by decide)⟩

/-- Coordinate value of `normalIndexOfNat`. -/
theorem normalIndexOfNat_val (n idx : ℕ) (i : Fin n) :
    (normalIndexOfNat n idx i).val = base5Digit idx i.val := by
  rfl

/-- Encodes `α : NormalIndex n 5` as a natural number `< 5 ^ n` in base `5`. -/
def natOfNormalIndex (n : ℕ) (α : NormalIndex n 5) : ℕ :=
  ∑ i : Fin n, (α i).val * 5 ^ i.val

/-- `natOfNormalIndex n α < 5 ^ n`. -/
theorem natOfNormalIndex_lt (n : ℕ) (α : NormalIndex n 5) : natOfNormalIndex n α < 5 ^ n := by
  induction n with
  | zero => simp [natOfNormalIndex]
  | succ n ih =>
    unfold natOfNormalIndex
    rw [Fin.sum_univ_castSucc]
    have hrest : ∑ i : Fin n, (α i.castSucc).val * 5 ^ i.val < 5 ^ n :=
      ih (fun i => α i.castSucc)
    have hlast : (α (Fin.last n)).val ≤ 4 := by have := (α (Fin.last n)).isLt; omega
    have h5pos : 0 < 5 ^ n := by positivity
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    nlinarith

/-- Left inverse: `normalIndexOfNat n (natOfNormalIndex n α) = α`. -/
theorem normalIndexOfNat_natOfNormalIndex (n : ℕ) (α : NormalIndex n 5) :
    normalIndexOfNat n (natOfNormalIndex n α) = α := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    apply Fin.ext
    simp only [normalIndexOfNat, base5Digit]
    have hsum : natOfNormalIndex (n + 1) α =
        natOfNormalIndex n (fun j => α j.castSucc) + (α (Fin.last n)).val * 5 ^ n := by
      unfold natOfNormalIndex
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last]
    rw [hsum]
    have hlt := natOfNormalIndex_lt n (fun j => α j.castSucc)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last]
      rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 5 ^ n), Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt (α (Fin.last n)).isLt
    · simp only [Fin.val_castSucc]
      have hpow : 5 ^ n = 5 ^ j.val * 5 ^ (n - j.val) := by
        rw [← pow_add, Nat.add_sub_cancel' j.isLt.le]
      have hdiv : ((natOfNormalIndex n (fun k => α k.castSucc)) +
            (α (Fin.last n)).val * 5 ^ n) / 5 ^ j.val =
          natOfNormalIndex n (fun k => α k.castSucc) / 5 ^ j.val +
            (α (Fin.last n)).val * 5 ^ (n - j.val) := by
        rw [hpow, ← mul_assoc, mul_comm ((α (Fin.last n)).val) (5 ^ j.val), mul_assoc,
          Nat.add_mul_div_left _ _ (by positivity : 0 < 5 ^ j.val)]
      rw [hdiv]
      have h5 : 5 ∣ 5 ^ (n - j.val) := dvd_pow_self 5 (by omega)
      obtain ⟨q, hq⟩ := h5
      rw [hq, show (α (Fin.last n)).val * (5 * q) = 5 * ((α (Fin.last n)).val * q) by ring,
        Nat.add_mul_mod_self_left]
      have hj := congrArg (fun f : NormalIndex n 5 => (f j).val)
        (ih (fun k => α k.castSucc))
      simpa only [normalIndexOfNat, base5Digit] using hj

/-- Right inverse: `natOfNormalIndex n (normalIndexOfNat n idx) = idx` for `idx < 5 ^ n`. -/
theorem natOfNormalIndex_normalIndexOfNat (n idx : ℕ) (hidx : idx < 5 ^ n) :
    natOfNormalIndex n (normalIndexOfNat n idx) = idx := by
  induction n generalizing idx with
  | zero => simp [natOfNormalIndex]; omega
  | succ n ih =>
    unfold natOfNormalIndex
    rw [Fin.sum_univ_castSucc]
    have hmod_lt : idx % 5 ^ n < 5 ^ n := Nat.mod_lt _ (by positivity)
    have hdiv_lt : idx / 5 ^ n < 5 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 5 ^ n)]
      rw [mul_comm]
      simpa [pow_succ] using hidx
    have hlo : ∑ i : Fin n, (normalIndexOfNat (n + 1) idx i.castSucc).val * 5 ^ i.val =
        idx % 5 ^ n := by
      have hcongr : ∑ i : Fin n, (normalIndexOfNat (n + 1) idx i.castSucc).val * 5 ^ i.val =
          natOfNormalIndex n (normalIndexOfNat n (idx % 5 ^ n)) := by
        unfold natOfNormalIndex
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [normalIndexOfNat, base5Digit, Fin.val_castSucc]
        have hpow : 5 ^ n = 5 ^ i.val * 5 ^ (n - i.val) := by
          rw [← pow_add, Nat.add_sub_cancel' i.isLt.le]
        have h5 : 5 ∣ 5 ^ (n - i.val) := dvd_pow_self 5 (by omega)
        obtain ⟨q, hq⟩ := h5
        have hdiv_eq : idx / 5 ^ i.val = (idx % 5 ^ n) / 5 ^ i.val + 5 * (q * (idx / 5 ^ n)) := by
          have hdecomp : idx = idx % 5 ^ n + 5 ^ i.val * (5 * (q * (idx / 5 ^ n))) := by
            calc idx = idx % 5 ^ n + 5 ^ n * (idx / 5 ^ n) := (Nat.mod_add_div idx (5 ^ n)).symm
              _ = idx % 5 ^ n + (5 ^ i.val * (5 * q)) * (idx / 5 ^ n) := by
                congr 2; rw [hpow, hq]
              _ = idx % 5 ^ n + 5 ^ i.val * (5 * (q * (idx / 5 ^ n))) := by ring
          conv_lhs => rw [hdecomp]
          rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 5 ^ i.val)]
        rw [hdiv_eq, Nat.add_mul_mod_self_left]
      rw [hcongr, ih (idx % 5 ^ n) hmod_lt]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hlo]
    simp only [normalIndexOfNat, base5Digit, Fin.val_last, Nat.mod_eq_of_lt hdiv_lt]
    linarith [Nat.mod_add_div idx (5 ^ n)]

/-- Explicit bijection `NormalIndex n 5 ≃ Fin (5 ^ n)`. -/
def normalIndexEquiv (n : ℕ) : NormalIndex n 5 ≃ Fin (5 ^ n) where
  toFun α := ⟨natOfNormalIndex n α, natOfNormalIndex_lt n α⟩
  invFun j := normalIndexOfNat n j.val
  left_inv α := normalIndexOfNat_natOfNormalIndex n α
  right_inv j := Fin.ext (natOfNormalIndex_normalIndexOfNat n j.val j.isLt)

/-- `base5Deg n idx` equals the sum of digits of `normalIndexOfNat n idx`. -/
theorem base5Deg_eq_sum (n idx : ℕ) :
    base5Deg n idx = ∑ i : Fin n, (normalIndexOfNat n idx i).val := by
  change ((List.range n).map fun k => base5Digit idx k).sum = ∑ i : Fin n, base5Digit idx i.val
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- `base5Deg n idx ≤ 4 * n`. -/
theorem base5Deg_le (n idx : ℕ) : base5Deg n idx ≤ 4 * n := by
  rw [base5Deg_eq_sum]
  calc ∑ i : Fin n, (normalIndexOfNat n idx i).val
      ≤ ∑ _i : Fin n, 4 := Finset.sum_le_sum fun i _ => by
        have := (normalIndexOfNat n idx i).isLt; omega
    _ = 4 * n := by simp [mul_comm]

/-- Updating one base-`5` digit by `+1` (when `< 4`) shifts `natOfNormalIndex` by `+ 5 ^ k`. -/
theorem natOfNormalIndex_add_one {n : ℕ} (α : NormalIndex n 5) (k : Fin n)
    (hk : (α k).val < 4) :
    natOfNormalIndex n (Function.update α k ⟨(α k).val + 1, by omega⟩) =
      natOfNormalIndex n α + 5 ^ k.val := by
  unfold natOfNormalIndex
  have h : ∀ i : Fin n,
      (Function.update α k ⟨(α k).val + 1, by omega⟩ i).val * 5 ^ i.val =
        (α i).val * 5 ^ i.val + if i = k then 5 ^ k.val else 0 := by
    intro i
    by_cases hik : i = k
    · subst hik; simp [add_mul]
    · simp [hik]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Setting digit `k` from `4` to `0` shifts `natOfNormalIndex` by `- 4 * 5 ^ k`. -/
theorem natOfNormalIndex_sub_four {n : ℕ} (α : NormalIndex n 5) (k : Fin n)
    (hk : (α k).val = 4) :
    natOfNormalIndex n (Function.update α k ⟨0, by decide⟩) + 4 * 5 ^ k.val =
      natOfNormalIndex n α := by
  unfold natOfNormalIndex
  have h : ∀ i : Fin n,
      (α i).val * 5 ^ i.val =
        (Function.update α k ⟨0, by decide⟩ i).val * 5 ^ i.val +
          if i = k then 4 * 5 ^ k.val else 0 := by
    intro i
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik]
  conv_rhs => rw [Finset.sum_congr rfl fun i _ => h i]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-! ### 3. Pure-Power Normal-Form Degree Support and `ℓ¹` Norm Bound -/

/-- Simultaneous strong-induction bound for pure-power reduction over `ℤ`:
for every `p : MvPolynomial (Fin n) ℤ`, its `normalBasis` coordinates vanish on all normal
indices of total degree strictly exceeding `p.totalDegree`, and their `ℓ¹` sum is at most
`p.coeffNorm1 * L ^ p.totalDegree` whenever every lower relation has `coeffNorm1 ≤ L` (`1 ≤ L`). -/
theorem normalBasis_repr_degree_and_norm {n ell L : ℕ} (hell : 1 ≤ ell) (hL : 1 ≤ L)
    (r : Fin n → MvPolynomial (Fin n) ℤ) (hr : ∀ i, (r i).totalDegree < ell)
    (hLr : ∀ i, (r i).coeffNorm1 ≤ L) (p : MvPolynomial (Fin n) ℤ) :
    (∀ α : NormalIndex n ell, p.totalDegree < (∑ i : Fin n, (α i).val) →
      (normalBasis hell r hr).repr (projection ell r p) α = 0) ∧
    (∑ α : NormalIndex n ell,
      ((normalBasis hell r hr).repr (projection ell r p) α).natAbs) ≤
        p.coeffNorm1 * L ^ p.totalDegree := by
  classical
  let b := normalBasis hell r hr
  have hsum_apply : ∀ (s : Finset (Fin n →₀ ℕ))
      (g : (Fin n →₀ ℕ) → (NormalIndex n ell →₀ ℤ)) (α : NormalIndex n ell),
      (∑ d ∈ s, g d) α = ∑ d ∈ s, g d α := by
    intro s g α
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]
  have hnatAbs_sum : ∀ (s : Finset (Fin n →₀ ℕ)) (g : (Fin n →₀ ℕ) → ℤ),
      (∑ d ∈ s, g d).natAbs ≤ ∑ d ∈ s, (g d).natAbs := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  -- First prove both properties for all monomials `monomial e 1` by strong induction on `e.degree`.
  have hmono : ∀ m : ℕ, ∀ e : Fin n →₀ ℕ, e.degree = m →
      (∀ α : NormalIndex n ell, m < (∑ i : Fin n, (α i).val) →
        b.repr (projection ell r (monomial e 1)) α = 0) ∧
      (∑ α : NormalIndex n ell,
        (b.repr (projection ell r (monomial e 1)) α).natAbs) ≤ L ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro e he
      by_cases hnorm : ∀ i : Fin n, e i < ell
      · let a : NormalIndex n ell := fun i => ⟨e i, hnorm i⟩
        have hbox : boxExponent a = e := by ext i; rfl
        have hproj : projection ell r (monomial e 1) = b a := by
          rw [← hbox, normalBasis_apply]; rfl
        have ha_deg : ∑ i : Fin n, (a i).val = m := by
          rw [← he, Finsupp.degree_eq_sum]
        rw [hproj, b.repr_self]
        constructor
        · intro α hlt
          have hne : α ≠ a := fun h => by rw [h, ha_deg] at hlt; omega
          simp [hne.symm]
        · rw [Finset.sum_eq_single a]
          · simp only [Finsupp.single_eq_same, Int.natAbs_one]
            exact Nat.one_le_pow m L hL
          · intro α _ hne; simp [hne.symm]
          · intro ha; exact absurd (Finset.mem_univ a) ha
      · obtain ⟨i, hi⟩ : ∃ i : Fin n, ell ≤ e i := by
          simpa only [not_forall, not_lt] using hnorm
        let e' : Fin n →₀ ℕ := e - Finsupp.single i ell
        let q : MvPolynomial (Fin n) ℤ := monomial e' 1 * r i
        have hdeg_sum : e'.degree + ell = e.degree := by
          simpa only [map_add, Finsupp.degree_single] using
            congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
        have hq_deg : q.totalDegree < m := by
          have h1 : q.totalDegree ≤ (monomial e' (1 : ℤ)).totalDegree + (r i).totalDegree :=
            MvPolynomial.totalDegree_mul (monomial e' (1 : ℤ)) (r i)
          have h2 : (monomial e' (1 : ℤ)).totalDegree ≤ e'.degree := by
            rw [Finsupp.degree_eq_sum]
            exact (MvPolynomial.totalDegree_monomial_le e' 1).trans
              (le_of_eq (Finsupp.sum_fintype e' _ (fun _ => rfl)))
          have h3 := hr i
          omega
        have hproj_eq : projection ell r (monomial e 1) = projection ell r q := by
          have hm : monomial e' (1 : ℤ) * X i ^ ell = monomial e 1 := by
            rw [← monomial_add_single]
            exact congrArg (fun f => monomial f (1 : ℤ))
              (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
          rw [← hm, map_mul, map_pow, projection_X_pow, ← map_mul]
        rw [hproj_eq, q.as_sum, map_sum, map_sum]
        have hterm_prop : ∀ d ∈ q.support,
            (∀ α : NormalIndex n ell, m < (∑ j : Fin n, (α j).val) →
              b.repr (projection ell r (monomial d (q.coeff d))) α = 0) ∧
            (∑ α : NormalIndex n ell,
              (b.repr (projection ell r (monomial d (q.coeff d))) α).natAbs) ≤
                (q.coeff d).natAbs * L ^ (m - 1) := by
          intro d hd
          have hd_le : d.degree ≤ q.totalDegree := MvPolynomial.le_totalDegree hd
          have hd_lt : d.degree < m := hd_le.trans_lt hq_deg
          obtain ⟨ih_deg, ih_norm⟩ := ih d.degree hd_lt d rfl
          have hsmul : projection ell r (monomial d (q.coeff d)) =
              q.coeff d • projection ell r (monomial d 1) := by
            rw [← map_smul]; simp [MvPolynomial.smul_monomial]
          rw [hsmul, map_smul]
          refine ⟨fun α hlt => ?_, ?_⟩
          · simp only [Finsupp.smul_apply, smul_eq_mul, ih_deg α (by omega), mul_zero]
          · simp only [Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul, ← Finset.mul_sum]
            exact Nat.mul_le_mul_left _ (ih_norm.trans (Nat.pow_le_pow_right hL (by omega)))
        constructor
        · intro α hlt
          rw [hsum_apply]
          exact Finset.sum_eq_zero fun d hd => (hterm_prop d hd).1 α hlt
        · have hq_norm : q.coeffNorm1 ≤ L := by
            refine (MvPolynomial.coeffNorm1_mul_le _ _).trans ?_
            rw [MvPolynomial.coeffNorm1_monomial, Int.natAbs_one, one_mul]
            exact hLr i
          have hm_pos : 1 ≤ m := by omega
          calc ∑ α : NormalIndex n ell,
                ((∑ d ∈ q.support, b.repr (projection ell r (monomial d (q.coeff d)))) α).natAbs
              ≤ ∑ α : NormalIndex n ell, ∑ d ∈ q.support,
                  (b.repr (projection ell r (monomial d (q.coeff d))) α).natAbs :=
                Finset.sum_le_sum fun α _ => by
                  rw [hsum_apply]
                  exact hnatAbs_sum _ _
            _ = ∑ d ∈ q.support, ∑ α : NormalIndex n ell,
                  (b.repr (projection ell r (monomial d (q.coeff d))) α).natAbs :=
                Finset.sum_comm
            _ ≤ ∑ d ∈ q.support, (q.coeff d).natAbs * L ^ (m - 1) :=
                Finset.sum_le_sum fun d hd => (hterm_prop d hd).2
            _ = q.coeffNorm1 * L ^ (m - 1) := by
                rw [← Finset.sum_mul, MvPolynomial.coeffNorm1]
            _ ≤ L * L ^ (m - 1) := Nat.mul_le_mul_right _ hq_norm
            _ = L ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm_pos]
  -- Lift from monomials to arbitrary `p`.
  have hp_repr : b.repr (projection ell r p) =
      ∑ d ∈ p.support, b.repr (projection ell r (monomial d (p.coeff d))) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum]
  have hp_term : ∀ d ∈ p.support,
      (∀ α : NormalIndex n ell, p.totalDegree < (∑ j : Fin n, (α j).val) →
        b.repr (projection ell r (monomial d (p.coeff d))) α = 0) ∧
      (∑ α : NormalIndex n ell,
        (b.repr (projection ell r (monomial d (p.coeff d))) α).natAbs) ≤
          (p.coeff d).natAbs * L ^ p.totalDegree := by
    intro d hd
    have hd_le : d.degree ≤ p.totalDegree := MvPolynomial.le_totalDegree hd
    obtain ⟨hm_deg, hm_norm⟩ := hmono d.degree d rfl
    have hsmul : projection ell r (monomial d (p.coeff d)) =
        p.coeff d • projection ell r (monomial d 1) := by
      rw [← map_smul]; simp [MvPolynomial.smul_monomial]
    rw [hsmul, map_smul]
    refine ⟨fun α hlt => ?_, ?_⟩
    · simp only [Finsupp.smul_apply, smul_eq_mul, hm_deg α (by omega), mul_zero]
    · simp only [Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (hm_norm.trans (Nat.pow_le_pow_right hL hd_le))
  constructor
  · intro α hlt
    rw [hp_repr, hsum_apply]
    exact Finset.sum_eq_zero fun d hd => (hp_term d hd).1 α hlt
  · rw [hp_repr]
    calc ∑ α : NormalIndex n ell,
          ((∑ d ∈ p.support, b.repr (projection ell r (monomial d (p.coeff d)))) α).natAbs
        ≤ ∑ α : NormalIndex n ell, ∑ d ∈ p.support,
            (b.repr (projection ell r (monomial d (p.coeff d))) α).natAbs :=
          Finset.sum_le_sum fun α _ => by
            rw [hsum_apply]
            exact hnatAbs_sum _ _
      _ = ∑ d ∈ p.support, ∑ α : NormalIndex n ell,
            (b.repr (projection ell r (monomial d (p.coeff d))) α).natAbs := Finset.sum_comm
      _ ≤ ∑ d ∈ p.support, (p.coeff d).natAbs * L ^ p.totalDegree :=
          Finset.sum_le_sum fun d hd => (hp_term d hd).2
      _ = p.coeffNorm1 * L ^ p.totalDegree := by
          rw [← Finset.sum_mul, MvPolynomial.coeffNorm1]

/-! ### 4. Column-Major Integer Matrix Operations -/

/-- A `D × D` integer matrix stored as a list of `D` column vectors (`List (List ℤ)`). -/
abbrev IntMat := List (List ℤ)

/-- All-zero vector of length `D`. -/
@[expose] def vecZero (D : ℕ) : List ℤ :=
  List.replicate D 0

/-- Standard basis vector `e_j` of length `D`. -/
@[expose] def vecUnit (D j : ℕ) : List ℤ :=
  (List.range D).map fun i => if i = j then 1 else 0

/-- Entrywise vector addition of length `D`. -/
@[expose] def vecAdd (D : ℕ) (v w : List ℤ) : List ℤ :=
  (List.range D).map fun i => v.getD i 0 + w.getD i 0

/-- Scalar multiplication of a vector. -/
@[expose] def vecScale (c : ℤ) (v : List ℤ) : List ℤ :=
  v.map fun x => c * x

/-- Applies column-major matrix `cols` to vector `v`:
`(cols * v)_i = ∑_{j < D} cols[j][i] * v[j]`. -/
@[expose] def matApply (D : ℕ) (cols : IntMat) (v : List ℤ) : List ℤ :=
  (List.range D).map fun i =>
    ((List.range D).map fun j => (cols.getD j []).getD i 0 * v.getD j 0).sum

/-- Zero `D × D` column-major matrix. -/
@[expose] def matZero (D : ℕ) : IntMat :=
  List.replicate D (vecZero D)

/-- Identity `D × D` column-major matrix. -/
@[expose] def matId (D : ℕ) : IntMat :=
  (List.range D).map fun j => vecUnit D j

/-- Column-major matrix addition. -/
@[expose] def matAdd (D : ℕ) (A B : IntMat) : IntMat :=
  (List.range D).map fun j => vecAdd D (A.getD j []) (B.getD j [])

/-- Column-major scalar matrix multiplication. -/
@[expose] def matScale (c : ℤ) (A : IntMat) : IntMat :=
  A.map (vecScale c)

/-- Column-major matrix multiplication `(A * B)[j] = A * B[j]`. -/
@[expose] def matMul (D : ℕ) (A B : IntMat) : IntMat :=
  (List.range D).map fun j => matApply D A (B.getD j [])

/-- Trace of a column-major `D × D` matrix. -/
@[expose] def matTrace (D : ℕ) (A : IntMat) : ℤ :=
  ((List.range D).map fun i => (A.getD i []).getD i 0).sum

/-- Length of `vecZero D`. -/
theorem vecZero_length (D : ℕ) : (vecZero D).length = D := by
  simp [vecZero]

/-- Membership in `vecZero D`. -/
theorem mem_vecZero_iff {D : ℕ} {z : ℤ} : z ∈ vecZero D ↔ D ≠ 0 ∧ z = 0 := by
  simp [vecZero]

/-- Entry lookup in `vecZero D`. -/
theorem vecZero_getD (D i : ℕ) : (vecZero D).getD i 0 = 0 := by
  by_cases hi : i < D
  · rw [vecZero, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simp [vecZero]; omega)]

/-- Length of `vecUnit D j`. -/
theorem vecUnit_length (D j : ℕ) : (vecUnit D j).length = D := by
  simp [vecUnit]

/-- Membership in `vecUnit D j`. -/
theorem mem_vecUnit_iff {D j : ℕ} {z : ℤ} :
    z ∈ vecUnit D j ↔ ∃ i < D, (if i = j then (1 : ℤ) else 0) = z := by
  simp [vecUnit]

/-- Length of `vecScale c v`. -/
theorem vecScale_length (c : ℤ) (v : List ℤ) : (vecScale c v).length = v.length := by
  simp [vecScale]

/-- Entry lookup in `vecScale c v` for `i < v.length`. -/
theorem vecScale_getD (c : ℤ) (v : List ℤ) (i : ℕ) (hi : i < v.length) :
    (vecScale c v).getD i 0 = c * v.getD i 0 := by
  rw [vecScale, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

/-- Length of `matApply D cols v`. -/
theorem matApply_length (D : ℕ) (cols : IntMat) (v : List ℤ) : (matApply D cols v).length = D := by
  simp [matApply]

/-- Membership in `matApply D cols v`. -/
theorem mem_matApply_iff {D : ℕ} {cols : IntMat} {v : List ℤ} {z : ℤ} :
    z ∈ matApply D cols v ↔
      ∃ i < D, ((List.range D).map fun j => (cols.getD j []).getD i 0 * v.getD j 0).sum = z := by
  simp [matApply]

/-- Entry lookup in `matApply D cols v` for `i < D`. -/
theorem matApply_getD (D : ℕ) (cols : IntMat) (v : List ℤ) (i : ℕ) (hi : i < D) :
    (matApply D cols v).getD i 0 =
      ((List.range D).map fun j => (cols.getD j []).getD i 0 * v.getD j 0).sum := by
  rw [matApply, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-- Length of `matZero D`. -/
theorem matZero_length (D : ℕ) : (matZero D).length = D := by
  simp [matZero]

/-- Membership in `matZero D`. -/
theorem mem_matZero_iff {D : ℕ} {col : List ℤ} : col ∈ matZero D ↔ D ≠ 0 ∧ col = vecZero D := by
  simp [matZero]

/-- Column lookup in `matZero D` for `j < D`. -/
theorem matZero_getD (D j : ℕ) (hj : j < D) : (matZero D).getD j [] = vecZero D := by
  rw [matZero, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_replicate]

/-- Length of `matId D`. -/
theorem matId_length (D : ℕ) : (matId D).length = D := by
  simp [matId]

/-- Membership in `matId D`. -/
theorem mem_matId_iff {D : ℕ} {col : List ℤ} : col ∈ matId D ↔ ∃ j < D, vecUnit D j = col := by
  simp [matId]

/-- Length of `matMul D A B`. -/
theorem matMul_length (D : ℕ) (A B : IntMat) : (matMul D A B).length = D := by
  simp [matMul]

/-- Membership in `matMul D A B`. -/
theorem mem_matMul_iff {D : ℕ} {A B : IntMat} {col : List ℤ} :
    col ∈ matMul D A B ↔ ∃ j < D, matApply D A (B.getD j []) = col := by
  simp [matMul]

/-- Predicate asserting that `A : IntMat` represents `M : Matrix (NormalIndex n 5) _ ℤ`. -/
@[expose] def matRepresents (n : ℕ) (A : IntMat)
    (M : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ) : Prop :=
  A.length = 5 ^ n ∧
    (∀ col ∈ A, col.length = 5 ^ n) ∧
    ∀ α β : NormalIndex n 5,
      (A.getD (natOfNormalIndex n β) []).getD (natOfNormalIndex n α) 0 = M α β

/-- Predicate asserting that `v : List ℤ` represents `f : NormalIndex n 5 → ℤ`. -/
@[expose] def vecRepresents (n : ℕ) (v : List ℤ) (f : NormalIndex n 5 → ℤ) : Prop :=
  v.length = 5 ^ n ∧ ∀ α : NormalIndex n 5, v.getD (natOfNormalIndex n α) 0 = f α

/-- Indexing into `(List.range D).map f` at `i < D`. -/
theorem getD_map_range {α : Type*} (D i : ℕ) (f : ℕ → α) (d : α) (hi : i < D) :
    ((List.range D).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-- Summing `g` over `List.range m` equals `∑ i ∈ Finset.range m, g i`. -/
theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- Summing `g` over `List.range (5 ^ n)` equals summing over `NormalIndex n 5`. -/
theorem sum_range_eq_sum_normalIndex (n : ℕ) (g : ℕ → ℤ) :
    ((List.range (5 ^ n)).map g).sum =
      ∑ α : NormalIndex n 5, g (natOfNormalIndex n α) := by
  rw [list_sum_map_range, ← Fin.sum_univ_eq_sum_range g (5 ^ n)]
  exact (Equiv.sum_comp (normalIndexEquiv n) (fun j : Fin (5 ^ n) => g j.val)).symm

/-- `vecUnit` represents the Kronecker delta vector. -/
theorem vecUnit_represents (n : ℕ) (β : NormalIndex n 5) :
    vecRepresents n (vecUnit (5 ^ n) (natOfNormalIndex n β))
      (fun α => if α = β then 1 else 0) := by
  refine ⟨by simp [vecUnit], fun α => ?_⟩
  rw [vecUnit, getD_map_range _ _ _ _ (natOfNormalIndex_lt n α)]
  by_cases h : α = β
  · subst h; simp
  · have hne : natOfNormalIndex n α ≠ natOfNormalIndex n β := fun heq =>
      h ((normalIndexOfNat_natOfNormalIndex n α).symm.trans
        (heq ▸ normalIndexOfNat_natOfNormalIndex n β))
    simp [h, hne]

/-- `matId` represents `1`. -/
theorem matId_represents (n : ℕ) :
    matRepresents n (matId (5 ^ n)) (1 : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ) := by
  refine ⟨by simp [matId], fun col hcol => ?_, fun α β => ?_⟩
  · simp only [matId, List.mem_map, List.mem_range] at hcol
    obtain ⟨j, _, rfl⟩ := hcol; simp [vecUnit]
  · rw [matId, getD_map_range _ _ _ _ (natOfNormalIndex_lt n β)]
    simpa [Matrix.one_apply] using (vecUnit_represents n β).2 α

/-- `matAdd` represents `M + N`. -/
theorem matAdd_represents {n : ℕ} {A B : IntMat}
    {M N : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ}
    (hA : matRepresents n A M) (hB : matRepresents n B N) :
    matRepresents n (matAdd (5 ^ n) A B) (M + N) := by
  refine ⟨by simp [matAdd], fun col hcol => ?_, fun α β => ?_⟩
  · simp only [matAdd, List.mem_map, List.mem_range] at hcol
    obtain ⟨j, _, rfl⟩ := hcol; simp [vecAdd]
  · rw [matAdd, getD_map_range _ _ _ _ (natOfNormalIndex_lt n β), vecAdd,
      getD_map_range _ _ _ _ (natOfNormalIndex_lt n α), hA.2.2 α β, hB.2.2 α β]
    rfl

/-- `matScale` represents `c • M`. -/
theorem matScale_represents {n : ℕ} (c : ℤ) {A : IntMat}
    {M : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ} (hA : matRepresents n A M) :
    matRepresents n (matScale c A) (c • M) := by
  refine ⟨by simp [matScale, hA.1], fun col hcol => ?_, fun α β => ?_⟩
  · simp only [matScale, List.mem_map] at hcol
    obtain ⟨col', hcol', rfl⟩ := hcol
    simp [vecScale, hA.2.1 col' hcol']
  · have hβ := natOfNormalIndex_lt n β
    have hα := natOfNormalIndex_lt n α
    have hAlen : A.length = 5 ^ n := hA.1
    have hcol_len : (A[natOfNormalIndex n β]'(by omega)).length = 5 ^ n :=
      hA.2.1 _ (List.getElem_mem _)
    have hcol : (matScale c A).getD (natOfNormalIndex n β) [] =
        vecScale c (A.getD (natOfNormalIndex n β) []) := by
      rw [List.getD_eq_getElem _ _ (by simp [matScale, hAlen, hβ]),
        List.getD_eq_getElem _ _ (by omega)]
      simp [matScale]
    rw [hcol, vecScale, List.getD_eq_getElem _ _ (by
      rw [List.length_map, List.getD_eq_getElem _ _ (by omega)]; exact hcol_len ▸ hα),
      List.getElem_map, ← List.getD_eq_getElem _ 0 (by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hcol_len ▸ hα), hA.2.2 α β]
    rfl

/-- `matApply` represents matrix-vector multiplication `M.mulVec f`. -/
theorem matApply_represents {n : ℕ} {A : IntMat} {v : List ℤ}
    {M : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ} {f : NormalIndex n 5 → ℤ}
    (hA : matRepresents n A M) (hv : vecRepresents n v f) :
    vecRepresents n (matApply (5 ^ n) A v) (M.mulVec f) := by
  refine ⟨by simp [matApply], fun α => ?_⟩
  rw [matApply, getD_map_range _ _ _ _ (natOfNormalIndex_lt n α),
    sum_range_eq_sum_normalIndex n]
  change ∑ β : NormalIndex n 5,
      (A.getD (natOfNormalIndex n β) []).getD (natOfNormalIndex n α) 0 *
        v.getD (natOfNormalIndex n β) 0 = _
  simp_rw [hA.2.2, hv.2]
  rfl

/-- `matMul` represents matrix multiplication `M * N`. -/
theorem matMul_represents {n : ℕ} {A B : IntMat}
    {M N : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ}
    (hA : matRepresents n A M) (hB : matRepresents n B N) :
    matRepresents n (matMul (5 ^ n) A B) (M * N) := by
  refine ⟨by simp [matMul], fun col hcol => ?_, fun α β => ?_⟩
  · simp only [matMul, List.mem_map, List.mem_range] at hcol
    obtain ⟨j, _, rfl⟩ := hcol; simp [matApply]
  · rw [matMul, getD_map_range _ _ _ _ (natOfNormalIndex_lt n β)]
    have hcol : vecRepresents n (B.getD (natOfNormalIndex n β) []) (fun γ => N γ β) := by
      have hβ := natOfNormalIndex_lt n β
      have hBlen : B.length = 5 ^ n := hB.1
      refine ⟨?_, fun γ => hB.2.2 γ β⟩
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hB.2.1 _ (List.getElem_mem _)
    exact (matApply_represents hA hcol).2 α

/-- `matTrace` equals `Matrix.trace M`. -/
theorem matTrace_eq {n : ℕ} {A : IntMat}
    {M : Matrix (NormalIndex n 5) (NormalIndex n 5) ℤ} (hA : matRepresents n A M) :
    matTrace (5 ^ n) A = M.trace := by
  rw [matTrace, sum_range_eq_sum_normalIndex n]
  exact Finset.sum_congr rfl fun α _ => hA.2.2 α α

end Papers.arxiv_2308_10600
