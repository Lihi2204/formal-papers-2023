module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Global
   Positioning: the Uniqueness Question and a New Solution Method", arXiv:2310.09261 (v1),
   https://arxiv.org/abs/2310.09261v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09261.Defs
public import Papers.arxiv_2310_09261.SolutionMethod
public import Papers.arxiv_2310_09261.FocusQuadrics
public import Papers.arxiv_2310_09261.Elimination
public import Papers.arxiv_2310_09261.GeometryNonuniqueness

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Section 6: Uniqueness for All Positions `x`

This module formalizes Section 6 of Mireille Boutin and Gregor Kemper,
*Global Positioning: the Uniqueness Question and a New Solution Method* (`arXiv:2310.09261v1`),
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.arxiv_2310_09261.theorem_tM8`: when `m ≥ 2n + 2` (`n ≥ 2`), for almost all satellite
  configurations (nonvanishing locus of a nonzero polynomial `f`), `matrixA` has full rank `n + 2`
  for all user positions `x ∈ ℝ^n`.
* `Papers.arxiv_2310_09261.card_degLeTwoMonomial`, `Papers.arxiv_2310_09261.theorem_tM10`:
  cardinality `Nat.choose (n + 2) 2` of degree-`≤ 2` monomials and the explicit full-rank
  condition on `monomialEvalMatrix` guaranteeing uniqueness for all `x ∈ ℝ^n`.
* `Papers.arxiv_2310_09261.sphere_isAlgebraicQuadric`,
  `Papers.arxiv_2310_09261.sphere_not_isHyperboloidWithFocusSet`,
  `Papers.arxiv_2310_09261.theorem_tM9`, `Papers.arxiv_2310_09261.theorem_tM9_sphere`:
  uniqueness for all `x ∈ ℝ^n` when the satellites lie on a sphere (or any algebraic quadric that
  is not a hyperboloid with a focus) and `monomialEvalMatrix` has rank `Nat.choose (n + 2) 2 - 1`.

## Source correspondence

* `unknown_emission.tex`, Section 6 (`sAllX`, lines 2527–2752): , ,
  , , , .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_09261

open scoped RealInnerProductSpace Cardinal Topology

noncomputable section

/-! ### Continuity and openness of polynomial nonvanishing loci -/

private lemma continuous_evalConfig {m n : ℕ} (f : MvPolynomial (Fin m × Fin n) ℝ) :
    Continuous (fun a : Fin m → EuclideanSpace ℝ (Fin n) ↦ evalConfig a f) := by
  simp_rw [evalConfig_def]
  refine (MvPolynomial.continuous_eval (p := f)).comp ?_
  exact continuous_pi fun p ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) p.2).comp (continuous_apply p.1)

private lemma isOpen_evalConfig_ne_zero {m n : ℕ} (f : MvPolynomial (Fin m × Fin n) ℝ) :
    IsOpen {a : Fin m → EuclideanSpace ℝ (Fin n) | evalConfig a f ≠ 0} :=
  isOpen_compl_singleton.preimage (continuous_evalConfig f)

/-! ### Non-hyperplane determinant polynomial and Theorem 6.1 -/

private lemma not_mem_affineHyperplane_of_submatrix_det_ne_zero {m n : ℕ} (hn : 1 ≤ n)
    (hm : n + 1 ≤ m) {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hdet : (Matrix.of fun i : Fin (n + 1) ↦ matrixB a (Fin.castLE hm i)).det ≠ 0) :
    ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H := by
  rw [not_mem_affineHyperplane_iff_matrixB_rank hn]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i : Fin (n + 1) ↦ matrixB a (Fin.castLE hm i)
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet))
  have hker : LinearMap.ker (matrixB a).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    have hMw : M.mulVec w = 0 := by ext i; exact congr_fun hw (Fin.castLE hm i)
    exact hinj (hMw.trans (Matrix.mulVec_zero M).symm)
  have hrk := LinearMap.finrank_range_add_finrank_ker (matrixB a).mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrk
  exact hrk

private def matrixBMinorPoly {m n : ℕ} (hm : n + 1 ≤ m) :
    MvPolynomial (Fin m × Fin n) ℝ :=
  (Matrix.of fun (i : Fin (n + 1)) ↦
    Fin.snoc (fun j : Fin n ↦ (2 : MvPolynomial (Fin m × Fin n) ℝ) *
      MvPolynomial.X (Fin.castLE hm i, j)) (-1)).det

private lemma evalConfig_matrixBMinorPoly {m n : ℕ} (hm : n + 1 ≤ m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    evalConfig a (matrixBMinorPoly hm) =
      (Matrix.of fun i : Fin (n + 1) ↦ matrixB a (Fin.castLE hm i)).det := by
  rw [evalConfig_def, matrixBMinorPoly, RingHom.map_det]
  congr 1; ext i k
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [matrixB_apply_last]
  · simp [matrixB_apply_castSucc]

private lemma matrixBMinorPoly_ne_zero {m n : ℕ} (hm : n + 1 ≤ m) :
    matrixBMinorPoly hm ≠ 0 := by
  let a₀ : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
    if hi : i.1 = 0 then 0
    else if hj : i.1 - 1 < n then EuclideanSpace.single ⟨i.1 - 1, hj⟩ 1
    else 0
  have ha0 : a₀ (Fin.castLE hm 0) = 0 := by simp [a₀]
  have haSucc (j : Fin n) : a₀ (Fin.castLE hm j.succ) = EuclideanSpace.single j 1 := by
    have hne0 : (Fin.castLE hm j.succ : Fin m).1 ≠ 0 := by simp
    have hlt : (Fin.castLE hm j.succ : Fin m).1 - 1 < n := by simp [j.isLt]
    dsimp only [a₀]
    split_ifs with hi
    · exact False.elim (hne0 hi)
    · congr 1
  let M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i : Fin (n + 1) ↦ matrixB a₀ (Fin.castLE hm i)
  have hinj : Function.Injective M₀.mulVec := by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro w hw
    have hlast : w (Fin.last n) = 0 := by
      have h0 := congr_fun hw 0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M₀, Matrix.of_apply,
        Fin.sum_univ_castSucc, matrixB_apply_castSucc, matrixB_apply_last, ha0, PiLp.zero_apply,
        mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Pi.zero_apply] at h0
      linarith
    have hcast (j : Fin n) : w j.castSucc = 0 := by
      have hj := congr_fun hw j.succ
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M₀, Matrix.of_apply,
        Fin.sum_univ_castSucc, matrixB_apply_castSucc, matrixB_apply_last, haSucc, hlast,
        mul_zero, add_zero, Pi.zero_apply] at hj
      have hsum : (∑ l : Fin n, 2 * EuclideanSpace.single j (1 : ℝ) l * w l.castSucc) =
          2 * w j.castSucc := by
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
        simp
      rw [hsum] at hj; linarith
    ext k
    exact Fin.lastCases hlast hcast k
  have hdet : M₀.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det M₀).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  intro h0; apply hdet
  rw [← evalConfig_matrixBMinorPoly hm a₀, h0, evalConfig_def, map_zero]

private def eqUAXPoly {m n : ℕ} (i : Fin m) :
    MvPolynomial ((Fin m × Fin n) ⊕ Fin n ⊕ Fin n ⊕ Unit) ℝ :=
  (∑ j : Fin n,
      MvPolynomial.X (Sum.inr (Sum.inl j)) * MvPolynomial.X (Sum.inl (i, j)) -
    MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ())))) ^ 2 -
    ∑ j : Fin n,
      (MvPolynomial.X (Sum.inl (i, j)) -
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))) ^ 2

private lemma linearForm_deg_le_one {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (u : Fin n → R) :
    (∑ j : Fin n, MvPolynomial.C (u j) * MvPolynomial.X j).totalDegree ≤ 1 :=
  MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
    (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X j).le)

private lemma coeff_sq_sub_C_deg_two {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) (hp : p.totalDegree ≤ 1) (c : R) {d : Fin n →₀ ℕ}
    (hd : ∑ l ∈ d.support, d l = 2) :
    ((p - MvPolynomial.C c) ^ 2).coeff d = (p ^ 2).coeff d := by
  have h2deg : (2 : MvPolynomial (Fin n) R).totalDegree ≤ 0 := by
    rw [← map_ofNat (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) 2]
    exact (MvPolynomial.totalDegree_C _).le
  have h2pc : (2 * p * MvPolynomial.C c).totalDegree < 2 := by
    have hle := (MvPolynomial.totalDegree_mul _ _).trans (add_le_add
      ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add h2deg hp))
      (MvPolynomial.totalDegree_C c).le)
    omega
  have h2 : (MvPolynomial.C c ^ 2 : MvPolynomial (Fin n) R).totalDegree < 2 :=
    (MvPolynomial.totalDegree_pow _ 2).trans_lt (by simp)
  have hexp : ((p - MvPolynomial.C c) ^ 2).coeff d =
      (p ^ 2).coeff d - (2 * p * MvPolynomial.C c).coeff d +
        (MvPolynomial.C c ^ 2).coeff d := by simp [sub_sq]
  have hc1 : (2 * p * MvPolynomial.C c).coeff d = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by rw [hd]; exact h2pc)
  have hc2 : (MvPolynomial.C c ^ 2 : MvPolynomial (Fin n) R).coeff d = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by rw [hd]; exact h2)
  rw [hexp, hc1, hc2, sub_zero, add_zero]

private lemma coeff_X_mul_X_ring {n : ℕ} {R : Type*} [CommRing R] (j k : Fin n)
    (d : Fin n →₀ ℕ) :
    (MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Fin n) R).coeff d =
      if Finsupp.single j 1 + Finsupp.single k 1 = d then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]

private lemma support_single_add_single_fin {n : ℕ} {j₀ k₀ : Fin n} :
    (Finsupp.single j₀ 1 + Finsupp.single k₀ 1).support = {j₀, k₀} := by
  ext i
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : j₀ = i <;> by_cases h2 : k₀ = i <;> simp [h1, h2, eq_comm]

private def stepQuadPoly {n : ℕ} {R : Type*} [CommRing R] (u x : Fin n → R) (v : R) :
    MvPolynomial (Fin n) R :=
  (∑ j : Fin n, MvPolynomial.C (u j) * MvPolynomial.X j - MvPolynomial.C v) ^ 2 -
    ∑ j : Fin n, (MvPolynomial.X j - MvPolynomial.C (x j)) ^ 2

private lemma stepQuadPoly_coeff_deg_two {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (u x : Fin n → R) (v : R) {d : Fin n →₀ ℕ} (hd : ∑ l ∈ d.support, d l = 2) :
    (stepQuadPoly u x v).coeff d =
      (∑ j : Fin n, ∑ k : Fin n,
        u j * u k * ((MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Fin n) R).coeff d)) -
      ∑ j : Fin n, (MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) R).coeff d := by
  rw [stepQuadPoly, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
  congr 1
  · rw [coeff_sq_sub_C_deg_two _ (linearForm_deg_le_one u) v hd, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (MvPolynomial.C (u j) * MvPolynomial.X j) *
        (MvPolynomial.C (u k) * MvPolynomial.X k) =
        MvPolynomial.C (u j * u k) * (MvPolynomial.X j * MvPolynomial.X k) by
      rw [map_mul]; ring, MvPolynomial.coeff_C_mul]
  · exact Finset.sum_congr rfl fun j _ ↦
      coeff_sq_sub_C_deg_two (MvPolynomial.X j) (MvPolynomial.totalDegree_X j).le (x j) hd

private lemma stepQuadPoly_coeff_single_two {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (u x : Fin n → R) (v : R) (j₀ : Fin n) :
    (stepQuadPoly u x v).coeff (Finsupp.single j₀ 2) = u j₀ ^ 2 - 1 := by
  have hd : ∑ l ∈ (Finsupp.single j₀ 2).support, (Finsupp.single j₀ 2) l = 2 := by
    rw [Finsupp.support_single j₀ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
  rw [stepQuadPoly_coeff_deg_two u x v hd]
  have hterm : ∀ j k : Fin n,
      Finsupp.single j 1 + Finsupp.single k 1 = Finsupp.single j₀ 2 ↔ j = j₀ ∧ k = j₀ := by
    refine fun j k ↦ ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rw [← Finsupp.single_add]⟩
    have hj := congrArg (fun f : Fin n →₀ ℕ ↦ f j) heq
    have hk := congrArg (fun f : Fin n →₀ ℕ ↦ f k) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hj hk
    by_cases hjj : j₀ = j <;> by_cases hkk : j₀ = k <;> simp_all
  have h1 : ∑ j : Fin n, ∑ k : Fin n, u j * u k *
      ((MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Fin n) R).coeff
        (Finsupp.single j₀ 2)) = u j₀ ^ 2 := by
    simp_rw [coeff_X_mul_X_ring, hterm, mul_ite, mul_one, mul_zero, ite_and]; simp [sq]
  have h2 : ∑ j : Fin n,
      (MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) R).coeff (Finsupp.single j₀ 2) = 1 := by
    simp [MvPolynomial.coeff_X_pow, Finsupp.single_eq_single_iff]
  rw [h1, h2]

private lemma stepQuadPoly_coeff_single_add_single {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (u x : Fin n → R) (v : R) {j₀ k₀ : Fin n} (hjk : j₀ ≠ k₀) :
    (stepQuadPoly u x v).coeff (Finsupp.single j₀ 1 + Finsupp.single k₀ 1) =
      2 * u j₀ * u k₀ := by
  let d := Finsupp.single j₀ 1 + Finsupp.single k₀ 1
  have hd : ∑ l ∈ d.support, d l = 2 := by
    rw [support_single_add_single_fin, Finset.sum_pair hjk]; simp [d, hjk.symm]
  rw [stepQuadPoly_coeff_deg_two u x v hd]
  have hterm : ∀ j k : Fin n,
      Finsupp.single j 1 + Finsupp.single k 1 = d ↔
        (j = j₀ ∧ k = k₀) ∨ (j = k₀ ∧ k = j₀) := by
    refine fun j k ↦ ⟨fun heq ↦ ?_,
      fun h ↦ h.elim (by rintro ⟨rfl, rfl⟩; rfl) (by rintro ⟨rfl, rfl⟩; exact add_comm _ _)⟩
    have hj := congrArg (fun f : Fin n →₀ ℕ ↦ f j) heq
    have hk := congrArg (fun f : Fin n →₀ ℕ ↦ f k) heq
    simp only [d, Finsupp.add_apply, Finsupp.single_apply] at hj hk
    by_cases h1j : j₀ = j <;> by_cases h2j : k₀ = j <;>
      by_cases h1k : j₀ = k <;> by_cases h2k : k₀ = k <;> simp_all [eq_comm]
  have hinner (j : Fin n) :
      ∑ k : Fin n, u j * u k * (if (j = j₀ ∧ k = k₀) ∨ (j = k₀ ∧ k = j₀) then 1 else 0) =
        (if j = j₀ then u j₀ * u k₀ else 0) + (if j = k₀ then u k₀ * u j₀ else 0) := by
    by_cases hj1 : j = j₀
    · subst hj1; simp [hjk]
    · by_cases hj2 : j = k₀ <;> [subst hj2; skip] <;> simp [*]
  have h1 : ∑ j : Fin n, ∑ k : Fin n, u j * u k *
      ((MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Fin n) R).coeff d) =
        2 * u j₀ * u k₀ := by
    simp_rw [coeff_X_mul_X_ring, hterm, hinner, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have h2 : ∑ j : Fin n, (MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) R).coeff d = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [MvPolynomial.coeff_X_pow, ite_eq_right_iff]; intro heq
    have hval := congrArg (fun f : Fin n →₀ ℕ ↦ f j₀) heq
    simp only [d, Finsupp.add_apply, Finsupp.single_apply] at hval
    by_cases hj : j = j₀ <;> simp [hj, hjk.symm] at hval
  rw [h1, h2, sub_zero]

private lemma stepQuadPoly_ne_zero {n : ℕ} {D : Type*} [CommRing D] [IsDomain D]
    [Algebra ℝ D] (hn : 2 ≤ n) (S : Subalgebra ℝ D) (u x : Fin n → S) (v : S) :
    stepQuadPoly u x v ≠ 0 := by
  intro h0
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, hn⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hc0 : u i₀ ^ 2 - 1 = 0 := by
    simpa [stepQuadPoly_coeff_single_two] using
      congrArg (fun p : MvPolynomial (Fin n) S ↦ p.coeff (Finsupp.single i₀ 2)) h0
  have hc1 : u i₁ ^ 2 - 1 = 0 := by
    simpa [stepQuadPoly_coeff_single_two] using
      congrArg (fun p : MvPolynomial (Fin n) S ↦ p.coeff (Finsupp.single i₁ 2)) h0
  have hc01 : 2 * u i₀ * u i₁ = 0 := by
    have h := congrArg (fun p : MvPolynomial (Fin n) S ↦
      p.coeff (Finsupp.single i₀ 1 + Finsupp.single i₁ 1)) h0
    rw [stepQuadPoly_coeff_single_add_single _ _ _ h01] at h
    simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h
  have h2S : (2 : S) ≠ 0 := fun h2 ↦ by
    have h2alg : algebraMap ℝ D 2 = 0 := by rw [map_ofNat]; exact congrArg Subtype.val h2
    exact (two_ne_zero : (2 : ℝ) ≠ 0) ((algebraMap ℝ D).injective (h2alg.trans (map_zero _).symm))
  rcases mul_eq_zero.mp (by simpa [mul_assoc] using hc01 : (2 * u i₀) * u i₁ = 0) with
    h2u0 | hu1
  · rw [(mul_eq_zero.mp h2u0).resolve_left h2S, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at hc0
    exact one_ne_zero hc0
  · rw [hu1, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at hc1
    exact one_ne_zero hc1

private def stepInitVars {n : ℕ} {D : Type*} (uD xD : Fin n → D) (vD : D) :
    Fin (2 * n + 1) → D := fun k ↦
  if hk : k.1 < n then uD ⟨k.1, hk⟩
  else if hk2 : k.1 - n < n then xD ⟨k.1 - n, hk2⟩
  else vD

private def stepSubalgebra {m n k₀ : ℕ} {D : Type*} [CommRing D] [Algebra ℝ D]
    (y₀ : Fin k₀ → D) (aD : Fin m → Fin n → D) : ℕ → Subalgebra ℝ D
  | 0 => Algebra.adjoin ℝ (Set.range y₀)
  | k + 1 =>
    if hk : k < m then
      Algebra.adjoin ℝ ((stepSubalgebra y₀ aD k : Set D) ∪ Set.range (aD ⟨k, hk⟩))
    else stepSubalgebra y₀ aD k

private lemma stepSubalgebra_step {m n k₀ : ℕ} {D : Type*} [CommRing D] [Algebra ℝ D]
    (y₀ : Fin k₀ → D) (aD : Fin m → Fin n → D) (k : ℕ) :
    stepSubalgebra y₀ aD k ≤ stepSubalgebra y₀ aD (k + 1) := by
  dsimp only [stepSubalgebra]
  split_ifs
  · exact fun _ hx ↦ Algebra.subset_adjoin (Or.inl hx)
  · exact le_rfl

private lemma stepSubalgebra_mono {m n k₀ : ℕ} {D : Type*} [CommRing D] [Algebra ℝ D]
    (y₀ : Fin k₀ → D) (aD : Fin m → Fin n → D) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    stepSubalgebra y₀ aD k₁ ≤ stepSubalgebra y₀ aD k₂ := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (stepSubalgebra_step y₀ aD _)

private lemma stepInitVars_mem_stepSubalgebra {m n : ℕ} {D : Type*} [CommRing D] [Algebra ℝ D]
    (uD xD : Fin n → D) (vD : D) (aD : Fin m → Fin n → D) (k : ℕ) :
    (∀ j : Fin n, uD j ∈ stepSubalgebra (stepInitVars uD xD vD) aD k) ∧
    (∀ j : Fin n, xD j ∈ stepSubalgebra (stepInitVars uD xD vD) aD k) ∧
    vD ∈ stepSubalgebra (stepInitVars uD xD vD) aD k := by
  have hm := stepSubalgebra_mono (stepInitVars uD xD vD) aD (Nat.zero_le k)
  refine ⟨fun j ↦ hm (Algebra.subset_adjoin ⟨⟨j.1, by omega⟩, ?_⟩),
    fun j ↦ hm (Algebra.subset_adjoin ⟨⟨n + j.1, by omega⟩, ?_⟩),
    hm (Algebra.subset_adjoin ⟨⟨2 * n, by omega⟩, ?_⟩)⟩ <;>
  · dsimp only [stepInitVars]
    split_ifs <;> first | omega | rfl | exact congrArg _ (Fin.ext (by simp))

private lemma stepSubalgebra_trdeg {m n : ℕ} (hn : 2 ≤ n) {D : Type*} [CommRing D] [IsDomain D]
    [Algebra ℝ D] (uD xD : Fin n → D) (vD : D) (aD : Fin m → Fin n → D)
    (heval : ∀ i : Fin m,
      (∑ j : Fin n, uD j * aD i j - vD) ^ 2 - ∑ j : Fin n, (aD i j - xD j) ^ 2 = 0) :
    ∀ k : ℕ, k ≤ m →
      Algebra.trdeg ℝ ↥(stepSubalgebra (stepInitVars uD xD vD) aD k) ≤
        ((2 * n + 1 + k * (n - 1) : ℕ) : Cardinal) := by
  let y₀ := stepInitVars uD xD vD
  intro k hk
  induction k with
  | zero =>
    dsimp only [stepSubalgebra]; rw [zero_mul, add_zero]
    exact trdeg_adjoin_range_le_card (K := ℝ) (stepInitVars uD xD vD)
  | succ k ih =>
    have hk_lt : k < m := hk
    have hmem := stepInitVars_mem_stepSubalgebra uD xD vD aD k
    let S := stepSubalgebra y₀ aD k
    let uS : Fin n → S := fun j ↦ ⟨uD j, hmem.1 j⟩
    let xS : Fin n → S := fun j ↦ ⟨xD j, hmem.2.1 j⟩
    let vS : S := ⟨vD, hmem.2.2⟩
    let G : MvPolynomial (Fin n) S := stepQuadPoly uS xS vS
    have hG_eval : MvPolynomial.aeval (aD ⟨k, hk_lt⟩) G = 0 := by
      have hG_eq : MvPolynomial.aeval (aD ⟨k, hk_lt⟩) G =
          (∑ j : Fin n, uD j * aD ⟨k, hk_lt⟩ j - vD) ^ 2 -
            ∑ j : Fin n, (aD ⟨k, hk_lt⟩ j - xD j) ^ 2 := by
        simp only [G, stepQuadPoly, map_sub, map_sum, map_pow, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X]; rfl
      rw [hG_eq, heval ⟨k, hk_lt⟩]
    have hdep : ¬ AlgebraicIndependent S (aD ⟨k, hk_lt⟩) := fun hind ↦
      stepQuadPoly_ne_zero hn S uS xS vS (hind.eq_zero_of_aeval_eq_zero G hG_eval)
    have hstep := trdeg_adjoin_union_range_le_card_sub_one_of_not_algebraicIndependent
      S (aD ⟨k, hk_lt⟩) hdep
    have hSk1 : stepSubalgebra y₀ aD (k + 1) =
        Algebra.adjoin ℝ ((S : Set D) ∪ Set.range (aD ⟨k, hk_lt⟩)) := by
      dsimp only [stepSubalgebra]; split_ifs; rfl
    rw [← hSk1] at hstep
    refine hstep.trans ?_
    have hadd : ((2 * n + 1 + k * (n - 1) : ℕ) : Cardinal) + ((n - 1 : ℕ) : Cardinal) =
        ((2 * n + 1 + (k + 1) * (n - 1) : ℕ) : Cardinal) := by norm_cast; ring
    rw [← hadd]
    exact add_le_add (ih (Nat.le_of_lt hk_lt)) le_rfl

/-- Theorem 6.1: when `m ≥ 2n + 2` (`n ≥ 2`), there exists a nonzero polynomial
`f ∈ ℝ[A_{i,j}]` whose nonvanishing locus is dense and open in `(ℝ^n)^m` and guarantees that the
`a_i` are not contained in any affine hyperplane, `matrixA a (setupTimes a x t)` has full column
rank `n + 2` for every `x ∈ ℝ^n` and `t ∈ ℝ`, and `(t, x)` is the unique solution of both
 and . -/
theorem theorem_tM8 {m n : ℕ} (hn : 2 ≤ n) (hm : 2 * n + 2 ≤ m) :
    ∃ f : MvPolynomial (Fin m × Fin n) ℝ,
      f ≠ 0 ∧
      Dense {a : Fin m → EuclideanSpace ℝ (Fin n) | evalConfig a f ≠ 0} ∧
      IsOpen {a : Fin m → EuclideanSpace ℝ (Fin n) | evalConfig a f ≠ 0} ∧
      ∀ a : Fin m → EuclideanSpace ℝ (Fin n), evalConfig a f ≠ 0 →
        (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
          (matrixA a (setupTimes a x t)).rank = n + 2 ∧
          fullRankSolution a (setupTimes a x t) = (t, x) ∧
          {sol | IsAbsoluteSolution a (setupTimes a x t) sol} = {(t, x)} ∧
          {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} := by
  let σ := (Fin m × Fin n) ⊕ Fin n ⊕ Fin n ⊕ Unit
  let I : Ideal (MvPolynomial σ ℝ) := Ideal.span (Set.range (eqUAXPoly (m := m) (n := n)))
  let eVar : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let Φ : Fin (m * n) → MvPolynomial σ ℝ := fun k ↦ MvPolynomial.X (Sum.inl (eVar.symm k))
  have htrdeg : ∀ P ∈ I.minimalPrimes,
      Algebra.trdeg ℝ (MvPolynomial σ ℝ ⧸ P) < ((m * n : ℕ) : Cardinal) := by
    intro P hP
    have hP_prime : P.IsPrime := hP.isPrime
    let D := MvPolynomial σ ℝ ⧸ P
    let uD : Fin n → D := fun j ↦ Ideal.Quotient.mk P (MvPolynomial.X (Sum.inr (Sum.inl j)))
    let xD : Fin n → D :=
      fun j ↦ Ideal.Quotient.mk P (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))))
    let vD : D := Ideal.Quotient.mk P (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ()))))
    let aD : Fin m → Fin n → D := fun i j ↦ Ideal.Quotient.mk P (MvPolynomial.X (Sum.inl (i, j)))
    have heval : ∀ i : Fin m,
        (∑ j : Fin n, uD j * aD i j - vD) ^ 2 - ∑ j : Fin n, (aD i j - xD j) ^ 2 = 0 := by
      intro i
      have h0 : Ideal.Quotient.mk P (eqUAXPoly i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hP.1.2 (Ideal.subset_span ⟨i, rfl⟩))
      simpa [eqUAXPoly, uD, xD, vD, aD] using h0
    let y₀ := stepInitVars uD xD vD
    have hSm_top : stepSubalgebra y₀ aD m = ⊤ := by
      have hmem := stepInitVars_mem_stepSubalgebra uD xD vD aD m
      rw [eq_top_iff, ← adjoin_quotientMk_X_eq_top (K := ℝ) P, Algebra.adjoin_le_iff]
      rintro _ ⟨s, rfl⟩
      rcases s with ⟨i, j⟩ | j | j | ⟨⟩
      · refine stepSubalgebra_mono y₀ aD i.isLt ?_
        have hi : stepSubalgebra y₀ aD (i.1 + 1) =
            Algebra.adjoin ℝ ((stepSubalgebra y₀ aD i.1 : Set D) ∪ Set.range (aD ⟨i.1, i.isLt⟩)) :=
          by dsimp only [stepSubalgebra]; split_ifs with h <;> [rfl; exact False.elim (h i.isLt)]
        rw [hi]; exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
      · exact hmem.1 j
      · exact hmem.2.1 j
      · exact hmem.2.2
    have htr_D : Algebra.trdeg ℝ D ≤ ((2 * n + 1 + m * (n - 1) : ℕ) : Cardinal) := by
      rw [← Subalgebra.topEquiv.trdeg_eq, ← hSm_top]
      exact stepSubalgebra_trdeg hn uD xD vD aD heval m le_rfl
    have hlt_nat : 2 * n + 1 + m * (n - 1) < m * n := by
      have h2 : m + m * (n - 1) = m * n := by
        calc m + m * (n - 1) = m * (1 + (n - 1)) := by ring
          _ = m * n := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ n)]
      omega
    exact lt_of_le_of_lt htr_D (Nat.cast_lt.mpr hlt_nat)
  obtain ⟨g₀, hg₀_ne, hg₀_van⟩ :=
    exists_nonzero_mvPolynomial_vanishing_of_minimalPrimes_trdeg_lt I Φ htrdeg
  let f₀ : MvPolynomial (Fin m × Fin n) ℝ := MvPolynomial.rename eVar.symm g₀
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦
    hg₀_ne (MvPolynomial.rename_injective eVar.symm eVar.symm.injective (by simpa [f₀] using h0))
  have hm_n1 : n + 1 ≤ m := by omega
  let dB : MvPolynomial (Fin m × Fin n) ℝ := matrixBMinorPoly hm_n1
  have hdB_ne : dB ≠ 0 := matrixBMinorPoly_ne_zero hm_n1
  refine ⟨dB * f₀, mul_ne_zero hdB_ne hf₀_ne, dense_evalConfig_ne_zero (mul_ne_zero hdB_ne hf₀_ne),
    isOpen_evalConfig_ne_zero (dB * f₀), fun a ha ↦ ?_⟩
  have hmul_ne : evalConfig a dB * evalConfig a f₀ ≠ 0 := by
    rwa [evalConfig_def, map_mul, ← evalConfig_def, ← evalConfig_def] at ha
  have hdB_eval : evalConfig a dB ≠ 0 := left_ne_zero_of_mul hmul_ne
  rw [evalConfig_matrixBMinorPoly hm_n1 a] at hdB_eval
  have hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H :=
    not_mem_affineHyperplane_of_submatrix_det_ne_zero (by omega) hm_n1 hdB_eval
  refine ⟨hnh, fun x t ↦ ?_⟩
  have hA : (matrixA a (setupTimes a x t)).rank = n + 2 := by
    by_contra hne
    have hlt : (matrixA a (setupTimes a x t)).rank < n + 2 :=
      lt_of_le_of_ne (rank_matrixA_le a (setupTimes a x t)) hne
    have h0eq : setupTimes a x 0 = fun i ↦ setupTimes a x t i - t := by
      ext i; simp [setupTimes_apply]
    have hlt0 : (matrixA a (setupTimes a x 0)).rank < n + 2 := by rwa [h0eq, rank_matrixA_shift]
    have hside := (lemma_lSide_rank_lt_iff (by omega) hnh x).mp hlt0
    let u := vecU a (setupTimes a x 0); let α := scalarAlpha a (setupTimes a x 0)
    let w : σ → ℝ := fun s ↦ match s with
      | Sum.inl (i, j) => a i j | Sum.inr (Sum.inl j) => u j
      | Sum.inr (Sum.inr (Sum.inl j)) => x j | Sum.inr (Sum.inr (Sum.inr ())) => α
    have hw_F : ∀ i : Fin m, MvPolynomial.eval w (eqUAXPoly i) = 0 := fun i ↦ by
      have hsq : (⟪u, a i⟫ - α) ^ 2 = ‖a i - x‖ ^ 2 := by rw [hside i]
      have hinner : ⟪u, a i⟫ = ∑ j : Fin n, u j * a i j := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
      have hnorm : ‖a i - x‖ ^ 2 = ∑ j : Fin n, (a i j - x j) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; rfl
      simp only [eqUAXPoly, map_sub, map_pow, map_sum, map_mul, MvPolynomial.eval_X, w]
      rw [← hinner, ← hnorm, hsq, sub_self]
    have hw_I : ∀ p ∈ I, MvPolynomial.eval w p = 0 :=
      fun p hp ↦ (Ideal.span_le.mpr (Set.range_subset_iff.mpr hw_F) : I ≤ RingHom.ker _) hp
    exact right_ne_zero_of_mul hmul_ne (by
      rw [evalConfig_def]
      simpa [f₀, MvPolynomial.eval_rename, Φ, Function.comp_def, w] using hg₀_van w hw_I)
  exact ⟨hA, theorem_tLateration_partA x t hA⟩

/-! ### Cardinality of `DegLeTwoMonomial n` and Theorem 6.3 -/

private def deg0Mon (n : ℕ) : DegLeTwoMonomial n := ⟨0, by simp⟩

private def deg1Mon {n : ℕ} (j : Fin n) : DegLeTwoMonomial n :=
  ⟨fun l ↦ if l = j then 1 else 0, by
    have ht (l : Fin n) :
        ((if l = j then (1 : Fin 3) else 0 : Fin 3) : ℕ) = if l = j then 1 else 0 := by
      split_ifs <;> rfl
    simp_rw [ht]; simp⟩

private def deg2DiagMon {n : ℕ} (j : Fin n) : DegLeTwoMonomial n :=
  ⟨fun l ↦ if l = j then 2 else 0, by
    have ht (l : Fin n) :
        ((if l = j then (2 : Fin 3) else 0 : Fin 3) : ℕ) = if l = j then 2 else 0 := by
      split_ifs <;> rfl
    simp_rw [ht]; simp⟩

private def deg2OffMon {n : ℕ} (j k : Fin n) (hjk : j < k) : DegLeTwoMonomial n :=
  ⟨fun l ↦ if l = j then 1 else if l = k then 1 else 0, by
    have ht (l : Fin n) :
        ((if l = j then (1 : Fin 3) else if l = k then (1 : Fin 3) else 0 : Fin 3) : ℕ) =
          (if l = j then 1 else 0) + (if l = k then 1 else 0) := by
      by_cases h1 : l = j
      · subst h1; simp [hjk.ne]
      · by_cases h2 : l = k <;> simp [h1, h2, hjk.ne']
    simp_rw [ht, Finset.sum_add_distrib]; simp⟩

private lemma deg_deg0Mon (n : ℕ) : (∑ l : Fin n, ((deg0Mon n).1 l : ℕ)) = 0 := by simp [deg0Mon]

private lemma deg_deg1Mon {n : ℕ} (j : Fin n) : (∑ l : Fin n, ((deg1Mon j).1 l : ℕ)) = 1 := by
  have ht (l : Fin n) : (((deg1Mon j).1 l : Fin 3) : ℕ) = if l = j then 1 else 0 := by
    simp only [deg1Mon]; split_ifs <;> rfl
  simp_rw [ht]; simp

private lemma deg_deg2DiagMon {n : ℕ} (j : Fin n) :
    (∑ l : Fin n, ((deg2DiagMon j).1 l : ℕ)) = 2 := by
  have ht (l : Fin n) : (((deg2DiagMon j).1 l : Fin 3) : ℕ) = if l = j then 2 else 0 := by
    simp only [deg2DiagMon]; split_ifs <;> rfl
  simp_rw [ht]; simp

private lemma deg_deg2OffMon {n : ℕ} {j k : Fin n} (hjk : j < k) :
    (∑ l : Fin n, ((deg2OffMon j k hjk).1 l : ℕ)) = 2 := by
  have ht (l : Fin n) :
      (((deg2OffMon j k hjk).1 l : Fin 3) : ℕ) =
        (if l = j then 1 else 0) + (if l = k then 1 else 0) := by
    by_cases h1 : l = j
    · subst h1; simp [deg2OffMon, hjk.ne]
    · by_cases h2 : l = k <;> simp [deg2OffMon, h1, h2, hjk.ne']
  simp_rw [ht, Finset.sum_add_distrib]; simp

private lemma degLeTwoMonomial_cases {n : ℕ} (e : DegLeTwoMonomial n) :
    e = deg0Mon n ∨ (∃ j : Fin n, e = deg1Mon j) ∨ (∃ j : Fin n, e = deg2DiagMon j) ∨
      ∃ j k : Fin n, ∃ h : j < k, e = deg2OffMon j k h := by
  rcases Nat.le_iff_lt_or_eq.mp e.2 with hlt | h2
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : ∑ l : Fin n, (e.1 l : ℕ) < 2) with h0 | h1
    · left
      have hsum0 : (∑ l : Fin n, (e.1 l : ℕ)) = 0 := by omega
      exact Subtype.ext (funext fun l ↦ Fin.ext
        (Finset.sum_eq_zero_iff.mp hsum0 l (Finset.mem_univ l)))
    · right; left
      obtain ⟨j, hj⟩ : ∃ j : Fin n, (e.1 j : ℕ) ≠ 0 := by
        by_contra hn; push Not at hn
        have hs : (∑ l : Fin n, (e.1 l : ℕ)) = 0 := Finset.sum_eq_zero fun l _ ↦ hn l
        omega
      have hj_le := Finset.single_le_sum (f := fun l : Fin n ↦ (e.1 l : ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hj1 : (e.1 j : ℕ) = 1 := by omega
      have hsum_rest : ∑ l ∈ Finset.univ.erase j, (e.1 l : ℕ) = 0 := by
        have := Finset.add_sum_erase Finset.univ (fun l ↦ (e.1 l : ℕ)) (Finset.mem_univ j)
        omega
      refine ⟨j, Subtype.ext (funext fun l ↦ Fin.ext ?_)⟩
      by_cases hlj : l = j
      · subst hlj; simp [deg1Mon, hj1]
      · have hl0 := Finset.sum_eq_zero_iff.mp hsum_rest l
          (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩)
        simp [deg1Mon, hlj, hl0]
  · by_cases hex : ∃ j : Fin n, (e.1 j : ℕ) = 2
    · right; right; left
      obtain ⟨j, hj2⟩ := hex
      have hsum_rest : ∑ l ∈ Finset.univ.erase j, (e.1 l : ℕ) = 0 := by
        have := Finset.add_sum_erase Finset.univ (fun l ↦ (e.1 l : ℕ)) (Finset.mem_univ j)
        omega
      refine ⟨j, Subtype.ext (funext fun l ↦ Fin.ext ?_)⟩
      by_cases hlj : l = j
      · subst hlj; simp [deg2DiagMon, hj2]
      · have hl0 := Finset.sum_eq_zero_iff.mp hsum_rest l
          (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩)
        simp [deg2DiagMon, hlj, hl0]
    · right; right; right; push Not at hex
      have hle1 : ∀ l : Fin n, (e.1 l : ℕ) ≤ 1 := fun l ↦ by
        have := (e.1 l).isLt; have := hex l; omega
      let s : Finset (Fin n) := Finset.univ.filter fun l ↦ (e.1 l : ℕ) = 1
      have hs_card : s.card = 2 := by
        have hsum_s : ∑ l : Fin n, (e.1 l : ℕ) = ∑ l ∈ Finset.univ, if l ∈ s then 1 else 0 :=
          Finset.sum_congr rfl fun l _ ↦ by
            by_cases hl1 : (e.1 l : ℕ) = 1
            · simp [s, hl1]
            · have hl0 : (e.1 l : ℕ) = 0 := by have := hle1 l; omega
              simp [s, hl0]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum_s
        simpa using (h2.symm.trans hsum_s).symm
      obtain ⟨a, b, hab_ne, hs_eq⟩ := Finset.card_eq_two.mp hs_card
      let j := min a b; let k := max a b
      have hjk : j < k := min_lt_max.mpr hab_ne
      have hs_eq' : s = {j, k} := by
        rcases lt_or_gt_of_ne hab_ne with h | h
        · simpa [j, k, min_eq_left h.le, max_eq_right h.le] using hs_eq
        · simpa [j, k, min_eq_right h.le, max_eq_left h.le, Finset.pair_comm] using hs_eq
      have hjk_mem : ∀ l : Fin n, (e.1 l : ℕ) = 1 ↔ l = j ∨ l = k := fun l ↦ by
        have hmem : l ∈ s ↔ l ∈ ({j, k} : Finset (Fin n)) := by rw [hs_eq']
        simpa [s] using hmem
      refine ⟨j, k, hjk, Subtype.ext (funext fun l ↦ Fin.ext ?_)⟩
      by_cases h1 : l = j
      · subst h1; simpa [deg2OffMon] using (hjk_mem j).mpr (Or.inl rfl)
      · by_cases h2 : l = k
        · subst h2; simpa [deg2OffMon, h1] using (hjk_mem k).mpr (Or.inr rfl)
        · have hne1 : (e.1 l : ℕ) ≠ 1 := (hjk_mem l).not.mpr (not_or.mpr ⟨h1, h2⟩)
          have hl0 : (e.1 l : ℕ) = 0 := by have := hle1 l; omega
          simp [deg2OffMon, h1, h2, hl0]

private def degLeTwoFromSum (n : ℕ) :
    Unit ⊕ Fin n ⊕ Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2} → DegLeTwoMonomial n
  | Sum.inl () => deg0Mon n
  | Sum.inr (Sum.inl j) => deg1Mon j
  | Sum.inr (Sum.inr (Sum.inl j)) => deg2DiagMon j
  | Sum.inr (Sum.inr (Sum.inr p)) => deg2OffMon p.1.1 p.1.2 p.2

private lemma degLeTwoFromSum_bijective (n : ℕ) :
    Function.Bijective (degLeTwoFromSum n) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨⟩ | j₁ | j₁ | ⟨⟨j₁, k₁⟩, h1⟩) (⟨⟩ | j₂ | j₂ | ⟨⟨j₂, k₂⟩, h2⟩) h <;>
      simp only [degLeTwoFromSum] at h <;>
      try {
        have hd := congrArg (fun e : DegLeTwoMonomial n ↦ ∑ l : Fin n, (e.1 l : ℕ)) h
        simp [deg_deg0Mon, deg_deg1Mon, deg_deg2DiagMon, deg_deg2OffMon] at hd
      }
    · rfl
    · congr 2
      by_contra hne
      have hj := congrArg (fun e : DegLeTwoMonomial n ↦ (e.1 j₁ : ℕ)) h
      simp [deg1Mon, hne] at hj
    · congr 3
      by_contra hne
      have hj := congrArg (fun e : DegLeTwoMonomial n ↦ (e.1 j₁ : ℕ)) h
      simp [deg2DiagMon, hne] at hj
    · have hj := congrArg (fun e : DegLeTwoMonomial n ↦ (e.1 j₁ : ℕ)) h
      by_cases ha : j₁ = j₂ <;> by_cases hb : j₁ = k₂ <;>
        simp [deg2DiagMon, deg2OffMon, ha, hb] at hj
    · have hj := congrArg (fun e : DegLeTwoMonomial n ↦ (e.1 j₂ : ℕ)) h
      by_cases ha : j₂ = j₁ <;> by_cases hb : j₂ = k₁ <;>
        simp [deg2DiagMon, deg2OffMon, ha, hb] at hj
    · have hmem (j k : Fin n) (hjk : j < k) (l : Fin n) :
          ((deg2OffMon j k hjk).1 l : ℕ) = 1 ↔ l = j ∨ l = k := by
        by_cases hl1 : l = j
        · subst hl1; simp [deg2OffMon]
        · by_cases hl2 : l = k
          · subst hl2; simp [deg2OffMon, hjk.ne']
          · simp [deg2OffMon, hl1, hl2]
      have hp1 : j₁ = j₂ ∨ j₁ = k₂ :=
        (hmem _ _ h2 j₁).mp (by rw [← h]; exact (hmem _ _ h1 j₁).mpr (Or.inl rfl))
      have hp2 : k₁ = j₂ ∨ k₁ = k₂ :=
        (hmem _ _ h2 k₁).mp (by rw [← h]; exact (hmem _ _ h1 k₁).mpr (Or.inr rfl))
      rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
      · exact False.elim (lt_irrefl _ h1)
      · rfl
      · exact False.elim (lt_asymm h1 h2)
      · exact False.elim (lt_irrefl _ h1)
  · intro e
    rcases degLeTwoMonomial_cases e with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩
    · exact ⟨Sum.inl (), rfl⟩
    · exact ⟨Sum.inr (Sum.inl j), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl j)), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨(j, k), hjk⟩)), rfl⟩

private def degLeTwoEquiv (n : ℕ) :
    Unit ⊕ Fin n ⊕ Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2} ≃ DegLeTwoMonomial n :=
  Equiv.ofBijective (degLeTwoFromSum n) (degLeTwoFromSum_bijective n)

private lemma card_lt_pairs :
    ∀ n : ℕ, Fintype.card {p : Fin n × Fin n // p.1 < p.2} = Nat.choose n 2
  | 0 => by simp [Fintype.card_eq_zero]
  | n + 1 => by
    let e : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} ≃
        {p : Fin n × Fin n // p.1 < p.2} ⊕ Fin n :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          have hij' : i.1 < j.1 := Fin.lt_def.mp hij
          have hj' : j.1 < n + 1 := j.isLt
          if hj : j = Fin.last n then Sum.inr ⟨i.1, by
            have hlast : j.1 = n := by simpa using congrArg Fin.val hj
            omega⟩
          else Sum.inl ⟨(⟨i.1, by omega⟩,
            ⟨j.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj') (fun h ↦ hj (Fin.ext h))⟩), hij'⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
          | Sum.inr i => ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          by_cases hj : j = Fin.last n
          · subst hj; simp
          · simp [hj]
        right_inv := by
          rintro (⟨⟨i, j⟩, hij⟩ | i)
          · simp [(Fin.castSucc_lt_last j).ne]
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sum, card_lt_pairs n, Fintype.card_fin]
    have hch : Nat.choose (n + 1) 2 = Nat.choose n 1 + Nat.choose n 2 :=
      Nat.choose_succ_succ n 1
    rw [Nat.choose_one_right] at hch
    omega

/-- The number of monomials of degree `≤ 2` in `n` variables is `Nat.choose (n + 2) 2`. -/
theorem card_degLeTwoMonomial (n : ℕ) :
    Fintype.card (DegLeTwoMonomial n) = Nat.choose (n + 2) 2 := by
  rw [← Fintype.card_congr (degLeTwoEquiv n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, card_lt_pairs n]
  have h1 : Nat.choose (n + 2) 2 = Nat.choose (n + 1) 1 + Nat.choose (n + 1) 2 :=
    Nat.choose_succ_succ (n + 1) 1
  have h2 : Nat.choose (n + 1) 2 = Nat.choose n 1 + Nat.choose n 2 :=
    Nat.choose_succ_succ n 1
  rw [Nat.choose_one_right] at h1 h2
  omega

private lemma sum_degLeTwoMonomial {n : ℕ} (g : DegLeTwoMonomial n → ℝ) :
    ∑ e : DegLeTwoMonomial n, g e =
      g (deg0Mon n) + (∑ j : Fin n, g (deg1Mon j)) + (∑ j : Fin n, g (deg2DiagMon j)) +
        ∑ p : {p : Fin n × Fin n // p.1 < p.2}, g (deg2OffMon p.1.1 p.1.2 p.2) := by
  rw [← Fintype.sum_equiv (degLeTwoEquiv n) _ g (fun _ ↦ rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, degLeTwoEquiv, Equiv.coe_ofBijective,
    degLeTwoFromSum]
  ring

private def degLeTwoToFinsupp {n : ℕ} (e : DegLeTwoMonomial n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ (e.1 j : ℕ))

private lemma degLeTwoToFinsupp_apply {n : ℕ} (e : DegLeTwoMonomial n) (j : Fin n) :
    degLeTwoToFinsupp e j = (e.1 j : ℕ) := by
  change Finsupp.equivFunOnFinite
    (Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ (e.1 j : ℕ))) j = (e.1 j : ℕ)
  rw [Finsupp.equivFunOnFinite.apply_symm_apply]

private lemma degLeTwoToFinsupp_injective {n : ℕ} :
    Function.Injective (degLeTwoToFinsupp (n := n)) := by
  intro e₁ e₂ h
  ext j
  simpa [degLeTwoToFinsupp_apply] using congrArg (fun f : Fin n →₀ ℕ ↦ f j) h

private lemma evalPoint_monomial_degLeTwo {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (e : DegLeTwoMonomial n) :
    evalPoint x (MvPolynomial.monomial (degLeTwoToFinsupp e) (1 : ℝ)) =
      evalDegLeTwoMonomial e x := by
  rw [evalPoint_def, evalDegLeTwoMonomial_def, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [degLeTwoToFinsupp_apply]

private def coeffVecOfPoly {n : ℕ} (q : MvPolynomial (Fin n) ℝ) : DegLeTwoMonomial n → ℝ :=
  fun e ↦ q.coeff (degLeTwoToFinsupp e)

private def polyOfCoeffVec {n : ℕ} (v : DegLeTwoMonomial n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ e : DegLeTwoMonomial n, MvPolynomial.monomial (degLeTwoToFinsupp e) (v e)

private lemma polyOfCoeffVec_coeffVecOfPoly {n : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : q.totalDegree ≤ 2) :
    polyOfCoeffVec (coeffVecOfPoly q) = q := by
  ext d
  simp only [polyOfCoeffVec, coeffVecOfPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hdeg : (∑ j : Fin n, d j) ≤ 2
  · have hlt3 : ∀ j : Fin n, d j < 3 := fun j ↦ by
      have hle := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
      omega
    let e : DegLeTwoMonomial n := ⟨fun j ↦ ⟨d j, hlt3 j⟩, hdeg⟩
    have he : degLeTwoToFinsupp e = d := by ext j; simp [degLeTwoToFinsupp_apply, e]
    rw [Finset.sum_eq_single e]
    · simp [he]
    · intro e' _ he'
      have hne : degLeTwoToFinsupp e' ≠ d :=
        fun hd ↦ he' (degLeTwoToFinsupp_injective (hd.trans he.symm))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ e)).elim
  · have hq0 : q.coeff d = 0 := by
      refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
      have hsum : d.sum (fun _ k ↦ k) = ∑ j : Fin n, d j :=
        Finsupp.sum_fintype d (fun _ k ↦ k) (fun _ ↦ rfl)
      change q.totalDegree < d.sum (fun _ k ↦ k)
      omega
    rw [hq0]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with he
    · exfalso; apply hdeg
      have hsum : ∑ j : Fin n, d j = ∑ j : Fin n, (e.1 j : ℕ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← he, degLeTwoToFinsupp_apply]
      rw [hsum]; exact e.2
    · rfl

private lemma polyOfCoeffVec_smul {n : ℕ} (c : ℝ) (v : DegLeTwoMonomial n → ℝ) :
    polyOfCoeffVec (c • v) = MvPolynomial.C c * polyOfCoeffVec v := by
  simp only [polyOfCoeffVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [MvPolynomial.C_mul_monomial]

private lemma evalPoint_polyOfCoeffVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (v : DegLeTwoMonomial n → ℝ) :
    evalPoint x (polyOfCoeffVec v) = ∑ e : DegLeTwoMonomial n, evalDegLeTwoMonomial e x * v e := by
  simp only [polyOfCoeffVec, evalPoint_def, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [mul_comm]
  congr 1
  have he := evalPoint_monomial_degLeTwo x e
  rwa [evalPoint_def, MvPolynomial.eval_monomial, one_mul] at he

private lemma monomialEvalMatrix_mulVec_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (v : DegLeTwoMonomial n → ℝ) (i : Fin m) :
    (monomialEvalMatrix a).mulVec v i = evalPoint (a i) (polyOfCoeffVec v) := by
  rw [Matrix.mulVec, dotProduct, evalPoint_polyOfCoeffVec]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [monomialEvalMatrix_apply]

private lemma mem_ker_monomialEvalMatrix_iff {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (v : DegLeTwoMonomial n → ℝ) :
    v ∈ LinearMap.ker (monomialEvalMatrix a).mulVecLin ↔
      ∀ i : Fin m, evalPoint (a i) (polyOfCoeffVec v) = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  exact forall_congr' fun i ↦ by rw [monomialEvalMatrix_mulVec_apply, Pi.zero_apply]

private lemma rank_add_finrank_ker_monomialEvalMatrix {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    (monomialEvalMatrix a).rank +
        Module.finrank ℝ (LinearMap.ker (monomialEvalMatrix a).mulVecLin) =
      Fintype.card (DegLeTwoMonomial n) := by
  simpa [Matrix.rank, Module.finrank_pi] using
    LinearMap.finrank_range_add_finrank_ker (monomialEvalMatrix a).mulVecLin

private lemma coeffVecOfPoly_ne_zero {n : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : q.totalDegree = 2) : coeffVecOfPoly q ≠ 0 := fun h0 ↦ by
  have hne : q ≠ 0 := fun h ↦ by rw [h, MvPolynomial.totalDegree_zero] at hq; omega
  apply hne
  rw [← polyOfCoeffVec_coeffVecOfPoly (by omega : q.totalDegree ≤ 2), h0]
  simp [polyOfCoeffVec]

private lemma mem_pointSet_of_sheet {n : ℕ} {Q : FocusQuadric n}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSQ : Q.IsSheet S)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ S) : p ∈ Q.pointSet := by
  induction Q using FocusQuadric.ind with
  | h F u α hnc =>
    rw [FocusQuadric.isSheet_mk] at hSQ
    rw [FocusQuadric.pointSet_mk, focusQuadricSet_eq_union_sheets]
    rcases hSQ.2 with rfl | rfl <;> [exact Or.inl hp; exact Or.inr hp]

private lemma poly_eq_zero_of_rank_of_eval {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hrk : (monomialEvalMatrix a).rank = Nat.choose (n + 2) 2)
    {q : MvPolynomial (Fin n) ℝ} (hq : q.totalDegree ≤ 2)
    (hvan : ∀ i : Fin m, evalPoint (a i) q = 0) : q = 0 := by
  have hnull := rank_add_finrank_ker_monomialEvalMatrix a
  rw [hrk, card_degLeTwoMonomial] at hnull
  have hker : LinearMap.ker (monomialEvalMatrix a).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hv : coeffVecOfPoly q ∈ LinearMap.ker (monomialEvalMatrix a).mulVecLin := by
    rw [mem_ker_monomialEvalMatrix_iff, polyOfCoeffVec_coeffVecOfPoly hq]; exact hvan
  rw [hker, Submodule.mem_bot] at hv
  rw [← polyOfCoeffVec_coeffVecOfPoly hq, hv]; simp [polyOfCoeffVec]

private lemma not_mem_affineHyperplane_of_monomialEvalMatrix_rank {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hrk : (monomialEvalMatrix a).rank = Nat.choose (n + 2) 2) :
    ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H := by
  rintro ⟨H, hH, haH⟩
  rw [isAffineHyperplane_iff] at hH
  obtain ⟨⟨p₀, hp₀⟩, hdim⟩ := hH
  have hsum : Module.finrank ℝ H.direction + Module.finrank ℝ H.directionᗮ = n := by
    simpa [finrank_euclideanSpace_fin] using H.direction.finrank_add_finrank_orthogonal
  have hpos : 0 < Module.finrank ℝ H.directionᗮ := by omega
  have hne : H.directionᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  obtain ⟨u, hu_orth, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let q : MvPolynomial (Fin n) ℝ :=
    (∑ j : Fin n, MvPolynomial.C (u j) * MvPolynomial.X j) - MvPolynomial.C ⟪u, p₀⟫
  have hq_deg : q.totalDegree ≤ 2 :=
    ((MvPolynomial.totalDegree_sub _ _).trans
      (max_le (linearForm_deg_le_one u) (by simp))).trans (by omega)
  have hq_ne : q ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, u j₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hu0 (by ext j; exact hnone j)
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff (Finsupp.single j₀ 1)) h0
    have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single j₀ 1 := fun h ↦ by
      have := congrArg (fun f : Fin n →₀ ℕ ↦ f j₀) h; simp at this
    simp only [q, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X, MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim),
      sub_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hsum_j :
        ∑ j : Fin n, u j * (if Finsupp.single j 1 = Finsupp.single j₀ 1 then (1 : ℝ) else 0) =
          u j₀ := by
      rw [Finset.sum_eq_single j₀ (fun j _ hjj ↦ by
        simp [show Finsupp.single j 1 ≠ Finsupp.single j₀ 1 from
          fun h ↦ hjj ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h)])
        (fun h ↦ (h (Finset.mem_univ j₀)).elim)]; simp
    rw [hsum_j] at hc; exact hj₀ hc
  have hq_van : ∀ i : Fin m, evalPoint (a i) q = 0 := fun i ↦ by
    have horth : ⟪u, a i - p₀⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal H.direction u).mp hu_orth (a i - p₀)
        (H.vsub_mem_direction (haH i) hp₀)
    rw [inner_sub_right, sub_eq_zero] at horth
    have hinner : ⟪u, a i⟫ = ∑ j : Fin n, u j * a i j := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
    simp only [q, evalPoint_def, map_sub, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, ← hinner, horth, sub_self]
  exact hq_ne (poly_eq_zero_of_rank_of_eval hrk hq_deg hq_van)

private lemma testConfig_monomialEvalMatrix_rank {m n : ℕ} (hm : Nat.choose (n + 2) 2 ≤ m) :
    let k := Nat.choose (n + 2) 2
    let eMon : Fin k ≃ DegLeTwoMonomial n :=
      (Fintype.equivFinOfCardEq (card_degLeTwoMonomial n)).symm
    let a₀ : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      if hi : i.1 < k then WithLp.toLp 2 (fun j : Fin n ↦ ((eMon ⟨i.1, hi⟩).1 j : ℝ)) else 0
    (Matrix.of fun (r : Fin k) (c : Fin k) ↦
      evalDegLeTwoMonomial (eMon c) (a₀ (Fin.castLE hm r))).det ≠ 0 := by
  intro k eMon a₀
  let M₀ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun (r : Fin k) (c : Fin k) ↦ evalDegLeTwoMonomial (eMon c) (a₀ (Fin.castLE hm r))
  have hinj : Function.Injective M₀.mulVec := by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro w hw
    let v : DegLeTwoMonomial n → ℝ := fun e ↦ w (eMon.symm e)
    let pt (e : DegLeTwoMonomial n) : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun j : Fin n ↦ (e.1 j : ℝ))
    have heval_pt (e₀ e : DegLeTwoMonomial n) :
        evalDegLeTwoMonomial e (pt e₀) = ∏ j : Fin n, ((e₀.1 j : ℝ)) ^ (e.1 j : ℕ) := by
      rw [evalDegLeTwoMonomial_def]
    have hsum_v (e₀ : DegLeTwoMonomial n) :
        ∑ e : DegLeTwoMonomial n, evalDegLeTwoMonomial e (pt e₀) * v e = 0 := by
      let r : Fin k := eMon.symm e₀
      have hr : a₀ (Fin.castLE hm r) = pt e₀ := by
        dsimp only [a₀]
        split_ifs with hi
        · have heq : (⟨(Fin.castLE hm r : Fin m).1, hi⟩ : Fin k) = r := Fin.ext rfl
          rw [heq]; dsimp only [r, pt]; rw [eMon.apply_symm_apply]
        · exact False.elim (hi r.isLt)
      have hmul := congr_fun hw r
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hmul
      rw [← Fintype.sum_equiv eMon (fun c ↦ M₀ r c * w c)
        (fun e ↦ evalDegLeTwoMonomial e (pt e₀) * v e)
        (fun c ↦ by dsimp only [M₀, v]; rw [Matrix.of_apply, hr, eMon.symm_apply_apply])]
      exact hmul
    have hdeg0_eval (e₀ : DegLeTwoMonomial n) : evalDegLeTwoMonomial (deg0Mon n) (pt e₀) = 1 := by
      rw [heval_pt]; simp [deg0Mon]
    have hdeg1_eval (e₀ : DegLeTwoMonomial n) (j : Fin n) :
        evalDegLeTwoMonomial (deg1Mon j) (pt e₀) = (e₀.1 j : ℝ) := by
      rw [heval_pt, Finset.prod_eq_single j (fun l _ hlj ↦ by simp [deg1Mon, hlj])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp [deg1Mon]
    have hdeg2d_eval (e₀ : DegLeTwoMonomial n) (j : Fin n) :
        evalDegLeTwoMonomial (deg2DiagMon j) (pt e₀) = (e₀.1 j : ℝ) ^ 2 := by
      rw [heval_pt, Finset.prod_eq_single j (fun l _ hlj ↦ by simp [deg2DiagMon, hlj])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp [deg2DiagMon]
    have hdeg2o_eval (e₀ : DegLeTwoMonomial n) {j k' : Fin n} (hjk : j < k') :
        evalDegLeTwoMonomial (deg2OffMon j k' hjk) (pt e₀) = (e₀.1 j : ℝ) * (e₀.1 k' : ℝ) := by
      rw [heval_pt]
      have hterm (l : Fin n) :
          ((e₀.1 l : ℝ)) ^ ((deg2OffMon j k' hjk).1 l : ℕ) =
            (if l = j then (e₀.1 j : ℝ) else 1) * (if l = k' then (e₀.1 k' : ℝ) else 1) := by
        by_cases h1 : l = j
        · subst h1; simp [deg2OffMon, hjk.ne]
        · by_cases h2 : l = k' <;> simp [deg2OffMon, h1, h2, hjk.ne']
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
    have hsplit (e₀ : DegLeTwoMonomial n) :
        v (deg0Mon n) + (∑ j : Fin n, (e₀.1 j : ℝ) * v (deg1Mon j)) +
          (∑ j : Fin n, (e₀.1 j : ℝ) ^ 2 * v (deg2DiagMon j)) +
          ∑ p : {p : Fin n × Fin n // p.1 < p.2},
            ((e₀.1 p.1.1 : ℝ) * (e₀.1 p.1.2 : ℝ)) * v (deg2OffMon p.1.1 p.1.2 p.2) = 0 := by
      have h := hsum_v e₀
      rw [sum_degLeTwoMonomial (fun e ↦ evalDegLeTwoMonomial e (pt e₀) * v e)] at h
      simpa only [hdeg0_eval, one_mul, hdeg1_eval, hdeg2d_eval, hdeg2o_eval] using h
    have h0 : v (deg0Mon n) = 0 := by simpa [deg0Mon] using hsplit (deg0Mon n)
    have h12 (j : Fin n) : v (deg1Mon j) = 0 ∧ v (deg2DiagMon j) = 0 := by
      have hp1 := hsplit (deg1Mon j); have hp2 := hsplit (deg2DiagMon j)
      have hzp (p : ℕ) (hp : p ≠ 0) (a : Fin n → ℝ) (e₀ : DegLeTwoMonomial n)
          (hsup : ∀ l, l ≠ j → (e₀.1 l : ℝ) = 0) :
          ∑ l : Fin n, (e₀.1 l : ℝ) ^ p * a l = (e₀.1 j : ℝ) ^ p * a j :=
        Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hsup l hlj, hp])
          (fun h ↦ (h (Finset.mem_univ j)).elim)
      have hz1 (a : Fin n → ℝ) (e₀ : DegLeTwoMonomial n) (hsup : ∀ l, l ≠ j → (e₀.1 l : ℝ) = 0) :
          ∑ l : Fin n, (e₀.1 l : ℝ) * a l = (e₀.1 j : ℝ) * a j := by
        simpa only [pow_one] using hzp 1 one_ne_zero a e₀ hsup
      have hzo (e₀ : DegLeTwoMonomial n) (hsup : ∀ l, l ≠ j → (e₀.1 l : ℝ) = 0) :
          ∑ p : {p : Fin n × Fin n // p.1 < p.2},
            ((e₀.1 p.1.1 : ℝ) * (e₀.1 p.1.2 : ℝ)) * v (deg2OffMon p.1.1 p.1.2 p.2) = 0 :=
        Finset.sum_eq_zero fun ⟨⟨j', k'⟩, hjk⟩ _ ↦ by
          by_cases hj' : j' = j <;> [subst hj'; skip] <;>
            simp [hsup _ (by first | exact hjk.ne' | exact ‹_›)]
      have hs1 : ∀ l, l ≠ j → ((deg1Mon j).1 l : ℝ) = 0 := fun l hlj ↦ by simp [deg1Mon, hlj]
      have hs2 : ∀ l, l ≠ j → ((deg2DiagMon j).1 l : ℝ) = 0 := fun l hlj ↦ by
        simp [deg2DiagMon, hlj]
      have hv1 : ((deg1Mon j).1 j : ℝ) = 1 := by simp [deg1Mon]
      have hv2 : ((deg2DiagMon j).1 j : ℝ) = 2 := by simp [deg2DiagMon]
      rw [h0, zero_add, hz1 _ _ hs1, hzp 2 two_ne_zero _ _ hs1, hzo _ hs1, add_zero, hv1,
        one_mul, one_pow, one_mul] at hp1
      rw [h0, zero_add, hz1 _ _ hs2, hzp 2 two_ne_zero _ _ hs2, hzo _ hs2, add_zero, hv2] at hp2
      norm_num at hp2; exact ⟨by linarith, by linarith⟩
    have h2off (j₁ j₂ : Fin n) (hjk : j₁ < j₂) : v (deg2OffMon j₁ j₂ hjk) = 0 := by
      have hp := hsplit (deg2OffMon j₁ j₂ hjk)
      have hz1 : ∑ l : Fin n, ((deg2OffMon j₁ j₂ hjk).1 l : ℝ) * v (deg1Mon l) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [(h12 l).1, mul_zero]
      have hz2 : ∑ l : Fin n, ((deg2OffMon j₁ j₂ hjk).1 l : ℝ) ^ 2 * v (deg2DiagMon l) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [(h12 l).2, mul_zero]
      rw [h0, hz1, hz2, add_zero, add_zero, zero_add] at hp
      let hp0 : {p : Fin n × Fin n // p.1 < p.2} := ⟨(j₁, j₂), hjk⟩
      rw [Finset.sum_eq_single hp0] at hp
      · have h1_val : ((deg2OffMon j₁ j₂ hjk).1 j₁ : ℝ) = 1 := by simp [deg2OffMon]
        have h2_val : ((deg2OffMon j₁ j₂ hjk).1 j₂ : ℝ) = 1 := by simp [deg2OffMon, hjk.ne']
        dsimp only [hp0] at hp; rw [h1_val, h2_val, one_mul, one_mul] at hp; exact hp
      · rintro ⟨⟨j', k'⟩, hjk'⟩ _ hne
        by_cases hj' : j' = j₁ ∨ j' = j₂
        · by_cases hk' : k' = j₁ ∨ k' = j₂
          · exfalso
            rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl <;>
              first | exact lt_irrefl _ hjk' | exact hne rfl | exact lt_asymm hjk hjk'
          · push Not at hk'; simp [deg2OffMon, hk'.1, hk'.2]
        · push Not at hj'; simp [deg2OffMon, hj'.1, hj'.2]
      · intro h; exact (h (Finset.mem_univ hp0)).elim
    have hv0 : ∀ e : DegLeTwoMonomial n, v e = 0 := fun e ↦ by
      rcases degLeTwoMonomial_cases e with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k', hjk', rfl⟩
      · exact h0
      · exact (h12 j).1
      · exact (h12 j).2
      · exact h2off j k' hjk'
    ext r; simpa [v] using hv0 (eMon r)
  exact ((Matrix.isUnit_iff_isUnit_det M₀).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

private def monomialMinorPoly {m n : ℕ} (k : ℕ)
    (eMon : Fin k ≃ DegLeTwoMonomial n) (f : Fin k ↪ Fin m) :
    MvPolynomial (Fin m × Fin n) ℝ :=
  (Matrix.of fun (r : Fin k) (c : Fin k) ↦
    ∏ j : Fin n, MvPolynomial.X (f r, j) ^ ((eMon c).1 j : ℕ)).det

private lemma evalConfig_monomialMinorPoly {m n k : ℕ}
    (eMon : Fin k ≃ DegLeTwoMonomial n) (f : Fin k ↪ Fin m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    evalConfig a (monomialMinorPoly k eMon f) =
      (Matrix.of fun (r : Fin k) (c : Fin k) ↦ evalDegLeTwoMonomial (eMon c) (a (f r))).det := by
  rw [evalConfig_def, monomialMinorPoly, RingHom.map_det]
  congr 1; ext r c
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    evalDegLeTwoMonomial_def, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

private lemma monomialEvalMatrix_rank_eq_iff_exists_minor {m n : ℕ}
    (eMon : Fin (Nat.choose (n + 2) 2) ≃ DegLeTwoMonomial n)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    (monomialEvalMatrix a).rank = Nat.choose (n + 2) 2 ↔
      ∃ f : Fin (Nat.choose (n + 2) 2) ↪ Fin m,
        evalConfig a (monomialMinorPoly (Nat.choose (n + 2) 2) eMon f) ≠ 0 := by
  let k := Nat.choose (n + 2) 2
  constructor
  · intro hrk
    obtain ⟨κ, b, hb_inj, hb_span, hb_li⟩ :=
      exists_linearIndependent' ℝ (monomialEvalMatrix a).row
    have : Finite κ := Finite.of_injective b hb_inj
    have : Fintype κ := Fintype.ofFinite κ
    have hcard_κ : Fintype.card κ = k := by
      have h1 := finrank_span_eq_card hb_li
      rw [hb_span, ← Matrix.rank_eq_finrank_span_row, hrk] at h1
      exact h1.symm
    let eκ : κ ≃ Fin k := Fintype.equivFinOfCardEq hcard_κ
    let f : Fin k ↪ Fin m := ⟨b ∘ eκ.symm, hb_inj.comp eκ.symm.injective⟩
    refine ⟨f, ?_⟩
    rw [evalConfig_monomialMinorPoly]
    let Mf : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun (r : Fin k) (c : Fin k) ↦ evalDegLeTwoMonomial (eMon c) (a (f r))
    have hMf_li : LinearIndependent ℝ Mf.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hli_f : LinearIndependent ℝ ((monomialEvalMatrix a).row ∘ f) := by
        simpa [Function.comp_def, f] using hb_li.comp eκ.symm eκ.symm.injective
      have hsum : ∑ r : Fin k, c r • ((monomialEvalMatrix a).row (f r)) = 0 := by
        ext e
        have he := congr_fun hc (eMon.symm e)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Mf,
          Matrix.of_apply, Equiv.apply_symm_apply, monomialEvalMatrix_apply, Pi.zero_apply] at he ⊢
        exact he
      exact (Fintype.linearIndependent_iff.mp hli_f) c hsum
    have hinj : Function.Injective (Matrix.transpose Mf).mulVec := by
      rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
      intro c hc
      have hsum : ∑ r : Fin k, c r • Mf.row r = 0 := by
        ext col
        have h := congr_fun hc col
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h
      exact funext ((Fintype.linearIndependent_iff.mp hMf_li) c hsum)
    have hdet : (Matrix.transpose Mf).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (Matrix.transpose Mf)).mp
        (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
    rwa [Matrix.det_transpose] at hdet
  · rintro ⟨f, hdet⟩
    rw [evalConfig_monomialMinorPoly] at hdet
    let Mf : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun (r : Fin k) (c : Fin k) ↦ evalDegLeTwoMonomial (eMon c) (a (f r))
    have hinj : Function.Injective Mf.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det Mf).mpr (Ne.isUnit hdet))
    have hker : LinearMap.ker (monomialEvalMatrix a).mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hM : Mf.mulVec (v ∘ eMon) = 0 := by
        ext r
        have hr := congr_fun hv (f r)
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr ⊢
        simp_rw [monomialEvalMatrix_apply] at hr
        rw [Fintype.sum_equiv eMon.symm
          (fun e ↦ evalDegLeTwoMonomial e (a (f r)) * v e)
          (fun c ↦ Mf r c * (v ∘ eMon) c)
          (fun e ↦ by simp [Mf])] at hr
        exact hr
      have hv0 : v ∘ eMon = 0 := hinj (hM.trans (Matrix.mulVec_zero Mf).symm)
      ext e
      simpa using congr_fun hv0 (eMon.symm e)
    have hnull := rank_add_finrank_ker_monomialEvalMatrix a
    rw [hker, finrank_bot, add_zero, card_degLeTwoMonomial] at hnull
    exact hnull

/-- Theorem 6.3: if `m ≥ Nat.choose (n + 2) 2` (`n ≥ 2`) and `monomialEvalMatrix a`
has full column rank `Nat.choose (n + 2) 2`, then the `a_i` are not contained in any affine
hyperplane, `matrixA a (setupTimes a x t)` has rank `n + 2` for every `x ∈ ℝ^n` and `t ∈ ℝ`, and
`(t, x)` is the unique solution of both  and . Moreover, the
set of such full-rank configurations is both dense and open in `(ℝ^n)^m`. -/
theorem theorem_tM10 {m n : ℕ} (hn : 2 ≤ n) (hm : Nat.choose (n + 2) 2 ≤ m) :
    (∀ a : Fin m → EuclideanSpace ℝ (Fin n),
      (monomialEvalMatrix a).rank = Nat.choose (n + 2) 2 →
        (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
          (matrixA a (setupTimes a x t)).rank = n + 2 ∧
          fullRankSolution a (setupTimes a x t) = (t, x) ∧
          {sol | IsAbsoluteSolution a (setupTimes a x t) sol} = {(t, x)} ∧
          {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)}) ∧
    Dense {a : Fin m → EuclideanSpace ℝ (Fin n) |
      (monomialEvalMatrix a).rank = Nat.choose (n + 2) 2} ∧
    IsOpen {a : Fin m → EuclideanSpace ℝ (Fin n) |
      (monomialEvalMatrix a).rank = Nat.choose (n + 2) 2} := by
  let k := Nat.choose (n + 2) 2
  let eMon : Fin k ≃ DegLeTwoMonomial n :=
    (Fintype.equivFinOfCardEq (card_degLeTwoMonomial n)).symm
  refine ⟨?_, ?_, ?_⟩
  · intro a hrk
    have hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H :=
      not_mem_affineHyperplane_of_monomialEvalMatrix_rank hrk
    refine ⟨hnh, fun x t ↦ ?_⟩
    have hA : (matrixA a (setupTimes a x t)).rank = n + 2 := by
      by_contra hne
      have hlt : (matrixA a (setupTimes a x t)).rank < n + 2 :=
        lt_of_le_of_ne (rank_matrixA_le a (setupTimes a x t)) hne
      obtain ⟨Q, _, S, hSQ, haS⟩ := (theorem_tUnique_partA hn hnh x t).mp hlt
      obtain ⟨q, hq_deg, hQ_eq⟩ := Q.isAlgebraicQuadric
      have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, MvPolynomial.totalDegree_zero] at hq_deg; omega
      exact hq_ne (poly_eq_zero_of_rank_of_eval hrk (by omega) fun i ↦ by
        have hi := mem_pointSet_of_sheet hSQ (haS i); rwa [hQ_eq, Set.mem_ofPred_eq] at hi)
    exact ⟨hA, theorem_tLateration_partA x t hA⟩
  · let f₀ : Fin k ↪ Fin m := Fin.castLEEmb hm
    let p₀ : MvPolynomial (Fin m × Fin n) ℝ := monomialMinorPoly k eMon f₀
    let a₀ : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      if hi : i.1 < k then WithLp.toLp 2 (fun j : Fin n ↦ ((eMon ⟨i.1, hi⟩).1 j : ℝ)) else 0
    have hp₀_eval : evalConfig a₀ p₀ ≠ 0 := by
      rw [evalConfig_monomialMinorPoly]; exact testConfig_monomialEvalMatrix_rank hm
    have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ hp₀_eval (by rw [h0, evalConfig_def, map_zero])
    have hsub : {a : Fin m → EuclideanSpace ℝ (Fin n) | evalConfig a p₀ ≠ 0} ⊆
        {a : Fin m → EuclideanSpace ℝ (Fin n) | (monomialEvalMatrix a).rank = k} :=
      fun a ha ↦ (monomialEvalMatrix_rank_eq_iff_exists_minor eMon a).mpr ⟨f₀, ha⟩
    exact (dense_evalConfig_ne_zero hp₀_ne).mono hsub
  · have heq :
        {a : Fin m → EuclideanSpace ℝ (Fin n) | (monomialEvalMatrix a).rank = k} =
          ⋃ f : Fin k ↪ Fin m,
            {a : Fin m → EuclideanSpace ℝ (Fin n) |
              evalConfig a (monomialMinorPoly k eMon f) ≠ 0} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact monomialEvalMatrix_rank_eq_iff_exists_minor eMon a
    rw [heq]
    exact isOpen_iUnion fun f ↦ isOpen_evalConfig_ne_zero (monomialMinorPoly k eMon f)

/-! ### Spheres, hyperboloids, and Theorem 6.4 -/

/-- For `n ≥ 2`, every Euclidean sphere `Metric.sphere c r` in `ℝ^n` is an algebraic quadric. -/
theorem sphere_isAlgebraicQuadric {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsAlgebraicQuadric (Metric.sphere c r) := by
  rw [isAlgebraicQuadric_iff]
  by_cases hr : 0 ≤ r
  · refine ⟨focusQuadricPoly c 0 r, focusQuadricPoly_totalDegree hn c 0 r, ?_⟩
    rw [focusQuadricPoly_zero_locus, focusQuadricSet_zero, abs_of_nonneg hr]
  · let q : MvPolynomial (Fin n) ℝ :=
      (∑ j : Fin n, (MvPolynomial.X j - MvPolynomial.C (c j)) ^ 2) + 1
    have hq_eq : q = focusQuadricPoly c 0 0 + 1 := by simp [q, focusQuadricPoly_def]
    have hq_deg : q.totalDegree = 2 := by
      have hle : q.totalDegree ≤ 2 := by
        rw [hq_eq]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (focusQuadricPoly_totalDegree hn c 0 0).le (by simp))
      refine le_antisymm hle ?_
      let i₀ : Fin n := ⟨0, by omega⟩
      have hc2 : q.coeff (Finsupp.single i₀ 2) = 1 := by
        have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i₀ 2 := fun h ↦ by
          have := congrArg (fun d : Fin n →₀ ℕ ↦ d i₀) h; simp at this
        rw [hq_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          focusQuadricPoly_coeff_single_two, PiLp.zero_apply, zero_pow two_ne_zero, sub_zero,
          MvPolynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim), add_zero]
      have hmem : Finsupp.single i₀ 2 ∈ q.support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hc2]; exact one_ne_zero)
      simpa [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem
    refine ⟨q, hq_deg, ?_⟩
    ext P
    simp only [Metric.mem_sphere, Set.mem_ofPred_eq, q, evalPoint_def, map_add, map_sum,
      map_pow, map_sub, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have hnorm : ‖P - c‖ ^ 2 = ∑ j : Fin n, (P j - c j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [← hnorm, dist_eq_norm]
    exact ⟨fun h ↦ by linarith [norm_nonneg (P - c)], fun h ↦ by nlinarith [sq_nonneg ‖P - c‖]⟩

/-- For `n ≥ 2` and `0 < r`, a sphere `Metric.sphere c r` is never a hyperboloid with a focus. -/
theorem sphere_not_isHyperboloidWithFocusSet {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ¬ IsHyperboloidWithFocusSet (Metric.sphere c r) := by
  rw [isHyperboloidWithFocusSet_iff]
  rintro ⟨Q, hhyp, hQ_eq⟩
  induction Q using FocusQuadric.ind with
  | h F u α hnc =>
    simp only [FocusQuadric.isHyperboloidOfRevolution_iff, FocusQuadric.eccentricity_mk,
      FocusQuadric.semilatusRectum_mk, FocusQuadric.pointSet_mk] at hhyp hQ_eq
    have he_gt : 1 < ‖u‖ := hhyp.1
    obtain ⟨uTilde, huT, hu⟩ := exists_unit_smul (by omega : 1 ≤ n) u
    obtain ⟨v, hv, huv⟩ := exists_unit_orthogonal hn huT
    let e := ‖u‖; let l := ⟪u, F⟫ - α
    have he1 : 0 < e - 1 := by linarith
    let s : ℝ := max ((|l| + 1) / (e - 1)) (‖F - c‖ + r) + 1
    have hs1 : (|l| + 1) / (e - 1) < s := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hs2 : ‖F - c‖ + r < s := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hs_pos : 0 < s := by linarith [norm_nonneg (F - c)]
    have hmul1 : |l| + 1 < (e - 1) * s := by rw [div_lt_iff₀ he1] at hs1; linarith
    have hdiff_pos : 0 < (e * s + l) ^ 2 - s ^ 2 := by
      rw [show (e * s + l) ^ 2 - s ^ 2 = ((e - 1) * s + l) * ((e + 1) * s + l) by ring]
      exact mul_pos (by linarith [neg_abs_le l]) (by linarith [neg_abs_le l, hs_pos])
    let y : ℝ := Real.sqrt ((e * s + l) ^ 2 - s ^ 2)
    have hy2 : y ^ 2 = (e * s + l) ^ 2 - s ^ 2 := Real.sq_sqrt hdiff_pos.le
    let P : EuclideanSpace ℝ (Fin n) := F + s • uTilde + y • v
    have hPF_sq : ‖P - F‖ ^ 2 = s ^ 2 + y ^ 2 := by
      rw [show P - F = s • uTilde + y • v by simp only [P]; abel, norm_add_sq_real, norm_smul,
        norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, huT, hv, mul_one, mul_one, sq_abs,
        sq_abs, real_inner_smul_left, real_inner_smul_right, huv]
      ring
    have hu_uT : ⟪u, uTilde⟫ = e := by
      conv_lhs => rw [hu]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, huT, one_pow, mul_one]
    have hu_v : ⟪u, v⟫ = 0 := by
      conv_lhs => rw [hu]; rw [real_inner_smul_left, huv, mul_zero]
    have hin : ⟪u, P⟫ - α = e * s + l := by
      simp only [P, l, inner_add_right, real_inner_smul_right, hu_uT, hu_v, mul_zero, add_zero]
      ring
    have hP_mem : P ∈ focusQuadricSet F u α := by
      rw [mem_focusQuadricSet, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, hPF_sq, hin,
        hy2]
      ring
    have hP_sphere : dist P c = r := Metric.mem_sphere.mp (hQ_eq ▸ hP_mem)
    have hs_le : s ≤ ‖P - F‖ :=
      (sq_le_sq₀ hs_pos.le (norm_nonneg _)).mp (by rw [hPF_sq]; linarith [sq_nonneg y])
    have htri : ‖P - F‖ ≤ dist P c + ‖F - c‖ := by
      calc
        ‖P - F‖ = ‖(P - c) + (c - F)‖ := by congr 1; abel
        _ ≤ ‖P - c‖ + ‖c - F‖ := norm_add_le _ _
        _ = dist P c + ‖F - c‖ := by rw [dist_eq_norm, norm_sub_rev c F]
    linarith

/-- Theorem 6.4: if `m ≥ Nat.choose (n + 2) 2 - 1` (`n ≥ 2`), the points `a_i`
do not lie on an affine hyperplane, all `a_i` lie on a common algebraic quadric `Q₀` that is not a
hyperboloid with a focus, and `monomialEvalMatrix a` has rank `Nat.choose (n + 2) 2 - 1`, then
 has the unique solution `(t, x)` for all `x ∈ ℝ^n` and `t ∈ ℝ`. -/
theorem theorem_tM9 {m n : ℕ} (hn : 2 ≤ n) (hm : Nat.choose (n + 2) 2 - 1 ≤ m)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    {Q₀ : Set (EuclideanSpace ℝ (Fin n))} (hQ₀ : IsAlgebraicQuadric Q₀)
    (hnot_hyp : ¬ IsHyperboloidWithFocusSet Q₀) (haQ : ∀ i : Fin m, a i ∈ Q₀)
    (hrank : (monomialEvalMatrix a).rank = Nat.choose (n + 2) 2 - 1) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
      {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} := by
  have hch_pos : 2 ≤ Nat.choose (n + 2) 2 := by
    have := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 2)
    have : Nat.choose 4 2 = 6 := by decide
    omega
  have hm_pos : 0 < m := by omega
  intro x t
  rw [← (theorem_tUnique hn hnh x t).2]
  rintro ⟨Q, hhyp, -, S, hSQ, haS⟩
  obtain ⟨q₀, hq₀_deg, hQ₀_eq⟩ := hQ₀
  obtain ⟨q₁, hq₁_deg, hQ₁_eq⟩ := Q.isAlgebraicQuadric
  let K := LinearMap.ker (monomialEvalMatrix a).mulVecLin
  have hker_dim : Module.finrank ℝ K = 1 := by
    have hnull := rank_add_finrank_ker_monomialEvalMatrix a
    rw [hrank, card_degLeTwoMonomial] at hnull
    change (n + 2).choose 2 - 1 + Module.finrank ℝ K = (n + 2).choose 2 at hnull
    omega
  have hv₀_mem : coeffVecOfPoly q₀ ∈ K := by
    rw [mem_ker_monomialEvalMatrix_iff, polyOfCoeffVec_coeffVecOfPoly (by omega)]
    exact fun i ↦ by have hi := haQ i; rwa [hQ₀_eq, Set.mem_ofPred_eq] at hi
  have hv₁_mem : coeffVecOfPoly q₁ ∈ K := by
    rw [mem_ker_monomialEvalMatrix_iff, polyOfCoeffVec_coeffVecOfPoly (by omega)]
    exact fun i ↦ by
      have hi := mem_pointSet_of_sheet hSQ (haS i)
      rwa [hQ₁_eq, Set.mem_ofPred_eq] at hi
  let v₀ : K := ⟨coeffVecOfPoly q₀, hv₀_mem⟩
  let v₁ : K := ⟨coeffVecOfPoly q₁, hv₁_mem⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ coeffVecOfPoly_ne_zero hq₀_deg (congrArg Subtype.val h0)
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ coeffVecOfPoly_ne_zero hq₁_deg (congrArg Subtype.val h0)
  have hspan_top : (ℝ ∙ v₀) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hker_dim, finrank_span_singleton hv₀_ne])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_top ▸ Submodule.mem_top : v₁ ∈ ℝ ∙ v₀)
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, zero_smul] at hc; exact hv₁_ne hc.symm
  have hq_eq : q₁ = MvPolynomial.C c * q₀ := by
    have hvec_eq : c • coeffVecOfPoly q₀ = coeffVecOfPoly q₁ := congrArg Subtype.val hc
    have h := congrArg polyOfCoeffVec hvec_eq
    rw [polyOfCoeffVec_smul, polyOfCoeffVec_coeffVecOfPoly (by omega : q₀.totalDegree ≤ 2),
      polyOfCoeffVec_coeffVecOfPoly (by omega : q₁.totalDegree ≤ 2)] at h
    exact h.symm
  have hset_eq : Q.pointSet = Q₀ := by
    rw [hQ₁_eq, hQ₀_eq, hq_eq]
    ext y
    simp only [Set.mem_ofPred_eq, evalPoint_def, map_mul, MvPolynomial.eval_C, mul_eq_zero,
      or_iff_right hc_ne]
  exact hnot_hyp ⟨Q, hhyp, hset_eq⟩

/-- Corollary of Theorem 6.4 for satellites on a sphere `Metric.sphere c r`
(`r > 0`). -/
theorem theorem_tM9_sphere {m n : ℕ} (hn : 2 ≤ n) (hm : Nat.choose (n + 2) 2 - 1 ≤ m)
    {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (haS : ∀ i : Fin m, a i ∈ Metric.sphere c r)
    (hrank : (monomialEvalMatrix a).rank = Nat.choose (n + 2) 2 - 1) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
      {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} :=
  theorem_tM9 hn hm hnh (sphere_isAlgebraicQuadric hn c r)
    (sphere_not_isHyperboloidWithFocusSet hn c hr) haS hrank

end

end Papers.arxiv_2310_09261
