module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01782.StronglySymmetricPaths
public import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Resolvent Structure of Strongly Symmetric Graphs

Formalization of Cayley--Hamilton resolvent invariance (`resolventInvPoly`,
`aeval_resolventInvPoly`, `inv_apply_eq_of_dist_eq`, `exists_functions_inv_eq`,
`exists_inv_functions`), the recursive polynomial system `(4.4)`–`(4.9)` (`recurPolyP'`,
`recurPolyP''`, `recurDenomPoly`, `recurNumPoly`, `recurSolEntry`,
`isUnit_det_and_inv_eq_recurSolMatrix`), Section 4 Lemma 4.3 (`\ref{incomplete-lemma2}`), and
the leading-coefficient erratum witness `recurPolyP'_completeGraph_three_witness`
(`arXiv:2312.01782`).

## Main declarations

* `Papers.arxiv_2312_01782.resolventInvPoly`,
  `Papers.arxiv_2312_01782.aeval_resolventInvPoly`,
  `Papers.arxiv_2312_01782.inv_apply_eq_of_dist_eq`,
  `Papers.arxiv_2312_01782.inv_eq_of_isUnit_det`,
  `Papers.arxiv_2312_01782.finite_not_isUnit_det`,
  `Papers.arxiv_2312_01782.exists_functions_inv_eq`,
  `Papers.arxiv_2312_01782.exists_inv_functions`,
  `Papers.arxiv_2312_01782.exists_functions_inv_eq_real`,
  `Papers.arxiv_2312_01782.exists_functions_inv_eq_complex`
* `Papers.arxiv_2312_01782.recurPolyP'`, `Papers.arxiv_2312_01782.recurPolyP''`,
  `Papers.arxiv_2312_01782.natDegree_recurPolyP'`,
  `Papers.arxiv_2312_01782.leadingCoeff_recurPolyP'`,
  `Papers.arxiv_2312_01782.natDegree_recurPolyP''`,
  `Papers.arxiv_2312_01782.leadingCoeff_recurPolyP''`,
  `Papers.arxiv_2312_01782.recurDenomPoly`, `Papers.arxiv_2312_01782.recurNumPoly`,
  `Papers.arxiv_2312_01782.natDegree_recurDenomPoly`,
  `Papers.arxiv_2312_01782.leadingCoeff_recurDenomPoly`,
  `Papers.arxiv_2312_01782.recurDenomPoly_ne_zero`,
  `Papers.arxiv_2312_01782.recurSolEntry`,
  `Papers.arxiv_2312_01782.mul_recurSolMatrix_eq_one`,
  `Papers.arxiv_2312_01782.isUnit_det_and_inv_eq_recurSolMatrix`,
  `Papers.arxiv_2312_01782.recurPolyP'_completeGraph_three_witness`

## Source correspondence (`HafVer-final.tex`)

* Section 4, Lemma `\ref{incomplete-lemma2}` and `\eqref{recur-1}`–`\eqref{leading-coeff}`
  (lines 775–885): `inv_apply_eq_of_dist_eq`, `finite_not_isUnit_det`, `exists_functions_inv_eq`,
  `exists_inv_functions`, `recurPolyP'`, `recurPolyP''`, `recurDenomPoly`, `recurNumPoly`,
  `natDegree_recurPolyP'`, `leadingCoeff_recurPolyP'`, `natDegree_recurPolyP''`,
  `leadingCoeff_recurPolyP''`, `recurSolEntry`, `mul_recurSolMatrix_eq_one`,
  `isUnit_det_and_inv_eq_recurSolMatrix`.

## Formalization Notes

* In `\eqref{leading-coeff}` (`HafVer-final.tex`, line 868), the product in the leading
  coefficient of `p'_\ell(x)` is written with upper limit `k = \ell` instead of `k = \ell - 1`
  (see `recurPolyP'_completeGraph_three_witness` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2312_01782

open Polynomial

section ResolventStructure

variable {V : Type*} [Fintype V]

section CayleyHamiltonResolvent

variable [DecidableEq V]

/-- Polynomial in `G.adjMatrix 𝕜` whose evaluation equals `(x • 1 + y • G.adjMatrix 𝕜)⁻¹`
whenever `IsUnit (x • 1 + y • G.adjMatrix 𝕜).det`. -/
noncomputable def resolventInvPoly (G : SimpleGraph V) [DecidableRel G.Adj]
    {𝕜 : Type*} [Field 𝕜] (x y : 𝕜)
    (hB : IsUnit (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det) : 𝕜[X] :=
  Matrix.cayleyHamiltonInvPoly (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜) hB |>.comp
    (C x + C y * X)

/-- Evaluating `resolventInvPoly G x y hB` at `G.adjMatrix 𝕜` yields
`(x • 1 + y • G.adjMatrix 𝕜)⁻¹`. -/
theorem aeval_resolventInvPoly (G : SimpleGraph V) [DecidableRel G.Adj]
    {𝕜 : Type*} [Field 𝕜] (x y : 𝕜)
    (hB : IsUnit (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det) :
    aeval (G.adjMatrix 𝕜) (resolventInvPoly G x y hB) =
      (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜)⁻¹ := by
  rw [resolventInvPoly, Polynomial.aeval_comp, map_add, map_mul, aeval_C, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul]
  exact Matrix.aeval_cayleyHamiltonInvPoly_eq_inv _ hB

/-- In a strongly symmetric graph `G`, if `B = x • 1 + y • G.adjMatrix 𝕜` has unit determinant,
then `(B⁻¹) i j = (B⁻¹) v w` whenever `G.dist i j = G.dist v w`. -/
theorem inv_apply_eq_of_dist_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsStronglySymmetric G) {𝕜 : Type*} [Field 𝕜] (x y : 𝕜)
    (hB : IsUnit (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det)
    {i j v w : V} (hd : G.dist i j = G.dist v w) :
    (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜)⁻¹ i j =
      (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜)⁻¹ v w := by
  rw [← aeval_resolventInvPoly G x y hB]
  exact aeval_adjMatrix_apply_eq_of_dist_eq hG _ hd

/-- Distance-function representation of `(x • 1 + y • G.adjMatrix 𝕜)⁻¹` when `IsUnit B.det`. -/
theorem inv_eq_of_isUnit_det {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsStronglySymmetric G) {𝕜 : Type*} [Field 𝕜] (x y : 𝕜)
    (hB : IsUnit (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det) :
    ∃ f : ℕ → 𝕜, ∀ i j : V,
      (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜)⁻¹ i j = f (G.dist i j) := by
  classical
  let B : Matrix V V 𝕜 := x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜
  refine ⟨fun ℓ ↦ if h : ∃ p : V × V, G.dist p.1 p.2 = ℓ then
    B⁻¹ h.choose.1 h.choose.2 else 0, fun i j ↦ ?_⟩
  dsimp only
  split_ifs with h
  · exact inv_apply_eq_of_dist_eq hG x y hB h.choose_spec.symm
  · exact False.elim (h ⟨(i, j), rfl⟩)

/-- For any fixed `y : 𝕜`, the set of `x : 𝕜` for which `x • 1 + y • G.adjMatrix 𝕜` fails to
have unit determinant is finite. -/
theorem finite_not_isUnit_det (G : SimpleGraph V) [DecidableRel G.Adj]
    {𝕜 : Type*} [Field 𝕜] (y : 𝕜) :
    {x : 𝕜 | ¬ IsUnit (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det}.Finite := by
  classical
  let A : Matrix V V 𝕜 := -(y • G.adjMatrix 𝕜)
  have hsub :
      {x : 𝕜 | ¬ IsUnit (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det} =
        (A.charpoly.roots.toFinset : Set 𝕜) := by
    ext x
    have hmat : x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜 = Matrix.scalar V x - A := by
      ext a b
      by_cases hab : a = b <;> simp [A, hab, sub_eq_add_neg]
    have hdet : (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det = A.charpoly.eval x := by
      rw [hmat, Matrix.eval_charpoly]
    rw [Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not, hdet, Finset.mem_coe,
      Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero,
      Polynomial.IsRoot.def]
  rw [hsub]
  exact Finset.finite_toSet _

/-- **Resolvent structure lemma**: for a strongly symmetric graph `G` and any `y : 𝕜`, outside a
finite set of `x : 𝕜`, `B = x • 1 + y • G.adjMatrix 𝕜` is invertible and its inverse has
constant diagonal entries `x₀` and constant adjacent entries `x₁`. -/
theorem exists_functions_inv_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsStronglySymmetric G) {𝕜 : Type*} [Field 𝕜] (y : 𝕜) :
    ∃ S : Set 𝕜, S.Finite ∧
      ∀ x ∉ S,
        let B := x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜
        IsUnit B.det ∧
          ∃ x₀ x₁ : 𝕜, (∀ i : V, B⁻¹ i i = x₀) ∧ (∀ i j : V, G.Adj i j → B⁻¹ i j = x₁) := by
  refine ⟨{x : 𝕜 | ¬ IsUnit (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det},
    finite_not_isUnit_det G y, fun x hx ↦ ?_⟩
  have hB : IsUnit (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det := not_not.mp hx
  obtain ⟨f, hf⟩ := inv_eq_of_isUnit_det hG x y hB
  refine ⟨hB, f 0, f 1, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hf i i, SimpleGraph.dist_self]
  · rw [hf i j, SimpleGraph.dist_eq_one_iff_adj.mpr hij]

/-- Global two-variable function formulation of `exists_functions_inv_eq`: for a strongly symmetric
graph `G`, there exist functions `x₀ x₁ : 𝕜 → 𝕜 → 𝕜` giving the diagonal and adjacent entries of
`(x • 1 + y • G.adjMatrix 𝕜)⁻¹` for cofinitely many `x` at every `y`. -/
theorem exists_inv_functions {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsStronglySymmetric G) (𝕜 : Type*) [Field 𝕜] :
    ∃ (S : 𝕜 → Set 𝕜) (x₀ x₁ : 𝕜 → 𝕜 → 𝕜),
      (∀ y : 𝕜, (S y).Finite) ∧
      (∀ y x : 𝕜, x ∉ S y →
        let B := x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜
        IsUnit B.det ∧
          (∀ i : V, B⁻¹ i i = x₀ x y) ∧ (∀ i j : V, G.Adj i j → B⁻¹ i j = x₁ x y)) := by
  classical
  let S : 𝕜 → Set 𝕜 := fun y ↦
    {x : 𝕜 | ¬ IsUnit (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det}
  let x₀ : 𝕜 → 𝕜 → 𝕜 := fun x y ↦
    (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜)⁻¹ hG.nonempty.some hG.nonempty.some
  let x₁ : 𝕜 → 𝕜 → 𝕜 := fun x y ↦
    (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜)⁻¹
      hG.exists_adj.choose hG.exists_adj.choose_spec.choose
  refine ⟨S, x₀, x₁, finite_not_isUnit_det G, fun y x hx ↦ ?_⟩
  have hB : IsUnit (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det := not_not.mp hx
  refine ⟨hB, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · exact inv_apply_eq_of_dist_eq hG x y hB (by simp)
  · exact inv_apply_eq_of_dist_eq hG x y hB
      ((SimpleGraph.dist_eq_one_iff_adj.mpr hij).trans
        (SimpleGraph.dist_eq_one_iff_adj.mpr hG.exists_adj.choose_spec.choose_spec).symm)

/-- Specialization of `exists_functions_inv_eq` to `ℝ`. -/
theorem exists_functions_inv_eq_real {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsStronglySymmetric G) (y : ℝ) :
    ∃ S : Set ℝ, S.Finite ∧
      ∀ x ∉ S,
        let B := x • (1 : Matrix V V ℝ) + y • G.adjMatrix ℝ
        IsUnit B.det ∧
          ∃ x₀ x₁ : ℝ, (∀ i : V, B⁻¹ i i = x₀) ∧ (∀ i j : V, G.Adj i j → B⁻¹ i j = x₁) :=
  exists_functions_inv_eq hG y

/-- Specialization of `exists_functions_inv_eq` to `ℂ`. -/
theorem exists_functions_inv_eq_complex {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsStronglySymmetric G) (y : ℂ) :
    ∃ S : Set ℂ, S.Finite ∧
      ∀ x ∉ S,
        let B := x • (1 : Matrix V V ℂ) + y • G.adjMatrix ℂ
        IsUnit B.det ∧
          ∃ x₀ x₁ : ℂ, (∀ i : V, B⁻¹ i i = x₀) ∧ (∀ i j : V, G.Adj i j → B⁻¹ i j = x₁) :=
  exists_functions_inv_eq hG y

end CayleyHamiltonResolvent

/-! ### Recursive polynomial solution for resolvent entries -/

private lemma recurLeadingCoeff_ne_zero {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {y : 𝕜} (hy : y ≠ 0) (s : ℕ)
    {n : ℕ} (hn : n ≤ G.diam) :
    (-1 : 𝕜) ^ s * (y ^ n)⁻¹ *
      (∏ k ∈ Finset.range n, (alphaParam G (k + 1) k : 𝕜))⁻¹ ≠ 0 := by
  have hprod : (∏ k ∈ Finset.range n, (alphaParam G (k + 1) k : 𝕜)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦
      Nat.cast_ne_zero.mpr (alphaParam_succ_pos_of_lt_diam hG
        (by rw [Finset.mem_range] at hk; omega)).ne'
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (inv_ne_zero (pow_ne_zero _ hy))) (inv_ne_zero hprod)

private lemma natDegree_and_leadingCoeff_add_step {𝕜 : Type*} [Field 𝕜]
    (b c : 𝕜) (pCurr pPrev : 𝕜[X]) {d : ℕ}
    (hdeg : pCurr.natDegree = d) (hlc : pCurr.leadingCoeff ≠ 0)
    (hprev : pPrev.natDegree ≤ d) :
    ((X + C b) * pCurr + C c * pPrev).natDegree = d + 1 ∧
      ((X + C b) * pCurr + C c * pPrev).leadingCoeff = pCurr.leadingCoeff := by
  have hpCurr : pCurr ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlc
  have hmon : (X + C b).Monic := Polynomial.monic_X_add_C b
  have hmul_deg : ((X + C b) * pCurr).natDegree = d + 1 := by
    rw [hmon.natDegree_mul' hpCurr, Polynomial.natDegree_X_add_C, add_comm, hdeg]
  have hmul_lc : ((X + C b) * pCurr).leadingCoeff = pCurr.leadingCoeff :=
    Polynomial.leadingCoeff_monic_mul hmon
  have hlt : (C c * pPrev).natDegree < ((X + C b) * pCurr).natDegree := by
    rw [hmul_deg]
    exact (Polynomial.natDegree_C_mul_le c pPrev).trans_lt (Nat.lt_succ_of_le hprev)
  set q := (X + C b) * pCurr + C c * pPrev
  have hq_deg : q.natDegree = d + 1 :=
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans hmul_deg
  have hq_lc : q.leadingCoeff = pCurr.leadingCoeff := by
    have hc : q.coeff (d + 1) = ((X + C b) * pCurr).coeff (d + 1) := by
      change ((X + C b) * pCurr + C c * pPrev).coeff (d + 1) = ((X + C b) * pCurr).coeff (d + 1)
      rw [← hmul_deg]
      exact Polynomial.coeff_add_eq_left_of_lt hlt
    rw [Polynomial.leadingCoeff, hq_deg, hc, ← hmul_deg, ← Polynomial.leadingCoeff, hmul_lc]
  exact ⟨hq_deg, hq_lc⟩

private lemma natDegree_and_leadingCoeff_recurStep {𝕜 : Type*} [Field 𝕜]
    {a : 𝕜} (b c : 𝕜) (pCurr pPrev : 𝕜[X]) {d : ℕ} (ha : a ≠ 0)
    (hdeg : pCurr.natDegree = d) (hlc : pCurr.leadingCoeff ≠ 0)
    (hprev : pPrev.natDegree ≤ d) :
    (-C a⁻¹ * ((X + C b) * pCurr + C c * pPrev)).natDegree = d + 1 ∧
      (-C a⁻¹ * ((X + C b) * pCurr + C c * pPrev)).leadingCoeff = -a⁻¹ * pCurr.leadingCoeff := by
  obtain ⟨hq_deg, hq_lc⟩ := natDegree_and_leadingCoeff_add_step b c pCurr pPrev hdeg hlc hprev
  set q := (X + C b) * pCurr + C c * pPrev
  have hmul_ne : (-a⁻¹ : 𝕜) * q.leadingCoeff ≠ 0 := by
    rw [hq_lc]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)) hlc
  have hstep : -C a⁻¹ * q = C (-a⁻¹) * q := by rw [map_neg]
  have hdeg_step : (-C a⁻¹ * q).natDegree = d + 1 := by
    rw [hstep, Polynomial.natDegree_C_mul_of_mul_ne_zero hmul_ne, hq_deg]
  have hlc_step : (-C a⁻¹ * q).leadingCoeff = -a⁻¹ * pCurr.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg_step, hstep, ← hq_deg, Polynomial.coeff_C_mul,
      ← Polynomial.leadingCoeff, hq_lc]
  exact ⟨hdeg_step, hlc_step⟩

/-- Homogeneous recursive polynomial family `p'_\ell(x)` in the resolvent expansion
`x_\ell = p'_\ell(x) x_0 + p''_{\ell-1}(x)`. -/
noncomputable def recurPolyP' (G : SimpleGraph V) {𝕜 : Type*} [Field 𝕜] (y : 𝕜) : ℕ → 𝕜[X]
  | 0 => 1
  | 1 => -C ((alphaParam G 1 0 : 𝕜) * y)⁻¹ * X
  | ℓ + 2 =>
      -C ((alphaParam G (ℓ + 2) (ℓ + 1) : 𝕜) * y)⁻¹ *
        ((X + C ((alphaParam G (ℓ + 1) (ℓ + 1) : 𝕜) * y)) * recurPolyP' G y (ℓ + 1) +
          C ((alphaParam G ℓ (ℓ + 1) : 𝕜) * y) * recurPolyP' G y ℓ)

/-- Inhomogeneous recursive polynomial family `p''_\ell(x)` in the resolvent expansion
`x_\ell = p'_\ell(x) x_0 + p''_{\ell-1}(x)`. -/
noncomputable def recurPolyP'' (G : SimpleGraph V) {𝕜 : Type*} [Field 𝕜] (y : 𝕜) : ℕ → 𝕜[X]
  | 0 => C ((alphaParam G 1 0 : 𝕜) * y)⁻¹
  | 1 =>
      -C ((alphaParam G 2 1 : 𝕜) * y)⁻¹ *
        ((X + C ((alphaParam G 1 1 : 𝕜) * y)) * recurPolyP'' G y 0 +
          C ((alphaParam G 0 1 : 𝕜) * y) * 0)
  | ℓ + 2 =>
      -C ((alphaParam G (ℓ + 3) (ℓ + 2) : 𝕜) * y)⁻¹ *
        ((X + C ((alphaParam G (ℓ + 2) (ℓ + 2) : 𝕜) * y)) * recurPolyP'' G y (ℓ + 1) +
          C ((alphaParam G (ℓ + 1) (ℓ + 2) : 𝕜) * y) * recurPolyP'' G y ℓ)

private lemma recurPolyP'_one_eq_step {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] (y : 𝕜) :
    recurPolyP' G y 1 =
      -C ((alphaParam G 1 0 : 𝕜) * y)⁻¹ *
        ((X + C ((alphaParam G 0 0 : 𝕜) * y)) * recurPolyP' G y 0 +
          C ((alphaParam G 0 0 : 𝕜) * y) * 0) := by
  rw [recurPolyP', recurPolyP', alphaParam_zero_zero hG]
  simp

private lemma leadingCoeff_step_formula {𝕜 : Type*} [Field 𝕜] (y : 𝕜) (c : ℕ → 𝕜) (m : ℕ) :
    -(c m * y)⁻¹ *
        ((-1 : 𝕜) ^ m * (y ^ m)⁻¹ * (∏ k ∈ Finset.range m, c k)⁻¹) =
      (-1 : 𝕜) ^ (m + 1) * (y ^ (m + 1))⁻¹ * (∏ k ∈ Finset.range (m + 1), c k)⁻¹ := by
  have hprod : ∏ k ∈ Finset.range (m + 1), c k = (∏ k ∈ Finset.range m, c k) * c m :=
    Finset.prod_range_succ c m
  have hpow : y ^ (m + 1) = y ^ m * y := pow_succ y m
  rw [hprod, hpow, mul_inv, mul_inv, mul_inv, pow_succ (-1 : 𝕜)]
  ring

private lemma leadingCoeff_step_formula_shift {𝕜 : Type*} [Field 𝕜] (y : 𝕜) (c : ℕ → 𝕜) (m : ℕ) :
    -(c (m + 1) * y)⁻¹ *
        ((-1 : 𝕜) ^ m * (y ^ (m + 1))⁻¹ * (∏ k ∈ Finset.range (m + 1), c k)⁻¹) =
      (-1 : 𝕜) ^ (m + 1) * (y ^ (m + 2))⁻¹ * (∏ k ∈ Finset.range (m + 2), c k)⁻¹ := by
  have hprod : ∏ k ∈ Finset.range (m + 2), c k =
      (∏ k ∈ Finset.range (m + 1), c k) * c (m + 1) :=
    Finset.prod_range_succ c (m + 1)
  have hpow : y ^ (m + 2) = y ^ (m + 1) * y := pow_succ y (m + 1)
  rw [hprod, hpow, mul_inv, mul_inv, mul_inv, pow_succ (-1 : 𝕜)]
  ring

private lemma recurPolyP'_spec {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {y : 𝕜} (hy : y ≠ 0) :
    ∀ ℓ : ℕ, ℓ ≤ G.diam →
      (recurPolyP' G y ℓ).natDegree = ℓ ∧
        (recurPolyP' G y ℓ).leadingCoeff =
          (-1 : 𝕜) ^ ℓ * (y ^ ℓ)⁻¹ *
            (∏ k ∈ Finset.range ℓ, (alphaParam G (k + 1) k : 𝕜))⁻¹ := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ
    rcases ℓ with _ | _ | m
    · simp [recurPolyP']
    · have ha : (alphaParam G 1 0 : 𝕜) * y ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (alphaParam_one_zero_pos hG).ne') hy
      have h0 := ih 0 (by omega) (by omega)
      have hstep := natDegree_and_leadingCoeff_recurStep
        ((alphaParam G 0 0 : 𝕜) * y) ((alphaParam G 0 0 : 𝕜) * y)
        (recurPolyP' G y 0) 0 ha h0.1 (by rw [h0.2]; simp) (by simp)
      rw [recurPolyP'_one_eq_step hG y]
      exact ⟨hstep.1, by rw [hstep.2, h0.2]; exact
        leadingCoeff_step_formula y (fun k ↦ (alphaParam G (k + 1) k : 𝕜)) 0⟩
    · have ha : (alphaParam G (m + 2) (m + 1) : 𝕜) * y ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (alphaParam_succ_pos_of_lt_diam hG (by omega)).ne') hy
      have h1 := ih (m + 1) (by omega) (by omega)
      have h0 := ih m (by omega) (by omega)
      have hlc1 : (recurPolyP' G y (m + 1)).leadingCoeff ≠ 0 := by
        rw [h1.2]; exact recurLeadingCoeff_ne_zero hG hy (m + 1) (by omega)
      have hstep := natDegree_and_leadingCoeff_recurStep
        ((alphaParam G (m + 1) (m + 1) : 𝕜) * y) ((alphaParam G m (m + 1) : 𝕜) * y)
        (recurPolyP' G y (m + 1)) (recurPolyP' G y m) ha h1.1 hlc1 (by rw [h0.1]; omega)
      rw [recurPolyP']
      exact ⟨hstep.1, by rw [hstep.2, h1.2]; exact
        leadingCoeff_step_formula y (fun k ↦ (alphaParam G (k + 1) k : 𝕜)) (m + 1)⟩

/-- For `y ≠ 0` and `\ell ≤ G.diam`, `recurPolyP' G y \ell` has degree `\ell`. -/
theorem natDegree_recurPolyP' {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {y : 𝕜} (hy : y ≠ 0) {ℓ : ℕ} (hℓ : ℓ ≤ G.diam) :
    (recurPolyP' G y ℓ).natDegree = ℓ :=
  (recurPolyP'_spec hG hy ℓ hℓ).1

/-- Leading coefficient formula for `recurPolyP' G y \ell` when `y ≠ 0` and `\ell ≤ G.diam`. -/
theorem leadingCoeff_recurPolyP' {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {y : 𝕜} (hy : y ≠ 0) {ℓ : ℕ} (hℓ : ℓ ≤ G.diam) :
    (recurPolyP' G y ℓ).leadingCoeff =
      (-1 : 𝕜) ^ ℓ * (y ^ ℓ)⁻¹ *
        (∏ k ∈ Finset.range ℓ, (alphaParam G (k + 1) k : 𝕜))⁻¹ :=
  (recurPolyP'_spec hG hy ℓ hℓ).2

private lemma recurPolyP''_spec {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {y : 𝕜} (hy : y ≠ 0) :
    ∀ ℓ : ℕ, ℓ < G.diam →
      (recurPolyP'' G y ℓ).natDegree = ℓ ∧
        (recurPolyP'' G y ℓ).leadingCoeff =
          (-1 : 𝕜) ^ ℓ * (y ^ (ℓ + 1))⁻¹ *
            (∏ k ∈ Finset.range (ℓ + 1), (alphaParam G (k + 1) k : 𝕜))⁻¹ := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ
    rcases ℓ with _ | _ | m
    · rw [recurPolyP'', Polynomial.natDegree_C, Polynomial.leadingCoeff_C]; simp
    · have ha : (alphaParam G 2 1 : 𝕜) * y ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (alphaParam_succ_pos_of_lt_diam hG (by omega)).ne') hy
      have ha0 : (alphaParam G 1 0 : 𝕜) * y ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (alphaParam_one_zero_pos hG).ne') hy
      have h0 := ih 0 (by omega) (by omega)
      have hlc0 : (recurPolyP'' G y 0).leadingCoeff ≠ 0 := by
        rw [recurPolyP'', Polynomial.leadingCoeff_C]; exact inv_ne_zero ha0
      have hstep := natDegree_and_leadingCoeff_recurStep
        ((alphaParam G 1 1 : 𝕜) * y) ((alphaParam G 0 1 : 𝕜) * y)
        (recurPolyP'' G y 0) 0 ha h0.1 hlc0 (by simp)
      rw [recurPolyP'']
      exact ⟨hstep.1, by rw [hstep.2, h0.2]; exact
        leadingCoeff_step_formula_shift y (fun k ↦ (alphaParam G (k + 1) k : 𝕜)) 0⟩
    · have ha : (alphaParam G (m + 3) (m + 2) : 𝕜) * y ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (alphaParam_succ_pos_of_lt_diam hG (by omega)).ne') hy
      have h1 := ih (m + 1) (by omega) (by omega)
      have h0 := ih m (by omega) (by omega)
      have hlc1 : (recurPolyP'' G y (m + 1)).leadingCoeff ≠ 0 := by
        rw [h1.2]; exact recurLeadingCoeff_ne_zero hG hy (m + 1) (by omega)
      have hstep := natDegree_and_leadingCoeff_recurStep
        ((alphaParam G (m + 2) (m + 2) : 𝕜) * y) ((alphaParam G (m + 1) (m + 2) : 𝕜) * y)
        (recurPolyP'' G y (m + 1)) (recurPolyP'' G y m) ha h1.1 hlc1 (by rw [h0.1]; omega)
      rw [recurPolyP'']
      exact ⟨hstep.1, by rw [hstep.2, h1.2]; exact
        leadingCoeff_step_formula_shift y (fun k ↦ (alphaParam G (k + 1) k : 𝕜)) (m + 1)⟩

/-- For `y ≠ 0` and `\ell < G.diam`, `recurPolyP'' G y \ell` has degree `\ell`. -/
theorem natDegree_recurPolyP'' {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {y : 𝕜} (hy : y ≠ 0) {ℓ : ℕ} (hℓ : ℓ < G.diam) :
    (recurPolyP'' G y ℓ).natDegree = ℓ :=
  (recurPolyP''_spec hG hy ℓ hℓ).1

/-- Leading coefficient formula for `recurPolyP'' G y \ell` when `y ≠ 0` and `\ell < G.diam`. -/
theorem leadingCoeff_recurPolyP'' {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {y : 𝕜} (hy : y ≠ 0) {ℓ : ℕ} (hℓ : ℓ < G.diam) :
    (recurPolyP'' G y ℓ).leadingCoeff =
      (-1 : 𝕜) ^ ℓ * (y ^ (ℓ + 1))⁻¹ *
        (∏ k ∈ Finset.range (ℓ + 1), (alphaParam G (k + 1) k : 𝕜))⁻¹ :=
  (recurPolyP''_spec hG hy ℓ hℓ).2

/-- Denominator polynomial `q_{L+1}(x)` determining the diagonal resolvent entry `x_0` from the
maximal-distance recurrence equation. -/
noncomputable def recurDenomPoly (G : SimpleGraph V) {𝕜 : Type*} [Field 𝕜] (y : 𝕜) : 𝕜[X] :=
  (X + C ((alphaParam G G.diam G.diam : 𝕜) * y)) * recurPolyP' G y G.diam +
    C ((alphaParam G (G.diam - 1) G.diam : 𝕜) * y) * recurPolyP' G y (G.diam - 1)

/-- Numerator polynomial `-q_L(x)` determining `x_0 = recurNumPoly / recurDenomPoly`. -/
noncomputable def recurNumPoly (G : SimpleGraph V) {𝕜 : Type*} [Field 𝕜] (y : 𝕜) : 𝕜[X] :=
  -((X + C ((alphaParam G G.diam G.diam : 𝕜) * y)) * recurPolyP'' G y (G.diam - 1) +
    C ((alphaParam G (G.diam - 1) G.diam : 𝕜) * y) *
      (if G.diam ≤ 1 then 0 else recurPolyP'' G y (G.diam - 2)))

private lemma recurDenomPoly_spec {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {y : 𝕜} (hy : y ≠ 0) :
    (recurDenomPoly G y).natDegree = G.diam + 1 ∧
      (recurDenomPoly G y).leadingCoeff =
        (-1 : 𝕜) ^ G.diam * (y ^ G.diam)⁻¹ *
          (∏ k ∈ Finset.range G.diam, (alphaParam G (k + 1) k : 𝕜))⁻¹ := by
  have hL : 1 ≤ G.diam := one_le_diam hG
  have hdegL := natDegree_recurPolyP' hG hy le_rfl
  have hlcL := leadingCoeff_recurPolyP' hG hy le_rfl
  have hdegPrev := natDegree_recurPolyP' hG hy (Nat.sub_le G.diam 1)
  have hlc_ne : (recurPolyP' G y G.diam).leadingCoeff ≠ 0 := by
    rw [hlcL]; exact recurLeadingCoeff_ne_zero hG hy G.diam le_rfl
  have hstep := natDegree_and_leadingCoeff_add_step
    ((alphaParam G G.diam G.diam : 𝕜) * y) ((alphaParam G (G.diam - 1) G.diam : 𝕜) * y)
    (recurPolyP' G y G.diam) (recurPolyP' G y (G.diam - 1)) hdegL hlc_ne (by omega)
  rw [recurDenomPoly]
  exact ⟨hstep.1, hstep.2.trans hlcL⟩

/-- The denominator polynomial `recurDenomPoly G y` has degree `G.diam + 1` when `y ≠ 0`. -/
theorem natDegree_recurDenomPoly {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {y : 𝕜} (hy : y ≠ 0) :
    (recurDenomPoly G y).natDegree = G.diam + 1 :=
  (recurDenomPoly_spec hG hy).1

/-- Leading coefficient of `recurDenomPoly G y` when `y ≠ 0`. -/
theorem leadingCoeff_recurDenomPoly {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {y : 𝕜} (hy : y ≠ 0) :
    (recurDenomPoly G y).leadingCoeff =
      (-1 : 𝕜) ^ G.diam * (y ^ G.diam)⁻¹ *
        (∏ k ∈ Finset.range G.diam, (alphaParam G (k + 1) k : 𝕜))⁻¹ :=
  (recurDenomPoly_spec hG hy).2

/-- The denominator polynomial `recurDenomPoly G y` is nonzero whenever `y ≠ 0`. -/
theorem recurDenomPoly_ne_zero {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {y : 𝕜} (hy : y ≠ 0) :
    recurDenomPoly G y ≠ 0 := by
  refine Polynomial.leadingCoeff_ne_zero.mp ?_
  rw [leadingCoeff_recurDenomPoly hG hy]
  exact recurLeadingCoeff_ne_zero hG hy G.diam le_rfl

/-- Recursive inverse entry `x_\ell(x, y)` at graph distance `\ell` for the distance-indexed
resolvent ansatz. -/
noncomputable def recurSolEntry (G : SimpleGraph V) {𝕜 : Type*} [Field 𝕜]
    (x y : 𝕜) : ℕ → 𝕜
  | 0 => (recurNumPoly G y).eval x / (recurDenomPoly G y).eval x
  | ℓ + 1 =>
      (recurPolyP' G y (ℓ + 1)).eval x *
          ((recurNumPoly G y).eval x / (recurDenomPoly G y).eval x) +
        (recurPolyP'' G y ℓ).eval x

private lemma recurPoly_eval_succ {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] (x y : 𝕜) (k : ℕ) :
    (recurPolyP' G y (k + 2)).eval x =
      -((alphaParam G (k + 2) (k + 1) : 𝕜) * y)⁻¹ *
        ((x + (alphaParam G (k + 1) (k + 1) : 𝕜) * y) * (recurPolyP' G y (k + 1)).eval x +
          (alphaParam G k (k + 1) : 𝕜) * y * (recurPolyP' G y k).eval x) ∧
      (recurPolyP'' G y (k + 1)).eval x =
        -((alphaParam G (k + 2) (k + 1) : 𝕜) * y)⁻¹ *
          ((x + (alphaParam G (k + 1) (k + 1) : 𝕜) * y) * (recurPolyP'' G y k).eval x +
            (alphaParam G k (k + 1) : 𝕜) * y *
              (if k = 0 then 0 else (recurPolyP'' G y (k - 1)).eval x)) := by
  cases k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [recurPolyP'.eq_3 G y 0, recurPolyP'.eq_2, recurPolyP'.eq_1]
      simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, mul_one, alphaParam_zero_one hG, Nat.cast_one,
        one_mul]
    · rw [recurPolyP''.eq_2, recurPolyP''.eq_1]
      simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, alphaParam_zero_one hG, Nat.cast_one, one_mul, mul_zero, add_zero,
        ↓reduceIte]
  | succ m =>
    rw [recurPolyP', recurPolyP'']
    simp

private lemma recurSolEntry_step_eq {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (x : 𝕜) {y : 𝕜} (hy : y ≠ 0)
    {ℓ : ℕ} (hℓ : ℓ < G.diam) :
    x * recurSolEntry G x y ℓ +
      (if 0 < ℓ then (alphaParam G (ℓ - 1) ℓ : 𝕜) * y * recurSolEntry G x y (ℓ - 1) else 0) +
      (alphaParam G ℓ ℓ : 𝕜) * y * recurSolEntry G x y ℓ +
      (alphaParam G (ℓ + 1) ℓ : 𝕜) * y * recurSolEntry G x y (ℓ + 1) =
        if ℓ = 0 then 1 else 0 := by
  rcases ℓ with _ | k
  · have ha10 : (alphaParam G 1 0 : 𝕜) * y ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (alphaParam_one_zero_pos hG).ne') hy
    simp only [recurSolEntry, lt_self_iff_false, ↓reduceIte, alphaParam_zero_zero hG,
      CharP.cast_eq_zero, zero_mul, add_zero, recurPolyP', recurPolyP'',
      Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
    generalize (recurNumPoly G y).eval x / (recurDenomPoly G y).eval x = x₀
    set a := (alphaParam G 1 0 : 𝕜) * y
    have hmul : a * (-a⁻¹ * x * x₀ + a⁻¹) = -(a * a⁻¹) * x * x₀ + a * a⁻¹ := by ring
    rw [hmul, mul_inv_cancel₀ ha10]
    ring
  · have ha : (alphaParam G (k + 2) (k + 1) : 𝕜) * y ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (alphaParam_succ_pos_of_lt_diam hG hℓ).ne') hy
    obtain ⟨hp', hp''⟩ := recurPoly_eval_succ hG x y k
    have hprev :
        recurSolEntry G x y k =
          (recurPolyP' G y k).eval x *
              ((recurNumPoly G y).eval x / (recurDenomPoly G y).eval x) +
            (if k = 0 then 0 else (recurPolyP'' G y (k - 1)).eval x) := by
      cases k with
      | zero => simp [recurSolEntry, recurPolyP']
      | succ m => simp [recurSolEntry]
    simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero]
    rw [hprev]; simp only [recurSolEntry]; rw [hp', hp'']
    generalize (recurNumPoly G y).eval x / (recurDenomPoly G y).eval x = x₀
    set a := (alphaParam G (k + 2) (k + 1) : 𝕜) * y
    set pCurr := (recurPolyP' G y (k + 1)).eval x
    set pPrev := (recurPolyP' G y k).eval x
    set qCurr := (recurPolyP'' G y k).eval x
    set qPrev := if k = 0 then (0 : 𝕜) else (recurPolyP'' G y (k - 1)).eval x
    set b := (alphaParam G (k + 1) (k + 1) : 𝕜) * y
    set c := (alphaParam G k (k + 1) : 𝕜) * y
    have hmul :
        a * (-a⁻¹ * ((x + b) * pCurr + c * pPrev) * x₀ +
          -a⁻¹ * ((x + b) * qCurr + c * qPrev)) =
          -(a * a⁻¹) * (((x + b) * pCurr + c * pPrev) * x₀ +
            ((x + b) * qCurr + c * qPrev)) := by ring
    rw [hmul, mul_inv_cancel₀ ha]; ring

private lemma recurSolEntry_diam_eq {G : SimpleGraph V} (hG : IsStronglySymmetric G)
    {𝕜 : Type*} [Field 𝕜] {x y : 𝕜} (hx : (recurDenomPoly G y).eval x ≠ 0) :
    x * recurSolEntry G x y G.diam +
      (alphaParam G (G.diam - 1) G.diam : 𝕜) * y * recurSolEntry G x y (G.diam - 1) +
      (alphaParam G G.diam G.diam : 𝕜) * y * recurSolEntry G x y G.diam = 0 := by
  have hL : 1 ≤ G.diam := one_le_diam hG
  obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : G.diam ≠ 0)
  rw [hL', Nat.succ_sub_one]
  set x₀ := (recurNumPoly G y).eval x / (recurDenomPoly G y).eval x
  have hx₀ : (recurDenomPoly G y).eval x * x₀ = (recurNumPoly G y).eval x :=
    mul_div_cancel₀ _ hx
  rw [recurDenomPoly, recurNumPoly, hL', Nat.succ_sub_one] at hx₀
  simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C] at hx₀
  rcases L' with _ | m
  · simp only [Nat.reduceLeDiff, ↓reduceIte, Polynomial.eval_zero, mul_zero, add_zero] at hx₀
    have h0 : recurSolEntry G x y 0 = (recurPolyP' G y 0).eval x * x₀ := by
      simp [recurSolEntry, recurPolyP', x₀]
    rw [h0]; simp only [recurSolEntry]; linear_combination hx₀
  · have hnot : ¬ (m + 1 + 1 ≤ 1) := by omega
    have hsub2 : (m + 1).succ - 2 = m := rfl
    simp only [hnot, ↓reduceIte, hsub2] at hx₀
    simp only [recurSolEntry]; linear_combination hx₀

private lemma sum_neighbor_dist_fn {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsStronglySymmetric G) {𝕜 : Type*} [Field 𝕜] (f : ℕ → 𝕜) (i j : V) :
    (∑ k ∈ G.neighborFinset i, f (G.dist k j)) =
      (if 0 < G.dist i j then (alphaParam G (G.dist i j - 1) (G.dist i j) : 𝕜) *
        f (G.dist i j - 1) else 0) +
        (alphaParam G (G.dist i j) (G.dist i j) : 𝕜) * f (G.dist i j) +
        (alphaParam G (G.dist i j + 1) (G.dist i j) : 𝕜) * f (G.dist i j + 1) := by
  set ℓ := G.dist i j
  let S : Finset ℕ := if 0 < ℓ then {ℓ - 1, ℓ, ℓ + 1} else {ℓ, ℓ + 1}
  have hmap : ∀ k ∈ G.neighborFinset i, G.dist k j ∈ S := fun k hk ↦ by
    have hcases := dist_neighbor_cases hG.connected (j := j) ((G.mem_neighborFinset i k).mp hk)
    by_cases hpos : 0 < ℓ
    · simp only [S, hpos, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [S, hpos, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; omega
  have hterm : ∀ s : ℕ,
      (∑ k ∈ (G.neighborFinset i).filter (fun k ↦ G.dist k j = s), f (G.dist k j)) =
        (alphaParam G s ℓ : 𝕜) * f s := fun s ↦ by
    have hcon :
        (∑ k ∈ (G.neighborFinset i).filter (fun k ↦ G.dist k j = s), f (G.dist k j)) =
          ∑ _ ∈ (G.neighborFinset i).filter (fun k ↦ G.dist k j = s), f s :=
      Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul, ← alpha_eq_card_filter hG.connected,
      alpha_eq_alphaParam hG (rfl : G.dist i j = ℓ)]
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun k ↦ f (G.dist k j))]
  by_cases hpos : 0 < ℓ
  · have h12 : ℓ - 1 ∉ ({ℓ, ℓ + 1} : Finset ℕ) := by simp; omega
    have h23 : ℓ ∉ ({ℓ + 1} : Finset ℕ) := by simp
    simp only [S, hpos, ↓reduceIte]
    rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton,
      hterm (ℓ - 1), hterm ℓ, hterm (ℓ + 1), add_assoc]
  · have h12 : ℓ ∉ ({ℓ + 1} : Finset ℕ) := by simp
    simp only [S, hpos, ↓reduceIte]
    rw [Finset.sum_insert h12, Finset.sum_singleton, hterm ℓ, hterm (ℓ + 1), zero_add]

/-- For `y ≠ 0` and any `x` with `(recurDenomPoly G y).eval x ≠ 0`, the matrix with `(i, j)`
entry `recurSolEntry G x y (G.dist i j)` is a right inverse of `x • 1 + y • G.adjMatrix 𝕜`. -/
theorem mul_recurSolMatrix_eq_one {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsStronglySymmetric G) {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {x y : 𝕜}
    (hy : y ≠ 0) (hx : (recurDenomPoly G y).eval x ≠ 0) :
    (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜) *
      Matrix.of (fun i j ↦ recurSolEntry G x y (G.dist i j)) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : V, (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜) i k *
    recurSolEntry G x y (G.dist k j)) = (1 : Matrix V V 𝕜) i j
  have hsplit :
      (∑ k : V, (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜) i k *
        recurSolEntry G x y (G.dist k j)) =
        (∑ k : V, x * ((1 : Matrix V V 𝕜) i k * recurSolEntry G x y (G.dist k j))) +
          ∑ k : V, y * (G.adjMatrix 𝕜 i k * recurSolEntry G x y (G.dist k j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h1 : (∑ k : V, (1 : Matrix V V 𝕜) i k * recurSolEntry G x y (G.dist k j)) =
      recurSolEntry G x y (G.dist i j) := by
    simp_rw [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    split_ifs with h
    · rfl
    · exact absurd trivial h
  have h2 : (∑ k : V, G.adjMatrix 𝕜 i k * recurSolEntry G x y (G.dist k j)) =
      ∑ k ∈ G.neighborFinset i, recurSolEntry G x y (G.dist k j) := by
    rw [← SimpleGraph.adjMatrix_mulVec_apply]; simp [Matrix.mulVec, dotProduct]
  rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2,
    sum_neighbor_dist_fn hG (recurSolEntry G x y) i j, Matrix.one_apply]
  have hneV := hG.nonempty
  have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hG.connected
  have hle : G.dist i j ≤ G.diam := SimpleGraph.dist_le_diam hed
  have hij_eq : i = j ↔ G.dist i j = 0 := hG.connected.dist_eq_zero_iff.symm
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hstep := recurSolEntry_step_eq hG x hy hlt
    have hrhs : (if i = j then (1 : 𝕜) else 0) = if G.dist i j = 0 then 1 else 0 := by
      simp_rw [hij_eq]
    rw [hrhs, ← hstep]; split_ifs <;> ring
  · have hL : 1 ≤ G.diam := one_le_diam hG
    have hposL : 0 < G.diam := by omega
    have hne : i ≠ j := fun h ↦ by have := hij_eq.mp h; omega
    simp only [hne, ↓reduceIte, heq, hposL]
    have haL1 : (alphaParam G (G.diam + 1) G.diam : 𝕜) = 0 := by
      rw [alphaParam_diam_add_one hG, Nat.cast_zero]
    linear_combination recurSolEntry_diam_eq hG hx + y * recurSolEntry G x y (G.diam + 1) * haL1

/-- For `y ≠ 0` and any `x` with `(recurDenomPoly G y).eval x ≠ 0`, `x • 1 + y • G.adjMatrix 𝕜`
has unit determinant and its inverse has `(i, j)` entry `recurSolEntry G x y (G.dist i j)`. -/
theorem isUnit_det_and_inv_eq_recurSolMatrix {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] (hG : IsStronglySymmetric G) {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {x y : 𝕜} (hy : y ≠ 0) (hx : (recurDenomPoly G y).eval x ≠ 0) :
    IsUnit (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜).det ∧
      (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜)⁻¹ =
        Matrix.of (fun i j ↦ recurSolEntry G x y (G.dist i j)) := by
  have hmul := mul_recurSolMatrix_eq_one hG hy hx
  have hdet := Matrix.isUnit_det_of_right_inverse hmul
  refine ⟨hdet, ?_⟩
  calc
    (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜)⁻¹
      = (x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜)⁻¹ *
          ((x • (1 : Matrix V V 𝕜) + y • G.adjMatrix 𝕜) *
            Matrix.of (fun i j ↦ recurSolEntry G x y (G.dist i j))) := by
        rw [hmul, Matrix.mul_one]
    _ = Matrix.of (fun i j ↦ recurSolEntry G x y (G.dist i j)) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- On the complete graph `K_3`, `G.diam = 1`, `alphaParam G 1 0 = 2`, and `(recurPolyP' G y 0)` has
leading coefficient `1 ≠ (alphaParam G 1 0 : 𝕜)⁻¹`. -/
theorem recurPolyP'_completeGraph_three_witness {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (y : 𝕜) :
    let G : SimpleGraph (Fin 3) := ⊤
    G.diam = 1 ∧ alphaParam G 1 0 = 2 ∧
      (recurPolyP' G y 0).leadingCoeff = 1 ∧
      (recurPolyP' G y 0).leadingCoeff ≠ (alphaParam G 1 0 : 𝕜)⁻¹ := by
  intro G
  have hG : IsStronglySymmetric G := completeGraph_isStronglySymmetric (by simp)
  have hdiam : G.diam = 1 := SimpleGraph.diam_top
  have ha10 : alphaParam G 1 0 = 2 := by
    rw [← degree_eq_alphaParam hG (0 : Fin 3)]; decide
  have hlc : (recurPolyP' G y 0).leadingCoeff = 1 := by simp [recurPolyP']
  refine ⟨hdiam, ha10, hlc, ?_⟩
  rw [hlc, ha10]; norm_num

end ResolventStructure

end Papers.arxiv_2312_01782
