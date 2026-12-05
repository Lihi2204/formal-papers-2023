/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cleonice F. Bracciali, Glalco S. Costa,
   Teresa E. Pérez, "Centrosymmetric and reverse matrices in bivariate orthogonal polynomials",
   arXiv:2310.08239, https://arxiv.org/abs/2310.08239, DOI:
   https://doi.org/10.1016/j.laa.2024.03.037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ReverseMatrix
public import Papers.arxiv_2310_08239.Defs
public import Papers.arxiv_2310_08239.MomentMatrix
public import Papers.arxiv_2310_08239.Section2AndBasis
public import Papers.arxiv_2310_08239.SimplexCase
public import Papers.arxiv_2310_08239.WeightFunctional

/-!
# Uvarov Modifications of Bivariate Reflexive Orthogonal Polynomials

Formalizes Section 6.4 (`main.tex`, `arXiv:2310.08239`, lines
1349–1413): Uvarov modifications with coupled symmetric positive semidefinite point-mass matrices
(`uvarovInner`, `uvarovDiagFunctional`), reflexivity and positive-definiteness preservation, and the
simplex numerical example (`uvarovSimplexFunctional`) including the `c = 1` vs `c = 1 / 2` erratum.

## Main declarations

* `evalVecAtPoints`, `uvarovInner`, `uvarovInner_symm`, `uvarovInner_self_pos`,
  `uvarovInner_swapVars`, `uvarovInner_monomial_reflexive`, `uvarovWeightInner_monomial_reflexive`:
  coupled Uvarov inner product, symmetry, positivity, and monomial reflexivity.
* `uvarovDiagFunctional`, `isCentrosymmetric_diagonal_iff`, `uvarovDiagFunctional_isReflexive`,
  `uvarovDiagFunctional_isPosDef`: diagonal-mass Uvarov moment functional.
* `uvarovSimplexPts`, `uvarovSimplexFunctional`, `uvarovExampleQ0`, `paperUvarovExampleQ1`,
  `uvarovExampleQ1`, `uvarovExampleQ2`, `erratum_uvarovExampleQ1_not_ortho_half`,
  `paperUvarovExampleQ1_ortho_unit`, `uvarovExampleQ0_eq_mops`, `uvarovExampleQ1_eq_mops`,
  `uvarovExampleQ2_eq_mops`: simplex Uvarov example, scaling discrepancy counterexample, and
  verified low-degree MOPS identities.

## Formalization Notes

In Section 6.4 (`main.tex` lines 1394–1405), the printed degree-`1` vector
`paperUvarovExampleQ1` matches `Λ = I_3` (`c = 1`, `paperUvarovExampleQ1_ortho_unit`) rather than
the stated `Λ = (1 / 2) I_3` (`c = 1 / 2`), where `erratum_uvarovExampleQ1_not_ortho_half` proves
non-orthogonality to `1`; `uvarovExampleQ1` gives the exact `c = 1 / 2` degree-`1` vector and
`uvarovExampleQ2` matches `c = 1 / 2` at degree `2`.
-/

public section

namespace Papers.arxiv_2310_08239

open scoped BigOperators Matrix

private theorem add_le_totalDegree {p : MvPolynomial (Fin 2) ℝ} {s : Fin 2 →₀ ℕ}
    (hs : p.coeff s ≠ 0) : s 0 + s 1 ≤ p.totalDegree := by
  have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs)
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h

private theorem linear_mem_rtd_one (a b c : ℝ) : MvPolynomial.C a * varX +
    MvPolynomial.C b * varY + MvPolynomial.C c ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
  have h1 (r : ℝ) {v : MvPolynomial (Fin 2) ℝ} (hv : v.totalDegree ≤ 1) :
      MvPolynomial.C r * v ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa)
  exact Submodule.add_mem _ (Submodule.add_mem _
    (h1 a (by simp [show varX = monomialBiv 1 0 by simp [monomialBiv_def]]))
    (h1 b (by simp [show varY = monomialBiv 0 1 by simp [monomialBiv_def]])))
    (by rw [MvPolynomial.mem_restrictTotalDegree]; simp)

/-! ### 1. General Uvarov inner products and diagonal point-mass functionals -/

/-- Evaluation vector `(f(x_0, y_0), …, f(x_m, y_m))` of `f` at `pts : Fin (m + 1) → ℝ × ℝ`. -/
noncomputable def evalVecAtPoints {m : ℕ} (pts : Fin (m + 1) → ℝ × ℝ)
    (f : MvPolynomial (Fin 2) ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ MvPolynomial.eval ![(pts i).1, (pts i).2] f

/-- Definitional expansion of `evalVecAtPoints`. -/
theorem evalVecAtPoints_def {m : ℕ} (pts : Fin (m + 1) → ℝ × ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    evalVecAtPoints pts f = fun i ↦ MvPolynomial.eval ![(pts i).1, (pts i).2] f := by rfl

/-- Entrywise evaluation of `evalVecAtPoints`. -/
@[simp] theorem evalVecAtPoints_apply {m : ℕ} (pts : Fin (m + 1) → ℝ × ℝ)
    (f : MvPolynomial (Fin 2) ℝ) (i : Fin (m + 1)) :
    evalVecAtPoints pts f i = MvPolynomial.eval ![(pts i).1, (pts i).2] f := by rfl

/-- Under `x_i = y_{m - i}` for all `i`, evaluating `swapVars f` reverses `evalVecAtPoints`. -/
theorem evalVecAtPoints_swapVars {m : ℕ} {pts : Fin (m + 1) → ℝ × ℝ}
    (hpts : ∀ i : Fin (m + 1), (pts i).1 = (pts i.rev).2) (f : MvPolynomial (Fin 2) ℝ)
    (i : Fin (m + 1)) : evalVecAtPoints pts (swapVars f) i = evalVecAtPoints pts f i.rev := by
  rw [evalVecAtPoints_apply, eval_swapVars, evalVecAtPoints_apply, hpts i,
    show (pts i).2 = (pts i.rev).1 by simpa using (hpts i.rev).symm]

/-- Coupled-point Uvarov bilinear inner product `(f, g)_U = ⟨u, f g⟩ + f(pts) Λ g(pts)^T`. -/
noncomputable def uvarovInner (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) {m : ℕ}
    (pts : Fin (m + 1) → ℝ × ℝ) (Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f g : MvPolynomial (Fin 2) ℝ) : ℝ :=
  u (f * g) + dotProduct (evalVecAtPoints pts f) (Λ *ᵥ evalVecAtPoints pts g)

/-- Definitional expansion of `uvarovInner`. -/
theorem uvarovInner_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) {m : ℕ}
    (pts : Fin (m + 1) → ℝ × ℝ) (Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f g : MvPolynomial (Fin 2) ℝ) : uvarovInner u pts Λ f g =
      u (f * g) + dotProduct (evalVecAtPoints pts f) (Λ *ᵥ evalVecAtPoints pts g) := by rfl

/-- Double-sum expansion `(f, g)_U = ⟨u, f g⟩ + ∑_i ∑_j λ_{i, j} f(x_i, y_i) g(x_j, y_j)`. -/
theorem uvarovInner_eq_add_sum (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) {m : ℕ}
    (pts : Fin (m + 1) → ℝ × ℝ) (Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f g : MvPolynomial (Fin 2) ℝ) :
    uvarovInner u pts Λ f g = u (f * g) + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      Λ i j * MvPolynomial.eval ![(pts i).1, (pts i).2] f *
        MvPolynomial.eval ![(pts j).1, (pts j).2] g := by
  rw [uvarovInner_def]; congr 1
  simp only [dotProduct, Matrix.mulVec, evalVecAtPoints_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `uvarovInner` when `Λ` is symmetric. -/
theorem uvarovInner_symm {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ} {m : ℕ}
    {pts : Fin (m + 1) → ℝ × ℝ} {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hΛ : Λ.IsSymm)
    (f g : MvPolynomial (Fin 2) ℝ) : uvarovInner u pts Λ f g = uvarovInner u pts Λ g f := by
  rw [uvarovInner_eq_add_sum, uvarovInner_eq_add_sum, mul_comm f g, add_right_inj, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [show Λ i j = Λ j i from congrFun (congrFun hΛ.eq j) i]; ring

/-- Positive definiteness of `uvarovInner` when `u` is positive definite and `Λ` is PSD. -/
theorem uvarovInner_self_pos {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ} (hu : IsPosDefFunctional u)
    {m : ℕ} (pts : Fin (m + 1) → ℝ × ℝ) {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΛ : Λ.PosSemidef) {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) :
    0 < uvarovInner u pts Λ f f :=
  add_pos_of_pos_of_nonneg ((isPosDefFunctional_def u).mp hu f hf)
    (by simpa using hΛ.dotProduct_mulVec_nonneg (evalVecAtPoints pts f))

/-- Simultaneous variable-swap invariance of `uvarovInner` under reflexive `u`, centrosymmetric
`Λ`, and `x_i = y_{m - i}`. -/
theorem uvarovInner_swapVars {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ} (hu : IsReflexiveFunctional u)
    {m : ℕ} {pts : Fin (m + 1) → ℝ × ℝ} {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hCentro : Λ.IsCentrosymmetric) (hpts : ∀ i : Fin (m + 1), (pts i).1 = (pts i.rev).2)
    (f g : MvPolynomial (Fin 2) ℝ) :
    uvarovInner u pts Λ (swapVars f) (swapVars g) = uvarovInner u pts Λ f g := by
  rw [uvarovInner_eq_add_sum, uvarovInner_eq_add_sum, ← map_mul,
    (isReflexiveFunctional_iff_swapVars u).mp hu, add_right_inj]
  simp_rw [← evalVecAtPoints_apply, evalVecAtPoints_swapVars hpts]
  rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun s _ ↦ by
    simp [(Matrix.isCentrosymmetric_def Λ).mp hCentro r s]

/-- Monomial reflexivity `(x^k, y^l)_U = (x^l, y^k)_U` for symmetric centrosymmetric `Λ`. -/
theorem uvarovInner_monomial_reflexive {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) {m : ℕ} {pts : Fin (m + 1) → ℝ × ℝ}
    {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSymm : Λ.IsSymm)
    (hCentro : Λ.IsCentrosymmetric) (hpts : ∀ i : Fin (m + 1), (pts i).1 = (pts i.rev).2)
    (k l : ℕ) :
    uvarovInner u pts Λ (varX ^ k) (varY ^ l) = uvarovInner u pts Λ (varX ^ l) (varY ^ k) := by
  rw [← uvarovInner_swapVars hu hCentro hpts (varX ^ k) (varY ^ l)]
  simpa using uvarovInner_symm hSymm (varY ^ k) (varX ^ l)

/-- Weight-function Uvarov monomial reflexivity `(x^k, y^l)_U = (x^l, y^k)_U` on `(Ω, W)`. -/
theorem uvarovWeightInner_monomial_reflexive {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {W : ℝ × ℝ → ℝ} (hW : HasFiniteMoments Ω W) (href : IsReflexiveWeight Ω W) {m : ℕ}
    {pts : Fin (m + 1) → ℝ × ℝ} {Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hSymm : Λ.IsSymm) (hCentro : Λ.IsCentrosymmetric)
    (hpts : ∀ i : Fin (m + 1), (pts i).1 = (pts i.rev).2) (k l : ℕ) :
    uvarovInner (weightMomentFunctional Ω W hW) pts Λ (varX ^ k) (varY ^ l) =
      uvarovInner (weightMomentFunctional Ω W hW) pts Λ (varX ^ l) (varY ^ k) :=
  uvarovInner_monomial_reflexive (weightMomentFunctional_isReflexive hΩ hW href) hSymm hCentro
    hpts k l

/-- Diagonal-mass Uvarov moment functional `p ↦ ⟨u, p⟩ + ∑_{i = 0}^m w_i p(x_i, y_i)`. -/
noncomputable def uvarovDiagFunctional (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) {m : ℕ}
    (pts : Fin (m + 1) → ℝ × ℝ) (w : Fin (m + 1) → ℝ) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun p := u p + ∑ i : Fin (m + 1), w i * MvPolynomial.eval ![(pts i).1, (pts i).2] p
  map_add' p q := by simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c p := by
    rw [smul_eq_mul, RingHom.id_apply, map_smul, smul_eq_mul, MvPolynomial.smul_eq_C_mul]
    simp only [map_mul, MvPolynomial.eval_C, mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Evaluation of `uvarovDiagFunctional` at `p`. -/
@[simp] theorem uvarovDiagFunctional_apply (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) {m : ℕ}
    (pts : Fin (m + 1) → ℝ × ℝ) (w : Fin (m + 1) → ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    uvarovDiagFunctional u pts w p =
      u p + ∑ i : Fin (m + 1), w i * MvPolynomial.eval ![(pts i).1, (pts i).2] p := by rfl

/-- `Matrix.diagonal w` is centrosymmetric iff `w` is reverse-symmetric. -/
theorem isCentrosymmetric_diagonal_iff {n : ℕ} (w : Fin n → ℝ) :
    (Matrix.diagonal w).IsCentrosymmetric ↔ Matrix.IsRevSymmVec w :=
  Matrix.isCentrosymmetric_diagonal_iff w

/-- `uvarovDiagFunctional` on `f * g` coincides with `uvarovInner` for `Matrix.diagonal w`. -/
theorem uvarovDiagFunctional_eq_uvarovInner (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) {m : ℕ}
    (pts : Fin (m + 1) → ℝ × ℝ) (w : Fin (m + 1) → ℝ) (f g : MvPolynomial (Fin 2) ℝ) :
    uvarovDiagFunctional u pts w (f * g) = uvarovInner u pts (Matrix.diagonal w) f g := by
  rw [uvarovDiagFunctional_apply, uvarovInner_def]; congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal, evalVecAtPoints_apply, map_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `uvarovDiagFunctional u pts w` is reflexive when `u` is reflexive, `w` is reverse-symmetric,
and `x_i = y_{m - i}` for all `i`. -/
theorem uvarovDiagFunctional_isReflexive {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) {m : ℕ} {pts : Fin (m + 1) → ℝ × ℝ} {w : Fin (m + 1) → ℝ}
    (hw : Matrix.IsRevSymmVec w) (hpts : ∀ i : Fin (m + 1), (pts i).1 = (pts i.rev).2) :
    IsReflexiveFunctional (uvarovDiagFunctional u pts w) := by
  rw [isReflexiveFunctional_iff_swapVars]; intro p
  have h1 := uvarovDiagFunctional_eq_uvarovInner u pts w (swapVars p) 1
  have h2 := uvarovDiagFunctional_eq_uvarovInner u pts w p 1
  rw [mul_one] at h1 h2; rw [h1, h2, ← map_one swapVars]
  simpa using uvarovInner_swapVars hu ((isCentrosymmetric_diagonal_iff w).mpr hw) hpts p 1

/-- `uvarovDiagFunctional u pts w` is positive definite when `u` is positive definite and
`w ≥ 0`. -/
theorem uvarovDiagFunctional_isPosDef {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsPosDefFunctional u) {m : ℕ} (pts : Fin (m + 1) → ℝ × ℝ) {w : Fin (m + 1) → ℝ}
    (hw : ∀ i : Fin (m + 1), 0 ≤ w i) : IsPosDefFunctional (uvarovDiagFunctional u pts w) := by
  rw [isPosDefFunctional_def]; intro p hp; rw [uvarovDiagFunctional_eq_uvarovInner]
  exact uvarovInner_self_pos hu pts (Matrix.posSemidef_diagonal_iff.mpr hw) hp

/-! ### 2. Simplex Uvarov numerical example and degree-1 scaling erratum -/

/-- The three vertex mass points `((1, 0), (0, 0), (0, 1))` on the two-simplex. -/
def uvarovSimplexPts : Fin 3 → ℝ × ℝ := ![(1, 0), (0, 0), (0, 1)]

/-- Definitional expansion of `uvarovSimplexPts`. -/
theorem uvarovSimplexPts_def : uvarovSimplexPts = ![(1, 0), (0, 0), (0, 1)] := by rfl

/-- Coordinate reversal symmetry `x_i = y_{2 - i}` of `uvarovSimplexPts`. -/
theorem uvarovSimplexPts_coord_symm :
    ∀ i : Fin 3, (uvarovSimplexPts i).1 = (uvarovSimplexPts i.rev).2 := fun i ↦ by
  fin_cases i <;> rfl

private noncomputable def uvarovBase : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
  simplexFunctional (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 1 / 2)

/-- Uvarov moment functional on `simplexSet` for `W^{(1, 1/2)}(x, y) = x y √(1 - x - y)` with
equal mass `c` at `(1, 0), (0, 0), (0, 1)`. -/
noncomputable def uvarovSimplexFunctional (c : ℝ) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
  uvarovDiagFunctional uvarovBase uvarovSimplexPts (fun _ ↦ c)

/-- Definitional expansion of `uvarovSimplexFunctional`. -/
theorem uvarovSimplexFunctional_def (c : ℝ) :
    uvarovSimplexFunctional c = uvarovDiagFunctional
      (simplexFunctional (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 1 / 2))
      uvarovSimplexPts (fun _ ↦ c) := by rfl

/-- Inner-product representation of `uvarovSimplexFunctional c` on products `f * g`. -/
theorem uvarovSimplexFunctional_mul_eq_inner (c : ℝ) (f g : MvPolynomial (Fin 2) ℝ) :
    uvarovSimplexFunctional c (f * g) = uvarovInner
      (simplexFunctional (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 1 / 2))
      uvarovSimplexPts (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) f g := by
  have hdiag : Matrix.diagonal (fun _ : Fin 3 ↦ c) = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [uvarovSimplexFunctional_def, uvarovDiagFunctional_eq_uvarovInner, hdiag]

/-- `uvarovSimplexFunctional c` is reflexive for every `c : ℝ`. -/
theorem uvarovSimplexFunctional_isReflexive (c : ℝ) :
    IsReflexiveFunctional (uvarovSimplexFunctional c) :=
  uvarovDiagFunctional_isReflexive (simplexFunctional_isReflexive (by norm_num) (by norm_num))
    ((Matrix.isRevSymmVec_def _).mpr rfl) uvarovSimplexPts_coord_symm

/-- `uvarovSimplexFunctional c` is positive definite whenever `c ≥ 0`. -/
theorem uvarovSimplexFunctional_isPosDef {c : ℝ} (hc : 0 ≤ c) :
    IsPosDefFunctional (uvarovSimplexFunctional c) :=
  uvarovDiagFunctional_isPosDef (simplexFunctional_isPosDef (by norm_num) (by norm_num))
    uvarovSimplexPts fun _ ↦ hc

private theorem ortho_lt_of_monomial_local (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (p : MvPolynomial (Fin 2) ℝ) (ho : ∀ {a b : ℕ}, a + b < n → u (p * monomialBiv a b) = 0)
    {q : MvPolynomial (Fin 2) ℝ} (hq : q.totalDegree < n) : u (p * q) = 0 := by
  conv_lhs => rw [mvPolynomial_eq_sum_monomialBiv q]
  rw [Finset.mul_sum, map_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [show p * (MvPolynomial.C (q.coeff s) * monomialBiv (s 0) (s 1)) =
      q.coeff s • (p * monomialBiv (s 0) (s 1)) by rw [MvPolynomial.smul_eq_C_mul]; ring,
    map_smul, ho ((add_le_totalDegree (MvPolynomial.mem_support_iff.mp hs)).trans_lt hq), smul_zero]

/-- Degree-`0` Uvarov simplex MOPS vector `Q_0 = (1)`. -/
noncomputable def uvarovExampleQ0 : Fin 1 → MvPolynomial (Fin 2) ℝ := ![1]
/-- Definitional expansion of `uvarovExampleQ0`. -/
theorem uvarovExampleQ0_def : uvarovExampleQ0 = ![1] := by rfl

/-- Printed degree-`1` vector `(x - 10459 / 31361, y - 10459 / 31361)^T` (`c = 1`). -/
noncomputable def paperUvarovExampleQ1 : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![varX - MvPolynomial.C (10459 / 31361), varY - MvPolynomial.C (10459 / 31361)]
/-- Definitional expansion of `paperUvarovExampleQ1`. -/
theorem paperUvarovExampleQ1_def : paperUvarovExampleQ1 =
    ![varX - MvPolynomial.C (10459 / 31361), varY - MvPolynomial.C (10459 / 31361)] := by rfl

/-- Repaired degree-`1` Uvarov MOPS vector `(x - 10523 / 31537, y - 10523 / 31537)^T`
(`c = 1 / 2`). -/
noncomputable def uvarovExampleQ1 : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![varX - MvPolynomial.C (10523 / 31537), varY - MvPolynomial.C (10523 / 31537)]
/-- Definitional expansion of `uvarovExampleQ1`. -/
theorem uvarovExampleQ1_def : uvarovExampleQ1 =
    ![varX - MvPolynomial.C (10523 / 31537), varY - MvPolynomial.C (10523 / 31537)] := by rfl

/-- Printed degree-`2` Uvarov MOPS vector `Q_2` for `Λ = (1 / 2) I_3` (`c = 1 / 2`). -/
noncomputable def uvarovExampleQ2 : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![varX ^ 2 - MvPolynomial.C (320811709991693 / 321113175737485) * varX +
      MvPolynomial.C (36006461568 / 64222635147497) * varY +
      MvPolynomial.C (51957376 / 30832708855),
    varX * varY - MvPolynomial.C (5355008 / 7115240505) * (varX + varY) -
      MvPolynomial.C (69058048 / 92498126565),
    varY ^ 2 + MvPolynomial.C (36006461568 / 64222635147497) * varX -
      MvPolynomial.C (320811709991693 / 321113175737485) * varY +
      MvPolynomial.C (51957376 / 30832708855)]

/-- Definitional expansion of `uvarovExampleQ2`. -/
theorem uvarovExampleQ2_def : uvarovExampleQ2 =
    ![varX ^ 2 - MvPolynomial.C (320811709991693 / 321113175737485) * varX +
        MvPolynomial.C (36006461568 / 64222635147497) * varY +
        MvPolynomial.C (51957376 / 30832708855),
      varX * varY - MvPolynomial.C (5355008 / 7115240505) * (varX + varY) -
        MvPolynomial.C (69058048 / 92498126565),
      varY ^ 2 + MvPolynomial.C (36006461568 / 64222635147497) * varX -
        MvPolynomial.C (320811709991693 / 321113175737485) * varY +
        MvPolynomial.C (51957376 / 30832708855)] :=
  by rfl

private theorem degOneSymm_monic_and_reflexive (a : ℝ) :
    (∀ k, IsMonicBivPoly 1 k (![varX - MvPolynomial.C a, varY - MvPolynomial.C a] k)) ∧
      IsReflexivePolyVec ![varX - MvPolynomial.C a, varY - MvPolynomial.C a] := by
  refine ⟨fun k ↦ ?_, (isReflexivePolyVec_iff_swapVars _).mpr fun k ↦ by fin_cases k <;> simp⟩
  rw [isMonicBivPoly_iff_sub_mem (by omega), MvPolynomial.mem_restrictTotalDegree]
  fin_cases k <;> simp [canonicalBasisVec_apply, monomialBiv_def, ← map_neg, sub_eq_add_neg]

/-- `uvarovExampleQ0` has monic degree-`0` entries and is reflexive. -/
theorem uvarovExampleQ0_isMonic_and_reflexive :
    (∀ k, IsMonicBivPoly 0 k (uvarovExampleQ0 k)) ∧ IsReflexivePolyVec uvarovExampleQ0 :=
  ⟨fun k ↦ by fin_cases k; simp [uvarovExampleQ0_def, isMonicBivPoly_zero_iff],
   (isReflexivePolyVec_iff _).mpr fun k ↦ by fin_cases k; simp [uvarovExampleQ0_def]⟩

/-- `paperUvarovExampleQ1` has monic degree-`1` entries and is reflexive. -/
theorem paperUvarovExampleQ1_isMonic_and_reflexive :
    (∀ k, IsMonicBivPoly 1 k (paperUvarovExampleQ1 k)) ∧
      IsReflexivePolyVec paperUvarovExampleQ1 := degOneSymm_monic_and_reflexive _

/-- `uvarovExampleQ1` has monic degree-`1` entries and is reflexive. -/
theorem uvarovExampleQ1_isMonic_and_reflexive :
    (∀ k, IsMonicBivPoly 1 k (uvarovExampleQ1 k)) ∧ IsReflexivePolyVec uvarovExampleQ1 :=
  degOneSymm_monic_and_reflexive _

/-- `uvarovExampleQ2` is a reflexive polynomial vector. -/
theorem uvarovExampleQ2_isReflexive : IsReflexivePolyVec uvarovExampleQ2 := by
  rw [isReflexivePolyVec_iff_swapVars]; intro k; fin_cases k <;> (simp [uvarovExampleQ2_def]; ring)

/-- Every entry of `uvarovExampleQ2` is monic of degree `2`. -/
theorem uvarovExampleQ2_isMonic (k : Fin 3) : IsMonicBivPoly 2 k (uvarovExampleQ2 k) := by
  have h0 : IsMonicBivPoly 2 0 (uvarovExampleQ2 0) := by
    rw [isMonicBivPoly_iff_sub_mem (by omega), show uvarovExampleQ2 0 - canonicalBasisVec 2 0 =
        MvPolynomial.C (-(320811709991693 / 321113175737485)) * varX +
          MvPolynomial.C (36006461568 / 64222635147497) * varY +
          MvPolynomial.C (51957376 / 30832708855) by
        simp [uvarovExampleQ2_def, canonicalBasisVec_apply, monomialBiv_def]; ring]
    exact linear_mem_rtd_one _ _ _
  fin_cases k
  · exact h0
  · change IsMonicBivPoly 2 1 (uvarovExampleQ2 1)
    rw [isMonicBivPoly_iff_sub_mem (by omega), show uvarovExampleQ2 1 - canonicalBasisVec 2 1 =
        MvPolynomial.C (-(5355008 / 7115240505)) * varX +
          MvPolynomial.C (-(5355008 / 7115240505)) * varY +
          MvPolynomial.C (-(69058048 / 92498126565)) by
        simp [uvarovExampleQ2_def, canonicalBasisVec_apply, monomialBiv_def]; ring]
    exact linear_mem_rtd_one _ _ _
  · change IsMonicBivPoly 2 (0 : Fin 3).rev (uvarovExampleQ2 (0 : Fin 3).rev)
    rw [← (isReflexivePolyVec_iff_swapVars _).mp uvarovExampleQ2_isReflexive 0]
    exact h0.map_swapVars

private theorem biv_varX : varX = monomialBiv 1 0 := by simp [monomialBiv_def]
private theorem biv_varY : varY = monomialBiv 0 1 := by simp [monomialBiv_def]
private theorem biv_mon_pow (a b n : ℕ) :
    monomialBiv a b ^ n = monomialBiv (a * n) (b * n) := by
  simp [monomialBiv_def, mul_pow, ← pow_mul]
private theorem lin_C_mul (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (r : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) : u (MvPolynomial.C r * p) = r * u p := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
private theorem lin_C (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (r : ℝ) :
    u (MvPolynomial.C r) = r * u (monomialBiv 0 0) := by
  rw [← mul_one (MvPolynomial.C r), ← monomialBiv_zero_zero, lin_C_mul]

private noncomputable def uvarovMom (c : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 16 / 945 + 3 * c | 1, 0 | 0, 1 => 64 / 10395 + c | 2, 0 | 0, 2 => 128 / 45045 + c
  | 1, 1 => 256 / 135135 | 3, 0 | 0, 3 => 1024 / 675675 + c | 2, 1 | 1, 2 => 512 / 675675
  | _, _ => 0

private theorem uvarovSimplex_monomial (c : ℝ) {m n : ℕ} (hmn : m + n ≤ 3) :
    uvarovSimplexFunctional c (monomialBiv m n) = uvarovMom c m n := by
  let hα : (-1 : ℝ) < 1 := by norm_num
  let hγ : (-1 : ℝ) < 1 / 2 := by norm_num
  have href := (isReflexiveFunctional_def uvarovBase).mp (simplexFunctional_isReflexive hα hγ)
  have hl : ∀ x y : ℕ, uvarovBase (monomialBiv (x + 1) y) =
      ((x : ℝ) + 2) / (x + y + 11 / 2) * uvarovBase (monomialBiv x y) := fun x y ↦ by
    rw [uvarovBase, simplexMoment_succ_left hα hγ]; congr 1; ring
  have h00 : uvarovBase (monomialBiv 0 0) = 16 / 945 := simplexMoment_one_half_zero_zero
  have h10 : uvarovBase (monomialBiv 1 0) = 64 / 10395 := by rw [hl 0 0, h00]; norm_num
  have h20 : uvarovBase (monomialBiv 2 0) = 128 / 45045 := by rw [hl 1 0, h10]; norm_num
  have h11 : uvarovBase (monomialBiv 1 1) = 256 / 135135 := by rw [hl 0 1, href 0 1, h10]; norm_num
  have h30 : uvarovBase (monomialBiv 3 0) = 1024 / 675675 := by rw [hl 2 0, h20]; norm_num
  have h21 : uvarovBase (monomialBiv 2 1) = 512 / 675675 := by rw [hl 1 1, h11]; norm_num
  rw [uvarovSimplexFunctional, uvarovDiagFunctional_apply, Fin.sum_univ_three]
  have hm3 : m ≤ 3 := by omega
  have hn3 : n ≤ 3 := by omega
  interval_cases m <;> interval_cases n <;> try omega
  all_goals
    simp only [uvarovSimplexPts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_monomialBiv, uvarovMom]
    try rw [href 0 _]
    try rw [href 1 2]
    try rw [h00]
    try rw [h10]
    try rw [h20]
    try rw [h11]
    try rw [h30]
    try rw [h21]
    first | (norm_num; done) | (norm_num; ring)

private theorem uvarovSimplex_moment_checks :
    uvarovSimplexFunctional (1 / 2) (paperUvarovExampleQ1 0 * 1) ≠ 0 ∧
    (∀ k : Fin 2, uvarovSimplexFunctional 1 (paperUvarovExampleQ1 k * 1) = 0) ∧
    (∀ k : Fin 2, uvarovSimplexFunctional (1 / 2) (uvarovExampleQ1 k * monomialBiv 0 0) = 0) ∧
    (∀ k : Fin 2, ∀ {a b : ℕ}, a + b < 2 →
      uvarovSimplexFunctional (1 / 2) (uvarovExampleQ2 k.castSucc * monomialBiv a b) = 0) := by
  have hm := @uvarovSimplex_monomial
  have hu0 : ∀ c : ℝ, uvarovSimplexFunctional c 1 = 16 / 945 + 3 * c := fun c ↦ by
    rw [← monomialBiv_zero_zero, hm c (by omega)]; simp [uvarovMom]
  refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, fun k a b hab ↦ ?_⟩
  · simp (discharger := decide) [paperUvarovExampleQ1_def, sub_eq_add_neg, biv_varX, lin_C, hu0,
      hm, monomialBiv_zero_zero, uvarovMom]; norm_num
  · fin_cases k <;>
    · simp (discharger := decide) [paperUvarovExampleQ1_def, sub_eq_add_neg, biv_varX, biv_varY,
        lin_C, hu0, hm, monomialBiv_zero_zero, uvarovMom]; norm_num
  · fin_cases k <;>
    · simp (discharger := decide) [uvarovExampleQ1_def, sub_eq_add_neg, biv_varX, biv_varY,
        lin_C, hu0, hm, uvarovMom]; norm_num
  · have ha : a ≤ 1 := by omega
    have hb : b ≤ 1 := by omega
    have hk : k.castSucc = 0 ∨ k.castSucc = 1 := by fin_cases k <;> [left; right] <;> rfl
    rcases hk with hk | hk <;> rw [hk] <;> interval_cases a <;> interval_cases b <;> try omega
    all_goals
      simp only [uvarovExampleQ2_def, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg,
        add_mul, mul_add, neg_mul, mul_assoc, biv_varX, biv_varY, biv_mon_pow,
        monomialBiv_mul_monomialBiv, map_add, map_neg, lin_C_mul]
      simp (discharger := decide) only [hm, uvarovMom]; norm_num

private theorem uvarov_eq_mops_deg1 {c : ℝ} (hc : 0 ≤ c) {V : Fin 2 → MvPolynomial (Fin 2) ℝ}
    (hmon : ∀ k, IsMonicBivPoly 1 k (V k))
    (ho : ∀ k : Fin 2, uvarovSimplexFunctional c (V k * monomialBiv 0 0) = 0) :
    V = detConstructedPoly (uvarovSimplexFunctional c) 1 := by
  refine (prop_construction_of_pol (uvarovSimplexFunctional_isPosDef hc)).eq_of_monic_ortho_lt hmon
    fun k _ hq ↦ ortho_lt_of_monomial_local _ 1 _ (fun {a b} hab ↦ ?_) hq
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩; exact ho k

/-- Erratum counterexample: for `c = 1 / 2` (`Λ = (1 / 2) I_3`), `paperUvarovExampleQ1 0` is not
orthogonal to `1`. -/
theorem erratum_uvarovExampleQ1_not_ortho_half :
    uvarovSimplexFunctional (1 / 2) (paperUvarovExampleQ1 0 * 1) ≠ 0 :=
  uvarovSimplex_moment_checks.1

/-- At `c = 1` (`Λ = I_3`), `paperUvarovExampleQ1` is orthogonal to `1` and equals the degree-`1`
determinantal MOPS vector of `uvarovSimplexFunctional 1`. -/
theorem paperUvarovExampleQ1_ortho_unit :
    (∀ k : Fin 2, uvarovSimplexFunctional 1 (paperUvarovExampleQ1 k * 1) = 0) ∧
      paperUvarovExampleQ1 = detConstructedPoly (uvarovSimplexFunctional 1) 1 :=
  ⟨uvarovSimplex_moment_checks.2.1, uvarov_eq_mops_deg1 (by norm_num)
    paperUvarovExampleQ1_isMonic_and_reflexive.1
    fun k ↦ by simpa using uvarovSimplex_moment_checks.2.1 k⟩

/-- `uvarovExampleQ0` equals the degree-`0` MOPS vector of `uvarovSimplexFunctional (1 / 2)`. -/
theorem uvarovExampleQ0_eq_mops :
    uvarovExampleQ0 = detConstructedPoly (uvarovSimplexFunctional (1 / 2)) 0 := by
  funext k; fin_cases k; simp [uvarovExampleQ0_def]

/-- `uvarovExampleQ1` equals the degree-`1` MOPS vector of `uvarovSimplexFunctional (1 / 2)`. -/
theorem uvarovExampleQ1_eq_mops :
    uvarovExampleQ1 = detConstructedPoly (uvarovSimplexFunctional (1 / 2)) 1 :=
  uvarov_eq_mops_deg1 (by norm_num) uvarovExampleQ1_isMonic_and_reflexive.1
    uvarovSimplex_moment_checks.2.2.1

/-- `uvarovExampleQ2` equals the degree-`2` MOPS vector of `uvarovSimplexFunctional (1 / 2)`. -/
theorem uvarovExampleQ2_eq_mops :
    uvarovExampleQ2 = detConstructedPoly (uvarovSimplexFunctional (1 / 2)) 2 := by
  let U := uvarovSimplexFunctional (1 / 2)
  refine (prop_construction_of_pol (uvarovSimplexFunctional_isPosDef (c := 1 / 2)
    (by norm_num))).eq_of_monic_ortho_lt uvarovExampleQ2_isMonic
    fun k _ hq ↦ ortho_lt_of_monomial_local U 2 _ (fun {a b} hab ↦ ?_) hq
  fin_cases k
  · exact uvarovSimplex_moment_checks.2.2.2 0 hab
  · exact uvarovSimplex_moment_checks.2.2.2 1 hab
  · change U (uvarovExampleQ2 2 * monomialBiv a b) = 0
    have href := (isReflexiveFunctional_iff_swapVars U).mp (uvarovSimplexFunctional_isReflexive _)
    have hv := (isReflexivePolyVec_iff_swapVars uvarovExampleQ2).mp uvarovExampleQ2_isReflexive 0
    rw [← show swapVars (uvarovExampleQ2 0 * monomialBiv b a) = uvarovExampleQ2 2 * monomialBiv a b
      by rw [map_mul, swapVars_monomialBiv]; exact congrArg (· * monomialBiv a b) hv, href]
    exact uvarovSimplex_moment_checks.2.2.2 0 (by omega)

end Papers.arxiv_2310_08239
