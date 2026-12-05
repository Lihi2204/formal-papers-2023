module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leokadia Bialas-Ciez, Dimitri Jordan Kenne,
   Alvise Sommariva, Marco Vianello, "Chebyshev admissible meshes and Lebesgue constants of
   complex polynomial projections", arXiv:2311.06511 (arXiv:2311.06511v1),
   https://arxiv.org/abs/2311.06511v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06511.LagrangeVandermonde
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Discrete Weighted Least-Squares Polynomial Projections

This module formalizes the discrete weighted Hermitian inner product, Gram--Schmidt orthonormal
polynomial bases, reproducing kernels, and discrete weighted least-squares nodal projection
operators for `main.tex` (`arXiv:2311.06511v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Discrete weighted Hermitian inner product `discreteWeightedInner` and semi-norm squared
  `discreteWeightedNormSq`, sesquilinearity, conjugate symmetry, positive definiteness on
  `Polynomial.degreeLE ℂ n` for `n + 1 ≤ M` distinct nodes with positive weights, and
  existence of `ℓ²_W(Ξ)`-orthonormal polynomial bases via Gram--Schmidt.
* Reproducing kernel `reproducingKernel`, polynomial kernel `reproducingKernelPoly`, nodal
  least-squares generators `leastSquaresGenerator`, orthogonal expansion
  `discreteLeastSquaresPoly`, kernel-sum realization as `nodalProjCLM`,
  polynomial reproduction, and `IsNodalPolyProjection` without requiring positive weights when
  an orthonormal basis is supplied.
* Orthogonal Pythagorean identity, unique weighted `ℓ²_W(Ξ)` minimization, exact coincidence with
  Lagrange interpolation when `M = n + 1`, linear dependence of the least-squares generators when
  `M > n + 1`, and concrete positive and negative sharpness witnesses.

## Main declarations

* `Papers.arxiv_2311_06511.discreteWeightedInner`,
  `Papers.arxiv_2311_06511.discreteWeightedNormSq`,
  `Papers.arxiv_2311_06511.discreteWeightedNormSq_eq_zero_iff_of_degreeLE`,
  `Papers.arxiv_2311_06511.discreteWeightedInner_eq_zero_iff_of_degreeLE`,
  `Papers.arxiv_2311_06511.exists_discreteWeightedOrthonormalBasis`
* `Papers.arxiv_2311_06511.reproducingKernel`,
  `Papers.arxiv_2311_06511.reproducingKernelPoly`,
  `Papers.arxiv_2311_06511.leastSquaresGenerator`,
  `Papers.arxiv_2311_06511.discreteLeastSquaresPoly`,
  `Papers.arxiv_2311_06511.discreteLeastSquaresPoly_eq_nodal_kernelSum`,
  `Papers.arxiv_2311_06511.eval_discreteLeastSquaresPoly_eq_kernelSum`,
  `Papers.arxiv_2311_06511.discreteLeastSquaresPoly_toContinuousMapOn_eq_nodalProjCLM`,
  `Papers.arxiv_2311_06511.linearIndependent_of_discreteWeightedInner_orthonormal`,
  `Papers.arxiv_2311_06511.span_eq_degreeLE_of_discreteWeightedInner_orthonormal`,
  `Papers.arxiv_2311_06511.discreteLeastSquaresPoly_reproduces`,
  `Papers.arxiv_2311_06511.isPolyProjectionOn_discreteLeastSquares`,
  `Papers.arxiv_2311_06511.isNodalPolyProjection_discreteLeastSquares`
* `Papers.arxiv_2311_06511.discreteLeastSquares_pythagorean`,
  `Papers.arxiv_2311_06511.discreteLeastSquaresPoly_isUniqueMinimizer`,
  `Papers.arxiv_2311_06511.discreteLeastSquaresPoly_eq_lagrangeInterpolate_of_eq`,
  `Papers.arxiv_2311_06511.discreteLeastSquares_eq_lagrange_of_card_eq`,
  `Papers.arxiv_2311_06511.not_linearIndependent_leastSquaresGenerator_of_gt`
* `Papers.arxiv_2311_06511.discreteLeastSquares_const_two_nodes`,
  `Papers.arxiv_2311_06511.discreteWeightedInner_not_posDef_of_lt`,
  `Papers.arxiv_2311_06511.discreteWeightedInner_not_posDef_of_not_injective`

## Source correspondence

`main.tex` (`arXiv:2311.06511v1`):
* Remark 3, eq. `\label{ls}` (`main.tex:242-249`): `discreteWeightedInner`,
  `discreteWeightedNormSq`, `exists_discreteWeightedOrthonormalBasis`, `reproducingKernel`,
  `reproducingKernelPoly`, `leastSquaresGenerator`, `discreteLeastSquaresPoly`,
  `discreteLeastSquaresPoly_eq_nodal_kernelSum`, `isNodalPolyProjection_discreteLeastSquares`,
  `discreteLeastSquares_pythagorean`, `discreteLeastSquaresPoly_isUniqueMinimizer`,
  `discreteLeastSquaresPoly_eq_lagrangeInterpolate_of_eq`,
  `discreteLeastSquares_eq_lagrange_of_card_eq`,
  `not_linearIndependent_leastSquaresGenerator_of_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06511

open Bornology Metric Set Filter Topology
open scoped Polynomial

/-! ### 1. Discrete Weighted Hermitian Inner Product and Orthonormal Bases -/

section DiscreteWeightedInner

/-- The discrete weighted Hermitian inner product
`⟨f, g⟩_{ℓ²_W(Ξ)} = ∑ j, w j * f (ξ j) * conj (g (ξ j))` (linear in `f`, conjugate-linear in
`g`). -/
def discreteWeightedInner {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ) (f g : ℂ → ℂ) : ℂ :=
  ∑ j : Fin M, (w j : ℂ) * f (ξ j) * starRingEnd ℂ (g (ξ j))

/-- Definitional formula for `discreteWeightedInner`. -/
theorem discreteWeightedInner_def {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ) (f g : ℂ → ℂ) :
    discreteWeightedInner ξ w f g =
      ∑ j : Fin M, (w j : ℂ) * f (ξ j) * starRingEnd ℂ (g (ξ j)) := by
  rfl

/-- The discrete weighted squared `ℓ²_W(Ξ)` semi-norm `∑ j, w j * ‖f (ξ j)‖ ^ 2`. -/
noncomputable def discreteWeightedNormSq {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ) (f : ℂ → ℂ) :
    ℝ :=
  ∑ j : Fin M, w j * ‖f (ξ j)‖ ^ 2

/-- Definitional formula for `discreteWeightedNormSq`. -/
theorem discreteWeightedNormSq_def {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ) (f : ℂ → ℂ) :
    discreteWeightedNormSq ξ w f = ∑ j : Fin M, w j * ‖f (ξ j)‖ ^ 2 := by
  rfl

/-- Nonnegativity of `discreteWeightedNormSq` under nonnegative weights. -/
theorem discreteWeightedNormSq_nonneg {M : ℕ} (ξ : Fin M → ℂ) {w : Fin M → ℝ}
    (hw : ∀ j, 0 ≤ w j) (f : ℂ → ℂ) :
    0 ≤ discreteWeightedNormSq ξ w f :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sq_nonneg _)

/-- Self-inner product identity `⟨f, f⟩_{ℓ²_W(Ξ)} = ‖f‖²_{ℓ²_W(Ξ)}`. -/
theorem discreteWeightedInner_self_eq_normSq {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (f : ℂ → ℂ) :
    discreteWeightedInner ξ w f f = (discreteWeightedNormSq ξ w f : ℂ) := by
  simp only [discreteWeightedInner_def, discreteWeightedNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul,
    Complex.ofReal_pow]

/-- Conjugate symmetry of `discreteWeightedInner`. -/
theorem discreteWeightedInner_conj_symm {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (f g : ℂ → ℂ) :
    starRingEnd ℂ (discreteWeightedInner ξ w g f) = discreteWeightedInner ξ w f g := by
  simp only [discreteWeightedInner_def, map_sum, map_mul, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Left additivity of `discreteWeightedInner`. -/
theorem discreteWeightedInner_add_left {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (f₁ f₂ g : ℂ → ℂ) :
    discreteWeightedInner ξ w (f₁ + f₂) g =
      discreteWeightedInner ξ w f₁ g + discreteWeightedInner ξ w f₂ g := by
  simp only [discreteWeightedInner_def, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Left subtraction linearity of `discreteWeightedInner`. -/
theorem discreteWeightedInner_sub_left {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (f₁ f₂ g : ℂ → ℂ) :
    discreteWeightedInner ξ w (f₁ - f₂) g =
      discreteWeightedInner ξ w f₁ g - discreteWeightedInner ξ w f₂ g := by
  simp only [discreteWeightedInner_def, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Left scalar linearity of `discreteWeightedInner`. -/
theorem discreteWeightedInner_smul_left {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (c : ℂ) (f g : ℂ → ℂ) :
    discreteWeightedInner ξ w (c • f) g = c * discreteWeightedInner ξ w f g := by
  simp only [discreteWeightedInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right additivity of `discreteWeightedInner`. -/
theorem discreteWeightedInner_add_right {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (f g₁ g₂ : ℂ → ℂ) :
    discreteWeightedInner ξ w f (g₁ + g₂) =
      discreteWeightedInner ξ w f g₁ + discreteWeightedInner ξ w f g₂ := by
  simp only [discreteWeightedInner_def, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- Right subtraction linearity of `discreteWeightedInner`. -/
theorem discreteWeightedInner_sub_right {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (f g₁ g₂ : ℂ → ℂ) :
    discreteWeightedInner ξ w f (g₁ - g₂) =
      discreteWeightedInner ξ w f g₁ - discreteWeightedInner ξ w f g₂ := by
  simp only [discreteWeightedInner_def, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

/-- Right conjugate scalar linearity of `discreteWeightedInner`. -/
theorem discreteWeightedInner_smul_right {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (c : ℂ) (f g : ℂ → ℂ) :
    discreteWeightedInner ξ w f (c • g) = starRingEnd ℂ c * discreteWeightedInner ξ w f g := by
  simp only [discreteWeightedInner_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma discreteWeightedInner_sum_left {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (φ : ι → ℂ → ℂ) (g : ℂ → ℂ) :
    discreteWeightedInner ξ w (∑ k ∈ s, c k • φ k) g =
      ∑ k ∈ s, c k * discreteWeightedInner ξ w (φ k) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteWeightedInner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, discreteWeightedInner_add_left, discreteWeightedInner_smul_left,
      ih, Finset.sum_insert ha]

private lemma discreteWeightedInner_sum_right {M : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ℂ → ℂ) (φ : ι → ℂ → ℂ) :
    discreteWeightedInner ξ w f (∑ k ∈ s, c k • φ k) =
      ∑ k ∈ s, starRingEnd ℂ (c k) * discreteWeightedInner ξ w f (φ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteWeightedInner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, discreteWeightedInner_add_right, discreteWeightedInner_smul_right,
      ih, Finset.sum_insert ha]

/-- **Positive definiteness of `discreteWeightedNormSq` on `Polynomial.degreeLE ℂ n`**: when
`n + 1 ≤ M`, `ξ : Fin M → ℂ` is injective, and `∀ j, 0 < w j`, the squared semi-norm vanishes on
`p ∈ Polynomial.degreeLE ℂ n` if and only if `p = 0`. -/
theorem discreteWeightedNormSq_eq_zero_iff_of_degreeLE {M n : ℕ} (hnM : n + 1 ≤ M)
    {ξ : Fin M → ℂ} (hξ : Function.Injective ξ) {w : Fin M → ℝ} (hw : ∀ j, 0 < w j)
    {p : ℂ[X]} (hp : p ∈ Polynomial.degreeLE ℂ n) :
    discreteWeightedNormSq ξ w p.eval = 0 ↔ p = 0 := by
  constructor
  · intro h0
    rw [discreteWeightedNormSq_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _))] at h0
    have hpeval : ∀ j ∈ (Finset.univ : Finset (Fin M)), p.eval (ξ j) = 0 := by
      intro j hj
      have hj0 := mul_eq_zero.mp (h0 j hj)
      rcases hj0 with hw0 | hp0
      · exact False.elim ((hw j).ne' hw0)
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp0)
    have hdeg : p.degree < (Finset.univ : Finset (Fin M)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      rw [← Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLT] at hp
      exact hp.trans_le (Nat.cast_le.mpr hnM)
    exact Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hξ.injOn hdeg hpeval
  · rintro rfl
    simp [discreteWeightedNormSq_def]

/-- **Positive definiteness of `discreteWeightedInner` on `Polynomial.degreeLE ℂ n`**: when
`n + 1 ≤ M`, `ξ : Fin M → ℂ` is injective, and `∀ j, 0 < w j`, `⟨p, p⟩_{ℓ²_W(Ξ)} = 0` for
`p ∈ Polynomial.degreeLE ℂ n` if and only if `p = 0`. -/
theorem discreteWeightedInner_eq_zero_iff_of_degreeLE {M n : ℕ} (hnM : n + 1 ≤ M)
    {ξ : Fin M → ℂ} (hξ : Function.Injective ξ) {w : Fin M → ℝ} (hw : ∀ j, 0 < w j)
    {p : ℂ[X]} (hp : p ∈ Polynomial.degreeLE ℂ n) :
    discreteWeightedInner ξ w p.eval p.eval = 0 ↔ p = 0 := by
  rw [discreteWeightedInner_self_eq_normSq, Complex.ofReal_eq_zero]
  exact discreteWeightedNormSq_eq_zero_iff_of_degreeLE hnM hξ hw hp

/-- **Existence of an `ℓ²_W(Ξ)`-orthonormal basis of `Polynomial.degreeLE ℂ n`**: produced by
Gram--Schmidt orthonormalization with respect to `discreteWeightedInner`. -/
theorem exists_discreteWeightedOrthonormalBasis {M n : ℕ} (hnM : n + 1 ≤ M)
    {ξ : Fin M → ℂ} (hξ : Function.Injective ξ) {w : Fin M → ℝ} (hw : ∀ j, 0 < w j) :
    ∃ π : Fin (n + 1) → ℂ[X],
      (∀ k, π k ∈ Polynomial.degreeLE ℂ n) ∧
      (∀ k l, discreteWeightedInner ξ w (π k).eval (π l).eval = if k = l then 1 else 0) ∧
      LinearIndependent ℂ π ∧
      Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ n := by
  let V := Polynomial.degreeLE ℂ n
  let core : InnerProductSpace.Core ℂ V :=
    { inner := fun p q ↦ discreteWeightedInner ξ w q.1.eval p.1.eval
      conj_inner_symm := fun p q ↦ discreteWeightedInner_conj_symm ξ w q.1.eval p.1.eval
      re_inner_nonneg := fun p ↦ by
        rw [discreteWeightedInner_self_eq_normSq]
        exact discreteWeightedNormSq_nonneg ξ (fun j ↦ (hw j).le) p.1.eval
      add_left := fun p₁ p₂ q ↦ by
        have heq : (p₁ + p₂).1.eval = p₁.1.eval + p₂.1.eval := by
          ext z
          simp
        rw [heq]
        exact discreteWeightedInner_add_right ξ w q.1.eval p₁.1.eval p₂.1.eval
      smul_left := fun p q c ↦ by
        have heq : (c • p).1.eval = c • p.1.eval := by
          ext z
          simp
        rw [heq]
        exact discreteWeightedInner_smul_right ξ w c q.1.eval p.1.eval
      definite := fun p hp ↦
        Subtype.ext ((discreteWeightedInner_eq_zero_iff_of_degreeLE hnM hξ hw p.2).mp hp) }
  let : NormedAddCommGroup V := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore core.toCore
  let bLT : Module.Basis (Fin (n + 1)) ℂ (Polynomial.degreeLT ℂ (n + 1)) :=
    Polynomial.degreeLT.basis ℂ (n + 1)
  let b : Module.Basis (Fin (n + 1)) ℂ V :=
    bLT.map (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE)
  let πV : Fin (n + 1) → V := InnerProductSpace.gramSchmidtNormed ℂ b
  have hπV_ortho : Orthonormal ℂ πV :=
    InnerProductSpace.gramSchmidtNormed_orthonormal b.linearIndependent
  have hπV_li : LinearIndependent ℂ πV :=
    InnerProductSpace.gramSchmidtNormed_linearIndependent b.linearIndependent
  have hπV_span : Submodule.span ℂ (Set.range πV) = ⊤ := by
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt,
      b.span_eq]
  refine ⟨fun k ↦ (πV k).1, fun k ↦ (πV k).2, fun k l ↦ ?_, ?_, ?_⟩
  · have hkl : @inner ℂ V _ (πV l) (πV k) = if l = k then 1 else 0 :=
      (orthonormal_iff_ite.mp hπV_ortho) l k
    have hinner : @inner ℂ V _ (πV l) (πV k) =
        discreteWeightedInner ξ w (πV k).1.eval (πV l).1.eval := rfl
    rw [← hinner, hkl]
    by_cases h : k = l
    · simp [h]
    · simp [h, Ne.symm h]
  · exact hπV_li.map' V.subtype (Submodule.ker_subtype V)
  · have himg : (fun k ↦ (πV k).1) = V.subtype ∘ πV := rfl
    rw [himg, Set.range_comp, ← Submodule.map_span, hπV_span, Submodule.map_top,
      Submodule.range_subtype]

end DiscreteWeightedInner

/-! ### 2. Reproducing Kernel and Discrete Weighted Least-Squares Operator -/

section DiscreteLeastSquares

/-- The reproducing kernel `K_n(z, v) = ∑ k, (π k).eval z * conj ((π k).eval v)` associated
with a finite family of polynomials `π : Fin m → ℂ[X]`. -/
noncomputable def reproducingKernel {m : ℕ} (π : Fin m → ℂ[X]) (z v : ℂ) : ℂ :=
  ∑ k : Fin m, (π k).eval z * starRingEnd ℂ ((π k).eval v)

/-- Definitional formula for `reproducingKernel`. -/
theorem reproducingKernel_def {m : ℕ} (π : Fin m → ℂ[X]) (z v : ℂ) :
    reproducingKernel π z v = ∑ k : Fin m, (π k).eval z * starRingEnd ℂ ((π k).eval v) := by
  rfl

/-- The reproducing kernel in its first variable as a polynomial in `ℂ[X]`, namely
`∑ k, C (conj ((π k).eval v)) * π k`. -/
noncomputable def reproducingKernelPoly {m : ℕ} (π : Fin m → ℂ[X]) (v : ℂ) : ℂ[X] :=
  ∑ k : Fin m, Polynomial.C (starRingEnd ℂ ((π k).eval v)) * π k

/-- Definitional formula for `reproducingKernelPoly`. -/
theorem reproducingKernelPoly_def {m : ℕ} (π : Fin m → ℂ[X]) (v : ℂ) :
    reproducingKernelPoly π v =
      ∑ k : Fin m, Polynomial.C (starRingEnd ℂ ((π k).eval v)) * π k := by
  rfl

@[simp, grind =]
theorem reproducingKernelPoly_eval {m : ℕ} (π : Fin m → ℂ[X]) (z v : ℂ) :
    (reproducingKernelPoly π v).eval z = reproducingKernel π z v := by
  simp [reproducingKernelPoly, reproducingKernel, Polynomial.eval_finsetSum, mul_comm]

/-- Membership of `reproducingKernelPoly π v` in `Polynomial.degreeLE ℂ n`. -/
theorem reproducingKernelPoly_mem_degreeLE {m n : ℕ} {π : Fin m → ℂ[X]}
    (hπ : ∀ k, π k ∈ Polynomial.degreeLE ℂ n) (v : ℂ) :
    reproducingKernelPoly π v ∈ Polynomial.degreeLE ℂ n := by
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (hπ k)

/-- The `j`-th nodal generator polynomial `φ_j(z) = w_j K_n(z, ξ_j)` of the discrete weighted
least-squares operator. -/
noncomputable def leastSquaresGenerator {r m : ℕ} (ξ : Fin r → ℂ) (w : Fin r → ℝ)
    (π : Fin m → ℂ[X]) (j : Fin r) : ℂ[X] :=
  Polynomial.C (w j : ℂ) * reproducingKernelPoly π (ξ j)

/-- Definitional formula for `leastSquaresGenerator`. -/
theorem leastSquaresGenerator_def {r m : ℕ} (ξ : Fin r → ℂ) (w : Fin r → ℝ)
    (π : Fin m → ℂ[X]) (j : Fin r) :
    leastSquaresGenerator ξ w π j =
      Polynomial.C (w j : ℂ) * reproducingKernelPoly π (ξ j) := by
  rfl

@[simp, grind =]
theorem leastSquaresGenerator_eval {r m : ℕ} (ξ : Fin r → ℂ) (w : Fin r → ℝ)
    (π : Fin m → ℂ[X]) (j : Fin r) (z : ℂ) :
    (leastSquaresGenerator ξ w π j).eval z = (w j : ℂ) * reproducingKernel π z (ξ j) := by
  simp [leastSquaresGenerator]

/-- Membership of `leastSquaresGenerator ξ w π j` in `Polynomial.degreeLE ℂ n`. -/
theorem leastSquaresGenerator_mem_degreeLE {r m n : ℕ} (ξ : Fin r → ℂ) (w : Fin r → ℝ)
    {π : Fin m → ℂ[X]} (hπ : ∀ k, π k ∈ Polynomial.degreeLE ℂ n) (j : Fin r) :
    leastSquaresGenerator ξ w π j ∈ Polynomial.degreeLE ℂ n := by
  rw [leastSquaresGenerator_def, ← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (reproducingKernelPoly_mem_degreeLE hπ (ξ j))

/-- The discrete weighted least-squares polynomial `∑ k, C ⟨f, π k⟩_{ℓ²_W(Ξ)} * π k`. -/
noncomputable def discreteLeastSquaresPoly {M m : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (π : Fin m → ℂ[X]) (f : ℂ → ℂ) : ℂ[X] :=
  ∑ k : Fin m, Polynomial.C (discreteWeightedInner ξ w f (π k).eval) * π k

/-- Definitional formula for `discreteLeastSquaresPoly`. -/
theorem discreteLeastSquaresPoly_def {M m : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (π : Fin m → ℂ[X]) (f : ℂ → ℂ) :
    discreteLeastSquaresPoly ξ w π f =
      ∑ k : Fin m, Polynomial.C (discreteWeightedInner ξ w f (π k).eval) * π k := by
  rfl

/-- Membership of `discreteLeastSquaresPoly ξ w π f` in `Polynomial.degreeLE ℂ n`. -/
theorem discreteLeastSquaresPoly_mem_degreeLE {M m n : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    {π : Fin m → ℂ[X]} (hπ : ∀ k, π k ∈ Polynomial.degreeLE ℂ n) (f : ℂ → ℂ) :
    discreteLeastSquaresPoly ξ w π f ∈ Polynomial.degreeLE ℂ n := by
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (hπ k)

/-- **Kernel-sum representation**: the orthogonal expansion `∑ k, ⟨f, π k⟩ * π k` equals the
nodal kernel combination `∑ j, C (f (ξ j)) * leastSquaresGenerator ξ w π j`. -/
theorem discreteLeastSquaresPoly_eq_nodal_kernelSum {M m : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (π : Fin m → ℂ[X]) (f : ℂ → ℂ) :
    discreteLeastSquaresPoly ξ w π f =
      ∑ j : Fin M, Polynomial.C (f (ξ j)) * leastSquaresGenerator ξ w π j := by
  simp only [discreteLeastSquaresPoly_def, discreteWeightedInner_def, leastSquaresGenerator_def,
    reproducingKernelPoly_def, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul]
  ring

/-- Pointwise kernel-sum evaluation formula for `discreteLeastSquaresPoly`. -/
theorem eval_discreteLeastSquaresPoly_eq_kernelSum {M m : ℕ} (ξ : Fin M → ℂ) (w : Fin M → ℝ)
    (π : Fin m → ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :
    (discreteLeastSquaresPoly ξ w π f).eval z =
      ∑ j : Fin M, f (ξ j) * (w j : ℂ) * reproducingKernel π z (ξ j) := by
  rw [discreteLeastSquaresPoly_eq_nodal_kernelSum]
  simp [Polynomial.eval_finsetSum, mul_assoc]

/-- Realization of `discreteLeastSquaresPoly` as `nodalProjCLM` on `C(K, ℂ)` with generators
`leastSquaresGenerator (Subtype.val ∘ ξK) w π`. -/
theorem discreteLeastSquaresPoly_toContinuousMapOn_eq_nodalProjCLM {M m : ℕ} {K : Set ℂ}
    [CompactSpace K] (ξK : Fin M → K) (w : Fin M → ℝ) (π : Fin m → ℂ[X])
    (f : C(K, ℂ)) {g : ℂ → ℂ} (hg : ∀ j, g (ξK j).1 = f (ξK j)) :
    (discreteLeastSquaresPoly (Subtype.val ∘ ξK) w π g).toContinuousMapOn K =
      nodalProjCLM Finset.univ ξK (leastSquaresGenerator (Subtype.val ∘ ξK) w π) f := by
  rw [nodalProjCLM_def, nodalProjPoly_def, discreteLeastSquaresPoly_eq_nodal_kernelSum]
  refine congrArg (fun p : ℂ[X] ↦ p.toContinuousMapOn K) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [Function.comp_apply, hg j]

/-- Any `ℓ²_W(Ξ)`-orthonormal polynomial family `π : Fin m → ℂ[X]` is linearly independent over
`ℂ`. -/
theorem linearIndependent_of_discreteWeightedInner_orthonormal {M m : ℕ} {ξ : Fin M → ℂ}
    {w : Fin M → ℝ} {π : Fin m → ℂ[X]}
    (hπ_ortho : ∀ k l,
      discreteWeightedInner ξ w (π k).eval (π l).eval = if k = l then 1 else 0) :
    LinearIndependent ℂ π := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have heval : (∑ k : Fin m, c k • π k).eval = ∑ k : Fin m, c k • (π k).eval := by
    ext z
    simp [Polynomial.eval_finsetSum]
  have h0 : (∑ k : Fin m, c k • π k).eval = 0 := by
    rw [hc]
    ext z
    simp
  have hinner : discreteWeightedInner ξ w (∑ k : Fin m, c k • (π k).eval) (π l).eval = 0 := by
    rw [← heval, h0]
    simp [discreteWeightedInner_def]
  rw [discreteWeightedInner_sum_left] at hinner
  simpa [hπ_ortho] using hinner

/-- Any `n + 1`-element `ℓ²_W(Ξ)`-orthonormal family `π : Fin (n + 1) → ℂ[X]` inside
`Polynomial.degreeLE ℂ n` automatically spans `Polynomial.degreeLE ℂ n`. -/
theorem span_eq_degreeLE_of_discreteWeightedInner_orthonormal {M n : ℕ} {ξ : Fin M → ℂ}
    {w : Fin M → ℝ} {π : Fin (n + 1) → ℂ[X]}
    (hπ_mem : ∀ k, π k ∈ Polynomial.degreeLE ℂ n)
    (hπ_ortho : ∀ k l,
      discreteWeightedInner ξ w (π k).eval (π l).eval = if k = l then 1 else 0) :
    Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ n := by
  have hli : LinearIndependent ℂ π :=
    linearIndependent_of_discreteWeightedInner_orthonormal hπ_ortho
  have hle : Submodule.span ℂ (Set.range π) ≤ Polynomial.degreeLE ℂ n :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hπ_mem)
  let bLT : Module.Basis (Fin (n + 1)) ℂ (Polynomial.degreeLT ℂ (n + 1)) :=
    Polynomial.degreeLT.basis ℂ (n + 1)
  let b : Module.Basis (Fin (n + 1)) ℂ (Polynomial.degreeLE ℂ n) :=
    bLT.map (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE)
  have hfin : Module.Finite ℂ (Polynomial.degreeLE ℂ n) := Module.Finite.of_basis b
  have hfin_span : Module.finrank ℂ (Submodule.span ℂ (Set.range π)) = n + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfin_deg : Module.finrank ℂ (Polynomial.degreeLE ℂ n) = n + 1 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin_span.trans hfin_deg.symm)

private lemma finsupp_sum_smul_eq_sum_C_mul {m : ℕ} (π : Fin m → ℂ[X]) (c : Fin m →₀ ℂ) :
    (c.sum fun k a ↦ a • π k) = ∑ k : Fin m, Polynomial.C (c k) * π k := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul]

/-- **Polynomial reproduction for discrete weighted least squares**: if `π` is an
`ℓ²_W(Ξ)`-orthonormal basis spanning `Polynomial.degreeLE ℂ n`, then
`discreteLeastSquaresPoly ξ w π p.eval = p` for every `p ∈ Polynomial.degreeLE ℂ n`. -/
theorem discreteLeastSquaresPoly_reproduces {M n : ℕ} {ξ : Fin M → ℂ} {w : Fin M → ℝ}
    {π : Fin (n + 1) → ℂ[X]}
    (hπ_ortho : ∀ k l,
      discreteWeightedInner ξ w (π k).eval (π l).eval = if k = l then 1 else 0)
    (hπ_span : Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ n)
    {p : ℂ[X]} (hp : p ∈ Polynomial.degreeLE ℂ n) :
    discreteLeastSquaresPoly ξ w π p.eval = p := by
  rw [← hπ_span, Finsupp.mem_span_range_iff_exists_finsupp] at hp
  obtain ⟨c, rfl⟩ := hp
  have hsum_eq := finsupp_sum_smul_eq_sum_C_mul π c
  have heval : (c.sum fun k a ↦ a • π k).eval = ∑ k : Fin (n + 1), c k • (π k).eval := by
    rw [hsum_eq]
    ext z
    simp [Polynomial.eval_finsetSum]
  rw [discreteLeastSquaresPoly_def, heval, hsum_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [discreteWeightedInner_sum_left]
  have hcoord :
      ∑ k : Fin (n + 1), c k * discreteWeightedInner ξ w (π k).eval (π l).eval = c l := by
    simp only [hπ_ortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [hcoord]

/-- The nodal discrete weighted least-squares operator on `C(K, ℂ)` is a polynomial projection
onto `Polynomial.degreeLE ℂ n`. -/
theorem isPolyProjectionOn_discreteLeastSquares {M n : ℕ} {K : Set ℂ} [CompactSpace K]
    (ξK : Fin M → K) (w : Fin M → ℝ) {π : Fin (n + 1) → ℂ[X]}
    (hπ_ortho : ∀ k l,
      discreteWeightedInner (Subtype.val ∘ ξK) w (π k).eval (π l).eval =
        if k = l then 1 else 0)
    (hπ_span : Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ n) :
    IsPolyProjectionOn K n
      (nodalProjCLM Finset.univ ξK (leastSquaresGenerator (Subtype.val ∘ ξK) w π)) := by
  rw [isPolyProjectionOn_iff]
  intro p hp
  have hcongr : ∀ j : Fin M, p.eval (ξK j).1 = (p.toContinuousMapOn K) (ξK j) := fun _ ↦ rfl
  have hL := discreteLeastSquaresPoly_toContinuousMapOn_eq_nodalProjCLM ξK w π
    (p.toContinuousMapOn K) (g := p.eval) hcongr
  rw [← hL, discreteLeastSquaresPoly_reproduces hπ_ortho hπ_span hp]

/-- **Nodal polynomial projection theorem for discrete weighted least squares**: for injective
nodes `ξ : Fin M → K` on compact `K : Set ℂ`, weights `w : Fin M → ℝ`, and an
`ℓ²_W(Ξ)`-orthonormal family `π : Fin (n + 1) → ℂ[X]` inside `Polynomial.degreeLE ℂ n`, the
least-squares generators lie in `Polynomial.degreeLE ℂ n`, `π` spans `Polynomial.degreeLE ℂ n`,
and `leastSquaresGenerator (Subtype.val ∘ ξ) w π` defines an `IsNodalPolyProjection` on `C(K, ℂ)`.
-/
theorem isNodalPolyProjection_discreteLeastSquares {M n : ℕ} {K : Set ℂ} [CompactSpace K]
    {ξ : Fin M → K} (hξ : Function.Injective ξ) (w : Fin M → ℝ) {π : Fin (n + 1) → ℂ[X]}
    (hπ_mem : ∀ k, π k ∈ Polynomial.degreeLE ℂ n)
    (hπ_ortho : ∀ k l,
      discreteWeightedInner (Subtype.val ∘ ξ) w (π k).eval (π l).eval =
        if k = l then 1 else 0) :
    (∀ j, leastSquaresGenerator (Subtype.val ∘ ξ) w π j ∈ Polynomial.degreeLE ℂ n) ∧
      Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ n ∧
      IsNodalPolyProjection K n Finset.univ ξ (leastSquaresGenerator (Subtype.val ∘ ξ) w π) := by
  have hdeg : ∀ j, leastSquaresGenerator (Subtype.val ∘ ξ) w π j ∈ Polynomial.degreeLE ℂ n :=
    fun j ↦ leastSquaresGenerator_mem_degreeLE (Subtype.val ∘ ξ) w hπ_mem j
  have hspan : Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ n :=
    span_eq_degreeLE_of_discreteWeightedInner_orthonormal hπ_mem hπ_ortho
  have hgen_span :
      Submodule.span ℂ
          (leastSquaresGenerator (Subtype.val ∘ ξ) w π ''
            ((Finset.univ : Finset (Fin M)) : Set (Fin M))) =
        Polynomial.degreeLE ℂ n := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun p hp ↦ ?_
    · rintro _ ⟨j, _, rfl⟩
      exact hdeg j
    · have hrep := discreteLeastSquaresPoly_reproduces hπ_ortho hspan hp
      rw [← hrep, discreteLeastSquaresPoly_eq_nodal_kernelSum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_univ j, rfl⟩)
  refine ⟨hdeg, hspan, isNodalPolyProjection_iff.mpr ⟨hξ.injOn, fun j _ ↦ hdeg j, ?_, ?_⟩⟩
  · exact hgen_span
  · exact isPolyProjectionOn_discreteLeastSquares ξ w hπ_ortho hspan

end DiscreteLeastSquares

/-! ### 3. Pythagorean Uniqueness, Cardinality `M = n + 1`, and Linear Dependence -/

section LeastSquaresProperties

private lemma discreteWeightedInner_sub_leastSquares_eq_zero {M n : ℕ} {ξ : Fin M → ℂ}
    {w : Fin M → ℝ} {π : Fin (n + 1) → ℂ[X]}
    (hπ_ortho : ∀ k l,
      discreteWeightedInner ξ w (π k).eval (π l).eval = if k = l then 1 else 0)
    (hπ_span : Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ n)
    (f : ℂ → ℂ) {q : ℂ[X]} (hq : q ∈ Polynomial.degreeLE ℂ n) :
    discreteWeightedInner ξ w
      (fun z ↦ f z - (discreteLeastSquaresPoly ξ w π f).eval z) q.eval = 0 := by
  rw [← hπ_span, Finsupp.mem_span_range_iff_exists_finsupp] at hq
  obtain ⟨c, rfl⟩ := hq
  have heval : (c.sum fun k a ↦ a • π k).eval = ∑ l : Fin (n + 1), c l • (π l).eval := by
    rw [finsupp_sum_smul_eq_sum_C_mul π c]
    ext z
    simp [Polynomial.eval_finsetSum]
  rw [heval, discreteWeightedInner_sum_right]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hL : (discreteLeastSquaresPoly ξ w π f).eval =
      ∑ k : Fin (n + 1), discreteWeightedInner ξ w f (π k).eval • (π k).eval := by
    ext z
    simp [discreteLeastSquaresPoly_def, Polynomial.eval_finsetSum]
  have hsub : (fun z ↦ f z - (discreteLeastSquaresPoly ξ w π f).eval z) =
      f - (discreteLeastSquaresPoly ξ w π f).eval := rfl
  rw [hsub, discreteWeightedInner_sub_left, hL, discreteWeightedInner_sum_left]
  have hsum_k :
      ∑ k : Fin (n + 1),
        discreteWeightedInner ξ w f (π k).eval *
          discreteWeightedInner ξ w (π k).eval (π l).eval =
      discreteWeightedInner ξ w f (π l).eval := by
    simp only [hπ_ortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [hsum_k, sub_self, mul_zero]

/-- **Pythagorean identity for discrete weighted least squares**: for any `f : ℂ → ℂ` and any
`p ∈ Polynomial.degreeLE ℂ n`, the squared weighted error splits orthogonally at
`L_n f = discreteLeastSquaresPoly ξ w π f`. -/
theorem discreteLeastSquares_pythagorean {M n : ℕ} {ξ : Fin M → ℂ} {w : Fin M → ℝ}
    {π : Fin (n + 1) → ℂ[X]}
    (hπ_mem : ∀ k, π k ∈ Polynomial.degreeLE ℂ n)
    (hπ_ortho : ∀ k l,
      discreteWeightedInner ξ w (π k).eval (π l).eval = if k = l then 1 else 0)
    (hπ_span : Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ n)
    (f : ℂ → ℂ) {p : ℂ[X]} (hp : p ∈ Polynomial.degreeLE ℂ n) :
    discreteWeightedNormSq ξ w (fun z ↦ f z - p.eval z) =
      discreteWeightedNormSq ξ w (fun z ↦ f z - (discreteLeastSquaresPoly ξ w π f).eval z) +
        discreteWeightedNormSq ξ w
          (fun z ↦ (discreteLeastSquaresPoly ξ w π f).eval z - p.eval z) := by
  let Lf := discreteLeastSquaresPoly ξ w π f
  let u : ℂ → ℂ := fun z ↦ f z - Lf.eval z
  let v : ℂ → ℂ := fun z ↦ Lf.eval z - p.eval z
  have huv_eq : (fun z ↦ f z - p.eval z) = u + v := by
    ext z
    simp [u, v]
  have hv_poly : v = (Lf - p).eval := by
    ext z
    simp [v]
  have hLf_mem : Lf ∈ Polynomial.degreeLE ℂ n :=
    discreteLeastSquaresPoly_mem_degreeLE ξ w hπ_mem f
  have huv_orth : discreteWeightedInner ξ w u v = 0 := by
    rw [hv_poly]
    exact discreteWeightedInner_sub_leastSquares_eq_zero hπ_ortho hπ_span f (sub_mem hLf_mem hp)
  have hvu_orth : discreteWeightedInner ξ w v u = 0 := by
    rw [← discreteWeightedInner_conj_symm ξ w v u, huv_orth, map_zero]
  rw [← Complex.ofReal_inj]
  push_cast
  rw [← discreteWeightedInner_self_eq_normSq, ← discreteWeightedInner_self_eq_normSq,
    ← discreteWeightedInner_self_eq_normSq, huv_eq, discreteWeightedInner_add_left,
    discreteWeightedInner_add_right, discreteWeightedInner_add_right, huv_orth, hvu_orth]
  ring

/-- **Unique minimizer property of discrete weighted least squares**: when `n + 1 ≤ M`, `ξ` is
injective, and `∀ j, 0 < w j`, `discreteLeastSquaresPoly ξ w π f` is the unique polynomial in
`Polynomial.degreeLE ℂ n` minimizing `discreteWeightedNormSq ξ w (fun z ↦ f z - p.eval z)`. -/
theorem discreteLeastSquaresPoly_isUniqueMinimizer {M n : ℕ} (hnM : n + 1 ≤ M)
    {ξ : Fin M → ℂ} (hξ : Function.Injective ξ) {w : Fin M → ℝ} (hw : ∀ j, 0 < w j)
    {π : Fin (n + 1) → ℂ[X]}
    (hπ_mem : ∀ k, π k ∈ Polynomial.degreeLE ℂ n)
    (hπ_ortho : ∀ k l,
      discreteWeightedInner ξ w (π k).eval (π l).eval = if k = l then 1 else 0)
    (hπ_span : Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ n)
    (f : ℂ → ℂ) :
    (∀ p ∈ Polynomial.degreeLE ℂ n,
      discreteWeightedNormSq ξ w (fun z ↦ f z - (discreteLeastSquaresPoly ξ w π f).eval z) ≤
        discreteWeightedNormSq ξ w (fun z ↦ f z - p.eval z)) ∧
    (∀ p ∈ Polynomial.degreeLE ℂ n,
      discreteWeightedNormSq ξ w (fun z ↦ f z - p.eval z) ≤
        discreteWeightedNormSq ξ w (fun z ↦ f z - (discreteLeastSquaresPoly ξ w π f).eval z) →
      p = discreteLeastSquaresPoly ξ w π f) := by
  refine ⟨fun p hp ↦ ?_, fun p hp hle ↦ ?_⟩
  · rw [discreteLeastSquares_pythagorean hπ_mem hπ_ortho hπ_span f hp]
    exact le_add_of_nonneg_right (discreteWeightedNormSq_nonneg ξ (fun j ↦ (hw j).le) _)
  · have hpy := discreteLeastSquares_pythagorean hπ_mem hπ_ortho hπ_span f hp
    have hnn := discreteWeightedNormSq_nonneg ξ (fun j ↦ (hw j).le)
      (fun z ↦ (discreteLeastSquaresPoly ξ w π f).eval z - p.eval z)
    have hzero : discreteWeightedNormSq ξ w
        (fun z ↦ (discreteLeastSquaresPoly ξ w π f).eval z - p.eval z) = 0 := by
      linarith
    have heval : (fun z ↦ (discreteLeastSquaresPoly ξ w π f).eval z - p.eval z) =
        (discreteLeastSquaresPoly ξ w π f - p).eval := by
      ext z
      simp
    rw [heval] at hzero
    have hdiff := (discreteWeightedNormSq_eq_zero_iff_of_degreeLE hnM hξ hw
      (sub_mem (discreteLeastSquaresPoly_mem_degreeLE ξ w hπ_mem f) hp)).mp hzero
    exact (sub_eq_zero.mp hdiff).symm

/-- **Coincidence with Lagrange interpolation when `M = n + 1`**: for `n + 1` pairwise distinct
nodes `ξ : Fin (n + 1) → ℂ` and positive weights, `discreteLeastSquaresPoly` equals
`Lagrange.interpolate`, and the weighted reproducing-kernel generators equal the Lagrange basis
polynomials. -/
theorem discreteLeastSquaresPoly_eq_lagrangeInterpolate_of_eq {n : ℕ}
    {ξ : Fin (n + 1) → ℂ} (hξ : Function.Injective ξ) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    {π : Fin (n + 1) → ℂ[X]}
    (hπ_mem : ∀ k, π k ∈ Polynomial.degreeLE ℂ n)
    (hπ_ortho : ∀ k l,
      discreteWeightedInner ξ w (π k).eval (π l).eval = if k = l then 1 else 0)
    (hπ_span : Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ n)
    (f : ℂ → ℂ) :
    discreteLeastSquaresPoly ξ w π f =
      Lagrange.interpolate Finset.univ ξ (fun j ↦ f (ξ j)) ∧
    ∀ j : Fin (n + 1),
      Polynomial.C (w j : ℂ) * reproducingKernelPoly π (ξ j) =
        Lagrange.basis Finset.univ ξ j := by
  have hinterp : ∀ g : ℂ → ℂ,
      discreteLeastSquaresPoly ξ w π g =
        Lagrange.interpolate Finset.univ ξ (fun j ↦ g (ξ j)) := by
    intro g
    let q := Lagrange.interpolate Finset.univ ξ (fun j ↦ g (ξ j))
    have hq_mem : q ∈ Polynomial.degreeLE ℂ n := by
      rw [← Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLT]
      have hlt := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin (n + 1))))
        (fun j ↦ g (ξ j)) hξ.injOn
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      exact hlt
    have hq_norm : discreteWeightedNormSq ξ w (fun z ↦ g z - q.eval z) = 0 := by
      rw [discreteWeightedNormSq_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : q.eval (ξ j) = g (ξ j) :=
        Lagrange.eval_interpolate_at_node (fun k ↦ g (ξ k)) hξ.injOn (Finset.mem_univ j)
      rw [hj, sub_self, norm_zero, sq, mul_zero, mul_zero]
    have hmin := discreteLeastSquaresPoly_isUniqueMinimizer le_rfl hξ hw hπ_mem hπ_ortho hπ_span g
    have hnn := discreteWeightedNormSq_nonneg ξ (fun j ↦ (hw j).le)
      (fun z ↦ g z - (discreteLeastSquaresPoly ξ w π g).eval z)
    exact (hmin.2 q hq_mem (hq_norm.symm ▸ hnn)).symm
  refine ⟨hinterp f, fun j ↦ ?_⟩
  classical
  let δj : ℂ → ℂ := fun z ↦ if z = ξ j then 1 else 0
  have hδj := hinterp δj
  have hδjj : δj (ξ j) = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
  have hL_eq : discreteLeastSquaresPoly ξ w π δj =
      Polynomial.C (w j : ℂ) * reproducingKernelPoly π (ξ j) := by
    rw [discreteLeastSquaresPoly_eq_nodal_kernelSum]
    calc (∑ i : Fin (n + 1), Polynomial.C (δj (ξ i)) * leastSquaresGenerator ξ w π i)
        = Polynomial.C (δj (ξ j)) * leastSquaresGenerator ξ w π j := by
            refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij ↦ ?_
            have hne : ξ i ≠ ξ j := fun h ↦ hij (hξ h)
            simp [δj, hne]
      _ = Polynomial.C (w j : ℂ) * reproducingKernelPoly π (ξ j) := by
            simp [hδjj, leastSquaresGenerator_def]
  have hR_eq : Lagrange.interpolate Finset.univ ξ (fun i ↦ δj (ξ i)) =
      Lagrange.basis Finset.univ ξ j := by
    rw [Lagrange.interpolate_apply]
    calc (∑ i : Fin (n + 1), Polynomial.C (δj (ξ i)) * Lagrange.basis Finset.univ ξ i)
        = Polynomial.C (δj (ξ j)) * Lagrange.basis Finset.univ ξ j := by
            refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij ↦ ?_
            have hne : ξ i ≠ ξ j := fun h ↦ hij (hξ h)
            simp [δj, hne]
      _ = Lagrange.basis Finset.univ ξ j := by simp [hδjj]
  rw [← hL_eq, hδj, hR_eq]

/-- **Coincidence of nodal least-squares and Lagrange operators when `M = n + 1`**: for `n + 1`
pairwise distinct nodes `ξ : Fin (n + 1) → K` in compact `K : Set ℂ`, the nodal operator
`nodalProjCLM` induced by `leastSquaresGenerator` equals the Lagrange interpolation operator and
its generators equal `Lagrange.basis Finset.univ (Subtype.val ∘ ξ)`. -/
theorem discreteLeastSquares_eq_lagrange_of_card_eq {n : ℕ} {K : Set ℂ} [CompactSpace K]
    {ξ : Fin (n + 1) → K} (hξ : Function.Injective ξ) (w : Fin (n + 1) → ℝ)
    {π : Fin (n + 1) → ℂ[X]} (hπ_mem : ∀ k, π k ∈ Polynomial.degreeLE ℂ n)
    (hπ_ortho : ∀ k l,
      discreteWeightedInner (Subtype.val ∘ ξ) w (π k).eval (π l).eval =
        if k = l then 1 else 0) :
    nodalProjCLM Finset.univ ξ (leastSquaresGenerator (Subtype.val ∘ ξ) w π) =
      nodalProjCLM Finset.univ ξ (fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j) ∧
    leastSquaresGenerator (Subtype.val ∘ ξ) w π =
      Lagrange.basis Finset.univ (Subtype.val ∘ ξ) := by
  have hval_inj : Function.Injective (Subtype.val ∘ ξ) := Subtype.val_injective.comp hξ
  have hspan : Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ n :=
    span_eq_degreeLE_of_discreteWeightedInner_orthonormal hπ_mem hπ_ortho
  have hgen :
      leastSquaresGenerator (Subtype.val ∘ ξ) w π =
        Lagrange.basis Finset.univ (Subtype.val ∘ ξ) := by
    funext i
    have hi_mem : Lagrange.basis Finset.univ (Subtype.val ∘ ξ) i ∈ Polynomial.degreeLE ℂ n :=
      lagrangeBasis_mem_degreeLE hval_inj i
    have hrep := discreteLeastSquaresPoly_reproduces hπ_ortho hspan hi_mem
    rw [discreteLeastSquaresPoly_eq_nodal_kernelSum] at hrep
    have hsum :
        (∑ j : Fin (n + 1),
          Polynomial.C ((Lagrange.basis Finset.univ (Subtype.val ∘ ξ) i).eval (ξ j).1) *
            leastSquaresGenerator (Subtype.val ∘ ξ) w π j) =
          leastSquaresGenerator (Subtype.val ∘ ξ) w π i := by
      calc (∑ j : Fin (n + 1),
              Polynomial.C ((Lagrange.basis Finset.univ (Subtype.val ∘ ξ) i).eval (ξ j).1) *
                leastSquaresGenerator (Subtype.val ∘ ξ) w π j)
          = Polynomial.C ((Lagrange.basis Finset.univ (Subtype.val ∘ ξ) i).eval (ξ i).1) *
              leastSquaresGenerator (Subtype.val ∘ ξ) w π i := by
            refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ ?_
            have hzero :
                (Lagrange.basis Finset.univ (Subtype.val ∘ ξ) i).eval
                  ((Subtype.val ∘ ξ) j) = 0 :=
              Lagrange.eval_basis_of_ne hji.symm (Finset.mem_univ j)
            simp only [Function.comp_apply] at hzero
            simp [hzero]
        _ = leastSquaresGenerator (Subtype.val ∘ ξ) w π i := by
            have hone :
                (Lagrange.basis Finset.univ (Subtype.val ∘ ξ) i).eval
                  ((Subtype.val ∘ ξ) i) = 1 :=
              Lagrange.eval_basis_self hval_inj.injOn (Finset.mem_univ i)
            simp only [Function.comp_apply] at hone
            simp [hone]
    exact hsum.symm.trans hrep
  exact ⟨congrArg (nodalProjCLM Finset.univ ξ) hgen, hgen⟩

/-- **Linear dependence of oversampled least-squares generators**: when `n + 1 < M` and
`∀ k, π k ∈ Polynomial.degreeLE ℂ n`, the `M` generators `leastSquaresGenerator ξ w π` are
linearly dependent over `ℂ`. -/
theorem not_linearIndependent_leastSquaresGenerator_of_gt {M m n : ℕ} (hgt : n + 1 < M)
    (ξ : Fin M → ℂ) (w : Fin M → ℝ) {π : Fin m → ℂ[X]}
    (hπ_mem : ∀ k, π k ∈ Polynomial.degreeLE ℂ n) :
    ¬ LinearIndependent ℂ (leastSquaresGenerator ξ w π) := by
  intro hli
  let g : Fin M → Polynomial.degreeLE ℂ n :=
    fun j ↦ ⟨leastSquaresGenerator ξ w π j, leastSquaresGenerator_mem_degreeLE ξ w hπ_mem j⟩
  have hli_g : LinearIndependent ℂ g :=
    LinearIndependent.of_comp (Polynomial.degreeLE ℂ n).subtype hli
  let bLT : Module.Basis (Fin (n + 1)) ℂ (Polynomial.degreeLT ℂ (n + 1)) :=
    Polynomial.degreeLT.basis ℂ (n + 1)
  let b : Module.Basis (Fin (n + 1)) ℂ (Polynomial.degreeLE ℂ n) :=
    bLT.map (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE)
  have hfin : Module.Finite ℂ (Polynomial.degreeLE ℂ n) := Module.Finite.of_basis b
  have hcard_le : Fintype.card (Fin M) ≤ Module.finrank ℂ (Polynomial.degreeLE ℂ n) :=
    hli_g.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_eq_card_basis b, Fintype.card_fin] at hcard_le
  omega

end LeastSquaresProperties

/-! ### 4. Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Positive witness for discrete weighted least squares (`n = 0`, `M = 2`): at nodes `![-1, 1]`
with unit weights `![1, 1]`, `C (1 / Real.sqrt 2)` is an `ℓ²_W(Ξ)`-orthonormal basis of
`Polynomial.degreeLE ℂ 0`, and `discreteLeastSquaresPoly` evaluates to `(f (-1) + f 1) / 2`. -/
theorem discreteLeastSquares_const_two_nodes :
    let ξ : Fin 2 → ℂ := ![(-1 : ℂ), 1]
    let w : Fin 2 → ℝ := ![1, 1]
    let π : Fin 1 → ℂ[X] := fun _ ↦ Polynomial.C (1 / Real.sqrt 2 : ℂ)
    (∀ k l, discreteWeightedInner ξ w (π k).eval (π l).eval = if k = l then 1 else 0) ∧
    Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ 0 ∧
    (∀ f : ℂ → ℂ, (discreteLeastSquaresPoly ξ w π f).eval 0 = (f (-1) + f 1) / 2) := by
  intro ξ w π
  have hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hortho : ∀ k l,
      discreteWeightedInner ξ w (π k).eval (π l).eval = if k = l then 1 else 0 := by
    intro k l
    fin_cases k
    fin_cases l
    simp only [discreteWeightedInner_def, Fin.sum_univ_two, π, w, ξ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_one, one_mul, Polynomial.eval_C, one_div, map_inv₀,
      Complex.conj_ofReal, ↓reduceIte]
    have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * 2 = 1 := by
      rw [← mul_inv, hsqrt, inv_mul_cancel₀ (by norm_num)]
    calc (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹
        = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * 2 := by ring
      _ = 1 := h2
  have hspan : Submodule.span ℂ (Set.range π) = Polynomial.degreeLE ℂ 0 := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Polynomial.mem_degreeLE]
      exact Polynomial.degree_C_le
    · intro p hp
      rw [Polynomial.mem_degreeLE] at hp
      have hpC := Polynomial.eq_C_of_degree_le_zero hp
      rw [hpC]
      have hmem : Polynomial.C (1 / Real.sqrt 2 : ℂ) ∈ Submodule.span ℂ (Set.range π) :=
        Submodule.subset_span ⟨0, rfl⟩
      have hscale : Polynomial.C (p.coeff 0) =
          (p.coeff 0 * Real.sqrt 2) • Polynomial.C (1 / Real.sqrt 2 : ℂ) := by
        rw [Polynomial.smul_eq_C_mul, ← map_mul]
        congr 1
        have hsq_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
        field_simp [hsq_ne]
      rw [hscale]
      exact Submodule.smul_mem _ _ hmem
  refine ⟨hortho, hspan, fun f ↦ ?_⟩
  simp only [discreteLeastSquaresPoly_def, Fin.sum_univ_one, Fin.isValue,
    discreteWeightedInner_def, Fin.sum_univ_two, ξ, w, π, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.ofReal_one, one_mul, Polynomial.eval_C,
    one_div, map_inv₀, Complex.conj_ofReal, Polynomial.eval_mul]
  calc (f (-1) * (Real.sqrt 2 : ℂ)⁻¹ + f 1 * (Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹
      = (f (-1) + f 1) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
    _ = (f (-1) + f 1) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ := by rw [mul_inv]
    _ = (f (-1) + f 1) / 2 := by rw [hsqrt, div_eq_mul_inv]

/-- Negative witness: discrete weighted inner product fails positive definiteness on
`Polynomial.degreeLE ℂ 1` when `M = 1 < n + 1 = 2`. -/
theorem discreteWeightedInner_not_posDef_of_lt :
    (Polynomial.X : ℂ[X]) ∈ Polynomial.degreeLE ℂ 1 ∧
      (Polynomial.X : ℂ[X]) ≠ 0 ∧
      discreteWeightedInner ![0] ![1]
        (Polynomial.X : ℂ[X]).eval (Polynomial.X : ℂ[X]).eval = 0 := by
  refine ⟨?_, Polynomial.X_ne_zero, ?_⟩
  · rw [Polynomial.mem_degreeLE, Polynomial.degree_X]
  · simp [discreteWeightedInner_def]

/-- Negative witness: discrete weighted inner product fails positive definiteness on
`Polynomial.degreeLE ℂ 1` even when `M = 2 ≥ n + 1` if the nodes are not injective. -/
theorem discreteWeightedInner_not_posDef_of_not_injective :
    (Polynomial.X : ℂ[X]) ∈ Polynomial.degreeLE ℂ 1 ∧
      (Polynomial.X : ℂ[X]) ≠ 0 ∧
      discreteWeightedInner ![0, 0] ![1, 1]
        (Polynomial.X : ℂ[X]).eval (Polynomial.X : ℂ[X]).eval = 0 := by
  refine ⟨?_, Polynomial.X_ne_zero, ?_⟩
  · rw [Polynomial.mem_degreeLE, Polynomial.degree_X]
  · simp [discreteWeightedInner_def]

end Witnesses

end Papers.arxiv_2311_06511
end
