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

public import Papers.arxiv_2311_06511.NodalProjections
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Vandermonde-Like Matrices, Lagrange Projections, and Approximate Fekete Systems

This module formalizes the Vandermonde-like matrix infrastructure, the Lagrange fundamental
polynomial determinant-ratio representation and nodal projection properties, and the rectangular
full-column-rank and sparse transpose-system results underlying approximate Fekete point
extraction for `main.tex` (`arXiv:2311.06511v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* General Vandermonde-like collocation matrices `vandermondeLike` with respect to polynomial bases
  of `Polynomial.degreeLE ℂ n`, node injectivity from nonvanishing determinants, and unit
  determinant invertibility for distinct interpolation nodes.
* Determinant-ratio formula for fundamental Lagrange polynomials, degree and
  spanning properties of Lagrange bases without requiring `IsPolynomiallyDetermining K`, unique
  polynomial interpolation, and `IsNodalPolyProjection` for Lagrange nodal operators.
* Full column injectivity, exact rank `n + 1`, transpose surjectivity, and sparse basic solutions
  to `V_n^T u = b` for approximate Fekete point extraction.
* Concrete positive and negative witnesses: exact Lebesgue constant `Real.sqrt 2` for linear
  Lagrange interpolation at `{-1, 1}` on the closed unit disk, vanishing determinant for
  coincident nodes, and rank failure when `M < n + 1`.

## Main declarations

* `Papers.arxiv_2311_06511.vandermondeLike`,
  `Papers.arxiv_2311_06511.vandermondeLike_def`,
  `Papers.arxiv_2311_06511.vandermondeLike_apply`,
  `Papers.arxiv_2311_06511.injective_of_det_vandermondeLike_ne_zero`,
  `Papers.arxiv_2311_06511.isUnit_det_vandermondeLike`,
  `Papers.arxiv_2311_06511.isUnit_det_vandermondeLike_of_basis`
* `Papers.arxiv_2311_06511.eval_lagrangeBasis_eq_det_div_vandermondeLike`,
  `Papers.arxiv_2311_06511.lagrangeBasis_mem_degreeLE`,
  `Papers.arxiv_2311_06511.linearIndependent_lagrangeBasis`,
  `Papers.arxiv_2311_06511.span_lagrangeBasis_eq_degreeLE`,
  `Papers.arxiv_2311_06511.lagrangeNodalProjPoly_eq_interpolate`,
  `Papers.arxiv_2311_06511.eval_lagrangeNodalProjPoly_at_node`,
  `Papers.arxiv_2311_06511.existsUnique_interpolant_degreeLE`,
  `Papers.arxiv_2311_06511.isPolyProjectionOn_lagrange`,
  `Papers.arxiv_2311_06511.isNodalPolyProjection_lagrange`
* `Papers.arxiv_2311_06511.vandermondeLike_mulVec_injective`,
  `Papers.arxiv_2311_06511.vandermondeLike_rank_eq`,
  `Papers.arxiv_2311_06511.vandermondeLike_transpose_mulVec_surjective`,
  `Papers.arxiv_2311_06511.exists_sparse_solution_vandermondeLike_transpose`,
  `Papers.arxiv_2311_06511.approxFekete_sparse_system_solution`
* `Papers.arxiv_2311_06511.norm_nodalProjCLM_linear_endpoints_closedBall`,
  `Papers.arxiv_2311_06511.det_vandermondeLike_coincident_eq_zero`,
  `Papers.arxiv_2311_06511.not_injective_and_not_surjective_vandermondeLike_of_lt`

## Source correspondence

`main.tex` (`arXiv:2311.06511v1`):
* Remark 3, eq. `\label{interp}` (`main.tex:235-241`):
  `vandermondeLike`, `isUnit_det_vandermondeLike`,
  `eval_lagrangeBasis_eq_det_div_vandermondeLike`, `lagrangeNodalProjPoly_eq_interpolate`,
  `existsUnique_interpolant_degreeLE`, `isPolyProjectionOn_lagrange`,
  `isNodalPolyProjection_lagrange`.
* Section 2, eq. `\label{afp}` (`main.tex:311-317`):
  `vandermondeLike_mulVec_injective`, `vandermondeLike_rank_eq`,
  `vandermondeLike_transpose_mulVec_surjective`,
  `exists_sparse_solution_vandermondeLike_transpose`, `approxFekete_sparse_system_solution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06511

open Bornology Metric Set Filter Topology
open scoped Polynomial Matrix

/-! ### 1. Vandermonde-Like Matrices and Invertibility -/

section VandermondeLike

/-- The Vandermonde-like collocation matrix `Matrix.of fun i j ↦ (p j).eval (ξ i)` for a
family of polynomials `p : Fin m → ℂ[X]` and nodes `ξ : ι → ℂ`. -/
noncomputable def vandermondeLike {ι : Type*} {m : ℕ} (p : Fin m → ℂ[X]) (ξ : ι → ℂ) :
    Matrix ι (Fin m) ℂ :=
  Matrix.of fun i j ↦ (p j).eval (ξ i)

/-- Definitional formula for `vandermondeLike`. -/
theorem vandermondeLike_def {ι : Type*} {m : ℕ} (p : Fin m → ℂ[X]) (ξ : ι → ℂ) :
    vandermondeLike p ξ = Matrix.of fun i j ↦ (p j).eval (ξ i) := by
  rfl

@[simp, grind =]
theorem vandermondeLike_apply {ι : Type*} {m : ℕ} (p : Fin m → ℂ[X]) (ξ : ι → ℂ)
    (i : ι) (j : Fin m) :
    vandermondeLike p ξ i j = (p j).eval (ξ i) := by
  rfl

/-- Any node tuple `ξ : Fin m → ℂ` whose Vandermonde-like matrix has nonzero determinant is
injective. -/
theorem injective_of_det_vandermondeLike_ne_zero {m : ℕ} {p : Fin m → ℂ[X]}
    {ξ : Fin m → ℂ} (hdet : (vandermondeLike p ξ).det ≠ 0) : Function.Injective ξ := by
  intro i j hij
  by_contra hne
  refine hdet (Matrix.det_zero_of_row_eq hne (funext fun k ↦ ?_))
  simp [vandermondeLike_apply, hij]

/-- **Invertibility of Vandermonde-like matrices**: if `p : Fin (n + 1) → ℂ[X]` is linearly
independent in `Polynomial.degreeLE ℂ n` and `ξ : Fin (n + 1) → ℂ` is injective, then
`(vandermondeLike p ξ).det` is a unit (nonzero). -/
theorem isUnit_det_vandermondeLike {n : ℕ} {p : Fin (n + 1) → ℂ[X]}
    (hli : LinearIndependent ℂ p) (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n)
    {ξ : Fin (n + 1) → ℂ} (hξ : Function.Injective ξ) :
    IsUnit (vandermondeLike p ξ).det := by
  rw [isUnit_iff_ne_zero]
  by_contra hdet
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let q : ℂ[X] := ∑ j : Fin (n + 1), Polynomial.C (c j) * p j
  have hq_deg : q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin, ← Polynomial.mem_degreeLT,
      Polynomial.degreeLT_succ_eq_degreeLE]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hdeg j)
  have hq_eval : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), q.eval (ξ i) = 0 := by
    intro i _
    have hi := congrFun hc_mul i
    simpa [q, Matrix.mulVec, dotProduct, vandermondeLike_apply, Polynomial.eval_finsetSum,
      mul_comm] using hi
  have hq_zero : q = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hξ.injOn hq_deg hq_eval
  have hsum : ∑ j : Fin (n + 1), c j • p j = 0 := by
    simpa only [q, Polynomial.smul_eq_C_mul] using hq_zero
  exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c hsum))

/-- Invertibility of `vandermondeLike` for any bundled basis of `Polynomial.degreeLE ℂ n`. -/
theorem isUnit_det_vandermondeLike_of_basis {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ (Polynomial.degreeLE ℂ n))
    {ξ : Fin (n + 1) → ℂ} (hξ : Function.Injective ξ) :
    IsUnit (vandermondeLike (fun j ↦ (b j).1) ξ).det := by
  refine isUnit_det_vandermondeLike ?_ (fun j ↦ (b j).2) hξ
  exact b.linearIndependent.map' (Polynomial.degreeLE ℂ n).subtype (Submodule.ker_subtype _)

end VandermondeLike

/-! ### 2. Lagrange Basis Determinant-Ratio Formula and Nodal Projections -/

section LagrangeProjection

/-- **Determinant-ratio formula for Lagrange fundamental polynomials**: for any linearly
independent family `p : Fin (n + 1) → ℂ[X]` in `Polynomial.degreeLE ℂ n`, injective nodes
`ξ : Fin (n + 1) → ℂ`, and `j : Fin (n + 1)`,
`(Lagrange.basis Finset.univ ξ j).eval z =
(vandermondeLike p (Function.update ξ j z)).det / (vandermondeLike p ξ).det`. -/
theorem eval_lagrangeBasis_eq_det_div_vandermondeLike {n : ℕ} {p : Fin (n + 1) → ℂ[X]}
    (hli : LinearIndependent ℂ p) (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n)
    {ξ : Fin (n + 1) → ℂ} (hξ : Function.Injective ξ) (j : Fin (n + 1)) (z : ℂ) :
    (Lagrange.basis Finset.univ ξ j).eval z =
      (vandermondeLike p (Function.update ξ j z)).det / (vandermondeLike p ξ).det := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := vandermondeLike p ξ
  have hA_det : A.det ≠ 0 := (isUnit_det_vandermondeLike hli hdeg hξ).ne_zero
  let c : Fin (n + 1) → ℂ := fun k ↦ (A.updateRow j (Pi.single k (1 : ℂ))).det
  let P : ℂ[X] := ∑ k : Fin (n + 1), Polynomial.C (c k) * p k
  have hupd_eq : ∀ w : ℂ,
      vandermondeLike p (Function.update ξ j w) = A.updateRow j (fun k ↦ (p k).eval w) := by
    intro w
    ext i k
    by_cases hi : i = j
    · subst hi; simp [A]
    · simp [A, hi]
  have hP_eval : ∀ w : ℂ, P.eval w = (vandermondeLike p (Function.update ξ j w)).det := by
    intro w
    rw [hupd_eq w, ← Matrix.cramer_transpose_apply]
    have hv : (fun k : Fin (n + 1) ↦ (p k).eval w) =
        ∑ k : Fin (n + 1), (p k).eval w • Pi.single k (1 : ℂ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    have hmap : Matrix.cramer A.transpose (fun k : Fin (n + 1) ↦ (p k).eval w) =
        ∑ k : Fin (n + 1), (p k).eval w • Matrix.cramer A.transpose (Pi.single k (1 : ℂ)) := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul]
    have hj := congrFun hmap j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_transpose_apply] at hj
    rw [Matrix.cramer_transpose_apply, hj]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, c, mul_comm]
  have hP_mem : P ∈ Polynomial.degreeLE ℂ n := by
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hdeg k)
  let Q : ℂ[X] := Polynomial.C A.det⁻¹ * P
  have hQ_deg : Q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin, ← Polynomial.mem_degreeLT,
      Polynomial.degreeLT_succ_eq_degreeLE]
    dsimp only [Q]
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hP_mem
  have hQ_eval : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      Q.eval (ξ i) = (Lagrange.basis Finset.univ ξ j).eval (ξ i) := by
    intro i _
    rw [Polynomial.eval_mul, Polynomial.eval_C, hP_eval (ξ i)]
    by_cases hij : i = j
    · subst hij
      have hupd_self : Function.update ξ i (ξ i) = ξ := Function.update_eq_self i ξ
      rw [hupd_self, inv_mul_cancel₀ hA_det,
        Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ i)]
    · have hrow : (vandermondeLike p (Function.update ξ j (ξ i))).det = 0 := by
        refine Matrix.det_zero_of_row_eq (i := j) (j := i) (Ne.symm hij) (funext fun k ↦ ?_)
        simp [vandermondeLike_apply, hij]
      rw [hrow, mul_zero, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]
  have hbasis_deg : (Lagrange.basis Finset.univ ξ j).degree <
      (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Lagrange.degree_basis hξ.injOn (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
  have hQ_eq : Q = Lagrange.basis Finset.univ ξ j :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hξ.injOn hQ_deg hbasis_deg hQ_eval
  have hz := congrArg (fun q : ℂ[X] ↦ q.eval z) hQ_eq
  rw [← hz]
  simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, hP_eval z, div_eq_inv_mul, A]

/-- Each Lagrange fundamental polynomial at `n + 1` pairwise distinct nodes lies in
`Polynomial.degreeLE ℂ n`. -/
theorem lagrangeBasis_mem_degreeLE {n : ℕ} {ξ : Fin (n + 1) → ℂ} (hξ : Function.Injective ξ)
    (j : Fin (n + 1)) :
    Lagrange.basis Finset.univ ξ j ∈ Polynomial.degreeLE ℂ n := by
  rw [Polynomial.mem_degreeLE, Lagrange.degree_basis hξ.injOn (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- The Lagrange fundamental polynomials at `n + 1` pairwise distinct nodes are linearly
independent over `ℂ`. -/
theorem linearIndependent_lagrangeBasis {n : ℕ} {ξ : Fin (n + 1) → ℂ}
    (hξ : Function.Injective ξ) :
    LinearIndependent ℂ (fun j ↦ Lagrange.basis Finset.univ ξ j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrArg (fun q : ℂ[X] ↦ q.eval (ξ i)) hc
  simp only [Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_zero] at hi
  rw [Finset.sum_eq_single i] at hi
  · rw [Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ i), mul_one] at hi
    exact hi
  · intro j _ hji
    rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), mul_zero]
  · intro hi_mem
    exact False.elim (hi_mem (Finset.mem_univ i))

/-- The Lagrange fundamental polynomials at `n + 1` pairwise distinct nodes span
`Polynomial.degreeLE ℂ n` (without assuming `IsPolynomiallyDetermining K`). -/
theorem span_lagrangeBasis_eq_degreeLE {n : ℕ} {ξ : Fin (n + 1) → ℂ}
    (hξ : Function.Injective ξ) :
    Submodule.span ℂ (Set.range fun j ↦ Lagrange.basis Finset.univ ξ j) =
      Polynomial.degreeLE ℂ n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun p hp ↦ ?_
  · rintro _ ⟨j, rfl⟩
    exact lagrangeBasis_mem_degreeLE hξ j
  · have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin, ← Polynomial.mem_degreeLT,
        Polynomial.degreeLT_succ_eq_degreeLE]
      exact hp
    rw [Lagrange.eq_interpolate hξ.injOn hdeg, Lagrange.interpolate_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Identification of the Lagrange nodal polynomial with `Lagrange.interpolate`. -/
theorem lagrangeNodalProjPoly_eq_interpolate {K : Set ℂ} {n : ℕ} (ξ : Fin (n + 1) → K)
    (f : C(K, ℂ)) :
    nodalProjPoly Finset.univ ξ (fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j) f =
      Lagrange.interpolate Finset.univ (Subtype.val ∘ ξ) (fun j ↦ f (ξ j)) := by
  rw [nodalProjPoly_def]
  rfl

/-- Evaluation at a node for the Lagrange nodal polynomial. -/
theorem eval_lagrangeNodalProjPoly_at_node {K : Set ℂ} {n : ℕ} {ξ : Fin (n + 1) → K}
    (hξ : Function.Injective ξ) (f : C(K, ℂ)) (i : Fin (n + 1)) :
    (nodalProjPoly Finset.univ ξ
      (fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j) f).eval (ξ i).1 = f (ξ i) := by
  have hval_inj : Function.Injective (Subtype.val ∘ ξ) := Subtype.val_injective.comp hξ
  rw [lagrangeNodalProjPoly_eq_interpolate]
  exact Lagrange.eval_interpolate_at_node (fun j ↦ f (ξ j)) hval_inj.injOn (Finset.mem_univ i)

/-- Unique existence of the degree-`n` polynomial interpolant at `n + 1` pairwise distinct nodes
in `K`. -/
theorem existsUnique_interpolant_degreeLE {K : Set ℂ} {n : ℕ} {ξ : Fin (n + 1) → K}
    (hξ : Function.Injective ξ) (f : C(K, ℂ)) :
    ∃! q : ℂ[X], q ∈ Polynomial.degreeLE ℂ n ∧ ∀ i : Fin (n + 1), q.eval (ξ i).1 = f (ξ i) := by
  have hval_inj : Function.Injective (Subtype.val ∘ ξ) := Subtype.val_injective.comp hξ
  let q₀ := nodalProjPoly Finset.univ ξ (fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j) f
  have hq₀_deg : q₀ ∈ Polynomial.degreeLE ℂ n := by
    rw [← Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLT]
    have hlt := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin (n + 1))))
      (fun j ↦ f (ξ j)) hval_inj.injOn
    simpa [q₀, lagrangeNodalProjPoly_eq_interpolate] using hlt
  refine ⟨q₀, ⟨hq₀_deg, eval_lagrangeNodalProjPoly_at_node hξ f⟩, ?_⟩
  rintro q ⟨hq_deg, hq_eval⟩
  rw [← Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLT] at hq_deg
  dsimp only [q₀]
  rw [lagrangeNodalProjPoly_eq_interpolate]
  exact Lagrange.eq_interpolate_of_eval_eq (fun j ↦ f (ξ j)) hval_inj.injOn
    (by simpa using hq_deg) fun i _ ↦ hq_eval i

/-- The Lagrange nodal operator on `C(K, ℂ)` is a polynomial projection onto
`Polynomial.degreeLE ℂ n`. -/
theorem isPolyProjectionOn_lagrange {K : Set ℂ} [CompactSpace K] {n : ℕ}
    {ξ : Fin (n + 1) → K} (hξ : Function.Injective ξ) :
    IsPolyProjectionOn K n
      (nodalProjCLM Finset.univ ξ (fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j)) := by
  rw [isPolyProjectionOn_iff]
  intro p hp
  have hval_inj : Function.Injective (Subtype.val ∘ ξ) := Subtype.val_injective.comp hξ
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin, ← Polynomial.mem_degreeLT,
      Polynomial.degreeLT_succ_eq_degreeLE]
    exact hp
  rw [nodalProjCLM_def, lagrangeNodalProjPoly_eq_interpolate]
  have hinterp : Lagrange.interpolate Finset.univ (Subtype.val ∘ ξ)
      (fun j ↦ (p.toContinuousMapOn K) (ξ j)) = p :=
    (Lagrange.eq_interpolate hval_inj.injOn hdeg).symm
  rw [hinterp]

/-- The Lagrange nodal operator on `C(K, ℂ)` at `n + 1` pairwise distinct nodes is a nodal
polynomial projection (`IsNodalPolyProjection`) for any compact `K : Set ℂ`. -/
theorem isNodalPolyProjection_lagrange {K : Set ℂ} [CompactSpace K] {n : ℕ}
    {ξ : Fin (n + 1) → K} (hξ : Function.Injective ξ) :
    IsNodalPolyProjection K n Finset.univ ξ
      (fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j) := by
  have hval_inj : Function.Injective (Subtype.val ∘ ξ) := Subtype.val_injective.comp hξ
  refine isNodalPolyProjection_iff.mpr ⟨hξ.injOn, fun j _ ↦ lagrangeBasis_mem_degreeLE hval_inj j,
    ?_, isPolyProjectionOn_lagrange hξ⟩
  rw [Finset.coe_univ, Set.image_univ]
  exact span_lagrangeBasis_eq_degreeLE hval_inj

end LagrangeProjection

/-! ### 3. Full Column Rank and Sparse Approximate Fekete Transpose Systems -/

section ApproximateFeketeSystem

/-- **Full column injectivity of rectangular Vandermonde-like matrices**: if `n + 1 ≤ r`,
`ξ : Fin r → ℂ` is injective, and `p : Fin (n + 1) → ℂ[X]` is linearly independent in
`Polynomial.degreeLE ℂ n`, then `(vandermondeLike p ξ).mulVec` is injective. -/
theorem vandermondeLike_mulVec_injective {n r : ℕ} (hnr : n + 1 ≤ r)
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {ξ : Fin r → ℂ} (hξ : Function.Injective ξ) :
    Function.Injective (vandermondeLike p ξ).mulVec := by
  rw [← Matrix.coe_mulVecLin]
  refine (injective_iff_map_eq_zero (vandermondeLike p ξ).mulVecLin).mpr fun c hc ↦ ?_
  let q : ℂ[X] := ∑ j : Fin (n + 1), Polynomial.C (c j) * p j
  have hq_mem : q ∈ Polynomial.degreeLE ℂ n := Submodule.sum_mem _ fun j _ ↦ by
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hdeg j)
  have hq_deg : q.degree < (Finset.univ : Finset (Fin r)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    rw [← Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLT] at hq_mem
    exact hq_mem.trans_le (Nat.cast_le.mpr hnr)
  have hq_eval : ∀ i ∈ (Finset.univ : Finset (Fin r)), q.eval (ξ i) = 0 := fun i _ ↦ by
    simpa [q, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, vandermondeLike_apply,
      Polynomial.eval_finsetSum, mul_comm] using congrFun hc i
  have hq_zero : q = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hξ.injOn hq_deg hq_eval
  exact funext (Fintype.linearIndependent_iff.mp hli c
    (by simpa only [q, Polynomial.smul_eq_C_mul] using hq_zero))

/-- **Full column rank of rectangular Vandermonde-like matrices**: under the hypotheses of
`vandermondeLike_mulVec_injective`, `(vandermondeLike p ξ).rank = n + 1`. -/
theorem vandermondeLike_rank_eq {n r : ℕ} (hnr : n + 1 ≤ r)
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {ξ : Fin r → ℂ} (hξ : Function.Injective ξ) :
    (vandermondeLike p ξ).rank = n + 1 := by
  have hinj : Function.Injective (vandermondeLike p ξ).mulVecLin :=
    vandermondeLike_mulVec_injective hnr hli hdeg hξ
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- **Surjectivity of the underdetermined transpose system `V_n^T u = b`**: when `n + 1 ≤ r`,
`ξ : Fin r → ℂ` is injective, and `p : Fin (n + 1) → ℂ[X]` is linearly independent in
`Polynomial.degreeLE ℂ n`, `(vandermondeLike p ξ).transpose.mulVec` is surjective. -/
theorem vandermondeLike_transpose_mulVec_surjective {n r : ℕ} (hnr : n + 1 ≤ r)
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {ξ : Fin r → ℂ} (hξ : Function.Injective ξ) :
    Function.Surjective (vandermondeLike p ξ).transpose.mulVec := by
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.rank_transpose,
    vandermondeLike_rank_eq hnr hli hdeg hξ, Fintype.card_fin]

/-- **Sparse basic solution of `V_n^T u = b`**: for `n + 1 ≤ r`, injective `ξ : Fin r → ℂ`,
linearly independent `p : Fin (n + 1) → ℂ[X]` in `Polynomial.degreeLE ℂ n`, and
`b : Fin (n + 1) → ℂ`, there exist an injective `σ : Fin (n + 1) → Fin r` with nonsingular square
submatrix and a solution `u : Fin r → ℂ` of `(vandermondeLike p ξ)ᵀ *ᵥ u = b` supported in
`Set.range σ`. -/
theorem exists_sparse_solution_vandermondeLike_transpose {n r : ℕ} (hnr : n + 1 ≤ r)
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {ξ : Fin r → ℂ} (hξ : Function.Injective ξ)
    (b : Fin (n + 1) → ℂ) :
    ∃ (σ : Fin (n + 1) → Fin r) (u : Fin r → ℂ),
      Function.Injective σ ∧ IsUnit (vandermondeLike p (ξ ∘ σ)).det ∧
      (∀ i : Fin r, i ∉ Set.range σ → u i = 0) ∧ (vandermondeLike p ξ).transpose *ᵥ u = b := by
  let σ : Fin (n + 1) → Fin r := Fin.castLE hnr
  have hσ_inj : Function.Injective σ := Fin.castLE_injective hnr
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := vandermondeLike p (ξ ∘ σ)
  have hW_det : IsUnit W.det := isUnit_det_vandermondeLike hli hdeg (hξ.comp hσ_inj)
  have hWT_det : IsUnit W.transpose.det := by simpa [Matrix.det_transpose] using hW_det
  let c : Fin (n + 1) → ℂ := W.transpose⁻¹ *ᵥ b
  have hc_sol : W.transpose *ᵥ c = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hWT_det, Matrix.one_mulVec]
  classical
  let u : Fin r → ℂ := Function.extend σ c (0 : Fin r → ℂ)
  have hu_on : ∀ k : Fin (n + 1), u (σ k) = c k := fun k ↦ hσ_inj.extend_apply c 0 k
  have hu_off : ∀ i : Fin r, i ∉ Set.range σ → u i = 0 := fun i hi ↦
    Function.extend_apply' c (0 : Fin r → ℂ) i hi
  refine ⟨σ, u, hσ_inj, hW_det, hu_off, funext fun j ↦ ?_⟩
  rw [← congrFun hc_sol j]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, vandermondeLike_apply, W,
    Function.comp_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ))]
  · rw [Finset.sum_image fun x _ y _ hxy ↦ hσ_inj hxy]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hu_on k]
  · intro i _ hi
    rw [hu_off i (fun ⟨k, hk⟩ ↦ hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)), mul_zero]

/-- **Approximate Fekete sparse system extraction**: given a finite mesh
`Z ⊆ K` of size `M ≥ n + 1` enumerated by `z : Fin M ↪ ℂ`, a basis `p : Fin (n + 1) → ℂ[X]` of
`Polynomial.degreeLE ℂ n`, and any nonzero right-hand side `b ≠ 0`, there exist an embedding
`σ : Fin (n + 1) ↪ Fin M` and a nonzero sparse solution `u : Fin M → ℂ` of
`(vandermondeLike p z)ᵀ *ᵥ u = b` supported on `Set.range σ` selecting `n + 1` nodes `z ∘ σ` in
`Z` with nonsingular Vandermonde-like matrix and inducing a Lagrange nodal polynomial projection
on `C(K, ℂ)`. -/
theorem approxFekete_sparse_system_solution {K : Set ℂ} [CompactSpace K] {n M : ℕ}
    {Z : Finset ℂ} (hZ_sub : (Z : Set ℂ) ⊆ K) (hnM : n + 1 ≤ M) (z : Fin M ↪ ℂ)
    (hzZ : ∀ i, z i ∈ Z) {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {b : Fin (n + 1) → ℂ} (hb : b ≠ 0) :
    ∃ (σ : Fin (n + 1) ↪ Fin M) (u : Fin M → ℂ),
      u ≠ 0 ∧ (∀ i : Fin M, i ∉ Set.range σ → u i = 0) ∧
      (vandermondeLike p z).transpose *ᵥ u = b ∧ (∀ j, z (σ j) ∈ Z) ∧
      IsUnit (vandermondeLike p (z ∘ σ)).det ∧
      IsNodalPolyProjection K n Finset.univ
        (fun j ↦ ⟨z (σ j), hZ_sub (hzZ (σ j))⟩) (Lagrange.basis Finset.univ (z ∘ σ)) := by
  obtain ⟨σ₀, u, hσ₀_inj, hW_det, hu_off, hu_sol⟩ :=
    exists_sparse_solution_vandermondeLike_transpose hnM hli hdeg z.injective b
  let σ : Fin (n + 1) ↪ Fin M := ⟨σ₀, hσ₀_inj⟩
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hb
    rw [← hu_sol, hu0, Matrix.mulVec_zero]
  let ξK : Fin (n + 1) → K := fun j ↦ ⟨z (σ j), hZ_sub (hzZ (σ j))⟩
  have hξK_inj : Function.Injective ξK := by
    intro i j hij
    exact σ.injective (z.injective (congrArg Subtype.val hij))
  refine ⟨σ, u, hu_ne, hu_off, hu_sol, fun j ↦ hzZ (σ j), hW_det, ?_⟩
  exact isNodalPolyProjection_lagrange hξK_inj

end ApproximateFeketeSystem

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: linear Lagrange interpolation at the real endpoints `-1, 1` on the complex
unit disk `Metric.closedBall (0 : ℂ) 1` has operator norm `Real.sqrt 2` (attained at `±I`). -/
theorem norm_nodalProjCLM_linear_endpoints_closedBall :
    let K : Set ℂ := Metric.closedBall 0 1
    let ξ : Fin 2 → K := fun j ↦
      if j = 0 then ⟨-1, by simp [K]⟩ else ⟨1, by simp [K]⟩
    ‖nodalProjCLM Finset.univ ξ
      (fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j)‖ = Real.sqrt 2 := by
  intro K ξ
  have hξ_inj : Function.Injective ξ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h := congrArg Subtype.val hij
      simp only [ξ] at h
      norm_num at h
    · have h := congrArg Subtype.val hij
      simp only [ξ] at h
      norm_num at h
    · rfl
  let φ : Fin 2 → ℂ[X] := fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j
  rw [norm_nodalProjCLM_eq_supNormOn Finset.univ hξ_inj.injOn φ]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hφ0 : φ 0 = Polynomial.C (-(2⁻¹ : ℂ)) * (Polynomial.X - 1) := by
    dsimp [φ]
    rw [huniv, Lagrange.basis_pair_left h01, Lagrange.basisDivisor]
    simp only [Function.comp_apply, ξ, ↓reduceIte, Fin.reduceEq]
    have hcoeff : (-1 - 1 : ℂ)⁻¹ = -(2⁻¹ : ℂ) := by norm_num
    rw [hcoeff, map_one]
  have hφ1 : φ 1 = Polynomial.C (2⁻¹ : ℂ) * (Polynomial.X + 1) := by
    dsimp [φ]
    rw [huniv, Lagrange.basis_pair_right h01, Lagrange.basisDivisor]
    simp only [Function.comp_apply, ξ, ↓reduceIte, Fin.reduceEq]
    have hcoeff : (1 - (-1 : ℂ))⁻¹ = (2⁻¹ : ℂ) := by norm_num
    rw [hcoeff, map_neg, map_one, sub_neg_eq_add]
  have hleb_eval : ∀ z : ℂ, lebesgueFunction Finset.univ φ z = (‖1 - z‖ + ‖1 + z‖) / 2 := by
    intro z
    rw [lebesgueFunction_def, Fin.sum_univ_two, hφ0, hφ1]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, norm_mul, norm_neg, norm_inv, Complex.norm_ofNat]
    have hsub : ‖z - 1‖ = ‖1 - z‖ := norm_sub_rev z 1
    have hadd : ‖z + 1‖ = ‖1 + z‖ := by rw [add_comm]
    rw [hsub, hadd]
    ring
  have hK_compact : IsCompact K := isCompact_closedBall 0 1
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hbdd : BddAbove ((fun z ↦ ‖lebesgueFunction Finset.univ φ z‖) '' K) :=
    Set.bddAbove_norm_image_of_isCompact hK_compact (lebesgueFunction_continuous _ _).continuousOn
  refine le_antisymm ?_ ?_
  · refine Set.supNormOn_le hK_ne fun z hz ↦ ?_
    rw [Real.norm_of_nonneg (lebesgueFunction_nonneg _ _ _), hleb_eval z]
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hcs : (‖1 - z‖ + ‖1 + z‖) ^ 2 ≤ 2 * (‖1 - z‖ ^ 2 + ‖1 + z‖ ^ 2) := by
      nlinarith [sq_nonneg (‖1 - z‖ - ‖1 + z‖)]
    have hpar : ‖1 - z‖ ^ 2 + ‖1 + z‖ ^ 2 = 2 * (1 + ‖z‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_add]
      simp only [Complex.normSq_one]
      ring
    have hsq : (‖1 - z‖ + ‖1 + z‖) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
      calc (‖1 - z‖ + ‖1 + z‖) ^ 2
          ≤ 2 * (‖1 - z‖ ^ 2 + ‖1 + z‖ ^ 2) := hcs
        _ = 4 * (1 + ‖z‖ ^ 2) := by rw [hpar]; ring
        _ ≤ 4 * (1 + 1 ^ 2) := by gcongr
        _ = (2 * Real.sqrt 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
            norm_num
    have hle2 : ‖1 - z‖ + ‖1 + z‖ ≤ 2 * Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, norm_nonneg (1 - z), norm_nonneg (1 + z)]
    linarith
  · have hI_mem : Complex.I ∈ K := by simp [K]
    have hle := Set.le_supNormOn hbdd hI_mem
    rw [Real.norm_of_nonneg (lebesgueFunction_nonneg _ _ _), hleb_eval Complex.I] at hle
    have hn1 : ‖1 - Complex.I‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
      norm_num
    have hn2 : ‖1 + Complex.I‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
      norm_num
    rw [hn1, hn2] at hle
    linarith

/-- Negative witness: the Vandermonde-like determinant vanishes when interpolation nodes
coincide. -/
theorem det_vandermondeLike_coincident_eq_zero :
    (vandermondeLike ![1, Polynomial.X] ![0, 0]).det = 0 := by
  refine Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) (funext fun k ↦ ?_)
  fin_cases k <;> simp [vandermondeLike_apply]

/-- Negative witness: when `M = 1 < n + 1 = 2`, `vandermondeLike ![1, Polynomial.X] ![0]` has
non-injective `mulVec` and non-surjective `transpose.mulVec` (`![0, 1]` has no preimage). -/
theorem not_injective_and_not_surjective_vandermondeLike_of_lt :
    let V : Matrix (Fin 1) (Fin 2) ℂ := vandermondeLike ![1, Polynomial.X] ![0]
    ¬ Function.Injective V.mulVec ∧ ¬ Function.Surjective V.transpose.mulVec := by
  intro V
  refine ⟨fun hinj ↦ ?_, fun hsurj ↦ ?_⟩
  · have h0 : V *ᵥ ![0, 1] = V *ᵥ 0 := by
      ext i
      fin_cases i
      simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have heq := congrFun (hinj h0) 1
    simp at heq
  · obtain ⟨u, hu⟩ := hsurj ![0, 1]
    have h1 := congrFun hu 1
    simp [V, Matrix.mulVec, dotProduct] at h1

end Witnesses

end Papers.arxiv_2311_06511
end
