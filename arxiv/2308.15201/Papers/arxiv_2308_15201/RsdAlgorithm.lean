module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Stachó, "On Hermitian interpolation
   of first order data with locally generated C1-splines over triangular meshes",
   arXiv:2308.15201, https://arxiv.org/abs/2308.15201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15201.Preliminaries

import Papers.arxiv_2308_15201.ConvolutionSmoothing
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Generic Reduced Side Derivative (RSD) Algorithm, Rules, and Constructions

Formalization of the generic reduced side derivative (RSD) algorithm from Sections 1 and 3 of
L. L. Stachó (`arXiv:2308.15201`) under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2308_15201`)

- Permuted barycentric map: `permBaryTriple`, `permBaryTriple_mem_unitSimplex3`,
  `permBaryTriple_mem_unitSimplex3Interior`, `permBaryTriple_edgePoint`,
  `permBaryTriple_mem_nonnegOrthant`, `permBaryTriple_mem_posOrthant`.
- RSD correction and interpolation operator: `rsdTerm`, `rsdCorrection`, `rsdCorrectionDeriv`,
  `rsdInterp`, `rsdCorrection_isC1On`, `c1FDeriv_rsdCorrection`, `rsdInterp_isC1On`,
  `c1FDeriv_rsdInterp`, `extPartialDeriv_unitSimplex3_eq`.
- RSD modifiers and edge characterization: `c1FDeriv_vertex_eq_zero_of_isC0OneOn`,
  `IsRsdMod`, `isRsdMod_iff_edgePoint`.
- RSD rules and main theorem: `IsRsdRuleOn`, `IsRsdRule`, `rsdCorrection_isC0OneOn`,
  `rsdCorrection_edgePoint`, `c1FDeriv_rsdCorrection_edgePoint`, `isRsdMod_rsdCorrection`.
- Existence and explicit constructions: `exists_isRsdRuleOn_nonnegOrthantPunctured`,
  `exists_isRsdRuleOn_nonnegOrthant`, `isRsdRuleOn_of_prod_t2`, `isRsdRuleOn_of_factorization`,
  `chiEx315a₀`, `chiEx315a₀_def`, `chiEx315a₁`, `chiEx315a₁_def`, `isRsdRuleOn_ex315a`,
  `rsdCorrection_ex315a_eq_poly`, `chiEx315b₀`, `chiEx315b₀_def`, `chiEx315b₁`,
  `chiEx315b₁_def`, `isRsdRuleOn_ex315b`, `exists_isC0OneOn_edge_ext`,
  `exists_isRsdRuleOn_of_vanishing_second_derivs`.

## Source correspondence & errata

- `main.tex` (Section 1, lines `217–346`; Section 3, lines
  `650–1306`):
  - `permBaryTriple`, `rsdCorrection`, `rsdInterp`: equations `(1.3)`, `(3.3)`, Definition `3.17`.
  - `c1FDeriv_vertex_eq_zero_of_isC0OneOn`: Remark `3.1`.
  - `IsRsdMod`, `isRsdMod_iff_edgePoint`: Definition `3.2` and Corollary `3.4`.
  - `IsRsdRuleOn`, `IsRsdRule`, `isRsdMod_rsdCorrection`: Theorem `3.5` and Definition `3.9`.
  - `exists_isRsdRuleOn_nonnegOrthantPunctured`, `exists_isRsdRuleOn_nonnegOrthant`:
    Corollary `3.12`.
  - `isRsdRuleOn_of_prod_t2`: Proposition `3.14` (repaired with explicit vanishing normal
    derivatives along the orthant boundary rays).
  - `isRsdRuleOn_of_factorization`, `isRsdRuleOn_ex315a`, `isRsdRuleOn_ex315b`: Examples `3.15`.
  - `exists_isC0OneOn_edge_ext`, `exists_isRsdRuleOn_of_vanishing_second_derivs`: Remark `3.16`
    (repaired with $C^2$ regularity and vanishing endpoint second derivatives / $\Psi_1'(1) = 0$).
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2308_15201

private lemma exists_third_fin3_rsd {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, j ≠ k ∧ i ≠ k := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩

/-! ### 1. Permuted Barycentric Affine Map -/

section PermBaryTriple
variable (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))

/-- Permuted barycentric affine map
$\mathbf{x} \mapsto (\lambda_\ell(\mathbf{x}), \lambda_m(\mathbf{x}), \lambda_n(\mathbf{x}))$
from $\mathbb{R}^2$ to $\mathbb{R}^3$. -/
noncomputable def permBaryTriple (l m n : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := vec3 (baryWeight T l x) (baryWeight T m x) (baryWeight T n x)
  linear :=
    { toFun := fun u ↦ vec3 (derivWeight T l u) (derivWeight T m u) (derivWeight T n u)
      map_add' := fun u v ↦ by apply vec3_ext <;> simp [map_add]
      map_smul' := fun r u ↦ by apply vec3_ext <;> simp [map_smul] }
  map_vadd' := fun x u ↦ by
    apply vec3_ext <;>
      simp [vadd_eq_add, derivWeight_eq_diff (T := T) (x := x), add_comm u x]

/-- Definitional evaluation of `permBaryTriple`. -/
theorem permBaryTriple_def (l m n : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    permBaryTriple T l m n x = vec3 (baryWeight T l x) (baryWeight T m x) (baryWeight T n x) := rfl

/-- Coordinatewise evaluation of `permBaryTriple T l m n x`. -/
@[simp, grind =]
theorem permBaryTriple_apply (l m n : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) (q : Fin 3) :
    permBaryTriple T l m n x q = baryWeight T (![l, m, n] q) x := by fin_cases q <;> rfl

/-- Evaluation of the linear part of `permBaryTriple T l m n`. -/
@[grind =]
theorem permBaryTriple_linear_apply (l m n : Fin 3) (u : EuclideanSpace ℝ (Fin 2)) :
    (permBaryTriple T l m n).linear u =
      vec3 (derivWeight T l u) (derivWeight T m u) (derivWeight T n u) := rfl

/-- Coordinatewise evaluation of `(permBaryTriple T l m n).linear u`. -/
@[simp, grind =]
theorem permBaryTriple_linear_coord (l m n : Fin 3) (u : EuclideanSpace ℝ (Fin 2)) (q : Fin 3) :
    (permBaryTriple T l m n).linear u q = derivWeight T (![l, m, n] q) u := by
  fin_cases q <;> rfl

/-- For any `(l, m, n) ∈ S3`, `permBaryTriple T l m n` maps `T.closedSimplex` into
`unitSimplex3`. -/
theorem permBaryTriple_mem_unitSimplex3 {l m n : Fin 3} (hS : (l, m, n) ∈ S3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    permBaryTriple T l m n x ∈ unitSimplex3 := by
  rw [mem_S3_iff] at hS
  refine ⟨fun q ↦ ?_, ?_⟩
  · rw [permBaryTriple_apply]; exact (mem_closedSimplex_iff_baryWeight_nonneg T x).mp hx _
  · simp only [permBaryTriple_def, vec3_apply_0, vec3_apply_1, vec3_apply_2]
    rw [← sum_fin3_eq_of_distinct (fun q ↦ baryWeight T q x) hS.1 hS.2.1 hS.2.2]
    exact sum_baryWeight_eq_one T x

/-- For any `(l, m, n) ∈ S3`, `permBaryTriple T l m n` maps `T.openSimplex` into
`unitSimplex3Interior`. -/
theorem permBaryTriple_mem_unitSimplex3Interior {l m n : Fin 3} (hS : (l, m, n) ∈ S3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.openSimplex) :
    permBaryTriple T l m n x ∈ unitSimplex3Interior :=
  ⟨permBaryTriple_mem_unitSimplex3 T hS (T.openSimplex_subset_closedSimplex hx), fun q ↦ by
    rw [permBaryTriple_apply]; exact (mem_openSimplex_iff_baryWeight_pos T x).mp hx _⟩

/-- For any `(l, m, n) ∈ S3`, `permBaryTriple T l m n` maps `interior T.closedSimplex` into
`unitSimplex3Interior`. -/
theorem permBaryTriple_mem_unitSimplex3Interior_of_mem_interior {l m n : Fin 3}
    (hS : (l, m, n) ∈ S3) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior T.closedSimplex) :
    permBaryTriple T l m n x ∈ unitSimplex3Interior :=
  permBaryTriple_mem_unitSimplex3Interior T hS (T.openSimplex_def ▸ hx)

/-- For any `x ∈ T.closedSimplex`, `permBaryTriple T l m n x` lies in `nonnegOrthant 3`. -/
theorem permBaryTriple_mem_nonnegOrthant (l m n : Fin 3) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ T.closedSimplex) : permBaryTriple T l m n x ∈ nonnegOrthant 3 := fun q ↦ by
  rw [permBaryTriple_apply]; exact (mem_closedSimplex_iff_baryWeight_nonneg T x).mp hx _

/-- For any `x ∈ T.openSimplex`, `permBaryTriple T l m n x` lies in `posOrthant 3`. -/
theorem permBaryTriple_mem_posOrthant (l m n : Fin 3) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ T.openSimplex) : permBaryTriple T l m n x ∈ posOrthant 3 := fun q ↦ by
  rw [permBaryTriple_apply]; exact (mem_openSimplex_iff_baryWeight_pos T x).mp hx _

/-- For any `(l, m, n) ∈ S3` and `x ∈ T.closedSimplex`, `permBaryTriple T l m n x` lies in
`nonnegOrthantPunctured 3`. -/
theorem permBaryTriple_mem_nonnegOrthantPunctured {l m n : Fin 3} (hS : (l, m, n) ∈ S3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    permBaryTriple T l m n x ∈ nonnegOrthantPunctured 3 :=
  unitSimplex3_subset_nonnegOrthantPunctured (permBaryTriple_mem_unitSimplex3 T hS hx)

/-- Evaluation of `permBaryTriple` at `edgePoint T i j t` across all six permutations of
`(i, j, k) ∈ S3`. -/
theorem permBaryTriple_edgePoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k : Fin 3} (hS : (i, j, k) ∈ S3) (t : ℝ) :
    permBaryTriple T i j k (edgePoint T i j t) = vec3 t (1 - t) 0 ∧
    permBaryTriple T j i k (edgePoint T i j t) = vec3 (1 - t) t 0 ∧
    permBaryTriple T i k j (edgePoint T i j t) = vec3 t 0 (1 - t) ∧
    permBaryTriple T k i j (edgePoint T i j t) = vec3 0 t (1 - t) ∧
    permBaryTriple T j k i (edgePoint T i j t) = vec3 (1 - t) 0 t ∧
    permBaryTriple T k j i (edgePoint T i j t) = vec3 0 (1 - t) t := by
  rw [mem_S3_iff] at hS; rcases hS with ⟨hij, hjk, hik⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply vec3_ext <;>
    simp [permBaryTriple_def, baryWeight_edgePoint_left, baryWeight_edgePoint_right,
      baryWeight_edgePoint_third, hij, hjk, hik]

/-- For `(i, j, k) ∈ S3`, `(l, m, n) ∈ S3`, and `t ∈ [0, 1]`, `permBaryTriple T l m n` maps
`edgePoint T i j t` to `unitSimplex3Edge` according to which coordinate equals `k`. -/
theorem permBaryTriple_edgePoint_mem_unitSimplex3Edge
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k l m n : Fin 3} (hijk : (i, j, k) ∈ S3) (hlmn : (l, m, n) ∈ S3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (n = k → permBaryTriple T l m n (edgePoint T i j t) ∈ unitSimplex3Edge 2) ∧
    (m = k → permBaryTriple T l m n (edgePoint T i j t) ∈ unitSimplex3Edge 1) ∧
    (l = k → permBaryTriple T l m n (edgePoint T i j t) ∈ unitSimplex3Edge 0) := by
  have hmem := permBaryTriple_mem_unitSimplex3 T hlmn (edgePoint_mem_closedSimplex T i j ht)
  rw [mem_S3_iff] at hijk
  refine ⟨fun h ↦ ⟨hmem, ?_⟩, fun h ↦ ⟨hmem, ?_⟩, fun h ↦ ⟨hmem, ?_⟩⟩ <;>
    simp [permBaryTriple_apply, h, baryWeight_edgePoint_third T hijk.2.2 hijk.2.1]

/-- Expand `sum_s3 F` into the six explicit permutations generated by `(i, j, k) ∈ S3`. -/
theorem sum_s3_eq_six_perm {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → Fin 3 → M)
    {i j k : Fin 3} (hijk : (i, j, k) ∈ S3) :
    sum_s3 F = F i j k + F j i k + F i k j + F k i j + F j k i + F k j i := by
  rw [mem_S3_iff] at hijk; rw [sum_s3_eq]; rcases hijk with ⟨hij, hjk, hik⟩
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | (exfalso; exact hij rfl) | (exfalso; exact hjk rfl) | (exfalso; exact hik rfl) | ac_rfl

end PermBaryTriple

/-! ### 2. RSD Correction and Interpolation Operator -/

section RsdOperator

/-- Individual `(l, m, n)` summand of the generic RSD correction term. -/
noncomputable def rsdTerm (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (l m n : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (derivWeight g.tri l (u n) / derivWeight g.tri n (u n)) *
    (g.val l * χ₀ (permBaryTriple g.tri l m n x) +
      g.grad l (g.tri.points m - g.tri.points l) * χ₁ (permBaryTriple g.tri l m n x))

/-- Definitional unfolding of `rsdTerm`. -/
theorem rsdTerm_def (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (l m n : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdTerm χ₀ χ₁ g u l m n x = (derivWeight g.tri l (u n) / derivWeight g.tri n (u n)) *
      (g.val l * χ₀ (permBaryTriple g.tri l m n x) +
        g.grad l (g.tri.points m - g.tri.points l) * χ₁ (permBaryTriple g.tri l m n x)) := rfl

/-- Generic RSD correction term $H$. -/
noncomputable def rsdCorrection (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sum_s3 (fun l m n ↦ rsdTerm χ₀ χ₁ g u l m n x)

/-- Definitional unfolding of `rsdCorrection`. -/
theorem rsdCorrection_def (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdCorrection χ₀ χ₁ g u x = sum_s3 (fun l m n ↦ rsdTerm χ₀ χ₁ g u l m n x) := rfl

/-- Formal Fréchet derivative of `rsdCorrection χ₀ χ₁ g u` using extended partial derivatives on
`Ω`. -/
noncomputable def rsdCorrectionDeriv (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  sum_s3 fun l m n ↦ (derivWeight g.tri l (u n) / derivWeight g.tri n (u n)) •
    (g.val l • ∑ q : Fin 3, extPartialDeriv Ω χ₀ q (permBaryTriple g.tri l m n x) •
        derivWeight g.tri (![l, m, n] q) +
     g.grad l (g.tri.points m - g.tri.points l) • ∑ q : Fin 3,
        extPartialDeriv Ω χ₁ q (permBaryTriple g.tri l m n x) • derivWeight g.tri (![l, m, n] q))

/-- Definitional unfolding of `rsdCorrectionDeriv`. -/
theorem rsdCorrectionDeriv_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdCorrectionDeriv Ω χ₀ χ₁ g u x =
      sum_s3 fun l m n ↦ (derivWeight g.tri l (u n) / derivWeight g.tri n (u n)) •
        (g.val l • ∑ q : Fin 3, extPartialDeriv Ω χ₀ q (permBaryTriple g.tri l m n x) •
            derivWeight g.tri (![l, m, n] q) +
         g.grad l (g.tri.points m - g.tri.points l) • ∑ q : Fin 3,
            extPartialDeriv Ω χ₁ q (permBaryTriple g.tri l m n x) •
              derivWeight g.tri (![l, m, n] q)) := rfl

/-- Pointwise evaluation of `rsdCorrectionDeriv`. -/
@[simp, grind =]
theorem rsdCorrectionDeriv_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x v : EuclideanSpace ℝ (Fin 2)) :
    rsdCorrectionDeriv Ω χ₀ χ₁ g u x v =
      sum_s3 fun l m n ↦ (derivWeight g.tri l (u n) / derivWeight g.tri n (u n)) *
        (g.val l * ∑ q : Fin 3, extPartialDeriv Ω χ₀ q (permBaryTriple g.tri l m n x) *
            derivWeight g.tri (![l, m, n] q) v +
         g.grad l (g.tri.points m - g.tri.points l) * ∑ q : Fin 3,
            extPartialDeriv Ω χ₁ q (permBaryTriple g.tri l m n x) *
              derivWeight g.tri (![l, m, n] q) v) := by
  simp only [rsdCorrectionDeriv_def, sum_s3_def, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    add_apply, smul_eq_mul]

/-- Local triangular RSD interpolation operator $\mathfrak{F}^{\Pi} = F_0 - H$. -/
noncomputable def rsdInterp (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  basicTriInterp ψ₀ ψ₁ g - rsdCorrection χ₀ χ₁ g u

/-- Definitional unfolding of `rsdInterp`. -/
theorem rsdInterp_def (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ g u = basicTriInterp ψ₀ ψ₁ g - rsdCorrection χ₀ χ₁ g u := rfl

/-- Pointwise evaluation of `rsdInterp`. -/
theorem rsdInterp_apply (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ g u x = basicTriInterp ψ₀ ψ₁ g x - rsdCorrection χ₀ χ₁ g u x := rfl

private lemma rsdTerm_eq_smul_add (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (l m n : Fin 3) :
    (fun x ↦ rsdTerm χ₀ χ₁ g u l m n x) = (derivWeight g.tri l (u n) / derivWeight g.tri n (u n)) •
      (g.val l • (χ₀ ∘ permBaryTriple g.tri l m n) +
        g.grad l (g.tri.points m - g.tri.points l) • (χ₁ ∘ permBaryTriple g.tri l m n)) := by
  ext x; simp [rsdTerm_def, smul_eq_mul]

private lemma permBaryTriple_mapsTo {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hsub : unitSimplex3 ⊆ Ω) (hint : unitSimplex3Interior ⊆ interior Ω)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {l m n : Fin 3} (hS : (l, m, n) ∈ S3) :
    MapsTo (permBaryTriple T l m n) T.closedSimplex Ω ∧
    MapsTo (permBaryTriple T l m n) (interior T.closedSimplex) (interior Ω) :=
  ⟨fun _ hx ↦ hsub (permBaryTriple_mem_unitSimplex3 T hS hx),
   fun _ hx ↦ hint (permBaryTriple_mem_unitSimplex3Interior_of_mem_interior T hS hx)⟩

private lemma rsdTerm_isC1On {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hsub : unitSimplex3 ⊆ Ω)
    (hint : unitSimplex3Interior ⊆ interior Ω) (hχ₀ : IsC1On Ω χ₀) (hχ₁ : IsC1On Ω χ₁)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) {l m n : Fin 3}
    (hS : (l, m, n) ∈ S3) :
    IsC1On g.tri.closedSimplex (fun x ↦ rsdTerm χ₀ χ₁ g u l m n x) :=
  let h := permBaryTriple_mapsTo hsub hint g.tri hS
  let hhd := closedSimplex_subset_closure_interior g.tri
  rsdTerm_eq_smul_add χ₀ χ₁ g u l m n ▸ (((hχ₀.comp_affine hhd _ h.1 h.2).smul _).add
    ((hχ₁.comp_affine hhd _ h.1 h.2).smul _)).smul _

private lemma c1FDeriv_rsdTerm {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hsub : unitSimplex3 ⊆ Ω)
    (hint : unitSimplex3Interior ⊆ interior Ω) (hχ₀ : IsC1On Ω χ₀) (hχ₁ : IsC1On Ω χ₁)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) {l m n : Fin 3}
    (hS : (l, m, n) ∈ S3) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ g.tri.closedSimplex) :
    c1FDeriv g.tri.closedSimplex (fun y ↦ rsdTerm χ₀ χ₁ g u l m n y) x =
      (derivWeight g.tri l (u n) / derivWeight g.tri n (u n)) •
        (g.val l • ∑ q : Fin 3, extPartialDeriv Ω χ₀ q (permBaryTriple g.tri l m n x) •
            derivWeight g.tri (![l, m, n] q) +
         g.grad l (g.tri.points m - g.tri.points l) • ∑ q : Fin 3,
            extPartialDeriv Ω χ₁ q (permBaryTriple g.tri l m n x) •
              derivWeight g.tri (![l, m, n] q)) := by
  rw [rsdTerm_eq_smul_add]
  obtain ⟨hmap, hmap_int⟩ := permBaryTriple_mapsTo hsub hint g.tri hS
  have hhd := closedSimplex_subset_closure_interior g.tri
  have hc0 := hχ₀.comp_affine hhd (permBaryTriple g.tri l m n) hmap hmap_int
  have hc1 := hχ₁.comp_affine hhd (permBaryTriple g.tri l m n) hmap hmap_int
  rw [c1FDeriv_smul _ ((hc0.smul _).add (hc1.smul _)) hx,
    c1FDeriv_add (hc0.smul _) (hc1.smul _) hx, c1FDeriv_smul _ hc0 hx, c1FDeriv_smul _ hc1 hx]
  ext v
  simp only [smul_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    c1FDeriv_comp_affine hχ₀ hhd _ hmap hmap_int hx v,
    c1FDeriv_comp_affine hχ₁ hhd _ hmap hmap_int hx v,
    c1FDeriv_apply, permBaryTriple_linear_coord]

private lemma rsdCorrection_eq_sum (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    rsdCorrection χ₀ χ₁ g u = ∑ t ∈ S3, fun x ↦ rsdTerm χ₀ χ₁ g u t.1 t.2.1 t.2.2 x := by
  ext x; simp [rsdCorrection_def, sum_s3_def, Finset.sum_apply]

/-- Regularity of `rsdCorrection`: if `χ₀, χ₁ ∈ C^1(Ω)` on a domain `Ω` containing `unitSimplex3`
whose interior contains `unitSimplex3Interior`, then `rsdCorrection χ₀ χ₁ g u ∈ C^1(T)`. -/
theorem rsdCorrection_isC1On {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hsub : unitSimplex3 ⊆ Ω)
    (hint : unitSimplex3Interior ⊆ interior Ω) (hχ₀ : IsC1On Ω χ₀) (hχ₁ : IsC1On Ω χ₁)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsC1On g.tri.closedSimplex (rsdCorrection χ₀ χ₁ g u) :=
  rsdCorrection_eq_sum χ₀ χ₁ g u ▸ IsC1On.sum S3 (closedSimplex_subset_closure_interior g.tri) _
    fun _ ht ↦ rsdTerm_isC1On hsub hint hχ₀ hχ₁ g u ht

/-- Extended Fréchet derivative formula for `rsdCorrection` on `g.tri.closedSimplex`. -/
theorem c1FDeriv_rsdCorrection {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hsub : unitSimplex3 ⊆ Ω)
    (hint : unitSimplex3Interior ⊆ interior Ω) (hχ₀ : IsC1On Ω χ₀) (hχ₁ : IsC1On Ω χ₁)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ g.tri.closedSimplex) :
    c1FDeriv g.tri.closedSimplex (rsdCorrection χ₀ χ₁ g u) x =
      rsdCorrectionDeriv Ω χ₀ χ₁ g u x := by
  rw [rsdCorrection_eq_sum, c1FDeriv_sum S3 (closedSimplex_subset_closure_interior g.tri) _
      (fun t ht ↦ rsdTerm_isC1On hsub hint hχ₀ hχ₁ g u ht) hx, rsdCorrectionDeriv_def, sum_s3_def]
  exact Finset.sum_congr rfl fun t ht ↦ c1FDeriv_rsdTerm hsub hint hχ₀ hχ₁ g u ht hx

/-- Regularity of `rsdInterp`: `rsdInterp ψ₀ ψ₁ χ₀ χ₁ g u ∈ C^1(T)`. -/
theorem rsdInterp_isC1On {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ₀ : IsC1OnReal (Set.Icc 0 1) ψ₀)
    (hψ₁ : IsC1OnReal (Set.Icc 0 1) ψ₁) (hsub : unitSimplex3 ⊆ Ω)
    (hint : unitSimplex3Interior ⊆ interior Ω) (hχ₀ : IsC1On Ω χ₀) (hχ₁ : IsC1On Ω χ₁)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsC1On g.tri.closedSimplex (rsdInterp ψ₀ ψ₁ χ₀ χ₁ g u) :=
  (basicTriInterp_isC1On hψ₀ hψ₁ g).sub (rsdCorrection_isC1On hsub hint hχ₀ hχ₁ g u)

/-- Extended Fréchet derivative formula for `rsdInterp` on `g.tri.closedSimplex`. -/
theorem c1FDeriv_rsdInterp {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ₀ : IsC1OnReal (Set.Icc 0 1) ψ₀)
    (hψ₁ : IsC1OnReal (Set.Icc 0 1) ψ₁) (hsub : unitSimplex3 ⊆ Ω)
    (hint : unitSimplex3Interior ⊆ interior Ω) (hχ₀ : IsC1On Ω χ₀) (hχ₁ : IsC1On Ω χ₁)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ g.tri.closedSimplex) :
    c1FDeriv g.tri.closedSimplex (rsdInterp ψ₀ ψ₁ χ₀ χ₁ g u) x =
      basicTriInterpDeriv ψ₀ ψ₁ g x - rsdCorrectionDeriv Ω χ₀ χ₁ g u x := by
  rw [rsdInterp_def, c1FDeriv_sub (basicTriInterp_isC1On hψ₀ hψ₁ g)
      (rsdCorrection_isC1On hsub hint hχ₀ hχ₁ g u) hx,
    c1FDeriv_basicTriInterp hψ₀ hψ₁ g hx, c1FDeriv_rsdCorrection hsub hint hχ₀ hχ₁ g u hx]

/-- Domain-independence of `extPartialDeriv` on `unitSimplex3`: if `Ω₁` and `Ω₂` both contain
`unitSimplex3`, their interiors both contain `unitSimplex3Interior`, and `f ∈ C^1(Ω₁) ∩ C^1(Ω₂)`,
then `extPartialDeriv Ω₁ f m t = extPartialDeriv Ω₂ f m t` for every `t ∈ unitSimplex3`. -/
theorem extPartialDeriv_unitSimplex3_eq {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsub₁ : unitSimplex3 ⊆ Ω₁) (hint₁ : unitSimplex3Interior ⊆ interior Ω₁) (hf₁ : IsC1On Ω₁ f)
    (hsub₂ : unitSimplex3 ⊆ Ω₂) (hint₂ : unitSimplex3Interior ⊆ interior Ω₂) (hf₂ : IsC1On Ω₂ f)
    (m : Fin 3) {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ unitSimplex3) :
    extPartialDeriv Ω₁ f m t = extPartialDeriv Ω₂ f m t := by
  have hne : (𝓝[unitSimplex3Interior] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (unitSimplex3_subset_closure_interior ht)
  have ht1 : Tendsto (extPartialDeriv Ω₁ f m) (𝓝[unitSimplex3Interior] t)
      (𝓝 (extPartialDeriv Ω₁ f m t)) :=
    (hf₁.continuousOn_extPartialDeriv m t (hsub₁ ht)).tendsto.mono_left
      (nhdsWithin_mono t (unitSimplex3Interior_subset_unitSimplex3.trans hsub₁))
  have ht2 : Tendsto (extPartialDeriv Ω₂ f m) (𝓝[unitSimplex3Interior] t)
      (𝓝 (extPartialDeriv Ω₂ f m t)) :=
    (hf₂.continuousOn_extPartialDeriv m t (hsub₂ ht)).tendsto.mono_left
      (nhdsWithin_mono t (unitSimplex3Interior_subset_unitSimplex3.trans hsub₂))
  exact tendsto_nhds_unique (ht1.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
    rw [hf₁.extPartialDeriv_eq_partialDeriv m (hint₁ hs),
      hf₂.extPartialDeriv_eq_partialDeriv m (hint₂ hs)])) ht2

end RsdOperator

/-! ### 3. Remark 3.1, Definition 3.2 (`IsRsdMod`), and Corollary 3.4 -/

section RsdModSection

/-- Any function $H \in C_0^0(T)$ vanishes on every edge `T.faceSet {i, j}` (`i ≠ j`). -/
theorem eq_zero_on_edge_of_isC0ZeroOn {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : IsC0ZeroOn T.closedSimplex H)
    {i j : Fin 3} (hij : i ≠ j) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.faceSet {i, j}) :
    H x = 0 := by
  obtain ⟨k, hjk, hik⟩ := exists_third_fin3_rsd hij
  obtain ⟨hx_cl, hk0⟩ := (mem_faceSet_pair_iff_baryWeight T hij hik hjk x).mp hx
  exact hH.2.2 x ((mem_frontier_closedSimplex_iff T x).mpr ⟨hx_cl, k, hk0⟩)

/-- Any function $H \in C_0^1(T)$ vanishes on every edge `T.faceSet {i, j}` (`i ≠ j`). -/
theorem eq_zero_on_edge_of_isC0OneOn {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : IsC0OneOn T.closedSimplex H)
    {i j : Fin 3} (hij : i ≠ j) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.faceSet {i, j}) :
    H x = 0 :=
  eq_zero_on_edge_of_isC0ZeroOn hH.isC0ZeroOn hij hx

/-- Tangential derivative along an edge vanishes for $H \in C_0^1(T)$: at every point
`edgePoint T i j t` (`i ≠ j`, `t ∈ [0, 1]`), `c1FDeriv T.closedSimplex H` vanishes in the edge
direction `T.points i - T.points j`. -/
theorem c1FDeriv_edgePoint_sub_eq_zero_of_isC0OneOn
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : IsC0OneOn T.closedSimplex H) {i j : Fin 3} (hij : i ≠ j)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    c1FDeriv T.closedSimplex H (edgePoint T i j t) (T.points i - T.points j) = 0 := by
  have hγ_d : HasDerivWithinAt (edgePoint T i j) (T.points i - T.points j) (Set.Icc 0 1) t := by
    rw [show edgePoint T i j = fun s ↦ T.points j + s • (T.points i - T.points j) from
      funext fun s ↦ by dsimp [edgePoint_def]; module]
    simpa using (((hasDerivAt_id t).smul_const (T.points i - T.points j)).const_add
      (T.points j)).hasDerivWithinAt
  have hcomp := (hasFDerivWithinAt_c1FDeriv_of_convex T.convex_closedSimplex hH.2.1
    (edgePoint_mem_closedSimplex T i j ht)).comp_hasDerivWithinAt t hγ_d fun s hs ↦
      edgePoint_mem_closedSimplex T i j hs
  have hzero : HasDerivWithinAt (H ∘ edgePoint T i j) 0 (Set.Icc 0 1) t :=
    (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℝ)).congr
      (fun s hs ↦ eq_zero_on_edge_of_isC0OneOn hH hij (edgePoint_mem_faceSet T i j hs))
      (eq_zero_on_edge_of_isC0OneOn hH hij (edgePoint_mem_faceSet T i j ht))
  simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffOn_Icc zero_lt_one t ht).eq hcomp hzero)

/-- Vertex derivative vanishing: for any $H \in C_0^1(T)$, `c1FDeriv T.closedSimplex H` vanishes
at every vertex `T.points i`. -/
theorem c1FDeriv_vertex_eq_zero_of_isC0OneOn
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : IsC0OneOn T.closedSimplex H) (i : Fin 3) :
    c1FDeriv T.closedSimplex H (T.points i) = 0 := by
  have hd := otherTwo_distinct i
  let j := (otherTwo i).1; let k := (otherTwo i).2
  have hv1 := c1FDeriv_edgePoint_sub_eq_zero_of_isC0OneOn hH hd.1 ⟨zero_le_one, le_rfl⟩
  have hv2 := c1FDeriv_edgePoint_sub_eq_zero_of_isC0OneOn hH hd.2.2 ⟨zero_le_one, le_rfl⟩
  change c1FDeriv T.closedSimplex H (edgePoint T i j 1) (T.points i - T.points j) = 0 at hv1
  change c1FDeriv T.closedSimplex H (edgePoint T i k 1) (T.points i - T.points k) = 0 at hv2
  rw [show edgePoint T i j 1 = T.points i by simp [edgePoint_def]] at hv1
  rw [show edgePoint T i k 1 = T.points i by simp [edgePoint_def]] at hv2
  ext v
  have hc := congrArg (c1FDeriv T.closedSimplex H (T.points i))
    (det2_cramer (T.points i - T.points j) (T.points i - T.points k) v)
  simp only [map_add, map_smul, smul_eq_mul, hv1, hv2, mul_zero, add_zero] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_left (det2_tri_ne_zero T hd.1 hd.2.1 hd.2.2)

/-- Edge coincidence: for any $H \in C_0^1(T)$, `basicTriInterp ψ₀ ψ₁ g - H` agrees with
`basicTriInterp ψ₀ ψ₁ g` on every edge `g.tri.faceSet {i, j}` (`i ≠ j`). -/
theorem sub_eq_basicTriInterp_on_edge (ψ₀ ψ₁ : ℝ → ℝ) (g : FirstOrderGerm)
    {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : IsC0OneOn g.tri.closedSimplex H)
    {i j : Fin 3} (hij : i ≠ j) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ g.tri.faceSet {i, j}) :
    (basicTriInterp ψ₀ ψ₁ g - H) x = basicTriInterp ψ₀ ψ₁ g x := by
  simp [eq_zero_on_edge_of_isC0OneOn hH hij hx]

/-- Vertex value interpolation: for an admissible shape pair `(ψ₀, ψ₁)` and any
$H \in C_0^1(T)$, `basicTriInterp ψ₀ ψ₁ g - H` interpolates `g.val i` at every vertex. -/
theorem sub_vertex_eq_val {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g : FirstOrderGerm) {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : IsC0OneOn g.tri.closedSimplex H) (i : Fin 3) :
    (basicTriInterp ψ₀ ψ₁ g - H) (g.tri.points i) = g.val i := by
  have hpi : g.tri.points i ∈ g.tri.faceSet {i, (otherTwo i).1} := by
    rw [show g.tri.points i = edgePoint g.tri i (otherTwo i).1 1 by simp [edgePoint_def]]
    exact edgePoint_mem_faceSet g.tri i (otherTwo i).1 ⟨zero_le_one, le_rfl⟩
  rw [sub_eq_basicTriInterp_on_edge ψ₀ ψ₁ g hH (otherTwo_distinct i).1 hpi,
    basicTriInterp_vertex hψ g i]

/-- Vertex gradient interpolation: for an admissible shape pair `(ψ₀, ψ₁)` and any
$H \in C_0^1(T)$, `c1FDeriv g.tri.closedSimplex (basicTriInterp ψ₀ ψ₁ g - H)` interpolates
`g.grad i` at every vertex. -/
theorem c1FDeriv_sub_vertex_eq_grad {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g : FirstOrderGerm) {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : IsC0OneOn g.tri.closedSimplex H) (i : Fin 3) :
    c1FDeriv g.tri.closedSimplex (basicTriInterp ψ₀ ψ₁ g - H) (g.tri.points i) = g.grad i := by
  rw [c1FDeriv_sub (basicTriInterp_isC1On hψ.isC1OnReal_left hψ.isC1OnReal_right g) hH.2.1
      (point_mem_closedSimplex g.tri i),
    c1FDeriv_basicTriInterp_vertex hψ g i, c1FDeriv_vertex_eq_zero_of_isC0OneOn hH i, sub_zero]

/-- `H` is an RSD modifier of `basicTriInterp ψ₀ ψ₁ g` with respect to directions `u` if
$H \in C_0^1(T)$ and for every `(i, j, k) ∈ S3` and `x ∈ g.tri.faceSet {i, j}`,
`(basicTriInterp ψ₀ ψ₁ g - H)'(x)(u k) = ψ₁(λ_i(x)) A_i(u k) + ψ₁(λ_j(x)) A_j(u k)`. -/
def IsRsdMod (ψ₀ ψ₁ : ℝ → ℝ) (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (H : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsC0OneOn g.tri.closedSimplex H ∧
    ∀ i j k : Fin 3, (i, j, k) ∈ S3 → ∀ x ∈ g.tri.faceSet {i, j},
      c1FDeriv g.tri.closedSimplex (basicTriInterp ψ₀ ψ₁ g - H) x (u k) =
        ψ₁ (baryWeight g.tri i x) * g.grad i (u k) +
          ψ₁ (baryWeight g.tri j x) * g.grad j (u k)

/-- Definitional unfolding of `IsRsdMod`. -/
theorem isRsdMod_def (ψ₀ ψ₁ : ℝ → ℝ) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (H : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsRsdMod ψ₀ ψ₁ g u H = (IsC0OneOn g.tri.closedSimplex H ∧
      ∀ i j k : Fin 3, (i, j, k) ∈ S3 → ∀ x ∈ g.tri.faceSet {i, j},
        c1FDeriv g.tri.closedSimplex (basicTriInterp ψ₀ ψ₁ g - H) x (u k) =
          ψ₁ (baryWeight g.tri i x) * g.grad i (u k) +
            ψ₁ (baryWeight g.tri j x) * g.grad j (u k)) := rfl

/-- Equivalence characterization of `IsRsdMod`. -/
theorem isRsdMod_iff (ψ₀ ψ₁ : ℝ → ℝ) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (H : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsRsdMod ψ₀ ψ₁ g u H ↔ IsC0OneOn g.tri.closedSimplex H ∧
      ∀ i j k : Fin 3, (i, j, k) ∈ S3 → ∀ x ∈ g.tri.faceSet {i, j},
        c1FDeriv g.tri.closedSimplex (basicTriInterp ψ₀ ψ₁ g - H) x (u k) =
          ψ₁ (baryWeight g.tri i x) * g.grad i (u k) +
            ψ₁ (baryWeight g.tri j x) * g.grad j (u k) := Iff.rfl

/-- Characterization of RSD modifiers via edge-point directional derivatives: for an admissible
shape pair `(ψ₀, ψ₁)` and $H \in C_0^1(T)$, `H` is an RSD modifier along `u` iff
`H'(edgePoint g.tri i j t)(u k)` equals the exact target derivative on every edge. -/
theorem isRsdMod_iff_edgePoint {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : IsC0OneOn g.tri.closedSimplex H) :
    IsRsdMod ψ₀ ψ₁ g u H ↔
      ∀ i j k : Fin 3, (i, j, k) ∈ S3 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        c1FDeriv g.tri.closedSimplex H (edgePoint g.tri i j t) (u k) =
          (extDerivReal (Set.Icc 0 1) ψ₀ t * g.val i +
            extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t) *
              g.grad i (g.tri.points j - g.tri.points i)) * derivWeight g.tri i (u k) +
          (extDerivReal (Set.Icc 0 1) ψ₀ (1 - t) * g.val j +
            extDerivReal (Set.Icc 0 1) ψ₁ (1 - t) * t *
              g.grad j (g.tri.points i - g.tri.points j)) * derivWeight g.tri j (u k) := by
  have hF0 := basicTriInterp_isC1On hψ.isC1OnReal_left hψ.isC1OnReal_right g
  let lhs := fun i j k t ↦ c1FDeriv g.tri.closedSimplex
    (basicTriInterp ψ₀ ψ₁ g - H) (edgePoint g.tri i j t) (u k) =
      ψ₁ (baryWeight g.tri i (edgePoint g.tri i j t)) * g.grad i (u k) +
        ψ₁ (baryWeight g.tri j (edgePoint g.tri i j t)) * g.grad j (u k)
  let rhs := fun i j k t ↦ c1FDeriv g.tri.closedSimplex H (edgePoint g.tri i j t) (u k) =
    (extDerivReal (Set.Icc 0 1) ψ₀ t * g.val i + extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t) *
        g.grad i (g.tri.points j - g.tri.points i)) * derivWeight g.tri i (u k) +
    (extDerivReal (Set.Icc 0 1) ψ₀ (1 - t) * g.val j +
        extDerivReal (Set.Icc 0 1) ψ₁ (1 - t) * t *
          g.grad j (g.tri.points i - g.tri.points j)) * derivWeight g.tri j (u k)
  have hpt : ∀ {i j k : Fin 3} (_ : (i, j, k) ∈ S3) {t : ℝ} (_ : t ∈ Set.Icc (0 : ℝ) 1),
      lhs i j k t ↔ rhs i j k t := by
    intro i j k hijk t ht
    rw [mem_S3_iff] at hijk; rcases hijk with ⟨hij, hjk, hik⟩
    dsimp only [lhs, rhs]
    rw [c1FDeriv_sub hF0 hH.2.1 (edgePoint_mem_closedSimplex g.tri i j ht), sub_apply,
      c1FDeriv_basicTriInterp_edgePoint_apply hψ g hij hjk hik ht (u k),
      baryWeight_edgePoint_left g.tri hij t, baryWeight_edgePoint_right g.tri hij t]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [isRsdMod_iff]
  refine ⟨fun ⟨_, hmod⟩ i j k hijk t ht ↦ (hpt hijk ht).mp (hmod i j k hijk _
      (edgePoint_mem_faceSet g.tri i j ht)), fun hedge ↦ ⟨hH, fun i j k hijk x hx ↦ ?_⟩⟩
  obtain ⟨t, ht, rfl⟩ := (mem_faceSet_pair_iff_exists_edgePoint g.tri i j x).mp hx
  exact (hpt hijk ht).mpr (hedge i j k hijk t ht)

end RsdModSection

/-! ### 4. RSD Rules (`IsRsdRuleOn`, `IsRsdRule`) and Main Theorem -/

section Theorem35

/-- RSD rule condition on an explicit domain `Ω ⊆ ℝ³`: `[ψ₀, ψ₁, χ₀, χ₁]` is an RSD rule on
`Ω` if `(ψ₀, ψ₁)` is admissible, `unitSimplex3 ⊆ Ω`, `unitSimplex3Interior ⊆ interior Ω`,
`χ₀, χ₁ ∈ C^1(Ω)`, `χ₀, χ₁` vanish on `unitSimplex3Edge k`, and `extPartialDeriv Ω` satisfies
the boundary-derivative conditions on the standard simplex edges. -/
def IsRsdRuleOn (Ω : Set (EuclideanSpace ℝ (Fin 3))) (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  IsAdmissibleShapePair ψ₀ ψ₁ ∧ unitSimplex3 ⊆ Ω ∧ unitSimplex3Interior ⊆ interior Ω ∧
    IsC1On Ω χ₀ ∧ IsC1On Ω χ₁ ∧
    (∀ k : Fin 3, ∀ t ∈ unitSimplex3Edge k, χ₀ t = 0 ∧ χ₁ t = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      extPartialDeriv Ω χ₀ 2 (vec3 t (1 - t) 0) = extDerivReal (Set.Icc 0 1) ψ₀ t ∧
      extPartialDeriv Ω χ₁ 2 (vec3 t (1 - t) 0) = extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t)) ∧
    (∀ t ∈ unitSimplex3Edge 0 ∪ unitSimplex3Edge 1, ∀ m : Fin 3,
      extPartialDeriv Ω χ₀ m t = 0 ∧ extPartialDeriv Ω χ₁ m t = 0) ∧
    (∀ t ∈ unitSimplex3Edge 2, ∀ m ∈ ({0, 1} : Finset (Fin 3)),
      extPartialDeriv Ω χ₀ m t = 0 ∧ extPartialDeriv Ω χ₁ m t = 0)

/-- Definitional unfolding of `IsRsdRuleOn`. -/
theorem isRsdRuleOn_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁ = (IsAdmissibleShapePair ψ₀ ψ₁ ∧ unitSimplex3 ⊆ Ω ∧
      unitSimplex3Interior ⊆ interior Ω ∧ IsC1On Ω χ₀ ∧ IsC1On Ω χ₁ ∧
      (∀ k : Fin 3, ∀ t ∈ unitSimplex3Edge k, χ₀ t = 0 ∧ χ₁ t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        extPartialDeriv Ω χ₀ 2 (vec3 t (1 - t) 0) = extDerivReal (Set.Icc 0 1) ψ₀ t ∧
        extPartialDeriv Ω χ₁ 2 (vec3 t (1 - t) 0) = extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t)) ∧
      (∀ t ∈ unitSimplex3Edge 0 ∪ unitSimplex3Edge 1, ∀ m : Fin 3,
        extPartialDeriv Ω χ₀ m t = 0 ∧ extPartialDeriv Ω χ₁ m t = 0) ∧
      (∀ t ∈ unitSimplex3Edge 2, ∀ m ∈ ({0, 1} : Finset (Fin 3)),
        extPartialDeriv Ω χ₀ m t = 0 ∧ extPartialDeriv Ω χ₁ m t = 0)) := rfl

/-- Domain-free RSD rule predicate: `[ψ₀, ψ₁, χ₀, χ₁]` is an RSD rule if there exists an
ambient domain `Ω ⊆ ℝ³` on which `IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁` holds. -/
def IsRsdRule (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)), IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁

/-- Definitional unfolding of `IsRsdRule`. -/
theorem isRsdRule_def (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsRsdRule ψ₀ ψ₁ χ₀ χ₁ =
      ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)), IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁ := rfl

section Projections
variable {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
  {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}

theorem IsRsdRuleOn.isAdmissibleShapePair (h : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) :
    IsAdmissibleShapePair ψ₀ ψ₁ := h.1

theorem IsRsdRuleOn.unitSimplex3_subset (h : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) :
    unitSimplex3 ⊆ Ω := h.2.1

theorem IsRsdRuleOn.unitSimplex3Interior_subset_interior (h : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) :
    unitSimplex3Interior ⊆ interior Ω := h.2.2.1

theorem IsRsdRuleOn.isC1On_left (h : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) : IsC1On Ω χ₀ := h.2.2.2.1

theorem IsRsdRuleOn.isC1On_right (h : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) : IsC1On Ω χ₁ := h.2.2.2.2.1

theorem IsRsdRuleOn.eq_zero_edge (h : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {k : Fin 3} {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ unitSimplex3Edge k) :
    χ₀ t = 0 ∧ χ₁ t = 0 := h.2.2.2.2.2.1 k t ht

theorem IsRsdRuleOn.extPartialDeriv_two (h : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extPartialDeriv Ω χ₀ 2 (vec3 t (1 - t) 0) = extDerivReal (Set.Icc 0 1) ψ₀ t ∧
    extPartialDeriv Ω χ₁ 2 (vec3 t (1 - t) 0) = extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t) :=
  h.2.2.2.2.2.2.1 t ht

theorem IsRsdRuleOn.extPartialDeriv_edge_zero_one (h : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ unitSimplex3Edge 0 ∪ unitSimplex3Edge 1) (m : Fin 3) :
    extPartialDeriv Ω χ₀ m t = 0 ∧ extPartialDeriv Ω χ₁ m t = 0 := h.2.2.2.2.2.2.2.1 t ht m

theorem IsRsdRuleOn.extPartialDeriv_edge_two (h : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ unitSimplex3Edge 2)
    {m : Fin 3} (hm : m ∈ ({0, 1} : Finset (Fin 3))) :
    extPartialDeriv Ω χ₀ m t = 0 ∧ extPartialDeriv Ω χ₁ m t = 0 := h.2.2.2.2.2.2.2.2 t ht m hm

theorem IsRsdRuleOn.isRsdRule (h : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) : IsRsdRule ψ₀ ψ₁ χ₀ χ₁ := ⟨Ω, h⟩
end Projections

/-- Changing the ambient domain of an RSD rule preserves `IsRsdRuleOn` whenever `χ₀, χ₁` remain
$C^1$ on the new domain `Ω₂`. -/
theorem IsRsdRuleOn.change_domain {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (h₁ : IsRsdRuleOn Ω₁ ψ₀ ψ₁ χ₀ χ₁)
    (hsub₂ : unitSimplex3 ⊆ Ω₂) (hint₂ : unitSimplex3Interior ⊆ interior Ω₂)
    (hχ₀ : IsC1On Ω₂ χ₀) (hχ₁ : IsC1On Ω₂ χ₁) :
    IsRsdRuleOn Ω₂ ψ₀ ψ₁ χ₀ χ₁ := by
  have heq₀ : ∀ m, ∀ t ∈ unitSimplex3, extPartialDeriv Ω₂ χ₀ m t = extPartialDeriv Ω₁ χ₀ m t :=
    fun m t ht ↦ extPartialDeriv_unitSimplex3_eq hsub₂ hint₂ hχ₀ h₁.unitSimplex3_subset
      h₁.unitSimplex3Interior_subset_interior h₁.isC1On_left m ht
  have heq₁ : ∀ m, ∀ t ∈ unitSimplex3, extPartialDeriv Ω₂ χ₁ m t = extPartialDeriv Ω₁ χ₁ m t :=
    fun m t ht ↦ extPartialDeriv_unitSimplex3_eq hsub₂ hint₂ hχ₁ h₁.unitSimplex3_subset
      h₁.unitSimplex3Interior_subset_interior h₁.isC1On_right m ht
  refine ⟨h₁.isAdmissibleShapePair, hsub₂, hint₂, hχ₀, hχ₁, h₁.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro t ht
    have hmem : vec3 t (1 - t) 0 ∈ unitSimplex3 :=
      ⟨fun q ↦ by fin_cases q <;> simp [ht.1, sub_nonneg.mpr ht.2], by simp⟩
    rw [heq₀ 2 _ hmem, heq₁ 2 _ hmem]; exact h₁.extPartialDeriv_two ht
  · intro t ht m
    have hmem : t ∈ unitSimplex3 := by rcases ht with h | h <;> exact h.1
    rw [heq₀ m t hmem, heq₁ m t hmem]; exact h₁.extPartialDeriv_edge_zero_one ht m
  · intro t ht m hm
    rw [heq₀ m t ht.1, heq₁ m t ht.1]; exact h₁.extPartialDeriv_edge_two ht hm

/-- Monotonicity of `IsRsdRuleOn` under domain shrinking when the smaller domain contains
`unitSimplex3`, its interior contains `unitSimplex3Interior`, and it has dense interior. -/
theorem IsRsdRuleOn.mono {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hsub : Ω₁ ⊆ Ω₂) (h₂ : IsRsdRuleOn Ω₂ ψ₀ ψ₁ χ₀ χ₁)
    (hsub₁ : unitSimplex3 ⊆ Ω₁) (hint₁ : unitSimplex3Interior ⊆ interior Ω₁)
    (hdense : Ω₁ ⊆ closure (interior Ω₁)) : IsRsdRuleOn Ω₁ ψ₀ ψ₁ χ₀ χ₁ :=
  h₂.change_domain hsub₁ hint₁ (h₂.isC1On_left.mono hsub hdense)
    (h₂.isC1On_right.mono hsub hdense)

/-- Under the edge-vanishing condition, `rsdCorrection χ₀ χ₁ g u` vanishes at every point of
`frontier g.tri.closedSimplex`. -/
theorem rsdCorrection_eq_zero_of_mem_frontier {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hedge : ∀ k : Fin 3, ∀ t ∈ unitSimplex3Edge k, χ₀ t = 0 ∧ χ₁ t = 0)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier g.tri.closedSimplex) :
    rsdCorrection χ₀ χ₁ g u x = 0 := by
  obtain ⟨hx_cl, k, hk0⟩ := (mem_frontier_closedSimplex_iff g.tri x).mp hx
  rw [rsdCorrection_def, sum_s3_def]
  refine Finset.sum_eq_zero fun ⟨l, m, n⟩ hS ↦ ?_
  have hmem := permBaryTriple_mem_unitSimplex3 g.tri hS hx_cl
  have hk_coord : k = l ∨ k = m ∨ k = n := by
    rw [mem_S3_iff] at hS; fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;> simp_all
  have hvan : χ₀ (permBaryTriple g.tri l m n x) = 0 ∧ χ₁ (permBaryTriple g.tri l m n x) = 0 := by
    rcases hk_coord with rfl | rfl | rfl
    · exact hedge 0 _ ⟨hmem, by simp [permBaryTriple_apply, hk0]⟩
    · exact hedge 1 _ ⟨hmem, by simp [permBaryTriple_apply, hk0]⟩
    · exact hedge 2 _ ⟨hmem, by simp [permBaryTriple_apply, hk0]⟩
  simp [rsdTerm_def, hvan.1, hvan.2]

/-- Boundary-vanishing $C_0^1(T)$ regularity of `rsdCorrection` under `IsRsdRuleOn`. -/
theorem rsdCorrection_isC0OneOn {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsC0OneOn g.tri.closedSimplex (rsdCorrection χ₀ χ₁ g u) :=
  ⟨g.tri.isClosed_closedSimplex, rsdCorrection_isC1On hrule.unitSimplex3_subset
      hrule.unitSimplex3Interior_subset_interior hrule.isC1On_left hrule.isC1On_right g u,
    fun _ hx ↦ rsdCorrection_eq_zero_of_mem_frontier hrule.2.2.2.2.2.1 g u hx⟩

/-- Edge coincidence of `rsdInterp` with `basicTriInterp` under `IsRsdRuleOn`. -/
theorem rsdInterp_eq_basicTriInterp_on_edge {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) {i j : Fin 3} (hij : i ≠ j)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ g.tri.faceSet {i, j}) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ g u x = basicTriInterp ψ₀ ψ₁ g x :=
  sub_eq_basicTriInterp_on_edge ψ₀ ψ₁ g (rsdCorrection_isC0OneOn hrule g u) hij hx

/-- Vertex value interpolation of `rsdInterp` under `IsRsdRuleOn`. -/
theorem rsdInterp_vertex {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ g u (g.tri.points i) = g.val i :=
  sub_vertex_eq_val hrule.isAdmissibleShapePair g (rsdCorrection_isC0OneOn hrule g u) i

/-- Vertex gradient interpolation of `rsdInterp` under `IsRsdRuleOn`. -/
theorem c1FDeriv_rsdInterp_vertex {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    c1FDeriv g.tri.closedSimplex (rsdInterp ψ₀ ψ₁ χ₀ χ₁ g u) (g.tri.points i) = g.grad i :=
  c1FDeriv_sub_vertex_eq_grad hrule.isAdmissibleShapePair g (rsdCorrection_isC0OneOn hrule g u) i

/-- Boundary vanishing along edges: under `IsRsdRuleOn`, `rsdCorrection χ₀ χ₁ g u` vanishes at
every edge point `edgePoint g.tri i j t` (`(i, j, k) ∈ S3`, `t ∈ [0, 1]`). -/
theorem rsdCorrection_edgePoint {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {i j k : Fin 3} (hijk : (i, j, k) ∈ S3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    rsdCorrection χ₀ χ₁ g u (edgePoint g.tri i j t) = 0 := by
  rw [mem_S3_iff] at hijk
  exact eq_zero_on_edge_of_isC0OneOn (rsdCorrection_isC0OneOn hrule g u) hijk.1
    (edgePoint_mem_faceSet g.tri i j ht)

/-- Edge-point directional derivative of the RSD correction under `IsRsdRuleOn` and transversal
edge directions `hu`. -/
theorem c1FDeriv_rsdCorrection_edgePoint {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (g : FirstOrderGerm) {u : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hu : IsTransversalEdgeDirs g.tri u) {i j k : Fin 3} (hijk : (i, j, k) ∈ S3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    c1FDeriv g.tri.closedSimplex (rsdCorrection χ₀ χ₁ g u) (edgePoint g.tri i j t) (u k) =
      (extDerivReal (Set.Icc 0 1) ψ₀ t * g.val i +
        extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t) *
          g.grad i (g.tri.points j - g.tri.points i)) * derivWeight g.tri i (u k) +
      (extDerivReal (Set.Icc 0 1) ψ₀ (1 - t) * g.val j +
        extDerivReal (Set.Icc 0 1) ψ₁ (1 - t) * t *
          g.grad j (g.tri.points i - g.tri.points j)) * derivWeight g.tri j (u k) := by
  rw [c1FDeriv_rsdCorrection hrule.unitSimplex3_subset hrule.unitSimplex3Interior_subset_interior
      hrule.isC1On_left hrule.isC1On_right g u (edgePoint_mem_closedSimplex g.tri i j ht),
    rsdCorrectionDeriv_apply, sum_s3_eq_six_perm _ hijk]
  have hpts := permBaryTriple_edgePoint g.tri hijk t
  have h01 : 0 ≤ t ∧ 0 ≤ 1 - t := ⟨ht.1, sub_nonneg.mpr ht.2⟩
  have hedge : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      vec3 a b 0 ∈ unitSimplex3Edge 2 ∧ vec3 0 a b ∈ unitSimplex3Edge 0 ∧
      vec3 a 0 b ∈ unitSimplex3Edge 1 := fun a b ha hb hs ↦
    ⟨⟨⟨fun q ↦ by fin_cases q <;> simp [ha, hb], by simpa using hs⟩, rfl⟩,
     ⟨⟨fun q ↦ by fin_cases q <;> simp [ha, hb], by simpa using hs⟩, rfl⟩,
     ⟨⟨fun q ↦ by fin_cases q <;> simp [ha, hb], by simpa using hs⟩, rfl⟩⟩
  have hp1 := hedge t (1 - t) h01.1 h01.2 (by ring)
  have hp2 := hedge (1 - t) t h01.2 h01.1 (by ring)
  have hz_ikj := hrule.extPartialDeriv_edge_zero_one (Or.inr hp1.2.2)
  have hz_kij := hrule.extPartialDeriv_edge_zero_one (Or.inl hp1.2.1)
  have hz_jki := hrule.extPartialDeriv_edge_zero_one (Or.inr hp2.2.2)
  have hz_kji := hrule.extPartialDeriv_edge_zero_one (Or.inl hp2.2.1)
  have he2_ijk := hrule.extPartialDeriv_two ht
  have he2_jik := hrule.extPartialDeriv_two ⟨h01.2, by linarith [ht.1]⟩
  rw [sub_sub_cancel] at he2_jik
  have hm0 := hrule.extPartialDeriv_edge_two hp1.1 (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset _))
  have hm1 := hrule.extPartialDeriv_edge_two hp1.1 (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset _))
  have hm0' := hrule.extPartialDeriv_edge_two hp2.1 (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset _))
  have hm1' := hrule.extPartialDeriv_edge_two hp2.1 (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset _))
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hpts.1, hpts.2.1, hpts.2.2.1, hpts.2.2.2.1, hpts.2.2.2.2.1, hpts.2.2.2.2.2,
    hm0.1, hm0.2, hm1.1, hm1.2, hm0'.1, hm0'.2, hm1'.1, hm1'.2,
    he2_ijk.1, he2_ijk.2, he2_jik.1, he2_jik.2, hz_ikj, hz_kij, hz_jki, hz_kji,
    zero_mul, zero_add, add_zero, mul_zero]
  field_simp [hu.derivWeight_ne_zero k]

/-- Under `IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁` and transversal edge directions `hu`,
`rsdCorrection χ₀ χ₁ g u` is an RSD modifier of `basicTriInterp ψ₀ ψ₁ g` with respect to `u`. -/
theorem isRsdMod_rsdCorrection {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (g : FirstOrderGerm) {u : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hu : IsTransversalEdgeDirs g.tri u) :
    IsRsdMod ψ₀ ψ₁ g u (rsdCorrection χ₀ χ₁ g u) :=
  (isRsdMod_iff_edgePoint hrule.isAdmissibleShapePair g u
    (rsdCorrection_isC0OneOn hrule g u)).mpr fun _ _ _ hijk _ ht ↦
      c1FDeriv_rsdCorrection_edgePoint hrule g hu hijk ht

end Theorem35

/-! ### 5. Existence via Convolution Smoothing (Corollary 3.12) -/

section Corollary312

private noncomputable def planarHomogExt (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 + x 1 = 0 then 0 else (x 0 + x 1) * g (x 0 / (x 0 + x 1))

private lemma planarHomogExt_edge (g : ℝ → ℝ) (t : ℝ) :
    planarHomogExt g (vec2 t (1 - t)) = g t := by
  simp [planarHomogExt]

private lemma mapsTo_div_sum_unitInterval :
    MapsTo (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 / (x 0 + x 1))
      (nonnegOrthant 2) (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  by_cases hsum : x 0 + x 1 = 0
  · simp [hsum]
  · have hpos : 0 < x 0 + x 1 := lt_of_le_of_ne (add_nonneg hx0 hx1) (Ne.symm hsum)
    exact ⟨div_nonneg hx0 hpos.le, (div_le_one hpos).mpr (by linarith)⟩

private lemma continuousWithinAt_div_sum_comp {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ nonnegOrthant 2) (hpos : 0 < x₀ 0 + x₀ 1) :
    ContinuousWithinAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ g (x 0 / (x 0 + x 1)))
      (nonnegOrthant 2) x₀ := by
  have hp0 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous
  have hp1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous
  exact (hg _ (mapsTo_div_sum_unitInterval hx₀)).comp
    (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 / (x 0 + x 1))
    (hp0.continuousWithinAt.div (hp0.add hp1).continuousWithinAt hpos.ne')
    mapsTo_div_sum_unitInterval

private lemma continuousOn_nonnegOrthant2_of_pos_bound
    {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcont_pos : ∀ x₀ ∈ nonnegOrthant 2, 0 < x₀ 0 + x₀ 1 →
      ContinuousWithinAt F (nonnegOrthant 2) x₀)
    (hzero : F 0 = 0)
    (hbound : ∃ C > 0, ∀ x ∈ nonnegOrthant 2, dist x 0 < 1 → |F x| ≤ C * (x 0 + x 1)) :
    ContinuousOn F (nonnegOrthant 2) := by
  intro x₀ hx₀
  by_cases hpos : 0 < x₀ 0 + x₀ 1
  · exact hcont_pos x₀ hx₀ hpos
  · have hx₀_eq : x₀ = 0 := PiLp.ext fun k ↦ by fin_cases k <;> simp <;> linarith [hx₀ 0, hx₀ 1]
    obtain ⟨C, hC, hbd⟩ := hbound
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (2 * C)), lt_min zero_lt_one (div_pos hε (by positivity)), fun x hx hd ↦ ?_⟩
    rw [hx₀_eq] at hd; rw [hx₀_eq, hzero, Real.dist_eq, sub_zero]
    have hx_lt : ∀ k : Fin 2, x k < ε / (2 * C) := fun k ↦ by
      have h := (PiLp.norm_apply_le x k).trans_lt (lt_of_lt_of_le (dist_zero_right x ▸ hd)
        (min_le_right _ _))
      rwa [Real.norm_of_nonneg (hx k)] at h
    have hsum_lt : x 0 + x 1 < ε / C :=
      (add_lt_add (hx_lt 0) (hx_lt 1)).trans_eq (by ring)
    calc |F x| ≤ C * (x 0 + x 1) := hbd x hx (lt_of_lt_of_le hd (min_le_left _ _))
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hsum_lt hC
      _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma continuousWithinAt_ite_sum_pos {G : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < x₀ 0 + x₀ 1)
    (hG : ContinuousWithinAt G (nonnegOrthant 2) x₀) :
    ContinuousWithinAt (fun x ↦ if x 0 + x 1 = 0 then 0 else G x) (nonnegOrthant 2) x₀ := by
  have hp0 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous
  have hp1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous
  refine hG.congr_of_eventuallyEq ?_ (ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne')
  filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const (hp0.add hp1)).mem_nhds
    hpos)] with x hxp
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hxp.ne'

private lemma planarHomog_frontier_zero {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (nonnegOrthant 2)) :
    (if x 0 + x 1 = 0 then 0 else w x * g (x 0 / (x 0 + x 1))) = 0 := by
  rw [frontier_nonnegOrthant] at hx; obtain ⟨_, k, hk⟩ := hx
  by_cases hsum : x 0 + x 1 = 0
  · simp [hsum]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
    fin_cases k <;> dsimp at hk
    · simp [hk, hg0]
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hsum (by linarith)
      simp [hk, div_self hx0, hg1]

private lemma isC0ZeroOn_planarHomogExt {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) : IsC0ZeroOn (nonnegOrthant 2) (planarHomogExt g) := by
  refine ⟨isClosed_nonnegOrthant 2, continuousOn_nonnegOrthant2_of_pos_bound ?_ ?_ ?_,
    fun _ hx ↦ planarHomog_frontier_zero hg0 hg1 (fun y ↦ y 0 + y 1) hx⟩
  · intro x₀ hx₀ hpos
    have hp0 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous
    have hp1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous
    exact continuousWithinAt_ite_sum_pos hpos ((hp0.add hp1).continuousWithinAt.mul
      (continuousWithinAt_div_sum_comp hg_cont hx₀ hpos))
  · simp [planarHomogExt]
  · obtain ⟨sM, -, hsM⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
      hg_cont.norm
    refine ⟨‖g sM‖ + 1, by positivity, fun x hx _ ↦ ?_⟩
    by_cases hsum : x 0 + x 1 = 0
    · simp [planarHomogExt, hsum]
    · rw [planarHomogExt, ite_eq_right_iff.mpr fun h ↦ absurd h hsum, abs_mul,
        abs_of_nonneg (add_nonneg (hx 0) (hx 1)), mul_comm (x 0 + x 1)]
      have hle : |g (x 0 / (x 0 + x 1))| ≤ ‖g sM‖ := hsM (mapsTo_div_sum_unitInterval hx)
      exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (hx 0) (hx 1))

/-- Existence of $C_0^1(\mathbb{R}_+^3)$ RSD rules: for every admissible shape pair
`(ψ₀, ψ₁)`, there exist `χ₀, χ₁ ∈ C₀¹(ℝ₊³)` satisfying `IsRsdRuleOn (nonnegOrthant 3) ψ₀ ψ₁
χ₀ χ₁`. -/
theorem exists_isRsdRuleOn_nonnegOrthant {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ : IsAdmissibleShapePair ψ₀ ψ₁) :
    ∃ χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ,
      IsC0OneOn (nonnegOrthant 3) χ₀ ∧ IsC0OneOn (nonnegOrthant 3) χ₁ ∧
      IsRsdRuleOn (nonnegOrthant 3) ψ₀ ψ₁ χ₀ χ₁ := by
  let h₀ := planarHomogExt (extDerivReal (Set.Icc 0 1) ψ₀)
  let h₁ := planarHomogExt (fun t ↦ extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t))
  have hh₀ : IsC0ZeroOn (nonnegOrthant 2) h₀ :=
    isC0ZeroOn_planarHomogExt hψ.isC1OnReal_left.continuousOn_extDerivReal
      hψ.deriv_left_zero hψ.deriv_left_one
  have hh₁ : IsC0ZeroOn (nonnegOrthant 2) h₁ :=
    isC0ZeroOn_planarHomogExt (hψ.isC1OnReal_right.continuousOn_extDerivReal.mul
      (continuous_const.sub continuous_id).continuousOn) (by simp [hψ.deriv_right_zero]) (by simp)
  obtain ⟨χ₀, hc0, hd0⟩ := exists_isC0OneOn_convolution hh₀
  obtain ⟨χ₁, hc1, hd1⟩ := exists_isC0OneOn_convolution hh₁
  refine ⟨χ₀, χ₁, hc0, hc1, hψ, unitSimplex3_subset_nonnegOrthant,
    unitSimplex3Interior_subset_interior_nonnegOrthant, hc0.2.1, hc1.2.1, ?_, ?_, ?_, ?_⟩
  · intro k t ht
    have hni : t ∉ interior (nonnegOrthant 3) := fun h ↦ by
      rw [interior_nonnegOrthant_eq_posOrthant] at h; exact (h k).ne' ht.2
    exact ⟨hc0.eq_zero_of_mem_diff_interior ⟨unitSimplex3_subset_nonnegOrthant ht.1, hni⟩,
      hc1.eq_zero_of_mem_diff_interior ⟨unitSimplex3_subset_nonnegOrthant ht.1, hni⟩⟩
  · intro t ht
    have h0 := (hd0 t (1 - t) 0 ht.1 (sub_nonneg.mpr ht.2) le_rfl).2.1
    have h1 := (hd1 t (1 - t) 0 ht.1 (sub_nonneg.mpr ht.2) le_rfl).2.1
    dsimp [h₀, h₁] at h0 h1; rw [planarHomogExt_edge] at h0 h1; exact ⟨h0, h1⟩
  · intro t ht m
    rcases ht with ht0 | ht1
    · rw [show t = vec3 0 (t 1) (t 2) by apply vec3_ext <;> simp [ht0.2]]
      have hp0 := hd0 0 (t 1) (t 2) le_rfl (ht0.1.1 1) (ht0.1.1 2)
      have hp1 := hd1 0 (t 1) (t 2) le_rfl (ht0.1.1 1) (ht0.1.1 2)
      fin_cases m <;> [exact ⟨(hp0.1 0 (by decide)).1, (hp1.1 0 (by decide)).1⟩;
        exact ⟨(hp0.1 1 (by decide)).1, (hp1.1 1 (by decide)).1⟩; exact ⟨hp0.2.2.1, hp1.2.2.1⟩]
    · rw [show t = vec3 (t 0) 0 (t 2) by apply vec3_ext <;> simp [ht1.2]]
      have hp0 := hd0 (t 0) 0 (t 2) (ht1.1.1 0) le_rfl (ht1.1.1 2)
      have hp1 := hd1 (t 0) 0 (t 2) (ht1.1.1 0) le_rfl (ht1.1.1 2)
      fin_cases m <;> [exact ⟨(hp0.1 0 (by decide)).2.1, (hp1.1 0 (by decide)).2.1⟩;
        exact ⟨(hp0.1 1 (by decide)).2.1, (hp1.1 1 (by decide)).2.1⟩; exact ⟨hp0.2.2.2, hp1.2.2.2⟩]
  · intro t ht m hm
    rw [show t = vec3 (t 0) (t 1) 0 by apply vec3_ext <;> simp [ht.2]]
    exact ⟨((hd0 (t 0) (t 1) 0 (ht.1.1 0) (ht.1.1 1) le_rfl).1 m hm).2.2,
      ((hd1 (t 0) (t 1) 0 (ht.1.1 0) (ht.1.1 1) le_rfl).1 m hm).2.2⟩

/-- Existence of punctured-orthant RSD rules: for every admissible shape pair `(ψ₀, ψ₁)`, there
exist `χ₀, χ₁` satisfying `IsRsdRuleOn (nonnegOrthantPunctured 3) ψ₀ ψ₁ χ₀ χ₁` and vanishing on
`nonnegOrthantPunctured 3 \ interior (nonnegOrthantPunctured 3)`. -/
theorem exists_isRsdRuleOn_nonnegOrthantPunctured {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ : IsAdmissibleShapePair ψ₀ ψ₁) :
    ∃ χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ,
      IsRsdRuleOn (nonnegOrthantPunctured 3) ψ₀ ψ₁ χ₀ χ₁ ∧
      ∀ x ∈ nonnegOrthantPunctured 3 \ interior (nonnegOrthantPunctured 3),
        χ₀ x = 0 ∧ χ₁ x = 0 := by
  obtain ⟨χ₀, χ₁, hc0, hc1, hrule⟩ := exists_isRsdRuleOn_nonnegOrthant hψ
  refine ⟨χ₀, χ₁, hrule.mono Set.sdiff_subset unitSimplex3_subset_nonnegOrthantPunctured
    unitSimplex3Interior_subset_interior_nonnegOrthantPunctured
    (nonnegOrthantPunctured_subset_closure_interior 3), fun x hx ↦ ?_⟩
  rw [nonnegOrthantPunctured_diff_interior] at hx
  have hfr : x ∈ frontier (nonnegOrthant 3) := frontier_nonnegOrthant 3 ▸ ⟨hx.1.1, hx.2⟩
  exact ⟨hc0.2.2 x hfr, hc1.2.2 x hfr⟩

/-- Domain-free existence of RSD rules: every admissible shape pair extends to an RSD rule. -/
theorem exists_isRsdRule {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁) :
    ∃ χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ, IsRsdRule ψ₀ ψ₁ χ₀ χ₁ := by
  obtain ⟨χ₀, χ₁, _, _, hrule⟩ := exists_isRsdRuleOn_nonnegOrthant hψ
  exact ⟨χ₀, χ₁, hrule.isRsdRule⟩

end Corollary312

/-! ### 6. Product Construction (Proposition 3.14), Examples 3.15, and Remark 3.16 -/

section Constructions

private noncomputable def proj01Affine :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := vec2 (x 0) (x 1)
  linear :=
    { toFun := fun v ↦ vec2 (v 0) (v 1)
      map_add' := fun u v ↦ by apply vec2_ext <;> simp
      map_smul' := fun r v ↦ by apply vec2_ext <;> simp }
  map_vadd' := fun x v ↦ by apply vec2_ext <;> simp [vadd_eq_add, add_comm]

private lemma proj01Affine_mapsTo : MapsTo proj01Affine (nonnegOrthant 3) (nonnegOrthant 2) :=
  fun _ hx k ↦ by fin_cases k <;> simp [proj01Affine, hx 0, hx 1]

private lemma extPartialDeriv_proj01_comp {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC1On (nonnegOrthant 2) h) (m : Fin 3) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ nonnegOrthant 3) :
    extPartialDeriv (nonnegOrthant 3) (h ∘ proj01Affine) m x = match m with
      | 0 => extPartialDeriv (nonnegOrthant 2) h 0 (vec2 (x 0) (x 1))
      | 1 => extPartialDeriv (nonnegOrthant 2) h 1 (vec2 (x 0) (x 1))
      | 2 => 0 := by
  rw [← c1FDeriv_single (nonnegOrthant 3) (h ∘ proj01Affine) x m,
    c1FDeriv_comp_affine_of_convex (convex_nonnegOrthant 2) hh
      (nonnegOrthant_subset_closure_interior 3) proj01Affine proj01Affine_mapsTo hx]
  have heq : vec2 (EuclideanSpace.single m (1 : ℝ) 0) (EuclideanSpace.single m (1 : ℝ) 1) =
      match m with | 0 => EuclideanSpace.single 0 1 | 1 => EuclideanSpace.single 1 1 | 2 => 0 := by
    fin_cases m <;> apply vec2_ext <;> simp
  change c1FDeriv (nonnegOrthant 2) h (vec2 (x 0) (x 1))
      (vec2 (EuclideanSpace.single m (1 : ℝ) 0) (EuclideanSpace.single m (1 : ℝ) 1)) = _
  rw [heq]; fin_cases m <;> simp

/-- Product construction regularity: if $h \in C_0^1(\mathbb{R}_+^2)$, then
$\chi(t_0, t_1, t_2) = h(t_0, t_1) t_2$ belongs to $C_0^1(\mathbb{R}_+^3)$. -/
theorem isC0OneOn_prod_t2 {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0OneOn (nonnegOrthant 2) h) :
    IsC0OneOn (nonnegOrthant 3) (fun x ↦ h (vec2 (x 0) (x 1)) * x 2) := by
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hc1_p := hh.2.1.comp_affine_of_convex (convex_nonnegOrthant 2)
    (nonnegOrthant_subset_closure_interior 3) proj01Affine proj01Affine_mapsTo
  have hc1_2 := IsC1On.of_contDiff (nonnegOrthant_subset_closure_interior 3) p2.contDiff
  refine ⟨isClosed_nonnegOrthant 3, hc1_p.mul hc1_2, fun x hx ↦ ?_⟩
  rw [frontier_nonnegOrthant] at hx; obtain ⟨hxnn, k, hk⟩ := hx
  fin_cases k <;> dsimp at hk
  · exact mul_eq_zero_of_left (hh.2.2 _ (frontier_nonnegOrthant 2 ▸
      ⟨fun i ↦ by fin_cases i <;> simp [hxnn 0, hxnn 1], 0, by simp [hk]⟩)) _
  · exact mul_eq_zero_of_left (hh.2.2 _ (frontier_nonnegOrthant 2 ▸
      ⟨fun i ↦ by fin_cases i <;> simp [hxnn 0, hxnn 1], 1, by simp [hk]⟩)) _
  · simp [hk]

/-- Extended partial derivatives of `(x ↦ h (vec2 (x 0) (x 1)) * x 2)` on `nonnegOrthant 3`. -/
theorem extPartialDeriv_prod_t2 {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC1On (nonnegOrthant 2) h) (m : Fin 3) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ nonnegOrthant 3) :
    extPartialDeriv (nonnegOrthant 3) (fun y ↦ h (vec2 (y 0) (y 1)) * y 2) m x = match m with
      | 0 => extPartialDeriv (nonnegOrthant 2) h 0 (vec2 (x 0) (x 1)) * x 2
      | 1 => extPartialDeriv (nonnegOrthant 2) h 1 (vec2 (x 0) (x 1)) * x 2
      | 2 => h (vec2 (x 0) (x 1)) := by
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hc1_p := hh.comp_affine_of_convex (convex_nonnegOrthant 2)
    (nonnegOrthant_subset_closure_interior 3) proj01Affine proj01Affine_mapsTo
  have hc1_2 := IsC1On.of_contDiff (nonnegOrthant_subset_closure_interior 3) p2.contDiff
  change extPartialDeriv (nonnegOrthant 3) ((h ∘ proj01Affine) * p2) m x = _
  rw [extPartialDeriv_mul hc1_p hc1_2 m hx, extPartialDeriv_proj01_comp hh m hx,
    ← c1FDeriv_single (nonnegOrthant 3) p2 x m,
    c1FDeriv_eq_fderiv_of_contDiff (nonnegOrthant_subset_closure_interior 3) p2.contDiff hx,
    p2.hasFDerivAt.fderiv]
  fin_cases m <;> [simp [p2, mul_comm]; simp [p2, mul_comm]; (simp [p2]; rfl)]

private lemma extPartialDeriv_nonnegOrthant2_axis_zero {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0OneOn (nonnegOrthant 2) h) (k : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    extPartialDeriv (nonnegOrthant 2) h k (t • EuclideanSpace.single k 1) = 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • EuclideanSpace.single k 1
  have hγ_d : HasDerivWithinAt γ (EuclideanSpace.single k 1) (Set.Ici 0) t := by
    simpa [γ] using
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single k (1 : ℝ))).hasDerivWithinAt
  have hmem : ∀ s : ℝ, 0 ≤ s → γ s ∈ nonnegOrthant 2 := fun s hs i ↦ by
    fin_cases k <;> fin_cases i <;> simp [γ, hs]
  have hfr : ∀ s : ℝ, 0 ≤ s → γ s ∈ frontier (nonnegOrthant 2) := fun s hs ↦ by
    refine frontier_nonnegOrthant 2 ▸ ⟨hmem s hs, ?_⟩
    fin_cases k <;> [exact ⟨1, by simp [γ]⟩; exact ⟨0, by simp [γ]⟩]
  have hcomp := (hasFDerivWithinAt_c1FDeriv_of_convex (convex_nonnegOrthant 2) hh.2.1
    (hmem t ht)).comp_hasDerivWithinAt t hγ_d fun s hs ↦ hmem s (Set.mem_Ici.mp hs)
  have hzero : HasDerivWithinAt (h ∘ γ) 0 (Set.Ici 0) t :=
    (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)).congr
      (fun s hs ↦ hh.2.2 _ (hfr s (Set.mem_Ici.mp hs))) (hh.2.2 _ (hfr t ht))
  simpa [γ, c1FDeriv_single] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffOn_Ici 0 t ht).eq hcomp hzero)

private lemma extPartialDeriv_nonnegOrthant2_tangential {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : IsC0OneOn (nonnegOrthant 2) h) {t : ℝ} (ht : 0 ≤ t) :
    extPartialDeriv (nonnegOrthant 2) h 1 (vec2 0 t) = 0 ∧
    extPartialDeriv (nonnegOrthant 2) h 0 (vec2 t 0) = 0 :=
  ⟨(by apply vec2_ext <;> simp : vec2 0 t = t • EuclideanSpace.single (1 : Fin 2) 1) ▸
      extPartialDeriv_nonnegOrthant2_axis_zero hh 1 ht,
   (by apply vec2_ext <;> simp : vec2 t 0 = t • EuclideanSpace.single (0 : Fin 2) 1) ▸
      extPartialDeriv_nonnegOrthant2_axis_zero hh 0 ht⟩

/-- Product construction of RSD rules on $\mathbb{R}_+^3$: if `(ψ₀, ψ₁)` is admissible,
`h₀, h₁ ∈ C₀¹(ℝ₊²)` satisfy the edge identities on `[0, 1]` together with vanishing normal
derivatives along the boundary rays `{0} × ℝ₊` and `ℝ₊ × {0}`, then
`χ_r(t₀, t₁, t₂) = h_r(t₀, t₁) * t₂` form an RSD rule on `nonnegOrthant 3` lying in
$C_0^1(\mathbb{R}_+^3)$. -/
theorem isRsdRuleOn_of_prod_t2 {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    {h₀ h₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh₀ : IsC0OneOn (nonnegOrthant 2) h₀) (hh₁ : IsC0OneOn (nonnegOrthant 2) h₁)
    (hed₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, h₀ (vec2 t (1 - t)) = extDerivReal (Set.Icc 0 1) ψ₀ t)
    (hed₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      h₁ (vec2 t (1 - t)) = extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t))
    (hn₀ : ∀ t : ℝ, 0 ≤ t → extPartialDeriv (nonnegOrthant 2) h₀ 0 (vec2 0 t) = 0 ∧
      extPartialDeriv (nonnegOrthant 2) h₀ 1 (vec2 t 0) = 0)
    (hn₁ : ∀ t : ℝ, 0 ≤ t → extPartialDeriv (nonnegOrthant 2) h₁ 0 (vec2 0 t) = 0 ∧
      extPartialDeriv (nonnegOrthant 2) h₁ 1 (vec2 t 0) = 0) :
    IsC0OneOn (nonnegOrthant 3) (fun x ↦ h₀ (vec2 (x 0) (x 1)) * x 2) ∧
    IsC0OneOn (nonnegOrthant 3) (fun x ↦ h₁ (vec2 (x 0) (x 1)) * x 2) ∧
    IsRsdRuleOn (nonnegOrthant 3) ψ₀ ψ₁
      (fun x ↦ h₀ (vec2 (x 0) (x 1)) * x 2) (fun x ↦ h₁ (vec2 (x 0) (x 1)) * x 2) := by
  have hc₀ := isC0OneOn_prod_t2 hh₀; have hc₁ := isC0OneOn_prod_t2 hh₁
  refine ⟨hc₀, hc₁, hψ, unitSimplex3_subset_nonnegOrthant,
    unitSimplex3Interior_subset_interior_nonnegOrthant, hc₀.2.1, hc₁.2.1, ?_, ?_, ?_, ?_⟩
  · intro k t ht
    have hni : t ∉ interior (nonnegOrthant 3) := fun h ↦ by
      rw [interior_nonnegOrthant_eq_posOrthant] at h; exact (h k).ne' ht.2
    exact ⟨hc₀.eq_zero_of_mem_diff_interior ⟨unitSimplex3_subset_nonnegOrthant ht.1, hni⟩,
      hc₁.eq_zero_of_mem_diff_interior ⟨unitSimplex3_subset_nonnegOrthant ht.1, hni⟩⟩
  · intro t ht
    have hmem : vec3 t (1 - t) 0 ∈ nonnegOrthant 3 := fun i ↦ by
      fin_cases i <;> simp [ht.1, sub_nonneg.mpr ht.2]
    rw [extPartialDeriv_prod_t2 hh₀.2.1 2 hmem, extPartialDeriv_prod_t2 hh₁.2.1 2 hmem]
    simpa using ⟨hed₀ t ht, hed₁ t ht⟩
  · intro t ht m
    have hmem : t ∈ unitSimplex3 := Or.elim ht (·.1) (·.1)
    rw [extPartialDeriv_prod_t2 hh₀.2.1 m (unitSimplex3_subset_nonnegOrthant hmem),
      extPartialDeriv_prod_t2 hh₁.2.1 m (unitSimplex3_subset_nonnegOrthant hmem)]
    rcases ht with ht0 | ht1
    · have hvec : vec2 (t 0) (t 1) = vec2 0 (t 1) := by apply vec2_ext <;> simp [ht0.2]
      have hfr : vec2 0 (t 1) ∈ frontier (nonnegOrthant 2) := frontier_nonnegOrthant 2 ▸
        ⟨fun i ↦ by fin_cases i <;> simp [ht0.1.1 1], 0, by simp⟩
      fin_cases m <;> simp [hvec, (hn₀ (t 1) (ht0.1.1 1)).1, (hn₁ (t 1) (ht0.1.1 1)).1,
        (extPartialDeriv_nonnegOrthant2_tangential hh₀ (ht0.1.1 1)).1,
        (extPartialDeriv_nonnegOrthant2_tangential hh₁ (ht0.1.1 1)).1,
        hh₀.2.2 _ hfr, hh₁.2.2 _ hfr]
    · have hvec : vec2 (t 0) (t 1) = vec2 (t 0) 0 := by apply vec2_ext <;> simp [ht1.2]
      have hfr : vec2 (t 0) 0 ∈ frontier (nonnegOrthant 2) := frontier_nonnegOrthant 2 ▸
        ⟨fun i ↦ by fin_cases i <;> simp [ht1.1.1 0], 1, by simp⟩
      fin_cases m <;> simp [hvec, (hn₀ (t 0) (ht1.1.1 0)).2, (hn₁ (t 0) (ht1.1.1 0)).2,
        (extPartialDeriv_nonnegOrthant2_tangential hh₀ (ht1.1.1 0)).2,
        (extPartialDeriv_nonnegOrthant2_tangential hh₁ (ht1.1.1 0)).2,
        hh₀.2.2 _ hfr, hh₁.2.2 _ hfr]
  · intro t ht m hm
    rw [extPartialDeriv_prod_t2 hh₀.2.1 m (unitSimplex3_subset_nonnegOrthant ht.1),
      extPartialDeriv_prod_t2 hh₁.2.1 m (unitSimplex3_subset_nonnegOrthant ht.1)]
    rcases Finset.mem_insert.mp hm with rfl | hm1
    · simp [ht.2]
    · rw [Finset.mem_singleton.mp hm1]; simp [ht.2]

private lemma factor_isC0OneOn_and_normal {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsC0OneOnReal (Set.Ici 0) w₁ ∧ extDerivReal (Set.Ici 0) w₁ 0 = 0)
    (hw₂ : IsC0OneOnReal (Set.Ici 0) w₂ ∧ extDerivReal (Set.Ici 0) w₂ 0 = 0) :
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ w₁ (x 0) * w₂ (x 1)
    IsC0OneOn (nonnegOrthant 2) h ∧ (∀ t : ℝ, 0 ≤ t →
      extPartialDeriv (nonnegOrthant 2) h 0 (vec2 0 t) = 0 ∧
      extPartialDeriv (nonnegOrthant 2) h 1 (vec2 t 0) = 0) := by
  intro h
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun k ↦ PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) k
  have hpc : ∀ k, IsC1On (nonnegOrthant 2) (p k) := fun k ↦
    IsC1On.of_contDiff (nonnegOrthant_subset_closure_interior 2) (p k).contDiff
  have hmap : ∀ k, MapsTo (p k) (nonnegOrthant 2) (Set.Ici 0) := fun k x hx ↦ hx k
  have hc0 := hw₁.1.2.1.comp_isC1On_of_convex (convex_Ici 0) (hpc 0) (hmap 0)
  have hc1 := hw₂.1.2.1.comp_isC1On_of_convex (convex_Ici 0) (hpc 1) (hmap 1)
  have hw₁0 : w₁ 0 = 0 := hw₁.1.2.2 0 (by simp)
  have hw₂0 : w₂ 0 = 0 := hw₂.1.2.2 0 (by simp)
  refine ⟨⟨isClosed_nonnegOrthant 2, hc0.mul hc1, fun x hx ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [frontier_nonnegOrthant] at hx; obtain ⟨_, k, hk⟩ := hx
    fin_cases k <;> dsimp at hk <;> simp [h, hk, hw₁0, hw₂0]
  · have hm0 : vec2 0 t ∈ nonnegOrthant 2 := fun i ↦ by fin_cases i <;> simp [ht]
    have hm1 : vec2 t 0 ∈ nonnegOrthant 2 := fun i ↦ by fin_cases i <;> simp [ht]
    have hep : ∀ k m : Fin 2, ∀ x ∈ nonnegOrthant 2,
        extPartialDeriv (nonnegOrthant 2) (p k) m x = if m = k then 1 else 0 := fun k m x hx ↦ by
      rw [← c1FDeriv_single (nonnegOrthant 2) (p k) x m, c1FDeriv_eq_fderiv_of_contDiff
        (nonnegOrthant_subset_closure_interior 2) (p k).contDiff hx, (p k).hasFDerivAt.fderiv]
      fin_cases k <;> fin_cases m <;> simp [p]
    change extPartialDeriv (nonnegOrthant 2) ((w₁ ∘ p 0) * (w₂ ∘ p 1)) 0 (vec2 0 t) = 0 ∧
      extPartialDeriv (nonnegOrthant 2) ((w₁ ∘ p 0) * (w₂ ∘ p 1)) 1 (vec2 t 0) = 0
    simp only [extPartialDeriv_mul hc0 hc1 0 hm0, extPartialDeriv_mul hc0 hc1 1 hm1,
      extPartialDeriv_comp_isC1On_of_convex (convex_Ici 0) hw₁.1.2.1 (hpc 0) (hmap 0) _ hm0,
      extPartialDeriv_comp_isC1On_of_convex (convex_Ici 0) hw₂.1.2.1 (hpc 1) (hmap 1) _ hm0,
      extPartialDeriv_comp_isC1On_of_convex (convex_Ici 0) hw₁.1.2.1 (hpc 0) (hmap 0) _ hm1,
      extPartialDeriv_comp_isC1On_of_convex (convex_Ici 0) hw₂.1.2.1 (hpc 1) (hmap 1) _ hm1,
      hep 0 0 _ hm0, hep 1 0 _ hm0, hep 0 1 _ hm1, hep 1 1 _ hm1]
    simp [p, hw₁0, hw₂0, hw₁.2, hw₂.2]

/-- Factorization criterion for product RSD rules: if `ψ₀'(t) = w₀₁(t) w₀₂(1 - t)` and
`ψ₁'(t)(1 - t) = w₁₁(t) w₁₂(1 - t)` on `[0, 1]` with factors `w_rk ∈ C₀¹(ℝ₊)` satisfying
`w_rk'(0) = 0`, then `χ_r(t₀, t₁, t₂) = w_r1(t₀) w_r2(t₁) t₂` defines an RSD rule on
`nonnegOrthant 3` lying in $C_0^1(\mathbb{R}_+^3)$. -/
theorem isRsdRuleOn_of_factorization {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    {w₀₁ w₀₂ w₁₁ w₁₂ : ℝ → ℝ}
    (hw₀₁ : IsC0OneOnReal (Set.Ici 0) w₀₁ ∧ extDerivReal (Set.Ici 0) w₀₁ 0 = 0)
    (hw₀₂ : IsC0OneOnReal (Set.Ici 0) w₀₂ ∧ extDerivReal (Set.Ici 0) w₀₂ 0 = 0)
    (hw₁₁ : IsC0OneOnReal (Set.Ici 0) w₁₁ ∧ extDerivReal (Set.Ici 0) w₁₁ 0 = 0)
    (hw₁₂ : IsC0OneOnReal (Set.Ici 0) w₁₂ ∧ extDerivReal (Set.Ici 0) w₁₂ 0 = 0)
    (hf₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, extDerivReal (Set.Icc 0 1) ψ₀ t = w₀₁ t * w₀₂ (1 - t))
    (hf₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t) = w₁₁ t * w₁₂ (1 - t)) :
    IsC0OneOn (nonnegOrthant 3) (fun x ↦ w₀₁ (x 0) * w₀₂ (x 1) * x 2) ∧
    IsC0OneOn (nonnegOrthant 3) (fun x ↦ w₁₁ (x 0) * w₁₂ (x 1) * x 2) ∧
    IsRsdRuleOn (nonnegOrthant 3) ψ₀ ψ₁
      (fun x ↦ w₀₁ (x 0) * w₀₂ (x 1) * x 2) (fun x ↦ w₁₁ (x 0) * w₁₂ (x 1) * x 2) :=
  let h₀ := factor_isC0OneOn_and_normal hw₀₁ hw₀₂
  let h₁ := factor_isC0OneOn_and_normal hw₁₁ hw₁₂
  isRsdRuleOn_of_prod_t2 hψ h₀.1 h₁.1 (fun t ht ↦ (hf₀ t ht).symm)
    (fun t ht ↦ (hf₁ t ht).symm) h₀.2 h₁.2

private lemma isC0OneOnReal_Ici_c_pow {c : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    IsC0OneOnReal (Set.Ici 0) (fun t : ℝ ↦ c * t ^ n) ∧
      extDerivReal (Set.Ici 0) (fun t : ℝ ↦ c * t ^ n) 0 = 0 := by
  have hdense : Set.Ici (0 : ℝ) ⊆ closure (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici, closure_Ioi]
  have hsmooth : ContDiff ℝ 1 (fun t : ℝ ↦ c * t ^ n) := contDiff_const.mul (contDiff_id.pow n)
  refine ⟨⟨isClosed_Ici, IsC1OnReal.of_contDiff hdense hsmooth, fun x hx ↦ ?_⟩, ?_⟩
  · rw [frontier_Ici] at hx; subst hx; simp [show n ≠ 0 by omega]
  · rw [extDerivReal_eq_deriv_of_contDiff hdense hsmooth (Set.mem_Ici.mpr le_rfl),
      ((hasDerivAt_pow n (0 : ℝ)).const_mul c).deriv]; simp [show n - 1 ≠ 0 by omega]

/-- First complementary shape function $\chi_0(t) = 30 t_0^2 t_1^2 t_2$ of the symmetric
quadratic-monomial polynomial RSD rule. -/
def chiEx315a₀ (t : EuclideanSpace ℝ (Fin 3)) : ℝ := 30 * t 0 ^ 2 * t 1 ^ 2 * t 2

/-- Second complementary shape function $\chi_1(t) = 12 t_0^2 t_1^2 t_2$ of the symmetric
quadratic-monomial polynomial RSD rule. -/
def chiEx315a₁ (t : EuclideanSpace ℝ (Fin 3)) : ℝ := 12 * t 0 ^ 2 * t 1 ^ 2 * t 2

/-- Definitional unfolding of `chiEx315a₀`. -/
theorem chiEx315a₀_def (t : EuclideanSpace ℝ (Fin 3)) :
    chiEx315a₀ t = 30 * t 0 ^ 2 * t 1 ^ 2 * t 2 := rfl

/-- Definitional unfolding of `chiEx315a₁`. -/
theorem chiEx315a₁_def (t : EuclideanSpace ℝ (Fin 3)) :
    chiEx315a₁ t = 12 * t 0 ^ 2 * t 1 ^ 2 * t 2 := rfl

private lemma ex315a_spec : IsC0OneOn (nonnegOrthant 3) chiEx315a₀ ∧
    IsC0OneOn (nonnegOrthant 3) chiEx315a₁ ∧
    IsRsdRuleOn (nonnegOrthant 3) PhiShape ThetaShape chiEx315a₀ chiEx315a₁ := by
  let f (c : ℝ) (n : ℕ) (hn : 2 ≤ n) := isC0OneOnReal_Ici_c_pow (c := c) (n := n) hn
  have h := isRsdRuleOn_of_factorization isAdmissibleShapePair_phi_theta
    (f 30 2 le_rfl) (f 1 2 le_rfl) (f 12 2 le_rfl) (f 1 2 le_rfl)
    (fun t ht ↦ by rw [extDerivReal_PhiShape ht]; ring)
    (fun t ht ↦ by rw [extDerivReal_ThetaShape ht]; ring)
  simp only [one_mul] at h; exact h

/-- `chiEx315a₀` and `chiEx315a₁` belong to $C_0^1(\mathbb{R}_+^3)$. -/
theorem chiEx315a_isC0OneOn :
    IsC0OneOn (nonnegOrthant 3) chiEx315a₀ ∧ IsC0OneOn (nonnegOrthant 3) chiEx315a₁ :=
  ⟨ex315a_spec.1, ex315a_spec.2.1⟩

/-- Quadratic-monomial polynomial RSD rule: `[PhiShape, ThetaShape, chiEx315a₀, chiEx315a₁]` is
an RSD rule on `nonnegOrthant 3`. -/
theorem isRsdRuleOn_ex315a :
    IsRsdRuleOn (nonnegOrthant 3) PhiShape ThetaShape chiEx315a₀ chiEx315a₁ := ex315a_spec.2.2

/-- Polynomial RSD equivalence (without division by $\lambda_k$): `rsdCorrection chiEx315a₀
chiEx315a₁ g u` equals the explicit 3-edge degree-5 polynomial everywhere on $\mathbb{R}^2$. -/
theorem rsdCorrection_ex315a_eq_poly (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdCorrection chiEx315a₀ chiEx315a₁ g u x = ∑ k : Fin 3,
      (baryWeight g.tri (k + 1) x ^ 2 * baryWeight g.tri (k + 2) x ^ 2 * baryWeight g.tri k x) *
        ((derivWeight g.tri (k + 1) (u k) * (30 * g.val (k + 1) +
              12 * g.grad (k + 1) (g.tri.points (k + 2) - g.tri.points (k + 1))) +
          derivWeight g.tri (k + 2) (u k) * (30 * g.val (k + 2) +
              12 * g.grad (k + 2) (g.tri.points (k + 1) - g.tri.points (k + 2)))) /
         derivWeight g.tri k (u k)) := by
  rw [rsdCorrection_def, sum_s3_eq_sum_third]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [rsdTerm_def, chiEx315a₀_def, chiEx315a₁_def, permBaryTriple_def, vec3_apply_0,
    vec3_apply_1, vec3_apply_2]; ring

/-- Equivalence of `rsdCorrection chiEx315a₀ chiEx315a₁` with the inverse-weight polynomial
formula whenever all three barycentric weights are nonzero (for example on `g.tri.openSimplex`). -/
theorem rsdCorrection_ex315a_eq_inv_poly (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ k : Fin 3, baryWeight g.tri k x ≠ 0) :
    rsdCorrection chiEx315a₀ chiEx315a₁ g u x = (∏ m : Fin 3, baryWeight g.tri m x ^ 2) *
      ∑ k : Fin 3, (baryWeight g.tri k x)⁻¹ *
        ((derivWeight g.tri (k + 1) (u k) * (30 * g.val (k + 1) +
              12 * g.grad (k + 1) (g.tri.points (k + 2) - g.tri.points (k + 1))) +
          derivWeight g.tri (k + 2) (u k) * (30 * g.val (k + 2) +
              12 * g.grad (k + 2) (g.tri.points (k + 1) - g.tri.points (k + 2)))) /
         derivWeight g.tri k (u k)) := by
  rw [rsdCorrection_ex315a_eq_poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_three]
  (rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    [rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl];
     rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl];
     rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]]) <;>
    field_simp [hx 0, hx 1, hx 2]

/-- First complementary shape function $\chi_0(t) = 30 t_0^2 t_1^2 t_2$ of the asymmetric
monomial polynomial RSD rule. -/
def chiEx315b₀ (t : EuclideanSpace ℝ (Fin 3)) : ℝ := 30 * t 0 ^ 2 * t 1 ^ 2 * t 2

/-- Second complementary shape function $\chi_1(t) = 30 t_0^2 t_1^3 t_2$ of the asymmetric
monomial polynomial RSD rule. -/
def chiEx315b₁ (t : EuclideanSpace ℝ (Fin 3)) : ℝ := 30 * t 0 ^ 2 * t 1 ^ 3 * t 2

/-- Definitional unfolding of `chiEx315b₀`. -/
theorem chiEx315b₀_def (t : EuclideanSpace ℝ (Fin 3)) :
    chiEx315b₀ t = 30 * t 0 ^ 2 * t 1 ^ 2 * t 2 := rfl

/-- Definitional unfolding of `chiEx315b₁`. -/
theorem chiEx315b₁_def (t : EuclideanSpace ℝ (Fin 3)) :
    chiEx315b₁ t = 30 * t 0 ^ 2 * t 1 ^ 3 * t 2 := rfl

private lemma ex315b_spec : IsC0OneOn (nonnegOrthant 3) chiEx315b₀ ∧
    IsC0OneOn (nonnegOrthant 3) chiEx315b₁ ∧
    IsRsdRuleOn (nonnegOrthant 3) PhiShape PhiShape chiEx315b₀ chiEx315b₁ := by
  let f (c : ℝ) (n : ℕ) (hn : 2 ≤ n) := isC0OneOnReal_Ici_c_pow (c := c) (n := n) hn
  have h := isRsdRuleOn_of_factorization isAdmissibleShapePair_phi_phi
    (f 30 2 le_rfl) (f 1 2 le_rfl) (f 30 2 le_rfl) (f 1 3 (by decide))
    (fun t ht ↦ by rw [extDerivReal_PhiShape ht]; ring)
    (fun t ht ↦ by rw [extDerivReal_PhiShape ht]; ring)
  simp only [one_mul] at h; exact h

/-- `chiEx315b₀` and `chiEx315b₁` belong to $C_0^1(\mathbb{R}_+^3)$. -/
theorem chiEx315b_isC0OneOn :
    IsC0OneOn (nonnegOrthant 3) chiEx315b₀ ∧ IsC0OneOn (nonnegOrthant 3) chiEx315b₁ :=
  ⟨ex315b_spec.1, ex315b_spec.2.1⟩

/-- Asymmetric monomial polynomial RSD rule: `[PhiShape, PhiShape, chiEx315b₀, chiEx315b₁]` is an
RSD rule on `nonnegOrthant 3`. -/
theorem isRsdRuleOn_ex315b :
    IsRsdRuleOn (nonnegOrthant 3) PhiShape PhiShape chiEx315b₀ chiEx315b₁ := ex315b_spec.2.2

private noncomputable def planarQuadHomogExt (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 + x 1 = 0 then 0 else (x 0 + x 1) ^ 2 * g (x 0 / (x 0 + x 1))

private noncomputable def planarQuadHomogExtDeriv (g : ℝ → ℝ) (k : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 + x 1 = 0 then 0 else 2 * (x 0 + x 1) * g (x 0 / (x 0 + x 1)) +
    (if k = 0 then x 1 else -x 0) * extDerivReal (Set.Icc 0 1) g (x 0 / (x 0 + x 1))

private lemma planarQuadHomogExt_props {g : ℝ → ℝ} (hg : IsC1OnReal (Set.Icc 0 1) g)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    IsC0OneOn (nonnegOrthant 2) (planarQuadHomogExt g) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, planarQuadHomogExt g (vec2 t (1 - t)) = g t) ∧
    (∀ t : ℝ, 0 ≤ t →
      extPartialDeriv (nonnegOrthant 2) (planarQuadHomogExt g) 0 (vec2 0 t) =
        t * extDerivReal (Set.Icc 0 1) g 0 ∧
      extPartialDeriv (nonnegOrthant 2) (planarQuadHomogExt g) 1 (vec2 t 0) =
        -t * extDerivReal (Set.Icc 0 1) g 1) := by
  let g' := extDerivReal (Set.Icc 0 1) g
  have hp0 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous
  have hp1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous
  obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hg.continuousOn.norm
  obtain ⟨s₁, -, hs₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
    hg.continuousOn_extDerivReal.norm
  have hcont : ContinuousOn (planarQuadHomogExt g) (nonnegOrthant 2) := by
    refine continuousOn_nonnegOrthant2_of_pos_bound (fun x₀ hx₀ hpos ↦
        continuousWithinAt_ite_sum_pos hpos (((hp0.add hp1).pow 2).continuousWithinAt.mul
          (continuousWithinAt_div_sum_comp hg.continuousOn hx₀ hpos)))
      (by simp [planarQuadHomogExt]) ⟨2 * (‖g s₀‖ + 1), by positivity, fun x hx hd ↦ ?_⟩
    by_cases hsum : x 0 + x 1 = 0
    · simp [planarQuadHomogExt, hsum]
    · rw [planarQuadHomogExt, ite_eq_right_iff.mpr fun h ↦ absurd h hsum, abs_mul, abs_sq]
      have hx01 : x 0 + x 1 ≤ 2 := by
        have h0 := (PiLp.norm_apply_le x 0).trans_lt (dist_zero_right x ▸ hd)
        have h1 := (PiLp.norm_apply_le x 1).trans_lt (dist_zero_right x ▸ hd)
        rw [Real.norm_of_nonneg (hx 0)] at h0; rw [Real.norm_of_nonneg (hx 1)] at h1; linarith
      have hle : |g (x 0 / (x 0 + x 1))| ≤ ‖g s₀‖ := hs₀ (mapsTo_div_sum_unitInterval hx)
      exact (mul_le_mul (by nlinarith [hx 0, hx 1]) (hle.trans (le_add_of_nonneg_right zero_le_one))
        (abs_nonneg _) (mul_nonneg zero_le_two (add_nonneg (hx 0) (hx 1)))).trans_eq (by ring)
  have hcont_d : ∀ k : Fin 2, ContinuousOn (planarQuadHomogExtDeriv g k) (nonnegOrthant 2) :=
    fun k ↦ by
    refine continuousOn_nonnegOrthant2_of_pos_bound (fun x₀ hx₀ hpos ↦ ?_)
      (by simp [planarQuadHomogExtDeriv]) ⟨2 * ‖g s₀‖ + ‖g' s₁‖ + 1, by positivity, fun x hx _ ↦ ?_⟩
    · have hk_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ if k = 0 then x 1 else -x 0) :=
        by fin_cases k <;> dsimp <;> [exact hp1; exact hp0.neg]
      exact continuousWithinAt_ite_sum_pos hpos (((continuous_const.mul
        (hp0.add hp1)).continuousWithinAt.mul (continuousWithinAt_div_sum_comp hg.continuousOn hx₀
        hpos)).add (hk_cont.continuousWithinAt.mul
        (continuousWithinAt_div_sum_comp hg.continuousOn_extDerivReal hx₀ hpos)))
    · by_cases hsum : x 0 + x 1 = 0
      · simp [planarQuadHomogExtDeriv, hsum]
      · rw [planarQuadHomogExtDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
        have h0 : |g (x 0 / (x 0 + x 1))| ≤ ‖g s₀‖ := hs₀ (mapsTo_div_sum_unitInterval hx)
        have h1 : |g' (x 0 / (x 0 + x 1))| ≤ ‖g' s₁‖ := hs₁ (mapsTo_div_sum_unitInterval hx)
        have hk_le : |if k = 0 then x 1 else -x 0| ≤ x 0 + x 1 := by
          fin_cases k <;> simp [abs_of_nonneg (hx 0), abs_of_nonneg (hx 1), hx 0, hx 1]
        have hsum_nn := add_nonneg (hx 0) (hx 1)
        have ht0 : |2 * (x 0 + x 1) * g (x 0 / (x 0 + x 1))| ≤ 2 * (x 0 + x 1) * ‖g s₀‖ := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hsum_nn)]
          exact mul_le_mul_of_nonneg_left h0 (mul_nonneg zero_le_two hsum_nn)
        have ht1 : |(if k = 0 then x 1 else -x 0) * g' (x 0 / (x 0 + x 1))| ≤
            (x 0 + x 1) * ‖g' s₁‖ := by
          rw [abs_mul]; exact mul_le_mul hk_le h1 (abs_nonneg _) hsum_nn
        exact (abs_add_le _ _).trans ((add_le_add ht0 ht1).trans (by nlinarith))
  have hderiv : ∀ x ∈ interior (nonnegOrthant 2), ∀ k : Fin 2,
      HasDerivAt (fun r : ℝ ↦ planarQuadHomogExt g (x + EuclideanSpace.single k r))
        (planarQuadHomogExtDeriv g k x) 0 := fun x hx k ↦ by
    rw [interior_nonnegOrthant_eq_posOrthant] at hx
    have hpos : 0 < x 0 + x 1 := add_pos (hx 0) (hx 1)
    have hs_mem : x 0 / (x 0 + x 1) ∈ interior (Set.Icc (0 : ℝ) 1) := by
      rw [interior_Icc]; exact ⟨div_pos (hx 0) hpos, (div_lt_one hpos).mpr (by linarith [hx 1])⟩
    have hg_d := hg.hasDerivAt_extDerivReal hs_mem
    let c : ℝ := if k = 0 then 1 else 0
    have hsq := ((hasDerivAt_id (0 : ℝ)).const_add (x 0 + x 1)).pow 2
    have hnum : HasDerivAt (fun r : ℝ ↦ x 0 + c * r) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add (x 0)
    have hden : HasDerivAt (fun r : ℝ ↦ x 0 + x 1 + r) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0 + x 1)
    have hquo := hnum.div hden (by simpa using hpos.ne')
    have hg_d' : HasDerivAt g (g' (x 0 / (x 0 + x 1)))
        (((fun r : ℝ ↦ x 0 + c * r) / fun r ↦ x 0 + x 1 + r) 0) := by simpa using hg_d
    refine ((hsq.mul (hg_d'.comp 0 hquo)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · dsimp only [planarQuadHomogExtDeriv, Function.comp_apply, Pi.div_apply, id_eq]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']
      norm_num
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        simp [c] <;> field_simp [hpos.ne'] <;> ring
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with r hr
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hr
      have hspos : 0 < (x + EuclideanSpace.single k r) 0 + (x + EuclideanSpace.single k r) 1 := by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp <;> linarith
      simp only [planarQuadHomogExt, ite_eq_right_iff.mpr fun h ↦ absurd h hspos.ne',
        Pi.mul_apply, Function.comp_apply, Pi.div_apply, id_eq]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        simp [c, add_assoc, add_comm, add_left_comm]
  refine ⟨⟨isClosed_nonnegOrthant 2, ⟨nonnegOrthant_subset_closure_interior 2, hcont,
      planarQuadHomogExtDeriv g, hcont_d, hderiv⟩,
      fun _ hx ↦ planarHomog_frontier_zero hg0 hg1 (fun y ↦ (y 0 + y 1) ^ 2) hx⟩,
    fun t _ ↦ by simp [planarQuadHomogExt], fun t ht ↦ ?_⟩
  have hm0 : vec2 0 t ∈ nonnegOrthant 2 := fun i ↦ by fin_cases i <;> simp [ht]
  have hm1 : vec2 t 0 ∈ nonnegOrthant 2 := fun i ↦ by fin_cases i <;> simp [ht]
  have hep := fun {v} (hv : v ∈ nonnegOrthant 2) {k} ↦ extPartialDeriv_eq_of_continuousOn
    (nonnegOrthant_subset_closure_interior 2) hcont_d hderiv (k := k) hv
  rw [hep hm0, hep hm1]
  refine ⟨by by_cases ht0 : t = 0 <;> simp [planarQuadHomogExtDeriv, ht0, hg0],
    by by_cases ht0 : t = 0 <;> simp [planarQuadHomogExtDeriv, ht0, hg1]⟩

/-- Constructive planar boundary-vanishing $C_0^1(\mathbb{R}_+^2)$ extension: any $C^2([0, 1])$
function `ψ` with `ψ'(0) = ψ'(1) = 0` admits a $C_0^1(\mathbb{R}_+^2)$ extension `h` satisfying
`h(t, 1 - t) = ψ'(t)` on `[0, 1]`. -/
theorem exists_isC0OneOn_edge_ext {ψ : ℝ → ℝ}
    (hψ : IsC1OnReal (Set.Icc 0 1) (extDerivReal (Set.Icc 0 1) ψ))
    (h0 : extDerivReal (Set.Icc 0 1) ψ 0 = 0) (h1 : extDerivReal (Set.Icc 0 1) ψ 1 = 0) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → ℝ, IsC0OneOn (nonnegOrthant 2) h ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, h (vec2 t (1 - t)) = extDerivReal (Set.Icc 0 1) ψ t :=
  ⟨planarQuadHomogExt (extDerivReal (Set.Icc 0 1) ψ),
    (planarQuadHomogExt_props hψ h0 h1).1, (planarQuadHomogExt_props hψ h0 h1).2.1⟩

/-- Constructive product RSD rule under vanishing endpoint second derivatives: if `(ψ₀, ψ₁)` is
admissible with `ψ₀', ψ₁' ∈ C¹([0, 1])`, `ψ₀''(0) = ψ₀''(1) = 0`, `ψ₁''(0) = 0`, and `ψ₁'(1) = 0`,
then the quadratic-homogeneous extensions `h₀, h₁ ∈ C₀¹(ℝ₊²)` yield an RSD rule on
`nonnegOrthant 3` lying in $C_0^1(\mathbb{R}_+^3)$. -/
theorem exists_isRsdRuleOn_of_vanishing_second_derivs {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (hc0 : IsC1OnReal (Set.Icc 0 1) (extDerivReal (Set.Icc 0 1) ψ₀))
    (hc1 : IsC1OnReal (Set.Icc 0 1) (extDerivReal (Set.Icc 0 1) ψ₁))
    (h00 : extDerivReal (Set.Icc 0 1) (extDerivReal (Set.Icc 0 1) ψ₀) 0 = 0)
    (h01 : extDerivReal (Set.Icc 0 1) (extDerivReal (Set.Icc 0 1) ψ₀) 1 = 0)
    (h10 : extDerivReal (Set.Icc 0 1) (extDerivReal (Set.Icc 0 1) ψ₁) 0 = 0)
    (h1_one : extDerivReal (Set.Icc 0 1) ψ₁ 1 = 0) :
    ∃ h₀ h₁ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsC0OneOn (nonnegOrthant 2) h₀ ∧ IsC0OneOn (nonnegOrthant 2) h₁ ∧
      IsC0OneOn (nonnegOrthant 3) (fun x ↦ h₀ (vec2 (x 0) (x 1)) * x 2) ∧
      IsC0OneOn (nonnegOrthant 3) (fun x ↦ h₁ (vec2 (x 0) (x 1)) * x 2) ∧
      IsRsdRuleOn (nonnegOrthant 3) ψ₀ ψ₁
        (fun x ↦ h₀ (vec2 (x 0) (x 1)) * x 2) (fun x ↦ h₁ (vec2 (x 0) (x 1)) * x 2) := by
  let g₁ : ℝ → ℝ := fun t ↦ extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t)
  have hdense : Set.Icc (0 : ℝ) 1 ⊆ closure (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc, closure_Ioo zero_ne_one]
  have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ 1 - t) := contDiff_const.sub contDiff_id
  have hc_lin := IsC1OnReal.of_contDiff hdense hlin
  have hlin_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, extDerivReal (Set.Icc 0 1) (fun s : ℝ ↦ 1 - s) t = -1 :=
    fun t ht ↦ by rw [extDerivReal_eq_deriv_of_contDiff hdense hlin ht]; simp
  have hg₁_c1 : IsC1OnReal (Set.Icc 0 1) g₁ := hc1.mul hc_lin
  have hg₁0 : extDerivReal (Set.Icc 0 1) g₁ 0 = 0 := by
    rw [show g₁ = extDerivReal (Set.Icc 0 1) ψ₁ * (fun s ↦ 1 - s) from rfl,
      extDerivReal_mul hc1 hc_lin ⟨le_rfl, zero_le_one⟩, h10,
      hlin_d 0 ⟨le_rfl, zero_le_one⟩, hψ.deriv_right_zero]; ring
  have hg₁1 : extDerivReal (Set.Icc 0 1) g₁ 1 = 0 := by
    rw [show g₁ = extDerivReal (Set.Icc 0 1) ψ₁ * (fun s ↦ 1 - s) from rfl,
      extDerivReal_mul hc1 hc_lin ⟨zero_le_one, le_rfl⟩, h1_one,
      hlin_d 1 ⟨zero_le_one, le_rfl⟩]; ring
  have hp₀ := planarQuadHomogExt_props hc0 hψ.deriv_left_zero hψ.deriv_left_one
  have hp₁ := planarQuadHomogExt_props hg₁_c1 (by simp [g₁, hψ.deriv_right_zero]) (by simp [g₁])
  exact ⟨planarQuadHomogExt (extDerivReal (Set.Icc 0 1) ψ₀), planarQuadHomogExt g₁, hp₀.1, hp₁.1,
    isRsdRuleOn_of_prod_t2 hψ hp₀.1 hp₁.1 hp₀.2.1 hp₁.2.1
      (fun t ht ↦ by rw [(hp₀.2.2 t ht).1, (hp₀.2.2 t ht).2, h00, h01]; simp)
      (fun t ht ↦ by rw [(hp₁.2.2 t ht).1, (hp₁.2.2 t ht).2, hg₁0, hg₁1]; simp)⟩

end Constructions

end Papers.arxiv_2308_15201
