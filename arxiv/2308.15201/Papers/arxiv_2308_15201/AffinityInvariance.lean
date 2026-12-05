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

public import Papers.arxiv_2308_15201.RsdAlgorithm

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Affinity Invariance of Reduced Side Derivative (RSD) Procedures

Formalization of affinity invariance for generic RSD interpolation procedures from Section 5
and Section 1 of L. L. Stachó (`arXiv:2308.15201v1`) under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2308_15201`)

- Affinity invariance definition and reductions: `IsAffineInvariant`, `isAffineInvariant_def`,
  `isAffineInvariant_iff`, `IsAffineInvariant.rsdInterp_constGerm`,
  `rsdInterp_affineGerm_eq_sum`, `isAffineInvariant_iff_baryWeight_zero`,
  `rsdInterp_affineGerm_baryWeight_zero`.
- Necessary and simplified barycentric conditions: `IsAffineInvariant.shape_and_chi`,
  `rsdInterp_affineGerm_baryWeight_zero_eq_of_symm`, `rsdInterp_affineGerm_baryWeight_zero_eq`,
  `isAffineInvariant_iff_of_sum_s3`.
- Non-affinity of degree-4/5 polynomial RSD rules: `not_isAffineInvariant_ex315a`,
  `not_isAffineInvariant_ex315b`.
- Degree-6 affinity-invariant polynomial RSD rule: `phiEx515`, `phiEx515_isC1On`, `chiEx515₁`,
  `chiEx515₁_eq_poly`, `chiEx515₁_isC0OneOn`, `isRsdRuleOn_ex515`, `phiEx515_add_swap`,
  `chiEx515_factor_identity`.

## Source correspondence & errata

- `main.tex` (`arXiv:2308.15201v1`, Section 1, lines `390–397`;
  Section 5, lines `2061–2469`):
  - `IsAffineInvariant`: Definition `5.1`, lines `2072–2084`.
  - `isAffineInvariant_iff_baryWeight_zero`, `rsdInterp_affineGerm_baryWeight_zero`:
    Remark `5.2`(b, c), lines `2094–2135`.
  - `IsAffineInvariant.shape_and_chi`: Lemma `5.3`, lines `2142–2228`.
  - `rsdInterp_affineGerm_baryWeight_zero_eq_of_symm`, `rsdInterp_affineGerm_baryWeight_zero_eq`:
    Remark `5.5` and Corollary `5.7`, lines `2234–2272`.
  - `isAffineInvariant_iff_of_sum_s3`: algebraic core of Proposition `5.9`, lines `2355–2424`.
  - `not_isAffineInvariant_ex315a`, `not_isAffineInvariant_ex315b`: Section 1, lines `390–391`.
  - `phiEx515`, `chiEx515₁`, `isRsdRuleOn_ex515`, `phiEx515_add_swap`,
    `chiEx515_factor_identity`: Section 1, lines `392–396`, Corollary `5.13` (`(5.14)`), and
    Example `5.15`, lines `2443–2468`.
- Source discrepancies: None in this module (see `AffinityCharacterization.lean` and
  `Errata.lean` for
  Corollary `5.13` `(5.14)`).
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2308_15201

/-! ### 1. Definition of Affinity Invariance and Reductions -/

section DefinitionAndReductions

/-- An RSD parameter tuple `(ψ₀, ψ₁, χ₀, χ₁)` is affinity invariant if `rsdInterp ψ₀ ψ₁ χ₀ χ₁`
reproduces every affine functional `A : ℝ² →ᵃ[ℝ] ℝ` on `T.closedSimplex` for every planar
triangle `T` and transversal edge directions `u`. -/
def IsAffineInvariant (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ),
    IsTransversalEdgeDirs T u → ∀ x ∈ T.closedSimplex,
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.affineGerm T A) u x = A x

/-- Definitional unfolding of `IsAffineInvariant`. -/
theorem isAffineInvariant_def (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁ =
      ∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
        (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ),
        IsTransversalEdgeDirs T u → ∀ x ∈ T.closedSimplex,
          rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.affineGerm T A) u x = A x := rfl

/-- Equivalence characterization of `IsAffineInvariant`. -/
theorem isAffineInvariant_iff (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁ ↔
      ∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
        (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ),
        IsTransversalEdgeDirs T u → ∀ x ∈ T.closedSimplex,
          rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.affineGerm T A) u x = A x := Iff.rfl

/-- Affinity invariance expressed in terms of `FirstOrderGerm.ofFunction`. -/
theorem IsAffineInvariant.ofFunction {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (hu : IsTransversalEdgeDirs T u) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.ofFunction T A) u x = A x := by
  rw [FirstOrderGerm.ofFunction_affine]
  exact h T u A hu x hx

/-- Affinity invariance implies reproduction of every constant first-order germ `constGerm T c`. -/
theorem IsAffineInvariant.rsdInterp_constGerm {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (hu : IsTransversalEdgeDirs T u) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.constGerm T c) u x = c := by
  let A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ c
  have hg : FirstOrderGerm.affineGerm T A = FirstOrderGerm.constGerm T c :=
    FirstOrderGerm.ext rfl rfl (funext fun _ ↦ rfl)
  simpa [A, hg] using h T u A hu x hx

private lemma affine_linear_eq_sum_derivWeight
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    A.linear v = ∑ i : Fin 3, A (T.points i) * derivWeight T i v := by
  have hA : ∀ y : EuclideanSpace ℝ (Fin 2), A.linear y = A y - A 0 := fun y ↦ by
    have h := A.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) y
    simp only [vadd_eq_add, add_zero] at h
    linarith
  rw [hA v, affine_eq_sum_baryWeight T A v, affine_eq_sum_baryWeight T A 0,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : baryWeight T i v - baryWeight T i 0 = derivWeight T i v := by
    simpa [zero_add] using (derivWeight_eq_diff T i 0 v).symm
  rw [← mul_sub, hd]

/-- Linearity of `rsdInterp` on affine germs with respect to vertex values `A (T.points i)`. -/
theorem rsdInterp_affineGerm_eq_sum (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.affineGerm T A) u x =
      ∑ i : Fin 3, A (T.points i) *
        rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.affineGerm T (baryWeight T i)) u x := by
  have hbase : basicTriInterp ψ₀ ψ₁ (FirstOrderGerm.affineGerm T A) x =
      ∑ i : Fin 3, A (T.points i) *
        basicTriInterp ψ₀ ψ₁ (FirstOrderGerm.affineGerm T (baryWeight T i)) x := by
    simp only [basicTriInterp_def, FirstOrderGerm.affineGerm_tri, FirstOrderGerm.affineGerm_val,
      FirstOrderGerm.affineGerm_grad, ← derivWeight_def]
    have h1 : ∀ k : Fin 3, A (T.points k) =
        ∑ i : Fin 3, A (T.points i) * baryWeight T i (T.points k) := fun k ↦ by
      simp [baryWeight_vertex, eq_comm]
    calc
      ∑ k : Fin 3, (ψ₀ (baryWeight T k x) * A (T.points k) +
          ψ₁ (baryWeight T k x) * A.linear (x - T.points k))
        = ∑ k : Fin 3, (ψ₀ (baryWeight T k x) *
              (∑ i : Fin 3, A (T.points i) * baryWeight T i (T.points k)) +
            ψ₁ (baryWeight T k x) *
              (∑ i : Fin 3, A (T.points i) * derivWeight T i (x - T.points k))) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [h1 k, affine_linear_eq_sum_derivWeight T A (x - T.points k)]
      _ = ∑ k : Fin 3, ∑ i : Fin 3, A (T.points i) *
            (ψ₀ (baryWeight T k x) * baryWeight T i (T.points k) +
              ψ₁ (baryWeight T k x) * derivWeight T i (x - T.points k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ i : Fin 3, A (T.points i) *
            ∑ k : Fin 3, (ψ₀ (baryWeight T k x) * baryWeight T i (T.points k) +
              ψ₁ (baryWeight T k x) * (derivWeight T i) (x - T.points k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
  have hcorr : rsdCorrection χ₀ χ₁ (FirstOrderGerm.affineGerm T A) u x =
      ∑ i : Fin 3, A (T.points i) *
        rsdCorrection χ₀ χ₁ (FirstOrderGerm.affineGerm T (baryWeight T i)) u x := by
    simp only [rsdCorrection_def, sum_s3_def, rsdTerm_def, FirstOrderGerm.affineGerm_tri,
      FirstOrderGerm.affineGerm_val, FirstOrderGerm.affineGerm_grad, ← derivWeight_def]
    have hterm : ∀ l m n : Fin 3,
        (derivWeight T l (u n) / derivWeight T n (u n)) *
          (A (T.points l) * χ₀ (permBaryTriple T l m n x) +
            A.linear (T.points m - T.points l) * χ₁ (permBaryTriple T l m n x)) =
        ∑ i : Fin 3, A (T.points i) *
          ((derivWeight T l (u n) / derivWeight T n (u n)) *
            (baryWeight T i (T.points l) * χ₀ (permBaryTriple T l m n x) +
              derivWeight T i (T.points m - T.points l) *
                χ₁ (permBaryTriple T l m n x))) := fun l m n ↦ by
      have hl : A (T.points l) = ∑ i : Fin 3, A (T.points i) * baryWeight T i (T.points l) := by
        simp [baryWeight_vertex, eq_comm]
      rw [hl, affine_linear_eq_sum_derivWeight T A (T.points m - T.points l), Finset.sum_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    calc
      ∑ t ∈ S3, (derivWeight T t.1 (u t.2.2) / derivWeight T t.2.2 (u t.2.2)) *
          (A (T.points t.1) * χ₀ (permBaryTriple T t.1 t.2.1 t.2.2 x) +
            A.linear (T.points t.2.1 - T.points t.1) *
              χ₁ (permBaryTriple T t.1 t.2.1 t.2.2 x))
        = ∑ t ∈ S3, ∑ i : Fin 3, A (T.points i) *
            ((derivWeight T t.1 (u t.2.2) / derivWeight T t.2.2 (u t.2.2)) *
              (baryWeight T i (T.points t.1) * χ₀ (permBaryTriple T t.1 t.2.1 t.2.2 x) +
                derivWeight T i (T.points t.2.1 - T.points t.1) *
                  χ₁ (permBaryTriple T t.1 t.2.1 t.2.2 x))) :=
          Finset.sum_congr rfl fun t _ ↦ hterm t.1 t.2.1 t.2.2
      _ = ∑ i : Fin 3, A (T.points i) *
            ∑ t ∈ S3, (derivWeight T t.1 (u t.2.2) / derivWeight T t.2.2 (u t.2.2)) *
              (baryWeight T i (T.points t.1) * χ₀ (permBaryTriple T t.1 t.2.1 t.2.2 x) +
                derivWeight T i (T.points t.2.1 - T.points t.1) *
                  χ₁ (permBaryTriple T t.1 t.2.1 t.2.2 x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
  rw [rsdInterp_apply, hbase, hcorr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rsdInterp_apply]
  ring

private noncomputable def reindexTri
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := T.points ∘ σ
  independent := T.independent.comp_embedding σ.toEmbedding

private lemma baryWeight_reindexTri (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (k : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    baryWeight (reindexTri T σ) k x = baryWeight T (σ k) x := by
  have hsum : ∑ i : Fin 3, baryWeight T (σ i) x = 1 := by
    rw [Equiv.sum_comp σ (fun i ↦ baryWeight T i x)]
    exact sum_baryWeight_eq_one T x
  have hsmul : ∑ i : Fin 3, baryWeight T (σ i) x • (reindexTri T σ).points i = x := by
    change ∑ i : Fin 3, baryWeight T (σ i) x • T.points (σ i) = x
    rw [Equiv.sum_comp σ (fun i ↦ baryWeight T i x • T.points i)]
    exact sum_baryWeight_smul_points T x
  exact (baryWeight_eq_of_sum_smul (reindexTri T σ) hsum hsmul k).symm

private lemma derivWeight_reindexTri (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    derivWeight (reindexTri T σ) k v = derivWeight T (σ k) v := by
  rw [derivWeight_eq_diff (reindexTri T σ) k 0 v, derivWeight_eq_diff T (σ k) 0 v,
    baryWeight_reindexTri, baryWeight_reindexTri]

private lemma mem_closedSimplex_reindexTri (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (reindexTri T σ).closedSimplex ↔ x ∈ T.closedSimplex := by
  simp only [mem_closedSimplex_iff_baryWeight_nonneg, baryWeight_reindexTri]
  exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

private lemma isTransversalEdgeDirs_reindexTri
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsTransversalEdgeDirs (reindexTri T σ) (u ∘ σ) ↔ IsTransversalEdgeDirs T u := by
  simp only [isTransversalEdgeDirs_iff_derivWeight_ne_zero, Function.comp_apply,
    derivWeight_reindexTri]
  exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

private lemma permBaryTriple_reindexTri (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (l m n : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    permBaryTriple (reindexTri T σ) l m n x = permBaryTriple T (σ l) (σ m) (σ n) x := by
  simp [permBaryTriple_def, baryWeight_reindexTri]

private lemma rsdInterp_affineGerm_reindex (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (σ : Equiv.Perm (Fin 3))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁
        (FirstOrderGerm.affineGerm (reindexTri T σ) (baryWeight (reindexTri T σ) 0)) (u ∘ σ) x =
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.affineGerm T (baryWeight T (σ 0))) u x := by
  have hbase : basicTriInterp ψ₀ ψ₁
      (FirstOrderGerm.affineGerm (reindexTri T σ) (baryWeight (reindexTri T σ) 0)) x =
      basicTriInterp ψ₀ ψ₁ (FirstOrderGerm.affineGerm T (baryWeight T (σ 0))) x := by
    simp only [basicTriInterp_def, FirstOrderGerm.affineGerm_tri, FirstOrderGerm.affineGerm_val,
      FirstOrderGerm.affineGerm_grad, ← derivWeight_def, baryWeight_reindexTri,
      derivWeight_reindexTri]
    exact Equiv.sum_comp σ fun k ↦
      ψ₀ (baryWeight T k x) * baryWeight T (σ 0) (T.points k) +
        ψ₁ (baryWeight T k x) * derivWeight T (σ 0) (x - T.points k)
  have hcorr : rsdCorrection χ₀ χ₁
      (FirstOrderGerm.affineGerm (reindexTri T σ) (baryWeight (reindexTri T σ) 0)) (u ∘ σ) x =
      rsdCorrection χ₀ χ₁ (FirstOrderGerm.affineGerm T (baryWeight T (σ 0))) u x := by
    simp only [rsdCorrection_def, sum_s3_eq_sum_perm, rsdTerm_def,
      FirstOrderGerm.affineGerm_tri, FirstOrderGerm.affineGerm_val, FirstOrderGerm.affineGerm_grad,
      ← derivWeight_def, Function.comp_apply, baryWeight_reindexTri, derivWeight_reindexTri,
      permBaryTriple_reindexTri]
    change ∑ τ : Equiv.Perm (Fin 3),
        (derivWeight T (σ (τ 0)) (u (σ (τ 2))) / derivWeight T (σ (τ 2)) (u (σ (τ 2)))) *
          (baryWeight T (σ 0) (T.points (σ (τ 0))) *
              χ₀ (permBaryTriple T (σ (τ 0)) (σ (τ 1)) (σ (τ 2)) x) +
            derivWeight T (σ 0) (T.points (σ (τ 1)) - T.points (σ (τ 0))) *
              χ₁ (permBaryTriple T (σ (τ 0)) (σ (τ 1)) (σ (τ 2)) x)) = _
    exact Equiv.sum_comp (Equiv.mulLeft σ) fun τ : Equiv.Perm (Fin 3) ↦
      (derivWeight T (τ 0) (u (τ 2)) / derivWeight T (τ 2) (u (τ 2))) *
        (baryWeight T (σ 0) (T.points (τ 0)) *
            χ₀ (permBaryTriple T (τ 0) (τ 1) (τ 2) x) +
          derivWeight T (σ 0) (T.points (τ 1) - T.points (τ 0)) *
            χ₁ (permBaryTriple T (τ 0) (τ 1) (τ 2) x))
  simp only [rsdInterp_apply, hbase, hcorr]

/-- Reduction of affinity invariance to reproducing the zeroth barycentric weight `baryWeight T 0`.
-/
theorem isAffineInvariant_iff_baryWeight_zero (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁ ↔
      ∀ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
        (u : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        IsTransversalEdgeDirs T u → ∀ x ∈ T.closedSimplex,
          rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.affineGerm T (baryWeight T 0)) u x =
            baryWeight T 0 x := by
  refine ⟨fun h T u hu x hx ↦ h T u (baryWeight T 0) hu x hx, fun h0 T u A hu x hx ↦ ?_⟩
  rw [rsdInterp_affineGerm_eq_sum]
  have hweight : ∀ i : Fin 3,
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.affineGerm T (baryWeight T i)) u x =
        baryWeight T i x := fun i ↦ by
    let σ := Equiv.swap (0 : Fin 3) i
    have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
    rw [← hσ0, ← rsdInterp_affineGerm_reindex, ← baryWeight_reindexTri T σ 0 x]
    exact h0 (reindexTri T σ) (u ∘ σ) ((isTransversalEdgeDirs_reindexTri T σ u).mpr hu) x
      ((mem_closedSimplex_reindexTri T σ x).mpr hx)
  simp_rw [hweight]
  exact (affine_eq_sum_baryWeight T A x).symm

/-- Explicit algebraic expansion of `rsdInterp ψ₀ ψ₁ χ₀ χ₁ (affineGerm T (baryWeight T 0)) u x`.
-/
theorem rsdInterp_affineGerm_baryWeight_zero (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.affineGerm T (baryWeight T 0)) u x =
      ψ₀ (baryWeight T 0 x) + ψ₁ (baryWeight T 0 x) * (baryWeight T 0 x - 1) +
        ψ₁ (baryWeight T 1 x) * baryWeight T 0 x + ψ₁ (baryWeight T 2 x) * baryWeight T 0 x -
        (derivWeight T 0 (u 2) / derivWeight T 2 (u 2)) *
          (χ₀ (permBaryTriple T 0 1 2 x) - χ₁ (permBaryTriple T 0 1 2 x)) -
        (derivWeight T 1 (u 2) / derivWeight T 2 (u 2)) *
          χ₁ (permBaryTriple T 1 0 2 x) -
        (derivWeight T 0 (u 1) / derivWeight T 1 (u 1)) *
          (χ₀ (permBaryTriple T 0 2 1 x) - χ₁ (permBaryTriple T 0 2 1 x)) -
        (derivWeight T 2 (u 1) / derivWeight T 1 (u 1)) *
          χ₁ (permBaryTriple T 2 0 1 x) := by
  have hbase : basicTriInterp ψ₀ ψ₁ (FirstOrderGerm.affineGerm T (baryWeight T 0)) x =
      ψ₀ (baryWeight T 0 x) + ψ₁ (baryWeight T 0 x) * (baryWeight T 0 x - 1) +
        ψ₁ (baryWeight T 1 x) * baryWeight T 0 x + ψ₁ (baryWeight T 2 x) * baryWeight T 0 x := by
    rw [basicTriInterp_def, Fin.sum_univ_three]
    simp only [FirstOrderGerm.affineGerm_tri, FirstOrderGerm.affineGerm_val,
      FirstOrderGerm.affineGerm_grad, ← derivWeight_def, baryWeight_vertex, derivWeight_sub_point]
    norm_num
  have hcorr : rsdCorrection χ₀ χ₁ (FirstOrderGerm.affineGerm T (baryWeight T 0)) u x =
      (derivWeight T 0 (u 2) / derivWeight T 2 (u 2)) *
          (χ₀ (permBaryTriple T 0 1 2 x) - χ₁ (permBaryTriple T 0 1 2 x)) +
        (derivWeight T 1 (u 2) / derivWeight T 2 (u 2)) *
          χ₁ (permBaryTriple T 1 0 2 x) +
        (derivWeight T 0 (u 1) / derivWeight T 1 (u 1)) *
          (χ₀ (permBaryTriple T 0 2 1 x) - χ₁ (permBaryTriple T 0 2 1 x)) +
        (derivWeight T 2 (u 1) / derivWeight T 1 (u 1)) *
          χ₁ (permBaryTriple T 2 0 1 x) := by
    rw [rsdCorrection_def, sum_s3_eq]
    simp only [rsdTerm_def, FirstOrderGerm.affineGerm_tri, FirstOrderGerm.affineGerm_val,
      FirstOrderGerm.affineGerm_grad, ← derivWeight_def, baryWeight_vertex,
      derivWeight_sub_vertex]
    norm_num
    ring
  rw [rsdInterp_apply, hbase, hcorr]
  ring

end DefinitionAndReductions

/-! ### 2. Necessary and Simplified Barycentric Conditions -/

section NecessaryAndSimplified

private noncomputable def ratioMatrixDirs
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (α₁ α₂ α₃ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => T.points 0 - (1 / 2 : ℝ) • (T.points 1 + T.points 2) +
      (1 / 2 + α₁) • (T.points 1 - T.points 2)
  | 1 => T.points 1 - (1 / 2 : ℝ) • (T.points 2 + T.points 0) +
      (1 / 2 + α₂) • (T.points 2 - T.points 0)
  | 2 => T.points 2 - (1 / 2 : ℝ) • (T.points 0 + T.points 1) +
      (1 / 2 + α₃) • (T.points 0 - T.points 1)

private lemma ratioMatrixDirs_derivWeight
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (α₁ α₂ α₃ : ℝ) :
    derivWeight T 0 (ratioMatrixDirs T α₁ α₂ α₃ 0) = 1 ∧
    derivWeight T 1 (ratioMatrixDirs T α₁ α₂ α₃ 1) = 1 ∧
    derivWeight T 2 (ratioMatrixDirs T α₁ α₂ α₃ 2) = 1 ∧
    derivWeight T 0 (ratioMatrixDirs T α₁ α₂ α₃ 1) = -1 - α₂ ∧
    derivWeight T 2 (ratioMatrixDirs T α₁ α₂ α₃ 1) = α₂ ∧
    derivWeight T 0 (ratioMatrixDirs T α₁ α₂ α₃ 2) = α₃ ∧
    derivWeight T 1 (ratioMatrixDirs T α₁ α₂ α₃ 2) = -1 - α₃ := by
  have h0 : ratioMatrixDirs T α₁ α₂ α₃ 0 =
      (1 / 2 : ℝ) • (T.points 0 - T.points 1) + (1 / 2 : ℝ) • (T.points 0 - T.points 2) +
        (1 / 2 + α₁) • (T.points 1 - T.points 2) := by
    simp only [ratioMatrixDirs]; module
  have h1 : ratioMatrixDirs T α₁ α₂ α₃ 1 =
      (1 / 2 : ℝ) • (T.points 1 - T.points 2) + (1 / 2 : ℝ) • (T.points 1 - T.points 0) +
        (1 / 2 + α₂) • (T.points 2 - T.points 0) := by
    simp only [ratioMatrixDirs]; module
  have h2 : ratioMatrixDirs T α₁ α₂ α₃ 2 =
      (1 / 2 : ℝ) • (T.points 2 - T.points 0) + (1 / 2 : ℝ) • (T.points 2 - T.points 1) +
        (1 / 2 + α₃) • (T.points 0 - T.points 1) := by
    simp only [ratioMatrixDirs]; module
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [h0, h1, h2, map_add, map_smul, smul_eq_mul, derivWeight_sub_vertex] <;>
    norm_num <;> ring

private lemma isTransversalEdgeDirs_ratioMatrixDirs
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (α₁ α₂ α₃ : ℝ) :
    IsTransversalEdgeDirs T (ratioMatrixDirs T α₁ α₂ α₃) := by
  rw [isTransversalEdgeDirs_iff_derivWeight_ne_zero]
  have hd := ratioMatrixDirs_derivWeight T α₁ α₂ α₃
  intro k
  fin_cases k
  · simp [hd.1]
  · simp [hd.2.1]
  · simp [hd.2.2.1]

/-- Necessary conditions for affinity invariance of an RSD rule: `ψ₁ = ψ₀` and `ψ₀(t) + ψ₀(1-t) = 1`
on `[0, 1]`, and `χ₀(t₀, t₁, t₂) = χ₁(t₀, t₁, t₂) + χ₁(t₁, t₀, t₂)` on `unitSimplex3`. -/
theorem IsAffineInvariant.shape_and_chi {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (haff : IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₁ t = ψ₀ t ∧ ψ₀ t + ψ₀ (1 - t) = 1) ∧
    (∀ t ∈ unitSimplex3, χ₀ t = χ₁ t + χ₁ (vec3 (t 1) (t 0) (t 2))) := by
  let T := stdPlanarTriangle
  let u := stdEdgeDirs
  have hu : IsTransversalEdgeDirs T u := isTransversalEdgeDirs_stdEdgeDirs
  let g := FirstOrderGerm.affineGerm T (baryWeight T 0)
  let F := rsdInterp ψ₀ ψ₁ χ₀ χ₁ g u
  have heq : EqOn F (baryWeight T 0) T.closedSimplex := fun x hx ↦
    haff T u (baryWeight T 0) hu x hx
  have hmod := isRsdMod_rsdCorrection hrule g hu
  have hsum_psi1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₁ t + ψ₁ (1 - t) = 1 := fun t ht ↦ by
    let x := edgePoint T 1 2 t
    have hx_face : x ∈ T.faceSet {1, 2} := edgePoint_mem_faceSet T 1 2 ht
    have hx_cl : x ∈ T.closedSimplex := T.faceSet_subset_closedSimplex {1, 2} hx_face
    have hderiv_mod := hmod.2 1 2 0 (by decide) x hx_face
    change c1FDeriv T.closedSimplex F x (u 0) =
      ψ₁ (baryWeight T 1 x) * derivWeight T 0 (u 0) +
        ψ₁ (baryWeight T 2 x) * derivWeight T 0 (u 0) at hderiv_mod
    rw [c1FDeriv_congr heq x, c1FDeriv_baryWeight T 0 hx_cl] at hderiv_mod
    have hb1 : baryWeight T 1 x = t := baryWeight_edgePoint_left T (by decide) t
    have hb2 : baryWeight T 2 x = 1 - t := baryWeight_edgePoint_right T (by decide) t
    rw [hb1, hb2, ← add_mul] at hderiv_mod
    exact mul_right_cancel₀ (hu.derivWeight_ne_zero 0)
      (hderiv_mod.symm.trans (one_mul _).symm)
  have h_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ₁ s = ψ₀ s := fun s hs ↦ by
    let y := edgePoint T 0 1 s
    have hy_cl : y ∈ T.closedSimplex := edgePoint_mem_closedSimplex T 0 1 hs
    have hcorr0 : rsdCorrection χ₀ χ₁ g u y = 0 :=
      rsdCorrection_edgePoint hrule g u (i := 0) (j := 1) (k := 2) (by decide) hs
    have hFy : F y = basicTriInterp ψ₀ ψ₁ g y := by
      dsimp [F]
      rw [rsdInterp_apply, hcorr0, sub_zero]
    rw [heq hy_cl] at hFy
    change (baryWeight T 0) (edgePoint T 0 1 s) =
      basicTriInterp ψ₀ ψ₁ g (edgePoint g.tri 0 1 s) at hFy
    rw [basicTriInterp_edgePoint hrule.isAdmissibleShapePair g (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) s] at hFy
    simp only [g, FirstOrderGerm.affineGerm_tri, FirstOrderGerm.affineGerm_val,
      FirstOrderGerm.affineGerm_grad, ← derivWeight_def,
      baryWeight_edgePoint_left T (by decide : (0 : Fin 3) ≠ 1) s, baryWeight_vertex,
      derivWeight_sub_vertex] at hFy
    norm_num at hFy
    have hsum1 := hsum_psi1 s hs
    linear_combination hFy + s * hsum1
  refine ⟨fun t ht ↦ ⟨h_eq t ht, by
    have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    linarith [h_eq t ht, h_eq (1 - t) ht', hsum_psi1 t ht]⟩, ?_⟩
  intro t ht
  obtain ⟨x, hx, hxt⟩ := baryTriple_surjective_unitSimplex T t
    ((mem_unitSimplex_iff_unitSimplex3 t).mpr ht)
  let ua := ratioMatrixDirs T 0 0 0
  let ub := ratioMatrixDirs T 0 0 1
  have hua : IsTransversalEdgeDirs T ua := isTransversalEdgeDirs_ratioMatrixDirs T 0 0 0
  have hub : IsTransversalEdgeDirs T ub := isTransversalEdgeDirs_ratioMatrixDirs T 0 0 1
  have hda := ratioMatrixDirs_derivWeight T 0 0 0
  have hdb := ratioMatrixDirs_derivWeight T 0 0 1
  have ha := haff T ua (baryWeight T 0) hua x hx
  have hb := haff T ub (baryWeight T 0) hub x hx
  rw [rsdInterp_affineGerm_baryWeight_zero] at ha hb
  rw [hda.2.1, hda.2.2.1, hda.2.2.2.1, hda.2.2.2.2.1, hda.2.2.2.2.2.1, hda.2.2.2.2.2.2] at ha
  rw [hdb.2.1, hdb.2.2.1, hdb.2.2.2.1, hdb.2.2.2.2.1, hdb.2.2.2.2.2.1, hdb.2.2.2.2.2.2] at hb
  have hp012 : permBaryTriple T 0 1 2 x = t := by
    apply vec3_ext <;> simp [permBaryTriple_def, ← hxt]
  have hp102 : permBaryTriple T 1 0 2 x = vec3 (t 1) (t 0) (t 2) := by
    apply vec3_ext <;> simp [permBaryTriple_def, ← hxt]
  rw [hp012, hp102] at ha hb
  linarith

/-- Projection of `IsAffineInvariant.shape_and_chi`: `ψ₁ t = ψ₀ t` on `[0, 1]`. -/
theorem shape_eq_of_isAffineInvariant {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (haff : IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ψ₁ t = ψ₀ t :=
  ((haff.shape_and_chi hrule).1 t ht).1

/-- Projection of `IsAffineInvariant.shape_and_chi`: `ψ₀ t + ψ₀ (1 - t) = 1` on `[0, 1]`. -/
theorem shape_add_one_sub_of_isAffineInvariant {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (haff : IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ψ₀ t + ψ₀ (1 - t) = 1 :=
  ((haff.shape_and_chi hrule).1 t ht).2

/-- Projection of `IsAffineInvariant.shape_and_chi`:
`χ₀ t = χ₁ t + χ₁ (vec3 (t 1) (t 0) (t 2))` on `unitSimplex3`. -/
theorem chi_zero_eq_add_swap_of_isAffineInvariant {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (haff : IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁)
    {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ unitSimplex3) :
    χ₀ t = χ₁ t + χ₁ (vec3 (t 1) (t 0) (t 2)) :=
  (haff.shape_and_chi hrule).2 t ht

/-- Direction-independent simplification of `rsdInterp ψ₀ ψ₁ χ₀ χ₁ (affineGerm T (baryWeight T 0))`
under `ψ₁ = ψ₀` on `[0, 1]` and `χ₀(t₀, t₁, t₂) = χ₁(t₀, t₁, t₂) + χ₁(t₁, t₀, t₂)` on
`unitSimplex3`. -/
theorem rsdInterp_affineGerm_baryWeight_zero_eq_of_symm
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₁ t = ψ₀ t)
    (hχ : ∀ t ∈ unitSimplex3, χ₀ t = χ₁ t + χ₁ (vec3 (t 1) (t 0) (t 2)))
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsTransversalEdgeDirs T u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.affineGerm T (baryWeight T 0)) u x =
      (∑ i : Fin 3, ψ₀ (baryWeight T i x)) * baryWeight T 0 x +
        χ₁ (permBaryTriple T 1 0 2 x) + χ₁ (permBaryTriple T 2 0 1 x) := by
  rw [rsdInterp_affineGerm_baryWeight_zero]
  have hb : ∀ i : Fin 3, ψ₁ (baryWeight T i x) = ψ₀ (baryWeight T i x) := fun i ↦
    hψ _ (baryWeight_mem_Icc_of_mem_closedSimplex T hx i)
  have hp012 : permBaryTriple T 0 1 2 x ∈ unitSimplex3 :=
    permBaryTriple_mem_unitSimplex3 T (by decide) hx
  have hp021 : permBaryTriple T 0 2 1 x ∈ unitSimplex3 :=
    permBaryTriple_mem_unitSimplex3 T (by decide) hx
  have hχ012 : χ₀ (permBaryTriple T 0 1 2 x) - χ₁ (permBaryTriple T 0 1 2 x) =
      χ₁ (permBaryTriple T 1 0 2 x) := by
    have h := hχ _ hp012
    have hsw : vec3 (permBaryTriple T 0 1 2 x 1) (permBaryTriple T 0 1 2 x 0)
        (permBaryTriple T 0 1 2 x 2) = permBaryTriple T 1 0 2 x := by
      apply vec3_ext <;> simp [permBaryTriple_def]
    linarith [hsw ▸ h]
  have hχ021 : χ₀ (permBaryTriple T 0 2 1 x) - χ₁ (permBaryTriple T 0 2 1 x) =
      χ₁ (permBaryTriple T 2 0 1 x) := by
    have h := hχ _ hp021
    have hsw : vec3 (permBaryTriple T 0 2 1 x 1) (permBaryTriple T 0 2 1 x 0)
        (permBaryTriple T 0 2 1 x 2) = permBaryTriple T 2 0 1 x := by
      apply vec3_ext <;> simp [permBaryTriple_def]
    linarith [hsw ▸ h]
  have hs1 : derivWeight T 0 (u 1) + derivWeight T 1 (u 1) + derivWeight T 2 (u 1) = 0 := by
    simpa [Fin.sum_univ_three] using sum_derivWeight_apply_eq_zero T (u 1)
  have hs2 : derivWeight T 0 (u 2) + derivWeight T 1 (u 2) + derivWeight T 2 (u 2) = 0 := by
    simpa [Fin.sum_univ_three] using sum_derivWeight_apply_eq_zero T (u 2)
  have hg1 : derivWeight T 1 (u 1) ≠ 0 := hu.derivWeight_ne_zero 1
  have hg2 : derivWeight T 2 (u 2) ≠ 0 := hu.derivWeight_ne_zero 2
  rw [hb 0, hb 1, hb 2, hχ012, hχ021, Fin.sum_univ_three]
  have hd1 : derivWeight T 0 (u 1) + derivWeight T 2 (u 1) = -derivWeight T 1 (u 1) := by linarith
  have hd2 : derivWeight T 0 (u 2) + derivWeight T 1 (u 2) = -derivWeight T 2 (u 2) := by linarith
  field_simp [hg1, hg2]
  linear_combination -χ₁ (permBaryTriple T 1 0 2 x) * derivWeight T 1 (u 1) * hd2 -
    χ₁ (permBaryTriple T 2 0 1 x) * derivWeight T 2 (u 2) * hd1

/-- Direction-independent formula for `rsdInterp ψ ψ χ₀ χ₁` on `baryWeight T 0` under
`χ₀ = χ₁ + χ₁ ∘ swap` on `unitSimplex3`. -/
theorem rsdInterp_affineGerm_baryWeight_zero_eq {ψ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hχ : ∀ t ∈ unitSimplex3, χ₀ t = χ₁ t + χ₁ (vec3 (t 1) (t 0) (t 2)))
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsTransversalEdgeDirs T u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    rsdInterp ψ ψ χ₀ χ₁ (FirstOrderGerm.affineGerm T (baryWeight T 0)) u x =
      (∑ i : Fin 3, ψ (baryWeight T i x)) * baryWeight T 0 x +
        χ₁ (permBaryTriple T 1 0 2 x) + χ₁ (permBaryTriple T 2 0 1 x) :=
  rsdInterp_affineGerm_baryWeight_zero_eq_of_symm (fun _ _ ↦ rfl) hχ hu hx

/-- Given `ψ₁ = ψ₀` on `[0, 1]`, `χ₀ = χ₁ + χ₁ ∘ swap` on `unitSimplex3`, and the partition of
unity identity `∑ i, ψ₀(t_i) + ∑_{(l,m,n) ∈ S3} χ₁(t_l, t_m, t_n) = 1`, affinity invariance is
equivalent to `χ₁(t₁, t₀, t₂) + χ₁(t₂, t₀, t₁) = t₀ * ∑_{(l,m,n) ∈ S3} χ₁(t_l, t_m, t_n)`. -/
theorem isAffineInvariant_iff_of_sum_s3 {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₁ t = ψ₀ t)
    (hχ : ∀ t ∈ unitSimplex3, χ₀ t = χ₁ t + χ₁ (vec3 (t 1) (t 0) (t 2)))
    (hsum : ∀ t ∈ unitSimplex3,
      (∑ i : Fin 3, ψ₀ (t i)) + sum_s3 (fun l m n ↦ χ₁ (vec3 (t l) (t m) (t n))) = 1) :
    IsAffineInvariant ψ₀ ψ₁ χ₀ χ₁ ↔
      ∀ t ∈ unitSimplex3,
        χ₁ (vec3 (t 1) (t 0) (t 2)) + χ₁ (vec3 (t 2) (t 0) (t 1)) =
          t 0 * sum_s3 (fun l m n ↦ χ₁ (vec3 (t l) (t m) (t n))) := by
  rw [isAffineInvariant_iff_baryWeight_zero]
  constructor
  · intro haff t ht
    obtain ⟨x, hx, hxt⟩ := baryTriple_surjective_unitSimplex stdPlanarTriangle t
      ((mem_unitSimplex_iff_unitSimplex3 t).mpr ht)
    have hx_eq := haff stdPlanarTriangle stdEdgeDirs isTransversalEdgeDirs_stdEdgeDirs x hx
    rw [rsdInterp_affineGerm_baryWeight_zero_eq_of_symm hψ hχ
      isTransversalEdgeDirs_stdEdgeDirs hx] at hx_eq
    have hb : ∀ i : Fin 3, baryWeight stdPlanarTriangle i x = t i := fun i ↦ by
      rw [← baryTriple_apply, hxt]
    have hp102 : permBaryTriple stdPlanarTriangle 1 0 2 x = vec3 (t 1) (t 0) (t 2) := by
      apply vec3_ext <;> simp [permBaryTriple_def, hb]
    have hp201 : permBaryTriple stdPlanarTriangle 2 0 1 x = vec3 (t 2) (t 0) (t 1) := by
      apply vec3_ext <;> simp [permBaryTriple_def, hb]
    simp_rw [hb, hp102, hp201] at hx_eq
    have hs := hsum t ht
    linear_combination hx_eq - t 0 * hs
  · intro hchi T u hu x hx
    rw [rsdInterp_affineGerm_baryWeight_zero_eq_of_symm hψ hχ hu hx]
    let t := baryTriple T x
    have ht : t ∈ unitSimplex3 := (baryTriple_mem_unitSimplex3_iff T x).mpr hx
    have hb : ∀ i : Fin 3, baryWeight T i x = t i := fun i ↦ (baryTriple_apply T x i).symm
    have hp102 : permBaryTriple T 1 0 2 x = vec3 (t 1) (t 0) (t 2) := by
      apply vec3_ext <;> simp [permBaryTriple_def, hb]
    have hp201 : permBaryTriple T 2 0 1 x = vec3 (t 2) (t 0) (t 1) := by
      apply vec3_ext <;> simp [permBaryTriple_def, hb]
    simp_rw [hb, hp102, hp201]
    have hc := hchi t ht
    have hs := hsum t ht
    linear_combination hc + t 0 * hs

end NecessaryAndSimplified

/-! ### 3. Counterexamples and Degree-6 Affinity-Invariant Construction -/

section Examples

/-- The quartic/quintic polynomial RSD rule `[PhiShape, ThetaShape, chiEx315a₀, chiEx315a₁]` is
not affinity invariant because `ThetaShape ≠ PhiShape` on `[0, 1]`. -/
theorem not_isAffineInvariant_ex315a :
    ¬ IsAffineInvariant PhiShape ThetaShape chiEx315a₀ chiEx315a₁ := by
  intro haff
  have h := shape_eq_of_isAffineInvariant isRsdRuleOn_ex315a haff
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
  norm_num [PhiShape_def, ThetaShape_def] at h

/-- The asymmetric quintic/sextic polynomial RSD rule
`[PhiShape, PhiShape, chiEx315b₀, chiEx315b₁]` is not affinity invariant because
`χ₀(t₀, t₁, t₂) ≠ χ₁(t₀, t₁, t₂) + χ₁(t₁, t₀, t₂)` in the interior of `unitSimplex3`. -/
theorem not_isAffineInvariant_ex315b :
    ¬ IsAffineInvariant PhiShape PhiShape chiEx315b₀ chiEx315b₁ := by
  intro haff
  let t : EuclideanSpace ℝ (Fin 3) := vec3 (1 / 3) (1 / 3) (1 / 3)
  have ht : t ∈ unitSimplex3 := by
    refine ⟨fun k ↦ by fin_cases k <;> simp [t], by norm_num [t]⟩
  have h := chi_zero_eq_add_swap_of_isAffineInvariant isRsdRuleOn_ex315b haff ht
  norm_num [t, chiEx315b₀_def, chiEx315b₁_def] at h

/-- Smooth multiplier `φ(t₀, t₁, t₂) = t₁ + (1 / 2) * t₂` producing the degree-6 affinity-invariant
RSD rule. -/
noncomputable def phiEx515 (t : EuclideanSpace ℝ (Fin 3)) : ℝ := t 1 + (1 / 2 : ℝ) * t 2

/-- Definitional unfolding of `phiEx515`. -/
theorem phiEx515_def (t : EuclideanSpace ℝ (Fin 3)) :
    phiEx515 t = t 1 + (1 / 2 : ℝ) * t 2 := rfl

/-- Second complementary shape function
`χ₁(t₀, t₁, t₂) = 30 t₀² t₁² t₂ (t₁ + t₂ / 2) = 30 t₀² t₁³ t₂ + 15 t₀² t₁² t₂²`. -/
noncomputable def chiEx515₁ (t : EuclideanSpace ℝ (Fin 3)) : ℝ := chiEx315a₀ t * phiEx515 t

/-- Definitional unfolding of `chiEx515₁`. -/
theorem chiEx515₁_def (t : EuclideanSpace ℝ (Fin 3)) :
    chiEx515₁ t = chiEx315a₀ t * phiEx515 t := rfl

/-- Expanded polynomial formula `chiEx515₁ t = 30 t₀² t₁³ t₂ + 15 t₀² t₁² t₂²`. -/
theorem chiEx515₁_eq_poly (t : EuclideanSpace ℝ (Fin 3)) :
    chiEx515₁ t = 30 * t 0 ^ 2 * t 1 ^ 3 * t 2 + 15 * t 0 ^ 2 * t 1 ^ 2 * t 2 ^ 2 := by
  simp only [chiEx515₁_def, chiEx315a₀_def, phiEx515_def]
  ring

/-- `phiEx515` belongs to $C^1(\mathbb{R}_+^3)$. -/
theorem phiEx515_isC1On : IsC1On (nonnegOrthant 3) phiEx515 := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1 + (1 / 2 : ℝ) • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have heq : phiEx515 = L := by
    ext t
    simp [phiEx515_def, L, PiLp.proj_apply]
  rw [heq]
  exact IsC1On.of_contDiff (nonnegOrthant_subset_closure_interior 3) L.contDiff

/-- `chiEx515₁` belongs to $C_0^1(\mathbb{R}_+^3)$. -/
theorem chiEx515₁_isC0OneOn : IsC0OneOn (nonnegOrthant 3) chiEx515₁ := by
  have hc0 := chiEx315a_isC0OneOn.1
  refine ⟨isClosed_nonnegOrthant 3, hc0.2.1.mul phiEx515_isC1On, fun x hx ↦ ?_⟩
  simp [chiEx515₁_def, hc0.2.2 x hx]

/-- The degree-6 tuple `[PhiShape, PhiShape, chiEx315a₀, chiEx515₁]` is an RSD rule on
`nonnegOrthant 3`. -/
theorem isRsdRuleOn_ex515 :
    IsRsdRuleOn (nonnegOrthant 3) PhiShape PhiShape chiEx315a₀ chiEx515₁ := by
  have hr := isRsdRuleOn_ex315a
  have hc0 := hr.isC1On_left
  have hc1 : IsC1On (nonnegOrthant 3) chiEx515₁ := chiEx515₁_isC0OneOn.2.1
  refine ⟨isAdmissibleShapePair_phi_phi, hr.unitSimplex3_subset,
    hr.unitSimplex3Interior_subset_interior, hc0, hc1, ?_, ?_, ?_, ?_⟩
  · intro k t ht
    have hz := hr.eq_zero_edge ht
    exact ⟨hz.1, by simp [chiEx515₁_def, hz.1]⟩
  · intro t ht
    have hmem : vec3 t (1 - t) 0 ∈ nonnegOrthant 3 := fun q ↦ by
      fin_cases q <;> simp [ht.1, sub_nonneg.mpr ht.2]
    have hedge2 : vec3 t (1 - t) 0 ∈ unitSimplex3Edge 2 :=
      ⟨⟨hmem, by simp⟩, rfl⟩
    have hz0 := (hr.eq_zero_edge hedge2).1
    have hd := hr.extPartialDeriv_two ht
    refine ⟨hd.1, ?_⟩
    change extPartialDeriv (nonnegOrthant 3) (chiEx315a₀ * phiEx515) 2 (vec3 t (1 - t) 0) = _
    rw [extPartialDeriv_mul hc0 phiEx515_isC1On 2 hmem, hz0, zero_mul, zero_add, hd.1]
    simp [phiEx515_def]
    ring
  · intro t ht m
    have hmem : t ∈ nonnegOrthant 3 := unitSimplex3_subset_nonnegOrthant (Or.elim ht (·.1) (·.1))
    have hz0 : chiEx315a₀ t = 0 := by
      rcases ht with h0 | h1
      · exact (hr.eq_zero_edge h0).1
      · exact (hr.eq_zero_edge h1).1
    have hd := hr.extPartialDeriv_edge_zero_one ht m
    refine ⟨hd.1, ?_⟩
    change extPartialDeriv (nonnegOrthant 3) (chiEx315a₀ * phiEx515) m t = 0
    rw [extPartialDeriv_mul hc0 phiEx515_isC1On m hmem, hz0, hd.1]
    ring
  · intro t ht m hm
    have hmem : t ∈ nonnegOrthant 3 := unitSimplex3_subset_nonnegOrthant ht.1
    have hz0 := (hr.eq_zero_edge ht).1
    have hd := hr.extPartialDeriv_edge_two ht hm
    refine ⟨hd.1, ?_⟩
    change extPartialDeriv (nonnegOrthant 3) (chiEx315a₀ * phiEx515) m t = 0
    rw [extPartialDeriv_mul hc0 phiEx515_isC1On m hmem, hz0, hd.1]
    ring

/-- The multiplier `phiEx515` satisfies `1 = φ(t₀, t₁, t₂) + φ(t₁, t₀, t₂)` on `unitSimplex3`. -/
theorem phiEx515_add_swap {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ unitSimplex3) :
    1 = phiEx515 (vec3 (t 0) (t 1) (t 2)) + phiEx515 (vec3 (t 1) (t 0) (t 2)) := by
  simp only [phiEx515_def, vec3_apply_1, vec3_apply_2]
  linarith [ht.2]

/-- Cyclic polynomial factorization identity relating `(chiEx315a₀, phiEx515)` to `t 0` times the
cyclic sum of `chiEx315a₀` over `S3Plus`. -/
theorem chiEx515_factor_identity (t : EuclideanSpace ℝ (Fin 3)) :
    chiEx315a₀ (vec3 (t 2) (t 0) (t 1)) * phiEx515 (vec3 (t 2) (t 0) (t 1)) +
      chiEx315a₀ (vec3 (t 1) (t 0) (t 2)) * phiEx515 (vec3 (t 1) (t 0) (t 2)) =
      t 0 * (chiEx315a₀ (vec3 (t 0) (t 1) (t 2)) + chiEx315a₀ (vec3 (t 1) (t 2) (t 0)) +
        chiEx315a₀ (vec3 (t 2) (t 0) (t 1))) := by
  simp only [chiEx315a₀_def, phiEx515_def, vec3_apply_0, vec3_apply_1, vec3_apply_2]
  ring

end Examples

end Papers.arxiv_2308_15201
