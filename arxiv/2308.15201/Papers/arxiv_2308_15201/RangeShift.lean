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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Range Shift Property of Generic RSD Interpolation

Formalization of Section 4 (and the graph-translation covariance remark in Section 1) of
L. L. Stachó (`arXiv:2308.15201`) under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2308_15201`)

- Range shift property and graph-translation equivariance: `HasRangeShift`, `hasRangeShift_def`,
  `hasRangeShift_iff`, `rsdInterp_add_germ`, `rsdInterp_smul_germ`,
  `HasRangeShift.rsdInterp_constGerm`, `HasRangeShift.rsdInterp_shiftVal`,
  `HasRangeShift.rsdInterp_ofC1On_add_const`, `HasRangeShift.rsdInterp_ofFunction_add_const`.
- Constant-unit RSD expansions and ratio matrix realization: `rsdInterp_constGerm_one`,
  `rsdInterp_constGerm_one_grouped`, `exists_edgeDirs_ratio_matrix`.
- Parametric and derivative characterizations: `rsdConstSum`, `rsdConstSum_def`,
  `hasRangeShift_iff_symm_and_sum`, `hasRangeShift_iff_symm_and_triangle_sum`,
  `c1FDeriv_comp_baryTriple_eq_zero_iff`, `rsdConstSumDomain`, `rsdConstSumPartial`,
  `hasRangeShift_iff_partialDeriv_eq`, `hasRangeShift_iff_partialDeriv_eq_of_isC1On`,
  `hasRangeShift_iff_rsdConstSumPartial_eq`, `extPartialDeriv_rsdConstSum_ex315a`,
  `hasRangeShift_ex315a`, `hasRangeShift_ex315b`.

## Source correspondence

- `main.tex` (Section 1, lines `363–370`; Section 4, lines
  `1348–1647` excluding `\DEL{...}` blocks):
  - `HasRangeShift` and graph-translation equivariance: Definition `4.1` and Section 1 `(i)`.
  - `rsdInterp_constGerm_one`, `rsdInterp_constGerm_one_grouped`: Remark `4.2`.
  - `exists_edgeDirs_ratio_matrix`: Lemma `4.3`.
  - `rsdConstSum`, `hasRangeShift_iff_symm_and_sum`: Proposition `4.4` and `(4.5)`.
  - `c1FDeriv_comp_baryTriple_eq_zero_iff`: Lemma `4.6`.
  - `hasRangeShift_iff_partialDeriv_eq`: Corollary `4.7` and `(4.8)`–`(4.9)`.
  - `hasRangeShift_ex315a`, `hasRangeShift_ex315b`: Example `4.10`.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2308_15201

/-! ### 1. Definition of Range Shift Property and Graph-Translation Equivariance -/

section Definition41

/-- An RSD procedure `[ψ₀, ψ₁, χ₀, χ₁]` has the range shift property if `rsdInterp` leaves the
constant unit germ `constGerm T 1` invariant on `T.closedSimplex` for every nondegenerate planar
triangle `T` and transversal edge directions `u`. -/
def HasRangeShift (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
    ∀ u : Fin 3 → EuclideanSpace ℝ (Fin 2), IsTransversalEdgeDirs T u →
    ∀ x ∈ T.closedSimplex,
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.constGerm T 1) u x = 1

/-- Definitional unfolding of `HasRangeShift`. -/
theorem hasRangeShift_def (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    HasRangeShift ψ₀ ψ₁ χ₀ χ₁ =
      (∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        ∀ u : Fin 3 → EuclideanSpace ℝ (Fin 2), IsTransversalEdgeDirs T u →
        ∀ x ∈ T.closedSimplex,
          rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.constGerm T 1) u x = 1) := rfl

/-- Equivalence characterization of `HasRangeShift`. -/
theorem hasRangeShift_iff (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    HasRangeShift ψ₀ ψ₁ χ₀ χ₁ ↔
      ∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        ∀ u : Fin 3 → EuclideanSpace ℝ (Fin 2), IsTransversalEdgeDirs T u →
        ∀ x ∈ T.closedSimplex,
          rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.constGerm T 1) u x = 1 := Iff.rfl

/-- Germ-congruence lemma for `rsdInterp`. -/
theorem rsdInterp_congr_germ (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    {g₁ g₂ : FirstOrderGerm} (htri : g₁.tri = g₂.tri)
    (hval : ∀ k, g₁.val k = g₂.val k) (hgrad : ∀ k, g₁.grad k = g₂.grad k)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ g₁ u x = rsdInterp ψ₀ ψ₁ χ₀ χ₁ g₂ u x := by
  obtain ⟨T₁, v₁, A₁⟩ := g₁
  obtain ⟨T₂, v₂, A₂⟩ := g₂
  dsimp at htri; subst htri
  have hv : v₁ = v₂ := funext hval
  have hA : A₁ = A₂ := funext hgrad
  subst hv; subst hA; rfl

/-- Additivity of `basicTriInterp` with respect to first-order germ data on the same triangle. -/
theorem basicTriInterp_add_germ (ψ₀ ψ₁ : ℝ → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v₁ v₂ : Fin 3 → ℝ) (A₁ A₂ : Fin 3 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    basicTriInterp ψ₀ ψ₁ ⟨T, fun k ↦ v₁ k + v₂ k, fun k ↦ A₁ k + A₂ k⟩ x =
      basicTriInterp ψ₀ ψ₁ ⟨T, v₁, A₁⟩ x + basicTriInterp ψ₀ ψ₁ ⟨T, v₂, A₂⟩ x := by
  simp only [basicTriInterp_def, add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Additivity of `rsdCorrection` with respect to first-order germ data on the same triangle. -/
theorem rsdCorrection_add_germ (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v₁ v₂ : Fin 3 → ℝ) (A₁ A₂ : Fin 3 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdCorrection χ₀ χ₁ ⟨T, fun k ↦ v₁ k + v₂ k, fun k ↦ A₁ k + A₂ k⟩ u x =
      rsdCorrection χ₀ χ₁ ⟨T, v₁, A₁⟩ u x + rsdCorrection χ₀ χ₁ ⟨T, v₂, A₂⟩ u x := by
  simp only [rsdCorrection_def, sum_s3_def, rsdTerm_def, add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨l, m, n⟩ _ ↦ ?_
  ring

/-- Additivity of `rsdInterp` with respect to first-order germ data on the same triangle. -/
theorem rsdInterp_add_germ (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (v₁ v₂ : Fin 3 → ℝ) (A₁ A₂ : Fin 3 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ ⟨T, fun k ↦ v₁ k + v₂ k, fun k ↦ A₁ k + A₂ k⟩ u x =
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ ⟨T, v₁, A₁⟩ u x +
        rsdInterp ψ₀ ψ₁ χ₀ χ₁ ⟨T, v₂, A₂⟩ u x := by
  rw [rsdInterp_apply, rsdInterp_apply, rsdInterp_apply,
    basicTriInterp_add_germ, rsdCorrection_add_germ]
  ring

/-- Scalar homogeneity of `basicTriInterp` with respect to first-order germ data. -/
theorem basicTriInterp_smul_germ (ψ₀ ψ₁ : ℝ → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (v : Fin 3 → ℝ) (A : Fin 3 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    basicTriInterp ψ₀ ψ₁ ⟨T, fun k ↦ c * v k, fun k ↦ c • A k⟩ x =
      c * basicTriInterp ψ₀ ψ₁ ⟨T, v, A⟩ x := by
  simp only [basicTriInterp_def, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Scalar homogeneity of `rsdCorrection` with respect to first-order germ data. -/
theorem rsdCorrection_smul_germ (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (v : Fin 3 → ℝ) (A : Fin 3 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdCorrection χ₀ χ₁ ⟨T, fun k ↦ c * v k, fun k ↦ c • A k⟩ u x =
      c * rsdCorrection χ₀ χ₁ ⟨T, v, A⟩ u x := by
  simp only [rsdCorrection_def, sum_s3_def, rsdTerm_def, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨l, m, n⟩ _ ↦ ?_
  ring

/-- Scalar homogeneity of `rsdInterp` with respect to first-order germ data. -/
theorem rsdInterp_smul_germ (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (v : Fin 3 → ℝ) (A : Fin 3 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ ⟨T, fun k ↦ c * v k, fun k ↦ c • A k⟩ u x =
      c * rsdInterp ψ₀ ψ₁ χ₀ χ₁ ⟨T, v, A⟩ u x := by
  rw [rsdInterp_apply, rsdInterp_apply, basicTriInterp_smul_germ, rsdCorrection_smul_germ]
  ring

/-- Scaling the constant unit germ gives `c` times the value on `constGerm T 1`. -/
theorem rsdInterp_constGerm (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.constGerm T c) u x =
      c * rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.constGerm T 1) u x := by
  simpa [FirstOrderGerm.constGerm_def] using
    rsdInterp_smul_germ ψ₀ ψ₁ χ₀ χ₁ T c (fun _ ↦ 1) (fun _ ↦ 0) u x

/-- Under `HasRangeShift`, every constant germ `constGerm T c` is reproduced identically on
`T.closedSimplex`. -/
theorem HasRangeShift.rsdInterp_constGerm {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrs : HasRangeShift ψ₀ ψ₁ χ₀ χ₁) (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsTransversalEdgeDirs T u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.constGerm T c) u x = c := by
  rw [Papers.arxiv_2308_15201.rsdInterp_constGerm, hrs T u hu x hx, mul_one]

/-- Graph-translation equivariance on first-order germs: under `HasRangeShift`, shifting all
vertex values of `g` by `c` shifts `rsdInterp` by `c` on `g.tri.closedSimplex`. -/
theorem HasRangeShift.rsdInterp_shiftVal {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrs : HasRangeShift ψ₀ ψ₁ χ₀ χ₁) (g : FirstOrderGerm) (c : ℝ)
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsTransversalEdgeDirs g.tri u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ g.tri.closedSimplex) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ ⟨g.tri, fun k ↦ g.val k + c, g.grad⟩ u x =
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ g u x + c := by
  have heq : rsdInterp ψ₀ ψ₁ χ₀ χ₁ ⟨g.tri, fun k ↦ g.val k + c, g.grad⟩ u x =
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ g u x +
        rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.constGerm g.tri c) u x := by
    have h := rsdInterp_add_germ ψ₀ ψ₁ χ₀ χ₁ g.tri g.val (fun _ ↦ c) g.grad (fun _ ↦ 0) u x
    simpa [FirstOrderGerm.constGerm_def] using h
  rw [heq, hrs.rsdInterp_constGerm g.tri c hu hx]

/-- Generalized graph-translation equivariance whenever two first-order germs on the same
triangle have gradients equal and values shifted by `c`. -/
theorem HasRangeShift.rsdInterp_of_eq {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrs : HasRangeShift ψ₀ ψ₁ χ₀ χ₁) (g₁ g₂ : FirstOrderGerm) (c : ℝ)
    (htri : g₁.tri = g₂.tri) (hval : ∀ k, g₁.val k = g₂.val k + c)
    (hgrad : ∀ k, g₁.grad k = g₂.grad k)
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsTransversalEdgeDirs g₂.tri u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ g₂.tri.closedSimplex) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ g₁ u x = rsdInterp ψ₀ ψ₁ χ₀ χ₁ g₂ u x + c := by
  have heq : rsdInterp ψ₀ ψ₁ χ₀ χ₁ g₁ u x =
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ ⟨g₂.tri, fun k ↦ g₂.val k + c, g₂.grad⟩ u x :=
    rsdInterp_congr_germ ψ₀ ψ₁ χ₀ χ₁ (g₂ := ⟨g₂.tri, fun k ↦ g₂.val k + c, g₂.grad⟩)
      htri hval hgrad u x
  rw [heq]
  exact hrs.rsdInterp_shiftVal g₂ c hu hx

/-- Graph-translation equivariance for `C^1(Ω)` functions: under `HasRangeShift`, adding a
constant `c` to `f ∈ C^1(Ω)` shifts `rsdInterp` of `ofC1On` by `c` on `T.closedSimplex`. -/
theorem HasRangeShift.rsdInterp_ofC1On_add_const {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrs : HasRangeShift ψ₀ ψ₁ χ₀ χ₁)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hT : T.closedSimplex ⊆ Ω) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsC1On Ω f) (c : ℝ)
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsTransversalEdgeDirs T u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.ofC1On T Ω (fun p ↦ f p + c)) u x =
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.ofC1On T Ω f) u x + c := by
  have hc1_c : IsC1On Ω (fun _ ↦ c) := IsC1On.const hf.subset_closure_interior c
  have hadd : (fun p ↦ f p + c) = f + fun _ ↦ c := funext fun _ ↦ rfl
  have hgrad : ∀ k : Fin 3, (FirstOrderGerm.ofC1On T Ω (fun p ↦ f p + c)).grad k =
      (FirstOrderGerm.ofC1On T Ω f).grad k := fun k ↦ by
    rw [FirstOrderGerm.ofC1On_grad, FirstOrderGerm.ofC1On_grad, hadd,
      c1FDeriv_add hf hc1_c (hT (point_mem_closedSimplex T k)),
      c1FDeriv_const hf.subset_closure_interior c (hT (point_mem_closedSimplex T k)), add_zero]
  exact hrs.rsdInterp_of_eq (FirstOrderGerm.ofC1On T Ω (fun p ↦ f p + c))
    (FirstOrderGerm.ofC1On T Ω f) c rfl (fun _ ↦ rfl) hgrad hu hx

/-- Graph-translation equivariance for `C^1(ℝ²)` functions: under `HasRangeShift`, adding a
constant `c` to `f` shifts `rsdInterp` of `ofFunction` by `c` on `T.closedSimplex`. -/
theorem HasRangeShift.rsdInterp_ofFunction_add_const {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrs : HasRangeShift ψ₀ ψ₁ χ₀ χ₁)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : ℝ) {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsTransversalEdgeDirs T u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.ofFunction T (fun p ↦ f p + c)) u x =
      rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.ofFunction T f) u x + c :=
  hrs.rsdInterp_of_eq (FirstOrderGerm.ofFunction T (fun p ↦ f p + c))
    (FirstOrderGerm.ofFunction T f) c rfl (fun _ ↦ rfl)
    (fun k ↦ by
      rw [FirstOrderGerm.ofFunction_grad, FirstOrderGerm.ofFunction_grad]
      exact fderiv_add_const c) hu hx

/-- Explicit expansion of `rsdInterp` on the unit constant germ `constGerm T 1`. -/
theorem rsdInterp_constGerm_one (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.constGerm T 1) u x =
      (∑ i : Fin 3, ψ₀ (baryWeight T i x)) -
        sum_s3 (fun l m n ↦
          (derivWeight T l (u n) / derivWeight T n (u n)) *
            χ₀ (permBaryTriple T l m n x)) := by
  rw [rsdInterp_apply, basicTriInterp_def, rsdCorrection_def]
  simp [FirstOrderGerm.constGerm_def, rsdTerm_def]

/-- Grouped-by-`n` expansion of `rsdInterp` on `constGerm T 1`, pairing `(n+1, n+2, n)` and
`(n+2, n+1, n)` for each opposite vertex `n : Fin 3`. -/
theorem rsdInterp_constGerm_one_grouped (ψ₀ ψ₁ : ℝ → ℝ) (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (u : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ χ₀ χ₁ (FirstOrderGerm.constGerm T 1) u x =
      ∑ n : Fin 3, (ψ₀ (baryWeight T n x) -
        ((derivWeight T (n + 1) (u n) / derivWeight T n (u n)) *
            χ₀ (permBaryTriple T (n + 1) (n + 2) n x) +
          (derivWeight T (n + 2) (u n) / derivWeight T n (u n)) *
            χ₀ (permBaryTriple T (n + 2) (n + 1) n x))) := by
  rw [rsdInterp_constGerm_one, sum_s3_eq_sum_third, ← Finset.sum_sub_distrib]

end Definition41

/-! ### 2. Ratio Matrix Realization and Parametric Range Shift Classification -/

section Classification44

/-- For any planar triangle `T` and real parameters `α₀, α₁, α₂`, there exist transversal edge
directions `u` realizing the exact derivative-weight ratio matrix
`[1, -1 - α₁, α₂; α₀, 1, -1 - α₂; -1 - α₀, α₁, 1]`. -/
theorem exists_edgeDirs_ratio_matrix (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (α : Fin 3 → ℝ) :
    ∃ u : Fin 3 → EuclideanSpace ℝ (Fin 2), IsTransversalEdgeDirs T u ∧
      (∀ k : Fin 3, derivWeight T k (u k) = 1 ∧
        derivWeight T (k + 1) (u k) = α k ∧
        derivWeight T (k + 2) (u k) = -1 - α k) ∧
      (∀ i j : Fin 3, derivWeight T i (u j) / derivWeight T j (u j) =
        ![![1, -1 - α 1, α 2], ![α 0, 1, -1 - α 2], ![-1 - α 0, α 1, 1]] i j) := by
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    T.points k - (1 / 2 : ℝ) • (T.points (k + 1) + T.points (k + 2)) +
      (1 / 2 + α k) • (T.points (k + 1) - T.points (k + 2))
  have hval : ∀ k : Fin 3, derivWeight T k (u k) = 1 ∧
      derivWeight T (k + 1) (u k) = α k ∧
      derivWeight T (k + 2) (u k) = -1 - α k := by
    intro k
    have hu_eq : u k = (1 / 2 : ℝ) • (T.points k - T.points (k + 1)) +
        (1 / 2 : ℝ) • (T.points k - T.points (k + 2)) +
        (1 / 2 + α k) • (T.points (k + 1) - T.points (k + 2)) := by
      dsimp [u]; module
    have hev : ∀ m : Fin 3, derivWeight T m (u k) =
        (1 / 2 : ℝ) * ((if m = k then (1 : ℝ) else 0) - (if m = k + 1 then 1 else 0)) +
        (1 / 2 : ℝ) * ((if m = k then (1 : ℝ) else 0) - (if m = k + 2 then 1 else 0)) +
        (1 / 2 + α k) * ((if m = k + 1 then (1 : ℝ) else 0) -
          (if m = k + 2 then 1 else 0)) := fun m ↦ by
      rw [hu_eq, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, derivWeight_sub_vertex, derivWeight_sub_vertex, derivWeight_sub_vertex]
    refine ⟨?_, ?_, ?_⟩
    · rw [hev k]; fin_cases k <;> norm_num
    · rw [hev (k + 1)]; fin_cases k <;> norm_num
    · rw [hev (k + 2)]; fin_cases k <;> norm_num <;> ring
  have htr : IsTransversalEdgeDirs T u :=
    (isTransversalEdgeDirs_iff_derivWeight_ne_zero T u).mpr fun k ↦ by
      rw [(hval k).1]; exact one_ne_zero
  refine ⟨u, htr, hval, fun i j ↦ ?_⟩
  rw [(hval j).1, div_one]
  fin_cases j
  · fin_cases i
    · simpa using (hval 0).1
    · simpa using (hval 0).2.1
    · simpa using (hval 0).2.2
  · fin_cases i
    · simpa using (hval 1).2.2
    · simpa using (hval 1).1
    · simpa using (hval 1).2.1
  · fin_cases i
    · simpa using (hval 2).2.1
    · simpa using (hval 2).2.2
    · simpa using (hval 2).1

/-- Range-shift sum function $\Sigma(t) = \sum_{i} \Psi_0(t_i) + \sum_{(\ell, m, n) \in S_3^+}
\chi_0(t_\ell, t_m, t_n)$. -/
noncomputable def rsdConstSum (ψ₀ : ℝ → ℝ) (χ₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ i : Fin 3, ψ₀ (t i)) + sum_s3Plus (fun l m n ↦ χ₀ (vec3 (t l) (t m) (t n)))

/-- Definitional unfolding of `rsdConstSum`. -/
theorem rsdConstSum_def (ψ₀ : ℝ → ℝ) (χ₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) :
    rsdConstSum ψ₀ χ₀ t =
      (∑ i : Fin 3, ψ₀ (t i)) + sum_s3Plus (fun l m n ↦ χ₀ (vec3 (t l) (t m) (t n))) := rfl

private lemma rsdConstSum_baryTriple (ψ₀ : ℝ → ℝ) (χ₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    rsdConstSum ψ₀ χ₀ (baryTriple T x) =
      (∑ i : Fin 3, ψ₀ (baryWeight T i x)) +
        sum_s3Plus (fun l m n ↦ χ₀ (permBaryTriple T l m n x)) := by
  simp only [rsdConstSum_def, baryTriple_apply, permBaryTriple_def]

/-- Sufficiency of coordinate symmetry of `χ₀` and `rsdConstSum ψ₀ χ₀ = 1` on `unitSimplex3`
for `HasRangeShift`. -/
theorem hasRangeShift_of_symm_and_sum {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsymm : ∀ t ∈ unitSimplex3, χ₀ (vec3 (t 0) (t 1) (t 2)) = χ₀ (vec3 (t 1) (t 0) (t 2)))
    (hsum : ∀ t ∈ unitSimplex3, rsdConstSum ψ₀ χ₀ t = 1) :
    HasRangeShift ψ₀ ψ₁ χ₀ χ₁ := by
  intro T u hu x hx
  rw [rsdInterp_constGerm_one_grouped]
  have hterm : ∀ n : Fin 3,
      (derivWeight T (n + 1) (u n) / derivWeight T n (u n)) *
          χ₀ (permBaryTriple T (n + 1) (n + 2) n x) +
        (derivWeight T (n + 2) (u n) / derivWeight T n (u n)) *
          χ₀ (permBaryTriple T (n + 2) (n + 1) n x) =
      -χ₀ (permBaryTriple T (n + 1) (n + 2) n x) := by
    intro n
    have hS : (n + 1, n + 2, n) ∈ S3 := by fin_cases n <;> decide
    have hmem : permBaryTriple T (n + 1) (n + 2) n x ∈ unitSimplex3 :=
      permBaryTriple_mem_unitSimplex3 T hS hx
    have hχeq : χ₀ (permBaryTriple T (n + 2) (n + 1) n x) =
        χ₀ (permBaryTriple T (n + 1) (n + 2) n x) := by
      have h := (hsymm _ hmem).symm
      simpa [permBaryTriple_def] using h
    have hsumG : derivWeight T (n + 1) (u n) + derivWeight T (n + 2) (u n) +
        derivWeight T n (u n) = 0 := by
      have h0 := sum_derivWeight_apply_eq_zero T (u n)
      rw [Fin.sum_univ_three] at h0
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
      · change derivWeight T 1 (u 0) + derivWeight T 2 (u 0) + derivWeight T 0 (u 0) = 0
        linarith
      · change derivWeight T 2 (u 1) + derivWeight T 0 (u 1) + derivWeight T 1 (u 1) = 0
        linarith
      · change derivWeight T 0 (u 2) + derivWeight T 1 (u 2) + derivWeight T 2 (u 2) = 0
        linarith
    have hne : derivWeight T n (u n) ≠ 0 := hu.derivWeight_ne_zero n
    have hratio : derivWeight T (n + 1) (u n) / derivWeight T n (u n) +
        derivWeight T (n + 2) (u n) / derivWeight T n (u n) = -1 := by
      field_simp [hne]; linarith
    rw [hχeq, ← add_mul, hratio, neg_one_mul]
  simp_rw [hterm, sub_neg_eq_add, Finset.sum_add_distrib]
  have hcyc : (∑ n : Fin 3, χ₀ (permBaryTriple T (n + 1) (n + 2) n x)) =
      sum_s3Plus (fun l m n ↦ χ₀ (permBaryTriple T l m n x)) := by
    rw [Fin.sum_univ_three, sum_s3Plus_eq]
    change χ₀ (permBaryTriple T 1 2 0 x) + χ₀ (permBaryTriple T 2 0 1 x) +
        χ₀ (permBaryTriple T 0 1 2 x) = _
    abel
  rw [hcyc, ← rsdConstSum_baryTriple]
  exact hsum _ ((baryTriple_mem_unitSimplex3_iff T x).mpr hx)

/-- Parametric classification of RSD rules with the range shift property: an RSD rule
`[ψ₀, ψ₁, χ₀, χ₁]` satisfies `HasRangeShift` iff `ψ₀` and `ψ₀'` satisfy the `(0, 1)` symmetry
identities, `χ₀` is symmetric in its first two arguments on `unitSimplex3`, and `rsdConstSum`
equals `1` identically on `unitSimplex3`. -/
theorem hasRangeShift_iff_symm_and_sum {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) :
    HasRangeShift ψ₀ ψ₁ χ₀ χ₁ ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₀ t + ψ₀ (1 - t) = 1 ∧
        extDerivReal (Set.Icc 0 1) ψ₀ t = extDerivReal (Set.Icc 0 1) ψ₀ (1 - t)) ∧
      (∀ t ∈ unitSimplex3, χ₀ (vec3 (t 0) (t 1) (t 2)) = χ₀ (vec3 (t 1) (t 0) (t 2))) ∧
      (∀ t ∈ unitSimplex3, rsdConstSum ψ₀ χ₀ t = 1) := by
  constructor
  · intro hrs
    have hpsi_sum : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₀ t + ψ₀ (1 - t) = 1 := by
      intro t ht
      obtain ⟨u, hu, -⟩ := exists_edgeDirs_ratio_matrix stdPlanarTriangle (fun _ ↦ 0)
      have hedge : edgePoint stdPlanarTriangle 0 1 t ∈ stdPlanarTriangle.closedSimplex :=
        edgePoint_mem_closedSimplex stdPlanarTriangle 0 1 ht
      have hr := hrs stdPlanarTriangle u hu _ hedge
      rw [rsdInterp_eq_basicTriInterp_on_edge hrule (FirstOrderGerm.constGerm stdPlanarTriangle 1)
          u (by decide : (0 : Fin 3) ≠ 1) (edgePoint_mem_faceSet stdPlanarTriangle 0 1 ht)] at hr
      have hbt := basicTriInterp_edgePoint hrule.isAdmissibleShapePair
        (FirstOrderGerm.constGerm stdPlanarTriangle 1)
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)
        (by decide : (0 : Fin 3) ≠ 2) t
      simp only [FirstOrderGerm.constGerm_tri, FirstOrderGerm.constGerm_val,
        FirstOrderGerm.constGerm_grad, zero_apply, mul_zero, mul_one, add_zero] at hbt
      rw [hbt] at hr
      exact hr
    have hpsi_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        extDerivReal (Set.Icc 0 1) ψ₀ t = extDerivReal (Set.Icc 0 1) ψ₀ (1 - t) := by
      intro t ht
      let g : ℝ → ℝ := fun s ↦ ψ₀ s + ψ₀ (1 - s)
      have hg_d : HasDerivWithinAt g
          (extDerivReal (Set.Icc 0 1) ψ₀ t + extDerivReal (Set.Icc 0 1) ψ₀ (1 - t) * (-1))
          (Set.Icc 0 1) t := by
        have h1 := hasDerivWithinAt_extDerivReal_of_convex (convex_Icc (0 : ℝ) 1)
          hrule.isAdmissibleShapePair.isC1OnReal_left ht
        have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
        have hsub_d : HasDerivWithinAt (fun s : ℝ ↦ 1 - s) (-1) (Set.Icc 0 1) t := by
          simpa using ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
        have h2 := (hasDerivWithinAt_extDerivReal_of_convex (convex_Icc (0 : ℝ) 1)
          hrule.isAdmissibleShapePair.isC1OnReal_left ht').comp t hsub_d
          fun s hs ↦ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
        exact h1.add h2
      have hconst : HasDerivWithinAt g 0 (Set.Icc 0 1) t :=
        (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (1 : ℝ)).congr
          (fun s hs ↦ hpsi_sum s hs) (hpsi_sum t ht)
      have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
        ((uniqueDiffOn_Icc zero_lt_one t ht).eq hg_d hconst)
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at heq
      linarith
    have hχ_symm : ∀ t ∈ unitSimplex3,
        χ₀ (vec3 (t 0) (t 1) (t 2)) = χ₀ (vec3 (t 1) (t 0) (t 2)) := by
      intro t ht
      obtain ⟨x, hx, hbx⟩ := baryTriple_surjective_unitSimplex stdPlanarTriangle t
        ((mem_unitSimplex_iff_unitSimplex3 t).mpr ht)
      obtain ⟨u₀, hu₀, hmat₀, _⟩ := exists_edgeDirs_ratio_matrix stdPlanarTriangle ![0, 0, 0]
      obtain ⟨u₁, hu₁, hmat₁, _⟩ := exists_edgeDirs_ratio_matrix stdPlanarTriangle ![0, 0, 1]
      have h0 := hrs stdPlanarTriangle u₀ hu₀ x hx
      have h1 := hrs stdPlanarTriangle u₁ hu₁ x hx
      rw [rsdInterp_constGerm_one_grouped] at h0 h1
      have hdif := sub_eq_zero.mpr (h0.trans h1.symm)
      have hw : ∀ k : Fin 3, baryWeight stdPlanarTriangle k x = t k := fun k ↦ by
        rw [← baryTriple_apply stdPlanarTriangle x k, hbx]
      have h0_2 : derivWeight stdPlanarTriangle 0 (u₀ 2) /
          derivWeight stdPlanarTriangle 2 (u₀ 2) = 0 := by
        rw [(hmat₀ 2).1, div_one]; simpa using (hmat₀ 2).2.1
      have h0_1 : derivWeight stdPlanarTriangle 0 (u₁ 2) /
          derivWeight stdPlanarTriangle 2 (u₁ 2) = 1 := by
        rw [(hmat₁ 2).1, div_one]; simpa using (hmat₁ 2).2.1
      have h1_2 : derivWeight stdPlanarTriangle 1 (u₀ 2) /
          derivWeight stdPlanarTriangle 2 (u₀ 2) = -1 := by
        rw [(hmat₀ 2).1, div_one]; simpa using (hmat₀ 2).2.2
      have h1_1 : derivWeight stdPlanarTriangle 1 (u₁ 2) /
          derivWeight stdPlanarTriangle 2 (u₁ 2) = -2 := by
        have hm := (hmat₁ 2).2.2
        rw [show (2 : Fin 3) + 2 = 1 from rfl] at hm
        rw [(hmat₁ 2).1, div_one, hm]
        norm_num
      have hu0_eq : ∀ k ∈ ({0, 1} : Finset (Fin 3)),
          derivWeight stdPlanarTriangle (k + 1) (u₀ k) / derivWeight stdPlanarTriangle k (u₀ k) =
            derivWeight stdPlanarTriangle (k + 1) (u₁ k) /
              derivWeight stdPlanarTriangle k (u₁ k) ∧
          derivWeight stdPlanarTriangle (k + 2) (u₀ k) / derivWeight stdPlanarTriangle k (u₀ k) =
            derivWeight stdPlanarTriangle (k + 2) (u₁ k) /
              derivWeight stdPlanarTriangle k (u₁ k) := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk1
        · rw [(hmat₀ 0).1, (hmat₁ 0).1, div_one, div_one, (hmat₀ 0).2.1, (hmat₁ 0).2.1,
            (hmat₀ 0).2.2, (hmat₁ 0).2.2]; exact ⟨rfl, rfl⟩
        · rw [Finset.mem_singleton.mp hk1]
          rw [(hmat₀ 1).1, (hmat₁ 1).1, div_one, div_one, (hmat₀ 1).2.1, (hmat₁ 1).2.1,
            (hmat₀ 1).2.2, (hmat₁ 1).2.2]; exact ⟨rfl, rfl⟩
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hdif
      have h0e := hu0_eq 0 (by decide)
      have h1e := hu0_eq 1 (by decide)
      rw [h0e.1, h0e.2, h1e.1, h1e.2] at hdif
      change _ = _ at hdif
      rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
        h0_2, h0_1, h1_2, h1_1] at hdif
      have hp012 : permBaryTriple stdPlanarTriangle 0 1 2 x = vec3 (t 0) (t 1) (t 2) := by
        simp [permBaryTriple_def, hw]
      have hp102 : permBaryTriple stdPlanarTriangle 1 0 2 x = vec3 (t 1) (t 0) (t 2) := by
        simp [permBaryTriple_def, hw]
      rw [hp012, hp102] at hdif
      linarith
    have hsum_one : ∀ t ∈ unitSimplex3, rsdConstSum ψ₀ χ₀ t = 1 := by
      intro t ht
      obtain ⟨x, hx, hbx⟩ := baryTriple_surjective_unitSimplex stdPlanarTriangle t
        ((mem_unitSimplex_iff_unitSimplex3 t).mpr ht)
      obtain ⟨u₀, hu₀, hmat₀, _⟩ := exists_edgeDirs_ratio_matrix stdPlanarTriangle ![0, 0, 0]
      have hr := hrs stdPlanarTriangle u₀ hu₀ x hx
      rw [rsdInterp_constGerm_one_grouped, Fin.sum_univ_three] at hr
      have hw : ∀ k : Fin 3, baryWeight stdPlanarTriangle k x = t k := fun k ↦ by
        rw [← baryTriple_apply stdPlanarTriangle x k, hbx]
      have hc : ∀ k : Fin 3,
          derivWeight stdPlanarTriangle (k + 1) (u₀ k) / derivWeight stdPlanarTriangle k (u₀ k) =
            0 ∧
          derivWeight stdPlanarTriangle (k + 2) (u₀ k) / derivWeight stdPlanarTriangle k (u₀ k) =
            -1 := fun k ↦ by
        rw [(hmat₀ k).1, div_one, (hmat₀ k).2.1, (hmat₀ k).2.2]
        fin_cases k <;> norm_num
      have h0c := hc 0
      have h1c := hc 1
      have h2c := hc 2
      change derivWeight stdPlanarTriangle 1 (u₀ 0) / derivWeight stdPlanarTriangle 0 (u₀ 0) = 0 ∧
        derivWeight stdPlanarTriangle 2 (u₀ 0) / derivWeight stdPlanarTriangle 0 (u₀ 0) = -1 at h0c
      change derivWeight stdPlanarTriangle 2 (u₀ 1) / derivWeight stdPlanarTriangle 1 (u₀ 1) = 0 ∧
        derivWeight stdPlanarTriangle 0 (u₀ 1) / derivWeight stdPlanarTriangle 1 (u₀ 1) = -1 at h1c
      change derivWeight stdPlanarTriangle 0 (u₀ 2) / derivWeight stdPlanarTriangle 2 (u₀ 2) = 0 ∧
        derivWeight stdPlanarTriangle 1 (u₀ 2) / derivWeight stdPlanarTriangle 2 (u₀ 2) = -1 at h2c
      have hs120 : vec3 (t 1) (t 2) (t 0) ∈ unitSimplex3 := by
        refine ⟨fun q ↦ by fin_cases q <;> simp [ht.1 0, ht.1 1, ht.1 2], ?_⟩
        simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2]; linarith [ht.2]
      have hs201 : vec3 (t 2) (t 0) (t 1) ∈ unitSimplex3 := by
        refine ⟨fun q ↦ by fin_cases q <;> simp [ht.1 0, ht.1 1, ht.1 2], ?_⟩
        simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2]; linarith [ht.2]
      have hs012 : vec3 (t 0) (t 1) (t 2) ∈ unitSimplex3 := by
        refine ⟨fun q ↦ by fin_cases q <;> simp [ht.1 0, ht.1 1, ht.1 2], ?_⟩
        simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2]; exact ht.2
      have hsym0 := hχ_symm _ hs120
      have hsym1 := hχ_symm _ hs201
      have hsym2 := hχ_symm _ hs012
      simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2] at hsym0 hsym1 hsym2
      rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at hr
      simp only [h0c.1, h0c.2, h1c.1, h1c.2, h2c.1, h2c.2,
        permBaryTriple_def, hw, zero_mul, zero_add, neg_one_mul, sub_neg_eq_add] at hr
      rw [rsdConstSum_def, Fin.sum_univ_three, sum_s3Plus_eq, hsym0, hsym1, hsym2]
      linarith
    exact ⟨fun t ht ↦ ⟨hpsi_sum t ht, hpsi_deriv t ht⟩, hχ_symm, hsum_one⟩
  · rintro ⟨_, hsymm, hsum⟩
    exact hasRangeShift_of_symm_and_sum hsymm hsum

/-- Triangle-weight formulation of the range-shift sum identity: under `IsRsdRuleOn`,
`HasRangeShift` holds iff the univariate symmetry relations hold, `χ₀` is symmetric in its first
two arguments on `unitSimplex3`, and `∑ ψ₀(λ_i) + ∑_{S_3^+} χ₀(λ_l, λ_m, λ_n) = 1` on every
triangle `T.closedSimplex`. -/
theorem hasRangeShift_iff_symm_and_triangle_sum {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) :
    HasRangeShift ψ₀ ψ₁ χ₀ χ₁ ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₀ t + ψ₀ (1 - t) = 1 ∧
        extDerivReal (Set.Icc 0 1) ψ₀ t = extDerivReal (Set.Icc 0 1) ψ₀ (1 - t)) ∧
      (∀ t ∈ unitSimplex3, χ₀ (vec3 (t 0) (t 1) (t 2)) = χ₀ (vec3 (t 1) (t 0) (t 2))) ∧
      (∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)), ∀ x ∈ T.closedSimplex,
        (∑ i : Fin 3, ψ₀ (baryWeight T i x)) +
          sum_s3Plus (fun l m n ↦ χ₀ (permBaryTriple T l m n x)) = 1) := by
  rw [hasRangeShift_iff_symm_and_sum hrule]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hsum T x hx ↦ ?_, fun htri t ht ↦ ?_⟩
  · rw [← rsdConstSum_baryTriple]
    exact hsum _ ((baryTriple_mem_unitSimplex3_iff T x).mpr hx)
  · obtain ⟨x, hx, hbx⟩ := baryTriple_surjective_unitSimplex stdPlanarTriangle t
      ((mem_unitSimplex_iff_unitSimplex3 t).mpr ht)
    have h := htri stdPlanarTriangle x hx
    rw [← rsdConstSum_baryTriple, hbx] at h
    exact h

end Classification44

/-! ### 3. Derivative Characterization and Quintic Polynomial Example -/

section DerivativeCharacterization47

/-- Critical-point characterization of compositions with `baryTriple`: for `φ ∈ C^1(Ω)` on a
domain `Ω` containing `unitSimplex3` with `unitSimplex3Interior ⊆ interior Ω`, the extended
Fréchet derivative of `φ ∘ baryTriple T` at `x ∈ T.closedSimplex` vanishes iff all three
extended partial derivatives of `φ` agree at `baryTriple T x`. -/
theorem c1FDeriv_comp_baryTriple_eq_zero_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hsub : unitSimplex3 ⊆ Ω)
    (hint : unitSimplex3Interior ⊆ interior Ω) (hφ : IsC1On Ω φ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    c1FDeriv T.closedSimplex (φ ∘ baryTriple T) x = 0 ↔
      extPartialDeriv Ω φ 0 (baryTriple T x) = extPartialDeriv Ω φ 1 (baryTriple T x) ∧
      extPartialDeriv Ω φ 1 (baryTriple T x) = extPartialDeriv Ω φ 2 (baryTriple T x) := by
  have hhd := closedSimplex_subset_closure_interior T
  have hmap : MapsTo (baryTriple T) T.closedSimplex Ω :=
    fun _ hy ↦ hsub ((baryTriple_mem_unitSimplex3_iff T _).mpr hy)
  have hmap_int : MapsTo (baryTriple T) (interior T.closedSimplex) (interior Ω) :=
    fun _ hy ↦ hint ((baryTriple_mem_unitSimplex3Interior_iff T _).mpr (T.openSimplex_def ▸ hy))
  have hderiv : ∀ v : EuclideanSpace ℝ (Fin 2),
      c1FDeriv T.closedSimplex (φ ∘ baryTriple T) x v =
        ∑ k : Fin 3, extPartialDeriv Ω φ k (baryTriple T x) * derivWeight T k v := fun v ↦ by
    rw [c1FDeriv_comp_affine hφ hhd (baryTriple T) hmap hmap_int hx v, c1FDeriv_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [baryTriple_linear_apply]
  constructor
  · intro hz
    have h01 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
      L (T.points 0 - T.points 1)) hz
    have h12 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
      L (T.points 1 - T.points 2)) hz
    rw [hderiv, Fin.sum_univ_three, derivWeight_sub_vertex, derivWeight_sub_vertex,
      derivWeight_sub_vertex] at h01 h12
    simp only [zero_apply] at h01 h12
    norm_num at h01 h12
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h01, h12⟩
    ext v
    rw [hderiv, Fin.sum_univ_three, h01, h12]
    have hs := sum_derivWeight_apply_eq_zero T v
    rw [Fin.sum_univ_three] at hs
    simp only [zero_apply]
    linear_combination extPartialDeriv Ω φ 2 (baryTriple T x) * hs

/-- The unit cube $[0, 1]^3 \subseteq \mathbb{R}^3$. -/
def unitCube3 : Set (EuclideanSpace ℝ (Fin 3)) := {t | ∀ i : Fin 3, t i ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization of `unitCube3`. -/
@[simp, grind =]
theorem mem_unitCube3_iff {t : EuclideanSpace ℝ (Fin 3)} :
    t ∈ unitCube3 ↔ ∀ i : Fin 3, t i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- `unitCube3` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_unitCube3 : IsClosed unitCube3 := by
  have heq : unitCube3 =
      ⋂ i : Fin 3, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext t; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous

/-- `unitCube3` is convex. -/
theorem convex_unitCube3 : Convex ℝ unitCube3 := by
  have heq : unitCube3 =
      ⋂ i : Fin 3, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext t; simp
  rw [heq]
  exact convex_iInter fun i ↦ (convex_Icc (0 : ℝ) 1).linear_preimage
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).toLinearMap

/-- The interior of `unitCube3` is $(0, 1)^3$. -/
theorem interior_unitCube3 :
    interior unitCube3 = {t : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, t i ∈ Set.Ioo (0 : ℝ) 1} := by
  have hopen : IsOpen {t : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, t i ∈ Set.Ioo (0 : ℝ) 1} := by
    rw [show {t : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, t i ∈ Set.Ioo (0 : ℝ) 1} =
        ⋂ i : Fin 3, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i) ⁻¹' Set.Ioo (0 : ℝ) 1 by
      ext t; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous
  refine Subset.antisymm (fun t ht i ↦ ?_)
    (interior_maximal (fun t ht i ↦ Ioo_subset_Icc_self (ht i)) hopen)
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  have hnorm : ‖stdBasisVec i‖ ≤ 1 := by
    rw [stdBasisVec_def, EuclideanSpace.norm_eq,
      show ∑ m : Fin 3, ‖(EuclideanSpace.single i (1 : ℝ)) m‖ ^ 2 = 1 by
        simp [PiLp.single_apply], Real.sqrt_one]
  have hp_mem : t + (r / 2) • stdBasisVec i ∈ unitCube3 := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr0)]
    nlinarith
  have hm_mem : t - (r / 2) • stdBasisVec i ∈ unitCube3 := hball <| by
    rw [Metric.mem_ball, dist_eq_norm,
      show t - (r / 2) • stdBasisVec i - t = -(r / 2) • stdBasisVec i by module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr0)]
    nlinarith
  have hp := (hp_mem i).2
  have hm := (hm_mem i).1
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    stdBasisVec_apply, ↓reduceIte, mul_one] at hp hm
  exact ⟨by linarith, by linarith⟩

/-- `unitCube3` is contained in the closure of its interior. -/
theorem unitCube3_subset_closure_interior : unitCube3 ⊆ closure (interior unitCube3) := by
  let c : EuclideanSpace ℝ (Fin 3) := vec3 (1 / 2) (1 / 2) (1 / 2)
  have hc : c ∈ interior unitCube3 := by
    rw [interior_unitCube3]; intro i; fin_cases i <;> simp [c] <;> norm_num
  intro t ht; rw [Metric.mem_closure_iff]; intro ε hε
  have hden : 0 < dist t c + 1 := by linarith [dist_nonneg (x := t) (y := c)]
  let δ : ℝ := min 1 (ε / (dist t c + 1))
  have hδ0 : 0 < δ := lt_min zero_lt_one (div_pos hε hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  let s : EuclideanSpace ℝ (Fin 3) := (1 - δ) • t + δ • c
  have hs_int : s ∈ interior unitCube3 := by
    rw [interior_unitCube3]; intro i; have hti := ht i
    have hci : c i = 1 / 2 := by fin_cases i <;> simp [c]
    simp only [s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hci]
    exact ⟨by nlinarith [hti.1, hti.2], by nlinarith [hti.1, hti.2]⟩
  refine ⟨s, hs_int, ?_⟩
  rw [dist_comm, dist_eq_norm,
    show s - t = δ • (c - t) by dsimp [s]; rw [sub_smul, one_smul]; module,
    norm_smul, Real.norm_of_nonneg hδ0.le, ← dist_eq_norm, dist_comm]
  calc δ * dist t c ≤ (ε / (dist t c + 1)) * dist t c :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
    _ < (ε / (dist t c + 1)) * (dist t c + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε hden.ne'

/-- `unitSimplex3` is contained in `unitCube3`. -/
theorem unitSimplex3_subset_unitCube3 : unitSimplex3 ⊆ unitCube3 := fun t ht i ↦ by
  refine ⟨ht.1 i, ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    linarith [ht.1 0, ht.1 1, ht.1 2, ht.2]

/-- `unitSimplex3Interior` is contained in `interior unitCube3`. -/
theorem unitSimplex3Interior_subset_interior_unitCube3 :
    unitSimplex3Interior ⊆ interior unitCube3 := by
  rw [interior_unitCube3]
  intro t ht i
  refine ⟨ht.2 i, ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    linarith [ht.2 0, ht.2 1, ht.2 2, ht.1.2]

/-- Affine coordinate-permutation map `t ↦ (t l, t m, t n)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def permVec3 (l m n : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun t := vec3 (t l) (t m) (t n)
  linear :=
    { toFun := fun v ↦ vec3 (v l) (v m) (v n)
      map_add' := fun u v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
      map_smul' := fun r v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp }
  map_vadd' := fun t v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [vadd_eq_add, add_comm]

theorem permVec3_def (l m n : Fin 3) (t : EuclideanSpace ℝ (Fin 3)) :
    permVec3 l m n t = vec3 (t l) (t m) (t n) := rfl

@[simp, grind =]
theorem permVec3_apply (l m n : Fin 3) (t : EuclideanSpace ℝ (Fin 3)) (q : Fin 3) :
    permVec3 l m n t q = t (![l, m, n] q) := by fin_cases q <;> rfl

@[simp, grind =]
theorem permVec3_linear_coord (l m n : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) (q : Fin 3) :
    (permVec3 l m n).linear v q = v (![l, m, n] q) := by fin_cases q <;> rfl

/-- Coordinate permutation `permVec3 l m n` is continuous on `EuclideanSpace ℝ (Fin 3)`. -/
theorem permVec3_continuous (l m n : Fin 3) : Continuous (permVec3 l m n) := by
  have heq : (permVec3 l m n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      fun t ↦ (t l) • stdBasisVec 0 + (t m) • stdBasisVec 1 + (t n) • stdBasisVec 2 :=
    funext fun t ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [permVec3_def, stdBasisVec_apply]
  rw [heq]
  have hp : ∀ k : Fin 3, Continuous (fun t : EuclideanSpace ℝ (Fin 3) ↦ t k) :=
    fun k ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) k).continuous
  exact (((hp l).smul continuous_const).add ((hp m).smul continuous_const)).add
    ((hp n).smul continuous_const)

/-- For `(l, m, n) ∈ S3`, `permVec3 l m n` maps `unitSimplex3` into itself. -/
theorem permVec3_mapsTo_unitSimplex3 {l m n : Fin 3} (hS : (l, m, n) ∈ S3) :
    MapsTo (permVec3 l m n) unitSimplex3 unitSimplex3 := by
  rw [mem_S3_iff] at hS
  intro t ht
  refine ⟨fun q ↦ ?_, ?_⟩
  · rw [permVec3_apply]; exact ht.1 _
  · simp only [permVec3_def, vec3_apply_0, vec3_apply_1, vec3_apply_2]
    rw [← sum_fin3_eq_of_distinct (fun q ↦ t q) hS.1 hS.2.1 hS.2.2, Fin.sum_univ_three]
    exact ht.2

/-- For `(l, m, n) ∈ S3`, `permVec3 l m n` maps `unitSimplex3Interior` into itself. -/
theorem permVec3_mapsTo_unitSimplex3Interior {l m n : Fin 3} (hS : (l, m, n) ∈ S3) :
    MapsTo (permVec3 l m n) unitSimplex3Interior unitSimplex3Interior := fun _ ht ↦
  ⟨permVec3_mapsTo_unitSimplex3 hS ht.1, fun q ↦ by rw [permVec3_apply]; exact ht.2 _⟩

/-- Canonical domain containing `unitSimplex3` with `unitSimplex3Interior` in its interior on
which `rsdConstSum ψ₀ χ₀` is guaranteed to belong to `C^1` for any `IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁`. -/
noncomputable def rsdConstSumDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  unitSimplex3 ∪
    ⋂ p ∈ S3Plus, (permVec3 p.1 p.2.1 p.2.2) ⁻¹' (interior Ω ∩ interior unitCube3)

private lemma rsdConstSumDomain_sub_unitCube3 (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    rsdConstSumDomain Ω ⊆ unitCube3 := by
  rintro t (ht | ht)
  · exact unitSimplex3_subset_unitCube3 ht
  · have hp := Set.mem_iInter₂.mp ht (0, 1, 2) (by decide)
    have hcube : permVec3 0 1 2 t = t := PiLp.ext fun q ↦ by fin_cases q <;> rfl
    rw [Set.mem_preimage, hcube] at hp
    exact interior_subset hp.2

private lemma interior_rsdConstSumDomain {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hint : unitSimplex3Interior ⊆ interior Ω) :
    interior (rsdConstSumDomain Ω) =
      ⋂ p ∈ S3Plus, (permVec3 p.1 p.2.1 p.2.2) ⁻¹' (interior Ω ∩ interior unitCube3) := by
  let U := ⋂ p ∈ S3Plus, (permVec3 p.1 p.2.1 p.2.2) ⁻¹' (interior Ω ∩ interior unitCube3)
  have hU_open : IsOpen U := S3Plus.finite_toSet.isOpen_biInter fun p _ ↦
    (isOpen_interior.inter isOpen_interior).preimage (permVec3_continuous p.1 p.2.1 p.2.2)
  have hU_sub : unitSimplex3Interior ⊆ U := fun t ht ↦ Set.mem_iInter₂.mpr fun p hp ↦ by
    have hp_int := permVec3_mapsTo_unitSimplex3Interior (S3Plus_subset_S3 hp) ht
    exact ⟨hint hp_int, unitSimplex3Interior_subset_interior_unitCube3 hp_int⟩
  refine Subset.antisymm (fun t ht ↦ ?_) (interior_maximal Set.subset_union_right hU_open)
  have ht_cube : t ∈ interior unitCube3 := interior_mono (rsdConstSumDomain_sub_unitCube3 Ω) ht
  rcases interior_subset ht with htS | htU
  · rw [interior_unitCube3] at ht_cube; exact hU_sub ⟨htS, fun i ↦ (ht_cube i).1⟩
  · exact htU

private lemma rsdConstSumDomain_dense {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hint : unitSimplex3Interior ⊆ interior Ω) :
    rsdConstSumDomain Ω ⊆ closure (interior (rsdConstSumDomain Ω)) := by
  rw [interior_rsdConstSumDomain hint]
  let U := ⋂ p ∈ S3Plus, (permVec3 p.1 p.2.1 p.2.2) ⁻¹' (interior Ω ∩ interior unitCube3)
  have hU_sub : unitSimplex3Interior ⊆ U := fun t ht ↦ Set.mem_iInter₂.mpr fun p hp ↦ by
    have hp_int := permVec3_mapsTo_unitSimplex3Interior (S3Plus_subset_S3 hp) ht
    exact ⟨hint hp_int, unitSimplex3Interior_subset_interior_unitCube3 hp_int⟩
  rintro t (htS | htU)
  · exact closure_mono hU_sub (unitSimplex3_subset_closure_interior htS)
  · exact subset_closure htU

/-- `rsdConstSumDomain Ω` contains `unitSimplex3`. -/
theorem unitSimplex3_subset_rsdConstSumDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    unitSimplex3 ⊆ rsdConstSumDomain Ω := Set.subset_union_left

/-- Whenever `unitSimplex3Interior ⊆ interior Ω`, `unitSimplex3Interior` is contained in
`interior (rsdConstSumDomain Ω)`. -/
theorem unitSimplex3Interior_subset_interior_rsdConstSumDomain
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hint : unitSimplex3Interior ⊆ interior Ω) :
    unitSimplex3Interior ⊆ interior (rsdConstSumDomain Ω) := by
  rw [interior_rsdConstSumDomain hint]
  intro t ht
  exact Set.mem_iInter₂.mpr fun p hp ↦
    ⟨hint (permVec3_mapsTo_unitSimplex3Interior (S3Plus_subset_S3 hp) ht),
     unitSimplex3Interior_subset_interior_unitCube3
       (permVec3_mapsTo_unitSimplex3Interior (S3Plus_subset_S3 hp) ht)⟩

/-- Explicit chain-rule formula for the `k`-th partial derivative of `rsdConstSum ψ₀ χ₀`. -/
noncomputable def rsdConstSumPartial (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ψ₀ : ℝ → ℝ) (χ₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (k : Fin 3) (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  extDerivReal (Set.Icc 0 1) ψ₀ (t k) +
    sum_s3Plus (fun l m n ↦ ∑ q : Fin 3,
      if ![l, m, n] q = k then extPartialDeriv Ω χ₀ q (vec3 (t l) (t m) (t n)) else 0)

private lemma rsdConstSum_c1_and_partial {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) :
    IsC1On (rsdConstSumDomain Ω) (rsdConstSum ψ₀ χ₀) ∧
      ∀ k : Fin 3, ∀ t ∈ rsdConstSumDomain Ω,
        extPartialDeriv (rsdConstSumDomain Ω) (rsdConstSum ψ₀ χ₀) k t =
          rsdConstSumPartial Ω ψ₀ χ₀ k t := by
  have hdense := rsdConstSumDomain_dense hrule.unitSimplex3Interior_subset_interior
  have hsub_cube := rsdConstSumDomain_sub_unitCube3 Ω
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  have hproj_c1 : ∀ i : Fin 3, IsC1On (rsdConstSumDomain Ω) (pr i) :=
    fun i ↦ IsC1On.of_contDiff hdense (pr i).contDiff
  have hψ_term : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      IsC1On (rsdConstSumDomain Ω) (ψ₀ ∘ pr i) := fun i _ ↦
    hrule.isAdmissibleShapePair.isC1OnReal_left.comp_isC1On_of_convex (convex_Icc 0 1)
      (hproj_c1 i) fun t ht ↦ hsub_cube ht i
  have hχ_map : ∀ p ∈ S3Plus, MapsTo (permVec3 p.1 p.2.1 p.2.2) (rsdConstSumDomain Ω) Ω := by
    intro p hp t ht
    rcases ht with htS | htU
    · exact hrule.unitSimplex3_subset (permVec3_mapsTo_unitSimplex3 (S3Plus_subset_S3 hp) htS)
    · exact interior_subset (Set.mem_iInter₂.mp htU p hp).1
  have hχ_int : ∀ p ∈ S3Plus, MapsTo (permVec3 p.1 p.2.1 p.2.2)
      (interior (rsdConstSumDomain Ω)) (interior Ω) := by
    intro p hp t ht
    rw [interior_rsdConstSumDomain hrule.unitSimplex3Interior_subset_interior] at ht
    exact (Set.mem_iInter₂.mp ht p hp).1
  have hχ_term : ∀ p ∈ S3Plus,
      IsC1On (rsdConstSumDomain Ω) (χ₀ ∘ permVec3 p.1 p.2.1 p.2.2) := fun p hp ↦
    hrule.isC1On_left.comp_affine hdense (permVec3 p.1 p.2.1 p.2.2) (hχ_map p hp) (hχ_int p hp)
  have heq : rsdConstSum ψ₀ χ₀ =
      (∑ i : Fin 3, ψ₀ ∘ pr i) + ∑ p ∈ S3Plus, χ₀ ∘ permVec3 p.1 p.2.1 p.2.2 := by
    ext t; simp [rsdConstSum_def, sum_s3Plus_def, permVec3_def, pr]
  refine ⟨heq ▸ (IsC1On.sum Finset.univ hdense _ hψ_term).add
      (IsC1On.sum S3Plus hdense _ hχ_term), fun k t htD ↦ ?_⟩
  rw [heq, extPartialDeriv_add (IsC1On.sum Finset.univ hdense _ hψ_term)
      (IsC1On.sum S3Plus hdense _ hχ_term) k htD,
    ← c1FDeriv_single _ _ t k, c1FDeriv_sum Finset.univ hdense _ hψ_term htD,
    ← c1FDeriv_single _ _ t k, c1FDeriv_sum S3Plus hdense _ hχ_term htD]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  have h1 : (∑ i : Fin 3, c1FDeriv (rsdConstSumDomain Ω) (ψ₀ ∘ pr i) t
      (EuclideanSpace.single k 1)) = extDerivReal (Set.Icc 0 1) ψ₀ (t k) := by
    have hi : ∀ i : Fin 3, c1FDeriv (rsdConstSumDomain Ω) (ψ₀ ∘ pr i) t
          (EuclideanSpace.single k 1) =
        if i = k then extDerivReal (Set.Icc 0 1) ψ₀ (t k) else 0 := fun i ↦ by
      rw [c1FDeriv_single, extPartialDeriv_comp_isC1On_of_convex (convex_Icc 0 1)
        hrule.isAdmissibleShapePair.isC1OnReal_left (hproj_c1 i) (fun s hs ↦ hsub_cube hs i) k htD]
      have hep : extPartialDeriv (rsdConstSumDomain Ω) (pr i) k t = if i = k then 1 else 0 := by
        rw [← c1FDeriv_single, c1FDeriv_eq_fderiv_of_contDiff hdense (pr i).contDiff htD,
          (pr i).hasFDerivAt.fderiv]
        fin_cases i <;> fin_cases k <;> simp [pr]
      rw [hep]; split_ifs with hik <;> [subst hik; skip] <;> simp [pr]
    rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ k) h]
  have h2 : (∑ p ∈ S3Plus, c1FDeriv (rsdConstSumDomain Ω)
        (χ₀ ∘ permVec3 p.1 p.2.1 p.2.2) t (EuclideanSpace.single k 1)) =
      sum_s3Plus (fun l m n ↦ ∑ q : Fin 3,
        if ![l, m, n] q = k then extPartialDeriv Ω χ₀ q (vec3 (t l) (t m) (t n)) else 0) := by
    rw [sum_s3Plus_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [c1FDeriv_single, extPartialDeriv_comp_affine hrule.isC1On_left hdense
      (permVec3 p.1 p.2.1 p.2.2) (hχ_map p hp) (hχ_int p hp) k htD]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [permVec3_linear_coord, permVec3_def, PiLp.single_apply]
    split_ifs <;> simp
  rw [h1, h2, rsdConstSumPartial]

/-- Regularity of `rsdConstSum`: under `IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁`, `rsdConstSum ψ₀ χ₀` belongs to
$C^1(\mathrm{rsdConstSumDomain}\,\Omega)$. -/
theorem IsRsdRuleOn.rsdConstSum_isC1On {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) :
    IsC1On (rsdConstSumDomain Ω) (rsdConstSum ψ₀ χ₀) :=
  (rsdConstSum_c1_and_partial hrule).1

/-- On `unitSimplex3`, `extPartialDeriv (rsdConstSumDomain Ω) (rsdConstSum ψ₀ χ₀) k t` agrees
with the explicit formula `rsdConstSumPartial Ω ψ₀ χ₀ k t`. -/
theorem IsRsdRuleOn.extPartialDeriv_rsdConstSum {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (k : Fin 3)
    {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ unitSimplex3) :
    extPartialDeriv (rsdConstSumDomain Ω) (rsdConstSum ψ₀ χ₀) k t =
      rsdConstSumPartial Ω ψ₀ χ₀ k t :=
  (rsdConstSum_c1_and_partial hrule).2 k t (unitSimplex3_subset_rsdConstSumDomain Ω ht)

/-- Differential characterization of the range shift property on `rsdConstSumDomain Ω`:
an RSD rule `[ψ₀, ψ₁, χ₀, χ₁]` has range shift property iff `ψ₀, ψ₀', χ₀` satisfy the boundary
and swap symmetries and all three partial derivatives of `rsdConstSum ψ₀ χ₀` coincide on
`unitSimplex3`. -/
theorem hasRangeShift_iff_partialDeriv_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) :
    HasRangeShift ψ₀ ψ₁ χ₀ χ₁ ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₀ t + ψ₀ (1 - t) = 1 ∧
        extDerivReal (Set.Icc 0 1) ψ₀ t = extDerivReal (Set.Icc 0 1) ψ₀ (1 - t)) ∧
      (∀ t ∈ unitSimplex3, χ₀ (vec3 (t 0) (t 1) (t 2)) = χ₀ (vec3 (t 1) (t 0) (t 2))) ∧
      (∀ t ∈ unitSimplex3,
        extPartialDeriv (rsdConstSumDomain Ω) (rsdConstSum ψ₀ χ₀) 0 t =
          extPartialDeriv (rsdConstSumDomain Ω) (rsdConstSum ψ₀ χ₀) 1 t ∧
        extPartialDeriv (rsdConstSumDomain Ω) (rsdConstSum ψ₀ χ₀) 1 t =
          extPartialDeriv (rsdConstSumDomain Ω) (rsdConstSum ψ₀ χ₀) 2 t) := by
  rw [hasRangeShift_iff_symm_and_sum hrule]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hsubD := unitSimplex3_subset_rsdConstSumDomain Ω
  have hintD := unitSimplex3Interior_subset_interior_rsdConstSumDomain
    hrule.unitSimplex3Interior_subset_interior
  have hc1 := hrule.rsdConstSum_isC1On
  let T := stdPlanarTriangle
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := rsdConstSum ψ₀ χ₀
  have hmap : MapsTo (baryTriple T) T.closedSimplex (rsdConstSumDomain Ω) :=
    fun _ hx ↦ hsubD ((baryTriple_mem_unitSimplex3_iff T _).mpr hx)
  have hmap_int : MapsTo (baryTriple T) (interior T.closedSimplex)
      (interior (rsdConstSumDomain Ω)) :=
    fun _ hx ↦ hintD ((baryTriple_mem_unitSimplex3Interior_iff T _).mpr (T.openSimplex_def ▸ hx))
  have hc1_comp : IsC1On T.closedSimplex (φ ∘ baryTriple T) :=
    hc1.comp_affine (closedSimplex_subset_closure_interior T) (baryTriple T) hmap hmap_int
  constructor
  · intro hsum t ht
    obtain ⟨x, hx, rfl⟩ := baryTriple_surjective_unitSimplex T t
      ((mem_unitSimplex_iff_unitSimplex3 t).mpr ht)
    rw [← c1FDeriv_comp_baryTriple_eq_zero_iff hsubD hintD hc1 T hx]
    have hconst : EqOn (φ ∘ baryTriple T) (fun _ ↦ (1 : ℝ)) T.closedSimplex := fun y hy ↦
      hsum _ ((baryTriple_mem_unitSimplex3_iff T y).mpr hy)
    rw [c1FDeriv_congr hconst x, c1FDeriv_const (closedSimplex_subset_closure_interior T) 1 hx]
  · intro hpd t ht
    obtain ⟨x, hx, rfl⟩ := baryTriple_surjective_unitSimplex T t
      ((mem_unitSimplex_iff_unitSimplex3 t).mpr ht)
    have hp0 : T.points 0 ∈ T.closedSimplex := point_mem_closedSimplex T 0
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (1 - s) • T.points 0 + s • x
    have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ T.closedSimplex := fun s hs ↦
      T.convex_closedSimplex hp0 hx (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have hγ_eq : γ = fun s ↦ T.points 0 + s • (x - T.points 0) := funext fun s ↦ by
      dsimp [γ]; module
    have hγ_d : ∀ s : ℝ, HasDerivAt γ (x - T.points 0) s := fun s ↦ by
      rw [hγ_eq]
      simpa using ((hasDerivAt_id s).smul_const (x - T.points 0)).const_add (T.points 0)
    have hderiv0 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt ((φ ∘ baryTriple T) ∘ γ) 0 (Set.Icc 0 1) s := fun s hs ↦ by
      have hc := (hasFDerivWithinAt_c1FDeriv_of_convex T.convex_closedSimplex hc1_comp
        (hγ_mem s hs)).comp_hasDerivWithinAt s (hγ_d s).hasDerivWithinAt hγ_mem
      have hcz : c1FDeriv T.closedSimplex (φ ∘ baryTriple T) (γ s) = 0 :=
        (c1FDeriv_comp_baryTriple_eq_zero_iff hsubD hintD hc1 T (hγ_mem s hs)).mpr
          (hpd _ ((baryTriple_mem_unitSimplex3_iff T _).mpr (hγ_mem s hs)))
      simpa [hcz] using hc
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      hderiv0 (fun _ _ ↦ by rw [norm_zero]) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
    dsimp only [Function.comp_apply] at hmvt
    have hγ1 : γ 1 = x := by simp [γ]
    have hγ0 : γ 0 = T.points 0 := by simp [γ]
    rw [hγ1, hγ0] at hmvt
    have hb0 : baryTriple T (T.points 0) = vec3 1 0 0 :=
      PiLp.ext fun q ↦ by fin_cases q <;> simp [baryTriple_apply]
    have he1 : vec3 (1 : ℝ) 0 0 ∈ unitSimplex3Edge 1 :=
      ⟨⟨fun q ↦ by fin_cases q <;> simp, by norm_num⟩, rfl⟩
    have he0a : vec3 (0 : ℝ) 0 1 ∈ unitSimplex3Edge 0 :=
      ⟨⟨fun q ↦ by fin_cases q <;> simp, by norm_num⟩, rfl⟩
    have he0b : vec3 (0 : ℝ) 1 0 ∈ unitSimplex3Edge 0 :=
      ⟨⟨fun q ↦ by fin_cases q <;> simp, by norm_num⟩, rfl⟩
    have hφ0 : (φ ∘ baryTriple T) (T.points 0) = 1 := by
      change rsdConstSum ψ₀ χ₀ (baryTriple T (T.points 0)) = 1
      rw [hb0, rsdConstSum_def, Fin.sum_univ_three, sum_s3Plus_eq]
      simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2,
        hrule.isAdmissibleShapePair.left_one, hrule.isAdmissibleShapePair.left_zero,
        (hrule.eq_zero_edge he1).1, (hrule.eq_zero_edge he0a).1, (hrule.eq_zero_edge he0b).1]
      norm_num
    exact hmvt.trans hφ0

/-- Differential characterization of `HasRangeShift` using any $C^1(\Omega_S)$ ambient
domain `ΩS` containing `unitSimplex3` with `unitSimplex3Interior ⊆ interior ΩS`. -/
theorem hasRangeShift_iff_partialDeriv_eq_of_isC1On
    {Ω ΩS : Set (EuclideanSpace ℝ (Fin 3))} {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁)
    (hsubS : unitSimplex3 ⊆ ΩS) (hintS : unitSimplex3Interior ⊆ interior ΩS)
    (hcS : IsC1On ΩS (rsdConstSum ψ₀ χ₀)) :
    HasRangeShift ψ₀ ψ₁ χ₀ χ₁ ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₀ t + ψ₀ (1 - t) = 1 ∧
        extDerivReal (Set.Icc 0 1) ψ₀ t = extDerivReal (Set.Icc 0 1) ψ₀ (1 - t)) ∧
      (∀ t ∈ unitSimplex3, χ₀ (vec3 (t 0) (t 1) (t 2)) = χ₀ (vec3 (t 1) (t 0) (t 2))) ∧
      (∀ t ∈ unitSimplex3,
        extPartialDeriv ΩS (rsdConstSum ψ₀ χ₀) 0 t =
          extPartialDeriv ΩS (rsdConstSum ψ₀ χ₀) 1 t ∧
        extPartialDeriv ΩS (rsdConstSum ψ₀ χ₀) 1 t =
          extPartialDeriv ΩS (rsdConstSum ψ₀ χ₀) 2 t) := by
  rw [hasRangeShift_iff_partialDeriv_eq hrule]
  have heq : ∀ m : Fin 3, ∀ t ∈ unitSimplex3,
      extPartialDeriv ΩS (rsdConstSum ψ₀ χ₀) m t =
        extPartialDeriv (rsdConstSumDomain Ω) (rsdConstSum ψ₀ χ₀) m t := fun m t ht ↦
    extPartialDeriv_unitSimplex3_eq hsubS hintS hcS (unitSimplex3_subset_rsdConstSumDomain Ω)
      (unitSimplex3Interior_subset_interior_rsdConstSumDomain
        hrule.unitSimplex3Interior_subset_interior)
      hrule.rsdConstSum_isC1On m ht
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t ht ↦ ?_
  rw [heq 0 t ht, heq 1 t ht, heq 2 t ht]

/-- Explicit partial-derivative characterization of `HasRangeShift` via `rsdConstSumPartial`. -/
theorem hasRangeShift_iff_rsdConstSumPartial_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) :
    HasRangeShift ψ₀ ψ₁ χ₀ χ₁ ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ψ₀ t + ψ₀ (1 - t) = 1 ∧
        extDerivReal (Set.Icc 0 1) ψ₀ t = extDerivReal (Set.Icc 0 1) ψ₀ (1 - t)) ∧
      (∀ t ∈ unitSimplex3, χ₀ (vec3 (t 0) (t 1) (t 2)) = χ₀ (vec3 (t 1) (t 0) (t 2))) ∧
      (∀ t ∈ unitSimplex3,
        rsdConstSumPartial Ω ψ₀ χ₀ 0 t = rsdConstSumPartial Ω ψ₀ χ₀ 1 t ∧
        rsdConstSumPartial Ω ψ₀ χ₀ 1 t = rsdConstSumPartial Ω ψ₀ χ₀ 2 t) := by
  rw [hasRangeShift_iff_partialDeriv_eq hrule]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t ht ↦ ?_
  rw [hrule.extPartialDeriv_rsdConstSum 0 ht, hrule.extPartialDeriv_rsdConstSum 1 ht,
    hrule.extPartialDeriv_rsdConstSum 2 ht]

private lemma hasDerivAt_PhiShape_add (a : ℝ) :
    HasDerivAt (fun r : ℝ ↦ PhiShape (a + r)) (30 * a ^ 2 * (1 - a) ^ 2) 0 := by
  have hq : (fun r : ℝ ↦ PhiShape (a + r)) =
      fun r ↦ (a + r) ^ 3 * (10 - 15 * (a + r) + 6 * (a + r) ^ 2) :=
    funext fun r ↦ by simp [PhiShape_def]
  rw [hq]
  have hl := (hasDerivAt_id (0 : ℝ)).const_add a
  exact ((hl.pow 3).mul (((hasDerivAt_const 0 10).sub (hl.const_mul 15)).add
    ((hl.pow 2).const_mul 6))).congr_deriv (by norm_num; ring)

private lemma hasDerivAt_rsdConstSum_ex315a_line (a b c : ℝ) :
    HasDerivAt (fun r : ℝ ↦ PhiShape (a + r) + PhiShape b + PhiShape c +
        30 * ((a + r) ^ 2 * b ^ 2 * c + b ^ 2 * c ^ 2 * (a + r) + c ^ 2 * (a + r) ^ 2 * b))
      (30 * a ^ 2 * (1 - a) ^ 2 +
        30 * (2 * a * b ^ 2 * c + b ^ 2 * c ^ 2 + 2 * a * b * c ^ 2)) 0 := by
  have hl := (hasDerivAt_id (0 : ℝ)).const_add a
  have hd1 := ((hasDerivAt_PhiShape_add a).add_const (PhiShape b)).add_const (PhiShape c)
  have hd2 := (((((hl.pow 2).mul_const (b ^ 2)).mul_const c).add
    (hl.const_mul (b ^ 2 * c ^ 2))).add
    (((hl.pow 2).const_mul (c ^ 2)).mul_const b)).const_mul 30
  exact (hd1.add hd2).congr_deriv (by norm_num; ring)

/-- Explicit partial derivative of `rsdConstSum PhiShape chiEx315a₀` on `unitSimplex3`. -/
theorem extPartialDeriv_rsdConstSum_ex315a (k : Fin 3) {t : EuclideanSpace ℝ (Fin 3)}
    (ht : t ∈ unitSimplex3) :
    extPartialDeriv Set.univ (rsdConstSum PhiShape chiEx315a₀) k t =
      30 * (t 0 ^ 2 * t 1 ^ 2 + t 0 ^ 2 * t 2 ^ 2 + t 1 ^ 2 * t 2 ^ 2 +
        2 * t 0 * t 1 * t 2) := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  have heq : rsdConstSum PhiShape chiEx315a₀ = fun s ↦
      PhiShape (p 0 s) + PhiShape (p 1 s) + PhiShape (p 2 s) +
        30 * (p 0 s ^ 2 * p 1 s ^ 2 * p 2 s + p 1 s ^ 2 * p 2 s ^ 2 * p 0 s +
          p 2 s ^ 2 * p 0 s ^ 2 * p 1 s) := funext fun s ↦ by
    simp [rsdConstSum_def, Fin.sum_univ_three, sum_s3Plus_eq, chiEx315a₀_def, p, add_assoc]; ring
  have hPhi_cd : ∀ i : Fin 3, ContDiff ℝ 1 (fun s : EuclideanSpace ℝ (Fin 3) ↦ PhiShape (p i s)) :=
    fun i ↦ by
    have hpe : (fun s : EuclideanSpace ℝ (Fin 3) ↦ PhiShape (p i s)) =
        fun s ↦ (p i s) ^ 3 * (10 - 15 * p i s + 6 * (p i s) ^ 2) :=
      funext fun s ↦ by simp [PhiShape_def]
    rw [hpe]
    exact ((p i).contDiff.pow 3).mul
      ((contDiff_const.sub (contDiff_const.mul (p i).contDiff)).add
        (contDiff_const.mul ((p i).contDiff.pow 2)))
  have hsmooth : ContDiff ℝ 1 (rsdConstSum PhiShape chiEx315a₀) := by
    rw [heq]
    exact (((hPhi_cd 0).add (hPhi_cd 1)).add (hPhi_cd 2)).add <| contDiff_const.mul
      (((((p 0).contDiff.pow 2).mul ((p 1).contDiff.pow 2)).mul (p 2).contDiff).add
        ((((p 1).contDiff.pow 2).mul ((p 2).contDiff.pow 2)).mul (p 0).contDiff) |>.add
        ((((p 2).contDiff.pow 2).mul ((p 0).contDiff.pow 2)).mul (p 1).contDiff))
  have hdense_univ : (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      closure (interior Set.univ) := by
    rw [interior_univ, closure_univ]
  have hk_d : ∀ q : Fin 3,
      extPartialDeriv Set.univ (rsdConstSum PhiShape chiEx315a₀) q t =
        deriv (fun r : ℝ ↦
          rsdConstSum PhiShape chiEx315a₀ (t + EuclideanSpace.single q r)) 0 :=
    fun q ↦ ((IsC1On.of_contDiff hdense_univ hsmooth).hasDerivAt_extPartialDeriv q
      (x := t) (mem_interior_iff_mem_nhds.mpr Filter.univ_mem)).deriv.symm
  have hsum : t 2 = 1 - t 0 - t 1 := by linarith [ht.2]
  have h0 : extPartialDeriv Set.univ (rsdConstSum PhiShape chiEx315a₀) 0 t =
      30 * (t 0 ^ 2 * t 1 ^ 2 + t 0 ^ 2 * t 2 ^ 2 + t 1 ^ 2 * t 2 ^ 2 +
        2 * t 0 * t 1 * t 2) := by
    have hline : (fun r : ℝ ↦ rsdConstSum PhiShape chiEx315a₀ (t + EuclideanSpace.single 0 r)) =
        fun r ↦ PhiShape (t 0 + r) + PhiShape (t 1) + PhiShape (t 2) +
          30 * ((t 0 + r) ^ 2 * t 1 ^ 2 * t 2 + t 1 ^ 2 * t 2 ^ 2 * (t 0 + r) +
            t 2 ^ 2 * (t 0 + r) ^ 2 * t 1) := funext fun r ↦ by
      simp [rsdConstSum_def, Fin.sum_univ_three, sum_s3Plus_eq, chiEx315a₀_def]; ring
    rw [hk_d 0, hline, (hasDerivAt_rsdConstSum_ex315a_line (t 0) (t 1) (t 2)).deriv, hsum]; ring
  have h1 : extPartialDeriv Set.univ (rsdConstSum PhiShape chiEx315a₀) 1 t =
      30 * (t 0 ^ 2 * t 1 ^ 2 + t 0 ^ 2 * t 2 ^ 2 + t 1 ^ 2 * t 2 ^ 2 +
        2 * t 0 * t 1 * t 2) := by
    have hline : (fun r : ℝ ↦ rsdConstSum PhiShape chiEx315a₀ (t + EuclideanSpace.single 1 r)) =
        fun r ↦ PhiShape (t 1 + r) + PhiShape (t 2) + PhiShape (t 0) +
          30 * ((t 1 + r) ^ 2 * t 2 ^ 2 * t 0 + t 2 ^ 2 * t 0 ^ 2 * (t 1 + r) +
            t 0 ^ 2 * (t 1 + r) ^ 2 * t 2) := funext fun r ↦ by
      simp [rsdConstSum_def, Fin.sum_univ_three, sum_s3Plus_eq, chiEx315a₀_def]; ring
    rw [hk_d 1, hline, (hasDerivAt_rsdConstSum_ex315a_line (t 1) (t 2) (t 0)).deriv, hsum]; ring
  have h2 : extPartialDeriv Set.univ (rsdConstSum PhiShape chiEx315a₀) 2 t =
      30 * (t 0 ^ 2 * t 1 ^ 2 + t 0 ^ 2 * t 2 ^ 2 + t 1 ^ 2 * t 2 ^ 2 +
        2 * t 0 * t 1 * t 2) := by
    have hline : (fun r : ℝ ↦ rsdConstSum PhiShape chiEx315a₀ (t + EuclideanSpace.single 2 r)) =
        fun r ↦ PhiShape (t 2 + r) + PhiShape (t 0) + PhiShape (t 1) +
          30 * ((t 2 + r) ^ 2 * t 0 ^ 2 * t 1 + t 0 ^ 2 * t 1 ^ 2 * (t 2 + r) +
            t 1 ^ 2 * (t 2 + r) ^ 2 * t 0) := funext fun r ↦ by
      simp [rsdConstSum_def, Fin.sum_univ_three, sum_s3Plus_eq, chiEx315a₀_def]; ring
    rw [hk_d 2, hline, (hasDerivAt_rsdConstSum_ex315a_line (t 2) (t 0) (t 1)).deriv, hsum]; ring
  fin_cases k <;> [exact h0; exact h1; exact h2]

/-- Any RSD procedure with shape `PhiShape` and complementary shape `chiEx315a₀` has the range
shift property. -/
theorem hasRangeShift_of_ex315a_shape (ψ₁ : ℝ → ℝ) (χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    HasRangeShift PhiShape ψ₁ chiEx315a₀ χ₁ := by
  refine hasRangeShift_of_symm_and_sum (fun t _ ↦ ?_) (fun t ht ↦ ?_)
  · simp only [chiEx315a₀_def, vec3_apply_0, vec3_apply_1, vec3_apply_2]; ring
  · rw [rsdConstSum_def, Fin.sum_univ_three, sum_s3Plus_eq]
    simp only [PhiShape_def, chiEx315a₀_def, vec3_apply_0, vec3_apply_1, vec3_apply_2]
    have h2 : t 2 = 1 - t 0 - t 1 := by linarith [ht.2]
    rw [h2]; ring

/-- The quadratic-monomial RSD procedure `[PhiShape, ThetaShape, chiEx315a₀, chiEx315a₁]` has
the range shift property. -/
theorem hasRangeShift_ex315a : HasRangeShift PhiShape ThetaShape chiEx315a₀ chiEx315a₁ :=
  hasRangeShift_of_ex315a_shape ThetaShape chiEx315a₁

/-- The asymmetric-monomial RSD procedure `[PhiShape, PhiShape, chiEx315b₀, chiEx315b₁]` has
the range shift property. -/
theorem hasRangeShift_ex315b : HasRangeShift PhiShape PhiShape chiEx315b₀ chiEx315b₁ := by
  have heq : chiEx315b₀ = chiEx315a₀ := by ext t; simp [chiEx315b₀_def, chiEx315a₀_def]
  rw [heq]
  exact hasRangeShift_of_ex315a_shape PhiShape chiEx315b₁

end DerivativeCharacterization47

end Papers.arxiv_2308_15201
