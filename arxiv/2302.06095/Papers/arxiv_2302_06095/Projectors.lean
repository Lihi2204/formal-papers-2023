module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v1), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06095.GaugeSlice
public import Papers.arxiv_2302_06095.OrbitCurvature
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Projector Algebra, Horizontal Metric Orthogonality, and Adapted Metric Identities

This module establishes the coordinate smoothness (`ContDiffOn`) on `fullDomain S`, the Appendix A
projector and differentiated horizontal-metric identities, the Section 2 adapted-metric
pseudoinverse and Schur-complement determinant factorization, and the Section 3 nonholonomic
horizontal-lift metric orthogonality of `arXiv:2302.06095v1`, proved under standard Lean axioms.

## Main declarations

- **Regularity (`ContDiffOn`)**: `contDiffOn_metricFull_entry`, `contDiffOn_metricFullInv_entry`,
  `contDiffOn_killingFull_entry`, `contDiffOn_orbitMetricP_entry`, `contDiffOn_orbitMetricV_entry`,
  `contDiffOn_orbitMetric_entry`, `contDiffOn_orbitMetricInv_entry`, `contDiffOn_chiGrad`,
  `contDiffOn_fpMatrix_entry`, `contDiffOn_fpMatrixInv_entry`, `contDiffOn_lambdaMat`,
  `contDiffOn_lambdaFull`, `contDiffOn_projN_entry`, `contDiffOn_horizMetric_entry`,
  `contDiffOn_horizMetricInv_entry`, `contDiffOn_mechConn`, `contDiffOn_mechCurv`,
  `contDiffOn_logDetOrbit`, `contDiffOn_sigmaDeriv`, `contDiffOn_horizChristoffelLower`,
  `contDiffOn_horizChristoffel`.
- **Constraint and Faddeev–Popov identities**: `sum_lambdaMat_mul_killingP`,
  `sum_chiGrad_mul_projN_P`, `sum_lambdaMat_mul_projN_P`, `sum_lambdaFull_mul_projN`,
  `sum_lambdaFull_mul_killingFull`, `isUnit_chiChiTranspose`, `sum_chiGrad_mul_projPPerpP`.
- **Projector identities (Appendix A)**: `projPi_mul_killingFull`, `projPi_mul_projPi`,
  `projN_mul_killingFull`, `projN_mul_projN`, `projN_lower_mul_projN_upper_eq_zero`,
  `projN_mul_projPi`, `projPi_mul_projN`, `projN_mul_projPPerp`, `projPPerp_mul_projN`,
  `projPPerp_mul_projPPerp`.
- **Horizontal metric, pseudoinverse, and differentiated identities**:
  `horizMetric_eq_metricFull_mul_projPi`,
  `horizMetric_eq_transpose_projPi_mul_metricFull_mul_projPi`,
  `killingFull_mul_horizMetric`, `horizMetric_mul_killingFull`, `projN_mul_horizMetricInv`,
  `horizMetricInv_mul_transpose_projN`, `sum_projN_mul_horizMetricInv`,
  `sum_horizMetricInv_mul_projN`, `horizMetricInv_mul_horizMetric`,
  `horizMetric_mul_horizMetricInv`, `horizMetricInv_mul_lambdaFull_eq_zero`,
  `pderiv_killingFull_mul_horizMetric`, `pderiv_killingFull_mul_horizMetric_caseA`,
  `pderiv_killingFull_mul_horizMetric_caseB`, `pderiv_killingFull_mul_horizMetric_caseC`,
  `pderiv_killingFull_mul_horizMetric_caseD`.
- **Adapted and nonholonomic bundle metrics (Sections 2 and 3)**:
  `adaptedMetricPseudoInv_mul_adaptedMetric`, `horizSchurMatrix`, `det_adaptedMetric`,
  `nonholonomicMetric`, `nonholonomicMetricPseudoInv`,
  `nonholonomicMetricPseudoInv_mul_nonholonomicMetric`.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v1`):
  Section 2 (lines 354–385), Section 3 (lines 512–586, 936), Appendix A (lines 1488–1576).

## Formalization notes

- `main.tex` line 318 (`metric2c` bottom-left block) omits $(P_\perp)^C_B$, violating symmetry and
  line 357 (`O3Errata.lean`); `adaptedMetric` uses the symmetrized block matching line 316.
- `main.tex` line 1574 carries an index typo `,n` for `,D` on the final term of relation `(C)`
  (disproved in `O3Errata.lean`; repaired in `pderiv_killingFull_mul_horizMetric_caseC`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix
open Filter Matrix Topology

section Projectors

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ}

/-! ### Private sum-manipulation and regularity helpers -/

private theorem sum_comm3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private theorem sum_comm4 {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] (f : ι₁ → ι₂ → ι₃ → ι₄ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d :=
  (Finset.sum_congr rfl fun _ _ ↦ sum_comm3 _).trans Finset.sum_comm

private lemma contDiffOn_comp_coordP (S : GaugeSlice I_G G nP nV nG) {m : WithTop ℕ∞}
    {φ : (Fin nP → ℝ) → ℝ} (hφ : ContDiffOn ℝ m φ S.domain) :
    ContDiffOn ℝ m (fun x ↦ φ (coordP x)) (fullDomain S) :=
  hφ.comp contDiff_coordP.contDiffOn fun _ hx ↦ (mem_fullDomain S _).mp hx

private lemma contDiffOn_pderiv_of_three (S : GaugeSlice I_G G nP nV nG)
    {φ : CoordSpace nP nV → ℝ} (hφ : ContDiffOn ℝ 3 φ (fullDomain S)) (I : Idx nP nV) :
    ContDiffOn ℝ 2 (pderiv I φ) (fullDomain S) :=
  contDiffOn_pderiv (isOpen_fullDomain S)
    (show ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) φ (fullDomain S) from hφ) I

private lemma diffAt_of_three (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) {φ : CoordSpace nP nV → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (fullDomain S)) : DifferentiableAt ℝ φ x :=
  differentiableAt_of_contDiffOn (isOpen_fullDomain S) (by norm_num) hφ hx

private lemma sum_orbitMetricInv_mul_orbitMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α β : Fin nG) :
    ∑ γ, orbitMetricInv S x α γ * orbitMetric S x γ β = if α = β then 1 else 0 := by
  have h := congrFun (congrFun (orbitMetricInv_mul_orbitMetric S ((mem_fullDomain S x).mp hx)) α) β
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma sum_orbitMetric_mul_orbitMetricInv (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α β : Fin nG) :
    ∑ γ, orbitMetric S x α γ * orbitMetricInv S x γ β = if α = β then 1 else 0 := by
  have h := congrFun (congrFun (orbitMetric_mul_orbitMetricInv S ((mem_fullDomain S x).mp hx)) α) β
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma sum_metricFullInv_mul_metricFull (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (I J : Idx nP nV) :
    ∑ K, metricFullInv S x I K * metricFull S x K J = if I = J then 1 else 0 := by
  have h := congrFun (congrFun (metricFullInv_mul_metricFull S ((mem_fullDomain S x).mp hx)) I) J
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma sum_metricFull_mul_metricFullInv (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (I J : Idx nP nV) :
    ∑ K, metricFull S x I K * metricFullInv S x K J = if I = J then 1 else 0 := by
  have h := congrFun (congrFun (metricFull_mul_metricFullInv S ((mem_fullDomain S x).mp hx)) I) J
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma sum_fpMatrixInv_mul_fpMatrix (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α β : Fin nG) :
    ∑ γ, fpMatrixInv S x α γ * fpMatrix S x γ β = if α = β then 1 else 0 := by
  have h := congrFun (congrFun (fpMatrixInv_mul_fpMatrix S ((mem_fullDomain S x).mp hx)) α) β
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma sum_fpMatrix_mul_fpMatrixInv (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (α β : Fin nG) :
    ∑ γ, fpMatrix S x α γ * fpMatrixInv S x γ β = if α = β then 1 else 0 := by
  have h := congrFun (congrFun (fpMatrix_mul_fpMatrixInv S ((mem_fullDomain S x).mp hx)) α) β
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-! ### 1. Regularity (`ContDiffOn`) of derived objects on `fullDomain S` -/

/-- $C^3$ regularity of every entry of `metricFull` on `fullDomain S`. -/
theorem contDiffOn_metricFull_entry (S : GaugeSlice I_G G nP nV nG) (I J : Idx nP nV) :
    ContDiffOn ℝ 3 (fun x ↦ metricFull S x I J) (fullDomain S) := by
  cases I with
  | inl A =>
    cases J with
    | inl B => simpa using contDiffOn_comp_coordP S (S.contDiffOn_metricP A B)
    | inr b => simpa using contDiffOn_const
  | inr a =>
    cases J with
    | inl B => simpa using contDiffOn_const
    | inr b => simpa using contDiffOn_const

/-- $C^3$ regularity of every entry of `metricFullInv` on `fullDomain S`. -/
theorem contDiffOn_metricFullInv_entry (S : GaugeSlice I_G G nP nV nG) (I J : Idx nP nV) :
    ContDiffOn ℝ 3 (fun x ↦ metricFullInv S x I J) (fullDomain S) := by
  cases I with
  | inl A =>
    cases J with
    | inl B =>
      have hinv := contDiffOn_matrix_inv_entry
        (M := fun x : CoordSpace nP nV ↦ S.metricP (coordP x))
        (fun C D ↦ contDiffOn_comp_coordP S (S.contDiffOn_metricP C D))
        (fun x hx ↦ (S.posDef_metricP (coordP x) ((mem_fullDomain S x).mp hx)).isUnit) A B
      simpa using hinv
    | inr b => simpa using contDiffOn_const
  | inr a =>
    cases J with
    | inl B => simpa using contDiffOn_const
    | inr b => simpa using contDiffOn_const

/-- $C^3$ regularity of every component of `killingFull` on `fullDomain S`. -/
theorem contDiffOn_killingFull_entry (S : GaugeSlice I_G G nP nV nG)
    (μ : Fin nG) (I : Idx nP nV) :
    ContDiffOn ℝ 3 (fun x ↦ killingFull S μ x I) (fullDomain S) := by
  cases I with
  | inl A => simpa using contDiffOn_comp_coordP S (S.contDiffOn_killingP μ A)
  | inr a =>
    have heq : (fun x ↦ killingFull S μ x (Sum.inr a)) =
        (fun f ↦ killingV S μ f a) ∘ coordV := by ext x; rw [Function.comp_apply, killingFull_inr]
    rw [heq]; exact ((contDiff_killingV S μ a).comp contDiff_coordV).contDiffOn

/-- $C^3$ regularity of every entry of `orbitMetricP` on `fullDomain S`. -/
theorem contDiffOn_orbitMetricP_entry (S : GaugeSlice I_G G nP nV nG) (μ ν : Fin nG) :
    ContDiffOn ℝ 3 (fun x ↦ orbitMetricP S x μ ν) (fullDomain S) := by
  have heq : (fun x ↦ orbitMetricP S x μ ν) = fun x ↦
      ∑ A, ∑ B, S.killingP μ (coordP x) A * S.metricP (coordP x) A B *
        S.killingP ν (coordP x) B := by ext x; simp
  rw [heq]
  exact ContDiffOn.sum fun A _ ↦ ContDiffOn.sum fun B _ ↦
    ((contDiffOn_comp_coordP S (S.contDiffOn_killingP μ A)).mul
      (contDiffOn_comp_coordP S (S.contDiffOn_metricP A B))).mul
      (contDiffOn_comp_coordP S (S.contDiffOn_killingP ν B))

/-- $C^3$ regularity of every entry of `orbitMetricV` on `fullDomain S`. -/
theorem contDiffOn_orbitMetricV_entry (S : GaugeSlice I_G G nP nV nG) (μ ν : Fin nG) :
    ContDiffOn ℝ 3 (fun x ↦ orbitMetricV S x μ ν) (fullDomain S) := by
  have heq : (fun x ↦ orbitMetricV S x μ ν) = fun x ↦
      ∑ a, ∑ b, killingFull S μ x (Sum.inr a) * S.metricV a b *
        killingFull S ν x (Sum.inr b) := by ext x; simp
  rw [heq]
  exact ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦
    ((contDiffOn_killingFull_entry S μ (Sum.inr a)).mul contDiffOn_const).mul
      (contDiffOn_killingFull_entry S ν (Sum.inr b))

/-- $C^3$ regularity of every entry of `orbitMetric` on `fullDomain S`. -/
theorem contDiffOn_orbitMetric_entry (S : GaugeSlice I_G G nP nV nG) (μ ν : Fin nG) :
    ContDiffOn ℝ 3 (fun x ↦ orbitMetric S x μ ν) (fullDomain S) := by
  have heq : (fun x ↦ orbitMetric S x μ ν) =
      fun x ↦ orbitMetricP S x μ ν + orbitMetricV S x μ ν := by ext x; simp
  rw [heq]
  exact (contDiffOn_orbitMetricP_entry S μ ν).add (contDiffOn_orbitMetricV_entry S μ ν)

/-- $C^3$ regularity of every entry of `orbitMetricInv` on `fullDomain S`. -/
theorem contDiffOn_orbitMetricInv_entry (S : GaugeSlice I_G G nP nV nG) (μ ν : Fin nG) :
    ContDiffOn ℝ 3 (fun x ↦ orbitMetricInv S x μ ν) (fullDomain S) := by
  have heq : (fun x ↦ orbitMetricInv S x μ ν) = fun x ↦ (orbitMetric S x)⁻¹ μ ν := by
    ext x; rw [orbitMetricInv_def]
  rw [heq]
  exact contDiffOn_matrix_inv_entry (contDiffOn_orbitMetric_entry S)
    (fun x hx ↦ isUnit_orbitMetric S ((mem_fullDomain S x).mp hx)) μ ν

/-- $C^2$ regularity of `chiGrad` on `fullDomain S`. -/
theorem contDiffOn_chiGrad (S : GaugeSlice I_G G nP nV nG) (α : Fin nG) (A : Fin nP) :
    ContDiffOn ℝ 2 (fun x ↦ chiGrad S x α A) (fullDomain S) := by
  have heq : (fun x ↦ chiGrad S x α A) = pderiv (Sum.inl A) (fun y ↦ S.chi (coordP y) α) := by
    ext x; rw [chiGrad_def]
  rw [heq]
  exact contDiffOn_pderiv_of_three S (contDiffOn_comp_coordP S (S.contDiffOn_chi α)) (Sum.inl A)

/-- $C^2$ regularity of every entry of `fpMatrix` on `fullDomain S`. -/
theorem contDiffOn_fpMatrix_entry (S : GaugeSlice I_G G nP nV nG) (α μ : Fin nG) :
    ContDiffOn ℝ 2 (fun x ↦ fpMatrix S x α μ) (fullDomain S) := by
  have heq : (fun x ↦ fpMatrix S x α μ) =
      fun x ↦ ∑ A, killingFull S μ x (Sum.inl A) * chiGrad S x α A := by ext x; simp
  rw [heq]
  exact ContDiffOn.sum fun A _ ↦
    ((contDiffOn_killingFull_entry S μ (Sum.inl A)).of_le (by norm_num)).mul
      (contDiffOn_chiGrad S α A)

/-- $C^2$ regularity of every entry of `fpMatrixInv` on `fullDomain S`. -/
theorem contDiffOn_fpMatrixInv_entry (S : GaugeSlice I_G G nP nV nG) (ν μ : Fin nG) :
    ContDiffOn ℝ 2 (fun x ↦ fpMatrixInv S x ν μ) (fullDomain S) := by
  have heq : (fun x ↦ fpMatrixInv S x ν μ) = fun x ↦ (fpMatrix S x)⁻¹ ν μ := by
    ext x; rw [fpMatrixInv_def]
  rw [heq]
  exact contDiffOn_matrix_inv_entry (contDiffOn_fpMatrix_entry S)
    (fun x hx ↦ isUnit_fpMatrix_at S ((mem_fullDomain S x).mp hx)) ν μ

/-- $C^2$ regularity of `lambdaMat` on `fullDomain S`. -/
theorem contDiffOn_lambdaMat (S : GaugeSlice I_G G nP nV nG) (ν : Fin nG) (E : Fin nP) :
    ContDiffOn ℝ 2 (fun x ↦ lambdaMat S x ν E) (fullDomain S) := by
  have heq : (fun x ↦ lambdaMat S x ν E) =
      fun x ↦ ∑ μ, fpMatrixInv S x ν μ * chiGrad S x μ E := by ext x; rw [lambdaMat_def]
  rw [heq]
  exact ContDiffOn.sum fun μ _ ↦
    (contDiffOn_fpMatrixInv_entry S ν μ).mul (contDiffOn_chiGrad S μ E)

/-- $C^2$ regularity of `lambdaFull` on `fullDomain S`. -/
theorem contDiffOn_lambdaFull (S : GaugeSlice I_G G nP nV nG) (ν : Fin nG) (I : Idx nP nV) :
    ContDiffOn ℝ 2 (fun x ↦ lambdaFull S x ν I) (fullDomain S) := by
  cases I with
  | inl E => simpa using contDiffOn_lambdaMat S ν E
  | inr a => simpa using contDiffOn_const

/-- $C^2$ regularity of every entry of `projN` on `fullDomain S`. -/
theorem contDiffOn_projN_entry (S : GaugeSlice I_G G nP nV nG) (A B : Idx nP nV) :
    ContDiffOn ℝ 2 (fun x ↦ projN S x A B) (fullDomain S) := by
  have heq : (fun x ↦ projN S x A B) = fun x ↦
      (if A = B then 1 else 0) - ∑ α, killingFull S α x A * lambdaFull S x α B := by
    ext x; rw [projN_apply]
  rw [heq]
  exact contDiffOn_const.sub (ContDiffOn.sum fun α _ ↦
    ((contDiffOn_killingFull_entry S α A).of_le (by norm_num)).mul
      (contDiffOn_lambdaFull S α B))

/-- $C^3$ regularity of every entry of `horizMetric` on `fullDomain S`. -/
theorem contDiffOn_horizMetric_entry (S : GaugeSlice I_G G nP nV nG) (A B : Idx nP nV) :
    ContDiffOn ℝ 3 (fun x ↦ horizMetric S x A B) (fullDomain S) := by
  have heq : (fun x ↦ horizMetric S x A B) = fun x ↦ metricFull S x A B -
      ∑ α, ∑ β, ∑ D, ∑ R,
        metricFull S x A D * killingFull S α x D * orbitMetricInv S x α β *
          killingFull S β x R * metricFull S x R B := by ext x; rw [horizMetric_apply]
  rw [heq]
  refine (contDiffOn_metricFull_entry S A B).sub
    (ContDiffOn.sum fun α _ ↦ ContDiffOn.sum fun β _ ↦
      ContDiffOn.sum fun D _ ↦ ContDiffOn.sum fun R _ ↦ ?_)
  exact ((((contDiffOn_metricFull_entry S A D).mul
    (contDiffOn_killingFull_entry S α D)).mul
    (contDiffOn_orbitMetricInv_entry S α β)).mul
    (contDiffOn_killingFull_entry S β R)).mul
    (contDiffOn_metricFull_entry S R B)

/-- $C^2$ regularity of every entry of `horizMetricInv` on `fullDomain S`. -/
theorem contDiffOn_horizMetricInv_entry (S : GaugeSlice I_G G nP nV nG) (A B : Idx nP nV) :
    ContDiffOn ℝ 2 (fun x ↦ horizMetricInv S x A B) (fullDomain S) := by
  have heq : (fun x ↦ horizMetricInv S x A B) =
      fun x ↦ ∑ E, ∑ F, projN S x A E * metricFullInv S x E F * projN S x B F := by
    ext x; rw [horizMetricInv_apply]
  rw [heq]
  exact ContDiffOn.sum fun E _ ↦ ContDiffOn.sum fun F _ ↦
    ((contDiffOn_projN_entry S A E).mul
      ((contDiffOn_metricFullInv_entry S E F).of_le (by norm_num))).mul
      (contDiffOn_projN_entry S B F)

/-- $C^3$ regularity of `mechConn` on `fullDomain S`. -/
theorem contDiffOn_mechConn (S : GaugeSlice I_G G nP nV nG) (μ : Fin nG) (P : Idx nP nV) :
    ContDiffOn ℝ 3 (fun x ↦ mechConn S x μ P) (fullDomain S) := by
  have heq : (fun x ↦ mechConn S x μ P) = fun x ↦
      ∑ ν, ∑ R, orbitMetricInv S x μ ν * killingFull S ν x R * metricFull S x R P := by
    ext x; rw [mechConn_def]
  rw [heq]
  exact ContDiffOn.sum fun ν _ ↦ ContDiffOn.sum fun R _ ↦
    ((contDiffOn_orbitMetricInv_entry S μ ν).mul
      (contDiffOn_killingFull_entry S ν R)).mul (contDiffOn_metricFull_entry S R P)

/-- $C^2$ regularity of `mechCurv` on `fullDomain S`. -/
theorem contDiffOn_mechCurv (S : GaugeSlice I_G G nP nV nG)
    (μ : Fin nG) (S_idx P : Idx nP nV) :
    ContDiffOn ℝ 2 (fun x ↦ mechCurv S x μ S_idx P) (fullDomain S) := by
  have heq : (fun x ↦ mechCurv S x μ S_idx P) = fun x ↦
      pderiv S_idx (fun y ↦ mechConn S y μ P) x - pderiv P (fun y ↦ mechConn S y μ S_idx) x +
      ∑ ν, ∑ σ, structConst S.basis μ ν σ * mechConn S x ν S_idx * mechConn S x σ P := by
    ext x; rw [mechCurv_def]
  rw [heq]
  refine ((contDiffOn_pderiv_of_three S (contDiffOn_mechConn S μ P) S_idx).sub
    (contDiffOn_pderiv_of_three S (contDiffOn_mechConn S μ S_idx) P)).add ?_
  exact ContDiffOn.sum fun ν _ ↦ ContDiffOn.sum fun σ _ ↦
    (contDiffOn_const.mul ((contDiffOn_mechConn S ν S_idx).of_le (by norm_num))).mul
      ((contDiffOn_mechConn S σ P).of_le (by norm_num))

/-- $C^3$ regularity of `logDetOrbit` on `fullDomain S`. -/
theorem contDiffOn_logDetOrbit (S : GaugeSlice I_G G nP nV nG) :
    ContDiffOn ℝ 3 (logDetOrbit S) (fullDomain S) := by
  have heq : logDetOrbit S = fun x ↦ Real.log (orbitMetric S x).det := by
    ext x; rw [logDetOrbit_def]
  rw [heq]
  exact contDiffOn_log_det_posDef (contDiffOn_orbitMetric_entry S)
    fun x hx ↦ posDef_orbitMetric S ((mem_fullDomain S x).mp hx)

/-- $C^2$ regularity of `sigmaDeriv` on `fullDomain S`. -/
theorem contDiffOn_sigmaDeriv (S : GaugeSlice I_G G nP nV nG) (A : Idx nP nV) :
    ContDiffOn ℝ 2 (fun x ↦ sigmaDeriv S x A) (fullDomain S) := by
  have heq : (fun x ↦ sigmaDeriv S x A) = pderiv A (logDetOrbit S) := by
    ext x; rw [sigmaDeriv_def]
  rw [heq]
  exact contDiffOn_pderiv_of_three S (contDiffOn_logDetOrbit S) A

/-- $C^2$ regularity of `horizChristoffelLower` on `fullDomain S`. -/
theorem contDiffOn_horizChristoffelLower (S : GaugeSlice I_G G nP nV nG) (I J K : Idx nP nV) :
    ContDiffOn ℝ 2 (fun x ↦ horizChristoffelLower S x I J K) (fullDomain S) := by
  have heq : (fun x ↦ horizChristoffelLower S x I J K) = fun x ↦ (1 / 2 : ℝ) *
      (pderiv I (fun y ↦ horizMetric S y J K) x + pderiv J (fun y ↦ horizMetric S y I K) x -
        pderiv K (fun y ↦ horizMetric S y I J) x) := by ext x; rw [horizChristoffelLower_def]
  rw [heq]
  exact contDiffOn_const.mul
    (((contDiffOn_pderiv_of_three S (contDiffOn_horizMetric_entry S J K) I).add
      (contDiffOn_pderiv_of_three S (contDiffOn_horizMetric_entry S I K) J)).sub
      (contDiffOn_pderiv_of_three S (contDiffOn_horizMetric_entry S I J) K))

/-- $C^2$ regularity of `horizChristoffel` on `fullDomain S`. -/
theorem contDiffOn_horizChristoffel (S : GaugeSlice I_G G nP nV nG) (R I J : Idx nP nV) :
    ContDiffOn ℝ 2 (fun x ↦ horizChristoffel S x R I J) (fullDomain S) := by
  have heq : (fun x ↦ horizChristoffel S x R I J) =
      fun x ↦ ∑ C, horizMetricInv S x R C * horizChristoffelLower S x I J C := by
    ext x; rw [horizChristoffel_def]
  rw [heq]
  exact ContDiffOn.sum fun C _ ↦
    (contDiffOn_horizMetricInv_entry S R C).mul (contDiffOn_horizChristoffelLower S I J C)

/-! ### 2. Core algebraic identities for `chiGrad`, `fpMatrix`, `lambdaMat`, `chiChiTranspose` -/

/-- Dual pairing $\sum_A \Lambda^\alpha_A K^A_\beta = \delta^\alpha_\beta$ on `fullDomain S`. -/
theorem sum_lambdaMat_mul_killingP (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α β : Fin nG) :
    ∑ A, lambdaMat S x α A * S.killingP β (coordP x) A = if α = β then 1 else 0 := by
  calc ∑ A, lambdaMat S x α A * S.killingP β (coordP x) A
      = ∑ μ, fpMatrixInv S x α μ * (∑ A, S.killingP β (coordP x) A * chiGrad S x μ A) := by
        simp_rw [lambdaMat_def, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ ↦ by ring
    _ = ∑ μ, fpMatrixInv S x α μ * fpMatrix S x μ β := by simp only [fpMatrix_apply]
    _ = if α = β then 1 else 0 := sum_fpMatrixInv_mul_fpMatrix S hx α β

/-- Orthogonality $\sum_A \chi^\alpha_A N^A_B = 0$ on `fullDomain S`. -/
theorem sum_chiGrad_mul_projN_P (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (B : Fin nP) :
    ∑ A, chiGrad S x α A * projN S x (Sum.inl A) (Sum.inl B) = 0 := by
  simp_rw [projN_inl_inl, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ A, chiGrad S x α A * (if A = B then (1 : ℝ) else 0) = chiGrad S x α B := by simp
  have h2 : ∑ A, chiGrad S x α A * (∑ μ, S.killingP μ (coordP x) A * lambdaMat S x μ B) =
      chiGrad S x α B := by
    calc ∑ A, chiGrad S x α A * (∑ μ, S.killingP μ (coordP x) A * lambdaMat S x μ B)
        = ∑ μ, fpMatrix S x α μ * lambdaMat S x μ B := by
          simp_rw [Finset.mul_sum, fpMatrix_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun A _ ↦ by ring
      _ = ∑ ν, (∑ μ, fpMatrix S x α μ * fpMatrixInv S x μ ν) * chiGrad S x ν B := by
          simp_rw [lambdaMat_def, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ν _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
      _ = chiGrad S x α B := by simp_rw [sum_fpMatrix_mul_fpMatrixInv S hx]; simp
  rw [h1, h2, sub_self]

/-- Left-annihilation $\sum_A \Lambda^\alpha_A N^A_B = 0$ on `fullDomain S`. -/
theorem sum_lambdaMat_mul_projN_P (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (B : Fin nP) :
    ∑ A, lambdaMat S x α A * projN S x (Sum.inl A) (Sum.inl B) = 0 := by
  calc ∑ A, lambdaMat S x α A * projN S x (Sum.inl A) (Sum.inl B)
      = ∑ μ, fpMatrixInv S x α μ * (∑ A, chiGrad S x μ A * projN S x (Sum.inl A) (Sum.inl B)) := by
        simp_rw [lambdaMat_def, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ ↦ by ring
    _ = 0 := by simp [sum_chiGrad_mul_projN_P S hx]

/-- Full-index left-annihilation $\sum_{\tilde A} \Lambda^\alpha_{\tilde A} N^{\tilde A}_{\tilde B}
= 0$ on `fullDomain S`. -/
theorem sum_lambdaFull_mul_projN (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (B : Idx nP nV) :
    ∑ A, lambdaFull S x α A * projN S x A B = 0 := by
  rw [Fintype.sum_sum_type]; simp only [lambdaFull_inl, lambdaFull_inr, zero_mul,
    Finset.sum_const_zero, add_zero]
  cases B with
  | inl B' => exact sum_lambdaMat_mul_projN_P S hx α B'
  | inr b => simp

/-- Full-index dual pairing $\sum_{\tilde A} \Lambda^\alpha_{\tilde A} K^{\tilde A}_\beta =
\delta^\alpha_\beta$ on `fullDomain S`. -/
theorem sum_lambdaFull_mul_killingFull (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α β : Fin nG) :
    ∑ A, lambdaFull S x α A * killingFull S β x A = if α = β then 1 else 0 := by
  rw [Fintype.sum_sum_type]; simp [sum_lambdaMat_mul_killingP S hx]

private lemma orbitMetricP_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (μ ν : Fin nG) :
    orbitMetricP S x μ ν = orbitMetricP S x ν μ := by
  have h := congrFun (congrFun
    (posDef_orbitMetricP_at S ((mem_fullDomain S x).mp hx)).isHermitian ν) μ
  rwa [Matrix.conjTranspose_apply, star_trivial] at h

private lemma chiChiTranspose_eq_mul_orbitMetricP (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) :
    chiChiTranspose S x =
      ((Matrix.of fun α A ↦ chiGrad S x α A) * (S.metricP (coordP x))⁻¹ *
        (Matrix.of fun α A ↦ chiGrad S x α A)ᵀ) * orbitMetricP S x := by
  ext α β
  calc chiChiTranspose S x α β
      = ∑ A, ∑ B, ∑ ν, chiGrad S x α A *
          ((S.metricP (coordP x))⁻¹ A B * orbitMetricP S x β ν * chiGrad S x ν B) := by
        rw [chiChiTranspose_apply]; refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [chiTranspose_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ ↦ by rw [Finset.mul_sum]
    _ = ∑ ν, (∑ B, (∑ A, chiGrad S x α A * (S.metricP (coordP x))⁻¹ A B) *
          chiGrad S x ν B) * orbitMetricP S x ν β := by
        rw [sum_comm3]
        conv_rhs => tactic => simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
        rw [orbitMetricP_symm S hx β ν]; ring
    _ = (((Matrix.of fun α A ↦ chiGrad S x α A) * (S.metricP (coordP x))⁻¹ *
          (Matrix.of fun α A ↦ chiGrad S x α A)ᵀ) * orbitMetricP S x) α β := by
        simp [Matrix.mul_apply]

/-- Invertibility of the constraint Gram matrix `chiChiTranspose S x` on `fullDomain S`. -/
theorem isUnit_chiChiTranspose (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : IsUnit (chiChiTranspose S x) := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  let χM : Matrix (Fin nG) (Fin nP) ℝ := Matrix.of fun α A ↦ chiGrad S x α A
  have hinj : Function.Injective χM.vecMul := by
    intro v w hvw
    have hvw' : v ᵥ* χM = w ᵥ* χM := hvw
    have hsub : (v - w) ᵥ* fpMatrix S x = 0 := by
      ext μ
      have h0 : ∑ A : Fin nP, ((v - w) ᵥ* χM) A * S.killingP μ (coordP x) A = 0 := by
        have h1 : (v - w) ᵥ* χM = 0 := by rw [Matrix.sub_vecMul, hvw', sub_self]
        simp [h1]
      calc ((v - w) ᵥ* fpMatrix S x) μ
          = ∑ α, (v α - w α) * ∑ A, S.killingP μ (coordP x) A * chiGrad S x α A := by
            simp [Matrix.vecMul, dotProduct]
        _ = ∑ A, (∑ α, (v α - w α) * chiGrad S x α A) * S.killingP μ (coordP x) A := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun A _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
        _ = ∑ A, ((v - w) ᵥ* χM) A * S.killingP μ (coordP x) A := by
            simp [Matrix.vecMul, dotProduct, χM]
        _ = 0 := h0
    have hvw0 : v - w = 0 := by
      calc v - w = ((v - w) ᵥ* fpMatrix S x) ᵥ* fpMatrixInv S x := by
            rw [Matrix.vecMul_vecMul, fpMatrix_mul_fpMatrixInv S hxP, Matrix.vecMul_one]
        _ = 0 := by rw [hsub, Matrix.zero_vecMul]
    exact sub_eq_zero.mp hvw0
  have hPos : (χM * (S.metricP (coordP x))⁻¹ * χMᵀ).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (S.posDef_metricP (coordP x) hxP).inv.mul_mul_conjTranspose_same hinj
  rw [chiChiTranspose_eq_mul_orbitMetricP S hx]
  exact hPos.isUnit.mul (posDef_orbitMetricP_at S hxP).isUnit

private lemma sum_chiChiTranspose_mul_inv (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (μ ν : Fin nG) :
    ∑ β, chiChiTranspose S x μ β * (chiChiTranspose S x)⁻¹ β ν = if μ = ν then 1 else 0 := by
  have h := Matrix.mul_nonsing_inv _ ((chiChiTranspose S x).isUnit_iff_isUnit_det.mp
    (isUnit_chiChiTranspose S hx))
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h μ) ν

/-- Left-annihilation $\sum_A \chi^\alpha_A (P_\perp)^A_B = 0$ on `fullDomain S`. -/
theorem sum_chiGrad_mul_projPPerpP (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (B : Fin nP) :
    ∑ A, chiGrad S x α A * projPPerpP S x A B = 0 := by
  simp_rw [projPPerpP_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ A, chiGrad S x α A * (if A = B then (1 : ℝ) else 0) = chiGrad S x α B := by simp
  have h2 : ∑ A, chiGrad S x α A *
      (∑ γ, ∑ β, chiGrad S x γ B * (chiChiTranspose S x)⁻¹ β γ * chiTranspose S x A β) =
      chiGrad S x α B := by
    calc ∑ A, chiGrad S x α A *
            (∑ γ, ∑ β, chiGrad S x γ B * (chiChiTranspose S x)⁻¹ β γ * chiTranspose S x A β)
        = ∑ γ, (∑ β, chiChiTranspose S x α β * (chiChiTranspose S x)⁻¹ β γ) *
            chiGrad S x γ B := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [chiChiTranspose_apply, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun A _ ↦ by ring
      _ = chiGrad S x α B := by simp_rw [sum_chiChiTranspose_mul_inv S hx]; simp
  rw [h1, h2, sub_self]

private lemma sum_lambdaMat_mul_projPPerpP (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (B : Fin nP) :
    ∑ A, lambdaMat S x α A * projPPerpP S x A B = 0 := by
  calc ∑ A, lambdaMat S x α A * projPPerpP S x A B
      = ∑ μ, fpMatrixInv S x α μ * (∑ A, chiGrad S x μ A * projPPerpP S x A B) := by
        simp_rw [lambdaMat_def, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ ↦ by ring
    _ = 0 := by simp [sum_chiGrad_mul_projPPerpP S hx]

private lemma sum_lambdaFull_mul_projPPerp (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (α : Fin nG) (B : Idx nP nV) :
    ∑ A, lambdaFull S x α A * projPPerp S x A B = 0 := by
  rw [Fintype.sum_sum_type]; simp only [lambdaFull_inl, lambdaFull_inr, zero_mul,
    Finset.sum_const_zero, add_zero]
  cases B with
  | inl B' => simpa using sum_lambdaMat_mul_projPPerpP S hx α B'
  | inr b => simp

/-! ### 3. Appendix A projector identities (`main.tex` lines 1488–1541) -/

/-- Horizontal projector annihilates Killing fields: $\tilde\Pi^{\tilde A}_{\tilde E}
K^{\tilde E}_\alpha = 0$ (`main.tex` line 1506). -/
theorem projPi_mul_killingFull (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (A : Idx nP nV) (α : Fin nG) :
    ∑ E, projPi S x A E * killingFull S α x E = 0 := by
  simp_rw [projPi_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ E, (if A = E then (1 : ℝ) else 0) * killingFull S α x E =
      killingFull S α x A := by simp
  have h2 : ∑ E, (∑ μ, ∑ ν, ∑ D, killingFull S μ x A * orbitMetricInv S x μ ν *
      killingFull S ν x D * metricFull S x D E) * killingFull S α x E =
      killingFull S α x A := by
    calc ∑ E, (∑ μ, ∑ ν, ∑ D, killingFull S μ x A * orbitMetricInv S x μ ν *
            killingFull S ν x D * metricFull S x D E) * killingFull S α x E
        = ∑ μ, killingFull S μ x A * (∑ ν, orbitMetricInv S x μ ν *
            (∑ D, ∑ E, killingFull S ν x D * metricFull S x D E * killingFull S α x E)) := by
          simp_rw [Finset.sum_mul]
          conv_rhs => tactic => simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun E _ ↦ ?_
          ring
      _ = ∑ μ, killingFull S μ x A * (∑ ν, orbitMetricInv S x μ ν * orbitMetric S x ν α) := by
          simp_rw [← orbitMetric_eq_sum_killingFull]
      _ = killingFull S α x A := by simp_rw [sum_orbitMetricInv_mul_orbitMetric S hx]; simp
  rw [h1, h2, sub_self]

/-- Idempotence of the horizontal projector: $\tilde\Pi^2 = \tilde\Pi$ (`main.tex` line 1503). -/
theorem projPi_mul_projPi (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : projPi S x * projPi S x = projPi S x := by
  ext A C
  rw [Matrix.mul_apply]
  have hstep : ∀ B, projPi S x A B * projPi S x B C = projPi S x A B * (if B = C then 1 else 0) -
      ∑ α, ∑ β, ∑ D, (projPi S x A B * killingFull S α x B) *
        (orbitMetricInv S x α β * killingFull S β x D * metricFull S x D C) := fun B ↦ by
    rw [projPi_apply S x B C, mul_sub, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ ↦ by ring
  simp_rw [hstep, Finset.sum_sub_distrib]
  have h1 : ∑ B, projPi S x A B * (if B = C then (1 : ℝ) else 0) = projPi S x A C := by simp
  have h2 : ∑ B, ∑ α, ∑ β, ∑ D, (projPi S x A B * killingFull S α x B) *
      (orbitMetricInv S x α β * killingFull S β x D * metricFull S x D C) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun D _ ↦ ?_
    rw [← Finset.sum_mul, projPi_mul_killingFull S hx A α, zero_mul]
  rw [h1, h2, sub_zero]

/-- Gauge-slice projector annihilates Killing fields: $N^{\tilde A}_{\tilde E} K^{\tilde E}_\alpha
= 0$ on `fullDomain S`. -/
theorem projN_mul_killingFull (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (A : Idx nP nV) (α : Fin nG) :
    ∑ E, projN S x A E * killingFull S α x E = 0 := by
  simp_rw [projN_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ E, (if A = E then (1 : ℝ) else 0) * killingFull S α x E =
      killingFull S α x A := by simp
  have h2 : ∑ E, (∑ μ, killingFull S μ x A * lambdaFull S x μ E) * killingFull S α x E =
      killingFull S α x A := by
    calc ∑ E, (∑ μ, killingFull S μ x A * lambdaFull S x μ E) * killingFull S α x E
        = ∑ μ, killingFull S μ x A * (∑ E, lambdaFull S x μ E * killingFull S α x E) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun μ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun E _ ↦ by ring
      _ = killingFull S α x A := by simp_rw [sum_lambdaFull_mul_killingFull S hx]; simp
  rw [h1, h2, sub_self]

/-- Idempotence of the gauge-slice projector: $N^2 = N$ (`main.tex` line 1522). -/
theorem projN_mul_projN (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : projN S x * projN S x = projN S x := by
  ext A C
  rw [Matrix.mul_apply]
  have hstep : ∀ B, projN S x A B * projN S x B C = projN S x A B * (if B = C then 1 else 0) -
      ∑ α, (projN S x A B * killingFull S α x B) * lambdaFull S x α C := fun B ↦ by
    rw [projN_apply S x B C, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hstep, Finset.sum_sub_distrib]
  have h1 : ∑ B, projN S x A B * (if B = C then (1 : ℝ) else 0) = projN S x A C := by simp
  have h2 : ∑ B, ∑ α, (projN S x A B * killingFull S α x B) * lambdaFull S x α C = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [← Finset.sum_mul, projN_mul_killingFull S hx A α, zero_mul]
  rw [h1, h2, sub_zero]

/-- Mixed block nilpotency $\sum_C N^p_C N^C_F = 0$ (`main.tex` line 936). -/
theorem projN_lower_mul_projN_upper_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (p : Fin nV) (F : Fin nP) :
    ∑ C, projN S x (Sum.inr p) (Sum.inl C) * projN S x (Sum.inl C) (Sum.inl F) = 0 := by
  have h := congrFun (congrFun (projN_mul_projN S hx) (Sum.inr p)) (Sum.inl F)
  rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
  simp only [projN_inr_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at h
  linarith

/-- Absorption $N \tilde\Pi = N$ (`main.tex` line 1504:
$\tilde\Pi^{\tilde L}_{\tilde B} N^{\tilde A}_{\tilde L} = N^{\tilde A}_{\tilde B}$). -/
theorem projN_mul_projPi (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : projN S x * projPi S x = projN S x := by
  ext A B
  rw [Matrix.mul_apply]
  have hstep : ∀ L, projN S x A L * projPi S x L B = projN S x A L * (if L = B then 1 else 0) -
      ∑ α, ∑ β, ∑ D, (projN S x A L * killingFull S α x L) *
        (orbitMetricInv S x α β * killingFull S β x D * metricFull S x D B) := fun L ↦ by
    rw [projPi_apply S x L B, mul_sub, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ ↦ by ring
  simp_rw [hstep, Finset.sum_sub_distrib]
  have h1 : ∑ L, projN S x A L * (if L = B then (1 : ℝ) else 0) = projN S x A B := by simp
  have h2 : ∑ L, ∑ α, ∑ β, ∑ D, (projN S x A L * killingFull S α x L) *
      (orbitMetricInv S x α β * killingFull S β x D * metricFull S x D B) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun D _ ↦ ?_
    rw [← Finset.sum_mul, projN_mul_killingFull S hx A α, zero_mul]
  rw [h1, h2, sub_zero]

/-- Absorption $\tilde\Pi N = \tilde\Pi$ (`main.tex` line 1505:
$\tilde\Pi^{\tilde A}_{\tilde L} N^{\tilde L}_{\tilde C} = \tilde\Pi^{\tilde A}_{\tilde C}$). -/
theorem projPi_mul_projN (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : projPi S x * projN S x = projPi S x := by
  ext A C
  rw [Matrix.mul_apply]
  have hstep : ∀ L, projPi S x A L * projN S x L C = projPi S x A L * (if L = C then 1 else 0) -
      ∑ α, (projPi S x A L * killingFull S α x L) * lambdaFull S x α C := fun L ↦ by
    rw [projN_apply S x L C, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hstep, Finset.sum_sub_distrib]
  have h1 : ∑ L, projPi S x A L * (if L = C then (1 : ℝ) else 0) = projPi S x A C := by simp
  have h2 : ∑ L, ∑ α, (projPi S x A L * killingFull S α x L) * lambdaFull S x α C = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [← Finset.sum_mul, projPi_mul_killingFull S hx A α, zero_mul]
  rw [h1, h2, sub_zero]

/-- Absorption $N P_\perp = P_\perp$ (`main.tex` line 1523:
$(P_\perp)^{\tilde L}_{\tilde B} N^{\tilde C}_{\tilde L} = (P_\perp)^{\tilde C}_{\tilde B}$). -/
theorem projN_mul_projPPerp (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : projN S x * projPPerp S x = projPPerp S x := by
  ext C B
  rw [Matrix.mul_apply]
  have hstep : ∀ L, projN S x C L * projPPerp S x L B =
      (if C = L then 1 else 0) * projPPerp S x L B -
      ∑ α, killingFull S α x C * (lambdaFull S x α L * projPPerp S x L B) := fun L ↦ by
    rw [projN_apply S x C L, sub_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hstep, Finset.sum_sub_distrib]
  have h1 : ∑ L, (if C = L then (1 : ℝ) else 0) * projPPerp S x L B = projPPerp S x C B := by simp
  have h2 : ∑ L, ∑ α, killingFull S α x C * (lambdaFull S x α L * projPPerp S x L B) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [← Finset.mul_sum, sum_lambdaFull_mul_projPPerp S hx α B, mul_zero]
  rw [h1, h2, sub_zero]

/-- Absorption $P_\perp N = N$ (`main.tex` line 1524:
$N^{\tilde A}_{\tilde B} (P_\perp)^{\tilde C}_{\tilde A} = N^{\tilde C}_{\tilde B}$). -/
theorem projPPerp_mul_projN (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : projPPerp S x * projN S x = projN S x := by
  ext C B
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  cases C with
  | inr c => simp
  | inl C' =>
    simp only [projPPerp_inl_inr, zero_mul, Finset.sum_const_zero, add_zero, projPPerp_inl_inl]
    cases B with
    | inr b => simp
    | inl B' =>
      have hstep : ∀ A, projPPerpP S x C' A * projN S x (Sum.inl A) (Sum.inl B') =
          (if C' = A then 1 else 0) * projN S x (Sum.inl A) (Sum.inl B') -
          ∑ α, ∑ β, (chiGrad S x α A * projN S x (Sum.inl A) (Sum.inl B')) *
            ((chiChiTranspose S x)⁻¹ β α * chiTranspose S x C' β) := fun A ↦ by
        rw [projPPerpP_apply S x C' A, sub_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by ring
      simp_rw [hstep, Finset.sum_sub_distrib]
      have h1 : ∑ A, (if C' = A then (1 : ℝ) else 0) * projN S x (Sum.inl A) (Sum.inl B') =
          projN S x (Sum.inl C') (Sum.inl B') := by simp
      have h2 : ∑ A, ∑ α, ∑ β, (chiGrad S x α A * projN S x (Sum.inl A) (Sum.inl B')) *
          ((chiChiTranspose S x)⁻¹ β α * chiTranspose S x C' β) = 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun β _ ↦ ?_
        rw [← Finset.sum_mul, sum_chiGrad_mul_projN_P S hx α B', zero_mul]
      rw [h1, h2, sub_zero]

/-- Idempotence of the slice-tangent projector: $P_\perp^2 = P_\perp$ (`main.tex` line 1538). -/
theorem projPPerp_mul_projPPerp (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : projPPerp S x * projPPerp S x = projPPerp S x := by
  calc projPPerp S x * projPPerp S x
      = projPPerp S x * (projN S x * projPPerp S x) := by rw [projN_mul_projPPerp S hx]
    _ = (projPPerp S x * projN S x) * projPPerp S x := by rw [Matrix.mul_assoc]
    _ = projN S x * projPPerp S x := by rw [projPPerp_mul_projN S hx]
    _ = projPPerp S x := projN_mul_projPPerp S hx

/-! ### 4. Horizontal metric & pseudoinverse identities (`main.tex` lines 534–586, 1549–1576) -/

/-- Factorization $\tilde G^{\mathrm H} = G \tilde\Pi$ (`main.tex` lines 537–543). -/
theorem horizMetric_eq_metricFull_mul_projPi (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) : horizMetric S x = metricFull S x * projPi S x := by
  ext A B
  rw [horizMetric_apply, Matrix.mul_apply]
  have hstep : ∀ D, metricFull S x A D * projPi S x D B =
      metricFull S x A D * (if D = B then 1 else 0) -
      ∑ α, ∑ β, ∑ R, metricFull S x A D * killingFull S α x D * orbitMetricInv S x α β *
        killingFull S β x R * metricFull S x R B := fun D ↦ by
    rw [projPi_apply S x D B, mul_sub, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R _ ↦ by ring
  simp_rw [hstep, Finset.sum_sub_distrib]
  have h1 : ∑ D, metricFull S x A D * (if D = B then (1 : ℝ) else 0) =
      metricFull S x A B := by simp
  rw [h1]; congr 1
  conv_lhs => rw [sum_comm3]

/-- Symmetric projector factorization $\tilde G^{\mathrm H} = \tilde\Pi^{\mathsf T} G \tilde\Pi$
(`main.tex` lines 537–543). -/
theorem horizMetric_eq_transpose_projPi_mul_metricFull_mul_projPi (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) :
    horizMetric S x = (projPi S x)ᵀ * metricFull S x * projPi S x := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hGsymm : (metricFull S x)ᵀ = metricFull S x := by
    ext A B; exact metricFull_symm S hxP B A
  have hHsymm : (horizMetric S x)ᵀ = horizMetric S x := by
    ext A B; exact horizMetric_symm S hxP B A
  have hPiT_G : (projPi S x)ᵀ * metricFull S x = horizMetric S x := by
    rw [← hGsymm, ← Matrix.transpose_mul, ← horizMetric_eq_metricFull_mul_projPi, hHsymm]
  rw [hPiT_G, horizMetric_eq_metricFull_mul_projPi, Matrix.mul_assoc, projPi_mul_projPi S hx]

/-- Right Killing-annihilation $\sum_{\tilde R} \tilde G^{\mathrm H}_{\tilde A \tilde R}
K^{\tilde R}_\gamma = 0$ (`main.tex` lines 1553, 1566). -/
theorem horizMetric_mul_killingFull (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (A : Idx nP nV) (γ : Fin nG) :
    ∑ R, horizMetric S x A R * killingFull S γ x R = 0 := by
  have hmul : ∑ R, horizMetric S x A R * killingFull S γ x R =
      ∑ E, metricFull S x A E * (∑ R, projPi S x E R * killingFull S γ x R) := by
    simp_rw [horizMetric_eq_metricFull_mul_projPi, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R _ ↦ by ring
  rw [hmul]; simp [projPi_mul_killingFull S hx]

/-- Left Killing-annihilation $\sum_{\tilde R} K^{\tilde R}_\gamma \tilde G^{\mathrm H}_{\tilde R
\tilde A} = 0$ (`main.tex` lines 1553, 1566). -/
theorem killingFull_mul_horizMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (γ : Fin nG) (A : Idx nP nV) :
    ∑ R, killingFull S γ x R * horizMetric S x R A = 0 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have heq : (∑ R, killingFull S γ x R * horizMetric S x R A) =
      ∑ R, horizMetric S x A R * killingFull S γ x R :=
    Finset.sum_congr rfl fun R _ ↦ by rw [horizMetric_symm S hxP R A, mul_comm]
  rw [heq]; exact horizMetric_mul_killingFull S hx A γ

/-- Left projector invariance $N h = h$ on `fullDomain S`. -/
theorem projN_mul_horizMetricInv (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : projN S x * horizMetricInv S x = horizMetricInv S x := by
  rw [horizMetricInv_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, projN_mul_projN S hx]

/-- Right projector invariance $h N^{\mathsf T} = h$ on `fullDomain S`. -/
theorem horizMetricInv_mul_transpose_projN (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : horizMetricInv S x * (projN S x)ᵀ = horizMetricInv S x := by
  rw [horizMetricInv_def, Matrix.mul_assoc _ _ (projN S x)ᵀ, ← Matrix.transpose_mul,
    projN_mul_projN S hx]

/-- Coordinate form $\sum_{\tilde E} N^{\tilde A}_{\tilde E} h^{\tilde E \tilde B} =
h^{\tilde A \tilde B}$ on `fullDomain S`. -/
theorem sum_projN_mul_horizMetricInv (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (A B : Idx nP nV) :
    ∑ E, projN S x A E * horizMetricInv S x E B = horizMetricInv S x A B := by
  simpa [Matrix.mul_apply] using congrFun (congrFun (projN_mul_horizMetricInv S hx) A) B

/-- Coordinate form $\sum_{\tilde E} h^{\tilde A \tilde E} N^{\tilde B}_{\tilde E} =
h^{\tilde A \tilde B}$ on `fullDomain S`. -/
theorem sum_horizMetricInv_mul_projN (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (A B : Idx nP nV) :
    ∑ E, horizMetricInv S x A E * projN S x B E = horizMetricInv S x A B := by
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using
    congrFun (congrFun (horizMetricInv_mul_transpose_projN S hx) A) B

/-- Horizontal pseudoinverse identity $h \tilde G^{\mathrm H} = N$ (`main.tex` line 571). -/
theorem horizMetricInv_mul_horizMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : horizMetricInv S x * horizMetric S x = projN S x := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hGsymm : (metricFull S x)ᵀ = metricFull S x := by ext A B; exact metricFull_symm S hxP B A
  have hHsymm : (horizMetric S x)ᵀ = horizMetric S x := by ext A B; exact horizMetric_symm S hxP B A
  have hNTh : (projN S x)ᵀ * horizMetric S x = metricFull S x * projPi S x := by
    calc (projN S x)ᵀ * horizMetric S x
        = (horizMetric S x * projN S x)ᵀ := by rw [Matrix.transpose_mul, hHsymm]
      _ = (metricFull S x * (projPi S x * projN S x))ᵀ := by
          rw [horizMetric_eq_metricFull_mul_projPi, Matrix.mul_assoc]
      _ = (horizMetric S x)ᵀ := by
          rw [projPi_mul_projN S hx, ← horizMetric_eq_metricFull_mul_projPi]
      _ = metricFull S x * projPi S x := by rw [hHsymm, horizMetric_eq_metricFull_mul_projPi]
  calc horizMetricInv S x * horizMetric S x
      = projN S x * metricFullInv S x * ((projN S x)ᵀ * horizMetric S x) := by
        rw [horizMetricInv_def, Matrix.mul_assoc]
    _ = projN S x * (metricFullInv S x * metricFull S x) * projPi S x := by
        rw [hNTh]; simp only [Matrix.mul_assoc]
    _ = projN S x := by
        rw [metricFullInv_mul_metricFull S hxP, Matrix.mul_one, projN_mul_projPi S hx]

/-- Transposed horizontal pseudoinverse identity $\tilde G^{\mathrm H} h = N^{\mathsf T}$ on
`fullDomain S`. -/
theorem horizMetric_mul_horizMetricInv (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) : horizMetric S x * horizMetricInv S x = (projN S x)ᵀ := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hHsymm : (horizMetric S x)ᵀ = horizMetric S x := by ext A B; exact horizMetric_symm S hxP B A
  have hhSymm : (horizMetricInv S x)ᵀ = horizMetricInv S x := by
    ext A B; exact horizMetricInv_symm S hxP B A
  rw [← horizMetricInv_mul_horizMetric S hx, Matrix.transpose_mul, hHsymm, hhSymm]

/-- Contraction of `horizMetricInv` against `lambdaFull` vanishes:
$\sum_{\tilde A} h^{\tilde B \tilde A} \Lambda^\alpha_{\tilde A} = 0$ on `fullDomain S`. -/
theorem horizMetricInv_mul_lambdaFull_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (B : Idx nP nV) (α : Fin nG) :
    ∑ A, horizMetricInv S x B A * lambdaFull S x α A = 0 := by
  calc ∑ A, horizMetricInv S x B A * lambdaFull S x α A
      = ∑ E, ∑ F, projN S x B E * metricFullInv S x E F *
          (∑ A, lambdaFull S x α A * projN S x A F) := by
        simp_rw [horizMetricInv_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun E _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun F _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ ↦ by ring
    _ = 0 := by simp [sum_lambdaFull_mul_projN S hx]

/-- Differentiated Killing–horizontal-metric orthogonality (`main.tex` Appendix A, lines
1557–1575): $\sum_{\tilde R} (K^{\tilde R}_{\gamma,\tilde D} \tilde G^{\mathrm H}_{\tilde R
\tilde A} + K^{\tilde R}_\gamma \tilde G^{\mathrm H}_{\tilde R \tilde A,\tilde D}) = 0$. -/
theorem pderiv_killingFull_mul_horizMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (γ : Fin nG) (A D : Idx nP nV) :
    ∑ R, (pderiv D (fun y ↦ killingFull S γ y R) x * horizMetric S x R A +
      killingFull S γ x R * pderiv D (fun y ↦ horizMetric S y R A) x) = 0 := by
  have hev : (fun y ↦ ∑ R, killingFull S γ y R * horizMetric S y R A) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
    exact killingFull_mul_horizMetric S hy γ A
  have h0 : pderiv D (fun y ↦ ∑ R, killingFull S γ y R * horizMetric S y R A) x = 0 := by
    rw [pderiv_congr_of_eventuallyEq D hev, pderiv_const]
  have hK : ∀ R, DifferentiableAt ℝ (fun y ↦ killingFull S γ y R) x := fun R ↦
    diffAt_of_three S hx (contDiffOn_killingFull_entry S γ R)
  have hH : ∀ R, DifferentiableAt ℝ (fun y ↦ horizMetric S y R A) x := fun R ↦
    diffAt_of_three S hx (contDiffOn_horizMetric_entry S R A)
  have hsum := pderiv_sum Finset.univ D (φ := fun R y ↦ killingFull S γ y R * horizMetric S y R A)
    (fun R _ ↦ (hK R).mul (hH R))
  rw [hsum] at h0; rw [← h0]
  exact Finset.sum_congr rfl fun R _ ↦ (pderiv_mul D (hK R) (hH R)).symm

/-- Appendix A relation `(A)` (`main.tex` line 1557):
$K^R_{\gamma,D} \tilde G^{\mathrm H}_{RA} + K^R_\gamma \tilde G^{\mathrm H}_{RA,D} +
K^p_\gamma \tilde G^{\mathrm H}_{pA,D} = 0$. -/
theorem pderiv_killingFull_mul_horizMetric_caseA (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (γ : Fin nG) (A D : Fin nP) :
    (∑ R : Fin nP, pderiv (Sum.inl D) (fun y ↦ killingFull S γ y (Sum.inl R)) x *
        horizMetric S x (Sum.inl R) (Sum.inl A)) +
      (∑ R : Fin nP, killingFull S γ x (Sum.inl R) *
        pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inl R) (Sum.inl A)) x) +
      (∑ p : Fin nV, killingFull S γ x (Sum.inr p) *
        pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inl A)) x) = 0 := by
  have h := pderiv_killingFull_mul_horizMetric S hx γ (Sum.inl A) (Sum.inl D)
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  have hp : ∀ p : Fin nV, pderiv (Sum.inl D) (fun y ↦ killingFull S γ y (Sum.inr p)) x = 0 :=
    fun p ↦ by
      have heq : (fun y ↦ killingFull S γ y (Sum.inr p)) =
          fun y ↦ killingV S γ (coordV y) p := by ext y; simp
      rw [heq]; exact pderiv_comp_coordV_inl D (fun f ↦ killingV S γ f p) x
  simp only [hp, zero_mul, Finset.sum_const_zero, zero_add] at h
  linarith

/-- Appendix A relation `(B)` (`main.tex` line 1570):
$\tilde G^{\mathrm H}_{pR,n} K^R_\mu + \tilde G^{\mathrm H}_{pr,n} K^r_\mu +
\tilde G^{\mathrm H}_{pr} K^r_{\mu,n} = 0$. -/
theorem pderiv_killingFull_mul_horizMetric_caseB (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (μ : Fin nG) (p n : Fin nV) :
    (∑ R : Fin nP, pderiv (Sum.inr n) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inl R)) x *
        killingFull S μ x (Sum.inl R)) +
      (∑ r : Fin nV, pderiv (Sum.inr n) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inr r)) x *
        killingFull S μ x (Sum.inr r)) +
      (∑ r : Fin nV, horizMetric S x (Sum.inr p) (Sum.inr r) *
        pderiv (Sum.inr n) (fun y ↦ killingFull S μ y (Sum.inr r)) x) = 0 := by
  have h := pderiv_killingFull_mul_horizMetric S hx μ (Sum.inr p) (Sum.inr n)
  have hsymm : ∀ R : Idx nP nV, pderiv (Sum.inr n) (fun y ↦ horizMetric S y R (Sum.inr p)) x =
      pderiv (Sum.inr n) (fun y ↦ horizMetric S y (Sum.inr p) R) x := fun R ↦
    pderiv_congr_of_eventuallyEq (Sum.inr n) <| by
      filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
      exact horizMetric_symm S ((mem_fullDomain S y).mp hy) R (Sum.inr p)
  have hK0 : ∀ R : Fin nP, pderiv (Sum.inr n) (fun y ↦ killingFull S μ y (Sum.inl R)) x = 0 :=
    fun R ↦ by
      have heq : (fun y ↦ killingFull S μ y (Sum.inl R)) =
          fun y ↦ S.killingP μ (coordP y) R := by ext y; simp
      rw [heq]; exact pderiv_comp_coordP_inr n (fun Q ↦ S.killingP μ Q R) x
  simp_rw [hsymm, horizMetric_symm S ((mem_fullDomain S x).mp hx) _ (Sum.inr p)] at h
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  simp only [hK0, zero_mul, Finset.sum_const_zero, zero_add] at h
  have hcomm1 : (∑ R : Fin nP, killingFull S μ x (Sum.inl R) *
      pderiv (Sum.inr n) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inl R)) x) =
      ∑ R : Fin nP, pderiv (Sum.inr n) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inl R)) x *
        killingFull S μ x (Sum.inl R) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcomm2 : (∑ r : Fin nV, killingFull S μ x (Sum.inr r) *
      pderiv (Sum.inr n) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inr r)) x) =
      ∑ r : Fin nV, pderiv (Sum.inr n) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inr r)) x *
        killingFull S μ x (Sum.inr r) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcomm3 : (∑ r : Fin nV, pderiv (Sum.inr n) (fun y ↦ killingFull S μ y (Sum.inr r)) x *
      horizMetric S x (Sum.inr p) (Sum.inr r)) =
      ∑ r : Fin nV, horizMetric S x (Sum.inr p) (Sum.inr r) *
        pderiv (Sum.inr n) (fun y ↦ killingFull S μ y (Sum.inr r)) x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

/-- Appendix A relation `(C)` (`main.tex` line 1574, with final derivative index `D`):
$\tilde G^{\mathrm H}_{pR,D} K^R_\mu + \tilde G^{\mathrm H}_{pr,D} K^r_\mu +
\tilde G^{\mathrm H}_{pR} K^R_{\mu,D} = 0$. -/
theorem pderiv_killingFull_mul_horizMetric_caseC (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (μ : Fin nG) (p : Fin nV) (D : Fin nP) :
    (∑ R : Fin nP, pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inl R)) x *
        killingFull S μ x (Sum.inl R)) +
      (∑ r : Fin nV, pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inr r)) x *
        killingFull S μ x (Sum.inr r)) +
      (∑ R : Fin nP, horizMetric S x (Sum.inr p) (Sum.inl R) *
        pderiv (Sum.inl D) (fun y ↦ killingFull S μ y (Sum.inl R)) x) = 0 := by
  have h := pderiv_killingFull_mul_horizMetric S hx μ (Sum.inr p) (Sum.inl D)
  have hsymm : ∀ R : Idx nP nV, pderiv (Sum.inl D) (fun y ↦ horizMetric S y R (Sum.inr p)) x =
      pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inr p) R) x := fun R ↦
    pderiv_congr_of_eventuallyEq (Sum.inl D) <| by
      filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
      exact horizMetric_symm S ((mem_fullDomain S y).mp hy) R (Sum.inr p)
  have hK0 : ∀ r : Fin nV, pderiv (Sum.inl D) (fun y ↦ killingFull S μ y (Sum.inr r)) x = 0 :=
    fun r ↦ by
      have heq : (fun y ↦ killingFull S μ y (Sum.inr r)) =
          fun y ↦ killingV S μ (coordV y) r := by ext y; simp
      rw [heq]; exact pderiv_comp_coordV_inl D (fun f ↦ killingV S μ f r) x
  simp_rw [hsymm, horizMetric_symm S ((mem_fullDomain S x).mp hx) _ (Sum.inr p)] at h
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  simp only [hK0, zero_mul, Finset.sum_const_zero, zero_add] at h
  have hcomm1 : (∑ R : Fin nP, killingFull S μ x (Sum.inl R) *
      pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inl R)) x) =
      ∑ R : Fin nP, pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inl R)) x *
        killingFull S μ x (Sum.inl R) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcomm2 : (∑ r : Fin nV, killingFull S μ x (Sum.inr r) *
      pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inr r)) x) =
      ∑ r : Fin nV, pderiv (Sum.inl D) (fun y ↦ horizMetric S y (Sum.inr p) (Sum.inr r)) x *
        killingFull S μ x (Sum.inr r) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcomm3 : (∑ R : Fin nP, pderiv (Sum.inl D) (fun y ↦ killingFull S μ y (Sum.inl R)) x *
      horizMetric S x (Sum.inr p) (Sum.inl R)) =
      ∑ R : Fin nP, horizMetric S x (Sum.inr p) (Sum.inl R) *
        pderiv (Sum.inl D) (fun y ↦ killingFull S μ y (Sum.inl R)) x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

/-- Appendix A relation `(D)` (`main.tex` line 1561):
$\tilde G^{\mathrm H}_{AR,q} K^R_\gamma + \tilde G^{\mathrm H}_{Ap,q} K^p_\gamma +
\tilde G^{\mathrm H}_{Ap} K^p_{\gamma,q} = 0$. -/
theorem pderiv_killingFull_mul_horizMetric_caseD (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (γ : Fin nG) (A : Fin nP) (q : Fin nV) :
    (∑ R : Fin nP, pderiv (Sum.inr q) (fun y ↦ horizMetric S y (Sum.inl A) (Sum.inl R)) x *
        killingFull S γ x (Sum.inl R)) +
      (∑ p : Fin nV, pderiv (Sum.inr q) (fun y ↦ horizMetric S y (Sum.inl A) (Sum.inr p)) x *
        killingFull S γ x (Sum.inr p)) +
      (∑ p : Fin nV, horizMetric S x (Sum.inl A) (Sum.inr p) *
        pderiv (Sum.inr q) (fun y ↦ killingFull S γ y (Sum.inr p)) x) = 0 := by
  have h := pderiv_killingFull_mul_horizMetric S hx γ (Sum.inl A) (Sum.inr q)
  have hsymm : ∀ R : Idx nP nV, pderiv (Sum.inr q) (fun y ↦ horizMetric S y R (Sum.inl A)) x =
      pderiv (Sum.inr q) (fun y ↦ horizMetric S y (Sum.inl A) R) x := fun R ↦
    pderiv_congr_of_eventuallyEq (Sum.inr q) <| by
      filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
      exact horizMetric_symm S ((mem_fullDomain S y).mp hy) R (Sum.inl A)
  have hK0 : ∀ R : Fin nP, pderiv (Sum.inr q) (fun y ↦ killingFull S γ y (Sum.inl R)) x = 0 :=
    fun R ↦ by
      have heq : (fun y ↦ killingFull S γ y (Sum.inl R)) =
          fun y ↦ S.killingP γ (coordP y) R := by ext y; simp
      rw [heq]; exact pderiv_comp_coordP_inr q (fun Q ↦ S.killingP γ Q R) x
  simp_rw [hsymm, horizMetric_symm S ((mem_fullDomain S x).mp hx) _ (Sum.inl A)] at h
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  simp only [hK0, zero_mul, Finset.sum_const_zero, zero_add] at h
  have hcomm1 : (∑ R : Fin nP, killingFull S γ x (Sum.inl R) *
      pderiv (Sum.inr q) (fun y ↦ horizMetric S y (Sum.inl A) (Sum.inl R)) x) =
      ∑ R : Fin nP, pderiv (Sum.inr q) (fun y ↦ horizMetric S y (Sum.inl A) (Sum.inl R)) x *
        killingFull S γ x (Sum.inl R) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcomm2 : (∑ p : Fin nV, killingFull S γ x (Sum.inr p) *
      pderiv (Sum.inr q) (fun y ↦ horizMetric S y (Sum.inl A) (Sum.inr p)) x) =
      ∑ p : Fin nV, pderiv (Sum.inr q) (fun y ↦ horizMetric S y (Sum.inl A) (Sum.inr p)) x *
        killingFull S γ x (Sum.inr p) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcomm3 : (∑ p : Fin nV, pderiv (Sum.inr q) (fun y ↦ killingFull S γ y (Sum.inr p)) x *
      horizMetric S x (Sum.inl A) (Sum.inr p)) =
      ∑ p : Fin nV, horizMetric S x (Sum.inl A) (Sum.inr p) *
        pderiv (Sum.inr q) (fun y ↦ killingFull S γ y (Sum.inr p)) x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

/-! ### 5. Adapted metric pseudoinverse & determinant and nonholonomic metric (Sections 2 & 3) -/

/-- Pseudoinverse identity $\tilde G^{\mathcal A \mathcal D} \tilde G_{\mathcal D \mathcal B} =
\mathrm{diag}(P_\perp, I_{n_G})$ (`main.tex` lines 357–364). -/
theorem adaptedMetricPseudoInv_mul_adaptedMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (uBar vBar : Matrix (Fin nG) (Fin nG) ℝ) (huv : vBar * uBar = 1) :
    adaptedMetricPseudoInv S x vBar * adaptedMetric S x uBar =
      Matrix.fromBlocks (projPPerp S x) 0 0 1 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  let P : Matrix (Idx nP nV) (Idx nP nV) ℝ := projPPerp S x
  let N : Matrix (Idx nP nV) (Idx nP nV) ℝ := projN S x
  let G : Matrix (Idx nP nV) (Idx nP nV) ℝ := metricFull S x
  let Gi : Matrix (Idx nP nV) (Idx nP nV) ℝ := metricFullInv S x
  let K : Matrix (Idx nP nV) (Fin nG) ℝ := Matrix.of fun D ν ↦ killingFull S ν x D
  let Λ : Matrix (Fin nG) (Idx nP nV) ℝ := Matrix.of fun μ E ↦ lambdaFull S x μ E
  have hGsymm : Gᵀ = G := by ext A B; exact metricFull_symm S hxP B A
  have hGinv_symm : Giᵀ = Gi := by ext A B; exact metricFullInv_symm S hxP B A
  have hGiG : Gi * G = 1 := metricFullInv_mul_metricFull S hxP
  have hd_eq : orbitMetric S x = Kᵀ * G * K := by
    ext μ ν
    rw [orbitMetric_eq_sum_killingFull]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, K, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hN_eq : N = 1 - K * Λ := by
    ext A B; simp [N, projN_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, K, Λ]
  have hΛK : Λ * K = 1 := by
    ext μ ν
    simpa [Matrix.mul_apply, Matrix.one_apply, Λ, K] using sum_lambdaFull_mul_killingFull S hx μ ν
  have hNK : N * K = 0 := by
    ext A ν
    simpa [Matrix.mul_apply, N, K] using projN_mul_killingFull S hx A ν
  have hΛP : Λ * P = 0 := by
    ext μ J
    simpa [Matrix.mul_apply, Λ, P] using sum_lambdaFull_mul_projPPerp S hx μ J
  have huv_comm : uBar * vBar = 1 := _root_.mul_eq_one_comm.mp huv
  have hvTuT : vBarᵀ * uBarᵀ = 1 := by
    rw [← Matrix.transpose_mul, huv_comm, Matrix.transpose_one]
  have hmid : Nᵀ * Pᵀ + Λᵀ * (vBarᵀ * uBarᵀ) * Kᵀ = 1 := by
    have hNP : Nᵀ * Pᵀ = Nᵀ := by
      rw [← Matrix.transpose_mul]; exact congrArg Matrix.transpose (projPPerp_mul_projN S hx)
    rw [hvTuT, Matrix.mul_one, hNP, hN_eq, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, sub_add_cancel]
  have hG_TR : (Matrix.of fun I α ↦ ∑ C, ∑ D, ∑ ν,
      projPPerp S x C I * metricFull S x C D * killingFull S ν x D * uBar ν α) =
      Pᵀ * G * K * uBar := by
    ext I α
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    conv_rhs => tactic => simp_rw [Finset.sum_mul]
    conv_lhs =>
      rw [sum_comm3]
      arg 2; ext ν; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun D _ ↦ ?_
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    dsimp only [P, G, K]; rw [Matrix.of_apply]
  have hH_TR : (Matrix.of fun I α ↦ ∑ E, ∑ F, ∑ μ,
      projN S x I E * metricFullInv S x E F * lambdaFull S x μ F * vBar α μ) =
      N * Gi * Λᵀ * vBarᵀ := by
    ext I α
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    conv_rhs => tactic => simp_rw [Finset.sum_mul]
    conv_lhs =>
      rw [sum_comm3]
      arg 2; ext μ; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun F _ ↦ ?_
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    dsimp only [N, Gi, Λ]; rw [Matrix.of_apply]
  have hH_BR : (Matrix.of fun β α ↦ ∑ E, ∑ F, ∑ μ, ∑ ν,
      metricFullInv S x E F * lambdaFull S x μ E * lambdaFull S x ν F * vBar β μ * vBar α ν) =
      vBar * Λ * Gi * Λᵀ * vBarᵀ := by
    ext β α
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    conv_rhs => tactic => simp_rw [Finset.sum_mul]
    conv_lhs =>
      rw [sum_comm4]
      arg 2; ext ν; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun F _ ↦ ?_
    refine Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    dsimp only [Gi, Λ]; rw [Matrix.of_apply, Matrix.of_apply]; ring
  have hG_BL : (Pᵀ * G * K * uBar)ᵀ = uBarᵀ * Kᵀ * G * P := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hGsymm, Matrix.mul_assoc]
  have hH_BL : (N * Gi * Λᵀ * vBarᵀ)ᵀ = vBar * Λ * Gi * Nᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hGinv_symm, Matrix.mul_assoc]
  have hadaptG : adaptedMetric S x uBar = Matrix.fromBlocks (Pᵀ * G * P)
      (Pᵀ * G * K * uBar) (uBarᵀ * Kᵀ * G * P) (uBarᵀ * Kᵀ * G * K * uBar) := by
    rw [adaptedMetric_def]
    change Matrix.fromBlocks (Pᵀ * G * P) _ _ _ = _
    rw [hG_TR, hG_BL, hd_eq]
    simp only [Matrix.mul_assoc]
  have hadaptH : adaptedMetricPseudoInv S x vBar = Matrix.fromBlocks (N * Gi * Nᵀ)
      (N * Gi * Λᵀ * vBarᵀ) (vBar * Λ * Gi * Nᵀ) (vBar * Λ * Gi * Λᵀ * vBarᵀ) := by
    rw [adaptedMetricPseudoInv_def, horizMetricInv_def]
    change Matrix.fromBlocks (N * Gi * Nᵀ) _ _ _ = _
    rw [hH_TR, hH_BL, hH_BR]
  rw [hadaptH, hadaptG, Matrix.fromBlocks_multiply]
  have hblock11 :
      N * Gi * Nᵀ * (Pᵀ * G * P) + N * Gi * Λᵀ * vBarᵀ * (uBarᵀ * Kᵀ * G * P) = P := by
    calc N * Gi * Nᵀ * (Pᵀ * G * P) + N * Gi * Λᵀ * vBarᵀ * (uBarᵀ * Kᵀ * G * P)
        = N * Gi * (Nᵀ * Pᵀ + Λᵀ * (vBarᵀ * uBarᵀ) * Kᵀ) * G * P := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = N * (Gi * G) * P := by rw [hmid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = N * P := by rw [hGiG, Matrix.mul_one]
      _ = P := projN_mul_projPPerp S hx
  have hblock12 :
      N * Gi * Nᵀ * (Pᵀ * G * K * uBar) +
        N * Gi * Λᵀ * vBarᵀ * (uBarᵀ * Kᵀ * G * K * uBar) = 0 := by
    calc N * Gi * Nᵀ * (Pᵀ * G * K * uBar) + N * Gi * Λᵀ * vBarᵀ * (uBarᵀ * Kᵀ * G * K * uBar)
        = N * Gi * (Nᵀ * Pᵀ + Λᵀ * (vBarᵀ * uBarᵀ) * Kᵀ) * G * K * uBar := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = N * (Gi * G) * K * uBar := by rw [hmid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (N * K) * uBar := by rw [hGiG, Matrix.mul_one]
      _ = 0 := by rw [hNK, Matrix.zero_mul]
  have hblock21 :
      vBar * Λ * Gi * Nᵀ * (Pᵀ * G * P) +
        vBar * Λ * Gi * Λᵀ * vBarᵀ * (uBarᵀ * Kᵀ * G * P) = 0 := by
    calc vBar * Λ * Gi * Nᵀ * (Pᵀ * G * P) +
          vBar * Λ * Gi * Λᵀ * vBarᵀ * (uBarᵀ * Kᵀ * G * P)
        = vBar * Λ * Gi * (Nᵀ * Pᵀ + Λᵀ * (vBarᵀ * uBarᵀ) * Kᵀ) * G * P := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = vBar * Λ * (Gi * G) * P := by rw [hmid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = vBar * (Λ * P) := by rw [hGiG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hΛP, Matrix.mul_zero]
  have hblock22 :
      vBar * Λ * Gi * Nᵀ * (Pᵀ * G * K * uBar) +
        vBar * Λ * Gi * Λᵀ * vBarᵀ * (uBarᵀ * Kᵀ * G * K * uBar) = 1 := by
    calc vBar * Λ * Gi * Nᵀ * (Pᵀ * G * K * uBar) +
          vBar * Λ * Gi * Λᵀ * vBarᵀ * (uBarᵀ * Kᵀ * G * K * uBar)
        = vBar * Λ * Gi * (Nᵀ * Pᵀ + Λᵀ * (vBarᵀ * uBarᵀ) * Kᵀ) * G * K * uBar := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = vBar * Λ * (Gi * G) * K * uBar := by
          rw [hmid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = vBar * (Λ * K) * uBar := by rw [hGiG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hΛK, Matrix.mul_one, huv]
  rw [hblock11, hblock12, hblock21, hblock22]

/-- Slice-projected horizontal Schur matrix $P_\perp^{\mathsf T} \tilde G^{\mathrm H} P_\perp$
(`main.tex` lines 373–378). -/
def horizSchurMatrix (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Idx nP nV) (Idx nP nV) ℝ :=
  (projPPerp S x)ᵀ * horizMetric S x * projPPerp S x

/-- Defining formula for `horizSchurMatrix`. -/
theorem horizSchurMatrix_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    horizSchurMatrix S x = (projPPerp S x)ᵀ * horizMetric S x * projPPerp S x := by
  rw [horizSchurMatrix]

/-- $\mathcal P\text{–}\mathcal P$ block of `horizSchurMatrix` (`main.tex` line 375). -/
@[simp] theorem horizSchurMatrix_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A B : Fin nP) :
    horizSchurMatrix S x (Sum.inl A) (Sum.inl B) =
      ∑ A' : Fin nP, ∑ B' : Fin nP,
        projPPerpP S x A' A * horizMetric S x (Sum.inl A') (Sum.inl B') * projPPerpP S x B' B := by
  rw [horizSchurMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [projPPerp_inr_inl, mul_zero, Finset.sum_const_zero, add_zero]
  simp_rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply, projPPerp_inr_inl,
    zero_mul, Finset.sum_const_zero, add_zero, projPPerp_inl_inl, Finset.sum_mul]
  exact Finset.sum_comm

/-- $\mathcal P\text{–}\mathcal V$ block of `horizSchurMatrix` (`main.tex` line 375). -/
@[simp] theorem horizSchurMatrix_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A : Fin nP) (b : Fin nV) :
    horizSchurMatrix S x (Sum.inl A) (Sum.inr b) =
      ∑ A' : Fin nP, projPPerpP S x A' A * horizMetric S x (Sum.inl A') (Sum.inr b) := by
  rw [horizSchurMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [projPPerp_inl_inr, projPPerp_inr_inr, mul_ite, mul_one, mul_zero,
    Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [Matrix.transpose_apply]

/-- $\mathcal V\text{–}\mathcal P$ block of `horizSchurMatrix` (`main.tex` line 376). -/
@[simp] theorem horizSchurMatrix_inr_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (b : Fin nV) (B : Fin nP) :
    horizSchurMatrix S x (Sum.inr b) (Sum.inl B) =
      ∑ B' : Fin nP, projPPerpP S x B' B * horizMetric S x (Sum.inr b) (Sum.inl B') := by
  rw [horizSchurMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [projPPerp_inr_inl, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun B' _ ↦ ?_
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [Matrix.transpose_apply, mul_comm]

/-- $\mathcal V\text{–}\mathcal V$ block of `horizSchurMatrix` (`main.tex` line 376). -/
@[simp] theorem horizSchurMatrix_inr_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a b : Fin nV) :
    horizSchurMatrix S x (Sum.inr a) (Sum.inr b) = horizMetric S x (Sum.inr a) (Sum.inr b) := by
  rw [horizSchurMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [projPPerp_inl_inr, projPPerp_inr_inr, mul_ite, mul_one, mul_zero,
    Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [Matrix.transpose_apply]

/-- Determinant factorization of `adaptedMetric`:
$\det \tilde G_{\mathcal A \mathcal B} = (\det d_{\mu\nu})(\det \bar u^\mu_\nu)^2 H$
(`main.tex` line 369). -/
theorem det_adaptedMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (uBar : Matrix (Fin nG) (Fin nG) ℝ) (hu : IsUnit uBar) :
    (adaptedMetric S x uBar).det =
      (orbitMetric S x).det * uBar.det ^ 2 * (horizSchurMatrix S x).det := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  let P : Matrix (Idx nP nV) (Idx nP nV) ℝ := projPPerp S x
  let G : Matrix (Idx nP nV) (Idx nP nV) ℝ := metricFull S x
  let K : Matrix (Idx nP nV) (Fin nG) ℝ := Matrix.of fun D ν ↦ killingFull S ν x D
  have hGsymm : Gᵀ = G := by ext A B; exact metricFull_symm S hxP B A
  have hG_TR : (Matrix.of fun I α ↦ ∑ C, ∑ D, ∑ ν,
      projPPerp S x C I * metricFull S x C D * killingFull S ν x D * uBar ν α) =
      Pᵀ * G * K * uBar := by
    ext I α
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    conv_rhs => tactic => simp_rw [Finset.sum_mul]
    conv_lhs =>
      rw [sum_comm3]
      arg 2; ext ν; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun D _ ↦ ?_
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    dsimp only [P, G, K]; rw [Matrix.of_apply]
  have hG_BL : (Pᵀ * G * K * uBar)ᵀ = uBarᵀ * Kᵀ * G * P := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hGsymm, Matrix.mul_assoc]
  have hd_eq : orbitMetric S x = Kᵀ * G * K := by
    ext μ ν
    rw [orbitMetric_eq_sum_killingFull]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, K, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_comm
  let D : Matrix (Fin nG) (Fin nG) ℝ := uBarᵀ * orbitMetric S x * uBar
  have huT_unit : IsUnit uBarᵀ := (Matrix.isUnit_iff_isUnit_det uBarᵀ).mpr <| by
    simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det uBar).mp hu
  have hD_unit : IsUnit D := (huT_unit.mul (isUnit_orbitMetric S hxP)).mul hu
  let _ : Invertible D :=
    Matrix.invertibleOfIsUnitDet D ((Matrix.isUnit_iff_isUnit_det D).mp hD_unit)
  have hd_unit : IsUnit (orbitMetric S x) := isUnit_orbitMetric S hxP
  have hDinv : D⁻¹ = uBar⁻¹ * orbitMetricInv S x * (uBarᵀ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    have hu_inv : uBar * uBar⁻¹ = 1 :=
      Matrix.mul_nonsing_inv uBar ((Matrix.isUnit_iff_isUnit_det uBar).mp hu)
    have huT_inv : uBarᵀ * (uBarᵀ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv uBarᵀ ((Matrix.isUnit_iff_isUnit_det uBarᵀ).mp huT_unit)
    have hd_inv : orbitMetric S x * orbitMetricInv S x = 1 :=
      orbitMetric_mul_orbitMetricInv S hxP
    calc D * (uBar⁻¹ * orbitMetricInv S x * (uBarᵀ)⁻¹)
        = uBarᵀ * orbitMetric S x * (uBar * uBar⁻¹) * orbitMetricInv S x * (uBarᵀ)⁻¹ := by
          simp only [D, Matrix.mul_assoc]
      _ = uBarᵀ * (orbitMetric S x * orbitMetricInv S x) * (uBarᵀ)⁻¹ := by
          rw [hu_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hd_inv, Matrix.mul_one, huT_inv]
  have hadapt : adaptedMetric S x uBar = Matrix.fromBlocks (Pᵀ * G * P)
      (Pᵀ * G * K * uBar) (uBarᵀ * Kᵀ * G * P) D := by
    rw [adaptedMetric_def]
    change Matrix.fromBlocks (Pᵀ * G * P) _ _ D = _
    rw [hG_TR, hG_BL]
  have hH_eq : horizMetric S x = G - G * K * orbitMetricInv S x * Kᵀ * G := by
    ext A B
    rw [horizMetric_apply]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, K, Matrix.of_apply]
    congr 1
    conv_rhs => tactic => simp_rw [Finset.sum_mul]
    conv_lhs =>
      rw [sum_comm4]
      arg 2; ext R; rw [Finset.sum_comm]
  have hschur : Pᵀ * G * P - (Pᵀ * G * K * uBar) * D⁻¹ * (uBarᵀ * Kᵀ * G * P) =
      horizSchurMatrix S x := by
    have hu_inv : uBar * uBar⁻¹ = 1 :=
      Matrix.mul_nonsing_inv uBar ((Matrix.isUnit_iff_isUnit_det uBar).mp hu)
    have huT_inv : (uBarᵀ)⁻¹ * uBarᵀ = 1 :=
      Matrix.nonsing_inv_mul uBarᵀ ((Matrix.isUnit_iff_isUnit_det uBarᵀ).mp huT_unit)
    rw [hDinv]
    calc Pᵀ * G * P - Pᵀ * G * K * uBar * (uBar⁻¹ * orbitMetricInv S x * (uBarᵀ)⁻¹) *
          (uBarᵀ * Kᵀ * G * P)
        = Pᵀ * G * P - Pᵀ * G * K * (uBar * uBar⁻¹) * orbitMetricInv S x *
            ((uBarᵀ)⁻¹ * uBarᵀ) * Kᵀ * G * P := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * (G - G * K * orbitMetricInv S x * Kᵀ * G) * P := by
          rw [hu_inv, huT_inv, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      _ = horizSchurMatrix S x := by rw [← hH_eq, horizSchurMatrix_def]
  rw [hadapt, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, hschur]
  have hDdet : D.det = (orbitMetric S x).det * uBar.det ^ 2 := by
    simp only [D, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hDdet]

/-- Nonholonomic metric tensor $\check G_{\mathcal A \mathcal B}(Q^*, \tilde f, a) =
\mathrm{diag}(\tilde G^{\mathrm H}_{\tilde A \tilde B}, \tilde d_{\alpha\beta})$
(`main.tex` lines 512–531). -/
def nonholonomicMetric (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G) :
    Matrix (BundleIdx nP nV nG) (BundleIdx nP nV nG) ℝ :=
  Matrix.fromBlocks (horizMetric S x) 0 0 (twistedMetric S.basis (orbitMetric S x) a)

/-- Defining formula for `nonholonomicMetric`. -/
theorem nonholonomicMetric_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G) :
    nonholonomicMetric S x a =
      Matrix.fromBlocks (horizMetric S x) 0 0 (twistedMetric S.basis (orbitMetric S x) a) := by
  rw [nonholonomicMetric]

/-- Horizontal–horizontal block of `nonholonomicMetric`. -/
@[simp] theorem nonholonomicMetric_inl_inl (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G) (I J : Idx nP nV) :
    nonholonomicMetric S x a (Sum.inl I) (Sum.inl J) = horizMetric S x I J := by
  rw [nonholonomicMetric, Matrix.fromBlocks_apply₁₁]

/-- Horizontal–vertical block of `nonholonomicMetric` vanishes. -/
@[simp] theorem nonholonomicMetric_inl_inr (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G) (I : Idx nP nV) (α : Fin nG) :
    nonholonomicMetric S x a (Sum.inl I) (Sum.inr α) = 0 := by
  rw [nonholonomicMetric, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

/-- Vertical–horizontal block of `nonholonomicMetric` vanishes. -/
@[simp] theorem nonholonomicMetric_inr_inl (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G) (α : Fin nG) (J : Idx nP nV) :
    nonholonomicMetric S x a (Sum.inr α) (Sum.inl J) = 0 := by
  rw [nonholonomicMetric, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- Vertical–vertical block of `nonholonomicMetric`. -/
@[simp] theorem nonholonomicMetric_inr_inr (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G) (α β : Fin nG) :
    nonholonomicMetric S x a (Sum.inr α) (Sum.inr β) =
      twistedMetric S.basis (orbitMetric S x) a α β := by
  rw [nonholonomicMetric, Matrix.fromBlocks_apply₂₂]

/-- Nonholonomic metric pseudoinverse $\check G^{\mathcal A \mathcal B}(Q^*, \tilde f, a) =
\mathrm{diag}(h^{\tilde A \tilde B}, \tilde d^{\alpha\beta})$
(`main.tex` lines 550–566). -/
def nonholonomicMetricPseudoInv (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G) :
    Matrix (BundleIdx nP nV nG) (BundleIdx nP nV nG) ℝ :=
  Matrix.fromBlocks (horizMetricInv S x) 0 0 (twistedMetricInv S.basis (orbitMetricInv S x) a)

/-- Defining formula for `nonholonomicMetricPseudoInv`. -/
theorem nonholonomicMetricPseudoInv_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) :
    nonholonomicMetricPseudoInv S x a =
      Matrix.fromBlocks (horizMetricInv S x) 0 0
        (twistedMetricInv S.basis (orbitMetricInv S x) a) := by
  rw [nonholonomicMetricPseudoInv]

/-- Horizontal–horizontal block of `nonholonomicMetricPseudoInv`. -/
@[simp] theorem nonholonomicMetricPseudoInv_inl_inl (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G) (I J : Idx nP nV) :
    nonholonomicMetricPseudoInv S x a (Sum.inl I) (Sum.inl J) = horizMetricInv S x I J := by
  rw [nonholonomicMetricPseudoInv, Matrix.fromBlocks_apply₁₁]

/-- Horizontal–vertical block of `nonholonomicMetricPseudoInv` vanishes. -/
@[simp] theorem nonholonomicMetricPseudoInv_inl_inr (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G) (I : Idx nP nV) (α : Fin nG) :
    nonholonomicMetricPseudoInv S x a (Sum.inl I) (Sum.inr α) = 0 := by
  rw [nonholonomicMetricPseudoInv, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

/-- Vertical–horizontal block of `nonholonomicMetricPseudoInv` vanishes. -/
@[simp] theorem nonholonomicMetricPseudoInv_inr_inl (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G) (α : Fin nG) (J : Idx nP nV) :
    nonholonomicMetricPseudoInv S x a (Sum.inr α) (Sum.inl J) = 0 := by
  rw [nonholonomicMetricPseudoInv, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- Vertical–vertical block of `nonholonomicMetricPseudoInv`. -/
@[simp] theorem nonholonomicMetricPseudoInv_inr_inr (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G) (α β : Fin nG) :
    nonholonomicMetricPseudoInv S x a (Sum.inr α) (Sum.inr β) =
      twistedMetricInv S.basis (orbitMetricInv S x) a α β := by
  rw [nonholonomicMetricPseudoInv, Matrix.fromBlocks_apply₂₂]

/-- Nonholonomic metric orthogonality condition $\check G^{\mathcal A \mathcal B}
\check G_{\mathcal B \mathcal D} = \mathrm{diag}(N, I_{n_G})$ (`main.tex` lines 571–584). -/
theorem nonholonomicMetricPseudoInv_mul_nonholonomicMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    nonholonomicMetricPseudoInv S x a * nonholonomicMetric S x a =
      Matrix.fromBlocks (projN S x) 0 0 1 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  rw [nonholonomicMetricPseudoInv_def, nonholonomicMetric_def, Matrix.fromBlocks_multiply]
  simp [horizMetricInv_mul_horizMetric S hx,
    twistedMetricInv_mul_twistedMetric S.basis (orbitMetricInv_mul_orbitMetric S hxP) a]

end Projectors

end Papers.arxiv_2302_06095

end
