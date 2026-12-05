module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.LinearAlgebra.BilinearForm.LorentzianSpectrum
public import Papers.arxiv_2302_07997.Spacetime

import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Minkowski Spacetime Metric and 4D Weyl-Squared Curvature Identity

This module constructs the smooth 4D Minkowski pseudo-Riemannian metric `minkowskiMetric4`,
establishes its vanishing curvature and agreement with `-LinearMap.BilinForm.lorentzForm ℝ 3`, and
proves the 4-dimensional Weyl-squared curvature identity (`eq01`) of Escalante and Zavala-Pérez
(`arXiv:2302.07997v1`).

## Main declarations

- `Papers.arxiv_2302_07997.minkowskiBilin4_eq_neg_lorentzForm`: comparison with `lorentzForm ℝ 3`.
- `Papers.arxiv_2302_07997.minkowskiMetric4`: smooth nondegenerate 4D Minkowski metric.
- `Papers.arxiv_2302_07997.minkowskiMetric4_curvature_vanishes`: vanishing Riemann, Ricci,
  scalar, and Weyl curvature on flat 4D Minkowski spacetime.
- `Papers.arxiv_2302_07997.bilinContractInner`, `tensor4ContractInner`: metric contractions.
- `Papers.arxiv_2302_07997.weylTensor_contractSq_eq_four_dim`: 4D Weyl-squared identity
  `C_{αβμν} C^{αβμν} = R_{αβμν} R^{αβμν} - 2 R_{μν} R^{μν} + (1/3) R²` (`eq01`).

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Sections 1–2:
- Section 1 (`(-,+,+,+)` metric convention): `minkowskiBilin4_eq_neg_lorentzForm`,
  `minkowskiMetric4`, `minkowskiMetric4_curvature_vanishes`.
- `\label{eq01}`: `weylTensor_contractSq_eq_four_dim`.

## Formalization Notes

None for the nonlinear identity `\label{eq01}`.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold
open scoped ContDiff Manifold

public section

/-! ### 1. Lorentzian Form Comparison and Flat 4D Minkowski Metric -/

/-- The mostly-positive Minkowski bilinear form equals the negation of the canonical
`(+, -, -, -)` `lorentzForm ℝ 3` from `PaperLib`. -/
theorem minkowskiBilin4_eq_neg_lorentzForm (u v : Spacetime) :
    minkowskiBilin4 u v =
      -(LinearMap.BilinForm.lorentzForm ℝ 3
        (u 0, fun i ↦ u i.succ) (v 0, fun i ↦ v i.succ)) := by
  simp only [minkowskiBilin4_apply, LinearMap.BilinForm.lorentzForm_apply,
    Fin.sum_univ_three]
  change -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 =
    -(u 0 * v 0 - (u 1 * v 1 + u 2 * v 2 + u 3 * v 3))
  ring

/-- Flat 4D Minkowski spacetime as a smooth nondegenerate pseudo-Riemannian metric on
`Spacetime`. -/
def minkowskiMetric4 :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Spacetime)) (M := Spacetime) where
  toContMDiffSection :=
    ⟨fun _ ↦ minkowskiBilin4CLM, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := Spacetime) (V := TangentSpace 𝓘(ℝ, Spacetime))
        (F₂ := Spacetime →L[ℝ] ℝ)
        (W := fun x ↦ TangentSpace 𝓘(ℝ, Spacetime) x →L[ℝ] ℝ)
        (c := fun _ ↦ minkowskiBilin4CLM) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, Spacetime) x →L[ℝ] ℝ := minkowskiBilin4CLM u
      change ((trivializationAt (Spacetime →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, Spacetime) y →L[ℝ] ℝ) a).continuousLinearMapAt
        ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply,
        Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only
      rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm _ := minkowskiBilin4CLM_isSymm
  nondegenerate _ := minkowskiBilin4CLM_nondegenerate

@[simp]
theorem minkowskiMetric4_apply (x : Spacetime)
    (u v : TangentSpace 𝓘(ℝ, Spacetime) x) :
    minkowskiMetric4 x u v = minkowskiBilin4CLM u v := by rfl

private lemma isLeviCivitaConnection_minkowskiMetric4_flat :
    minkowskiMetric4.IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Spacetime) Spacetime) := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Spacetime) Spacetime
  have hcompat : minkowskiMetric4.IsMetricCompatible cov0 := by
    rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro x Y Z hY hZ v
    have hfY : DifferentiableAt ℝ Y x :=
      (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (V := Y)).1 hY
    have hfZ : DifferentiableAt ℝ Z x :=
      (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (V := Z)).1 hZ
    have hd := (minkowskiBilin4CLM.isBoundedBilinearMap.hasFDerivAt
      (p := (Y x, Z x))).comp x (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
    have hY' := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (x := x) hfY v
    have hZ' := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (x := x) hfZ v
    have hfun : (fun y ↦ minkowskiMetric4 y (Y y) (Z y)) =
        (fun p : Spacetime × Spacetime ↦ minkowskiBilin4CLM p.1 p.2) ∘
          fun y ↦ (Y y, Z y) := rfl
    rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply]
    change minkowskiBilin4CLM (Y x) (fderiv ℝ Z x v) +
        minkowskiBilin4CLM (fderiv ℝ Y x v) (Z x) =
      minkowskiBilin4CLM (cov0 Y x v) (Z x) + minkowskiBilin4CLM (Y x) (cov0 Z x v)
    change cov0 Y x v = fderiv ℝ Y x v at hY'
    change cov0 Z x v = fderiv ℝ Z x v at hZ'
    rw [hY', hZ', add_comm]
  exact ⟨hcompat, CovariantDerivative.torsion_leviCivitaConnection_eq_zero _⟩

/-- The intrinsic Levi-Civita connection of `minkowskiMetric4` has vanishing Riemann, Ricci,
scalar, and Weyl curvature everywhere on 4D Minkowski spacetime. -/
theorem minkowskiMetric4_curvature_vanishes (x : Spacetime) :
    minkowskiMetric4.riemannTensor minkowskiMetric4.leviCivitaConnection x = 0 ∧
      minkowskiMetric4.leviCivitaConnection.ricciTensor x = 0 ∧
      minkowskiMetric4.scalarCurvature minkowskiMetric4.leviCivitaConnection x = 0 ∧
      minkowskiMetric4.weylTensor minkowskiMetric4.leviCivitaConnection x = 0 := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Spacetime) Spacetime
  have hcurv : minkowskiMetric4.leviCivitaConnection.curvatureTensor x = 0 := by
    ext u v w
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, Spacetime) Spacetime ∞ u
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, Spacetime) Spacetime ∞ v
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, Spacetime) Spacetime ∞ w
    have hlc := minkowskiMetric4.isLeviCivitaConnection_leviCivitaConnection
    have hfl := isLeviCivitaConnection_minkowskiMetric4_flat
    rw [minkowskiMetric4.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
      curvatureOperator_apply]
    have hYZ := funext fun y ↦ hlc.uniqueness hfl (hZ.mdifferentiableAt (by simp)) (Y y)
    have hXZ := funext fun y ↦ hlc.uniqueness hfl (hZ.mdifferentiableAt (by simp)) (X y)
    rw [hYZ, hXZ,
      hlc.uniqueness hfl ((cov0.contMDiff_apply hY hZ).mdifferentiableAt (by simp)) (X x),
      hlc.uniqueness hfl ((cov0.contMDiff_apply hX hZ).mdifferentiableAt (by simp)) (Y x),
      hlc.uniqueness hfl (hZ.mdifferentiableAt (by simp))
        (VectorField.mlieBracket 𝓘(ℝ, Spacetime) X Y x),
      ← curvatureOperator_apply, ← cov0.curvatureTensor_apply x hX hY hZ,
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space x,
      LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  have hric : minkowskiMetric4.leviCivitaConnection.ricciTensor x = 0 :=
    CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x hcurv
  have hriem : minkowskiMetric4.riemannTensor minkowskiMetric4.leviCivitaConnection x = 0 := by
    ext u v w z
    simp [TauCeti.Manifold.ContMDiffNondegenerateMetric.riemannTensor_apply, hcurv]
  exact ⟨hriem, hric,
    minkowskiMetric4.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ x hcurv,
    minkowskiMetric4.weylTensor_eq_zero_of_curvatureTensor_eq_zero _ x hcurv⟩

/-! ### 2. Four-Dimensional Weyl-Squared Curvature Identity (eq01) -/

section WeylAction4D

/-- Contraction inner product of two bilinear forms `A, B` wrt a nondegenerate form `G` and
basis `b` (`A_{ab} B^{ab}`). -/
def bilinContractInner {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] (G : LinearMap.BilinForm ℝ V) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (A B : LinearMap.BilinForm ℝ V) : ℝ :=
  ∑ i, ∑ j, A (b i) (b j) * B (G.dualBasis hnd b i) (G.dualBasis hnd b j)

/-- Contraction inner product of two `(0, 4)` tensors `T₁, T₂` wrt a nondegenerate form `G` and
basis `b` (`T₁_{abcd} T₂^{abcd}`). -/
def tensor4ContractInner {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] (G : LinearMap.BilinForm ℝ V) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V)
    (T₁ T₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    T₁ (b i) (b j) (b k) (b l) *
      T₂ (G.dualBasis hnd b i) (G.dualBasis hnd b j) (G.dualBasis hnd b k) (G.dualBasis hnd b l)

private lemma eq_sum_dualBasis_vecs {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (v : V) :
    (∑ j, G v (b j) • G.dualBasis hnd b j = v) ∧
      (∑ j, G (G.dualBasis hnd b j) v • b j = v) := by
  refine ⟨?_, ?_⟩
  · have hd (j : ι) : G v (b j) = (G.dualBasis hnd b).repr v j := by
      conv_lhs => rw [← (G.dualBasis hnd b).sum_repr v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.BilinForm.apply_dualBasis_left, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hd]; exact (G.dualBasis hnd b).sum_repr v
  · have hb (j : ι) : G (G.dualBasis hnd b j) v = b.repr v j := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, smul_eq_mul, LinearMap.BilinForm.apply_dualBasis_left,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hb]; exact b.sum_repr v

private lemma sum_mul_dualBasis_eq {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (φ : V →ₗ[ℝ] ℝ) (v : V) :
    ∑ j, φ (b j) * G (G.dualBasis hnd b j) v = φ v := by
  have hv := (eq_sum_dualBasis_vecs G hnd b v).2
  conv_rhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private lemma sum_dualBasis_mul_eq {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hG : G.IsSymm) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (φ : V →ₗ[ℝ] ℝ) (v : V) :
    ∑ j, φ (G.dualBasis hnd b j) * G (b j) v = φ v := by
  have hv := (eq_sum_dualBasis_vecs G hnd b v).1
  conv_rhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hG.eq (b j) v, mul_comm]

private lemma bilinContractInner_eq_sum_dual_left {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hG : G.IsSymm) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (A B : LinearMap.BilinForm ℝ V) :
    bilinContractInner G hnd b A B =
      ∑ i, ∑ j, A (G.dualBasis hnd b i) (G.dualBasis hnd b j) * B (b i) (b j) := by
  unfold bilinContractInner
  let db := G.dualBasis hnd b
  have hexp (C : LinearMap.BilinForm ℝ V) (i j : ι) : C (b i) (b j) =
      ∑ p, ∑ q, (G (b i) (b p) * G (b j) (b q)) * C (db p) (db q) := by
    have hp := (eq_sum_dualBasis_vecs G hnd b (b i)).1
    have hq := (eq_sum_dualBasis_vecs G hnd b (b j)).1
    conv_lhs => rw [← hp, ← hq]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      dsimp only [db]; ring
  have h1 (i j : ι) : A (b i) (b j) =
      ∑ p, ∑ q, (G (b i) (b p) * G (b j) (b q)) * A (db p) (db q) := hexp A i j
  have h2 (p q : ι) : B (b p) (b q) =
      ∑ i, ∑ j, (G (b i) (b p) * G (b j) (b q)) * B (db i) (db j) := by
    rw [hexp B p q]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hG.eq (b p) (b i), hG.eq (b q) (b j)]
  calc ∑ i, ∑ j, A (b i) (b j) * B (db i) (db j)
      = ∑ i, ∑ j, (∑ p, ∑ q, (G (b i) (b p) * G (b j) (b q)) * A (db p) (db q)) *
          B (db i) (db j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [h1 i j]
    _ = ∑ i, ∑ j, ∑ p, ∑ q,
          A (db p) (db q) * ((G (b i) (b p) * G (b j) (b q)) * B (db i) (db j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ p, ∑ q, ∑ i, ∑ j,
          A (db p) (db q) * ((G (b i) (b p) * G (b j) (b q)) * B (db i) (db j)) := by
          conv_lhs =>
            arg 2; ext i; rw [Finset.sum_comm]
            arg 2; ext p; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    _ = ∑ p, ∑ q, A (db p) (db q) * B (b p) (b q) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [h2 p q, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

private lemma bilinContractInner_comm {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hG : G.IsSymm) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (A B : LinearMap.BilinForm ℝ V) :
    bilinContractInner G hnd b A B = bilinContractInner G hnd b B A := by
  rw [bilinContractInner_eq_sum_dual_left G hG hnd b A B]
  unfold bilinContractInner
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma bilinContractInner_self_right {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hG : G.IsSymm) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (A : LinearMap.BilinForm ℝ V) :
    bilinContractInner G hnd b A G = G.metricTrace hnd A := by
  unfold bilinContractInner
  calc ∑ i, ∑ j, A (b i) (b j) * G (G.dualBasis hnd b i) (G.dualBasis hnd b j)
      = ∑ i, ∑ j, A (b i) (b j) * G (G.dualBasis hnd b j) (G.dualBasis hnd b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hG.eq]
    _ = ∑ i, A (b i) (G.dualBasis hnd b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact sum_mul_dualBasis_eq G hnd b (A (b i)) (G.dualBasis hnd b i)
    _ = G.metricTrace hnd A := by
          rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm hG hnd A b]

private lemma bilinContractInner_add_left {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (A₁ A₂ B : LinearMap.BilinForm ℝ V) :
    bilinContractInner G hnd b (A₁ + A₂) B =
      bilinContractInner G hnd b A₁ B + bilinContractInner G hnd b A₂ B := by
  simp only [bilinContractInner, LinearMap.add_apply, add_mul, Finset.sum_add_distrib]

private lemma bilinContractInner_smul_left {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (c : ℝ) (A B : LinearMap.BilinForm ℝ V) :
    bilinContractInner G hnd b (c • A) B = c * bilinContractInner G hnd b A B := by
  simp only [bilinContractInner, LinearMap.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma bilinContractInner_sub_left {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (A₁ A₂ B : LinearMap.BilinForm ℝ V) :
    bilinContractInner G hnd b (A₁ - A₂) B =
      bilinContractInner G hnd b A₁ B - bilinContractInner G hnd b A₂ B := by
  simp only [bilinContractInner, LinearMap.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma bilinContractInner_smul_right {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (c : ℝ) (A B : LinearMap.BilinForm ℝ V) :
    bilinContractInner G hnd b A (c • B) = c * bilinContractInner G hnd b A B := by
  simp only [bilinContractInner, LinearMap.smul_apply, smul_eq_mul, mul_left_comm,
    ← Finset.mul_sum]

private lemma bilinContractInner_sub_right {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (A B₁ B₂ : LinearMap.BilinForm ℝ V) :
    bilinContractInner G hnd b A (B₁ - B₂) =
      bilinContractInner G hnd b A B₁ - bilinContractInner G hnd b A B₂ := by
  simp only [bilinContractInner, LinearMap.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma tensor4ContractInner_sub_left {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (T₁ T₂ S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    tensor4ContractInner G hnd b (T₁ - T₂) S =
      tensor4ContractInner G hnd b T₁ S - tensor4ContractInner G hnd b T₂ S := by
  simp only [tensor4ContractInner, LinearMap.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma tensor4ContractInner_sub_right {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (T S₁ S₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    tensor4ContractInner G hnd b T (S₁ - S₂) =
      tensor4ContractInner G hnd b T S₁ - tensor4ContractInner G hnd b T S₂ := by
  simp only [tensor4ContractInner, LinearMap.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma sum4_pair_il {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ι → ℝ) (g h : ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l * (g i l * h j k)) =
      ∑ i, ∑ l, g i l * ∑ j, ∑ k, f i j k l * h j k := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ j, ∑ k, ∑ l, f i j k l * (g i l * h j k)
      = ∑ j, ∑ l, ∑ k, f i j k l * (g i l * h j k) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ k, g i l * (f i j k l * h j k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ l, g i l * ∑ j, ∑ k, f i j k l * h j k := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp_rw [← Finset.mul_sum]

private lemma sum4_pair_jk {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ι → ℝ) (g h : ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l * (g j k * h i l)) =
      ∑ j, ∑ k, g j k * ∑ i, ∑ l, f i j k l * h i l := by
  calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l * (g j k * h i l)
      = ∑ j, ∑ i, ∑ k, ∑ l, f i j k l * (g j k * h i l) := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, ∑ l, g j k * (f i j k l * h i l) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ j, ∑ k, g j k * ∑ i, ∑ l, f i j k l * h i l := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [← Finset.mul_sum]

private lemma sum4_pair_ik {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ι → ℝ) (g h : ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l * (g i k * h j l)) =
      ∑ i, ∑ k, g i k * ∑ j, ∑ l, f i j k l * h j l := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma sum4_pair_jl {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ι → ℝ) (g h : ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l * (g j l * h i k)) =
      ∑ j, ∑ l, g j l * ∑ i, ∑ k, f i j k l * h i k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ∑ i, ∑ k, ∑ l, f i j k l * (g j l * h i k)
      = ∑ i, ∑ l, ∑ k, f i j k l * (g j l * h i k) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ k, g j l * (f i j k l * h i k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ l, g j l * ∑ i, ∑ k, f i j k l * h i k := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp_rw [← Finset.mul_sum]

private lemma tensor4ContractInner_kulkarniNomizu {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hG : G.IsSymm) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (P : LinearMap.BilinForm ℝ V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hT1 : ∀ u v w z, T u v w z = -T v u w z)
    (hT2 : ∀ u v w z, T u v w z = -T u v z w)
    (hTswap : ∀ u v w z, T u v w z = T w z u v)
    (trT : LinearMap.BilinForm ℝ V) (htrS : trT.IsSymm)
    (htr : ∀ u v, trT u v = ∑ j, T (G.dualBasis hnd b j) u v (b j)) :
    tensor4ContractInner G hnd b T (kulkarniNomizu P G) =
      4 * bilinContractInner G hnd b trT P := by
  let db := G.dualBasis hnd b
  have htrace_aux (u v : V) : ∑ j, T u (b j) (db j) v = trT v u := by
    rw [htr v u]
    exact Finset.sum_congr rfl fun j _ ↦ hTswap u (b j) (db j) v
  have hmain_step (u w : V) :
      ∑ j, ∑ k, T u (b j) (b k) w * G (db j) (db k) = trT w u := by
    calc ∑ j, ∑ k, T u (b j) (b k) w * G (db j) (db k)
        = ∑ j, ∑ k, ((T u (b j)).flip w) (b k) * G (db k) (db j) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hG.eq (db j) (db k)]; rfl
      _ = ∑ j, T u (b j) (db j) w := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact sum_mul_dualBasis_eq G hnd b ((T u (b j)).flip w) (db j)
      _ = trT w u := htrace_aux u w
  have hstep2 (u w : V) :
      ∑ j, ∑ l, T u (b j) w (b l) * G (db j) (db l) = -trT w u := by
    calc ∑ j, ∑ l, T u (b j) w (b l) * G (db j) (db l)
        = ∑ j, ∑ l, (-T u (b j) (b l) w) * G (db j) (db l) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hT2 u (b j) w (b l)]
      _ = -(∑ j, ∑ l, T u (b j) (b l) w * G (db j) (db l)) := by
          simp_rw [neg_mul, Finset.sum_neg_distrib]
      _ = -trT w u := by rw [hmain_step u w]
  unfold tensor4ContractInner
  have hKN (a c d e : V) :
      kulkarniNomizu P G a c d e =
        P a e * G c d + P c d * G a e - P a d * G c e - P c e * G a d := by
    simp [kulkarniNomizu_apply]
  have hsplit :
      (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b j) (b k) (b l) *
        kulkarniNomizu P G (db i) (db j) (db k) (db l)) =
      (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b j) (b k) (b l) * (P (db i) (db l) * G (db j) (db k))) +
      (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b j) (b k) (b l) * (P (db j) (db k) * G (db i) (db l))) -
      (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b j) (b k) (b l) * (P (db i) (db k) * G (db j) (db l))) -
      (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b j) (b k) (b l) * (P (db j) (db l) * G (db i) (db k))) := by
    simp_rw [hKN, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit]
  have ht1 :
      (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b j) (b k) (b l) * (P (db i) (db l) * G (db j) (db k))) =
        bilinContractInner G hnd b trT P := by
    rw [sum4_pair_il (fun i j k l ↦ T (b i) (b j) (b k) (b l))
      (fun i l ↦ P (db i) (db l)) (fun j k ↦ G (db j) (db k))]
    calc ∑ i, ∑ l, P (db i) (db l) * ∑ j, ∑ k, T (b i) (b j) (b k) (b l) * G (db j) (db k)
        = ∑ i, ∑ l, P (db i) (db l) * trT (b l) (b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hmain_step (b i) (b l)]
      _ = ∑ i, ∑ l, trT (b i) (b l) * P (db i) (db l) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [htrS.eq, mul_comm]
      _ = bilinContractInner G hnd b trT P := rfl
  have ht2 :
      (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b j) (b k) (b l) * (P (db j) (db k) * G (db i) (db l))) =
        bilinContractInner G hnd b trT P := by
    rw [sum4_pair_jk (fun i j k l ↦ T (b i) (b j) (b k) (b l))
      (fun j k ↦ P (db j) (db k)) (fun i l ↦ G (db i) (db l))]
    have hinner (j k : ι) :
        ∑ i, ∑ l, T (b i) (b j) (b k) (b l) * G (db i) (db l) = trT (b k) (b j) := by
      calc ∑ i, ∑ l, T (b i) (b j) (b k) (b l) * G (db i) (db l)
          = ∑ i, ∑ l, T (b j) (b i) (b l) (b k) * G (db i) (db l) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hT1 (b i) (b j) (b k) (b l), hT2 (b j) (b i) (b k) (b l)]; ring
        _ = trT (b k) (b j) := hmain_step (b j) (b k)
    calc ∑ j, ∑ k, P (db j) (db k) *
            ∑ i, ∑ l, T (b i) (b j) (b k) (b l) * G (db i) (db l)
        = ∑ j, ∑ k, P (db j) (db k) * trT (b k) (b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hinner j k]
      _ = bilinContractInner G hnd b trT P := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [htrS.eq, mul_comm]
  have ht3 :
      (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b j) (b k) (b l) * (P (db i) (db k) * G (db j) (db l))) =
        -bilinContractInner G hnd b trT P := by
    rw [sum4_pair_ik (fun i j k l ↦ T (b i) (b j) (b k) (b l))
      (fun i k ↦ P (db i) (db k)) (fun j l ↦ G (db j) (db l))]
    calc ∑ i, ∑ k, P (db i) (db k) *
            ∑ j, ∑ l, T (b i) (b j) (b k) (b l) * G (db j) (db l)
        = ∑ i, ∑ k, P (db i) (db k) * (-trT (b k) (b i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hstep2 (b i) (b k)]
      _ = -bilinContractInner G hnd b trT P := by
          simp_rw [mul_neg, Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [htrS.eq, mul_comm]
  have ht4 :
      (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b j) (b k) (b l) * (P (db j) (db l) * G (db i) (db k))) =
        -bilinContractInner G hnd b trT P := by
    rw [sum4_pair_jl (fun i j k l ↦ T (b i) (b j) (b k) (b l))
      (fun j l ↦ P (db j) (db l)) (fun i k ↦ G (db i) (db k))]
    have hinner (j l : ι) :
        ∑ i, ∑ k, T (b i) (b j) (b k) (b l) * G (db i) (db k) = -trT (b l) (b j) := by
      calc ∑ i, ∑ k, T (b i) (b j) (b k) (b l) * G (db i) (db k)
          = ∑ i, ∑ k, (-T (b j) (b i) (b k) (b l)) * G (db i) (db k) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hT1 (b i) (b j) (b k) (b l)]
        _ = -(∑ i, ∑ k, T (b j) (b i) (b k) (b l) * G (db i) (db k)) := by
            simp_rw [neg_mul, Finset.sum_neg_distrib]
        _ = -trT (b l) (b j) := by rw [hmain_step (b j) (b l)]
    calc ∑ j, ∑ l, P (db j) (db l) *
            ∑ i, ∑ k, T (b i) (b j) (b k) (b l) * G (db i) (db k)
        = ∑ j, ∑ l, P (db j) (db l) * (-trT (b l) (b j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hinner j l]
      _ = -bilinContractInner G hnd b trT P := by
          simp_rw [mul_neg, Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [htrS.eq, mul_comm]
  rw [ht1, ht2, ht3, ht4]
  ring

private lemma tensor4ContractInner_comm {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (G : LinearMap.BilinForm ℝ V) (hG : G.IsSymm) (hnd : G.Nondegenerate)
    (b : Module.Basis ι ℝ V) (T₁ T₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    tensor4ContractInner G hnd b T₁ T₂ = tensor4ContractInner G hnd b T₂ T₁ := by
  let db := G.dualBasis hnd b
  have hexp (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (i j k l : ι) :
      T (b i) (b j) (b k) (b l) =
        ∑ p, ∑ q, ∑ r, ∑ s,
          (G (b i) (b p) * G (b j) (b q) * G (b k) (b r) * G (b l) (b s)) *
            T (db p) (db q) (db r) (db s) := by
    have hp : ∑ p, G (b i) (b p) • db p = b i := (eq_sum_dualBasis_vecs G hnd b (b i)).1
    have hq : ∑ q, G (b j) (b q) • db q = b j := (eq_sum_dualBasis_vecs G hnd b (b j)).1
    have hr : ∑ r, G (b k) (b r) • db r = b k := (eq_sum_dualBasis_vecs G hnd b (b k)).1
    have hs : ∑ s, G (b l) (b s) • db s = b l := (eq_sum_dualBasis_vecs G hnd b (b l)).1
    calc T (b i) (b j) (b k) (b l)
        = T (∑ p, G (b i) (b p) • db p) (b j) (b k) (b l) := by
          conv_lhs => rw [← hp]
      _ = ∑ p, G (b i) (b p) * T (db p) (b j) (b k) (b l) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ p, G (b i) (b p) *
            ∑ q, G (b j) (b q) * T (db p) (db q) (b k) (b l) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 1
          conv_lhs => rw [← hq]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ p, G (b i) (b p) * ∑ q, G (b j) (b q) *
            ∑ r, G (b k) (b r) * T (db p) (db q) (db r) (b l) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_; congr 1
          conv_lhs => rw [← hr]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ p, G (b i) (b p) * ∑ q, G (b j) (b q) * ∑ r, G (b k) (b r) *
            ∑ s, G (b l) (b s) * T (db p) (db q) (db r) (db s) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_; congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
          conv_lhs => rw [← hs]
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = ∑ p, ∑ q, ∑ r, ∑ s,
            (G (b i) (b p) * G (b j) (b q) * G (b k) (b r) * G (b l) (b s)) *
              T (db p) (db q) (db r) (db s) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hexp2 (p q r s : ι) :
      T₂ (b p) (b q) (b r) (b s) =
        ∑ i, ∑ j, ∑ k, ∑ l,
          (G (b i) (b p) * G (b j) (b q) * G (b k) (b r) * G (b l) (b s)) *
            T₂ (db i) (db j) (db k) (db l) := by
    rw [hexp T₂ p q r s]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hG.eq (b p) (b i), hG.eq (b q) (b j), hG.eq (b r) (b k), hG.eq (b s) (b l)]
  unfold tensor4ContractInner
  let F : (ι × ι × ι × ι) → (ι × ι × ι × ι) → ℝ := fun a c ↦
    (G (b a.1) (b c.1) * G (b a.2.1) (b c.2.1) * G (b a.2.2.1) (b c.2.2.1) *
      G (b a.2.2.2) (b c.2.2.2)) *
      T₁ (db c.1) (db c.2.1) (db c.2.2.1) (db c.2.2.2) *
      T₂ (db a.1) (db a.2.1) (db a.2.2.1) (db a.2.2.2)
  have hL : (∑ i, ∑ j, ∑ k, ∑ l,
      T₁ (b i) (b j) (b k) (b l) * T₂ (db i) (db j) (db k) (db l)) =
      ∑ a : ι × ι × ι × ι, ∑ c : ι × ι × ι × ι, F a c := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hexp T₁ i j k l, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
  have hR : (∑ p, ∑ q, ∑ r, ∑ s,
      T₂ (b p) (b q) (b r) (b s) * T₁ (db p) (db q) (db r) (db s)) =
      ∑ c : ι × ι × ι × ι, ∑ a : ι × ι × ι × ι, F a c := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hexp2 p q r s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [F]; ring
  rw [hL, hR, Finset.sum_comm]

/-- **4D Weyl-squared curvature identity (`eq01`)**: on any 4-dimensional Hausdorff
pseudo-Riemannian manifold with a torsion-free metric-compatible connection `cov`, the full Weyl
tensor contraction satisfies
`C_{αβμν} C^{αβμν} = R_{αβμν} R^{αβμν} - 2 R_{μν} R^{μν} + (1/3) R²`. -/
theorem weylTensor_contractSq_eq_four_dim
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E = 4) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    tensor4ContractInner (g x).toBilinForm (g.nondegenerate x) b
        (g.weylTensor cov x) (g.weylTensor cov x) =
      tensor4ContractInner (g x).toBilinForm (g.nondegenerate x) b
          (g.riemannTensor cov x) (g.riemannTensor cov x) -
        2 * bilinContractInner (g x).toBilinForm (g.nondegenerate x) b
          (cov.ricciTensor x) (cov.ricciTensor x) +
        (1 / 3 : ℝ) * g.scalarCurvature cov x ^ 2 := by
  let G := (g x).toBilinForm
  have hG : G.IsSymm := g.symm x
  have hnd : G.Nondegenerate := g.nondegenerate x
  let W := g.weylTensor cov x
  let R := g.riemannTensor cov x
  let P := g.schoutenTensor cov x
  let Ric := cov.ricciTensor x
  let S := g.scalarCurvature cov x
  let K := kulkarniNomizu P G
  have hP : P.IsSymm := hcov.schoutenTensor_isSymm ht x
  have hdim_tan : Module.finrank ℝ (TangentSpace I x) = 4 := hdim
  have hW_orth : tensor4ContractInner G hnd b W K = 0 := by
    have h0 := tensor4ContractInner_kulkarniNomizu G hG hnd b P W
      (g.weylTensor_antisymm_first cov x) (hcov.weylTensor_antisymm_last x)
      (hcov.weylTensor_swap_pairs ht x) 0 ⟨fun _ _ ↦ rfl⟩ fun u v ↦ by
        exact (g.sum_weylTensor_dualBasis_eq_zero cov x (by omega) b u v).symm
    simpa [bilinContractInner] using h0
  have hWRK : W = R - K := g.weylTensor_def cov x
  have hWsq : tensor4ContractInner G hnd b W W =
      tensor4ContractInner G hnd b R R - tensor4ContractInner G hnd b K K := by
    have h1 : tensor4ContractInner G hnd b R K = tensor4ContractInner G hnd b K K := by
      have : R = W + K := by rw [hWRK]; abel
      rw [this]
      calc tensor4ContractInner G hnd b (W + K) K
          = tensor4ContractInner G hnd b W K + tensor4ContractInner G hnd b K K := by
            simp only [tensor4ContractInner, LinearMap.add_apply, add_mul,
              Finset.sum_add_distrib]
        _ = tensor4ContractInner G hnd b K K := by rw [hW_orth, zero_add]
    have h2 : tensor4ContractInner G hnd b K R = tensor4ContractInner G hnd b K K := by
      rw [tensor4ContractInner_comm G hG hnd b K R]; exact h1
    rw [hWRK, tensor4ContractInner_sub_left, tensor4ContractInner_sub_right,
      tensor4ContractInner_sub_right, h1, h2]
    ring
  have htrK : ∀ u v, ((2 : ℝ) • P + G.metricTrace hnd P • G) u v =
      ∑ j, K (G.dualBasis hnd b j) u v (b j) := fun u v ↦ by
    have hsum : ∑ j, K (G.dualBasis hnd b j) u v (b j) =
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2) * P u v +
          G.metricTrace hnd P * G u v := by
      have htrP := (G.metricTrace_eq_sum_dualBasis hnd P b).symm
      have htrG : ∑ j, G (G.dualBasis hnd b j) (b j) =
          (Module.finrank ℝ (TangentSpace I x) : ℝ) := by
        rw [← G.metricTrace_eq_sum_dualBasis hnd G b, G.metricTrace_self]
      have hl : ∑ j, P (G.dualBasis hnd b j) v * G u (b j) = P u v := by
        calc ∑ j, P (G.dualBasis hnd b j) v * G u (b j)
            = ∑ j, P.flip v (G.dualBasis hnd b j) * G (b j) u := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hG.eq u (b j)]; rfl
          _ = P.flip v u := sum_dualBasis_mul_eq G hG hnd b (P.flip v) u
          _ = P u v := LinearMap.BilinForm.flip_apply P v u
      have hr : ∑ j, P u (b j) * G (G.dualBasis hnd b j) v = P u v :=
        sum_mul_dualBasis_eq G hnd b (P u) v
      simp only [K, kulkarniNomizu_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      rw [htrP, htrG, hl, hr]; ring
    rw [hsum, hdim_tan]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have htrKSymm : ((2 : ℝ) • P + G.metricTrace hnd P • G).IsSymm :=
    ⟨fun u v ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hP.eq u v, hG.eq u v]⟩
  have hKsq : tensor4ContractInner G hnd b K K =
      8 * bilinContractInner G hnd b P P + 4 * G.metricTrace hnd P ^ 2 := by
    have hkn := tensor4ContractInner_kulkarniNomizu G hG hnd b P K
      (kulkarniNomizu_antisymm_first P G) (kulkarniNomizu_antisymm_last P G)
      (hP.kulkarniNomizu_swap_pairs hG) ((2 : ℝ) • P + G.metricTrace hnd P • G)
      htrKSymm htrK
    rw [hkn, bilinContractInner_add_left, bilinContractInner_smul_left,
      bilinContractInner_smul_left, bilinContractInner_comm G hG hnd b G P,
      bilinContractInner_self_right G hG hnd b P]
    ring
  have hPdef : P = (1 / 2 : ℝ) • (Ric - (S / 6) • G) := by
    have hs := g.schoutenTensor_def cov x
    rw [hdim_tan, show ((4 : ℕ) : ℝ) - 2 = 2 by norm_num,
      show (2 : ℝ) * (((4 : ℕ) : ℝ) - 1) = 6 by norm_num] at hs
    simpa only [one_div] using hs
  have htrRic : G.metricTrace hnd Ric = S := (g.scalarCurvature_def cov x).symm
  have htrG : G.metricTrace hnd G = 4 := by
    rw [G.metricTrace_self, hdim_tan]; norm_num
  have htrP : G.metricTrace hnd P = S / 6 := by
    rw [hPdef, G.metricTrace_smul, G.metricTrace_sub, G.metricTrace_smul, htrRic, htrG]
    ring
  have hPP : bilinContractInner G hnd b P P =
      (1 / 4 : ℝ) * bilinContractInner G hnd b Ric Ric - (1 / 18 : ℝ) * S ^ 2 := by
    have h1 : bilinContractInner G hnd b (Ric - (S / 6) • G) (Ric - (S / 6) • G) =
        bilinContractInner G hnd b Ric Ric - (S / 3) * S + (S / 6) ^ 2 * 4 := by
      rw [bilinContractInner_sub_left, bilinContractInner_sub_right,
        bilinContractInner_sub_right, bilinContractInner_smul_left,
        bilinContractInner_smul_right, bilinContractInner_smul_right,
        bilinContractInner_smul_left, bilinContractInner_comm G hG hnd b G Ric,
        bilinContractInner_self_right G hG hnd b Ric,
        bilinContractInner_self_right G hG hnd b G, htrRic, htrG]
      ring
    rw [hPdef, bilinContractInner_smul_left, bilinContractInner_smul_right, h1]
    ring
  rw [hWsq, hKsq, hPP, htrP]
  ring

end WeylAction4D

end

end Papers.arxiv_2302_07997

end
