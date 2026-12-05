module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şenay Bulut, Pınar İnselöz,
   "Para-Sasaki-like Manifolds with Generalized Symmetric Metric Connection", arXiv:2304.00911,
   https://arxiv.org/abs/2304.00911. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_00911/README.md.
-/

public import PaperLib.Geometry.Manifold.AffineConnection.MetricTorsion
public import PaperLib.Geometry.Contact.ParaSasakian
public import PaperLib.Geometry.Contact.ParacontactEigen
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Basic Structures and Generalized Symmetric Metric Connection for `arXiv:2304.00911`

Core definitions and first-order existence/uniqueness results for Section 2 and Section 3 of Bulut
and İnselöz, *Para-Sasaki-like Manifolds with Generalized Symmetric Metric Connection*
(`arXiv:2304.00911`).

## Main declarations

- `IsApapR`, `halfDim`, `finrank_plusEigen_eq_finrank_minusEigen`,
  `finrank_eq_two_mul_halfDim_add_one`: almost paracontact almost paracomplex Riemannian
  (`apapR`) manifolds (`tr φ = 0`, odd dimension `2n + 1`).
- `associatedMetric`, `signature_associatedMetric`: associated pseudo-Riemannian metric
  `g̃(u, v) = ⟪u, φ v⟫ + η(u) η(v)` of signature `(n + 1, n)`.
- `isParaSasakian_iff_covDerivPhi_φ`, `paraSasakian_φ_covDeriv_ξ`, `paraSasakian_covDeriv_ξ_φ`,
  `paraSasakian_curvatureTensor_ξ_left_right`, `paraSasakian_ricciTensor_ξ_ξ`: para-Sasaki-like
  identities.
- `genSymOneForm`, `genSymTorsion`, `genSymConn`, `genSymConnConst`,
  `contMDiffCovariantDerivative_genSymConn`, `genSymConn_isMetricCompatible`,
  `genSymConn_torsion`, `genSymConn_eq_connectionWithTorsion`, `exists_unique_genSymConn`:
  the generalized symmetric metric connection `∇̅` and its existence/uniqueness theorem.
- `genCovDerivPhi`, `genCovDerivEta`: covariant derivatives of `φ` and `η` with respect to `∇̅`.

## Source correspondence

- Section 2 (`main.tex`, eqs. `\label{1}`–`\label{5}`).
- Section 3 (`main.tex`, eqs. `\label{15}`, and Theorem at `main.tex:168–170`).

## Formalization Notes

None in this module (`Ric(x,\xi)(\xi,\xi)=-2n` at `main.tex:133` is normalized as
`Ric(ξ, ξ) = -2n`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold PaperLib Real TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2304_00911

section ApapR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Half-dimension `n = (dim M - 1) / 2` of a manifold modeled on `E`. -/
def halfDim (I : ModelWithCorners ℝ E H) (M : Type*) : ℕ :=
  let _ := I
  let _ := M
  (Module.finrank ℝ E - 1) / 2

/-- Unfolding lemma for `halfDim`. -/
theorem halfDim_def (I : ModelWithCorners ℝ E H) (M : Type*) :
    halfDim I M = (Module.finrank ℝ E - 1) / 2 := by
  rw [halfDim]

/-- An almost paracontact almost paracomplex Riemannian (`apapR`) manifold is a smooth Riemannian
almost paracontact manifold `(φ, ξ, η, g)` whose endomorphism `φ` is pointwise traceless:
`tr(φ_x) = 0` for all `x : M`. -/
def IsApapR (S : AlmostParacontactMetricStructure I M) : Prop :=
  ∀ x : M, LinearMap.trace ℝ (TangentSpace I x) (S.φ x) = 0

/-- Unfolding lemma for `IsApapR`. -/
theorem isApapR_def (S : AlmostParacontactMetricStructure I M) :
    IsApapR S ↔ ∀ x : M, LinearMap.trace ℝ (TangentSpace I x) (S.φ x) = 0 := by
  rw [IsApapR]

/-- Characterization of `IsApapR`. -/
@[simp, grind =] theorem isApapR_iff (S : AlmostParacontactMetricStructure I M) :
    IsApapR S ↔ ∀ x : M, LinearMap.trace ℝ (TangentSpace I x) (S.φ x) = 0 :=
  isApapR_def S

/-- Pointwise trace vanishing on an `apapR` manifold. -/
theorem IsApapR.trace_φ_eq_zero {S : AlmostParacontactMetricStructure I M} (h : IsApapR S)
    (x : M) : LinearMap.trace ℝ (TangentSpace I x) (S.φ x) = 0 :=
  (isApapR_def S).mp h x

private theorem trace_φ_eq_sub_finrank [FiniteDimensional ℝ E]
    (S : AlmostParacontactMetricStructure I M) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (S.φ x) =
      (Module.finrank ℝ (S.toParacontact x).plusEigen : ℝ) -
        (Module.finrank ℝ (S.toParacontact x).minusEigen : ℝ) := by
  classical
  let P := S.toParacontact x
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  let b0 : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let bP := Module.finBasis ℝ P.plusEigen
  let bM := Module.finBasis ℝ P.minusEigen
  let b : Module.Basis (Unit ⊕ Fin (Module.finrank ℝ P.plusEigen) ⊕
      Fin (Module.finrank ℝ P.minusEigen)) ℝ (TangentSpace I x) :=
    (b0.prod (bP.prod bM)).map P.eigenspaceDecompEquiv
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  have h0 : b (Sum.inl ()) = S.ξ x := by
    simp [b, b0, AlmostParacontactMetricStructure.ξ_def, P]
  have hP (i : Fin (Module.finrank ℝ P.plusEigen)) :
      b (Sum.inr (Sum.inl i)) = (bP i).1 := by
    simp [b, P]
  have hM (i : Fin (Module.finrank ℝ P.minusEigen)) :
      b (Sum.inr (Sum.inr i)) = (bM i).1 := by
    simp [b, P]
  have hc0 : b.repr (S.φ x (b (Sum.inl ()))) (Sum.inl ()) = 0 := by
    rw [h0, S.φ_ξ, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hcP (i : Fin (Module.finrank ℝ P.plusEigen)) :
      b.repr (S.φ x (b (Sum.inr (Sum.inl i)))) (Sum.inr (Sum.inl i)) = 1 := by
    have hφi : S.φ x (bP i).1 = (bP i).1 := ((P.mem_plusEigen).mp (bP i).2).2
    rw [hP i, hφi, ← hP i, b.repr_self, Finsupp.single_eq_same]
  have hcM (i : Fin (Module.finrank ℝ P.minusEigen)) :
      b.repr (S.φ x (b (Sum.inr (Sum.inr i)))) (Sum.inr (Sum.inr i)) = -1 := by
    have hφi : S.φ x (bM i).1 = -(bM i).1 := ((P.mem_minusEigen).mp (bM i).2).2
    rw [hM i, hφi, ← hM i, map_neg, Finsupp.coe_neg, Pi.neg_apply, b.repr_self,
      Finsupp.single_eq_same]
  simp only [hc0, hcP, hcM, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, mul_neg, zero_add]
  ring

/-- On an `apapR` manifold, the `+1`- and `-1`-eigenspaces of `φ` at any point `x : M` have
equal dimension. -/
theorem IsApapR.finrank_plusEigen_eq_finrank_minusEigen [FiniteDimensional ℝ E]
    {S : AlmostParacontactMetricStructure I M} (h : IsApapR S) (x : M) :
    Module.finrank ℝ (S.toParacontact x).plusEigen =
      Module.finrank ℝ (S.toParacontact x).minusEigen := by
  have htr := trace_φ_eq_sub_finrank S x
  rw [h.trace_φ_eq_zero x] at htr
  have hcast : (Module.finrank ℝ (S.toParacontact x).plusEigen : ℝ) =
      (Module.finrank ℝ (S.toParacontact x).minusEigen : ℝ) := sub_eq_zero.mp htr.symm
  exact Nat.cast_injective hcast

/-- At any point `x : M` of an `apapR` manifold, the manifold dimension is `2 * n + 1` with
`n = halfDim I M`. -/
theorem IsApapR.finrank_eq_two_mul_halfDim_add_one [FiniteDimensional ℝ E]
    {S : AlmostParacontactMetricStructure I M} (h : IsApapR S) (x : M) :
    Module.finrank ℝ E = 2 * halfDim I M + 1 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have heq := (S.toParacontact x).eigenspaceDecompEquiv.symm.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    ← h.finrank_plusEigen_eq_finrank_minusEigen x] at heq
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [hdim] at heq
  rw [halfDim_def]
  omega

/-- At any point `x : M` of an `apapR` manifold, there exists `n : ℕ` with `dim M = 2 * n + 1`. -/
theorem IsApapR.exists_finrank_eq_two_mul_add_one [FiniteDimensional ℝ E]
    {S : AlmostParacontactMetricStructure I M} (h : IsApapR S) (x : M) :
    ∃ n : ℕ, Module.finrank ℝ E = 2 * n + 1 :=
  ⟨halfDim I M, h.finrank_eq_two_mul_halfDim_add_one x⟩

/-- At every point `x : M` of an `apapR` manifold, `dim V⁺¹ = halfDim I M`. -/
theorem IsApapR.finrank_plusEigen_eq_halfDim [FiniteDimensional ℝ E]
    {S : AlmostParacontactMetricStructure I M} (h : IsApapR S) (x : M) :
    Module.finrank ℝ (S.toParacontact x).plusEigen = halfDim I M := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have heq := (S.toParacontact x).eigenspaceDecompEquiv.symm.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    ← h.finrank_plusEigen_eq_finrank_minusEigen x] at heq
  have hdimE : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [hdimE] at heq
  have hdim := h.finrank_eq_two_mul_halfDim_add_one x
  omega

/-- At every point `x : M` of an `apapR` manifold, `dim V⁻¹ = halfDim I M`. -/
theorem IsApapR.finrank_minusEigen_eq_halfDim [FiniteDimensional ℝ E]
    {S : AlmostParacontactMetricStructure I M} (h : IsApapR S) (x : M) :
    Module.finrank ℝ (S.toParacontact x).minusEigen = halfDim I M := by
  rw [← h.finrank_plusEigen_eq_finrank_minusEigen x]
  exact h.finrank_plusEigen_eq_halfDim x

/-- Compatibility identities on an almost paracontact metric manifold: `⟪u, ξ⟫ = η u`,
`⟪u, φ v⟫ = ⟪φ u, v⟫`, `⟪ξ, ξ⟫ = 1`, and `η(∇_u ξ) = 0`. -/
theorem apapR_basic_identities [FiniteDimensional ℝ E] [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostParacontactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    inner ℝ u (S.ξ x) = S.η x u ∧ inner ℝ u (S.φ x v) = inner ℝ (S.φ x u) v ∧
      inner ℝ (S.ξ x) (S.ξ x) = 1 ∧ S.η x (leviCivitaConnection I M S.ξ x u) = 0 :=
  ⟨S.inner_ξ_right x u, S.inner_φ_right x u v, S.inner_ξ_ξ x, S.η_covDeriv_ξ x u⟩

end ApapR

section AssociatedMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section
variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def etaCLM (S : AlmostParacontactMetricStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle I M x (S.ξ x)

private def etaTensor (S : AlmostParacontactMetricStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (etaCLM S x).smulRight (etaCLM S x)

private theorem contMDiff_etaCLM (S : AlmostParacontactMetricStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (etaCLM S x)) :=
  (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff.clm_bundle_apply S.contMDiff_ξ

private theorem contMDiff_etaTensor (S : AlmostParacontactMetricStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (etaTensor S x)) := by
  intro x
  have hη : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (etaCLM S y)) x :=
    contMDiff_etaCLM S x
  rw [contMDiffAt_section_iff] at hη ⊢
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hp := ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).contDiff.comp_contMDiffAt
    hη).clm_apply hη
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  ext u w
  have hyc : y ∈ (chartAt H x).source := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  simp [etaTensor, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hyc]

end

section
variable [FiniteDimensional ℝ E]

private def phiCLM (S : AlmostParacontactMetricStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (S.φ x).toContinuousLinearMap

private theorem contMDiff_phiCLM [T2Space M] (S : AlmostParacontactMetricStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (phiCLM S x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ phiCLM S x)).2 fun _ hX ↦
    S.contMDiff_φ_apply hX

end

section
variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem assocForm_apply (S : AlmostParacontactMetricStructure I M)
    (x : M) (u v : TangentSpace I x) :
    (((ContMDiffNondegenerateMetric.ofRiemannianBundle I M x).comp (phiCLM S x) +
        etaTensor S x) u) v =
      inner ℝ u (S.φ x v) + S.η x u * S.η x v := by
  simp only [add_apply, ContinuousLinearMap.comp_apply, etaTensor,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, phiCLM,
    LinearMap.coe_toContinuousLinearMap', etaCLM, S.inner_φ_left, S.inner_ξ_left]

private def assocSection [T2Space M] (S : AlmostParacontactMetricStructure I M) :
    ContMDiffSection I (E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ⟨fun x ↦ ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M x).comp (phiCLM S x)) +
      etaTensor S x,
    ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff.clm_bundle_comp
      (contMDiff_phiCLM S)).add_section (contMDiff_etaTensor S)⟩

private theorem assocSection_apply [T2Space M] (S : AlmostParacontactMetricStructure I M)
    (x : M) (u v : TangentSpace I x) :
    assocSection S x u v = inner ℝ u (S.φ x v) + S.η x u * S.η x v := by
  have h : assocSection S x u v =
      (((ContMDiffNondegenerateMetric.ofRiemannianBundle I M x).comp (phiCLM S x) +
        etaTensor S x) u) v := by
    rw [assocSection]; rfl
  rw [h, assocForm_apply]

/-- The **associated metric** `g̃(u, v) = ⟪u, φ v⟫ + η(u) η(v)` of an almost paracontact metric
manifold, realized as a smooth symmetric nondegenerate metric. -/
def associatedMetric [T2Space M] (S : AlmostParacontactMetricStructure I M) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection := assocSection S
  symm x := ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, assocSection_apply]
    rw [S.inner_φ_right x u v, real_inner_comm (S.φ x u) v, mul_comm]⟩
  nondegenerate x := by
    have hsep : ∀ u : TangentSpace I x, (∀ v : TangentSpace I x,
        inner ℝ u (S.φ x v) + S.η x u * S.η x v = 0) → u = 0 := by
      intro u hu
      have huξ := hu (S.ξ x)
      rw [S.φ_ξ, inner_zero_right, zero_add, S.η_ξ, mul_one] at huξ
      have huφ := hu (S.φ x u)
      rw [S.φ_apply_φ, huξ, zero_smul, sub_zero, S.η_φ, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at huφ
      exact huφ
    refine ⟨fun u hu ↦ hsep u fun v ↦ ?_, fun v hv ↦ hsep v fun u ↦ ?_⟩
    · simpa only [ContinuousLinearMap.toBilinForm_apply, assocSection_apply] using hu v
    · have h := hv u
      simp only [ContinuousLinearMap.toBilinForm_apply, assocSection_apply] at h
      rw [S.inner_φ_right x u v, real_inner_comm v (S.φ x u), mul_comm] at h
      exact h

/-- Pointwise evaluation of the associated metric `g̃(u, v) = ⟪u, φ v⟫ + η(u) η(v)`. -/
@[simp, grind =] theorem associatedMetric_apply [T2Space M]
    (S : AlmostParacontactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    associatedMetric S x u v = inner ℝ u (S.φ x v) + S.η x u * S.η x v := by
  have h : associatedMetric S x u v = assocSection S x u v := by
    rw [associatedMetric]
  rw [h, assocSection_apply]

/-- Symmetry of the associated metric `g̃`. -/
theorem associatedMetric_comm [T2Space M] (S : AlmostParacontactMetricStructure I M)
    (x : M) (u v : TangentSpace I x) :
    associatedMetric S x u v = associatedMetric S x v u :=
  (associatedMetric S).apply_comm x u v

/-- Evaluation of `g̃` with `ξ` on the right. -/
@[grind =] theorem associatedMetric_ξ_right [T2Space M]
    (S : AlmostParacontactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    associatedMetric S x u (S.ξ x) = S.η x u := by
  simp [associatedMetric_apply]

/-- Evaluation of `g̃` with `ξ` on the left. -/
@[grind =] theorem associatedMetric_ξ_left [T2Space M]
    (S : AlmostParacontactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    associatedMetric S x (S.ξ x) u = S.η x u := by
  rw [associatedMetric_comm, associatedMetric_ξ_right]

/-- Compatibility of `g̃` with `φ`: `g̃(φ u, φ v) = g̃(u, v) - η(u) η(v)`. -/
theorem associatedMetric_φ_φ [T2Space M] (S : AlmostParacontactMetricStructure I M)
    (x : M) (u v : TangentSpace I x) :
    associatedMetric S x (S.φ x u) (S.φ x v) =
      associatedMetric S x u v - S.η x u * S.η x v := by
  rw [associatedMetric_apply, S.φ_apply_φ, inner_sub_right, inner_smul_right,
    S.inner_ξ_right, S.η_φ, mul_zero, sub_zero, S.η_φ, zero_mul, add_zero,
    S.inner_φ_left, associatedMetric_apply]
  ring

end

section
variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On an `apapR` manifold of dimension `2n + 1`, the associated pseudo-Riemannian metric `g̃`
has Sylvester signature `(n + 1, n)` at every point. -/
theorem signature_associatedMetric [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : IsApapR S) (x : M) :
    (associatedMetric S).signature x = (halfDim I M + 1, halfDim I M) := by
  classical
  let P := S.toParacontact x
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  let bPos := stdOrthonormalBasis ℝ P.plusEigen
  let bNeg := stdOrthonormalBasis ℝ P.minusEigen
  let B := (associatedMetric S x).toBilinForm
  let Q := B.toQuadraticMap
  have hB_eq (u v : TangentSpace I x) : B u v = inner ℝ u (S.φ x v) + S.η x u * S.η x v :=
    associatedMetric_apply S x u v
  let vPos : Option (Fin (Module.finrank ℝ P.plusEigen)) → TangentSpace I x
    | none => S.ξ x
    | some i => (bPos i).1
  have hvPos_ortho : B.iIsOrtho vPos := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    rintro (none | i) (none | j) hij
    · exact (hij rfl).elim
    · have hηj : S.η x (bPos j).1 = 0 := LinearMap.mem_ker.mp (P.mem_plusEigen.mp (bPos j).2).1
      dsimp only [vPos]
      change associatedMetric S x (S.ξ x) (bPos j).1 = 0
      rw [associatedMetric_ξ_left, hηj]
    · have hηi : S.η x (bPos i).1 = 0 := LinearMap.mem_ker.mp (P.mem_plusEigen.mp (bPos i).2).1
      dsimp only [vPos]
      change associatedMetric S x (bPos i).1 (S.ξ x) = 0
      rw [associatedMetric_ξ_right, hηi]
    · have hne : i ≠ j := fun heq ↦ hij (congrArg some heq)
      have hηi : S.η x (bPos i).1 = 0 := LinearMap.mem_ker.mp (P.mem_plusEigen.mp (bPos i).2).1
      have hηj : S.η x (bPos j).1 = 0 := LinearMap.mem_ker.mp (P.mem_plusEigen.mp (bPos j).2).1
      have hφj : S.φ x (bPos j).1 = (bPos j).1 := (P.mem_plusEigen.mp (bPos j).2).2
      dsimp only [vPos]
      rw [hB_eq, hφj, hηi, hηj, mul_zero, add_zero]
      exact bPos.inner_eq_zero hne
  have hvPos_pos : ∀ o, 0 < B (vPos o) (vPos o) := fun o ↦ by
    cases o with
    | none =>
      dsimp only [vPos]
      rw [hB_eq, S.φ_ξ, inner_zero_right, S.η_ξ]
      norm_num
    | some i =>
      have hηi : S.η x (bPos i).1 = 0 := LinearMap.mem_ker.mp (P.mem_plusEigen.mp (bPos i).2).1
      have hφi : S.φ x (bPos i).1 = (bPos i).1 := (P.mem_plusEigen.mp (bPos i).2).2
      dsimp only [vPos]
      rw [hB_eq, hφi, hηi, mul_zero, add_zero]
      change 0 < inner ℝ (bPos i) (bPos i)
      rw [bPos.inner_eq_one]
      norm_num
  have hle_pos : Module.finrank ℝ P.plusEigen + 1 ≤ sigPos Q := by
    have hc := LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B hvPos_ortho hvPos_pos
    simpa [Fintype.card_option, Fintype.card_fin] using hc
  let vNeg : Fin (Module.finrank ℝ P.minusEigen) → TangentSpace I x := fun i ↦ (bNeg i).1
  have hvNeg_ortho : B.iIsOrtho vNeg := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    have hηi : S.η x (bNeg i).1 = 0 := LinearMap.mem_ker.mp (P.mem_minusEigen.mp (bNeg i).2).1
    have hηj : S.η x (bNeg j).1 = 0 := LinearMap.mem_ker.mp (P.mem_minusEigen.mp (bNeg j).2).1
    have hφj : S.φ x (bNeg j).1 = -(bNeg j).1 := (P.mem_minusEigen.mp (bNeg j).2).2
    dsimp only [vNeg]
    rw [hB_eq, hφj, hηi, hηj, mul_zero, add_zero, inner_neg_right,
      show inner ℝ (bNeg i).1 (bNeg j).1 = inner ℝ (bNeg i) (bNeg j) from rfl,
      bNeg.inner_eq_zero hij, neg_zero]
  have hvNeg_neg : ∀ i, B (vNeg i) (vNeg i) < 0 := fun i ↦ by
    have hηi : S.η x (bNeg i).1 = 0 := LinearMap.mem_ker.mp (P.mem_minusEigen.mp (bNeg i).2).1
    have hφi : S.φ x (bNeg i).1 = -(bNeg i).1 := (P.mem_minusEigen.mp (bNeg i).2).2
    dsimp only [vNeg]
    rw [hB_eq, hφi, hηi, mul_zero, add_zero, inner_neg_right]
    change -inner ℝ (bNeg i) (bNeg i) < 0
    rw [bNeg.inner_eq_one]
    norm_num
  have hle_neg : Module.finrank ℝ P.minusEigen ≤ sigNeg Q := by
    have hc := LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B hvNeg_ortho hvNeg_neg
    simpa [Fintype.card_fin] using hc
  have hsum : sigPos Q + sigNeg Q = Module.finrank ℝ (TangentSpace I x) :=
    QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q
      ((associatedMetric S).nondegenerate x |>.toQuadraticMap
        (LinearMap.BilinForm.isSymm_iff_flip.mp ((associatedMetric S).symm x)))
  have hdim := h.finrank_eq_two_mul_halfDim_add_one x
  have hp := h.finrank_plusEigen_eq_halfDim x
  have hm := h.finrank_minusEigen_eq_halfDim x
  dsimp only [P] at hle_pos hle_neg
  have hsumE : sigPos Q + sigNeg Q = Module.finrank ℝ E := hsum
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst]; change sigPos Q = halfDim I M + 1; omega)
    (by rw [ContMDiffNondegenerateMetric.signature_snd]; change sigNeg Q = halfDim I M; omega)

end

end AssociatedMetric

section ParaSasakian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Equivalent second expression of the para-Sasaki-like condition:
`(∇_X φ)(Y) = -⟪φ X, φ Y⟫ ξ - η(Y) φ² X`. -/
theorem isParaSasakian_iff_covDerivPhi_φ (S : AlmostParacontactMetricStructure I M) :
    S.IsParaSasakian ↔
      ∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.covDerivPhi X Y x =
          -(inner ℝ (S.φ x (X x)) (S.φ x (Y x)) • S.ξ x) -
            S.η x (Y x) • S.φ x (S.φ x (X x)) := by
  simp only [AlmostParacontactMetricStructure.isParaSasakian_iff, S.inner_φ_φ', S.φ_apply_φ]
  refine forall₄_congr fun X Y _ _ ↦ forall_congr' fun x ↦ ?_
  constructor <;> intro h <;> rw [h] <;> module

/-- On a para-Sasaki-like manifold, `φ(∇_u ξ) = u - η(u) ξ`. -/
theorem paraSasakian_φ_covDeriv_ξ [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) (x : M) (u : TangentSpace I x) :
    S.φ x (leviCivitaConnection I M S.ξ x u) = u - S.η x u • S.ξ x := by
  rw [h.covDeriv_ξ x u, S.φ_apply_φ]

/-- On a para-Sasaki-like manifold, `∇_{φ u} ξ = u - η(u) ξ`. -/
theorem paraSasakian_covDeriv_ξ_φ [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (h : S.IsParaSasakian) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x (S.φ x u) = u - S.η x u • S.ξ x := by
  rw [h.covDeriv_ξ x (S.φ x u), S.φ_apply_φ]

/-- On a para-Sasaki-like manifold, `R(ξ, u) ξ = φ² u`. -/
theorem paraSasakian_curvatureTensor_ξ_left_right [T2Space M]
    {S : AlmostParacontactMetricStructure I M} (h : S.IsParaSasakian)
    (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x (S.ξ x) u (S.ξ x) = S.φ x (S.φ x u) := by
  rw [h.curvatureTensor_ξ_left x u (S.ξ x), S.η_ξ, one_smul, S.inner_ξ_right, S.φ_apply_φ]

/-- On an `apapR` para-Sasaki-like manifold of dimension `2n + 1`, `Ric(ξ, ξ) = -2n`. -/
theorem paraSasakian_ricciTensor_ξ_ξ [T2Space M] {S : AlmostParacontactMetricStructure I M}
    (hap : IsApapR S) (h : S.IsParaSasakian) (x : M) :
    (leviCivitaConnection I M).ricciTensor x (S.ξ x) (S.ξ x) = -(2 * (halfDim I M : ℝ)) := by
  rw [h.ricciTensor_ξ_right x (S.ξ x), S.η_ξ, mul_one, hap.finrank_eq_two_mul_halfDim_add_one x]
  push_cast
  ring

end ParaSasakian

section GenSymTensors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The `(1, 2)` difference tensor `A_x(y₀, x₀) = α(x)(⟪x₀, y₀⟫ ξ - η(y₀) x₀) +
β(x)(⟪φ x₀, y₀⟫ ξ - η(y₀) φ x₀)` generating the generalized symmetric metric connection
`∇̅_{x₀} Y = ∇_{x₀} Y + A_x(Y(x), x₀)`. -/
def genSymOneForm (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  (LinearMap.mk₂ ℝ
    (fun y₀ x₀ ↦
      α x • (inner ℝ x₀ y₀ • S.ξ x - S.η x y₀ • x₀) +
        β x • (inner ℝ (S.φ x x₀) y₀ • S.ξ x - S.η x y₀ • S.φ x x₀))
    (fun y₁ y₂ x₀ ↦ by
      simp only [inner_add_right, map_add, add_smul]
      module)
    (fun c y₀ x₀ ↦ by
      simp only [real_inner_smul_right, map_smul, smul_eq_mul]
      module)
    (fun y₀ x₁ x₂ ↦ by
      simp only [inner_add_left, map_add, add_smul]
      module)
    (fun c y₀ x₀ ↦ by
      simp only [real_inner_smul_left, map_smul]
      module)).toContinuousBilinearMap

/-- Unfolding evaluation for `genSymOneForm`. -/
theorem genSymOneForm_def (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (x : M) (y₀ x₀ : TangentSpace I x) :
    genSymOneForm S α β x y₀ x₀ =
      α x • (inner ℝ x₀ y₀ • S.ξ x - S.η x y₀ • x₀) +
        β x • (inner ℝ (S.φ x x₀) y₀ • S.ξ x - S.η x y₀ • S.φ x x₀) := by
  rw [genSymOneForm]
  rfl

/-- Pointwise evaluation of `genSymOneForm`. -/
@[simp, grind =] theorem genSymOneForm_apply (S : AlmostParacontactMetricStructure I M)
    (α β : M → ℝ) (x : M) (y₀ x₀ : TangentSpace I x) :
    genSymOneForm S α β x y₀ x₀ =
      α x • (inner ℝ x₀ y₀ • S.ξ x - S.η x y₀ • x₀) +
        β x • (inner ℝ (S.φ x x₀) y₀ • S.ξ x - S.η x y₀ • S.φ x x₀) :=
  genSymOneForm_def S α β x y₀ x₀

/-- The prescribed torsion tensor of a generalized symmetric connection:
`T_x(u, v) = α(x)(η(u) v - η(v) u) + β(x)(η(u) φ v - η(v) φ u)`. -/
def genSymTorsion (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  (LinearMap.mk₂ ℝ
    (fun u v ↦
      α x • (S.η x u • v - S.η x v • u) +
        β x • (S.η x u • S.φ x v - S.η x v • S.φ x u))
    (fun u₁ u₂ v ↦ by
      simp only [map_add, add_smul]
      module)
    (fun c u v ↦ by
      simp only [map_smul, smul_eq_mul]
      module)
    (fun u v₁ v₂ ↦ by
      simp only [map_add, add_smul]
      module)
    (fun c u v ↦ by
      simp only [map_smul, smul_eq_mul]
      module)).toContinuousBilinearMap

/-- Unfolding evaluation for `genSymTorsion`. -/
theorem genSymTorsion_def (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (x : M) (u v : TangentSpace I x) :
    genSymTorsion S α β x u v =
      α x • (S.η x u • v - S.η x v • u) +
        β x • (S.η x u • S.φ x v - S.η x v • S.φ x u) := by
  rw [genSymTorsion]
  rfl

/-- Pointwise evaluation of `genSymTorsion`. -/
@[simp, grind =] theorem genSymTorsion_apply (S : AlmostParacontactMetricStructure I M)
    (α β : M → ℝ) (x : M) (u v : TangentSpace I x) :
    genSymTorsion S α β x u v =
      α x • (S.η x u • v - S.η x v • u) +
        β x • (S.η x u • S.φ x v - S.η x v • S.φ x u) :=
  genSymTorsion_def S α β x u v

/-- Skew-symmetry of `genSymTorsion`. -/
theorem genSymTorsion_antisymm (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (x : M) (u v : TangentSpace I x) :
    genSymTorsion S α β x u v = -genSymTorsion S α β x v u := by
  simp only [genSymTorsion_apply]
  module

/-- Identification `contorsionForm I M (genSymTorsion S α β) = genSymOneForm S α β`. -/
theorem contorsionForm_genSymTorsion_eq
    (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) :
    CovariantDerivative.contorsionForm I M (genSymTorsion S α β) = genSymOneForm S α β := by
  ext x y₀ x₀
  apply ext_inner_right ℝ
  intro z₀
  have hφc (a b : TangentSpace I x) :
      inner ℝ (S.φ x a) b = inner ℝ (S.φ x b) a := by
    rw [S.inner_φ_left, real_inner_comm, S.inner_φ_left]
  have hmul :
      2 * inner ℝ (CovariantDerivative.contorsionForm I M (genSymTorsion S α β) x y₀ x₀) z₀ =
        2 * inner ℝ (genSymOneForm S α β x y₀ x₀) z₀ := by
    rw [CovariantDerivative.two_mul_inner_contorsionForm (genSymTorsion_antisymm S α β x)]
    simp only [genSymTorsion_apply, genSymOneForm_apply, inner_add_left, inner_sub_left,
      real_inner_smul_left, S.inner_ξ_left]
    rw [real_inner_comm y₀ x₀, real_inner_comm z₀ y₀, real_inner_comm z₀ x₀,
      hφc y₀ x₀, hφc y₀ z₀, hφc z₀ x₀]
    ring
  linarith

end GenSymTensors

section GeneralizedSymmetricConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **generalized symmetric metric connection** `∇̅` on `(M, φ, ξ, η, g)` with parameter
functions `α, β : M → ℝ`:
`∇̅_u Y = ∇_u Y + α { ⟪u, Y⟫ ξ - η(Y) u } + β { ⟪φ u, Y⟫ ξ - η(Y) φ u }`. -/
def genSymConn (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  (leviCivitaConnection I M).addOneForm (genSymOneForm S α β)

/-- Unfolding lemma for `genSymConn`. -/
theorem genSymConn_def (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) :
    genSymConn S α β = (leviCivitaConnection I M).addOneForm (genSymOneForm S α β) := by
  rw [genSymConn]

/-- Pointwise evaluation of `genSymConn` on a vector field `Y` at `x` along `u`. -/
@[simp] theorem genSymConn_apply (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    genSymConn S α β Y x u =
      leviCivitaConnection I M Y x u +
        α x • (inner ℝ u (Y x) • S.ξ x - S.η x (Y x) • u) +
        β x • (inner ℝ (S.φ x u) (Y x) • S.ξ x - S.η x (Y x) • S.φ x u) := by
  rw [genSymConn_def]
  simp only [addOneForm_apply, add_apply, genSymOneForm_apply, add_assoc]

/-- The specialized generalized symmetric metric connection for constant scalars `α, β : ℝ`. -/
def genSymConnConst (S : AlmostParacontactMetricStructure I M) (α β : ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  genSymConn S (fun _ ↦ α) (fun _ ↦ β)

/-- Unfolding lemma for `genSymConnConst`. -/
theorem genSymConnConst_def (S : AlmostParacontactMetricStructure I M) (α β : ℝ) :
    genSymConnConst S α β = genSymConn S (fun _ ↦ α) (fun _ ↦ β) := by
  rw [genSymConnConst]

/-- Pointwise evaluation of `genSymConnConst`. -/
@[simp] theorem genSymConnConst_apply (S : AlmostParacontactMetricStructure I M) (α β : ℝ)
    (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    genSymConnConst S α β Y x u =
      leviCivitaConnection I M Y x u +
        α • (inner ℝ u (Y x) • S.ξ x - S.η x (Y x) • u) +
        β • (inner ℝ (S.φ x u) (Y x) • S.ξ x - S.η x (Y x) • S.φ x u) := by
  rw [genSymConnConst_def, genSymConn_apply]

private theorem cmdiff_genSymOneForm_apply (S : AlmostParacontactMetricStructure I M)
    {α β : M → ℝ} (hα : ContMDiff I 𝓘(ℝ) ∞ α) (hβ : ContMDiff I 𝓘(ℝ) ∞ β)
    {U Z : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hZ : CMDiff ∞ (T% Z)) :
    CMDiff ∞ (T% fun x ↦ genSymOneForm S α β x (Z x) (U x)) := by
  have hUZ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ inner ℝ (U x) (Z x)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hU hZ
  have hφU := S.contMDiff_φ_apply hU
  have hφUZ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ inner ℝ (S.φ x (U x)) (Z x)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hφU hZ
  have hηZ := S.contMDiff_η_apply hZ
  have hA1 : CMDiff ∞ (T% fun x ↦ α x • (inner ℝ (U x) (Z x) • S.ξ x - S.η x (Z x) • U x)) :=
    hα.smul_section ((hUZ.smul_section S.contMDiff_ξ).sub_section (hηZ.smul_section hU))
  have hA2 : CMDiff ∞ (T% fun x ↦
      β x • (inner ℝ (S.φ x (U x)) (Z x) • S.ξ x - S.η x (Z x) • S.φ x (U x))) :=
    hβ.smul_section ((hφUZ.smul_section S.contMDiff_ξ).sub_section (hηZ.smul_section hφU))
  refine (hA1.add_section hA2).congr fun x ↦ ?_
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1

/-- Smoothness of `genSymOneForm` evaluated on smooth sections. -/
theorem mdifferentiableAt_genSymOneForm_apply (S : AlmostParacontactMetricStructure I M)
    {α β : M → ℝ} (hα : ContMDiff I 𝓘(ℝ) ∞ α) (hβ : ContMDiff I 𝓘(ℝ) ∞ β)
    {U Z : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    MDiffAt (T% fun y ↦ genSymOneForm S α β y (Z y) (U y)) x :=
  (cmdiff_genSymOneForm_apply S hα hβ hU hZ x).mdifferentiableAt (by simp)

/-- For smooth functions `α, β : M → ℝ`, the generalized symmetric metric connection
`genSymConn S α β` is a smooth covariant derivative. -/
theorem contMDiffCovariantDerivative_genSymConn [T2Space M]
    (S : AlmostParacontactMetricStructure I M) {α β : M → ℝ}
    (hα : ContMDiff I 𝓘(ℝ) ∞ α) (hβ : ContMDiff I 𝓘(ℝ) ∞ β) :
    ContMDiffCovariantDerivative (genSymConn S α β) ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ genSymConn S α β σ x)).2 fun X hX ↦ ?_
  have hLC := (leviCivitaConnection I M).contMDiff_apply hX (by simpa using hσ')
  have hA := cmdiff_genSymOneForm_apply S hα hβ hX hσ'
  refine (hLC.add_section hA).congr fun x ↦ ?_
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1

/-- Smoothness instance for constant-parameter generalized symmetric metric connections. -/
instance instContMDiffCovariantDerivativeGenSymConnConst [T2Space M]
    (S : AlmostParacontactMetricStructure I M) (α β : ℝ) :
    ContMDiffCovariantDerivative (genSymConnConst S α β) ∞ := by
  rw [genSymConnConst_def]
  exact contMDiffCovariantDerivative_genSymConn S contMDiff_const contMDiff_const

/-- Metric compatibility `(∇̅_x g)(y, z) = 0` for `genSymConn S α β`. -/
theorem genSymConn_isMetricCompatible (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) :
    CovariantDerivative.IsMetricCompatible
      (V := fun x : M ↦ TangentSpace I x) (genSymConn S α β) := by
  rw [genSymConn_def, (isMetricCompatible_leviCivitaConnection I).addOneForm_iff]
  intro x x₀ u v
  have hφc (a b : TangentSpace I x) :
      inner ℝ a (S.φ x b) = inner ℝ b (S.φ x a) := by
    rw [S.inner_φ_right, real_inner_comm]
  simp only [genSymOneForm_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, S.inner_ξ_left, S.inner_ξ_right,
    S.inner_φ_left x x₀ u, S.inner_φ_left x x₀ v]
  rw [real_inner_comm u x₀, hφc u x₀]
  ring

/-- Identification of `genSymConn S α β` with Hayden–Cartan `connectionWithTorsion`. -/
theorem genSymConn_eq_connectionWithTorsion
    (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) :
    genSymConn S α β =
      CovariantDerivative.connectionWithTorsion I M (genSymTorsion S α β) := by
  rw [genSymConn_def, CovariantDerivative.connectionWithTorsion_def,
    contorsionForm_genSymTorsion_eq]

/-- Torsion tensor of `genSymConn S α β`. -/
theorem genSymConn_torsion (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) :
    (genSymConn S α β).torsion = genSymTorsion S α β := by
  rw [genSymConn_eq_connectionWithTorsion]
  exact CovariantDerivative.torsion_connectionWithTorsion I M (genSymTorsion_antisymm S α β)

/-- Pointwise evaluation of the torsion tensor of `genSymConn S α β`. -/
theorem genSymConn_torsion_apply (S : AlmostParacontactMetricStructure I M)
    (α β : M → ℝ) (x : M) (u v : TangentSpace I x) :
    (genSymConn S α β).torsion x u v =
      α x • (S.η x u • v - S.η x v • u) +
        β x • (S.η x u • S.φ x v - S.η x v • S.φ x u) := by
  rw [genSymConn_torsion, genSymTorsion_apply]

/-- Uniqueness of the generalized symmetric metric connection (section form). -/
theorem eq_genSymConn_of_isMetricCompatible
    (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (htors : cov.torsion = genSymTorsion S α β)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    cov Y x u = genSymConn S α β Y x u := by
  rw [genSymConn_eq_connectionWithTorsion]
  exact CovariantDerivative.eq_connectionWithTorsion_of_isMetricCompatible hcov
    (fun y a b ↦ by rw [htors]) hY u

/-- **Existence and uniqueness of the generalized symmetric metric connection** (Section 3,
Theorem 1): there exists a linear connection `cov` on `M` that is metric-compatible and has
torsion `genSymTorsion S α β`, and any metric-compatible connection with that torsion has zero
difference tensor from `cov` and agrees with `cov` on every differentiable vector field. -/
theorem exists_unique_genSymConn
    (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ) :
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _),
      CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov ∧
      cov.torsion = genSymTorsion S α β ∧
      ∀ cov' : CovariantDerivative I E (TangentSpace I : M → Type _),
        CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov' →
        cov'.torsion = genSymTorsion S α β →
        cov'.difference cov = 0 ∧
          ∀ ⦃Y : Π x : M, TangentSpace I x⦄ {x : M}, MDiffAt (T% Y) x →
            ∀ u : TangentSpace I x, cov' Y x u = cov Y x u := by
  refine ⟨genSymConn S α β, genSymConn_isMetricCompatible S α β, genSymConn_torsion S α β,
    fun cov' hcov' htors' ↦ ⟨?_, fun Y x hY u ↦
      eq_genSymConn_of_isMetricCompatible S α β hcov' htors' hY u⟩⟩
  rw [genSymConn_eq_connectionWithTorsion]
  exact CovariantDerivative.difference_connectionWithTorsion_eq_zero hcov'
    (fun x a b ↦ by rw [htors'])

/-- Covariant derivative `(∇̅_X φ)(Y) = ∇̅_X (φ Y) - φ (∇̅_X Y)` under the generalized symmetric
metric connection `genSymConn S α β`. -/
def genCovDerivPhi (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  genSymConn S α β (fun y ↦ S.φ y (Y y)) x (X x) -
    S.φ x (genSymConn S α β Y x (X x))

/-- Unfolding lemma for `genCovDerivPhi`. -/
theorem genCovDerivPhi_def (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    genCovDerivPhi S α β X Y x =
      genSymConn S α β (fun y ↦ S.φ y (Y y)) x (X x) -
        S.φ x (genSymConn S α β Y x (X x)) := by
  rw [genCovDerivPhi]

/-- Covariant derivative `(∇̅_X η)(Y) = X(η Y) - η(∇̅_X Y)` under the generalized symmetric metric
connection `genSymConn S α β`. -/
def genCovDerivEta (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) - S.η x (genSymConn S α β Y x (X x))

/-- Unfolding lemma for `genCovDerivEta`. -/
theorem genCovDerivEta_def (S : AlmostParacontactMetricStructure I M) (α β : M → ℝ)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    genCovDerivEta S α β X Y x =
      mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) - S.η x (genSymConn S α β Y x (X x)) := by
  rw [genCovDerivEta]

end GeneralizedSymmetricConnection

end Papers.arxiv_2304_00911

end
