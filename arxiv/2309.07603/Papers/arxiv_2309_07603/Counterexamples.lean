/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mehraj Ahmad Lone and Prince Majeed, "Warped product Quasi Bi-slant Submanifolds of Kaehler
Manifolds", arXiv:2309.07603 (staged 2023-09-14), https://arxiv.org/abs/2309.07603. Original
paper copyright (c) 2023 Mehraj Ahmad Lone and Prince Majeed, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4 (including statement corrections and explicit
counterexamples documented in README.md#formalization-notes); no endorsement by the original authors
is implied. See
Papers/arxiv_2309_07603/README.md. -/

public import Papers.arxiv_2309_07603.CovariantIdentities
public import Papers.arxiv_2309_07603.Examples

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Genuine-Carrier Counterexamples for `README.md#formalization-notes` (`arXiv:2309.07603`)

Compiling, genuine-carrier counterexamples witnessing every mathematical discrepancy in
*Warped product Quasi Bi-slant Submanifolds of Kaehler Manifolds* (`arXiv:2309.07603`,
`quasi_bislant.tex`) documented in
`README.md#formalization-notes`:

1. `erratum_eq29_not_selfAdjoint`: Section 2, Equation (2.9) — skew-adjointness
   `g(\phi e_1, e_2) = 1 \neq -1 = g(e_1, \phi e_2)` on `\mathbb{C}^1`.
2. `erratum_prop41_counterexample`: Section 4, Proposition 4.1 — omitted
   directional derivative term on the proper quasi bi-slant immersion `example1ProdImmersion`
   (`\mathbb{R}^2 \times \mathbb{R}^4 \to \mathbb{C}^7`).
3. `erratum_prop42_literal_counterexample` and `erratum_prop42_counterexample`: Section 4,
   Proposition 4.2 — first refuting the literal statement (`IsProperQuasiBiSlant`,
   `X \in \Gamma(D_1)`) on `example1ProdImmersion`, and second showing that even with the intended
   hypothesis `X \in \Gamma(D)` Equation (4.3) fails without integrability of `D_1` and `D_2`.
4. `example1_Z1_Z3_inner_ne_zero`: Section 7, Example 1 — `⟪Z_1, Z_3⟫ = ⟪Z_2, Z_4⟫ = 2 \neq 0` in
   `\mathbb{C}^6`.
5. `erratum_example2_metric_mismatch`: Section 7, Example 2 — the induced metric
   `ds^2 + dt^2 + 3(dv^2 + dw^2) + (v^2 + w^2)du^2` is `(M_T \times M_{\theta_1}) \times_f M_\perp`
   rather than `M_T \times_f (M_{\theta_1} \times M_\perp)`.

## Source correspondence

* `quasi_bislant.tex`, Section 2, Section 4, and Section 7 (Example 1, Example 2).
* `README.md#formalization-notes`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2309_07603

/-- **Counterexample for Equation (2.9)**: on the identity isometric immersion
`id : \mathbb{R}^2 \to \mathbb{R}^2` equipped with `stdComplexStructure 1` (a Kähler manifold),
`⟪\phi_0(e_1), e_2⟫ = 1 \neq -1 = ⟪e_1, \phi_0(e_2)⟫`, refuting self-adjointness
`g(TX, Y) = g(X, TY)` for `T = \phi`. -/
theorem erratum_eq29_not_selfAdjoint :
    let R2 := EuclideanSpace ℝ (Fin 2)
    let e₁ : TangentSpace 𝓘(ℝ, R2) (0 : R2) :=
      (NormedSpace.fromTangentSpace (0 : R2)).symm (WithLp.toLp 2 ![1, 0])
    let e₂ : TangentSpace 𝓘(ℝ, R2) (0 : R2) :=
      (NormedSpace.fromTangentSpace (0 : R2)).symm (WithLp.toLp 2 ![0, 1])
    inner ℝ (tanAlmostComplex 𝓘(ℝ, R2) 𝓘(ℝ, R2) (id : R2 → R2) (stdComplexStructure 1) 0 e₁)
        e₂ ≠
      inner ℝ e₁
        (tanAlmostComplex 𝓘(ℝ, R2) 𝓘(ℝ, R2) (id : R2 → R2) (stdComplexStructure 1) 0 e₂) := by
  dsimp only
  let R2 := EuclideanSpace ℝ (Fin 2)
  have hid (u v : TangentSpace 𝓘(ℝ, R2) (0 : R2)) :
      inner ℝ (tanAlmostComplex 𝓘(ℝ, R2) 𝓘(ℝ, R2) (id : R2 → R2) (stdComplexStructure 1) 0 u) v =
        inner ℝ (stdComplexLinearMap 1 (NormedSpace.fromTangentSpace (0 : R2) u))
          (NormedSpace.fromTangentSpace (0 : R2) v) := by
    rw [inner_tanAlmostComplex_eq_inner_J, inner_tangentSpace_vectorSpace,
      stdComplexStructure_fromTangentSpace 1, mfderiv_id]
    rfl
  rw [hid]
  conv_rhs => rw [real_inner_comm]
  rw [hid]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  have h1 : inner ℝ (stdComplexLinearMap 1 (WithLp.toLp 2 ![1, 0]))
      (WithLp.toLp 2 ![0, 1]) = 1 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, stdComplexLinearMap_apply]
    norm_num
  have h2 : inner ℝ (stdComplexLinearMap 1 (WithLp.toLp 2 ![0, 1]))
      (WithLp.toLp 2 ![1, 0]) = -1 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, stdComplexLinearMap_apply]
    norm_num
  rw [h1, h2]
  norm_num

/-- **Counterexample for `README.md#formalization-notes` (Section 7, Example 1)**: in
`\mathbb{C}^6`, `Z_1` and `Z_3`
are not orthogonal (`⟪Z_1, Z_3⟫ = 2 ≠ 0`), and similarly `⟪Z_2, Z_4⟫ = 2 ≠ 0`. -/
theorem example1_Z1_Z3_inner_ne_zero (θ₁ θ₂ : ℝ) :
    inner ℝ (example1Z₁ θ₁) (example1Z₃ θ₂) = 2 ∧
      inner ℝ (example1Z₂ θ₁) (example1Z₄ θ₂) = 2 :=
  example1_Z1_Z3_inner θ₁ θ₂

/-- **Counterexample for `README.md#formalization-notes` (Section 7, Example 2)**: the induced
metric
`ds^2 + dt^2 + 3(dv^2 + dw^2) + (v^2 + w^2)du^2` is a warped product
`(M_T \times M_{\theta_1}) \times_f M_\perp` (not `M_T \times_f (M_{\theta_1} \times M_\perp)`):
at `(u, v, w, s, t) = (0, 2, 0, 0, 0)`, the `dv^2` coefficient is `3` whereas the claimed
factorization `g_{M_T} + f^2 g_{M_2}` with `f = \sqrt{v^2 + w^2}` and
`g_{M_2} = 3(dv^2 + dw^2) + du^2` gives `(v^2 + w^2) \cdot 3 = 12 \neq 3`. -/
theorem erratum_example2_metric_mismatch :
    let p : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 2, 0, 0, 0]
    let e_v : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single 1 1
    let f_sq : ℝ := (p 1) ^ 2 + (p 2) ^ 2
    inner ℝ (fderiv ℝ example2Immersion p e_v) (fderiv ℝ example2Immersion p e_v) ≠
      f_sq * 3 := by
  dsimp only
  rw [(example2Immersion_fderiv_basis (WithLp.toLp 2 ![0, 2, 0, 0, 0])).2.1,
    (example2_metric_coeffs _ 2 0).2.1]
  norm_num

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev R4 := EuclideanSpace ℝ (Fin 4)
private abbrev R14 := EuclideanSpace ℝ (Fin 14)

private abbrev I24 := 𝓘(ℝ, R2).prod 𝓘(ℝ, R4)
private abbrev I4 := 𝓘(ℝ, R4)
private abbrev I14 := 𝓘(ℝ, R14)

private def vec4 (a0 a1 a2 a3 : ℝ) : R4 := WithLp.toLp 2 ![a0, a1, a2, a3]

private def prodTangentVec (p : R2 × R4) (u : R4) : TangentSpace I24 p :=
  (tangentSpaceProdEquiv p).symm
    ((0 : TangentSpace 𝓘(ℝ, R2) p.1), (NormedSpace.fromTangentSpace p.2).symm u)

private lemma tangentSpaceProdEquiv_prodTangentVec (p : R2 × R4) (u : R4) :
    tangentSpaceProdEquiv p (prodTangentVec p u) =
      ((0 : TangentSpace 𝓘(ℝ, R2) p.1), (NormedSpace.fromTangentSpace p.2).symm u) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private lemma prodTangentVec_eq_prodVectorField (V₂ : Π y : R4, TangentSpace I4 y)
    (h : ∀ p : R2 × R4,
      tangentSpaceProdEquiv p (prodTangentVec p (NormedSpace.fromTangentSpace p.2 (V₂ p.2))) =
        (0, V₂ p.2)) :
    (fun p : R2 × R4 ↦ prodTangentVec p (NormedSpace.fromTangentSpace p.2 (V₂ p.2))) =
      prodVectorField (0 : Π x : R2, TangentSpace 𝓘(ℝ, R2) x) V₂ := by
  ext p
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_prodVectorField]
  exact h p

private def e0R4 : R4 := vec4 1 0 0 0
private def e1R4 : R4 := vec4 0 1 0 0

private def linearCoordProj0 : R4 →L[ℝ] R4 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight e0R4

private lemma linearCoordProj0_apply (y : R4) : linearCoordProj0 y = vec4 (y 0) 0 0 0 := by
  ext i
  fin_cases i
  · change y 0 * (1 : ℝ) = y 0; ring
  · change y 0 * (0 : ℝ) = 0; ring
  · change y 0 * (0 : ℝ) = 0; ring
  · change y 0 * (0 : ℝ) = 0; ring

private def linearCoordShift1 : R4 →L[ℝ] R4 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight e1R4

private lemma linearCoordShift1_apply (y : R4) : linearCoordShift1 y = vec4 0 (y 0) 0 0 := by
  ext i
  fin_cases i
  · change y 0 * (0 : ℝ) = 0; ring
  · change y 0 * (1 : ℝ) = y 0; ring
  · change y 0 * (0 : ℝ) = 0; ring
  · change y 0 * (0 : ℝ) = 0; ring

private def cxX (p : R2 × R4) : TangentSpace I24 p := prodTangentVec p e0R4

private def cxY (p : R2 × R4) : TangentSpace I24 p := prodTangentVec p (vec4 (p.2 0) 0 0 0)

private def cxZ41 (p : R2 × R4) : TangentSpace I24 p :=
  tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p (cxY p)

private def cxZ42 (p : R2 × R4) : TangentSpace I24 p := prodTangentVec p (vec4 0 (p.2 0) 0 0)

private lemma cxY_cmd : ContMDiff I24 I24.tangent ∞ (T% cxY) := by
  let Y₂ : Π y : R4, TangentSpace I4 y := fun y ↦
    (NormedSpace.fromTangentSpace y).symm (linearCoordProj0 y)
  have hY₂_eq : (Y₂ : R4 → R4) = linearCoordProj0 := funext fun y ↦
    NormedSpace.fromTangentSpace_symm_apply y _
  have hY₂_cmd : ContMDiff I4 I4.tangent ∞ (T% Y₂) :=
    (contMDiff_vectorSpace_iff_contDiff (E := R4) (n := ∞) (V := Y₂)).mpr
      (hY₂_eq ▸ linearCoordProj0.contDiff)
  have hprod : ContMDiff I24 I24.tangent ∞
      (T% (prodVectorField (0 : Π x : R2, TangentSpace 𝓘(ℝ, R2) x) Y₂)) :=
    contMDiff_prodVectorField
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, R2))) hY₂_cmd
  have hY_eq : cxY = prodVectorField (0 : Π x : R2, TangentSpace 𝓘(ℝ, R2) x) Y₂ := by
    ext p
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, cxY, tangentSpaceProdEquiv_prodTangentVec]
    apply Prod.ext
    · rfl
    · apply (NormedSpace.fromTangentSpace p.2).injective
      simp only [Y₂, ContinuousLinearEquiv.apply_symm_apply, linearCoordProj0_apply]
  rwa [hY_eq]

private lemma cxX_cmd : ContMDiff I24 I24.tangent ∞ (T% cxX) := by
  let X₂ : Π y : R4, TangentSpace I4 y := fun y ↦
    (NormedSpace.fromTangentSpace y).symm e0R4
  have hX₂_cmd : ContMDiff I4 I4.tangent ∞ (T% X₂) :=
    (contMDiff_vectorSpace_iff_contDiff (E := R4) (n := ∞) (V := X₂)).mpr
      (by
        have heq : (X₂ : R4 → R4) = fun _ ↦ e0R4 :=
          funext fun y ↦ NormedSpace.fromTangentSpace_symm_apply y _
        rw [heq]; exact contDiff_const)
  have hprod : ContMDiff I24 I24.tangent ∞
      (T% (prodVectorField (0 : Π x : R2, TangentSpace 𝓘(ℝ, R2) x) X₂)) :=
    contMDiff_prodVectorField
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, R2))) hX₂_cmd
  have hX_eq : cxX = prodVectorField (0 : Π x : R2, TangentSpace 𝓘(ℝ, R2) x) X₂ := by
    ext p
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, cxX, tangentSpaceProdEquiv_prodTangentVec]
    rfl
  rwa [hX_eq]

private lemma cxZ42_cmd : ContMDiff I24 I24.tangent ∞ (T% cxZ42) := by
  let Z₂ : Π y : R4, TangentSpace I4 y := fun y ↦
    (NormedSpace.fromTangentSpace y).symm (linearCoordShift1 y)
  have hZ₂_eq : (Z₂ : R4 → R4) = linearCoordShift1 := funext fun y ↦
    NormedSpace.fromTangentSpace_symm_apply y _
  have hZ₂_cmd : ContMDiff I4 I4.tangent ∞ (T% Z₂) :=
    (contMDiff_vectorSpace_iff_contDiff (E := R4) (n := ∞) (V := Z₂)).mpr
      (hZ₂_eq ▸ linearCoordShift1.contDiff)
  have hprod : ContMDiff I24 I24.tangent ∞
      (T% (prodVectorField (0 : Π x : R2, TangentSpace 𝓘(ℝ, R2) x) Z₂)) :=
    contMDiff_prodVectorField
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, R2))) hZ₂_cmd
  have hZ_eq : cxZ42 = prodVectorField (0 : Π x : R2, TangentSpace 𝓘(ℝ, R2) x) Z₂ := by
    ext p
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, cxZ42, tangentSpaceProdEquiv_prodTangentVec]
    apply Prod.ext
    · rfl
    · apply (NormedSpace.fromTangentSpace p.2).injective
      simp only [Z₂, ContinuousLinearEquiv.apply_symm_apply, linearCoordShift1_apply]
  rwa [hZ_eq]

private lemma example1ProdImmersion_shape_zero (p₀ : R2 × R4)
    (ξ : TangentSpace I14 (example1ProdImmersion p₀)) (u : TangentSpace I24 p₀) :
    immersionShapeOperator I24 I14 example1ProdImmersion p₀ ξ u = 0 := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_immersionShapeOperator_apply
      (example1ProdImmersion.contMDiff.contMDiffAt.of_le (by simp)),
    inner_zero_left]
  let w_v : R2 × R4 :=
    (NormedSpace.fromTangentSpace p₀.1 (tangentSpaceProdEquiv p₀ w).1,
      NormedSpace.fromTangentSpace p₀.2 (tangentSpaceProdEquiv p₀ w).2)
  let W₁ : Π x : R2, TangentSpace 𝓘(ℝ, R2) x :=
    fun x ↦ (NormedSpace.fromTangentSpace x).symm w_v.1
  let W₂ : Π y : R4, TangentSpace I4 y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm w_v.2
  let W : Π p : R2 × R4, TangentSpace I24 p := prodVectorField W₁ W₂
  have hW_p0 : W p₀ = w := by
    apply (tangentSpaceProdEquiv p₀).injective
    rw [tangentSpaceProdEquiv_prodVectorField]
    apply Prod.ext <;> simp [W₁, W₂, w_v]
  have h1 : ContMDiff 𝓘(ℝ, R2) 𝓘(ℝ, R2).tangent ∞ (T% W₁) :=
    (contMDiff_vectorSpace_iff_contDiff (E := R2) (n := ∞) (V := W₁)).mpr
      (by
        have heq : (W₁ : R2 → R2) = fun _ ↦ w_v.1 :=
          funext fun x ↦ NormedSpace.fromTangentSpace_symm_apply x w_v.1
        rw [heq]; exact contDiff_const)
  have h2 : ContMDiff I4 I4.tangent ∞ (T% W₂) :=
    (contMDiff_vectorSpace_iff_contDiff (E := R4) (n := ∞) (V := W₂)).mpr
      (by
        have heq : (W₂ : R4 → R4) = fun _ ↦ w_v.2 :=
          funext fun y ↦ NormedSpace.fromTangentSpace_symm_apply y w_v.2
        rw [heq]; exact contDiff_const)
  have hW_cmd : ContMDiff I24 I24.tangent ∞ (T% W) := contMDiff_prodVectorField h1 h2
  have hgauss :=
    pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
      (isIsometricImmersion_example1ProdImmersion.of_le (by simp))
      (hW_cmd.mdifferentiable (by simp) p₀) u
  have hpb0 :
      pullbackCovDeriv I24 I14 example1ProdImmersion
        (fun q ↦ mfderiv I24 I14 example1ProdImmersion q (W q)) p₀ u = 0 := by
    let σ : Π z : R14, TangentSpace I14 z :=
      fun z ↦ (NormedSpace.fromTangentSpace z).symm (example1ProdLinearMap w_v)
    have hconst :
        (fun q : R2 × R4 ↦ mfderiv I24 I14 example1ProdImmersion q (W q)) =
          fun q ↦ σ (example1ProdImmersion q) := by
      ext q
      apply (NormedSpace.fromTangentSpace (example1ProdImmersion q)).injective
      rw [mfderiv_example1ProdImmersion, ContinuousLinearEquiv.apply_symm_apply]
      simp [W, W₁, W₂]
    have hσ_cmd : ContMDiff I14 I14.tangent ∞ (T% σ) :=
      (contMDiff_vectorSpace_iff_contDiff (E := R14) (n := ∞) (V := σ)).mpr
        (by
          have heq : (σ : R14 → R14) = fun _ ↦ example1ProdLinearMap w_v :=
            funext fun z ↦ NormedSpace.fromTangentSpace_symm_apply z _
          rw [heq]; exact contDiff_const)
    rw [hconst, pullbackCovDeriv_def,
      CovariantDerivative.pullback_comp_apply (leviCivitaConnection I14 R14)
        example1ProdImmersion (example1ProdImmersion.contMDiff.mdifferentiable (by simp) p₀)
        (hσ_cmd.mdifferentiable (by simp) (example1ProdImmersion p₀))]
    have hmf_eq :
        (mfderiv I24 I14 example1ProdImmersion p₀ u : TangentSpace I14 (example1ProdImmersion p₀)) =
          (tangentSpaceCastModel I14 (example1ProdImmersion p₀)).symm
            (tangentSpaceCastModel I14 (example1ProdImmersion p₀)
              (mfderiv I24 I14 example1ProdImmersion p₀ u)) :=
      (ContinuousLinearEquiv.symm_apply_apply _ _).symm
    apply (tangentSpaceCastModel I14 (example1ProdImmersion p₀)).injective
    rw [hmf_eq, map_zero,
      leviCivitaConnection_eq_fderiv_model_space
        ((hσ_cmd.mdifferentiable (by simp) (example1ProdImmersion p₀)) |>
          (mdifferentiableAt_vectorSpace_iff_differentiableAt (E := R14)).mp)]
    have hσ_eq : (σ : R14 → R14) = fun _ ↦ example1ProdLinearMap w_v :=
      funext fun z ↦ NormedSpace.fromTangentSpace_symm_apply z _
    rw [hσ_eq,
      (hasFDerivAt_const (example1ProdLinearMap w_v) (example1ProdImmersion p₀)).fderiv]
    rfl
  have hproj := congrArg
    (LinearMap.range (mfderiv I24 I14 example1ProdImmersion p₀).toLinearMap)ᗮ.starProjection hgauss
  have horth0 :
      (LinearMap.range (mfderiv I24 I14 example1ProdImmersion p₀).toLinearMap)ᗮ.starProjection
        (mfderiv I24 I14 example1ProdImmersion p₀
          ((leviCivitaConnection I24 (R2 × R4) W p₀) u)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero ⟨_, rfl⟩
  rw [hpb0, map_zero, map_add, horth0, zero_add,
    Submodule.starProjection_eq_self_iff.mpr
      (TauCeti.Manifold.manifoldSecondFundamentalForm_mem_orthogonal
        example1ProdImmersion p₀ u (W p₀)),
    hW_p0] at hproj
  rw [← hproj, inner_zero_left]

private lemma erratum_prop41_mvfderiv_quad :
    let p₀ : R2 × R4 := (0, e0R4)
    mvfderiv I24 (fun q : R2 × R4 ↦ (8 / 81 : ℝ) * (q.2 0) ^ 2) p₀ (cxX p₀) = 16 / 81 := by
  dsimp only
  let p₀ : R2 × R4 := (0, e0R4)
  let g : R4 → ℝ := fun y ↦ (8 / 81 : ℝ) * (y 0) ^ 2
  have hg_eq : (fun q : R2 × R4 ↦ (8 / 81 : ℝ) * (q.2 0) ^ 2) = g ∘ Prod.snd := rfl
  rw [hg_eq, TauCeti.mvfderiv_comp_snd_apply (I := 𝓘(ℝ, R2)) (J := I4) g p₀ (cxX p₀)]
  have hX2 : (tangentSpaceProdEquiv p₀ (cxX p₀)).2 =
      (NormedSpace.fromTangentSpace p₀.2).symm e0R4 := by
    rw [cxX, tangentSpaceProdEquiv_prodTangentVec]
  have hmvf : mvfderiv I4 g p₀.2 (tangentSpaceProdEquiv p₀ (cxX p₀)).2 =
      mvfderiv I4 g p₀.2 ((NormedSpace.fromTangentSpace p₀.2).symm e0R4) :=
    congrArg (mvfderiv I4 g p₀.2) hX2
  rw [show mvfderiv I4 g p₀.2 (cxX p₀).2 =
      mvfderiv I4 g p₀.2 ((NormedSpace.fromTangentSpace p₀.2).symm e0R4) from
    (congrArg (mvfderiv I4 g p₀.2)
      (congrArg Prod.snd (tangentSpaceProdEquiv_apply p₀ (cxX p₀)))).symm.trans hmvf,
    TauCeti.mvfderiv_eq_fderiv_apply]
  have hcoord : HasFDerivAt (fun y : R4 ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) p₀.2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).hasFDerivAt
  have hsq : HasFDerivAt g
      ((8 / 81 : ℝ) • ((↑(2 : ℕ) * (p₀.2 0) ^ (2 - 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) p₀.2 :=
    ((hasDerivAt_pow 2 (p₀.2 0)).comp_hasFDerivAt p₀.2 hcoord).const_mul (8 / 81 : ℝ)
  rw [hsq.fderiv]
  change (8 / 81 : ℝ) * (↑(2 : ℕ) * (p₀.2 0) ^ (2 - 1) *
      NormedSpace.fromTangentSpace (𝕜 := ℝ) p₀.2
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p₀.2).symm e0R4) 0) =
    16 / 81
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp only [p₀, e0R4, vec4, Matrix.cons_val_zero]
  norm_num

private lemma erratum_prop41_counterexample_aux :
    let p₀ : R2 × R4 := (0, e0R4)
    let θ := Real.arccos (1 / 3 : ℝ)
    let QY : Π p : R2 × R4, TangentSpace I24 p := fun p ↦ (example1ProdD₁ p).starProjection (cxY p)
    let RY : Π p : R2 × R4, TangentSpace I24 p := fun p ↦ (example1ProdD₂ p).starProjection (cxY p)
    IsProperQuasiBiSlant I24 I14 example1ProdImmersion (stdComplexStructure 7)
        example1ProdD example1ProdD₁ example1ProdD₂ θ θ ∧
      (∀ p, cxX p ∈ example1ProdD₁ p) ∧ (∀ p, cxY p ∈ example1ProdD₁ p ⊔ example1ProdD₂ p) ∧
      (∀ p, cxZ41 p ∈ example1ProdD₁ p ⊔ example1ProdD₂ p) ∧
      inner ℝ (leviCivitaConnection I24 (R2 × R4) cxY p₀ (cxX p₀))
          (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (cxZ41 p₀)) ≠
        Real.cos θ ^ 2 * inner ℝ (leviCivitaConnection I24 (R2 × R4) QY p₀ (cxX p₀))
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (cxZ41 p₀)) +
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                  (QY p₀)))
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (cxZ41 p₀)))
            (cxX p₀) -
          Real.sin θ ^ 2 * inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (cxZ41 p₀))
              (cxX p₀)) (QY p₀) +
          Real.cos θ ^ 2 * inner ℝ (leviCivitaConnection I24 (R2 × R4) RY p₀ (cxX p₀))
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (cxZ41 p₀)) +
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                  (RY p₀)))
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (cxZ41 p₀)))
            (cxX p₀) -
          Real.sin θ ^ 2 * inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (cxZ41 p₀))
              (cxX p₀)) (RY p₀) +
          inner ℝ (normalCovDeriv I24 I14 example1ProdImmersion
              (fun q ↦ norAlmostComplex I24 I14 example1ProdImmersion
                (stdComplexStructure 7) q (cxZ41 q))
              p₀ (cxX p₀))
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (QY p₀))) +
          inner ℝ (normalCovDeriv I24 I14 example1ProdImmersion
              (fun q ↦ norAlmostComplex I24 I14 example1ProdImmersion
                (stdComplexStructure 7) q (cxZ41 q))
              p₀ (cxX p₀))
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (RY p₀))) +
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (QY p₀))
              (cxZ41 p₀)) (cxX p₀) +
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (RY p₀))
              (cxZ41 p₀)) (cxX p₀) := by
  dsimp only
  have hw := isWarpedProductQuasiBiSlant_example1Prod
  have hprop := hw.1
  have hqbs := hprop.toIsQuasiBiSlant
  have hiso := isIsometricImmersion_example1ProdImmersion
  have hK := isKahlerStructure_stdComplexStructure 7
  have hJ := hK.isRiemannianHermitian
  let p₀ : R2 × R4 := (0, e0R4)
  have hX_mem : ∀ p, cxX p ∈ example1ProdD₁ p := fun p ↦
    mem_example1ProdD₁_zero_mk p e0R4 rfl rfl
  have hY_D₁ : ∀ p, cxY p ∈ example1ProdD₁ p := fun p ↦
    mem_example1ProdD₁_zero_mk p (vec4 (p.2 0) 0 0 0) rfl rfl
  have hZ_D₁ : ∀ p, cxZ41 p ∈ example1ProdD₁ p := fun p ↦
    hqbs.tanAlmostComplex_mem_D₁ hiso hJ (hY_D₁ p)
  refine ⟨hprop, hX_mem, fun p ↦ Submodule.mem_sup_left (hY_D₁ p),
    fun p ↦ Submodule.mem_sup_left (hZ_D₁ p), ?_⟩
  have hY_cmd : ContMDiff I24 I24.tangent ∞ (T% cxY) := cxY_cmd
  have hZ_cmd : ContMDiff I24 I24.tangent ∞ (T% cxZ41) := fun p ↦
    contMDiffAt_tanAlmostComplex_apply (n := (⊤ : ℕ∞))
      (I := I24) (I' := I14) (φ := example1ProdImmersion) (stdComplexStructure 7) (hY_cmd p)
  have hQY_eq : (fun p : R2 × R4 ↦ (example1ProdD₁ p).starProjection (cxY p)) = cxY :=
    funext fun p ↦ Submodule.starProjection_eq_self_iff.mpr (hY_D₁ p)
  have hRY_eq : (fun p : R2 × R4 ↦ (example1ProdD₂ p).starProjection (cxY p)) = 0 :=
    funext fun p ↦ hqbs.decomp.starProjection_D₂_of_mem_D₁ (hY_D₁ p)
  have hQY_cmd :
      ContMDiff I24 I24.tangent ∞
        (T% (fun p : R2 × R4 ↦ (example1ProdD₁ p).starProjection (cxY p))) := by
    have hT : (T% (fun p : R2 × R4 ↦ (example1ProdD₁ p).starProjection (cxY p))) = T% cxY :=
      funext fun p ↦ congrArg (TotalSpace.mk' (R2 × R4) p) (congrFun hQY_eq p)
    rw [hT]; exact hY_cmd
  have hRY_cmd :
      ContMDiff I24 I24.tangent ∞
        (T% (fun p : R2 × R4 ↦ (example1ProdD₂ p).starProjection (cxY p))) := by
    have hT : (T% (fun p : R2 × R4 ↦ (example1ProdD₂ p).starProjection (cxY p))) =
        Bundle.zeroSection (R2 × R4) (TangentSpace I24) :=
      funext fun p ↦ congrArg (TotalSpace.mk' (R2 × R4) p) (congrFun hRY_eq p)
    rw [hT]; exact Bundle.contMDiff_zeroSection ℝ (TangentSpace I24)
  have hexact := hqbs.inner_leviCivita_tanAlmostComplex_eq hiso hK (cxX p₀)
    (fun p ↦ Submodule.mem_sup_left (hY_D₁ p)) hZ_cmd hQY_cmd hRY_cmd
  dsimp only at hexact
  intro hbad
  have hdiff : mvfderiv I24 (fun q ↦
      inner ℝ (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
          (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
            ((example1ProdD₁ q).starProjection (cxY q))))
          (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q (cxZ41 q)) +
        inner ℝ (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
          (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
            ((example1ProdD₂ q).starProjection (cxY q))))
          (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q (cxZ41 q)))
      p₀ (cxX p₀) = 0 := by
    linarith [hexact, hbad]
  have hfun : (fun q : R2 × R4 ↦
      inner ℝ (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
          (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
            ((example1ProdD₁ q).starProjection (cxY q))))
          (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q (cxZ41 q)) +
        inner ℝ (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
          (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
            ((example1ProdD₂ q).starProjection (cxY q))))
          (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q (cxZ41 q))) =
      fun q : R2 × R4 ↦ (8 / 81 : ℝ) * (q.2 0) ^ 2 := by
    ext q
    rw [congrFun hQY_eq q, congrFun hRY_eq q, Pi.zero_apply, map_zero, map_zero,
      inner_zero_left, add_zero]
    have hZ_eq : cxZ41 q =
        tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q (cxY q) := rfl
    rw [hqbs.inner_norAlmostComplex_of_mem_D₁ hiso hJ
        (hqbs.tanAlmostComplex_mem_D₁ hiso hJ (hY_D₁ q)) (hZ_D₁ q),
      hZ_eq, hqbs.inner_tanAlmostComplex_of_mem_D₁ hiso hJ (hY_D₁ q) (hY_D₁ q)]
    have hcos : Real.cos (Real.arccos (1 / 3 : ℝ)) = 1 / 3 :=
      Real.cos_arccos (by norm_num) (by norm_num)
    have hsin_sq : Real.sin (Real.arccos (1 / 3 : ℝ)) ^ 2 = 8 / 9 := by
      have hsc := Real.sin_sq_add_cos_sq (Real.arccos (1 / 3 : ℝ))
      rw [hcos] at hsc; linarith
    have hYY : inner ℝ (cxY q) (cxY q) = (q.2 0) ^ 2 := by
      rw [inner_tangentSpace_prod q (cxY q) (cxY q), cxY, tangentSpaceProdEquiv_prodTangentVec,
        inner_zero_left, zero_add, inner_tangentSpace_vectorSpace]
      simp only [ContinuousLinearEquiv.apply_symm_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_four, vec4]
      change (q.2 0) * (q.2 0) + 0 * 0 + 0 * 0 + 0 * 0 = (q.2 0) ^ 2
      ring
    rw [hsin_sq, hcos, hYY]
    ring
  rw [hfun, erratum_prop41_mvfderiv_quad] at hdiff
  norm_num at hdiff

/-- **Genuine-carrier counterexample for Proposition 4.1**: on the proper quasi
bi-slant submanifold `example1ProdImmersion : \mathbb{R}^2 \times \mathbb{R}^4 \to \mathbb{C}^7`
(with `\theta_1 = \theta_2 = \arccos(1/3) \in (0, \pi/2)`), taking smooth sections
`X(p) = (0, e_u) \in \Gamma(D_1)`, `Y(p) = (0, p.2 0 \cdot e_u) \in \Gamma(D_1)`, and
`Z(p) = \phi_p(Y p) \in \Gamma(D_1)` at `p_0 = (0, e_u)` makes the directional derivative term
`-X(⟪\omega(\phi QY), \omega Z⟫ + ⟪\omega(\phi RY), \omega Z⟫)` omitted in Equation (4.2)
equal to `-16 / 81 \neq 0`, so the left-hand side of Equation (4.2) strictly differs from the
unedited right-hand side. -/
theorem erratum_prop41_counterexample :
    let R2 := EuclideanSpace ℝ (Fin 2)
    let R4 := EuclideanSpace ℝ (Fin 4)
    let R14 := EuclideanSpace ℝ (Fin 14)
    let I24 := 𝓘(ℝ, R2).prod 𝓘(ℝ, R4)
    let I14 := 𝓘(ℝ, R14)
    let θ := Real.arccos (1 / 3)
    let e0 : R4 := WithLp.toLp 2 ![1, 0, 0, 0]
    let p₀ : R2 × R4 := (0, e0)
    let X : Π p : R2 × R4, TangentSpace I24 p := fun p ↦
      (tangentSpaceProdEquiv p).symm
        ((0 : TangentSpace 𝓘(ℝ, R2) p.1), (NormedSpace.fromTangentSpace p.2).symm e0)
    let Y : Π p : R2 × R4, TangentSpace I24 p := fun p ↦
      (tangentSpaceProdEquiv p).symm
        ((0 : TangentSpace 𝓘(ℝ, R2) p.1),
          (NormedSpace.fromTangentSpace p.2).symm (WithLp.toLp 2 ![p.2 0, 0, 0, 0]))
    let Z : Π p : R2 × R4, TangentSpace I24 p := fun p ↦
      tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p (Y p)
    let QY : Π p : R2 × R4, TangentSpace I24 p := fun p ↦ (example1ProdD₁ p).starProjection (Y p)
    let RY : Π p : R2 × R4, TangentSpace I24 p := fun p ↦ (example1ProdD₂ p).starProjection (Y p)
    IsProperQuasiBiSlant I24 I14 example1ProdImmersion (stdComplexStructure 7)
        example1ProdD example1ProdD₁ example1ProdD₂ θ θ ∧
      (∀ p, X p ∈ example1ProdD₁ p) ∧ (∀ p, Y p ∈ example1ProdD₁ p ⊔ example1ProdD₂ p) ∧
      (∀ p, Z p ∈ example1ProdD₁ p ⊔ example1ProdD₂ p) ∧
      inner ℝ (leviCivitaConnection I24 (R2 × R4) Y p₀ (X p₀))
          (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Z p₀)) ≠
        Real.cos θ ^ 2 * inner ℝ (leviCivitaConnection I24 (R2 × R4) QY p₀ (X p₀))
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Z p₀)) +
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (QY p₀)))
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Z p₀)))
            (X p₀) -
          Real.sin θ ^ 2 * inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Z p₀))
              (X p₀)) (QY p₀) +
          Real.cos θ ^ 2 * inner ℝ (leviCivitaConnection I24 (R2 × R4) RY p₀ (X p₀))
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Z p₀)) +
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (RY p₀)))
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Z p₀)))
            (X p₀) -
          Real.sin θ ^ 2 * inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Z p₀))
              (X p₀)) (RY p₀) +
          inner ℝ (normalCovDeriv I24 I14 example1ProdImmersion
              (fun q ↦ norAlmostComplex I24 I14 example1ProdImmersion
                (stdComplexStructure 7) q (Z q))
              p₀ (X p₀))
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (QY p₀))) +
          inner ℝ (normalCovDeriv I24 I14 example1ProdImmersion
              (fun q ↦ norAlmostComplex I24 I14 example1ProdImmersion
                (stdComplexStructure 7) q (Z q))
              p₀ (X p₀))
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (RY p₀))) +
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (QY p₀))
              (Z p₀)) (X p₀) +
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (RY p₀))
              (Z p₀)) (X p₀) :=
  erratum_prop41_counterexample_aux

/-- **Literal-hypothesis counterexample for Proposition 4.2**: on the proper quasi
bi-slant linear immersion `example1ProdImmersion : \mathbb{R}^2 \times \mathbb{R}^4 \to
\mathbb{C}^7` (with `\theta_1 = \theta_2 = \arccos(1/3) \in (0, \pi/2)`), taking the constant
section `X(p) = (0, e_0) \in \Gamma(D_1)` together with `Y(p) = (0, e_0) \in \Gamma(D_1)` and
`Z(p) = (0, (p.2 0) \cdot e_1) \in \Gamma(D_1)` satisfies every literal hypothesis of
Proposition 4.2 (`IsProperQuasiBiSlant`, `X \in \Gamma(D_1)`, `Y, Z \in \Gamma(D_1 \oplus D_2)`),
yet at `p_0 = 0`, `⟪[Y, Z]_0, \phi_0(X_0)⟫ = -1 / 3 \neq 0` while every shape-operator and
normal-covariant-derivative term on the right-hand side of Equation (4.3) vanishes identically
(since `φ` is linear, so `A = 0` and `\omega X` is constant). -/
theorem erratum_prop42_literal_counterexample :
    let R2 := EuclideanSpace ℝ (Fin 2)
    let R4 := EuclideanSpace ℝ (Fin 4)
    let R14 := EuclideanSpace ℝ (Fin 14)
    let I24 := 𝓘(ℝ, R2).prod 𝓘(ℝ, R4)
    let I14 := 𝓘(ℝ, R14)
    let p₀ : R2 × R4 := (0, 0)
    let X : Π p : R2 × R4, TangentSpace I24 p := fun p ↦
      (tangentSpaceProdEquiv p).symm
        ((0 : TangentSpace 𝓘(ℝ, R2) p.1),
          (NormedSpace.fromTangentSpace p.2).symm (WithLp.toLp 2 ![1, 0, 0, 0]))
    let Y : Π p : R2 × R4, TangentSpace I24 p := X
    let Z : Π p : R2 × R4, TangentSpace I24 p := fun p ↦
      (tangentSpaceProdEquiv p).symm
        ((0 : TangentSpace 𝓘(ℝ, R2) p.1),
          (NormedSpace.fromTangentSpace p.2).symm (WithLp.toLp 2 ![0, p.2 0, 0, 0]))
    IsProperQuasiBiSlant I24 I14 example1ProdImmersion (stdComplexStructure 7)
        example1ProdD example1ProdD₁ example1ProdD₂
        (Real.arccos (1 / 3)) (Real.arccos (1 / 3)) ∧
      (∀ p, X p ∈ example1ProdD₁ p) ∧ (∀ p, Y p ∈ example1ProdD₁ p ⊔ example1ProdD₂ p) ∧
      (∀ p, Z p ∈ example1ProdD₁ p ⊔ example1ProdD₂ p) ∧
      inner ℝ (VectorField.mlieBracket I24 Y Z p₀)
          (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (X p₀)) ≠
        inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Z p₀)))
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (X p₀)))
          (Y p₀) -
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Y p₀)))
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (X p₀)))
          (Z p₀) +
          inner ℝ (normalCovDeriv I24 I14 example1ProdImmersion
              (fun q ↦ norAlmostComplex I24 I14 example1ProdImmersion
                (stdComplexStructure 7) q (X q))
              p₀ (Y p₀))
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Z p₀))) -
          inner ℝ (normalCovDeriv I24 I14 example1ProdImmersion
              (fun q ↦ norAlmostComplex I24 I14 example1ProdImmersion
                (stdComplexStructure 7) q (X q))
              p₀ (Z p₀))
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Y p₀))) +
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Z p₀))
              (X p₀)) (Y p₀) -
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (Y p₀))
              (X p₀)) (Z p₀) := by
  dsimp only
  let p₀ : R2 × R4 := (0, 0)
  have hprop := isWarpedProductQuasiBiSlant_example1Prod.1
  have hX_D₁ : ∀ p, cxX p ∈ example1ProdD₁ p := fun p ↦
    mem_example1ProdD₁_zero_mk p e0R4 rfl rfl
  have hZ_D₁ : ∀ p, cxZ42 p ∈ example1ProdD₁ p := fun p ↦
    mem_example1ProdD₁_zero_mk p (vec4 0 (p.2 0) 0 0) rfl rfl
  refine ⟨hprop, hX_D₁, fun p ↦ Submodule.mem_sup_left (hX_D₁ p),
    fun p ↦ Submodule.mem_sup_left (hZ_D₁ p), ?_⟩
  suffices hne :
      inner ℝ (VectorField.mlieBracket I24 cxX cxZ42 p₀)
          (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (cxX p₀)) ≠
        inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (cxZ42 p₀)))
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (cxX p₀)))
          (cxX p₀) -
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (cxX p₀)))
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (cxX p₀)))
          (cxZ42 p₀) +
          inner ℝ (normalCovDeriv I24 I14 example1ProdImmersion
              (fun q ↦ norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
                (cxX q))
              p₀ (cxX p₀))
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (cxZ42 p₀))) -
          inner ℝ (normalCovDeriv I24 I14 example1ProdImmersion
              (fun q ↦ norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
                (cxX q))
              p₀ (cxZ42 p₀))
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (cxX p₀))) +
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (cxZ42 p₀))
              (cxX p₀)) (cxX p₀) -
          inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
              (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
                (cxX p₀))
              (cxX p₀)) (cxZ42 p₀) from hne
  have hZ0 : cxZ42 p₀ = 0 := by
    apply (tangentSpaceProdEquiv p₀).injective
    rw [cxZ42, tangentSpaceProdEquiv_prodTangentVec, map_zero]
    apply Prod.ext
    · rfl
    · apply (NormedSpace.fromTangentSpace p₀.2).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, Prod.snd_zero, map_zero]
      ext i
      fin_cases i <;> simp [vec4, p₀]
  have hRHS :
      inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
          (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (cxZ42 p₀)))
          (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (cxX p₀)))
        (cxX p₀) -
        inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
          (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (cxX p₀)))
          (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (cxX p₀)))
          (cxZ42 p₀) +
        inner ℝ (normalCovDeriv I24 I14 example1ProdImmersion
            (fun q ↦ norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
              (cxX q)) p₀ (cxX p₀))
          (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
              (cxZ42 p₀))) -
        inner ℝ (normalCovDeriv I24 I14 example1ProdImmersion
            (fun q ↦ norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q
              (cxX q)) p₀ (cxZ42 p₀))
          (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀
            (tanAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (cxX p₀))) +
        inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (cxZ42 p₀))
            (cxX p₀)) (cxX p₀) -
        inner ℝ (immersionShapeOperator I24 I14 example1ProdImmersion p₀
            (norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) p₀ (cxX p₀))
            (cxX p₀)) (cxZ42 p₀) = 0 := by
    have hnc0 : normalCovDeriv I24 I14 example1ProdImmersion
        (fun q ↦ norAlmostComplex I24 I14 example1ProdImmersion (stdComplexStructure 7) q (cxX q))
        p₀ 0 = 0 :=
      normalCovDeriv_zero_dir _ _ _
    simp only [hZ0, example1ProdImmersion_shape_zero, map_zero, hnc0, inner_zero_left,
      inner_zero_right, sub_self, add_zero]
  rw [hRHS]
  have hbr : VectorField.mlieBracket I24 cxX cxZ42 p₀ = prodTangentVec p₀ e1R4 := by
    let Z₂ : Π y : R4, TangentSpace I4 y := fun y ↦
      (NormedSpace.fromTangentSpace y).symm (linearCoordShift1 y)
    have hZ_prod : cxZ42 = prodVectorField (0 : Π x : R2, TangentSpace 𝓘(ℝ, R2) x) Z₂ := by
      ext p
      apply (tangentSpaceProdEquiv p).injective
      rw [tangentSpaceProdEquiv_prodVectorField, cxZ42, tangentSpaceProdEquiv_prodTangentVec]
      apply Prod.ext
      · rfl
      · apply (NormedSpace.fromTangentSpace p.2).injective
        simp only [Z₂, ContinuousLinearEquiv.apply_symm_apply, linearCoordShift1_apply]
    have hZ₂_cmd : ContMDiff I4 I4.tangent ∞ (T% Z₂) :=
      (contMDiff_vectorSpace_iff_contDiff (E := R4) (n := ∞) (V := Z₂)).mpr
        (by
          have heq : (Z₂ : R4 → R4) = linearCoordShift1 :=
            funext fun y ↦ NormedSpace.fromTangentSpace_symm_apply y _
          rw [heq]; exact linearCoordShift1.contDiff)
    have htors := ((leviCivitaConnection I24 (R2 × R4)).torsion_eq_zero_iff.mp
      (isLeviCivitaConnection_leviCivitaConnection I24 (M := R2 × R4)).torsion)
      (cxX_cmd.mdifferentiable (by simp) p₀) (cxZ42_cmd.mdifferentiable (by simp) p₀)
    have hbr_eq : VectorField.mlieBracket I24 cxX cxZ42 p₀ =
        leviCivitaConnection I24 (R2 × R4) cxZ42 p₀ (cxX p₀) := by
      rw [hZ0, map_zero, sub_zero] at htors
      exact htors.symm
    let Y₁ : Π x : R2, TangentSpace 𝓘(ℝ, R2) x := 0
    have h0_md : MDifferentiableAt 𝓘(ℝ, R2) 𝓘(ℝ, R2).tangent (T% Y₁) p₀.1 :=
      (Bundle.contMDiff_zeroSection (n := (1 : ℕ∞ω)) ℝ (TangentSpace 𝓘(ℝ, R2))).mdifferentiable
        (by simp) p₀.1
    have hZ₂_md : MDifferentiableAt I4 I4.tangent (T% Z₂) p₀.2 :=
      hZ₂_cmd.mdifferentiable (by simp) p₀.2
    rw [hbr_eq, hZ_prod]
    apply (tangentSpaceProdEquiv p₀).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
        h0_md hZ₂_md (cxX p₀),
      cxX, tangentSpaceProdEquiv_prodTangentVec, map_zero, tangentSpaceProdEquiv_prodTangentVec]
    apply Prod.ext
    · rfl
    · dsimp only
      apply (tangentSpaceCastModel I4 p₀.2).injective
      have hZ₂_d : DifferentiableAt ℝ (Z₂ : R4 → R4) p₀.2 :=
        (mdifferentiableAt_vectorSpace_iff_differentiableAt (E := R4)).mp
          (hZ₂_cmd.mdifferentiable (by simp) p₀.2)
      have he0 : ((NormedSpace.fromTangentSpace p₀.2).symm e0R4 : TangentSpace I4 p₀.2) =
          (tangentSpaceCastModel I4 p₀.2).symm e0R4 := rfl
      rw [he0, leviCivitaConnection_eq_fderiv_model_space hZ₂_d]
      have hfn : (Z₂ : R4 → R4) = linearCoordShift1 :=
        funext fun y ↦ NormedSpace.fromTangentSpace_symm_apply y _
      rw [hfn, linearCoordShift1.hasFDerivAt.fderiv]
      have hcast : tangentSpaceCastModel I4 p₀.2 ((NormedSpace.fromTangentSpace p₀.2).symm e1R4) =
          e1R4 :=
        ContinuousLinearEquiv.apply_symm_apply _ _
      rw [hcast, linearCoordShift1_apply]
      rfl
  rw [hbr, real_inner_comm, inner_tanAlmostComplex_eq_inner_J, inner_tangentSpace_vectorSpace,
    stdComplexStructure_fromTangentSpace 7, mfderiv_example1ProdImmersion,
    mfderiv_example1ProdImmersion]
  simp only [cxX, prodTangentVec, ContinuousLinearEquiv.apply_symm_apply, map_zero]
  change inner ℝ (stdComplexLinearMap 7 (example1ProdLinearMap (0, e0R4)))
      (example1ProdLinearMap (0, e1R4)) ≠ 0
  have he : inner ℝ (stdComplexLinearMap 7 (example1ProdLinearMap (0, e0R4)))
      (example1ProdLinearMap (0, e1R4)) = -(1 / 3 : ℝ) :=
    inner_stdComplex_example1Prod_e0_e1
  rw [he]
  norm_num

private def cx2Xv (x : R4) : R4 := vec4 1 0 (x 2) (x 3)
private def cx2Yv (x : R4) : R4 := vec4 (-x 2) (x 3) 1 0
private def cx2Zv (x : R4) : R4 := vec4 (-x 3) (-x 2) 0 1

private def cx2X (x : R4) : TangentSpace I4 x := (NormedSpace.fromTangentSpace x).symm (cx2Xv x)
private def cx2Y (x : R4) : TangentSpace I4 x := (NormedSpace.fromTangentSpace x).symm (cx2Yv x)
private def cx2Z (x : R4) : TangentSpace I4 x := (NormedSpace.fromTangentSpace x).symm (cx2Zv x)

private def cx2D (x : R4) : Submodule ℝ (TangentSpace I4 x) :=
  Submodule.span ℝ {cx2X x, stdComplexStructure 2 x (cx2X x)}

private def cx2D₁ (x : R4) : Submodule ℝ (TangentSpace I4 x) :=
  Submodule.span ℝ {cx2Y x, cx2Z x}

private lemma cx2_id_mfderiv (x : R4) (v : TangentSpace I4 x) :
    mfderiv I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) x v = v :=
  congrArg (fun L ↦ L v) mfderiv_id

private lemma cx2_tan (x : R4) (v : TangentSpace I4 x) :
    tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) (stdComplexStructure 2) x v =
      stdComplexStructure 2 x v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_tanAlmostComplex_eq_inner_J]
  exact congrArg₂ (inner ℝ) (congrArg (stdComplexStructure 2 x) (cx2_id_mfderiv x v))
    (cx2_id_mfderiv x w)

private lemma cx2_nor (x : R4) (v : TangentSpace I4 x) :
    norAlmostComplex I4 I4
        (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) (stdComplexStructure 2) x v = 0 := by
  have hmem := norAlmostComplex_mem_orthogonal (I := I4) (I' := I4)
    (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) (stdComplexStructure 2) x v
  have htop : ∀ w : TangentSpace I4 (ContMDiffMap.id x),
      w ∈ LinearMap.range
        (mfderiv I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) x).toLinearMap :=
    fun w ↦ ⟨w, cx2_id_mfderiv x w⟩
  exact inner_self_eq_zero.mp (Submodule.inner_left_of_mem_orthogonal (htop _) hmem)

private lemma cx2_JXv (x : R4) : stdComplexLinearMap 2 (cx2Xv x) = vec4 0 1 (-x 3) (x 2) := by
  ext i
  change stdComplexLinearMap 2 (cx2Xv x) i = (vec4 0 1 (-x 3) (x 2) : R4) i
  rw [stdComplexLinearMap_apply]
  fin_cases i <;> simp [cx2Xv, vec4]

private lemma cx2_JYv (x : R4) : stdComplexLinearMap 2 (cx2Yv x) = cx2Zv x := by
  ext i
  change stdComplexLinearMap 2 (cx2Yv x) i = cx2Zv x i
  rw [stdComplexLinearMap_apply]
  fin_cases i <;> simp [cx2Yv, cx2Zv, vec4]

private lemma cx2_JY (x : R4) : stdComplexStructure 2 x (cx2Y x) = cx2Z x := by
  apply (NormedSpace.fromTangentSpace x).injective
  rw [stdComplexStructure_fromTangentSpace 2]
  simp only [cx2Y, cx2Z, ContinuousLinearEquiv.apply_symm_apply, cx2_JYv]

private lemma cx2_JZ (x : R4) : stdComplexStructure 2 x (cx2Z x) = -cx2Y x := by
  rw [← cx2_JY x, (stdComplexStructure 2).apply_apply]

private lemma cx2_orth_basis (x : R4) :
    inner ℝ (cx2X x) (cx2Y x) = 0 ∧ inner ℝ (cx2X x) (cx2Z x) = 0 ∧
    inner ℝ (stdComplexStructure 2 x (cx2X x)) (cx2Y x) = 0 ∧
    inner ℝ (stdComplexStructure 2 x (cx2X x)) (cx2Z x) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inner_tangentSpace_vectorSpace]
    simp only [cx2X, cx2Y, ContinuousLinearEquiv.apply_symm_apply]
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    change (-x 2) * 1 + (x 3) * 0 + 1 * (x 2) + 0 * (x 3) = 0
    ring
  · rw [inner_tangentSpace_vectorSpace]
    simp only [cx2X, cx2Z, ContinuousLinearEquiv.apply_symm_apply]
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    change (-x 3) * 1 + (-x 2) * 0 + 0 * (x 2) + 1 * (x 3) = 0
    ring
  · rw [inner_tangentSpace_vectorSpace, stdComplexStructure_fromTangentSpace 2]
    simp only [cx2X, cx2Y, ContinuousLinearEquiv.apply_symm_apply, cx2_JXv]
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    change (-x 2) * 0 + (x 3) * 1 + 1 * (-x 3) + 0 * (x 2) = 0
    ring
  · rw [inner_tangentSpace_vectorSpace, stdComplexStructure_fromTangentSpace 2]
    simp only [cx2X, cx2Z, ContinuousLinearEquiv.apply_symm_apply, cx2_JXv]
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    change (-x 3) * 0 + (-x 2) * 1 + 0 * (-x 3) + 1 * (x 2) = 0
    ring

private lemma cx2_decomp :
    IsOrthogonalDecomp₃ I4 cx2D cx2D₁ (fun _ ↦ ⊥) := by
  rw [isOrthogonalDecomp₃_iff]
  intro x
  refine ⟨eq_top_iff.mpr fun v _ ↦ ?_, fun u hu w hw ↦ ?_,
    fun _ _ w hw ↦ by rw [(Submodule.mem_bot ℝ).mp hw, inner_zero_right],
    fun _ _ w hw ↦ by rw [(Submodule.mem_bot ℝ).mp hw, inner_zero_right]⟩
  · let vv : R4 := NormedSpace.fromTangentSpace x v
    have hpos : (1 + (x 2) ^ 2 + (x 3) ^ 2 : ℝ) ≠ 0 := by positivity
    let r : ℝ := 1 + (x 2) ^ 2 + (x 3) ^ 2
    let c₁ : ℝ := (vv 0 + x 2 * vv 2 + x 3 * vv 3) / r
    let c₂ : ℝ := (vv 1 - x 3 * vv 2 + x 2 * vv 3) / r
    let c₃ : ℝ := (-x 2 * vv 0 + x 3 * vv 1 + vv 2) / r
    let c₄ : ℝ := (-x 3 * vv 0 - x 2 * vv 1 + vv 3) / r
    have hsum :
        (c₁ • cx2X x + c₂ • stdComplexStructure 2 x (cx2X x)) +
          (c₃ • cx2Y x + c₄ • cx2Z x) + 0 = v := by
      apply (NormedSpace.fromTangentSpace x).injective
      rw [add_zero, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      have hJX_f : NormedSpace.fromTangentSpace x (stdComplexStructure 2 x (cx2X x)) =
          vec4 0 1 (-x 3) (x 2) := by
        rw [stdComplexStructure_fromTangentSpace 2]
        simp only [cx2X, ContinuousLinearEquiv.apply_symm_apply, cx2_JXv]
      rw [hJX_f]
      simp only [cx2X, cx2Y, cx2Z, ContinuousLinearEquiv.apply_symm_apply]
      ext i
      fin_cases i
      · change c₁ * 1 + c₂ * 0 + (c₃ * (-x 2) + c₄ * (-x 3)) = vv 0
        dsimp only [c₁, c₂, c₃, c₄, r]; field_simp; ring
      · change c₁ * 0 + c₂ * 1 + (c₃ * x 3 + c₄ * (-x 2)) = vv 1
        dsimp only [c₁, c₂, c₃, c₄, r]; field_simp; ring
      · change c₁ * x 2 + c₂ * (-x 3) + (c₃ * 1 + c₄ * 0) = vv 2
        dsimp only [c₁, c₂, c₃, c₄, r]; field_simp; ring
      · change c₁ * x 3 + c₂ * x 2 + (c₃ * 0 + c₄ * 1) = vv 3
        dsimp only [c₁, c₂, c₃, c₄, r]; field_simp; ring
    have h1 : c₁ • cx2X x + c₂ • stdComplexStructure 2 x (cx2X x) ∈ cx2D x :=
      Submodule.mem_span_pair.mpr ⟨c₁, c₂, rfl⟩
    have h2 : c₃ • cx2Y x + c₄ • cx2Z x ∈ cx2D₁ x :=
      Submodule.mem_span_pair.mpr ⟨c₃, c₄, rfl⟩
    exact hsum ▸ Submodule.add_mem_sup (Submodule.add_mem_sup h1 h2) (zero_mem _)
  · dsimp only [cx2D, cx2D₁] at hu hw
    rw [Submodule.mem_span_pair] at hu hw
    obtain ⟨a, b, rfl⟩ := hu
    obtain ⟨c, d, rfl⟩ := hw
    have hb := cx2_orth_basis x
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    ring

private lemma cx2_quasiBiSlant :
    IsQuasiBiSlant I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) (stdComplexStructure 2)
      cx2D cx2D₁ (fun _ ↦ ⊥) 0 (Real.pi / 2) := by
  have hinv : IsInvariantDistribution I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
      (stdComplexStructure 2) cx2D := by
    rw [isInvariantDistribution_iff]
    intro x u hu
    dsimp only [cx2D] at hu
    rw [Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    refine ⟨(-b) • cx2X x + a • stdComplexStructure 2 x (cx2X x),
      Submodule.mem_span_pair.mpr ⟨-b, a, rfl⟩, ?_⟩
    change mfderiv I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) x _ =
      stdComplexStructure 2 x (mfderiv I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) x _)
    rw [cx2_id_mfderiv, cx2_id_mfderiv]
    change (-b) • cx2X x + a • stdComplexStructure 2 x (cx2X x) =
      (stdComplexStructure 2).toEndomorphism x (a • cx2X x + b • stdComplexStructure 2 x (cx2X x))
    rw [map_add, map_smul, map_smul]
    change (-b) • cx2X x + a • stdComplexStructure 2 x (cx2X x) =
      a • stdComplexStructure 2 x (cx2X x) +
        b • stdComplexStructure 2 x (stdComplexStructure 2 x (cx2X x))
    rw [(stdComplexStructure 2).apply_apply, smul_neg, neg_smul]
    abel
  have hD₁_inv (x : R4) {v : TangentSpace I4 x} (hv : v ∈ cx2D₁ x) :
      stdComplexStructure 2 x v ∈ cx2D₁ x := by
    dsimp only [cx2D₁] at hv ⊢
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨c, d, rfl⟩ := hv
    change (stdComplexStructure 2).toEndomorphism x (c • cx2Y x + d • cx2Z x) ∈ _
    rw [map_add, map_smul, map_smul]
    change c • stdComplexStructure 2 x (cx2Y x) + d • stdComplexStructure 2 x (cx2Z x) ∈ _
    rw [cx2_JY, cx2_JZ, smul_neg]
    exact Submodule.mem_span_pair.mpr ⟨-d, c, by simp [add_comm, neg_smul]⟩
  have hsl1 : IsSlantDistribution I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
      (stdComplexStructure 2) cx2D₁ 0 := by
    rw [isSlantDistribution_iff]
    refine ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, fun x v hv ↦ ?_⟩
    rw [Real.cos_zero, one_mul, cx2_tan, Submodule.starProjection_eq_self_iff.mpr (hD₁_inv x hv)]
    have hsq : ‖stdComplexStructure 2 x v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        (isRiemannianHermitian_stdComplexStructure 2).inner_apply]
    nlinarith [norm_nonneg (stdComplexStructure 2 x v), norm_nonneg v]
  have hsl2 : IsSlantDistribution I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
      (stdComplexStructure 2) (fun _ ↦ ⊥) (Real.pi / 2) := by
    rw [isSlantDistribution_iff]
    refine ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, fun x v hv ↦ ?_⟩
    rw [(Submodule.mem_bot ℝ).mp hv, map_zero, map_zero, norm_zero, mul_zero]
  exact ⟨cx2_decomp, hinv,
    fun _ _ _ v hv ↦ by rw [(Submodule.mem_bot ℝ).mp hv, map_zero, inner_zero_right],
    hsl1, hsl2⟩

private def cx2LY : R4 →L[ℝ] R4 :=
  -(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight e0R4 +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight e1R4

private lemma cx2LY_apply (v : R4) : cx2LY v = vec4 (-v 2) (v 3) 0 0 := by
  ext i
  fin_cases i
  · change -(v 2 * (1 : ℝ)) + v 3 * (0 : ℝ) = -v 2; ring
  · change -(v 2 * (0 : ℝ)) + v 3 * (1 : ℝ) = v 3; ring
  · change -(v 2 * (0 : ℝ)) + v 3 * (0 : ℝ) = 0; ring
  · change -(v 2 * (0 : ℝ)) + v 3 * (0 : ℝ) = 0; ring

private def cx2LZ : R4 →L[ℝ] R4 :=
  -(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight e0R4 -
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight e1R4

private lemma cx2LZ_apply (v : R4) : cx2LZ v = vec4 (-v 3) (-v 2) 0 0 := by
  ext i
  fin_cases i
  · change -(v 3 * (1 : ℝ)) - v 2 * (0 : ℝ) = -v 3; ring
  · change -(v 3 * (0 : ℝ)) - v 2 * (1 : ℝ) = -v 2; ring
  · change -(v 3 * (0 : ℝ)) - v 2 * (0 : ℝ) = 0; ring
  · change -(v 3 * (0 : ℝ)) - v 2 * (0 : ℝ) = 0; ring

private lemma erratum_prop42_counterexample_aux :
    IsQuasiBiSlant I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) (stdComplexStructure 2)
        cx2D cx2D₁ (fun _ ↦ ⊥) 0 (Real.pi / 2) ∧
      (∀ x, cx2X x ∈ cx2D x) ∧ (∀ x, cx2Y x ∈ cx2D₁ x ⊔ (⊥ : Submodule ℝ (TangentSpace I4 x))) ∧
      (∀ x, cx2Z x ∈ cx2D₁ x ⊔ (⊥ : Submodule ℝ (TangentSpace I4 x))) ∧
      inner ℝ (VectorField.mlieBracket I4 cx2Y cx2Z 0)
          (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
            (stdComplexStructure 2) 0 (cx2X 0)) ≠
        inner ℝ (immersionShapeOperator I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) 0
            (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0
              (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
                (stdComplexStructure 2) 0 (cx2Z 0)))
            (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0 (cx2X 0))) (cx2Y 0) -
          inner ℝ (immersionShapeOperator I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) 0
            (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0
              (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
                (stdComplexStructure 2) 0 (cx2Y 0)))
            (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0 (cx2X 0))) (cx2Z 0) +
          inner ℝ (normalCovDeriv I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (fun y ↦ norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
                (stdComplexStructure 2) y (cx2X y)) 0 (cx2Y 0))
            (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0
              (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
                (stdComplexStructure 2) 0 (cx2Z 0))) -
          inner ℝ (normalCovDeriv I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (fun y ↦ norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
                (stdComplexStructure 2) y (cx2X y)) 0 (cx2Z 0))
            (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0
              (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
                (stdComplexStructure 2) 0 (cx2Y 0))) +
          inner ℝ (immersionShapeOperator I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) 0
              (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
                (stdComplexStructure 2) 0 (cx2Z 0)) (cx2X 0)) (cx2Y 0) -
          inner ℝ (immersionShapeOperator I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) 0
              (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
                (stdComplexStructure 2) 0 (cx2Y 0)) (cx2X 0)) (cx2Z 0) := by
  refine ⟨cx2_quasiBiSlant,
    fun x ↦ Submodule.subset_span (by simp),
    fun x ↦ Submodule.mem_sup_left (Submodule.subset_span (by simp)),
    fun x ↦ Submodule.mem_sup_left (Submodule.subset_span (by simp)), ?_⟩
  have hRHS :
      inner ℝ (immersionShapeOperator I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) 0
          (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) (stdComplexStructure 2) 0
            (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0 (cx2Z 0)))
          (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
            (stdComplexStructure 2) 0 (cx2X 0))) (cx2Y 0) -
        inner ℝ (immersionShapeOperator I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) 0
          (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) (stdComplexStructure 2) 0
            (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0 (cx2Y 0)))
          (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
            (stdComplexStructure 2) 0 (cx2X 0))) (cx2Z 0) +
        inner ℝ (normalCovDeriv I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
            (fun y ↦ norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) y (cx2X y)) 0 (cx2Y 0))
          (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) (stdComplexStructure 2) 0
            (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0 (cx2Z 0))) -
        inner ℝ (normalCovDeriv I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
            (fun y ↦ norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) y (cx2X y)) 0 (cx2Z 0))
          (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) (stdComplexStructure 2) 0
            (tanAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0 (cx2Y 0))) +
        inner ℝ (immersionShapeOperator I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) 0
            (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0 (cx2Z 0)) (cx2X 0)) (cx2Y 0) -
        inner ℝ (immersionShapeOperator I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯) 0
            (norAlmostComplex I4 I4 (ContMDiffMap.id : C^∞⟮I4, R4; I4, R4⟯)
              (stdComplexStructure 2) 0 (cx2Y 0)) (cx2X 0)) (cx2Z 0) = 0 := by
    simp only [cx2_nor, immersionShapeOperator_zero, LinearMap.zero_apply, inner_zero_left,
      inner_zero_right, sub_self, add_zero]
  rw [hRHS, cx2_tan, inner_tangentSpace_vectorSpace, stdComplexStructure_fromTangentSpace 2]
  have hJX0 : stdComplexLinearMap 2 (NormedSpace.fromTangentSpace (0 : R4) (cx2X 0)) = e1R4 := by
    simp only [cx2X, ContinuousLinearEquiv.apply_symm_apply, cx2_JXv]
    ext i; fin_cases i <;> simp [e1R4, vec4]
  rw [hJX0]
  have hY_fn : (cx2Y : R4 → R4) = cx2Yv :=
    funext fun x ↦ NormedSpace.fromTangentSpace_symm_apply x (cx2Yv x)
  have hZ_fn : (cx2Z : R4 → R4) = cx2Zv :=
    funext fun x ↦ NormedSpace.fromTangentSpace_symm_apply x (cx2Zv x)
  have hbr : NormedSpace.fromTangentSpace (0 : R4) (VectorField.mlieBracket I4 cx2Y cx2Z 0) =
      VectorField.lieBracket ℝ cx2Yv cx2Zv 0 := by
    rw [NormedSpace.fromTangentSpace_apply, VectorField.mlieBracket_eq_lieBracket]
    exact congrArg (fun F : R4 → R4 ↦ F 0) (congrArg₂ (VectorField.lieBracket ℝ) hY_fn hZ_fn)
  rw [hbr, VectorField.lieBracket_eq]
  dsimp only
  have hfY : fderiv ℝ cx2Yv 0 = cx2LY := by
    have hY_eq : cx2Yv = fun x ↦ cx2LY x + vec4 0 0 1 0 := by
      ext x i
      rw [PiLp.add_apply, cx2LY_apply]
      fin_cases i <;> simp [cx2Yv, vec4]
    rw [hY_eq]; exact ((cx2LY.hasFDerivAt).add_const (vec4 0 0 1 0)).fderiv
  have hfZ : fderiv ℝ cx2Zv 0 = cx2LZ := by
    have hZ_eq : cx2Zv = fun x ↦ cx2LZ x + vec4 0 0 0 1 := by
      ext x i
      rw [PiLp.add_apply, cx2LZ_apply]
      fin_cases i <;> simp [cx2Zv, vec4]
    rw [hZ_eq]; exact ((cx2LZ.hasFDerivAt).add_const (vec4 0 0 0 1)).fderiv
  rw [hfZ, hfY]
  have hval : inner ℝ (cx2LZ (cx2Yv 0) - cx2LY (cx2Zv 0)) e1R4 = -2 := by
    rw [cx2LZ_apply, cx2LY_apply, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, cx2Yv, cx2Zv, e1R4, vec4,
      Matrix.cons_val_zero]
    norm_num
  rw [hval]
  norm_num

/-- **Genuine-carrier counterexample for Proposition 4.2 with `X \in \Gamma(D)`**:
even after repairing the distribution hypothesis from `X \in \Gamma(D_1)` to `X \in \Gamma(D)`,
on the identity isometric immersion `id : \mathbb{C}^2 \to \mathbb{C}^2` (`T^\perp M = \{0\}`,
so `\omega = 0` and `A = 0` identically) equipped with the non-integrable orthogonal decomposition
`T\mathbb{C}^2 = D \oplus D_1 \oplus \{0\}` where `D(x) = \mathrm{span}\{X(x), J X(x)\}` and
`D_1(x) = \mathrm{span}\{Y(x), Z(x)\}` (`\theta_1 = 0`, `\theta_2 = \pi/2`), all hypotheses of
`IsQuasiBiSlant` hold while at `x = 0`, `⟪[Y, Z]_0, \phi_0(X_0)⟫ = -2 \neq 0`, strictly violating
Equation (4.3) (whose right-hand side vanishes identically). -/
theorem erratum_prop42_counterexample :
    let R4 := EuclideanSpace ℝ (Fin 4)
    let I4 := 𝓘(ℝ, R4)
    let φ : C^∞⟮I4, R4; I4, R4⟯ := ContMDiffMap.id
    let J : TauCeti.SmoothAlmostComplexStructure I4 R4 := stdComplexStructure 2
    let X : Π x : R4, TangentSpace I4 x := fun x ↦
      (NormedSpace.fromTangentSpace x).symm (WithLp.toLp 2 ![1, 0, x 2, x 3])
    let Y : Π x : R4, TangentSpace I4 x := fun x ↦
      (NormedSpace.fromTangentSpace x).symm (WithLp.toLp 2 ![-x 2, x 3, 1, 0])
    let Z : Π x : R4, TangentSpace I4 x := fun x ↦
      (NormedSpace.fromTangentSpace x).symm (WithLp.toLp 2 ![-x 3, -x 2, 0, 1])
    let D : ∀ x : R4, Submodule ℝ (TangentSpace I4 x) :=
      fun x ↦ Submodule.span ℝ {X x, J x (X x)}
    let D₁ : ∀ x : R4, Submodule ℝ (TangentSpace I4 x) :=
      fun x ↦ Submodule.span ℝ {Y x, Z x}
    let D₂ : ∀ x : R4, Submodule ℝ (TangentSpace I4 x) := fun _ ↦ ⊥
    IsQuasiBiSlant I4 I4 φ J D D₁ D₂ 0 (Real.pi / 2) ∧
      (∀ x, X x ∈ D x) ∧ (∀ x, Y x ∈ D₁ x ⊔ D₂ x) ∧ (∀ x, Z x ∈ D₁ x ⊔ D₂ x) ∧
      inner ℝ (VectorField.mlieBracket I4 Y Z 0) (tanAlmostComplex I4 I4 φ J 0 (X 0)) ≠
        inner ℝ (immersionShapeOperator I4 I4 φ 0
            (norAlmostComplex I4 I4 φ J 0 (tanAlmostComplex I4 I4 φ J 0 (Z 0)))
            (tanAlmostComplex I4 I4 φ J 0 (X 0))) (Y 0) -
          inner ℝ (immersionShapeOperator I4 I4 φ 0
            (norAlmostComplex I4 I4 φ J 0 (tanAlmostComplex I4 I4 φ J 0 (Y 0)))
            (tanAlmostComplex I4 I4 φ J 0 (X 0))) (Z 0) +
          inner ℝ (normalCovDeriv I4 I4 φ (fun y ↦ norAlmostComplex I4 I4 φ J y (X y)) 0 (Y 0))
            (norAlmostComplex I4 I4 φ J 0 (tanAlmostComplex I4 I4 φ J 0 (Z 0))) -
          inner ℝ (normalCovDeriv I4 I4 φ (fun y ↦ norAlmostComplex I4 I4 φ J y (X y)) 0 (Z 0))
            (norAlmostComplex I4 I4 φ J 0 (tanAlmostComplex I4 I4 φ J 0 (Y 0))) +
          inner ℝ (immersionShapeOperator I4 I4 φ 0 (norAlmostComplex I4 I4 φ J 0 (Z 0)) (X 0))
            (Y 0) -
          inner ℝ (immersionShapeOperator I4 I4 φ 0 (norAlmostComplex I4 I4 φ J 0 (Y 0)) (X 0))
            (Z 0) :=
  erratum_prop42_counterexample_aux

end Papers.arxiv_2309_07603

end
