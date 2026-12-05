module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehraj Ahmad Lone, Towseef Ali Wani,
   "Conformal Ricci solitons on generalized ($\kappa, \mu$)-space forms", arXiv:2303.10159,
   https://arxiv.org/abs/2303.10159, DOI: https://doi.org/10.1142/S0219887822502267. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10159.MainResults
public import Papers.arxiv_2303_10159.Counterexamples

import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Additional Source-Discrepancy Counterexamples

Explicit counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
complementing `Papers/arxiv_2303_10159/Counterexamples.lean`:

1. `(1.2)` (`counterexample_eq_1_2_unhalved`): `(f = 0, λ = 0, p = -14 / 3)` on `S³` solves `(1.1)`
   and `IsConformalGradientRicciSoliton`, yet fails un-halved `(1.2)`.
2. `(2.5)`–`(2.7)` (`counterexample_eq_2_5_2_7_not_implied`): negating `φ` on `S³` preserves
   `IsGeneralizedKappaMuSpaceForm` (`f₁ = 1`, `h = 0`) while refuting `(2.5)`–`(2.7)`.
3. Theorem 3.3 (`theorem32CounterexampleField_eq_smul_ξ`,
   `hasReebDerivativeFormula_realProdSphere2Structure`,
   `not_isContactMetric_realProdSphere2Structure`, `counterexample_theorem_3_3`): `V = t • ξ`
   on `ℝ × S²` solves `(1.1)` and `(2.5)` (`dη = 0`), yet `ℝ × S²` is not Einstein.
4. Lemma 3.4 (`counterexample_lemma_3_4_const_pressure_formula`): `f(q) = ⟪e₀, q⟫` on `S³`
   refutes the `dp = 0` RHS of Lemma 3.4.
5. Theorem 3.5 (`counterexample_theorem_3_5` on `S³`; `counterexample_theorem_3_5_f1_eq_f3` on
   `ℝ × S²`; `counterexample_theorem_3_5_dim_one` on `ℝ`).
6. Theorem 3.6 (`counterexample_theorem_3_6`): `(f = 0, λ = 0, p = -14 / 3)` on `S³` refutes
   `-2 n f₁` and the shrinking inequality direction.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Metric TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2303_10159

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Shared Private Helpers -/

private theorem contMDiff_zero_section
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    CMDiff ∞ (T% (0 : Π x : M, TangentSpace I x)) := by
  simpa using contMDiff_tangentBundle_mk_zero (I := I) (n := ∞) (contMDiff_id (I := I) (M := M))

private theorem sphere3_zero_soliton :
    IsConformalRicciSoliton (𝓡 3)
        (mgradient (𝓡 3) (fun _ : Sphere3 ↦ (0 : ℝ))) 0 (fun _ ↦ -14 / 3) ∧
      IsConformalGradientRicciSoliton (𝓡 3)
        (fun _ : Sphere3 ↦ (0 : ℝ)) 0 (fun _ ↦ -14 / 3) := by
  have hsolV : IsConformalRicciSoliton (𝓡 3)
      (mgradient (𝓡 3) (fun _ : Sphere3 ↦ (0 : ℝ))) 0 (fun _ ↦ -14 / 3) := by
    rw [mgradient_const, isConformalRicciSoliton_iff]
    refine ⟨contMDiff_zero_section, fun q u v ↦ ?_⟩
    rw [lieDerivMetric_zero]
    change 0 + 2 * (((leviCivitaConnection (𝓡 3) Sphere3).ricciTensor q) u) v = _
    rw [zero_add, TauCeti.ricciTensor_sphere, finrank_euclideanSpace_fin]; push_cast; ring
  exact ⟨hsolV,
    (isConformalGradientRicciSoliton_iff_isConformalRicciSoliton contMDiff_const).mpr hsolV⟩

private theorem isConformalGradientRicciSoliton_height_sphere3 :
    IsConformalGradientRicciSoliton (𝓡 3)
      theorem31CounterexamplePotential 0 theorem31CounterexamplePressure := by
  rw [isConformalGradientRicciSoliton_iff_isConformalRicciSoliton
      contMDiff_theorem31CounterexamplePotential,
    ← theorem31CounterexampleField_def]
  exact counterexample_theorem_3_1_soliton.1

private def q2S3 : Sphere3 := ⟨EuclideanSpace.single 2 1, Metric.mem_sphere.mpr (by simp)⟩

private theorem inner_q2S3_e0S3 : inner ℝ (q2S3 : EuclideanSpace ℝ (Fin 4)) e0S3 = 0 := by
  rw [real_inner_comm, e0S3_def, EuclideanSpace.inner_single_left]; simp [q2S3]

private def u2S3 : TangentSpace (𝓡 3) q2S3 :=
  (TauCeti.sphereTangentEquiv q2S3).symm
    ⟨e0S3, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr inner_q2S3_e0S3⟩

private theorem dι_u2S3 :
    mvfderiv (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) q2S3 u2S3 = e0S3 := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply]
  exact congrArg Subtype.val ((TauCeti.sphereTangentEquiv q2S3).apply_symm_apply _)

private theorem covDeriv_const_one_real (t : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    leviCivitaConnection 𝓘(ℝ, ℝ) ℝ
      (fun s : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) s).symm (1 : ℝ)) t u = 0 := by
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).injective
  have hconn := leviCivitaConnection_eq_fderiv_model_space
    (V := fun s : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) s).symm (1 : ℝ))
    (differentiableAt_const (x := t) (1 : ℝ)) (tangentSpaceCastModel 𝓘(ℝ, ℝ) t u)
  have hconst : (fun s : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) s).symm (1 : ℝ)) =
      fun _ ↦ (1 : ℝ) := rfl
  simpa [NormedSpace.fromTangentSpace, hconst] using hconn

private theorem curvatureTensor_real_eq_zero (t : ℝ) :
    (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).curvatureTensor t = 0 :=
  (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).curvatureTensor_eq_zero_of_finrank_le_one t
    (by change Module.finrank ℝ ℝ ≤ 1; rw [Module.finrank_self])

/-! ### 1. Equation `(1.2)` Un-halved Factor Discrepancy on `S³` -/

/-- On `S³` (`n = 1`), `(f = 0, λ = 0, p = -14 / 3)` satisfies both `IsConformalRicciSoliton` for
`V = grad f` and the repaired `IsConformalGradientRicciSoliton`, yet violates the literal un-halved
equation `(1.2)` (`solitons.tex:131`) because `2 ≠ 4` on a unit tangent vector. -/
theorem counterexample_eq_1_2_unhalved :
    let f : Sphere3 → ℝ := fun _ ↦ 0
    let p : Sphere3 → ℝ := fun _ ↦ -14 / 3
    IsConformalRicciSoliton (𝓡 3) (mgradient (𝓡 3) f) 0 p ∧
      IsConformalGradientRicciSoliton (𝓡 3) f 0 p ∧
      ¬ (∀ (x : Sphere3) (u v : TangentSpace (𝓡 3) x),
          hessian (𝓡 3) f x u v +
            (leviCivitaConnection (𝓡 3) Sphere3).ricciTensor x u v =
            (2 * (0 : ℝ) - (p x + 2 / 3)) * inner ℝ u v) := by
  intro f p
  refine ⟨sphere3_zero_soliton.1, sphere3_zero_soliton.2, fun hbad ↦ ?_⟩
  let q₀ : Sphere3 := ⟨e0S3, Metric.mem_sphere.mpr (by rw [e0S3_def]; simp)⟩
  let u : TangentSpace (𝓡 3) q₀ := (stdSphereSasakianStructure 1).ξ q₀
  have hq := hbad q₀ u u
  have hhess : hessian (𝓡 3) f q₀ u u = 0 := by
    rw [hessian_def, show f = fun _ : Sphere3 ↦ (0 : ℝ) from rfl, mgradient_const,
      (leviCivitaConnection (𝓡 3) Sphere3).zero, Pi.zero_apply, zero_apply, inner_zero_left]
  rw [hhess, TauCeti.ricciTensor_sphere, (stdSphereSasakianStructure 1).inner_ξ_ξ] at hq
  dsimp only [p] at hq; norm_num at hq

/-! ### 2. Negated-`φ` Counterexample to `(2.5)`–`(2.7)` on `S³` -/

private def negPhiSphere3Structure :
    TauCeti.Manifold.AlmostContactMetricStructure (𝓡 3) Sphere3 where
  toAlmostContact x :=
    { φ := -((stdSphereSasakianStructure 1).φ x)
      ξ := (stdSphereSasakianStructure 1).ξ x
      η := (stdSphereSasakianStructure 1).η x
      η_ξ := (stdSphereSasakianStructure 1).η_ξ x
      φ_apply_φ u := by
        simp only [LinearMap.neg_apply, map_neg, neg_neg,
          (stdSphereSasakianStructure 1).φ_apply_φ] }
  contMDiff_ξ := (stdSphereSasakianStructure 1).contMDiff_ξ
  contMDiff_φ_apply _ hX := ((stdSphereSasakianStructure 1).contMDiff_φ_apply hX).neg_section
  inner_φ_φ x u v := by
    change inner ℝ (-((stdSphereSasakianStructure 1).φ x u))
        (-((stdSphereSasakianStructure 1).φ x v)) =
      inner ℝ u v - (stdSphereSasakianStructure 1).η x u * (stdSphereSasakianStructure 1).η x v
    rw [inner_neg_left, inner_neg_right, neg_neg, (stdSphereSasakianStructure 1).inner_φ_φ']

/-- Negating `φ` on `S³` preserves `IsGeneralizedKappaMuSpaceForm` (`f₁ = 1`, `f₂ = ⋯ = f₆ = 0`,
`h = 0`) while refuting `(2.5)`, `(2.6)`, and `(2.7)`. -/
theorem counterexample_eq_2_5_2_7_not_implied :
    ∃ S_neg : TauCeti.Manifold.AlmostContactMetricStructure (𝓡 3) Sphere3,
      (∀ x u, S_neg.φ x u = -((stdSphereSasakianStructure 1).φ x u)) ∧
        (∀ x, S_neg.ξ x = (stdSphereSasakianStructure 1).ξ x) ∧
        (∀ x u, S_neg.η x u = (stdSphereSasakianStructure 1).η x u) ∧
        IsGeneralizedKappaMuSpaceForm S_neg
          (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
        ¬ HasReebDerivativeFormula S_neg (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) ∧
        ¬ HasPhiCovariantFormula S_neg (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) ∧
        ¬ (∀ (X Y : Π x : Sphere3, TangentSpace (𝓡 3) x),
          ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% Y) → ∀ x,
            S_neg.covDerivEta X Y x =
              (0 - 1) * inner ℝ (S_neg.φ x (X x)) (Y x) +
                (0 - 0) * inner ℝ
                  (S_neg.φ x ((0 : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x) (X x)))
                  (Y x)) := by
  have hgm : IsGeneralizedKappaMuSpaceForm negPhiSphere3Structure
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const,
      contMDiff_const, fun _ _ ↦ contMDiff_zero_section,
      ⟨fun _ _ _ ↦ by simp, fun _ ↦ rfl, fun _ _ ↦ by simp⟩, fun q u v w ↦ ?_⟩
    rw [TauCeti.curvatureTensor_sphere, ContactGeometry.curvR1_def]
    simp [TauCeti.inner_tangentSpace_sphere, mvfderiv_apply_eq_mfderiv_apply]
  let q₀ : Sphere3 := ⟨e0S3, Metric.mem_sphere.mpr (by rw [e0S3_def]; simp)⟩
  obtain ⟨b, _, hb0, _, _⟩ :=
    (stdSphereSasakianStructure 1).exists_phiOrthonormalBasis finrank_euclideanSpace_fin q₀
  have hφ_norm : inner ℝ ((stdSphereSasakianStructure 1).φ q₀ (b 0))
      ((stdSphereSasakianStructure 1).φ q₀ (b 0)) = 1 := by
    rw [hb0, real_inner_self_eq_norm_sq, b.norm_eq_one 1, one_pow]
  have hnot25 : ¬ HasReebDerivativeFormula negPhiSphere3Structure
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := fun hr ↦ by
    have h1 := hr q₀ (b 0)
    rw [show negPhiSphere3Structure.ξ = (stdSphereSasakianStructure 1).ξ from rfl,
      show negPhiSphere3Structure.φ q₀ (b 0) = -(stdSphereSasakianStructure 1).φ q₀ (b 0) from rfl,
      covDeriv_ξ_stdSphereSasakianStructure 1 q₀ (b 0)] at h1
    simp only [zero_sub, neg_smul, one_smul, neg_neg, LinearMap.zero_apply, map_zero,
      smul_zero, add_zero] at h1
    have h2 : (2 : ℝ) • (stdSphereSasakianStructure 1).φ q₀ (b 0) = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h1.symm
    rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero, inner_zero_left] at hφ_norm
    norm_num at hφ_norm
  have hnot26 : ¬ (∀ (X Y : Π x : Sphere3, TangentSpace (𝓡 3) x),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% Y) → ∀ x,
        negPhiSphere3Structure.covDerivEta X Y x =
          (0 - 1) * inner ℝ (negPhiSphere3Structure.φ x (X x)) (Y x) +
            (0 - 0) * inner ℝ
              (negPhiSphere3Structure.φ x
                ((0 : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x) (X x))) (Y x)) := by
    intro h26
    obtain ⟨X, _, hXq⟩ := FiberBundle.exists_contMDiff_section_eq
      (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (b 0)
    obtain ⟨Y, hY, hYq⟩ := FiberBundle.exists_contMDiff_section_eq
      (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ ((stdSphereSasakianStructure 1).φ q₀ (b 0))
    have h := h26 X Y hY q₀
    rw [negPhiSphere3Structure.covDerivEta_eq_inner_covDeriv_ξ X hY q₀] at h
    simp only [LinearMap.zero_apply, map_zero, inner_zero_left, mul_zero, add_zero] at h
    rw [hXq, hYq, show negPhiSphere3Structure.ξ = (stdSphereSasakianStructure 1).ξ from rfl,
      show negPhiSphere3Structure.φ q₀ (b 0) = -(stdSphereSasakianStructure 1).φ q₀ (b 0) from rfl,
      covDeriv_ξ_stdSphereSasakianStructure 1 q₀ (b 0), inner_neg_left, hφ_norm] at h
    norm_num at h
  exact ⟨negPhiSphere3Structure, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
    hgm, hnot25, fun hφ ↦ hnot25 hφ.hasReebDerivativeFormula, hnot26⟩

/-! ### 3. Theorem 3.3 Discrepancy (`solitons.tex:338–389`) on `ℝ × S²` -/

/-- On `ℝ × S²`, `theorem32CounterexampleField` equals `t • ξ` (`b(t, y) = t`). -/
theorem theorem32CounterexampleField_eq_smul_ξ :
    theorem32CounterexampleField =
      (fun q : RealProdSphere2 ↦ q.1) • realProdSphere2Structure.ξ := by
  funext q
  apply (tangentSpaceProdEquiv q).injective
  rw [tangentSpaceProdEquiv_theorem32Field]
  change ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1).symm q.1, (0 : TangentSpace (𝓡 2) q.2)) =
    tangentSpaceProdEquiv q (q.1 • realProdSphere2Structure.ξ q)
  rw [map_smul, realProdSphere2Structure_ξ, tangentSpaceProdEquiv_prodVectorField,
    Prod.smul_mk, Pi.zero_apply, smul_zero, ← map_smul, smul_eq_mul, mul_one]

private theorem covDeriv_ξ_realProdSphere2Structure (q : RealProdSphere2)
    (u : TangentSpace IRealProdSphere2 q) :
    leviCivitaConnection IRealProdSphere2 RealProdSphere2
      realProdSphere2Structure.ξ q u = 0 := by
  apply (tangentSpaceProdEquiv q).injective
  rw [map_zero]
  let X₁ : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t :=
    fun t ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm (1 : ℝ)
  let X₂ : Π y : Sphere2, TangentSpace (𝓡 2) y := fun _ ↦ 0
  have hX₁ : MDiffAt (T% X₁) q.1 :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := X₁)).2
      contDiff_const).contMDiffAt.mdifferentiableAt (by simp)
  have hX₂ : MDifferentiableAt (𝓡 2) (𝓡 2).tangent (T% X₂) q.2 :=
    (contMDiff_zero_section (I := 𝓡 2) (M := Sphere2)).contMDiffAt.mdifferentiableAt (by simp)
  rw [show realProdSphere2Structure.ξ = prodVectorField X₁ X₂ from
      funext realProdSphere2Structure_ξ,
    tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) hX₁ hX₂ u]
  ext
  · exact congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1)
      (covDeriv_const_one_real q.1 (tangentSpaceProdEquiv q u).1)
  · dsimp only [X₂]; rw [← Pi.zero_def]; simp [(leviCivitaConnection (𝓡 2) Sphere2).zero]

/-- Since `∇_u ξ = 0` on `ℝ × S²`, `realProdSphere2Structure` satisfies the Reeb covariant
derivative formula `(2.5)` with `h = 0`, `f₁ = 1`, `f₃ = 1`, `f₄ = 0`, and `f₆ = 0`. -/
theorem hasReebDerivativeFormula_realProdSphere2Structure :
    HasReebDerivativeFormula realProdSphere2Structure
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) := fun q u ↦ by
  rw [covDeriv_ξ_realProdSphere2Structure q u]
  simp only [sub_self, zero_smul, LinearMap.zero_apply, map_zero, add_zero]

/-- `realProdSphere2Structure` on `ℝ × S²` is not contact metric (`dη = 0 ≠ Φ`). -/
theorem not_isContactMetric_realProdSphere2Structure :
    ¬ realProdSphere2Structure.IsContactMetric := by
  intro hcm
  let y₀ : Sphere2 := ⟨EuclideanSpace.single 0 1, Metric.mem_sphere.mpr (by simp)⟩
  let q₀ : RealProdSphere2 := ((0 : ℝ), y₀)
  let w₂ : TangentSpace (𝓡 2) y₀ :=
    (TauCeti.sphereTangentEquiv y₀).symm ⟨EuclideanSpace.single 1 1, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm,
        EuclideanSpace.inner_single_left]; simp [y₀]⟩
  let e₂ : TangentSpace IRealProdSphere2 q₀ := (tangentSpaceProdEquiv q₀).symm (0, w₂)
  let e₃ : TangentSpace IRealProdSphere2 q₀ := realProdSphere2Structure.φ q₀ e₂
  obtain ⟨X, hX, hXq⟩ := FiberBundle.exists_contMDiff_section_eq
    IRealProdSphere2 (ℝ × EuclideanSpace ℝ (Fin 2)) ∞ e₂
  obtain ⟨Y, hY, hYq⟩ := FiberBundle.exists_contMDiff_section_eq
    IRealProdSphere2 (ℝ × EuclideanSpace ℝ (Fin 2)) ∞ e₃
  have h2 := (realProdSphere2Structure.isContactMetric_iff_twoDEta.mp hcm) hX hY q₀
  rw [realProdSphere2Structure.twoDEta_eq_covDerivEta hX hY q₀,
    realProdSphere2Structure.covDerivEta_eq_inner_covDeriv_ξ X hY q₀,
    realProdSphere2Structure.covDerivEta_eq_inner_covDeriv_ξ Y hX q₀,
    covDeriv_ξ_realProdSphere2Structure, covDeriv_ξ_realProdSphere2Structure,
    inner_zero_left, inner_zero_left, sub_self,
    realProdSphere2Structure.fundamentalForm_def, hXq, hYq] at h2
  have hηe₂ : realProdSphere2Structure.η q₀ e₂ = 0 := by
    rw [realProdSphere2Structure_η]; dsimp only [e₂]
    rw [ContinuousLinearEquiv.apply_symm_apply]; simp
  have hw₂_norm : inner ℝ w₂ w₂ = 1 := by
    rw [TauCeti.inner_tangentSpace_sphere, mvfderiv_apply_eq_mfderiv_apply,
      ← TauCeti.coe_sphereTangentEquiv_apply]
    dsimp only [w₂]
    rw [LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.inner_single_left]; simp
  have he₂_norm : inner ℝ e₂ e₂ = 1 := by
    dsimp only [e₂]; rw [inner_symm_tangentSpaceProdEquiv, inner_zero_left, hw₂_norm, zero_add]
  have hφφ : realProdSphere2Structure.φ q₀ e₃ = -e₂ := by
    dsimp only [e₃]; rw [realProdSphere2Structure.φ_apply_φ, hηe₂, zero_smul, add_zero]
  rw [hφφ, inner_neg_right, he₂_norm] at h2; norm_num at h2

/-- On `ℝ × S²`, `realProdSphere2Structure` is a preconnected generalized `(κ, μ)`-space form
satisfying `(2.5)` (`f₁ = f₃ = 1`, `h = 0`) with `¬ IsContactMetric` (`dη = 0 ≠ Φ`), and
`V = t • ξ` solves `(1.1)` (`λ = 1`, `p = -2 / 3`) with non-constant `b(t, y) = t`, yet `ℝ × S²`
is not Einstein, showing why `IsContactMetric` (`dη ≠ 0`) is required in Theorem 3.3
(`solitons.tex:338–389`). -/
theorem counterexample_theorem_3_3 :
    IsGeneralizedKappaMuSpaceForm realProdSphere2Structure
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      HasReebDerivativeFormula realProdSphere2Structure
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      PreconnectedSpace RealProdSphere2 ∧
      ¬ realProdSphere2Structure.IsContactMetric ∧
      IsConformalRicciSoliton IRealProdSphere2
        ((fun q : RealProdSphere2 ↦ q.1) • realProdSphere2Structure.ξ) 1 (fun _ ↦ -2 / 3) ∧
      (∃ q₁ q₂ : RealProdSphere2, q₁.1 ≠ q₂.1) ∧
      ¬ (leviCivitaConnection IRealProdSphere2 RealProdSphere2).IsEinstein := by
  let y₀ : Sphere2 := ⟨EuclideanSpace.single 0 1, Metric.mem_sphere.mpr (by simp)⟩
  refine ⟨counterexample_theorem_3_2_spaceForm, hasReebDerivativeFormula_realProdSphere2Structure,
    preconnectedSpace_realProdSphere2, not_isContactMetric_realProdSphere2Structure, ?_,
    ⟨((0 : ℝ), y₀), ((1 : ℝ), y₀), by norm_num⟩,
    counterexample_theorem_3_2_not_einstein_and_not_conformalKilling.1⟩
  rw [← theorem32CounterexampleField_eq_smul_ξ]
  exact counterexample_theorem_3_2_soliton

/-! ### 4. Lemma 3.4 Counterexample When `dp ≠ 0` on `S³` -/

/-- On `S³` (`n = 1`), `f(q) = ⟪e₀, q⟫` solves `IsConformalGradientRicciSoliton` with `λ = 0` and
`p(q) = 2 f(q) - 14 / 3`, yet `R(ξ, u)(grad f) = ξ ≠ 0` at `q = e₂` along a horizontal unit vector
`u` with `⟪e₀, u⟫ = 1`, refuting the `dp = 0` RHS of Lemma 3.4. -/
theorem counterexample_lemma_3_4_const_pressure_formula :
    let S : TauCeti.Manifold.AlmostContactMetricStructure (𝓡 3) Sphere3 :=
      stdSphereSasakianStructure 1
    IsConformalGradientRicciSoliton (𝓡 3)
        theorem31CounterexamplePotential 0 theorem31CounterexamplePressure ∧
      ∃ (q : Sphere3) (X Y : Π y : Sphere3, TangentSpace (𝓡 3) y),
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% X) ∧
          ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% Y) ∧ X = S.ξ ∧
          S.η q (Y q) = 0 ∧ inner ℝ (Y q) (Y q) = 1 ∧
          inner ℝ e0S3
            (mvfderiv (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) q (Y q)) = 1 ∧
          (leviCivitaConnection (𝓡 3) Sphere3).curvatureTensor
              q (X q) (Y q) (mgradient (𝓡 3) theorem31CounterexamplePotential q) ≠
            (mvfderiv (𝓡 3) (fun _ ↦ 2 * ((1 : ℕ) : ℝ) * (1 : ℝ) + 3 * 0 - 0) q (Y q) •
                X q -
              mvfderiv (𝓡 3) (fun _ ↦ 2 * ((1 : ℕ) : ℝ) * (1 : ℝ) + 3 * 0 - 0) q (X q) •
                Y q) +
              ((3 * (0 : ℝ) + (2 * ((1 : ℕ) : ℝ) - 1) * 0) * (0 - 1)) •
                ((2 * inner ℝ (S.φ q (X q)) (Y q)) • S.ξ q +
                  S.η q (Y q) • S.φ q (X q) - S.η q (X q) • S.φ q (Y q)) +
              ((3 * (0 : ℝ) + (2 * ((1 : ℕ) : ℝ) - 1) * 0) * (0 - 0)) •
                (S.η q (Y q) • S.φ q ((0 : TangentSpace (𝓡 3) q →ₗ[ℝ]
                    TangentSpace (𝓡 3) q) (X q)) -
                  S.η q (X q) • S.φ q ((0 : TangentSpace (𝓡 3) q →ₗ[ℝ]
                    TangentSpace (𝓡 3) q) (Y q))) +
              (mvfderiv (𝓡 3) (fun _ ↦ 3 * (0 : ℝ) + (2 * ((1 : ℕ) : ℝ) - 1) * 0) q (X q) *
                  S.η q (Y q) -
                mvfderiv (𝓡 3) (fun _ ↦ 3 * (0 : ℝ) + (2 * ((1 : ℕ) : ℝ) - 1) * 0) q (Y q) *
                  S.η q (X q)) • S.ξ q +
              ((2 * ((1 : ℕ) : ℝ) - 1) * (0 : ℝ) - 0) •
                (covDerivH (fun _ ↦ 0) Y X q - covDerivH (fun _ ↦ 0) X Y q) +
              (mvfderiv (𝓡 3) (fun _ ↦ (2 * ((1 : ℕ) : ℝ) - 1) * (0 : ℝ) - 0) q (Y q) •
                  (0 : TangentSpace (𝓡 3) q →ₗ[ℝ] TangentSpace (𝓡 3) q) (X q) -
                mvfderiv (𝓡 3) (fun _ ↦ (2 * ((1 : ℕ) : ℝ) - 1) * (0 : ℝ) - 0) q (X q) •
                  (0 : TangentSpace (𝓡 3) q →ₗ[ℝ] TangentSpace (𝓡 3) q) (Y q)) := by
  intro S
  refine ⟨isConformalGradientRicciSoliton_height_sphere3, ?_⟩
  obtain ⟨Y, hY, hYq⟩ := FiberBundle.exists_contMDiff_section_eq
    (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ u2S3
  have hgrad_u : mgradient (𝓡 3) theorem31CounterexamplePotential q2S3 = u2S3 := by
    apply injective_mvfderiv_subtypeVal_sphere q2S3
    rw [show theorem31CounterexamplePotential =
        fun y : Sphere3 ↦ inner ℝ e0S3 (y : EuclideanSpace ℝ (Fin 4)) from
        funext theorem31CounterexamplePotential_def,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere e0S3 q2S3, dι_u2S3,
      real_inner_comm, inner_q2S3_e0S3, zero_smul, sub_zero]
  have hu_norm : inner ℝ u2S3 u2S3 = 1 := by
    rw [TauCeti.inner_tangentSpace_sphere, dι_u2S3, e0S3_def, EuclideanSpace.inner_single_left]
    simp
  have hu_η : S.η q2S3 u2S3 = 0 := by
    dsimp only [S]
    rw [TauCeti.Manifold.stdSphereSasakianStructure_def,
      TauCeti.Manifold.sphereSasakianStructure_η_apply, dι_u2S3, real_inner_comm]
    dsimp only [q2S3]
    rw [EuclideanSpace.inner_single_left, TauCeti.Manifold.standardComplexStructure_apply]
    simp [e0S3_def]
  refine ⟨q2S3, S.ξ, Y, S.contMDiff_ξ, hY, rfl, hYq ▸ hu_η, hYq ▸ hu_norm, ?_, ?_⟩
  · rw [hYq, dι_u2S3, e0S3_def, EuclideanSpace.inner_single_left]; simp
  · rw [hYq, hgrad_u, TauCeti.curvatureTensor_sphere, hu_norm, one_smul, S.inner_ξ_left, hu_η,
      zero_smul, sub_zero]
    simp only [mvfderiv_const, zero_apply, zero_smul, sub_self, mul_zero, zero_mul,
      LinearMap.zero_apply, map_zero, add_zero]
    intro hξ0
    have h1 := S.inner_ξ_ξ q2S3
    rw [hξ0, inner_zero_left] at h1; norm_num at h1

/-! ### 5. Theorem 3.5 Counterexamples (`S³`, `ℝ × S²`, and `ℝ`) -/

private theorem mvfderiv_theorem31CounterexamplePotential (q : Sphere3)
    (u : TangentSpace (𝓡 3) q) :
    mvfderiv (𝓡 3) theorem31CounterexamplePotential q u =
      inner ℝ e0S3 (mvfderiv (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) q u) := by
  rw [show theorem31CounterexamplePotential =
      fun y : Sphere3 ↦ inner ℝ e0S3 (y : EuclideanSpace ℝ (Fin 4)) from
      funext theorem31CounterexamplePotential_def,
    ← TauCeti.Manifold.inner_mgradient, TauCeti.inner_tangentSpace_sphere,
    TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere e0S3 q, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, sub_zero]

/-- On `S³` (`n = 1`), `stdSphereSasakianStructure 1` satisfies all standing contact-metric
generalized `(κ, μ)`-space form and connectedness hypotheses (`f₁ = 1 ≠ 0 = f₃`, `h = 0`), and
`theorem31CounterexamplePotential` solves `IsConformalGradientRicciSoliton` with `λ = 0` and
`p = theorem31CounterexamplePressure`, yet `theorem31CounterexamplePotential` is non-constant
(`1 ≠ -1` at `±e₀`), demonstrating why `dp = ξ(p) η` is required in Theorem 3.5
(`solitons.tex:442–497`). -/
theorem counterexample_theorem_3_5 :
    IsGeneralizedKappaMuSpaceForm (stdSphereSasakianStructure 1)
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      HasReebDerivativeFormula (stdSphereSasakianStructure 1)
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (stdSphereSasakianStructure 1).IsContactMetric ∧
      PreconnectedSpace Sphere3 ∧
      IsConformalGradientRicciSoliton (𝓡 3)
        theorem31CounterexamplePotential 0 theorem31CounterexamplePressure ∧
      (∀ (x : Sphere3) (u : TangentSpace (𝓡 3) x),
        inner ℝ ((0 : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x) u)
          (mgradient (𝓡 3) theorem31CounterexamplePotential x) = 0) ∧
      (1 : ℝ) ≠ 0 ∧
      theorem31CounterexamplePotential
          ⟨e0S3, Metric.mem_sphere.mpr (by rw [e0S3_def]; simp)⟩ ≠
        theorem31CounterexamplePotential
          ⟨-e0S3, Metric.mem_sphere.mpr (by rw [e0S3_def]; simp)⟩ ∧
      ¬ (∀ (x : Sphere3) (u : TangentSpace (𝓡 3) x),
        mvfderiv (𝓡 3) theorem31CounterexamplePressure x u =
          mvfderiv (𝓡 3) theorem31CounterexamplePressure x
              ((stdSphereSasakianStructure 1).ξ x) *
            (stdSphereSasakianStructure 1).η x u) := by
  have ⟨hgm, hr, hcm, hconn⟩ := counterexample_theorem_3_1_standing.1
  refine ⟨hgm, hr, hcm, hconn, isConformalGradientRicciSoliton_height_sphere3,
    fun _ _ ↦ by simp only [LinearMap.zero_apply, inner_zero_left], one_ne_zero,
    by rw [theorem31CounterexamplePotential_def, theorem31CounterexamplePotential_def]
       dsimp only; rw [e0S3_def]; simp; norm_num,
    fun hp_ξ ↦ ?_⟩
  have hdp : ∀ v : TangentSpace (𝓡 3) q2S3,
      mvfderiv (𝓡 3) theorem31CounterexamplePressure q2S3 v =
        2 * mvfderiv (𝓡 3) theorem31CounterexamplePotential q2S3 v := fun v ↦ by
    have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) theorem31CounterexamplePotential q2S3 :=
      contMDiff_theorem31CounterexamplePotential.contMDiffAt.mdifferentiableAt (by simp)
    rw [show theorem31CounterexamplePressure = (fun _ : Sphere3 ↦ (2 : ℝ)) *
        theorem31CounterexamplePotential - fun _ : Sphere3 ↦ (14 / 3 : ℝ) from
        funext theorem31CounterexamplePressure_def,
      mvfderiv_sub (mdifferentiableAt_const.mul hfd) mdifferentiableAt_const,
      mvfderiv_mul mdifferentiableAt_const hfd, mvfderiv_const, mvfderiv_const]
    simp only [sub_zero, smul_apply, smul_zero, add_zero, smul_eq_mul]
  have hdξ : mvfderiv (𝓡 (2 * 1 + 1)) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4))
      q2S3 ((stdSphereSasakianStructure 1).ξ q2S3) =
      -TauCeti.Manifold.standardComplexStructure 1 (q2S3 : EuclideanSpace ℝ (Fin 4)) := by
    rw [TauCeti.Manifold.stdSphereSasakianStructure_def]
    exact TauCeti.Manifold.mvfderiv_coe_sphereSasakianStructure_ξ
      (TauCeti.Manifold.standardComplexStructure 1)
      (TauCeti.Manifold.standardComplexStructure_sq 1) q2S3
  have hpu : mvfderiv (𝓡 3) theorem31CounterexamplePressure q2S3 u2S3 = 2 := by
    rw [hdp u2S3, mvfderiv_theorem31CounterexamplePotential, dι_u2S3, e0S3_def]; simp
  have hpξ : mvfderiv (𝓡 3) theorem31CounterexamplePressure q2S3
      ((stdSphereSasakianStructure 1).ξ q2S3) = 0 := by
    rw [hdp _, mvfderiv_theorem31CounterexamplePotential, hdξ, inner_neg_right, e0S3_def,
      EuclideanSpace.inner_single_left, TauCeti.Manifold.standardComplexStructure_apply]
    simp [q2S3]
  have heq := hp_ξ q2S3 u2S3
  rw [hpu, hpξ, zero_mul] at heq; norm_num at heq

/-- On `ℝ × S²` (`n = 1`) with `realProdSphere2Structure` (`f₁ = f₃ = 1`, `h = 0`),
`f(t, y) = t² / 2` satisfies `IsConformalGradientRicciSoliton` (`λ = 1`, `p = -2 / 3`),
`HasReebDerivativeFormula`, `PreconnectedSpace`, `g(h·, grad f) = 0`, and `dp = 0`, yet `f` is
non-constant, showing that `f₁ ≠ f₃` is essential in Theorem 3.5. -/
theorem counterexample_theorem_3_5_f1_eq_f3 :
    let f : RealProdSphere2 → ℝ := fun q ↦ q.1 ^ 2 / 2
    let p : RealProdSphere2 → ℝ := fun _ ↦ -2 / 3
    let y₀ : Sphere2 := ⟨EuclideanSpace.single 0 1, Metric.mem_sphere.mpr (by simp)⟩
    PreconnectedSpace RealProdSphere2 ∧
      ∃ S : TauCeti.Manifold.AlmostContactMetricStructure IRealProdSphere2 RealProdSphere2,
        (∀ q : RealProdSphere2, tangentSpaceProdEquiv q (S.ξ q) =
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1).symm 1, 0)) ∧
        (∀ (q : RealProdSphere2) (u : TangentSpace IRealProdSphere2 q),
          S.η q u = NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q u).1) ∧
        IsGeneralizedKappaMuSpaceForm S (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
          (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
        HasReebDerivativeFormula S (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ∧
        IsConformalGradientRicciSoliton IRealProdSphere2 f 1 p ∧
        (∀ (q : RealProdSphere2) (u : TangentSpace IRealProdSphere2 q),
          inner ℝ ((0 : TangentSpace IRealProdSphere2 q →ₗ[ℝ] TangentSpace IRealProdSphere2 q) u)
            (mgradient IRealProdSphere2 f q) = 0) ∧
        (∀ (q : RealProdSphere2) (u : TangentSpace IRealProdSphere2 q),
          mvfderiv IRealProdSphere2 p q u = 0) ∧
        f (0, y₀) ≠ f (1, y₀) := by
  intro f p y₀
  have hfun : f = theorem32CounterexamplePotential :=
    funext fun q ↦ by rw [theorem32CounterexamplePotential_def]; dsimp only [f]; ring
  have hsol : IsConformalGradientRicciSoliton IRealProdSphere2 f 1 p := by
    rw [hfun, isConformalGradientRicciSoliton_iff_isConformalRicciSoliton
      contMDiff_theorem32CounterexamplePotential, ← theorem32CounterexampleField_def]
    exact counterexample_theorem_3_2_soliton
  refine ⟨preconnectedSpace_realProdSphere2, realProdSphere2Structure, fun q ↦ ?_,
    realProdSphere2Structure_η, counterexample_theorem_3_2_spaceForm,
    hasReebDerivativeFormula_realProdSphere2Structure, hsol,
    fun _ _ ↦ by simp only [LinearMap.zero_apply, inner_zero_left],
    fun q u ↦ by dsimp only [p]; simp only [mvfderiv_const, zero_apply], by norm_num [f]⟩
  rw [realProdSphere2Structure_ξ, tangentSpaceProdEquiv_prodVectorField]; rfl

private def structureR1 : TauCeti.Manifold.AlmostContactMetricStructure 𝓘(ℝ, ℝ) ℝ where
  toAlmostContact t :=
    { φ := 0
      ξ := (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm 1
      η := (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).toLinearMap
      η_ξ := by simp
      φ_apply_φ u := by
        apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).injective
        simp }
  contMDiff_ξ := by rw [contMDiff_vectorSpace_iff_contDiff]; exact contDiff_const
  contMDiff_φ_apply _ _ := contMDiff_zero_section
  inner_φ_φ t u v := by
    change inner ℝ (0 : TangentSpace 𝓘(ℝ, ℝ) t) 0 =
      inner ℝ u v - NormedSpace.fromTangentSpace t u * NormedSpace.fromTangentSpace t v
    rw [inner_zero_left, inner_tangentSpace_real]; ring

/-- On `ℝ` (`n = 0`, `dim ℝ = 1`), `f(t) = t² / 2` solves `IsConformalGradientRicciSoliton` with
`λ = 1`, `p = -2` (`dp = 0`), `f₁ = 1 ≠ 0 = f₃` constant, `h = 0` (`g(h·, grad f) = 0`), and
`HasReebDerivativeFormula` on preconnected `ℝ`, yet `f 0 ≠ f 1`, showing that `1 ≤ n` is
essential in Theorem 3.5. -/
theorem counterexample_theorem_3_5_dim_one :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let p : ℝ → ℝ := fun _ ↦ -2
    Module.finrank ℝ ℝ = 2 * 0 + 1 ∧
      PreconnectedSpace ℝ ∧
      ∃ S : TauCeti.Manifold.AlmostContactMetricStructure 𝓘(ℝ, ℝ) ℝ,
        (∀ t u, S.φ t u = 0) ∧
        (∀ t, S.ξ t = (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm 1) ∧
        (∀ t u, S.η t u = NormedSpace.fromTangentSpace t u) ∧
        IsGeneralizedKappaMuSpaceForm S (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
        HasReebDerivativeFormula S (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 0) ∧
        IsConformalGradientRicciSoliton 𝓘(ℝ, ℝ) f 1 p ∧
        (∀ (t : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) t),
          inner ℝ ((0 : TangentSpace 𝓘(ℝ, ℝ) t →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) t) u)
            (mgradient 𝓘(ℝ, ℝ) f t) = 0) ∧
        (∀ (t : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) t), mvfderiv 𝓘(ℝ, ℝ) p t u = 0) ∧
        f 0 ≠ f 1 := by
  intro f p
  have hgm : IsGeneralizedKappaMuSpaceForm structureR1
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const,
      contMDiff_const, fun _ _ ↦ contMDiff_zero_section,
      ⟨fun _ _ _ ↦ by simp, fun _ ↦ rfl, fun _ _ ↦ by simp⟩, fun t u v w ↦ ?_⟩
    rw [curvatureTensor_real_eq_zero t]
    simp only [one_smul, zero_smul, add_zero, ContactGeometry.curvR1_def]
    apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).injective
    simp only [map_sub, map_smul, inner_tangentSpace_real, smul_eq_mul]
    change (0 : ℝ) = NormedSpace.fromTangentSpace t v * NormedSpace.fromTangentSpace t w *
        NormedSpace.fromTangentSpace t u -
      NormedSpace.fromTangentSpace t u * NormedSpace.fromTangentSpace t w *
        NormedSpace.fromTangentSpace t v
    ring
  have hreeb : HasReebDerivativeFormula structureR1
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := fun t u ↦ by
    change leviCivitaConnection 𝓘(ℝ, ℝ) ℝ
        (fun s : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) s).symm (1 : ℝ)) t u =
      ((0 : ℝ) - 1) • (0 : TangentSpace 𝓘(ℝ, ℝ) t →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) t) u +
        ((0 : ℝ) - 0) • (0 : TangentSpace 𝓘(ℝ, ℝ) t →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) t)
          ((0 : TangentSpace 𝓘(ℝ, ℝ) t →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) t) u)
    rw [covDeriv_const_one_real t u]; simp only [LinearMap.zero_apply, smul_zero, add_zero]
  have hsol : IsConformalGradientRicciSoliton 𝓘(ℝ, ℝ) f 1 p := by
    rw [isConformalGradientRicciSoliton_iff]
    refine ⟨((contDiff_id.pow 2).div_const 2).contMDiff, fun t u v ↦ ?_⟩
    have hcov : leviCivitaConnection 𝓘(ℝ, ℝ) ℝ (mgradient 𝓘(ℝ, ℝ) f) t u = u := by
      apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).injective
      rw [funext mgradient_half_sq_real]
      simpa [NormedSpace.fromTangentSpace, show (fun s : ℝ ↦
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) s).symm s) = id from rfl] using
        leviCivitaConnection_eq_fderiv_model_space
          (V := fun s : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) s).symm s)
          (differentiableAt_id (x := t)) (tangentSpaceCastModel 𝓘(ℝ, ℝ) t u)
    have hric : (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor t u v = 0 := by
      have hflip : ((((leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).curvatureTensor t).flip u).flip v) = 0 :=
        LinearMap.ext fun _ ↦ by simp [LinearMap.flip_apply, curvatureTensor_real_eq_zero t]
      rw [(leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor_apply, hflip, map_zero]
    rw [hessian_def, hcov, hric, add_zero, Module.finrank_self]; dsimp only [p]; push_cast; ring
  exact ⟨by simp, inferInstance, structureR1, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, hgm,
    hreeb, hsol, fun _ _ ↦ by simp only [LinearMap.zero_apply, inner_zero_left],
    fun _ _ ↦ by simp [p], by norm_num [f]⟩

/-! ### 6. Theorem 3.6 Discrepancy (`solitons.tex:498–512`) on `S³` -/

/-- On `S³` (`n = 1`), `stdSphereSasakianStructure 1` satisfies all standing contact-metric
generalized `(κ, μ)`-space form and connectedness hypotheses (`f₁ = 1 ≠ 0 = f₃`, `h = 0`), and
`(f = 0, λ = 0, p = -14 / 3)` solves `IsConformalGradientRicciSoliton` with `g(h·, grad f) = 0`,
`dp = 0`, and `IsSteady 0` (hence `¬ IsShrinking 0`), while
`-14 / 3 < 2 * 0 - 6 * 0 - 2 * 1 * 1 - 2 / (2 * 1 + 1)`, refuting both the `-2 n f₁` threshold
coefficient and the shrinking inequality direction in Theorem 3.6 (`solitons.tex:498–505`). -/
theorem counterexample_theorem_3_6 :
    IsGeneralizedKappaMuSpaceForm (stdSphereSasakianStructure 1)
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      HasReebDerivativeFormula (stdSphereSasakianStructure 1)
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (stdSphereSasakianStructure 1).IsContactMetric ∧
      PreconnectedSpace Sphere3 ∧
      IsConformalGradientRicciSoliton (𝓡 3)
        (fun _ : Sphere3 ↦ (0 : ℝ)) 0 (fun _ ↦ -14 / 3) ∧
      (∀ (x : Sphere3) (u : TangentSpace (𝓡 3) x),
        inner ℝ ((0 : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x) u)
          (mgradient (𝓡 3) (fun _ : Sphere3 ↦ (0 : ℝ)) x) = 0) ∧
      (∀ (x : Sphere3) (u : TangentSpace (𝓡 3) x),
        mvfderiv (𝓡 3) (fun _ : Sphere3 ↦ (-14 / 3 : ℝ)) x u = 0) ∧
      (1 : ℝ) ≠ 0 ∧
      IsSteady 0 ∧
      ¬ IsShrinking 0 ∧
      ((-14 / 3 : ℝ) < 2 * 0 - 6 * 0 - 2 * 1 * 1 - 2 / (2 * 1 + 1)) := by
  obtain ⟨hgm, hr, hcm, hconn⟩ := counterexample_theorem_3_1_standing.1
  exact ⟨hgm, hr, hcm, hconn, sphere3_zero_soliton.2,
    fun _ _ ↦ by simp only [LinearMap.zero_apply, inner_zero_left],
    fun _ _ ↦ by simp only [mvfderiv_const, zero_apply],
    one_ne_zero, (isSteady_iff 0).mpr rfl,
    by simp only [isShrinking_iff]; norm_num, by norm_num⟩

end Papers.arxiv_2303_10159

end
