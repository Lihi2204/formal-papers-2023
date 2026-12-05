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
public import PaperLib.Geometry.Contact.Sasakian
public import PaperLib.Geometry.Contact.SasakianSphere
public import PaperLib.Geometry.Riemannian.Pseudosymmetry

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Positive Intended-Domain Witnesses on Odd Round Spheres

Positive intended-domain instantiations on odd round unit spheres `S^{2n+1}` (`n : ℕ`) and
`S^{2(n+1)+1}` (`n + 1 ≥ 1`) under standard Lean axioms (see `Counterexamples.lean` and
`CounterexamplesExtra.lean` for source-discrepancy counterexamples on `S³`, `ℝ × S²`, and `ℝ`):

1. **Sphere generalized `(κ, μ)`-space form and soliton witnesses on `S^{2n+1}` / `S^{2(n+1)+1}`**:
   - `isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure`: `f₁ = 1`,
     `f₂ = f₃ = f₄ = f₅ = f₆ = 0`, `h = 0`.
   - `hasReebDerivativeFormula_stdSphereSasakianStructure`: `(2.5)` holds with `h = 0`, `f₁ = 1`,
     `f₃ = f₄ = f₆ = 0`.
   - `isConformalRicciSoliton_zero_stdSphereSasakianStructure` and
     `isConformalGradientRicciSoliton_zero_stdSphereSasakianStructure`: steady conformal
     (gradient) Ricci soliton `(V = 0 / f = 0, λ = 0, p = -4n - 2 / (2n + 1))`.
   - `isConformalRicciSoliton_ξ_stdSphereSasakianStructure` and
     `isConformalGradientRicciSoliton_one_stdSphereSasakianStructure`: nonzero shrinking
     conformal (gradient) Ricci soliton on `S^{2(n+1)+1}` (`V = ξ / f = 1, λ = 1`).
   - `isConformalGradientRicciSoliton_height_stdSphereSasakianStructure`: non-constant height
     potential `f(q) = ⟪e₀, q⟫` on `S^{2(n+1)+1}` (`λ = 0`,
     `p(q) = 2 f(q) - 4(n + 1) - 2 / (2(n + 1) + 1)`).
2. **Joint intended-domain instantiations of `theorem_3_1`–`theorem_3_6` on `S^{2(n+1)+1}`**:
   - `witness_theorem_3_1_stdSphere`, `witness_theorem_3_2_stdSphere`,
     `witness_theorem_3_3_stdSphere`, `witness_lemma_3_4_general_stdSphere`,
     `witness_lemma_3_4_general_height_stdSphere`, `witness_theorem_3_5_stdSphere`,
     `witness_theorem_3_6_stdSphere`, `joint_domain_witness_stdSphere`, and nonzero instantiations
     `witness_theorem_3_*_nonzero_stdSphere`, proving non-vacuity of all hypotheses (`n + 1 ≥ 1`,
     `IsContactMetric`, `IsSasakian`, `IsRicciPseudosymmetric 0`, `PreconnectedSpace`, and
     `f₁ = 1 ≠ 0 = f₃`) on a single manifold.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_10159

open Bundle CovariantDerivative FiberBundle Manifold Metric TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Positive Domain Witnesses on Odd Round Spheres `S^{2n+1}` -/

section OddSphereWitnesses

/-- The canonical Sasakian structure on the odd round unit sphere `S^{2n+1}` is a generalized
`(κ, μ)`-space form with `h = 0`, `f₁ = 1`, and `f₂ = f₃ = f₄ = f₅ = f₆ = 0`. -/
theorem isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n : ℕ) :
    IsGeneralizedKappaMuSpaceForm (stdSphereSasakianStructure n)
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const,
    contMDiff_const, ?_, ?_, ?_⟩
  · intro U _
    simpa using contMDiff_tangentBundle_mk_zero (I := 𝓡 (2 * n + 1)) (n := ∞)
      (contMDiff_id (I := 𝓡 (2 * n + 1))
        (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1))
  · exact ⟨fun _ _ _ ↦ by simp, fun _ ↦ rfl, fun _ _ ↦ by simp⟩
  · intro q u v w
    rw [TauCeti.curvatureTensor_sphere]
    simp only [one_smul, zero_smul, add_zero, ContactGeometry.curvR1_def]

/-- The canonical Sasakian structure on `S^{2n+1}` satisfies the Reeb covariant derivative formula
`(2.5)` with `h = 0`, `f₁ = 1`, and `f₃ = f₄ = f₆ = 0`. -/
theorem hasReebDerivativeFormula_stdSphereSasakianStructure (n : ℕ) :
    HasReebDerivativeFormula (stdSphereSasakianStructure n)
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro q u
  rw [covDeriv_ξ_stdSphereSasakianStructure n q u]
  simp only [zero_sub, neg_smul, one_smul, sub_self, LinearMap.zero_apply, map_zero, smul_zero,
    add_zero]

private theorem sphere_const_soliton_zero (m : ℕ) (lam c : ℝ)
    (hc : c = 2 * lam - 4 * (m : ℝ) - 2 / (2 * (m : ℝ) + 1)) :
    IsConformalRicciSoliton (𝓡 (2 * m + 1))
      (0 : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1,
        TangentSpace (𝓡 (2 * m + 1)) q)
      lam (fun _ ↦ c) := by
  rw [isConformalRicciSoliton_iff]
  refine ⟨?_, fun q u v ↦ ?_⟩
  · simpa using contMDiff_tangentBundle_mk_zero (I := 𝓡 (2 * m + 1)) (n := ∞)
      (contMDiff_id (I := 𝓡 (2 * m + 1))
        (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1))
  · rw [lieDerivMetric_zero]
    change 0 + 2 * (((leviCivitaConnection (𝓡 (2 * m + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1)).ricciTensor q) u) v = _
    rw [zero_add, TauCeti.ricciTensor_sphere, finrank_euclideanSpace_fin, hc]
    push_cast
    ring

/-- On `S^{2n+1}`, the zero vector field `V = 0` with `λ = 0` and `p = -4n - 2 / (2n + 1)` is a
steady conformal Ricci soliton, jointly inhabiting the hypotheses of Theorems 3.1–3.6 on a
non-flat generalized `(κ, μ)`-space form. -/
theorem isConformalRicciSoliton_zero_stdSphereSasakianStructure (n : ℕ) :
    IsConformalRicciSoliton (𝓡 (2 * n + 1))
      (0 : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1,
        TangentSpace (𝓡 (2 * n + 1)) q)
      0 (fun _ ↦ -4 * (n : ℝ) - 2 / (2 * (n : ℝ) + 1)) ∧ IsSteady 0 :=
  ⟨sphere_const_soliton_zero n 0 _ (by ring), (isSteady_iff 0).mpr rfl⟩

/-- On `S^{2n+1}`, the zero potential `f = 0` with `λ = 0` and `p = -4n - 2 / (2n + 1)` is a
steady conformal gradient Ricci soliton. -/
theorem isConformalGradientRicciSoliton_zero_stdSphereSasakianStructure (n : ℕ) :
    IsConformalGradientRicciSoliton (𝓡 (2 * n + 1))
      (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 ↦ (0 : ℝ))
      0 (fun _ ↦ -4 * (n : ℝ) - 2 / (2 * (n : ℝ) + 1)) ∧ IsSteady 0 := by
  rw [isConformalGradientRicciSoliton_iff_isConformalRicciSoliton contMDiff_const, mgradient_const]
  exact isConformalRicciSoliton_zero_stdSphereSasakianStructure n

/-- On `S^{2(n+1)+1}`, the unit Reeb vector field `V = b • ξ` with `b = 1 ≠ 0`, `λ = 1`
(`IsShrinking 1`), and `p = 2 - 4(n + 1) - 2 / (2(n + 1) + 1)` is a nonzero shrinking conformal
Ricci soliton. -/
theorem isConformalRicciSoliton_ξ_stdSphereSasakianStructure (n : ℕ) :
    let S := stdSphereSasakianStructure (n + 1)
    let b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ := fun _ ↦ 1
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ :=
      fun _ ↦ 2 - 4 * ((n + 1 : ℕ) : ℝ) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
    IsConformalRicciSoliton (𝓡 (2 * (n + 1) + 1)) (b • S.ξ) 1 p ∧
      IsShrinking 1 := by
  intro S b p
  have hV : b • S.ξ = S.ξ := funext fun q ↦ one_smul ℝ (S.ξ q)
  rw [isConformalRicciSoliton_iff]
  refine ⟨⟨?_, fun q u v ↦ ?_⟩, (isShrinking_iff 1).mpr one_pos⟩
  · rw [hV]
    exact S.contMDiff_ξ
  · have hlie :
        TauCeti.Manifold.lieDerivMetric (𝓡 (2 * (n + 1) + 1)) (b • S.ξ) q u v = 0 := by
      rw [hV]
      dsimp only [S]
      rw [lieDerivMetric_apply, covDeriv_ξ_stdSphereSasakianStructure (n + 1) q u,
        covDeriv_ξ_stdSphereSasakianStructure (n + 1) q v,
        inner_neg_left, inner_neg_right, (stdSphereSasakianStructure (n + 1)).inner_φ_left q u v]
      ring
    rw [hlie]
    change 0 + 2 * (((leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).ricciTensor q) u) v = _
    rw [zero_add, TauCeti.ricciTensor_sphere, finrank_euclideanSpace_fin]
    dsimp only [p]
    push_cast
    ring

/-- On `S^{2(n+1)+1}`, the nonzero constant potential `f = 1` with `λ = 1` (`IsShrinking 1`)
and `p = 2 - 4(n + 1) - 2 / (2(n + 1) + 1)` is a shrinking conformal gradient Ricci soliton. -/
theorem isConformalGradientRicciSoliton_one_stdSphereSasakianStructure (n : ℕ) :
    IsConformalGradientRicciSoliton (𝓡 (2 * (n + 1) + 1))
      (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦ (1 : ℝ))
      1 (fun _ ↦ 2 - 4 * ((n + 1 : ℕ) : ℝ) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) ∧
      IsShrinking 1 := by
  rw [isConformalGradientRicciSoliton_iff_isConformalRicciSoliton contMDiff_const, mgradient_const]
  exact ⟨sphere_const_soliton_zero (n + 1) 1 _ (by ring), (isShrinking_iff 1).mpr one_pos⟩

/-- On `S^{2(n+1)+1}`, the non-constant height potential `f(q) = ⟪e₀, q⟫` solves the steady
conformal gradient Ricci soliton equation with `λ = 0` and non-constant conformal pressure
`p(q) = 2 f(q) - 4(n + 1) - 2 / (2(n + 1) + 1)`. -/
theorem isConformalGradientRicciSoliton_height_stdSphereSasakianStructure (n : ℕ) :
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ :=
      fun q ↦ inner ℝ (EuclideanSpace.single 0 1) (q : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2)))
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ :=
      fun q ↦ 2 * f q - 4 * ((n + 1 : ℕ) : ℝ) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
    IsConformalGradientRicciSoliton (𝓡 (2 * (n + 1) + 1)) f 0 p ∧
      ∃ q₁ q₂, f q₁ ≠ f q₂ := by
  intro f p
  refine ⟨isConformalGradientRicciSoliton_iff.mpr
      ⟨?_, fun q u v ↦ ?_⟩,
    ⟨EuclideanSpace.single 0 1, by simp⟩, ⟨-EuclideanSpace.single 0 1, by simp⟩,
    by simp [f]; norm_num⟩
  · exact (innerSL ℝ (EuclideanSpace.single 0 1)).contDiff.contMDiff.comp
      (contMDiff_coe_sphere.of_le le_top)
  · dsimp only [f, p]
    rw [TauCeti.Manifold.hessian_inner_coe_sphere, TauCeti.ricciTensor_sphere,
      finrank_euclideanSpace_fin]
    push_cast
    ring

end OddSphereWitnesses

/-! ### 2. Joint Intended-Domain Instantiations of Section 3 Results on `S^{2(n+1)+1}` -/

section MainResultsSphereWitnesses

/-- Canonical basepoint `(1, 0, ..., 0) ∈ S^{2n+1}` for any `n : ℕ`. -/
def stdSphereBasepoint (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private theorem preconnectedSpace_sphere_succ (n : ℕ) :
    PreconnectedSpace
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1) := by
  rw [← isPreconnected_iff_preconnectedSpace]
  refine isPreconnected_sphere ?_ 0 1
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < 2 * (n + 1) + 2)

/-- Instantiation of `theorem_3_1` on `S^{2(n+1)+1}` (`n : ℕ`, `n + 1 ≥ 1`) with `f₁ = 1 ≠ 0 = f₃`,
`h = 0`, `V = 0`, `λ = 0`, and `p = -4(n + 1) - 2 / (2(n + 1) + 1)`. -/
theorem witness_theorem_3_1_stdSphere (n : ℕ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 :=
      stdSphereBasepoint (n + 1)) :
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ :=
      fun _ ↦ -4 * ((n + 1 : ℕ) : ℝ) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
    (IsShrinking (0 : ℝ) ↔
        4 * ((n + 1 : ℕ) : ℝ) * (0 - 1) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1) < p q) ∧
      (IsSteady (0 : ℝ) ↔
        p q = 4 * ((n + 1 : ℕ) : ℝ) * (0 - 1) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) ∧
      (IsExpanding (0 : ℝ) ↔
        p q < 4 * ((n + 1 : ℕ) : ℝ) * (0 - 1) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) := by
  exact theorem_3_1
    (isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1))
    finrank_euclideanSpace_fin
    (isConformalRicciSoliton_zero_stdSphereSasakianStructure (n + 1)).1
    (hasReebDerivativeFormula_stdSphereSasakianStructure (n + 1))
    q
    (by
      have h0 : (fun z ↦ (stdSphereSasakianStructure (n + 1)).η z
          ((0 : Π w, TangentSpace (𝓡 (2 * (n + 1) + 1)) w) z)) = fun _ ↦ 0 :=
        funext fun z ↦ by simp
      rw [h0, mvfderiv_const, zero_apply])

/-- Instantiation of `theorem_3_2` on the Ricci-semisymmetric sphere `S^{2(n+1)+1}` (`n : ℕ`,
`f₁ = 1 ≠ 0 = f₃`, `f₄ = f₆ = 0`), witnessing that `S^{2(n+1)+1}` is Einstein with Ricci tensor
`2(n + 1) g` and `V = 0` is conformal Killing. -/
theorem witness_theorem_3_2_stdSphere (n : ℕ) :
    (∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)
      (u v : TangentSpace (𝓡 (2 * (n + 1) + 1)) x),
      (leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).ricciTensor x u v =
        (2 * ((n + 1 : ℕ) : ℝ) * ((1 : ℝ) - 0)) * inner ℝ u v) ∧
      (leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).IsEinstein ∧
      TauCeti.Manifold.IsConformalKillingField (𝓡 (2 * (n + 1) + 1))
        (0 : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1,
          TangentSpace (𝓡 (2 * (n + 1) + 1)) q) :=
  theorem_3_2
    (isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1))
    (finrank_euclideanSpace_fin (n := 2 * (n + 1) + 1))
    (TauCeti.isRicciPseudosymmetric_sphere
      (E := EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) (n := 2 * (n + 1) + 1) 0)
    (isConformalRicciSoliton_zero_stdSphereSasakianStructure (n + 1)).1
    (fun _ ↦ rfl)
    (fun _ ↦ one_ne_zero)

/-- Instantiation of `theorem_3_3` on the preconnected contact metric sphere `S^{2(n+1)+1}`
(`n : ℕ`, `n + 1 ≥ 1`, `f₁ = 1 ≠ 0 = f₃`) with `b = 0` (`V = 0 • ξ`), witnessing constant `b`,
the Einstein property, and scalar curvature `2(n + 1)(2(n + 1) + 1)`. -/
theorem witness_theorem_3_3_stdSphere (n : ℕ) :
    (∀ _ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1, (0 : ℝ) = 0) ∧
      (leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).IsEinstein ∧
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1,
        (leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).scalarCurvature x =
          2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1) * ((1 : ℝ) - 0)) := by
  let _ := preconnectedSpace_sphere_succ n
  have hgm := isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1)
  have hr := hasReebDerivativeFormula_stdSphereSasakianStructure (n + 1)
  have hsol : IsConformalRicciSoliton (𝓡 (2 * (n + 1) + 1))
      ((fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦ (0 : ℝ)) •
        (stdSphereSasakianStructure (n + 1)).ξ)
      0 (fun _ ↦ -4 * ((n + 1 : ℕ) : ℝ) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) := by
    have hzero :
        ((fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦ (0 : ℝ)) •
          (stdSphereSasakianStructure (n + 1)).ξ) = 0 := by
      funext q
      simp
    rw [hzero]
    exact (isConformalRicciSoliton_zero_stdSphereSasakianStructure (n + 1)).1
  exact theorem_3_3 hgm finrank_euclideanSpace_fin hr
    (fun _ ↦ hr.exists_extDerivEta_ne_zero_of_ne hgm.isAdaptedPhiTensor
      finrank_euclideanSpace_fin (Nat.succ_pos n) (one_ne_zero (α := ℝ)))
    hsol

/-- Instantiation of `lemma_3_4_general` on `S^{2(n+1)+1}` (`n : ℕ`) along `X = Y = ξ` for the
steady conformal gradient Ricci soliton `(f = 0, λ = 0, p = -4(n + 1) - 2 / (2(n + 1) + 1))`. -/
theorem witness_lemma_3_4_general_stdSphere (n : ℕ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 :=
      stdSphereBasepoint (n + 1)) :
    let S := stdSphereSasakianStructure (n + 1)
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ :=
      fun _ ↦ -4 * ((n + 1 : ℕ) : ℝ) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
    (leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).curvatureTensor
        q (S.ξ q) (S.ξ q)
        (TauCeti.Manifold.mgradient (𝓡 (2 * (n + 1) + 1))
          (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦ (0 : ℝ)) q) =
      (1 / 2 : ℝ) •
          (mvfderiv (𝓡 (2 * (n + 1) + 1)) p q (S.ξ q) • S.ξ q -
            mvfderiv (𝓡 (2 * (n + 1) + 1)) p q (S.ξ q) • S.ξ q) +
        (mvfderiv (𝓡 (2 * (n + 1) + 1))
            (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
              2 * ((n + 1 : ℕ) : ℝ) * 1 + 3 * 0 - (0 : ℝ)) q (S.ξ q) • S.ξ q -
          mvfderiv (𝓡 (2 * (n + 1) + 1))
            (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
              2 * ((n + 1 : ℕ) : ℝ) * 1 + 3 * 0 - (0 : ℝ)) q (S.ξ q) • S.ξ q) +
        ((3 * 0 + (2 * ((n + 1 : ℕ) : ℝ) - 1) * 0) * ((0 : ℝ) - 1)) •
          ((2 * inner ℝ (S.φ q (S.ξ q)) (S.ξ q)) • S.ξ q +
            S.η q (S.ξ q) • S.φ q (S.ξ q) - S.η q (S.ξ q) • S.φ q (S.ξ q)) +
        ((3 * 0 + (2 * ((n + 1 : ℕ) : ℝ) - 1) * 0) * ((0 : ℝ) - 0)) •
          (S.η q (S.ξ q) • S.φ q ((0 : TangentSpace (𝓡 (2 * (n + 1) + 1)) q →ₗ[ℝ]
              TangentSpace (𝓡 (2 * (n + 1) + 1)) q) (S.ξ q)) -
            S.η q (S.ξ q) • S.φ q ((0 : TangentSpace (𝓡 (2 * (n + 1) + 1)) q →ₗ[ℝ]
              TangentSpace (𝓡 (2 * (n + 1) + 1)) q) (S.ξ q))) +
        (mvfderiv (𝓡 (2 * (n + 1) + 1))
            (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
              3 * 0 + (2 * ((n + 1 : ℕ) : ℝ) - 1) * (0 : ℝ)) q (S.ξ q) * S.η q (S.ξ q) -
          mvfderiv (𝓡 (2 * (n + 1) + 1))
            (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
              3 * 0 + (2 * ((n + 1 : ℕ) : ℝ) - 1) * (0 : ℝ)) q (S.ξ q) * S.η q (S.ξ q)) •
          S.ξ q +
        ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 0 - (0 : ℝ)) •
          (covDerivH (fun _ ↦ 0) S.ξ S.ξ q - covDerivH (fun _ ↦ 0) S.ξ S.ξ q) +
        (mvfderiv (𝓡 (2 * (n + 1) + 1))
            (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
              (2 * ((n + 1 : ℕ) : ℝ) - 1) * 0 - (0 : ℝ)) q (S.ξ q) •
            (0 : TangentSpace (𝓡 (2 * (n + 1) + 1)) q →ₗ[ℝ]
              TangentSpace (𝓡 (2 * (n + 1) + 1)) q) (S.ξ q) -
          mvfderiv (𝓡 (2 * (n + 1) + 1))
            (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
              (2 * ((n + 1 : ℕ) : ℝ) - 1) * 0 - (0 : ℝ)) q (S.ξ q) •
            (0 : TangentSpace (𝓡 (2 * (n + 1) + 1)) q →ₗ[ℝ]
              TangentSpace (𝓡 (2 * (n + 1) + 1)) q) (S.ξ q)) :=
  lemma_3_4_general
    (isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1))
    finrank_euclideanSpace_fin
    (hasReebDerivativeFormula_stdSphereSasakianStructure (n + 1))
    (isConformalGradientRicciSoliton_zero_stdSphereSasakianStructure (n + 1)).1
    (stdSphereSasakianStructure (n + 1)).contMDiff_ξ
    (stdSphereSasakianStructure (n + 1)).contMDiff_ξ
    q

private abbrev OddSphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1

private abbrev heightPotential (n : ℕ) (q : OddSphere n) : ℝ :=
  inner ℝ (EuclideanSpace.single 0 1) (q : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2)))

private abbrev stdSphereQ2 (n : ℕ) : OddSphere n :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

private theorem inner_e0_e2_sphere (n : ℕ) :
    inner ℝ (EuclideanSpace.single (0 : Fin (2 * (n + 1) + 2)) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin (2 * (n + 1) + 2)) (1 : ℝ)) = 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < 2 * (n + 1) + 2)]

private abbrev stdSphereU0 (n : ℕ) :
    TangentSpace (𝓡 (2 * (n + 1) + 1)) (stdSphereQ2 n) :=
  (TauCeti.sphereTangentEquiv (stdSphereQ2 n)).symm
    ⟨EuclideanSpace.single 0 1,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by rw [real_inner_comm]; exact inner_e0_e2_sphere n)⟩

private abbrev heightHorizField (n : ℕ) (q : OddSphere n) :
    TangentSpace (𝓡 (2 * (n + 1) + 1)) q :=
  -(stdSphereSasakianStructure (n + 1)).φ q
    ((stdSphereSasakianStructure (n + 1)).φ q
      (TauCeti.Manifold.mgradient (𝓡 (2 * (n + 1) + 1)) (heightPotential n) q))

private theorem contMDiff_heightHorizField (n : ℕ) :
    ContMDiff (𝓡 (2 * (n + 1) + 1)) (𝓡 (2 * (n + 1) + 1)).tangent ∞
      (T% (heightHorizField n)) := by
  have hf_ω : ContMDiff (𝓡 (2 * (n + 1) + 1)) 𝓘(ℝ) ω (heightPotential n) :=
    (innerSL ℝ (EuclideanSpace.single 0 1)).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hgrad_diff : ContMDiff (𝓡 (2 * (n + 1) + 1)) (𝓡 (2 * (n + 1) + 1)).tangent ∞
      (T% (TauCeti.Manifold.mgradient (𝓡 (2 * (n + 1) + 1)) (heightPotential n))) :=
    TauCeti.Manifold.contMDiff_mgradient (hf_ω.of_le le_top)
  exact ((stdSphereSasakianStructure (n + 1)).contMDiff_φ_apply
    ((stdSphereSasakianStructure (n + 1)).contMDiff_φ_apply hgrad_diff)).neg_section

private theorem dι_stdSphereU0 (n : ℕ) :
    mvfderiv (𝓡 (2 * (n + 1) + 1))
        ((↑) : OddSphere n → EuclideanSpace ℝ (Fin (2 * (n + 1) + 2)))
        (stdSphereQ2 n) (stdSphereU0 n) =
      EuclideanSpace.single 0 1 := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply]
  exact congrArg Subtype.val ((TauCeti.sphereTangentEquiv (stdSphereQ2 n)).apply_symm_apply _)

private theorem mgradient_heightPotential_stdSphereQ2 (n : ℕ) :
    TauCeti.Manifold.mgradient (𝓡 (2 * (n + 1) + 1)) (heightPotential n) (stdSphereQ2 n) =
      stdSphereU0 n := by
  apply injective_mvfderiv_subtypeVal_sphere (stdSphereQ2 n)
  have hq₀_e0 : inner ℝ (EuclideanSpace.single (0 : Fin (2 * (n + 1) + 2)) (1 : ℝ))
      ((stdSphereQ2 n : OddSphere n) : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) = 0 :=
    inner_e0_e2_sphere n
  rw [TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, dι_stdSphereU0 n, hq₀_e0,
    zero_smul, sub_zero]

private theorem eta_stdSphereU0 (n : ℕ) :
    (stdSphereSasakianStructure (n + 1)).η (stdSphereQ2 n) (stdSphereU0 n) = 0 := by
  have h2val : (2 : Fin (2 * (n + 1) + 2)).1 = 2 := by
    change 2 % (2 * (n + 1) + 2) = 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [TauCeti.Manifold.stdSphereSasakianStructure_def,
    TauCeti.Manifold.sphereSasakianStructure_η_apply, dι_stdSphereU0 n, real_inner_comm]
  change inner ℝ (EuclideanSpace.single (2 : Fin (2 * (n + 1) + 2)) (1 : ℝ))
    (TauCeti.Manifold.standardComplexStructure (n + 1) (EuclideanSpace.single 0 1)) = 0
  rw [EuclideanSpace.inner_single_left, TauCeti.Manifold.standardComplexStructure_apply]
  split_ifs with h
  · have hne : (0 : Fin (2 * (n + 1) + 2)) ≠
        ⟨(2 : Fin (2 * (n + 1) + 2)).1 + 1, by rw [h2val]; omega⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [Fin.val_zero, Fin.val_mk, h2val] at hv
      omega
    rw [PiLp.single_eq_of_ne' 2 hne, neg_zero, mul_zero]
  · exfalso; exact h (by rw [h2val])

private theorem curvatureTensor_stdSphereQ2_ξ_u0 (n : ℕ) :
    (leviCivitaConnection (𝓡 (2 * (n + 1) + 1)) (OddSphere n)).curvatureTensor
        (stdSphereQ2 n) ((stdSphereSasakianStructure (n + 1)).ξ (stdSphereQ2 n))
        (stdSphereU0 n) (stdSphereU0 n) =
      (stdSphereSasakianStructure (n + 1)).ξ (stdSphereQ2 n) := by
  have hunorm : inner ℝ (stdSphereU0 n) (stdSphereU0 n) = 1 := by
    rw [TauCeti.inner_tangentSpace_sphere, dι_stdSphereU0 n, EuclideanSpace.inner_single_left]
    simp
  have hξu : inner ℝ ((stdSphereSasakianStructure (n + 1)).ξ (stdSphereQ2 n))
      (stdSphereU0 n) = 0 := by
    rw [(stdSphereSasakianStructure (n + 1)).inner_ξ_left, eta_stdSphereU0 n]
  rw [TauCeti.curvatureTensor_sphere, hunorm, hξu, one_smul]
  simp only [zero_smul, sub_zero]

/-- Non-trivial, nonzero instantiation of `lemma_3_4_general` on `S^{2(n+1)+1}` (`n : ℕ`) with
non-constant height potential `f(q) = ⟪e₀, q⟫` and non-constant conformal pressure
`p(q) = 2 f(q) - 4(n + 1) - 2 / (2(n + 1) + 1)`, evaluated at `q₀ = e₂` along `X = ξ` and a
smooth horizontal vector field `Y` extending `u₀` (`dι(u₀) = e₀`), witnessing both the
`lemma_3_4_general` curvature identity and `R(ξ, Y)(grad f)(q₀) = ξ(q₀) ≠ 0`. -/
theorem witness_lemma_3_4_general_height_stdSphere (n : ℕ) :
    let S := stdSphereSasakianStructure (n + 1)
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ :=
      fun q ↦ inner ℝ (EuclideanSpace.single 0 1)
        (q : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2)))
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ :=
      fun q ↦ 2 * f q - 4 * ((n + 1 : ℕ) : ℝ) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
    let q₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 :=
      ⟨EuclideanSpace.single 2 1, by simp⟩
    let u₀ : TangentSpace (𝓡 (2 * (n + 1) + 1)) q₀ :=
      (TauCeti.sphereTangentEquiv q₀).symm
        ⟨EuclideanSpace.single 0 1,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
            (by rw [real_inner_comm]; exact inner_e0_e2_sphere n)⟩
    let Y : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1,
        TangentSpace (𝓡 (2 * (n + 1) + 1)) q :=
      fun q ↦ -S.φ q (S.φ q (TauCeti.Manifold.mgradient (𝓡 (2 * (n + 1) + 1)) f q))
    ContMDiff (𝓡 (2 * (n + 1) + 1)) (𝓡 (2 * (n + 1) + 1)).tangent ∞ (T% Y) ∧
      (∀ q, S.η q (Y q) = 0) ∧
      Y q₀ = u₀ ∧
      (leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).curvatureTensor
          q₀ (S.ξ q₀) (Y q₀) (TauCeti.Manifold.mgradient (𝓡 (2 * (n + 1) + 1)) f q₀) =
        (1 / 2 : ℝ) •
            (mvfderiv (𝓡 (2 * (n + 1) + 1)) p q₀ (Y q₀) • S.ξ q₀ -
              mvfderiv (𝓡 (2 * (n + 1) + 1)) p q₀ (S.ξ q₀) • Y q₀) +
          (mvfderiv (𝓡 (2 * (n + 1) + 1))
              (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
                2 * ((n + 1 : ℕ) : ℝ) * 1 + 3 * 0 - (0 : ℝ)) q₀ (Y q₀) • S.ξ q₀ -
            mvfderiv (𝓡 (2 * (n + 1) + 1))
              (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
                2 * ((n + 1 : ℕ) : ℝ) * 1 + 3 * 0 - (0 : ℝ)) q₀ (S.ξ q₀) • Y q₀) +
          ((3 * 0 + (2 * ((n + 1 : ℕ) : ℝ) - 1) * 0) * ((0 : ℝ) - 1)) •
            ((2 * inner ℝ (S.φ q₀ (S.ξ q₀)) (Y q₀)) • S.ξ q₀ +
              S.η q₀ (Y q₀) • S.φ q₀ (S.ξ q₀) - S.η q₀ (S.ξ q₀) • S.φ q₀ (Y q₀)) +
          ((3 * 0 + (2 * ((n + 1 : ℕ) : ℝ) - 1) * 0) * ((0 : ℝ) - 0)) •
            (S.η q₀ (Y q₀) • S.φ q₀ ((0 : TangentSpace (𝓡 (2 * (n + 1) + 1)) q₀ →ₗ[ℝ]
                TangentSpace (𝓡 (2 * (n + 1) + 1)) q₀) (S.ξ q₀)) -
              S.η q₀ (S.ξ q₀) • S.φ q₀ ((0 : TangentSpace (𝓡 (2 * (n + 1) + 1)) q₀ →ₗ[ℝ]
                TangentSpace (𝓡 (2 * (n + 1) + 1)) q₀) (Y q₀))) +
          (mvfderiv (𝓡 (2 * (n + 1) + 1))
              (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
                3 * 0 + (2 * ((n + 1 : ℕ) : ℝ) - 1) * (0 : ℝ)) q₀ (S.ξ q₀) * S.η q₀ (Y q₀) -
            mvfderiv (𝓡 (2 * (n + 1) + 1))
              (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
                3 * 0 + (2 * ((n + 1 : ℕ) : ℝ) - 1) * (0 : ℝ)) q₀ (Y q₀) * S.η q₀ (S.ξ q₀)) •
            S.ξ q₀ +
          ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 0 - (0 : ℝ)) •
            (covDerivH (fun _ ↦ 0) Y S.ξ q₀ - covDerivH (fun _ ↦ 0) S.ξ Y q₀) +
          (mvfderiv (𝓡 (2 * (n + 1) + 1))
              (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
                (2 * ((n + 1 : ℕ) : ℝ) - 1) * 0 - (0 : ℝ)) q₀ (Y q₀) •
              (0 : TangentSpace (𝓡 (2 * (n + 1) + 1)) q₀ →ₗ[ℝ]
                TangentSpace (𝓡 (2 * (n + 1) + 1)) q₀) (S.ξ q₀) -
            mvfderiv (𝓡 (2 * (n + 1) + 1))
              (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
                (2 * ((n + 1 : ℕ) : ℝ) - 1) * 0 - (0 : ℝ)) q₀ (S.ξ q₀) •
              (0 : TangentSpace (𝓡 (2 * (n + 1) + 1)) q₀ →ₗ[ℝ]
                TangentSpace (𝓡 (2 * (n + 1) + 1)) q₀) (Y q₀)) ∧
      (leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).curvatureTensor
          q₀ (S.ξ q₀) (Y q₀) (TauCeti.Manifold.mgradient (𝓡 (2 * (n + 1) + 1)) f q₀) =
        S.ξ q₀ ∧
      (leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).curvatureTensor
          q₀ (S.ξ q₀) (Y q₀) (TauCeti.Manifold.mgradient (𝓡 (2 * (n + 1) + 1)) f q₀) ≠ 0 := by
  intro S f p q₀ u₀ Y
  have hY : ContMDiff (𝓡 (2 * (n + 1) + 1)) (𝓡 (2 * (n + 1) + 1)).tangent ∞ (T% Y) :=
    contMDiff_heightHorizField n
  have hYq₀ : Y q₀ = u₀ := by
    dsimp only [Y]
    rw [mgradient_heightPotential_stdSphereQ2 n, S.φ_apply_φ, eta_stdSphereU0 n,
      zero_smul, add_zero, neg_neg]
  refine ⟨hY, fun q ↦ by dsimp only [Y]; rw [map_neg, S.η_φ, neg_zero], hYq₀,
    lemma_3_4_general (isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1))
      finrank_euclideanSpace_fin (hasReebDerivativeFormula_stdSphereSasakianStructure (n + 1))
      (isConformalGradientRicciSoliton_height_stdSphereSasakianStructure n).1
      S.contMDiff_ξ hY q₀, ?_, ?_⟩
  · rw [hYq₀, mgradient_heightPotential_stdSphereQ2 n]
    exact curvatureTensor_stdSphereQ2_ξ_u0 n
  · rw [hYq₀, mgradient_heightPotential_stdSphereQ2 n, curvatureTensor_stdSphereQ2_ξ_u0 n]
    intro h0
    have h1 := S.η_ξ q₀
    rw [h0, map_zero] at h1
    exact one_ne_zero h1.symm

private theorem stdSphere_const_pressure_ξ (n : ℕ) (c : ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)
    (u : TangentSpace (𝓡 (2 * (n + 1) + 1)) z) :
    mvfderiv (𝓡 (2 * (n + 1) + 1)) (fun _ ↦ c) z u =
      mvfderiv (𝓡 (2 * (n + 1) + 1)) (fun _ ↦ c) z
          ((stdSphereSasakianStructure (n + 1)).ξ z) *
        (stdSphereSasakianStructure (n + 1)).η z u := by
  simp only [mvfderiv_const, zero_apply, zero_mul]

/-- Instantiation of `theorem_3_5` on `S^{2(n+1)+1}` (`n : ℕ`, `n + 1 ≥ 1`, `f₁ = 1 ≠ 0 = f₃`,
`h = 0`, constant pressure `p = -4(n + 1) - 2 / (2(n + 1) + 1)`), witnessing constancy of the
soliton potential `f = 0`. -/
theorem witness_theorem_3_5_stdSphere (n : ℕ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1) :
    (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦ (0 : ℝ)) x =
      (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦ (0 : ℝ)) y := by
  let _ := preconnectedSpace_sphere_succ n
  exact theorem_3_5
    (isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1))
    finrank_euclideanSpace_fin
    (Nat.succ_pos n)
    (hasReebDerivativeFormula_stdSphereSasakianStructure (n + 1))
    (isConformalGradientRicciSoliton_zero_stdSphereSasakianStructure (n + 1)).1
    (fun _ _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ one_ne_zero)
    (stdSphere_const_pressure_ξ n _)
    x y

/-- Instantiation of `theorem_3_6` on `S^{2(n+1)+1}` (`n : ℕ`, `n + 1 ≥ 1`, `f₁ = 1 ≠ 0 = f₃`,
`f₂ = 0`), witnessing the repaired threshold `2 f₃ - 6 f₂ - 4(n + 1) f₁ - 2 / (2(n + 1) + 1)`
for the steady conformal gradient Ricci soliton `(f = 0, λ = 0, p =
  -4(n + 1) - 2 / (2(n + 1) + 1))`. -/
theorem witness_theorem_3_6_stdSphere (n : ℕ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 :=
      stdSphereBasepoint (n + 1)) :
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ :=
      fun _ ↦ -4 * ((n + 1 : ℕ) : ℝ) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
    (IsShrinking (0 : ℝ) ↔
        2 * (0 : ℝ) - 6 * 0 - 4 * ((n + 1 : ℕ) : ℝ) * 1 -
          2 / (2 * ((n + 1 : ℕ) : ℝ) + 1) < p q) ∧
      (IsSteady (0 : ℝ) ↔
        p q = 2 * (0 : ℝ) - 6 * 0 - 4 * ((n + 1 : ℕ) : ℝ) * 1 -
          2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) ∧
      (IsExpanding (0 : ℝ) ↔
        p q < 2 * (0 : ℝ) - 6 * 0 - 4 * ((n + 1 : ℕ) : ℝ) * 1 -
          2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) :=
  theorem_3_6
    (isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1))
    finrank_euclideanSpace_fin
    (Nat.succ_pos n)
    (hasReebDerivativeFormula_stdSphereSasakianStructure (n + 1))
    (isConformalGradientRicciSoliton_zero_stdSphereSasakianStructure (n + 1)).1
    (fun _ _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ one_ne_zero)
    (stdSphere_const_pressure_ξ n _)
    q

/-- Joint intended-domain witness on `S^{2(n+1)+1}` (`n : ℕ`, `n + 1 ≥ 1`): all geometric and
analytic hypotheses of Theorems 3.1–3.6 (`IsGeneralizedKappaMuSpaceForm`,
`HasReebDerivativeFormula`, `IsSasakian`, `IsContactMetric`, `IsRicciPseudosymmetric 0`,
`PreconnectedSpace`, `IsConformalRicciSoliton`, `IsConformalGradientRicciSoliton`, `1 ≤ n + 1`,
and `f₁ = 1 ≠ 0 = f₃`) hold simultaneously on a single manifold. -/
theorem joint_domain_witness_stdSphere (n : ℕ) :
    let S := stdSphereSasakianStructure (n + 1)
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ :=
      fun _ ↦ -4 * ((n + 1 : ℕ) : ℝ) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
    IsGeneralizedKappaMuSpaceForm S
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      HasReebDerivativeFormula S
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      S.IsSasakian ∧
      S.IsContactMetric ∧
      (leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).IsRicciPseudosymmetric
        0 ∧
      PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1) ∧
      IsConformalRicciSoliton (𝓡 (2 * (n + 1) + 1))
        (0 : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1,
          TangentSpace (𝓡 (2 * (n + 1) + 1)) q) 0 p ∧
      IsConformalGradientRicciSoliton (𝓡 (2 * (n + 1) + 1))
        (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦ (0 : ℝ)) 0 p ∧
      1 ≤ n + 1 ∧
      ((1 : ℝ) ≠ 0) :=
  ⟨isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1),
    hasReebDerivativeFormula_stdSphereSasakianStructure (n + 1),
    TauCeti.Manifold.isSasakian_stdSphereSasakianStructure (n + 1),
    TauCeti.Manifold.isContactMetric_stdSphereSasakianStructure (n + 1),
    TauCeti.isRicciPseudosymmetric_sphere
      (E := EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) (n := 2 * (n + 1) + 1) 0,
    preconnectedSpace_sphere_succ n,
    (isConformalRicciSoliton_zero_stdSphereSasakianStructure (n + 1)).1,
    (isConformalGradientRicciSoliton_zero_stdSphereSasakianStructure (n + 1)).1,
    Nat.succ_pos n,
    one_ne_zero⟩

/-- Nonzero instantiation of `theorem_3_1` on `S^{2(n+1)+1}` (`n : ℕ`, `n + 1 ≥ 1`) with
`f₁ = 1 ≠ 0 = f₃`, `h = 0`, `V = 1 • ξ = ξ`, `λ = 1` (`IsShrinking 1`), and
`p = 2 - 4(n + 1) - 2 / (2(n + 1) + 1)`. -/
theorem witness_theorem_3_1_nonzero_stdSphere (n : ℕ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 :=
      stdSphereBasepoint (n + 1)) :
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ :=
      fun _ ↦ 2 - 4 * ((n + 1 : ℕ) : ℝ) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
    (IsShrinking (1 : ℝ) ↔
        4 * ((n + 1 : ℕ) : ℝ) * (0 - 1) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1) < p q) ∧
      (IsSteady (1 : ℝ) ↔
        p q = 4 * ((n + 1 : ℕ) : ℝ) * (0 - 1) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) ∧
      (IsExpanding (1 : ℝ) ↔
        p q < 4 * ((n + 1 : ℕ) : ℝ) * (0 - 1) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) := by
  exact theorem_3_1
    (isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1))
    finrank_euclideanSpace_fin
    (isConformalRicciSoliton_ξ_stdSphereSasakianStructure n).1
    (hasReebDerivativeFormula_stdSphereSasakianStructure (n + 1))
    q
    (by
      have h1 :
          (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
            (stdSphereSasakianStructure (n + 1)).η z
              (((fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦
                (1 : ℝ)) • (stdSphereSasakianStructure (n + 1)).ξ) z)) =
            fun _ ↦ 1 :=
        funext fun z ↦ by simp
      rw [h1, mvfderiv_const, zero_apply])

/-- Nonzero instantiation of `theorem_3_3` on the preconnected generalized `(κ, μ)`-space form
`S^{2(n+1)+1}` (`n : ℕ`, `n + 1 ≥ 1`, `f₁ = 1 ≠ 0 = f₃`) with `b = 1 ≠ 0` (`V = 1 • ξ = ξ`),
`λ = 1`, and `p = 2 - 4(n + 1) - 2 / (2(n + 1) + 1)`, witnessing constant `b`, the Einstein
property, and scalar curvature `2(n + 1)(2(n + 1) + 1)`. -/
theorem witness_theorem_3_3_nonzero_stdSphere (n : ℕ) :
    (∀ _ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1, (1 : ℝ) = 1) ∧
      (leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).IsEinstein ∧
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1,
        (leviCivitaConnection (𝓡 (2 * (n + 1) + 1))
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1)).scalarCurvature x =
          2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1) * ((1 : ℝ) - 0)) := by
  let _ := preconnectedSpace_sphere_succ n
  have hgm := isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1)
  have hr := hasReebDerivativeFormula_stdSphereSasakianStructure (n + 1)
  exact theorem_3_3 hgm finrank_euclideanSpace_fin hr
    (fun _ ↦ hr.exists_extDerivEta_ne_zero_of_ne hgm.isAdaptedPhiTensor
      finrank_euclideanSpace_fin (Nat.succ_pos n) (one_ne_zero (α := ℝ)))
    (isConformalRicciSoliton_ξ_stdSphereSasakianStructure n).1

/-- Nonzero instantiation of `theorem_3_5` on `S^{2(n+1)+1}` (`n : ℕ`, `n + 1 ≥ 1`,
`f₁ = 1 ≠ 0 = f₃`, `h = 0`, constant pressure `p = 2 - 4(n + 1) - 2 / (2(n + 1) + 1)`, `λ = 1`),
witnessing constancy of the nonzero soliton potential `f = 1`. -/
theorem witness_theorem_3_5_nonzero_stdSphere (n : ℕ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1) :
    (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦ (1 : ℝ)) x =
      (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 ↦ (1 : ℝ)) y := by
  let _ := preconnectedSpace_sphere_succ n
  exact theorem_3_5
    (isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1))
    finrank_euclideanSpace_fin
    (Nat.succ_pos n)
    (hasReebDerivativeFormula_stdSphereSasakianStructure (n + 1))
    (isConformalGradientRicciSoliton_one_stdSphereSasakianStructure n).1
    (fun _ _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ one_ne_zero)
    (stdSphere_const_pressure_ξ n _)
    x y

/-- Nonzero instantiation of `theorem_3_6` on `S^{2(n+1)+1}` (`n : ℕ`, `n + 1 ≥ 1`,
`f₁ = 1 ≠ 0 = f₃`, `f₂ = 0`), witnessing the repaired threshold
`2 f₃ - 6 f₂ - 4(n + 1) f₁ - 2 / (2(n + 1) + 1)` for the shrinking conformal gradient Ricci
soliton `(f = 1, λ = 1, p = 2 - 4(n + 1) - 2 / (2(n + 1) + 1))`. -/
theorem witness_theorem_3_6_nonzero_stdSphere (n : ℕ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 :=
      stdSphereBasepoint (n + 1)) :
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 2))) 1 → ℝ :=
      fun _ ↦ 2 - 4 * ((n + 1 : ℕ) : ℝ) - 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
    (IsShrinking (1 : ℝ) ↔
        2 * (0 : ℝ) - 6 * 0 - 4 * ((n + 1 : ℕ) : ℝ) * 1 -
          2 / (2 * ((n + 1 : ℕ) : ℝ) + 1) < p q) ∧
      (IsSteady (1 : ℝ) ↔
        p q = 2 * (0 : ℝ) - 6 * 0 - 4 * ((n + 1 : ℕ) : ℝ) * 1 -
          2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) ∧
      (IsExpanding (1 : ℝ) ↔
        p q < 2 * (0 : ℝ) - 6 * 0 - 4 * ((n + 1 : ℕ) : ℝ) * 1 -
          2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) :=
  theorem_3_6
    (isGeneralizedKappaMuSpaceForm_stdSphereSasakianStructure (n + 1))
    finrank_euclideanSpace_fin
    (Nat.succ_pos n)
    (hasReebDerivativeFormula_stdSphereSasakianStructure (n + 1))
    (isConformalGradientRicciSoliton_one_stdSphereSasakianStructure n).1
    (fun _ _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ one_ne_zero)
    (stdSphere_const_pressure_ξ n _)
    q

end MainResultsSphereWitnesses

end Papers.arxiv_2303_10159

end
