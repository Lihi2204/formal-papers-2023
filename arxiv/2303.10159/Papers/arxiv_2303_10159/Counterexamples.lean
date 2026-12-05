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
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.CrossProduct
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Source-Discrepancy Counterexamples on `S³` and `ℝ × S²`

Explicit counterexamples supporting `## Formalization Notes` in `Papers/arxiv_2303_10159/README.md`
under standard Lean axioms (see `CounterexamplesExtra.lean` for Theorems 3.3, 3.5, 3.6, and the
`(1.2)`/`(2.5)`–`(2.7)`/`Lemma 3.4` discrepancies):

1. **Counterexample 1 (Theorem 3.1, `solitons.tex:245–283`) on `S³`**:
   - `counterexample_theorem_3_1_soliton` and `counterexample_theorem_3_1_violates`: non-Killing
     gradient field `V = grad f` (`f(q) = ⟪e₀, q⟫`) solves `(1.1)` with `λ = 0` and nonconstant
     pressure `p(q) = 2 f(q) - 14 / 3`, refuting `p = -14 / 3` when `ξ(η(V)) ≠ 0`.
   - `counterexample_theorem_3_1_refutes_inequalities`: at `+e₀` (`p = -8 / 3 > -14 / 3`),
     `¬ IsExpanding 0`; at `-e₀` (`p = -20 / 3 < -14 / 3`), `¬ IsShrinking 0`.
   - `counterexample_theorem_3_1_shrinking_reversed`: `(V = 0, λ = 1, p = -8 / 3)` solves `(1.1)`
     and satisfies `ξ(η(V)) = 0` and `IsShrinking 1`, while `-14 / 3 < -8 / 3`.
   - `counterexample_theorem_3_1_standing`: bundles all standing hypotheses on `S³` alongside
     both Theorem 3.1 counterexamples.
2. **Counterexample 2 (Theorem 3.2, `solitons.tex:284–337`) on `ℝ × S²`**:
   - `preconnectedSpace_realProdSphere2`, `counterexample_theorem_3_2_spaceForm`,
     `counterexample_theorem_3_2_ricciSemiSymmetric`, `counterexample_theorem_3_2_soliton`,
     `counterexample_theorem_3_2_not_einstein_and_not_conformalKilling`: `ℝ × S²` (`f₁ = f₃ = 1`,
     `h = 0`) is preconnected and Ricci-semisymmetric (`R · Ric = 0`) and admits
     `V = grad ((1/2) t²)` (`λ = 1`, `p = -2 / 3`), yet is not Einstein and `V` is not conformal
     Killing.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Metric TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2303_10159

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Counterexample 1: Theorem 3.1 Discrepancy (`solitons.tex:245–283`) on `S³` -/

section CounterexampleTheorem31

/-- Unit `3`-sphere `S³ ⊂ ℝ⁴`. -/
abbrev Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- First standard unit vector `e₀ ∈ ℝ⁴`. -/
@[expose] def e0S3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1

/-- Definitional unfolding of `e0S3`. -/
theorem e0S3_def : e0S3 = EuclideanSpace.single 0 1 := rfl

/-- Coordinate height function `f(q) = ⟪e₀, q⟫` on the unit `3`-sphere `S³`. -/
def theorem31CounterexamplePotential (q : Sphere3) : ℝ :=
  inner ℝ e0S3 (q : EuclideanSpace ℝ (Fin 4))

/-- Definitional unfolding of `theorem31CounterexamplePotential`. -/
theorem theorem31CounterexamplePotential_def (q : Sphere3) :
    theorem31CounterexamplePotential q = inner ℝ e0S3 (q : EuclideanSpace ℝ (Fin 4)) := by
  dsimp only [theorem31CounterexamplePotential]

/-- Smoothness of the coordinate height function `theorem31CounterexamplePotential` on `S³`. -/
theorem contMDiff_theorem31CounterexamplePotential :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ theorem31CounterexamplePotential :=
  (innerSL ℝ e0S3).contDiff.contMDiff.comp (contMDiff_coe_sphere.of_le le_top)

/-- Non-Killing gradient potential field `V = grad f` on `S³` for Theorem 3.1 counterexample. -/
def theorem31CounterexampleField : Π q : Sphere3, TangentSpace (𝓡 3) q :=
  mgradient (𝓡 3) theorem31CounterexamplePotential

/-- Definitional unfolding of `theorem31CounterexampleField`. -/
theorem theorem31CounterexampleField_def :
    theorem31CounterexampleField = mgradient (𝓡 3) theorem31CounterexamplePotential := by
  dsimp only [theorem31CounterexampleField]

/-- Nonconstant conformal pressure `p(q) = 2 f(q) - 14 / 3` on `S³`. -/
def theorem31CounterexamplePressure (q : Sphere3) : ℝ :=
  2 * theorem31CounterexamplePotential q - 14 / 3

/-- Definitional unfolding of `theorem31CounterexamplePressure`. -/
theorem theorem31CounterexamplePressure_def (q : Sphere3) :
    theorem31CounterexamplePressure q = 2 * theorem31CounterexamplePotential q - 14 / 3 := by
  dsimp only [theorem31CounterexamplePressure]

/-- On `S³` (`n = 1`, `stdSphereSasakianStructure 1` with `f₁ = 1`, `f₂ = ⋯ = f₆ = 0`), the
non-Killing gradient field `V = grad f` solves the steady conformal Ricci soliton equation `(1.1)`
with `λ = 0` and nonconstant conformal pressure `p(q) = 2 f(q) - 14 / 3`. -/
theorem counterexample_theorem_3_1_soliton :
    IsConformalRicciSoliton (𝓡 3) theorem31CounterexampleField 0
      theorem31CounterexamplePressure ∧ IsSteady 0 := by
  have hf := contMDiff_theorem31CounterexamplePotential
  rw [isConformalRicciSoliton_iff, isSteady_iff]
  refine ⟨⟨contMDiff_mgradient hf, fun q u v ↦ ?_⟩, rfl⟩
  rw [theorem31CounterexampleField, lieDerivMetric_mgradient_eq_two_mul_hessian hf q u v]
  change 2 * hessian (𝓡 3) (fun q : Sphere3 ↦ inner ℝ e0S3 (q : EuclideanSpace ℝ (Fin 4))) q u v +
      2 * (((leviCivitaConnection (𝓡 3) Sphere3).ricciTensor q) u) v = _
  rw [hessian_inner_coe_sphere e0S3 q u v, TauCeti.ricciTensor_sphere q u v,
    finrank_euclideanSpace_fin]
  dsimp only [theorem31CounterexamplePressure, theorem31CounterexamplePotential]
  push_cast; ring

/-- At the north pole `q₀ = e₀ ∈ S³`, the conformal pressure `p(q₀) = -8 / 3` differs from the
value `2λ + 4n(f₃ - f₁) - 2 / (2n + 1) = -14 / 3` asserted by Theorem 3.1 of Lone–Wani. -/
theorem counterexample_theorem_3_1_violates :
    ∃ q : Sphere3, theorem31CounterexamplePressure q ≠
      4 * (1 : ℝ) * (0 - 1) - 2 / (2 * (1 : ℝ) + 1) := by
  have he0 : e0S3 ∈ Sphere3 := by simp [Sphere3, e0S3]
  refine ⟨⟨e0S3, he0⟩, ?_⟩
  have hf0 : theorem31CounterexamplePotential ⟨e0S3, he0⟩ = 1 := by
    simp [theorem31CounterexamplePotential, e0S3]
  rw [theorem31CounterexamplePressure, hf0]; norm_num

/-- At `+e₀ ∈ S³` (`p = -8 / 3 > -14 / 3`), `λ = 0` is not expanding, and at `-e₀ ∈ S³`
(`p = -20 / 3 < -14 / 3`), `λ = 0` is not shrinking, refuting the inequality directions in
Theorem 3.1 (`solitons.tex:245–252`). -/
theorem counterexample_theorem_3_1_refutes_inequalities :
    (∃ q : Sphere3,
      4 * (1 : ℝ) * (0 - 1) - 2 / (2 * (1 : ℝ) + 1) < theorem31CounterexamplePressure q ∧
        ¬ IsExpanding 0) ∧
      (∃ q : Sphere3,
        theorem31CounterexamplePressure q < 4 * (1 : ℝ) * (0 - 1) - 2 / (2 * (1 : ℝ) + 1) ∧
          ¬ IsShrinking 0) := by
  have he0 : e0S3 ∈ Sphere3 := by simp [Sphere3, e0S3]
  have hne0 : -e0S3 ∈ Sphere3 := by simp [Sphere3, e0S3]
  refine ⟨⟨⟨e0S3, he0⟩, ?_, by simp only [isExpanding_iff]; norm_num⟩,
    ⟨⟨-e0S3, hne0⟩, ?_, by simp only [isShrinking_iff]; norm_num⟩⟩
  · have hf0 : theorem31CounterexamplePotential ⟨e0S3, he0⟩ = 1 := by
      simp [theorem31CounterexamplePotential, e0S3]
    rw [theorem31CounterexamplePressure, hf0]; norm_num
  · have hf0 : theorem31CounterexamplePotential ⟨-e0S3, hne0⟩ = -1 := by
      simp [theorem31CounterexamplePotential, e0S3]
    rw [theorem31CounterexamplePressure, hf0]; norm_num

/-- On `S³`, `(V = 0, λ = 1, p = -8 / 3)` solves `(1.1)` and satisfies `ξ(η(V)) = 0` and
`IsShrinking 1`, while `4 * 1 * (0 - 1) - 2 / 3 < -8 / 3`, refuting the claimed shrinking
inequality even when `ξ(η(V)) = 0` holds. -/
theorem counterexample_theorem_3_1_shrinking_reversed :
    IsConformalRicciSoliton (𝓡 3)
        (0 : Π q : Sphere3, TangentSpace (𝓡 3) q) 1 (fun _ ↦ -8 / 3) ∧
      (∀ q : Sphere3,
        mvfderiv (𝓡 3)
          (fun y ↦ (stdSphereSasakianStructure 1).η y (0 : TangentSpace (𝓡 3) y))
          q ((stdSphereSasakianStructure 1).ξ q) = 0) ∧
      IsShrinking 1 ∧
      (4 * (1 : ℝ) * (0 - 1) - 2 / 3 < (-8 / 3 : ℝ)) := by
  rw [isConformalRicciSoliton_iff]
  refine ⟨⟨?_, fun q u v ↦ ?_⟩, fun q ↦ ?_,
    by simp only [isShrinking_iff]; norm_num, by norm_num⟩
  · simpa using contMDiff_tangentBundle_mk_zero (I := 𝓡 3) (n := ∞)
      (contMDiff_id (I := 𝓡 3) (M := Sphere3))
  · rw [lieDerivMetric_zero]
    change 0 + 2 * (((leviCivitaConnection (𝓡 3) Sphere3).ricciTensor q) u) v = _
    rw [zero_add, TauCeti.ricciTensor_sphere, finrank_euclideanSpace_fin]; push_cast; ring
  · simp only [map_zero]; rw [mvfderiv_const, zero_apply]

/-- Combined standing-hypotheses Theorem 3.1 counterexample on `S³` (`n = 1`):
`stdSphereSasakianStructure 1` satisfies all generalized `(κ, μ)`-space form standing hypotheses
(`IsGeneralizedKappaMuSpaceForm`, `HasReebDerivativeFormula`, `IsContactMetric`, and
`PreconnectedSpace Sphere3`), while both the non-constant-pressure / `ξ(η(V)) ≠ 0` soliton
(`theorem31CounterexampleField`, `λ = 0`) and the `ξ(η(V)) = 0` shrinking-reversed soliton
(`V = 0`, `λ = 1`, `p = -8 / 3`) hold. -/
theorem counterexample_theorem_3_1_standing :
    let S := stdSphereSasakianStructure 1
    (IsGeneralizedKappaMuSpaceForm S (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      HasReebDerivativeFormula S (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      S.IsContactMetric ∧
      PreconnectedSpace Sphere3) ∧
    (IsConformalRicciSoliton (𝓡 3) theorem31CounterexampleField 0
        theorem31CounterexamplePressure ∧
      IsSteady 0 ∧
      (∃ q : Sphere3,
        mvfderiv (𝓡 3) (fun y ↦ S.η y (theorem31CounterexampleField y)) q (S.ξ q) ≠ 0) ∧
      (∃ q₁ q₂ : Sphere3,
        theorem31CounterexamplePressure q₁ ≠ theorem31CounterexamplePressure q₂) ∧
      (∃ q : Sphere3, theorem31CounterexamplePressure q ≠
        4 * (1 : ℝ) * (0 - 1) - 2 / (2 * (1 : ℝ) + 1)) ∧
      ((∃ q : Sphere3,
        4 * (1 : ℝ) * (0 - 1) - 2 / (2 * (1 : ℝ) + 1) < theorem31CounterexamplePressure q ∧
          ¬ IsExpanding 0) ∧
        (∃ q : Sphere3,
          theorem31CounterexamplePressure q < 4 * (1 : ℝ) * (0 - 1) - 2 / (2 * (1 : ℝ) + 1) ∧
            ¬ IsShrinking 0))) ∧
    (IsConformalRicciSoliton (𝓡 3)
        (0 : Π q : Sphere3, TangentSpace (𝓡 3) q) 1 (fun _ ↦ -8 / 3) ∧
      (∀ q : Sphere3,
        mvfderiv (𝓡 3) (fun y ↦ S.η y (0 : TangentSpace (𝓡 3) y)) q (S.ξ q) = 0) ∧
      IsShrinking 1 ∧
      (4 * (1 : ℝ) * (0 - 1) - 2 / 3 < (-8 / 3 : ℝ))) := by
  intro S
  have hgm : IsGeneralizedKappaMuSpaceForm S (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const,
      contMDiff_const, fun _ _ ↦ by
        simpa using contMDiff_tangentBundle_mk_zero (I := 𝓡 3) (n := ∞)
          (contMDiff_id (I := 𝓡 3) (M := Sphere3)),
      ⟨fun _ _ _ ↦ by simp, fun _ ↦ rfl, fun _ _ ↦ by simp⟩, fun q u v w ↦ ?_⟩
    rw [TauCeti.curvatureTensor_sphere, ContactGeometry.curvR1_def]
    simp [one_smul, zero_smul, add_zero]
  have he0 : e0S3 ∈ Sphere3 := by simp [Sphere3, e0S3]
  have hne0 : -e0S3 ∈ Sphere3 := by simp [Sphere3, e0S3]
  have hξneq : ∃ q : Sphere3,
      mvfderiv (𝓡 3) (fun y ↦ S.η y (theorem31CounterexampleField y)) q (S.ξ q) ≠ 0 := by
    refine ⟨⟨e0S3, he0⟩, ?_⟩
    have hηV : (fun y : Sphere3 ↦ S.η y (theorem31CounterexampleField y)) = fun y : Sphere3 ↦
        inner ℝ (standardComplexStructure 1 e0S3) (y : EuclideanSpace ℝ (Fin 4)) := by
      funext y; dsimp only [S]
      rw [stdSphereSasakianStructure_def, sphereSasakianStructure_η_apply,
        theorem31CounterexampleField_def,
        show theorem31CounterexamplePotential =
            fun q : Sphere3 ↦ inner ℝ e0S3 (q : EuclideanSpace ℝ (Fin 4)) from
          funext theorem31CounterexamplePotential_def,
        TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, map_sub, map_smul,
        inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      have hskew : inner ℝ (standardComplexStructure 1 (y : EuclideanSpace ℝ (Fin 4)))
          (y : EuclideanSpace ℝ (Fin 4)) = 0 := by
        have h := (standardComplexStructure 1).inner_map_map (y : EuclideanSpace ℝ (Fin 4))
          (standardComplexStructure 1 (y : EuclideanSpace ℝ (Fin 4)))
        rw [standardComplexStructure_sq, inner_neg_right] at h
        linarith [real_inner_comm (y : EuclideanSpace ℝ (Fin 4))
          (standardComplexStructure 1 (y : EuclideanSpace ℝ (Fin 4)))]
      rw [hskew, mul_zero, sub_zero]
    rw [hηV]
    have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) ⟨e0S3, he0⟩ :=
      (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
    change mvfderiv (𝓡 3) ((innerSL ℝ (standardComplexStructure 1 e0S3)) ∘ Subtype.val)
        ⟨e0S3, he0⟩ (S.ξ ⟨e0S3, he0⟩) ≠ 0
    rw [(innerSL ℝ (standardComplexStructure 1 e0S3)).mvfderiv_comp_apply hι]
    change inner ℝ (standardComplexStructure 1 e0S3)
        (mvfderiv (𝓡 (2 * 1 + 1)) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) ⟨e0S3, he0⟩
          ((stdSphereSasakianStructure 1).ξ ⟨e0S3, he0⟩)) ≠ 0
    rw [stdSphereSasakianStructure_def, mvfderiv_coe_sphereSasakianStructure_ξ
        (standardComplexStructure 1) (standardComplexStructure_sq 1) ⟨e0S3, he0⟩,
      inner_neg_right, (standardComplexStructure 1).inner_map_map]
    dsimp only; rw [e0S3_def, EuclideanSpace.inner_single_left]; simp
  exact ⟨⟨hgm, fun q u ↦ by dsimp only [S]; rw [covDeriv_ξ_stdSphereSasakianStructure]; simp,
      isContactMetric_stdSphereSasakianStructure 1, Subtype.preconnectedSpace (isPreconnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num))
        0 1)⟩,
    ⟨counterexample_theorem_3_1_soliton.1, counterexample_theorem_3_1_soliton.2, hξneq,
      ⟨⟨e0S3, he0⟩, ⟨-e0S3, hne0⟩, by
        simp [theorem31CounterexamplePressure, theorem31CounterexamplePotential, e0S3]; norm_num⟩,
      counterexample_theorem_3_1_violates, counterexample_theorem_3_1_refutes_inequalities⟩,
    counterexample_theorem_3_1_shrinking_reversed⟩

end CounterexampleTheorem31

/-! ### 2. Counterexample 2: Theorem 3.2 Discrepancy (`solitons.tex:284–337`) on `ℝ × S²` -/

section CounterexampleTheorem32

/-- Euclidean `3`-space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Unit `2`-sphere `S² ⊂ ℝ³`. -/
abbrev Sphere2 := Metric.sphere (0 : E3) 1

/-- Product `3`-manifold `ℝ × S²`. -/
abbrev RealProdSphere2 := ℝ × Sphere2

/-- Product model with corners on `ℝ × S²`. -/
abbrev IRealProdSphere2 := 𝓘(ℝ, ℝ).prod (𝓡 2)

private def cross3 (a b : E3) : E3 := WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

private theorem cross3_apply_0 (a b : E3) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross3, crossProduct]

private theorem cross3_apply_1 (a b : E3) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross3, crossProduct]

private theorem cross3_apply_2 (a b : E3) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross3, crossProduct]

private theorem inner_e3_eq (a b : E3) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, mul_comm]

private theorem inner_cross3_left (a b : E3) : inner ℝ a (cross3 a b) = 0 := by
  rw [inner_e3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring

private theorem cross3_cross3 (a b : E3) :
    cross3 a (cross3 a b) = inner ℝ a b • a - inner ℝ a a • b := by
  ext i
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross3_apply_0, cross3_apply_1,
        cross3_apply_2, inner_e3_eq, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring

private theorem inner_cross3_cross3 (a b c : E3) :
    inner ℝ (cross3 a b) (cross3 a c) =
      inner ℝ a a * inner ℝ b c - inner ℝ a b * inner ℝ a c := by
  simp only [inner_e3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring

private theorem cross3_add_right (a b c : E3) : cross3 a (b + c) = cross3 a b + cross3 a c := by
  ext i
  fin_cases i
  · simp [cross3_apply_0]; ring
  · simp [cross3_apply_1]; ring
  · simp [cross3_apply_2]; ring

private theorem cross3_smul_right (a : E3) (r : ℝ) (b : E3) :
    cross3 a (r • b) = r • cross3 a b := by
  ext i
  fin_cases i
  · simp [cross3_apply_0]; ring
  · simp [cross3_apply_1]; ring
  · simp [cross3_apply_2]; ring

private theorem contDiff_cross3 : ContDiff ℝ ∞ (fun p : E3 × E3 ↦ cross3 p.1 p.2) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.2 fun i ↦ ?_)
  have hp (k : Fin 3) : ContDiff ℝ ∞ (fun q : E3 ↦ q k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).contDiff
  fin_cases i
  · exact ((hp 1).comp contDiff_fst |>.mul ((hp 2).comp contDiff_snd)).sub
      ((hp 2).comp contDiff_fst |>.mul ((hp 1).comp contDiff_snd))
  · exact ((hp 2).comp contDiff_fst |>.mul ((hp 0).comp contDiff_snd)).sub
      ((hp 0).comp contDiff_fst |>.mul ((hp 2).comp contDiff_snd))
  · exact ((hp 0).comp contDiff_fst |>.mul ((hp 1).comp contDiff_snd)).sub
      ((hp 1).comp contDiff_fst |>.mul ((hp 0).comp contDiff_snd))

private def sphere2Rot (y : Sphere2) : TangentSpace (𝓡 2) y →ₗ[ℝ] TangentSpace (𝓡 2) y where
  toFun w :=
    (TauCeti.sphereTangentEquiv y).symm
      ⟨cross3 (y : E3) (mvfderiv (𝓡 2) ((↑) : Sphere2 → E3) y w), by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact inner_cross3_left (y : E3) _⟩
  map_add' w₁ w₂ := by
    apply injective_mvfderiv_subtypeVal_sphere y
    simp only [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply, map_add, cross3_add_right]
  map_smul' c w := by
    apply injective_mvfderiv_subtypeVal_sphere y
    simp only [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply, map_smul, RingHom.id_apply, cross3_smul_right]

private theorem dι_sphere2Rot (y : Sphere2) (w : TangentSpace (𝓡 2) y) :
    mvfderiv (𝓡 2) ((↑) : Sphere2 → E3) y (sphere2Rot y w) =
      cross3 (y : E3) (mvfderiv (𝓡 2) ((↑) : Sphere2 → E3) y w) := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply]
  exact congrArg Subtype.val ((TauCeti.sphereTangentEquiv y).apply_symm_apply _)

private theorem sphere2Rot_sq (y : Sphere2) (w : TangentSpace (𝓡 2) y) :
    sphere2Rot y (sphere2Rot y w) = -w := by
  apply injective_mvfderiv_subtypeVal_sphere y
  have hy : inner ℝ (y : E3) (y : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow]
  rw [dι_sphere2Rot, dι_sphere2Rot, cross3_cross3, TauCeti.inner_coe_mvfderiv_subtypeVal_sphere,
    hy, zero_smul, one_smul, zero_sub, map_neg]

private theorem inner_sphere2Rot (y : Sphere2) (w₁ w₂ : TangentSpace (𝓡 2) y) :
    inner ℝ (sphere2Rot y w₁) (sphere2Rot y w₂) = inner ℝ w₁ w₂ := by
  have hy : inner ℝ (y : E3) (y : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow]
  rw [TauCeti.inner_tangentSpace_sphere, TauCeti.inner_tangentSpace_sphere, dι_sphere2Rot,
    dι_sphere2Rot, inner_cross3_cross3, hy, TauCeti.inner_coe_mvfderiv_subtypeVal_sphere,
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere]; ring

private theorem contMDiff_sphere2Rot_prod
    {X : Π p : RealProdSphere2, TangentSpace IRealProdSphere2 p}
    (hX : ContMDiff IRealProdSphere2 IRealProdSphere2.tangent ∞ (T% X)) :
    ContMDiff IRealProdSphere2 IRealProdSphere2.tangent ∞
      (T% fun p : RealProdSphere2 ↦
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p).symm
          ((0 : TangentSpace 𝓘(ℝ, ℝ) p.1),
            sphere2Rot p.2
              (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p (X p)).2)) := by
  have hprod := (contMDiff_equivTangentBundleProd (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓡 2)
    (M' := Sphere2) (n := ∞)).comp hX
  have hX₂ : ContMDiff IRealProdSphere2 (𝓡 2).tangent ∞
      (fun p : RealProdSphere2 ↦
        (⟨p.2, (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p (X p)).2⟩ :
          TangentBundle (𝓡 2) Sphere2)) := by simpa [equivTangentBundleProd] using hprod.snd
  have hι : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ω ((↑) : Sphere2 → E3) := contMDiff_coe_sphere
  have hVX₂ : ContMDiff IRealProdSphere2 𝓘(ℝ, E3) ∞
      (fun p : RealProdSphere2 ↦ mvfderiv (𝓡 2) ((↑) : Sphere2 → E3) p.2
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p (X p)).2) :=
    (hι.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hX₂
  have hW : ContMDiff IRealProdSphere2 𝓘(ℝ, E3) ∞
      (fun p : RealProdSphere2 ↦ cross3 (p.2 : E3) (mvfderiv (𝓡 2) ((↑) : Sphere2 → E3) p.2
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p (X p)).2)) :=
    contDiff_cross3.contMDiff.comp
      (((contMDiff_coe_sphere.of_le le_top).comp contMDiff_snd).prodMk_space hVX₂)
  let e (i : Fin 3) : E3 := EuclideanSpace.single i 1
  let G (i : Fin 3) : Π y : Sphere2, TangentSpace (𝓡 2) y :=
    mgradient (𝓡 2) (fun q : Sphere2 ↦ inner ℝ (e i) (q : E3))
  let Gprod (i : Fin 3) : Π p : RealProdSphere2, TangentSpace IRealProdSphere2 p :=
    prodVectorField (0 : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t) (G i)
  have h0_real : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ ↦ (⟨t, (0 : TangentSpace 𝓘(ℝ, ℝ) t)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    simpa using contMDiff_tangentBundle_mk_zero (I := 𝓘(ℝ, ℝ)) (n := ∞)
      (contMDiff_id (I := 𝓘(ℝ, ℝ)) (M := ℝ))
  have hGprod (i : Fin 3) : ContMDiff IRealProdSphere2 IRealProdSphere2.tangent ∞ (T% (Gprod i)) :=
    contMDiff_prodVectorField h0_real (contMDiff_mgradient
      ((innerSL ℝ (e i)).contDiff.contMDiff.comp (contMDiff_coe_sphere.of_le le_top)))
  let c (i : Fin 3) (p : RealProdSphere2) : ℝ :=
    inner ℝ (e i) (cross3 (p.2 : E3) (mvfderiv (𝓡 2) ((↑) : Sphere2 → E3) p.2
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p (X p)).2))
  have hc (i : Fin 3) : ContMDiff IRealProdSphere2 𝓘(ℝ) ∞ (c i) :=
    (innerSL ℝ (e i)).contDiff.contMDiff.comp hW
  have hsum : ContMDiff IRealProdSphere2 IRealProdSphere2.tangent ∞
      (T% (c 0 • Gprod 0 + c 1 • Gprod 1 + c 2 • Gprod 2)) :=
    (((hc 0).smul_section (hGprod 0)).add_section ((hc 1).smul_section (hGprod 1))).add_section
      ((hc 2).smul_section (hGprod 2))
  refine hsum.congr fun p ↦ TotalSpace.ext rfl (heq_of_eq ?_)
  apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p).injective
  change _ = (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p)
      (c 0 p • Gprod 0 p + c 1 p • Gprod 1 p + c 2 p • Gprod 2 p)
  simp only [map_add, map_smul, Gprod, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply,
    Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, ContinuousLinearEquiv.apply_symm_apply]
  congr 1; apply injective_mvfderiv_subtypeVal_sphere p.2
  rw [map_add, map_add, map_smul, map_smul, map_smul, dι_sphere2Rot]
  simp only [G, TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]
  set w := cross3 (p.2 : E3) (mvfderiv (𝓡 2) ((↑) : Sphere2 → E3) p.2
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p (X p)).2)
  have hc' (i : Fin 3) : c i p = w.ofLp i := by fin_cases i <;> simp [c, e, inner_e3_eq, w]
  have hp' (i : Fin 3) : inner ℝ (e i) (p.2 : E3) = (p.2 : E3).ofLp i := by
    fin_cases i <;> simp [e, inner_e3_eq]
  have horth : (p.2 : E3).ofLp 0 * w.ofLp 0 + (p.2 : E3).ofLp 1 * w.ofLp 1 +
      (p.2 : E3).ofLp 2 * w.ofLp 2 = 0 := by
    simpa [inner_e3_eq, w] using inner_cross3_left (p.2 : E3)
      (mvfderiv (𝓡 2) ((↑) : Sphere2 → E3) p.2
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p (X p)).2)
  rw [hc' 0, hc' 1, hc' 2, hp' 0, hp' 1, hp' 2]
  ext j; fin_cases j <;> simp [e, smul_eq_mul]
  · linear_combination (p.2 : E3).ofLp 0 * horth
  · linear_combination (p.2 : E3).ofLp 1 * horth
  · linear_combination (p.2 : E3).ofLp 2 * horth

/-- Inner product on `TangentSpace 𝓘(ℝ, ℝ) t` expressed via `NormedSpace.fromTangentSpace`. -/
theorem inner_tangentSpace_real (t : ℝ) (a b : TangentSpace 𝓘(ℝ, ℝ) t) :
    inner ℝ a b = NormedSpace.fromTangentSpace t a * NormedSpace.fromTangentSpace t b := by
  change NormedSpace.fromTangentSpace t b * NormedSpace.fromTangentSpace t a =
    NormedSpace.fromTangentSpace t a * NormedSpace.fromTangentSpace t b; ring

private def realProdSphere2AlmostContact (p : RealProdSphere2) :
    TauCeti.AlmostContactStructure (TangentSpace IRealProdSphere2 p) where
  φ :=
    { toFun u := (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p).symm
        ((0 : TangentSpace 𝓘(ℝ, ℝ) p.1),
          sphere2Rot p.2 (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p u).2)
      map_add' u v := (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p).injective (by
        simp only [ContinuousLinearEquiv.apply_symm_apply, map_add, Prod.snd_add,
          Prod.mk_add_mk, add_zero])
      map_smul' c u := (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p).injective (by
        simp only [ContinuousLinearEquiv.apply_symm_apply, map_smul, Prod.smul_snd,
          Prod.smul_mk, smul_zero, RingHom.id_apply]) }
  ξ := prodVectorField (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm (1 : ℝ))
    (0 : Π y : Sphere2, TangentSpace (𝓡 2) y) p
  η :=
    { toFun u := NormedSpace.fromTangentSpace p.1
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p u).1
      map_add' u v := by simp only [map_add, Prod.fst_add]
      map_smul' c u := by simp only [map_smul, Prod.smul_fst, smul_eq_mul, RingHom.id_apply] }
  η_ξ := by simp [NormedSpace.fromTangentSpace]
  φ_apply_φ u := (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p).injective (by
    have hsq : sphere2Rot p.2
        (sphere2Rot p.2 (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p u).2) =
        -(tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p u).2 := sphere2Rot_sq p.2 _
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.apply_symm_apply, hsq,
      map_add, map_neg, map_smul, tangentSpaceProdEquiv_prodVectorField, Prod.smul_mk]
    ext
    · simp only [Prod.fst_add, Prod.fst_neg]
      apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).injective; simp [NormedSpace.fromTangentSpace]
    · simp only [Prod.snd_add, Prod.snd_neg, Pi.zero_apply, smul_zero, add_zero])

private theorem contMDiff_realProdSphere2_ξ :
    ContMDiff IRealProdSphere2 IRealProdSphere2.tangent ∞
      (T% fun p : RealProdSphere2 ↦ (realProdSphere2AlmostContact p).ξ) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ ↦
        (⟨t, (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    rw [contMDiff_vectorSpace_iff_contDiff]; exact contDiff_const
  have h2 : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y : Sphere2 ↦ (⟨y, (0 : TangentSpace (𝓡 2) y)⟩ : TangentBundle (𝓡 2) Sphere2)) := by
    simpa using contMDiff_tangentBundle_mk_zero (I := 𝓡 2) (n := ∞)
      (contMDiff_id (I := 𝓡 2) (M := Sphere2))
  exact contMDiff_prodVectorField h1 h2

private theorem realProdSphere2_inner_φ_φ (p : RealProdSphere2)
    (u v : TangentSpace IRealProdSphere2 p) :
    inner ℝ ((realProdSphere2AlmostContact p).φ u) ((realProdSphere2AlmostContact p).φ v) =
      inner ℝ u v -
        (realProdSphere2AlmostContact p).η u * (realProdSphere2AlmostContact p).η v := by
  have hin : inner ℝ (sphere2Rot p.2 (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p u).2)
      (sphere2Rot p.2 (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p v).2) =
      inner ℝ (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p u).2
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p v).2 := inner_sphere2Rot p.2 _ _
  rw [inner_tangentSpace_prod (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p,
    inner_tangentSpace_prod (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p]
  simp only [realProdSphere2AlmostContact, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, hin, zero_add,
    inner_tangentSpace_real]; ring

/-- The canonical product almost contact metric structure `(φ, ξ, η, g)` on the `3`-dimensional
Riemannian product `ℝ × S²`, with Reeb field `ξ = ∂_t`, contact `1`-form `η = dt`, and `φ` acting
as `0` on `T ℝ` and as the `90°` cross-product rotation `y × ·` on `T_y S²`. -/
def realProdSphere2Structure :
    AlmostContactMetricStructure IRealProdSphere2 RealProdSphere2 where
  toAlmostContact := realProdSphere2AlmostContact
  contMDiff_ξ := contMDiff_realProdSphere2_ξ
  contMDiff_φ_apply _ hX := contMDiff_sphere2Rot_prod hX
  inner_φ_φ := realProdSphere2_inner_φ_φ

/-- Evaluation of the contact `1`-form `η = dt` of `realProdSphere2Structure`. -/
theorem realProdSphere2Structure_η (p : RealProdSphere2)
    (u : TangentSpace IRealProdSphere2 p) :
    realProdSphere2Structure.η p u =
      NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 := by
  dsimp only [realProdSphere2Structure, realProdSphere2AlmostContact]; rfl

/-- Evaluation of the Reeb vector field `ξ = ∂_t` of `realProdSphere2Structure`. -/
theorem realProdSphere2Structure_ξ (p : RealProdSphere2) :
    realProdSphere2Structure.ξ p =
      prodVectorField (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm (1 : ℝ))
        (0 : Π y : Sphere2, TangentSpace (𝓡 2) y) p := by
  dsimp only [realProdSphere2Structure, realProdSphere2AlmostContact]; rfl

/-- Inner product of product tangent vectors given in `(tangentSpaceProdEquiv q).symm` form. -/
theorem inner_symm_tangentSpaceProdEquiv (q : RealProdSphere2)
    (a₁ b₁ : TangentSpace 𝓘(ℝ, ℝ) q.1) (a₂ b₂ : TangentSpace (𝓡 2) q.2) :
    inner ℝ ((tangentSpaceProdEquiv q).symm (a₁, a₂))
      ((tangentSpaceProdEquiv q).symm (b₁, b₂)) = inner ℝ a₁ b₁ + inner ℝ a₂ b₂ := by
  rw [inner_tangentSpace_prod (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) q]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

/-- `ℝ × S²` is preconnected. -/
theorem preconnectedSpace_realProdSphere2 : PreconnectedSpace RealProdSphere2 :=
  let _ : PreconnectedSpace Sphere2 :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)) 0 1)
  inferInstance

/-- `ℝ × S²` (`n = 1`) with `realProdSphere2Structure` is a generalized `(κ, μ)`-space form with
`h = 0`, `f₁ = 1`, `f₃ = 1`, and `f₂ = f₄ = f₅ = f₆ = 0`. -/
theorem counterexample_theorem_3_2_spaceForm :
    IsGeneralizedKappaMuSpaceForm realProdSphere2Structure
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const, contMDiff_const,
    contMDiff_const, fun _ _ ↦ by
      simpa using contMDiff_tangentBundle_mk_zero (I := IRealProdSphere2) (n := ∞)
        (contMDiff_id (I := IRealProdSphere2) (M := RealProdSphere2)),
    ⟨fun _ _ _ ↦ by simp, fun _ ↦ rfl, fun _ _ ↦ by simp⟩, fun p u v w ↦ ?_⟩
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod]
  have hR1 : (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).curvatureTensor p.1
      (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
      (tangentSpaceProdEquiv p w).1 = 0 := by
    have h0 := (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).curvatureTensor_eq_zero_of_finrank_le_one p.1
      (by change Module.finrank ℝ ℝ ≤ 1; rw [Module.finrank_self]); simp [h0]
  have hξ_prod : tangentSpaceProdEquiv p (realProdSphere2Structure.ξ p) =
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).symm 1, (0 : TangentSpace (𝓡 2) p.2)) := by
    rw [realProdSphere2Structure_ξ, tangentSpaceProdEquiv_prodVectorField]; rfl
  rw [hR1, TauCeti.curvatureTensor_sphere, ContactGeometry.curvR1_def, ContactGeometry.curvR3_def]
  simp only [one_smul, zero_smul, add_zero, realProdSphere2Structure_η,
    inner_tangentSpace_prod (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p, inner_tangentSpace_real,
    map_add, map_sub, map_smul, hξ_prod]
  set u₁ : ℝ := NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1
  set v₁ : ℝ := NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1
  set w₁ : ℝ := NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1
  set c₁ : ℝ := inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2
  set c₂ : ℝ := inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p w).2
  rw [← Prod.mk.eta (p := tangentSpaceProdEquiv p u),
    ← Prod.mk.eta (p := tangentSpaceProdEquiv p v)]
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_zero, add_zero, sub_zero]
  ext
  · change (0 : ℝ) = ((v₁ * w₁ + c₁) * u₁ - (u₁ * w₁ + c₂) * v₁) +
      (u₁ * w₁ * v₁ - v₁ * w₁ * u₁ + ((u₁ * w₁ + c₂) * v₁) * 1 - ((v₁ * w₁ + c₁) * u₁) * 1)
    ring
  · simp only [add_smul]; module

/-- Ricci tensor of the Riemannian product `ℝ × S²`: equal to the `S²` inner product. -/
theorem ricciTensor_realProdSphere2 (p : RealProdSphere2)
    (u v : TangentSpace IRealProdSphere2 p) :
    (leviCivitaConnection IRealProdSphere2 RealProdSphere2).ricciTensor p u v =
      inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  rw [ricciTensor_leviCivitaConnection_prod]
  have h1 : (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor p.1
      (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 = 0 := by
    have h0 := (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).curvatureTensor_eq_zero_of_finrank_le_one p.1
      (by change Module.finrank ℝ ℝ ≤ 1; rw [Module.finrank_self])
    have hflip : ((((leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).curvatureTensor p.1).flip
        (tangentSpaceProdEquiv p u).1).flip (tangentSpaceProdEquiv p v).1) = 0 :=
      LinearMap.ext fun _ ↦ by simp [LinearMap.flip_apply, h0]
    rw [(leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor_apply, hflip, map_zero]
  rw [h1, TauCeti.ricciTensor_sphere]; norm_num

/-- `ℝ × S²` is Ricci-semisymmetric (`R · Ric = 0`, i.e., `IsRicciPseudosymmetric 0`). -/
theorem counterexample_theorem_3_2_ricciSemiSymmetric :
    (leviCivitaConnection IRealProdSphere2 RealProdSphere2).IsRicciPseudosymmetric 0 := by
  rw [CovariantDerivative.isRicciPseudosymmetric_iff_forall]; intro p
  rw [CovariantDerivative.isRicciPseudosymmetricAt_iff]; intro u v
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.endoDeriv02_apply, Pi.zero_apply, zero_smul, LinearMap.zero_apply,
    ricciTensor_realProdSphere2, tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    TauCeti.curvatureTensor_sphere, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm (tangentSpaceProdEquiv p x).2 (tangentSpaceProdEquiv p u).2,
    real_inner_comm (tangentSpaceProdEquiv p x).2 (tangentSpaceProdEquiv p v).2]; ring

/-- Potential function `f(t, y) = (1 / 2) t²` on `ℝ × S²` for Theorem 3.2 counterexample. -/
def theorem32CounterexamplePotential (q : RealProdSphere2) : ℝ := (1 / 2 : ℝ) * q.1 ^ 2

/-- Definitional unfolding of `theorem32CounterexamplePotential`. -/
theorem theorem32CounterexamplePotential_def (q : RealProdSphere2) :
    theorem32CounterexamplePotential q = (1 / 2 : ℝ) * q.1 ^ 2 := by
  dsimp only [theorem32CounterexamplePotential]

/-- Smoothness of `theorem32CounterexamplePotential` on `ℝ × S²`. -/
theorem contMDiff_theorem32CounterexamplePotential :
    ContMDiff IRealProdSphere2 𝓘(ℝ) ∞ theorem32CounterexamplePotential :=
  ((contDiff_const (n := ∞)).mul (contDiff_id.pow 2)).contMDiff.comp contMDiff_fst

/-- Gradient potential vector field `V = grad ((1 / 2) t²) = (t, 0)` on `ℝ × S²`. -/
def theorem32CounterexampleField :
    Π q : RealProdSphere2, TangentSpace IRealProdSphere2 q :=
  mgradient IRealProdSphere2 theorem32CounterexamplePotential

/-- Definitional unfolding of `theorem32CounterexampleField`. -/
theorem theorem32CounterexampleField_def :
    theorem32CounterexampleField =
      mgradient IRealProdSphere2 theorem32CounterexamplePotential := by
  dsimp only [theorem32CounterexampleField]

/-- Gradient of `s ↦ s ^ 2 / 2` on `ℝ`. -/
theorem mgradient_half_sq_real (t : ℝ) :
    mgradient 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s ^ 2 / 2) t =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm t := by
  apply ext_inner_right ℝ; intro w; rw [inner_mgradient]
  have hfun : (fun s : ℝ ↦ s ^ 2 / 2) = fun s : ℝ ↦ (1 / 2 : ℝ) * (s * s) :=
    funext fun s ↦ by ring
  have hfd : HasFDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s * s)) ((1 / 2 : ℝ) •
      (t • ContinuousLinearMap.id ℝ ℝ + t • ContinuousLinearMap.id ℝ ℝ)) t :=
    ((hasFDerivAt_id t).mul (hasFDerivAt_id t)).const_smul (1 / 2 : ℝ)
  have hmv : mvfderiv 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s ^ 2 / 2) t w =
      t * NormedSpace.fromTangentSpace t w := by
    rw [hfun, mvfderiv_eq_fderiv, hfd.fderiv]; simp [smul_eq_mul]; ring
  rw [hmv, inner_tangentSpace_real]; simp [NormedSpace.fromTangentSpace]

/-- Decomposition of `mgradient IRealProdSphere2 theorem32CounterexamplePotential` under
`tangentSpaceProdEquiv`. -/
theorem tangentSpaceProdEquiv_mgradient_theorem32Potential (q : RealProdSphere2) :
    tangentSpaceProdEquiv q (mgradient IRealProdSphere2 theorem32CounterexamplePotential q) =
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1).symm q.1, (0 : TangentSpace (𝓡 2) q.2)) := by
  have hm : (tangentSpaceProdEquiv q).symm
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1).symm q.1, (0 : TangentSpace (𝓡 2) q.2)) =
      mgradient IRealProdSphere2 theorem32CounterexamplePotential q := by
    rw [eq_mgradient_iff]; intro v
    obtain ⟨⟨v₁, v₂⟩, rfl⟩ := (tangentSpaceProdEquiv q).symm.surjective v
    rw [inner_symm_tangentSpaceProdEquiv, inner_zero_left, add_zero]
    have hcomp : theorem32CounterexamplePotential = (fun s : ℝ ↦ s ^ 2 / 2) ∘ Prod.fst :=
      funext fun p ↦ by rw [theorem32CounterexamplePotential_def]; dsimp; ring
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun s : ℝ ↦ s ^ 2 / 2) q.1 :=
      ((contDiff_id.pow 2).div_const 2).contMDiff (n := ∞) |>.contMDiffAt.mdifferentiableAt
        (by simp)
    have hfst : mfderiv IRealProdSphere2 𝓘(ℝ, ℝ) Prod.fst q
        ((tangentSpaceProdEquiv q).symm (v₁, v₂)) = v₁ := by
      rw [mfderiv_fst]
      exact congrArg (@Prod.fst (TangentSpace 𝓘(ℝ, ℝ) q.1) (TangentSpace (𝓡 2) q.2))
        (tangentSpaceProdEquiv_symm_apply (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) q (v₁, v₂))
    rw [hcomp, mvfderiv_comp_apply q hg mdifferentiableAt_fst, hfst,
      ← mgradient_half_sq_real q.1, inner_mgradient]
  rw [← hm, ContinuousLinearEquiv.apply_symm_apply]

/-- Decomposition of `theorem32CounterexampleField` under `tangentSpaceProdEquiv`. -/
theorem tangentSpaceProdEquiv_theorem32Field (q : RealProdSphere2) :
    tangentSpaceProdEquiv q (theorem32CounterexampleField q) =
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1).symm q.1, (0 : TangentSpace (𝓡 2) q.2)) :=
  tangentSpaceProdEquiv_mgradient_theorem32Potential q

/-- Covariant derivative of `theorem32CounterexampleField` on `ℝ × S²`: projection onto `T ℝ`. -/
theorem tangentSpaceProdEquiv_covDeriv_theorem32Field (q : RealProdSphere2)
    (u : TangentSpace IRealProdSphere2 q) :
    tangentSpaceProdEquiv q
        (leviCivitaConnection IRealProdSphere2 RealProdSphere2
          theorem32CounterexampleField q u) = ((tangentSpaceProdEquiv q u).1, 0) := by
  let X₁ : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := fun t ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm t
  let X₂ : Π y : Sphere2, TangentSpace (𝓡 2) y := fun _ ↦ 0
  have hV : theorem32CounterexampleField = prodVectorField X₁ X₂ := by
    funext p; apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_theorem32Field, tangentSpaceProdEquiv_prodVectorField]
  have hX₁ : MDiffAt (T% X₁) q.1 :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := X₁)).2
      contDiff_id).contMDiffAt.mdifferentiableAt (by simp)
  have h0 : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun y : Sphere2 ↦ (⟨y, X₂ y⟩ : TangentBundle (𝓡 2) Sphere2)) q.2 := by
    have hcd : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        (fun y : Sphere2 ↦ (⟨y, X₂ y⟩ : TangentBundle (𝓡 2) Sphere2)) := by
      simpa [X₂] using contMDiff_tangentBundle_mk_zero (I := 𝓡 2) (n := ∞)
        (contMDiff_id (I := 𝓡 2) (M := Sphere2))
    exact hcd.contMDiffAt.mdifferentiableAt (by simp)
  rw [hV, tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2)
    hX₁ h0 u]
  ext
  · apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1).injective
    have hconn := leviCivitaConnection_eq_fderiv_model_space (V := X₁)
      (differentiableAt_id (x := q.1))
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) q.1 (tangentSpaceProdEquiv q u).1)
    have hid : (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm t) = id := rfl
    simpa [X₁, NormedSpace.fromTangentSpace, hid] using hconn
  · dsimp only [X₂]; rw [← Pi.zero_def]; simp [(leviCivitaConnection (𝓡 2) Sphere2).zero]

/-- On `ℝ × S²`, `V = grad ((1 / 2) t²)` solves the conformal Ricci soliton equation `(1.1)`
with `λ = 1` and `p = -2 / 3`. -/
theorem counterexample_theorem_3_2_soliton :
    IsConformalRicciSoliton IRealProdSphere2 theorem32CounterexampleField 1 (fun _ ↦ -2 / 3) := by
  rw [isConformalRicciSoliton_iff]
  refine ⟨contMDiff_mgradient contMDiff_theorem32CounterexamplePotential, fun q u v ↦ ?_⟩
  rw [lieDerivMetric_apply, inner_tangentSpace_prod, inner_tangentSpace_prod,
    tangentSpaceProdEquiv_covDeriv_theorem32Field, tangentSpaceProdEquiv_covDeriv_theorem32Field,
    ricciTensor_realProdSphere2, inner_tangentSpace_prod]
  have hfin : (Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; norm_num
  rw [hfin]; simp only [inner_zero_left, inner_zero_right, add_zero]
  set p1 := inner ℝ (tangentSpaceProdEquiv q u).1 (tangentSpaceProdEquiv q v).1
  set p2 := inner ℝ (tangentSpaceProdEquiv q u).2 (tangentSpaceProdEquiv q v).2
  change p1 + p1 + 2 * p2 = (2 * 1 - (-2 / 3 + 2 / 3)) * (p1 + p2); ring

/-- `ℝ × S²` is not Einstein and `V = grad ((1 / 2) t²)` is not a conformal Killing vector field,
refuting Theorem 3.2 of Lone–Wani. -/
theorem counterexample_theorem_3_2_not_einstein_and_not_conformalKilling :
    ¬ (leviCivitaConnection IRealProdSphere2 RealProdSphere2).IsEinstein ∧
      ¬ IsConformalKillingField IRealProdSphere2 theorem32CounterexampleField := by
  let y₀ : Sphere2 := ⟨EuclideanSpace.single 0 1, by simp [Sphere2]⟩
  let q₀ : RealProdSphere2 := ((0 : ℝ), y₀)
  let t₁ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)).symm 1
  let e₁ : TangentSpace IRealProdSphere2 q₀ := (tangentSpaceProdEquiv q₀).symm (t₁, 0)
  let w₂ : TangentSpace (𝓡 2) y₀ :=
    (TauCeti.sphereTangentEquiv y₀).symm ⟨EuclideanSpace.single 1 1, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; simp [y₀, inner_e3_eq]⟩
  let e₂ : TangentSpace IRealProdSphere2 q₀ := (tangentSpaceProdEquiv q₀).symm (0, w₂)
  have ht₁_norm : inner ℝ t₁ t₁ = 1 := by change (1 : ℝ) * 1 = 1; norm_num
  have he₁_norm : inner ℝ e₁ e₁ = 1 := by
    simp only [e₁, inner_symm_tangentSpaceProdEquiv, ht₁_norm, inner_zero_left, add_zero]
  have hw₂_norm : inner ℝ w₂ w₂ = 1 := by
    rw [TauCeti.inner_tangentSpace_sphere, mvfderiv_apply_eq_mfderiv_apply,
      ← TauCeti.coe_sphereTangentEquiv_apply]
    dsimp only [w₂]; rw [LinearIsometryEquiv.apply_symm_apply,
      EuclideanSpace.inner_single_left]; simp
  have he₂_norm : inner ℝ e₂ e₂ = 1 := by
    simp only [e₂, inner_symm_tangentSpaceProdEquiv, inner_zero_left, hw₂_norm, zero_add]
  have hinner1 : ∀ u v : TangentSpace IRealProdSphere2 q₀,
      inner ℝ u v = inner ℝ (tangentSpaceProdEquiv q₀ u).1 (tangentSpaceProdEquiv q₀ v).1 +
        inner ℝ (tangentSpaceProdEquiv q₀ u).2 (tangentSpaceProdEquiv q₀ v).2 :=
    fun u v ↦ inner_tangentSpace_prod (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) q₀ u v
  refine ⟨?_, ?_⟩
  · intro hE; rw [(leviCivitaConnection IRealProdSphere2 RealProdSphere2).isEinstein_iff] at hE
    obtain ⟨c, hc⟩ := ((leviCivitaConnection IRealProdSphere2
      RealProdSphere2).isEinsteinAt_iff_exists_ricciTensor_eq_smul q₀ (by
        change 0 < Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2))
        rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; norm_num)).mp
      (hE q₀)
    have h1 := congr($(hc) e₁ e₁); have h2 := congr($(hc) e₂ e₂)
    simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply, ricciTensor_realProdSphere2,
      e₁, e₂, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, he₁_norm, he₂_norm,
      hw₂_norm] at h1 h2; linarith
  · intro hCK; obtain ⟨σ, hσ⟩ := isConformalKillingField_iff.mp hCK
    have hlie := (isConformalKillingFieldWith_iff_lieDerivMetric_eq.mp hσ).2
    have h1 := hlie q₀ e₁ e₁; have h2 := hlie q₀ e₂ e₂
    rw [lieDerivMetric_apply, hinner1, hinner1,
      tangentSpaceProdEquiv_covDeriv_theorem32Field, he₁_norm] at h1
    rw [lieDerivMetric_apply, hinner1, hinner1,
      tangentSpaceProdEquiv_covDeriv_theorem32Field, he₂_norm] at h2
    simp only [e₁, e₂, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, inner_zero_right,
      add_zero, ht₁_norm] at h1 h2; linarith

end CounterexampleTheorem32

end Papers.arxiv_2303_10159

end
