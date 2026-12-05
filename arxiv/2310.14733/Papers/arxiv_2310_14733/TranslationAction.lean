module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvann Gaudillot--Estrada, Walter D van
   Suijlekom, "Convergence of Spectral Truncations for Compact Metric Groups", arXiv:2310.14733,
   https://arxiv.org/abs/2310.14733, DOI: https://doi.org/10.1093/imrn/rnaf197. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2310_14733.MetricGroup
public import Papers.arxiv_2310_14733.OrderUnit
public import Papers.arxiv_2310_14733.SelfAdjointOp

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.RepresentationTheory.Compact.BiregularRepresentation

/-!
# Translation Actions, Spectral Compressions, and Operator Lip-Seminorms

This module formalizes the compact-group translation conjugation actions, Peter–Weyl spectral
compressions, operator Lipschitz seminorms, continuous-symbol multiplication embedding, and Haar
operator-norm averaging estimates under standard Lean axioms for Gaudillot–Estrada and van
Suijlekom (`arXiv:2310.14733`, Sections 3, 3.1, and 4).

## Main declarations

* `Papers.arxiv_2310_14733.leftConj`, `Papers.arxiv_2310_14733.rightConj`,
  `Papers.arxiv_2310_14733.leftConjTrunc`, `Papers.arxiv_2310_14733.rightConjTrunc`,
  `Papers.arxiv_2310_14733.tauCompression`, `Papers.arxiv_2310_14733.tauCompressionNested`:
  regular conjugation actions and equivariant Peter–Weyl spectral compressions.
* `Papers.arxiv_2310_14733.leftOpLipENorm`, `Papers.arxiv_2310_14733.rightOpLipENorm`,
  `Papers.arxiv_2310_14733.biOpLipENorm`, `Papers.arxiv_2310_14733.leftOpLipENormTrunc`,
  `Papers.arxiv_2310_14733.rightOpLipENormTrunc`, `Papers.arxiv_2310_14733.biOpLipENormTrunc`:
  extended translation Lipschitz seminorms on `𝓑(L²(G))_{sa}` and `𝓑(H_Λ)_{sa}`.
* `Papers.arxiv_2310_14733.mulSelfAdjoint`,
  `Papers.arxiv_2310_14733.norm_tauCompression_mulSelfAdjoint_sub_scalarOrderUnitHom_le`
  and constant-symbol Haar characterization:
  self-adjoint multiplication operators and Haar operator-norm averaging on `𝓑(H_Λ)_{sa}`.

## Source correspondence

* Section 3, pointwise multiplication embedding, conjugation actions `λ_g` and `ρ_g`, and extended
  seminorms `‖·‖_λ`, `‖·‖_ρ`, `‖·‖_{λ,ρ}` (`main.tex`, lines 212–237): `mulSelfAdjoint`,
  `leftConj`, `rightConj`, `leftOpLipENorm`, `rightOpLipENorm`, `biOpLipENorm`,
  `leftOpLipENorm_mulSelfAdjoint`, `rightOpLipENorm_mulSelfAdjoint`.
* Section 3.1, spectral compression `τ_Λ(T) = P_Λ T P_Λ` and equivariance (`main.tex`,
  lines 247–250): `tauCompression`, `tauCompression_comp_leftConj`,
  `tauCompression_comp_rightConj`, `biOpLipENormTrunc_tauCompression_le`.
* Section 3.1, Haar averaging in Proposition `lipnorm` (`main.tex`, lines 260–264) and Section 4,
  nested truncations (`main.tex`, lines 288–290, 323–325, 342):
  `tauCompression_mulSelfAdjoint_eq_scalarOrderUnitHom_of_forall_leftConjTrunc_eq`,
  `norm_tauCompression_mulSelfAdjoint_sub_scalarOrderUnitHom_le`, `tauCompressionNested`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2310_14733

/-! ### Translation conjugation actions and spectral compressions on `L²(G)` and `H_Λ` -/

section CompactGroupActions

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Left regular conjugation action `λ_g(T) = U_g T U_g^*` as an order-unit automorphism of
`BoundedSelfAdjoint (L2Group G)`. -/
noncomputable def leftConj (g : G) :
    OrderUnitHom (BoundedSelfAdjoint (L2Group G)) (BoundedSelfAdjoint (L2Group G)) :=
  conjOrderUnitHom (leftRegularOp G) (leftRegularOp_comp_adjoint (G := G)) g

/-- Right regular conjugation action `ρ_g(T) = V_g T V_g^*` as an order-unit automorphism of
`BoundedSelfAdjoint (L2Group G)`. -/
noncomputable def rightConj (g : G) :
    OrderUnitHom (BoundedSelfAdjoint (L2Group G)) (BoundedSelfAdjoint (L2Group G)) :=
  conjOrderUnitHom (rightRegularOp G) (rightRegularOp_comp_adjoint (G := G)) g

variable {G}

/-- Definitional formula for `leftConj G g T`. -/
theorem leftConj_def (g : G) (T : BoundedSelfAdjoint (L2Group G)) :
    (leftConj G g T).toContinuousLinearMap =
      leftRegularOp G g ∘L T.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (leftRegularOp G g) := by
  rfl

/-- Definitional formula for `rightConj G g T`. -/
theorem rightConj_def (g : G) (T : BoundedSelfAdjoint (L2Group G)) :
    (rightConj G g T).toContinuousLinearMap =
      rightRegularOp G g ∘L T.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (rightRegularOp G g) := by
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_leftConj (g : G) (T : BoundedSelfAdjoint (L2Group G)) :
    (leftConj G g T).toContinuousLinearMap =
      leftRegularOp G g ∘L T.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (leftRegularOp G g) := by
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_rightConj (g : G) (T : BoundedSelfAdjoint (L2Group G)) :
    (rightConj G g T).toContinuousLinearMap =
      rightRegularOp G g ∘L T.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (rightRegularOp G g) := by
  rfl

variable (G) in
/-- Identity law `leftConj G 1 = id`. -/
@[simp]
theorem leftConj_one : leftConj G (1 : G) = OrderUnitHom.id (BoundedSelfAdjoint (L2Group G)) :=
  conjOrderUnitHom_one (leftRegularOp G) (leftRegularOp_comp_adjoint (G := G))
    (leftRegularOp_one (G := G))

/-- Multiplicativity law `leftConj G (g * h) = (leftConj G g).comp (leftConj G h)`. -/
theorem leftConj_mul (g h : G) :
    leftConj G (g * h) = (leftConj G g).comp (leftConj G h) :=
  conjOrderUnitHom_mul (leftRegularOp G) (leftRegularOp_comp_adjoint (G := G))
    (leftRegularOp_mul (G := G)) g h

variable (G) in
/-- Identity law `rightConj G 1 = id`. -/
@[simp]
theorem rightConj_one : rightConj G (1 : G) = OrderUnitHom.id (BoundedSelfAdjoint (L2Group G)) :=
  conjOrderUnitHom_one (rightRegularOp G) (rightRegularOp_comp_adjoint (G := G))
    (rightRegularOp_one (G := G))

/-- Multiplicativity law `rightConj G (g * h) = (rightConj G g).comp (rightConj G h)`. -/
theorem rightConj_mul (g h : G) :
    rightConj G (g * h) = (rightConj G g).comp (rightConj G h) :=
  conjOrderUnitHom_mul (rightRegularOp G) (rightRegularOp_comp_adjoint (G := G))
    (rightRegularOp_mul (G := G)) g h

/-- `leftConj G g` is isometric on `BoundedSelfAdjoint (L2Group G)`. -/
@[simp]
theorem norm_leftConj (g : G) (T : BoundedSelfAdjoint (L2Group G)) :
    ‖leftConj G g T‖ = ‖T‖ :=
  norm_conjOrderUnitHom (leftRegularOp G) (leftRegularOp_comp_adjoint (G := G))
    (adjoint_comp_leftRegularOp (G := G)) g T

/-- `rightConj G g` is isometric on `BoundedSelfAdjoint (L2Group G)`. -/
@[simp]
theorem norm_rightConj (g : G) (T : BoundedSelfAdjoint (L2Group G)) :
    ‖rightConj G g T‖ = ‖T‖ :=
  norm_conjOrderUnitHom (rightRegularOp G) (rightRegularOp_comp_adjoint (G := G))
    (adjoint_comp_rightRegularOp (G := G)) g T

private theorem leftRegularOp_comm_rightRegularOp (g h : G) :
    leftRegularOp G g ∘L rightRegularOp G h = rightRegularOp G h ∘L leftRegularOp G g := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have h1 : leftRegularOp G g (rightRegularOp G h ψ) = TauCeti.biRegularLp ℂ G (g, h) ψ := by
    rw [TauCeti.biRegularLp_apply_eq_left_right, leftRegularOp_def, rightRegularOp_def]
  have h2 : rightRegularOp G h (leftRegularOp G g ψ) = TauCeti.biRegularLp ℂ G (g, h) ψ := by
    rw [TauCeti.biRegularLp_apply_eq_right_left, leftRegularOp_def, rightRegularOp_def]
  exact h1.trans h2.symm

/-- Left and right regular conjugation actions `leftConj` and `rightConj` commute on
`BoundedSelfAdjoint (L2Group G)`. -/
theorem leftConj_comp_rightConj (g h : G) :
    (leftConj G g).comp (rightConj G h) = (rightConj G h).comp (leftConj G g) := by
  refine OrderUnitHom.ext fun T ↦ BoundedSelfAdjoint.ext ?_
  have hadj : ContinuousLinearMap.adjoint (rightRegularOp G h) ∘L
      ContinuousLinearMap.adjoint (leftRegularOp G g) =
      ContinuousLinearMap.adjoint (leftRegularOp G g) ∘L
        ContinuousLinearMap.adjoint (rightRegularOp G h) := by
    rw [← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp,
      leftRegularOp_comm_rightRegularOp g h]
  change leftRegularOp G g ∘L (rightRegularOp G h ∘L T.toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint (rightRegularOp G h)) ∘L
      ContinuousLinearMap.adjoint (leftRegularOp G g) =
    rightRegularOp G h ∘L (leftRegularOp G g ∘L T.toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint (leftRegularOp G g)) ∘L
      ContinuousLinearMap.adjoint (rightRegularOp G h)
  calc
    leftRegularOp G g ∘L (rightRegularOp G h ∘L T.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (rightRegularOp G h)) ∘L
        ContinuousLinearMap.adjoint (leftRegularOp G g)
      = (leftRegularOp G g ∘L rightRegularOp G h) ∘L T.toContinuousLinearMap ∘L
          (ContinuousLinearMap.adjoint (rightRegularOp G h) ∘L
            ContinuousLinearMap.adjoint (leftRegularOp G g)) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (rightRegularOp G h ∘L leftRegularOp G g) ∘L T.toContinuousLinearMap ∘L
          (ContinuousLinearMap.adjoint (leftRegularOp G g) ∘L
            ContinuousLinearMap.adjoint (rightRegularOp G h)) := by
          rw [leftRegularOp_comm_rightRegularOp, hadj]
    _ = rightRegularOp G h ∘L (leftRegularOp G g ∘L T.toContinuousLinearMap ∘L
          ContinuousLinearMap.adjoint (leftRegularOp G g)) ∘L
          ContinuousLinearMap.adjoint (rightRegularOp G h) := by
          simp only [ContinuousLinearMap.comp_assoc]

/-! #### Restricted regular operators and equivariant spectral compression `τ_Λ` -/

private noncomputable def restrictOpToSubmodule {K : Submodule ℂ (L2Group G)} [CompleteSpace K]
    (A : L2Group G →L[ℂ] L2Group G) : K →L[ℂ] K :=
  ContinuousLinearMap.adjoint K.subtypeL ∘L A ∘L K.subtypeL

private theorem restrictOpToSubmodule_apply_coe {K : Submodule ℂ (L2Group G)} [CompleteSpace K]
    {A : L2Group G →L[ℂ] L2Group G} (hinv : ∀ ψ ∈ K, A ψ ∈ K) (ψ : K) :
    (restrictOpToSubmodule A ψ : L2Group G) = A (ψ : L2Group G) := by
  change (K.subtypeL ∘L ContinuousLinearMap.adjoint K.subtypeL ∘L A ∘L K.subtypeL) ψ = A ψ
  have hp : K.subtypeL ∘L ContinuousLinearMap.adjoint K.subtypeL = K.starProjection := by
    rw [Submodule.adjoint_subtypeL]; rfl
  rw [← ContinuousLinearMap.comp_assoc, hp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  exact (K.starProjection_eq_self_iff).mpr (hinv (ψ : L2Group G) ψ.prop)

private theorem restrictOpToSubmodule_adjoint_of_comm_starProjection
    {K : Submodule ℂ (L2Group G)} [CompleteSpace K] (A : L2Group G →L[ℂ] L2Group G) :
    ContinuousLinearMap.adjoint (restrictOpToSubmodule (K := K) A) =
      restrictOpToSubmodule (ContinuousLinearMap.adjoint A) := by
  simp [restrictOpToSubmodule, ContinuousLinearMap.comp_assoc]

private theorem restrictOpToSubmodule_comp_of_invariant {K : Submodule ℂ (L2Group G)}
    [CompleteSpace K] {A B : L2Group G →L[ℂ] L2Group G}
    (hB : ∀ ψ ∈ K, B ψ ∈ K) :
    restrictOpToSubmodule (K := K) (A ∘L B) =
      restrictOpToSubmodule (K := K) A ∘L restrictOpToSubmodule (K := K) B := by
  refine ContinuousLinearMap.ext fun ψ ↦ Subtype.ext ?_
  change (K.subtypeL (restrictOpToSubmodule (K := K) (A ∘L B) ψ)) =
    (K.subtypeL (restrictOpToSubmodule (K := K) A (restrictOpToSubmodule (K := K) B ψ)))
  have h1 : (K.subtypeL ∘L restrictOpToSubmodule (K := K) (A ∘L B)) ψ =
      K.starProjection (A (B ψ)) := by
    change (K.subtypeL ∘L ContinuousLinearMap.adjoint K.subtypeL) (A (B ψ)) = _
    rw [Submodule.adjoint_subtypeL]
    rfl
  have h2 : (K.subtypeL ∘L restrictOpToSubmodule (K := K) A)
      (restrictOpToSubmodule (K := K) B ψ) =
      K.starProjection (A (restrictOpToSubmodule (K := K) B ψ : L2Group G)) := by
    change (K.subtypeL ∘L ContinuousLinearMap.adjoint K.subtypeL) _ = _
    rw [Submodule.adjoint_subtypeL]
    rfl
  change (K.subtypeL ∘L restrictOpToSubmodule (K := K) (A ∘L B)) ψ =
    (K.subtypeL ∘L restrictOpToSubmodule (K := K) A) (restrictOpToSubmodule (K := K) B ψ)
  rw [h1, h2, restrictOpToSubmodule_apply_coe hB ψ]

variable (G) in
/-- Restricted left regular unitary operator `U_{Λ,g}` on `peterWeylSubspace G Λ`. -/
noncomputable def leftRegularOpTrunc (Λ : Finset (UnitaryDual G)) (g : G) :
    peterWeylSubspace G Λ →L[ℂ] peterWeylSubspace G Λ :=
  ContinuousLinearMap.adjoint (peterWeylSubspace G Λ).subtypeL ∘L
    leftRegularOp G g ∘L (peterWeylSubspace G Λ).subtypeL

variable (G) in
/-- Restricted right regular unitary operator `V_{Λ,g}` on `peterWeylSubspace G Λ`. -/
noncomputable def rightRegularOpTrunc (Λ : Finset (UnitaryDual G)) (g : G) :
    peterWeylSubspace G Λ →L[ℂ] peterWeylSubspace G Λ :=
  ContinuousLinearMap.adjoint (peterWeylSubspace G Λ).subtypeL ∘L
    rightRegularOp G g ∘L (peterWeylSubspace G Λ).subtypeL

@[simp]
private theorem coe_leftRegularOpTrunc_apply (Λ : Finset (UnitaryDual G)) (g : G)
    (ψ : peterWeylSubspace G Λ) :
    (leftRegularOpTrunc G Λ g ψ : L2Group G) = leftRegularOp G g (ψ : L2Group G) :=
  restrictOpToSubmodule_apply_coe (fun _ hψ ↦ leftRegularOp_mem_peterWeylSubspace Λ g hψ) ψ

@[simp]
private theorem coe_rightRegularOpTrunc_apply (Λ : Finset (UnitaryDual G)) (g : G)
    (ψ : peterWeylSubspace G Λ) :
    (rightRegularOpTrunc G Λ g ψ : L2Group G) = rightRegularOp G g (ψ : L2Group G) :=
  restrictOpToSubmodule_apply_coe (fun _ hψ ↦ rightRegularOp_mem_peterWeylSubspace Λ g hψ) ψ

private theorem leftRegularOpTrunc_one (Λ : Finset (UnitaryDual G)) :
    leftRegularOpTrunc G Λ (1 : G) = ContinuousLinearMap.id ℂ (peterWeylSubspace G Λ) := by
  refine ContinuousLinearMap.ext fun ψ ↦ Subtype.ext ?_
  simp

private theorem rightRegularOpTrunc_one (Λ : Finset (UnitaryDual G)) :
    rightRegularOpTrunc G Λ (1 : G) = ContinuousLinearMap.id ℂ (peterWeylSubspace G Λ) := by
  refine ContinuousLinearMap.ext fun ψ ↦ Subtype.ext ?_
  simp

private theorem leftRegularOpTrunc_mul (Λ : Finset (UnitaryDual G)) (g h : G) :
    leftRegularOpTrunc G Λ (g * h) =
      leftRegularOpTrunc G Λ g ∘L leftRegularOpTrunc G Λ h := by
  change restrictOpToSubmodule (K := peterWeylSubspace G Λ) (leftRegularOp G (g * h)) =
    restrictOpToSubmodule (K := peterWeylSubspace G Λ) (leftRegularOp G g) ∘L
      restrictOpToSubmodule (K := peterWeylSubspace G Λ) (leftRegularOp G h)
  rw [leftRegularOp_mul]
  exact restrictOpToSubmodule_comp_of_invariant
    (fun _ hψ ↦ leftRegularOp_mem_peterWeylSubspace Λ h hψ)

private theorem rightRegularOpTrunc_mul (Λ : Finset (UnitaryDual G)) (g h : G) :
    rightRegularOpTrunc G Λ (g * h) =
      rightRegularOpTrunc G Λ g ∘L rightRegularOpTrunc G Λ h := by
  change restrictOpToSubmodule (K := peterWeylSubspace G Λ) (rightRegularOp G (g * h)) =
    restrictOpToSubmodule (K := peterWeylSubspace G Λ) (rightRegularOp G g) ∘L
      restrictOpToSubmodule (K := peterWeylSubspace G Λ) (rightRegularOp G h)
  rw [rightRegularOp_mul]
  exact restrictOpToSubmodule_comp_of_invariant
    (fun _ hψ ↦ rightRegularOp_mem_peterWeylSubspace Λ h hψ)

private theorem adjoint_leftRegularOpTrunc (Λ : Finset (UnitaryDual G)) (g : G) :
    ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g) =
      leftRegularOpTrunc G Λ g⁻¹ := by
  change ContinuousLinearMap.adjoint
      (restrictOpToSubmodule (K := peterWeylSubspace G Λ) (leftRegularOp G g)) =
    restrictOpToSubmodule (K := peterWeylSubspace G Λ) (leftRegularOp G g⁻¹)
  rw [restrictOpToSubmodule_adjoint_of_comm_starProjection, adjoint_leftRegularOp]

private theorem adjoint_rightRegularOpTrunc (Λ : Finset (UnitaryDual G)) (g : G) :
    ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ g) =
      rightRegularOpTrunc G Λ g⁻¹ := by
  change ContinuousLinearMap.adjoint
      (restrictOpToSubmodule (K := peterWeylSubspace G Λ) (rightRegularOp G g)) =
    restrictOpToSubmodule (K := peterWeylSubspace G Λ) (rightRegularOp G g⁻¹)
  rw [restrictOpToSubmodule_adjoint_of_comm_starProjection, adjoint_rightRegularOp]

private theorem leftRegularOpTrunc_comp_adjoint (Λ : Finset (UnitaryDual G)) (g : G) :
    leftRegularOpTrunc G Λ g ∘L ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g) =
      ContinuousLinearMap.id ℂ (peterWeylSubspace G Λ) := by
  rw [adjoint_leftRegularOpTrunc, ← leftRegularOpTrunc_mul, mul_inv_cancel, leftRegularOpTrunc_one]

private theorem adjoint_comp_leftRegularOpTrunc (Λ : Finset (UnitaryDual G)) (g : G) :
    ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g) ∘L leftRegularOpTrunc G Λ g =
      ContinuousLinearMap.id ℂ (peterWeylSubspace G Λ) := by
  rw [adjoint_leftRegularOpTrunc, ← leftRegularOpTrunc_mul, inv_mul_cancel, leftRegularOpTrunc_one]

private theorem rightRegularOpTrunc_comp_adjoint (Λ : Finset (UnitaryDual G)) (g : G) :
    rightRegularOpTrunc G Λ g ∘L ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ g) =
      ContinuousLinearMap.id ℂ (peterWeylSubspace G Λ) := by
  rw [adjoint_rightRegularOpTrunc, ← rightRegularOpTrunc_mul, mul_inv_cancel,
    rightRegularOpTrunc_one]

private theorem adjoint_comp_rightRegularOpTrunc (Λ : Finset (UnitaryDual G)) (g : G) :
    ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ g) ∘L rightRegularOpTrunc G Λ g =
      ContinuousLinearMap.id ℂ (peterWeylSubspace G Λ) := by
  rw [adjoint_rightRegularOpTrunc, ← rightRegularOpTrunc_mul, inv_mul_cancel,
    rightRegularOpTrunc_one]

variable (G) in
/-- Restricted left regular conjugation action `λ_g` on
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
noncomputable def leftConjTrunc (Λ : Finset (UnitaryDual G)) (g : G) :
    OrderUnitHom (BoundedSelfAdjoint (peterWeylSubspace G Λ))
      (BoundedSelfAdjoint (peterWeylSubspace G Λ)) :=
  conjOrderUnitHom (leftRegularOpTrunc G Λ) (by exact leftRegularOpTrunc_comp_adjoint Λ) g

variable (G) in
/-- Restricted right regular conjugation action `ρ_g` on
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
noncomputable def rightConjTrunc (Λ : Finset (UnitaryDual G)) (g : G) :
    OrderUnitHom (BoundedSelfAdjoint (peterWeylSubspace G Λ))
      (BoundedSelfAdjoint (peterWeylSubspace G Λ)) :=
  conjOrderUnitHom (rightRegularOpTrunc G Λ) (by exact rightRegularOpTrunc_comp_adjoint Λ) g

/-- Definitional formula for `leftConjTrunc G Λ g T`. -/
theorem leftConjTrunc_def (Λ : Finset (UnitaryDual G)) (g : G)
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    (leftConjTrunc G Λ g T).toContinuousLinearMap =
      leftRegularOpTrunc G Λ g ∘L T.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g) := by
  rfl

/-- Definitional formula for `rightConjTrunc G Λ g T`. -/
theorem rightConjTrunc_def (Λ : Finset (UnitaryDual G)) (g : G)
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    (rightConjTrunc G Λ g T).toContinuousLinearMap =
      rightRegularOpTrunc G Λ g ∘L T.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ g) := by
  rfl

variable (G) in
/-- Identity law `leftConjTrunc G Λ 1 = id`. -/
@[simp]
theorem leftConjTrunc_one (Λ : Finset (UnitaryDual G)) :
    leftConjTrunc G Λ (1 : G) = OrderUnitHom.id (BoundedSelfAdjoint (peterWeylSubspace G Λ)) :=
  conjOrderUnitHom_one (leftRegularOpTrunc G Λ) _ (leftRegularOpTrunc_one Λ)

/-- Multiplicativity law `leftConjTrunc G Λ (g * h) = (leftConjTrunc G Λ g).comp ...`. -/
theorem leftConjTrunc_mul (Λ : Finset (UnitaryDual G)) (g h : G) :
    leftConjTrunc G Λ (g * h) = (leftConjTrunc G Λ g).comp (leftConjTrunc G Λ h) :=
  conjOrderUnitHom_mul (leftRegularOpTrunc G Λ) _ (leftRegularOpTrunc_mul Λ) g h

variable (G) in
/-- Identity law `rightConjTrunc G Λ 1 = id`. -/
@[simp]
theorem rightConjTrunc_one (Λ : Finset (UnitaryDual G)) :
    rightConjTrunc G Λ (1 : G) = OrderUnitHom.id (BoundedSelfAdjoint (peterWeylSubspace G Λ)) :=
  conjOrderUnitHom_one (rightRegularOpTrunc G Λ) _ (rightRegularOpTrunc_one Λ)

/-- Multiplicativity law `rightConjTrunc G Λ (g * h) = (rightConjTrunc G Λ g).comp ...`. -/
theorem rightConjTrunc_mul (Λ : Finset (UnitaryDual G)) (g h : G) :
    rightConjTrunc G Λ (g * h) = (rightConjTrunc G Λ g).comp (rightConjTrunc G Λ h) :=
  conjOrderUnitHom_mul (rightRegularOpTrunc G Λ) _ (rightRegularOpTrunc_mul Λ) g h

/-- `leftConjTrunc G Λ g` is isometric on `BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
@[simp]
theorem norm_leftConjTrunc (Λ : Finset (UnitaryDual G)) (g : G)
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    ‖leftConjTrunc G Λ g T‖ = ‖T‖ :=
  norm_conjOrderUnitHom (leftRegularOpTrunc G Λ) (leftRegularOpTrunc_comp_adjoint Λ)
    (adjoint_comp_leftRegularOpTrunc Λ) g T

/-- `rightConjTrunc G Λ g` is isometric on `BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
@[simp]
theorem norm_rightConjTrunc (Λ : Finset (UnitaryDual G)) (g : G)
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    ‖rightConjTrunc G Λ g T‖ = ‖T‖ :=
  norm_conjOrderUnitHom (rightRegularOpTrunc G Λ) (rightRegularOpTrunc_comp_adjoint Λ)
    (adjoint_comp_rightRegularOpTrunc Λ) g T

/-- Left and right truncated conjugation actions commute on
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
theorem leftConjTrunc_comp_rightConjTrunc (Λ : Finset (UnitaryDual G)) (g h : G) :
    (leftConjTrunc G Λ g).comp (rightConjTrunc G Λ h) =
      (rightConjTrunc G Λ h).comp (leftConjTrunc G Λ g) := by
  refine OrderUnitHom.ext fun T ↦ BoundedSelfAdjoint.ext ?_
  have hcomm : leftRegularOpTrunc G Λ g ∘L rightRegularOpTrunc G Λ h =
      rightRegularOpTrunc G Λ h ∘L leftRegularOpTrunc G Λ g := by
    refine ContinuousLinearMap.ext fun ψ ↦ Subtype.ext ?_
    change (leftRegularOpTrunc G Λ g (rightRegularOpTrunc G Λ h ψ) : L2Group G) =
      (rightRegularOpTrunc G Λ h (leftRegularOpTrunc G Λ g ψ) : L2Group G)
    simp only [coe_leftRegularOpTrunc_apply, coe_rightRegularOpTrunc_apply]
    exact DFunLike.congr_fun (leftRegularOp_comm_rightRegularOp g h) (ψ : L2Group G)
  have hadj : ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ h) ∘L
      ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g) =
      ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g) ∘L
        ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ h) := by
    rw [← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp, hcomm]
  change leftRegularOpTrunc G Λ g ∘L (rightRegularOpTrunc G Λ h ∘L T.toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ h)) ∘L
      ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g) =
    rightRegularOpTrunc G Λ h ∘L (leftRegularOpTrunc G Λ g ∘L T.toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g)) ∘L
      ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ h)
  calc
    leftRegularOpTrunc G Λ g ∘L (rightRegularOpTrunc G Λ h ∘L T.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ h)) ∘L
        ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g)
      = (leftRegularOpTrunc G Λ g ∘L rightRegularOpTrunc G Λ h) ∘L T.toContinuousLinearMap ∘L
          (ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ h) ∘L
            ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g)) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (rightRegularOpTrunc G Λ h ∘L leftRegularOpTrunc G Λ g) ∘L T.toContinuousLinearMap ∘L
          (ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g) ∘L
            ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ h)) := by
          rw [hcomm, hadj]
    _ = rightRegularOpTrunc G Λ h ∘L (leftRegularOpTrunc G Λ g ∘L T.toContinuousLinearMap ∘L
          ContinuousLinearMap.adjoint (leftRegularOpTrunc G Λ g)) ∘L
          ContinuousLinearMap.adjoint (rightRegularOpTrunc G Λ h) := by
          simp only [ContinuousLinearMap.comp_assoc]

variable (G) in
/-- Spectral compression order-unit morphism
`τ_Λ : BoundedSelfAdjoint (L2Group G) → BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
noncomputable def tauCompression (Λ : Finset (UnitaryDual G)) :
    OrderUnitHom (BoundedSelfAdjoint (L2Group G))
      (BoundedSelfAdjoint (peterWeylSubspace G Λ)) :=
  compressHom (peterWeylSubspace G Λ)

/-- Definitional unfolding of `tauCompression`. -/
theorem tauCompression_def (Λ : Finset (UnitaryDual G)) :
    tauCompression G Λ = compressHom (peterWeylSubspace G Λ) := by
  rfl

/-- Matrix-element identity for `tauCompression G Λ T`. -/
theorem inner_tauCompression_apply (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (L2Group G)) (φ ψ : peterWeylSubspace G Λ) :
    ⟪φ, (tauCompression G Λ T).toContinuousLinearMap ψ⟫_ℂ =
      ⟪(φ : L2Group G), T.toContinuousLinearMap (ψ : L2Group G)⟫_ℂ :=
  inner_compressHom_apply (peterWeylSubspace G Λ) T φ ψ

/-- Identification of the embedded operator `subtypeL ∘ (τ_Λ T) ∘ subtypeL^*` with `P_Λ T P_Λ`.
-/
theorem subtypeL_comp_tauCompression_comp_adjoint (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (L2Group G)) :
    (peterWeylSubspace G Λ).subtypeL ∘L (tauCompression G Λ T).toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (peterWeylSubspace G Λ).subtypeL =
      peterWeylProj G Λ ∘L T.toContinuousLinearMap ∘L peterWeylProj G Λ := by
  rw [tauCompression_def, peterWeylProj_def]
  exact subtypeL_comp_compressHom_comp_adjoint (peterWeylSubspace G Λ) T

/-- The operator norm of `tauCompression G Λ T` equals `‖P_Λ T P_Λ‖`. -/
theorem norm_tauCompression_eq_norm_peterWeylProj_conj (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (L2Group G)) :
    ‖tauCompression G Λ T‖ =
      ‖peterWeylProj G Λ ∘L T.toContinuousLinearMap ∘L peterWeylProj G Λ‖ := by
  rw [tauCompression_def, peterWeylProj_def]
  exact norm_compressHom_eq_norm_starProjection_conj (peterWeylSubspace G Λ) T

variable (G) in
/-- Nested spectral compression `BoundedSelfAdjoint (H_{Λ₂}) → BoundedSelfAdjoint (H_{Λ₁})` for
`Λ₁ ⊆ Λ₂`. -/
noncomputable def tauCompressionNested {Λ₁ Λ₂ : Finset (UnitaryDual G)} (h : Λ₁ ⊆ Λ₂) :
    OrderUnitHom (BoundedSelfAdjoint (peterWeylSubspace G Λ₂))
      (BoundedSelfAdjoint (peterWeylSubspace G Λ₁)) :=
  compressNestedHom (peterWeylSubspace_mono h)

/-- Functoriality of nested spectral compression: `(τ_{Λ₁|Λ₂}).comp τ_{Λ₂} = τ_{Λ₁}`. -/
theorem tauCompressionNested_comp_tauCompression {Λ₁ Λ₂ : Finset (UnitaryDual G)}
    (h : Λ₁ ⊆ Λ₂) :
    (tauCompressionNested G h).comp (tauCompression G Λ₂) = tauCompression G Λ₁ :=
  compressNestedHom_comp_compressHom (peterWeylSubspace_mono h)

/-- Equivariance of `tauCompression G Λ` with respect to the left regular conjugation action
`leftConj`. -/
theorem tauCompression_comp_leftConj (Λ : Finset (UnitaryDual G)) (g : G) :
    (tauCompression G Λ).comp (leftConj G g) =
      (leftConjTrunc G Λ g).comp (tauCompression G Λ) := by
  refine OrderUnitHom.ext fun T ↦ BoundedSelfAdjoint.ext_apply fun φ ↦ ?_
  refine ext_inner_left ℂ fun ψ ↦ ?_
  rw [OrderUnitHom.comp_apply, OrderUnitHom.comp_apply]
  have hlhs : ⟪ψ, (tauCompression G Λ (leftConj G g T)).toContinuousLinearMap φ⟫_ℂ =
      ⟪leftRegularOp G g⁻¹ (ψ : L2Group G),
        T.toContinuousLinearMap (leftRegularOp G g⁻¹ (φ : L2Group G))⟫_ℂ := by
    rw [inner_tauCompression_apply, toContinuousLinearMap_leftConj,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_leftRegularOp]
  have hrhs : ⟪ψ, (leftConjTrunc G Λ g (tauCompression G Λ T)).toContinuousLinearMap φ⟫_ℂ =
      ⟪leftRegularOp G g⁻¹ (ψ : L2Group G),
        T.toContinuousLinearMap (leftRegularOp G g⁻¹ (φ : L2Group G))⟫_ℂ := by
    rw [leftConjTrunc_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_leftRegularOpTrunc,
      inner_tauCompression_apply, coe_leftRegularOpTrunc_apply, coe_leftRegularOpTrunc_apply]
  exact hlhs.trans hrhs.symm

/-- Equivariance of `tauCompression G Λ` with respect to the right regular conjugation action
`rightConj`. -/
theorem tauCompression_comp_rightConj (Λ : Finset (UnitaryDual G)) (g : G) :
    (tauCompression G Λ).comp (rightConj G g) =
      (rightConjTrunc G Λ g).comp (tauCompression G Λ) := by
  refine OrderUnitHom.ext fun T ↦ BoundedSelfAdjoint.ext_apply fun φ ↦ ?_
  refine ext_inner_left ℂ fun ψ ↦ ?_
  rw [OrderUnitHom.comp_apply, OrderUnitHom.comp_apply]
  have hlhs : ⟪ψ, (tauCompression G Λ (rightConj G g T)).toContinuousLinearMap φ⟫_ℂ =
      ⟪rightRegularOp G g⁻¹ (ψ : L2Group G),
        T.toContinuousLinearMap (rightRegularOp G g⁻¹ (φ : L2Group G))⟫_ℂ := by
    rw [inner_tauCompression_apply, toContinuousLinearMap_rightConj,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_rightRegularOp]
  have hrhs : ⟪ψ, (rightConjTrunc G Λ g (tauCompression G Λ T)).toContinuousLinearMap φ⟫_ℂ =
      ⟪rightRegularOp G g⁻¹ (ψ : L2Group G),
        T.toContinuousLinearMap (rightRegularOp G g⁻¹ (φ : L2Group G))⟫_ℂ := by
    rw [rightConjTrunc_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_rightRegularOpTrunc,
      inner_tauCompression_apply, coe_rightRegularOpTrunc_apply, coe_rightRegularOpTrunc_apply]
  exact hlhs.trans hrhs.symm

end CompactGroupActions

/-! ### Operator Lip-seminorms on `𝓑(L²(G))_{sa}` and `𝓑(H_Λ)_{sa}` -/

section OperatorLipENorms

variable (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantMetric G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Extended left-translation Lipschitz seminorm `‖T‖_λ` on `BoundedSelfAdjoint (L2Group G)`. -/
noncomputable def leftOpLipENorm (T : BoundedSelfAdjoint (L2Group G)) : ℝ≥0∞ :=
  actionLipENorm (fun g ↦ (leftConj G g).toContinuousLinearMap) T

/-- Extended right-translation Lipschitz seminorm `‖T‖_ρ` on `BoundedSelfAdjoint (L2Group G)`. -/
noncomputable def rightOpLipENorm (T : BoundedSelfAdjoint (L2Group G)) : ℝ≥0∞ :=
  actionLipENorm (fun g ↦ (rightConj G g).toContinuousLinearMap) T

/-- Combined bi-translation extended Lipschitz seminorm `‖T‖_{λ,ρ} = max ‖T‖_λ ‖T‖_ρ` on
`BoundedSelfAdjoint (L2Group G)`. -/
noncomputable def biOpLipENorm (T : BoundedSelfAdjoint (L2Group G)) : ℝ≥0∞ :=
  max (leftOpLipENorm G T) (rightOpLipENorm G T)

/-- Extended left-translation Lipschitz seminorm `‖T‖_λ` on
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
noncomputable def leftOpLipENormTrunc (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) : ℝ≥0∞ :=
  actionLipENorm (fun g ↦ (leftConjTrunc G Λ g).toContinuousLinearMap) T

/-- Extended right-translation Lipschitz seminorm `‖T‖_ρ` on
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
noncomputable def rightOpLipENormTrunc (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) : ℝ≥0∞ :=
  actionLipENorm (fun g ↦ (rightConjTrunc G Λ g).toContinuousLinearMap) T

/-- Combined bi-translation extended Lipschitz seminorm `‖T‖_{λ,ρ}` on
`BoundedSelfAdjoint (peterWeylSubspace G Λ)`. -/
noncomputable def biOpLipENormTrunc (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) : ℝ≥0∞ :=
  max (leftOpLipENormTrunc G Λ T) (rightOpLipENormTrunc G Λ T)

variable {G}

/-- Definitional unfolding of `leftOpLipENorm`. -/
theorem leftOpLipENorm_def (T : BoundedSelfAdjoint (L2Group G)) :
    leftOpLipENorm G T =
      ⨆ (x : G) (y : G) (_ : x ≠ y),
        ENNReal.ofReal (‖leftConj G x T - leftConj G y T‖ / dist x y) := by
  rfl

/-- Definitional unfolding of `rightOpLipENorm`. -/
theorem rightOpLipENorm_def (T : BoundedSelfAdjoint (L2Group G)) :
    rightOpLipENorm G T =
      ⨆ (x : G) (y : G) (_ : x ≠ y),
        ENNReal.ofReal (‖rightConj G x T - rightConj G y T‖ / dist x y) := by
  rfl

/-- Definitional unfolding of `biOpLipENorm`. -/
theorem biOpLipENorm_def (T : BoundedSelfAdjoint (L2Group G)) :
    biOpLipENorm G T = max (leftOpLipENorm G T) (rightOpLipENorm G T) := by
  rfl

/-- Definitional unfolding of `leftOpLipENormTrunc`. -/
theorem leftOpLipENormTrunc_def (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    leftOpLipENormTrunc G Λ T =
      ⨆ (x : G) (y : G) (_ : x ≠ y),
        ENNReal.ofReal (‖leftConjTrunc G Λ x T - leftConjTrunc G Λ y T‖ / dist x y) := by
  rfl

/-- Definitional unfolding of `rightOpLipENormTrunc`. -/
theorem rightOpLipENormTrunc_def (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    rightOpLipENormTrunc G Λ T =
      ⨆ (x : G) (y : G) (_ : x ≠ y),
        ENNReal.ofReal (‖rightConjTrunc G Λ x T - rightConjTrunc G Λ y T‖ / dist x y) := by
  rfl

/-- Definitional unfolding of `biOpLipENormTrunc`. -/
theorem biOpLipENormTrunc_def (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    biOpLipENormTrunc G Λ T = max (leftOpLipENormTrunc G Λ T) (rightOpLipENormTrunc G Λ T) := by
  rfl

private theorem toCLM_leftConj_one :
    (leftConj G (1 : G)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (BoundedSelfAdjoint (L2Group G)) := by
  refine ContinuousLinearMap.ext fun T ↦ ?_
  simp [leftConj_one]

private theorem toCLM_rightConj_one :
    (rightConj G (1 : G)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (BoundedSelfAdjoint (L2Group G)) := by
  refine ContinuousLinearMap.ext fun T ↦ ?_
  simp [rightConj_one]

private theorem toCLM_leftConj_mul (g h : G) :
    (leftConj G (g * h)).toContinuousLinearMap =
      (leftConj G g).toContinuousLinearMap ∘L (leftConj G h).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun T ↦ ?_
  simp [leftConj_mul]

private theorem toCLM_rightConj_mul (g h : G) :
    (rightConj G (g * h)).toContinuousLinearMap =
      (rightConj G g).toContinuousLinearMap ∘L (rightConj G h).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun T ↦ ?_
  simp [rightConj_mul]

private theorem toCLM_leftConjTrunc_one (Λ : Finset (UnitaryDual G)) :
    (leftConjTrunc G Λ (1 : G)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (BoundedSelfAdjoint (peterWeylSubspace G Λ)) := by
  refine ContinuousLinearMap.ext fun T ↦ ?_
  simp [leftConjTrunc_one]

private theorem toCLM_rightConjTrunc_one (Λ : Finset (UnitaryDual G)) :
    (rightConjTrunc G Λ (1 : G)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (BoundedSelfAdjoint (peterWeylSubspace G Λ)) := by
  refine ContinuousLinearMap.ext fun T ↦ ?_
  simp [rightConjTrunc_one]

private theorem toCLM_leftConjTrunc_mul (Λ : Finset (UnitaryDual G)) (g h : G) :
    (leftConjTrunc G Λ (g * h)).toContinuousLinearMap =
      (leftConjTrunc G Λ g).toContinuousLinearMap ∘L
        (leftConjTrunc G Λ h).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun T ↦ ?_
  simp [leftConjTrunc_mul]

private theorem toCLM_rightConjTrunc_mul (Λ : Finset (UnitaryDual G)) (g h : G) :
    (rightConjTrunc G Λ (g * h)).toContinuousLinearMap =
      (rightConjTrunc G Λ g).toContinuousLinearMap ∘L
        (rightConjTrunc G Λ h).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun T ↦ ?_
  simp [rightConjTrunc_mul]

/-- `leftOpLipENorm` vanishes at `0`. -/
@[simp]
theorem leftOpLipENorm_zero : leftOpLipENorm G (0 : BoundedSelfAdjoint (L2Group G)) = 0 :=
  actionLipENorm_zero _

/-- `rightOpLipENorm` vanishes at `0`. -/
@[simp]
theorem rightOpLipENorm_zero : rightOpLipENorm G (0 : BoundedSelfAdjoint (L2Group G)) = 0 :=
  actionLipENorm_zero _

/-- `biOpLipENorm` vanishes at `0`. -/
@[simp]
theorem biOpLipENorm_zero : biOpLipENorm G (0 : BoundedSelfAdjoint (L2Group G)) = 0 := by
  simp [biOpLipENorm_def]

/-- `biOpLipENormTrunc` vanishes at `0`. -/
@[simp]
theorem biOpLipENormTrunc_zero (Λ : Finset (UnitaryDual G)) :
    biOpLipENormTrunc G Λ 0 = 0 := by
  simp [biOpLipENormTrunc_def, leftOpLipENormTrunc, rightOpLipENormTrunc]

/-- Subadditivity of `biOpLipENorm`. -/
theorem biOpLipENorm_add_le (S T : BoundedSelfAdjoint (L2Group G)) :
    biOpLipENorm G (S + T) ≤ biOpLipENorm G S + biOpLipENorm G T := by
  refine max_le ?_ ?_
  · exact (actionLipENorm_add_le _ S T).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (actionLipENorm_add_le _ S T).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Absolute real homogeneity of `biOpLipENorm`. -/
theorem biOpLipENorm_smul (r : ℝ) (T : BoundedSelfAdjoint (L2Group G)) :
    biOpLipENorm G (r • T) = ENNReal.ofReal |r| * biOpLipENorm G T := by
  simp only [biOpLipENorm_def, leftOpLipENorm, rightOpLipENorm, actionLipENorm_smul]
  exact (mul_max_of_nonneg _ _ (zero_le : 0 ≤ ENNReal.ofReal |r|)).symm

/-- Subadditivity of `biOpLipENormTrunc`. -/
theorem biOpLipENormTrunc_add_le (Λ : Finset (UnitaryDual G))
    (S T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    biOpLipENormTrunc G Λ (S + T) ≤ biOpLipENormTrunc G Λ S + biOpLipENormTrunc G Λ T := by
  refine max_le ?_ ?_
  · exact (actionLipENorm_add_le _ S T).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (actionLipENorm_add_le _ S T).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Absolute real homogeneity of `biOpLipENormTrunc`. -/
theorem biOpLipENormTrunc_smul (Λ : Finset (UnitaryDual G)) (r : ℝ)
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    biOpLipENormTrunc G Λ (r • T) = ENNReal.ofReal |r| * biOpLipENormTrunc G Λ T := by
  simp only [biOpLipENormTrunc_def, leftOpLipENormTrunc, rightOpLipENormTrunc, actionLipENorm_smul]
  exact (mul_max_of_nonneg _ _ (zero_le : 0 ≤ ENNReal.ofReal |r|)).symm

/-- Single-variable reduction of `leftOpLipENorm`. -/
theorem leftOpLipENorm_eq_biSup_ne_one (T : BoundedSelfAdjoint (L2Group G)) :
    leftOpLipENorm G T =
      ⨆ (x : G) (_ : x ≠ 1), ENNReal.ofReal (‖leftConj G x T - T‖ / dist 1 x) := by
  have h := actionLipENorm_eq_biSup_ne_one
    (α := fun g ↦ (leftConj G g).toContinuousLinearMap)
    (toCLM_leftConj_one (G := G)) (toCLM_leftConj_mul (G := G))
    (fun g S ↦ by simp [norm_leftConj]) T
  simpa [leftOpLipENorm] using h

/-- Single-variable reduction of `rightOpLipENorm`. -/
theorem rightOpLipENorm_eq_biSup_ne_one (T : BoundedSelfAdjoint (L2Group G)) :
    rightOpLipENorm G T =
      ⨆ (x : G) (_ : x ≠ 1), ENNReal.ofReal (‖rightConj G x T - T‖ / dist 1 x) := by
  have h := actionLipENorm_eq_biSup_ne_one
    (α := fun g ↦ (rightConj G g).toContinuousLinearMap)
    (toCLM_rightConj_one (G := G)) (toCLM_rightConj_mul (G := G))
    (fun g S ↦ by simp [norm_rightConj]) T
  simpa [rightOpLipENorm] using h

/-- `leftOpLipENorm` is invariant under both `leftConj` and `rightConj`. -/
theorem leftOpLipENorm_leftConj (g : G) (T : BoundedSelfAdjoint (L2Group G)) :
    leftOpLipENorm G (leftConj G g T) = leftOpLipENorm G T :=
  actionLipENorm_action_eq (toCLM_leftConj_one (G := G)) (toCLM_leftConj_mul (G := G)) g T

/-- `leftOpLipENorm` is invariant under `rightConj`. -/
theorem leftOpLipENorm_rightConj (g : G) (T : BoundedSelfAdjoint (L2Group G)) :
    leftOpLipENorm G (rightConj G g T) = leftOpLipENorm G T :=
  actionLipENorm_comm_isometry_eq (rightConj G g).toContinuousLinearMap
    (fun x S ↦ by simpa using DFunLike.congr_fun (leftConj_comp_rightConj (G := G) x g) S)
    (fun S ↦ norm_rightConj g S) T

/-- `rightOpLipENorm` is invariant under `rightConj`. -/
theorem rightOpLipENorm_rightConj (g : G) (T : BoundedSelfAdjoint (L2Group G)) :
    rightOpLipENorm G (rightConj G g T) = rightOpLipENorm G T :=
  actionLipENorm_action_eq (toCLM_rightConj_one (G := G)) (toCLM_rightConj_mul (G := G)) g T

/-- `rightOpLipENorm` is invariant under `leftConj`. -/
theorem rightOpLipENorm_leftConj (g : G) (T : BoundedSelfAdjoint (L2Group G)) :
    rightOpLipENorm G (leftConj G g T) = rightOpLipENorm G T :=
  actionLipENorm_comm_isometry_eq (leftConj G g).toContinuousLinearMap
    (fun x S ↦ by simpa using DFunLike.congr_fun (leftConj_comp_rightConj (G := G) g x).symm S)
    (fun S ↦ norm_leftConj g S) T

/-- `biOpLipENormTrunc` is invariant under both `leftConjTrunc` and `rightConjTrunc`. -/
theorem biOpLipENormTrunc_leftConjTrunc (Λ : Finset (UnitaryDual G)) (g : G)
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    biOpLipENormTrunc G Λ (leftConjTrunc G Λ g T) = biOpLipENormTrunc G Λ T := by
  rw [biOpLipENormTrunc_def, biOpLipENormTrunc_def]
  have hL : leftOpLipENormTrunc G Λ (leftConjTrunc G Λ g T) = leftOpLipENormTrunc G Λ T :=
    actionLipENorm_action_eq (toCLM_leftConjTrunc_one Λ) (toCLM_leftConjTrunc_mul Λ) g T
  have hR : rightOpLipENormTrunc G Λ (leftConjTrunc G Λ g T) = rightOpLipENormTrunc G Λ T :=
    actionLipENorm_comm_isometry_eq (leftConjTrunc G Λ g).toContinuousLinearMap
      (fun x S ↦ by
        simpa using DFunLike.congr_fun (leftConjTrunc_comp_rightConjTrunc Λ g x).symm S)
      (fun S ↦ norm_leftConjTrunc Λ g S) T
  rw [hL, hR]

/-- `biOpLipENormTrunc` is invariant under `rightConjTrunc`. -/
theorem biOpLipENormTrunc_rightConjTrunc (Λ : Finset (UnitaryDual G)) (g : G)
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    biOpLipENormTrunc G Λ (rightConjTrunc G Λ g T) = biOpLipENormTrunc G Λ T := by
  rw [biOpLipENormTrunc_def, biOpLipENormTrunc_def]
  have hL : leftOpLipENormTrunc G Λ (rightConjTrunc G Λ g T) = leftOpLipENormTrunc G Λ T :=
    actionLipENorm_comm_isometry_eq (rightConjTrunc G Λ g).toContinuousLinearMap
      (fun x S ↦ by
        simpa using DFunLike.congr_fun (leftConjTrunc_comp_rightConjTrunc Λ x g) S)
      (fun S ↦ norm_rightConjTrunc Λ g S) T
  have hR : rightOpLipENormTrunc G Λ (rightConjTrunc G Λ g T) = rightOpLipENormTrunc G Λ T :=
    actionLipENorm_action_eq (toCLM_rightConjTrunc_one Λ) (toCLM_rightConjTrunc_mul Λ) g T
  rw [hL, hR]

/-- Vanishing of `biOpLipENormTrunc G Λ T` is equivalent to `leftConjTrunc G Λ x T = T` and
`rightConjTrunc G Λ x T = T` for all `x ∈ G`. -/
theorem biOpLipENormTrunc_eq_zero_iff (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (peterWeylSubspace G Λ)) :
    biOpLipENormTrunc G Λ T = 0 ↔
      (∀ x : G, leftConjTrunc G Λ x T = T) ∧ (∀ x : G, rightConjTrunc G Λ x T = T) := by
  rw [biOpLipENormTrunc_def, ← bot_eq_zero, max_eq_bot, bot_eq_zero,
    leftOpLipENormTrunc, rightOpLipENormTrunc,
    actionLipENorm_eq_zero_iff (toCLM_leftConjTrunc_one Λ),
    actionLipENorm_eq_zero_iff (toCLM_rightConjTrunc_one Λ)]
  rfl

/-- Contractive equivariance bound for `leftOpLipENormTrunc` under `tauCompression`. -/
theorem leftOpLipENormTrunc_tauCompression_le (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (L2Group G)) :
    leftOpLipENormTrunc G Λ (tauCompression G Λ T) ≤ leftOpLipENorm G T :=
  actionLipENorm_map_le (tauCompression G Λ).toContinuousLinearMap
    (fun g S ↦ by simpa using DFunLike.congr_fun (tauCompression_comp_leftConj Λ g).symm S)
    (fun S ↦ (tauCompression G Λ).norm_map_le S) T

/-- Contractive equivariance bound for `rightOpLipENormTrunc` under `tauCompression`. -/
theorem rightOpLipENormTrunc_tauCompression_le (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (L2Group G)) :
    rightOpLipENormTrunc G Λ (tauCompression G Λ T) ≤ rightOpLipENorm G T :=
  actionLipENorm_map_le (tauCompression G Λ).toContinuousLinearMap
    (fun g S ↦ by simpa using DFunLike.congr_fun (tauCompression_comp_rightConj Λ g).symm S)
    (fun S ↦ (tauCompression G Λ).norm_map_le S) T

/-- Contractive equivariance bound `‖τ_Λ(T)‖_{λ,ρ} ≤ ‖T‖_{λ,ρ}` under spectral compression. -/
theorem biOpLipENormTrunc_tauCompression_le (Λ : Finset (UnitaryDual G))
    (T : BoundedSelfAdjoint (L2Group G)) :
    biOpLipENormTrunc G Λ (tauCompression G Λ T) ≤ biOpLipENorm G T :=
  max_le_max (leftOpLipENormTrunc_tauCompression_le Λ T)
    (rightOpLipENormTrunc_tauCompression_le Λ T)

/-- Difference bound `‖leftConjTrunc G Λ x⁻¹ T - T‖ ≤ (leftOpLipENormTrunc G Λ T).toReal * dist 1 x`
when `leftOpLipENormTrunc G Λ T < ⊤`. -/
theorem norm_leftConjTrunc_inv_sub_le (Λ : Finset (UnitaryDual G))
    {T : BoundedSelfAdjoint (peterWeylSubspace G Λ)} (hT : leftOpLipENormTrunc G Λ T < ⊤)
    (x : G) :
    ‖leftConjTrunc G Λ x⁻¹ T - T‖ ≤ (leftOpLipENormTrunc G Λ T).toReal * dist 1 x :=
  norm_action_inv_sub_self_le_of_actionLipENorm_lt_top (toCLM_leftConjTrunc_one Λ) hT x

end OperatorLipENorms

/-! ### Continuous function embedding `mulSelfAdjoint` and Haar averaging on `𝓑(H_Λ)_{sa}` -/

section MultiplicationEmbeddingAndHaarAveraging

variable {G : Type*} [Group G] [MetricSpace G] [IsBiInvariantMetric G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Self-adjoint pointwise multiplication operator `M_f` on `L²(G)` induced by `f : C(G, ℝ)`,
viewed as an element of `BoundedSelfAdjoint (L2Group G)`. -/
noncomputable def mulSelfAdjoint (f : C(G, ℝ)) : BoundedSelfAdjoint (L2Group G) :=
  ⟨mulContinuousMap f, isSelfAdjoint_mulContinuousMap f⟩

/-- Definitional unfolding of `mulSelfAdjoint`. -/
theorem mulSelfAdjoint_def (f : C(G, ℝ)) :
    mulSelfAdjoint f = ⟨mulContinuousMap f, isSelfAdjoint_mulContinuousMap f⟩ := by
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_mulSelfAdjoint (f : C(G, ℝ)) :
    (mulSelfAdjoint f).toContinuousLinearMap = mulContinuousMap f :=
  rfl

@[simp]
theorem mulSelfAdjoint_zero : mulSelfAdjoint (0 : C(G, ℝ)) = 0 :=
  BoundedSelfAdjoint.ext (mulContinuousMap_zero)

@[simp]
theorem mulSelfAdjoint_one : mulSelfAdjoint (1 : C(G, ℝ)) = 1 :=
  BoundedSelfAdjoint.ext (mulContinuousMap_one)

theorem mulSelfAdjoint_add (f g : C(G, ℝ)) :
    mulSelfAdjoint (f + g) = mulSelfAdjoint f + mulSelfAdjoint g :=
  BoundedSelfAdjoint.ext (mulContinuousMap_add f g)

theorem mulSelfAdjoint_sub (f g : C(G, ℝ)) :
    mulSelfAdjoint (f - g) = mulSelfAdjoint f - mulSelfAdjoint g :=
  BoundedSelfAdjoint.ext (mulContinuousMap_sub f g)

theorem mulSelfAdjoint_neg (f : C(G, ℝ)) :
    mulSelfAdjoint (-f) = -mulSelfAdjoint f :=
  BoundedSelfAdjoint.ext (mulContinuousMap_neg f)

theorem mulSelfAdjoint_smul (r : ℝ) (f : C(G, ℝ)) :
    mulSelfAdjoint (r • f) = r • mulSelfAdjoint f :=
  BoundedSelfAdjoint.ext (mulContinuousMap_smul r f)

/-- `mulSelfAdjoint` is isometric from `C(G, ℝ)` into `BoundedSelfAdjoint (L2Group G)`. -/
@[simp]
theorem norm_mulSelfAdjoint (f : C(G, ℝ)) : ‖mulSelfAdjoint f‖ = ‖f‖ :=
  norm_mulContinuousMap f

/-- `mulSelfAdjoint` preserves and reflects nonnegativity: `0 ≤ f ↔ 0 ≤ mulSelfAdjoint f`. -/
@[simp]
theorem nonneg_mulSelfAdjoint_iff (f : C(G, ℝ)) : 0 ≤ mulSelfAdjoint f ↔ 0 ≤ f := by
  rw [BoundedSelfAdjoint.nonneg_iff, toContinuousLinearMap_mulSelfAdjoint]
  exact (nonneg_iff_re_inner_mulContinuousMap_nonneg f).symm

/-- `mulSelfAdjoint` is an order embedding: `f ≤ g ↔ mulSelfAdjoint f ≤ mulSelfAdjoint g`. -/
@[simp]
theorem mulSelfAdjoint_le_mulSelfAdjoint_iff (f g : C(G, ℝ)) :
    mulSelfAdjoint f ≤ mulSelfAdjoint g ↔ f ≤ g := by
  rw [← sub_nonneg, ← mulSelfAdjoint_sub, nonneg_mulSelfAdjoint_iff,
    ContinuousMap.le_def, ContinuousMap.le_def]
  simp [sub_nonneg]

/-- Intertwining of `leftConj` with left translation on `C(G, ℝ)`:
`leftConj G g (mulSelfAdjoint f) = mulSelfAdjoint (f.comp (ContinuousMap.mulLeft g⁻¹))`. -/
theorem leftConj_mulSelfAdjoint (g : G) (f : C(G, ℝ)) :
    leftConj G g (mulSelfAdjoint f) = mulSelfAdjoint (f.comp (ContinuousMap.mulLeft g⁻¹)) :=
  BoundedSelfAdjoint.ext (leftRegularOp_comp_mulContinuousMap_comp_adjoint g f)

/-- Intertwining of `rightConj` with right translation on `C(G, ℝ)`:
`rightConj G g (mulSelfAdjoint f) = mulSelfAdjoint (f.comp (ContinuousMap.mulRight g))`. -/
theorem rightConj_mulSelfAdjoint (g : G) (f : C(G, ℝ)) :
    rightConj G g (mulSelfAdjoint f) = mulSelfAdjoint (f.comp (ContinuousMap.mulRight g)) :=
  BoundedSelfAdjoint.ext (rightRegularOp_comp_mulContinuousMap_comp_adjoint g f)

/-- Equality of `leftOpLipENorm (mulSelfAdjoint f)` with the metric Lipschitz constant of `f`
in `ℝ≥0∞`. -/
theorem leftOpLipENorm_mulSelfAdjoint (f : C(G, ℝ)) :
    leftOpLipENorm G (mulSelfAdjoint f) =
      ⨆ (x : G) (y : G) (_ : x ≠ y), ENNReal.ofReal (|f x - f y| / dist x y) := by
  rw [leftOpLipENorm_def]
  have hnorm (x y : G) :
      ‖leftConj G x (mulSelfAdjoint f) - leftConj G y (mulSelfAdjoint f)‖ =
        ‖f.comp (ContinuousMap.mulLeft x⁻¹) - f.comp (ContinuousMap.mulLeft y⁻¹)‖ := by
    rw [leftConj_mulSelfAdjoint, leftConj_mulSelfAdjoint, ← mulSelfAdjoint_sub,
      norm_mulSelfAdjoint]
  simp_rw [hnorm]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun g₁ g₂ ↦ iSup_le fun hg ↦ ?_
    have hdpos : 0 < dist g₁ g₂ := dist_pos.mpr hg
    rw [ENNReal.ofReal_div_of_pos hdpos, ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.ofReal_pos.mpr hdpos).ne') (Or.inl ENNReal.ofReal_ne_top)]
    set B : ℝ≥0∞ :=
      (⨆ (x : G) (y : G) (_ : x ≠ y), ENNReal.ofReal (|f x - f y| / dist x y)) *
        ENNReal.ofReal (dist g₁ g₂)
    have hpt : ∀ z : G,
        ENNReal.ofReal ‖(f.comp (ContinuousMap.mulLeft g₁⁻¹) -
            f.comp (ContinuousMap.mulLeft g₂⁻¹)) z‖ ≤ B := by
      intro z
      have hne : g₁⁻¹ * z ≠ g₂⁻¹ * z := by
        intro heq
        exact hg (inv_injective (mul_right_cancel heq))
      have hdist : dist (g₁⁻¹ * z) (g₂⁻¹ * z) = dist g₁ g₂ := by
        rw [IsBiInvariantMetric.dist_mul_right, dist_inv_inv]
      have hratio : ENNReal.ofReal (|f (g₁⁻¹ * z) - f (g₂⁻¹ * z)| / dist (g₁⁻¹ * z) (g₂⁻¹ * z)) ≤
          ⨆ (x : G) (y : G) (_ : x ≠ y), ENNReal.ofReal (|f x - f y| / dist x y) :=
        le_iSup₂_of_le (g₁⁻¹ * z) (g₂⁻¹ * z) (le_iSup_of_le hne le_rfl)
      have hle' : ENNReal.ofReal |f (g₁⁻¹ * z) - f (g₂⁻¹ * z)| ≤ B := by
        calc
          ENNReal.ofReal |f (g₁⁻¹ * z) - f (g₂⁻¹ * z)|
            = ENNReal.ofReal (|f (g₁⁻¹ * z) - f (g₂⁻¹ * z)| / dist (g₁⁻¹ * z) (g₂⁻¹ * z) *
                dist g₁ g₂) := by
                rw [hdist, div_mul_cancel₀ _ hdpos.ne']
          _ = ENNReal.ofReal (|f (g₁⁻¹ * z) - f (g₂⁻¹ * z)| / dist (g₁⁻¹ * z) (g₂⁻¹ * z)) *
                ENNReal.ofReal (dist g₁ g₂) :=
              ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) dist_nonneg)
          _ ≤ B := mul_le_mul_left hratio _
      simpa [Real.norm_eq_abs] using hle'
    by_cases hB : B = ⊤
    · simp [hB]
    · rw [ENNReal.ofReal_le_iff_le_toReal hB, ContinuousMap.norm_le _ ENNReal.toReal_nonneg]
      intro z
      exact (ENNReal.ofReal_le_iff_le_toReal hB).mp (hpt z)
  · refine iSup₂_le fun x y ↦ iSup_le fun hxy ↦ ?_
    have hne : x⁻¹ ≠ y⁻¹ := fun heq ↦ hxy (inv_injective heq)
    have hdist : dist x⁻¹ y⁻¹ = dist x y := dist_inv_inv x y
    have hval : |f x - f y| ≤
        ‖f.comp (ContinuousMap.mulLeft (x⁻¹)⁻¹) - f.comp (ContinuousMap.mulLeft (y⁻¹)⁻¹)‖ := by
      have heval : |f x - f y| =
          ‖(f.comp (ContinuousMap.mulLeft (x⁻¹)⁻¹) -
            f.comp (ContinuousMap.mulLeft (y⁻¹)⁻¹)) 1‖ := by
        simp [Real.norm_eq_abs]
      rw [heval]
      exact ContinuousMap.norm_coe_le_norm _ 1
    have hquot : |f x - f y| / dist x y ≤
        ‖f.comp (ContinuousMap.mulLeft (x⁻¹)⁻¹) - f.comp (ContinuousMap.mulLeft (y⁻¹)⁻¹)‖ /
          dist x⁻¹ y⁻¹ := by
      rw [hdist]
      exact div_le_div_of_nonneg_right hval dist_nonneg
    exact (ENNReal.ofReal_le_ofReal hquot).trans (le_iSup₂_of_le x⁻¹ y⁻¹ (le_iSup_of_le hne le_rfl))

/-- Equality of `rightOpLipENorm (mulSelfAdjoint f)` with the metric Lipschitz constant of `f`
in `ℝ≥0∞`. -/
theorem rightOpLipENorm_mulSelfAdjoint (f : C(G, ℝ)) :
    rightOpLipENorm G (mulSelfAdjoint f) =
      ⨆ (x : G) (y : G) (_ : x ≠ y), ENNReal.ofReal (|f x - f y| / dist x y) := by
  rw [rightOpLipENorm_def]
  have hnorm (x y : G) :
      ‖rightConj G x (mulSelfAdjoint f) - rightConj G y (mulSelfAdjoint f)‖ =
        ‖f.comp (ContinuousMap.mulRight x) - f.comp (ContinuousMap.mulRight y)‖ := by
    rw [rightConj_mulSelfAdjoint, rightConj_mulSelfAdjoint, ← mulSelfAdjoint_sub,
      norm_mulSelfAdjoint]
  simp_rw [hnorm]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun g₁ g₂ ↦ iSup_le fun hg ↦ ?_
    have hdpos : 0 < dist g₁ g₂ := dist_pos.mpr hg
    rw [ENNReal.ofReal_div_of_pos hdpos, ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.ofReal_pos.mpr hdpos).ne') (Or.inl ENNReal.ofReal_ne_top)]
    set B : ℝ≥0∞ :=
      (⨆ (x : G) (y : G) (_ : x ≠ y), ENNReal.ofReal (|f x - f y| / dist x y)) *
        ENNReal.ofReal (dist g₁ g₂)
    have hpt : ∀ z : G,
        ENNReal.ofReal ‖(f.comp (ContinuousMap.mulRight g₁) -
            f.comp (ContinuousMap.mulRight g₂)) z‖ ≤ B := by
      intro z
      have hne : z * g₁ ≠ z * g₂ := fun heq ↦ hg (mul_left_cancel heq)
      have hdist : dist (z * g₁) (z * g₂) = dist g₁ g₂ :=
        IsBiInvariantMetric.dist_mul_left z g₁ g₂
      have hratio : ENNReal.ofReal (|f (z * g₁) - f (z * g₂)| / dist (z * g₁) (z * g₂)) ≤
          ⨆ (x : G) (y : G) (_ : x ≠ y), ENNReal.ofReal (|f x - f y| / dist x y) :=
        le_iSup₂_of_le (z * g₁) (z * g₂) (le_iSup_of_le hne le_rfl)
      have hle' : ENNReal.ofReal |f (z * g₁) - f (z * g₂)| ≤ B := by
        calc
          ENNReal.ofReal |f (z * g₁) - f (z * g₂)|
            = ENNReal.ofReal (|f (z * g₁) - f (z * g₂)| / dist (z * g₁) (z * g₂) *
                dist g₁ g₂) := by
                rw [hdist, div_mul_cancel₀ _ hdpos.ne']
          _ = ENNReal.ofReal (|f (z * g₁) - f (z * g₂)| / dist (z * g₁) (z * g₂)) *
                ENNReal.ofReal (dist g₁ g₂) :=
              ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) dist_nonneg)
          _ ≤ B := mul_le_mul_left hratio _
      simpa [Real.norm_eq_abs] using hle'
    by_cases hB : B = ⊤
    · simp [hB]
    · rw [ENNReal.ofReal_le_iff_le_toReal hB, ContinuousMap.norm_le _ ENNReal.toReal_nonneg]
      intro z
      exact (ENNReal.ofReal_le_iff_le_toReal hB).mp (hpt z)
  · refine iSup₂_le fun x y ↦ iSup_le fun hxy ↦ ?_
    have hval : |f x - f y| ≤
        ‖f.comp (ContinuousMap.mulRight x) - f.comp (ContinuousMap.mulRight y)‖ := by
      have heval : |f x - f y| =
          ‖(f.comp (ContinuousMap.mulRight x) - f.comp (ContinuousMap.mulRight y)) 1‖ := by
        simp [Real.norm_eq_abs]
      rw [heval]
      exact ContinuousMap.norm_coe_le_norm _ 1
    have hquot : |f x - f y| / dist x y ≤
        ‖f.comp (ContinuousMap.mulRight x) - f.comp (ContinuousMap.mulRight y)‖ / dist x y :=
      div_le_div_of_nonneg_right hval dist_nonneg
    exact (ENNReal.ofReal_le_ofReal hquot).trans (le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl))

/-- For any `f : C(G, ℝ)`, `biOpLipENorm G (mulSelfAdjoint f)` coincides with `leftOpLipENorm`,
`rightOpLipENorm`, and the metric Lipschitz constant of `f` in `ℝ≥0∞`. -/
theorem biOpLipENorm_mulSelfAdjoint (f : C(G, ℝ)) :
    biOpLipENorm G (mulSelfAdjoint f) =
      ⨆ (x : G) (y : G) (_ : x ≠ y), ENNReal.ofReal (|f x - f y| / dist x y) := by
  rw [biOpLipENorm_def, leftOpLipENorm_mulSelfAdjoint, rightOpLipENorm_mulSelfAdjoint, max_self]

/-- **Haar operator-norm averaging estimate** on `BoundedSelfAdjoint (peterWeylSubspace G Λ)`:
for `f : C(G, ℝ)`, letting `T := tauCompression G Λ (mulSelfAdjoint f)` and `c := ∫ f dμ`,
if `leftOpLipENormTrunc G Λ T < ⊤`, then
`‖T - scalarOrderUnitHom _ c‖ ≤ (leftOpLipENormTrunc G Λ T).toReal * ∫ x : G, dist 1 x dμ`. -/
theorem norm_tauCompression_mulSelfAdjoint_sub_scalarOrderUnitHom_le
    (Λ : Finset (UnitaryDual G)) (f : C(G, ℝ))
    (hT : leftOpLipENormTrunc G Λ (tauCompression G Λ (mulSelfAdjoint f)) < ⊤) :
    ‖tauCompression G Λ (mulSelfAdjoint f) -
        scalarOrderUnitHom (BoundedSelfAdjoint (peterWeylSubspace G Λ))
          (∫ z : G, f z ∂TauCeti.haarProb G)‖ ≤
      (leftOpLipENormTrunc G Λ (tauCompression G Λ (mulSelfAdjoint f))).toReal *
        ∫ x : G, dist (1 : G) x ∂TauCeti.haarProb G := by
  set T : BoundedSelfAdjoint (peterWeylSubspace G Λ) := tauCompression G Λ (mulSelfAdjoint f)
  set c : ℝ := ∫ z : G, f z ∂TauCeti.haarProb G
  set L : ℝ := (leftOpLipENormTrunc G Λ T).toReal
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have hdist_cont : Continuous fun x : G ↦ dist (1 : G) x := continuous_const.dist continuous_id
  have hdist_int : Integrable (fun x : G ↦ dist (1 : G) x) (TauCeti.haarProb G) :=
    hdist_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound : 0 ≤ L * ∫ x : G, dist (1 : G) x ∂TauCeti.haarProb G :=
    mul_nonneg hL_nonneg (integral_nonneg fun _ ↦ dist_nonneg)
  refine (BoundedSelfAdjoint.norm_le_iff_forall_abs_re_inner_le hbound).2 fun ψ ↦ ?_
  have hre_inner_eq (x : G) :
      (⟪ContinuousLinearMap.adjoint (leftRegularOp G x) (ψ : L2Group G),
          mulContinuousMap f
            (ContinuousLinearMap.adjoint (leftRegularOp G x) (ψ : L2Group G))⟫_ℂ).re =
        (⟪ψ, (leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ).re := by
    have hrhs : (⟪ψ, (leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ).re =
        (⟪leftRegularOpTrunc G Λ x⁻¹ ψ,
          T.toContinuousLinearMap (leftRegularOpTrunc G Λ x⁻¹ ψ)⟫_ℂ).re := by
      rw [leftConjTrunc_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, adjoint_leftRegularOpTrunc]
    rw [hrhs, show T = tauCompression G Λ (mulSelfAdjoint f) from rfl,
      inner_tauCompression_apply, coe_leftRegularOpTrunc_apply,
      toContinuousLinearMap_mulSelfAdjoint, adjoint_leftRegularOp]
  have hint_left :
      ∫ x : G, (⟪ψ, (leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ).re
          ∂TauCeti.haarProb G =
        c * ‖(ψ : L2Group G)‖ ^ 2 := by
    simp_rw [← hre_inner_eq]
    exact integral_re_inner_adjoint_leftRegularOp_mulContinuousMap f (ψ : L2Group G)
  have hconst_int :
      ∫ _ : G, (⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re ∂TauCeti.haarProb G =
        (⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re := by
    simp [integral_const, probReal_univ]
  have hcont_left :
      Continuous fun x : G ↦ (⟪ψ, (leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ).re := by
    have hcont_orbit : Continuous fun x : G ↦ leftRegularOp G x⁻¹ (ψ : L2Group G) := by
      simp_rw [leftRegularOp_def]
      exact (TauCeti.continuous_leftRegularLp_apply (ψ : L2Group G)).comp continuous_inv
    have hcont_rhs : Continuous fun x : G ↦
        (⟪leftRegularOp G x⁻¹ (ψ : L2Group G),
          mulContinuousMap f (leftRegularOp G x⁻¹ (ψ : L2Group G))⟫_ℂ).re :=
      Complex.continuous_re.comp
        (hcont_orbit.inner ((mulContinuousMap f).continuous.comp hcont_orbit))
    refine hcont_rhs.congr fun x ↦ ?_
    rw [← hre_inner_eq, adjoint_leftRegularOp]
  have hint_integrable :
      Integrable (fun x : G ↦ (⟪ψ, (leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ).re)
        (TauCeti.haarProb G) :=
    hcont_left.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sub :
      (⟪ψ, (T - scalarOrderUnitHom (BoundedSelfAdjoint (peterWeylSubspace G Λ))
          c).toContinuousLinearMap ψ⟫_ℂ).re =
        ∫ x : G, ((⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re -
            (⟪ψ, (leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ).re)
          ∂TauCeti.haarProb G := by
    rw [integral_sub (integrable_const _) hint_integrable, hconst_int, hint_left]
    have hself : (⟪ψ, ψ⟫_ℂ).re = ‖(ψ : L2Group G)‖ ^ 2 := by
      simpa [Submodule.norm_coe] using inner_self_eq_norm_sq (𝕜 := ℂ) ψ
    rw [BoundedSelfAdjoint.toContinuousLinearMap_sub, sub_apply,
      inner_sub_right, Complex.sub_re, BoundedSelfAdjoint.toContinuousLinearMap_scalarOrderUnitHom,
      smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hself]
  have hpt_le (x : G) :
      ‖(⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re -
          (⟪ψ, (leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ).re‖ ≤
        (L * dist (1 : G) x) * ‖ψ‖ ^ 2 := by
    have hre_diff :
        (⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re -
            (⟪ψ, (leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ).re =
          (⟪ψ, (T - leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ).re := by
      rw [BoundedSelfAdjoint.toContinuousLinearMap_sub, sub_apply,
        inner_sub_right, Complex.sub_re]
    rw [Real.norm_eq_abs, hre_diff]
    calc
      |(⟪ψ, (T - leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ).re|
        ≤ ‖⟪ψ, (T - leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ‖ :=
            Complex.abs_re_le_norm _
      _ ≤ ‖ψ‖ * ‖(T - leftConjTrunc G Λ x T).toContinuousLinearMap ψ‖ :=
            norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (‖T - leftConjTrunc G Λ x T‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left
              ((T - leftConjTrunc G Λ x T).toContinuousLinearMap.le_opNorm ψ) (norm_nonneg ψ)
      _ = ‖leftConjTrunc G Λ x T - T‖ * ‖ψ‖ ^ 2 := by
            rw [norm_sub_rev]; ring
      _ ≤ (L * dist (1 : G) x) * ‖ψ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (norm_action_sub_self_le_of_actionLipENorm_lt_top (toCLM_leftConjTrunc_one Λ) hT x)
              (sq_nonneg ‖ψ‖)
  have hint_norm_le :
      ‖∫ x : G, ((⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re -
          (⟪ψ, (leftConjTrunc G Λ x T).toContinuousLinearMap ψ⟫_ℂ).re)
        ∂TauCeti.haarProb G‖ ≤
        ∫ x : G, (L * dist (1 : G) x) * ‖ψ‖ ^ 2 ∂TauCeti.haarProb G :=
    norm_integral_le_of_norm_le ((hdist_int.const_mul L).mul_const (‖ψ‖ ^ 2))
      (Eventually.of_forall hpt_le)
  rw [← Real.norm_eq_abs, hint_sub]
  refine hint_norm_le.trans_eq ?_
  rw [integral_mul_const, integral_const_mul]

/-- **Constant-symbol characterization on `𝓑(H_Λ)_{sa}`**: if
`T := tauCompression G Λ (mulSelfAdjoint f)` is invariant under `leftConjTrunc G Λ x` for all
`x : G`, then `T = scalarOrderUnitHom _ (∫ z : G, f z ∂TauCeti.haarProb G)`. -/
theorem tauCompression_mulSelfAdjoint_eq_scalarOrderUnitHom_of_forall_leftConjTrunc_eq
    (Λ : Finset (UnitaryDual G)) (f : C(G, ℝ))
    (hinv : ∀ x : G, leftConjTrunc G Λ x (tauCompression G Λ (mulSelfAdjoint f)) =
      tauCompression G Λ (mulSelfAdjoint f)) :
    tauCompression G Λ (mulSelfAdjoint f) =
      scalarOrderUnitHom (BoundedSelfAdjoint (peterWeylSubspace G Λ))
        (∫ z : G, f z ∂TauCeti.haarProb G) := by
  have hzero : leftOpLipENormTrunc G Λ (tauCompression G Λ (mulSelfAdjoint f)) = 0 :=
    (actionLipENorm_eq_zero_iff (toCLM_leftConjTrunc_one Λ) _).2 hinv
  have hlt : leftOpLipENormTrunc G Λ (tauCompression G Λ (mulSelfAdjoint f)) < ⊤ := by
    rw [hzero]
    simp
  have hle := norm_tauCompression_mulSelfAdjoint_sub_scalarOrderUnitHom_le Λ f hlt
  rw [hzero, ENNReal.toReal_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end MultiplicationEmbeddingAndHaarAveraging

end Papers.arxiv_2310_14733

