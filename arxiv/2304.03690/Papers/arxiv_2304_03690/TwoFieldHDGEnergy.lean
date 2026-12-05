module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jau-Uei Chen, Shinhoo Kang, Tan Bui-Thanh,
   John N. Shadid, "Unified $hp$-HDG Frameworks for Friedrichs' PDE systems", arXiv:2304.03690,
   https://arxiv.org/abs/2304.03690v1, DOI: https://doi.org/10.1016/j.camwa.2023.12.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03690.TwoFieldHDGBasic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Two-Field $hp$-HDG Conservation Laws and Local/Global Energy Identities

This module establishes local and global discrete conservation laws together with cell-level,
local, and global energy identities for the two-field $hp$-HDG scheme on split-sided mortar
meshes, proved under standard Lean axioms:

* `constTraceSpace`, `twoField_local_conservation_sigma`, `twoField_local_conservation_u`, and
  `twoField_global_conservation`: local and global discrete conservation laws.
* `twoFieldCellQuadForm`, `twoFieldGlobalEnergyRHS`: cell volume quadratic energy functional and
  global volume-plus-skeleton quadratic energy functional.
* `twoField_cell_energy_eq` and `twoField_local_energy_eq`: elementwise Gauss--Green integration
  by parts and local energy balance when `uHat = 0`.
* `twoField_global_energy_eq_of_dirichlet_zero` and `twoField_global_energy_eq`: global energy
  balance for primal states with vanishing Dirichlet trace and for homogeneous global solutions.

## Source correspondence

Corresponds to `arXiv:2304.03690v1`, Section 3.3.2 (`lem:Fds_two_local_consrv`, `eq:IBP1_Ref`,
`eq:IBP2_Ref`, `eq:id1_Ref`, `eq:Fds_two_full_hp_hdg_localproof2`, and
`eq:Fds_two_full_hp_hdg_globalproof2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti
open scoped MatrixOrder Topology Matrix.Norms.Elementwise

namespace Papers.arxiv_2304_03690

open Matrix

section EnergyIdentities

variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- Cell volume quadratic form `(1/2) ∫_K ((G_tot + G_totᵀ + div A_tot)(σ_K, u_K)) · (σ_K, u_K)`. -/
abbrev twoFieldCellQuadForm (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (K : Cell)
    (σK : PolyVec d (M.cellDeg K) mSigma) (uK : PolyVec d (M.cellDeg K) mU) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (M.cell K).openSet,
    ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ + matDiv sys.toOneField.A x) *ᵥ
      Sum.elim (evalPolyVec σK x) (evalPolyVec uK x)) ⬝ᵥ
      Sum.elim (evalPolyVec σK x) (evalPolyVec uK x)

theorem twoFieldCellQuadForm_def (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (K : Cell)
    (σK : PolyVec d (M.cellDeg K) mSigma) (uK : PolyVec d (M.cellDeg K) mU) :
    twoFieldCellQuadForm M sys K σK uK =
      (1 / 2 : ℝ) * ∫ x in (M.cell K).openSet,
        ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ + matDiv sys.toOneField.A x) *ᵥ
          Sum.elim (evalPolyVec σK x) (evalPolyVec uK x)) ⬝ᵥ
          Sum.elim (evalPolyVec σK x) (evalPolyVec uK x) := by rfl

/-- Global volume-plus-skeleton quadratic energy sum for the two-field $hp$-HDG scheme. -/
abbrev twoFieldGlobalEnergyRHS [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU) : ℝ :=
  (∑ K : Cell, twoFieldCellQuadForm M sys K (σ K) (u K)) +
    (∑ e : IntMortar,
      (M.mortarL2Inner (Sum.inl e)
        (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
          ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)) x.1 +
          T (M.intLeftCell e) (M.intLeftFacet e) x.1) *ᵥ
          (evalPolyVec (u (M.intLeftCell e)) x.1 - (uHat (Sum.inl e)).1 x))
        (fun x ↦ evalPolyVec (u (M.intLeftCell e)) x.1 - (uHat (Sum.inl e)).1 x) +
      M.mortarL2Inner (Sum.inl e)
        (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
          ((M.cell (M.intRightCell e)).normal (M.intRightFacet e)) x.1 +
          T (M.intRightCell e) (M.intRightFacet e) x.1) *ᵥ
          (evalPolyVec (u (M.intRightCell e)) x.1 - (uHat (Sum.inl e)).1 x))
        (fun x ↦ evalPolyVec (u (M.intRightCell e)) x.1 - (uHat (Sum.inl e)).1 x))) +
    (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
          ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1 +
          T (M.bdryCell e) (M.bdryFacet e) x.1) *ᵥ evalPolyVec (u (M.bdryCell e)) x.1)
        (fun x ↦ evalPolyVec (u (M.bdryCell e)) x.1)
    else
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
          ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1 +
          T (M.bdryCell e) (M.bdryFacet e) x.1) *ᵥ
          (evalPolyVec (u (M.bdryCell e)) x.1 - (uHat (Sum.inr e)).1 x))
        (fun x ↦ evalPolyVec (u (M.bdryCell e)) x.1 - (uHat (Sum.inr e)).1 x) +
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
          ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1 +
          ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ)) *ᵥ ((uHat (Sum.inr e)).1 x))
        ((uHat (Sum.inr e)).1))

theorem twoFieldGlobalEnergyRHS_def [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU) :
    twoFieldGlobalEnergyRHS M sys T ρ σ u uHat =
      (∑ K : Cell, twoFieldCellQuadForm M sys K (σ K) (u K)) +
        (∑ e : IntMortar,
          (M.mortarL2Inner (Sum.inl e)
            (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
              ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)) x.1 +
              T (M.intLeftCell e) (M.intLeftFacet e) x.1) *ᵥ
              (evalPolyVec (u (M.intLeftCell e)) x.1 - (uHat (Sum.inl e)).1 x))
            (fun x ↦ evalPolyVec (u (M.intLeftCell e)) x.1 - (uHat (Sum.inl e)).1 x) +
          M.mortarL2Inner (Sum.inl e)
            (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
              ((M.cell (M.intRightCell e)).normal (M.intRightFacet e)) x.1 +
              T (M.intRightCell e) (M.intRightFacet e) x.1) *ᵥ
              (evalPolyVec (u (M.intRightCell e)) x.1 - (uHat (Sum.inl e)).1 x))
            (fun x ↦ evalPolyVec (u (M.intRightCell e)) x.1 - (uHat (Sum.inl e)).1 x))) +
        (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then
          M.mortarL2Inner (Sum.inr e)
            (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
              ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1 +
              T (M.bdryCell e) (M.bdryFacet e) x.1) *ᵥ evalPolyVec (u (M.bdryCell e)) x.1)
            (fun x ↦ evalPolyVec (u (M.bdryCell e)) x.1)
        else
          M.mortarL2Inner (Sum.inr e)
            (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
              ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1 +
              T (M.bdryCell e) (M.bdryFacet e) x.1) *ᵥ
              (evalPolyVec (u (M.bdryCell e)) x.1 - (uHat (Sum.inr e)).1 x))
            (fun x ↦ evalPolyVec (u (M.bdryCell e)) x.1 - (uHat (Sum.inr e)).1 x) +
          M.mortarL2Inner (Sum.inr e)
            (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
              ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1 +
              ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ)) *ᵥ ((uHat (Sum.inr e)).1 x))
            ((uHat (Sum.inr e)).1)) := by rfl

section EnergyHelpers

private lemma continuousOn_evalPolyVec {deg m : ℕ} (K : PolyhedralCell d) (u : PolyVec d deg m) :
    ContinuousOn (evalPolyVec u) K.closedSet :=
  (contDiff_evalPolyVec (n := 0) u).continuous.continuousOn

private lemma continuousOn_partialDeriv_evalPolyVec {deg m : ℕ} (K : PolyhedralCell d)
    (k : Fin d) (w : PolyVec d deg m) :
    ContinuousOn (partialDeriv k (evalPolyVec w)) K.closedSet := by
  rw [show partialDeriv k (evalPolyVec w) = evalPolyVec (pderivPolyVec k w) from
    funext fun x ↦ partialDeriv_evalPolyVec k w x]
  exact continuousOn_evalPolyVec K _

private lemma continuousOn_matMul {m n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hA : ContinuousOn A s) (hu : ContinuousOn u s) : ContinuousOn (fun x ↦ A x *ᵥ u x) s :=
  continuousOn_pi.2 fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    ((continuousOn_pi.1 ((continuousOn_pi.1 hA) i) j).mul (continuousOn_pi.1 hu j))

private lemma continuousOn_transpose_field {m n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ} (hA : ContinuousOn A s) :
    ContinuousOn (fun x ↦ (A x)ᵀ) s :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
    continuousOn_pi.1 ((continuousOn_pi.1 hA) j) i

private lemma continuousOn_dot {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun x ↦ f x ⬝ᵥ g x) s :=
  continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuousOn_pi.1 hf i).mul (continuousOn_pi.1 hg i)

private lemma continuousOn_facetFluxU_poly
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    {T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ}
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (K : Cell) (f : Fin (M.cell K).numFacets) (σ : PolyVec d (M.cellDeg K) mSigma)
    (u : PolyVec d (M.cellDeg K) mU) {deg : ℕ} (pHat : PolyVec d deg mU) :
    ContinuousOn (fun x ↦ twoFieldFacetFluxU M sys T K f σ u (evalPolyVec pHat x) x)
      (M.cell K).closedSet := by
  simp only [twoFieldHDGFluxU_def, twoFieldNormalB_def, twoFieldNormalC_def]
  have hu := continuousOn_evalPolyVec (M.cell K) u
  exact ((continuousOn_matMul (continuousOn_transpose_field (hB.continuousOn_normalFlux K f))
      (continuousOn_evalPolyVec (M.cell K) σ)).add
    (continuousOn_matMul (hC.continuousOn_normalFlux K f) hu)).add
    (continuousOn_matMul (hT K f) (hu.sub (continuousOn_evalPolyVec (M.cell K) pHat)))

private lemma integrable_mortar_dot {m : ℕ} {M : MortarMesh d Cell IntMortar BdryMortar}
    (K : Cell) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    {φ ψ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hφ : ContinuousOn φ (M.cell K).closedSet) (hψ : ContinuousOn ψ (M.cell K).closedSet) :
    Integrable (fun x : M.mortarGeom e ↦ φ x.1 ⬝ᵥ ψ x.1) (μHE[d - 1].comap Subtype.val) :=
  (integrableOn_iff_comap_subtypeVal (M.mortarGeom_measurable e)).1
    (((M.cell K).integrableOn_facet_of_continuousOn (continuousOn_dot hφ hψ) f).mono_set hsub)

private lemma int_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := by
  have h := hf.add hg; rwa [Pi.add_def] at h

private lemma int_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := by
  have h := hf.sub hg; rwa [Pi.sub_def] at h

private lemma integrableOn_add_dot {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (h₁ : IntegrableOn (fun x ↦ f₁ x ⬝ᵥ g x) s) (h₂ : IntegrableOn (fun x ↦ f₂ x ⬝ᵥ g x) s) :
    IntegrableOn (fun x ↦ (f₁ x + f₂ x) ⬝ᵥ g x) s := by
  have h := h₁.add h₂; rwa [Pi.add_def, ← funext fun x ↦ add_dotProduct (f₁ x) (f₂ x) (g x)] at h

private lemma mortarL2Inner_fun_zero_left {m : ℕ} {M : MortarMesh d Cell IntMortar BdryMortar}
    (e : IntMortar ⊕ BdryMortar) (v : M.mortarGeom e → Fin m → ℝ) :
    M.mortarL2Inner e (fun _ ↦ 0) v = 0 := M.mortarL2Inner_zero_left e v

private lemma mortarL2Inner_add_left_int {m : ℕ} {M : MortarMesh d Cell IntMortar BdryMortar}
    {e : IntMortar ⊕ BdryMortar} {f₁ f₂ g : M.mortarGeom e → Fin m → ℝ}
    (h₁ : Integrable (fun x ↦ f₁ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ f₂ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val)) :
    M.mortarL2Inner e (f₁ + f₂) g = M.mortarL2Inner e f₁ g + M.mortarL2Inner e f₂ g := by
  simp only [MortarMesh.mortarL2Inner_def, Pi.add_apply, add_dotProduct]; exact integral_add h₁ h₂

private lemma mortarL2Inner_sub_left_int {m : ℕ} {M : MortarMesh d Cell IntMortar BdryMortar}
    {e : IntMortar ⊕ BdryMortar} {f₁ f₂ g : M.mortarGeom e → Fin m → ℝ}
    (h₁ : Integrable (fun x ↦ f₁ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ f₂ x ⬝ᵥ g x) (μHE[d - 1].comap Subtype.val)) :
    M.mortarL2Inner e (f₁ - f₂) g = M.mortarL2Inner e f₁ g - M.mortarL2Inner e f₂ g := by
  simp only [MortarMesh.mortarL2Inner_def, Pi.sub_apply, sub_dotProduct]; exact integral_sub h₁ h₂

private abbrev mBHat (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (e : IntMortar ⊕ BdryMortar) (K : Cell)
    (f : Fin (M.cell K).numFacets) (σK : PolyVec d (M.cellDeg K) mSigma)
    (uHat : TraceProductSpace M mU) : ℝ :=
  M.mortarL2Inner e (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ ((uHat e).1 x))
    (fun x ↦ evalPolyVec σK x.1)

private abbrev mFluxU (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (e : IntMortar ⊕ BdryMortar) (K : Cell) (f : Fin (M.cell K).numFacets)
    (σK : PolyVec d (M.cellDeg K) mSigma) (uK : PolyVec d (M.cellDeg K) mU)
    (uHat : TraceProductSpace M mU) : ℝ :=
  M.mortarL2Inner e (fun x ↦ twoFieldFacetFluxU M sys T K f σK uK ((uHat e).1 x) x.1)
    (fun x ↦ evalPolyVec uK x.1)

private abbrev mBU (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (e : IntMortar ⊕ BdryMortar) (K : Cell)
    (f : Fin (M.cell K).numFacets) (σK : PolyVec d (M.cellDeg K) mSigma)
    (uK : PolyVec d (M.cellDeg K) mU) : ℝ :=
  M.mortarL2Inner e (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ evalPolyVec uK x.1)
    (fun x ↦ evalPolyVec σK x.1)

private abbrev mCU (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (e : IntMortar ⊕ BdryMortar) (K : Cell)
    (f : Fin (M.cell K).numFacets) (uK : PolyVec d (M.cellDeg K) mU) : ℝ :=
  M.mortarL2Inner e (fun x ↦ twoFieldNormalC sys ((M.cell K).normal f) x.1 *ᵥ evalPolyVec uK x.1)
    (fun x ↦ evalPolyVec uK x.1)

private lemma matMul_dot_self_eq_half {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (v : ι → ℝ) :
    (G *ᵥ v) ⬝ᵥ v = (1 / 2 : ℝ) * (((G + Gᵀ) *ᵥ v) ⬝ᵥ v) := by
  have ht : (Gᵀ *ᵥ v) ⬝ᵥ v = (G *ᵥ v) ⬝ᵥ v := by
    rw [dotProduct_comm (Gᵀ *ᵥ v) v, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm]
  rw [Matrix.add_mulVec, add_dotProduct, ht]; ring

private lemma cell_facet_l2Inner_rect_eq_sum_mortars [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell) {m₁ m₂ : ℕ}
    {F : Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin m₁) (Fin m₂) ℝ}
    (hF : ∀ f, ContinuousOn (F f) (M.cell K).closedSet)
    (u : PolyVec d (M.cellDeg K) m₂) (w : PolyVec d (M.cellDeg K) m₁) :
    ∑ f : Fin (M.cell K).numFacets,
        ∫ x in (M.cell K).facet f, (F f x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x ∂μHE[d - 1] =
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ F f x.1 *ᵥ evalPolyVec u x.1) (fun x ↦ evalPolyVec w x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ F f x.1 *ᵥ evalPolyVec u x.1) (fun x ↦ evalPolyVec w x.1)) := by
  have hint : ∀ f, IntegrableOn (fun x ↦ (F f x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x)
      ((M.cell K).facet f) μHE[d - 1] := fun f ↦
    (M.cell K).integrableOn_facet_of_continuousOn
      (continuousOn_dot (continuousOn_matMul (hF f) (continuousOn_evalPolyVec _ u))
        (continuousOn_evalPolyVec _ w)) f
  rw [cell_facet_integral_eq_sum_mortars M K hint]
  simp only [cellFacetSumMortars_def]
  refine Finset.sum_congr rfl fun f _ ↦ congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun e _ ↦ (M.mortarL2Inner_restrict (Sum.inl e)
      (fun x ↦ F f x *ᵥ evalPolyVec u x) (evalPolyVec w)).symm)
    (Finset.sum_congr rfl fun e _ ↦ (M.mortarL2Inner_restrict (Sum.inr e)
      (fun x ↦ F f x *ᵥ evalPolyVec u x) (evalPolyVec w)).symm)

private lemma twoField_cell_ibp_and_G_eq [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀)
    (K : Cell) (σK : PolyVec d (M.cellDeg K) mSigma) (uK : PolyVec d (M.cellDeg K) mU) :
    -∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ sys.B k x *ᵥ evalPolyVec uK x)
        (partialDeriv k (evalPolyVec σK)) +
      cellL2Inner (M.cell K)
        (fun x ↦ sys.Gss x *ᵥ evalPolyVec σK x + sys.Gsu x *ᵥ evalPolyVec uK x)
        (evalPolyVec σK) -
      ∑ k : Fin d, cellL2Inner (M.cell K)
        (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec σK x + sys.C k x *ᵥ evalPolyVec uK x)
        (partialDeriv k (evalPolyVec uK)) +
      cellL2Inner (M.cell K)
        (fun x ↦ sys.Gus x *ᵥ evalPolyVec σK x + sys.Guu x *ᵥ evalPolyVec uK x)
        (evalPolyVec uK) =
      twoFieldCellQuadForm M sys K σK uK -
      cellFacetSumMortars M K (fun f e ↦ mBU M sys (Sum.inl e) K f σK uK)
        (fun f e ↦ mBU M sys (Sum.inr e) K f σK uK) -
      (1 / 2 : ℝ) * cellFacetSumMortars M K (fun f e ↦ mCU M sys (Sum.inl e) K f uK)
        (fun f e ↦ mCU M sys (Sum.inr e) K f uK) := by
  choose B₀ hB₀ using hB_const
  have hB_cont : IsCellwiseC1On M sys.Ω sys.B :=
    (isCellwiseC1On_iff M sys.Ω sys.B).2
      ⟨hC.cell_subset, fun K' ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun k r c ↦ by
        simp_rw [hB₀ k]; exact contDiffOn_const⟩⟩
  have hcross := cell_ibp_const_cross (M.cell K) isOpen_univ (Set.subset_univ _) B₀
    ((contDiff_evalPolyVec (n := 1) σK).contDiffOn) ((contDiff_evalPolyVec (n := 1) uK).contDiffOn)
  have hcross_m : ∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ sys.B k x *ᵥ evalPolyVec uK x)
        (partialDeriv k (evalPolyVec σK)) +
      ∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec σK x)
        (partialDeriv k (evalPolyVec uK)) =
      cellFacetSumMortars M K (fun f e ↦ mBU M sys (Sum.inl e) K f σK uK)
        (fun f e ↦ mBU M sys (Sum.inr e) K f σK uK) := by
    have h1 : ∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ sys.B k x *ᵥ evalPolyVec uK x)
          (partialDeriv k (evalPolyVec σK)) =
        ∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ B₀ k *ᵥ evalPolyVec uK x)
          (partialDeriv k (evalPolyVec σK)) :=
      Finset.sum_congr rfl fun k _ ↦ by simp_rw [hB₀ k]
    have h2 : ∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec σK x)
          (partialDeriv k (evalPolyVec uK)) =
        ∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ (B₀ k)ᵀ *ᵥ evalPolyVec σK x)
          (partialDeriv k (evalPolyVec uK)) :=
      Finset.sum_congr rfl fun k _ ↦ by simp_rw [hB₀ k]
    rw [h1, h2, hcross,
      ← cell_facet_l2Inner_rect_eq_sum_mortars M K (hB_cont.continuousOn_normalFlux K) uK σK]
    refine Finset.sum_congr rfl fun f _ ↦ setIntegral_congr_fun ((M.cell K).measurableSet_facet f)
      fun x _ ↦ ?_
    simp only [normalFluxOp_def, hB₀]
  have hBC_split : ∑ k : Fin d, cellL2Inner (M.cell K)
        (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec σK x + sys.C k x *ᵥ evalPolyVec uK x)
        (partialDeriv k (evalPolyVec uK)) =
      (∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec σK x)
        (partialDeriv k (evalPolyVec uK))) +
      ∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ sys.C k x *ᵥ evalPolyVec uK x)
        (partialDeriv k (evalPolyVec uK)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec σK x + sys.C k x *ᵥ evalPolyVec uK x) =
        (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec σK x) + fun x ↦ sys.C k x *ᵥ evalPolyVec uK x
      from funext fun x ↦ by simp]
    exact cellL2Inner_add_left (M.cell K)
      (continuousOn_matMul (continuousOn_transpose_field (hB_cont.continuousOn_comp K k))
        (continuousOn_evalPolyVec _ σK))
      (continuousOn_matMul (hC.continuousOn_comp K k) (continuousOn_evalPolyVec _ uK))
      (continuousOn_partialDeriv_evalPolyVec (M.cell K) k uK)
  obtain ⟨U, hU, hKU, hC_U⟩ := (isCellwiseC1On_iff M sys.Ω sys.C).1 hC |>.2 K
  let C_sym : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ :=
    fun k x ↦ (1 / 2 : ℝ) • (sys.C k x + (sys.C k x)ᵀ)
  have hSymm : ∀ k x, (C_sym k x)ᵀ = C_sym k x := fun k x ↦ by
    ext r c; simp [C_sym, Matrix.transpose_apply]; ring
  have hC_sym_U : ∀ k r c, ContDiffOn ℝ 1 (fun x ↦ C_sym k x r c) U := fun k r c ↦ by
    have h := ((hC_U k r c).add (hC_U k c r)).const_smul (1 / 2 : ℝ)
    exact h.congr fun x _ ↦ by simp [C_sym]; ring
  have hC_eq : ∀ k, ∀ x ∈ (M.cell K).closedSet, C_sym k x = sys.C k x := fun k x hx ↦ by
    have hs := continuousOn_hermitian_of_ae (M.cell K) (hC.cell_subset K)
      (hC.continuousOn_comp K k) (sys.C_symm k) x hx
    ext r c
    have hrc := congrFun (congrFun hs r) c
    simp only [C_sym, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [Matrix.transpose_apply] at hrc; linarith
  have hibpC := cell_ibp_symm_self (M.cell K) hU hKU hC_sym_U hSymm
    ((contDiff_evalPolyVec (n := 1) uK).contDiffOn)
  have hCLHS : ∑ k, cellL2Inner (M.cell K) (fun x ↦ C_sym k x *ᵥ evalPolyVec uK x)
        (partialDeriv k (evalPolyVec uK)) =
      ∑ k, cellL2Inner (M.cell K) (fun x ↦ sys.C k x *ᵥ evalPolyVec uK x)
        (partialDeriv k (evalPolyVec uK)) :=
    Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet
      fun x hx ↦ by dsimp only; rw [hC_eq k x ((M.cell K).openSet_subset_closedSet hx)]
  have hdiv_int : ∀ k : Fin d, IntegrableOn
      (fun x ↦ (partialDerivMat k (C_sym k) x *ᵥ evalPolyVec uK x) ⬝ᵥ evalPolyVec uK x)
      (M.cell K).openSet := fun k ↦ by
    have hc : ContinuousOn (partialDerivMat k (C_sym k)) (M.cell K).closedSet :=
      continuousOn_pi.2 fun r ↦ continuousOn_pi.2 fun c ↦
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp_continuousOn
          (((hC_sym_U k r c).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
            fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm)).mono hKU
    exact (M.cell K).integrableOn_openSet_of_continuousOn <|
      continuousOn_dot (continuousOn_matMul hc (continuousOn_evalPolyVec _ uK))
        (continuousOn_evalPolyVec _ uK)
  have hdivC : ∑ k, cellL2Inner (M.cell K)
        (fun x ↦ partialDerivMat k (C_sym k) x *ᵥ evalPolyVec uK x) (evalPolyVec uK) =
      cellL2Inner (M.cell K) (fun x ↦ matDiv sys.C x *ᵥ evalPolyVec uK x) (evalPolyVec uK) := by
    rw [cellL2Inner_def, show ∑ k, cellL2Inner (M.cell K)
        (fun x ↦ partialDerivMat k (C_sym k) x *ᵥ evalPolyVec uK x) (evalPolyVec uK) =
        ∫ x in (M.cell K).openSet, ∑ k,
          (partialDerivMat k (C_sym k) x *ᵥ evalPolyVec uK x) ⬝ᵥ evalPolyVec uK x from
      (integral_finsetSum _ fun k _ ↦ hdiv_int k).symm]
    refine setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet fun x hx ↦ ?_
    rw [← sum_dotProduct, ← Matrix.sum_mulVec, matDiv_def]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext r c
    have hev : (fun y ↦ C_sym k y r c) =ᶠ[𝓝 x] (fun y ↦ sys.C k y r c) :=
      Filter.eventually_of_mem ((M.cell K).isOpen_openSet.mem_nhds hx) fun y hy ↦ by
        dsimp only; rw [hC_eq k y ((M.cell K).openSet_subset_closedSet hy)]
    simp only [partialDerivMat_def, partialDeriv_def, hev.fderiv_eq]; rfl
  have hfacC : ∑ i : Fin (M.cell K).numFacets, ∫ x in (M.cell K).facet i,
        ((∑ k : Fin d, (M.cell K).normal i k • C_sym k x) *ᵥ evalPolyVec uK x) ⬝ᵥ
          evalPolyVec uK x ∂μHE[d - 1] =
      cellFacetSumMortars M K (fun f e ↦ mCU M sys (Sum.inl e) K f uK)
        (fun f e ↦ mCU M sys (Sum.inr e) K f uK) := by
    rw [← cell_facet_l2Inner_eq_sum_mortars M K (hC.continuousOn_normalFlux K) uK uK]
    refine Finset.sum_congr rfl fun f _ ↦ setIntegral_congr_fun ((M.cell K).measurableSet_facet f)
      fun x hx ↦ by
        rw [normalFluxOp_def]; congr 2
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hC_eq k x ((M.cell K).facet_subset_closedSet f hx)]
  rw [hCLHS, hdivC, hfacC] at hibpC
  have hGtot : cellL2Inner (M.cell K)
        (fun x ↦ sys.Gss x *ᵥ evalPolyVec σK x + sys.Gsu x *ᵥ evalPolyVec uK x) (evalPolyVec σK) +
      cellL2Inner (M.cell K)
        (fun x ↦ sys.Gus x *ᵥ evalPolyVec σK x + sys.Guu x *ᵥ evalPolyVec uK x) (evalPolyVec uK) +
      (1 / 2 : ℝ) * cellL2Inner (M.cell K) (fun x ↦ matDiv sys.C x *ᵥ evalPolyVec uK x)
        (evalPolyVec uK) =
      twoFieldCellQuadForm M sys K σK uK := by
    have hdivB0 : ∀ x, matDiv sys.B x = 0 := fun x ↦ matDiv_const (fun k ↦ ⟨B₀ k, hB₀ k⟩) x
    have hint1 : IntegrableOn
        (fun x ↦ (sys.Gss x *ᵥ evalPolyVec σK x + sys.Gsu x *ᵥ evalPolyVec uK x) ⬝ᵥ
          evalPolyVec σK x) (M.cell K).openSet :=
      integrableOn_add_dot
        (integrableOn_matMul_evalPolyVec (M.cell K) (hC.cell_subset K) sys.Gss_meas sys.Gss_bdd
          σK σK)
        (integrableOn_matMul_evalPolyVec (M.cell K) (hC.cell_subset K) sys.Gsu_meas sys.Gsu_bdd
          uK σK)
    have hint2 : IntegrableOn
        (fun x ↦ (sys.Gus x *ᵥ evalPolyVec σK x + sys.Guu x *ᵥ evalPolyVec uK x) ⬝ᵥ
          evalPolyVec uK x) (M.cell K).openSet :=
      integrableOn_add_dot
        (integrableOn_matMul_evalPolyVec (M.cell K) (hC.cell_subset K) sys.Gus_meas sys.Gus_bdd
          σK uK)
        (integrableOn_matMul_evalPolyVec (M.cell K) (hC.cell_subset K) sys.Guu_meas sys.Guu_bdd
          uK uK)
    have hint3 : IntegrableOn
        (fun x ↦ (matDiv sys.C x *ᵥ evalPolyVec uK x) ⬝ᵥ evalPolyVec uK x) (M.cell K).openSet :=
      integrableOn_matMul_evalPolyVec (M.cell K) (hC.cell_subset K)
        (aestronglyMeasurable_matDiv sys.C _) sys.divC_bdd uK uK
    rw [cellL2Inner_def, cellL2Inner_def, cellL2Inner_def, twoFieldCellQuadForm_def,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add hint1 hint2,
      ← integral_add (int_add hint1 hint2) (hint3.const_mul (1 / 2 : ℝ))]
    refine setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet fun x _ ↦ ?_
    have hGpt : ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ) *ᵥ
          Sum.elim (evalPolyVec σK x) (evalPolyVec uK x)) ⬝ᵥ
          Sum.elim (evalPolyVec σK x) (evalPolyVec uK x) =
        2 * ((sys.Gss x *ᵥ evalPolyVec σK x + sys.Gsu x *ᵥ evalPolyVec uK x) ⬝ᵥ
          evalPolyVec σK x +
          (sys.Gus x *ᵥ evalPolyVec σK x + sys.Guu x *ᵥ evalPolyVec uK x) ⬝ᵥ
          evalPolyVec uK x) := by
      have hhalf := matMul_dot_self_eq_half (sys.toOneField.G x)
        (Sum.elim (evalPolyVec σK x) (evalPolyVec uK x))
      have hsum : ∀ (a c : Fin mSigma → ℝ) (b d : Fin mU → ℝ),
          Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := fun a c b d ↦ by simp [dotProduct]
      rw [sys.toOneField_G_mulVec, hsum] at hhalf
      linarith
    have hApt : (matDiv sys.toOneField.A x *ᵥ
          Sum.elim (evalPolyVec σK x) (evalPolyVec uK x)) ⬝ᵥ
          Sum.elim (evalPolyVec σK x) (evalPolyVec uK x) =
        (matDiv sys.C x *ᵥ evalPolyVec uK x) ⬝ᵥ evalPolyVec uK x := by
      rw [sys.matDiv_toOneField_A, hdivB0, Matrix.transpose_zero, Matrix.fromBlocks_mulVec]
      simp [dotProduct]
    have htot : ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ + matDiv sys.toOneField.A x) *ᵥ
          Sum.elim (evalPolyVec σK x) (evalPolyVec uK x)) ⬝ᵥ
          Sum.elim (evalPolyVec σK x) (evalPolyVec uK x) =
        2 * ((sys.Gss x *ᵥ evalPolyVec σK x + sys.Gsu x *ᵥ evalPolyVec uK x) ⬝ᵥ
          evalPolyVec σK x +
          (sys.Gus x *ᵥ evalPolyVec σK x + sys.Guu x *ᵥ evalPolyVec uK x) ⬝ᵥ
          evalPolyVec uK x) +
        (matDiv sys.C x *ᵥ evalPolyVec uK x) ⬝ᵥ evalPolyVec uK x := by
      rw [Matrix.add_mulVec, add_dotProduct, hGpt, hApt]
    rw [htot]; ring
  linarith [hcross_m, hBC_split, hibpC, hGtot]

end EnergyHelpers

/-- **Cell-level energy identity**: on each cell `K`, testing the two local equations against
`(σ_K, u_K)` yields `twoFieldCellQuadForm` plus the mortar-split boundary pairings. -/
theorem twoField_cell_energy_eq [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀)
    (K : Cell) (σK : PolyVec d (M.cellDeg K) mSigma) (uK : PolyVec d (M.cellDeg K) mU)
    (uHat : TraceProductSpace M mU) :
    twoFieldCellLocal1 M sys K σK uK uHat σK +
      twoFieldCellLocal2 M sys T K σK uK uHat uK =
      twoFieldCellQuadForm M sys K σK uK +
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ ((uHat (Sum.inl e)).1 x))
          (fun x ↦ evalPolyVec σK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ ((uHat (Sum.inr e)).1 x))
          (fun x ↦ evalPolyVec σK x.1)) +
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldFacetFluxU M sys T K f σK uK ((uHat (Sum.inl e)).1 x) x.1)
          (fun x ↦ evalPolyVec uK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ twoFieldFacetFluxU M sys T K f σK uK ((uHat (Sum.inr e)).1 x) x.1)
          (fun x ↦ evalPolyVec uK x.1)) -
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ evalPolyVec uK x.1)
          (fun x ↦ evalPolyVec σK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ evalPolyVec uK x.1)
          (fun x ↦ evalPolyVec σK x.1)) -
      (1 / 2 : ℝ) * cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldNormalC sys ((M.cell K).normal f) x.1 *ᵥ evalPolyVec uK x.1)
          (fun x ↦ evalPolyVec uK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ twoFieldNormalC sys ((M.cell K).normal f) x.1 *ᵥ evalPolyVec uK x.1)
          (fun x ↦ evalPolyVec uK x.1)) := by
  rw [twoFieldCellLocal1_def, twoFieldCellLocal2_def]
  have hibp := twoField_cell_ibp_and_G_eq hC hB_const K σK uK
  dsimp only [mBU, mCU] at hibp
  linarith

private lemma cellFacetSumMortars_combine3 [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell) {m₁ m₂ m₃ m₄ : ℕ}
    (φ₁ ψ₁ : Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Fin m₁ → ℝ)
    (φ₂ ψ₂ : Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Fin m₂ → ℝ)
    (φ₃ ψ₃ : Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Fin m₃ → ℝ)
    (φ₄ ψ₄ : Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Fin m₄ → ℝ)
    (hφ₁ : ∀ f, ContinuousOn (φ₁ f) (M.cell K).closedSet)
    (hψ₁ : ∀ f, ContinuousOn (ψ₁ f) (M.cell K).closedSet)
    (hφ₂ : ∀ f, ContinuousOn (φ₂ f) (M.cell K).closedSet)
    (hψ₂ : ∀ f, ContinuousOn (ψ₂ f) (M.cell K).closedSet)
    (hφ₃ : ∀ f, ContinuousOn (φ₃ f) (M.cell K).closedSet)
    (hψ₃ : ∀ f, ContinuousOn (ψ₃ f) (M.cell K).closedSet)
    (hpt : ∀ f x, φ₁ f x ⬝ᵥ ψ₁ f x - φ₂ f x ⬝ᵥ ψ₂ f x - (1 / 2 : ℝ) * (φ₃ f x ⬝ᵥ ψ₃ f x) =
      φ₄ f x ⬝ᵥ ψ₄ f x) :
    cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ φ₁ f x.1) (fun x ↦ ψ₁ f x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ φ₁ f x.1) (fun x ↦ ψ₁ f x.1)) -
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ φ₂ f x.1) (fun x ↦ ψ₂ f x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ φ₂ f x.1) (fun x ↦ ψ₂ f x.1)) -
      (1 / 2 : ℝ) * cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ φ₃ f x.1) (fun x ↦ ψ₃ f x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ φ₃ f x.1) (fun x ↦ ψ₃ f x.1)) =
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ φ₄ f x.1) (fun x ↦ ψ₄ f x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ φ₄ f x.1) (fun x ↦ ψ₄ f x.1)) := by
  have hm : ∀ (e : IntMortar ⊕ BdryMortar) (f : Fin (M.cell K).numFacets),
      M.mortarGeom e ⊆ (M.cell K).facet f →
      M.mortarL2Inner e (fun x ↦ φ₁ f x.1) (fun x ↦ ψ₁ f x.1) -
        M.mortarL2Inner e (fun x ↦ φ₂ f x.1) (fun x ↦ ψ₂ f x.1) -
        (1 / 2 : ℝ) * M.mortarL2Inner e (fun x ↦ φ₃ f x.1) (fun x ↦ ψ₃ f x.1) =
        M.mortarL2Inner e (fun x ↦ φ₄ f x.1) (fun x ↦ ψ₄ f x.1) := fun e f hsub ↦ by
    have hi₁ := integrable_mortar_dot K f e hsub (hφ₁ f) (hψ₁ f)
    have hi₂ := integrable_mortar_dot K f e hsub (hφ₂ f) (hψ₂ f)
    have hi₃ := integrable_mortar_dot K f e hsub (hφ₃ f) (hψ₃ f)
    simp only [MortarMesh.mortarL2Inner_def]
    rw [← integral_const_mul, ← integral_sub hi₁ hi₂,
      ← integral_sub (int_sub hi₁ hi₂) (hi₃.const_mul (1 / 2 : ℝ))]
    exact integral_congr_ae (ae_of_all _ fun x ↦ hpt f x.1)
  simp only [cellFacetSumMortars_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hI := Finset.sum_congr rfl fun e he ↦
    hm (Sum.inl e) f (M.intGeom_subset_of_mem_facetIntMortars he)
  have hB := Finset.sum_congr rfl fun e he ↦
    hm (Sum.inr e) f (M.bdryGeom_subset_of_mem_facetBdryMortars he)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hI hB
  linarith

/-- **Local energy identity**: when `uHat = 0`, the sum of the two cell local equations tested
against `(σ_K, u_K)` equals
`(1/2)((G_tot + G_totᵀ + div A_tot)(σ_K, u_K), (σ_K, u_K))_K + ⟨((1/2) C_n + T) u_K, u_K⟩_{∂K}`. -/
theorem twoField_local_energy_eq [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀)
    (K : Cell) (σK : PolyVec d (M.cellDeg K) mSigma) (uK : PolyVec d (M.cellDeg K) mU) :
    twoFieldCellLocal1 M sys K σK uK 0 σK + twoFieldCellLocal2 M sys T K σK uK 0 uK =
      twoFieldCellQuadForm M sys K σK uK +
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x.1 + T K f x.1) *ᵥ
            evalPolyVec uK x.1)
          (fun x ↦ evalPolyVec uK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x.1 + T K f x.1) *ᵥ
            evalPolyVec uK x.1)
          (fun x ↦ evalPolyVec uK x.1)) := by
  have hcell := twoField_cell_energy_eq T hC hB_const K σK uK 0
  have h0app : ∀ (e : IntMortar ⊕ BdryMortar) (x : M.mortarGeom e),
      ((0 : TraceProductSpace M mU) e).1 x = 0 := fun _ _ ↦ rfl
  simp only [h0app] at hcell
  have htr0 : cellFacetSumMortars M K
      (fun f e ↦ M.mortarL2Inner (Sum.inl e)
        (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (0 : Fin mU → ℝ))
        (fun x ↦ evalPolyVec σK x.1))
      (fun f e ↦ M.mortarL2Inner (Sum.inr e)
        (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (0 : Fin mU → ℝ))
        (fun x ↦ evalPolyVec σK x.1)) = 0 := by
    simp only [cellFacetSumMortars_def, Matrix.mulVec_zero, mortarL2Inner_fun_zero_left,
      Finset.sum_const_zero, add_zero]
  have hflux0 : ∀ f x, twoFieldFacetFluxU M sys T K f σK uK 0 x =
      twoFieldFacetFluxU M sys T K f σK uK (evalPolyVec (0 : PolyVec d 0 mU) x) x :=
    fun f x ↦ by simp
  have hfac_eq := cellFacetSumMortars_combine3 M K
    (fun f x ↦ twoFieldFacetFluxU M sys T K f σK uK 0 x) (fun _ x ↦ evalPolyVec uK x)
    (fun f x ↦ twoFieldNormalB sys ((M.cell K).normal f) x *ᵥ evalPolyVec uK x)
    (fun _ x ↦ evalPolyVec σK x)
    (fun f x ↦ twoFieldNormalC sys ((M.cell K).normal f) x *ᵥ evalPolyVec uK x)
    (fun _ x ↦ evalPolyVec uK x)
    (fun f x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f x) *ᵥ
      evalPolyVec uK x)
    (fun _ x ↦ evalPolyVec uK x)
    (fun f ↦ (continuousOn_facetFluxU_poly hB hC hT K f σK uK (0 : PolyVec d 0 mU)).congr
      fun x _ ↦ hflux0 f x)
    (fun _ ↦ continuousOn_evalPolyVec (M.cell K) uK)
    (fun f ↦ continuousOn_matMul (hB.continuousOn_normalFlux K f)
      (continuousOn_evalPolyVec (M.cell K) uK))
    (fun _ ↦ continuousOn_evalPolyVec (M.cell K) σK)
    (fun f ↦ continuousOn_matMul (hC.continuousOn_normalFlux K f)
      (continuousOn_evalPolyVec (M.cell K) uK))
    (fun _ ↦ continuousOn_evalPolyVec (M.cell K) uK)
    fun f x ↦ by
      have hBsym : ((twoFieldNormalB sys ((M.cell K).normal f) x)ᵀ *ᵥ evalPolyVec σK x) ⬝ᵥ
          evalPolyVec uK x =
          (twoFieldNormalB sys ((M.cell K).normal f) x *ᵥ evalPolyVec uK x) ⬝ᵥ
            evalPolyVec σK x := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, dotProduct_comm]
      rw [twoFieldFacetFluxU_def]
      simp only [twoFieldHDGFluxU_def, sub_zero, add_dotProduct, hBsym,
        Matrix.add_mulVec, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]; ring
  linarith [hcell, htr0, hfac_eq]

private lemma twoField_mortar_energy_ptwise
    (B : Matrix (Fin mSigma) (Fin mU) ℝ) (C T : Matrix (Fin mU) (Fin mU) ℝ)
    (hC : C.IsHermitian) (σ : Fin mSigma → ℝ) (u uHat : Fin mU → ℝ) :
    (B *ᵥ uHat) ⬝ᵥ σ + (twoFieldHDGFluxU B C T σ u uHat) ⬝ᵥ u -
      (twoFieldHDGFluxU B C T σ u uHat) ⬝ᵥ uHat -
      (B *ᵥ u) ⬝ᵥ σ - (1 / 2 : ℝ) * ((C *ᵥ u) ⬝ᵥ u) =
      (((1 / 2 : ℝ) • C + T) *ᵥ (u - uHat)) ⬝ᵥ (u - uHat) -
        (1 / 2 : ℝ) * ((C *ᵥ uHat) ⬝ᵥ uHat) := by
  have hB1 : ((Bᵀ *ᵥ σ) ⬝ᵥ u) = (B *ᵥ u) ⬝ᵥ σ := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm]
  have hB2 : ((Bᵀ *ᵥ σ) ⬝ᵥ uHat) = (B *ᵥ uHat) ⬝ᵥ σ := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm]
  have hCsym : (C *ᵥ uHat) ⬝ᵥ u = (C *ᵥ u) ⬝ᵥ uHat := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hC.eq, dotProduct_comm]
  have hsub : twoFieldHDGFluxU B C T σ u uHat ⬝ᵥ u - twoFieldHDGFluxU B C T σ u uHat ⬝ᵥ uHat =
      twoFieldHDGFluxU B C T σ u uHat ⬝ᵥ (u - uHat) := by rw [← dotProduct_sub]
  rw [add_sub_assoc, hsub]
  simp only [twoFieldHDGFluxU_def, add_dotProduct, dotProduct_sub, hB1, hB2,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, hCsym]; ring

private lemma twoField_one_side_mortar_energy
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (e : IntMortar ⊕ BdryMortar) (K : Cell) (f : Fin (M.cell K).numFacets)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    (σK : PolyVec d (M.cellDeg K) mSigma) (uK : PolyVec d (M.cellDeg K) mU)
    (pHat : PolyVec d (M.mortarDeg e) mU) :
    M.mortarL2Inner e
        (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ evalPolyVec pHat x.1)
        (fun x ↦ evalPolyVec σK x.1) +
      M.mortarL2Inner e
        (fun x ↦ twoFieldFacetFluxU M sys T K f σK uK (evalPolyVec pHat x.1) x.1)
        (fun x ↦ evalPolyVec uK x.1) -
      M.mortarL2Inner e
        (fun x ↦ twoFieldFacetFluxU M sys T K f σK uK (evalPolyVec pHat x.1) x.1)
        (fun x ↦ evalPolyVec pHat x.1) -
      mBU M sys e K f σK uK - (1 / 2 : ℝ) * mCU M sys e K f uK =
      M.mortarL2Inner e
        (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x.1 + T K f x.1) *ᵥ
          (evalPolyVec uK x.1 - evalPolyVec pHat x.1))
        (fun x ↦ evalPolyVec uK x.1 - evalPolyVec pHat x.1) -
      (1 / 2 : ℝ) * M.mortarL2Inner e
        (fun x ↦ twoFieldNormalC sys ((M.cell K).normal f) x.1 *ᵥ evalPolyVec pHat x.1)
        (fun x ↦ evalPolyVec pHat x.1) := by
  have hi1 := integrable_mortar_dot K f e hsub
    (continuousOn_matMul (hB.continuousOn_normalFlux K f) (continuousOn_evalPolyVec _ pHat))
    (continuousOn_evalPolyVec _ σK)
  have hi2 := integrable_mortar_dot K f e hsub
    (continuousOn_facetFluxU_poly hB hC hT K f σK uK pHat) (continuousOn_evalPolyVec _ uK)
  have hi3 := integrable_mortar_dot K f e hsub
    (continuousOn_facetFluxU_poly hB hC hT K f σK uK pHat) (continuousOn_evalPolyVec _ pHat)
  have hi4 := integrable_mortar_dot K f e hsub
    (continuousOn_matMul (hB.continuousOn_normalFlux K f) (continuousOn_evalPolyVec _ uK))
    (continuousOn_evalPolyVec _ σK)
  have hi5 := integrable_mortar_dot K f e hsub
    (continuousOn_matMul (hC.continuousOn_normalFlux K f) (continuousOn_evalPolyVec _ uK))
    (continuousOn_evalPolyVec _ uK)
  have hi6 : Integrable (fun x : M.mortarGeom e ↦
      (((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.C k x.1) ((M.cell K).normal f) + T K f x.1) *ᵥ
        (evalPolyVec uK x.1 - evalPolyVec pHat x.1)) ⬝ᵥ
        (evalPolyVec uK x.1 - evalPolyVec pHat x.1)) (μHE[d - 1].comap Subtype.val) :=
    integrable_mortar_dot K f e hsub
      (continuousOn_matMul
        (((hC.continuousOn_normalFlux K f).const_smul (1 / 2 : ℝ)).add (hT K f))
        ((continuousOn_evalPolyVec _ uK).sub (continuousOn_evalPolyVec _ pHat)))
      ((continuousOn_evalPolyVec _ uK).sub (continuousOn_evalPolyVec _ pHat))
  have hi7 := integrable_mortar_dot K f e hsub
    (continuousOn_matMul (hC.continuousOn_normalFlux K f) (continuousOn_evalPolyVec _ pHat))
    (continuousOn_evalPolyVec _ pHat)
  dsimp only [mBU, mCU]
  simp only [MortarMesh.mortarL2Inner_def, twoFieldFacetFluxU_def, twoFieldNormalB_def,
    twoFieldNormalC_def]
  simp only [twoFieldNormalB_def, twoFieldNormalC_def, twoFieldFacetFluxU_def]
    at hi1 hi2 hi3 hi4 hi5 hi7
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2,
    ← integral_sub (int_add hi1 hi2) hi3,
    ← integral_sub (int_sub (int_add hi1 hi2) hi3) hi4,
    ← integral_sub (int_sub (int_sub (int_add hi1 hi2) hi3) hi4) (hi5.const_mul (1 / 2 : ℝ)),
    ← integral_sub hi6 (hi7.const_mul (1 / 2 : ℝ))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hCn : (normalFluxOp (fun k ↦ sys.C k x.1) ((M.cell K).normal f)).IsHermitian :=
    isHermitian_normalFluxOp (fun k ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact continuousOn_hermitian_of_ae (M.cell K) (hC.cell_subset K)
        (hC.continuousOn_comp K k) (sys.C_symm k) x.1
        ((M.cell K).facet_subset_closedSet f (hsub x.2))) _
  exact twoField_mortar_energy_ptwise _ _ _ hCn _ _ _

/-- **Global energy identity with vanishing Dirichlet trace**: for any `(σ, u, uHat)` with
`uHat|_{Γ_D} = 0`, `twoFieldPrimalBilinFun (σ, u, uHat) (σ, u, uHat)` equals the symmetric volume
quadratic form plus all interior jump, Dirichlet trace, and Neumann/Robin boundary quadratic terms.
-/
theorem twoField_global_energy_eq_of_dirichlet_zero [Fintype Cell] [Fintype IntMortar]
    [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀)
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (hDir0 : ∀ e : BdryMortar, M.bdryKind e = .dirichlet → (uHat (Sum.inr e)).1 = 0) :
    twoFieldPrimalBilinFun M sys T ρ (σ, u, uHat) (σ, u, uHat) =
      twoFieldGlobalEnergyRHS M sys T ρ σ u uHat := by
  have hDirTerm : ∀ e : BdryMortar, (if M.bdryKind e = .dirichlet then
      M.mortarL2Inner (Sum.inr e) (uHat (Sum.inr e)).1 (uHat (Sum.inr e)).1 else 0) = 0 :=
    fun e ↦ by by_cases he : M.bdryKind e = .dirichlet <;> simp [he, hDir0]
  have hCellSum : (∑ K : Cell, twoFieldCellLocal1 M sys K (σ K) (u K) uHat (σ K)) +
      (∑ K : Cell, twoFieldCellLocal2 M sys T K (σ K) (u K) uHat (u K)) =
      (∑ K : Cell, twoFieldCellQuadForm M sys K (σ K) (u K)) +
      (∑ K : Cell, cellFacetSumMortars M K (fun f e ↦ mBHat M sys (Sum.inl e) K f (σ K) uHat)
        (fun f e ↦ mBHat M sys (Sum.inr e) K f (σ K) uHat)) +
      (∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ mFluxU M sys T (Sum.inl e) K f (σ K) (u K) uHat)
        (fun f e ↦ mFluxU M sys T (Sum.inr e) K f (σ K) (u K) uHat)) -
      (∑ K : Cell, cellFacetSumMortars M K (fun f e ↦ mBU M sys (Sum.inl e) K f (σ K) (u K))
        (fun f e ↦ mBU M sys (Sum.inr e) K f (σ K) (u K))) -
      (1 / 2 : ℝ) * (∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ mCU M sys (Sum.inl e) K f (u K))
        (fun f e ↦ mCU M sys (Sum.inr e) K f (u K))) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun K _ ↦
      twoField_cell_energy_eq T hC hB_const K (σ K) (u K) uHat]
    simp only [mBHat, mFluxU, mBU, mCU, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  simp only [twoFieldPrimalBilinFun_def, hDirTerm, Finset.sum_const_zero, add_zero]
  rw [hCellSum, sum_cellFacetSumMortars_eq, sum_cellFacetSumMortars_eq,
    sum_cellFacetSumMortars_eq, sum_cellFacetSumMortars_eq]
  have hIntEq : ∀ e : IntMortar,
      (mBHat M sys (Sum.inl e) (M.intLeftCell e) (M.intLeftFacet e) (σ (M.intLeftCell e)) uHat +
        mBHat M sys (Sum.inl e) (M.intRightCell e) (M.intRightFacet e)
          (σ (M.intRightCell e)) uHat) +
      (mFluxU M sys T (Sum.inl e) (M.intLeftCell e) (M.intLeftFacet e)
          (σ (M.intLeftCell e)) (u (M.intLeftCell e)) uHat +
        mFluxU M sys T (Sum.inl e) (M.intRightCell e) (M.intRightFacet e)
          (σ (M.intRightCell e)) (u (M.intRightCell e)) uHat) -
      (mBU M sys (Sum.inl e) (M.intLeftCell e) (M.intLeftFacet e)
          (σ (M.intLeftCell e)) (u (M.intLeftCell e)) +
        mBU M sys (Sum.inl e) (M.intRightCell e) (M.intRightFacet e)
          (σ (M.intRightCell e)) (u (M.intRightCell e))) -
      (1 / 2 : ℝ) *
        (mCU M sys (Sum.inl e) (M.intLeftCell e) (M.intLeftFacet e) (u (M.intLeftCell e)) +
          mCU M sys (Sum.inl e) (M.intRightCell e) (M.intRightFacet e) (u (M.intRightCell e))) -
      twoFieldIntJumpTerm M sys T σ u uHat e (uHat (Sum.inl e)) =
      M.mortarL2Inner (Sum.inl e)
        (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
          ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)) x.1 +
          T (M.intLeftCell e) (M.intLeftFacet e) x.1) *ᵥ
          (evalPolyVec (u (M.intLeftCell e)) x.1 - (uHat (Sum.inl e)).1 x))
        (fun x ↦ evalPolyVec (u (M.intLeftCell e)) x.1 - (uHat (Sum.inl e)).1 x) +
      M.mortarL2Inner (Sum.inl e)
        (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
          ((M.cell (M.intRightCell e)).normal (M.intRightFacet e)) x.1 +
          T (M.intRightCell e) (M.intRightFacet e) x.1) *ᵥ
          (evalPolyVec (u (M.intRightCell e)) x.1 - (uHat (Sum.inl e)).1 x))
        (fun x ↦ evalPolyVec (u (M.intRightCell e)) x.1 - (uHat (Sum.inl e)).1 x) := by
    intro e
    obtain ⟨pHat, hpHat⟩ := (M.mem_traceSpace_iff).1 (uHat (Sum.inl e)).2
    have hp_eq : (uHat (Sum.inl e)).1 = fun x ↦ evalPolyVec pHat x.1 := funext fun x ↦ hpHat x
    simp only [mBHat, mFluxU, twoFieldIntJumpTerm_def, hp_eq]
    have hjump_eq : M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldFacetFluxU M sys T (M.intLeftCell e) (M.intLeftFacet e)
              (σ (M.intLeftCell e)) (u (M.intLeftCell e)) (evalPolyVec pHat x.1) x.1 +
            twoFieldFacetFluxU M sys T (M.intRightCell e) (M.intRightFacet e)
              (σ (M.intRightCell e)) (u (M.intRightCell e)) (evalPolyVec pHat x.1) x.1)
          (fun x ↦ evalPolyVec pHat x.1) =
        M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldFacetFluxU M sys T (M.intLeftCell e) (M.intLeftFacet e)
            (σ (M.intLeftCell e)) (u (M.intLeftCell e)) (evalPolyVec pHat x.1) x.1)
          (fun x ↦ evalPolyVec pHat x.1) +
        M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldFacetFluxU M sys T (M.intRightCell e) (M.intRightFacet e)
            (σ (M.intRightCell e)) (u (M.intRightCell e)) (evalPolyVec pHat x.1) x.1)
          (fun x ↦ evalPolyVec pHat x.1) :=
      mortarL2Inner_add_left_int
        (integrable_mortar_dot (M.intLeftCell e) (M.intLeftFacet e) (Sum.inl e)
          (M.intGeom_subset_left e)
          (continuousOn_facetFluxU_poly hB hC hT (M.intLeftCell e) (M.intLeftFacet e)
            (σ (M.intLeftCell e)) (u (M.intLeftCell e)) pHat)
          (continuousOn_evalPolyVec (M.cell (M.intLeftCell e)) pHat))
        (integrable_mortar_dot (M.intRightCell e) (M.intRightFacet e) (Sum.inl e)
          (M.intGeom_subset_right e)
          (continuousOn_facetFluxU_poly hB hC hT (M.intRightCell e) (M.intRightFacet e)
            (σ (M.intRightCell e)) (u (M.intRightCell e)) pHat)
          (continuousOn_evalPolyVec (M.cell (M.intRightCell e)) pHat))
    have hCopp : M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldNormalC sys
            ((M.cell (M.intRightCell e)).normal (M.intRightFacet e)) x.1 *ᵥ evalPolyVec pHat x.1)
          (fun x ↦ evalPolyVec pHat x.1) =
        -M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldNormalC sys
            ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)) x.1 *ᵥ evalPolyVec pHat x.1)
          (fun x ↦ evalPolyVec pHat x.1) := by
      simp only [MortarMesh.mortarL2Inner_def, ← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp [twoFieldNormalC_def, M.intNormal_opp e, normalFluxOp_neg, Matrix.neg_mulVec])
    have hL := twoField_one_side_mortar_energy T hB hC hT (Sum.inl e) (M.intLeftCell e)
      (M.intLeftFacet e) (M.intGeom_subset_left e) (σ (M.intLeftCell e)) (u (M.intLeftCell e))
      pHat
    have hR := twoField_one_side_mortar_energy T hB hC hT (Sum.inl e) (M.intRightCell e)
      (M.intRightFacet e) (M.intGeom_subset_right e) (σ (M.intRightCell e)) (u (M.intRightCell e))
      pHat
    rw [hjump_eq]; linarith [hL, hR, hCopp]
  have hBdryEq : ∀ e : BdryMortar,
      mBHat M sys (Sum.inr e) (M.bdryCell e) (M.bdryFacet e) (σ (M.bdryCell e)) uHat +
      mFluxU M sys T (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
        (σ (M.bdryCell e)) (u (M.bdryCell e)) uHat -
      mBU M sys (Sum.inr e) (M.bdryCell e) (M.bdryFacet e) (σ (M.bdryCell e)) (u (M.bdryCell e)) -
      (1 / 2 : ℝ) * mCU M sys (Sum.inr e) (M.bdryCell e) (M.bdryFacet e) (u (M.bdryCell e)) -
      (if M.bdryKind e = .dirichlet then 0 else
        twoFieldNRBdryTerm M sys T ρ σ u uHat e (uHat (Sum.inr e))) =
      if M.bdryKind e = .dirichlet then
        M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
            ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1 +
            T (M.bdryCell e) (M.bdryFacet e) x.1) *ᵥ evalPolyVec (u (M.bdryCell e)) x.1)
          (fun x ↦ evalPolyVec (u (M.bdryCell e)) x.1)
      else
        M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
            ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1 +
            T (M.bdryCell e) (M.bdryFacet e) x.1) *ᵥ
            (evalPolyVec (u (M.bdryCell e)) x.1 - (uHat (Sum.inr e)).1 x))
          (fun x ↦ evalPolyVec (u (M.bdryCell e)) x.1 - (uHat (Sum.inr e)).1 x) +
        M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
            ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1 +
            ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ)) *ᵥ ((uHat (Sum.inr e)).1 x))
          ((uHat (Sum.inr e)).1) := by
    intro e
    obtain ⟨pHat, hpHat⟩ := (M.mem_traceSpace_iff).1 (uHat (Sum.inr e)).2
    have hp_eq : (uHat (Sum.inr e)).1 = fun x ↦ evalPolyVec pHat x.1 := funext fun x ↦ hpHat x
    have hside := twoField_one_side_mortar_energy T hB hC hT (Sum.inr e) (M.bdryCell e)
      (M.bdryFacet e) (M.bdryGeom_subset e) (σ (M.bdryCell e)) (u (M.bdryCell e)) pHat
    by_cases he : M.bdryKind e = .dirichlet
    · have hp0 : ∀ x : M.mortarGeom (Sum.inr e), evalPolyVec pHat x.1 = 0 := fun x ↦ by
        rw [← congrFun hp_eq x, hDir0 e he]; rfl
      simp only [mBHat, mFluxU, he, ↓reduceIte, hp_eq, hp0, Matrix.mulVec_zero, zero_dotProduct,
        dotProduct_zero, MortarMesh.mortarL2Inner_def, integral_zero, mul_zero, zero_add,
        sub_zero] at hside ⊢
      exact hside
    · simp only [mBHat, mFluxU, he, ↓reduceIte, hp_eq, twoFieldNRBdryTerm_def] at hside ⊢
      have hMat : ContinuousOn (fun x ↦ ρ e x • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
          twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x)
          (M.cell (M.bdryCell e)).closedSet :=
        ((hρ e he).smul continuousOn_const).add (hC.continuousOn_normalFlux _ _)
      have hnr_eq : M.mortarL2Inner (Sum.inr e)
            (fun x ↦ twoFieldFacetFluxU M sys T (M.bdryCell e) (M.bdryFacet e)
                (σ (M.bdryCell e)) (u (M.bdryCell e)) (evalPolyVec pHat x.1) x.1 -
              (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
                twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1) *ᵥ
                evalPolyVec pHat x.1)
            (fun x ↦ evalPolyVec pHat x.1) =
          M.mortarL2Inner (Sum.inr e)
            (fun x ↦ twoFieldFacetFluxU M sys T (M.bdryCell e) (M.bdryFacet e)
              (σ (M.bdryCell e)) (u (M.bdryCell e)) (evalPolyVec pHat x.1) x.1)
            (fun x ↦ evalPolyVec pHat x.1) -
          M.mortarL2Inner (Sum.inr e)
            (fun x ↦ (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
              twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1) *ᵥ
              evalPolyVec pHat x.1)
            (fun x ↦ evalPolyVec pHat x.1) :=
        mortarL2Inner_sub_left_int
          (integrable_mortar_dot (M.bdryCell e) (M.bdryFacet e) (Sum.inr e) (M.bdryGeom_subset e)
            (continuousOn_facetFluxU_poly hB hC hT (M.bdryCell e) (M.bdryFacet e)
              (σ (M.bdryCell e)) (u (M.bdryCell e)) pHat)
            (continuousOn_evalPolyVec (M.cell (M.bdryCell e)) pHat))
          (integrable_mortar_dot (M.bdryCell e) (M.bdryFacet e) (Sum.inr e) (M.bdryGeom_subset e)
            (continuousOn_matMul hMat (continuousOn_evalPolyVec (M.cell (M.bdryCell e)) pHat))
            (continuousOn_evalPolyVec (M.cell (M.bdryCell e)) pHat))
      have hbdry_comb : M.mortarL2Inner (Sum.inr e)
            (fun x ↦ (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
              twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1) *ᵥ
              evalPolyVec pHat x.1)
            (fun x ↦ evalPolyVec pHat x.1) -
          (1 / 2 : ℝ) * M.mortarL2Inner (Sum.inr e)
            (fun x ↦ twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1 *ᵥ
              evalPolyVec pHat x.1)
            (fun x ↦ evalPolyVec pHat x.1) =
          M.mortarL2Inner (Sum.inr e)
            (fun x ↦ ((1 / 2 : ℝ) • twoFieldNormalC sys
              ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1 +
              ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ)) *ᵥ evalPolyVec pHat x.1)
            (fun x ↦ evalPolyVec pHat x.1) := by
        simp only [MortarMesh.mortarL2Inner_def]
        rw [← integral_const_mul, ← integral_sub
          (integrable_mortar_dot (M.bdryCell e) (M.bdryFacet e) (Sum.inr e) (M.bdryGeom_subset e)
            (continuousOn_matMul hMat (continuousOn_evalPolyVec (M.cell (M.bdryCell e)) pHat))
            (continuousOn_evalPolyVec (M.cell (M.bdryCell e)) pHat))
          ((integrable_mortar_dot (M.bdryCell e) (M.bdryFacet e) (Sum.inr e) (M.bdryGeom_subset e)
            (continuousOn_matMul (hC.continuousOn_normalFlux _ _)
              (continuousOn_evalPolyVec (M.cell (M.bdryCell e)) pHat))
            (continuousOn_evalPolyVec (M.cell (M.bdryCell e)) pHat)).const_mul (1 / 2 : ℝ))]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, add_dotProduct, smul_dotProduct,
          smul_eq_mul]; ring
      rw [hnr_eq]; linarith [hside, hbdry_comb]
  have hSumInt := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) ↦ hIntEq e
  have hSumBdry := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) ↦ hBdryEq e
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_add]
    at hSumInt hSumBdry
  simp only [twoFieldGlobalEnergyRHS_def, Finset.sum_add_distrib, mul_add]
  linarith

/-- **Global energy identity**: when `(σ, u, uHat)` solves the homogeneous global two-field
$hp$-HDG system (`twoFieldPrimalBilinFun ... (σ, u, uHat) w = 0` for all `w`), the Dirichlet
boundary condition gives `uHat|_{Γ_D} = 0` and testing with `w = (σ, u, uHat)` yields the global
energy balance. -/
theorem twoField_global_energy_eq [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀)
    {σ : VolumeSpace M mSigma} {u : VolumeSpace M mU} {uHat : TraceProductSpace M mU}
    (hsol : ∀ w : twoFieldPrimalSpace M mSigma mU,
      twoFieldPrimalBilinFun M sys T ρ (σ, u, uHat) w = 0) :
    twoFieldGlobalEnergyRHS M sys T ρ σ u uHat = 0 := by
  have heq := (twoFieldPrimalBilin_iff_equations M sys T ρ 0 0 0 0 σ u uHat).1 (fun w ↦ by
    rw [hsol w, twoFieldPrimalRhsFun_zero])
  have hDir0 : ∀ e : BdryMortar, M.bdryKind e = .dirichlet → (uHat (Sum.inr e)).1 = 0 :=
    fun e he ↦ congrArg Subtype.val <|
      (M.mortarL2Inner_self_eq_zero_iff (Sum.inr e) (uHat (Sum.inr e))).1 <|
        (heq.2.2.2.2 e he (uHat (Sum.inr e))).trans (M.mortarL2Inner_zero_left (Sum.inr e) _)
  rw [← twoField_global_energy_eq_of_dirichlet_zero T ρ hB hC hT hρ hB_const σ u uHat hDir0,
    hsol (σ, u, uHat)]

end EnergyIdentities

/-! ### Local and Global Conservation Laws -/

section Conservation

variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

private lemma integrable_mortar_trace_eval_const {m : ℕ}
    {M : MortarMesh d Cell IntMortar BdryMortar} (K : Cell) (f : Fin (M.cell K).numFacets)
    (e : IntMortar ⊕ BdryMortar) (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin mU) ℝ}
    (hA : ContinuousOn A (M.cell K).closedSet) (uHat : M.TraceSpace e mU)
    (v : Fin m → ℝ) :
    Integrable (fun x : M.mortarGeom e ↦ (A x.1 *ᵥ uHat.1 x) ⬝ᵥ v)
      (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨p, hp⟩ := (M.mem_traceSpace_iff).1 uHat.2
  rw [show (fun x : M.mortarGeom e ↦ (A x.1 *ᵥ uHat.1 x) ⬝ᵥ v) =
    fun x ↦ (A x.1 *ᵥ evalPolyVec p x.1) ⬝ᵥ v by ext x; rw [hp x]]
  exact integrable_mortar_dot K f e hsub (continuousOn_matMul hA (continuousOn_evalPolyVec _ p))
    continuousOn_const

private lemma integrable_mortar_fluxU_const {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : TwoFieldFriedrichs d mSigma mU}
    {T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ}
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (K : Cell) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU)
    (uHat : M.TraceSpace e mU) (v : Fin mU → ℝ) :
    Integrable (fun x : M.mortarGeom e ↦
      twoFieldFacetFluxU M sys T K f σ u (uHat.1 x) x.1 ⬝ᵥ v)
      (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨p, hp⟩ := (M.mem_traceSpace_iff).1 uHat.2
  rw [show (fun x : M.mortarGeom e ↦
      twoFieldFacetFluxU M sys T K f σ u (uHat.1 x) x.1 ⬝ᵥ v) =
    fun x ↦ twoFieldFacetFluxU M sys T K f σ u (evalPolyVec p x.1) x.1 ⬝ᵥ v by
      ext x; rw [hp x]]
  exact integrable_mortar_dot K f e hsub (continuousOn_facetFluxU_poly hB hC hT K f σ u p)
    continuousOn_const

/-- Constant trace function `v` on every interior and boundary mortar. -/
def constTraceSpace (M : MortarMesh d Cell IntMortar BdryMortar) {m : ℕ} (v : Fin m → ℝ) :
    TraceProductSpace M m :=
  fun e ↦ ⟨fun _ ↦ v,
    (M.mem_traceSpace_iff).2 ⟨constPolyVec d (M.mortarDeg e) v, fun _ ↦ by simp⟩⟩

@[simp] theorem constTraceSpace_coe (M : MortarMesh d Cell IntMortar BdryMortar) {m : ℕ}
    (v : Fin m → ℝ) (e : IntMortar ⊕ BdryMortar) :
    ((constTraceSpace M v e).1 : M.mortarGeom e → Fin m → ℝ) = fun _ ↦ v := by
  dsimp [constTraceSpace]

private lemma pderiv_constPolyVec_eq_zero {deg m : ℕ} (k : Fin d) (v : Fin m → ℝ) :
    partialDeriv k (evalPolyVec (constPolyVec d deg v)) = 0 := by
  rw [show partialDeriv k (evalPolyVec (constPolyVec d deg v)) =
    evalPolyVec (pderivPolyVec k (constPolyVec d deg v)) from
    funext fun x ↦ partialDeriv_evalPolyVec k (constPolyVec d deg v) x]
  ext x j; simp [pderivPolyVec_constPolyVec]

/-- **Local auxiliary conservation**: testing `twoFieldCellLocal1` with a constant vector `vσ`
eliminates the spatial derivative term. -/
theorem twoField_local_conservation_sigma [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    {K : Cell} {σK : PolyVec d (M.cellDeg K) mSigma} {uK : PolyVec d (M.cellDeg K) mU}
    {uHat : TraceProductSpace M mU} {fσ : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ}
    (hloc1 : ∀ wσ : PolyVec d (M.cellDeg K) mSigma,
      twoFieldCellLocal1 M sys K σK uK uHat wσ = cellL2Inner (M.cell K) fσ (evalPolyVec wσ))
    (vσ : Fin mSigma → ℝ) :
    cellL2Inner (M.cell K)
        (fun x ↦ sys.Gss x *ᵥ evalPolyVec σK x + sys.Gsu x *ᵥ evalPolyVec uK x) (fun _ ↦ vσ) +
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (uHat (Sum.inl e)).1 x)
          (fun _ ↦ vσ))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (uHat (Sum.inr e)).1 x)
          (fun _ ↦ vσ)) =
      cellL2Inner (M.cell K) fσ (fun _ ↦ vσ) := by
  have h := hloc1 (constPolyVec d (M.cellDeg K) vσ)
  rw [twoFieldCellLocal1_def] at h
  simp only [pderiv_constPolyVec_eq_zero, cellL2Inner_zero_right, Finset.sum_const_zero,
    neg_zero, zero_add] at h
  rwa [show evalPolyVec (constPolyVec d (M.cellDeg K) vσ) = fun _ ↦ vσ from
    funext fun x ↦ evalPolyVec_constPolyVec d (M.cellDeg K) vσ x] at h

/-- **Local primary conservation**: testing `twoFieldCellLocal2` with a constant vector `vU`
eliminates the spatial derivative term and yields the conservative cell flux balance. -/
theorem twoField_local_conservation_u [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    {T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ}
    {K : Cell} {σK : PolyVec d (M.cellDeg K) mSigma} {uK : PolyVec d (M.cellDeg K) mU}
    {uHat : TraceProductSpace M mU} {fU : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ}
    (hloc2 : ∀ wu : PolyVec d (M.cellDeg K) mU,
      twoFieldCellLocal2 M sys T K σK uK uHat wu = cellL2Inner (M.cell K) fU (evalPolyVec wu))
    (vU : Fin mU → ℝ) :
    cellL2Inner (M.cell K)
        (fun x ↦ sys.Gus x *ᵥ evalPolyVec σK x + sys.Guu x *ᵥ evalPolyVec uK x) (fun _ ↦ vU) +
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldFacetFluxU M sys T K f σK uK ((uHat (Sum.inl e)).1 x) x.1) (fun _ ↦ vU))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ twoFieldFacetFluxU M sys T K f σK uK ((uHat (Sum.inr e)).1 x) x.1)
          (fun _ ↦ vU)) =
      cellL2Inner (M.cell K) fU (fun _ ↦ vU) := by
  have h := hloc2 (constPolyVec d (M.cellDeg K) vU)
  rw [twoFieldCellLocal2_def] at h
  simp only [pderiv_constPolyVec_eq_zero, cellL2Inner_zero_right, Finset.sum_const_zero,
    neg_zero, zero_add] at h
  rwa [show evalPolyVec (constPolyVec d (M.cellDeg K) vU) = fun _ ↦ vU from
    funext fun x ↦ evalPolyVec_constPolyVec d (M.cellDeg K) vU x] at h

private lemma sum_sub_ite_zero_sub {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (a b : ι → ℝ) :
    (∑ i : ι, a i) - (∑ i : ι, if p i then 0 else a i - b i) =
      ∑ i : ι, if p i then a i else b i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : p i <;> simp [hi]

/-- **Global conservation**: testing the global two-field $hp$-HDG scheme against `wσ = 0`,
constant `wu = vU`, and `wHat = vU` away from Dirichlet boundaries cancels all interior mortar flux
jumps and yields the global conservation balance. -/
theorem twoField_global_conservation [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
    {T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ}
    {ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
    (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    {fσ : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ}
    {fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ}
    {σ : VolumeSpace M mSigma} {u : VolumeSpace M mU} {uHat : TraceProductSpace M mU}
    (hsol : ∀ w : twoFieldPrimalSpace M mSigma mU,
      twoFieldPrimalBilinFun M sys T ρ (σ, u, uHat) w = twoFieldPrimalRhsFun M fσ fU gD gNR w)
    (vU : Fin mU → ℝ) :
    (∑ K : Cell, cellL2Inner (M.cell K)
        (fun x ↦ sys.Gus x *ᵥ evalPolyVec (σ K) x + sys.Guu x *ᵥ evalPolyVec (u K) x)
        (fun _ ↦ vU)) +
      (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then
        M.mortarL2Inner (Sum.inr e)
          (fun x ↦ twoFieldFacetFluxU M sys T (M.bdryCell e) (M.bdryFacet e)
            (σ (M.bdryCell e)) (u (M.bdryCell e)) ((uHat (Sum.inr e)).1 x) x.1) (fun _ ↦ vU)
      else
        M.mortarL2Inner (Sum.inr e)
          (fun x ↦ (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
            twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1) *ᵥ
            ((uHat (Sum.inr e)).1 x)) (fun _ ↦ vU)) =
      (∑ K : Cell, cellL2Inner (M.cell K) fU (fun _ ↦ vU)) -
        (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then 0 else
          M.mortarL2Inner (Sum.inr e) (fun x ↦ gNR x.1) (fun _ ↦ vU)) := by
  classical
  let wuC : VolumeSpace M mU := fun K ↦ constPolyVec d (M.cellDeg K) vU
  let wHatNR : TraceProductSpace M mU := fun e ↦ match e with
    | Sum.inl ei => constTraceSpace M vU (Sum.inl ei)
    | Sum.inr eb => if M.bdryKind eb = .dirichlet then 0 else constTraceSpace M vU (Sum.inr eb)
  have h := hsol (0, wuC, wHatNR)
  have hev : ∀ K, evalPolyVec (wuC K) = fun _ ↦ vU := fun K ↦
    funext fun x ↦ evalPolyVec_constPolyVec d (M.cellDeg K) vU x
  have hK : ∀ K : Cell, twoFieldCellLocal2 M sys T K (σ K) (u K) uHat (wuC K) =
      cellL2Inner (M.cell K)
        (fun x ↦ sys.Gus x *ᵥ evalPolyVec (σ K) x + sys.Guu x *ᵥ evalPolyVec (u K) x)
        (fun _ ↦ vU) +
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldFacetFluxU M sys T K f (σ K) (u K) ((uHat (Sum.inl e)).1 x) x.1)
          (fun _ ↦ vU))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ twoFieldFacetFluxU M sys T K f (σ K) (u K) ((uHat (Sum.inr e)).1 x) x.1)
          (fun _ ↦ vU)) := fun K ↦ by
    simp only [twoFieldCellLocal2_def, wuC, pderiv_constPolyVec_eq_zero, cellL2Inner_zero_right,
      Finset.sum_const_zero, neg_zero, zero_add]
    rw [hev K]
  have hInt : ∀ e : IntMortar, twoFieldIntJumpTerm M sys T σ u uHat e (wHatNR (Sum.inl e)) =
      M.mortarL2Inner (Sum.inl e)
        (fun x ↦ twoFieldFacetFluxU M sys T (M.intLeftCell e) (M.intLeftFacet e)
          (σ (M.intLeftCell e)) (u (M.intLeftCell e)) ((uHat (Sum.inl e)).1 x) x.1) (fun _ ↦ vU) +
      M.mortarL2Inner (Sum.inl e)
        (fun x ↦ twoFieldFacetFluxU M sys T (M.intRightCell e) (M.intRightFacet e)
          (σ (M.intRightCell e)) (u (M.intRightCell e)) ((uHat (Sum.inl e)).1 x) x.1)
        (fun _ ↦ vU) := fun e ↦ by
    simp only [twoFieldIntJumpTerm_def, wHatNR, constTraceSpace_coe]
    exact mortarL2Inner_add_left_int
      (integrable_mortar_fluxU_const hB hC hT _ _ (Sum.inl e)
        (M.intGeom_subset_left e) (σ _) (u _) (uHat _) vU)
      (integrable_mortar_fluxU_const hB hC hT _ _ (Sum.inl e)
        (M.intGeom_subset_right e) (σ _) (u _) (uHat _) vU)
  have hNR : ∀ e : BdryMortar, (if M.bdryKind e = .dirichlet then 0 else
      twoFieldNRBdryTerm M sys T ρ σ u uHat e (wHatNR (Sum.inr e))) =
      if M.bdryKind e = .dirichlet then 0 else
        M.mortarL2Inner (Sum.inr e)
          (fun x ↦ twoFieldFacetFluxU M sys T (M.bdryCell e) (M.bdryFacet e)
            (σ (M.bdryCell e)) (u (M.bdryCell e)) ((uHat (Sum.inr e)).1 x) x.1) (fun _ ↦ vU) -
        M.mortarL2Inner (Sum.inr e)
          (fun x ↦ (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
            twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1) *ᵥ
            ((uHat (Sum.inr e)).1 x)) (fun _ ↦ vU) := fun e ↦ by
    by_cases he : M.bdryKind e = .dirichlet
    · simp [he]
    · simp only [he, ↓reduceIte, twoFieldNRBdryTerm_def, wHatNR, constTraceSpace_coe,
        MortarMesh.mortarL2Inner_def, sub_dotProduct]
      exact integral_sub
        (integrable_mortar_fluxU_const hB hC hT _ _ (Sum.inr e)
          (M.bdryGeom_subset e) (σ _) (u _) (uHat _) vU)
        (integrable_mortar_trace_eval_const (M.bdryCell e) (M.bdryFacet e) (Sum.inr e)
          (M.bdryGeom_subset e)
          (((hρ e he).smul continuousOn_const).add (hC.continuousOn_normalFlux _ _))
          (uHat _) vU)
  have hDir0 (g : ∀ e : BdryMortar, M.mortarGeom (Sum.inr e) → Fin mU → ℝ) :
      (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then
        M.mortarL2Inner (Sum.inr e) (g e) (wHatNR (Sum.inr e)).1 else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      by_cases he : M.bdryKind e = .dirichlet <;>
        [simp only [he, ↓reduceIte, wHatNR, Submodule.coe_zero, M.mortarL2Inner_zero_right];
          simp [he]]
  have hSumRhsU : (∑ K : Cell, cellL2Inner (M.cell K) fU (evalPolyVec (wuC K))) =
      ∑ K : Cell, cellL2Inner (M.cell K) fU (fun _ ↦ vU) :=
    Finset.sum_congr rfl fun K _ ↦ by rw [hev K]
  have hSumK : (∑ K : Cell, twoFieldCellLocal2 M sys T K (σ K) (u K) uHat (wuC K)) =
      (∑ K : Cell, cellL2Inner (M.cell K)
        (fun x ↦ sys.Gus x *ᵥ evalPolyVec (σ K) x + sys.Guu x *ᵥ evalPolyVec (u K) x)
        (fun _ ↦ vU)) +
      (∑ e : IntMortar,
        (M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldFacetFluxU M sys T (M.intLeftCell e) (M.intLeftFacet e)
            (σ (M.intLeftCell e)) (u (M.intLeftCell e)) ((uHat (Sum.inl e)).1 x) x.1)
          (fun _ ↦ vU) +
        M.mortarL2Inner (Sum.inl e)
          (fun x ↦ twoFieldFacetFluxU M sys T (M.intRightCell e) (M.intRightFacet e)
            (σ (M.intRightCell e)) (u (M.intRightCell e)) ((uHat (Sum.inl e)).1 x) x.1)
          (fun _ ↦ vU))) +
      (∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
        (fun x ↦ twoFieldFacetFluxU M sys T (M.bdryCell e) (M.bdryFacet e)
          (σ (M.bdryCell e)) (u (M.bdryCell e)) ((uHat (Sum.inr e)).1 x) x.1) (fun _ ↦ vU)) := by
    rw [Finset.sum_congr rfl fun K _ ↦ hK K, Finset.sum_add_distrib, sum_cellFacetSumMortars_eq,
      add_assoc]
  have hSumInt : (∑ e : IntMortar, twoFieldIntJumpTerm M sys T σ u uHat e (wHatNR (Sum.inl e))) =
      _ := Finset.sum_congr rfl fun e _ ↦ hInt e
  have hSumNR : (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then 0 else
      twoFieldNRBdryTerm M sys T ρ σ u uHat e (wHatNR (Sum.inr e))) = _ :=
    Finset.sum_congr rfl fun e _ ↦ hNR e
  have hSumRNR : (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then 0 else
      M.mortarL2Inner (Sum.inr e) (fun x ↦ gNR x.1) (wHatNR (Sum.inr e)).1) =
      ∑ e : BdryMortar, if M.bdryKind e = .dirichlet then 0 else
        M.mortarL2Inner (Sum.inr e) (fun x ↦ gNR x.1) (fun _ ↦ vU) :=
    Finset.sum_congr rfl fun e _ ↦ by
      by_cases he : M.bdryKind e = .dirichlet <;> simp [he, wHatNR, constTraceSpace_coe]
  simp only [twoFieldPrimalBilinFun_def, twoFieldPrimalRhsFun_def, Pi.zero_apply,
    twoFieldCellLocal1_zero_right, evalPolyVec_zero, cellL2Inner_zero_right,
    Finset.sum_const_zero, zero_add] at h
  rw [hSumK, hSumInt, hSumNR, hDir0, hSumRhsU, hSumRNR, hDir0, add_zero, add_zero] at h
  have hBsplit := sum_sub_ite_zero_sub (fun e : BdryMortar ↦ M.bdryKind e = .dirichlet)
    (fun e ↦ M.mortarL2Inner (Sum.inr e)
      (fun x ↦ twoFieldFacetFluxU M sys T (M.bdryCell e) (M.bdryFacet e)
        (σ (M.bdryCell e)) (u (M.bdryCell e)) ((uHat (Sum.inr e)).1 x) x.1) (fun _ ↦ vU))
    (fun e ↦ M.mortarL2Inner (Sum.inr e)
      (fun x ↦ (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
        twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1) *ᵥ
        ((uHat (Sum.inr e)).1 x)) (fun _ ↦ vU))
  linarith [hBsplit]

end Conservation

end Papers.arxiv_2304_03690

end
