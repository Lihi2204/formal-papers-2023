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

public import Papers.arxiv_2304_03690.TwoFieldHDGWellPosed
public import Papers.arxiv_2304_03690.AdjointOneField

/-!
# Discrete Adjoint Two-Field $hp$-HDG Formulation, Errata, and Well-Posedness

Formalization of the discrete adjoint two-field $hp$-HDG equations, errata refutations, and
local/global well-posedness (`arXiv:2304.03690v1`, Appendix A, lines 56--124), proved under
standard Lean axioms:
* `twoFieldLocalAdjointBilin`, `twoFieldAdjointBilin`, `twoField_lagrangian_first_order`,
  `adjoint_wellPosed_iff_primal_wellPosed`: transpose bilinear forms and Lagrangian optimality.
* `twoFieldAdjointLocal1`, `twoFieldAdjointLocal2`, `twoFieldAdjointIntJump`,
  `twoFieldAdjointBdryFlux`, `twoFieldAdjointDirichletTerm`, `twoFieldPrimalBilin_eq_ibp`,
  `twoFieldAdjointBilin_iff_equations`: Gauss--Green IBP identity and variational equivalence.
* `existsUnique_mortarL2Proj`, `mortarL2Proj`, `exists_not_twoFieldAdjoint_local_literal`,
  `exists_not_twoFieldAdjoint_global_literal`, `exists_not_twoFieldAdjoint_dirichlet_literal`:
  mortar `L²`-projection and `hpNonconMesh` errata refutations.
* `twoField_full_adjoint_{local,global}_wellPosed*`,
  `twoField_partial_adjoint_{local,global}_wellPosed*`: adjoint well-posedness theorems.
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti Matrix
open scoped Matrix.Norms.Elementwise MatrixOrder Topology

namespace Papers.arxiv_2304_03690

/-! ### 1. Discrete Adjoint Bilinear Forms and Lagrangian Optimality -/

section AdjointBilin

variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

section LocalBilin
variable [Fintype IntMortar] [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar BdryMortar)
  (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets →
    EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (K : Cell) (hB : IsCellwiseC1On M sys.Ω
    sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C) (hT : ∀ f, ContinuousOn (T K f) (M.cell
    K).closedSet)

/-- Local discrete adjoint bilinear form on cell `K` (`twoFieldLocalBilin.flip`). -/
def twoFieldLocalAdjointBilin :
    LinearMap.BilinForm ℝ (PolyVec d (M.cellDeg K) mSigma × PolyVec d (M.cellDeg K) mU) :=
  (twoFieldLocalBilin M sys T K hB hC hT).flip

theorem twoFieldLocalAdjointBilin_def : twoFieldLocalAdjointBilin M sys T K hB hC hT =
    (twoFieldLocalBilin M sys T K hB hC hT).flip := by rfl

@[simp] theorem twoFieldLocalAdjointBilin_apply
    (ψ δz : PolyVec d (M.cellDeg K) mSigma × PolyVec d (M.cellDeg K) mU) :
    twoFieldLocalAdjointBilin M sys T K hB hC hT ψ δz =
      twoFieldCellLocal1 M sys K δz.1 δz.2 0 ψ.1 + twoFieldCellLocal2 M sys T K δz.1 δz.2 0 ψ.2 :=
  by rw [twoFieldLocalAdjointBilin_def, LinearMap.BilinForm.flip_apply, twoFieldLocalBilin_apply]

theorem twoFieldLocalAdjointBilin_eq_primal
    (ψ δz : PolyVec d (M.cellDeg K) mSigma × PolyVec d (M.cellDeg K) mU) :
    twoFieldLocalAdjointBilin M sys T K hB hC hT ψ δz =
      twoFieldLocalBilin M sys T K hB hC hT δz ψ := by rfl
end LocalBilin

section GlobalBilin
variable [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar
    BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets →
    EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (ρ : BdryMortar → EuclideanSpace ℝ
    (Fin d) → ℝ) (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
  (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
  (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)

/-- Global discrete adjoint bilinear form on `twoFieldPrimalSpace M mSigma mU`. -/
def twoFieldAdjointBilin : LinearMap.BilinForm ℝ (twoFieldPrimalSpace M mSigma mU) :=
  (twoFieldPrimalBilin M sys T ρ hB hC hT hρ).flip

theorem twoFieldAdjointBilin_def : twoFieldAdjointBilin M sys T ρ hB hC hT hρ =
    (twoFieldPrimalBilin M sys T ρ hB hC hT hρ).flip := by rfl

@[simp] theorem twoFieldAdjointBilin_apply (ψ δz : twoFieldPrimalSpace M mSigma mU) :
    twoFieldAdjointBilin M sys T ρ hB hC hT hρ ψ δz = twoFieldPrimalBilinFun M sys T ρ δz ψ := by
  rw [twoFieldAdjointBilin_def, LinearMap.BilinForm.flip_apply, twoFieldPrimalBilin_apply]

theorem twoFieldAdjointBilin_eq_primal (ψ δz : twoFieldPrimalSpace M mSigma mU) :
    twoFieldAdjointBilin M sys T ρ hB hC hT hρ ψ δz =
      twoFieldPrimalBilin M sys T ρ hB hC hT hρ δz ψ := by rfl

/-- **Lagrangian first-order optimality** for the two-field discrete adjoint formulation. -/
theorem twoField_lagrangian_first_order (J rhs : Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU))
    (z ψ : twoFieldPrimalSpace M mSigma mU) :
    let L : twoFieldPrimalSpace M mSigma mU → twoFieldPrimalSpace M mSigma mU → ℝ :=
      fun u w ↦ J u + (twoFieldPrimalBilin M sys T ρ hB hC hT hρ u w - rhs w)
    ((∀ δz, L (z + δz) ψ - L z ψ = 0) ∧ (∀ δψ, L z (ψ + δψ) - L z ψ = 0)) ↔
      (∀ δz, twoFieldAdjointBilin M sys T ρ hB hC hT hρ ψ δz = -J δz) ∧
      (∀ δψ, twoFieldPrimalBilin M sys T ρ hB hC hT hρ z δψ = rhs δψ) := by
  intro L; refine ⟨fun ⟨hz, hψ⟩ ↦ ⟨fun δz ↦ ?_, fun δψ ↦ ?_⟩, fun ⟨hz, hψ⟩ ↦ ⟨fun δz ↦ ?_,
    fun δψ ↦ ?_⟩⟩ <;> [have h := hz δz; have h := hψ δψ; have h := hz δz; have h := hψ δψ] <;>
    simp only [L, map_add, LinearMap.add_apply, twoFieldAdjointBilin_eq_primal] at h ⊢ <;> linarith
end GlobalBilin

/-- **Finite-dimensional transpose well-posedness duality** (`AppendixA.tex`, lines 122--124). -/
theorem adjoint_wellPosed_iff_primal_wellPosed {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) :
    (∀ rhs : Module.Dual ℝ V, ∃! z : V, ∀ w : V, B z w = rhs w) ↔
      (∀ rhs : Module.Dual ℝ V, ∃! ψ : V, ∀ δz : V, B.flip ψ δz = rhs δz) :=
  have fwd (A : LinearMap.BilinForm ℝ V) (hA : ∀ r : Module.Dual ℝ V, ∃! z, ∀ w, A z w = r w) :
      ∀ rhs : Module.Dual ℝ V, ∃! ψ : V, ∀ δz : V, A.flip ψ δz = rhs δz :=
    (existsUnique_primal_and_adjoint_of_ker_eq_zero (B := A) fun _ hz ↦
      (hA 0).unique hz fun _ ↦ LinearMap.BilinForm.zero_left _).2
  ⟨fwd B, fun hflip ↦ fwd B.flip hflip⟩

end AdjointBilin

/-! ### 2. Exact Integration-by-Parts Decomposition -/

section ExactIBP
variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

section AdjOps
variable (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)

/-- Cell-facet adjoint `u`-flux operator `-B_nᵀ ψ_σ - C_nᵀ ψ̂_u + Tᵀ (ψ_u - ψ̂_u)`. -/
abbrev twoFieldAdjointFacetFluxU (T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (K : Cell)
    (f : Fin (M.cell K).numFacets) (ψσ : PolyVec d (M.cellDeg K) mSigma) (ψu : PolyVec d
      (M.cellDeg K) mU) (ψuHat : Fin mU → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin mU → ℝ :=
  -(twoFieldNormalB sys ((M.cell K).normal f) x)ᵀ *ᵥ evalPolyVec ψσ x - (twoFieldNormalC sys
    ((M.cell K).normal f) x)ᵀ *ᵥ ψuHat + (T K f x)ᵀ *ᵥ (evalPolyVec ψu x - ψuHat)

/-- Repaired first local adjoint equation on cell `K` (`eq:Fds_two_ad_hdg_local1`). -/
def twoFieldAdjointLocal1 [Fintype IntMortar] [Fintype BdryMortar] (K : Cell)
    (ψσ : VolumeSpace M mSigma) (ψu : VolumeSpace M mU) (ψuHat : TraceProductSpace M mU)
    (δσK : PolyVec d (M.cellDeg K) mSigma) : ℝ :=
  ∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec (ψu K)) (partialDeriv k fun x ↦ (sys.B k x)ᵀ
    *ᵥ evalPolyVec δσK x) + cellL2Inner (M.cell K) (fun x ↦ (sys.Gss x)ᵀ *ᵥ evalPolyVec (ψσ K) x
    + (sys.Gus x)ᵀ *ᵥ evalPolyVec (ψu K) x) (evalPolyVec δσK) - cellFacetSumMortars M K (fun f e ↦
    M.mortarL2Inner (Sum.inl e) (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (ψuHat
    (Sum.inl e)).1 x) (fun x ↦ evalPolyVec δσK x.1)) (fun f e ↦ if M.bdryKind e = .dirichlet then
    0 else M.mortarL2Inner (Sum.inr e) (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ
    (ψuHat (Sum.inr e)).1 x) (fun x ↦ evalPolyVec δσK x.1))

/-- Repaired second local adjoint equation on cell `K` (`eq:Fds_two_ad_hdg_local2`). -/
def twoFieldAdjointLocal2 [Fintype IntMortar] [Fintype BdryMortar]
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU)
      (Fin mU) ℝ) (K : Cell) (ψσ : VolumeSpace M mSigma) (ψu : VolumeSpace M mU) (ψuHat :
      TraceProductSpace M mU) (δuK : PolyVec d (M.cellDeg K) mU) : ℝ :=
  ∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec (ψσ K)) (partialDeriv k fun x ↦ sys.B k x *ᵥ
    evalPolyVec δuK x) + ∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec (ψu K)) (partialDeriv k
    fun x ↦ sys.C k x *ᵥ evalPolyVec δuK x) + cellL2Inner (M.cell K) (fun x ↦ (sys.Gsu x)ᵀ *ᵥ
    evalPolyVec (ψσ K) x + (sys.Guu x)ᵀ *ᵥ evalPolyVec (ψu K) x) (evalPolyVec δuK) +
    cellFacetSumMortars M K (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦
    twoFieldAdjointFacetFluxU M sys T K f (ψσ K) (ψu K) ((ψuHat (Sum.inl e)).1 x) x.1) (fun x ↦
    evalPolyVec δuK x.1)) (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ if M.bdryKind e =
    .dirichlet then -(twoFieldNormalB sys ((M.cell K).normal f) x.1)ᵀ *ᵥ evalPolyVec (ψσ K) x.1 +
    (T K f x.1)ᵀ *ᵥ evalPolyVec (ψu K) x.1 else twoFieldAdjointFacetFluxU M sys T K f (ψσ K) (ψu K)
    ((ψuHat (Sum.inr e)).1 x) x.1) (fun x ↦ evalPolyVec δuK x.1))

/-- Interior mortar adjoint flux-jump `⟨⟦-B_nᵀ ψ_σ - C_nᵀ ψ̂_u + Tᵀ (ψ_u - ψ̂_u)⟧, δû⟩_e`. -/
def twoFieldAdjointIntJump (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ) (ψσ : VolumeSpace M mSigma) (ψu : VolumeSpace M mU)
    (ψuHat : TraceProductSpace M mU) (e : IntMortar) (δuHat : TraceProductSpace M mU) : ℝ :=
  M.mortarL2Inner (Sum.inl e) (fun x ↦ twoFieldAdjointFacetFluxU M sys T (M.intLeftCell e)
    (M.intLeftFacet e) (ψσ (M.intLeftCell e)) (ψu (M.intLeftCell e)) ((ψuHat (Sum.inl e)).1 x) x.1
    + twoFieldAdjointFacetFluxU M sys T (M.intRightCell e) (M.intRightFacet e) (ψσ
    (M.intRightCell e)) (ψu (M.intRightCell e)) ((ψuHat (Sum.inl e)).1 x) x.1)
    (δuHat (Sum.inl e)).1

/-- Boundary mortar adjoint flux pairing `⟨-B_nᵀ ψ_σ - C_nᵀ ψ̂_u + Tᵀ (ψ_u - ψ̂_u), δû⟩_e`. -/
def twoFieldAdjointBdryFlux (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ) (ψσ : VolumeSpace M mSigma) (ψu : VolumeSpace M mU)
    (ψuHat : TraceProductSpace M mU) (e : BdryMortar) (δuHat : TraceProductSpace M mU) : ℝ :=
  M.mortarL2Inner (Sum.inr e) (fun x ↦ twoFieldAdjointFacetFluxU M sys T (M.bdryCell e)
    (M.bdryFacet e) (ψσ (M.bdryCell e)) (ψu (M.bdryCell e)) ((ψuHat (Sum.inr e)).1 x) x.1)
    (δuHat (Sum.inr e)).1

/-- Dirichlet boundary adjoint residual `⟨B_nᵀ ψ_σ - Tᵀ ψ_u + ψ̂_u, δû⟩_e`
(`eq:Fds_two_ad_hdg_Dirichlet`, repaired). -/
def twoFieldAdjointDirichletTerm (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ
      (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (ψσ : VolumeSpace M mSigma) (ψu : VolumeSpace M mU)
    (ψuHat : TraceProductSpace M mU) (e : BdryMortar) (δuHat : TraceProductSpace M mU) : ℝ :=
  M.mortarL2Inner (Sum.inr e) (fun x ↦ (twoFieldNormalB sys ((M.cell (M.bdryCell e)).normal
    (M.bdryFacet e)) x.1)ᵀ *ᵥ evalPolyVec (ψσ (M.bdryCell e)) x.1 - (T (M.bdryCell e)
    (M.bdryFacet e) x.1)ᵀ *ᵥ evalPolyVec (ψu (M.bdryCell e)) x.1 + (ψuHat (Sum.inr e)).1 x)
    (δuHat (Sum.inr e)).1

private lemma partialDeriv_fun_zero {m : ℕ} (k : Fin d) :
    partialDeriv k (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : Fin m → ℝ)) = 0 := by
  ext _ _; simp [partialDeriv_def]
private lemma partialDeriv_zero {m : ℕ} (k : Fin d) :
    partialDeriv k (0 : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) = 0 := partialDeriv_fun_zero k
private lemma twoFieldAdjointLocal1_zero_right [Fintype IntMortar] [Fintype BdryMortar] (K : Cell)
    (ψσ : VolumeSpace M mSigma) (ψu : VolumeSpace M mU) (ψuHat : TraceProductSpace M mU) :
    twoFieldAdjointLocal1 M sys K ψσ ψu ψuHat 0 = 0 := by
  simp only [twoFieldAdjointLocal1, evalPolyVec_zero, Pi.zero_apply, Matrix.mulVec_zero,
    partialDeriv_fun_zero, cellL2Inner_zero_right, Finset.sum_const_zero, cellFacetSumMortars_def,
    add_zero, show (fun _ ↦ (0 : Fin mSigma → ℝ)) = 0 from rfl, M.mortarL2Inner_zero_right,
    ite_self, sub_zero]
private lemma twoFieldAdjointLocal2_zero_right [Fintype IntMortar] [Fintype BdryMortar]
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU)
      (Fin mU) ℝ) (K : Cell) (ψσ : VolumeSpace M mSigma) (ψu : VolumeSpace M mU) (ψuHat :
      TraceProductSpace M mU) : twoFieldAdjointLocal2 M sys T K ψσ ψu ψuHat 0 = 0 := by
  simp only [twoFieldAdjointLocal2, evalPolyVec_zero, Pi.zero_apply, Matrix.mulVec_zero,
    partialDeriv_fun_zero, partialDeriv_zero, cellL2Inner_zero_right, Finset.sum_const_zero,
    cellFacetSumMortars_def, add_zero, show (fun _ ↦ (0 : Fin mU → ℝ)) = 0 from rfl,
    M.mortarL2Inner_zero_right]
end AdjOps

section ContHelpers
variable {s : Set (EuclideanSpace ℝ (Fin d))} {m m₁ m₂ : ℕ}
private lemma contOn_matMulRect {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m₁) (Fin m₂) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → Fin m₂ → ℝ} (hA : ContinuousOn A s) (hu : ContinuousOn u s) :
    ContinuousOn (fun x ↦ A x *ᵥ u x) s :=
  continuousOn_pi.2 fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuousOn_pi.1 ((continuousOn_pi.1 hA) i) j).mul (continuousOn_pi.1 hu j)
private lemma contOn_transpose {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m₁) (Fin m₂) ℝ}
    (hA : ContinuousOn A s) : ContinuousOn (fun x ↦ (A x)ᵀ) s :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ continuousOn_pi.1 ((continuousOn_pi.1 hA) j) i
private lemma contOn_dot_poly {deg : ℕ} {u : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hu : ContinuousOn u s) (p : PolyVec d deg m) :
    ContinuousOn (fun x ↦ u x ⬝ᵥ evalPolyVec p x) s := contOn_dot hu (contOn_evalPolyVec _ p)
private lemma transpose_mulVec_dot_eq (A : Matrix (Fin m₁) (Fin m₂) ℝ) (u : Fin m₂ → ℝ)
    (v : Fin m₁ → ℝ) : (Aᵀ *ᵥ v) ⬝ᵥ u = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
private lemma isCellwiseC1On_transpose {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {M : MortarMesh d Cell IntMortar BdryMortar} {A : Fin d → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m₁) (Fin m₂) ℝ} (hA : IsCellwiseC1On M Ω A) :
    IsCellwiseC1On M Ω (fun k x ↦ (A k x)ᵀ) :=
  let ⟨h1, h2⟩ := (isCellwiseC1On_iff M Ω A).1 hA
  (isCellwiseC1On_iff M Ω _).2 ⟨h1, fun K ↦
    let ⟨U, hU, hKU, h⟩ := h2 K; ⟨U, hU, hKU, fun k r c ↦ h k c r⟩⟩
end ContHelpers

private lemma partialDeriv_matMulRect_evalPolyVec_eq {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {m₁ m₂ : ℕ} {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m₁) (Fin m₂) ℝ}
    (hA : ∀ r c, ContDiffOn ℝ 1 (fun x ↦ A x r c) U) {deg : ℕ} (u : PolyVec d deg m₂) (k : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) : partialDeriv k (fun y ↦ A y *ᵥ evalPolyVec u y)
      x = partialDerivMat k A x *ᵥ evalPolyVec u x + A x *ᵥ partialDeriv k (evalPolyVec u) x := by
  have hud c : DifferentiableAt ℝ (fun y ↦ evalPolyVec u y c) x :=
    (differentiableAt_pi.1 ((contDiff_evalPolyVec (n := 1) u).differentiable one_ne_zero x)) c
  have hfd : HasFDerivAt (fun y ↦ A y *ᵥ evalPolyVec u y) (ContinuousLinearMap.pi fun r ↦ ∑ c,
      (A x r c • fderiv ℝ (fun y ↦ evalPolyVec u y c) x + evalPolyVec u x c •
        fderiv ℝ (fun y ↦ A y r c) x)) x :=
    hasFDerivAt_pi.2 fun r ↦ HasFDerivAt.fun_sum (u := Finset.univ) fun c _ ↦ (((hA r c
      ).differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt.fun_mul
      (hud c).hasFDerivAt
  ext r; rw [partialDeriv_def, hfd.fderiv, ContinuousLinearMap.pi_apply, Pi.add_apply,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
    partialDerivMat_def, partialDeriv_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) c).hasFDerivAt.comp x
    ((contDiff_evalPolyVec (n := 1) u).differentiable one_ne_zero x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ evalPolyVec u y c) x = _ at hc
  rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]; ring

private lemma cell_facet_l2Inner_rect [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell) {m₁ m₂ : ℕ} {F : Fin
      (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin m₁) (Fin m₂) ℝ} (hF : ∀ f,
      ContinuousOn (F f) (M.cell K).closedSet) (u : PolyVec d (M.cellDeg K) m₂) (w : PolyVec d
      (M.cellDeg K) m₁) : ∑ f : Fin (M.cell K).numFacets, ∫ x in (M.cell K).facet f, (F f x *ᵥ
      evalPolyVec u x) ⬝ᵥ evalPolyVec w x ∂μHE[d - 1] = cellFacetSumMortars M K (fun f e ↦
      M.mortarL2Inner (Sum.inl e) (fun x ↦ F f x.1 *ᵥ evalPolyVec u x.1) (fun x ↦ evalPolyVec w
      x.1)) (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ F f x.1 *ᵥ evalPolyVec u x.1) (fun x
      ↦ evalPolyVec w x.1)) := by
  rw [cell_facet_integral_eq_sum_mortars M K fun f ↦ (M.cell K).integrableOn_facet_of_continuousOn
    (contOn_dot_poly (contOn_matMulRect (hF f) (contOn_evalPolyVec _ u)) w) f]
  simp only [cellFacetSumMortars_def]; exact Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ (M.mortarL2Inner_restrict (Sum.inl _) _ _).symm)
    (Finset.sum_congr rfl fun _ _ ↦ (M.mortarL2Inner_restrict (Sum.inr _) _ _).symm)

private lemma cell_mat_vol_ibp [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {Ω : Set (EuclideanSpace ℝ (Fin d))} {m₁ m₂ : ℕ}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m₁) (Fin m₂) ℝ} (hA : IsCellwiseC1On M Ω
      A) (K : Cell) (u : PolyVec d (M.cellDeg K) m₂) (w : PolyVec d (M.cellDeg K) m₁) :
    -∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ A k x *ᵥ evalPolyVec u x) (partialDeriv k
      (evalPolyVec w)) = ∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec w) (partialDeriv k fun x
      ↦ A k x *ᵥ evalPolyVec u x) - cellFacetSumMortars M K (fun f e ↦ M.mortarL2Inner (Sum.inl e)
      (fun x ↦ normalFluxOp (fun k ↦ A k x.1) ((M.cell K).normal f) *ᵥ evalPolyVec u x.1) (fun x ↦
      evalPolyVec w x.1)) (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ normalFluxOp (fun k ↦ A k
      x.1) ((M.cell K).normal f) *ᵥ evalPolyVec u x.1) (fun x ↦ evalPolyVec w x.1)) := by
  obtain ⟨U, hU, hKU, hA_U⟩ := ((isCellwiseC1On_iff M Ω A).1 hA).2 K
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ show cellL2Inner (M.cell K)
      (fun x ↦ A k x *ᵥ evalPolyVec u x) (partialDeriv k (evalPolyVec w)) + cellL2Inner (M.cell K)
      (evalPolyVec w) (partialDeriv k fun x ↦ A k x *ᵥ evalPolyVec u x) = ∑ f, (M.cell K).normal
      f k * ∫ x in (M.cell K).facet f, (A k x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x ∂μHE[d - 1]
      from by
    have hpm : ContinuousOn (partialDerivMat k (A k)) (M.cell K).closedSet := continuousOn_pi.2
      fun _ ↦ continuousOn_pi.2 fun _ ↦ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k
      1)).continuous.comp_continuousOn (((hA_U k _ _).continuousOn_fderivWithin hU.uniqueDiffOn
      le_rfl).congr fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm)).mono hKU
    have hcomb : cellL2Inner (M.cell K) (fun x ↦ partialDerivMat k (A k) x *ᵥ evalPolyVec u x)
        (evalPolyVec w) + cellL2Inner (M.cell K) (fun x ↦ A k x *ᵥ partialDeriv k (evalPolyVec u)
        x) (evalPolyVec w) = cellL2Inner (M.cell K) (evalPolyVec w) (partialDeriv k fun x ↦ A k x
        *ᵥ evalPolyVec u x) := by
      have hi1 := (M.cell K).integrableOn_openSet_of_continuousOn
        (contOn_dot_poly (contOn_matMulRect hpm (contOn_evalPolyVec _ u)) w)
      have hi2 := (M.cell K).integrableOn_openSet_of_continuousOn (contOn_dot_poly
        (contOn_matMulRect (u := partialDeriv k (evalPolyVec u)) (hA.continuousOn_comp K k) (by
          rw [funext (partialDeriv_evalPolyVec k u)]; exact contOn_evalPolyVec _ _)) w)
      rw [cellL2Inner_def, cellL2Inner_def, ← integral_add hi1 hi2,
        cellL2Inner_comm (M.cell K) (evalPolyVec w), cellL2Inner_def]
      exact setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet fun x hx ↦ by
        rw [partialDeriv_matMulRect_evalPolyVec_eq hU (hA_U k) u k
          (hKU ((M.cell K).openSet_subset_closedSet hx)), add_dotProduct]
    linarith [cell_ibp_matrix (M.cell K) hU hKU (hA_U k) (contDiff_evalPolyVec (n := 1)
      u).contDiffOn (contDiff_evalPolyVec (n := 1) w).contDiffOn k, hcomb]
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
  simp_rw [show ∀ f, (∑ k : Fin d, (M.cell K).normal f k * ∫ x in (M.cell K).facet f, (A k x *ᵥ
      evalPolyVec u x) ⬝ᵥ evalPolyVec w x ∂μHE[d - 1]) = ∫ x in (M.cell K).facet f, (normalFluxOp
      (fun k ↦ A k x) ((M.cell K).normal f) *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x ∂μHE[d - 1]
    from fun f ↦ by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ ↦ ((M.cell K).integrableOn_facet_of_continuousOn
        (contOn_dot_poly (contOn_matMulRect (hA.continuousOn_comp K k) (contOn_evalPolyVec _ u))
          w) f).const_mul _]
      exact setIntegral_congr_fun ((M.cell K).measurableSet_facet f) fun _ _ ↦ by
        simp [normalFluxOp_def, Matrix.sum_mulVec, Matrix.smul_mulVec, sum_dotProduct,
          smul_dotProduct]] at hsum
  rw [cell_facet_l2Inner_rect M K (hA.continuousOn_normalFlux K) u w] at hsum; linarith [hsum]

section CellGSplits
variable {m₁ m₂ m₃ : ℕ} {M : MortarMesh d Cell IntMortar BdryMortar}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} (K : Cell) (hK : (M.cell K).openSet ⊆ Ω)
include hK

private lemma cellL2_G_transpose_split {G₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin m₃) (Fin m₁) ℝ}
    (h1m : AEStronglyMeasurable G₁ (volume.restrict Ω)) (h1b : ∃ C, ∀ᵐ x ∂volume.restrict Ω,
      ‖G₁ x‖ ≤ C) {G₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin m₃) (Fin m₂) ℝ} (h2m :
      AEStronglyMeasurable G₂ (volume.restrict Ω)) (h2b : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖G₂ x‖ ≤ C)
    (a : PolyVec d (M.cellDeg K) m₁) (b : PolyVec d (M.cellDeg K) m₂) (w : PolyVec d (M.cellDeg
      K) m₃) : cellL2Inner (M.cell K) (fun x ↦ G₁ x *ᵥ evalPolyVec a x + G₂ x *ᵥ evalPolyVec b x)
      (evalPolyVec w) = cellL2Inner (M.cell K) (fun x ↦ (G₁ x)ᵀ *ᵥ evalPolyVec w x) (evalPolyVec a)
      + cellL2Inner (M.cell K) (fun x ↦ (G₂ x)ᵀ *ᵥ evalPolyVec w x) (evalPolyVec b) := by
  simp only [cellL2Inner_def, add_dotProduct]
  rw [integral_add (integrableOn_matMul_evalPolyVec _ hK h1m h1b a w)
    (integrableOn_matMul_evalPolyVec _ hK h2m h2b b w)]
  congr 1 <;> exact setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet fun _ _ ↦
    (transpose_mulVec_dot_eq _ _ _).symm

private lemma cellL2_Gt_add_split {G₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin m₁) (Fin m₃) ℝ}
    (h1m : AEStronglyMeasurable G₁ (volume.restrict Ω)) (h1b : ∃ C, ∀ᵐ x ∂volume.restrict Ω,
      ‖G₁ x‖ ≤ C) {G₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin m₂) (Fin m₃) ℝ} (h2m :
      AEStronglyMeasurable G₂ (volume.restrict Ω)) (h2b : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖G₂ x‖ ≤ C)
    (a : PolyVec d (M.cellDeg K) m₁) (b : PolyVec d (M.cellDeg K) m₂) (w : PolyVec d (M.cellDeg
      K) m₃) : cellL2Inner (M.cell K) (fun x ↦ (G₁ x)ᵀ *ᵥ evalPolyVec a x + (G₂ x)ᵀ *ᵥ evalPolyVec
      b x) (evalPolyVec w) = cellL2Inner (M.cell K) (fun x ↦ (G₁ x)ᵀ *ᵥ evalPolyVec a x)
      (evalPolyVec w) + cellL2Inner (M.cell K) (fun x ↦ (G₂ x)ᵀ *ᵥ evalPolyVec b x)
      (evalPolyVec w) := by
  have mt {m} {G : _ → Matrix (Fin m) (Fin m₃) ℝ} (hm : AEStronglyMeasurable G (volume.restrict Ω))
      (hb : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖G x‖ ≤ C) : AEStronglyMeasurable (fun x ↦ (G x)ᵀ)
        (volume.restrict Ω) ∧ (∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖(G x)ᵀ‖ ≤ C) :=
    ⟨(continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j) :
      Continuous (Matrix.transpose : _ → Matrix (Fin m₃) (Fin m) ℝ)).comp_aestronglyMeasurable hm,
      let ⟨C, hC⟩ := hb; ⟨C, hC.mono fun _ hx ↦ by simpa only [Matrix.norm_transpose] using hx⟩⟩
  simp only [cellL2Inner_def, add_dotProduct]
  exact integral_add (integrableOn_matMul_evalPolyVec _ hK (mt h1m h1b).1 (mt h1m h1b).2 a w)
    (integrableOn_matMul_evalPolyVec _ hK (mt h2m h2b).1 (mt h2m h2b).2 b w)
end CellGSplits

section FluxCont
variable {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU}
  {T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU)
    (Fin mU) ℝ} (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
  {K : Cell} (hT : ∀ f, ContinuousOn (T K f) (M.cell K).closedSet) (f : Fin (M.cell K).numFacets)
include hB hC hT

private lemma contOn_twoFieldFluxU_poly (σ : PolyVec d (M.cellDeg K) mSigma)
    (u : PolyVec d (M.cellDeg K) mU) {deg : ℕ} (p : PolyVec d deg mU) : ContinuousOn (fun x ↦
      twoFieldFacetFluxU M sys T K f σ u (evalPolyVec p x) x) (M.cell K).closedSet := by
  simp only [twoFieldHDGFluxU_def, twoFieldNormalB_def, twoFieldNormalC_def]
  exact ((contOn_matMulRect (contOn_transpose (hB.continuousOn_normalFlux K f)) (contOn_evalPolyVec
    _ σ)).add (contOn_matMulRect (hC.continuousOn_normalFlux K f) (contOn_evalPolyVec _ u))).add
    (contOn_matMulRect (hT f) ((contOn_evalPolyVec _ u).sub (contOn_evalPolyVec _ p)))

private lemma contOn_twoFieldAdjFluxU_poly (ψσ : PolyVec d (M.cellDeg K) mSigma) (ψu : PolyVec d
    (M.cellDeg K) mU) {deg : ℕ} (p : PolyVec d deg mU) : ContinuousOn (fun x ↦
      twoFieldAdjointFacetFluxU M sys T K f ψσ ψu (evalPolyVec p x) x) (M.cell K).closedSet :=
  ((contOn_matMulRect (contOn_transpose (hB.continuousOn_normalFlux K f)).neg (contOn_evalPolyVec
    _ ψσ)).sub (contOn_matMulRect (contOn_transpose (hC.continuousOn_normalFlux K f))
    (contOn_evalPolyVec _ p))).add (contOn_matMulRect (contOn_transpose (hT f))
    ((contOn_evalPolyVec _ ψu).sub (contOn_evalPolyVec _ p)))
end FluxCont

private lemma mortarL2Inner_fun_zero_left' {m : ℕ} {M : MortarMesh d Cell IntMortar BdryMortar}
    (e : IntMortar ⊕ BdryMortar) (v : M.mortarGeom e → Fin m → ℝ) :
    M.mortarL2Inner e (fun _ ↦ 0) v = 0 := M.mortarL2Inner_zero_left e v

private lemma twoField_mortar_ibp_core {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : TwoFieldFriedrichs d mSigma mU} {T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ} (hB : IsCellwiseC1On M sys.Ω sys.B)
    (hC : IsCellwiseC1On M sys.Ω sys.C) {K : Cell} (hT : ∀ f, ContinuousOn (T K f) (M.cell
      K).closedSet) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar) (hsub :
      M.mortarGeom e ⊆ (M.cell K).facet f) (isDir : Prop) [Decidable isDir] (cC : ℝ) (ρ :
      EuclideanSpace ℝ (Fin d) → ℝ) (hρ : ¬ isDir → ContinuousOn ρ (M.cell K).closedSet) (δσK :
      PolyVec d (M.cellDeg K) mSigma) (δuK : PolyVec d (M.cellDeg K) mU) (δuH : M.TraceSpace e mU)
    (ψσK : PolyVec d (M.cellDeg K) mSigma) (ψuK : PolyVec d (M.cellDeg K) mU) (ψuH : M.TraceSpace e
      mU) : M.mortarL2Inner e (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ δuH.1 x)
      (fun x ↦ evalPolyVec ψσK x.1) + M.mortarL2Inner e (fun x ↦ twoFieldFacetFluxU M sys T K f
      δσK δuK (δuH.1 x) x.1) (fun x ↦ evalPolyVec ψuK x.1) - (if isDir then 0 else M.mortarL2Inner
      e (fun x ↦ twoFieldFacetFluxU M sys T K f δσK δuK (δuH.1 x) x.1 - (ρ x.1 • (1 : Matrix
      (Fin mU) (Fin mU) ℝ) + cC • twoFieldNormalC sys ((M.cell K).normal f) x.1) *ᵥ δuH.1 x)
      ψuH.1) + (if isDir then M.mortarL2Inner e δuH.1 ψuH.1 else 0) - M.mortarL2Inner e (fun x ↦
      twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ evalPolyVec δuK x.1) (fun x ↦ evalPolyVec
      ψσK x.1) - M.mortarL2Inner e (fun x ↦ (twoFieldNormalB sys ((M.cell K).normal f) x.1)ᵀ *ᵥ
      evalPolyVec δσK x.1) (fun x ↦ evalPolyVec ψuK x.1) - M.mortarL2Inner e (fun x ↦
      twoFieldNormalC sys ((M.cell K).normal f) x.1 *ᵥ evalPolyVec δuK x.1) (fun x ↦ evalPolyVec
      ψuK x.1) + (if isDir then 0 else M.mortarL2Inner e (fun x ↦ twoFieldNormalB sys ((M.cell
      K).normal f) x.1 *ᵥ ψuH.1 x) (fun x ↦ evalPolyVec δσK x.1)) = M.mortarL2Inner e (fun x ↦ if
      isDir then -(twoFieldNormalB sys ((M.cell K).normal f) x.1)ᵀ *ᵥ evalPolyVec ψσK x.1 + (T K f
      x.1)ᵀ *ᵥ evalPolyVec ψuK x.1 else twoFieldAdjointFacetFluxU M sys T K f ψσK ψuK (ψuH.1 x)
      x.1) (fun x ↦ evalPolyVec δuK x.1) - (if isDir then 0 else M.mortarL2Inner e (fun x ↦
      twoFieldAdjointFacetFluxU M sys T K f ψσK ψuK (ψuH.1 x) x.1) δuH.1) - (if isDir then 0 else
      M.mortarL2Inner e (fun x ↦ (1 - cC) • ((twoFieldNormalC sys ((M.cell K).normal f) x.1)ᵀ *ᵥ
      ψuH.1 x)) δuH.1) + (if isDir then M.mortarL2Inner e (fun x ↦ (twoFieldNormalB sys ((M.cell
      K).normal f) x.1)ᵀ *ᵥ evalPolyVec ψσK x.1 - (T K f x.1)ᵀ *ᵥ evalPolyVec ψuK x.1 + ψuH.1 x)
      δuH.1 else M.mortarL2Inner e (fun x ↦ ρ x.1 • ψuH.1 x) δuH.1) := by
  obtain ⟨pδ, hpδ⟩ := (M.mem_traceSpace_iff).1 δuH.2
  obtain ⟨pψ, hpψ⟩ := (M.mem_traceSpace_iff).1 ψuH.2
  have hBn := hB.continuousOn_normalFlux K f; have hCn := hC.continuousOn_normalFlux K f
  let ev {deg m} (v : PolyVec d deg m) := contOn_evalPolyVec (M.cell K).closedSet v
  let mul {m₁ m₂} {A : _ → Matrix (Fin m₁) (Fin m₂) ℝ} {v : _ → Fin m₂ → ℝ} (hA : ContinuousOn A
    (M.cell K).closedSet) (hv : ContinuousOn v _) := contOn_matMulRect hA hv
  have hd {m} {φ ψ : _ → Fin m → ℝ} (hφ : ContinuousOn φ _) (hψ : ContinuousOn ψ _) :=
    int_mortar_dot_cont M e K f hsub hφ hψ
  have hfl := contOn_twoFieldFluxU_poly hB hC hT f δσK δuK pδ
  have i1 := hd (mul hBn (ev pδ)) (ev ψσK); have i2 := hd hfl (ev ψuK)
  have i4 := hd (mul hBn (ev δuK)) (ev ψσK); have i5 := hd (mul (contOn_transpose hBn) (ev δσK))
    (ev ψuK); have i6 := hd (mul hCn (ev δuK)) (ev ψuK)
  have ia {f g : M.mortarGeom e → ℝ} (hf : Integrable f (μHE[d - 1].comap Subtype.val))
      (hg : Integrable g (μHE[d - 1].comap Subtype.val)) :
      Integrable (fun x ↦ f x + g x) (μHE[d - 1].comap Subtype.val) := hf.add hg
  have is {f g : M.mortarGeom e → ℝ} (hf : Integrable f (μHE[d - 1].comap Subtype.val))
      (hg : Integrable g (μHE[d - 1].comap Subtype.val)) :
      Integrable (fun x ↦ f x - g x) (μHE[d - 1].comap Subtype.val) := hf.sub hg
  by_cases hD : isDir
  · have j1 := hd (show ContinuousOn (fun x ↦ -(twoFieldNormalB sys ((M.cell K).normal f) x)ᵀ *ᵥ
        evalPolyVec ψσK x + (T K f x)ᵀ *ᵥ evalPolyVec ψuK x) (M.cell K).closedSet from (mul
      (contOn_transpose hBn).neg (ev ψσK)).add (mul (contOn_transpose (hT f)) (ev ψuK))) (ev δuK)
    have j2 := hd (show ContinuousOn (fun x ↦ (twoFieldNormalB sys ((M.cell K).normal f) x)ᵀ *ᵥ
        evalPolyVec ψσK x - (T K f x)ᵀ *ᵥ evalPolyVec ψuK x + evalPolyVec pψ x) (M.cell
      K).closedSet from ((mul (contOn_transpose hBn) (ev ψσK)).sub (mul (contOn_transpose (hT f))
      (ev ψuK))).add (ev pψ)) (ev pδ)
    let s1 := ia i1 i2; let s2 := ia s1 (hd (ev pδ) (ev pψ)); let s3 := is s2 i4; let s4 := is s3 i5
    simp only [hD, ↓reduceIte, sub_zero, add_zero, funext hpδ, funext hpψ,
      MortarMesh.mortarL2Inner_def]
    rw [← integral_add i1 i2, ← integral_add s1 (hd (ev pδ) (ev pψ)), ← integral_sub s2 i4,
      ← integral_sub s3 i5, ← integral_sub s4 i6, ← integral_add j1 j2]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; simp only [twoFieldHDGFluxU_def, twoFieldNormalB_def, twoFieldNormalC_def,
        Matrix.mulVec_sub, Matrix.neg_mulVec, add_dotProduct, sub_dotProduct, neg_dotProduct,
        transpose_mulVec_dot_eq, dotProduct_comm (evalPolyVec pδ _) (evalPolyVec pψ _)]; ring)
  · have hflm := show ContinuousOn (fun x ↦ twoFieldFacetFluxU M sys T K f δσK δuK (evalPolyVec
        pδ x) x - (ρ x • (1 : Matrix (Fin mU) (Fin mU) ℝ) + cC • twoFieldNormalC sys ((M.cell
        K).normal f) x) *ᵥ evalPolyVec pδ x) (M.cell K).closedSet from hfl.sub (mul (((hρ hD).smul
      (continuousOn_const : ContinuousOn (fun _ ↦ (1 : Matrix (Fin mU) (Fin mU) ℝ)) _)).add
      (hCn.const_smul cC)) (ev pδ))
    have hadj := contOn_twoFieldAdjFluxU_poly hB hC hT f ψσK ψuK pψ
    have j1 := hd hadj (ev δuK); have j2 := hd hadj (ev pδ)
    have j3 := hd (show ContinuousOn (fun x ↦ (1 - cC) • ((twoFieldNormalC sys ((M.cell
      K).normal f) x)ᵀ *ᵥ evalPolyVec pψ x)) (M.cell K).closedSet from (mul (contOn_transpose hCn)
      (ev pψ)).const_smul (1 - cC)) (ev pδ)
    have j4 := hd (show ContinuousOn (fun x ↦ ρ x • evalPolyVec pψ x) (M.cell K).closedSet from
      (hρ hD).smul (ev pψ)) (ev pδ)
    let i3 := hd hflm (ev pψ); let s1 := ia i1 i2; let s2 := is s1 i3
    let s3 := is s2 i4; let s4 := is s3 i5; let s5 := is s4 i6; let r1 := is j1 j2
    simp only [hD, ↓reduceIte, add_zero, funext hpδ, funext hpψ, MortarMesh.mortarL2Inner_def]
    rw [← integral_add i1 i2, ← integral_sub s1 i3, ← integral_sub s2 i4, ← integral_sub s3 i5,
      ← integral_sub s4 i6, ← integral_add s5 (hd (mul hBn (ev pψ)) (ev δσK)),
      ← integral_sub j1 j2, ← integral_sub r1 j3, ← integral_add (is r1 j3) j4]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; simp only [twoFieldHDGFluxU_def, twoFieldNormalB_def, twoFieldNormalC_def,
        Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.neg_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct,
        smul_eq_mul, transpose_mulVec_dot_eq, dotProduct_comm (evalPolyVec pδ _) (evalPolyVec pψ _)]
      ring)

private lemma twoField_cell_adjoint_ibp [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : TwoFieldFriedrichs d mSigma mU} {T : ∀ K :
      Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ} {ρ :
      BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ} (hB : IsCellwiseC1On M sys.Ω sys.B) (hC :
      IsCellwiseC1On M sys.Ω sys.C) (K : Cell) (hT : ∀ f, ContinuousOn (T K f) (M.cell
      K).closedSet) (hρ : ∀ e, M.bdryCell e = K → M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e)
      (M.cell K).closedSet) (δσK : PolyVec d (M.cellDeg K) mSigma) (δuK : PolyVec d (M.cellDeg K)
      mU) (δuHat : TraceProductSpace M mU) (ψσ : VolumeSpace M mSigma) (ψu : VolumeSpace M mU)
    (ψuHat : TraceProductSpace M mU) : twoFieldCellLocal1 M sys K δσK δuK δuHat (ψσ K) +
      twoFieldCellLocal2 M sys T K δσK δuK δuHat (ψu K) - cellFacetSumMortars M K (fun f e ↦
      M.mortarL2Inner (Sum.inl e) (fun x ↦ twoFieldFacetFluxU M sys T K f δσK δuK ((δuHat
      (Sum.inl e)).1 x) x.1) (ψuHat (Sum.inl e)).1) (fun f e ↦ if M.bdryKind e = .dirichlet then 0
      else M.mortarL2Inner (Sum.inr e) (fun x ↦ twoFieldFacetFluxU M sys T K f δσK δuK ((δuHat
      (Sum.inr e)).1 x) x.1 - (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) + twoFieldNormalC sys
      ((M.cell K).normal f) x.1) *ᵥ ((δuHat (Sum.inr e)).1 x)) (ψuHat (Sum.inr e)).1) +
      cellFacetSumMortars M K (fun _ _ ↦ 0) (fun _ e ↦ if M.bdryKind e = .dirichlet then
      M.mortarL2Inner (Sum.inr e) (δuHat (Sum.inr e)).1 (ψuHat (Sum.inr e)).1 else 0) =
    twoFieldAdjointLocal1 M sys K ψσ ψu ψuHat δσK + twoFieldAdjointLocal2 M sys T K ψσ ψu ψuHat δuK
      - cellFacetSumMortars M K (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦
      twoFieldAdjointFacetFluxU M sys T K f (ψσ K) (ψu K) ((ψuHat (Sum.inl e)).1 x) x.1) (δuHat
      (Sum.inl e)).1) (fun f e ↦ if M.bdryKind e = .dirichlet then 0 else M.mortarL2Inner (Sum.inr
      e) (fun x ↦ twoFieldAdjointFacetFluxU M sys T K f (ψσ K) (ψu K) ((ψuHat (Sum.inr e)).1 x)
      x.1) (δuHat (Sum.inr e)).1) - cellFacetSumMortars M K (fun f e ↦ M.mortarL2Inner (Sum.inl e)
      (fun x ↦ (twoFieldNormalC sys ((M.cell K).normal f) x.1)ᵀ *ᵥ (ψuHat (Sum.inl e)).1 x) (δuHat
      (Sum.inl e)).1) (fun _ _ ↦ 0) + cellFacetSumMortars M K (fun _ _ ↦ 0) (fun f e ↦ if
      M.bdryKind e = .dirichlet then M.mortarL2Inner (Sum.inr e) (fun x ↦ (twoFieldNormalB sys
      ((M.cell K).normal f) x.1)ᵀ *ᵥ evalPolyVec (ψσ K) x.1 - (T K f x.1)ᵀ *ᵥ evalPolyVec (ψu K)
      x.1 + (ψuHat (Sum.inr e)).1 x) (δuHat (Sum.inr e)).1 else M.mortarL2Inner (Sum.inr e) (fun x
      ↦ ρ e x.1 • (ψuHat (Sum.inr e)).1 x) (δuHat (Sum.inr e)).1) := by
  have hibpBt := cell_mat_vol_ibp (isCellwiseC1On_transpose hB) K δσK (ψu K)
  simp_rw [show ∀ f x, normalFluxOp (fun k ↦ (sys.B k x)ᵀ) ((M.cell K).normal f) = (twoFieldNormalB
    sys ((M.cell K).normal f) x)ᵀ from fun _ _ ↦ by simp [normalFluxOp_def, Matrix.transpose_sum,
      Matrix.transpose_smul]] at hibpBt
  have hL2_split : -∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec δσK x
        + sys.C k x *ᵥ evalPolyVec δuK x) (partialDeriv k (evalPolyVec (ψu K))) = (-∑ k : Fin d,
        cellL2Inner (M.cell K) (fun x ↦ (sys.B k x)ᵀ *ᵥ evalPolyVec δσK x) (partialDeriv k
        (evalPolyVec (ψu K)))) - ∑ k : Fin d, cellL2Inner (M.cell K) (fun x ↦ sys.C k x *ᵥ
        evalPolyVec δuK x) (partialDeriv k (evalPolyVec (ψu K))) := by
    rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ cellL2Inner_add_left (M.cell K)
      (contOn_matMulRect (contOn_transpose (hB.continuousOn_comp K k)) (contOn_evalPolyVec _ δσK))
      (contOn_matMulRect (hC.continuousOn_comp K k) (contOn_evalPolyVec _ δuK)) (by
        rw [funext (partialDeriv_evalPolyVec k _)]; exact contOn_evalPolyVec _ _))
  have hMortar := cellFacetSumMortars_congr M K (fun f e he ↦ by
    simpa only [ite_false, Pi.zero_apply, zero_smul, zero_add, Matrix.zero_mulVec, sub_zero,
      one_smul, mortarL2Inner_fun_zero_left'] using twoField_mortar_ibp_core hB hC hT f
      (Sum.inl e) (M.intGeom_subset_of_mem_facetIntMortars he) False 0 0 (fun _ ↦
      continuousOn_const) δσK δuK (δuHat (Sum.inl e)) (ψσ K) (ψu K) (ψuHat (Sum.inl e)))
    (fun f e he ↦ by
      simpa only [one_smul, sub_self, zero_smul, mortarL2Inner_fun_zero_left', ite_self] using
        twoField_mortar_ibp_core hB hC hT f (Sum.inr e)
          (M.bdryGeom_subset_of_mem_facetBdryMortars he) (M.bdryKind e = .dirichlet) 1 (ρ e)
          (hρ e (Sigma.ext_iff.1 ((M.mem_facetBdryMortars_iff).1 he)).1) δσK δuK
          (δuHat (Sum.inr e)) (ψσ K) (ψu K) (ψuHat (Sum.inr e)))
  simp only [cellFacetSumMortars_add, cellFacetSumMortars_sub] at hMortar hibpBt
  rw [twoFieldCellLocal1_def, twoFieldCellLocal2_def]
  dsimp only [twoFieldAdjointLocal1, twoFieldAdjointLocal2]; have hc := hB.cell_subset K
  linarith [cell_mat_vol_ibp hB K δuK (ψσ K), hibpBt, cell_mat_vol_ibp hC K δuK (ψu K), hL2_split,
    hMortar, cellL2_G_transpose_split K hc sys.Gss_meas sys.Gss_bdd sys.Gsu_meas sys.Gsu_bdd δσK δuK
    (ψσ K), cellL2_G_transpose_split K hc sys.Gus_meas sys.Gus_bdd sys.Guu_meas sys.Guu_bdd δσK δuK
    (ψu K), cellL2_Gt_add_split K hc sys.Gss_meas sys.Gss_bdd sys.Gus_meas sys.Gus_bdd (ψσ K) (ψu
    K) δσK, cellL2_Gt_add_split K hc sys.Gsu_meas sys.Gsu_bdd sys.Guu_meas sys.Guu_bdd (ψσ K) (ψu K)
    δuK]

private lemma integrable_mortar_trace_flux {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : TwoFieldFriedrichs d mSigma mU} {T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ} (hB : IsCellwiseC1On M sys.Ω sys.B)
    (hC : IsCellwiseC1On M sys.Ω sys.C) {K : Cell} (hT : ∀ f, ContinuousOn (T K f) (M.cell
      K).closedSet) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar) (hsub :
      M.mortarGeom e ⊆ (M.cell K).facet f) (σ : PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d
      (M.cellDeg K) mU) (uHat vHat : M.TraceSpace e mU) : Integrable (fun x : M.mortarGeom e ↦
      twoFieldFacetFluxU M sys T K f σ u (uHat.1 x) x.1 ⬝ᵥ vHat.1 x) (μHE[d - 1].comap
      Subtype.val) ∧ Integrable (fun x : M.mortarGeom e ↦ twoFieldAdjointFacetFluxU M sys T K f σ u
      (uHat.1 x) x.1 ⬝ᵥ vHat.1 x) (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pu, hpu⟩ := (M.mem_traceSpace_iff).1 uHat.2
  obtain ⟨pv, hpv⟩ := (M.mem_traceSpace_iff).1 vHat.2
  exact ⟨(int_mortar_dot_cont M e K f hsub (contOn_twoFieldFluxU_poly hB hC hT f σ u pu)
      (contOn_evalPolyVec _ pv)).congr (ae_of_all _ fun x ↦ by dsimp; rw [hpu x, hpv x]),
    (int_mortar_dot_cont M e K f hsub (contOn_twoFieldAdjFluxU_poly hB hC hT f σ u pu)
      (contOn_evalPolyVec _ pv)).congr (ae_of_all _ fun x ↦ by dsimp; rw [hpu x, hpv x])⟩

private lemma sum_intMortar_add [Fintype IntMortar] (M : MortarMesh d Cell IntMortar BdryMortar)
    {m : ℕ} {fL fR : ∀ e : IntMortar, M.mortarGeom (Sum.inl e) → Fin m → ℝ} {v : ∀ e : IntMortar,
      M.TraceSpace (Sum.inl e) m} (hL : ∀ e, Integrable (fun x ↦ fL e x ⬝ᵥ (v e).1 x)
      (μHE[d - 1].comap Subtype.val)) (hR : ∀ e, Integrable (fun x ↦ fR e x ⬝ᵥ (v e).1 x)
      (μHE[d - 1].comap Subtype.val)) : (∑ e : IntMortar, M.mortarL2Inner (Sum.inl e) (fL e)
      (v e).1) + (∑ e : IntMortar, M.mortarL2Inner (Sum.inl e) (fR e) (v e).1) = ∑ e : IntMortar,
      M.mortarL2Inner (Sum.inl e) (fun x ↦ fL e x + fR e x) (v e).1 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ (mortarL2Inner_add_left_of_int M _ (hL e) (hR e)).symm

/-- **Exact integration-by-parts decomposition** of the global two-field HDG bilinear form. -/
theorem twoFieldPrimalBilin_eq_ibp [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU)
      (Fin mU) ℝ) (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ) (hB : IsCellwiseC1On M sys.Ω
      sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C) (hT : ∀ K f, ContinuousOn (T K f) (M.cell
      K).closedSet) (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell
      e)).closedSet) (δσ ψσ : VolumeSpace M mSigma) (δu ψu : VolumeSpace M mU) (δuHat ψuHat :
      TraceProductSpace M mU) : twoFieldPrimalBilin M sys T ρ hB hC hT hρ (δσ, δu, δuHat) (ψσ,
      ψu, ψuHat) = (∑ K : Cell, twoFieldAdjointLocal1 M sys K ψσ ψu ψuHat (δσ K)) + (∑ K : Cell,
      twoFieldAdjointLocal2 M sys T K ψσ ψu ψuHat (δu K)) - (∑ e : IntMortar,
      twoFieldAdjointIntJump M sys T ψσ ψu ψuHat e δuHat) - (∑ e : BdryMortar, if M.bdryKind e =
      .dirichlet then 0 else twoFieldAdjointBdryFlux M sys T ψσ ψu ψuHat e δuHat) + (∑ e :
      BdryMortar, if M.bdryKind e = .dirichlet then twoFieldAdjointDirichletTerm M sys T ψσ ψu
      ψuHat e δuHat else M.mortarL2Inner (Sum.inr e) (fun x ↦ ρ e x.1 • (ψuHat (Sum.inr e)).1 x)
      (δuHat (Sum.inr e)).1) := by
  have hcell_sum := Finset.sum_congr rfl fun K (_ : K ∈ Finset.univ) ↦ twoField_cell_adjoint_ibp
    hB hC K (hT K) (fun e he hd ↦ he ▸ hρ e hd) (δσ K) (δu K) δuHat ψσ ψu ψuHat
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_cellFacetSumMortars_eq,
    Finset.sum_const_zero, add_zero, zero_add] at hcell_sum
  have htf (K : Cell) f (e : IntMortar) (hs : M.mortarGeom (Sum.inl e) ⊆ (M.cell K).facet f) (σ :
      PolyVec d (M.cellDeg K) mSigma) (u : PolyVec d (M.cellDeg K) mU) (p q) :=
    integrable_mortar_trace_flux hB hC (hT K) f (Sum.inl e) hs σ u p q
  have hL_int := sum_intMortar_add M (v := fun e ↦ ψuHat (Sum.inl e)) (fun e ↦ (htf _ _ e
    (M.intGeom_subset_left e) (δσ _) (δu _) (δuHat (Sum.inl e)) _).1) (fun e ↦ (htf _ _ e
    (M.intGeom_subset_right e) (δσ _) (δu _) (δuHat (Sum.inl e)) _).1)
  have hR_int := sum_intMortar_add M (v := fun e ↦ δuHat (Sum.inl e)) (fun e ↦ (htf _ _ e
    (M.intGeom_subset_left e) (ψσ _) (ψu _) (ψuHat (Sum.inl e)) _).2) (fun e ↦ (htf _ _ e
    (M.intGeom_subset_right e) (ψσ _) (ψu _) (ψuHat (Sum.inl e)) _).2)
  have hR_Cn : (∑ e : IntMortar, M.mortarL2Inner (Sum.inl e) (fun x ↦ (twoFieldNormalC sys ((M.cell
        (M.intLeftCell e)).normal (M.intLeftFacet e)) x.1)ᵀ *ᵥ (ψuHat (Sum.inl e)).1 x) (δuHat
        (Sum.inl e)).1) + ∑ e : IntMortar, M.mortarL2Inner (Sum.inl e) (fun x ↦ (twoFieldNormalC
        sys ((M.cell (M.intRightCell e)).normal (M.intRightFacet e)) x.1)ᵀ *ᵥ (ψuHat (Sum.inl
        e)).1 x) (δuHat (Sum.inl e)).1 = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [show (fun x : M.mortarGeom (Sum.inl e) ↦ (twoFieldNormalC sys ((M.cell (M.intRightCell
        e)).normal (M.intRightFacet e)) x.1)ᵀ *ᵥ (ψuHat (Sum.inl e)).1 x) = -(fun x ↦
        (twoFieldNormalC sys ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)) x.1)ᵀ *ᵥ
        (ψuHat (Sum.inl e)).1 x) from funext fun x ↦ by
      change (twoFieldNormalC _ _ _)ᵀ *ᵥ _ = -((twoFieldNormalC _ _ _)ᵀ *ᵥ _)
      rw [twoFieldNormalC_def, twoFieldNormalC_def, M.intNormal_opp e, WithLp.ofLp_neg,
        normalFluxOp_neg, Matrix.transpose_neg, Matrix.neg_mulVec], mortarL2Inner_neg_left,
      add_neg_cancel]
  simp only [← twoFieldIntJumpTerm_def, ← twoFieldNRBdryTerm_def] at hcell_sum hL_int
  rw [twoFieldPrimalBilin_apply, twoFieldPrimalBilinFun_def]; dsimp only [twoFieldAdjointIntJump,
    twoFieldAdjointBdryFlux, twoFieldAdjointDirichletTerm] at *; linarith [hcell_sum, hL_int,
    hR_int, hR_Cn]
end ExactIBP

/-! ### 3. Variational Equivalence, Mortar $L^2$-Projection, and Errata Refutations -/

section VariationalAndErrata
variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

private lemma cellL2Inner_fun_zero_left' {m : ℕ} (K : PolyhedralCell d) (v :
    EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : cellL2Inner K (fun _ ↦ 0) v = 0 :=
  cellL2Inner_zero_left K v
private lemma traceSingle_ne [DecidableEq IntMortar] [DecidableEq BdryMortar] {m : ℕ}
    {M : MortarMesh d Cell IntMortar BdryMortar} {s₁ s₂ : IntMortar ⊕ BdryMortar} (h : s₂ ≠ s₁)
    (u : M.TraceSpace s₁ m) : (Pi.single s₁ u : TraceProductSpace M m) s₂ = 0 :=
  Pi.single_eq_of_ne (M := fun s ↦ M.TraceSpace s m) h u
private lemma sum_pi_single_apply {α : Type*} [DecidableEq α] [Fintype α] {F : α → Type*}
    [∀ a, AddCommMonoid (F a)] (f : ∀ a, F a) (a : α) : (∑ b : α, Pi.single b (f b) a) = f a := by
  rw [Finset.sum_eq_single a (fun _ _ h ↦ Pi.single_eq_of_ne h.symm _) (by simp), Pi.single_eq_same]

section SingleTests
variable (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
  (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU)
    (Fin mU) ℝ) (ψσ : VolumeSpace M mSigma) (ψu : VolumeSpace M mU) (ψuHat : TraceProductSpace M mU)
  [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar] (ρ : BdryMortar → EuclideanSpace ℝ
    (Fin d) → ℝ) (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
  (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
  (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)

private lemma twoFieldAdjointBilin_single_sigma [DecidableEq Cell] (K : Cell) (δσK : PolyVec d
    (M.cellDeg K) mSigma) : twoFieldAdjointBilin M sys T ρ hB hC hT hρ (ψσ, ψu, ψuHat)
      (Pi.single K δσK, 0, 0) = twoFieldAdjointLocal1 M sys K ψσ ψu ψuHat δσK := by
  rw [twoFieldAdjointBilin_eq_primal, twoFieldPrimalBilin_eq_ibp]
  simp only [Pi.zero_apply, twoFieldAdjointLocal2_zero_right, twoFieldAdjointIntJump,
    twoFieldAdjointBdryFlux, twoFieldAdjointDirichletTerm, Submodule.coe_zero,
    M.mortarL2Inner_zero_right, ite_self, Finset.sum_const_zero, sub_zero, add_zero]
  rw [Finset.sum_eq_single K (fun _ _ h ↦ by rw [Pi.single_eq_of_ne h,
    twoFieldAdjointLocal1_zero_right]) (by simp), Pi.single_eq_same]
private lemma twoFieldAdjointBilin_single_u [DecidableEq Cell] (K : Cell) (δuK : PolyVec d
    (M.cellDeg K) mU) : twoFieldAdjointBilin M sys T ρ hB hC hT hρ (ψσ, ψu, ψuHat) (0,
      Pi.single K δuK, 0) = twoFieldAdjointLocal2 M sys T K ψσ ψu ψuHat δuK := by
  rw [twoFieldAdjointBilin_eq_primal, twoFieldPrimalBilin_eq_ibp]
  simp only [Pi.zero_apply, twoFieldAdjointLocal1_zero_right, twoFieldAdjointIntJump,
    twoFieldAdjointBdryFlux, twoFieldAdjointDirichletTerm, Submodule.coe_zero,
    M.mortarL2Inner_zero_right, ite_self, Finset.sum_const_zero, zero_add, sub_zero, add_zero]
  rw [Finset.sum_eq_single K (fun _ _ h ↦ by rw [Pi.single_eq_of_ne h,
    twoFieldAdjointLocal2_zero_right]) (by simp), Pi.single_eq_same]
private lemma twoFieldAdjointBilin_single_int [DecidableEq IntMortar] [DecidableEq BdryMortar]
    (e : IntMortar) (δuHat : M.TraceSpace (Sum.inl e) mU) : twoFieldAdjointBilin M sys T ρ hB hC
      hT hρ (ψσ, ψu, ψuHat) (0, 0, Pi.single (Sum.inl e) δuHat) = -twoFieldAdjointIntJump M sys T
      ψσ ψu ψuHat e (Pi.single (Sum.inl e) δuHat) := by
  rw [twoFieldAdjointBilin_eq_primal, twoFieldPrimalBilin_eq_ibp]
  have hB0 (e' : BdryMortar) := traceSingle_ne (M := M) (s₂ := Sum.inr e') (by simp) δuHat
  simp only [Pi.zero_apply, twoFieldAdjointLocal1_zero_right, twoFieldAdjointLocal2_zero_right, hB0,
    twoFieldAdjointBdryFlux, twoFieldAdjointDirichletTerm, Submodule.coe_zero,
    M.mortarL2Inner_zero_right, ite_self, Finset.sum_const_zero, add_zero, zero_sub, sub_zero]
  rw [Finset.sum_eq_single e (fun _ _ h ↦ by rw [twoFieldAdjointIntJump,
    traceSingle_ne (mt Sum.inl.inj h), Submodule.coe_zero, M.mortarL2Inner_zero_right]) (by simp)]
private lemma twoFieldAdjointBilin_single_bdry [DecidableEq IntMortar] [DecidableEq BdryMortar]
    (e : BdryMortar) (δuHat : M.TraceSpace (Sum.inr e) mU) : twoFieldAdjointBilin M sys T ρ hB hC
      hT hρ (ψσ, ψu, ψuHat) (0, 0, Pi.single (Sum.inr e) δuHat) = if M.bdryKind e = .dirichlet
      then twoFieldAdjointDirichletTerm M sys T ψσ ψu ψuHat e (Pi.single (Sum.inr e) δuHat) else
      -twoFieldAdjointBdryFlux M sys T ψσ ψu ψuHat e (Pi.single (Sum.inr e) δuHat) +
      M.mortarL2Inner (Sum.inr e) (fun x ↦ ρ e x.1 • (ψuHat (Sum.inr e)).1 x) δuHat.1 := by
  rw [twoFieldAdjointBilin_eq_primal, twoFieldPrimalBilin_eq_ibp]
  have hI (e' : IntMortar) := traceSingle_ne (M := M) (s₂ := Sum.inl e') (by simp) δuHat
  simp only [Pi.zero_apply, twoFieldAdjointLocal1_zero_right, twoFieldAdjointLocal2_zero_right, hI,
    twoFieldAdjointIntJump, Submodule.coe_zero, M.mortarL2Inner_zero_right, Finset.sum_const_zero,
    add_zero, sub_zero, zero_sub]
  rw [Finset.sum_eq_single e (fun _ _ h ↦ by simp only [twoFieldAdjointBdryFlux, traceSingle_ne
      (mt Sum.inr.inj h) δuHat, Submodule.coe_zero, M.mortarL2Inner_zero_right, ite_self])
      (by simp), Finset.sum_eq_single e (fun _ _ h ↦ by simp only [twoFieldAdjointDirichletTerm,
      traceSingle_ne (mt Sum.inr.inj h) δuHat, Submodule.coe_zero, M.mortarL2Inner_zero_right,
      ite_self]) (by simp)]
  by_cases hd : M.bdryKind e = .dirichlet <;> simp [hd]
end SingleTests

/-- **Adjoint variational equivalence** (`eq:Fds_two_ad_hdg`): solving `twoFieldAdjointBilin` for
all `(δσ, δu, δû)` is equivalent to the five elementwise local, interior-jump, Neumann/Robin
boundary, and Dirichlet boundary adjoint equations (`rhs` encodes `-δJ/δz`). -/
theorem twoFieldAdjointBilin_iff_equations [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    [DecidableEq Cell] [DecidableEq IntMortar] [DecidableEq BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU)
      (Fin mU) ℝ) (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ) (hB : IsCellwiseC1On M sys.Ω
      sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C) (hT : ∀ K f, ContinuousOn (T K f) (M.cell
      K).closedSet) (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell
      e)).closedSet) (rhs : Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU)) (ψσ : VolumeSpace M
      mSigma) (ψu : VolumeSpace M mU) (ψuHat : TraceProductSpace M mU) :
    (∀ δz, twoFieldAdjointBilin M sys T ρ hB hC hT hρ (ψσ, ψu, ψuHat) δz = rhs δz) ↔
      (∀ K δσK, twoFieldAdjointLocal1 M sys K ψσ ψu ψuHat δσK = rhs (Pi.single K δσK, 0, 0)) ∧
      (∀ K δuK, twoFieldAdjointLocal2 M sys T K ψσ ψu ψuHat δuK = rhs (0, Pi.single K δuK, 0)) ∧
      (∀ (e : IntMortar) (δuHat : M.TraceSpace (Sum.inl e) mU), twoFieldAdjointIntJump M sys T ψσ
        ψu ψuHat e (Pi.single (Sum.inl e) δuHat) = -rhs (0, 0, Pi.single (Sum.inl e) δuHat)) ∧
      (∀ (e : BdryMortar), M.bdryKind e ≠ .dirichlet → ∀ (δuHat : M.TraceSpace (Sum.inr e) mU),
        twoFieldAdjointBdryFlux M sys T ψσ ψu ψuHat e (Pi.single (Sum.inr e) δuHat) =
          M.mortarL2Inner (Sum.inr e) (fun x ↦ ρ e x.1 • (ψuHat (Sum.inr e)).1 x) δuHat.1 - rhs
            (0, 0, Pi.single (Sum.inr e) δuHat)) ∧
      (∀ (e : BdryMortar), M.bdryKind e = .dirichlet → ∀ (δuHat : M.TraceSpace (Sum.inr e) mU),
        twoFieldAdjointDirichletTerm M sys T ψσ ψu ψuHat e (Pi.single (Sum.inr e) δuHat) =
          rhs (0, 0, Pi.single (Sum.inr e) δuHat)) := by
  refine ⟨fun h ↦ ⟨fun K δσK ↦ ?_, fun K δuK ↦ ?_, fun e δuHat ↦ ?_, fun e he δuHat ↦ ?_,
      fun e he δuHat ↦ ?_⟩, fun ⟨h1, h2, hI, hNR, hD⟩ ⟨δσ, δu, δuHat⟩ ↦ ?_⟩
  · simpa only [twoFieldAdjointBilin_single_sigma] using h (Pi.single K δσK, 0, 0)
  · simpa only [twoFieldAdjointBilin_single_u] using h (0, Pi.single K δuK, 0)
  · linarith [h (0, 0, Pi.single (Sum.inl e) δuHat),
      twoFieldAdjointBilin_single_int M sys T ψσ ψu ψuHat ρ hB hC hT hρ e δuHat]
  · have hδ := h (0, 0, Pi.single (Sum.inr e) δuHat)
    rw [twoFieldAdjointBilin_single_bdry] at hδ; simp only [he, ↓reduceIte] at hδ; linarith
  · simpa only [twoFieldAdjointBilin_single_bdry, he, ↓reduceIte] using
      h (0, 0, Pi.single (Sum.inr e) δuHat)
  · have hsplit : (δσ, δu, δuHat) = (∑ K : Cell, (Pi.single K (δσ K), 0, 0)) + (∑ K : Cell,
        (0, Pi.single K (δu K), 0)) + (∑ e : IntMortar, (0, 0, Pi.single (Sum.inl e) (δuHat
        (Sum.inl e)))) + ∑ e : BdryMortar, (0, 0, Pi.single (Sum.inr e) (δuHat (Sum.inr e))) := by
      refine Prod.ext (funext fun K ↦ ?_) (Prod.ext (funext fun K ↦ ?_) (funext fun s ↦ ?_)) <;>
        simp only [Prod.fst_add, Prod.fst_sum, Prod.snd_add, Prod.snd_sum, Pi.add_apply,
          Pi.zero_apply, Finset.sum_apply, Finset.sum_const_zero, add_zero, zero_add]
      · exact (sum_pi_single_apply δσ K).symm
      · exact (sum_pi_single_apply δu K).symm
      · rcases s with e | e
        · rw [Finset.sum_eq_single e (fun _ _ h ↦ traceSingle_ne (mt Sum.inl.inj h.symm) _) (by
            simp), Pi.single_eq_same, Finset.sum_eq_zero fun _ _ ↦ traceSingle_ne (by simp) _,
            add_zero]
        · rw [Finset.sum_eq_zero fun _ _ ↦ traceSingle_ne (by simp) _, zero_add,
            Finset.sum_eq_single e (fun _ _ h ↦ traceSingle_ne (mt Sum.inr.inj h.symm) _) (by simp),
            Pi.single_eq_same]
    rw [hsplit]; simp only [map_add, map_sum, twoFieldAdjointBilin_single_sigma,
      twoFieldAdjointBilin_single_u, twoFieldAdjointBilin_single_int,
      twoFieldAdjointBilin_single_bdry, h1, h2, hI, neg_neg]
    congr 1; exact Finset.sum_congr rfl fun e _ ↦ by
      by_cases he : M.bdryKind e = .dirichlet <;> simp [he, hD, hNR]

private lemma int_mortar_fun_trace {m : ℕ} (M : MortarMesh d Cell IntMortar BdryMortar) (e :
    IntMortar ⊕ BdryMortar) {g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hg : IntegrableOn g
    (M.mortarGeom e) μHE[d - 1]) (w : M.TraceSpace e m) : Integrable (fun x : M.mortarGeom e ↦
    g x.1 ⬝ᵥ w.1 x) (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pw, hpw⟩ := (M.mem_traceSpace_iff).1 w.2
  have hw := (contDiff_evalPolyVec (n := 0) pw).continuous
  obtain ⟨C, hC⟩ := (M.cell (M.mortarCell e)).isCompact_closedSet.exists_bound_of_continuousOn
    hw.continuousOn
  rw [show (fun x : M.mortarGeom e ↦ g x.1 ⬝ᵥ w.1 x) = (fun x ↦ g x ⬝ᵥ evalPolyVec pw x) ∘
      Subtype.val from funext fun x ↦ by simp [hpw x],
    ← integrableOn_iff_comap_subtypeVal (M.mortarGeom_measurable e)]
  exact integrable_finsetSum Finset.univ fun i _ ↦ Integrable.mul_bdd (c := C)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).integrable_comp hg)
    ((continuous_apply i).comp hw).aestronglyMeasurable (ae_restrict_of_forall_mem
      (M.mortarGeom_measurable e) fun x hx ↦ (norm_le_pi_norm (evalPolyVec pw x) i).trans
      (hC x ((M.cell _).facet_subset_closedSet (M.mortarFacet e) (M.mortarGeom_subset e hx))))

section MortarL2Proj
variable (M : MortarMesh d Cell IntMortar BdryMortar) (e : IntMortar ⊕ BdryMortar) {m : ℕ}
  (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (hg : IntegrableOn g (M.mortarGeom e) μHE[d - 1])
include hg

/-- Existence and uniqueness of the mortar `L²`-projection `Π g` onto `M.TraceSpace e m`
(`eq:Fds_two_ad_Dirichlet`, line 89). -/
theorem existsUnique_mortarL2Proj : ∃! p : M.TraceSpace e m, ∀ w : M.TraceSpace e m,
    M.mortarL2Inner e p.1 w.1 = M.mortarL2Inner e (fun x ↦ g x.1) w.1 :=
  (existsUnique_primal_and_adjoint_of_ker_eq_zero (B :=
    { toFun u :=
        { toFun v := M.mortarL2Inner e u.1 v.1
          map_add' v₁ v₂ := by
            simp only [M.mortarL2Inner_comm e u.1, Submodule.coe_add,
              M.mortarL2Inner_add_left e v₁.2 v₂.2 u.2]
          map_smul' c v := by simp [M.mortarL2Inner_comm e u.1, M.mortarL2Inner_smul_left] }
      map_add' u₁ u₂ := LinearMap.ext fun v ↦ M.mortarL2Inner_add_left e u₁.2 u₂.2 v.2
      map_smul' c u := LinearMap.ext fun v ↦ M.mortarL2Inner_smul_left e c u.1 v.1 }) fun u hu ↦
    (M.mortarL2Inner_self_eq_zero_iff e u).1 (hu u)).1
    { toFun w := M.mortarL2Inner e (fun x ↦ g x.1) w.1
      map_add' w₁ w₂ := by
        simpa [MortarMesh.mortarL2Inner_def, dotProduct_add] using
          integral_add (int_mortar_fun_trace M e hg w₁) (int_mortar_fun_trace M e hg w₂)
      map_smul' c w := by simp [MortarMesh.mortarL2Inner_def, integral_const_mul] }

/-- Mortar `L²`-projection `Π g : M.TraceSpace e m` (`eq:Fds_two_ad_Dirichlet`). -/
def mortarL2Proj : M.TraceSpace e m := Classical.choose (existsUnique_mortarL2Proj M e g hg)
theorem mortarL2Proj_spec (w : M.TraceSpace e m) : M.mortarL2Inner e (mortarL2Proj M e g hg).1 w.1
    = M.mortarL2Inner e (fun x ↦ g x.1) w.1 :=
  (Classical.choose_spec (existsUnique_mortarL2Proj M e g hg)).1 w
theorem mortarL2Proj_unique {p : M.TraceSpace e m} (hp : ∀ w : M.TraceSpace e m,
    M.mortarL2Inner e p.1 w.1 = M.mortarL2Inner e (fun x ↦ g x.1) w.1) :
    p = mortarL2Proj M e g hg :=
  (existsUnique_mortarL2Proj M e g hg).unique hp (mortarL2Proj_spec M e g hg)
end MortarL2Proj

theorem mortarL2Proj_eq_restrict (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell)
    (e : IntMortar ⊕ BdryMortar) (hdeg : M.cellDeg K ≤ M.mortarDeg e) {m : ℕ} (u : PolyVec d
      (M.cellDeg K) m) (hu : IntegrableOn (evalPolyVec u) (M.mortarGeom e) μHE[d - 1]) :
    mortarL2Proj M e (evalPolyVec u) hu = M.restrictToMortarLM K e hdeg m u :=
  M.eq_restrictToMortarLM_of_mortarL2Inner_eq K e hdeg fun w ↦ mortarL2Proj_spec M e _ hu w

/-- Literal printed first local adjoint form (`eq:Fds_two_ad_hdg_local1`, line 60) with `-∑_k`
volume derivatives and Dirichlet mortar pairing retained. -/
def twoFieldAdjointLocal1Literal [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU) (K : Cell)
    (ψσ : VolumeSpace M mSigma) (ψu : VolumeSpace M mU) (ψuHat : TraceProductSpace M mU)
    (δσK : PolyVec d (M.cellDeg K) mSigma) : ℝ :=
  -∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec (ψu K)) (partialDeriv k fun x ↦ (sys.B k x)ᵀ
    *ᵥ evalPolyVec δσK x) + cellL2Inner (M.cell K) (fun x ↦ (sys.Gss x)ᵀ *ᵥ evalPolyVec (ψσ K) x
    + (sys.Gus x)ᵀ *ᵥ evalPolyVec (ψu K) x) (evalPolyVec δσK) - cellFacetSumMortars M K (fun f e ↦
    M.mortarL2Inner (Sum.inl e) (fun x ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (ψuHat
    (Sum.inl e)).1 x) (fun x ↦ evalPolyVec δσK x.1)) (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x
    ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ (ψuHat (Sum.inr e)).1 x) (fun x ↦
    evalPolyVec δσK x.1))

/-- Literal printed second local adjoint form (`eq:Fds_two_ad_hdg_local2`, lines 66--70) with
`-∑_k` volume derivatives, un-transposed `T`, and no Dirichlet specialization. -/
def twoFieldAdjointLocal2Literal [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU)
      (Fin mU) ℝ) (K : Cell) (ψσ : VolumeSpace M mSigma) (ψu : VolumeSpace M mU) (ψuHat :
      TraceProductSpace M mU) (δuK : PolyVec d (M.cellDeg K) mU) : ℝ :=
  -∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec (ψσ K)) (partialDeriv k fun x ↦ sys.B k x *ᵥ
    evalPolyVec δuK x) - ∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec (ψu K)) (partialDeriv k
    fun x ↦ sys.C k x *ᵥ evalPolyVec δuK x) + cellL2Inner (M.cell K) (fun x ↦ (sys.Gsu x)ᵀ *ᵥ
    evalPolyVec (ψσ K) x + (sys.Guu x)ᵀ *ᵥ evalPolyVec (ψu K) x) (evalPolyVec δuK) +
    cellFacetSumMortars M K (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ -(twoFieldNormalB sys
    ((M.cell K).normal f) x.1)ᵀ *ᵥ evalPolyVec (ψσ K) x.1 - (twoFieldNormalC sys ((M.cell
    K).normal f) x.1)ᵀ *ᵥ (ψuHat (Sum.inl e)).1 x + T K f x.1 *ᵥ (evalPolyVec (ψu K) x.1 - (ψuHat
    (Sum.inl e)).1 x)) (fun x ↦ evalPolyVec δuK x.1)) (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x
    ↦ -(twoFieldNormalB sys ((M.cell K).normal f) x.1)ᵀ *ᵥ evalPolyVec (ψσ K) x.1 -
    (twoFieldNormalC sys ((M.cell K).normal f) x.1)ᵀ *ᵥ (ψuHat (Sum.inr e)).1 x + T K f x.1 *ᵥ
    (evalPolyVec (ψu K) x.1 - (ψuHat (Sum.inr e)).1 x)) (fun x ↦ evalPolyVec δuK x.1))

private lemma isCellwiseC1On_const_mat {m₁ m₂ : ℕ} (M : MortarMesh d Cell IntMortar BdryMortar) (A :
    Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m₁) (Fin m₂) ℝ) (h : ∀ k, ∃ A₀, ∀ x, A k x =
    A₀) : IsCellwiseC1On M Set.univ A := (isCellwiseC1On_iff M Set.univ A).2 ⟨fun _ ↦
  Set.subset_univ _, fun _ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun k _ _ ↦ by
  obtain ⟨A₀, hk⟩ := h k; simp_rw [hk]; exact contDiffOn_const⟩⟩
private def hpEllipticSys : TwoFieldFriedrichs 2 2 1 := ellipticTwoFieldSystem Set.univ (fun _ ↦ 1)
  aestronglyMeasurable_const (ae_of_all _ fun _ ↦ Matrix.isHermitian_one) ⟨1, one_pos, 1, one_pos,
  ae_of_all _ fun _ _ ↦ ⟨by simp, by simp⟩⟩
private lemma isCellwiseC1On_hpEllipticB : IsCellwiseC1On hpNonconMesh hpEllipticSys.Ω
    hpEllipticSys.B := isCellwiseC1On_const_mat _ _ fun k ↦ ⟨canonicalBasisColVec 2 k, fun _ ↦ rfl⟩
private lemma isCellwiseC1On_hpEllipticC : IsCellwiseC1On hpNonconMesh hpEllipticSys.Ω
    hpEllipticSys.C := isCellwiseC1On_const_mat _ _ fun _ ↦ ⟨0, fun _ ↦ rfl⟩
private lemma hpNoncon_bdryKind (e : Fin 7) : hpNonconMesh.bdryKind e = .dirichlet := rfl
private lemma mortar_normalB_single_zero {M : MortarMesh d Cell IntMortar BdryMortar}
    (sys : TwoFieldFriedrichs d mSigma mU) (K : Cell) (f : Fin (M.cell K).numFacets) {s₁ s₂ :
      IntMortar ⊕ BdryMortar} [DecidableEq IntMortar] [DecidableEq BdryMortar] (u : M.TraceSpace s₁
      mU) (v : M.mortarGeom s₂ → Fin mSigma → ℝ) (h : s₂ ≠ s₁) : M.mortarL2Inner s₂ (fun x ↦
      twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ ((Pi.single s₁ u : TraceProductSpace M mU)
      s₂).1 x) v = 0 := by
  rw [show (fun x : M.mortarGeom s₂ ↦ twoFieldNormalB sys ((M.cell K).normal f) x.1 *ᵥ
    ((Pi.single s₁ u : TraceProductSpace M mU) s₂).1 x) = 0 from funext fun x ↦ by
    change _ *ᵥ ((Pi.single s₁ u : TraceProductSpace M mU) s₂).1 x = 0
    rw [traceSingle_ne h u]; simp, M.mortarL2Inner_zero_left]
private lemma const_cell0_ne_zero {m : ℕ} [NeZero m] (c : Fin m → ℝ) (hc : c 0 ≠ 0) :
    cellL2Inner (hpNonconMesh.cell 0) (evalPolyVec (constPolyVec 2 (hpNonconMesh.cellDeg 0) c))
      (evalPolyVec (constPolyVec 2 (hpNonconMesh.cellDeg 0) c)) ≠ 0 := fun h0 ↦ hc <| by
  have h := congrFun (congrArg (fun p ↦ evalPolyVec p 0) ((cellL2Inner_self_eq_zero_iff
    (hpNonconMesh.cell 0) _).mp h0)) 0; rwa [evalPolyVec_constPolyVec] at h

/-- Counterexample on `hpNonconMesh` refuting `eq:Fds_two_ad_hdg_local1` (`-∑_k` volume sign
and retained Dirichlet `B_n` term) and `eq:Fds_two_ad_hdg_local2` (`-∑_k` volume sign). -/
theorem exists_not_twoFieldAdjoint_local_literal :
    ∃ (sys : TwoFieldFriedrichs 2 2 1) (T : ∀ K : Fin 3, Fin (hpNonconMesh.cell K).numFacets →
        EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ) (ρ : Fin 7 → EuclideanSpace ℝ (Fin 2)
        → ℝ) (hB : IsCellwiseC1On hpNonconMesh sys.Ω sys.B) (hC : IsCellwiseC1On hpNonconMesh
        sys.Ω sys.C) (hT : ∀ K f, ContinuousOn (T K f) (hpNonconMesh.cell K).closedSet)
      (hρ : ∀ e, hpNonconMesh.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (hpNonconMesh.cell
        (hpNonconMesh.bdryCell e)).closedSet),
      (∃ ψσ ψu ψuHat K δσK, twoFieldAdjointBilin hpNonconMesh sys T ρ hB hC hT hρ
          (ψσ, ψu, ψuHat) (Pi.single K δσK, 0, 0) ≠
        twoFieldAdjointLocal1Literal hpNonconMesh sys K ψσ ψu ψuHat δσK) ∧
      (∃ ψσ ψu ψuHat K δσK, ψσ = 0 ∧ ψu = 0 ∧
        twoFieldAdjointBilin hpNonconMesh sys T ρ hB hC hT hρ (ψσ, ψu, ψuHat)
          (Pi.single K δσK, 0, 0) ≠
        twoFieldAdjointLocal1Literal hpNonconMesh sys K ψσ ψu ψuHat δσK) ∧
      (∃ ψσ ψu ψuHat K δuK, twoFieldAdjointBilin hpNonconMesh sys T ρ hB hC hT hρ
          (ψσ, ψu, ψuHat) (0, Pi.single K δuK, 0) ≠
        twoFieldAdjointLocal2Literal hpNonconMesh sys T K ψσ ψu ψuHat δuK) := by
  let T : ∀ K : Fin 3, Fin (hpNonconMesh.cell K).numFacets → EuclideanSpace ℝ (Fin 2) →
      Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
  have hx0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ (hpNonconMesh.cellDeg 0) :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).2 <| by rw [MvPolynomial.totalDegree_X]; decide
  let pX0 : PolyVec 2 (hpNonconMesh.cellDeg 0) 1 := fun _ ↦ ⟨MvPolynomial.X 0, hx0⟩
  have hpX0_0 : partialDeriv 0 (evalPolyVec pX0) = fun _ ↦ ![1] := by
    ext _ _; rw [partialDeriv_evalPolyVec]
    simp [pX0, evalPolyVec_apply, pderivPolyVec_def, polyEval_def]
  have hpX0_1 : partialDeriv 1 (evalPolyVec pX0) = 0 := by
    ext _ _; rw [partialDeriv_evalPolyVec]; simp [pX0, evalPolyVec_apply, pderivPolyVec_def]
  have hBs k y : hpEllipticSys.B k y = canonicalBasisColVec 2 k := rfl
  have hz (s : Fin 3 ⊕ Fin 7) x : ((0 : TraceProductSpace hpNonconMesh 1) s).1 x = 0 := rfl
  refine ⟨hpEllipticSys, T, (fun _ _ ↦ 0), isCellwiseC1On_hpEllipticB, isCellwiseC1On_hpEllipticC,
    (fun _ _ ↦ continuousOn_const), (fun _ _ ↦ continuousOn_const), ?_, ?_, ?_⟩
  · let ψu : VolumeSpace hpNonconMesh 1 := fun K ↦ constPolyVec 2 (hpNonconMesh.cellDeg K) ![1]
    let δσ₀ : PolyVec 2 (hpNonconMesh.cellDeg 0) 2 := fun i ↦ if i = 0 then ⟨MvPolynomial.X 0,
      hx0⟩ else 0
    refine ⟨0, ψu, 0, 0, δσ₀, fun hlit ↦ const_cell0_ne_zero ![1] one_ne_zero ?_⟩
    have hb (j : Fin 2) : (fun x ↦ (hpEllipticSys.B j x)ᵀ *ᵥ evalPolyVec δσ₀ x) = if j = 0 then
        evalPolyVec pX0 else fun _ ↦ 0 := funext fun _ ↦ by
      fin_cases j <;> ext i <;> fin_cases i <;> simp [hBs, δσ₀, pX0, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, canonicalBasisColVec_apply, evalPolyVec_apply, polyEval_def]
    rw [twoFieldAdjointBilin_single_sigma] at hlit
    dsimp only [twoFieldAdjointLocal1, twoFieldAdjointLocal1Literal] at hlit
    simp_rw [hz, Matrix.mulVec_zero, mortarL2Inner_fun_zero_left'] at hlit
    simp only [cellFacetSumMortars_def, Fin.sum_univ_two, hb 0, hb 1, Fin.isValue, ↓reduceIte,
      hpX0_0, Fin.reduceEq, partialDeriv_fun_zero, cellL2Inner_zero_right, add_zero,
      Finset.sum_const_zero, ite_self, sub_zero] at hlit
    rw [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (![1] : Fin 1 → ℝ)) = evalPolyVec (ψu 0) from
      funext fun _ ↦ (evalPolyVec_constPolyVec _ _ ![1] _).symm] at hlit
    dsimp only [ψu] at hlit; linarith
  · let c1 := constTraceSpace hpNonconMesh ![1] (Sum.inr (0 : Fin 7))
    let ψuHat : TraceProductSpace hpNonconMesh 1 := Pi.single (Sum.inr (0 : Fin 7)) c1
    let δσ₀ := constPolyVec 2 (hpNonconMesh.cellDeg 0) ![0, 1]
    refine ⟨0, 0, ψuHat, 0, δσ₀, rfl, rfl, fun hlit ↦ ?_⟩
    have h0 f s (hs : s ≠ Sum.inr (0 : Fin 7)) := mortar_normalB_single_zero hpEllipticSys 0 f c1
      (fun x ↦ evalPolyVec δσ₀ x.1) hs
    have h0I f (e : Fin 3) : hpNonconMesh.mortarL2Inner (Sum.inl e) (fun x ↦ twoFieldNormalB
        hpEllipticSys ((hpNonconMesh.cell 0).normal f) x.1 *ᵥ (ψuHat (Sum.inl e)).1 x) (fun x ↦
        evalPolyVec δσ₀ x.1) = 0 := h0 f (Sum.inl e) (by simp)
    rw [twoFieldAdjointBilin_single_sigma, show twoFieldAdjointLocal1 hpNonconMesh hpEllipticSys 0
        0 0 ψuHat δσ₀ = 0 from by
      simp only [twoFieldAdjointLocal1, Pi.zero_apply, evalPolyVec_zero, Matrix.mulVec_zero,
        add_zero, cellL2Inner_zero_left, cellL2Inner_fun_zero_left', Finset.sum_const_zero,
        cellFacetSumMortars_def, hpNoncon_bdryKind, ↓reduceIte, h0I, sub_zero],
      twoFieldAdjointLocal1Literal] at hlit
    simp only [Pi.zero_apply, evalPolyVec_zero, Matrix.mulVec_zero, add_zero, cellL2Inner_zero_left,
      cellL2Inner_fun_zero_left', Finset.sum_const_zero, neg_zero, cellFacetSumMortars_def,
      h0I] at hlit
    let f0 : Fin (hpNonconMesh.cell 0).numFacets := hpNonconMesh.bdryFacet 0
    have hn : (hpNonconMesh.cell 0).normal f0 = TauCeti.polyhedronBoxNormal (ι := Fin 2)
        (Sum.inl 1) := PolyhedralCell.normal_box_facetIndex ![0, 0] ![1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (Sum.inl 1)
    rw [Finset.sum_eq_single f0 (fun f _ hf ↦ by
        rw [zero_add, Finset.sum_eq_zero fun e he ↦ h0 f _ (mt Sum.inr.inj fun h ↦ hf (by
          subst h; exact (eq_of_heq (Sigma.ext_iff.1
            ((hpNonconMesh.mem_facetBdryMortars_iff).1 he)).2).symm))]) (by simp), zero_add,
      Finset.sum_eq_single (0 : Fin 7) (fun e _ he ↦ h0 f0 _ (mt Sum.inr.inj he)) (fun h ↦ absurd
        (show (0 : Fin 7) ∈ hpNonconMesh.facetBdryMortars 0 f0 from
          (hpNonconMesh.mem_facetBdryMortars_iff).2 rfl) h), show (fun x : hpNonconMesh.mortarGeom
        (Sum.inr (0 : Fin 7)) ↦ twoFieldNormalB hpEllipticSys ((hpNonconMesh.cell 0).normal f0) x.1
        *ᵥ (ψuHat (Sum.inr 0)).1 x) = fun _ ↦ ![0, 1] from funext fun _ ↦ by
      ext i; simp only [ψuHat, Pi.single_eq_same, c1, constTraceSpace_coe]
      fin_cases i <;> simp [normalFluxOp_def, hn, TauCeti.polyhedronBoxNormal_inl, hBs], show
      (fun _ : hpNonconMesh.mortarGeom (Sum.inr (0 : Fin 7)) ↦ evalPolyVec δσ₀ _) = fun _ ↦
        ![0, 1] from funext fun _ ↦ evalPolyVec_constPolyVec _ _ ![0, 1] _] at hlit
    exact one_ne_zero (congrFun (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh
      (Sum.inr 0) (by linarith)) 1)
  · let ψσ : VolumeSpace hpNonconMesh 2 := fun K ↦ constPolyVec 2 (hpNonconMesh.cellDeg K) ![1, 0]
    refine ⟨ψσ, 0, 0, 0, pX0, fun hlit ↦ const_cell0_ne_zero ![1, 0] one_ne_zero ?_⟩
    have hBk k : partialDeriv k (fun x ↦ hpEllipticSys.B k x *ᵥ evalPolyVec pX0 x) = fun x ↦
        canonicalBasisColVec 2 k *ᵥ partialDeriv k (evalPolyVec pX0) x := funext fun x ↦ by
      simp_rw [hBs]; rw [partialDeriv_matMulRect_evalPolyVec_eq (A := fun _ ↦ canonicalBasisColVec 2
        k) isOpen_univ (fun _ _ ↦ contDiffOn_const) pX0 k (Set.mem_univ x), show partialDerivMat k
        (fun _ ↦ canonicalBasisColVec 2 k) x = 0 from by ext _ _; simp [partialDerivMat_def,
        partialDeriv_def], Matrix.zero_mulVec, zero_add]
    rw [twoFieldAdjointBilin_single_u] at hlit; dsimp only [twoFieldAdjointLocal2,
      twoFieldAdjointLocal2Literal, twoFieldAdjointFacetFluxU] at hlit; simp_rw [hz] at hlit
    simp only [show ∀ k y, hpEllipticSys.C k y = 0 from fun _ _ ↦ rfl, Pi.zero_apply,
      evalPolyVec_zero, Matrix.mulVec_zero, cellL2Inner_zero_left, Finset.sum_const_zero, sub_zero,
      add_zero, normalFluxOp_def, T, Matrix.transpose_one, ite_self, Fin.sum_univ_two, show
      partialDeriv 0 (fun x ↦ hpEllipticSys.B 0 x *ᵥ evalPolyVec pX0 x) = evalPolyVec (ψσ 0) from
      by rw [hBk 0, hpX0_0, funext (evalPolyVec_constPolyVec _ _ ![1, 0])]; ext _ i; fin_cases i
        <;> simp [canonicalBasisColVec_apply, Matrix.mulVec, dotProduct], show partialDeriv 1 (fun x
      ↦ hpEllipticSys.B 1 x *ᵥ evalPolyVec pX0 x) = 0 from by rw [hBk 1, hpX0_1]; ext _ _; simp,
      cellL2Inner_zero_right] at hlit
    dsimp only [ψσ] at hlit; linarith

/-- Literal printed global adjoint facet flux omitting `ᵀ` on `T` (`eq:Fds_two_ad_hdg_global`). -/
abbrev twoFieldAdjointFacetFluxULiteral (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (K : Cell) (f : Fin
      (M.cell K).numFacets) (ψσ : PolyVec d (M.cellDeg K) mSigma) (ψu : PolyVec d (M.cellDeg K)
      mU) (ψuHat : Fin mU → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin mU → ℝ :=
  -(twoFieldNormalB sys ((M.cell K).normal f) x)ᵀ *ᵥ evalPolyVec ψσ x - (twoFieldNormalC sys
    ((M.cell K).normal f) x)ᵀ *ᵥ ψuHat + T K f x *ᵥ (evalPolyVec ψu x - ψuHat)

/-- Literal printed interior adjoint flux jump (`eq:Fds_two_ad_hdg_global`, line 73). -/
def twoFieldAdjointIntJumpLiteral (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (ψσ : VolumeSpace M mSigma) (ψu :
      VolumeSpace M mU) (ψuHat : TraceProductSpace M mU) (e : IntMortar) (δuHat :
      TraceProductSpace M mU) : ℝ :=
  M.mortarL2Inner (Sum.inl e) (fun x ↦ twoFieldAdjointFacetFluxULiteral M sys T (M.intLeftCell e)
    (M.intLeftFacet e) (ψσ (M.intLeftCell e)) (ψu (M.intLeftCell e)) ((ψuHat (Sum.inl e)).1 x) x.1
    + twoFieldAdjointFacetFluxULiteral M sys T (M.intRightCell e) (M.intRightFacet e) (ψσ
    (M.intRightCell e)) (ψu (M.intRightCell e)) ((ψuHat (Sum.inl e)).1 x) x.1)
    (δuHat (Sum.inl e)).1

/-- Literal printed non-Dirichlet boundary adjoint flux (`eq:Fds_two_ad_hdg_global`, line 73). -/
def twoFieldAdjointBdryFluxLiteral (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets →
      EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (ψσ : VolumeSpace M mSigma) (ψu :
      VolumeSpace M mU) (ψuHat : TraceProductSpace M mU) (e : BdryMortar) (δuHat :
      TraceProductSpace M mU) : ℝ :=
  M.mortarL2Inner (Sum.inr e) (fun x ↦ twoFieldAdjointFacetFluxULiteral M sys T (M.bdryCell e)
    (M.bdryFacet e) (ψσ (M.bdryCell e)) (ψu (M.bdryCell e)) ((ψuHat (Sum.inr e)).1 x) x.1)
    (δuHat (Sum.inr e)).1

/-- Literal printed global adjoint skeleton equation (`eq:Fds_two_ad_hdg_global`, lines 73--75)
with un-transposed `T` and `-δJ/δû_h` on the right-hand side. -/
def twoFieldAdjointGlobalLiteral [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU)
    (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU)
      (Fin mU) ℝ) (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ) (ψσ : VolumeSpace M mSigma) (ψu :
      VolumeSpace M mU) (ψuHat : TraceProductSpace M mU) (dJHat : Module.Dual ℝ (TraceProductSpace
      M mU)) (δuHat : TraceProductSpace M mU) : Prop :=
  (∑ e : IntMortar, twoFieldAdjointIntJumpLiteral M sys T ψσ ψu ψuHat e δuHat) + (∑ e : BdryMortar,
    if M.bdryKind e = .dirichlet then 0 else twoFieldAdjointBdryFluxLiteral M sys T ψσ ψu ψuHat e
    δuHat) = (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then 0 else M.mortarL2Inner (Sum.inr e)
    (fun x ↦ ρ e x.1 • (ψuHat (Sum.inr e)).1 x) (δuHat (Sum.inr e)).1) - dJHat δuHat

private def hpConst2x2Sys : TwoFieldFriedrichs 2 2 2 where
  Ω := Set.univ; Gss := fun _ ↦ 1; Gsu := 0; Gus := 0; Guu := fun _ ↦ 1; Ass := 0; B := fun _ _ ↦ 1
  C := 0; Gss_meas := aestronglyMeasurable_const; Gss_bdd := ⟨_, ae_of_all _ fun _ ↦ le_rfl⟩
  Gsu_meas := aestronglyMeasurable_const; Gsu_bdd := ⟨0, ae_of_all _ fun _ ↦ by simp⟩
  Gus_meas := aestronglyMeasurable_const; Gus_bdd := ⟨0, ae_of_all _ fun _ ↦ by simp⟩
  Guu_meas := aestronglyMeasurable_const; Guu_bdd := ⟨_, ae_of_all _ fun _ ↦ le_rfl⟩
  B_meas _ := aestronglyMeasurable_const; B_bdd _ := ⟨_, ae_of_all _ fun _ ↦ le_rfl⟩
  divB_bdd := ⟨0, ae_of_all _ fun x ↦ by
    change ‖matDiv (fun _ _ ↦ 1) x‖ ≤ 0; rw [matDiv_const (fun _ ↦ ⟨1, fun _ ↦ rfl⟩) x]; simp⟩
  C_meas _ := aestronglyMeasurable_const; C_bdd _ := ⟨0, ae_of_all _ fun _ ↦ by simp⟩
  divC_bdd := ⟨0, ae_of_all _ fun x ↦ by
    change ‖matDiv (fun _ _ ↦ 0) x‖ ≤ 0; rw [matDiv_const (fun _ ↦ ⟨0, fun _ ↦ rfl⟩) x]; simp⟩
  C_symm _ := ae_of_all _ fun _ ↦ Matrix.isHermitian_zero; Ass_eq_zero := rfl
  Gss_coercive := ⟨1, one_pos, ae_of_all _ fun _ v ↦ by simp⟩

/-- Counterexample on `hpNonconMesh` refuting `eq:Fds_two_ad_hdg_global` (`AppendixA.tex`,
lines 73--75): `δuHat₁` refutes `-δJ/δû_h` and `δuHat₂` refutes un-transposed `T`. -/
theorem exists_not_twoFieldAdjoint_global_literal :
    ∃ (sys : TwoFieldFriedrichs 2 2 2) (T : ∀ K : Fin 3, Fin (hpNonconMesh.cell K).numFacets →
        EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (ρ : Fin 7 → EuclideanSpace ℝ (Fin 2)
        → ℝ) (hB : IsCellwiseC1On hpNonconMesh sys.Ω sys.B) (hC : IsCellwiseC1On hpNonconMesh
        sys.Ω sys.C) (hT : ∀ K f, ContinuousOn (T K f) (hpNonconMesh.cell K).closedSet)
      (hρ : ∀ e, hpNonconMesh.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (hpNonconMesh.cell
        (hpNonconMesh.bdryCell e)).closedSet) (ψσ : VolumeSpace hpNonconMesh 2) (ψu : VolumeSpace
        hpNonconMesh 2) (ψuHat : TraceProductSpace hpNonconMesh 2) (J : Module.Dual ℝ
        (twoFieldPrimalSpace hpNonconMesh 2 2)) (dJHat : Module.Dual ℝ (TraceProductSpace
        hpNonconMesh 2)) (δuHat₁ δuHat₂ : TraceProductSpace hpNonconMesh 2),
      (∀ δz, twoFieldAdjointBilin hpNonconMesh sys T ρ hB hC hT hρ (ψσ, ψu, ψuHat) δz = -J δz) ∧
      (∀ v, dJHat v = J (0, 0, v)) ∧ (∀ e : Fin 7, hpNonconMesh.bdryKind e = .dirichlet →
        δuHat₁ (Sum.inr e) = 0 ∧ δuHat₂ (Sum.inr e) = 0) ∧
      (¬ twoFieldAdjointGlobalLiteral hpNonconMesh sys T ρ ψσ ψu ψuHat dJHat δuHat₁) ∧
      ((∑ e : Fin 3, twoFieldAdjointIntJumpLiteral hpNonconMesh sys T ψσ ψu ψuHat e δuHat₂) +
        (∑ e : Fin 7, if hpNonconMesh.bdryKind e = .dirichlet then 0 else
          twoFieldAdjointBdryFluxLiteral hpNonconMesh sys T ψσ ψu ψuHat e δuHat₂) ≠
        (∑ e : Fin 7, if hpNonconMesh.bdryKind e = .dirichlet then 0 else
          hpNonconMesh.mortarL2Inner (Sum.inr e) (fun x ↦ ρ e x.1 • (ψuHat (Sum.inr e)).1 x)
            (δuHat₂ (Sum.inr e)).1) + dJHat δuHat₂) := by
  let T : ∀ K : Fin 3, Fin (hpNonconMesh.cell K).numFacets → EuclideanSpace ℝ (Fin 2) →
      Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ ↦ !![1, 1; 0, 1]
  have hB : IsCellwiseC1On hpNonconMesh hpConst2x2Sys.Ω hpConst2x2Sys.B :=
    isCellwiseC1On_const_mat _ _ fun _ ↦ ⟨1, fun _ ↦ rfl⟩
  have hC : IsCellwiseC1On hpNonconMesh hpConst2x2Sys.Ω hpConst2x2Sys.C :=
    isCellwiseC1On_const_mat _ _ fun _ ↦ ⟨0, fun _ ↦ rfl⟩
  let ψu : VolumeSpace hpNonconMesh 2 := fun K ↦ constPolyVec 2 (hpNonconMesh.cellDeg K) ![1, 0]
  let J := -twoFieldAdjointBilin hpNonconMesh hpConst2x2Sys T (fun _ _ ↦ 0) hB hC
    (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ continuousOn_const) (0, ψu, 0)
  let dJHat : Module.Dual ℝ (TraceProductSpace hpNonconMesh 2) := J.comp
    ({ toFun v := (0, 0, v), map_add' _ _ := by ext <;> simp
       map_smul' _ _ := by ext <;> simp } :
      TraceProductSpace hpNonconMesh 2 →ₗ[ℝ] twoFieldPrimalSpace hpNonconMesh 2 2)
  have hJ (c : hpNonconMesh.TraceSpace (Sum.inl (0 : Fin 3)) 2) : dJHat (Pi.single (Sum.inl 0) c) =
      hpNonconMesh.mortarL2Inner (Sum.inl 0) (fun _ ↦ ![2, 2]) c.1 := by
    change -twoFieldAdjointBilin hpNonconMesh hpConst2x2Sys T (fun _ _ ↦ 0) hB hC _ _ (0, ψu, 0)
      (0, 0, Pi.single (Sum.inl 0) c) = _
    rw [twoFieldAdjointBilin_single_int, neg_neg, twoFieldAdjointIntJump, Pi.single_eq_same]
    congr 1; ext _ i; rw [Pi.add_apply]; fin_cases i <;> simp [T, ψu, evalPolyVec_constPolyVec,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hLit (c : hpNonconMesh.TraceSpace (Sum.inl (0 : Fin 3)) 2) : (∑ e : Fin 3,
      twoFieldAdjointIntJumpLiteral hpNonconMesh hpConst2x2Sys T 0 ψu 0 e (Pi.single (Sum.inl 0) c))
      + (∑ e : Fin 7, if hpNonconMesh.bdryKind e = .dirichlet then 0 else
      twoFieldAdjointBdryFluxLiteral hpNonconMesh hpConst2x2Sys T 0 ψu 0 e (Pi.single (Sum.inl 0)
      c)) = hpNonconMesh.mortarL2Inner (Sum.inl 0) (fun _ ↦ ![2, 0]) c.1 := by
    rw [Finset.sum_eq_single 0 (fun e _ hne ↦ by rw [twoFieldAdjointIntJumpLiteral, traceSingle_ne
        (mt Sum.inl.inj hne) c, Submodule.coe_zero, hpNonconMesh.mortarL2Inner_zero_right])
        (by simp), Finset.sum_eq_zero fun e _ ↦ by rw [hpNoncon_bdryKind e]; rfl, add_zero,
      twoFieldAdjointIntJumpLiteral, Pi.single_eq_same]
    congr 1; ext _ i; fin_cases i <;> simp [T, ψu, evalPolyVec_constPolyVec]; norm_num
  have he2 (a b : ℝ) (j : Fin 2) : hpNonconMesh.mortarL2Inner (Sum.inl (0 : Fin 3)) (fun _ ↦
      ![a, b]) (fun _ ↦ if j = 0 then ![1, 0] else ![0, 1]) = (if j = 0 then a else b) *
      hpNonconMesh.mortarL2Inner (Sum.inl (0 : Fin 3)) (fun _ ↦ if j = 0 then ![1, 0] else ![0, 1])
      (fun _ ↦ if j = 0 then ![1, 0] else ![0, 1]) := by
    rw [MortarMesh.mortarL2Inner_def, MortarMesh.mortarL2Inner_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by fin_cases j <;> simp [dotProduct])
  refine ⟨hpConst2x2Sys, T, (fun _ _ ↦ 0), hB, hC, (fun _ _ ↦ continuousOn_const),
    (fun _ _ ↦ continuousOn_const), 0, ψu, 0, J, dJHat, Pi.single (Sum.inl 0) (constTraceSpace
      hpNonconMesh ![1, 0] (Sum.inl (0 : Fin 3))), Pi.single (Sum.inl 0) (constTraceSpace
      hpNonconMesh ![0, 1] (Sum.inl (0 : Fin 3))), fun _ ↦ by simp [J], fun _ ↦ rfl, fun _ _ ↦
    ⟨traceSingle_ne (by simp) _, traceSingle_ne (by simp) _⟩, fun hlit ↦ ?_, fun hlit2 ↦ ?_⟩
  · rw [twoFieldAdjointGlobalLiteral, hLit, hJ, Finset.sum_eq_zero fun e _ ↦ by
      rw [hpNoncon_bdryKind e]; rfl, zero_sub] at hlit
    have h0 := he2 2 0 0; have h2 := he2 2 2 0
    simp only [↓reduceIte, constTraceSpace_coe] at h0 h2 hlit; rw [h0, h2] at hlit
    exact one_ne_zero (congrFun (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh
      (Sum.inl 0) (by linarith)) 0)
  · rw [hLit, hJ, Finset.sum_eq_zero fun e _ ↦ by rw [hpNoncon_bdryKind e]; rfl, zero_add] at hlit2
    have h0 := he2 2 0 1; have h2 := he2 2 2 1
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, constTraceSpace_coe] at h0 h2 hlit2
    rw [h0, h2] at hlit2; exact one_ne_zero (congrFun
      (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh (Sum.inl 0) (by linarith)) 1)

/-- Literal printed Dirichlet adjoint equation (`eq:Fds_two_ad_hdg_Dirichlet`, line 78) omitting
`B_nᵀ ψ_σ - Tᵀ ψ_u`. -/
def twoFieldAdjointDirichletLiteral (M : MortarMesh d Cell IntMortar BdryMortar)
    (ψuHat : TraceProductSpace M mU) (e : BdryMortar) (δuHat : TraceProductSpace M mU) : ℝ :=
  M.mortarL2Inner (Sum.inr e) (ψuHat (Sum.inr e)).1 (δuHat (Sum.inr e)).1

section BdryFunctional
variable [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar BdryMortar) (sys :
    TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ
    (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ) (hgD : ∀
    e : BdryMortar, M.bdryKind e = .dirichlet → IntegrableOn gD (M.mortarGeom (Sum.inr e)) μHE[d -
    1]) (hgNR : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → IntegrableOn gNR (M.mortarGeom
    (Sum.inr e)) μHE[d - 1])

/-- Literal printed boundary output functional (`eq:Fds_two_ad_Dirichlet`, lines 84--89) with the
`(u_h + û_h)` sign typo. -/
def twoFieldAdjointBdryFunctionalLiteral (z : twoFieldPrimalSpace M mSigma mU) : ℝ :=
  ∑ e : BdryMortar, if he : M.bdryKind e = .dirichlet then M.mortarL2Inner (Sum.inr e) (fun x ↦
    -(twoFieldNormalB sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1)ᵀ *ᵥ evalPolyVec
    (z.1 (M.bdryCell e)) x.1 - (twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet
    e)) x.1 + T (M.bdryCell e) (M.bdryFacet e) x.1) *ᵥ (evalPolyVec (z.2.1 (M.bdryCell e)) x.1 +
    (z.2.2 (Sum.inr e)).1 x)) (mortarL2Proj M (Sum.inr e) gD (hgD e he)).1 else -M.mortarL2Inner
    (Sum.inr e) (z.2.2 (Sum.inr e)).1 (mortarL2Proj M (Sum.inr e) gNR (hgNR e he)).1

/-- Repaired boundary output functional (`eq:Fds_two_ad_Dirichlet`) with `(u_h - û_h)`. -/
def twoFieldAdjointBdryFunctionalRepaired (z : twoFieldPrimalSpace M mSigma mU) : ℝ :=
  ∑ e : BdryMortar, if he : M.bdryKind e = .dirichlet then M.mortarL2Inner (Sum.inr e) (fun x ↦
    -(twoFieldNormalB sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1)ᵀ *ᵥ evalPolyVec
    (z.1 (M.bdryCell e)) x.1 - (twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet
    e)) x.1 + T (M.bdryCell e) (M.bdryFacet e) x.1) *ᵥ (evalPolyVec (z.2.1 (M.bdryCell e)) x.1 -
    (z.2.2 (Sum.inr e)).1 x)) (mortarL2Proj M (Sum.inr e) gD (hgD e he)).1 else -M.mortarL2Inner
    (Sum.inr e) (z.2.2 (Sum.inr e)).1 (mortarL2Proj M (Sum.inr e) gNR (hgNR e he)).1
end BdryFunctional

section BdryFunctionalDual
variable [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar BdryMortar) (sys :
    TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ
    (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (hB : IsCellwiseC1On M sys.Ω sys.B) (hC :
    IsCellwiseC1On M sys.Ω sys.C) (hT : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet)
  (gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ) (hgD : ∀ e : BdryMortar, M.bdryKind e =
    .dirichlet → IntegrableOn gD (M.mortarGeom (Sum.inr e)) μHE[d - 1]) (hgNR : ∀ e : BdryMortar,
    M.bdryKind e ≠ .dirichlet → IntegrableOn gNR (M.mortarGeom (Sum.inr e)) μHE[d - 1])
include hB hC hT

/-- Bundled `Module.Dual ℝ` for `twoFieldAdjointBdryFunctionalRepaired`. -/
def twoFieldAdjointBdryFunctionalRepairedDual : Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU)
    where
  toFun := twoFieldAdjointBdryFunctionalRepaired M sys T gD gNR hgD hgNR
  map_add' z₁ z₂ := by
    simp only [twoFieldAdjointBdryFunctionalRepaired, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs with he
    · have ht (z : twoFieldPrimalSpace M mSigma mU) : Integrable (fun x : M.mortarGeom (Sum.inr e)
          ↦ (-(twoFieldNormalB sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x.1)ᵀ *ᵥ
          evalPolyVec (z.1 (M.bdryCell e)) x.1 - (twoFieldNormalC sys ((M.cell
          (M.bdryCell e)).normal (M.bdryFacet e)) x.1 + T (M.bdryCell e) (M.bdryFacet e) x.1) *ᵥ
          (evalPolyVec (z.2.1 (M.bdryCell e)) x.1 - (z.2.2 (Sum.inr e)).1 x)) ⬝ᵥ (mortarL2Proj M
          (Sum.inr e) gD (hgD e he)).1 x) (μHE[d - 1].comap Subtype.val) := by
        obtain ⟨pu, hpu⟩ := (M.mem_traceSpace_iff).1 (z.2.2 (Sum.inr e)).2
        obtain ⟨pg, hpg⟩ := (M.mem_traceSpace_iff).1 (mortarL2Proj M (Sum.inr e) gD (hgD e he)).2
        exact (int_mortar_dot_cont M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e) (M.bdryGeom_subset
          e) ((contOn_matMulRect (contOn_transpose (hB.continuousOn_normalFlux _ _)).neg
          (contOn_evalPolyVec _ _)).sub (contOn_matMulRect ((hC.continuousOn_normalFlux _ _).add
          (hT _ _)) ((contOn_evalPolyVec _ _).sub (contOn_evalPolyVec _ pu)))) (contOn_evalPolyVec
          _ pg)).congr (ae_of_all _ fun x ↦ by
            dsimp; exact congrArg₂ dotProduct (by rw [hpu x]; rfl) (hpg x).symm)
      simp only [MortarMesh.mortarL2Inner_def, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        evalPolyVec_add, Submodule.coe_add]; rw [← integral_add (ht z₁) (ht z₂)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [Matrix.mulVec_add,
        Matrix.mulVec_sub, sub_dotProduct, add_dotProduct]; ring)
    · simp only [Prod.snd_add, Pi.add_apply, Submodule.coe_add, ← neg_add]
      exact congrArg Neg.neg (M.mortarL2Inner_add_left (Sum.inr e) (z₁.2.2 _).2 (z₂.2.2 _).2
        (mortarL2Proj M (Sum.inr e) gNR (hgNR e he)).2)
  map_smul' c z := by
    simp only [RingHom.id_apply, smul_eq_mul, twoFieldAdjointBdryFunctionalRepaired,
      MortarMesh.mortarL2Inner_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, evalPolyVec_smul,
      Submodule.coe_smul, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs
    · rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        simp only [← smul_sub, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul])
    · simp only [smul_dotProduct, smul_eq_mul, integral_const_mul, mul_neg]

@[simp] theorem twoFieldAdjointBdryFunctionalRepairedDual_apply (z : twoFieldPrimalSpace M
    mSigma mU) : twoFieldAdjointBdryFunctionalRepairedDual M sys T hB hC hT gD gNR hgD hgNR z =
    twoFieldAdjointBdryFunctionalRepaired M sys T gD gNR hgD hgNR z := by rfl
end BdryFunctionalDual

/-- Counterexample on `hpNonconMesh` refuting `eq:Fds_two_ad_hdg_Dirichlet` (line 78, omitted
`B_nᵀ ψ_σ - Tᵀ ψ_u`) and `eq:Fds_two_ad_Dirichlet` (line 86, `(u_h + û_h)` vs `(u_h - û_h)`). -/
theorem exists_not_twoFieldAdjoint_dirichlet_literal :
    ∃ (sys : TwoFieldFriedrichs 2 2 1) (T : ∀ K : Fin 3, Fin (hpNonconMesh.cell K).numFacets →
        EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ) (ρ : Fin 7 → EuclideanSpace ℝ (Fin 2)
        → ℝ) (hB : IsCellwiseC1On hpNonconMesh sys.Ω sys.B) (hC : IsCellwiseC1On hpNonconMesh
        sys.Ω sys.C) (hT : ∀ K f, ContinuousOn (T K f) (hpNonconMesh.cell K).closedSet)
      (hρ : ∀ e, hpNonconMesh.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (hpNonconMesh.cell
        (hpNonconMesh.bdryCell e)).closedSet) (ψσ : VolumeSpace hpNonconMesh 2) (ψu : VolumeSpace
        hpNonconMesh 1) (ψuHat : TraceProductSpace hpNonconMesh 1) (e : Fin 7) (δuHat :
        TraceProductSpace hpNonconMesh 1) (gD : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) (hgD : ∀ e',
        hpNonconMesh.bdryKind e' = .dirichlet → IntegrableOn gD (hpNonconMesh.mortarGeom
        (Sum.inr e')) μHE[1]) (hgNR : ∀ e', hpNonconMesh.bdryKind e' ≠ .dirichlet → IntegrableOn
        (fun _ ↦ (0 : Fin 1 → ℝ)) (hpNonconMesh.mortarGeom (Sum.inr e')) μHE[1]),
      hpNonconMesh.bdryKind e = .dirichlet ∧
      twoFieldAdjointBdryFunctionalRepaired hpNonconMesh sys T gD (fun _ ↦ 0) hgD hgNR
        (ψσ, ψu, ψuHat) = 0 ∧
      twoFieldAdjointBdryFunctionalLiteral hpNonconMesh sys T gD (fun _ ↦ 0) hgD hgNR
        (ψσ, ψu, ψuHat) < 0 ∧
      twoFieldAdjointDirichletTerm hpNonconMesh sys T ψσ ψu ψuHat e δuHat = 0 ∧
      twoFieldAdjointBilin hpNonconMesh sys T ρ hB hC hT hρ (ψσ, ψu, ψuHat)
        (0, 0, Pi.single (Sum.inr e) (δuHat (Sum.inr e))) = 0 ∧
      twoFieldAdjointDirichletLiteral hpNonconMesh ψuHat e δuHat ≠ 0 := by
  let T : ∀ K : Fin 3, Fin (hpNonconMesh.cell K).numFacets → EuclideanSpace ℝ (Fin 2) →
      Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
  let ψu : VolumeSpace hpNonconMesh 1 := fun K ↦ constPolyVec 2 (hpNonconMesh.cellDeg K) ![1]
  let ψuHat : TraceProductSpace hpNonconMesh 1 := constTraceSpace hpNonconMesh ![1]
  let gD : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun _ ↦ ![1]
  have hgD e' (_ : hpNonconMesh.bdryKind e' = .dirichlet) : IntegrableOn gD
      (hpNonconMesh.mortarGeom (Sum.inr e')) μHE[1] := ((hpNonconMesh.cell
    _).integrableOn_facet_of_continuousOn continuousOn_const (hpNonconMesh.bdryFacet e')).mono_set
    (hpNonconMesh.bdryGeom_subset e')
  have hproj e' (he' : hpNonconMesh.bdryKind e' = .dirichlet) : (mortarL2Proj hpNonconMesh
      (Sum.inr e') gD (hgD e' he')).1 = fun _ ↦ ![1] := (congrArg Subtype.val
    (mortarL2Proj_unique hpNonconMesh (Sum.inr e') gD (hgD e' he') (p := constTraceSpace
      hpNonconMesh ![1] (Sum.inr e')) fun _ ↦ by simp [constTraceSpace_coe]; rfl).symm).trans
    (constTraceSpace_coe _ _ _)
  have hdir : twoFieldAdjointDirichletTerm hpNonconMesh hpEllipticSys T 0 ψu ψuHat 0 ψuHat = 0 := by
    simp only [twoFieldAdjointDirichletTerm, Pi.zero_apply, evalPolyVec_zero, Matrix.mulVec_zero,
      zero_sub, T, Matrix.transpose_one, Matrix.one_mulVec, ψu, evalPolyVec_constPolyVec, ψuHat,
      constTraceSpace_coe, neg_add_cancel, mortarL2Inner_fun_zero_left']
  refine ⟨hpEllipticSys, T, (fun _ _ ↦ 0), isCellwiseC1On_hpEllipticB, isCellwiseC1On_hpEllipticC,
    (fun _ _ ↦ continuousOn_const), (fun _ _ ↦ continuousOn_const), 0, ψu, ψuHat, 0, ψuHat, gD,
    hgD, (fun e' he' ↦ absurd (hpNoncon_bdryKind e') he'), rfl, Finset.sum_eq_zero fun e' _ ↦ by
      simp only [hpNoncon_bdryKind e', ↓reduceDIte, ψu, ψuHat, evalPolyVec_constPolyVec,
        constTraceSpace_coe, Pi.zero_apply, evalPolyVec_zero, Matrix.mulVec_zero, sub_self,
        mortarL2Inner_fun_zero_left'], ?_, hdir, ?_, ?_⟩
  · dsimp only [twoFieldAdjointBdryFunctionalLiteral]
    have hpos e' : 0 < hpNonconMesh.mortarL2Inner (Sum.inr e') (fun _ ↦ ![1]) (fun _ ↦ ![1]) :=
      lt_of_le_of_ne (hpNonconMesh.mortarL2Inner_self_nonneg (Sum.inr e') _) fun h ↦ by
        simpa using congrFun (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh
          (Sum.inr e') h.symm) 0
    refine lt_of_eq_of_lt (b := ∑ e' : Fin 7, -(2 * hpNonconMesh.mortarL2Inner (Sum.inr e')
      (fun _ ↦ ![1]) (fun _ ↦ ![1]))) (Finset.sum_congr rfl fun e' _ ↦ ?_) ?_
    · simp only [hpNoncon_bdryKind e', ↓reduceDIte, hproj e' (hpNoncon_bdryKind e'), Pi.zero_apply,
        evalPolyVec_zero, Matrix.mulVec_zero, zero_sub, normalFluxOp_def, show ∀ k y,
        hpEllipticSys.C k y = 0 from fun _ _ ↦ rfl, Finset.sum_const_zero, smul_zero, zero_add, ψu,
        evalPolyVec_constPolyVec, ψuHat, constTraceSpace_coe, T, Matrix.one_mulVec,
        MortarMesh.mortarL2Inner_def, ← integral_const_mul, ← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [dotProduct]; ring)
    · rw [Finset.sum_neg_distrib, neg_lt_zero]
      exact Finset.sum_pos (fun e' _ ↦ by linarith [hpos e']) Finset.univ_nonempty
  · rw [twoFieldAdjointBilin_single_bdry]; simp only [hpNoncon_bdryKind 0, ↓reduceIte]; exact hdir
  · intro h0; dsimp only [twoFieldAdjointDirichletLiteral] at h0
    simp only [ψuHat, constTraceSpace_coe] at h0; simpa using congrFun
      (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh (Sum.inr 0) h0) 0

end VariationalAndErrata

/-! ### 4. Two-Field Adjoint Local and Global Well-Posedness -/

section AdjointWellPosedness
variable {d mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

section LocalTrace
variable [Fintype IntMortar] [Fintype BdryMortar] [DecidableEq Cell] (M : MortarMesh d Cell
    IntMortar BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell
    K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ)
  (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)
include hB hC

private lemma twoField_adjoint_local_of_trace_of_bilin (K : Cell) (hT : ∀ f, ContinuousOn (T K f)
      (M.cell K).closedSet) (hbil : ∀ rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) mSigma ×
      PolyVec d (M.cellDeg K) mU), ∃! ψ, ∀ δz, twoFieldLocalBilin M sys T K hB hC hT δz ψ = rhs
      δz) (ψuHat : TraceProductSpace M mU) (rhsS : Module.Dual ℝ (PolyVec d (M.cellDeg K) mSigma))
    (rhsU : Module.Dual ℝ (PolyVec d (M.cellDeg K) mU)) : ∃! ψK : PolyVec d (M.cellDeg K)
      mSigma × PolyVec d (M.cellDeg K) mU, (∀ δσK, twoFieldAdjointLocal1 M sys K (Pi.single K ψK.1)
      (Pi.single K ψK.2) ψuHat δσK = rhsS δσK) ∧ (∀ δuK, twoFieldAdjointLocal2 M sys T K (Pi.single
      K ψK.1) (Pi.single K ψK.2) ψuHat δuK = rhsU δuK) := by
  classical
  let gF f s (z : PolyVec d (M.cellDeg K) mSigma × PolyVec d (M.cellDeg K) mU) :=
    M.mortarL2Inner s (fun x ↦ twoFieldFacetFluxU M sys T K f z.1 z.2 0 x.1) (ψuHat s).1
  let rhsT : Module.Dual ℝ (PolyVec d (M.cellDeg K) mSigma × PolyVec d (M.cellDeg K) mU) :=
    { toFun z := cellFacetSumMortars M K (fun f e ↦ gF f (Sum.inl e) z) (fun f e ↦ if M.bdryKind e
        = .dirichlet then 0 else gF f (Sum.inr e) z)
      map_add' a b := by
        have ha f s (hs : M.mortarGeom s ⊆ (M.cell K).facet f) : gF f s (a + b) = gF f s a + gF f
            s b := by
          have hi (z : PolyVec d (M.cellDeg K) mSigma × PolyVec d (M.cellDeg K) mU) :=
            (integrable_mortar_trace_flux hB hC hT f s hs z.1 z.2 0 (ψuHat s)).1
          simp only [Submodule.coe_zero, Pi.zero_apply] at hi
          simp only [gF, MortarMesh.mortarL2Inner_def]; rw [← integral_add (hi a) (hi b)]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [twoFieldHDGFluxU_def,
            Prod.fst_add, Prod.snd_add, evalPolyVec_add, Matrix.mulVec_add, add_dotProduct]; ring)
        rw [← cellFacetSumMortars_add]; exact cellFacetSumMortars_congr M K (fun f e he ↦ ha f
          (Sum.inl e) (M.intGeom_subset_of_mem_facetIntMortars he)) fun f e he ↦ by split_ifs <;>
          simp [ha f (Sum.inr e) (M.bdryGeom_subset_of_mem_facetBdryMortars he)]
      map_smul' c a := by
        have hs f s : gF f s (c • a) = c * gF f s a := by
          simp only [gF, MortarMesh.mortarL2Inner_def, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [twoFieldHDGFluxU_def, Prod.smul_fst,
            Prod.smul_snd, evalPolyVec_smul, Matrix.mulVec_smul, ← smul_add, smul_dotProduct])
        rw [RingHom.id_apply, smul_eq_mul, cellFacetSumMortars_smul]
        exact cellFacetSumMortars_congr M K (fun f e _ ↦ hs f (Sum.inl e)) fun f e _ ↦ by
          split_ifs <;> simp [hs] }
  have hrel (ψK : PolyVec d (M.cellDeg K) mSigma × PolyVec d (M.cellDeg K) mU) δσK δuK :
      twoFieldAdjointLocal1 M sys K (Pi.single K ψK.1) (Pi.single K ψK.2) ψuHat δσK +
      twoFieldAdjointLocal2 M sys T K (Pi.single K ψK.1) (Pi.single K ψK.2) ψuHat δuK =
      twoFieldLocalBilin M sys T K hB hC hT (δσK, δuK) ψK - rhsT (δσK, δuK) := by
    have hib := twoField_cell_adjoint_ibp (ρ := fun _ _ ↦ 0) hB hC K hT (fun _ _ _ ↦
      continuousOn_const) δσK δuK 0 (Pi.single K ψK.1) (Pi.single K ψK.2) ψuHat
    simp only [Pi.zero_apply, Submodule.coe_zero, M.mortarL2Inner_zero_left, sub_zero, ite_self,
      M.mortarL2Inner_zero_right, Matrix.mulVec_zero, Finset.sum_const_zero,
      cellFacetSumMortars_def, add_zero, Pi.single_eq_same] at hib
    rw [twoFieldLocalBilin_apply]; dsimp only [rhsT, gF, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [cellFacetSumMortars_def] at hib ⊢; linarith [hib]
  let rhs := rhsS.comp (LinearMap.fst ℝ _ _) + rhsU.comp (LinearMap.snd ℝ _ _) + rhsT
  obtain ⟨ψK₀, hψK₀, huniq⟩ := hbil rhs
  refine ⟨ψK₀, ⟨fun δσK ↦ ?_, fun δuK ↦ ?_⟩, fun ψK ⟨h1, h2⟩ ↦ huniq ψK fun ⟨δσK, δuK⟩ ↦ ?_⟩
  · linarith [hrel ψK₀ δσK 0, hψK₀ (δσK, 0), show rhs (δσK, 0) = rhsS δσK + rhsT (δσK, 0) from by
      simp [rhs], twoFieldAdjointLocal2_zero_right M sys T K (Pi.single K ψK₀.1)
      (Pi.single K ψK₀.2) ψuHat]
  · linarith [hrel ψK₀ 0 δuK, hψK₀ (0, δuK), show rhs (0, δuK) = rhsU δuK + rhsT (0, δuK) from by
      simp [rhs], twoFieldAdjointLocal1_zero_right M sys K (Pi.single K ψK₀.1)
      (Pi.single K ψK₀.2) ψuHat]
  · linarith [hrel ψK δσK δuK, h1 δσK, h2 δuK, show rhs (δσK, δuK) = rhsS δσK + rhsU δuK + rhsT
      (δσK, δuK) from rfl]

/-- **Local adjoint solver well-posedness for prescribed trace under full coercivity**
(`lem:Fds_two_full_ad_localCon`). -/
theorem twoField_full_adjoint_local_wellPosed_of_trace (hcoerc : IsFullyCoercive sys.toOneField)
    (K : Cell) (hT_cont : ∀ f, ContinuousOn (T K f) (M.cell K).closedSet) (hT_nn : ∀ f, ∀ x ∈
      (M.cell K).closedSet, IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f)
      x + T K f x)) (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k
      x = B₀) (ψuHat : TraceProductSpace M mU) (rhsS : Module.Dual ℝ (PolyVec d (M.cellDeg K)
      mSigma)) (rhsU : Module.Dual ℝ (PolyVec d (M.cellDeg K) mU)) : ∃! ψK : PolyVec d (M.cellDeg K)
      mSigma × PolyVec d (M.cellDeg K) mU, (∀ δσK, twoFieldAdjointLocal1 M sys K (Pi.single K ψK.1)
      (Pi.single K ψK.2) ψuHat δσK = rhsS δσK) ∧ (∀ δuK, twoFieldAdjointLocal2 M sys T K (Pi.single
      K ψK.1) (Pi.single K ψK.2) ψuHat δuK = rhsU δuK) :=
  twoField_adjoint_local_of_trace_of_bilin M sys T hB hC K hT_cont (twoField_full_local_wellPosed M
    sys T hB hC hcoerc K hT_cont hT_nn hB_const).2.2 ψuHat rhsS rhsU
/-- **Local adjoint solver well-posedness for prescribed trace under partial coercivity**
(`lem:Fds_two_partial_ad_localCon`). -/
theorem twoField_partial_adjoint_local_wellPosed_of_trace (hpartial : IsPartiallyCoercive sys)
    (hA4b : HasConstantBAndZeroOffDiagG sys) (hB_inj : JointlyInjectiveCol (fun k ↦ sys.B k 0))
    (K : Cell) (hT_cont : ∀ f, ContinuousOn (T K f) (M.cell K).closedSet) (hT_nn : ∀ f, ∀ x ∈
      (M.cell K).closedSet, IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f)
      x + T K f x)) (hT_pos : ∀ f, ∀ x ∈ (M.cell K).closedSet, ∀ v : Fin mU → ℝ, v ⬝ᵥ (((1 / 2
      : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f x) *ᵥ v) = 0 → v = 0) (hMortar :
      ∃ f : Fin (M.cell K).numFacets, (M.facetIntMortars K f).Nonempty ∨ (M.facetBdryMortars K
      f).Nonempty) (ψuHat : TraceProductSpace M mU) (rhsS : Module.Dual ℝ (PolyVec d (M.cellDeg K)
      mSigma)) (rhsU : Module.Dual ℝ (PolyVec d (M.cellDeg K) mU)) : ∃! ψK : PolyVec d (M.cellDeg K)
      mSigma × PolyVec d (M.cellDeg K) mU, (∀ δσK, twoFieldAdjointLocal1 M sys K (Pi.single K ψK.1)
      (Pi.single K ψK.2) ψuHat δσK = rhsS δσK) ∧ (∀ δuK, twoFieldAdjointLocal2 M sys T K (Pi.single
      K ψK.1) (Pi.single K ψK.2) ψuHat δuK = rhsU δuK) :=
  twoField_adjoint_local_of_trace_of_bilin M sys T hB hC K hT_cont (twoField_partial_local_wellPosed
    M sys T hB hC hpartial hA4b hB_inj K hT_cont hT_nn hT_pos hMortar).2.2 ψuHat rhsS rhsU
end LocalTrace

section Local
variable [Fintype IntMortar] [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar BdryMortar)
  (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets →
    EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ)
  (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)

/-- **Local adjoint well-posedness with full coercivity** (`lem:Fds_two_full_ad_localCon`). -/
theorem twoField_full_adjoint_local_wellPosed (hcoerc : IsFullyCoercive sys.toOneField) (K : Cell)
    (hT_cont : ∀ f, ContinuousOn (T K f) (M.cell K).closedSet) (hT_nn : ∀ f, ∀ x ∈ (M.cell
      K).closedSet, IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f
      x)) (hB_const : ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀) :
    let B_ad := twoFieldLocalAdjointBilin M sys T K hB hC hT_cont
    B_ad.Nondegenerate ∧ (∀ rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) mSigma × PolyVec d
      (M.cellDeg K) mU), ∃! ψ, ∀ δz, B_ad ψ δz = rhs δz) :=
  let h := twoField_full_local_wellPosed M sys T hB hC hcoerc K hT_cont hT_nn hB_const; ⟨h.1.flip,
    h.2.2⟩
/-- **Local adjoint well-posedness with partial coercivity** (`lem:Fds_two_partial_ad_localCon`). -/
theorem twoField_partial_adjoint_local_wellPosed (hpartial : IsPartiallyCoercive sys)
    (hA4b : HasConstantBAndZeroOffDiagG sys) (hB_inj : JointlyInjectiveCol (fun k ↦ sys.B k 0))
    (K : Cell) (hT_cont : ∀ f, ContinuousOn (T K f) (M.cell K).closedSet) (hT_nn : ∀ f, ∀ x ∈
      (M.cell K).closedSet, IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f)
      x + T K f x)) (hT_pos : ∀ f, ∀ x ∈ (M.cell K).closedSet, ∀ v : Fin mU → ℝ, v ⬝ᵥ (((1 / 2
      : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f x) *ᵥ v) = 0 → v = 0) (hMortar :
      ∃ f : Fin (M.cell K).numFacets, (M.facetIntMortars K f).Nonempty ∨ (M.facetBdryMortars K
      f).Nonempty) : let B_ad := twoFieldLocalAdjointBilin M sys T K hB hC hT_cont
    B_ad.Nondegenerate ∧ (∀ rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) mSigma × PolyVec d
      (M.cellDeg K) mU), ∃! ψ, ∀ δz, B_ad ψ δz = rhs δz) :=
  let h := twoField_partial_local_wellPosed M sys T hB hC hpartial hA4b hB_inj K hT_cont hT_nn
    hT_pos hMortar; ⟨h.1.flip, h.2.2⟩
end Local

private lemma twoField_adjoint_global_of_primal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hFD : FiniteDimensional ℝ V) {B : LinearMap.BilinForm ℝ V} (h : (∀ rhs : Module.Dual ℝ V, ∃!
      z, ∀ w, B z w = rhs w) ∧ (∀ rhs : Module.Dual ℝ V, ∃! ψ, ∀ δz, B.flip ψ δz = rhs δz)) :
    B.flip.Nondegenerate ∧ (∀ rhs : Module.Dual ℝ V, ∃! ψ, ∀ δz, B.flip ψ δz = rhs δz) :=
  ⟨(bilinForm_nondegenerate_of_separatingLeft fun _ hz ↦ (h.1 0).unique hz fun _ ↦
    LinearMap.BilinForm.zero_left _).flip, h.2⟩

section Global
variable [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar
    BdryMortar) (sys : TwoFieldFriedrichs d mSigma mU) (T : ∀ K : Cell, Fin (M.cell K).numFacets
    → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ) (ρ : BdryMortar → EuclideanSpace ℝ
    (Fin d) → ℝ) (hB : IsCellwiseC1On M sys.Ω sys.B) (hC : IsCellwiseC1On M sys.Ω sys.C)

/-- **Repaired global adjoint well-posedness with full coercivity and strict skeleton positivity**
(`theo:Fds_two_full_ad_globalCon`, repaired). -/
theorem twoField_full_adjoint_global_wellPosed_of_quadPos (hT_cont : ∀ K f, ContinuousOn (T K f)
      (M.cell K).closedSet) (hρ_cont : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell
      (M.bdryCell e)).closedSet) (hcoerc : IsFullyCoercive sys.toOneField) (hB_const : ∀ k : Fin d,
      ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀) (hT_nn : ∀ K f, ∀ x ∈ (M.cell
      K).closedSet, IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f
      x)) (hM1 : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e, IsQuadNonneg
      ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x + ρ e x
      • (1 : Matrix (Fin mU) (Fin mU) ℝ))) (hT_pos_int : ∀ e : IntMortar, ∀ x ∈ M.intGeom e, ∀ v :
      Fin mU → ℝ, v ⬝ᵥ (((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell (M.intLeftCell e)).normal
      (M.intLeftFacet e)) x + T (M.intLeftCell e) (M.intLeftFacet e) x) *ᵥ v) = 0 → v = 0)
    (hT_pos_bdry : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e, ∀ v : Fin mU
      → ℝ, v ⬝ᵥ (((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet
      e)) x + T (M.bdryCell e) (M.bdryFacet e) x) *ᵥ v) = 0 → v = 0) :
    let B_ad := twoFieldAdjointBilin M sys T ρ hB hC hT_cont hρ_cont
    B_ad.Nondegenerate ∧ (∀ rhs : Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU), ∃! ψ, ∀ δz,
      B_ad ψ δz = rhs δz) :=
  twoField_adjoint_global_of_primal (finiteDimensional_twoFieldPrimalSpace M mSigma mU)
    (twoField_full_global_wellPosed_of_quadPos M sys T ρ hB hC hT_cont hρ_cont hcoerc hB_const
      hT_nn hM1 hT_pos_int hT_pos_bdry)
/-- **Repaired global adjoint well-posedness with full coercivity and trace-test injectivity**
(`theo:Fds_two_full_ad_globalCon`, repaired). -/
theorem twoField_full_adjoint_global_wellPosed (hT_cont : ∀ K f, ContinuousOn (T K f) (M.cell
      K).closedSet) (hρ_cont : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell
      (M.bdryCell e)).closedSet) (hcoerc : IsFullyCoercive sys.toOneField) (hB_const : ∀ k : Fin d,
      ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀) (hT_nn : ∀ K f, ∀ x ∈ (M.cell
      K).closedSet, IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f
      x)) (hM1 : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e, IsQuadNonneg
      ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) x + ρ e x
      • (1 : Matrix (Fin mU) (Fin mU) ℝ))) (hB_inj : JointlyInjectiveCol (fun k ↦ sys.B k 0))
    (hTraceInj : ∀ uHat : TraceProductSpace M mU, (∀ e : BdryMortar, M.bdryKind e = .dirichlet →
        uHat (Sum.inr e) = 0) → (∀ K : Cell, ∀ w : Fin d → PolyVec d (M.cellDeg K) mU,
        cellFacetSumMortars M K (fun f e ↦ ∑ k : Fin d, ((M.cell K).normal f k) * M.mortarL2Inner
          (Sum.inl e) (uHat (Sum.inl e)).1 (fun x ↦ evalPolyVec (w k) x.1)) (fun f e ↦ ∑ k : Fin d,
          ((M.cell K).normal f k) * M.mortarL2Inner (Sum.inr e) (uHat (Sum.inr e)).1 (fun x ↦
          evalPolyVec (w k) x.1)) = 0) → uHat = 0) :
    let B_ad := twoFieldAdjointBilin M sys T ρ hB hC hT_cont hρ_cont
    B_ad.Nondegenerate ∧ (∀ rhs : Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU), ∃! ψ, ∀ δz,
      B_ad ψ δz = rhs δz) :=
  twoField_adjoint_global_of_primal (finiteDimensional_twoFieldPrimalSpace M mSigma mU)
    (twoField_full_global_wellPosed M sys T ρ hB hC hT_cont hρ_cont hcoerc hB_const hT_nn hM1
      hB_inj hTraceInj)
/-- **Repaired global adjoint well-posedness with partial coercivity and boundary reachability**
(`theo:Fds_two_partial_ad_globalCon`, repaired). -/
theorem twoField_partial_adjoint_global_wellPosed (hpartial : IsPartiallyCoercive sys)
    (hA4b : HasConstantBAndZeroOffDiagG sys) (hB_inj : JointlyInjectiveCol (fun k ↦ sys.B k 0))
    (hT_cont : ∀ K f, ContinuousOn (T K f) (M.cell K).closedSet) (hρ_cont : ∀ e, M.bdryKind e ≠
      .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet) (hT_nn : ∀ K f, ∀ x ∈
      (M.cell K).closedSet, IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys ((M.cell K).normal f)
      x + T K f x)) (hT_pos : ∀ K f, ∀ x ∈ (M.cell K).closedSet, ∀ v : Fin mU → ℝ, v ⬝ᵥ (((1 / 2
      : ℝ) • twoFieldNormalC sys ((M.cell K).normal f) x + T K f x) *ᵥ v) = 0 → v = 0) (hM1 : ∀ e :
      BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e, IsQuadNonneg ((1 / 2 : ℝ) •
      twoFieldNormalC sys (M.mortarNormal (Sum.inr e)) x + ρ e x • (1 : Matrix (Fin mU) (Fin mU)
      ℝ))) (hconn : M.IsConnectedToBdry {e : BdryMortar | M.bdryKind e = .dirichlet ∨ ∀ x ∈
      M.bdryGeom e, ∀ v : Fin mU → ℝ, v ⬝ᵥ (((1 / 2 : ℝ) • twoFieldNormalC sys (M.mortarNormal
      (Sum.inr e)) x + ρ e x • (1 : Matrix (Fin mU) (Fin mU) ℝ)) *ᵥ v) = 0 → v = 0}) :
    let B_ad := twoFieldAdjointBilin M sys T ρ hB hC hT_cont hρ_cont
    B_ad.Nondegenerate ∧ (∀ rhs : Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU), ∃! ψ, ∀ δz,
      B_ad ψ δz = rhs δz) :=
  twoField_adjoint_global_of_primal (finiteDimensional_twoFieldPrimalSpace M mSigma mU)
    (twoField_partial_global_wellPosed M sys T ρ hB hC hpartial hA4b hB_inj hT_cont hρ_cont hT_nn
      hT_pos hM1 hconn)
end Global
end AdjointWellPosedness
end Papers.arxiv_2304_03690
end
