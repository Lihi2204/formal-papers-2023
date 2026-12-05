module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Trevyn Larson, Sarah Jones,
   Ray W. Simmonds, András Gyenis, Andrew Lucas, "Symplectic geometry and circuit quantization",
   arXiv:2304.08531 (v1), https://arxiv.org/abs/2304.08531, DOI:
   https://doi.org/10.1103/PRXQuantum.5.020309. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08531.CanonicalReduction
public import Papers.arxiv_2304_08531.SymplecticMechanics
public import PaperLib.Geometry.Symplectic.Cohomology
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
public import TauCeti.Geometry.Manifold.DifferentialForm.Torus
public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether
public import TauCeti.Geometry.Symplectic.LinearReduction
public import TauCeti.Geometry.Symplectic.Manifold.Quotient
public import TauCeti.Geometry.Symplectic.Manifold.Surface

/-!
# Symplectic Reduction, Periodic Flux Identification, and Island Noether Charges

This module formalizes Observations 11 and 12 (`\label{cor:sym}` / `\label{cor111}` and
`\label{obs:quotient}`), Section 2.4 (`\label{sec:symplectic_geometry}`), Section 3
(`\label{sec:qm}`), and Theorem 13 (`\label{thm220}`, Eqs. (A34)–(A38)) of Andrew Osborne, Trevyn
Larson, Sarah Jones, Ray W. Simmonds, András Gyenis, and Andrew Lucas, *"Symplectic geometry and
circuit quantization"* (`arXiv:2304.08531v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.08531».CircuitPhaseSpace`,
  `Papers.«arxiv-2304.08531».circuitPresymplecticBilin`,
  `Papers.«arxiv-2304.08531».mem_ker_circuitPresymplecticBilin_iff`,
  `Papers.«arxiv-2304.08531».circuitQuotientSymplecticForm`: presymplectic bilinear form
  $\omega((\phi_1, q_1), (\phi_2, q_2)) =
    q_2^{\mathrm{T}} \Omega \phi_1 - q_1^{\mathrm{T}} \Omega \phi_2$
  on $M = \mathbb{R}^{|\mathcal{V}|} \times \mathbb{R}^{|\mathcal{C}|}$, characterization of its
  radical $\ker(\Omega) \times \ker(\Omega^{\mathrm{T}})$, and linear symplectic reduction
  $M / \ker \omega$.
* `Papers.«arxiv-2304.08531».forestEmbedding`, `Papers.«arxiv-2304.08531».forestSubspace`,
  `Papers.«arxiv-2304.08531».finrank_forestSubspace`,
  `Papers.«arxiv-2304.08531».forestSubspace_isCompl_ker`,
  `Papers.«arxiv-2304.08531».forestSubspaceSymplecticForm`,
  `Papers.«arxiv-2304.08531».forestSubspaceEquiv`,
  `Papers.«arxiv-2304.08531».isSymplectomorphism_forestSubspaceEquiv`: embedded spanning-forest
  symplectic subspace $\bar{M} \subset M$ of dimension $2(|\mathcal{V}| - |\Gamma_I|)$ complementary
  to $\ker \omega$, symplectomorphic to $(T^*\mathbb{R}^{|\mathcal{T}|}, \omega_0)$.
* `Papers.«arxiv-2304.08531».circuitSmoothTwoForm`,
  `Papers.«arxiv-2304.08531».isClosed_circuitSmoothTwoForm`,
  `Papers.«arxiv-2304.08531».forestCanonicalTwoForm`,
  `Papers.«arxiv-2304.08531».isSymplectic_forestCanonicalTwoForm`,
  `Papers.«arxiv-2304.08531».mpullback_forestEmbedding_circuitSmoothTwoForm`: closed presymplectic
  two-form $\sum_{e,v} \Omega_{ev}\,\mathrm{d}q_e \wedge \mathrm{d}\phi_v$ on $M$ and its pullback
  to $\sum_{f \in \mathcal{T}} \mathrm{d}Q_f \wedge \mathrm{d}\phi_f$ on $\bar{M}$.
* `Papers.«arxiv-2304.08531».periodicFluxShift`,
  `Papers.«arxiv-2304.08531».periodicFluxMulAction`,
  `Papers.«arxiv-2304.08531».PeriodicFluxQuotient`,
  `Papers.«arxiv-2304.08531».periodicFluxQuotientTwoForm`,
  `Papers.«arxiv-2304.08531».isSymplectic_periodicFluxQuotientTwoForm`,
  `Papers.«arxiv-2304.08531».mpullback_quotientMk_periodicFluxQuotientTwoForm`: free, properly
  discontinuous lattice translation action of $\mathbb{Z}^S$ by $\phi_0 > 0$ on selected
  spanning-forest flux modes, quotient manifold construction, and symplectic descent.
* `Papers.«arxiv-2304.08531».torusAreaForm`,
  `Papers.«arxiv-2304.08531».isSymplectic_torusAreaForm`,
  `Papers.«arxiv-2304.08531».torusAreaForm_notMem_exactForms`,
  `Papers.«arxiv-2304.08531».notMem_exactForms_of_isSymplectic_torus`: non-exactness of the
  symplectic area form on $S^1 \times S^1$ and of every symplectic two-form on compact
  even-dimensional tori $T^{2m}$.
* `Circuit.card_capShuntedIslands_eq_componentCount`,
  `Circuit.inductive_edge_endpoints_mem_capShuntedIsland`,
  `Papers.«arxiv-2304.08531».totalCircuitEnergy_add_smul_islandIndicatorReal`,
  `Papers.«arxiv-2304.08531».circuitLagrangian_add_smul_islandIndicatorReal`,
  `Papers.«arxiv-2304.08531».islandNoetherCharge`,
  `Papers.«arxiv-2304.08531».hasDerivAt_islandNoetherCharge_of_eulerLagrange`,
  `Papers.«arxiv-2304.08531».islandNoetherCharge_const_of_eulerLagrange`,
  `Papers.«arxiv-2304.08531».sum_islandNoetherCharge_eq_zero`,
  `Papers.«arxiv-2304.08531».islandNoetherChargeLinear`,
  `Papers.«arxiv-2304.08531».linearIndependent_islandNoetherCharge_subtype`,
  `Papers.«arxiv-2304.08531».finrank_span_islandNoetherChargeLinear`: shift invariance under
  capacitively shunted island indicators, conserved island Noether charges $Q_J$, vanishing
  total sum $\sum_{J \in \Gamma_C} Q_J = 0$, and exact independence count $|\Gamma_C| - 1$.

## Source correspondence

* Appendix A.2, Observation 11 (`\label{cor:sym}` / `\label{cor111}`), Eqs. (A31)–(A33):
  `CircuitPhaseSpace`, `circuitPresymplecticBilin`, `mem_ker_circuitPresymplecticBilin_iff`,
  `circuitQuotientSymplecticForm`, `forestEmbedding`, `forestSubspace`, `finrank_forestSubspace`,
  `forestSubspace_isCompl_ker`, `forestSubspaceSymplecticForm`,
  `isSymplectomorphism_forestSubspaceEquiv`, `circuitSmoothTwoForm`, `forestCanonicalTwoForm`,
  `isSymplectic_forestCanonicalTwoForm`, `mpullback_forestEmbedding_circuitSmoothTwoForm`.
* Appendix A.2, Observation 12 (`\label{obs:quotient}`) & Section 3 (`\label{sec:qm}`):
  `periodicFluxShift`, `periodicFluxMulAction`, `PeriodicFluxQuotient`,
  `periodicFluxQuotientTwoForm`, `isSymplectic_periodicFluxQuotientTwoForm`,
  `mpullback_quotientMk_periodicFluxQuotientTwoForm`, `torusAreaForm`,
  `isSymplectic_torusAreaForm`, `torusAreaForm_notMem_exactForms`,
  `notMem_exactForms_of_isSymplectic_torus`.
* Appendix A.2, Theorem 13 (`\label{thm220}`), Eqs. (A34)–(A38), & Section 2.4
  (`\label{sec:symplectic_geometry}`): `Circuit.card_capShuntedIslands_eq_componentCount`,
  `Circuit.inductive_edge_endpoints_mem_capShuntedIsland`,
  `totalCircuitEnergy_add_smul_islandIndicatorReal`,
  `circuitLagrangian_add_smul_islandIndicatorReal`, `islandNoetherCharge`,
  `hasDerivAt_islandNoetherCharge_of_eulerLagrange`, `islandNoetherCharge_const_of_eulerLagrange`,
  `sum_islandNoetherCharge_eq_zero`, `islandNoetherChargeLinear`,
  `linearIndependent_islandNoetherCharge_subtype`, `finrank_span_islandNoetherChargeLinear`.
-/

public section

noncomputable section

open Set Function Matrix
open scoped Graph Manifold ContDiff

namespace Papers.arxiv_2304_08531

/-! ### Presymplectic Circuit Phase Space and Spanning-Forest Reduction -/

section PresymplecticReduction

variable {α β : Type*}

/-- Full circuit phase space `ℝ^{|V|} × ℝ^{|C|}` parametrized by node fluxes and capacitive branch
charges. -/
abbrev CircuitPhaseSpace (C : Circuit α β) : Type _ :=
  (V(C.capSubgraph) → ℝ) × (E(C.capSubgraph) → ℝ)

theorem circuitPhaseSpace_def (C : Circuit α β) :
    CircuitPhaseSpace C = ((V(C.capSubgraph) → ℝ) × (E(C.capSubgraph) → ℝ)) :=
  rfl

/-- Canonical Darboux symplectic form on the spanning-forest coordinate space
`(E(F) → ℝ) × (E(F) → ℝ)`. -/
@[expose] def forestDarbouxSymplecticForm {F : Graph α β} [Fintype E(F)] [DecidableEq β] :
    TauCeti.SymplecticForm ((E(F) → ℝ) × (E(F) → ℝ)) :=
  @noncanonicalSymplecticForm E(F) _ _ 1 invertibleOne

@[simp]
theorem forestDarbouxSymplecticForm_apply {F : Graph α β} [Fintype E(F)] [DecidableEq β]
    (u v : (E(F) → ℝ) × (E(F) → ℝ)) :
    forestDarbouxSymplecticForm u v = v.2 ⬝ᵥ u.1 - u.2 ⬝ᵥ v.1 := by
  change (@noncanonicalSymplecticForm E(F) _ _ 1 invertibleOne) u v = _
  rw [noncanonicalSymplecticForm_apply, Matrix.one_mulVec, Matrix.one_mulVec]

/-- Presymplectic bilinear form `ω((φ₁, q₁), (φ₂, q₂)) = q₂ ⬝ᵥ (Ω *ᵥ φ₁) - q₁ ⬝ᵥ (Ω *ᵥ φ₂)` on
`CircuitPhaseSpace C`. -/
@[expose] def circuitPresymplecticBilin (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] :
    LinearMap.BilinForm ℝ (CircuitPhaseSpace C) :=
  LinearMap.mk₂ ℝ
    (fun u v : CircuitPhaseSpace C ↦
      v.2 ⬝ᵥ (C.capIncidenceMatrix ℝ *ᵥ u.1) - u.2 ⬝ᵥ (C.capIncidenceMatrix ℝ *ᵥ v.1))
    (fun u₁ u₂ v ↦ by simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring)
    (fun c u v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring)
    (fun u v₁ v₂ ↦ by simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring)
    (fun c u v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring)

theorem circuitPresymplecticBilin_def (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] :
    circuitPresymplecticBilin C =
      LinearMap.mk₂ ℝ
        (fun u v : CircuitPhaseSpace C ↦
          v.2 ⬝ᵥ (C.capIncidenceMatrix ℝ *ᵥ u.1) - u.2 ⬝ᵥ (C.capIncidenceMatrix ℝ *ᵥ v.1))
        (fun u₁ u₂ v ↦ by simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring)
        (fun c u v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring)
        (fun u v₁ v₂ ↦ by simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring)
        (fun c u v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring) :=
  rfl

@[simp, grind =]
theorem circuitPresymplecticBilin_apply (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] (u v : CircuitPhaseSpace C) :
    circuitPresymplecticBilin C u v =
      v.2 ⬝ᵥ (C.capIncidenceMatrix ℝ *ᵥ u.1) - u.2 ⬝ᵥ (C.capIncidenceMatrix ℝ *ᵥ v.1) :=
  rfl

/-- Alternating property of `circuitPresymplecticBilin C`. -/
theorem isAlt_circuitPresymplecticBilin (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] :
    (circuitPresymplecticBilin C).IsAlt :=
  fun u ↦ by simp

/-- Characterization of the radical of `circuitPresymplecticBilin C` as `ker(Ω) × ker(Ωᵀ)`. -/
theorem mem_ker_circuitPresymplecticBilin_iff (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)]
    (δφ : V(C.capSubgraph) → ℝ) (δq : E(C.capSubgraph) → ℝ) :
    (δφ, δq) ∈ LinearMap.ker (circuitPresymplecticBilin C) ↔
      C.capIncidenceMatrix ℝ *ᵥ δφ = 0 ∧ (C.capIncidenceMatrix ℝ)ᵀ *ᵥ δq = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h1 : (C.capIncidenceMatrix ℝ *ᵥ δφ) ⬝ᵥ (C.capIncidenceMatrix ℝ *ᵥ δφ) = 0 := by
      have hv := LinearMap.congr_fun h (0, C.capIncidenceMatrix ℝ *ᵥ δφ)
      simpa using hv
    have h2 : ((C.capIncidenceMatrix ℝ)ᵀ *ᵥ δq) ⬝ᵥ ((C.capIncidenceMatrix ℝ)ᵀ *ᵥ δq) = 0 := by
      have hv := LinearMap.congr_fun h (-((C.capIncidenceMatrix ℝ)ᵀ *ᵥ δq), 0)
      simp only [circuitPresymplecticBilin_apply, zero_dotProduct, Matrix.mulVec_neg,
        dotProduct_neg, zero_sub, neg_neg, LinearMap.zero_apply] at hv
      rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hv
    exact ⟨dotProduct_self_eq_zero.mp h1, dotProduct_self_eq_zero.mp h2⟩
  · rintro ⟨hφ, hq⟩
    refine LinearMap.ext fun ⟨φ₂, q₂⟩ ↦ ?_
    simp only [circuitPresymplecticBilin_apply, hφ, dotProduct_zero, zero_sub,
      LinearMap.zero_apply, neg_eq_zero]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hq, zero_dotProduct]

/-- Linear symplectic reduction of `circuitPresymplecticBilin C` on the quotient of
`CircuitPhaseSpace C` by its radical. -/
@[expose] def circuitQuotientSymplecticForm (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] :
    TauCeti.SymplecticForm
      (CircuitPhaseSpace C ⧸ LinearMap.ker (circuitPresymplecticBilin C)) :=
  (isAlt_circuitPresymplecticBilin C).symplecticFormQuotKer

theorem circuitQuotientSymplecticForm_def (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] :
    circuitQuotientSymplecticForm C = (isAlt_circuitPresymplecticBilin C).symplecticFormQuotKer :=
  rfl

@[simp]
theorem circuitQuotientSymplecticForm_mk (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] (u v : CircuitPhaseSpace C) :
    circuitQuotientSymplecticForm C (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      circuitPresymplecticBilin C u v := by
  rw [circuitQuotientSymplecticForm_def]
  exact (isAlt_circuitPresymplecticBilin C).symplecticFormQuotKer_mk u v

/-- Canonical linear embedding `(E(F) → ℝ) × (E(F) → ℝ) →ₗ[ℝ] CircuitPhaseSpace C` associated with
a spanning forest `F` of `C.capSubgraph`. -/
@[expose] def forestEmbedding (C : Circuit α β) [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    (E(F) → ℝ) × (E(F) → ℝ) →ₗ[ℝ] CircuitPhaseSpace C where
  toFun z := (liftForestFlux C hF z.1, @extendForestCharge α β C F (Classical.decPred _) hF z.2)
  map_add' z₁ z₂ := by
    ext v
    · change (∑ f : E(F), (walkChain (C.capOrientation.restrict hF.le)
          (forestRootPath ⟨v.1, hF.vertexSet_eq.symm ▸ v.2⟩) f : ℝ) * (z₁.1 f + z₂.1 f)) =
        (∑ f : E(F), (walkChain (C.capOrientation.restrict hF.le)
          (forestRootPath ⟨v.1, hF.vertexSet_eq.symm ▸ v.2⟩) f : ℝ) * z₁.1 f) +
        (∑ f : E(F), (walkChain (C.capOrientation.restrict hF.le)
          (forestRootPath ⟨v.1, hF.vertexSet_eq.symm ▸ v.2⟩) f : ℝ) * z₂.1 f)
      simp only [mul_add, Finset.sum_add_distrib]
    · change (@dite ℝ (v.1 ∈ E(F)) (Classical.propDecidable _)
          (fun h ↦ (z₁.2 + z₂.2) ⟨v.1, h⟩) (fun _ ↦ 0)) =
        (@dite ℝ (v.1 ∈ E(F)) (Classical.propDecidable _)
          (fun h ↦ z₁.2 ⟨v.1, h⟩) (fun _ ↦ 0)) +
        (@dite ℝ (v.1 ∈ E(F)) (Classical.propDecidable _)
          (fun h ↦ z₂.2 ⟨v.1, h⟩) (fun _ ↦ 0))
      split_ifs <;> simp
  map_smul' c z := by
    ext v
    · change (∑ f : E(F), (walkChain (C.capOrientation.restrict hF.le)
          (forestRootPath ⟨v.1, hF.vertexSet_eq.symm ▸ v.2⟩) f : ℝ) * (c * z.1 f)) =
        c * (∑ f : E(F), (walkChain (C.capOrientation.restrict hF.le)
          (forestRootPath ⟨v.1, hF.vertexSet_eq.symm ▸ v.2⟩) f : ℝ) * z.1 f)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ by ring
    · change (@dite ℝ (v.1 ∈ E(F)) (Classical.propDecidable _)
          (fun h ↦ (c • z.2) ⟨v.1, h⟩) (fun _ ↦ 0)) =
        c • (@dite ℝ (v.1 ∈ E(F)) (Classical.propDecidable _)
          (fun h ↦ z.2 ⟨v.1, h⟩) (fun _ ↦ 0))
      split_ifs <;> simp

theorem forestEmbedding_apply_pair (C : Circuit α β) [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (Φ Q : E(F) → ℝ) :
    forestEmbedding C hF (Φ, Q) =
      (liftForestFlux C hF Φ, @extendForestCharge α β C F (Classical.decPred _) hF Q) :=
  rfl

theorem forestEmbedding_apply (C : Circuit α β) [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] [DecidablePred (· ∈ E(F))]
    (hF : F.IsSpanningForest C.capSubgraph) (Φ Q : E(F) → ℝ) :
    forestEmbedding C hF (Φ, Q) = (liftForestFlux C hF Φ, extendForestCharge C hF Q) := by
  ext e
  · rfl
  · change (@dite ℝ (e.1 ∈ E(F)) (Classical.propDecidable _)
        (fun h ↦ Q ⟨e.1, h⟩) (fun _ ↦ 0)) =
      (if h : e.1 ∈ E(F) then Q ⟨e.1, h⟩ else 0)
    split_ifs <;> rfl

/-- Injectivity of `forestEmbedding C hF`. -/
theorem injective_forestEmbedding (C : Circuit α β)
    [Finite V(C.graph)] [Finite E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    Function.Injective (forestEmbedding C hF) := by
  have _ : Fintype E(C.graph) := Fintype.ofFinite E(C.graph)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨Φ, Q⟩ hmem
  rw [LinearMap.mem_ker] at hmem
  have h1 : liftForestFlux C hF Φ = 0 := congrArg Prod.fst hmem
  have h2 : @extendForestCharge α β C F (Classical.decPred _) hF Q = 0 :=
    congrArg Prod.snd hmem
  have hΦ : Φ = 0 := by
    rw [← forestFluxes_liftForestFlux C hF Φ, h1]
    ext f
    simp [forestFluxes_apply]
  have hQ : Q = 0 := by
    rw [← @forestCharges_extendForestCharge α β C _ _ F (Classical.decPred _) hF Q, h2]
    ext f
    simp [forestCharges_apply]
  exact Prod.ext hΦ hQ

/-- Pulling back `circuitPresymplecticBilin C` along `forestEmbedding C hF` yields the canonical
Darboux symplectic form on `(E(F) → ℝ) × (E(F) → ℝ)`. -/
theorem circuitPresymplecticBilin_forestEmbedding (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (z₁ z₂ : (E(F) → ℝ) × (E(F) → ℝ)) :
    circuitPresymplecticBilin C (forestEmbedding C hF z₁) (forestEmbedding C hF z₂) =
      forestDarbouxSymplecticForm z₁ z₂ := by
  rw [circuitPresymplecticBilin_apply, forestDarbouxSymplecticForm_apply]
  dsimp [forestEmbedding]
  rw [dotProduct_capIncidenceMatrix_mulVec_eq_forest C hF,
    dotProduct_capIncidenceMatrix_mulVec_eq_forest C hF,
    @forestCharges_extendForestCharge α β C _ _ F (Classical.decPred _) hF,
    @forestCharges_extendForestCharge α β C _ _ F (Classical.decPred _) hF,
    forestFluxes_liftForestFlux C hF, forestFluxes_liftForestFlux C hF]

/-- The embedded spanning-forest symplectic subspace `M̄ = range (forestEmbedding C hF)` inside
`CircuitPhaseSpace C`. -/
@[expose] def forestSubspace (C : Circuit α β) [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    Submodule ℝ (CircuitPhaseSpace C) :=
  LinearMap.range (forestEmbedding C hF)

theorem forestSubspace_def (C : Circuit α β) [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    forestSubspace C hF = LinearMap.range (forestEmbedding C hF) :=
  rfl

theorem mem_forestSubspace_iff (C : Circuit α β) [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (u : CircuitPhaseSpace C) :
    u ∈ forestSubspace C hF ↔ ∃ z : (E(F) → ℝ) × (E(F) → ℝ), forestEmbedding C hF z = u :=
  Iff.rfl

/-- Linear equivalence identifying `forestSubspace C hF` with the spanning-forest coordinate space
`(E(F) → ℝ) × (E(F) → ℝ)`. -/
@[expose] def forestSubspaceEquiv (C : Circuit α β)
    [Finite V(C.graph)] [Finite E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    forestSubspace C hF ≃ₗ[ℝ] (E(F) → ℝ) × (E(F) → ℝ) :=
  (LinearEquiv.ofInjective (forestEmbedding C hF) (injective_forestEmbedding C hF)).symm

@[simp]
theorem forestSubspaceEquiv_symm_apply (C : Circuit α β)
    [Finite V(C.graph)] [Finite E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (z : (E(F) → ℝ) × (E(F) → ℝ)) :
    (forestSubspaceEquiv C hF).symm z =
      ⟨forestEmbedding C hF z, LinearMap.mem_range_self (forestEmbedding C hF) z⟩ :=
  rfl

@[simp]
theorem forestSubspaceEquiv_apply_mk (C : Circuit α β)
    [Finite V(C.graph)] [Finite E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (z : (E(F) → ℝ) × (E(F) → ℝ)) :
    forestSubspaceEquiv C hF
        ⟨forestEmbedding C hF z, LinearMap.mem_range_self (forestEmbedding C hF) z⟩ = z :=
  (forestSubspaceEquiv C hF).apply_symm_apply z

/-- Dimension of the reduced spanning-forest subspace `M̄`: `2 * (|V| - |Γ_I|)`. -/
theorem finrank_forestSubspace (C : Circuit α β)
    [Fintype V(C.graph)] [Finite E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    Module.finrank ℝ (forestSubspace C hF) =
      2 * (Fintype.card V(C.graph) - Fintype.card C.indShuntedIslands) := by
  rw [(forestSubspaceEquiv C hF).finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, card_edgeSet_spanningForest_capSubgraph C hF]
  omega

/-- Direct-sum splitting
`CircuitPhaseSpace C = forestSubspace C hF ⊕ ker(circuitPresymplecticBilin C)`. -/
theorem forestSubspace_isCompl_ker (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    IsCompl (forestSubspace C hF) (LinearMap.ker (circuitPresymplecticBilin C)) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨⟨Φ, Q⟩, rfl⟩ hker
    rw [mem_ker_circuitPresymplecticBilin_iff] at hker
    dsimp [forestEmbedding] at hker
    have hΦ : Φ = 0 := by
      rw [← forestFluxes_liftForestFlux C hF Φ, (forestFluxes_eq_zero_iff C hF _).mpr hker.1]
    have hQ : Q = 0 := by
      rw [← @forestCharges_extendForestCharge α β C _ _ F (Classical.decPred _) hF Q,
        (forestCharges_eq_zero_iff C hF _).mpr hker.2]
    rw [hΦ, hQ]
    exact (forestEmbedding C hF).map_zero
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    rintro ⟨φ, q⟩
    let Φ := forestFluxes C hF φ
    let Q := forestCharges C hF q
    refine ⟨forestEmbedding C hF (Φ, Q), (φ, q) - forestEmbedding C hF (Φ, Q),
      LinearMap.mem_range_self _ (Φ, Q), ?_, add_sub_cancel _ _⟩
    rw [mem_ker_circuitPresymplecticBilin_iff]
    dsimp [forestEmbedding]
    refine ⟨(forestFluxes_eq_zero_iff C hF _).mp ?_,
      (forestCharges_eq_zero_iff C hF _).mp ?_⟩
    · have hsub : forestFluxes C hF (φ - liftForestFlux C hF Φ) =
          forestFluxes C hF φ - forestFluxes C hF (liftForestFlux C hF Φ) := by
        ext f
        simp only [forestFluxes_apply, Pi.sub_apply]
        ring
      rw [hsub, forestFluxes_liftForestFlux C hF Φ, sub_self]
    · have hsub : forestCharges C hF (q - @extendForestCharge α β C F (Classical.decPred _) hF Q) =
          forestCharges C hF q -
            forestCharges C hF (@extendForestCharge α β C F (Classical.decPred _) hF Q) := by
        ext f
        simp only [forestCharges_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hsub, @forestCharges_extendForestCharge α β C _ _ F (Classical.decPred _) hF Q,
        sub_self]

/-- Induced symplectic form on `forestSubspace C hF` obtained by restricting
`circuitPresymplecticBilin C`. -/
@[expose] def forestSubspaceSymplecticForm (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    TauCeti.SymplecticForm (forestSubspace C hF) where
  toBilinForm := (circuitPresymplecticBilin C).restrict (forestSubspace C hF)
  isAlt u := isAlt_circuitPresymplecticBilin C u.1
  nondegenerate := by
    have halt : ((circuitPresymplecticBilin C).restrict (forestSubspace C hF)).IsAlt :=
      fun u ↦ isAlt_circuitPresymplecticBilin C u.1
    refine (LinearMap.IsAlt.isRefl halt).nondegenerate_iff_separatingLeft.mpr ?_
    intro u hu
    apply (forestSubspaceEquiv C hF).injective
    rw [map_zero]
    refine (forestDarbouxSymplecticForm (F := F)).separatingLeft _ fun w ↦ ?_
    have hw := hu ((forestSubspaceEquiv C hF).symm w)
    have hu_eq : u = (forestSubspaceEquiv C hF).symm (forestSubspaceEquiv C hF u) :=
      ((forestSubspaceEquiv C hF).symm_apply_apply u).symm
    change circuitPresymplecticBilin C u.1 ((forestSubspaceEquiv C hF).symm w).1 = 0 at hw
    rw [hu_eq, forestSubspaceEquiv_symm_apply, forestSubspaceEquiv_symm_apply,
      circuitPresymplecticBilin_forestEmbedding C hF] at hw
    exact hw

@[simp]
theorem forestSubspaceSymplecticForm_apply (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (u v : forestSubspace C hF) :
    forestSubspaceSymplecticForm C hF u v = circuitPresymplecticBilin C u.1 v.1 :=
  rfl

/-- `forestSubspaceEquiv C hF` is a linear symplectomorphism from `forestSubspace C hF` onto
`(E(F) → ℝ) × (E(F) → ℝ)` equipped with the canonical Darboux symplectic form. -/
theorem isSymplectomorphism_forestSubspaceEquiv (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    (forestSubspaceSymplecticForm C hF).IsSymplectomorphism
      (forestDarbouxSymplecticForm (F := F)) (forestSubspaceEquiv C hF) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u v
  have hu : u = (forestSubspaceEquiv C hF).symm (forestSubspaceEquiv C hF u) :=
    ((forestSubspaceEquiv C hF).symm_apply_apply u).symm
  have hv : v = (forestSubspaceEquiv C hF).symm (forestSubspaceEquiv C hF v) :=
    ((forestSubspaceEquiv C hF).symm_apply_apply v).symm
  conv_rhs => rw [hu, hv]
  rw [forestSubspaceSymplecticForm_apply, forestSubspaceEquiv_symm_apply,
    forestSubspaceEquiv_symm_apply, circuitPresymplecticBilin_forestEmbedding C hF]

/-- Canonical linear equivalence between `forestSubspace C hF` and the reduced quotient space
`CircuitPhaseSpace C ⧸ ker(circuitPresymplecticBilin C)`. -/
@[expose] def forestSubspaceQuotientEquiv (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    forestSubspace C hF ≃ₗ[ℝ]
      (CircuitPhaseSpace C ⧸ LinearMap.ker (circuitPresymplecticBilin C)) :=
  ((LinearMap.ker (circuitPresymplecticBilin C)).quotientEquivOfIsCompl
    (forestSubspace C hF) (forestSubspace_isCompl_ker C hF).symm).symm

@[simp]
theorem forestSubspaceQuotientEquiv_apply (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (u : forestSubspace C hF) :
    forestSubspaceQuotientEquiv C hF u = Submodule.Quotient.mk u.1 := by
  let e := (LinearMap.ker (circuitPresymplecticBilin C)).quotientEquivOfIsCompl
    (forestSubspace C hF) (forestSubspace_isCompl_ker C hF).symm
  apply e.injective
  change e (e.symm u) = e (Submodule.Quotient.mk u.1)
  rw [e.apply_symm_apply]
  exact (Submodule.quotientEquivOfIsCompl_apply_mk_right
    (forestSubspace_isCompl_ker C hF).symm u).symm

/-- The canonical identification of `forestSubspace C hF` with the quotient symplectic space is a
linear symplectomorphism. -/
theorem isSymplectomorphism_forestSubspaceQuotientEquiv (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    (forestSubspaceSymplecticForm C hF).IsSymplectomorphism
      (circuitQuotientSymplecticForm C) (forestSubspaceQuotientEquiv C hF) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u v
  rw [forestSubspaceQuotientEquiv_apply, forestSubspaceQuotientEquiv_apply,
    circuitQuotientSymplecticForm_mk, forestSubspaceSymplecticForm_apply]

/-- Constant presymplectic smooth two-form `∑_{e,v} Ω_{ev} dq_e ∧ dφ_v` on `CircuitPhaseSpace C`. -/
@[expose] def circuitSmoothTwoForm (C : Circuit α β) [Fintype V(C.graph)] [Fintype E(C.graph)] :
    TauCeti.SmoothTwoForm 𝓘(ℝ, CircuitPhaseSpace C) (CircuitPhaseSpace C) :=
  TauCeti.SmoothTwoForm.const (circuitPresymplecticBilin C).toContinuousBilinearMap

theorem circuitSmoothTwoForm_def (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] :
    circuitSmoothTwoForm C =
      TauCeti.SmoothTwoForm.const (circuitPresymplecticBilin C).toContinuousBilinearMap :=
  rfl

theorem circuitSmoothTwoForm_apply (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] (x u v : CircuitPhaseSpace C) :
    TauCeti.SmoothBundleForm.eval₂ (circuitSmoothTwoForm C) x u v =
      circuitPresymplecticBilin C u v := by
  rw [circuitSmoothTwoForm_def]
  exact TauCeti.SmoothTwoForm.const_apply _ (fun w ↦ isAlt_circuitPresymplecticBilin C w) x u v

/-- Closedness of the presymplectic smooth two-form `circuitSmoothTwoForm C`. -/
theorem isClosed_circuitSmoothTwoForm (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] :
    (circuitSmoothTwoForm C).IsClosed :=
  TauCeti.SmoothTwoForm.isClosed_const _

/-- Canonical Darboux smooth symplectic two-form `∑_{f ∈ E(F)} dQ_f ∧ dφ_f` on the spanning-forest
coordinate space `(E(F) → ℝ) × (E(F) → ℝ)`. -/
@[expose] def forestCanonicalTwoForm (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) ((E(F) → ℝ) × (E(F) → ℝ)) :=
  ((forestSubspaceSymplecticForm C hF).transport (forestSubspaceEquiv C hF)).constSmooth

theorem forestCanonicalTwoForm_def (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    forestCanonicalTwoForm C hF =
      ((forestSubspaceSymplecticForm C hF).transport (forestSubspaceEquiv C hF)).constSmooth :=
  rfl

@[simp]
theorem forestCanonicalTwoForm_eq_constSmooth (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    forestCanonicalTwoForm C hF = (forestDarbouxSymplecticForm (F := F)).constSmooth := by
  rw [forestCanonicalTwoForm_def,
    TauCeti.SymplecticForm.isSymplectomorphism_iff_transport_eq.mp
      (isSymplectomorphism_forestSubspaceEquiv C hF)]

/-- `forestCanonicalTwoForm C hF` is a symplectic form on `(E(F) → ℝ) × (E(F) → ℝ)`. -/
theorem isSymplectic_forestCanonicalTwoForm (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    (forestCanonicalTwoForm C hF).IsSymplectic :=
  ((forestSubspaceSymplecticForm C hF).transport
    (forestSubspaceEquiv C hF)).isSymplectic_constSmooth

/-- Pulling back `circuitSmoothTwoForm C` along `forestEmbedding C hF` recovers
`forestCanonicalTwoForm C hF`. -/
theorem mpullback_forestEmbedding_circuitSmoothTwoForm (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph) :
    TauCeti.SmoothForm.mpullback (forestEmbedding C hF)
        (forestEmbedding C hF).toContinuousLinearMap.contMDiff (circuitSmoothTwoForm C) =
      forestCanonicalTwoForm C hF := by
  rw [forestCanonicalTwoForm_eq_constSmooth, TauCeti.SmoothBundleForm.ext_eval₂_iff]
  intro z v w
  let T : ((E(F) → ℝ) × (E(F) → ℝ)) →L[ℝ] CircuitPhaseSpace C :=
    (forestEmbedding C hF).toContinuousLinearMap
  have hmf : mfderiv 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) 𝓘(ℝ, CircuitPhaseSpace C)
      (forestEmbedding C hF) z = T :=
    T.hasFDerivAt.hasMFDerivAt.mfderiv
  let v₀ : (E(F) → ℝ) × (E(F) → ℝ) := NormedSpace.fromTangentSpace z v
  let w₀ : (E(F) → ℝ) × (E(F) → ℝ) := NormedSpace.fromTangentSpace z w
  let v' : TangentSpace 𝓘(ℝ, CircuitPhaseSpace C) (forestEmbedding C hF z) :=
    forestEmbedding C hF v₀
  let w' : TangentSpace 𝓘(ℝ, CircuitPhaseSpace C) (forestEmbedding C hF z) :=
    forestEmbedding C hF w₀
  have hmf_v : mfderiv 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) 𝓘(ℝ, CircuitPhaseSpace C)
      (forestEmbedding C hF) z v = v' := by
    rw [hmf]; rfl
  have hmf_w : mfderiv 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) 𝓘(ℝ, CircuitPhaseSpace C)
      (forestEmbedding C hF) z w = w' := by
    rw [hmf]; rfl
  refine (TauCeti.SmoothForm.eval₂_mpullback (forestEmbedding C hF)
    (forestEmbedding C hF).toContinuousLinearMap.contMDiff (circuitSmoothTwoForm C) z v w).trans ?_
  rw [hmf_v, hmf_w]
  exact (circuitSmoothTwoForm_apply C _ (forestEmbedding C hF v₀) (forestEmbedding C hF w₀)).trans
    ((circuitPresymplecticBilin_forestEmbedding C hF v₀ w₀).trans
      (TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply _ z v w).symm)

end PresymplecticReduction

/-! ### Periodic Flux Identification and Compact Torus Non-Exactness -/

section PeriodicFluxIdentification

variable {α β : Type*}

/-- Discrete lattice translation of spanning-forest fluxes by integer multiples of `φ₀` on a
subset `S : Set E(F)` of periodic flux modes, leaving conjugate charges unchanged. -/
@[expose] def periodicFluxShift (φ₀ : ℝ) {F : Graph α β} (S : Set E(F))
    (g : Multiplicative (S → ℤ)) (z : (E(F) → ℝ) × (E(F) → ℝ)) :
    (E(F) → ℝ) × (E(F) → ℝ) :=
  (fun f : E(F) ↦
    z.1 f + @dite ℝ (f ∈ S) (Classical.propDecidable _) (fun hf ↦ (g.toAdd ⟨f, hf⟩ : ℝ) * φ₀)
      (fun _ ↦ 0),
    z.2)

@[simp]
theorem periodicFluxShift_apply_fst_of_mem (φ₀ : ℝ) {F : Graph α β} (S : Set E(F))
    (g : Multiplicative (S → ℤ)) (z : (E(F) → ℝ) × (E(F) → ℝ)) {f : E(F)} (hf : f ∈ S) :
    (periodicFluxShift φ₀ S g z).1 f = z.1 f + (g.toAdd ⟨f, hf⟩ : ℝ) * φ₀ := by
  dsimp [periodicFluxShift]
  exact congrArg (z.1 f + ·) (dite_eq_left_of_eq_true (eq_true hf))

@[simp]
theorem periodicFluxShift_apply_fst_of_notMem (φ₀ : ℝ) {F : Graph α β} (S : Set E(F))
    (g : Multiplicative (S → ℤ)) (z : (E(F) → ℝ) × (E(F) → ℝ)) {f : E(F)} (hf : f ∉ S) :
    (periodicFluxShift φ₀ S g z).1 f = z.1 f := by
  dsimp [periodicFluxShift]
  rw [dite_eq_right_of_eq_false (eq_false hf), add_zero]

@[simp]
theorem periodicFluxShift_apply_snd (φ₀ : ℝ) {F : Graph α β} (S : Set E(F))
    (g : Multiplicative (S → ℤ)) (z : (E(F) → ℝ) × (E(F) → ℝ)) :
    (periodicFluxShift φ₀ S g z).2 = z.2 :=
  rfl

/-- `MulAction` of `Multiplicative (S → ℤ)` on `(E(F) → ℝ) × (E(F) → ℝ)` via
`periodicFluxShift φ₀ S`. -/
@[expose, instance_reducible] def periodicFluxMulAction (φ₀ : ℝ) {F : Graph α β} (S : Set E(F)) :
    MulAction (Multiplicative (S → ℤ)) ((E(F) → ℝ) × (E(F) → ℝ)) where
  smul := periodicFluxShift φ₀ S
  one_smul z := by
    change periodicFluxShift φ₀ S 1 z = z
    ext f
    · by_cases hf : f ∈ S
      · rw [periodicFluxShift_apply_fst_of_mem φ₀ S 1 z hf]
        simp
      · rw [periodicFluxShift_apply_fst_of_notMem φ₀ S 1 z hf]
    · rfl
  mul_smul g₁ g₂ z := by
    change periodicFluxShift φ₀ S (g₁ * g₂) z =
      periodicFluxShift φ₀ S g₁ (periodicFluxShift φ₀ S g₂ z)
    ext f
    · by_cases hf : f ∈ S
      · rw [periodicFluxShift_apply_fst_of_mem φ₀ S (g₁ * g₂) z hf,
          periodicFluxShift_apply_fst_of_mem φ₀ S g₁ _ hf,
          periodicFluxShift_apply_fst_of_mem φ₀ S g₂ z hf]
        simp only [toAdd_mul, Pi.add_apply, Int.cast_add]
        ring
      · rw [periodicFluxShift_apply_fst_of_notMem φ₀ S (g₁ * g₂) z hf,
          periodicFluxShift_apply_fst_of_notMem φ₀ S g₁ _ hf,
          periodicFluxShift_apply_fst_of_notMem φ₀ S g₂ z hf]
    · rfl

/-- Freeness (`IsCancelSMul`) of the periodic flux lattice translation action for `φ₀ > 0`. -/
theorem periodicFluxIsCancelSMul (φ₀ : ℝ) [hp : Fact (0 < φ₀)] {F : Graph α β} (S : Set E(F)) :
    @IsCancelSMul (Multiplicative (S → ℤ)) ((E(F) → ℝ) × (E(F) → ℝ))
      (periodicFluxMulAction φ₀ S).toSMul := by
  let _ := periodicFluxMulAction φ₀ S
  have hsmul : ∀ (g : Multiplicative (S → ℤ)) (z : (E(F) → ℝ) × (E(F) → ℝ)),
      g • z = periodicFluxShift φ₀ S g z := fun _ _ ↦ rfl
  exact {
    left_cancel' := fun g z₁ z₂ h ↦ by
      ext f
      · exact add_right_cancel (congrFun (congrArg Prod.fst h) f)
      · exact congrFun (congrArg Prod.snd h) f
    right_cancel' := fun g₁ g₂ z h ↦ by
      apply Multiplicative.toAdd.injective
      ext ⟨f, hf⟩
      have h1 := congrFun (congrArg Prod.fst h) f
      rw [hsmul, hsmul, periodicFluxShift_apply_fst_of_mem φ₀ S g₁ z hf,
        periodicFluxShift_apply_fst_of_mem φ₀ S g₂ z hf] at h1
      exact Int.cast_injective (mul_right_cancel₀ hp.out.ne' (add_left_cancel h1))
  }

/-- Continuity of each lattice translation `z ↦ g • z` on `(E(F) → ℝ) × (E(F) → ℝ)`. -/
theorem periodicFluxContinuousConstSMul (φ₀ : ℝ) {F : Graph α β} (S : Set E(F)) :
    @ContinuousConstSMul (Multiplicative (S → ℤ)) ((E(F) → ℝ) × (E(F) → ℝ)) _
      (periodicFluxMulAction φ₀ S).toSMul := by
  let _ := periodicFluxMulAction φ₀ S
  refine ⟨fun g ↦ ?_⟩
  let shiftVec : E(F) → ℝ := fun f ↦
    @dite ℝ (f ∈ S) (Classical.propDecidable _) (fun hf ↦ (g.toAdd ⟨f, hf⟩ : ℝ) * φ₀) (fun _ ↦ 0)
  have hfun : (fun z : (E(F) → ℝ) × (E(F) → ℝ) ↦ g • z) = fun z ↦ z + (shiftVec, 0) :=
    funext fun z ↦ Prod.ext (funext fun _ ↦ rfl) (add_zero z.2).symm
  rw [hfun]
  exact continuous_id.add continuous_const

/-- Smoothness (`ContMDiffConstSMul`) of each lattice translation `z ↦ g • z`. -/
theorem periodicFluxContMDiffConstSMul (φ₀ : ℝ) {F : Graph α β} [Fintype E(F)] (S : Set E(F)) :
    @ContMDiffConstSMul ℝ _ ((E(F) → ℝ) × (E(F) → ℝ)) _ _
      _ _ 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) ∞
      (Multiplicative (S → ℤ)) ((E(F) → ℝ) × (E(F) → ℝ)) _ _
      (periodicFluxMulAction φ₀ S).toSMul := by
  let _ := periodicFluxMulAction φ₀ S
  refine ⟨fun g ↦ ?_⟩
  let shiftVec : E(F) → ℝ := fun f ↦
    @dite ℝ (f ∈ S) (Classical.propDecidable _) (fun hf ↦ (g.toAdd ⟨f, hf⟩ : ℝ) * φ₀) (fun _ ↦ 0)
  have hfun : (fun z : (E(F) → ℝ) × (E(F) → ℝ) ↦ g • z) = fun z ↦ z + (shiftVec, 0) :=
    funext fun z ↦ Prod.ext (funext fun _ ↦ rfl) (add_zero z.2).symm
  rw [hfun]
  exact contMDiff_id.add contMDiff_const

/-- Proper discontinuity (`ProperlyDiscontinuousSMul`) of the periodic flux lattice translation
action for `φ₀ > 0`. -/
theorem periodicFluxProperlyDiscontinuousSMul (φ₀ : ℝ) [hp : Fact (0 < φ₀)]
    {F : Graph α β} [Finite E(F)] (S : Set E(F)) :
    @ProperlyDiscontinuousSMul (Multiplicative (S → ℤ)) ((E(F) → ℝ) × (E(F) → ℝ)) _
      (periodicFluxMulAction φ₀ S).toSMul := by
  let _ := periodicFluxMulAction φ₀ S
  have hsmul : ∀ (g : Multiplicative (S → ℤ)) (z : (E(F) → ℝ) × (E(F) → ℝ)),
      g • z = periodicFluxShift φ₀ S g z := fun _ _ ↦ rfl
  refine ⟨fun {K L} hK hL ↦ ?_⟩
  have _ : Finite S := Subtype.finite
  let C : S → Set ℝ := fun s ↦
    (fun w : ((E(F) → ℝ) × (E(F) → ℝ)) × ((E(F) → ℝ) × (E(F) → ℝ)) ↦
      w.1.1 s.1 - w.2.1 s.1) '' (L ×ˢ K)
  have hC : ∀ s : S, IsCompact (C s) := fun s ↦
    (hL.prod hK).image
      (((continuous_apply s.1).comp (continuous_fst.comp continuous_fst)).sub
        ((continuous_apply s.1).comp (continuous_fst.comp continuous_snd)))
  let A : S → Set ℤ := fun s ↦ {n : ℤ | n • φ₀ ∈ C s}
  have hA : ∀ s : S, (A s).Finite := fun s ↦
    tendsto_cofinite_cocompact_iff.mp (Int.tendsto_zmultiplesHom_cofinite hp.out.ne') _ (hC s)
  have _ : ∀ s : S, Finite (A s) := fun s ↦ (hA s).to_subtype
  let B : Set (S → ℤ) := {m : S → ℤ | ∀ s : S, m s ∈ A s}
  have hB : B.Finite := by
    rw [← Set.finite_coe_iff]
    exact Finite.of_equiv (∀ s : S, A s) (Equiv.subtypePiEquivPi (p := fun s ↦ (· ∈ A s))).symm
  refine (hB.preimage Multiplicative.toAdd.injective.injOn).subset fun g hg ↦ ?_
  obtain ⟨y, ⟨z, hzK, rfl⟩, hyL⟩ := hg
  intro s
  refine ⟨(g • z, z), ⟨hyL, hzK⟩, ?_⟩
  dsimp only
  rw [hsmul, periodicFluxShift_apply_fst_of_mem φ₀ S g z s.2, add_sub_cancel_left, zsmul_eq_mul]

/-- Invariance of `forestCanonicalTwoForm C hF` under every periodic flux lattice translation. -/
theorem mpullback_periodicFluxShift_forestCanonicalTwoForm (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (S : Set E(F)) (φ₀ : ℝ) (g : Multiplicative (S → ℤ)) :
    TauCeti.SmoothForm.mpullback (periodicFluxShift φ₀ S g)
        ((periodicFluxContMDiffConstSMul φ₀ S).contMDiff_const_smul g)
        (forestCanonicalTwoForm C hF) =
      forestCanonicalTwoForm C hF := by
  rw [forestCanonicalTwoForm_eq_constSmooth, TauCeti.SmoothBundleForm.ext_eval₂_iff]
  intro z v w
  let shiftVec : E(F) → ℝ := fun f ↦
    @dite ℝ (f ∈ S) (Classical.propDecidable _) (fun hf ↦ (g.toAdd ⟨f, hf⟩ : ℝ) * φ₀) (fun _ ↦ 0)
  have hfun : periodicFluxShift φ₀ S g = fun x ↦ x + (shiftVec, 0) :=
    funext fun x ↦ Prod.ext (funext fun _ ↦ rfl) (add_zero x.2).symm
  have hd : HasFDerivAt (periodicFluxShift φ₀ S g)
      (ContinuousLinearMap.id ℝ ((E(F) → ℝ) × (E(F) → ℝ))) z := by
    rw [hfun]
    exact (hasFDerivAt_id z).add_const (shiftVec, 0)
  have hmf : mfderiv 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ))
      (periodicFluxShift φ₀ S g) z = ContinuousLinearMap.id ℝ _ :=
    hd.hasMFDerivAt.mfderiv
  let v' : TangentSpace 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) (periodicFluxShift φ₀ S g z) := v
  let w' : TangentSpace 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) (periodicFluxShift φ₀ S g z) := w
  have hmf_v : mfderiv 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ))
      (periodicFluxShift φ₀ S g) z v = v' := by
    rw [hmf]; rfl
  have hmf_w : mfderiv 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ))
      (periodicFluxShift φ₀ S g) z w = w' := by
    rw [hmf]; rfl
  refine (TauCeti.SmoothForm.eval₂_mpullback (periodicFluxShift φ₀ S g)
    ((periodicFluxContMDiffConstSMul φ₀ S).contMDiff_const_smul g)
    (forestDarbouxSymplecticForm (F := F)).constSmooth z v w).trans ?_
  rw [hmf_v, hmf_w]
  exact (TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply _ _ v' w').trans
    (TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply _ _ v w).symm

/-- Reduced phase space `((E(F) → ℝ) × (E(F) → ℝ)) ⧸ ℤ^S` obtained by periodically identifying
the spanning-forest flux modes in `S` modulo `φ₀`. -/
@[expose] def PeriodicFluxQuotient {F : Graph α β} (S : Set E(F)) (φ₀ : ℝ) : Type _ :=
  @MulAction.orbitRel.Quotient (Multiplicative (S → ℤ)) ((E(F) → ℝ) × (E(F) → ℝ)) _
    (periodicFluxMulAction φ₀ S)

/-- Quotient topology on `PeriodicFluxQuotient S φ₀`. -/
instance instTopologicalSpacePeriodicFluxQuotient {F : Graph α β}
    (S : Set E(F)) (φ₀ : ℝ) :
    TopologicalSpace (PeriodicFluxQuotient S φ₀) :=
  @instTopologicalSpaceQuotient _
    (@MulAction.orbitRel (Multiplicative (S → ℤ)) ((E(F) → ℝ) × (E(F) → ℝ)) _
      (periodicFluxMulAction φ₀ S)) _

/-- Manifold chart atlas on `PeriodicFluxQuotient S φ₀` induced by the free proper lattice
action. -/
instance instChartedSpacePeriodicFluxQuotient {F : Graph α β} [Fintype E(F)]
    (S : Set E(F)) (φ₀ : ℝ) [Fact (0 < φ₀)] :
    ChartedSpace ((E(F) → ℝ) × (E(F) → ℝ)) (PeriodicFluxQuotient S φ₀) :=
  @MulAction.instChartedSpaceQuotient _ _ _ _
    (periodicFluxMulAction φ₀ S)
    (periodicFluxProperlyDiscontinuousSMul φ₀ S)
    (periodicFluxContinuousConstSMul φ₀ S)
    (periodicFluxIsCancelSMul φ₀ S)
    inferInstance inferInstance (H := (E(F) → ℝ) × (E(F) → ℝ)) inferInstance inferInstance

/-- Smooth manifold structure on `PeriodicFluxQuotient S φ₀`. -/
instance instIsManifoldPeriodicFluxQuotient {F : Graph α β} [Fintype E(F)]
    (S : Set E(F)) (φ₀ : ℝ) [Fact (0 < φ₀)] :
    IsManifold 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) ∞ (PeriodicFluxQuotient S φ₀) :=
  @TauCeti.instIsManifoldQuotient ℝ _ ((E(F) → ℝ) × (E(F) → ℝ)) _ _
    ((E(F) → ℝ) × (E(F) → ℝ)) _ 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) ∞
    ((E(F) → ℝ) × (E(F) → ℝ)) _ _
    (Multiplicative (S → ℤ)) _
    (periodicFluxMulAction φ₀ S)
    (periodicFluxContMDiffConstSMul φ₀ S)
    (periodicFluxProperlyDiscontinuousSMul φ₀ S)
    (periodicFluxContinuousConstSMul φ₀ S)
    (periodicFluxIsCancelSMul φ₀ S)
    inferInstance inferInstance inferInstance

/-- Orbit projection `((E(F) → ℝ) × (E(F) → ℝ)) → PeriodicFluxQuotient S φ₀`. -/
@[expose] def periodicFluxQuotientMk {F : Graph α β} (S : Set E(F)) (φ₀ : ℝ) :
    (E(F) → ℝ) × (E(F) → ℝ) → PeriodicFluxQuotient S φ₀ :=
  @Quotient.mk _ (@MulAction.orbitRel (Multiplicative (S → ℤ)) ((E(F) → ℝ) × (E(F) → ℝ)) _
    (periodicFluxMulAction φ₀ S))

/-- Smoothness of the periodic flux orbit projection. -/
theorem contMDiff_periodicFluxQuotientMk {F : Graph α β} [Fintype E(F)]
    (S : Set E(F)) (φ₀ : ℝ) [Fact (0 < φ₀)] :
    ContMDiff 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) ∞
      (periodicFluxQuotientMk S φ₀) := by
  let _ := periodicFluxMulAction φ₀ S
  let _ := periodicFluxContMDiffConstSMul φ₀ S
  let _ := periodicFluxProperlyDiscontinuousSMul φ₀ S
  let _ := periodicFluxContinuousConstSMul φ₀ S
  let _ := periodicFluxIsCancelSMul φ₀ S
  exact (@TauCeti.isLocalDiffeomorph_quotientMk ℝ _ ((E(F) → ℝ) × (E(F) → ℝ)) _ _
    ((E(F) → ℝ) × (E(F) → ℝ)) _ 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) ∞
    ((E(F) → ℝ) × (E(F) → ℝ)) _ _
    (Multiplicative (S → ℤ)) _ _ _ _ _ _ inferInstance inferInstance inferInstance).contMDiff

/-- Descended smooth two-form on `PeriodicFluxQuotient S φ₀` induced by
`forestCanonicalTwoForm C hF`. -/
@[expose] def periodicFluxQuotientTwoForm (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (S : Set E(F)) (φ₀ : ℝ) [Fact (0 < φ₀)] :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) (PeriodicFluxQuotient S φ₀) :=
  @TauCeti.SmoothForm.descend _ _ ((E(F) → ℝ) × (E(F) → ℝ)) ℝ _ _ _
    𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) _ _ _ _ 2
    (Multiplicative (S → ℤ)) _
    (periodicFluxMulAction φ₀ S)
    (periodicFluxProperlyDiscontinuousSMul φ₀ S)
    (periodicFluxContinuousConstSMul φ₀ S)
    (periodicFluxIsCancelSMul φ₀ S)
    inferInstance inferInstance inferInstance
    (periodicFluxContMDiffConstSMul φ₀ S)
    (forestCanonicalTwoForm C hF)
    (mpullback_periodicFluxShift_forestCanonicalTwoForm C hF S φ₀)

/-- Symplecticity of the descended two-form on the periodic flux quotient manifold. -/
theorem isSymplectic_periodicFluxQuotientTwoForm (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (S : Set E(F)) (φ₀ : ℝ) [Fact (0 < φ₀)] :
    (periodicFluxQuotientTwoForm C hF S φ₀).IsSymplectic :=
  (@TauCeti.SmoothTwoForm.isSymplectic_descend_iff _ _ ((E(F) → ℝ) × (E(F) → ℝ)) _ _ _
    𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) _ _ inferInstance
    (Multiplicative (S → ℤ)) _
    (periodicFluxMulAction φ₀ S)
    (periodicFluxProperlyDiscontinuousSMul φ₀ S)
    (periodicFluxContinuousConstSMul φ₀ S)
    (periodicFluxIsCancelSMul φ₀ S)
    inferInstance inferInstance
    (periodicFluxContMDiffConstSMul φ₀ S)
    (forestCanonicalTwoForm C hF)
    (mpullback_periodicFluxShift_forestCanonicalTwoForm C hF S φ₀)).mpr
    (isSymplectic_forestCanonicalTwoForm C hF)

/-- Pullback of `periodicFluxQuotientTwoForm C hF S φ₀` along the orbit projection equals
`forestCanonicalTwoForm C hF`. -/
theorem mpullback_quotientMk_periodicFluxQuotientTwoForm (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (S : Set E(F)) (φ₀ : ℝ) [Fact (0 < φ₀)] :
    TauCeti.SmoothForm.mpullback (periodicFluxQuotientMk S φ₀)
        (contMDiff_periodicFluxQuotientMk S φ₀) (periodicFluxQuotientTwoForm C hF S φ₀) =
      forestCanonicalTwoForm C hF :=
  @TauCeti.SmoothForm.mpullback_quotientMk_descend _ _ ((E(F) → ℝ) × (E(F) → ℝ)) ℝ _ _ _
    𝓘(ℝ, (E(F) → ℝ) × (E(F) → ℝ)) _ _ _ _ 2
    (Multiplicative (S → ℤ)) _
    (periodicFluxMulAction φ₀ S)
    (periodicFluxProperlyDiscontinuousSMul φ₀ S)
    (periodicFluxContinuousConstSMul φ₀ S)
    (periodicFluxIsCancelSMul φ₀ S)
    inferInstance inferInstance inferInstance
    (periodicFluxContMDiffConstSMul φ₀ S)
    (forestCanonicalTwoForm C hF)
    (mpullback_periodicFluxShift_forestCanonicalTwoForm C hF S φ₀)

/-- Symplectic area two-form `dt_p ∧ dt_q` on the two-torus `AddCircle p × AddCircle q`. -/
@[expose] def torusAreaForm (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] :
    TauCeti.SmoothTwoForm (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle p × AddCircle q) :=
  TauCeti.SmoothForm.wedge
    (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm p))
    (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm q))

theorem torusAreaForm_def (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] :
    torusAreaForm p q =
      TauCeti.SmoothForm.wedge
        (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm p))
        (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm q)) :=
  rfl

/-- `torusAreaForm p q` is a symplectic two-form on `AddCircle p × AddCircle q`. -/
theorem isSymplectic_torusAreaForm (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] :
    (torusAreaForm p q).IsSymplectic := by
  have hE : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [TauCeti.SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two hE]
  intro x hzero
  let v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x := (1, 0)
  let w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x := (0, 1)
  have heval : TauCeti.SmoothBundleForm.eval₂ (torusAreaForm p q) x v w = 1 :=
    (AddCircle.eval₂_wedge_timeForm p q x v w).trans (by dsimp [v, w]; norm_num)
  rw [TauCeti.SmoothBundleForm.eval₂_apply, hzero] at heval
  simp at heval

/-- The symplectic area form on `AddCircle p × AddCircle q` is not exact in de Rham cohomology,
as its integral over the torus is `p * q ≠ 0`. -/
theorem torusAreaForm_notMem_exactForms (p q : ℝ) [hp : Fact (0 < p)] [hq : Fact (0 < q)] :
    torusAreaForm p q ∉
      TauCeti.exactForms (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle p × AddCircle q) 2 :=
  TauCeti.notMem_exactForms_of_integralTopForm_ne_zero (by norm_num)
    ((AddCircle.orientation p).prod (AddCircle.orientation q))
    (by
      rw [torusAreaForm_def, AddCircle.integralTopForm_wedge_timeForm p q]
      exact mul_ne_zero hp.out.ne' hq.out.ne')

/-- On any compact even-dimensional torus `∀ i : Fin (2 * m), AddCircle (p i)` with `1 ≤ m`, no
symplectic two-form is exact. -/
theorem notMem_exactForms_of_isSymplectic_pi_addCircle {m : ℕ} (hm : 1 ≤ m)
    (p : Fin (2 * m) → ℝ) [∀ i, Fact (0 < p i)]
    (σ : TauCeti.SmoothTwoForm (ModelWithCorners.pi fun _ : Fin (2 * m) ↦ 𝓘(ℝ))
      (∀ i, AddCircle (p i)))
    (hσ : σ.IsSymplectic) :
    σ ∉ TauCeti.exactForms (ModelWithCorners.pi fun _ : Fin (2 * m) ↦ 𝓘(ℝ))
      (∀ i, AddCircle (p i)) 2 :=
  hσ.notMem_exactForms (Module.finrank_fin_fun ℝ) hm

/-- On any compact even-dimensional torus `Fin (2 * m) → AddCircle p` with `1 ≤ m`, no symplectic
two-form is exact. -/
theorem notMem_exactForms_of_isSymplectic_torus {m : ℕ} (hm : 1 ≤ m)
    (p : ℝ) [Fact (0 < p)]
    (σ : TauCeti.SmoothTwoForm (ModelWithCorners.pi fun _ : Fin (2 * m) ↦ 𝓘(ℝ))
      (Fin (2 * m) → AddCircle p))
    (hσ : σ.IsSymplectic) :
    σ ∉ TauCeti.exactForms (ModelWithCorners.pi fun _ : Fin (2 * m) ↦ 𝓘(ℝ))
      (Fin (2 * m) → AddCircle p) 2 :=
  notMem_exactForms_of_isSymplectic_pi_addCircle hm (fun _ ↦ p) σ hσ

end PeriodicFluxIdentification

/-! ### Capacitively Shunted Islands and Noether Charges -/

section CapacitivelyShuntedIslands

variable {α β : Type*}

/-- `Fintype` instance on inductive-subgraph vertices inherited from `V(C.graph)`. -/
instance Circuit.instFintypeVertexSetIndSubgraph (C : Circuit α β) [Fintype V(C.graph)] :
    Fintype V(C.indSubgraph) := by
  rw [C.vertexSet_indSubgraph]
  infer_instance

/-- `Fintype` instance on inductive-subgraph edges inherited from `E(C.graph)`. -/
noncomputable instance Circuit.instFintypeEdgeSetIndSubgraph (C : Circuit α β)
    [Fintype E(C.graph)] : Fintype E(C.indSubgraph) := by
  classical
  exact ((Set.toFinite E(C.graph)).subset (C.edgeSet_indSubgraph.symm ▸ C.indEdges_subset)).fintype

/-- The number of capacitively shunted islands equals `C.indSubgraph.componentCount`. -/
theorem Circuit.card_capShuntedIslands_eq_componentCount (C : Circuit α β)
    [Fintype V(C.graph)] :
    Fintype.card C.capShuntedIslands = C.indSubgraph.componentCount := by
  rw [← C.indSubgraph.ncard_componentPartition, ← C.capShuntedIslands_def,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Both endpoints of any inductive edge belong to the same capacitively shunted island. -/
theorem Circuit.inductive_edge_endpoints_mem_capShuntedIsland (C : Circuit α β)
    {e : β} (he : e ∈ C.indEdges) {u v : α} (hlink : C.graph.IsLink e u v)
    {K : Set α} (hK : K ∈ C.capShuntedIslands) :
    u ∈ K ↔ v ∈ K := by
  have hlinkI : C.indSubgraph.IsLink e u v := ⟨he, hlink⟩
  obtain ⟨Comp, rfl⟩ := Graph.mem_componentPartition_iff.mp hK
  exact ⟨fun hu ↦ Comp.property.isClosedSubgraph.mem_vertexSet_of_reachable hu hlinkI.reachable,
    fun hv ↦ Comp.property.isClosedSubgraph.mem_vertexSet_of_reachable hv hlinkI.symm.reachable⟩

/-- Canonical inclusion of capacitive subgraph edges into full circuit edges. -/
@[expose] def Circuit.capEdgeIncl (C : Circuit α β) : E(C.capSubgraph) → E(C.graph) :=
  fun e ↦ ⟨e.1, C.capEdges_subset (C.edgeSet_capSubgraph ▸ e.2)⟩

/-- Canonical inclusion of inductive subgraph edges into full circuit edges. -/
@[expose] def Circuit.indEdgeIncl (C : Circuit α β) : E(C.indSubgraph) → E(C.graph) :=
  fun e ↦ ⟨e.1, C.indEdges_subset (C.edgeSet_indSubgraph ▸ e.2)⟩

private theorem fullIncidenceMatrix_mulVec_islandIndicator_indEdge (C : Circuit α β)
    [Fintype V(C.graph)] (K : C.capShuntedIslands) (e : E(C.indSubgraph)) :
    (fullIncidenceMatrix C.orientation ℝ *ᵥ
      (islandIndicatorReal K.1 : V(C.graph) → ℝ)) (C.indEdgeIncl e) = 0 := by
  rw [fullIncidenceMatrix_mulVec_apply, sub_eq_zero]
  have hlink := C.orientation.isLink (C.indEdgeIncl e)
  have heI : (C.indEdgeIncl e).1 ∈ C.indEdges := C.edgeSet_indSubgraph ▸ e.2
  have hiff := C.inductive_edge_endpoints_mem_capShuntedIsland heI hlink K.2
  by_cases ht : (C.orientation.tail (C.indEdgeIncl e)).1 ∈ K.1
  · rw [islandIndicatorReal_eq_one_of_mem (hiff.mp ht), islandIndicatorReal_eq_one_of_mem ht]
  · have hh : (C.orientation.head (C.indEdgeIncl e)).1 ∉ K.1 := fun h ↦ ht (hiff.mpr h)
    rw [islandIndicatorReal_eq_zero_of_notMem hh, islandIndicatorReal_eq_zero_of_notMem ht]

/-- Invariance of `totalCircuitEnergy` under shifting node fluxes by a scalar multiple of the
indicator of any capacitively shunted island `K ∈ Γ_C`. -/
theorem totalCircuitEnergy_add_smul_islandIndicatorReal (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)]
    (E_C : E(C.capSubgraph) → ℝ → ℝ) (E_I : E(C.indSubgraph) → ℝ → ℝ)
    (q : E(C.capSubgraph) → ℝ) (φ : V(C.graph) → ℝ)
    (K : C.capShuntedIslands) (c : ℝ) :
    totalCircuitEnergy (fullIncidenceMatrix C.orientation ℝ) C.indEdgeIncl E_C E_I q
        (φ + c • islandIndicatorReal K.1) =
      totalCircuitEnergy (fullIncidenceMatrix C.orientation ℝ) C.indEdgeIncl E_C E_I q φ := by
  simp only [totalCircuitEnergy_def, add_right_inj]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    fullIncidenceMatrix_mulVec_islandIndicator_indEdge C K e, mul_zero, add_zero]

/-- Invariance of `circuitLagrangian` under shifting node fluxes by a scalar multiple of the
indicator of any capacitively shunted island `K ∈ Γ_C`. -/
theorem circuitLagrangian_add_smul_islandIndicatorReal (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)]
    (E_C : E(C.capSubgraph) → ℝ → ℝ) (E_I : E(C.indSubgraph) → ℝ → ℝ)
    (q : E(C.capSubgraph) → ℝ) (φ φ_dot : V(C.graph) → ℝ)
    (K : C.capShuntedIslands) (c : ℝ) :
    circuitLagrangian (fullIncidenceMatrix C.orientation ℝ) C.capEdgeIncl C.indEdgeIncl
        E_C E_I q (φ + c • islandIndicatorReal K.1) φ_dot =
      circuitLagrangian (fullIncidenceMatrix C.orientation ℝ) C.capEdgeIncl C.indEdgeIncl
        E_C E_I q φ φ_dot := by
  rw [circuitLagrangian_def, circuitLagrangian_def,
    totalCircuitEnergy_add_smul_islandIndicatorReal]

/-- Noether charge `Q_K = ∑_{v ∈ K} ∑_{e ∈ C} q_e Ω_{ev}` associated with a capacitively shunted
island `K ∈ Γ_C`. -/
@[expose] def islandNoetherCharge (C : Circuit α β) [Fintype V(C.graph)] [Fintype E(C.graph)]
    (q : E(C.capSubgraph) → ℝ) (K : C.capShuntedIslands) : ℝ :=
  ∑ v : V(C.capSubgraph),
    @ite ℝ (v.1 ∈ K.1) (Classical.propDecidable _)
      (∑ e : E(C.capSubgraph), q e * C.capIncidenceMatrix ℝ e v) 0

theorem islandNoetherCharge_def (C : Circuit α β) [Fintype V(C.graph)] [Fintype E(C.graph)]
    (q : E(C.capSubgraph) → ℝ) (K : C.capShuntedIslands) :
    islandNoetherCharge C q K =
      ∑ v : V(C.capSubgraph),
        @ite ℝ (v.1 ∈ K.1) (Classical.propDecidable _)
          (∑ e : E(C.capSubgraph), q e * C.capIncidenceMatrix ℝ e v) 0 :=
  rfl

private theorem islandNoetherCharge_eq_sum_graph (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)]
    (q : E(C.capSubgraph) → ℝ) (K : C.capShuntedIslands) :
    islandNoetherCharge C q K =
      ∑ v : V(C.graph), (∑ e : E(C.capSubgraph),
        q e * fullIncidenceMatrix C.orientation ℝ (C.capEdgeIncl e) v) *
        islandIndicatorReal K.1 v := by
  let eVG : V(C.capSubgraph) ≃ V(C.graph) :=
    ⟨fun v ↦ ⟨v.1, C.vertexSet_capSubgraph.subset v.2⟩,
      fun v ↦ ⟨v.1, C.vertexSet_capSubgraph.symm.subset v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [islandNoetherCharge_def]
  refine Fintype.sum_equiv eVG
    (fun v ↦ @ite ℝ (v.1 ∈ K.1) (Classical.propDecidable _)
      (∑ e : E(C.capSubgraph), q e * C.capIncidenceMatrix ℝ e v) 0)
    (fun v ↦ (∑ e : E(C.capSubgraph),
      q e * fullIncidenceMatrix C.orientation ℝ (C.capEdgeIncl e) v) *
      islandIndicatorReal K.1 v)
    fun v ↦ ?_
  by_cases hv : v.1 ∈ K.1
  · have h1 : islandIndicatorReal K.1 (eVG v) = 1 := islandIndicatorReal_eq_one_of_mem hv
    split_ifs
    rw [h1, mul_one]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact congrArg (q e * ·)
      (fullIncidenceMatrix_restrict_apply C.orientation C.graph.restrict_le e v)
  · have h0 : islandIndicatorReal K.1 (eVG v) = 0 := islandIndicatorReal_eq_zero_of_notMem hv
    split_ifs
    rw [h0, mul_zero]

/-- Identification of `islandNoetherCharge C q K` with the `TauCeti.noetherCharge` of the
infinitesimal island potential shift `δφ = |K⟩`. -/
theorem noetherCharge_circuitLagrangian_eq_islandNoetherCharge (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)]
    (E_C : E(C.capSubgraph) → ℝ → ℝ) (E_I : E(C.indSubgraph) → ℝ → ℝ)
    (q : E(C.capSubgraph) → ℝ) (φ : V(C.graph) → ℝ)
    (dq : E(C.capSubgraph) → ℝ) (dφ : V(C.graph) → ℝ)
    (t : ℝ) (K : C.capShuntedIslands) :
    TauCeti.noetherCharge
        (fun _ (p : ((E(C.capSubgraph) → ℝ) × (V(C.graph) → ℝ)) ×
            ((E(C.capSubgraph) → ℝ) × (V(C.graph) → ℝ))) ↦
          circuitLagrangian (fullIncidenceMatrix C.orientation ℝ) C.capEdgeIncl C.indEdgeIncl
            E_C E_I p.1.1 p.1.2 p.2.2)
        (fun _ ↦ (0, islandIndicatorReal K.1)) 0 t ((q, φ), (dq, dφ)) =
      islandNoetherCharge C q K := by
  rw [TauCeti.noetherCharge_apply, Pi.zero_apply, sub_zero]
  let Lvel : (E(C.capSubgraph) → ℝ) × (V(C.graph) → ℝ) →L[ℝ] ℝ :=
    ∑ v : V(C.graph),
      (∑ e : E(C.capSubgraph), q e * fullIncidenceMatrix C.orientation ℝ (C.capEdgeIncl e) v) •
        (ContinuousLinearMap.proj (R := ℝ) v).comp
          (ContinuousLinearMap.snd ℝ (E(C.capSubgraph) → ℝ) (V(C.graph) → ℝ))
  have hfun : (fun u : (E(C.capSubgraph) → ℝ) × (V(C.graph) → ℝ) ↦
      circuitLagrangian (fullIncidenceMatrix C.orientation ℝ) C.capEdgeIncl C.indEdgeIncl
        E_C E_I q φ u.2) =
      fun u ↦ -totalCircuitEnergy (fullIncidenceMatrix C.orientation ℝ) C.indEdgeIncl
        E_C E_I q φ + Lvel u := by
    funext u
    simp only [circuitLagrangian_def, Lvel, sum_apply, smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_eq_mul, add_right_inj, dotProduct, Matrix.mulVec,
      Matrix.submatrix_apply, id_eq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  have hd : HasFDerivAt
      (fun u : (E(C.capSubgraph) → ℝ) × (V(C.graph) → ℝ) ↦
        circuitLagrangian (fullIncidenceMatrix C.orientation ℝ) C.capEdgeIncl C.indEdgeIncl
          E_C E_I q φ u.2) Lvel (dq, dφ) := by
    rw [hfun]
    convert (hasFDerivAt_const
      (-totalCircuitEnergy (fullIncidenceMatrix C.orientation ℝ) C.indEdgeIncl E_C E_I q φ)
      (dq, dφ)).add Lvel.hasFDerivAt using 1
    simp
  rw [hd.fderiv, islandNoetherCharge_eq_sum_graph]
  simp [Lvel]

/-- Conservation of the island Noether charge `Q_K(t)` along any Euler–Lagrange trajectory of
`circuitLagrangian`. -/
theorem hasDerivAt_islandNoetherCharge_of_eulerLagrange (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)]
    {E_C : E(C.capSubgraph) → ℝ → ℝ} {E_I : E(C.indSubgraph) → ℝ → ℝ}
    {q : ℝ → E(C.capSubgraph) → ℝ} {φ : ℝ → V(C.graph) → ℝ}
    {dq : E(C.capSubgraph) → ℝ} {dφ : V(C.graph) → ℝ}
    {dE_C : E(C.capSubgraph) → ℝ} {dE_I : E(C.indSubgraph) → ℝ} {t : ℝ}
    (hq : HasDerivAt q dq t) (hφ : HasDerivAt φ dφ t)
    (hEC : ∀ e : E(C.capSubgraph), HasDerivAt (E_C e) (dE_C e) (q t e))
    (hEI : ∀ e : E(C.indSubgraph),
      HasDerivAt (E_I e) (dE_I e)
        ((fullIncidenceMatrix C.orientation ℝ *ᵥ φ t) (C.indEdgeIncl e)))
    (hel : IsEulerLagrangeAt
      (fun (z w : (E(C.capSubgraph) → ℝ) × (V(C.graph) → ℝ)) ↦
        circuitLagrangian (fullIncidenceMatrix C.orientation ℝ) C.capEdgeIncl C.indEdgeIncl
          E_C E_I z.1 z.2 w.2)
      (fun s ↦ (q s, φ s)) t)
    (K : C.capShuntedIslands) :
    HasDerivAt (fun s ↦ islandNoetherCharge C (q s) K) 0 t := by
  have heom := ((circuitEulerLagrange_iff hq hφ hEC hEI).mpr hel).2
  have hq_e : ∀ e : E(C.capSubgraph), HasDerivAt (fun s ↦ q s e) (dq e) t := by
    intro e
    let pr : (E(C.capSubgraph) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) e
    exact pr.hasFDerivAt.comp_hasDerivAt t hq
  have hd : HasDerivAt (fun s ↦ islandNoetherCharge C (q s) K) (islandNoetherCharge C dq K) t := by
    simp_rw [islandNoetherCharge_def]
    refine HasDerivAt.fun_sum fun v _ ↦ ?_
    by_cases hv : v.1 ∈ K.1
    · split_ifs
      exact HasDerivAt.fun_sum fun e _ ↦ (hq_e e).mul_const (C.capIncidenceMatrix ℝ e v)
    · split_ifs
      exact hasDerivAt_const t 0
  have hdq0 : islandNoetherCharge C dq K = 0 := by
    rw [islandNoetherCharge_eq_sum_graph]
    have h1 : ∀ v : V(C.graph),
        (∑ e : E(C.capSubgraph),
          dq e * fullIncidenceMatrix C.orientation ℝ (C.capEdgeIncl e) v) *
          islandIndicatorReal K.1 v =
        -(islandIndicatorReal K.1 v *
          ∑ e : E(C.indSubgraph),
            fullIncidenceMatrix C.orientation ℝ (C.indEdgeIncl e) v * dE_I e) := by
      intro v
      have hv := heom v
      have hcomm : (∑ e : E(C.capSubgraph),
          dq e * fullIncidenceMatrix C.orientation ℝ (C.capEdgeIncl e) v) =
          ∑ e : E(C.capSubgraph),
            fullIncidenceMatrix C.orientation ℝ (C.capEdgeIncl e) v * dq e :=
        Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
      rw [hcomm]
      linear_combination islandIndicatorReal K.1 v * hv
    simp_rw [h1, Finset.sum_neg_distrib, neg_eq_zero]
    have hswap : (∑ v : V(C.graph), islandIndicatorReal K.1 v *
        ∑ e : E(C.indSubgraph),
          fullIncidenceMatrix C.orientation ℝ (C.indEdgeIncl e) v * dE_I e) =
        ∑ e : E(C.indSubgraph), dE_I e *
          (fullIncidenceMatrix C.orientation ℝ *ᵥ
            (islandIndicatorReal K.1 : V(C.graph) → ℝ)) (C.indEdgeIncl e) := by
      simp only [Finset.mul_sum, Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hswap]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [fullIncidenceMatrix_mulVec_islandIndicator_indEdge C K e, mul_zero]
  rwa [hdq0] at hd

/-- Global constancy of `islandNoetherCharge C (q t) K` along an Euler–Lagrange solution on `ℝ`. -/
theorem islandNoetherCharge_const_of_eulerLagrange (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)]
    {E_C : E(C.capSubgraph) → ℝ → ℝ} {E_I : E(C.indSubgraph) → ℝ → ℝ}
    {q : ℝ → E(C.capSubgraph) → ℝ} {φ : ℝ → V(C.graph) → ℝ}
    {dq : ℝ → E(C.capSubgraph) → ℝ} {dφ : ℝ → V(C.graph) → ℝ}
    {dE_C : ℝ → E(C.capSubgraph) → ℝ} {dE_I : ℝ → E(C.indSubgraph) → ℝ}
    (hq : ∀ t, HasDerivAt q (dq t) t) (hφ : ∀ t, HasDerivAt φ (dφ t) t)
    (hEC : ∀ t (e : E(C.capSubgraph)), HasDerivAt (E_C e) (dE_C t e) (q t e))
    (hEI : ∀ t (e : E(C.indSubgraph)),
      HasDerivAt (E_I e) (dE_I t e)
        ((fullIncidenceMatrix C.orientation ℝ *ᵥ φ t) (C.indEdgeIncl e)))
    (hel : ∀ t, IsEulerLagrangeAt
      (fun (z w : (E(C.capSubgraph) → ℝ) × (V(C.graph) → ℝ)) ↦
        circuitLagrangian (fullIncidenceMatrix C.orientation ℝ) C.capEdgeIncl C.indEdgeIncl
          E_C E_I z.1 z.2 w.2)
      (fun s ↦ (q s, φ s)) t)
    (K : C.capShuntedIslands) (t₁ t₂ : ℝ) :
    islandNoetherCharge C (q t₁) K = islandNoetherCharge C (q t₂) K :=
  is_const_of_deriv_eq_zero
    (fun t ↦ (hasDerivAt_islandNoetherCharge_of_eulerLagrange C (hq t) (hφ t)
      (hEC t) (hEI t) (hel t) K).differentiableAt)
    (fun t ↦ (hasDerivAt_islandNoetherCharge_of_eulerLagrange C (hq t) (hφ t)
      (hEC t) (hEI t) (hel t) K).deriv)
    t₁ t₂

/-- Vanishing of the total Noether charge across all capacitively shunted islands:
`∑_{K ∈ Γ_C} Q_K = 0`. -/
theorem sum_islandNoetherCharge_eq_zero (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] (q : E(C.capSubgraph) → ℝ) :
    ∑ K : C.capShuntedIslands, islandNoetherCharge C q K = 0 := by
  have hpart := C.isVertexPartition_capShuntedIslands
  simp_rw [islandNoetherCharge_def]
  rw [Finset.sum_comm]
  have hv_sum : ∀ v : V(C.capSubgraph),
      (∑ K : C.capShuntedIslands,
        @ite ℝ (v.1 ∈ K.1) (Classical.propDecidable _)
          (∑ e : E(C.capSubgraph), q e * C.capIncidenceMatrix ℝ e v) 0) =
      ∑ e : E(C.capSubgraph), q e * C.capIncidenceMatrix ℝ e v := by
    intro v
    have hvI : v.1 ∈ V(C.indSubgraph) := by
      rw [C.vertexSet_indSubgraph, ← C.vertexSet_capSubgraph]
      exact v.2
    obtain ⟨K₀, hK₀, hvK₀⟩ := hpart.exists_mem hvI
    rw [Finset.sum_eq_single ⟨K₀, hK₀⟩]
    · split_ifs with hmem
      · rfl
      · exact absurd hvK₀ hmem
    · intro K _ hne
      have hv_not : v.1 ∉ K.1 := fun hvK ↦
        hne (Subtype.ext (hpart.eq_of_mem K.2 hK₀ hvK hvK₀))
      split_ifs
      rfl
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hv_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.mul_sum, C.capIncidenceMatrix_def,
    sum_fullIncidenceMatrix_row C.capOrientation e, mul_zero]

/-- The island Noether charge `q ↦ Q_K(q)` as a linear functional
`(E(C.capSubgraph) → ℝ) →ₗ[ℝ] ℝ`. -/
@[expose] def islandNoetherChargeLinear (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] (K : C.capShuntedIslands) :
    (E(C.capSubgraph) → ℝ) →ₗ[ℝ] ℝ where
  toFun q := islandNoetherCharge C q K
  map_add' q₁ q₂ := by
    simp only [islandNoetherCharge_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Pi.add_apply]
      ring
    · simp
  map_smul' c q := by
    simp only [islandNoetherCharge_def, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp

@[simp]
theorem islandNoetherChargeLinear_apply (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)]
    (K : C.capShuntedIslands) (q : E(C.capSubgraph) → ℝ) :
    islandNoetherChargeLinear C K q = islandNoetherCharge C q K :=
  rfl

/-- Linear independence of any `|Γ_C| - 1` island Noether charge functionals on a connected
circuit. -/
theorem linearIndependent_islandNoetherCharge_subtype (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] (K₀ : C.capShuntedIslands) :
    LinearIndependent ℝ
      (fun K : {K : C.capShuntedIslands // K ≠ K₀} ↦ islandNoetherChargeLinear C K.1) := by
  classical
  have hpart := C.isVertexPartition_capShuntedIslands
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let cExt : C.capShuntedIslands → ℝ := fun K ↦
    @dite ℝ (K ≠ K₀) (Classical.propDecidable _) (fun h ↦ c ⟨K, h⟩) (fun _ ↦ 0)
  let φ_c : V(C.capSubgraph) → ℝ := fun v ↦
    ∑ K : C.capShuntedIslands,
      @ite ℝ (v.1 ∈ K.1) (Classical.propDecidable _) (cExt K) 0
  have hsum_zero : ∀ q : E(C.capSubgraph) → ℝ,
      ∑ K : C.capShuntedIslands, cExt K * islandNoetherCharge C q K = 0 := by
    intro q
    have hq : (∑ i : {K : C.capShuntedIslands // K ≠ K₀},
        c i • islandNoetherChargeLinear C i.1) q = 0 := by
      rw [hc]
      rfl
    rw [LinearMap.sum_apply] at hq
    simp only [LinearMap.smul_apply, smul_eq_mul, islandNoetherChargeLinear_apply] at hq
    rw [← hq, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ K₀)]
    have hK₀ : cExt K₀ * islandNoetherCharge C q K₀ = 0 := by simp [cExt]
    rw [hK₀, add_zero]
    refine Finset.sum_bij (fun K hK ↦ ⟨K, (Finset.mem_erase.mp hK).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun K _ ↦ ⟨K.1, Finset.mem_erase.mpr ⟨K.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun K hK ↦ by simp [cExt, (Finset.mem_erase.mp hK).1])
  have hker : C.capIncidenceMatrix ℝ *ᵥ φ_c = 0 := by
    ext e₀
    have hq := hsum_zero (Pi.single e₀ 1)
    simp only [islandNoetherCharge_def, Finset.mul_sum] at hq
    rw [Finset.sum_comm] at hq
    have hrew : (∑ v : V(C.capSubgraph), ∑ K : C.capShuntedIslands,
        cExt K * (@ite ℝ (v.1 ∈ K.1) (Classical.propDecidable _)
          (∑ e : E(C.capSubgraph), Pi.single (M := fun _ ↦ ℝ) e₀ 1 e * C.capIncidenceMatrix ℝ e v)
          0)) =
        (C.capIncidenceMatrix ℝ *ᵥ φ_c) e₀ := by
      simp only [Matrix.mulVec, dotProduct, φ_c]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have he_single : (∑ e : E(C.capSubgraph),
          Pi.single (M := fun _ ↦ ℝ) e₀ 1 e * C.capIncidenceMatrix ℝ e v) =
          C.capIncidenceMatrix ℝ e₀ v := by
        rw [Finset.sum_eq_single e₀]
        · simp
        · intro e _ hne
          simp [Pi.single_eq_of_ne hne]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [he_single, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      split_ifs <;> ring
    rw [hrew] at hq
    exact hq
  let φ_g : V(C.graph) → ℝ := fun v ↦ φ_c ⟨v.1, C.vertexSet_capSubgraph.symm.subset v.2⟩
  have hφ_c_island : ∀ (K : C.capShuntedIslands) {u : α} (hu : u ∈ K.1)
      (huC : u ∈ V(C.capSubgraph)), φ_c ⟨u, huC⟩ = cExt K := by
    intro K u hu huC
    dsimp [φ_c]
    rw [Finset.sum_eq_single K]
    · split_ifs
      rfl
    · intro K' _ hne
      have hu_not : u ∉ K'.1 := fun huK' ↦
        hne (Subtype.ext (hpart.eq_of_mem K'.2 K.2 huK' hu))
      split_ifs
      rfl
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hedge : ∀ {e : β} {u w : α}, C.graph.IsLink e u w →
      ∀ (hu : u ∈ V(C.graph)) (hw : w ∈ V(C.graph)), φ_g ⟨u, hu⟩ = φ_g ⟨w, hw⟩ := by
    intro e u w hlink hu hw
    by_cases heC : e ∈ C.capEdges
    · have hlinkC : C.capSubgraph.IsLink e u w := ⟨heC, hlink⟩
      let eC : E(C.capSubgraph) := ⟨e, C.edgeSet_capSubgraph.symm.subset heC⟩
      have he0 := congrFun hker eC
      rw [C.capIncidenceMatrix_def, fullIncidenceMatrix_mulVec_apply, Pi.zero_apply,
        sub_eq_zero] at he0
      rcases hlinkC.eq_and_eq_or_eq_and_eq (C.capOrientation.isLink eC) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he0.symm
      · exact he0
    · have heI : e ∈ C.indEdges := ⟨hlink.edge_mem, heC⟩
      have huI : u ∈ V(C.indSubgraph) := C.vertexSet_indSubgraph.symm.subset hu
      obtain ⟨K, hK, huK⟩ := hpart.exists_mem huI
      have hwK : w ∈ K :=
        (C.inductive_edge_endpoints_mem_capShuntedIsland heI hlink hK).mp huK
      dsimp [φ_g]
      rw [hφ_c_island ⟨K, hK⟩ huK _, hφ_c_island ⟨K, hK⟩ hwK _]
  have hconst : ∀ u w : V(C.graph), φ_g u = φ_g w := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (C.connected.reachable hx hy)
    induction p with
    | nil => rfl
    | @cons x₁ y₁ z₁ e h p ih =>
      exact (hedge h h.left_mem h.right_mem).trans (ih h.right_mem hy)
  obtain ⟨v₀, hv₀⟩ := hpart.nonempty_of_mem K₀.2
  have hv₀G : v₀ ∈ V(C.graph) := C.vertexSet_indSubgraph.subset (hpart.subset_vertexSet K₀.2 hv₀)
  have hφ₀ : φ_g ⟨v₀, hv₀G⟩ = 0 := by
    dsimp [φ_g]
    rw [hφ_c_island K₀ hv₀ _]
    simp [cExt]
  intro ⟨K, hK⟩
  obtain ⟨v, hv⟩ := hpart.nonempty_of_mem K.2
  have hvG : v ∈ V(C.graph) := C.vertexSet_indSubgraph.subset (hpart.subset_vertexSet K.2 hv)
  have hφv := hconst ⟨v, hvG⟩ ⟨v₀, hv₀G⟩
  rw [hφ₀] at hφv
  dsimp [φ_g] at hφv
  rw [hφ_c_island K hv _] at hφv
  simpa [cExt, hK] using hφv

/-- Exact dimension `|Γ_C| - 1` of the space spanned by the capacitively shunted island Noether
charge functionals on a connected circuit. -/
theorem finrank_span_islandNoetherChargeLinear (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (islandNoetherChargeLinear C))) =
      Fintype.card C.capShuntedIslands - 1 := by
  classical
  obtain ⟨v₀⟩ := C.connected.nonempty.to_subtype
  have hv₀I : v₀.1 ∈ V(C.indSubgraph) := C.vertexSet_indSubgraph.symm.subset v₀.2
  obtain ⟨K₀_set, hK₀_mem, _⟩ := C.isVertexPartition_capShuntedIslands.exists_mem hv₀I
  let K₀ : C.capShuntedIslands := ⟨K₀_set, hK₀_mem⟩
  let f : {K : C.capShuntedIslands // K ≠ K₀} → ((E(C.capSubgraph) → ℝ) →ₗ[ℝ] ℝ) :=
    fun K ↦ islandNoetherChargeLinear C K.1
  have hspan : Submodule.span ℝ (Set.range (islandNoetherChargeLinear C)) =
      Submodule.span ℝ (Set.range f) := by
    refine le_antisymm ?_ (Submodule.span_mono (by rintro _ ⟨K, rfl⟩; exact ⟨K.1, rfl⟩))
    rw [Submodule.span_le]
    rintro _ ⟨K, rfl⟩
    by_cases hK : K = K₀
    · rw [hK]
      have hsum : islandNoetherChargeLinear C K₀ +
          ∑ K' : {K' : C.capShuntedIslands // K' ≠ K₀}, islandNoetherChargeLinear C K'.1 = 0 := by
        refine LinearMap.ext fun q ↦ ?_
        change islandNoetherChargeLinear C K₀ q +
          (∑ K' : {K' : C.capShuntedIslands // K' ≠ K₀}, islandNoetherChargeLinear C K'.1) q = 0
        rw [LinearMap.sum_apply]
        simp only [islandNoetherChargeLinear_apply]
        have htot := sum_islandNoetherCharge_eq_zero C q
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ K₀)] at htot
        have herase : (∑ K' ∈ Finset.univ.erase K₀, islandNoetherCharge C q K') =
            ∑ K' : {K' : C.capShuntedIslands // K' ≠ K₀}, islandNoetherCharge C q K'.1 := by
          refine Finset.sum_bij (fun K' hK' ↦ ⟨K', (Finset.mem_erase.mp hK').1⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun K' _ ↦ ⟨K'.1, Finset.mem_erase.mpr ⟨K'.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rwa [herase] at htot
      have heq : islandNoetherChargeLinear C K₀ =
          -∑ K' : {K' : C.capShuntedIslands // K' ≠ K₀}, f K' :=
        eq_neg_of_add_eq_zero_left hsum
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun K' _ ↦
        Submodule.subset_span (Set.mem_range_self K'))
    · exact Submodule.subset_span ⟨⟨K, hK⟩, rfl⟩
  rw [hspan, finrank_span_eq_card (linearIndependent_islandNoetherCharge_subtype C K₀)]
  let eSplit : {K : C.capShuntedIslands // K ≠ K₀} ⊕ Unit ≃ C.capShuntedIslands :=
    { toFun := fun | Sum.inl K => K.1 | Sum.inr () => K₀
      invFun := fun K ↦ if h : K = K₀ then Sum.inr () else Sum.inl ⟨K, h⟩
      left_inv := fun
        | Sum.inl K => by
          dsimp only
          split_ifs with h
          · exact absurd h K.2
          · rfl
        | Sum.inr () => by simp
      right_inv := fun K ↦ by
        dsimp only
        split_ifs with h
        · exact h.symm
        · rfl }
  have hcard := Fintype.card_congr eSplit
  rw [Fintype.card_sum, Fintype.card_unit] at hcard
  omega

end CapacitivelyShuntedIslands

end Papers.arxiv_2304_08531
