module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Głowacki, Leon Loveridge, James
   Waldron, "Quantum Reference Frames on Finite Homogeneous Spaces", arXiv:2302.05354 (v1),
   https://arxiv.org/abs/2302.05354. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05354.Relativisation

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Restriction Map and Frame Conditioning

This module formalizes Section 3, Subsection 3.2 (*Restriction map*) of
*Quantum Reference Frames on Finite Homogeneous Spaces* (`arXiv:2302.05354v1`) by Jan Głowacki,
Leon Loveridge, and James Waldron, under standard Lean axioms.

## Main declarations

* `rightSliceCLM`, `restrictionMap`, `restrictionMap_mapL`, `restrictionMap_one`,
  `restrictionMapState`, `restrictionMapState_mapL`, `restrictionMapState_one`:
  the frame-conditioning restriction map $\Gamma_\omega : B(\mathcal{H}_{\mathcal{S}} \otimes
  L^2(X)) \to B(\mathcal{H}_{\mathcal{S}})$, its defining action $\Gamma_\omega(A \otimes B) =
  \mathrm{tr}(\omega B) A$ (Equation `\eqref{eq:res1}`), unitality on states, and its action on
  abstract states $\omega \in \mathcal{S}(B(L^2(X)))$.
* `hilbertTensorOrthonormalBasis`, `trace_comp_restrictionMap`, `eq_restrictionMap_iff_trace`:
  the product orthonormal basis on $\mathcal{H}_{\mathcal{S}} \otimes L^2(X)$ and the trace-duality
  characterization $\mathrm{tr}[\rho \Gamma_\omega(T)] = \mathrm{tr}[(\rho \otimes \omega) T]$
  (noting the minor typographical slip in `file.tex` line 498 writing "states $\rho$ on
  $B(L^2(X))$" where $\rho$ acts on $\mathcal{H}_{\mathcal{S}}$).
* `restrictionMapCP`, `restrictionMap_completelyPositive`, `isPOVM_comp_restrictionMap`,
  `exists_isPVM_not_isPVM_comp_restrictionMap`:
  complete positivity of $\Gamma_\omega$ for every positive operator $\omega \ge 0$, preservation
  of POVMs under composition $\Gamma_\omega \circ Q$, and a concrete counterexample showing that
  $\Gamma_\omega \circ Q$ need not be sharp when $Q$ is a PVM.
* `conjStabilizerEquiv`, `restrictionMap_canonicalProj_yenOp_of_smul`,
  `restrictionMap_canonicalProj_yenOp`, `restrictionMap_canonicalProj_smul_yenOp`,
  `restrictionMap_canonicalProj_yenOp_diag_comm`, `groupTwirl`,
  `groupTwirl_mem_invariantSubalgebra`, `groupTwirl_surjective`,
  `restrictionMap_yenOp_of_invariant`, `restrictionMap_maxMixedState_yenOp`,
  `restrictionMap_pureProj_constVec_yenOp`:
  all four items of **Proposition 3 (`prop:2.2`)**, including the isomorphism
  $B(\mathcal{H}_{\mathcal{S}})^{G_x} \simeq_{\star} B(\mathcal{H}_{\mathcal{S}})^{G_{g \cdot x}}$,
  commutativity of the restriction/relativisation square, and equality of
  $\Gamma_{\frac{1}{d}\mathbb{I}} \circ \yen_x$ and $\Gamma_{P_{\mathbf{1}}} \circ \yen_x$ with
  the surjective $G$-twirl $B(\mathcal{H}_{\mathcal{S}})^{G_x} \to B(\mathcal{H}_{\mathcal{S}})^G$.

## Source correspondence

* `file.tex` (`arXiv:2302.05354v1`), Section 3.2 (*Restriction
  map*):
  - Eq. `\eqref{eq:res1}` & trace duality: `restrictionMap`, `restrictionMap_mapL`,
    `restrictionMapState`, `trace_comp_restrictionMap`, `eq_restrictionMap_iff_trace`.
  - Complete positivity & POVM/PVM composition remark: `restrictionMapCP`,
    `restrictionMap_completelyPositive`, `isPOVM_comp_restrictionMap`,
    `exists_isPVM_not_isPVM_comp_restrictionMap`.
  - Proposition 3 (`\label{prop:2.2}`):
    - Item 1: `restrictionMap_canonicalProj_yenOp`.
    - Item 2: `conjStabilizerEquiv`, `restrictionMap_canonicalProj_smul_yenOp`.
    - Item 3: `restrictionMap_canonicalProj_yenOp_diag_comm`.
    - Item 4: `groupTwirl`, `groupTwirl_surjective`, `restrictionMap_yenOp_of_invariant`,
      `restrictionMap_maxMixedState_yenOp`, `restrictionMap_pureProj_constVec_yenOp`.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder CStarAlgebra InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2302_05354

/-! ### Definition of the Restriction Map `Gamma_ω` and Equation `\eqref{eq:res1}` -/

section RestrictionDefinition

variable {H_S X : Type*} [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [CompleteSpace H_S]
  [Fintype X]

/-- Bounded linear slice operator `T ↦ (id ⊗ ω_{u, v})(T)` on `B(H_S ⊗ L²(X))`. -/
noncomputable def rightSliceCLM (u v : l2Space X) :
    (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) →L[ℂ]
      (H_S →L[ℂ] H_S) :=
  LinearMap.mkContinuous
    { toFun := fun T => HilbertTensor.rightSlice u v T
      map_add' := fun T₁ T₂ => HilbertTensor.rightSlice_add u v T₁ T₂
      map_smul' := fun c T => HilbertTensor.rightSlice_smul c u v T }
    (‖u‖ * ‖v‖)
    (fun T => by
      calc
        ‖HilbertTensor.rightSlice u v T‖ ≤ ‖T‖ * ‖u‖ * ‖v‖ :=
          HilbertTensor.norm_rightSlice_le u v T
        _ = ‖u‖ * ‖v‖ * ‖T‖ := by ring)

@[simp]
theorem rightSliceCLM_apply (u v : l2Space X)
    (T : HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) :
    rightSliceCLM u v T = HilbertTensor.rightSlice u v T := rfl

variable [DecidableEq X]

/-- The restriction (frame-conditioning) map
`Γ_ω : B(H_S ⊗ L²(X)) →L[ℂ] B(H_S)` attached to `ω ∈ B(L²(X))`. -/
noncomputable def restrictionMap (ω : l2Space X →L[ℂ] l2Space X) :
    (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) →L[ℂ]
      (H_S →L[ℂ] H_S) :=
  ∑ y : X, ∑ z : X,
    ⟪basisVec z, ω (basisVec y)⟫_ℂ • rightSliceCLM (basisVec y) (basisVec z)

theorem restrictionMap_def (ω : l2Space X →L[ℂ] l2Space X) :
    restrictionMap (H_S := H_S) ω =
      ∑ y : X, ∑ z : X,
        ⟪basisVec z, ω (basisVec y)⟫_ℂ • rightSliceCLM (basisVec y) (basisVec z) := by
  unfold restrictionMap; rfl

@[simp]
theorem restrictionMap_apply (ω : l2Space X →L[ℂ] l2Space X)
    (T : HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) :
    restrictionMap ω T =
      ∑ y : X, ∑ z : X,
        ⟪basisVec z, ω (basisVec y)⟫_ℂ • HilbertTensor.rightSlice (basisVec y) (basisVec z) T := by
  rw [restrictionMap_def]
  simp only [sum_apply, smul_apply, rightSliceCLM_apply]

/-- Trace of an operator on `L²(X)` expressed in the standard indicator basis `(δ_z)_{z ∈ X}`. -/
theorem trace_l2Space_eq_sum (T : l2Space X →L[ℂ] l2Space X) :
    LinearMap.trace ℂ (l2Space X) T.toLinearMap =
      ∑ z : X, ⟪basisVec z, T (basisVec z)⟫_ℂ := by
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap (basisVecOrthonormalBasis X)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [basisVecOrthonormalBasis_apply]

/-- On pure tensor operators `A ⊗ B`, `Γ_ω(A ⊗ B) = tr(ω B) A`. -/
theorem restrictionMap_mapL (ω : l2Space X →L[ℂ] l2Space X)
    (A : H_S →L[ℂ] H_S) (B : l2Space X →L[ℂ] l2Space X) :
    restrictionMap ω (HilbertTensor.mapL A B) =
      LinearMap.trace ℂ (l2Space X) (ω ∘L B).toLinearMap • A := by
  rw [restrictionMap_apply]
  have hterm : ∀ y z : X,
      ⟪basisVec z, ω (basisVec y)⟫_ℂ •
        HilbertTensor.rightSlice (basisVec y) (basisVec z) (HilbertTensor.mapL A B) =
      (⟪basisVec z, ω (basisVec y)⟫_ℂ * ⟪basisVec y, B (basisVec z)⟫_ℂ) • A := by
    intro y z
    rw [HilbertTensor.rightSlice_mapL, smul_smul]
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  rw [trace_l2Space_eq_sum (ω ∘L B), Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hB : B (basisVec z) = ∑ y : X, ⟪basisVec y, B (basisVec z)⟫_ℂ • basisVec y := by
    simpa only [inner_basisVec_left] using (sum_smul_basisVec (B (basisVec z))).symm
  calc
    ∑ y : X, ⟪basisVec z, ω (basisVec y)⟫_ℂ * ⟪basisVec y, B (basisVec z)⟫_ℂ
        = ∑ y : X, ⟪basisVec y, B (basisVec z)⟫_ℂ * ⟪basisVec z, ω (basisVec y)⟫_ℂ :=
          Finset.sum_congr rfl fun y _ => mul_comm _ _
    _ = ⟪basisVec z, ω (∑ y : X, ⟪basisVec y, B (basisVec z)⟫_ℂ • basisVec y)⟫_ℂ := by
          simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    _ = ⟪basisVec z, (ω ∘L B) (basisVec z)⟫_ℂ := by rw [← hB]; rfl

/-- Evaluation of `restrictionMap ω` on `tensorOpStarAlgEquiv (A ⊗ₜ B)`. -/
theorem restrictionMap_tensorOpStarAlgEquiv_tmul (ω : l2Space X →L[ℂ] l2Space X)
    (A : H_S →L[ℂ] H_S) (B : l2Space X →L[ℂ] l2Space X) :
    restrictionMap ω (tensorOpStarAlgEquiv (A ⊗ₜ[ℂ] B)) =
      LinearMap.trace ℂ (l2Space X) (ω ∘L B).toLinearMap • A := by
  rw [tensorOpStarAlgEquiv_tmul, restrictionMap_mapL]

/-- `Γ_ω` is unital (`Γ_ω(1) = 1`) whenever `tr(ω) = 1` (in particular for every state `ω`). -/
theorem restrictionMap_one {ω : l2Space X →L[ℂ] l2Space X}
    (hω : LinearMap.trace ℂ (l2Space X) ω.toLinearMap = 1) :
    restrictionMap ω (1 : HilbertTensor ℂ H_S (l2Space X) →L[ℂ]
      HilbertTensor ℂ H_S (l2Space X)) = 1 := by
  rw [← HilbertTensor.mapL_one_one, restrictionMap_mapL]
  have hcomp : (ω ∘L (1 : l2Space X →L[ℂ] l2Space X)) = ω := by ext v; rfl
  rw [hcomp, hω, one_smul]

/-- Restriction map `Γ_ω` for an abstract state `ω ∈ TauCeti.stateSpace (B(L²(X)))`, defined via
its Riesz density operator. -/
noncomputable def restrictionMapState (ω : TauCeti.stateSpace (l2Space X →L[ℂ] l2Space X)) :
    (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) →L[ℂ]
      (H_S →L[ℂ] H_S) :=
  restrictionMap ((densityOpEquivStateSpace (l2Space X)).symm ω).1

/-- On pure tensor operators `A ⊗ B`, `Γ_ω(A ⊗ B) = ω(B) A` for any state `ω`. -/
theorem restrictionMapState_mapL (ω : TauCeti.stateSpace (l2Space X →L[ℂ] l2Space X))
    (A : H_S →L[ℂ] H_S) (B : l2Space X →L[ℂ] l2Space X) :
    restrictionMapState ω (HilbertTensor.mapL A B) = ω.1 B • A := by
  unfold restrictionMapState
  rw [restrictionMap_mapL]
  congr 1
  have happly := densityOpEquivStateSpace_apply (l2Space X)
    ((densityOpEquivStateSpace (l2Space X)).symm ω) B
  rw [(densityOpEquivStateSpace (l2Space X)).apply_symm_apply ω] at happly
  exact happly.symm

/-- `restrictionMapState ω` is unital (`Γ_ω(1) = 1`) for every state `ω`. -/
theorem restrictionMapState_one (ω : TauCeti.stateSpace (l2Space X →L[ℂ] l2Space X)) :
    restrictionMapState ω (1 : HilbertTensor ℂ H_S (l2Space X) →L[ℂ]
      HilbertTensor ℂ H_S (l2Space X)) = 1 :=
  restrictionMap_one ((densityOpEquivStateSpace (l2Space X)).symm ω).2.2

end RestrictionDefinition

/-! ### Product Orthonormal Basis and Trace-Duality Characterization -/

section TraceDuality

variable {H_S X : Type*} [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [CompleteSpace H_S]
  [Fintype X] [DecidableEq X]

omit [CompleteSpace H_S] in
/-- Orthonormality of the product family `(b_i ⊗ δ_x)_{(i, x) ∈ ι × X}`. -/
theorem orthonormal_tmul_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H_S) :
    Orthonormal ℂ (fun p : ι × X => HilbertTensor.tmul ℂ (b p.1) (basisVec p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  simp only [HilbertTensor.inner_tmul, orthonormal_iff_ite.mp b.orthonormal,
    orthonormal_iff_ite.mp (orthonormal_basisVec X), Prod.mk.injEq]
  by_cases hi : i₁ = i₂ <;> by_cases hx : x₁ = x₂ <;> simp [hi, hx]

omit [CompleteSpace H_S] in
/-- Triviality of the orthogonal complement of `span { b_i ⊗ δ_x }`. -/
theorem orthogonal_span_tmul_basis_eq_bot {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H_S) :
    (Submodule.span ℂ
      (Set.range (fun p : ι × X => HilbertTensor.tmul ℂ (b p.1) (basisVec p.2))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [Submodule.mem_orthogonal] at hw
  have hbasis : ∀ (i : ι) (x : X),
      ⟪HilbertTensor.tmul ℂ (b i) (basisVec x), w⟫_ℂ = 0 := fun i x =>
    hw _ (Submodule.subset_span ⟨(i, x), rfl⟩)
  have hleft : ∀ (ξ : H_S) (x : X),
      ⟪HilbertTensor.tmul ℂ ξ (basisVec x), w⟫_ℂ = 0 := by
    intro ξ x
    have hξ : ξ = ∑ i : ι, ⟪b i, ξ⟫_ℂ • b i := by
      simpa only [b.repr_apply_apply] using (b.sum_repr ξ).symm
    have htmul : HilbertTensor.tmul ℂ ξ (basisVec x) =
        ∑ i : ι, ⟪b i, ξ⟫_ℂ • HilbertTensor.tmul ℂ (b i) (basisVec x) := by
      calc
        HilbertTensor.tmul ℂ ξ (basisVec x)
            = HilbertTensor.tmulLeft ℂ (basisVec x) (∑ i : ι, ⟪b i, ξ⟫_ℂ • b i) := by
              rw [← hξ, HilbertTensor.tmulLeft_apply]
        _ = ∑ i : ι, ⟪b i, ξ⟫_ℂ • HilbertTensor.tmul ℂ (b i) (basisVec x) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, HilbertTensor.tmulLeft_apply]
    rw [htmul, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_left, hbasis i x, mul_zero]
  refine HilbertTensor.ext_inner_tmul_left fun ξ f => ?_
  rw [inner_zero_right]
  have hf : f = ∑ x : X, ⟪basisVec x, f⟫_ℂ • basisVec x := by
    simpa only [inner_basisVec_left] using (sum_smul_basisVec f).symm
  have htmul : HilbertTensor.tmul ℂ ξ f =
      ∑ x : X, ⟪basisVec x, f⟫_ℂ • HilbertTensor.tmul ℂ ξ (basisVec x) := by
    calc
      HilbertTensor.tmul ℂ ξ f
          = HilbertTensor.tmulRight ℂ ξ (∑ x : X, ⟪basisVec x, f⟫_ℂ • basisVec x) := by
            rw [← hf, HilbertTensor.tmulRight_apply]
      _ = ∑ x : X, ⟪basisVec x, f⟫_ℂ • HilbertTensor.tmul ℂ ξ (basisVec x) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_smul, HilbertTensor.tmulRight_apply]
  rw [htmul, sum_inner]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [inner_smul_left, hleft ξ x, mul_zero]

omit [CompleteSpace H_S] in
/-- Product orthonormal basis `(b_i ⊗ δ_x)_{(i, x) ∈ ι × X}` on `H_S ⊗ L²(X)`. -/
noncomputable def hilbertTensorOrthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H_S) :
    OrthonormalBasis (ι × X) ℂ (HilbertTensor ℂ H_S (l2Space X)) :=
  OrthonormalBasis.mkOfOrthogonalEqBot (orthonormal_tmul_basis b)
    (orthogonal_span_tmul_basis_eq_bot b)

omit [CompleteSpace H_S] in
@[simp]
theorem hilbertTensorOrthonormalBasis_apply {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H_S) (i : ι) (x : X) :
    hilbertTensorOrthonormalBasis b (i, x) = HilbertTensor.tmul ℂ (b i) (basisVec x) := by
  unfold hilbertTensorOrthonormalBasis
  rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]

omit [CompleteSpace H_S] [DecidableEq X] in
/-- Trace of a tensor product operator `C ⊗ D` on `H_S ⊗ L²(X)` factorizes as `tr(C) * tr(D)`. -/
theorem trace_mapL [FiniteDimensional ℂ H_S]
    (C : H_S →L[ℂ] H_S) (D : l2Space X →L[ℂ] l2Space X) :
    LinearMap.trace ℂ (HilbertTensor ℂ H_S (l2Space X)) (HilbertTensor.mapL C D).toLinearMap =
      LinearMap.trace ℂ H_S C.toLinearMap * LinearMap.trace ℂ (l2Space X) D.toLinearMap := by
  classical
  let b := stdOrthonormalBasis ℂ H_S
  rw [LinearMap.trace_eq_sum_inner (HilbertTensor.mapL C D).toLinearMap
        (hilbertTensorOrthonormalBasis b),
    LinearMap.trace_eq_sum_inner C.toLinearMap b,
    trace_l2Space_eq_sum D,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hilbertTensorOrthonormalBasis_apply]
  change ⟪HilbertTensor.tmul ℂ (b i) (basisVec x),
      HilbertTensor.mapL C D (HilbertTensor.tmul ℂ (b i) (basisVec x))⟫_ℂ =
    ⟪b i, C (b i)⟫_ℂ * ⟪basisVec x, D (basisVec x)⟫_ℂ
  rw [HilbertTensor.mapL_tmul, HilbertTensor.inner_tmul]

/-- Trace-duality identity for `Γ_ω`:
`tr(ρ Γ_ω(T)) = tr((ρ ⊗ ω) T)` for all `ρ ∈ B(H_S)`, `ω ∈ B(L²(X))`, and `T ∈ B(H_S ⊗ L²(X))`. -/
theorem trace_comp_restrictionMap [FiniteDimensional ℂ H_S]
    (ρ : H_S →L[ℂ] H_S) (ω : l2Space X →L[ℂ] l2Space X)
    (T : HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) :
    LinearMap.trace ℂ H_S (ρ ∘L restrictionMap ω T).toLinearMap =
      LinearMap.trace ℂ (HilbertTensor ℂ H_S (l2Space X))
        (HilbertTensor.mapL ρ ω ∘L T).toLinearMap := by
  have hmapL : ∀ (A : H_S →L[ℂ] H_S) (B : l2Space X →L[ℂ] l2Space X),
      LinearMap.trace ℂ H_S (ρ ∘L restrictionMap ω (HilbertTensor.mapL A B)).toLinearMap =
        LinearMap.trace ℂ (HilbertTensor ℂ H_S (l2Space X))
          (HilbertTensor.mapL ρ ω ∘L HilbertTensor.mapL A B).toLinearMap := by
    intro A B
    rw [restrictionMap_mapL, ← HilbertTensor.mapL_comp, trace_mapL]
    have hcomp : (ρ ∘L (LinearMap.trace ℂ (l2Space X) (ω ∘L B).toLinearMap • A)) =
        LinearMap.trace ℂ (l2Space X) (ω ∘L B).toLinearMap • (ρ ∘L A) := by
      ext v; simp
    rw [hcomp, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, mul_comm]
  have hcomp_sum1 : ∀ (s : Finset X) (f : X → (H_S →L[ℂ] H_S)),
      ρ ∘L (∑ y ∈ s, f y) = ∑ y ∈ s, ρ ∘L f y := by
    intro s f; ext v; simp [sum_apply, map_sum]
  have hcomp_sum2 : ∀ (s : Finset X)
      (f : X → (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X))),
      HilbertTensor.mapL ρ ω ∘L (∑ y ∈ s, f y) = ∑ y ∈ s, HilbertTensor.mapL ρ ω ∘L f y := by
    intro s f; ext v; simp [sum_apply, map_sum]
  rw [← hilbertTensorOp_eq_sum_mapL T]
  have hlhs : LinearMap.trace ℂ H_S
      (ρ ∘L restrictionMap ω (∑ y : X, ∑ z : X,
        HilbertTensor.mapL (HilbertTensor.rightSlice (basisVec y) (basisVec z) T)
          (ketBra (basisVec y) (basisVec z)))).toLinearMap =
      ∑ y : X, ∑ z : X, LinearMap.trace ℂ H_S
        (ρ ∘L restrictionMap ω (HilbertTensor.mapL
          (HilbertTensor.rightSlice (basisVec y) (basisVec z) T)
          (ketBra (basisVec y) (basisVec z)))).toLinearMap := by
    rw [map_sum, hcomp_sum1, ContinuousLinearMap.toLinearMap_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_sum, hcomp_sum1, ContinuousLinearMap.toLinearMap_sum, map_sum]
  have hrhs : LinearMap.trace ℂ (HilbertTensor ℂ H_S (l2Space X))
      (HilbertTensor.mapL ρ ω ∘L (∑ y : X, ∑ z : X,
        HilbertTensor.mapL (HilbertTensor.rightSlice (basisVec y) (basisVec z) T)
          (ketBra (basisVec y) (basisVec z)))).toLinearMap =
      ∑ y : X, ∑ z : X, LinearMap.trace ℂ (HilbertTensor ℂ H_S (l2Space X))
        (HilbertTensor.mapL ρ ω ∘L HilbertTensor.mapL
          (HilbertTensor.rightSlice (basisVec y) (basisVec z) T)
          (ketBra (basisVec y) (basisVec z))).toLinearMap := by
    rw [hcomp_sum2, ContinuousLinearMap.toLinearMap_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hcomp_sum2, ContinuousLinearMap.toLinearMap_sum, map_sum]
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => hmapL _ _

/-- Uniqueness of `Γ_ω(T)` from trace duality against all density operators `ρ` on `H_S`. -/
theorem eq_restrictionMap_iff_trace [FiniteDimensional ℂ H_S]
    (ω : l2Space X →L[ℂ] l2Space X)
    (T : HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X))
    (S : H_S →L[ℂ] H_S) :
    S = restrictionMap ω T ↔
      ∀ ρ : H_S →L[ℂ] H_S, IsDensityOp ρ →
        LinearMap.trace ℂ H_S (ρ ∘L S).toLinearMap =
          LinearMap.trace ℂ (HilbertTensor ℂ H_S (l2Space X))
            (HilbertTensor.mapL ρ ω ∘L T).toLinearMap := by
  refine ⟨fun hS ρ _ => hS ▸ trace_comp_restrictionMap ρ ω T, fun h => ?_⟩
  have hquad : ∀ v : H_S, ⟪v, S v⟫_ℂ = ⟪v, restrictionMap ω T v⟫_ℂ := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · let u : H_S := ((‖v‖ : ℝ)⁻¹ : ℂ) • v
      have hu : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hpure : IsDensityOp (pureProj u) := (isPureDensityOp_pureProj hu).isDensityOp
      have htr_eq : ∀ R : H_S →L[ℂ] H_S,
          LinearMap.trace ℂ H_S (pureProj u ∘L R).toLinearMap = ⟪u, R u⟫_ℂ := by
        intro R
        rw [← ContinuousLinearMap.mul_def, ContinuousLinearMap.toLinearMap_mul,
          LinearMap.trace_mul_comm, ← ContinuousLinearMap.toLinearMap_mul,
          ContinuousLinearMap.mul_def, trace_mul_pureProj R hu]
      have htr := (h (pureProj u) hpure).trans (trace_comp_restrictionMap (pureProj u) ω T).symm
      rw [htr_eq S, htr_eq (restrictionMap ω T)] at htr
      have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • u := by
        simp only [u, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), Complex.ofReal_one, one_smul]
      rw [hv_eq]
      simp only [map_smul, inner_smul_left, inner_smul_right, htr]
  exact ContinuousLinearMap.eq_of_diagonal S (restrictionMap ω T) hquad

end TraceDuality

/-! ### Complete Positivity and Action on POVMs/PVMs -/

section CompletePositivity

variable {H_S X : Type*} [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [CompleteSpace H_S]
  [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private lemma adjoint_tmulLeft_tmul (u : l2Space X) (η : H_S) (f : l2Space X) :
    (HilbertTensor.tmulLeft ℂ u).adjoint (HilbertTensor.tmul ℂ η f) =
      ⟪u, f⟫_ℂ • η := by
  apply ext_inner_left ℂ
  intro ξ
  rw [ContinuousLinearMap.adjoint_inner_right, HilbertTensor.tmulLeft_apply,
    HilbertTensor.inner_tmul, inner_smul_right, mul_comm]

private lemma tmulLeft_comp_comp_adjoint_tmulLeft (x₀ : X) (S : H_S →L[ℂ] H_S) :
    HilbertTensor.tmulLeft ℂ (basisVec x₀) ∘L S ∘L
        (HilbertTensor.tmulLeft ℂ (basisVec x₀)).adjoint =
      HilbertTensor.mapL S (canonicalProj x₀) := by
  refine HilbertTensor.hom_ext fun η f => ?_
  simp only [ContinuousLinearMap.comp_apply, adjoint_tmulLeft_tmul, map_smul,
    HilbertTensor.tmulLeft_apply, HilbertTensor.mapL_tmul, canonicalProj_apply,
    inner_basisVec_left, HilbertTensor.tmul_smul]

private lemma sum_rightSlice_sqrt_eq_restrictionMap
    {ω : l2Space X →L[ℂ] l2Space X} (hω : 0 ≤ ω)
    (T : HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) :
    (∑ w : X, HilbertTensor.rightSlice (CFC.sqrt ω (basisVec w)) (CFC.sqrt ω (basisVec w)) T) =
      restrictionMap ω T := by
  let R : l2Space X →L[ℂ] l2Space X := CFC.sqrt ω
  have hR_sa : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ω)
  have hR_sq : R * R = ω := CFC.sqrt_mul_sqrt_self ω hω
  have hterm : ∀ w : X,
      HilbertTensor.rightSlice (R (basisVec w)) (R (basisVec w)) T =
        ∑ y : X, ∑ z : X,
          (star ⟪basisVec y, R (basisVec w)⟫_ℂ * ⟪basisVec z, R (basisVec w)⟫_ℂ) •
            HilbertTensor.rightSlice (basisVec y) (basisVec z) T := by
    intro w
    have hRw : R (basisVec w) = ∑ y : X, ⟪basisVec y, R (basisVec w)⟫_ℂ • basisVec y := by
      simpa only [inner_basisVec_left] using (sum_smul_basisVec (R (basisVec w))).symm
    have hexpand1 : ∀ (s : Finset X) (v : l2Space X),
        HilbertTensor.rightSlice (∑ y ∈ s, ⟪basisVec y, R (basisVec w)⟫_ℂ • basisVec y) v T =
          ∑ y ∈ s, star ⟪basisVec y, R (basisVec w)⟫_ℂ •
            HilbertTensor.rightSlice (basisVec y) v T := by
      intro s v
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, HilbertTensor.rightSlice_add_left,
          HilbertTensor.rightSlice_smul_left, ih]
    have hexpand2 : ∀ (y : X) (s : Finset X),
        HilbertTensor.rightSlice (basisVec y)
          (∑ z ∈ s, ⟪basisVec z, R (basisVec w)⟫_ℂ • basisVec z) T =
          ∑ z ∈ s, ⟪basisVec z, R (basisVec w)⟫_ℂ •
            HilbertTensor.rightSlice (basisVec y) (basisVec z) T := by
      intro y s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, HilbertTensor.rightSlice_add_mid,
          HilbertTensor.rightSlice_smul_mid, ih]
    calc
      HilbertTensor.rightSlice (R (basisVec w)) (R (basisVec w)) T
          = HilbertTensor.rightSlice
              (∑ y : X, ⟪basisVec y, R (basisVec w)⟫_ℂ • basisVec y) (R (basisVec w)) T := by
            nth_rw 1 [hRw]
      _ = ∑ y : X, star ⟪basisVec y, R (basisVec w)⟫_ℂ •
            HilbertTensor.rightSlice (basisVec y) (R (basisVec w)) T :=
            hexpand1 Finset.univ (R (basisVec w))
      _ = ∑ y : X, star ⟪basisVec y, R (basisVec w)⟫_ℂ •
            HilbertTensor.rightSlice (basisVec y)
              (∑ z : X, ⟪basisVec z, R (basisVec w)⟫_ℂ • basisVec z) T :=
            Finset.sum_congr rfl fun y _ =>
              congrArg (fun v => star ⟪basisVec y, R (basisVec w)⟫_ℂ •
                HilbertTensor.rightSlice (basisVec y) v T) hRw
      _ = ∑ y : X, ∑ z : X,
            (star ⟪basisVec y, R (basisVec w)⟫_ℂ * ⟪basisVec z, R (basisVec w)⟫_ℂ) •
              HilbertTensor.rightSlice (basisVec y) (basisVec z) T := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hexpand2 y Finset.univ, Finset.smul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [smul_smul]
  have hcomm1 :
      (∑ w : X, ∑ y : X, ∑ z : X,
        (star ⟪basisVec y, R (basisVec w)⟫_ℂ * ⟪basisVec z, R (basisVec w)⟫_ℂ) •
          HilbertTensor.rightSlice (basisVec y) (basisVec z) T) =
      ∑ y : X, ∑ w : X, ∑ z : X,
        (star ⟪basisVec y, R (basisVec w)⟫_ℂ * ⟪basisVec z, R (basisVec w)⟫_ℂ) •
          HilbertTensor.rightSlice (basisVec y) (basisVec z) T := Finset.sum_comm
  have hsum_w :
      (∑ w : X, HilbertTensor.rightSlice (CFC.sqrt ω (basisVec w)) (CFC.sqrt ω (basisVec w)) T) =
      ∑ w : X, ∑ y : X, ∑ z : X,
        (star ⟪basisVec y, R (basisVec w)⟫_ℂ * ⟪basisVec z, R (basisVec w)⟫_ℂ) •
          HilbertTensor.rightSlice (basisVec y) (basisVec z) T :=
    Finset.sum_congr rfl fun w _ => hterm w
  rw [hsum_w, hcomm1, restrictionMap_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcomm2 :
      (∑ w : X, ∑ z : X,
        (star ⟪basisVec y, R (basisVec w)⟫_ℂ * ⟪basisVec z, R (basisVec w)⟫_ℂ) •
          HilbertTensor.rightSlice (basisVec y) (basisVec z) T) =
      ∑ z : X, ∑ w : X,
        (star ⟪basisVec y, R (basisVec w)⟫_ℂ * ⟪basisVec z, R (basisVec w)⟫_ℂ) •
          HilbertTensor.rightSlice (basisVec y) (basisVec z) T := Finset.sum_comm
  rw [hcomm2]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hinner_w : ∀ w : X,
      star ⟪basisVec y, R (basisVec w)⟫_ℂ * ⟪basisVec z, R (basisVec w)⟫_ℂ =
        ⟪basisVec z, R (basisVec w)⟫_ℂ * ⟪basisVec w, R (basisVec y)⟫_ℂ := by
    intro w
    rw [mul_comm]
    congr 1
    rw [Complex.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hR_sa.star_eq]
  simp_rw [hinner_w]
  have hRy : R (basisVec y) = ∑ w : X, ⟪basisVec w, R (basisVec y)⟫_ℂ • basisVec w := by
    simpa only [inner_basisVec_left] using (sum_smul_basisVec (R (basisVec y))).symm
  calc
    ∑ w : X, ⟪basisVec z, R (basisVec w)⟫_ℂ * ⟪basisVec w, R (basisVec y)⟫_ℂ
        = ⟪basisVec z, R (∑ w : X, ⟪basisVec w, R (basisVec y)⟫_ℂ • basisVec w)⟫_ℂ := by
          simp only [map_sum, map_smul, inner_sum, inner_smul_right]
          exact Finset.sum_congr rfl fun w _ => mul_comm _ _
    _ = ⟪basisVec z, (R * R) (basisVec y)⟫_ℂ := by rw [← hRy]; rfl
    _ = ⟪basisVec z, ω (basisVec y)⟫_ℂ := by rw [hR_sq]

private lemma conjugate_star_nonneg_restrict {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) (d : A) :
    0 ≤ star d * a * d := by
  have hsq : star (CFC.sqrt a) * CFC.sqrt a = a := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)).star_eq, CFC.sqrt_mul_sqrt_self a]
  calc
    0 ≤ star (CFC.sqrt a * d) * (CFC.sqrt a * d) := star_mul_self_nonneg _
    _ = star d * (star (CFC.sqrt a) * CFC.sqrt a) * d := by
          rw [star_mul]; simp only [mul_assoc]
    _ = star d * a * d := by rw [hsq]

/-- For every positive operator `ω ≥ 0` on `L²(X)` (in particular every state),
the restriction map `Γ_ω : B(H_S ⊗ L²(X)) → B(H_S)` is completely positive
(`CompletelyPositiveMap`). -/
noncomputable def restrictionMapCP {ω : l2Space X →L[ℂ] l2Space X} (hω : 0 ≤ ω) :
    (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) →CP
      (H_S →L[ℂ] H_S) where
  toLinearMap := (restrictionMap ω).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    rcases isEmpty_or_nonempty X with hemp | hne
    · have hzero : M.map (restrictionMap ω).toLinearMap = 0 := by
        apply CStarMatrix.ext; intro i j
        rw [CStarMatrix.map_apply, CStarMatrix.zero_apply]
        change restrictionMap ω (M i j) = 0
        rw [restrictionMap_apply]
        exact Finset.sum_eq_zero fun y _ => hemp.elim y
      rw [hzero]
    · let x₀ : X := Classical.choice hne
      let B := HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)
      let A := H_S →L[ℂ] H_S
      let κ : A →⋆ₙₐ[ℂ] B :=
        { toFun := fun S => HilbertTensor.mapL S (canonicalProj x₀)
          map_mul' := fun S₁ S₂ => by
            change HilbertTensor.mapL (S₁ * S₂) (canonicalProj x₀) =
              HilbertTensor.mapL S₁ (canonicalProj x₀) * HilbertTensor.mapL S₂ (canonicalProj x₀)
            rw [← HilbertTensor.mapL_mul S₁ S₂ (canonicalProj x₀) (canonicalProj x₀),
              canonicalProj_idem]
          map_zero' := by simp
          map_add' := fun S₁ S₂ => HilbertTensor.mapL_add_left S₁ S₂ (canonicalProj x₀)
          map_smul' := fun c S => HilbertTensor.mapL_smul_left c S (canonicalProj x₀)
          map_star' := fun S => by
            have hproj_sa : star (canonicalProj x₀) = canonicalProj x₀ :=
              (isSelfAdjoint_pureProj (basisVec x₀)).star_eq
            change HilbertTensor.mapL (star S) (canonicalProj x₀) =
              star (HilbertTensor.mapL S (canonicalProj x₀))
            rw [HilbertTensor.star_mapL S (canonicalProj x₀), hproj_sa] }
      have hκ_inj_base : Function.Injective κ := by
        intro S₁ S₂ hS
        have hslice := congrArg (HilbertTensor.rightSlice (basisVec x₀) (basisVec x₀)) hS
        simp only [κ, NonUnitalStarAlgHom.coe_mk, HilbertTensor.rightSlice_mapL,
          canonicalProj_apply, inner_basisVec_left, basisVec_apply, ↓reduceIte,
          one_smul] at hslice
        exact hslice
      let κ_mat : CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) B :=
        { toFun := fun P => CStarMatrix.ofMatrix (Matrix.of fun i j => κ (P i j))
          map_mul' := fun P Q => by
            apply CStarMatrix.ext; intro i j
            simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
              map_sum, map_mul]
          map_zero' := by
            apply CStarMatrix.ext; intro i j
            simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.zero_apply]
          map_add' := fun P Q => by
            apply CStarMatrix.ext; intro i j
            simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply]
          map_smul' := fun c P => by
            apply CStarMatrix.ext; intro i j
            simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply, map_smul]
          map_star' := fun P => by
            apply CStarMatrix.ext; intro i j
            rw [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.star_apply,
              CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_star] }
      have hκ_inj : Function.Injective κ_mat := by
        intro P Q hPQ
        apply CStarMatrix.ext; intro i j
        exact hκ_inj_base (congr_fun (congr_fun hPQ i) j)
      rw [← NonUnitalStarAlgHom.map_le_map_iff κ_mat hκ_inj, map_zero]
      let R : l2Space X →L[ℂ] l2Space X := CFC.sqrt ω
      let W : X → B := fun w =>
        HilbertTensor.tmulLeft ℂ (basisVec x₀) ∘L
          (HilbertTensor.tmulLeft ℂ (R (basisVec w))).adjoint
      let D : X → CStarMatrix (Fin k) (Fin k) B := fun w =>
        CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k => star (W w))
      have hdecomp : κ_mat (M.map (restrictionMap ω).toLinearMap) =
          ∑ w : X, star (D w) * M * D w := by
        apply CStarMatrix.ext; intro i j
        have hlhs : κ_mat (M.map (restrictionMap ω).toLinearMap) i j =
            HilbertTensor.mapL (restrictionMap ω (M i j)) (canonicalProj x₀) := rfl
        rw [hlhs, ← sum_rightSlice_sqrt_eq_restrictionMap hω (M i j)]
        have hmap_sum : ∀ s : Finset X,
            HilbertTensor.mapL
              (∑ w ∈ s, HilbertTensor.rightSlice (R (basisVec w)) (R (basisVec w)) (M i j))
              (canonicalProj x₀) =
            ∑ w ∈ s, HilbertTensor.mapL
              (HilbertTensor.rightSlice (R (basisVec w)) (R (basisVec w)) (M i j))
              (canonicalProj x₀) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a t ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, HilbertTensor.mapL_add_left, ih]
        rw [hmap_sum]
        have hentry : ∀ (s : Finset X) (f : X → CStarMatrix (Fin k) (Fin k) B),
            (∑ w ∈ s, f w) i j = ∑ w ∈ s, f w i j := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, CStarMatrix.add_apply, ih]
        rw [hentry]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hmul_entry : (star (D w) * M * D w) i j = W w * M i j * star (W w) := by
          change (∑ r : Fin k, (∑ q : Fin k, star (D w q i) * M q r) * D w r j) = _
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single i]
            · have hDii : D w i i = star (W w) := Matrix.diagonal_apply_eq _ i
              have hDjj : D w j j = star (W w) := Matrix.diagonal_apply_eq _ j
              rw [hDii, hDjj, star_star]
            · intro q _ hqi
              have hDqi : D w q i = 0 := Matrix.diagonal_apply_ne _ hqi
              rw [hDqi, star_zero, zero_mul]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro r _ hrj
            have hDrj : D w r j = 0 := Matrix.diagonal_apply_ne _ hrj
            rw [hDrj, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hmul_entry]
        have hW_star : star (W w) =
            HilbertTensor.tmulLeft ℂ (R (basisVec w)) ∘L
              (HilbertTensor.tmulLeft ℂ (basisVec x₀)).adjoint := by
          dsimp only [W]
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
            ContinuousLinearMap.adjoint_adjoint]
        rw [hW_star]
        change HilbertTensor.mapL
            (HilbertTensor.rightSlice (R (basisVec w)) (R (basisVec w)) (M i j))
            (canonicalProj x₀) =
          HilbertTensor.tmulLeft ℂ (basisVec x₀) ∘L
            (HilbertTensor.tmulLeft ℂ (R (basisVec w))).adjoint ∘L M i j ∘L
            (HilbertTensor.tmulLeft ℂ (R (basisVec w)) ∘L
              (HilbertTensor.tmulLeft ℂ (basisVec x₀)).adjoint)
        rw [← tmulLeft_comp_comp_adjoint_tmulLeft x₀]
        simp only [HilbertTensor.rightSlice_def, ContinuousLinearMap.comp_assoc]
      rw [hdecomp]
      exact Finset.sum_nonneg fun w _ => conjugate_star_nonneg_restrict hM (D w)

theorem restrictionMap_completelyPositive {ω : l2Space X →L[ℂ] l2Space X} (hω : 0 ≤ ω)
    (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k)
      (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)))
    (hM : 0 ≤ M) :
    0 ≤ M.map (restrictionMap ω).toLinearMap :=
  (restrictionMapCP hω).map_cstarMatrix_nonneg' k M hM

/-- Composition `Γ_ω ∘ Q` of the restriction map for a state `ω` with a POVM `Q` on
`H_S ⊗ L²(X)` yields a POVM on `H_S`. -/
theorem isPOVM_comp_restrictionMap {Y : Type*} [Fintype Y]
    {ω : l2Space X →L[ℂ] l2Space X} (hω : IsDensityOp ω)
    {Q : Y → (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X))}
    (hQ : IsPOVM Q) :
    IsPOVM (fun y => restrictionMap ω (Q y)) :=
  ⟨fun y => map_nonneg (restrictionMapCP (H_S := H_S) hω.1) (hQ.1 y), by
    rw [← map_sum, hQ.2, restrictionMap_one hω.2]⟩

/-- `Γ_ω` does not preserve PVMs in general: for the maximally mixed state
`ω = (1/2) • 1` on `L²(Bool)` and the sharp PVM `Q(b) = 1 ⊗ P_b` on `ℂ ⊗ L²(Bool)`,
`Γ_ω ∘ Q` is unsharp (`(1/2) • 1`, not a projection). -/
theorem exists_isPVM_not_isPVM_comp_restrictionMap :
    ∃ (ω : l2Space Bool →L[ℂ] l2Space Bool)
      (Q : Bool → (HilbertTensor ℂ ℂ (l2Space Bool) →L[ℂ] HilbertTensor ℂ ℂ (l2Space Bool))),
      IsDensityOp ω ∧ IsPVM Q ∧ ¬ IsPVM (fun b => restrictionMap ω (Q b)) := by
  let ω := maxMixedState Bool
  let Q : Bool → (HilbertTensor ℂ ℂ (l2Space Bool) →L[ℂ] HilbertTensor ℂ ℂ (l2Space Bool)) :=
    fun b => HilbertTensor.mapL (1 : ℂ →L[ℂ] ℂ) (canonicalProj b)
  refine ⟨ω, Q, isDensityOp_maxMixedState Bool, ⟨fun b => ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · have h1 : (1 : ℂ →L[ℂ] ℂ) ∘L 1 = 1 := rfl
      rw [IsIdempotentElem, ContinuousLinearMap.mul_def, ← HilbertTensor.mapL_comp,
        h1, ← ContinuousLinearMap.mul_def, canonicalProj_idem]
    · have hproj_sa : star (canonicalProj b) = canonicalProj b :=
        (isSelfAdjoint_pureProj (basisVec b)).star_eq
      rw [IsSelfAdjoint, HilbertTensor.star_mapL (1 : ℂ →L[ℂ] ℂ) (canonicalProj b),
        star_one, hproj_sa]
  · have hsum : (∑ b : Bool, HilbertTensor.mapL (1 : ℂ →L[ℂ] ℂ) (canonicalProj b)) =
        HilbertTensor.mapL (1 : ℂ →L[ℂ] ℂ) (∑ b : Bool, canonicalProj b) := by
      simp [HilbertTensor.mapL_add_right]
    rw [hsum, sum_canonicalProj, HilbertTensor.mapL_one_one]
  · intro hpvm
    have hproj := (hpvm.1 true).isIdempotentElem
    dsimp only at hproj
    have hval : restrictionMap ω (Q true) = ((2 : ℝ)⁻¹ : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
      dsimp only [ω, Q]
      rw [restrictionMap_mapL, maxMixedState_def]
      have hcomp : (((Fintype.card Bool : ℝ)⁻¹ : ℂ) • (1 : l2Space Bool →L[ℂ] l2Space Bool)) ∘L
          canonicalProj true = ((2 : ℝ)⁻¹ : ℂ) • canonicalProj true := by
        ext v; simp
      rw [hcomp, ContinuousLinearMap.toLinearMap_smul, map_smul, trace_canonicalProj,
        smul_eq_mul, mul_one]
    rw [IsIdempotentElem, hval] at hproj
    have heval := DFunLike.congr_fun hproj (1 : ℂ)
    change ((2 : ℝ)⁻¹ : ℂ) • (((2 : ℝ)⁻¹ : ℂ) • (1 : ℂ)) = ((2 : ℝ)⁻¹ : ℂ) • (1 : ℂ) at heval
    simp only [smul_eq_mul] at heval
    norm_num at heval

end CompletePositivity

/-! ### Proposition 3 (`prop:2.2`): Restriction of Relativised Observables -/

section Proposition3

variable {G H_S X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
  [Fintype X] [DecidableEq X]
  [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [CompleteSpace H_S]

/-- Conjugation `A ↦ U_S(g) A U_S(g)*` gives a unital `⋆`-algebra isomorphism
`B(H_S)^{G_x} ≃⋆ₐ[ℂ] B(H_S)^{G_{g • x}}`. -/
noncomputable def conjStabilizerEquiv (U_S : G →* unitary (H_S →L[ℂ] H_S)) (g : G) (x : X) :
    invariantSubalgebra U_S (MulAction.stabilizer G x) ≃⋆ₐ[ℂ]
      invariantSubalgebra U_S (MulAction.stabilizer G (g • x)) :=
  conjUnitaryEquivInvariant U_S U_S
    (MulAction.stabilizer G x) (MulAction.stabilizer G (g • x)) (U_S g)
    (fun h₂ hh₂ =>
      ⟨g⁻¹ * h₂ * g,
        by
          rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
            MulAction.mem_stabilizer_iff.mp hh₂, inv_smul_smul],
        by
          have hu : (U_S g).1 * star (U_S g).1 = 1 :=
            congrArg Subtype.val (Unitary.mul_star_self (U_S g))
          rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul,
            ← Unitary.coe_star]
          calc
            (U_S g).1 * (star (U_S g).1 * (U_S h₂).1 * (U_S g).1) * star (U_S g).1
                = ((U_S g).1 * star (U_S g).1) * (U_S h₂).1 * ((U_S g).1 * star (U_S g).1) := by
                  simp only [mul_assoc]
            _ = (U_S h₂).1 := by rw [hu, one_mul, mul_one]⟩)
    (fun h₁ hh₁ =>
      ⟨g * h₁ * g⁻¹,
        by
          rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul,
            MulAction.mem_stabilizer_iff.mp hh₁],
        by
          rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul]
          rfl⟩)

omit [MulAction.IsPretransitive G X] [Fintype X] [DecidableEq X] in
@[simp]
theorem conjStabilizerEquiv_apply (U_S : G →* unitary (H_S →L[ℂ] H_S)) (g : G) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    (conjStabilizerEquiv U_S g x A).1 = conjAction U_S g A.1 := by
  rw [conjStabilizerEquiv, conjUnitaryEquivInvariant_apply, conjAction_apply]

/-- General formula for `Γ_{P_y}(yen_x(A))`: if `s • x = y`, then `Γ_{P_y}(yen_x(A)) = s • A`. -/
theorem restrictionMap_canonicalProj_yenOp_of_smul (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (x y : X) (s : G) (hs : s • x = y)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    restrictionMap (canonicalProj y) (yenOp U_S x A) = conjAction U_S s A.1 := by
  let sec : X → G := fun z => if z = y then s else (MulAction.exists_smul_eq G x z).choose
  have hsec : ∀ z : X, sec z • x = z := fun z => by
    dsimp only [sec]
    split_ifs with hz
    · subst hz; exact hs
    · exact (MulAction.exists_smul_eq G x z).choose_spec
  rw [yenOp_eq_sum_orbit U_S x A sec hsec, map_sum]
  have hterm : ∀ z : X,
      restrictionMap (canonicalProj y)
        (HilbertTensor.mapL (conjAction U_S (sec z) A.1) (canonicalProj z)) =
      if z = y then conjAction U_S s A.1 else 0 := by
    intro z
    rw [restrictionMap_mapL]
    by_cases hzy : z = y
    · subst hzy
      have hidem : (canonicalProj z ∘L canonicalProj z) = canonicalProj z := canonicalProj_idem z
      rw [hidem, trace_canonicalProj z, one_smul]
      simp [sec]
    · have hmul0 : (canonicalProj y ∘L canonicalProj z) = 0 :=
        canonicalProj_mul_of_ne (Ne.symm hzy)
      rw [hmul0, ContinuousLinearMap.toLinearMap_zero, map_zero, zero_smul]
      simp [hzy]
  simp_rw [hterm]
  simp

/-- Localised restriction at `P_x` recovers `A`: `Γ_{P_x}(yen_x(A)) = A` for all
`A ∈ B(H_S)^{G_x}`. -/
theorem restrictionMap_canonicalProj_yenOp (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    restrictionMap (canonicalProj x) (yenOp U_S x A) = A.1 := by
  rw [restrictionMap_canonicalProj_yenOp_of_smul U_S x x 1 (one_smul G x) A, map_one]
  rfl

/-- Map-composition form of `Γ_{P_x} ∘ yen_x = id` on `B(H_S)^{G_x}`. -/
theorem restrictionMap_canonicalProj_comp_yen (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X) :
    (fun A : invariantSubalgebra U_S (MulAction.stabilizer G x) =>
      (⟨restrictionMap (canonicalProj x) (yen U_S x A).1, by
        rw [yen_coe, restrictionMap_canonicalProj_yenOp]
        exact A.2⟩ : invariantSubalgebra U_S (MulAction.stabilizer G x))) = id := by
  funext A
  apply Subtype.ext
  change restrictionMap (canonicalProj x) (yen U_S x A).1 = (id A).1
  rw [yen_coe, restrictionMap_canonicalProj_yenOp, id_eq]

/-- Shifted localised restriction: `Γ_{P_{g • x}}(yen_x(A)) = U_S(g) A U_S(g)*`. -/
theorem restrictionMap_canonicalProj_smul_yenOp (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (g : G) (x : X) (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    restrictionMap (canonicalProj (g • x)) (yenOp U_S x A) =
      (conjStabilizerEquiv U_S g x A).1 := by
  rw [conjStabilizerEquiv_apply]
  exact restrictionMap_canonicalProj_yenOp_of_smul U_S x (g • x) g rfl A

/-- `Γ_{P_{g • x}} ∘ yen_x` equals the isomorphism
`conjStabilizerEquiv U_S g x : B(H_S)^{G_x} ≃⋆ₐ[ℂ] B(H_S)^{G_{g • x}}`. -/
theorem restrictionMap_canonicalProj_smul_comp_yen (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (g : G) (x : X) :
    (fun A : invariantSubalgebra U_S (MulAction.stabilizer G x) =>
      (⟨restrictionMap (canonicalProj (g • x)) (yen U_S x A).1, by
        rw [yen_coe, restrictionMap_canonicalProj_smul_yenOp]
        exact (conjStabilizerEquiv U_S g x A).2⟩ :
        invariantSubalgebra U_S (MulAction.stabilizer G (g • x)))) =
      conjStabilizerEquiv U_S g x := by
  funext A
  apply Subtype.ext
  change restrictionMap (canonicalProj (g • x)) (yen U_S x A).1 =
    (conjStabilizerEquiv U_S g x A).1
  rw [yen_coe, restrictionMap_canonicalProj_smul_yenOp]

/-- Commutativity of the diagram relating `Γ_{P_{g • x}} ∘ yen_x`, `U_S(g)(-)U_S(g)*`, and
`Γ_{P_{g • x}} ∘ yen_{g • x} = id`. -/
theorem restrictionMap_canonicalProj_yenOp_diag_comm (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (g : G) (x : X) (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    restrictionMap (canonicalProj (g • x)) (yenOp U_S (g • x) (conjStabilizerEquiv U_S g x A)) =
      restrictionMap (canonicalProj (g • x)) (yenOp U_S x A) := by
  rw [restrictionMap_canonicalProj_yenOp, restrictionMap_canonicalProj_smul_yenOp]

/-- `(Γ_{P_{g • x}} ∘ yen_{g • x}) ∘ conjStabilizerEquiv U_S g x = id ∘ (Γ_{P_{g • x}} ∘ yen_x)` as
maps `B(H_S)^{G_x} → B(H_S)^{G_{g • x}}`. -/
theorem restrictionMap_canonicalProj_yen_diag_comm (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (g : G) (x : X) :
    ((fun B : invariantSubalgebra U_S (MulAction.stabilizer G (g • x)) =>
        (⟨restrictionMap (canonicalProj (g • x)) (yen U_S (g • x) B).1, by
          rw [yen_coe, restrictionMap_canonicalProj_yenOp]
          exact B.2⟩ : invariantSubalgebra U_S (MulAction.stabilizer G (g • x)))) ∘
      conjStabilizerEquiv U_S g x) =
      id ∘ (fun A : invariantSubalgebra U_S (MulAction.stabilizer G x) =>
        (⟨restrictionMap (canonicalProj (g • x)) (yen U_S x A).1, by
          rw [yen_coe, restrictionMap_canonicalProj_smul_yenOp]
          exact (conjStabilizerEquiv U_S g x A).2⟩ :
          invariantSubalgebra U_S (MulAction.stabilizer G (g • x)))) := by
  rw [restrictionMap_canonicalProj_comp_yen U_S (g • x),
    restrictionMap_canonicalProj_smul_comp_yen U_S g x]

section FiniteGroupTwirl

variable [Fintype G]

/-- The finite `G`-twirl operator `A ↦ (1 / |G|) ∑_{g ∈ G} U_S(g) A U_S(g)*`. -/
noncomputable def groupTwirl (U_S : G →* unitary (H_S →L[ℂ] H_S)) (A : H_S →L[ℂ] H_S) :
    H_S →L[ℂ] H_S :=
  ((Fintype.card G : ℝ)⁻¹ : ℂ) • ∑ g : G, conjAction U_S g A

theorem groupTwirl_def (U_S : G →* unitary (H_S →L[ℂ] H_S)) (A : H_S →L[ℂ] H_S) :
    groupTwirl U_S A = ((Fintype.card G : ℝ)⁻¹ : ℂ) • ∑ g : G, conjAction U_S g A := by
  unfold groupTwirl; rfl

/-- `groupTwirl U_S A` lies in the `G`-invariant subalgebra `B(H_S)^G`. -/
theorem groupTwirl_mem_invariantSubalgebra (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (A : H_S →L[ℂ] H_S) :
    groupTwirl U_S A ∈ invariantSubalgebra U_S ⊤ := by
  rw [mem_invariantSubalgebra_iff]
  intro k _
  rw [groupTwirl_def, map_smul, map_sum]
  congr 1
  have hterm : ∀ g : G, conjAction U_S k (conjAction U_S g A) = conjAction U_S (k * g) A := by
    intro g
    rw [map_mul]; rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft k) (fun g => conjAction U_S g A)

/-- `groupTwirl U_S` fixes every `G`-invariant operator `B ∈ B(H_S)^G`. -/
theorem groupTwirl_eq_of_mem_invariantSubalgebra (U_S : G →* unitary (H_S →L[ℂ] H_S))
    {B : H_S →L[ℂ] H_S} (hB : B ∈ invariantSubalgebra U_S ⊤) :
    groupTwirl U_S B = B := by
  have hne : Nonempty G := ⟨1⟩
  rw [groupTwirl_def]
  have hconst : ∀ g : G, conjAction U_S g B = B := fun g => hB g trivial
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv : ((Fintype.card G : ℝ)⁻¹ : ℂ) * (Fintype.card G : ℂ) = 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hcard, Complex.ofReal_one]
  rw [hinv, one_smul]

omit [MulAction.IsPretransitive G X] [Fintype X] [DecidableEq X] in
/-- The `G`-twirl map `B(H_S)^{G_x} → B(H_S)^G` is surjective. -/
theorem groupTwirl_surjective (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X) :
    Function.Surjective (fun A : invariantSubalgebra U_S (MulAction.stabilizer G x) =>
      (⟨groupTwirl U_S A.1, groupTwirl_mem_invariantSubalgebra U_S A.1⟩ :
        invariantSubalgebra U_S ⊤)) := by
  intro ⟨B, hB⟩
  refine ⟨⟨B, fun h _ => hB h trivial⟩, Subtype.ext ?_⟩
  exact groupTwirl_eq_of_mem_invariantSubalgebra U_S hB

/-- For every `G`-invariant density operator `ρ` on `L²(X)`, `Γ_ρ ∘ yen_x` equals the `G`-twirl. -/
theorem restrictionMap_yenOp_of_invariant (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    {ρ : l2Space X →L[ℂ] l2Space X} (hρ : IsDensityOp ρ)
    (hinv : ρ ∈ invariantSubalgebra (frameRep (G := G) (X := X)) ⊤)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    restrictionMap ρ (yenOp U_S x A) = groupTwirl U_S A.1 := by
  rw [yenOp_eq_smul_sum_group U_S x A, map_smul, map_sum, groupTwirl_def]
  have hterm : ∀ g : G,
      restrictionMap ρ
        (HilbertTensor.mapL (conjAction U_S g A.1) (canonicalProj (g • x))) =
      ((Fintype.card X : ℝ)⁻¹ : ℂ) • conjAction U_S g A.1 := by
    intro g
    rw [restrictionMap_mapL]
    congr 1
    have hprob := bornProb_canonicalProj_of_invariant (G := G) hρ hinv (g • x)
    have hswap : LinearMap.trace ℂ (l2Space X) (ρ ∘L canonicalProj (g • x)).toLinearMap =
        LinearMap.trace ℂ (l2Space X) (canonicalProj (g • x) ∘L ρ).toLinearMap := by
      rw [← ContinuousLinearMap.mul_def, ContinuousLinearMap.toLinearMap_mul,
        LinearMap.trace_mul_comm, ← ContinuousLinearMap.toLinearMap_mul,
        ContinuousLinearMap.mul_def]
    have hpos : LinearMap.trace ℂ (l2Space X) (ρ ∘L canonicalProj (g • x)).toLinearMap =
        ⟪basisVec (g • x), ρ (basisVec (g • x))⟫_ℂ :=
      trace_mul_pureProj ρ (norm_basisVec (g • x))
    have hnonneg : 0 ≤ LinearMap.trace ℂ (l2Space X) (ρ ∘L canonicalProj (g • x)).toLinearMap := by
      rw [hpos]
      exact ContinuousLinearMap.nonneg_iff_isPositive.mp hρ.1 |>.inner_nonneg_right _
    have him : (LinearMap.trace ℂ (l2Space X) (ρ ∘L canonicalProj (g • x)).toLinearMap).im = 0 :=
      (Complex.le_def.mp hnonneg).2.symm
    have hre : (LinearMap.trace ℂ (l2Space X) (ρ ∘L canonicalProj (g • x)).toLinearMap).re =
        (Fintype.card X : ℝ)⁻¹ := by
      rw [hswap]
      simpa only [bornProb_def, RCLike.re_to_complex] using hprob
    rw [← Complex.ofReal_inv]
    exact Complex.ext (hre.trans (Complex.ofReal_re _).symm) (him.trans (Complex.ofReal_im _).symm)
  simp_rw [hterm, ← Finset.smul_sum, smul_smul]
  congr 1
  have hcard := card_mul_stabilizer G x
  have hprod : ((Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹) =
      (Fintype.card G : ℝ)⁻¹ := by
    rw [← mul_inv, mul_comm, ← Nat.cast_mul, hcard]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal hprod

/-- `Γ_{(1/d) 𝕀} ∘ yen_x` equals the `G`-twirl. -/
theorem restrictionMap_maxMixedState_yenOp
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    restrictionMap (maxMixedState X) (yenOp U_S x A) = groupTwirl U_S A.1 := by
  have : Nonempty X := ⟨x⟩
  exact restrictionMap_yenOp_of_invariant U_S x (isDensityOp_maxMixedState X)
    (maxMixedState_mem_invariantSubalgebra G X ⊤) A

/-- `Γ_{P_𝟏} ∘ yen_x` equals the `G`-twirl. -/
theorem restrictionMap_pureProj_constVec_yenOp
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    restrictionMap (pureProj (constVec X)) (yenOp U_S x A) = groupTwirl U_S A.1 := by
  have : Nonempty X := ⟨x⟩
  exact restrictionMap_yenOp_of_invariant U_S x
    ⟨pureProj_nonneg (constVec X), trace_pureProj (constVec_ne_zero X)⟩
    (pureProj_constVec_mem_invariantSubalgebra G X ⊤) A

end FiniteGroupTwirl

end Proposition3

end Papers.arxiv_2302_05354
