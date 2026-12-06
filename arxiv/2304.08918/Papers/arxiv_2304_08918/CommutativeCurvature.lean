module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwalombota Ilwale, "Symmetric
   $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology", arXiv:2304.08918v1,
   https://arxiv.org/abs/2304.08918v1. Original paper copyright (c) 2023 Kwalombota Ilwale,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08918.Curvature
public import Papers.arxiv_2304_08918.CommutativeAlgebras

/-!
# $(\sigma,\tau)$-Lie algebras and curvature on commutative $(\sigma,\tau)$-algebras

Second half of Section 6.2 of Kwalombota Ilwale, *Symmetric $(\sigma,\tau)$-algebras and
$(\sigma,\tau)$-Hochschild cohomology* (arXiv:2304.08918):

* `divAlgTangentEquiv`, `divLieR`, `divLieAlgebra`, `divLieAlgebra_bracket`:
  $(\sigma,\mathrm{id})$-Lie algebra on $T\Sigma_{\hat{g}}$ (Proposition 6.6).
* `divTangentLeftSigmaModule`: left $\Sigma_{\hat{g}}$-module structure on `DivTangentSpace`.
* `divTangentConnection`, `isSymmetric_divTangentConnection`, `eq65_counterexample`: repaired
  eq. (6.5) symmetric connection and counterexample for $\hat{g} \neq 1$.
* `divLieAlgebra_curvature_eq`, `divLieAlgebra_curvature_eq_zero_of_tauHat_eq_id`,
  `divTangentConnection_curvature_eq_zero`, `prop67_counterexample`: exact curvature formula,
  repaired Proposition 6.7 ($\hat{\tau}_1 = \mathrm{id}$), flatness, and counterexample.
* `divTangentGammaConnection`, `divTangent_remark_curvature`,
  `divTangent_remark_nonzero_curvature`: non-flat connections $\nabla_{X_f}(X_1) = \gamma(f) X_1$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_08918

open scoped TensorProduct

/-! ### Canonical identification `A ≃ₗ[K] TΣ_{\hat{g}}` -/

section TangentEquiv

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A]
  {σ τ : A →ₐ[K] A} {gHat : A}

/-- Canonical `K`-linear isomorphism `A ≃ₗ[K] (sigmaTauAlgebraDiv ...).tangentSpace` sending
`f` to `S.tangentVec f`. -/
noncomputable def divAlgTangentEquiv (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) :
    A ≃ₗ[K]
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace :=
  ((divTangentSpaceEquivA hreg hdvd).restrictScalars K).trans
    (DivTangentSpace.toTangentSpaceEquiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd)

/-- Definitional characterization of `divAlgTangentEquiv`. -/
theorem divAlgTangentEquiv_def (hreg : IsRegularPair σ τ) (hdvd : ∀ a : A, gHat ∣ τ a - σ a) :
    divAlgTangentEquiv hreg hdvd = ((divTangentSpaceEquivA hreg hdvd).restrictScalars K).trans
      (DivTangentSpace.toTangentSpaceEquiv
        (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) := by rfl

/-- Evaluating `divAlgTangentEquiv hreg hdvd` at `f` produces `S.tangentVec f`. -/
@[simp] theorem divAlgTangentEquiv_apply (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f : A) :
    divAlgTangentEquiv hreg hdvd f =
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec f := by
  rw [divAlgTangentEquiv_def, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    divTangentSpaceEquivA_apply, DivTangentSpace.toTangentSpaceEquiv_vec]

/-- Evaluating `(divAlgTangentEquiv hreg hdvd).symm` at `S.tangentVec f` recovers `f`. -/
@[simp] theorem divAlgTangentEquiv_symm_tangentVec (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f : A) :
    (divAlgTangentEquiv hreg hdvd).symm ((sigmaTauAlgebraDiv
      (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec f) = f :=
  (divAlgTangentEquiv hreg hdvd).symm_apply_eq.mpr (divAlgTangentEquiv_apply hreg hdvd f).symm

/-- Every element `X` of `S.tangentSpace` is `tangentVec ((divAlgTangentEquiv ...).symm X)`. -/
theorem divAlgTangentEquiv_tangentVec_symm (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a)
    (X : (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace) :
    (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec
        ((divAlgTangentEquiv hreg hdvd).symm X) = X :=
  (divAlgTangentEquiv_apply hreg hdvd _).symm.trans
    ((divAlgTangentEquiv hreg hdvd).apply_symm_apply X)

private theorem exists_tangentVec (hreg : IsRegularPair σ τ) (hdvd : ∀ a : A, gHat ∣ τ a - σ a)
    (X : (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace) :
    ∃ f : A,
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec f = X :=
  ⟨(divAlgTangentEquiv hreg hdvd).symm X, divAlgTangentEquiv_tangentVec_symm hreg hdvd X⟩

end TangentEquiv

/-! ### Proposition 6.6: $(\sigma, \mathrm{id})$-Lie algebra on $T\Sigma_{\hat{g}}$ -/

section Proposition66

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  (σ : A ≃ₐ[K] A) {gHat : A} (hreg : IsRegularPair σ.toAlgHom (AlgHom.id K A))
  (hdvd : ∀ a : A, gHat ∣ AlgHom.id K A a - σ.toAlgHom a)

/-- The involutive $K$-linear operator $R : T\Sigma_{\hat{g}} \otimes_K T\Sigma_{\hat{g}} \to
T\Sigma_{\hat{g}} \otimes_K T\Sigma_{\hat{g}}$ sending
$X_f \otimes X_g \mapsto X_{\sigma(g)} \otimes X_{\sigma^{-1}(f)}$ (Proposition 6.6). -/
noncomputable def divLieR :
    ((sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace ⊗[K]
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace) →ₗ[K]
    ((sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace ⊗[K]
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace) :=
  let e := divAlgTangentEquiv hreg hdvd
  (TensorProduct.map e.toLinearMap e.toLinearMap).comp
    (((TensorProduct.map σ.toLinearMap σ.symm.toLinearMap).comp
      (TensorProduct.comm K A A).toLinearMap).comp
      (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap))

/-- Definitional formula for `divLieR`. -/
theorem divLieR_def :
    divLieR σ hreg hdvd = let e := divAlgTangentEquiv hreg hdvd
      (TensorProduct.map e.toLinearMap e.toLinearMap).comp
        (((TensorProduct.map σ.toLinearMap σ.symm.toLinearMap).comp
          (TensorProduct.comm K A A).toLinearMap).comp
          (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap)) := by rfl

/-- Evaluating `divLieR` on `S.tangentVec f ⊗ₜ[K] S.tangentVec g` yields
`S.tangentVec (σ g) ⊗ₜ[K] S.tangentVec (σ.symm f)`. -/
@[simp] theorem divLieR_tangentVec (f g : A) :
    divLieR σ hreg hdvd
      ((sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec f ⊗ₜ[K]
        (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec g) =
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec (σ g)
        ⊗ₜ[K] (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec
          (σ.symm f) := by
  rw [divLieR_def]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    divAlgTangentEquiv_symm_tangentVec, TensorProduct.comm_tmul, AlgEquiv.toLinearMap_apply,
    divAlgTangentEquiv_apply]

/-- `divLieR` squares to the identity linear map on `TΣ_{\hat{g}} ⊗_K TΣ_{\hat{g}}`. -/
@[simp] theorem divLieR_comp_divLieR :
    (divLieR σ hreg hdvd).comp (divLieR σ hreg hdvd) = LinearMap.id := by
  apply TensorProduct.ext'; intro X Y
  obtain ⟨f, rfl⟩ := exists_tangentVec hreg hdvd X
  obtain ⟨g, rfl⟩ := exists_tangentVec hreg hdvd Y
  simp only [LinearMap.comp_apply, LinearMap.id_apply, divLieR_tangentVec,
    AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]

/-- Applying `divLieR` twice returns the original tensor. -/
@[simp] theorem divLieR_divLieR
    (z : (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace
        ⊗[K]
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace) :
    divLieR σ hreg hdvd (divLieR σ hreg hdvd z) = z :=
  LinearMap.congr_fun (divLieR_comp_divLieR σ hreg hdvd) z

private theorem compMap_sub_divLieR_tangentVec (f g : A) :
    let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd
    let S := sigmaTauAlgebraDiv hgHat hdvd
    S.compMap (S.tangentVec f ⊗ₜ[K] S.tangentVec g -
        divLieR σ hreg hdvd (S.tangentVec f ⊗ₜ[K] S.tangentVec g)) =
      ((S.tangentVec (scaledDeltaQuot hgHat hdvd f g -
        scaledDeltaQuot hgHat hdvd (σ g) (σ.symm f)) : S.tangentSpace) : A →ₗ[K] A) := by
  dsimp only
  let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd
  let S := sigmaTauAlgebraDiv hgHat hdvd; let X₁ := deltaQuotDerivation hgHat hdvd
  ext a
  rw [divLieR_tangentVec, map_sub, LinearMap.sub_apply, S.compMap_tangentVec_tmul,
    S.compMap_tangentVec_tmul, SigmaTauAlgebra.coe_tangentVec,
    SigmaTauDerivation.toLinearMap_apply]
  simp only [S, sigmaTauAlgebraDiv_der_apply, scaledDeltaQuot_apply]
  have h1 : X₁ (g * X₁ a) = σ.toAlgHom g * X₁ (X₁ a) + X₁ g * X₁ a := by
    simpa only [AlgHom.coe_id, id_eq] using X₁.leibniz_self g (X₁ a)
  have h2 : X₁ (σ.symm f * X₁ a) = f * X₁ (X₁ a) + X₁ (σ.symm f) * X₁ a := by
    simpa only [show σ.toAlgHom (σ.symm f) = f from σ.apply_symm_apply f, AlgHom.coe_id,
      id_eq] using X₁.leibniz_self (σ.symm f) (X₁ a)
  change f * X₁ (g * X₁ a) - σ g * X₁ (σ.symm f * X₁ a) = (f * X₁ g - σ g * X₁ (σ.symm f)) * X₁ a
  rw [h1, h2, show σ.toAlgHom g = σ g from rfl]; ring

/-- Proposition 6.6 (`prop sigmatau Lie alg`): for `σ ∈ Aut_K(A)` with `(σ, id)` regular and
`gHat` dividing `(id - σ)(A)`, `(TΣ_{\hat{g}}, divLieR)` is a `(σ, id)`-Lie algebra. -/
noncomputable def divLieAlgebra :
    SigmaTauLieAlgebra (sigmaTauAlgebraDiv
      (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) where
  R := divLieR σ hreg hdvd
  R_involutive := divLieR_comp_divLieR σ hreg hdvd
  mem_tangentSpace' f g := by
    rw [compMap_sub_divLieR_tangentVec σ hreg hdvd f g]
    exact ((sigmaTauAlgebraDiv _ hdvd).tangentVec _).2

/-- The `R` operator of `divLieAlgebra σ hreg hdvd` is `divLieR σ hreg hdvd`. -/
@[simp] theorem divLieAlgebra_R :
    (divLieAlgebra σ hreg hdvd).R = divLieR σ hreg hdvd := by rfl

/-- Explicit bracket formula on `divLieAlgebra σ hreg hdvd`:
`[X_f, X_g]_R = X_{X_f(g) - X_{σ(g)}(σ⁻¹(f))}`. -/
theorem divLieAlgebra_bracket (f g : A) :
    (divLieAlgebra σ hreg hdvd).bracket
        ((sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec f)
        ((sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec g) =
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec
        (scaledDeltaQuot (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd f g -
          scaledDeltaQuot (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd (σ g) (σ.symm f)) :=
  Subtype.ext (by
    rw [SigmaTauLieAlgebra.coe_bracket_apply, divLieAlgebra_R]
    exact compMap_sub_divLieR_tangentVec σ hreg hdvd f g)

end Proposition66

/-! ### Left $\Sigma_{\hat{g}}$-module structure on $T\Sigma_{\hat{g}}$ -/

section DivTangentSigmaModule

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A]
  {σ τ : A →ₐ[K] A} {gHat : A} (hreg : IsRegularPair σ τ)
  (hdvd : ∀ a : A, gHat ∣ τ a - σ a)

/-- The canonical left `sigmaTauAlgebraDiv`-module structure on `DivTangentSpace`, with
`σ̂_a(X_f) = X_{σ(f)}` and `τ̂_a(X_f) = X_{τ(f)}`. -/
noncomputable def divTangentLeftSigmaModule :
    LeftSigmaModule
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd)
      (DivTangentSpace (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) where
  sigmaHat _ := ((divTangentSpaceEquivA hreg hdvd).restrictScalars K).toLinearMap.comp
    (σ.toLinearMap.comp ((divTangentSpaceEquivA hreg hdvd).restrictScalars K).symm.toLinearMap)
  tauHat _ := ((divTangentSpaceEquivA hreg hdvd).restrictScalars K).toLinearMap.comp
    (τ.toLinearMap.comp ((divTangentSpaceEquivA hreg hdvd).restrictScalars K).symm.toLinearMap)
  sigmaHat_smul _ _ m := by
    obtain ⟨g, rfl⟩ := m.exists_vec
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_symm_apply,
      DivTangentSpace.smul_vec, divTangentSpaceEquivA_symm_apply, AlgHom.toLinearMap_apply,
      map_mul, divTangentSpaceEquivA_apply, sigmaTauAlgebraDiv_sigma]
  tauHat_smul _ _ m := by
    obtain ⟨g, rfl⟩ := m.exists_vec
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_symm_apply,
      DivTangentSpace.smul_vec, divTangentSpaceEquivA_symm_apply, AlgHom.toLinearMap_apply,
      map_mul, divTangentSpaceEquivA_apply, sigmaTauAlgebraDiv_tau]

/-- Evaluating `(divTangentLeftSigmaModule hreg hdvd).sigmaHat a` at `vec g` gives `vec (σ g)`. -/
@[simp] theorem divTangentLeftSigmaModule_sigmaHat_vec (a g : A) :
    (divTangentLeftSigmaModule hreg hdvd).sigmaHat a
        (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd g) =
      DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd (σ g) := by
  change ((divTangentSpaceEquivA hreg hdvd).restrictScalars K) (σ (((divTangentSpaceEquivA hreg
    hdvd).restrictScalars K).symm (DivTangentSpace.vec _ hdvd g))) = _
  simp only [LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_symm_apply,
    divTangentSpaceEquivA_symm_apply, divTangentSpaceEquivA_apply]

/-- Evaluating `(divTangentLeftSigmaModule hreg hdvd).tauHat a` at `vec g` gives `vec (τ g)`. -/
@[simp] theorem divTangentLeftSigmaModule_tauHat_vec (a g : A) :
    (divTangentLeftSigmaModule hreg hdvd).tauHat a
        (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd g) =
      DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd (τ g) := by
  change ((divTangentSpaceEquivA hreg hdvd).restrictScalars K) (τ (((divTangentSpaceEquivA hreg
    hdvd).restrictScalars K).symm (DivTangentSpace.vec _ hdvd g))) = _
  simp only [LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_symm_apply,
    divTangentSpaceEquivA_symm_apply, divTangentSpaceEquivA_apply]

/-- Evaluating `(divTangentLeftSigmaModule hreg hdvd).deltaHat a` at `vec g` gives
`vec (τ g - σ g)`. -/
theorem divTangentLeftSigmaModule_deltaHat_vec (a g : A) :
    (divTangentLeftSigmaModule hreg hdvd).deltaHat a
        (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd g) =
      DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd (τ g - σ g) := by
  rw [LeftSigmaModule.deltaHat_apply, divTangentLeftSigmaModule_tauHat_vec,
    divTangentLeftSigmaModule_sigmaHat_vec, DivTangentSpace.vec_sub]

/-- When `τ = id`, `(divTangentLeftSigmaModule hreg hdvd).tauHat a` is the identity map. -/
theorem divTangentLeftSigmaModule_tauHat_eq_id (hτ : τ = AlgHom.id K A) (a : A) :
    (divTangentLeftSigmaModule hreg hdvd).tauHat a = LinearMap.id := by
  refine LinearMap.ext fun m ↦ ?_; obtain ⟨g, rfl⟩ := m.exists_vec
  rw [divTangentLeftSigmaModule_tauHat_vec, AlgHom.congr_fun hτ g, AlgHom.coe_id, id_eq,
    LinearMap.id_apply]

end DivTangentSigmaModule

section DivTangentSigmaModuleCounterexample

private def prodDiagSigma : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ) where
  toFun x := (x.1, x.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem prodDiagSigma_apply (x : ℚ × ℚ) : prodDiagSigma x = (x.1, x.1) := rfl

/-- Counterexample showing `IsRegularPair σ τ` is necessary for the `Σ_{\hat{g}}`-module
structure `σ̂(X_f) = X_{σ(f)}` on `TΣ_{\hat{g}}` (`symmetricsigmatau.tex`, L1855–1868):
on `ℚ × ℚ` with `σ(u, v) = (u, u)`, `τ = id`, and `gHat = 1`, we have `X_{(1, 0)} = 0` as a
$(\sigma,\tau)$-derivation, yet `X_{σ(1, 0)} = X_{(1, 1)} ≠ 0`. -/
theorem divTangentLeftSigmaModule_counterexample :
    ∃ (σ τ : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ)) (hgHat : IsRegular (1 : ℚ × ℚ))
      (hdvd : ∀ a : ℚ × ℚ, (1 : ℚ × ℚ) ∣ τ a - σ a) (f : ℚ × ℚ),
      scaledDeltaQuot hgHat hdvd f = 0 ∧ scaledDeltaQuot hgHat hdvd (σ f) ≠ 0 := by
  let τ : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ) := AlgHom.id ℚ (ℚ × ℚ)
  have hdvd : ∀ a : ℚ × ℚ, (1 : ℚ × ℚ) ∣ τ a - prodDiagSigma a := fun _ ↦ one_dvd _
  refine ⟨prodDiagSigma, τ, isRegular_one, hdvd, (1, 0), ?_, ?_⟩
  · apply SigmaTauDerivation.ext
    intro a
    rw [scaledDeltaQuot_apply]
    have h1 := gHat_mul_deltaQuotDerivation isRegular_one hdvd a
    rw [one_mul] at h1
    rw [h1]
    change (1, 0) * (τ a - prodDiagSigma a) = (0 : ℚ × ℚ)
    ext <;> simp [τ, prodDiagSigma_apply]
  · intro h0
    have hval := congrArg (fun X : SigmaTauDerivation ℚ (ℚ × ℚ) (ℚ × ℚ) prodDiagSigma τ ↦
      (X (0, 1)).2) h0
    rw [scaledDeltaQuot_apply] at hval
    have h1 := gHat_mul_deltaQuotDerivation isRegular_one hdvd (0, 1)
    rw [one_mul] at h1
    rw [h1] at hval
    change (prodDiagSigma (1, 0) * (τ (0, 1) - prodDiagSigma (0, 1))).2 = (0 : ℚ) at hval
    simp [prodDiagSigma_apply, τ] at hval

end DivTangentSigmaModuleCounterexample

/-! ### Eq. (6.5): repaired symmetric connection and counterexample -/

section Eq65Repaired

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A]
  {σ τ : A →ₐ[K] A} {gHat : A} (hreg : IsRegularPair σ τ)
  (hdvd : ∀ a : A, gHat ∣ τ a - σ a)

/-- The repaired symmetric left $(\sigma,\tau)$-connection on `DivTangentSpace` (eq. 6.5):
`∇_{X_f}(X_g) = X_{f * X_1(g)} = X_{X_f(g)}`, scaling by `1 / gHat` relative to the literal
unscaled formula `f • (τ̂(X_g) - σ̂(X_g))`. -/
noncomputable def divTangentConnection :
    LeftConnection
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd)
      (divTangentLeftSigmaModule hreg hdvd) where
  toLinearMap :=
    let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd
    let eT := divAlgTangentEquiv hreg hdvd
    let eM := (divTangentSpaceEquivA hreg hdvd).restrictScalars K
    LinearMap.mk₂ K
      (fun X m ↦
        DivTangentSpace.vec hgHat hdvd (eT.symm X * deltaQuotDerivation hgHat hdvd (eM.symm m)))
      (fun _ _ _ ↦ by rw [map_add, add_mul, DivTangentSpace.vec_add])
      (fun _ _ _ ↦ by rw [map_smul, Algebra.smul_mul_assoc, ← DivTangentSpace.rsmul_vec])
      (fun _ _ _ ↦ by rw [map_add, map_add, mul_add, DivTangentSpace.vec_add])
      (fun _ _ _ ↦ by
        rw [map_smul, SigmaTauDerivation.map_smul, Algebra.mul_smul_comm,
          ← DivTangentSpace.rsmul_vec])
  leibniz' f h m := by
    obtain ⟨g, rfl⟩ := m.exists_vec; dsimp only [LinearMap.mk₂_apply]
    simp only [DivTangentSpace.smul_vec, LinearEquiv.restrictScalars_symm_apply,
      divAlgTangentEquiv_symm_tangentVec, divTangentSpaceEquivA_symm_apply,
      SigmaTauDerivation.leibniz_self, mul_add, DivTangentSpace.vec_add, sigmaTauAlgebraDiv_sigma,
      sigmaTauAlgebraDiv_der_apply, divTangentLeftSigmaModule_tauHat_vec]
    congr 2 <;> ring

/-- Definitional characterization of `divTangentConnection`. -/
theorem divTangentConnection_def
    (X : (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace)
    (m : DivTangentSpace (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) :
    divTangentConnection hreg hdvd X m =
      DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd
        ((divAlgTangentEquiv hreg hdvd).symm X * deltaQuotDerivation
          (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd
          ((divTangentSpaceEquivA hreg hdvd).symm m)) := by rfl

/-- Evaluating `divTangentConnection` on `(S.tangentVec f, vec g)` yields `vec (f * X₁ g)`. -/
@[simp] theorem divTangentConnection_tangentVec_vec (f g : A) :
    divTangentConnection hreg hdvd
        ((sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec f)
        (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd g) =
      DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd
        (f * deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd g) := by
  rw [divTangentConnection_def, divAlgTangentEquiv_symm_tangentVec,
    divTangentSpaceEquivA_symm_apply]

/-- Evaluating `divTangentConnection` on `(S.tangentVec f, vec g)` equals
`vec (scaledDeltaQuot hgHat hdvd f g)`. -/
theorem divTangentConnection_tangentVec_vec_eq_scaledDeltaQuot (f g : A) :
    divTangentConnection hreg hdvd
        ((sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec f)
        (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd g) =
      DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd
        (scaledDeltaQuot (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd f g) := by
  rw [divTangentConnection_tangentVec_vec, scaledDeltaQuot_apply]

/-- `divTangentConnection hreg hdvd` is a symmetric left $(\sigma,\tau)$-connection
(eq. 6.5, repaired). -/
theorem isSymmetric_divTangentConnection : (divTangentConnection hreg hdvd).IsSymmetric := by
  rw [LeftConnection.isSymmetric_iff]; intro f h m; obtain ⟨g, rfl⟩ := m.exists_vec
  have hhg := (SigmaTauDerivation.isSymmetric_def _).mp
    (isSymmetric_deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) h g
  simp only [smul_eq_mul, op_smul_eq_mul] at hhg
  rw [DivTangentSpace.smul_vec, divTangentConnection_tangentVec_vec,
    divTangentConnection_tangentVec_vec, hhg, mul_add, DivTangentSpace.vec_add,
    sigmaTauAlgebraDiv_der_apply, sigmaTauAlgebraDiv_tau,
    divTangentLeftSigmaModule_sigmaHat_vec, DivTangentSpace.smul_vec, DivTangentSpace.smul_vec]
  congr 2 <;> ring

/-- Left $A$-linearity of `divTangentConnection` in the tangent vector slot:
`∇_{S.tangentVec (f * g)}(m) = f • ∇_{S.tangentVec g}(m)`. -/
theorem divTangentConnection_smul_tangentVec (f g : A)
    (m : DivTangentSpace (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) :
    divTangentConnection hreg hdvd
        ((sigmaTauAlgebraDiv
          (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec (f * g)) m =
      f • divTangentConnection hreg hdvd
        ((sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec g)
        m := by
  obtain ⟨h, rfl⟩ := m.exists_vec
  rw [divTangentConnection_tangentVec_vec, divTangentConnection_tangentVec_vec,
    DivTangentSpace.smul_vec, mul_assoc]

/-- When `gHat = 1`, `divTangentConnection` agrees with the literal eq. (6.5) formula
`f • (τ̂(vec g) - σ̂(vec g))`. -/
theorem divTangentConnection_eq_eq65_of_gHat_eq_one (hg : gHat = 1) (f g : A) :
    divTangentConnection hreg hdvd
        ((sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec f)
        (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd g) =
      f • ((divTangentLeftSigmaModule hreg hdvd).tauHat f
          (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd g) -
        (divTangentLeftSigmaModule hreg hdvd).sigmaHat f
          (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd g)) := by
  have hquot : deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd g =
      τ g - σ g := (one_mul _).symm.trans ((congrArg (· * deltaQuotDerivation
    (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd g) hg.symm).trans
    (gHat_mul_deltaQuotDerivation _ hdvd g))
  rw [divTangentConnection_tangentVec_vec, hquot, divTangentLeftSigmaModule_tauHat_vec,
    divTangentLeftSigmaModule_sigmaHat_vec, ← DivTangentSpace.vec_sub, DivTangentSpace.smul_vec]

/-- When `(σ, τ)` is strongly regular, `divTangentConnection` is the unique symmetric left
$(\sigma,\tau)$-connection on `DivTangentSpace` (recovering Corollary 4.12). -/
theorem divTangentConnection_eq_unique_of_stronglyRegular (hsreg : IsStronglyRegularPair σ τ)
    (conn : LeftConnection
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd)
      (divTangentLeftSigmaModule hreg hdvd))
    (hconn : conn.IsSymmetric) : conn = divTangentConnection hreg hdvd := by
  have hSreg : (sigmaTauAlgebraDiv
      (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).IsStronglyRegular := by
    rw [SigmaTauAlgebra.isStronglyRegular_iff]; intro _
    rw [sigmaTauAlgebraDiv_sigma, sigmaTauAlgebraDiv_tau]; exact hsreg
  exact LeftConnection.subsingleton_isSymmetric hSreg (isSymmetric_sigmaTauAlgebraDiv _ _) hconn
    (isSymmetric_divTangentConnection hreg hdvd)

end Eq65Repaired

section Eq65Counterexample

private theorem eq65_dilation2_dvd (a : Polynomial ℚ) :
    (-Polynomial.X) ∣ AlgHom.id ℚ (Polynomial ℚ) a - dilationAlgHom (2 : ℚ) a := by
  have h := dilation_delta_dvd (2 : ℚ) a
  rwa [show Polynomial.C (1 - (2 : ℚ)) * Polynomial.X = -Polynomial.X by
    rw [show (1 - (2 : ℚ) : ℚ) = -1 by norm_num, Polynomial.C_neg, Polynomial.C_1]; ring] at h

/-- Counterexample to the literal unscaled eq. (6.5) formula: on `ℚ[X]` with
`σ = dilationAlgHom 2`, `τ = id`, and `gHat = -X`, the literal map
`∇₀(X_f)(X_g) = f • (τ̂(X_g) - σ̂(X_g))` fails the left twisted Leibniz rule at
`f = 1`, `g = X`, `m = X_1`, so no left connection satisfies the literal eq. (6.5) formula. -/
theorem eq65_counterexample :
    ∃ (σ τ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ) (gHat : Polynomial ℚ)
      (hreg : IsRegularPair σ τ) (hdvd : ∀ a : Polynomial ℚ, gHat ∣ τ a - σ a),
      let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd
      let S := sigmaTauAlgebraDiv hgHat hdvd
      let MS := divTangentLeftSigmaModule hreg hdvd
      (∃ eq65 : S.tangentSpace →ₗ[ℚ]
          (DivTangentSpace hgHat hdvd →ₗ[ℚ] DivTangentSpace hgHat hdvd),
        (∀ f g : Polynomial ℚ,
          eq65 (S.tangentVec f) (DivTangentSpace.vec hgHat hdvd g) =
            f • (MS.tauHat f (DivTangentSpace.vec hgHat hdvd g) -
              MS.sigmaHat f (DivTangentSpace.vec hgHat hdvd g))) ∧
        eq65 (S.tangentVec 1)
            ((Polynomial.X : Polynomial ℚ) • DivTangentSpace.vec hgHat hdvd 1) ≠
          S.sigma 1 Polynomial.X • eq65 (S.tangentVec 1) (DivTangentSpace.vec hgHat hdvd 1) +
            S.der 1 Polynomial.X • MS.tauHat 1 (DivTangentSpace.vec hgHat hdvd 1)) ∧
      ¬ ∃ conn : LeftConnection S MS, ∀ f g : Polynomial ℚ,
        conn (S.tangentVec f) (DivTangentSpace.vec hgHat hdvd g) =
          f • (MS.tauHat f (DivTangentSpace.vec hgHat hdvd g) -
            MS.sigmaHat f (DivTangentSpace.vec hgHat hdvd g)) := by
  let σ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := dilationAlgHom (2 : ℚ)
  let τ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := AlgHom.id ℚ (Polynomial ℚ)
  let gHat : Polynomial ℚ := -Polynomial.X
  have hreg : IsRegularPair σ τ := isRegularPair_dilation_id (by norm_num : (2 : ℚ) ≠ 1)
  have hdvd : ∀ a : Polynomial ℚ, gHat ∣ τ a - σ a := eq65_dilation2_dvd
  let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd; let S := sigmaTauAlgebraDiv hgHat hdvd
  let MS := divTangentLeftSigmaModule hreg hdvd
  let eT := divAlgTangentEquiv hreg hdvd
  let eM := (divTangentSpaceEquivA hreg hdvd).restrictScalars ℚ
  let eq65 : S.tangentSpace →ₗ[ℚ]
      (DivTangentSpace hgHat hdvd →ₗ[ℚ] DivTangentSpace hgHat hdvd) := LinearMap.mk₂ ℚ
    (fun X m ↦ DivTangentSpace.vec hgHat hdvd (eT.symm X * (τ (eM.symm m) - σ (eM.symm m))))
    (fun _ _ _ ↦ by rw [map_add, add_mul, DivTangentSpace.vec_add])
    (fun _ _ _ ↦ by rw [map_smul, Algebra.smul_mul_assoc, ← DivTangentSpace.rsmul_vec])
    (fun _ _ _ ↦ by
      rw [map_add, map_add, map_add, add_sub_add_comm, mul_add, DivTangentSpace.vec_add])
    (fun _ _ _ ↦ by
      rw [map_smul, map_smul, map_smul, ← smul_sub, Algebra.mul_smul_comm,
        ← DivTangentSpace.rsmul_vec])
  have heq65 (f g : Polynomial ℚ) : eq65 (S.tangentVec f) (DivTangentSpace.vec hgHat hdvd g) =
      f • (MS.tauHat f (DivTangentSpace.vec hgHat hdvd g) -
        MS.sigmaHat f (DivTangentSpace.vec hgHat hdvd g)) := by
    dsimp only [eq65, LinearMap.mk₂_apply, eT, eM]
    rw [divAlgTangentEquiv_symm_tangentVec, LinearEquiv.restrictScalars_symm_apply,
      divTangentSpaceEquivA_symm_apply, divTangentLeftSigmaModule_tauHat_vec,
      divTangentLeftSigmaModule_sigmaHat_vec, ← DivTangentSpace.vec_sub, DivTangentSpace.smul_vec]
  have hX1 : deltaQuotDerivation hgHat hdvd Polynomial.X = 1 :=
    deltaQuotDerivation_unique hgHat hdvd (by
      change (-Polynomial.X) * 1 = τ Polynomial.X - σ Polynomial.X
      simp only [τ, σ, AlgHom.coe_id, id_eq, dilationAlgHom_X, mul_one, map_ofNat]; ring)
  have hneq : DivTangentSpace.vec hgHat hdvd (-Polynomial.X) ≠
      DivTangentSpace.vec hgHat hdvd (1 : Polynomial ℚ) := fun h ↦ by
    simpa using congrArg (fun p : Polynomial ℚ ↦ p.coeff 0)
      (divTangentSpace_vec_injective hreg hdvd h)
  have hlhs : eq65 (S.tangentVec 1)
      ((Polynomial.X : Polynomial ℚ) • DivTangentSpace.vec hgHat hdvd 1) =
      DivTangentSpace.vec hgHat hdvd (-Polynomial.X) := by
    rw [DivTangentSpace.smul_vec, mul_one, heq65 1 Polynomial.X,
      divTangentLeftSigmaModule_tauHat_vec, divTangentLeftSigmaModule_sigmaHat_vec,
      ← DivTangentSpace.vec_sub, one_smul]; congr 1; simp [τ, σ, map_ofNat]; ring
  have hrhs : S.sigma 1 Polynomial.X • eq65 (S.tangentVec 1) (DivTangentSpace.vec hgHat hdvd 1) +
      S.der 1 Polynomial.X • MS.tauHat 1 (DivTangentSpace.vec hgHat hdvd 1) =
      DivTangentSpace.vec hgHat hdvd 1 := by
    rw [heq65 1 1, divTangentLeftSigmaModule_tauHat_vec, divTangentLeftSigmaModule_sigmaHat_vec,
      map_one, map_one, sub_self, smul_zero, smul_zero, zero_add,
      sigmaTauAlgebraDiv_der_apply, hX1, mul_one, one_smul]
  refine ⟨σ, τ, gHat, hreg, hdvd, ⟨eq65, heq65, by rw [hlhs, hrhs]; exact hneq⟩, ?_⟩
  rintro ⟨conn, hconn⟩
  have hleib := conn.leibniz 1 Polynomial.X (DivTangentSpace.vec hgHat hdvd 1)
  rw [hconn 1 1, ← heq65 1 1, hrhs, DivTangentSpace.smul_vec, mul_one, hconn 1 Polynomial.X,
    ← heq65 1 Polynomial.X, ← mul_one (Polynomial.X : Polynomial ℚ), ← DivTangentSpace.smul_vec,
    hlhs] at hleib
  exact hneq hleib

end Eq65Counterexample

/-! ### Proposition 6.7: exact curvature identity, repaired vanishing, and counterexample -/

section Proposition67

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  (σ : A ≃ₐ[K] A) {gHat : A} (hreg : IsRegularPair σ.toAlgHom (AlgHom.id K A))
  (hdvd : ∀ a : A, gHat ∣ AlgHom.id K A a - σ.toAlgHom a)

section CurvatureZero

variable {M : Type*} [AddCommGroup M] [Module K M] [Module A M]
  {MS : LeftSigmaModule (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) M}
  (conn : LeftConnection
    (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) MS)
  (hlin : ∀ (f g : A) (m : M),
    conn ((sigmaTauAlgebraDiv
        (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec (f * g)) m =
      f • conn ((sigmaTauAlgebraDiv
        (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec g) m)

include conn hlin

private theorem der_smul_tauHat_eq (a b : A) (m : M) :
    (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).der a b •
        MS.tauHat a m =
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).der a b •
        MS.tauHat 1 m := by
  have ha (x : M) : conn ((sigmaTauAlgebraDiv _ hdvd).tangentVec a) x =
      a • conn ((sigmaTauAlgebraDiv _ hdvd).tangentVec 1) x := by
    simpa only [mul_one] using hlin a 1 x
  have h1 := conn.leibniz a b m
  rw [sigmaTauAlgebraDiv_der_apply, sigmaTauAlgebraDiv_sigma] at h1
  have h2 := ha (b • m)
  rw [conn.leibniz 1 b m, smul_add, ← mul_smul, ← mul_smul, sigmaTauAlgebraDiv_der_apply,
    sigmaTauAlgebraDiv_sigma, mul_comm a (σ.toAlgHom b), mul_smul, ← ha m, one_mul] at h2
  have h := add_left_cancel (h1.symm.trans h2)
  rwa [← sigmaTauAlgebraDiv_der_apply _ hdvd a b] at h

/-- Exact curvature formula for any left $(\sigma,\mathrm{id})$-connection on a left
$\Sigma_{\hat{g}}$-module satisfying `∇_{X_{fg}} = f • ∇_{X_g}` (Proposition 6.7, exact form):
`Curv(X_f, X_g)(m) = (X_f(g) - X_{σ(g)}(σ⁻¹(f))) • (τ̂_1(∇_{X_1}(m)) - ∇_{X_1}(m))`. -/
theorem divLieAlgebra_curvature_eq (f g : A) (m : M) :
    let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd
    let S := sigmaTauAlgebraDiv hgHat hdvd
    conn.curvature (divLieAlgebra σ hreg hdvd) (S.tangentVec f) (S.tangentVec g) m =
      (scaledDeltaQuot hgHat hdvd f g - scaledDeltaQuot hgHat hdvd (σ g) (σ.symm f)) •
        (MS.tauHat 1 (conn (S.tangentVec 1) m) - conn (S.tangentVec 1) m) := by
  dsimp only
  let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd
  let S := sigmaTauAlgebraDiv hgHat hdvd; let n := conn (S.tangentVec 1) m
  have hsingle (a : A) (x : M) : conn (S.tangentVec a) x = a • conn (S.tangentVec 1) x := by
    simpa only [mul_one] using hlin a 1 x
  rw [LeftConnection.curvature_tmul_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, divLieAlgebra_R, divLieR_tangentVec,
    LeftConnection.connCompMap_tmul_apply, divLieAlgebra_bracket, hsingle g m,
    hsingle (σ.symm f) m, conn.leibniz f g n, conn.leibniz (σ g) (σ.symm f) n, hsingle f n,
    hsingle (σ g) n, der_smul_tauHat_eq σ hreg hdvd conn hlin f g n,
    der_smul_tauHat_eq σ hreg hdvd conn hlin (σ g) (σ.symm f) n,
    hsingle (scaledDeltaQuot hgHat hdvd f g - scaledDeltaQuot hgHat hdvd (σ g) (σ.symm f)) m]
  simp only [S, sigmaTauAlgebraDiv_sigma, show ∀ x : A, σ.toAlgHom x = σ x from fun _ ↦ rfl,
    σ.apply_symm_apply, sigmaTauAlgebraDiv_der_apply, ← scaledDeltaQuot_apply, ← mul_smul,
    mul_comm (σ g) f, sub_smul, smul_sub]
  dsimp only [n]; abel

/-- Repaired Proposition 6.7 (`prop:nabla.linear.curvature.zero`): if a left
$(\sigma,\mathrm{id})$-connection satisfies `∇_{X_{fg}} = f • ∇_{X_g}` and
`MS.tauHat 1 = id`, then `conn.curvature divLieAlgebra` vanishes identically. -/
theorem divLieAlgebra_curvature_eq_zero_of_tauHat_eq_id (htauHat : ∀ m : M, MS.tauHat 1 m = m)
    (X Y : (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace)
    (m : M) : conn.curvature (divLieAlgebra σ hreg hdvd) X Y m = 0 := by
  obtain ⟨f, rfl⟩ := exists_tangentVec hreg hdvd X
  obtain ⟨g, rfl⟩ := exists_tangentVec hreg hdvd Y
  rw [divLieAlgebra_curvature_eq σ hreg hdvd conn hlin f g m, htauHat, sub_self, smul_zero]

/-- Specialization of repaired Proposition 6.7 when `MS.tauHat a = LinearMap.id` for all `a`. -/
theorem divLieAlgebra_curvature_eq_zero_of_tauHat_all_eq_id
    (htauHat : ∀ a : A, MS.tauHat a = LinearMap.id) :
    conn.curvature (divLieAlgebra σ hreg hdvd) = 0 :=
  LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦ LinearMap.ext fun m ↦
    divLieAlgebra_curvature_eq_zero_of_tauHat_eq_id σ hreg hdvd conn hlin
      (fun x ↦ by rw [htauHat 1, LinearMap.id_apply]) X Y m

end CurvatureZero

/-- Application of Proposition 6.7: `divTangentConnection` on `DivTangentSpace` is flat. -/
theorem divTangentConnection_curvature_eq_zero :
    (divTangentConnection hreg hdvd).curvature (divLieAlgebra σ hreg hdvd) = 0 :=
  divLieAlgebra_curvature_eq_zero_of_tauHat_all_eq_id σ hreg hdvd
    (divTangentConnection hreg hdvd) (divTangentConnection_smul_tangentVec hreg hdvd)
    (divTangentLeftSigmaModule_tauHat_eq_id hreg hdvd rfl)

end Proposition67

section Prop67Counterexample

/-- The polynomial shift automorphism `p(X) ↦ p(X - h)` with inverse `p(X) ↦ p(X + h)`. -/
noncomputable def shiftAlgEquiv {K : Type*} [CommRing K] (h : K) :
    Polynomial K ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom (shiftAlgHom h) (shiftAlgHom (-h))
    (by apply Polynomial.algHom_ext; simp [shiftAlgHom_X])
    (by apply Polynomial.algHom_ext; simp [shiftAlgHom_X])

/-- Definitional characterization of `shiftAlgEquiv`. -/
theorem shiftAlgEquiv_def {K : Type*} [CommRing K] (h : K) :
    (shiftAlgEquiv h).toAlgHom = shiftAlgHom h := by rfl

/-- Coercing `shiftAlgEquiv h` to `AlgHom` returns `shiftAlgHom h`. -/
@[simp] theorem shiftAlgEquiv_toAlgHom {K : Type*} [CommRing K] (h : K) :
    (shiftAlgEquiv h).toAlgHom = shiftAlgHom h := by rfl

/-- Evaluating `shiftAlgEquiv h` agrees with `shiftAlgHom h`. -/
@[simp] theorem shiftAlgEquiv_apply {K : Type*} [CommRing K] (h : K) (p : Polynomial K) :
    shiftAlgEquiv h p = shiftAlgHom h p := by rfl

/-- Coercing `(shiftAlgEquiv h).symm` to `AlgHom` returns `shiftAlgHom (-h)`. -/
@[simp] theorem shiftAlgEquiv_symm_toAlgHom {K : Type*} [CommRing K] (h : K) :
    (shiftAlgEquiv h).symm.toAlgHom = shiftAlgHom (-h) := by rfl

/-- Evaluating `(shiftAlgEquiv h).symm` agrees with `shiftAlgHom (-h)`. -/
@[simp] theorem shiftAlgEquiv_symm_apply {K : Type*} [CommRing K] (h : K) (p : Polynomial K) :
    (shiftAlgEquiv h).symm p = shiftAlgHom (-h) p := by rfl

/-- Counterexample to the unconditioned statement of Proposition 6.7: on `ℚ[X]` with
`σ = shiftAlgEquiv 1`, `τ = id`, `gHat = 1`, `M = ℚ[X]`, `σ̂_a = σ`, `τ̂_a = 2 • id`, and
`∇_X(m) = 2 • X(m)`, `∇` is a left $(\sigma,\mathrm{id})$-connection satisfying
`∇_{X_{fg}} = f • ∇_{X_g}`, yet `Curv(X_1, X_X)(X) = 2 ≠ 0`. -/
theorem prop67_counterexample :
    ∃ (σ : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ)
      (hreg : IsRegularPair σ.toAlgHom (AlgHom.id ℚ (Polynomial ℚ)))
      (hdvd : ∀ a : Polynomial ℚ,
        (1 : Polynomial ℚ) ∣ AlgHom.id ℚ (Polynomial ℚ) a - σ.toAlgHom a),
      let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd
      let S := sigmaTauAlgebraDiv hgHat hdvd
      ∃ (MS : LeftSigmaModule S (Polynomial ℚ)) (conn : LeftConnection S MS),
        (∀ (f g : Polynomial ℚ) (m : Polynomial ℚ),
          conn (S.tangentVec (f * g)) m = f • conn (S.tangentVec g) m) ∧
        conn.curvature (divLieAlgebra σ hreg hdvd)
          (S.tangentVec 1) (S.tangentVec Polynomial.X) Polynomial.X = (2 : Polynomial ℚ) ∧
        conn.curvature (divLieAlgebra σ hreg hdvd) ≠ 0 := by
  let σ : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ := shiftAlgEquiv (1 : ℚ)
  have hreg : IsRegularPair σ.toAlgHom (AlgHom.id ℚ (Polynomial ℚ)) :=
    (isStronglyRegularPair_shift_id (one_ne_zero : (1 : ℚ) ≠ 0)).isRegularPair
  have hdvd : ∀ a : Polynomial ℚ,
      (1 : Polynomial ℚ) ∣ AlgHom.id ℚ (Polynomial ℚ) a - σ.toAlgHom a := fun _ ↦ one_dvd _
  let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd; let S := sigmaTauAlgebraDiv hgHat hdvd
  let MS : LeftSigmaModule S (Polynomial ℚ) :=
    { sigmaHat := fun _ ↦ σ.toLinearMap, tauHat := fun _ ↦ (2 : ℚ) • LinearMap.id
      sigmaHat_smul := fun _ _ _ ↦ by
        dsimp only [S]; rw [sigmaTauAlgebraDiv_sigma]
        simp only [AlgEquiv.toLinearMap_apply, smul_eq_mul, map_mul]; rfl
      tauHat_smul := fun _ _ _ ↦ by
        dsimp only [S]; rw [sigmaTauAlgebraDiv_tau]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, AlgHom.coe_id, id_eq,
          Algebra.mul_smul_comm] }
  let conn : LeftConnection S MS :=
    { toLinearMap :=
        { toFun := fun X ↦ (2 : ℚ) • (X : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ)
          map_add' := fun _ _ ↦ by simp [smul_add]
          map_smul' := fun r _ ↦ by
            simp only [SetLike.val_smul, RingHom.id_apply]; apply smul_comm }
      leibniz' := fun f g m ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, MS, S]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
          SigmaTauAlgebra.coe_tangentVec, SigmaTauDerivation.toLinearMap_apply]
        rw [(sigmaTauAlgebraDiv hgHat hdvd |>.der f).leibniz_self g m]
        simp only [sigmaTauAlgebraDiv_sigma, sigmaTauAlgebraDiv_tau, AlgHom.coe_id, id_eq,
          Algebra.mul_smul_comm, smul_add] }
  have hlin (f g m : Polynomial ℚ) :
      conn (S.tangentVec (f * g)) m = f • conn (S.tangentVec g) m := by
    rw [← LeftConnection.toLinearMap_apply, ← LeftConnection.toLinearMap_apply]
    dsimp only [conn, LinearMap.coe_mk, AddHom.coe_mk, S]
    simp only [LinearMap.smul_apply, SigmaTauAlgebra.coe_tangentVec,
      SigmaTauDerivation.toLinearMap_apply, sigmaTauAlgebraDiv_der_apply, smul_eq_mul,
      Algebra.mul_smul_comm, mul_assoc]
  have hX1_X : deltaQuotDerivation hgHat hdvd Polynomial.X = 1 := by
    have hm := gHat_mul_deltaQuotDerivation hgHat hdvd Polynomial.X
    have hσX : σ.toAlgHom Polynomial.X = Polynomial.X - 1 := by
      change shiftAlgHom (1 : ℚ) Polynomial.X = _; rw [shiftAlgHom_X, Polynomial.C_1]
    rwa [one_mul, AlgHom.coe_id, id_eq, hσX, sub_sub_cancel] at hm
  have hconn1 : conn (S.tangentVec 1) Polynomial.X = (2 : Polynomial ℚ) := by
    rw [← LeftConnection.toLinearMap_apply]; dsimp only [conn, LinearMap.coe_mk, AddHom.coe_mk, S]
    rw [LinearMap.smul_apply, SigmaTauAlgebra.coe_tangentVec,
      SigmaTauDerivation.toLinearMap_apply, sigmaTauAlgebraDiv_der_apply, hX1_X, one_mul,
      Polynomial.smul_eq_C_mul, mul_one, Polynomial.C_ofNat]
  have hcurv : conn.curvature (divLieAlgebra σ hreg hdvd)
      (S.tangentVec 1) (S.tangentVec Polynomial.X) Polynomial.X = (2 : Polynomial ℚ) := by
    rw [divLieAlgebra_curvature_eq σ hreg hdvd conn hlin 1 Polynomial.X Polynomial.X]
    simp only [scaledDeltaQuot_apply, one_mul, hX1_X, map_one, SigmaTauDerivation.map_one,
      sub_zero, one_smul, MS, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hconn1, Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]; norm_num
  exact ⟨σ, hreg, hdvd, MS, conn, hlin, hcurv, fun h0 ↦ by
    simp only [h0, LinearMap.zero_apply] at hcurv; norm_num at hcurv⟩

end Prop67Counterexample

/-! ### Final remark: non-flat connections $\nabla_{X_f}(X_1) = \gamma(f) \cdot X_1$ -/

section GammaConnection

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A]
  {σ : A →ₐ[K] A} {gHat : A} (hreg : IsRegularPair σ (AlgHom.id K A))
  (hdvd : ∀ a : A, gHat ∣ AlgHom.id K A a - σ a) (γ : A →ₗ[K] A)

/-- The left $(\sigma,\mathrm{id})$-connection on `DivTangentSpace` determined by a $K$-linear map
`γ : A →ₗ[K] A` via `∇_{X_f}(X_1) = γ(f) • X_1`, given by
`∇_{X_f}(X_h) = X_{σ(h) * γ(f) + X_f(h)}` (final remark of Section 6.2). -/
noncomputable def divTangentGammaConnection :
    LeftConnection
      (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd)
      (divTangentLeftSigmaModule hreg hdvd) where
  toLinearMap :=
    let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd
    let eT := divAlgTangentEquiv hreg hdvd
    let eM := (divTangentSpaceEquivA hreg hdvd).restrictScalars K
    LinearMap.mk₂ K
      (fun X m ↦ DivTangentSpace.vec hgHat hdvd
        (σ (eM.symm m) * γ (eT.symm X) + eT.symm X * deltaQuotDerivation hgHat hdvd (eM.symm m)))
      (fun _ _ _ ↦ by simp only [map_add, mul_add, add_mul, DivTangentSpace.vec_add]; abel)
      (fun _ _ _ ↦ by
        rw [map_smul, map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add,
          ← DivTangentSpace.rsmul_vec])
      (fun _ _ _ ↦ by simp only [map_add, add_mul, mul_add, DivTangentSpace.vec_add]; abel)
      (fun _ _ _ ↦ by
        rw [map_smul, map_smul, SigmaTauDerivation.map_smul, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, ← smul_add, ← DivTangentSpace.rsmul_vec])
  leibniz' f g m := by
    obtain ⟨h, rfl⟩ := m.exists_vec; dsimp only [LinearMap.mk₂_apply]
    simp only [DivTangentSpace.smul_vec, LinearEquiv.restrictScalars_symm_apply,
      divAlgTangentEquiv_symm_tangentVec, divTangentSpaceEquivA_symm_apply, map_mul,
      SigmaTauDerivation.leibniz_self, AlgHom.coe_id, id_eq, sigmaTauAlgebraDiv_sigma,
      sigmaTauAlgebraDiv_der_apply, divTangentLeftSigmaModule_tauHat_vec,
      ← DivTangentSpace.vec_add]; congr 1; ring

/-- Definitional characterization of `divTangentGammaConnection`. -/
theorem divTangentGammaConnection_def
    (X : (sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentSpace)
    (m : DivTangentSpace (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) :
    divTangentGammaConnection hreg hdvd γ X m =
      DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd
        (σ ((divTangentSpaceEquivA hreg hdvd).symm m) *
            γ ((divAlgTangentEquiv hreg hdvd).symm X) +
          (divAlgTangentEquiv hreg hdvd).symm X * deltaQuotDerivation
            (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd
            ((divTangentSpaceEquivA hreg hdvd).symm m)) := by rfl

/-- Evaluating `divTangentGammaConnection` on `(S.tangentVec f, DivTangentSpace.vec _ hdvd h)`. -/
@[simp] theorem divTangentGammaConnection_tangentVec_vec (f h : A) :
    divTangentGammaConnection hreg hdvd γ
        ((sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec f)
        (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd h) =
      DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd
        (σ h * γ f + scaledDeltaQuot (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd f h) := by
  rw [divTangentGammaConnection_def, divAlgTangentEquiv_symm_tangentVec,
    divTangentSpaceEquivA_symm_apply, scaledDeltaQuot_apply]

/-- Evaluating `divTangentGammaConnection` on `(S.tangentVec f, vec 1)` gives `γ f • vec 1`. -/
theorem divTangentGammaConnection_tangentVec_vec_one (f : A) :
    divTangentGammaConnection hreg hdvd γ
        ((sigmaTauAlgebraDiv (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd).tangentVec f)
        (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd 1) =
      γ f • DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd 1 := by
  rw [divTangentGammaConnection_tangentVec_vec, map_one, one_mul, scaledDeltaQuot_apply,
    SigmaTauDerivation.map_one, mul_zero, add_zero, DivTangentSpace.smul_vec, mul_one]

/-- When `γ = 0`, `divTangentGammaConnection` reduces to `divTangentConnection`. -/
theorem divTangentGammaConnection_zero :
    divTangentGammaConnection hreg hdvd 0 = divTangentConnection hreg hdvd := by
  refine LeftConnection.ext_gen fun f ↦ LinearMap.ext fun m ↦ ?_; obtain ⟨h, rfl⟩ := m.exists_vec
  rw [divTangentGammaConnection_tangentVec_vec, LinearMap.zero_apply, mul_zero, zero_add,
    scaledDeltaQuot_apply, divTangentConnection_tangentVec_vec]

end GammaConnection

section GammaCurvature

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  (σ : A ≃ₐ[K] A) {gHat : A} (hreg : IsRegularPair σ.toAlgHom (AlgHom.id K A))
  (hdvd : ∀ a : A, gHat ∣ AlgHom.id K A a - σ.toAlgHom a)

/-- Explicit curvature formula for `divTangentGammaConnection hreg hdvd γ` evaluated on `vec 1`
(final remark of Section 6.2):
`Curv(X_f, X_g)(X_1) = ((σ(γ(g))γ(f) - σ(γ(σ⁻¹(f)))γ(σ(g))) + (X_f(γ(g)) - X_{σ(g)}(γ(σ⁻¹(f)))) -
γ(X_f(g) - X_{σ(g)}(σ⁻¹(f)))) • X_1`. -/
theorem divTangent_remark_curvature (γ : A →ₗ[K] A) (f g : A) :
    let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd
    let S := sigmaTauAlgebraDiv hgHat hdvd
    (divTangentGammaConnection hreg hdvd γ).curvature (divLieAlgebra σ hreg hdvd)
        (S.tangentVec f) (S.tangentVec g) (DivTangentSpace.vec hgHat hdvd 1) =
      ((σ (γ g) * γ f - σ (γ (σ.symm f)) * γ (σ g)) +
        (scaledDeltaQuot hgHat hdvd f (γ g) -
          scaledDeltaQuot hgHat hdvd (σ g) (γ (σ.symm f))) -
        γ (scaledDeltaQuot hgHat hdvd f g -
          scaledDeltaQuot hgHat hdvd (σ g) (σ.symm f))) •
        DivTangentSpace.vec hgHat hdvd 1 := by
  dsimp only
  let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd; let S := sigmaTauAlgebraDiv hgHat hdvd
  have h1 (a : A) : divTangentGammaConnection hreg hdvd γ (S.tangentVec a)
      (DivTangentSpace.vec hgHat hdvd 1) = DivTangentSpace.vec hgHat hdvd (γ a) := by
    rw [divTangentGammaConnection_tangentVec_vec_one, DivTangentSpace.smul_vec, mul_one]
  rw [LeftConnection.curvature_tmul_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, divLieAlgebra_R, divLieR_tangentVec,
    LeftConnection.connCompMap_tmul_apply, divLieAlgebra_bracket, h1, h1, h1,
    divTangentGammaConnection_tangentVec_vec, divTangentGammaConnection_tangentVec_vec,
    ← DivTangentSpace.vec_sub, ← DivTangentSpace.vec_sub, DivTangentSpace.smul_vec, mul_one]
  simp only [show ∀ x : A, σ.toAlgHom x = σ x from fun _ ↦ rfl]; congr 1; ring

/-- Concrete non-flat witness for the final remark of Section 6.2: on `ℚ[X]` with
`σ = shiftAlgEquiv 1`, `gHat = 1`, and `γ(p) = C (p.coeff 0) * X`, the connection
`divTangentGammaConnection` has non-zero curvature at `(X_1, X_X)(X_1)`. -/
theorem divTangent_remark_nonzero_curvature :
    ∃ (σ : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ)
      (hreg : IsRegularPair σ.toAlgHom (AlgHom.id ℚ (Polynomial ℚ)))
      (hdvd : ∀ a : Polynomial ℚ,
        (1 : Polynomial ℚ) ∣ AlgHom.id ℚ (Polynomial ℚ) a - σ.toAlgHom a)
      (γ : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ),
      let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd
      let S := sigmaTauAlgebraDiv hgHat hdvd
      (divTangentGammaConnection hreg hdvd γ).curvature (divLieAlgebra σ hreg hdvd)
        (S.tangentVec 1) (S.tangentVec Polynomial.X)
        (DivTangentSpace.vec hgHat hdvd 1) ≠ 0 ∧
      (divTangentGammaConnection hreg hdvd γ).curvature (divLieAlgebra σ hreg hdvd) ≠ 0 := by
  let σ : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ := shiftAlgEquiv (1 : ℚ)
  have hreg : IsRegularPair σ.toAlgHom (AlgHom.id ℚ (Polynomial ℚ)) :=
    (isStronglyRegularPair_shift_id (one_ne_zero : (1 : ℚ) ≠ 0)).isRegularPair
  have hdvd : ∀ a : Polynomial ℚ,
      (1 : Polynomial ℚ) ∣ AlgHom.id ℚ (Polynomial ℚ) a - σ.toAlgHom a := fun _ ↦ one_dvd _
  let hgHat := isRegular_of_isRegularPair_of_dvd hreg hdvd; let S := sigmaTauAlgebraDiv hgHat hdvd
  let γ : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ :=
    { toFun := fun p ↦ Polynomial.C (p.coeff 0) * Polynomial.X
      map_add' := fun _ _ ↦ by simp only [Polynomial.coeff_add, Polynomial.C_add, add_mul]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
          Polynomial.C_mul]; ring }
  have hX1 (p : Polynomial ℚ) : deltaQuotDerivation hgHat hdvd p = p - σ p :=
    (one_mul _).symm.trans (gHat_mul_deltaQuotDerivation hgHat hdvd p)
  have hσX : σ Polynomial.X = Polynomial.X - 1 := by
    change shiftAlgHom (1 : ℚ) Polynomial.X = _; simp [shiftAlgHom_X]
  have hγ1 : γ 1 = Polynomial.X := by simp [γ]
  have hγX : γ Polynomial.X = 0 := by simp [γ]
  have hγσX : γ (σ Polynomial.X) = -Polynomial.X := by rw [hσX]; simp [γ]
  have hcurv : (divTangentGammaConnection hreg hdvd γ).curvature (divLieAlgebra σ hreg hdvd)
        (S.tangentVec 1) (S.tangentVec Polynomial.X) (DivTangentSpace.vec hgHat hdvd 1) =
      DivTangentSpace.vec hgHat hdvd (Polynomial.X ^ 2 - 3 * Polynomial.X + 1) := by
    rw [divTangent_remark_curvature σ hreg hdvd γ 1 Polynomial.X, DivTangentSpace.smul_vec,
      mul_one]; congr 1
    simp only [scaledDeltaQuot_apply, hX1, hγ1, hγX, hγσX, map_one, map_zero, zero_mul, zero_sub,
      sub_self, mul_zero, sub_zero, one_mul]; rw [hσX, sub_sub_cancel, hγ1]; ring
  have hne0 : (divTangentGammaConnection hreg hdvd γ).curvature (divLieAlgebra σ hreg hdvd)
      (S.tangentVec 1) (S.tangentVec Polynomial.X) (DivTangentSpace.vec hgHat hdvd 1) ≠ 0 := by
    rw [hcurv, ← DivTangentSpace.vec_zero]; intro h
    simpa using congrArg (fun p : Polynomial ℚ ↦ p.coeff 0)
      (divTangentSpace_vec_injective hreg hdvd h)
  exact ⟨σ, hreg, hdvd, γ, hne0, fun hzero ↦ hne0 (by simp [hzero])⟩

end GammaCurvature

end Papers.arxiv_2304_08918
