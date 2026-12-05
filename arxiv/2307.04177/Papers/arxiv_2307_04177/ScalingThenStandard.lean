module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v1), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04177.IteratedLineBundle
public import Papers.arxiv_2307_04177.StandardThenScaling

/-!
# Scaling-Then-Standard Reduction of Symplectic Hamiltonian Systems

This module formalizes Section 5 of Bravetti, Grillo, Marrero, and Padrón,
*"Kirillov structures and reduction of Hamiltonian systems by scaling and standard symmetries"*
(`arXiv:2307.04177v1`).

## Mathematical overview

1. **General Kirillov reduction and trivial-bundle Jacobi specialization** (Section 5.1, Theorem 5.2
   `\label{Kirillov}` and Remark):
   - General Kirillov reduction for equivariant line bundle quotients is provided by
     `Kirillov.EquivariantLineBundleQuotient`.
   - When `L = Bundle.Trivial K ℝ` is the trivial real line bundle, `trivialLineBundleQuotient`
     specializes Theorem 5.2 to standard reduction of Jacobi manifolds
     (`isJacobiBracket_reducedJacobiBracket`, Remark after Theorem 5.2).
2. **`G`-invariance of `λ = -ι_Δ sig` and the projected contact distribution `𝒟`** (Section 5.2,
   eqs. `(inv-lambda)` and `(lambda0)`):
   - `mpullback_std_neg_interior_eq`: `(Φ_g^S)^* λ = λ`.
   - `projectedKerDistribution_smul_std_eq`: `T Φ_g^C (𝒟) = 𝒟`.
3. **Scaling-then-standard reduction** (Section 5.3, Theorem 5.4 `\label{p2}`):
   - `isCompatibleKirillov_contact`: the scaling-reduced Kirillov bracket on `L_C* → C` is
     compatible with the induced `G`-action.
   - `isEquivariantSection_contactReduced`: `h_H ∈ Γ(L_C*)` is `G`-equivariant.
   - `mfderiv_std_hamiltonianVectorField_eq`: `X_H^sig` is `G`-invariant on `S`.
   - `mfderiv_std_symbolVectorField_contact`: the contact Kirillov symbol `X_{h_H}` on `C` is
     `G`-invariant (`d(Φ_g^C)_c (X_{h_H}(c)) = X_{h_H}(g • c)`).
   - `mfderiv_comp_scalingThenStd`: `X_H^sig` projects along `q_C ∘ q_S` onto the Kirillov symbol
     `X_{h_H^G}` on `K₂ = (S / S_grp) / G`.

## Main declarations

- `Papers.«arxiv-2307.04177».trivialLineBundleQuotient`,
  `Papers.«arxiv-2307.04177».reducedJacobiBracket`,
  `Papers.«arxiv-2307.04177».isJacobiBracket_reducedJacobiBracket`.
- `Papers.«arxiv-2307.04177».mpullback_std_neg_interior_eq`,
  `Papers.«arxiv-2307.04177».projectedKerDistribution_smul_std_eq`.
- `Papers.«arxiv-2307.04177».isCompatibleKirillov_contact`,
  `Papers.«arxiv-2307.04177».isEquivariantSection_contactReduced`,
  `Papers.«arxiv-2307.04177».mfderiv_std_hamiltonianVectorField_eq`,
  `Papers.«arxiv-2307.04177».mfderiv_std_symbolVectorField_contact`,
  `Papers.«arxiv-2307.04177».mfderiv_comp_scalingThenStd`.

## Source correspondence

- `arXiv:2307.04177v1`, Section 5 (`\label{Kirillov}`, Remark on Jacobi reduction, `\label{aC}`,
  `\label{inv-De}`, `\label{inv-lambda}`, `\label{lambda0}`, Theorem 5.4 `\label{p2}`).

## Formalization notes

- Consistent with `ScalingReduction.lean`, Theorem 5.4 uses `paperKirillovBracket`
  (`H_{[h₁, h₂]} = +\{H_{h₁}, H_{h₂}\}_S`), whose symbol projects `+X_H^sig`; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 1. Section 5.1 Remark: trivial line bundle specialization to Jacobi manifold reduction -/

section TrivialLineJacobiReduction

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂]
  [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂} [TopologicalSpace K₂]
  [ChartedSpace HK₂ K₂]
  [MulAction G K] [ContMDiffConstSMul IK ∞ G K]

/-- Pullback `G`-representation on smooth sections of the trivial real line bundle
`Bundle.Trivial K ℝ → K`: `(g • s)(k) = s(g⁻¹ • k)`. -/
def trivialSectionAction :
    G →* (Cₛ^∞⟮IK; ℝ, Bundle.Trivial K ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, Bundle.Trivial K ℝ⟯)ˣ where
  toFun g :=
    let e := (trivialLineSectionEquiv (I := IK) (K := K)).restrictScalars ℝ
    let act (h : G) : C^∞⟮IK, K; ℝ⟯ →ₗ[ℝ] C^∞⟮IK, K; ℝ⟯ :=
      { toFun := fun f ↦ f.comp (smulMap h⁻¹)
        map_add' := fun _ _ ↦ ContMDiffMap.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ ContMDiffMap.ext fun _ ↦ rfl }
    { val := e.symm.toLinearMap.comp ((act g).comp e.toLinearMap)
      inv := e.symm.toLinearMap.comp ((act g⁻¹).comp e.toLinearMap)
      val_inv := LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ by
        simp [e, act]
      inv_val := LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ by
        simp [e, act] }
  map_one' := by
    apply Units.ext; ext s x
    simp
  map_mul' g₁ g₂ := by
    apply Units.ext; ext s x
    simp [mul_inv_rev, mul_smul]

omit [TopologicalSpace G] in
@[simp] theorem trivialSectionAction_apply (g : G) (s : Cₛ^∞⟮IK; ℝ, Bundle.Trivial K ℝ⟯) (x : K) :
    ((trivialSectionAction (IK := IK) g).1 s) x = s (g⁻¹ • x) := by
  change (trivialLineSectionEquiv (I := IK) (K := K)).symm
    ((trivialLineSectionEquiv s).comp (smulMap g⁻¹)) x = s (g⁻¹ • x)
  rw [trivialLineSectionEquiv_symm_apply, ContMDiffMap.comp_apply, smulMap_apply,
    trivialLineSectionEquiv_apply]

private def trivialLineSectionsEquiv (q : SmoothPrincipalQuotient IG G IK K IK₂ K₂) :
    fixedSectionSubmodule (trivialSectionAction (G := G) (IK := IK) (K := K)) ≃ₗ[ℝ]
      Cₛ^∞⟮IK₂; ℝ, Bundle.Trivial K₂ ℝ⟯ where
  toFun hs :=
    (trivialLineSectionEquiv (I := IK₂) (K := K₂)).symm
      (descendInvariantFun q (trivialLineSectionEquiv hs.1) fun g x ↦ by
        have hfix := congrArg (fun t : Cₛ^∞⟮IK; ℝ, Bundle.Trivial K ℝ⟯ ↦ t x)
          ((mem_fixedSectionSubmodule _ _).mp hs.2 g⁻¹)
        rw [trivialSectionAction_apply, inv_inv] at hfix
        rw [trivialLineSectionEquiv_apply, trivialLineSectionEquiv_apply]
        exact hfix)
  invFun sec :=
    ⟨(trivialLineSectionEquiv (I := IK) (K := K)).symm
      ((trivialLineSectionEquiv sec).comp q.projMap), by
        rw [mem_fixedSectionSubmodule]
        intro g
        ext x
        rw [trivialSectionAction_apply, trivialLineSectionEquiv_symm_apply,
          trivialLineSectionEquiv_symm_apply, ContMDiffMap.comp_apply, ContMDiffMap.comp_apply,
          SmoothPrincipalQuotient.projMap_apply, SmoothPrincipalQuotient.projMap_apply,
          q.proj_smul]⟩
  left_inv hs := Subtype.ext <| ContMDiffSection.ext fun x ↦ by
    rw [trivialLineSectionEquiv_symm_apply, ContMDiffMap.comp_apply,
      SmoothPrincipalQuotient.projMap_apply, trivialLineSectionEquiv_apply,
      trivialLineSectionEquiv_symm_apply, descendInvariantFun_proj,
      trivialLineSectionEquiv_apply]
  right_inv sec := ContMDiffSection.ext fun k ↦ by
    obtain ⟨x, rfl⟩ := q.surjective_proj k
    rw [trivialLineSectionEquiv_symm_apply, descendInvariantFun_proj,
      trivialLineSectionEquiv_apply, trivialLineSectionEquiv_symm_apply,
      ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply,
      trivialLineSectionEquiv_apply]
  map_add' hs₁ hs₂ := ContMDiffSection.ext fun k ↦ by
    obtain ⟨x, rfl⟩ := q.surjective_proj k
    simp only [ContMDiffSection.coe_add, Pi.add_apply, trivialLineSectionEquiv_symm_apply,
      descendInvariantFun_proj, trivialLineSectionEquiv_apply, Submodule.coe_add]
  map_smul' r hs := ContMDiffSection.ext fun k ↦ by
    obtain ⟨x, rfl⟩ := q.surjective_proj k
    simp only [RingHom.id_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
      trivialLineSectionEquiv_symm_apply, descendInvariantFun_proj,
      trivialLineSectionEquiv_apply, Submodule.coe_smul_of_tower]

private theorem trivialLineSectionsEquiv_symm_val (q : SmoothPrincipalQuotient IG G IK K IK₂ K₂)
    (sec : Cₛ^∞⟮IK₂; ℝ, Bundle.Trivial K₂ ℝ⟯) :
    ((trivialLineSectionsEquiv q).symm sec).1 =
      (trivialLineSectionEquiv (I := IK) (K := K)).symm
        ((trivialLineSectionEquiv sec).comp q.projMap) := by
  rfl

/-- Canonical `EquivariantLineBundleQuotient` for the trivial line bundle `Bundle.Trivial K ℝ`
over a principal quotient `q : K → K₂` onto `Bundle.Trivial K₂ ℝ → K₂`. -/
def trivialLineBundleQuotient (q : SmoothPrincipalQuotient IG G IK K IK₂ K₂) :
    EquivariantLineBundleQuotient q (Bundle.Trivial K ℝ) (Bundle.Trivial K₂ ℝ) where
  sectionAction := trivialSectionAction (IK := IK)
  sectionAction_smul_function g F F_g s hFg := ContMDiffSection.ext fun x ↦ by
    have hFgx : F_g x = F (g⁻¹ • x) := by simpa only [smul_inv_smul] using hFg (g⁻¹ • x)
    rw [trivialSectionAction_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
      trivialSectionAction_apply, hFgx]
  equivariantSectionsEquiv := trivialLineSectionsEquiv q
  symm_smul_basic f sec := ContMDiffSection.ext fun x ↦ by
    rw [trivialLineSectionsEquiv_symm_val, ContMDiffSection.smul_apply,
      trivialLineSectionsEquiv_symm_val, trivialLineSectionEquiv_symm_apply,
      trivialLineSectionEquiv_symm_apply, ContMDiffMap.comp_apply, ContMDiffMap.comp_apply,
      ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply,
      trivialLineSectionEquiv_apply, trivialLineSectionEquiv_apply, ContMDiffSection.smul_apply]
  symm_apply_eq_zero_iff sec k := by
    rw [trivialLineSectionsEquiv_symm_val, trivialLineSectionEquiv_symm_apply,
      ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply,
      trivialLineSectionEquiv_apply]

@[simp] theorem trivialLineBundleQuotient_sectionAction
    (q : SmoothPrincipalQuotient IG G IK K IK₂ K₂) :
    (trivialLineBundleQuotient q).sectionAction = trivialSectionAction (IK := IK) := by
  rfl

@[simp] theorem liftSection_trivialLineBundleQuotient_apply
    (q : SmoothPrincipalQuotient IG G IK K IK₂ K₂)
    (sec : Cₛ^∞⟮IK₂; ℝ, Bundle.Trivial K₂ ℝ⟯) (x : K) :
    (trivialLineBundleQuotient q).liftSection sec x = sec (q.proj x) := by
  rw [EquivariantLineBundleQuotient.liftSection_def]
  change ((trivialLineSectionsEquiv q).symm sec).1 x = sec (q.proj x)
  rw [trivialLineSectionsEquiv_symm_val, trivialLineSectionEquiv_symm_apply,
    ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply, trivialLineSectionEquiv_apply]

/-- Compatibility of `trivialLineBracket J` with `trivialLineBundleQuotient q` whenever `J`
preserves `G`-invariant smooth functions. -/
theorem isCompatibleKirillov_trivialLineBracket
    [FiniteDimensional ℝ EK] [IsManifold IK ∞ K] [T2Space K] [BoundarylessManifold IK K]
    (q : SmoothPrincipalQuotient IG G IK K IK₂ K₂)
    {J : C^∞⟮IK, K; ℝ⟯ →ₗ[ℝ] C^∞⟮IK, K; ℝ⟯ →ₗ[ℝ] C^∞⟮IK, K; ℝ⟯}
    (hJ : J.IsJacobiBracket)
    (hJ_inv : ∀ (f₁ f₂ : C^∞⟮IK, K; ℝ⟯),
      (∀ (g : G) (x : K), f₁ (g • x) = f₁ x) →
      (∀ (g : G) (x : K), f₂ (g • x) = f₂ x) →
      ∀ (g : G) (x : K), J f₁ f₂ (g • x) = J f₁ f₂ x) :
    (trivialLineBundleQuotient q).IsCompatibleKirillov (trivialLineBracket J) := by
  rw [EquivariantLineBundleQuotient.isCompatibleKirillov_iff]
  refine ⟨(isKirillovBracket_trivialLineBracket_iff J).mpr hJ, fun {s₁ s₂} hs₁ hs₂ ↦ ?_⟩
  rw [EquivariantLineBundleQuotient.isEquivariantSection_iff] at hs₁ hs₂ ⊢
  intro g
  ext x
  have h1 : ∀ (g' : G) (y : K), trivialLineSectionEquiv s₁ (g' • y) =
      trivialLineSectionEquiv s₁ y := fun g' y ↦ by
    have h := congrArg (fun t : Cₛ^∞⟮IK; ℝ, Bundle.Trivial K ℝ⟯ ↦ t y) (hs₁ g'⁻¹)
    rw [trivialLineBundleQuotient_sectionAction, trivialSectionAction_apply, inv_inv] at h
    rw [trivialLineSectionEquiv_apply, trivialLineSectionEquiv_apply]
    exact h
  have h2 : ∀ (g' : G) (y : K), trivialLineSectionEquiv s₂ (g' • y) =
      trivialLineSectionEquiv s₂ y := fun g' y ↦ by
    have h := congrArg (fun t : Cₛ^∞⟮IK; ℝ, Bundle.Trivial K ℝ⟯ ↦ t y) (hs₂ g'⁻¹)
    rw [trivialLineBundleQuotient_sectionAction, trivialSectionAction_apply, inv_inv] at h
    rw [trivialLineSectionEquiv_apply, trivialLineSectionEquiv_apply]
    exact h
  rw [trivialLineBundleQuotient_sectionAction, trivialSectionAction_apply,
    trivialLineBracket_apply, trivialLineBracket_apply]
  exact hJ_inv _ _ h1 h2 g⁻¹ x

/-- Reduced Jacobi bracket on `C^∞(K₂, ℝ)` obtained by specializing Kirillov reduction to the
trivial real line bundle `Bundle.Trivial K ℝ → K`. -/
def reducedJacobiBracket
    [FiniteDimensional ℝ EK] [IsManifold IK ∞ K] [T2Space K] [BoundarylessManifold IK K]
    (q : SmoothPrincipalQuotient IG G IK K IK₂ K₂)
    {J : C^∞⟮IK, K; ℝ⟯ →ₗ[ℝ] C^∞⟮IK, K; ℝ⟯ →ₗ[ℝ] C^∞⟮IK, K; ℝ⟯}
    (hJ : J.IsJacobiBracket)
    (hJ_inv : ∀ (f₁ f₂ : C^∞⟮IK, K; ℝ⟯),
      (∀ (g : G) (x : K), f₁ (g • x) = f₁ x) →
      (∀ (g : G) (x : K), f₂ (g • x) = f₂ x) →
      ∀ (g : G) (x : K), J f₁ f₂ (g • x) = J f₁ f₂ x) :
    C^∞⟮IK₂, K₂; ℝ⟯ →ₗ[ℝ] C^∞⟮IK₂, K₂; ℝ⟯ →ₗ[ℝ] C^∞⟮IK₂, K₂; ℝ⟯ :=
  let e := (trivialLineSectionEquiv (I := IK₂) (K := K₂)).restrictScalars ℝ
  let B := (trivialLineBundleQuotient q).reducedKirillovBracket
    (isCompatibleKirillov_trivialLineBracket q hJ hJ_inv)
  { toFun := fun f₁ ↦
      { toFun := fun f₂ ↦ e (B (e.symm f₁) (e.symm f₂))
        map_add' := fun _ _ ↦ by simp only [map_add]
        map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply] }
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        RingHom.id_apply] }

/-- Characterization of `reducedJacobiBracket` on `C^∞(K₂, ℝ)`:
`{f₁, f₂}_{K₂} (q x) = {f₁ ∘ q, f₂ ∘ q}_K (x)`. -/
theorem reducedJacobiBracket_proj
    [FiniteDimensional ℝ EK] [IsManifold IK ∞ K] [T2Space K] [BoundarylessManifold IK K]
    (q : SmoothPrincipalQuotient IG G IK K IK₂ K₂)
    {J : C^∞⟮IK, K; ℝ⟯ →ₗ[ℝ] C^∞⟮IK, K; ℝ⟯ →ₗ[ℝ] C^∞⟮IK, K; ℝ⟯}
    (hJ : J.IsJacobiBracket)
    (hJ_inv : ∀ (f₁ f₂ : C^∞⟮IK, K; ℝ⟯),
      (∀ (g : G) (x : K), f₁ (g • x) = f₁ x) →
      (∀ (g : G) (x : K), f₂ (g • x) = f₂ x) →
      ∀ (g : G) (x : K), J f₁ f₂ (g • x) = J f₁ f₂ x)
    (f₁ f₂ : C^∞⟮IK₂, K₂; ℝ⟯) (x : K) :
    reducedJacobiBracket q hJ hJ_inv f₁ f₂ (q.proj x) =
      J (f₁.comp q.projMap) (f₂.comp q.projMap) x := by
  let Q := trivialLineBundleQuotient q
  let hCompat := isCompatibleKirillov_trivialLineBracket q hJ hJ_inv
  have hlift := congrArg (fun s : Cₛ^∞⟮IK; ℝ, Bundle.Trivial K ℝ⟯ ↦ s x)
    (Q.liftSection_reducedKirillovBracket hCompat
      (trivialLineSectionEquiv.symm f₁) (trivialLineSectionEquiv.symm f₂))
  rw [liftSection_trivialLineBundleQuotient_apply] at hlift
  have hlhs : reducedJacobiBracket q hJ hJ_inv f₁ f₂ (q.proj x) =
      Q.reducedKirillovBracket hCompat
        (trivialLineSectionEquiv.symm f₁) (trivialLineSectionEquiv.symm f₂) (q.proj x) := by
    simp only [reducedJacobiBracket, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_symm_apply,
      trivialLineSectionEquiv_apply, Q]
  rw [hlhs, hlift, trivialLineBracket_apply]
  have h1 : trivialLineSectionEquiv (Q.liftSection (trivialLineSectionEquiv.symm f₁)) =
      f₁.comp q.projMap := ContMDiffMap.ext fun y ↦ by
    rw [trivialLineSectionEquiv_apply, liftSection_trivialLineBundleQuotient_apply,
      trivialLineSectionEquiv_symm_apply, ContMDiffMap.comp_apply,
      SmoothPrincipalQuotient.projMap_apply]
  have h2 : trivialLineSectionEquiv (Q.liftSection (trivialLineSectionEquiv.symm f₂)) =
      f₂.comp q.projMap := ContMDiffMap.ext fun y ↦ by
    rw [trivialLineSectionEquiv_apply, liftSection_trivialLineBundleQuotient_apply,
      trivialLineSectionEquiv_symm_apply, ContMDiffMap.comp_apply,
      SmoothPrincipalQuotient.projMap_apply]
  rw [h1, h2]

theorem isJacobiBracket_reducedJacobiBracket
    [FiniteDimensional ℝ EK] [IsManifold IK ∞ K] [T2Space K] [BoundarylessManifold IK K]
    [FiniteDimensional ℝ EK₂] [IsManifold IK₂ ∞ K₂] [T2Space K₂] [BoundarylessManifold IK₂ K₂]
    (q : SmoothPrincipalQuotient IG G IK K IK₂ K₂)
    {J : C^∞⟮IK, K; ℝ⟯ →ₗ[ℝ] C^∞⟮IK, K; ℝ⟯ →ₗ[ℝ] C^∞⟮IK, K; ℝ⟯}
    (hJ : J.IsJacobiBracket)
    (hJ_inv : ∀ (f₁ f₂ : C^∞⟮IK, K; ℝ⟯),
      (∀ (g : G) (x : K), f₁ (g • x) = f₁ x) →
      (∀ (g : G) (x : K), f₂ (g • x) = f₂ x) →
      ∀ (g : G) (x : K), J f₁ f₂ (g • x) = J f₁ f₂ x) :
    (reducedJacobiBracket q hJ hJ_inv).IsJacobiBracket := by
  rw [← isKirillovBracket_trivialLineBracket_iff]
  have heq : trivialLineBracket (reducedJacobiBracket q hJ hJ_inv) =
      (trivialLineBundleQuotient q).reducedKirillovBracket
        (isCompatibleKirillov_trivialLineBracket q hJ hJ_inv) := by
    ext s₁ s₂ k
    simp [trivialLineBracket_apply, reducedJacobiBracket]
  rw [heq]
  exact (trivialLineBundleQuotient q).isKirillovBracket_reducedKirillovBracket
    (isCompatibleKirillov_trivialLineBracket q hJ hJ_inv)

end TrivialLineJacobiReduction

/-! ### 2. `G`-invariance of `λ = -ι_Δ sig`, contact distribution `𝒟`, and `X_H^sig` -/

section InvariantDistributionLemmas

/-- If `Δ` is a `G`-invariant vector field on `S` and `G` acts symplectically
(`(Φ_g)^* sig = sig`), then `λ = -ι_Δ sig` is `G`-invariant. -/
theorem mpullback_std_neg_interior_eq
    {G : Type*} [Group G]
    {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
    [IsManifold IM ∞ S] [MulAction G S] [ContMDiffConstSMul IM ∞ G S]
    (sig : SmoothTwoForm IM S)
    (hsig_inv : ∀ g : G,
      SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) sig = sig)
    {Δ : (x : S) → TangentSpace IM x}
    (hΔ_inv : ∀ (g : G) (x : S), mfderiv IM IM (fun y : S ↦ g • y) x (Δ x) = Δ (g • x))
    (g : G) :
    TauCeti.mpullback IM IM (fun x : S ↦ g • x) (-RoughForm.interior Δ sig.1) =
      -RoughForm.interior Δ sig.1 := by
  have h1 : SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) sig =
      (1 : ℝ) • sig := by rw [one_smul]; exact hsig_inv g
  simpa only [one_smul] using mpullback_neg_interior_eq_smul sig (contMDiff_const_smul g) h1
    (hΔ_inv g)

/-- `G`-invariance of the projected contact distribution `𝒟`: for any `S_grp`-scaling 1-form `λ`
on `S` that is `G`-invariant (`(Φ_g)^* λ = λ`), the tangent map of `c ↦ g • c` on `C` maps
`projectedKerDistribution q_S lam c` onto `projectedKerDistribution q_S lam (g • c)`. -/
theorem projectedKerDistribution_smul_std_eq
    {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
    [Group S_grp]
    {G : Type*} [Group G]
    {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
    {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
    [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
    [MulAction S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]
    [MulAction G S] [ContMDiffConstSMul IM ∞ G S]
    [MulAction G C] [ContMDiffConstSMul IC ∞ G C]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (lam : RoughForm IM S ℝ 1)
    (hlam_scale : ∀ s : S_grp, TauCeti.mpullback IM IM (fun y : S ↦ s • y) lam = χ.eval s • lam)
    (hlam_std : ∀ g : G, TauCeti.mpullback IM IM (fun y : S ↦ g • y) lam = lam)
    (g : G) (c : C) :
    Submodule.map (mfderiv IC IC (fun y : C ↦ g • y) c).toLinearMap
        (projectedKerDistribution q_S lam c) =
      projectedKerDistribution q_S lam (g • c) := by
  obtain ⟨x, rfl⟩ := q_S.surjective_proj c
  rw [← hcomm,
    projectedKerDistribution_proj_eq q_S χ lam hlam_scale x,
    projectedKerDistribution_proj_eq q_S χ lam hlam_scale (g • x)]
  have hcomm_fn : (fun y : C ↦ g • y) ∘ q_S.proj = q_S.proj ∘ (fun y : S ↦ g • y) :=
    funext fun y ↦ (hcomm g y).symm
  have hchain : ∀ v : TangentSpace IM x,
      (mfderiv IC IC (fun y : C ↦ g • y) (q_S.proj x) (mfderiv IM IC q_S.proj x v) : EC) =
        (mfderiv IM IC q_S.proj (g • x) (mfderiv IM IM (fun y : S ↦ g • y) x v) : EC) := fun v ↦ by
    have hc1 := mfderiv_comp_apply x
      (((contMDiff_const_smul (I := IC) (n := ∞) g) (q_S.proj x)).mdifferentiableAt (by simp))
      ((q_S.contMDiff_proj x).mdifferentiableAt (by simp)) v
    have hc2 := mfderiv_comp_apply x
      ((q_S.contMDiff_proj (g • x)).mdifferentiableAt (by simp))
      (((contMDiff_const_smul (I := IM) (n := ∞) g) x).mdifferentiableAt (by simp)) v
    rw [hcomm_fn] at hc1
    exact hc1.symm.trans hc2
  ext u
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨mfderiv IM IM (fun y : S ↦ g • y) x v, ?_, (hchain v).symm⟩
    have hv' : lam x ![v] = 0 := RoughForm.mem_ker.mp hv
    have hp := congrArg (fun η : RoughForm IM S ℝ 1 ↦ η x ![v]) (hlam_std g)
    simp only [TauCeti.mpullback_apply] at hp
    have hvec : (fun i : Fin 1 ↦ mfderiv IM IM (fun y : S ↦ g • y) x (![v] i)) =
        ![mfderiv IM IM (fun y : S ↦ g • y) x v] := by ext i; fin_cases i; rfl
    rw [hvec, hv'] at hp
    exact RoughForm.mem_ker.mpr hp
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, rfl⟩ := surjective_mfderiv_const_smul (IM := IM) g x w
    refine ⟨mfderiv IM IC q_S.proj x v, ⟨v, ?_, rfl⟩, hchain v⟩
    have hw' : lam (g • x) ![mfderiv IM IM (fun y : S ↦ g • y) x v] = 0 :=
      RoughForm.mem_ker.mp hw
    have hp := congrArg (fun η : RoughForm IM S ℝ 1 ↦ η x ![v]) (hlam_std g)
    simp only [TauCeti.mpullback_apply] at hp
    have hvec : (fun i : Fin 1 ↦ mfderiv IM IM (fun y : S ↦ g • y) x (![v] i)) =
        ![mfderiv IM IM (fun y : S ↦ g • y) x v] := by ext i; fin_cases i; rfl
    rw [hvec, hw'] at hp
    exact RoughForm.mem_ker.mpr hp.symm

/-- `G`-invariance of the symplectic Hamiltonian vector field `X_H^sig`: if `(Φ_g^S)^* sig = sig`
and `H ∘ Φ_g^S = H`, then `d(Φ_g^S)_x (X_H^sig(x)) = X_H^sig(g • x)`. -/
theorem mfderiv_std_hamiltonianVectorField_eq
    {G : Type*} [Group G]
    {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
    [IsManifold IM ∞ S] [MulAction G S] [ContMDiffConstSMul IM ∞ G S]
    (sig : SmoothTwoForm IM S) (hnd : sig.IsNondegenerate)
    (hsig_inv : ∀ g : G,
      SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) sig = sig)
    (H : C^∞⟮IM, S; ℝ⟯) (hH_inv : ∀ (g : G) (x : S), H (g • x) = H x)
    (g : G) (x : S) :
    mfderiv IM IM (fun y : S ↦ g • y) x (sig.hamiltonianVectorField H x) =
      sig.hamiltonianVectorField H (g • x) := by
  have hscale : SmoothForm.mpullback (fun y : S ↦ g • y) (contMDiff_const_smul g) sig =
      (1 : ℝ) • sig := by rw [one_smul]; exact hsig_inv g
  have hH : H.comp (smulMap g) = H := ContMDiffMap.ext fun y ↦ by
    rw [ContMDiffMap.comp_apply, smulMap_apply]; exact hH_inv g y
  have hX := mfderiv_smul_hamiltonianVectorField_comp sig hnd g 1 hscale H x
  rw [hH, one_smul] at hX
  exact hX

end InvariantDistributionLemmas

/-! ### 3. Scaling-then-standard reduction -/

section ScalingThenStandardTheorem

variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
  [Group S_grp] [LieGroup IS ∞ S_grp]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  [IsManifold IM ∞ S] [T2Space S] [BoundarylessManifold IM S]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  [MulAction S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]
  [MulAction G S] [ContMDiffConstSMul IM ∞ G S]

/-- Compatibility of the contact Kirillov bracket with `G`: the scaling-reduced Kirillov bracket on
`q_S.AssociatedDualLine χ → C` is closed on `G`-equivariant sections. -/
theorem isCompatibleKirillov_contact
    [FiniteDimensional ℝ EC] [IsManifold IC ∞ C] [T2Space C] [BoundarylessManifold IC C]
    {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂]
    [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂} [TopologicalSpace K₂]
    [ChartedSpace HK₂ K₂]
    [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] [MulAction G C]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) :
    (equivariantContactQuotient q_S q_C hcomm χ).IsCompatibleKirillov
      hComp.symplecticScaling.isPoissonScalingAction.paperKirillovBracket := by
  rw [EquivariantLineBundleQuotient.isCompatibleKirillov_iff]
  refine ⟨hComp.symplecticScaling.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket,
    fun {h₁ h₂} hh₁ hh₂ ↦ ?_⟩
  rw [EquivariantLineBundleQuotient.isEquivariantSection_iff] at hh₁ hh₂ ⊢
  rw [equivariantContactQuotient_sectionAction, contactDualSectionAction_fixed_iff] at hh₁ hh₂ ⊢
  intro g x
  rw [hComp.symplecticScaling.isPoissonScalingAction.sectionToHomogeneousFun_paperKirillovBracket]
  set F₁ := (q_S.sectionToHomogeneousFun χ h₁).1
  set F₂ := (q_S.sectionToHomogeneousFun χ h₂).1
  have hF₁ : F₁.comp (smulMap g) = F₁ := ContMDiffMap.ext fun y ↦ by
    rw [ContMDiffMap.comp_apply, smulMap_apply]; exact hh₁ g y
  have hF₂ : F₂.comp (smulMap g) = F₂ := ContMDiffMap.ext fun y ↦ by
    rw [ContMDiffMap.comp_apply, smulMap_apply]; exact hh₂ g y
  have hscale : SmoothForm.mpullback (fun y : S ↦ g • y) (contMDiff_const_smul g) sig =
      (1 : ℝ) • sig := by rw [one_smul]; exact hComp.mpullback_std_symplectic g
  have hX := mfderiv_smul_hamiltonianVectorField_comp sig
    hComp.symplecticScaling.isSymplectic.isNondegenerate g 1 hscale F₂ x
  rw [hF₂, one_smul] at hX
  simp only [SmoothTwoForm.symplecticPoissonBracket_apply,
    hComp.symplecticScaling.isSymplectic.isNondegenerate.poissonBracket_eq_mvfderiv]
  have hchain := mvfderiv_comp_apply x
    (F₁.contMDiff.mdifferentiableAt (by simp))
    (((contMDiff_const_smul (I := IM) (n := ∞) g) x).mdifferentiableAt (by simp))
    (sig.hamiltonianVectorField F₂ x)
  have hf1_eq : ⇑F₁ ∘ (fun y : S ↦ g • y) = ⇑(F₁.comp (smulMap g)) := by funext y; simp
  rw [← hX, ← hchain, hf1_eq, hF₁]

omit [BoundarylessManifold IM S] in
/-- `h_H ∈ Γ(L_C*)` is `G`-equivariant whenever `H` is `G`-invariant. -/
theorem isEquivariantSection_contactReduced
    {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂]
    [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂} [TopologicalSpace K₂]
    [ChartedSpace HK₂ K₂]
    [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] [MulAction G C]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) :
    (equivariantContactQuotient q_S q_C hcomm χ).IsEquivariantSection
      hComp.symplecticScaling.isPoissonScalingAction.reducedSection := by
  rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
    equivariantContactQuotient_sectionAction, contactDualSectionAction_fixed_iff]
  intro g x
  rw [IsPoissonScalingAction.sectionToHomogeneousFun_reducedSection]
  exact hComp.hamiltonian_std_invariant g x

omit [LieGroup IG ∞ G] in
/-- `G`-invariance of the contact Kirillov symbol `X_{h_H}` on `C = S / S_grp`:
`d(Φ_g^C)_c (X_{h_H}(c)) = X_{h_H}(g • c)`. -/
theorem mfderiv_std_symbolVectorField_contact
    [FiniteDimensional ℝ EC] [IsManifold IC ∞ C] [T2Space C] [BoundarylessManifold IC C]
    [MulAction G C] [ContMDiffConstSMul IC ∞ G C]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) (g : G) (c : C) :
    mfderiv IC IC (fun y : C ↦ g • y) c
        (IsKirillovBracket.symbolVectorField
          hComp.symplecticScaling.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket
          hComp.symplecticScaling.isPoissonScalingAction.reducedSection c) =
      IsKirillovBracket.symbolVectorField
        hComp.symplecticScaling.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket
        hComp.symplecticScaling.isPoissonScalingAction.reducedSection (g • c) := by
  obtain ⟨x, rfl⟩ := q_S.surjective_proj c
  rw [← hcomm g x,
    ← hComp.symplecticScaling.mfderiv_proj_hamiltonianVectorField x,
    ← hComp.symplecticScaling.mfderiv_proj_hamiltonianVectorField (g • x),
    ← mfderiv_std_hamiltonianVectorField_eq sig
      hComp.symplecticScaling.isSymplectic.isNondegenerate
      hComp.mpullback_std_symplectic H hComp.hamiltonian_std_invariant g x]
  have hcomm_fn : (fun y : C ↦ g • y) ∘ q_S.proj = q_S.proj ∘ (fun y : S ↦ g • y) :=
    funext fun y ↦ (hcomm g y).symm
  have hc1 := mfderiv_comp_apply x
    (((contMDiff_const_smul (I := IC) (n := ∞) g) (q_S.proj x)).mdifferentiableAt (by simp))
    ((q_S.contMDiff_proj x).mdifferentiableAt (by simp))
    (sig.hamiltonianVectorField H x)
  have hc2 := mfderiv_comp_apply x
    ((q_S.contMDiff_proj (g • x)).mdifferentiableAt (by simp))
    (((contMDiff_const_smul (I := IM) (n := ∞) g) x).mdifferentiableAt (by simp))
    (sig.hamiltonianVectorField H x)
  rw [hcomm_fn] at hc1
  exact hc1.symm.trans hc2

/-- The symplectic Hamiltonian vector field `X_H^sig` on `S` projects along
`q_C.proj ∘ q_S.proj : S → (S / S_grp) / G = K₂` onto the Kirillov symbol `X_{h_H^G}` of the
reduced section `h_H^G`. -/
theorem mfderiv_comp_scalingThenStd
    [FiniteDimensional ℝ EC] [IsManifold IC ∞ C] [T2Space C] [BoundarylessManifold IC C]
    {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂] [FiniteDimensional ℝ EK₂]
    [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂} [TopologicalSpace K₂]
    [ChartedSpace HK₂ K₂] [IsManifold IK₂ ∞ K₂] [T2Space K₂] [BoundarylessManifold IK₂ K₂]
    [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S]
    [MulAction G C] [ContMDiffConstSMul IC ∞ G C]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) (x : S) :
    mfderiv IM IK₂ (q_C.proj ∘ q_S.proj) x (sig.hamiltonianVectorField H x) =
      IsKirillovBracket.symbolVectorField
        ((equivariantContactQuotient q_S q_C hcomm χ).isKirillovBracket_reducedKirillovBracket
          (isCompatibleKirillov_contact q_C hcomm hComp))
        ((equivariantContactQuotient q_S q_C hcomm χ).descendSection
          hComp.symplecticScaling.isPoissonScalingAction.reducedSection
          (isEquivariantSection_contactReduced q_C hcomm hComp))
        (q_C.proj (q_S.proj x)) := by
  have hchain := mfderiv_comp_apply x
    ((q_C.contMDiff_proj (q_S.proj x)).mdifferentiableAt (by simp))
    ((q_S.contMDiff_proj x).mdifferentiableAt (by simp))
    (sig.hamiltonianVectorField H x)
  rw [hchain, hComp.symplecticScaling.mfderiv_proj_hamiltonianVectorField x]
  exact (equivariantContactQuotient q_S q_C hcomm χ).mfderiv_proj_symbolVectorField
    (isCompatibleKirillov_contact q_C hcomm hComp)
    (isEquivariantSection_contactReduced q_C hcomm hComp) (q_S.proj x)

end ScalingThenStandardTheorem

end Papers.arxiv_2307_04177
