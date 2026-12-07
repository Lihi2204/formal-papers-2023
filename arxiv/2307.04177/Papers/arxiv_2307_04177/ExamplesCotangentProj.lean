module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v3), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04177.AnnihilatorEquivalence
public import Papers.arxiv_2307_04177.ProjCotangent
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift

/-!
# Global `ℙ(T*Q)` Annihilator Bundle and `(Q, G)` Cotangent-Lifted Double Reduction

Formalizes Examples 3.3, 4.5, and 5.6 of
`arXiv:2307.04177v3` globally on `SlitCotangent IQ Q = T*Q \ 0_Q` and `ProjCotangent IQ Q = ℙ(T*Q)`
for an arbitrary smooth finite-dimensional Hausdorff boundaryless manifold `Q` of positive
dimension:

1. **Direct annihilator Kirillov reduction on `𝒟⁰ ⊂ T*(ℙ(T*Q))`** (`main.tex:658-684`):
   `projCotangentBundleData` instantiates `SymplecticScalingBundleData` globally on
   `projCotangentQuotient IQ Q : T*Q \ 0_Q → ℙ(T*Q)` for any fiberwise-linear Hamiltonian `Y^ℓ`,
   yielding `mfderiv_proj_slitCotangent_hamiltonian_annihilator`.
2. **Global `(Q, G)` cotangent-lifted standard symmetries** (`main.tex:1146-1200, 1664-1710`):
   for any Lie group `G` acting smoothly on `Q`, its cotangent-lifted action preserves
   `slitCotangentSymplecticForm IQ Q`, commutes with `ℝˣ`-scaling, and preserves `Y^ℓ` whenever
   `Y ∈ 𝔛(Q)` is `G`-invariant, yielding global instances of `CompatibleSymmetries` and Theorems
   4.3, 5.4, and 6.1 (both via `Equivalence` and directly on `𝒟⁰ / G` and `(𝒟⁰)* / G`).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold PaperLib.Kirillov Set TauCeti
  TauCeti.CotangentBundle Topology VectorField
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 1. Global annihilator Kirillov bundle `𝒟⁰ ⊂ T*(ℙ(T*Q))` (Example 3.3) -/

section ProjCotangentAnnihilator

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [FiniteDimensional ℝ EQ] [Nontrivial EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  [T2Space Q]

/-- Global `SymplecticScalingBundleData` for the `ℝˣ`-scaling reduction `T*Q \ 0_Q → ℙ(T*Q)`
with any fiberwise-linear Hamiltonian `Y^ℓ` (Example 3.3, `main.tex:658-684`). -/
@[expose] def projCotangentBundleData
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) :
    SymplecticScalingBundleData
      (S_grp := ℝˣ)
      (IM := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
      (S := SlitCotangent IQ Q)
      (IC := IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ))
      (C := ProjCotangent IQ Q) where
  qS := projCotangentQuotient IQ Q
  χ := unitsRealCharacter
  sig := slitCotangentSymplecticForm IQ Q
  H := slitCotangentLinearFun Y
  hSymp := isSymplecticScalingAction_projCotangent IQ Q Y
  ξ := unitsLieOne
  hξ := (one_ne_zero : (1 : ℝ) ≠ 0)
  hΔ_scale := fun s x ↦ mfderiv_smul_fundamental_eq s unitsLieOne x

omit [T2Space Q] in
private theorem projCotangentBundleData_qS_proj
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) :
    (projCotangentBundleData IQ Q Y).qS.proj = slitCotangentProj IQ Q := by
  have h1 : (projCotangentBundleData IQ Q Y).qS = projCotangentQuotient IQ Q := by rfl
  rw [h1, projCotangentQuotient_proj]

/-- On `T*Q \ 0_Q → ℙ(T*Q)`, `X_{Y^ℓ}^{ω_Q}` projects onto the Kirillov symbol vector field
computed directly on the dual annihilator subbundle `(𝒟⁰)* → ℙ(T*Q)` (`main.tex:658-684`). -/
theorem mfderiv_proj_slitCotangent_hamiltonian_annihilator [IQ.Boundaryless]
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) (z : SlitCotangent IQ Q) :
    mfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
        (IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ))
        (slitCotangentProj IQ Q) z
        ((slitCotangentSymplecticForm IQ Q).hamiltonianVectorField (slitCotangentLinearFun Y) z) =
      ((projCotangentBundleData IQ Q Y).isKirillovBracket_annihilatorKirillovBracket
          |>.symbolVectorField)
        (projCotangentBundleData IQ Q Y).annihilatorReducedSection
        (slitCotangentProj IQ Q z) := by
  have h := (projCotangentBundleData IQ Q Y).mfderiv_proj_hamiltonian_eq_annihilatorSymbol z
  rw [projCotangentBundleData_qS_proj IQ Q Y] at h
  exact h

end ProjCotangentAnnihilator

/-! ### 2. Global `(Q, G)` cotangent-lifted symmetries and double reduction -/

namespace SlitCotangentCotangentLift

section ActionInstances

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]
  [IsManifold IQ ∞ Q]
  {G : Type*} [Group G] [MulAction G Q] [ContMDiffConstSMul IQ ∞ G Q]

/-- Scoped cotangent-lifted `G`-action on `SlitCotangent IQ Q`. -/
scoped instance instMulAction : MulAction G (SlitCotangent IQ Q) where
  smul g z := ⟨g • z.val, fun h0 ↦ z.ne_zero (ContinuousLinearMap.ext fun v ↦ by
    rw [← CotangentBundle.smul_snd_apply_mfderiv g z.val v, h0]; rfl)⟩
  one_smul z := SlitCotangent.ext (one_smul G z.val)
  mul_smul g₁ g₂ z := SlitCotangent.ext (mul_smul g₁ g₂ z.val)

@[simp] theorem val_smul (g : G) (z : SlitCotangent IQ Q) : (g • z).val = g • z.val := by rfl

/-- The cotangent-lifted `G`-action commutes with fiberwise `ℝˣ`-scaling on `SlitCotangent IQ Q`.
-/
scoped instance instSMulCommClassUnits : SMulCommClass G ℝˣ (SlitCotangent IQ Q) where
  smul_comm g s z := by
    apply SlitCotangent.ext
    rw [val_smul, SlitCotangent.val_units_smul, SlitCotangent.val_units_smul, val_smul,
      CotangentBundle.smul_def, CotangentBundle.smul_def]
    exact Diffeomorph.cotangent_mk_smul (Diffeomorph.constSmul IQ ∞ g) z.val (s : ℝ)

/-- Smoothness of constant cotangent-lifted `G`-multiplication on `SlitCotangent IQ Q`. -/
scoped instance instContMDiffConstSMul :
    ContMDiffConstSMul (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ G (SlitCotangent IQ Q) where
  contMDiff_const_smul g :=
    SlitCotangent.contMDiff_iff.mpr
      ((contMDiff_const_smul (I := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (n := ∞) g).comp
        SlitCotangent.contMDiff_val)

/-- Joint smoothness of the cotangent-lifted Lie-group `G`-action on `SlitCotangent IQ Q`. -/
scoped instance instContMDiffSMul
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [ContMDiffSMul IG IQ ∞ G Q] :
    ContMDiffSMul IG (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ G (SlitCotangent IQ Q) where
  contMDiff_smul :=
    SlitCotangent.contMDiff_iff.mpr <|
      (contMDiff_smul (I := IG) (I' := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (n := ∞)).comp
        (contMDiff_fst.prodMk (SlitCotangent.contMDiff_val.comp contMDiff_snd))

end ActionInstances

end SlitCotangentCotangentLift

section DoubleReductionExamples

open scoped SlitCotangentCotangentLift

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G]
  {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [FiniteDimensional ℝ EQ] [Nontrivial EQ]
  [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  [T2Space Q]
  [MulAction G Q] [ContMDiffConstSMul IQ ∞ G Q] [ContMDiffSMul IG IQ ∞ G Q]

omit [TopologicalSpace G] [FiniteDimensional ℝ EQ] [Nontrivial EQ] [T2Space Q] in
/-- The cotangent-lifted `G`-action on `SlitCotangent IQ Q` preserves the canonical symplectic form
`slitCotangentSymplecticForm IQ Q` (`main.tex:1164`). -/
theorem mpullback_cotangentLift_slitCotangentSymplecticForm (g : G) :
    SmoothForm.mpullback (fun z : SlitCotangent IQ Q ↦ g • z) (contMDiff_const_smul g)
        (slitCotangentSymplecticForm IQ Q) =
      slitCotangentSymplecticForm IQ Q := by
  rw [slitCotangentSymplecticForm_eq_mpullback,
    SmoothForm.mpullback_mpullback_of_comp_eq (contMDiff_const_smul g) SlitCotangent.contMDiff_val
      SlitCotangent.contMDiff_val (contMDiff_const_smul g) rfl,
    TauCeti.CotangentBundle.mpullback_smul_symplecticForm]

omit [TopologicalSpace G] [FiniteDimensional ℝ EQ] [Nontrivial EQ] [T2Space Q] in
/-- If a vector field `Y ∈ 𝔛(Q)` is `G`-invariant, then its fiberwise-linear Hamiltonian `Y^ℓ` on
`SlitCotangent IQ Q` is `G`-invariant under the cotangent-lifted `G`-action (`main.tex:1168`). -/
theorem slitCotangentLinearFun_invariant_of_vectorField_invariant
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯)
    (hY_inv : ∀ (g : G) (q : Q),
      mfderiv IQ IQ (fun x : Q ↦ g • x) q (Y q) = Y (g • q))
    (g : G) (z : SlitCotangent IQ Q) :
    slitCotangentLinearFun Y (g • z) = slitCotangentLinearFun Y z := by
  rw [slitCotangentLinearFun_apply, slitCotangentLinearFun_apply,
    SlitCotangentCotangentLift.val_smul]
  change (fun w : CotangentBundle IQ Q ↦ w.2 (Y w.proj)) (g • z.val) = z.val.2 (Y z.val.proj)
  rw [CotangentBundle.smul_def, Diffeomorph.cotangent_apply]
  change z.val.2 (mfderiv IQ IQ (Diffeomorph.constSmul IQ ∞ g).symm
      ((Diffeomorph.constSmul IQ ∞ g) z.val.proj)
      (Y ((Diffeomorph.constSmul IQ ∞ g) z.val.proj))) = z.val.2 (Y z.val.proj)
  have hcoe : (⇑(Diffeomorph.constSmul IQ ∞ g) : Q → Q) = fun x : Q ↦ g • x :=
    funext (Diffeomorph.constSmul_apply g)
  have hY' : Y ((Diffeomorph.constSmul IQ ∞ g) z.val.proj) =
      mfderiv IQ IQ (Diffeomorph.constSmul IQ ∞ g) z.val.proj (Y z.val.proj) := by
    rw [Diffeomorph.constSmul_apply, hcoe]
    exact (hY_inv g z.val.proj).symm
  rw [hY', (Diffeomorph.constSmul IQ ∞ g).mfderiv_symm_apply_mfderiv_apply
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) z.val.proj (Y z.val.proj)]

omit [LieGroup IG ∞ G] [ContMDiffSMul IG IQ ∞ G Q] [T2Space Q] in
/-- For any `G`-invariant vector field `Y ∈ 𝔛(Q)` and `G`-principal quotient `q_std` on
`SlitCotangent IQ Q`, the `ℝˣ`-scaling symmetry and cotangent-lifted `G`-symmetry form a
`CompatibleSymmetries` system (Example 4.5, `main.tex:1146-1200`). -/
theorem compatibleSymmetries_slitCotangent_of_invariant
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    (q_std : SmoothPrincipalQuotient IG G
      (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (SlitCotangent IQ Q) IP P)
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯)
    (hY_inv : ∀ (g : G) (q : Q),
      mfderiv IQ IQ (fun x : Q ↦ g • x) q (Y q) = Y (g • q)) :
    CompatibleSymmetries q_std (projCotangentQuotient IQ Q) unitsRealCharacter
      (slitCotangentSymplecticForm IQ Q) (slitCotangentLinearFun Y) where
  symplecticScaling := isSymplecticScalingAction_projCotangent IQ Q Y
  mpullback_std_symplectic := mpullback_cotangentLift_slitCotangentSymplecticForm
  hamiltonian_std_invariant := slitCotangentLinearFun_invariant_of_vectorField_invariant Y hY_inv
  smul_comm g s z := smul_comm g s z

/-- **Global Theorems 4.3, 5.4, and 6.1 (including direct `𝒟⁰ / G` and `(𝒟⁰)* / G`) for an
arbitrary `(Q, G)` cotangent-lifted system** (Examples 4.5, 5.6, `main.tex:1146-1200,
1664-1710`): bundles standard-then-scaling reduction, scaling-then-standard reduction, and Kirillov
equivalence for any commuting double quotient over `SlitCotangent IQ Q` and `G`-invariant
`Y ∈ 𝔛(Q)`. -/
theorem slitCotangent_doubleQuotient_reduction_suite
    [IQ.Boundaryless]
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    [IsManifold IP ∞ P] [T2Space P] [BoundarylessManifold IP P]
    {EK₁ HK₁ K₁ : Type*} [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁] [FiniteDimensional ℝ EK₁]
    [TopologicalSpace HK₁] {IK₁ : ModelWithCorners ℝ EK₁ HK₁}
    [TopologicalSpace K₁] [ChartedSpace HK₁ K₁] [IsManifold IK₁ ∞ K₁] [T2Space K₁]
    [BoundarylessManifold IK₁ K₁]
    {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂] [FiniteDimensional ℝ EK₂]
    [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂}
    [TopologicalSpace K₂] [ChartedSpace HK₂ K₂] [IsManifold IK₂ ∞ K₂] [T2Space K₂]
    [BoundarylessManifold IK₂ K₂]
    [MulAction ℝˣ P] [ContMDiffConstSMul IP ∞ ℝˣ P]
    [MulAction G (ProjCotangent IQ Q)]
    [ContMDiffConstSMul (IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ)) ∞ G
      (ProjCotangent IQ Q)]
    [ContMDiffSMul IG (IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ)) ∞ G
      (ProjCotangent IQ Q)]
    {q_std : SmoothPrincipalQuotient IG G
      (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (SlitCotangent IQ Q) IP P}
    {q_P : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G
      (IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ)) (ProjCotangent IQ Q) IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std (projCotangentQuotient IQ Q) q_P q_C)
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯)
    (hY_inv : ∀ (g : G) (q : Q),
      mfderiv IQ IQ (fun x : Q ↦ g • x) q (Y q) = Y (g • q)) :
    let hComp := compatibleSymmetries_slitCotangent_of_invariant q_std Y hY_inv
    let d := projCotangentBundleData IQ Q Y
    let hsig_inv : ∀ g : G,
        SmoothForm.mpullback (fun x : SlitCotangent IQ Q ↦ g • x) (contMDiff_const_smul g)
          d.sig = d.sig :=
      mpullback_cotangentLift_slitCotangentSymplecticForm
    let hΔ_inv : ∀ (g : G) (x : SlitCotangent IQ Q),
        mfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
            (fun y ↦ g • y) x (fundamentalVectorField _ d.ξ x) =
          fundamentalVectorField _ d.ξ (g • x) :=
      fun g x ↦ mfderiv_smul_fundamental_of_comm g d.ξ x
    (∀ z : SlitCotangent IQ Q,
      mfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) IK₁ (q_P.proj ∘ q_std.proj) z
          (d.sig.hamiltonianVectorField d.H z) =
        ((isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp)
            |>.isKirillovBracket_paperKirillovBracket).symbolVectorField
          (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp).reducedSection
          (q_P.proj (q_std.proj z))) ∧
    (∀ z : SlitCotangent IQ Q,
      mfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) IK₂ (q_C.proj ∘ d.qS.proj) z
          (d.sig.hamiltonianVectorField d.H z) =
        (d.isKirillovBracket_annihilatorQuotientKirillovBracket q_C dq.proj_scale_smul_std
            hsig_inv hΔ_inv).symbolVectorField
          (d.annihilatorQuotientReducedSection q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
            hComp.hamiltonian_std_invariant)
          (q_C.proj (d.qS.proj z))) ∧
    ((d.annihilatorDualLineBundleEquiv q_C hsig_inv hΔ_inv dq).IsKirillovEquiv
        (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp).paperKirillovBracket
        (d.annihilatorQuotientKirillovBracket q_C dq.proj_scale_smul_std hsig_inv hΔ_inv) ∧
      ∀ k₁ : K₁,
        mfderiv IK₁ IK₂ dq.baseDiffeomorph k₁
            ((isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale
                hComp).isKirillovBracket_paperKirillovBracket.symbolVectorField
              (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp).reducedSection
              k₁) =
          (d.isKirillovBracket_annihilatorQuotientKirillovBracket q_C dq.proj_scale_smul_std
              hsig_inv hΔ_inv).symbolVectorField
            (d.annihilatorQuotientReducedSection q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
              hComp.hamiltonian_std_invariant)
            (dq.baseDiffeomorph k₁)) := by
  intro hComp d hsig_inv hΔ_inv
  exact ⟨fun z ↦ mfderiv_comp_stdThenScaling q_P dq.proj_std_smul_scale hComp z,
    fun z ↦ d.mfderiv_comp_scalingThenStd_annihilator q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
      hComp.hamiltonian_std_invariant z,
    d.isKirillovEquiv_annihilatorQuotient q_C hsig_inv hΔ_inv dq hComp,
    fun k₁ ↦
      d.mfderiv_baseDiffeomorph_reducedHamiltonian_annihilator q_C hsig_inv hΔ_inv dq hComp k₁⟩

end DoubleReductionExamples

end Papers.arxiv_2307_04177
