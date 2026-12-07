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

public import Papers.arxiv_2307_04177.AnnihilatorQuotient
public import Papers.arxiv_2307_04177.Equivalence

/-!
# Direct Theorem 6.1 on the Geometric Annihilator Quotients `𝒟⁰ / G` and `(𝒟⁰)* / G`

Constructs the direct smooth real line bundle equivalences over `dq.baseDiffeomorph : K₁ ≃ₘ K₂`
connecting the standard-then-scaling bundles `L, L* → K₁` directly to the geometric annihilator
quotient bundles `𝒟⁰ / G → K₂` and `(𝒟⁰)* / G → K₂` constructed in `AnnihilatorQuotient.lean`,
together with:

1. Direct primal and dual bundle equivalences `annihilatorPrimalLineBundleEquiv`
   (`L ≅ 𝒟⁰ / G`) and `annihilatorDualLineBundleEquiv` (`L* ≅ (𝒟⁰)* / G`) covering
   `dq.baseDiffeomorph : K₁ ≃ₘ K₂`, together with fiberwise duality pairing
   `annihilatorQuotientPairing` (`main.tex:1801-1825`, Theorem 6.1 part 1).
2. Compatibility of reduced Hamiltonian sections: `Ψ*(h_H^G ∘ ψ) = h_{H^G}`
   (`pullback_annihilatorQuotientReducedSection_eq`, Theorem 6.1 part 2, `main.tex:1825-1827`).
3. Kirillov bracket isomorphism `IsKirillovEquiv` between `[·, ·]_{L*}` on `L* → K₁` and
   `annihilatorQuotientKirillovBracket` on `(𝒟⁰)* / G → K₂`
   (`isKirillovEquiv_annihilatorQuotient`, Theorem 6.1 part 3, `main.tex:1828-1834`).
4. `dq.baseDiffeomorph`-relatedness of twice-reduced Hamiltonian vector fields
   `X_{h_{H^G}}` on `K₁` and `X_{h_H^G}` on `K₂` computed directly from `(𝒟⁰)* / G`
   (`mfderiv_baseDiffeomorph_reducedHamiltonian_annihilator`, Theorem 6.1 part 4,
   `main.tex:1834-1840`).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold PaperLib.Kirillov Set TauCeti
  TauCeti.CotangentBundle Topology VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

section TransHelper

/-- Composition of two `SmoothLineBundleEquiv`s. -/
@[expose]
def smoothLineBundleEquivTrans
    {E₁ H₁ K₁ E₂ H₂ K₂ E₃ H₃ K₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    [TopologicalSpace K₃] [ChartedSpace H₃ K₃]
    {V₁ : K₁ → Type*} [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
    {V₂ : K₂ → Type*} [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
    [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)]
    [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂]
    {V₃ : K₃ → Type*} [TopologicalSpace (TotalSpace ℝ V₃)] [∀ z, TopologicalSpace (V₃ z)]
    [∀ z, AddCommGroup (V₃ z)] [∀ z, Module ℝ (V₃ z)]
    [FiberBundle ℝ V₃] [VectorBundle ℝ ℝ V₃]
    (Φ₁₂ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂)
    (Φ₂₃ : SmoothLineBundleEquiv I₂ V₂ I₃ V₃) :
    SmoothLineBundleEquiv I₁ V₁ I₃ V₃ where
  baseDiffeomorph := Φ₁₂.baseDiffeomorph.trans Φ₂₃.baseDiffeomorph
  fiberEquiv x := (Φ₁₂.fiberEquiv x).trans (Φ₂₃.fiberEquiv (Φ₁₂.baseDiffeomorph x))
  pullbackSectionEquiv := Φ₂₃.pullbackSectionEquiv.trans Φ₁₂.pullbackSectionEquiv
  pullbackSectionEquiv_apply s x := by
    simp only [LinearEquiv.trans_apply, SmoothLineBundleEquiv.pullbackSectionEquiv_apply]
    rfl

@[simp] theorem smoothLineBundleEquivTrans_baseDiffeomorph
    {E₁ H₁ K₁ E₂ H₂ K₂ E₃ H₃ K₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    [TopologicalSpace K₃] [ChartedSpace H₃ K₃]
    {V₁ : K₁ → Type*} [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
    {V₂ : K₂ → Type*} [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
    [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)]
    [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂]
    {V₃ : K₃ → Type*} [TopologicalSpace (TotalSpace ℝ V₃)] [∀ z, TopologicalSpace (V₃ z)]
    [∀ z, AddCommGroup (V₃ z)] [∀ z, Module ℝ (V₃ z)]
    [FiberBundle ℝ V₃] [VectorBundle ℝ ℝ V₃]
    (Φ₁₂ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂)
    (Φ₂₃ : SmoothLineBundleEquiv I₂ V₂ I₃ V₃) :
    (smoothLineBundleEquivTrans Φ₁₂ Φ₂₃).baseDiffeomorph =
      Φ₁₂.baseDiffeomorph.trans Φ₂₃.baseDiffeomorph :=
  rfl

theorem isKirillovEquiv_trans
    {E₁ H₁ K₁ E₂ H₂ K₂ E₃ H₃ K₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    [TopologicalSpace K₃] [ChartedSpace H₃ K₃]
    {V₁ : K₁ → Type*} [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
    {V₂ : K₂ → Type*} [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
    [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)]
    [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂]
    {V₃ : K₃ → Type*} [TopologicalSpace (TotalSpace ℝ V₃)] [∀ z, TopologicalSpace (V₃ z)]
    [∀ z, AddCommGroup (V₃ z)] [∀ z, Module ℝ (V₃ z)]
    [FiberBundle ℝ V₃] [VectorBundle ℝ ℝ V₃]
    {Φ₁₂ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂}
    {Φ₂₃ : SmoothLineBundleEquiv I₂ V₂ I₃ V₃}
    {B₁ : Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯}
    {B₂ : Cₛ^∞⟮I₂; ℝ, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮I₂; ℝ, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮I₂; ℝ, V₂⟯}
    {B₃ : Cₛ^∞⟮I₃; ℝ, V₃⟯ →ₗ[ℝ] Cₛ^∞⟮I₃; ℝ, V₃⟯ →ₗ[ℝ] Cₛ^∞⟮I₃; ℝ, V₃⟯}
    (h₁₂ : Φ₁₂.IsKirillovEquiv B₁ B₂) (h₂₃ : Φ₂₃.IsKirillovEquiv B₂ B₃) :
    (smoothLineBundleEquivTrans Φ₁₂ Φ₂₃).IsKirillovEquiv B₁ B₃ := by
  rw [SmoothLineBundleEquiv.isKirillovEquiv_iff] at h₁₂ h₂₃ ⊢
  intro s₁ s₂
  change B₁ (Φ₁₂.pullbackSectionEquiv (Φ₂₃.pullbackSectionEquiv s₁))
      (Φ₁₂.pullbackSectionEquiv (Φ₂₃.pullbackSectionEquiv s₂)) =
    Φ₁₂.pullbackSectionEquiv (Φ₂₃.pullbackSectionEquiv (B₃ s₁ s₂))
  rw [h₁₂, h₂₃]

end TransHelper

namespace SymplecticScalingBundleData

section AnnihilatorBundleEquiv

variable {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace ℝ S_grp]
  [Group S_grp] [LieGroup 𝓘(ℝ, ℝ) ∞ S_grp]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace S] [ChartedSpace HM S] [IsManifold IM ∞ S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
  {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂] [FiniteDimensional ℝ EK₂]
  [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂}
  [TopologicalSpace K₂] [ChartedSpace HK₂ K₂]
  [MulAction S_grp S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]
  [MulAction G S] [ContMDiffConstSMul IM ∞ G S] [ContMDiffSMul IG IM ∞ G S]
  [SMulCommClass G S_grp S]
  [MulAction G C] [ContMDiffConstSMul IC ∞ G C] [ContMDiffSMul IG IC ∞ G C]
  (d : SymplecticScalingBundleData (S_grp := S_grp) (IM := IM) (S := S) (IC := IC) (C := C))
  (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
  (hcomm : ∀ (g : G) (x : S), d.qS.proj (g • x) = g • d.qS.proj x)
  (hsig_inv : ∀ g : G,
    SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) d.sig = d.sig)
  (hΔ_inv : ∀ (g : G) (x : S),
    mfderiv IM IM (fun y : S ↦ g • y) x (fundamentalVectorField IM d.ξ x) =
      fundamentalVectorField IM d.ξ (g • x))

/-! ### 1. Equivalence between `IterQuotientDualLine` and `(𝒟⁰)* / G` -/

private def scaleRealLinearEquiv (r : ℝ) (hr : r ≠ 0) : ℝ ≃ₗ[ℝ] ℝ where
  toFun a := r * a
  invFun b := r⁻¹ * b
  left_inv a := by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  right_inv b := by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' c a := by simp only [smul_eq_mul, RingHom.id_apply]; ring

private def iterQuotientDualLineToAnnihilatorDualFiber (k : K₂) :
    IterQuotientDualLine d.qS q_C hcomm d.χ k ≃ₗ[ℝ]
      d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv k :=
  let core₁ := iterQuotientDualLineCore d.qS q_C hcomm d.χ
  let actD := d.annihilatorDualCotangentLiftAction q_C hcomm hsig_inv hΔ_inv
  let core₂ := SmoothActionQuotient.localQuotientLineCore actD
  have hk₁ : k ∈ (core₁.localTriv k).baseSet := by
    rw [baseSet_localTriv_iterQuotientDualLineCore]
    exact mem_iterTrivOpen_self d.qS q_C k
  have hk₂ : k ∈ (core₂.localTriv k).baseSet := by
    rw [SmoothActionQuotient.baseSet_localTriv_localQuotientLineCore]
    exact SmoothActionQuotient.mem_localChartOpen_self actD k
  let e₁ : IterQuotientDualLine d.qS q_C hcomm d.χ k ≃ₗ[ℝ] ℝ :=
    { toLinearMap := (core₁.localTriv k).linearMapAt ℝ k
      invFun := (core₁.localTriv k).symmₗ ℝ k
      left_inv := Trivialization.symmₗ_linearMapAt (core₁.localTriv k) hk₁
      right_inv := Trivialization.linearMapAt_symmₗ (core₁.localTriv k) hk₁ }
  let e₂ : d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv k ≃ₗ[ℝ] ℝ :=
    { toLinearMap := (core₂.localTriv k).linearMapAt ℝ k
      invFun := (core₂.localTriv k).symmₗ ℝ k
      left_inv := Trivialization.symmₗ_linearMapAt (core₂.localTriv k) hk₂
      right_inv := Trivialization.linearMapAt_symmₗ (core₂.localTriv k) hk₂ }
  let c := q_C.localSection k k
  let idx := (d.qS.associatedDualLineCore d.χ).indexAt
  let r := d.χ.eval (d.qS.transition c (idx c) c)
  e₁.trans ((scaleRealLinearEquiv r (d.χ.eval_ne_zero _)).trans e₂.symm)

/-- Smooth equivalence between `IterQuotientDualLine` and `AnnihilatorQuotientDualLine`
(`(𝒟⁰)* / G`) over `id_{K₂}`. -/
def iterQuotientDualLineEquivAnnihilatorQuotientDual :
    SmoothLineBundleEquiv IK₂ (IterQuotientDualLine d.qS q_C hcomm d.χ)
      IK₂ (d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv) where
  baseDiffeomorph := Diffeomorph.refl IK₂ K₂ ∞
  fiberEquiv := d.iterQuotientDualLineToAnnihilatorDualFiber q_C hcomm hsig_inv hΔ_inv
  pullbackSectionEquiv :=
    let Q₁ := equivariantContactQuotient d.qS q_C hcomm d.χ
    let Q₂ := d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv
    let E := d.associatedDualEquivAnnihilatorDual
    { toFun := fun s ↦
        Q₁.descendSection (E.pullbackSectionEquiv (Q₂.liftSection s)) (by
          rw [EquivariantLineBundleQuotient.isEquivariantSection_iff]
          intro g
          rw [equivariantContactQuotient_sectionAction]
          apply E.pullbackSectionEquiv.symm.injective
          dsimp only [E]
          rw [← d.associatedDualEquivAnnihilatorDual_sectionAction q_C hcomm hsig_inv hΔ_inv g
            (d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv (Q₂.liftSection s)),
            LinearEquiv.symm_apply_apply]
          have hlift : Q₂.IsEquivariantSection (Q₂.liftSection s) :=
            Q₂.isEquivariantSection_liftSection s
          rw [EquivariantLineBundleQuotient.isEquivariantSection_iff] at hlift
          rw [← d.equivariantAnnihilatorDualQuotient_sectionAction q_C hcomm hsig_inv hΔ_inv]
          exact hlift g)
      invFun := fun s₁ ↦
        Q₂.descendSection (E.pullbackSectionEquiv.symm (Q₁.liftSection s₁)) (by
          rw [EquivariantLineBundleQuotient.isEquivariantSection_iff]
          intro g
          rw [d.equivariantAnnihilatorDualQuotient_sectionAction]
          dsimp only [E]
          rw [d.associatedDualEquivAnnihilatorDual_sectionAction]
          have hlift : Q₁.IsEquivariantSection (Q₁.liftSection s₁) :=
            Q₁.isEquivariantSection_liftSection s₁
          rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
            equivariantContactQuotient_sectionAction] at hlift
          exact congrArg d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.symm (hlift g))
      left_inv := fun s ↦ by
        apply Q₂.liftSection_injective
        rw [EquivariantLineBundleQuotient.liftSection_descendSection]
        apply E.pullbackSectionEquiv.injective
        rw [LinearEquiv.apply_symm_apply, EquivariantLineBundleQuotient.liftSection_descendSection]
      right_inv := fun s₁ ↦ by
        apply Q₁.liftSection_injective
        rw [EquivariantLineBundleQuotient.liftSection_descendSection]
        apply E.pullbackSectionEquiv.symm.injective
        rw [LinearEquiv.symm_apply_apply, EquivariantLineBundleQuotient.liftSection_descendSection]
      map_add' := fun s₁ s₂ ↦ by
        apply Q₁.liftSection_injective
        rw [Q₁.liftSection_descendSection, Q₁.liftSection_add,
          Q₁.liftSection_descendSection, Q₁.liftSection_descendSection,
          Q₂.liftSection_add, map_add]
      map_smul' := fun r s ↦ by
        apply Q₁.liftSection_injective
        rw [RingHom.id_apply, Q₁.liftSection_descendSection, Q₁.liftSection_smul_real,
          Q₁.liftSection_descendSection, Q₂.liftSection_smul_real, map_smul] }
  pullbackSectionEquiv_apply s k := by
    let Q₁ := equivariantContactQuotient d.qS q_C hcomm d.χ
    let Q₂ := d.equivariantAnnihilatorDualQuotient q_C hcomm hsig_inv hΔ_inv
    let E := d.associatedDualEquivAnnihilatorDual
    let actD := d.annihilatorDualCotangentLiftAction q_C hcomm hsig_inv hΔ_inv
    let core₁ := iterQuotientDualLineCore d.qS q_C hcomm d.χ
    let core₂ := SmoothActionQuotient.localQuotientLineCore actD
    have hk₁ : k ∈ (core₁.localTriv k).baseSet := by
      rw [baseSet_localTriv_iterQuotientDualLineCore]
      exact mem_iterTrivOpen_self d.qS q_C k
    have hk₂ : k ∈ (core₂.localTriv k).baseSet := by
      rw [SmoothActionQuotient.baseSet_localTriv_localQuotientLineCore]
      exact SmoothActionQuotient.mem_localChartOpen_self actD k
    let hAnn : Cₛ^∞⟮IC; ℝ, d.AnnihilatorDual⟯ := Q₂.liftSection s
    let hC : Cₛ^∞⟮IC; ℝ, d.qS.AssociatedDualLine d.χ⟯ := E.pullbackSectionEquiv hAnn
    have hhC : Q₁.IsEquivariantSection hC := by
      rw [EquivariantLineBundleQuotient.isEquivariantSection_iff]
      intro g
      rw [equivariantContactQuotient_sectionAction]
      apply E.pullbackSectionEquiv.symm.injective
      dsimp only [E]
      rw [← d.associatedDualEquivAnnihilatorDual_sectionAction q_C hcomm hsig_inv hΔ_inv g hC]
      dsimp only [hC, E]
      rw [LinearEquiv.symm_apply_apply]
      have hlift : Q₂.IsEquivariantSection hAnn := Q₂.isEquivariantSection_liftSection s
      rw [EquivariantLineBundleQuotient.isEquivariantSection_iff] at hlift
      rw [← d.equivariantAnnihilatorDualQuotient_sectionAction q_C hcomm hsig_inv hΔ_inv]
      exact hlift g
    let idx := (d.qS.associatedDualLineCore d.χ).indexAt
    let c := q_C.localSection k k
    change Q₁.descendSection hC hhC k =
      (core₁.localTriv k).symmₗ ℝ k
        ((d.χ.eval (d.qS.transition c (idx c) c))⁻¹ * (((core₂.localTriv k).linearMapAt ℝ k) (s k)))
    rw [descendSection_equivariantContactQuotient_apply]
    congr 1
    have hc_triv : c ∈ d.qS.trivOpen c := d.qS.mem_trivOpen_self c
    rw [iterLocalSection_eq, d.qS.sectionToHomogeneousFun_apply]
    have hx₀_proj : d.qS.proj (d.qS.localSection c c) = c := d.qS.proj_localSection hc_triv
    rw [d.qS.associatedDualPairing_eq_localTriv d.χ (idx c),
      d.qS.localTriv_associatedLineCore_eq_mul d.χ (idx c) (d.qS.proj (d.qS.localSection c c)),
      d.qS.associatedLineCore_localTriv_mk d.χ (d.qS.mem_trivOpen_self _) 1]
    have hpair : (⟨d.qS.proj (d.qS.localSection c c),
        hC (d.qS.proj (d.qS.localSection c c))⟩ :
        TotalSpace ℝ (d.qS.AssociatedDualLine d.χ)) = ⟨c, hC c⟩ := by
      rw [hx₀_proj]
    rw [hpair, hx₀_proj, d.qS.localCoord_localSection c hc_triv,
      SmoothRealCharacter.eval_one, mul_one, mul_one]
    have hCc : hC c = (d.dualFiberEquiv c).symm (hAnn c) := by
      dsimp only [hC, E]
      rw [SmoothLineBundleEquiv.pullbackSectionEquiv_apply]
      rfl
    have htriv_c :
        (((d.qS.associatedDualLineCore d.χ).localTriv (idx c)) ⟨c, hC c⟩).2 =
          (trivializationAt ℝ d.AnnihilatorDual c ⟨c, hAnn c⟩).2 := by
      rw [hCc]
      exact (AnnihilatorDual.trivializationAt_apply c c (hAnn c)).symm
    rw [htriv_c, d.equivariantAnnihilatorDualQuotient_liftSection_localSection q_C hcomm hsig_inv
      hΔ_inv s k]
    rw [← congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k) hk₂)
      (s k)]
    ring

/-! ### 2. Equivalence between `IterQuotientLine` and `𝒟⁰ / G` -/

private lemma mk_cast_annihilator {c₁ c₂ : C} (hc : c₁ = c₂) (v : d.AnnihilatorLine c₁) :
    (⟨c₂, hc ▸ v⟩ : TotalSpace ℝ d.AnnihilatorLine) = ⟨c₁, v⟩ := by
  subst hc; rfl

omit [ContMDiffSMul IG IM ∞ G S] [ContMDiffConstSMul IC ∞ G C]
  [ContMDiffSMul IG IC ∞ G C] in
private lemma annihilatorAt_smul_mk (s : S_grp) (x : S) :
    (⟨d.qS.proj (s • x), d.annihilatorAt (s • x)⟩ : TotalSpace ℝ d.AnnihilatorLine) =
      ⟨d.qS.proj x, d.χ.eval s • d.annihilatorAt x⟩ := by
  have hproj : d.qS.proj (s • x) = d.qS.proj x := d.qS.proj_smul s x
  have hval : d.annihilatorAt (s • x) = hproj.symm ▸ (d.χ.eval s • d.annihilatorAt x) := by
    apply AnnihilatorLine.ext; apply Subtype.ext; ext u
    have hcast : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (a : d.AnnihilatorLine c₁),
        ((hc ▸ a : d.AnnihilatorLine c₂).toAnnihilator : TangentSpace IC c₂ →L[ℝ] ℝ) u =
          (a.toAnnihilator : TangentSpace IC c₁ →L[ℝ] ℝ) u := by
      rintro _ _ rfl _; rfl
    have hcast' : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (f : TangentSpace IC c₁ →L[ℝ] ℝ),
        ((hc ▸ f : TangentSpace IC c₂ →L[ℝ] ℝ) u) = f u := by
      rintro _ _ rfl _; rfl
    have hs := congrArg (fun (f : TangentSpace IC (d.qS.proj (s • x)) →L[ℝ] ℝ) ↦ f u)
      (d.covectorAt_smul s x)
    rw [hcast hproj.symm]
    change (d.covectorAt (s • x)) u = (d.χ.eval s • d.covectorAt x) u
    rw [hs]
    exact hcast' _ (d.χ.eval s • d.covectorAt x)
  rw [hval]
  exact d.mk_cast_annihilator hproj.symm (d.χ.eval s • d.annihilatorAt x)

private def annihilatorBasisTotal (k₀ k : K₂) : TotalSpace ℝ d.AnnihilatorLine :=
  ⟨d.qS.proj (iterLocalSection d.qS q_C k₀ k),
    d.annihilatorAt (iterLocalSection d.qS q_C k₀ k)⟩

omit [LieGroup IG ∞ G] [FiniteDimensional ℝ EK₂] [MulAction G S]
  [ContMDiffConstSMul IM ∞ G S] [SMulCommClass G S_grp S] [ContMDiffSMul IG IM ∞ G S]
  [ContMDiffConstSMul IC ∞ G C] [ContMDiffSMul IG IC ∞ G C] in
private lemma proj_annihilatorBasisTotal {k₀ k : K₂} (hk : k ∈ iterTrivOpen d.qS q_C k₀) :
    (d.annihilatorBasisTotal q_C k₀ k).proj = q_C.localSection k₀ k :=
  proj_S_iterLocalSection d.qS q_C hk

private def annihilatorBasisScalar (k : K₂) : ℝ :=
  (trivializationAt ℝ d.AnnihilatorLine (q_C.localSection k k)
    (d.annihilatorBasisTotal q_C k k)).2

omit [LieGroup IG ∞ G] [FiniteDimensional ℝ EK₂] [MulAction G S]
  [ContMDiffConstSMul IM ∞ G S] [SMulCommClass G S_grp S] [ContMDiffSMul IG IM ∞ G S]
  [ContMDiffConstSMul IC ∞ G C] [ContMDiffSMul IG IC ∞ G C] in
private lemma annihilatorBasisScalar_ne_zero (k : K₂) :
    d.annihilatorBasisScalar q_C k ≠ 0 := by
  let c := q_C.localSection k k
  let e := trivializationAt ℝ d.AnnihilatorLine c
  have hk_self : k ∈ iterTrivOpen d.qS q_C k := mem_iterTrivOpen_self d.qS q_C k
  have hproj : (d.annihilatorBasisTotal q_C k k).proj = c :=
    d.proj_annihilatorBasisTotal q_C hk_self
  have hc_base : c ∈ e.baseSet := mem_baseSet_trivializationAt ℝ d.AnnihilatorLine c
  intro h0
  apply d.annihilatorAt_ne_zero (iterLocalSection d.qS q_C k k)
  let z_mk : TotalSpace ℝ d.AnnihilatorLine :=
    ⟨c, hproj ▸ (d.annihilatorBasisTotal q_C k k).2⟩
  have hz : z_mk = d.annihilatorBasisTotal q_C k k :=
    d.mk_cast_annihilator hproj (d.annihilatorBasisTotal q_C k k).2
  have h0' : (e z_mk).2 = 0 := by rw [hz]; exact h0
  have hsym := e.symmₗ_linearMapAt (R := ℝ) hc_base z_mk.2
  have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hc_base) z_mk.2
  have h0'' : e.linearMapAt ℝ c z_mk.2 = 0 := hlin.trans h0'
  rw [h0'', map_zero] at hsym
  have hfib : (hproj ▸ (d.annihilatorBasisTotal q_C k k).2 : d.AnnihilatorLine c) = 0 := hsym.symm
  have hgen : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (v : d.AnnihilatorLine c₁),
      (hc ▸ v : d.AnnihilatorLine c₂) = 0 → v = 0 := by
    rintro _ _ rfl _ hv; exact hv
  exact hgen hproj _ hfib

private def iterQuotientLineToAnnihilatorFiber (k : K₂) :
    IterQuotientLine d.qS q_C hcomm d.χ k ≃ₗ[ℝ]
      d.AnnihilatorQuotientLine q_C hcomm hsig_inv hΔ_inv k :=
  let core₁ := iterQuotientLineCore d.qS q_C hcomm d.χ
  let actL := d.annihilatorCotangentLiftAction q_C hcomm hsig_inv hΔ_inv
  let core₂ := SmoothActionQuotient.localQuotientLineCore actL
  have hk₁ : k ∈ (core₁.localTriv k).baseSet := by
    rw [baseSet_localTriv_iterQuotientLineCore]
    exact mem_iterTrivOpen_self d.qS q_C k
  have hk₂ : k ∈ (core₂.localTriv k).baseSet := by
    rw [SmoothActionQuotient.baseSet_localTriv_localQuotientLineCore]
    exact SmoothActionQuotient.mem_localChartOpen_self actL k
  let e₁ : IterQuotientLine d.qS q_C hcomm d.χ k ≃ₗ[ℝ] ℝ :=
    { toLinearMap := (core₁.localTriv k).linearMapAt ℝ k
      invFun := (core₁.localTriv k).symmₗ ℝ k
      left_inv := Trivialization.symmₗ_linearMapAt (core₁.localTriv k) hk₁
      right_inv := Trivialization.linearMapAt_symmₗ (core₁.localTriv k) hk₁ }
  let e₂ : d.AnnihilatorQuotientLine q_C hcomm hsig_inv hΔ_inv k ≃ₗ[ℝ] ℝ :=
    { toLinearMap := (core₂.localTriv k).linearMapAt ℝ k
      invFun := (core₂.localTriv k).symmₗ ℝ k
      left_inv := Trivialization.symmₗ_linearMapAt (core₂.localTriv k) hk₂
      right_inv := Trivialization.linearMapAt_symmₗ (core₂.localTriv k) hk₂ }
  e₁.trans ((scaleRealLinearEquiv (d.annihilatorBasisScalar q_C k)
    (d.annihilatorBasisScalar_ne_zero q_C k)).trans e₂.symm)

private lemma annihilatorTriv_snd_smul_symmₗ_one_eq
    (e : Trivialization ℝ (π ℝ d.AnnihilatorLine)) [e.IsLinear ℝ]
    {c : C} (hc : c ∈ e.baseSet) (v : d.AnnihilatorLine c) :
    (e ⟨c, v⟩).2 • e.symmₗ ℝ c 1 = v := by
  have h1 : (e ⟨c, (e ⟨c, v⟩).2 • e.symmₗ ℝ c 1⟩).2 = (e ⟨c, v⟩).2 := by
    rw [(e.linear ℝ hc).map_smul, smul_eq_mul]
    have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hc) (e.symmₗ ℝ c 1)
    rw [← hlin, Trivialization.linearMapAt_symmₗ e hc 1, mul_one]
  have hlin1 := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hc)
    ((e ⟨c, v⟩).2 • e.symmₗ ℝ c 1)
  have hlin2 := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hc) v
  have hL : e.linearMapAt ℝ c ((e ⟨c, v⟩).2 • e.symmₗ ℝ c 1) = e.linearMapAt ℝ c v := by
    rw [hlin1, hlin2, h1]
  have hsym := congrArg (e.symmₗ ℝ c) hL
  rwa [Trivialization.symmₗ_linearMapAt e hc, Trivialization.symmₗ_linearMapAt e hc] at hsym

omit [FiniteDimensional ℝ EK₂] in
private lemma annihilatorLine_coord_in_chart
    (k₀ : K₂) {k : K₂}
    (hk_triv : k ∈ q_C.trivOpen k₀)
    (hk_e₀ : q_C.localSection k₀ k ∈
      (trivializationAt ℝ d.AnnihilatorLine (q_C.localSection k₀ k₀)).baseSet)
    (hk_iter : k ∈ iterTrivOpen d.qS q_C k₀)
    (v : IterQuotientLine d.qS q_C hcomm d.χ k) :
    (((SmoothActionQuotient.localQuotientLineCore
        (d.annihilatorCotangentLiftAction q_C hcomm hsig_inv hΔ_inv)).localTriv k₀)
        ⟨k, d.iterQuotientLineToAnnihilatorFiber q_C hcomm hsig_inv hΔ_inv k v⟩).2 =
      (((iterQuotientLineCore d.qS q_C hcomm d.χ).localTriv k₀) ⟨k, v⟩).2 *
        (trivializationAt ℝ d.AnnihilatorLine (q_C.localSection k₀ k₀)
          (d.annihilatorBasisTotal q_C k₀ k)).2 := by
  let core₁ := iterQuotientLineCore d.qS q_C hcomm d.χ
  let actL := d.annihilatorCotangentLiftAction q_C hcomm hsig_inv hΔ_inv
  let core₂ := SmoothActionQuotient.localQuotientLineCore actL
  have hk_self : k ∈ iterTrivOpen d.qS q_C k := mem_iterTrivOpen_self d.qS q_C k
  have hk₁_base : k ∈ (core₁.localTriv k).baseSet := by
    rw [baseSet_localTriv_iterQuotientLineCore]; exact hk_self
  have hk_qC : k ∈ q_C.trivOpen k := q_C.mem_trivOpen_self k
  have hk₂_base : k ∈ (core₂.localTriv k).baseSet := by
    rw [SmoothActionQuotient.baseSet_localTriv_localQuotientLineCore]
    exact SmoothActionQuotient.mem_localChartOpen_self actL k
  let c₀ := q_C.localSection k₀ k₀
  let c_k := q_C.localSection k k
  let e₀ := trivializationAt ℝ d.AnnihilatorLine c₀
  let e_k := trivializationAt ℝ d.AnnihilatorLine c_k
  have hck_base : c_k ∈ e_k.baseSet := mem_baseSet_trivializationAt ℝ d.AnnihilatorLine c_k
  let r : ℝ := ((core₁.localTriv k) ⟨k, v⟩).2
  let lam_k : ℝ := d.annihilatorBasisScalar q_C k
  let s_tr := iterScaleTransition d.qS q_C k₀ k k
  have hLHS_triv₂ :
      ((core₂.localTriv k)
          ⟨k, d.iterQuotientLineToAnnihilatorFiber q_C hcomm hsig_inv hΔ_inv k v⟩).2 =
        r * lam_k := by
    have hlin₁ := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₁.localTriv k)
      hk₁_base) v
    have hlin₂ := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k)
      hk₂_base) (d.iterQuotientLineToAnnihilatorFiber q_C hcomm hsig_inv hΔ_inv k v)
    rw [← hlin₂]
    change ((core₂.localTriv k).linearMapAt ℝ k)
      ((core₂.localTriv k).symmₗ ℝ k
        (lam_k * ((core₁.localTriv k).linearMapAt ℝ k) v)) = r * lam_k
    rw [Trivialization.linearMapAt_symmₗ (core₂.localTriv k) hk₂_base, hlin₁, mul_comm]
  have hLHS :
      ((core₂.localTriv k₀)
          ⟨k, d.iterQuotientLineToAnnihilatorFiber q_C hcomm hsig_inv hΔ_inv k v⟩).2 =
        r * (SmoothActionQuotient.localCoordChangeScalar actL k k₀ k * lam_k) := by
    rw [SmoothActionQuotient.localTriv_localQuotientLineCore_eq_mul actL k₀ k, hLHS_triv₂]
    ring
  have hproj_k : (d.annihilatorBasisTotal q_C k k).proj = c_k :=
    d.proj_annihilatorBasisTotal q_C hk_self
  have hx_k : d.annihilatorBasisTotal q_C k k =
      ⟨c_k, hproj_k ▸ (d.annihilatorBasisTotal q_C k k).2⟩ :=
    (d.mk_cast_annihilator hproj_k (d.annihilatorBasisTotal q_C k k).2).symm
  have hfib_k : (hproj_k ▸ (d.annihilatorBasisTotal q_C k k).2 : d.AnnihilatorLine c_k) =
      lam_k • e_k.symmₗ ℝ c_k 1 := by
    have h := (d.annihilatorTriv_snd_smul_symmₗ_one_eq e_k hck_base
      (hproj_k ▸ (d.annihilatorBasisTotal q_C k k).2)).symm
    have hcoord_eq : (e_k ⟨c_k, hproj_k ▸ (d.annihilatorBasisTotal q_C k k).2⟩).2 = lam_k := by
      have hmk : (⟨c_k, hproj_k ▸ (d.annihilatorBasisTotal q_C k k).2⟩ :
          TotalSpace ℝ d.AnnihilatorLine) = d.annihilatorBasisTotal q_C k k := hx_k.symm
      rw [hmk]; rfl
    rwa [hcoord_eq] at h
  have htr : q_C.transition k k₀ k • c_k = q_C.localSection k₀ k :=
    q_C.transition_smul_localSection hk_qC hk_triv
  have htr_mem : q_C.transition k k₀ k • c_k ∈ e₀.baseSet := htr ▸ hk_e₀
  have hcc_mul : SmoothActionQuotient.localCoordChangeScalar actL k k₀ k * lam_k =
      (e₀ (actL.act (q_C.transition k k₀ k) (d.annihilatorBasisTotal q_C k k))).2 := by
    calc SmoothActionQuotient.localCoordChangeScalar actL k k₀ k * lam_k
        = lam_k * SmoothActionQuotient.localCoordChangeScalar actL k k₀ k := mul_comm _ _
      _ = (e₀ (actL.act (q_C.transition k k₀ k) ⟨c_k, lam_k • e_k.symmₗ ℝ c_k 1⟩)).2 := by
          rw [actL.trivialization_act_smul e₀ (q_C.transition k k₀ k) htr_mem,
            ← SmoothActionQuotient.localCoordChangeScalar_eq actL k k₀ k]
      _ = (e₀ (actL.act (q_C.transition k k₀ k) (d.annihilatorBasisTotal q_C k k))).2 := by
          rw [← hfib_k, ← hx_k]
  have hsmul_iter := iterScaleTransition_smul_eq d.qS q_C hcomm hk_iter hk_self
  have hact_s : actL.act (q_C.transition k₀ k k) (d.annihilatorBasisTotal q_C k₀ k) =
      ⟨d.qS.proj (s_tr • iterLocalSection d.qS q_C k k),
        d.annihilatorAt (s_tr • iterLocalSection d.qS q_C k k)⟩ := by
    change actL.act (q_C.transition k₀ k k)
        ⟨d.qS.proj (iterLocalSection d.qS q_C k₀ k),
          d.annihilatorAt (iterLocalSection d.qS q_C k₀ k)⟩ = _
    rw [d.annihilatorCotangentLift_annihilatorAt q_C hcomm hsig_inv hΔ_inv, hsmul_iter]
  rw [d.annihilatorAt_smul_mk] at hact_s
  have hact_inv : actL.act (q_C.transition k k₀ k)
      (actL.act (q_C.transition k₀ k k) (d.annihilatorBasisTotal q_C k₀ k)) =
      d.annihilatorBasisTotal q_C k₀ k := by
    rw [← actL.mul_act, q_C.transition_symm hk_qC hk_triv, mul_inv_cancel, actL.one_act]
  have hact_line :
      actL.act (q_C.transition k k₀ k)
        ⟨d.qS.proj (iterLocalSection d.qS q_C k k),
          d.χ.eval s_tr • d.annihilatorAt (iterLocalSection d.qS q_C k k)⟩ =
        d.annihilatorBasisTotal q_C k₀ k := by
    rw [← hact_s]; exact hact_inv
  have he₀_smul :
      (e₀ (actL.act (q_C.transition k k₀ k) (d.annihilatorBasisTotal q_C k k))).2 =
        (d.χ.eval s_tr)⁻¹ * (e₀ (d.annihilatorBasisTotal q_C k₀ k)).2 := by
    have hproj_mem₀ :
        q_C.transition k k₀ k • d.qS.proj (iterLocalSection d.qS q_C k k) ∈ e₀.baseSet := by
      rw [proj_S_iterLocalSection d.qS q_C hk_self]; exact htr_mem
    have hscale := actL.trivialization_act_smul e₀ (q_C.transition k k₀ k) hproj_mem₀
      (d.χ.eval s_tr) (d.annihilatorAt (iterLocalSection d.qS q_C k k))
    change _ = _
    have hLHS_s :
        d.χ.eval s_tr * (e₀ (actL.act (q_C.transition k k₀ k)
          (d.annihilatorBasisTotal q_C k k))).2 =
          (e₀ (actL.act (q_C.transition k k₀ k)
            ⟨d.qS.proj (iterLocalSection d.qS q_C k k),
              d.χ.eval s_tr • d.annihilatorAt (iterLocalSection d.qS q_C k k)⟩)).2 :=
      hscale.symm
    have hinv_cancel := congrArg (fun x ↦ (d.χ.eval s_tr)⁻¹ * x) hLHS_s
    rw [← mul_assoc, inv_mul_cancel₀ (d.χ.eval_ne_zero s_tr), one_mul] at hinv_cancel
    rw [hinv_cancel, hact_line]
  have hRHS₁ :
      ((core₁.localTriv k₀) ⟨k, v⟩).2 = (d.χ.eval s_tr)⁻¹ * r :=
    localTriv_iterQuotientLineCore_eq_mul d.qS q_C hcomm d.χ k₀ k v
  rw [hLHS, hcc_mul, he₀_smul, hRHS₁]
  ring

private lemma contMDiffOn_annihilator_triv_snd
    (e : Trivialization ℝ (π ℝ d.AnnihilatorLine)) [e.IsLinear ℝ] [MemTrivializationAtlas e] :
    ContMDiffOn (IC.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace ℝ d.AnnihilatorLine ↦ (e z).2)
      (π ℝ d.AnnihilatorLine ⁻¹' e.baseSet) := by
  intro z₀ hz₀
  apply ContMDiffAt.contMDiffWithinAt
  let e₀ := trivializationAt ℝ d.AnnihilatorLine z₀.proj
  have hz₀_e₀ : z₀.proj ∈ e₀.baseSet := mem_baseSet_trivializationAt ℝ d.AnnihilatorLine z₀.proj
  have hnbhd : π ℝ d.AnnihilatorLine ⁻¹' (e₀.baseSet ∩ e.baseSet) ∈ 𝓝 z₀ :=
    ((e₀.open_baseSet.inter e.open_baseSet).preimage
      (FiberBundle.continuous_proj ℝ d.AnnihilatorLine)).mem_nhds ⟨hz₀_e₀, hz₀⟩
  have hcc : ContMDiffAt (IC.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
      (fun z : TotalSpace ℝ d.AnnihilatorLine ↦ (e₀.coordChangeL ℝ e z.proj : ℝ →L[ℝ] ℝ)) z₀ :=
    ((contMDiffOn_coordChangeL (IB := IC) e₀ e).contMDiffAt
      ((e₀.open_baseSet.inter e.open_baseSet).mem_nhds ⟨hz₀_e₀, hz₀⟩)).comp z₀
      (Bundle.contMDiffAt_proj d.AnnihilatorLine)
  have hfst : ContMDiffAt (IC.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace ℝ d.AnnihilatorLine ↦ (e₀ z).2) z₀ := by
    have hid : ContMDiffAt (IC.prod 𝓘(ℝ, ℝ)) (IC.prod 𝓘(ℝ, ℝ)) ∞ id z₀ := contMDiffAt_id
    rw [Bundle.contMDiffAt_totalSpace_iff] at hid
    exact hid.2
  refine (hcc.clm_apply hfst).congr_of_eventuallyEq ?_
  filter_upwards [hnbhd] with z hz
  have h1 := e₀.coordChangeL_apply (R := ℝ) e hz (e₀ z).2
  rw [e₀.symm_apply_apply_mk hz.1 z.2] at h1
  exact h1.symm

omit [LieGroup IG ∞ G] [FiniteDimensional ℝ EK₂] [MulAction G S]
  [ContMDiffConstSMul IM ∞ G S] [SMulCommClass G S_grp S] [ContMDiffSMul IG IM ∞ G S]
  [ContMDiffConstSMul IC ∞ G C] [ContMDiffSMul IG IC ∞ G C] in
private lemma annihilator_basis_coord_smooth_and_ne_zero (k₀ : K₂) :
    let e₀ := trivializationAt ℝ d.AnnihilatorLine (q_C.localSection k₀ k₀)
    let U := (q_C.trivOpen k₀ ∩ (q_C.localSection k₀) ⁻¹' e₀.baseSet) ∩ iterTrivOpen d.qS q_C k₀
    ContMDiffOn IK₂ 𝓘(ℝ, ℝ) ∞ (fun k ↦ (e₀ (d.annihilatorBasisTotal q_C k₀ k)).2) U ∧
      ∀ k ∈ U, (e₀ (d.annihilatorBasisTotal q_C k₀ k)).2 ≠ 0 := by
  intro e₀ U
  have hf : ContMDiffOn IK₂ (IC.prod 𝓘(ℝ, ℝ)) ∞ (d.annihilatorBasisTotal q_C k₀) U :=
    d.contMDiff_annihilatorAt.comp_contMDiffOn
      ((contMDiffOn_iterLocalSection d.qS q_C k₀).mono Set.inter_subset_right)
  refine ⟨(d.contMDiffOn_annihilator_triv_snd e₀).comp hf fun k hk ↦ ?_, fun k hk h0 ↦ ?_⟩
  · change (d.annihilatorBasisTotal q_C k₀ k).proj ∈ e₀.baseSet
    rw [d.proj_annihilatorBasisTotal q_C hk.2]
    exact hk.1.2
  · apply d.annihilatorAt_ne_zero (iterLocalSection d.qS q_C k₀ k)
    have hproj : (d.annihilatorBasisTotal q_C k₀ k).proj = q_C.localSection k₀ k :=
      d.proj_annihilatorBasisTotal q_C hk.2
    let z_mk : TotalSpace ℝ d.AnnihilatorLine :=
      ⟨q_C.localSection k₀ k, hproj ▸ (d.annihilatorBasisTotal q_C k₀ k).2⟩
    have hz : z_mk = d.annihilatorBasisTotal q_C k₀ k :=
      d.mk_cast_annihilator hproj (d.annihilatorBasisTotal q_C k₀ k).2
    have h0' : (e₀ z_mk).2 = 0 := by rw [hz]; exact h0
    have hsym := e₀.symmₗ_linearMapAt (R := ℝ) hk.1.2 z_mk.2
    have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e₀ hk.1.2) z_mk.2
    have h0'' : e₀.linearMapAt ℝ (q_C.localSection k₀ k) z_mk.2 = 0 := hlin.trans h0'
    rw [h0'', map_zero] at hsym
    have hfib : (hproj ▸ (d.annihilatorBasisTotal q_C k₀ k).2 :
        d.AnnihilatorLine (q_C.localSection k₀ k)) = 0 := hsym.symm
    have hgen : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (v : d.AnnihilatorLine c₁),
        (hc ▸ v : d.AnnihilatorLine c₂) = 0 → v = 0 := by
      rintro _ _ rfl _ hv; exact hv
    exact hgen hproj _ hfib

/-- Smooth equivalence between `IterQuotientLine` and `AnnihilatorQuotientLine` (`𝒟⁰ / G`)
over `id_{K₂}`. -/
def iterQuotientLineEquivAnnihilatorQuotient :
    SmoothLineBundleEquiv IK₂ (IterQuotientLine d.qS q_C hcomm d.χ)
      IK₂ (d.AnnihilatorQuotientLine q_C hcomm hsig_inv hΔ_inv) where
  baseDiffeomorph := Diffeomorph.refl IK₂ K₂ ∞
  fiberEquiv := d.iterQuotientLineToAnnihilatorFiber q_C hcomm hsig_inv hΔ_inv
  pullbackSectionEquiv :=
    let core₁ := iterQuotientLineCore d.qS q_C hcomm d.χ
    let actL := d.annihilatorCotangentLiftAction q_C hcomm hsig_inv hΔ_inv
    let core₂ := SmoothActionQuotient.localQuotientLineCore actL
    let Φ := d.iterQuotientLineToAnnihilatorFiber q_C hcomm hsig_inv hΔ_inv
    { toFun := fun s ↦
        ⟨fun k ↦ (Φ k).symm (s k), fun k₀ ↦ by
          rw [Bundle.contMDiffAt_section_iff, trivializationAt_iterQuotientLine]
          let e₀ := trivializationAt ℝ d.AnnihilatorLine (q_C.localSection k₀ k₀)
          let U :=
            (q_C.trivOpen k₀ ∩ (q_C.localSection k₀) ⁻¹' e₀.baseSet) ∩ iterTrivOpen d.qS q_C k₀
          have hU₁_open : IsOpen (q_C.trivOpen k₀ ∩ (q_C.localSection k₀) ⁻¹' e₀.baseSet) :=
            (q_C.contMDiffOn_localSection k₀).continuousOn.isOpen_inter_preimage
              (q_C.isOpen_trivOpen k₀) e₀.open_baseSet
          have hU_open : IsOpen U := hU₁_open.inter (isOpen_iterTrivOpen d.qS q_C k₀)
          have hk₀U : k₀ ∈ U :=
            ⟨⟨q_C.mem_trivOpen_self k₀, mem_baseSet_trivializationAt ℝ d.AnnihilatorLine _⟩,
              mem_iterTrivOpen_self d.qS q_C k₀⟩
          have hU_nhds : U ∈ 𝓝 k₀ := hU_open.mem_nhds hk₀U
          have hs_triv : ContMDiffAt IK₂ 𝓘(ℝ, ℝ) ∞
              (fun k ↦ ((core₂.localTriv k₀) ⟨k, s k⟩).2) k₀ := by
            have hs := s.contMDiff k₀
            rw [Bundle.contMDiffAt_section_iff,
              SmoothActionQuotient.trivializationAt_localQuotientLine] at hs
            exact hs
          obtain ⟨hlam_on, hlam_ne⟩ := d.annihilator_basis_coord_smooth_and_ne_zero q_C k₀
          have hlam_at : ContMDiffAt IK₂ 𝓘(ℝ, ℝ) ∞
              (fun k ↦ (e₀ (d.annihilatorBasisTotal q_C k₀ k)).2) k₀ :=
            hlam_on.contMDiffAt hU_nhds
          refine (hs_triv.div₀ hlam_at (hlam_ne k₀ hk₀U)).congr_of_eventuallyEq ?_
          filter_upwards [hU_nhds] with k hk
          have hcoord := d.annihilatorLine_coord_in_chart q_C hcomm hsig_inv hΔ_inv k₀
            hk.1.1 hk.1.2 hk.2 ((Φ k).symm (s k))
          rw [LinearEquiv.apply_symm_apply] at hcoord
          dsimp only [Pi.div_apply]
          rw [hcoord, mul_div_cancel_right₀ _ (hlam_ne k hk)]⟩
      invFun := fun s₁ ↦
        ⟨fun k ↦ Φ k (s₁ k), fun k₀ ↦ by
          rw [Bundle.contMDiffAt_section_iff,
            SmoothActionQuotient.trivializationAt_localQuotientLine]
          let e₀ := trivializationAt ℝ d.AnnihilatorLine (q_C.localSection k₀ k₀)
          let U :=
            (q_C.trivOpen k₀ ∩ (q_C.localSection k₀) ⁻¹' e₀.baseSet) ∩ iterTrivOpen d.qS q_C k₀
          have hU₁_open : IsOpen (q_C.trivOpen k₀ ∩ (q_C.localSection k₀) ⁻¹' e₀.baseSet) :=
            (q_C.contMDiffOn_localSection k₀).continuousOn.isOpen_inter_preimage
              (q_C.isOpen_trivOpen k₀) e₀.open_baseSet
          have hU_open : IsOpen U := hU₁_open.inter (isOpen_iterTrivOpen d.qS q_C k₀)
          have hk₀U : k₀ ∈ U :=
            ⟨⟨q_C.mem_trivOpen_self k₀, mem_baseSet_trivializationAt ℝ d.AnnihilatorLine _⟩,
              mem_iterTrivOpen_self d.qS q_C k₀⟩
          have hU_nhds : U ∈ 𝓝 k₀ := hU_open.mem_nhds hk₀U
          have hs₁_triv : ContMDiffAt IK₂ 𝓘(ℝ, ℝ) ∞
              (fun k ↦ ((core₁.localTriv k₀) ⟨k, s₁ k⟩).2) k₀ := by
            have hs₁ := s₁.contMDiff k₀
            rw [Bundle.contMDiffAt_section_iff, trivializationAt_iterQuotientLine] at hs₁
            exact hs₁
          obtain ⟨hlam_on, _⟩ := d.annihilator_basis_coord_smooth_and_ne_zero q_C k₀
          have hlam_at : ContMDiffAt IK₂ 𝓘(ℝ, ℝ) ∞
              (fun k ↦ (e₀ (d.annihilatorBasisTotal q_C k₀ k)).2) k₀ :=
            hlam_on.contMDiffAt hU_nhds
          refine (hs₁_triv.mul hlam_at).congr_of_eventuallyEq ?_
          filter_upwards [hU_nhds] with k hk
          exact d.annihilatorLine_coord_in_chart q_C hcomm hsig_inv hΔ_inv k₀
            hk.1.1 hk.1.2 hk.2 (s₁ k)⟩
      left_inv := fun s ↦ ContMDiffSection.ext fun k ↦ (Φ k).apply_symm_apply (s k)
      right_inv := fun s₁ ↦ ContMDiffSection.ext fun k ↦ (Φ k).symm_apply_apply (s₁ k)
      map_add' := fun s₁ s₂ ↦ ContMDiffSection.ext fun k ↦ map_add (Φ k).symm (s₁ k) (s₂ k)
      map_smul' := fun r s ↦ ContMDiffSection.ext fun k ↦ (Φ k).symm.map_smul r (s k) }
  pullbackSectionEquiv_apply _ _ := rfl

/-! ### 3. Direct Theorem 6.1 on `𝒟⁰ / G` and `(𝒟⁰)* / G` -/

section DoubleQuotientTheorem61

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {EK₁ HK₁ K₁ : Type*} [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁]
  [TopologicalSpace HK₁] {IK₁ : ModelWithCorners ℝ EK₁ HK₁}
  [TopologicalSpace K₁] [ChartedSpace HK₁ K₁]
  [MulAction S_grp P]
  {q_std : SmoothPrincipalQuotient IG G IM S IP P}
  {q_P : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) S_grp IP P IK₁ K₁}
  (dq : CommutingDoubleQuotient q_std d.qS q_P q_C)

/-- **Theorem 6.1 part 1 (direct primal bundle equivalence `L ≅ 𝒟⁰ / G`)**:
smooth real line bundle equivalence over `dq.baseDiffeomorph : K₁ ≃ₘ K₂` from
`q_P.AssociatedLine d.χ` directly to `d.AnnihilatorQuotientLine`. -/
def annihilatorPrimalLineBundleEquiv :
    SmoothLineBundleEquiv IK₁ (q_P.AssociatedLine d.χ)
      IK₂ (d.AnnihilatorQuotientLine q_C dq.proj_scale_smul_std hsig_inv hΔ_inv) :=
  smoothLineBundleEquivTrans (dq.primalLineBundleEquiv d.χ)
    (d.iterQuotientLineEquivAnnihilatorQuotient q_C dq.proj_scale_smul_std hsig_inv hΔ_inv)

omit [FiniteDimensional ℝ EK₂] in
@[simp] theorem baseDiffeomorph_annihilatorPrimalLineBundleEquiv :
    (d.annihilatorPrimalLineBundleEquiv q_C hsig_inv hΔ_inv dq).baseDiffeomorph =
      dq.baseDiffeomorph := by
  rw [annihilatorPrimalLineBundleEquiv, smoothLineBundleEquivTrans_baseDiffeomorph,
    dq.baseDiffeomorph_primalLineBundleEquiv]
  ext k; rfl

/-- **Theorem 6.1 part 1 (direct dual bundle equivalence `L* ≅ (𝒟⁰)* / G`)**:
smooth real line bundle equivalence over `dq.baseDiffeomorph : K₁ ≃ₘ K₂` from
`q_P.AssociatedDualLine d.χ` directly to `d.AnnihilatorQuotientDualLine`. -/
def annihilatorDualLineBundleEquiv :
    SmoothLineBundleEquiv IK₁ (q_P.AssociatedDualLine d.χ)
      IK₂ (d.AnnihilatorQuotientDualLine q_C dq.proj_scale_smul_std hsig_inv hΔ_inv) :=
  smoothLineBundleEquivTrans (dq.dualLineBundleEquiv d.χ)
    (d.iterQuotientDualLineEquivAnnihilatorQuotientDual q_C dq.proj_scale_smul_std hsig_inv hΔ_inv)

omit [FiniteDimensional ℝ EK₂] in
@[simp] theorem baseDiffeomorph_annihilatorDualLineBundleEquiv :
    (d.annihilatorDualLineBundleEquiv q_C hsig_inv hΔ_inv dq).baseDiffeomorph =
      dq.baseDiffeomorph := by
  rw [annihilatorDualLineBundleEquiv, smoothLineBundleEquivTrans_baseDiffeomorph,
    dq.baseDiffeomorph_dualLineBundleEquiv]
  ext k; rfl

/-- Canonical fiberwise duality pairing between `(𝒟⁰)* / G` and `𝒟⁰ / G` over `K₂`. -/
def annihilatorQuotientPairing (k : K₂) :
    d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv k →ₗ[ℝ]
      d.AnnihilatorQuotientLine q_C hcomm hsig_inv hΔ_inv k →ₗ[ℝ] ℝ :=
  let eD : d.AnnihilatorQuotientDualLine q_C hcomm hsig_inv hΔ_inv k →ₗ[ℝ]
      IterQuotientDualLine d.qS q_C hcomm d.χ k :=
    (d.iterQuotientDualLineToAnnihilatorDualFiber q_C hcomm hsig_inv hΔ_inv k).symm.toLinearMap
  let eL : d.AnnihilatorQuotientLine q_C hcomm hsig_inv hΔ_inv k →ₗ[ℝ]
      IterQuotientLine d.qS q_C hcomm d.χ k :=
    (d.iterQuotientLineToAnnihilatorFiber q_C hcomm hsig_inv hΔ_inv k).symm.toLinearMap
  (iterQuotientPairing d.qS q_C hcomm d.χ k).compl₁₂ eD eL

omit [FiniteDimensional ℝ EK₂] in
/-- Duality between `annihilatorDualLineBundleEquiv` and `annihilatorPrimalLineBundleEquiv`:
`annihilatorQuotientPairing (ψ k₁) (Ψ*⁻¹ α) (Ψ v) = q_P.associatedDualPairing d.χ k₁ α v`. -/
theorem annihilatorQuotientPairing_dual_primal (k₁ : K₁)
    (α : q_P.AssociatedDualLine d.χ k₁) (v : q_P.AssociatedLine d.χ k₁) :
    d.annihilatorQuotientPairing q_C dq.proj_scale_smul_std hsig_inv hΔ_inv (dq.baseDiffeomorph k₁)
        ((d.annihilatorDualLineBundleEquiv q_C hsig_inv hΔ_inv dq).fiberEquiv k₁ α)
        ((d.annihilatorPrimalLineBundleEquiv q_C hsig_inv hΔ_inv dq).fiberEquiv k₁ v) =
      q_P.associatedDualPairing d.χ k₁ α v := by
  have hpr : (dq.primalLineBundleEquiv d.χ).baseDiffeomorph k₁ = dq.baseDiffeomorph k₁ :=
    congrArg (fun φ ↦ φ k₁) (dq.baseDiffeomorph_primalLineBundleEquiv d.χ)
  have hdu : (dq.dualLineBundleEquiv d.χ).baseDiffeomorph k₁ = dq.baseDiffeomorph k₁ :=
    congrArg (fun φ ↦ φ k₁) (dq.baseDiffeomorph_dualLineBundleEquiv d.χ)
  change (iterQuotientPairing d.qS q_C dq.proj_scale_smul_std d.χ (dq.baseDiffeomorph k₁))
      ((d.iterQuotientDualLineToAnnihilatorDualFiber q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
          (dq.baseDiffeomorph k₁)).symm
        ((d.iterQuotientDualLineToAnnihilatorDualFiber q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
            ((dq.dualLineBundleEquiv d.χ).baseDiffeomorph k₁))
          ((dq.dualLineBundleEquiv d.χ).fiberEquiv k₁ α)))
      ((d.iterQuotientLineToAnnihilatorFiber q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
          (dq.baseDiffeomorph k₁)).symm
        ((d.iterQuotientLineToAnnihilatorFiber q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
            ((dq.primalLineBundleEquiv d.χ).baseDiffeomorph k₁))
          ((dq.primalLineBundleEquiv d.χ).fiberEquiv k₁ v))) =
    q_P.associatedDualPairing d.χ k₁ α v
  rw [hdu, hpr, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact dq.iterQuotientPairing_dual_primal d.χ k₁ α v

omit [FiniteDimensional ℝ EK₂] in
/-- Section-level transpose compatibility for `annihilatorDualLineBundleEquiv` and
`annihilatorPrimalLineBundleEquiv`. -/
theorem associatedDualPairing_pullbackSection_annihilator_eq
    (sec :
      Cₛ^∞⟮IK₂; ℝ, d.AnnihilatorQuotientDualLine q_C dq.proj_scale_smul_std hsig_inv hΔ_inv⟯)
    (k₁ : K₁) (v : q_P.AssociatedLine d.χ k₁) :
    q_P.associatedDualPairing d.χ k₁
        (((d.annihilatorDualLineBundleEquiv q_C hsig_inv hΔ_inv dq).pullbackSectionEquiv sec) k₁)
        v =
      d.annihilatorQuotientPairing q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
          (dq.baseDiffeomorph k₁) (sec (dq.baseDiffeomorph k₁))
          ((d.annihilatorPrimalLineBundleEquiv q_C hsig_inv hΔ_inv dq).fiberEquiv k₁ v) := by
  rw [← d.annihilatorQuotientPairing_dual_primal q_C hsig_inv hΔ_inv dq k₁ _ v,
    SmoothLineBundleEquiv.pullbackSectionEquiv_apply, LinearEquiv.apply_symm_apply,
    d.baseDiffeomorph_annihilatorDualLineBundleEquiv]

omit [FiniteDimensional ℝ EK₂] in
/-- **Theorem 6.1 part 2 (`main.tex:1825-1827`)**:
under the direct equivalence `annihilatorDualLineBundleEquiv : L* ≃ (𝒟⁰)* / G`, the pullback of
the direct reduced Hamiltonian section `h_H^G ∈ Γ((𝒟⁰)* / G)` equals `h_{H^G} ∈ Γ(L*)`. -/
theorem pullback_annihilatorQuotientReducedSection_eq
    [ContMDiffConstSMul IP ∞ S_grp P] [T2Space S]
    (hComp : CompatibleSymmetries q_std d.qS d.χ d.sig d.H) :
    (d.annihilatorDualLineBundleEquiv q_C hsig_inv hΔ_inv dq).pullbackSectionEquiv
        (d.annihilatorQuotientReducedSection q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
          hComp.hamiltonian_std_invariant) =
      (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp).reducedSection := by
  let Φ₁₂ := dq.dualLineBundleEquiv d.χ
  let Φ₂₃ :=
    d.iterQuotientDualLineEquivAnnihilatorQuotientDual q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
  let Q₁ := equivariantContactQuotient d.qS q_C dq.proj_scale_smul_std d.χ
  let E := d.associatedDualEquivAnnihilatorDual
  have hmid : Φ₂₃.pullbackSectionEquiv
      (d.annihilatorQuotientReducedSection q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
        hComp.hamiltonian_std_invariant) =
      Q₁.descendSection hComp.symplecticScaling.isPoissonScalingAction.reducedSection
        (isEquivariantSection_contactReduced q_C dq.proj_scale_smul_std hComp) := by
    apply Q₁.liftSection_injective
    rw [EquivariantLineBundleQuotient.liftSection_descendSection]
    have hpull : ∀ s, Q₁.liftSection (Φ₂₃.pullbackSectionEquiv s) =
        E.pullbackSectionEquiv
          ((d.equivariantAnnihilatorDualQuotient q_C dq.proj_scale_smul_std hsig_inv
            hΔ_inv).liftSection s) := fun s ↦ by
      change Q₁.liftSection (Q₁.descendSection _ _) = _
      exact Q₁.liftSection_descendSection _ _
    rw [hpull, d.liftSection_annihilatorQuotientReducedSection]
    have hpb : E.pullbackSectionEquiv d.annihilatorReducedSection =
        hComp.symplecticScaling.isPoissonScalingAction.reducedSection := by
      dsimp only [E]
      exact (d.associatedDualEquivAnnihilatorDual.pullbackSectionEquiv.apply_symm_apply
        (d.qS.homogeneousToSectionFun d.χ ⟨d.H, d.hSymp.hamiltonian_mem⟩)).trans
        hComp.symplecticScaling.isPoissonScalingAction.reducedSection_def.symm
    exact hpb
  change Φ₁₂.pullbackSectionEquiv (Φ₂₃.pullbackSectionEquiv _) = _
  rw [hmid]
  exact dq.pullback_reducedSection_eq hComp

omit [FiniteDimensional ℝ EK₂] in
/-- **Theorem 6.1 part 3 (`main.tex:1828-1834`)**:
`annihilatorDualLineBundleEquiv` is a Kirillov isomorphism between `[·, ·]_{L*}` on `L* → K₁` and
`d.annihilatorQuotientKirillovBracket` on `(𝒟⁰)* / G → K₂`. -/
theorem isKirillovEquiv_annihilatorQuotient
    [T2Space S] [BoundarylessManifold IM S]
    [T2Space C] [BoundarylessManifold IC C]
    [ContMDiffConstSMul IP ∞ S_grp P]
    (hComp : CompatibleSymmetries q_std d.qS d.χ d.sig d.H) :
    (d.annihilatorDualLineBundleEquiv q_C hsig_inv hΔ_inv dq).IsKirillovEquiv
      (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp).paperKirillovBracket
      (d.annihilatorQuotientKirillovBracket q_C dq.proj_scale_smul_std hsig_inv hΔ_inv) := by
  let Φ₂₃ :=
    d.iterQuotientDualLineEquivAnnihilatorQuotientDual q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
  let Q₁ := equivariantContactQuotient d.qS q_C dq.proj_scale_smul_std d.χ
  let Q₂ := d.equivariantAnnihilatorDualQuotient q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
  let E := d.associatedDualEquivAnnihilatorDual
  have h₂₃ : Φ₂₃.IsKirillovEquiv
      (Q₁.reducedKirillovBracket
        (isCompatibleKirillov_contact q_C dq.proj_scale_smul_std hComp))
      (d.annihilatorQuotientKirillovBracket q_C dq.proj_scale_smul_std hsig_inv hΔ_inv) := by
    rw [SmoothLineBundleEquiv.isKirillovEquiv_iff]
    intro s₁ s₂
    apply Q₁.liftSection_injective
    rw [Q₁.liftSection_reducedKirillovBracket]
    have hpull : ∀ s, Q₁.liftSection (Φ₂₃.pullbackSectionEquiv s) =
        E.pullbackSectionEquiv (Q₂.liftSection s) := fun s ↦ by
      change Q₁.liftSection (Q₁.descendSection (E.pullbackSectionEquiv (Q₂.liftSection s)) _) = _
      exact Q₁.liftSection_descendSection _ _
    rw [hpull s₁, hpull s₂, hpull]
    have hK := d.isKirillovEquiv_annihilatorKirillovBracket
    rw [SmoothLineBundleEquiv.isKirillovEquiv_iff] at hK
    rw [hK (Q₂.liftSection s₁) (Q₂.liftSection s₂)]
    exact congrArg E.pullbackSectionEquiv
      (d.liftSection_annihilatorQuotientKirillovBracket q_C dq.proj_scale_smul_std hsig_inv
        hΔ_inv s₁ s₂).symm
  exact isKirillovEquiv_trans (dq.isKirillovEquiv_paperBrackets hComp) h₂₃

/-- **Theorem 6.1 part 4 (`main.tex:1834-1840`)**:
the twice-reduced Hamiltonian vector field `X_{h_{H^G}}` on `K₁ = (S / G) / S_grp` is
`dq.baseDiffeomorph`-related to the direct Kirillov symbol vector field `X_{h_H^G}` on
`K₂ = (S / S_grp) / G` computed in `(𝒟⁰)* / G`. -/
theorem mfderiv_baseDiffeomorph_reducedHamiltonian_annihilator
    [FiniteDimensional ℝ EP] [IsManifold IP ∞ P] [T2Space P] [BoundarylessManifold IP P]
    [T2Space S] [BoundarylessManifold IM S]
    [T2Space C] [BoundarylessManifold IC C]
    [FiniteDimensional ℝ EK₁] [IsManifold IK₁ ∞ K₁] [T2Space K₁] [BoundarylessManifold IK₁ K₁]
    [IsManifold IK₂ ∞ K₂] [T2Space K₂] [BoundarylessManifold IK₂ K₂]
    [ContMDiffConstSMul IP ∞ S_grp P]
    (hComp : CompatibleSymmetries q_std d.qS d.χ d.sig d.H) (k₁ : K₁) :
    mfderiv IK₁ IK₂ dq.baseDiffeomorph k₁
        ((isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale
            hComp).isKirillovBracket_paperKirillovBracket.symbolVectorField
          (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp).reducedSection k₁) =
      (d.isKirillovBracket_annihilatorQuotientKirillovBracket q_C dq.proj_scale_smul_std
          hsig_inv hΔ_inv).symbolVectorField
        (d.annihilatorQuotientReducedSection q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
          hComp.hamiltonian_std_invariant)
        (dq.baseDiffeomorph k₁) := by
  let Φ := d.annihilatorDualLineBundleEquiv q_C hsig_inv hΔ_inv dq
  have heq := Φ.mfderiv_symbolVectorField
    (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale
      hComp).isKirillovBracket_paperKirillovBracket
    (d.isKirillovBracket_annihilatorQuotientKirillovBracket q_C dq.proj_scale_smul_std
      hsig_inv hΔ_inv)
    (d.isKirillovEquiv_annihilatorQuotient q_C hsig_inv hΔ_inv dq hComp)
    (d.annihilatorQuotientReducedSection q_C dq.proj_scale_smul_std hsig_inv hΔ_inv
      hComp.hamiltonian_std_invariant)
    k₁
  rw [d.pullback_annihilatorQuotientReducedSection_eq q_C hsig_inv hΔ_inv dq hComp,
    d.baseDiffeomorph_annihilatorDualLineBundleEquiv q_C hsig_inv hΔ_inv dq] at heq
  exact heq

end DoubleQuotientTheorem61

end AnnihilatorBundleEquiv

end SymplecticScalingBundleData

end Papers.arxiv_2307_04177
