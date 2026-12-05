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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_04177.Equivalence
public import TauCeti.Geometry.Symplectic.Manifold.Opens
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear and Projective Cotangent Examples

Formalizes the linear and projective cotangent examples of Bravetti, Grillo, Marrero, and Padrón,
*"Kirillov structures and reduction of Hamiltonian systems by scaling and standard symmetries"*
(`arXiv:2307.04177v1`), together with a 4D joint intended-domain non-vacuity witness instantiating
Theorems 4.3, 5.4, and 6.1 and compiling counterexamples for `README.md#formalization-notes`.

## Main declarations

- **Open-submanifold and global-quotient helpers**: `openTangentEquiv`, `mkGlobalQuotient`,
  `hasMFDerivAt_curve_opens_iff`, `contMDiff_opens_mk`.
- **1D cotangent system & errata counterexamples**: `CotangentR1`, `cotangentR1Quotient`,
  `stdSymplectic1D`, `linearHamiltonian1D`, `hamiltonianVectorField_linearHamiltonian1D`,
  `erratum1_sign_counterexample`, `erratum2_connection_and_exp_counterexample`.
- **4D projective cotangent chart & joint witness (`ex:projective0`, `ex:linear`, `ex:2dlinear2`,
  Section 7.2 `\label{ellp}`/`\label{Y}`)**: `TransRealGroup`, `CotangentR2U1`, `ReducedP4`,
  `ProjCotangentR2Chart`, `stdSymplectic4D`, `q_std4`, `q_S4`, `q_P4`, `q_C4`,
  `linearHamiltonian4D`, `reducedSection_pairing_linearHamiltonian4D`,
  `projectedVectorField_linearHamiltonian4D_eq_Y`, `compatibleSymmetries_witness4D`,
  `commutingDoubleQuotient_witness4D`, `witness4D_thm43_stdThenScaling`,
  `witness4D_thm54_scalingThenStd`, `witness4D_thm61_equivalence`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 0. Derivative and smoothness helpers for open subsets of normed spaces -/

/-- Canonical continuous linear equivalence `T_x U ≃L[ℝ] E` for an open subset `U ⊆ E`. -/
@[expose] def openTangentEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : TopologicalSpace.Opens E} (x : U) : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
  (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).trans (NormedSpace.fromTangentSpace (x : E))

section OpenHelpers
variable {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

lemma mfderiv_opens_to_space {U : TopologicalSpace.Opens E₁} {g : U → E₂} {G : E₁ → E₂} {x : U}
    {L : E₁ →L[ℝ] E₂} (hcomp : g = G ∘ Subtype.val) (hG : HasFDerivAt G L (x : E₁))
    (v : TangentSpace 𝓘(ℝ, E₁) x) :
    NormedSpace.fromTangentSpace (g x) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) g x v) =
      L (openTangentEquiv x v) := by
  have hsub : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (Subtype.val : U → E₁) x :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  rw [hcomp, mfderiv_comp_apply x hG.differentiableAt.mdifferentiableAt hsub,
    Manifold.mfderiv_subtype_val, mfderiv_eq_fderiv, hG.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, openTangentEquiv, ContinuousLinearEquiv.trans_apply,
    Function.comp_apply]

lemma mfderiv_opens_to_opens {U : TopologicalSpace.Opens E₁} {V : TopologicalSpace.Opens E₂}
    {g : U → V} {G : E₁ → E₂} {x : U} {L : E₁ →L[ℝ] E₂}
    (hg : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) g x) (hcomp : Subtype.val ∘ g = G ∘ Subtype.val)
    (hG : HasFDerivAt G L (x : E₁)) (v : TangentSpace 𝓘(ℝ, E₁) x) :
    openTangentEquiv (g x) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) g x v) = L (openTangentEquiv x v) := by
  have hsub : MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (Subtype.val : V → E₂) (g x) :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have h1 := mfderiv_opens_to_space hcomp hG v
  rw [Function.comp_apply, mfderiv_comp_apply x hsub hg v, Manifold.mfderiv_subtype_val] at h1
  simp only [ContinuousLinearEquiv.coe_coe] at h1
  rw [openTangentEquiv, ContinuousLinearEquiv.trans_apply, NormedSpace.fromTangentSpace_apply]
  exact h1

lemma mvfderiv_opens_to_space {U : TopologicalSpace.Opens E₁} {g : U → E₂} {G : E₁ → E₂} {x : U}
    {L : E₁ →L[ℝ] E₂} (hcomp : g = G ∘ Subtype.val) (hG : HasFDerivAt G L (x : E₁))
    (v : TangentSpace 𝓘(ℝ, E₁) x) :
    mvfderiv 𝓘(ℝ, E₁) g x v = L (openTangentEquiv x v) := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact (NormedSpace.fromTangentSpace_apply (g x) _).symm.trans (mfderiv_opens_to_space hcomp hG v)

lemma openTangentEquiv_eq_tangentSpaceCastModel {U : TopologicalSpace.Opens E} (x : U)
    (v : TangentSpace 𝓘(ℝ, E) x) : openTangentEquiv x v = tangentSpaceCastModel 𝓘(ℝ, E) x v := by
  change NormedSpace.fromTangentSpace (x : E) (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x v) =
    tangentSpaceCastModel 𝓘(ℝ, E) x v
  rw [NormedSpace.fromTangentSpace_apply, Manifold.tangentSpaceOpenEquiv_apply]; rfl

lemma hasMFDerivAt_curve_opens_iff {U : TopologicalSpace.Opens E} {γ : ℝ → U} {t : ℝ} {v : E} :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((openTangentEquiv (γ t)).symm v)) ↔
      HasDerivAt (fun u ↦ (γ u : E)) v t := by
  let f' : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, E) (γ t) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight ((openTangentEquiv (γ t)).symm v)
  have hcast : (tangentSpaceCastModel 𝓘(ℝ, E) (γ t)).toContinuousLinearMap.comp
        (f'.comp (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm.toContinuousLinearMap) =
      ContinuousLinearMap.toSpanSingleton ℝ v := by
    refine ContinuousLinearMap.ext fun r ↦ ?_
    change tangentSpaceCastModel 𝓘(ℝ, E) (γ t)
      (((1 : ℝ →L[ℝ] ℝ).smulRight ((openTangentEquiv (γ t)).symm v)) r) = r • v
    rw [← openTangentEquiv_eq_tangentSpaceCastModel, smulRight_apply, one_apply_eq_self,
      map_smul, ContinuousLinearEquiv.apply_symm_apply]
  constructor
  · intro hγ; have h2 := hγ.2
    rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ, hcast] at h2
    have hev : (fun u ↦ (γ u : E)) =ᶠ[𝓝 t]
        (extChartAt 𝓘(ℝ, E) (γ t) ∘ γ ∘ (extChartAt 𝓘(ℝ, ℝ) t).symm) := by
      filter_upwards [hγ.1.preimage_mem_nhds (isOpen_univ.mem_nhds (Set.mem_univ (γ t)))] with u _
      simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr]
    exact hasDerivAt_iff_hasFDerivAt.mpr (h2.congr_of_eventuallyEq hev)
  · intro hd
    refine ⟨(U.isOpen.isOpenEmbedding_subtypeVal.isInducing.continuousAt_iff).mpr
      hd.continuousAt, ?_⟩
    rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ, hcast]
    have hev : (extChartAt 𝓘(ℝ, E) (γ t) ∘ γ ∘ (extChartAt 𝓘(ℝ, ℝ) t).symm) =ᶠ[𝓝 t]
        (fun u ↦ (γ u : E)) := by
      filter_upwards [hd.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds (γ t).2)] with u _
      simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr]
    exact hd.hasFDerivAt.congr_of_eventuallyEq hev

lemma contMDiff_opens_mk {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] (U : TopologicalSpace.Opens E) {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {g : M → U}
    (hf : ContMDiff I' 𝓘(ℝ, E) ∞ (fun x ↦ (g x : E))) : ContMDiff I' 𝓘(ℝ, E) ∞ g := by
  rw [contMDiff_iff]
  refine ⟨(U.isOpen.isOpenEmbedding_subtypeVal.isInducing.continuous_iff).mpr hf.continuous,
    fun x y ↦ ?_⟩
  convert (contMDiff_iff.mp hf).2 x (y : E) using 1 <;>
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr,
      Function.comp_def]
end OpenHelpers

section GlobalQuotient
variable {EG HG G EM HM M EB HB B : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [MulAction G M]

/-- Build a `SmoothPrincipalQuotient` from a global smooth section `σ` and trivialization `τ`. -/
@[expose] def mkGlobalQuotient (proj : M → B) (hproj : ContMDiff IM IB ∞ proj)
    (hsmul : ∀ (g : G) (x : M), proj (g • x) = proj x)
    (hinj : ∀ (g₁ g₂ : G) (x : M), g₁ • x = g₂ • x → g₁ = g₂)
    (σ : B → M) (hσ : ContMDiff IB IM ∞ σ) (hproj_σ : ∀ b, proj (σ b) = b)
    (τ : M → G) (hτ : ContMDiff IM IG ∞ τ) (hτ_mul : ∀ x, τ x • σ (proj x) = x) :
    SmoothPrincipalQuotient IG G IM M IB B where
  proj := proj; contMDiff_proj := hproj; surjective_proj b := ⟨σ b, hproj_σ b⟩; proj_smul := hsmul
  exists_smul_eq {x y} h :=
    ⟨τ y * (τ x)⁻¹, by rw [mul_smul, inv_smul_eq_iff.mpr (hτ_mul x).symm, h, hτ_mul y]⟩
  smul_injective := fun {g₁ g₂ x} h ↦ hinj g₁ g₂ x h
  exists_local_section b := ⟨Set.univ, σ, isOpen_univ, Set.mem_univ b, hσ.contMDiffOn,
    fun k _ ↦ hproj_σ k, τ, hτ.contMDiffOn, fun x _ ↦ hτ_mul x⟩

@[simp] theorem mkGlobalQuotient_proj (proj : M → B) (hproj : ContMDiff IM IB ∞ proj)
    (hsmul : ∀ (g : G) (x : M), proj (g • x) = proj x)
    (hinj : ∀ (g₁ g₂ : G) (x : M), g₁ • x = g₂ • x → g₁ = g₂)
    (σ : B → M) (hσ : ContMDiff IB IM ∞ σ) (hproj_σ : ∀ b, proj (σ b) = b)
    (τ : M → G) (hτ : ContMDiff IM IG ∞ τ) (hτ_mul : ∀ x, τ x • σ (proj x) = x) :
    (mkGlobalQuotient proj hproj hsmul hinj σ hσ hproj_σ τ hτ hτ_mul).proj = proj := rfl
end GlobalQuotient

private lemma eval₂_smul_form {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (c : ℝ) (form : SmoothTwoForm I M) (x : M) (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ (c • form) x v w = c * SmoothBundleForm.eval₂ form x v w := by
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]; rfl

local notation "R4" => (ℝ × ℝ) × (ℝ × ℝ)

/-! ### 1. 1D Linear Hamiltonian System on `T*ℝ \ 0` and Errata 1 & 2 Counterexamples -/

/-- Open submanifold `{(q, p) ∈ ℝ² | p ≠ 0} ≅ ℝ × ℝˣ` modeling `T*ℝ \ 0`. -/
abbrev CotangentR1 : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{v : ℝ × ℝ | v.2 ≠ 0}, isOpen_ne_fun continuous_snd continuous_const⟩

namespace CotangentR1
/-- Construct a point `(q, p)` of `T*ℝ \ 0` from `q ∈ ℝ` and `p ∈ ℝˣ`. -/
@[expose] def mk (q : ℝ) (p : ℝˣ) : CotangentR1 := ⟨(q, (p : ℝ)), p.ne_zero⟩
scoped instance instNonempty : Nonempty CotangentR1 := ⟨mk 0 1⟩
scoped instance instNonemptySubtype : Nonempty {v : ℝ × ℝ // v ∈ (CotangentR1 : Set (ℝ × ℝ))} :=
  ⟨mk 0 1⟩
/-- Fiberwise scaling action `s • (q, p) = (q, s * p)` of `ℝˣ` on `T*ℝ \ 0`. -/
scoped instance instMulAction : MulAction ℝˣ CotangentR1 where
  smul s x := ⟨(x.1.1, (s : ℝ) * x.1.2), mul_ne_zero s.ne_zero x.2⟩
  one_smul _ := Subtype.ext (Prod.ext rfl (one_mul _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext rfl (mul_assoc _ _ _))
@[simp] theorem smul_fst (s : ℝˣ) (x : CotangentR1) : ((s • x : CotangentR1) : ℝ × ℝ).1 = x.1.1 :=
  rfl
@[simp] theorem smul_snd (s : ℝˣ) (x : CotangentR1) :
    ((s • x : CotangentR1) : ℝ × ℝ).2 = (s : ℝ) * x.1.2 := rfl
theorem contMDiff_q : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : CotangentR1 ↦ x.1.1) :=
  contDiff_fst.contMDiff.comp contMDiff_subtype_val
theorem contMDiff_p : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : CotangentR1 ↦ x.1.2) :=
  contDiff_snd.contMDiff.comp contMDiff_subtype_val
scoped instance instContMDiffSMul : ContMDiffSMul 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ℝˣ CotangentR1 where
  contMDiff_smul := contMDiff_opens_mk CotangentR1
    ((contMDiff_q.comp contMDiff_snd).prodMk_space
      ((Units.contMDiff_val.comp contMDiff_fst).mul (contMDiff_p.comp contMDiff_snd)))
scoped instance instContMDiffConstSMul : ContMDiffConstSMul 𝓘(ℝ, ℝ × ℝ) ∞ ℝˣ CotangentR1 :=
  ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s⟩
end CotangentR1

open scoped CotangentR1

/-- Principal `ℝˣ`-bundle projection `T*ℝ \ 0 → ℝ`, `(q, p) ↦ q`. -/
@[expose] def cotangentR1Quotient :
    SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ 𝓘(ℝ, ℝ × ℝ) CotangentR1 𝓘(ℝ, ℝ) ℝ :=
  mkGlobalQuotient (fun x : CotangentR1 ↦ x.1.1) CotangentR1.contMDiff_q (fun _ _ ↦ rfl)
    (fun _ _ x h ↦ Units.ext (mul_right_cancel₀ x.2 (congrArg (fun z : CotangentR1 ↦ z.1.2) h)))
    (fun q ↦ CotangentR1.mk q 1)
    (contMDiff_opens_mk CotangentR1 (contMDiff_id.prodMk_space contMDiff_const)) (fun _ ↦ rfl)
    (fun x ↦ Units.mk0 x.1.2 x.2)
    (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val CotangentR1.contMDiff_p)
    (fun x ↦ Subtype.ext (Prod.ext rfl (mul_one x.1.2)))

/-- Canonical symplectic two-form `ω = dq ∧ dp = -d(p dq)` on `CotangentR1 = T*ℝ \ 0`. -/
def stdSymplectic1D : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) CotangentR1 :=
  SmoothForm.mpullback Subtype.val contMDiff_subtype_val (stdSymplecticForm (V := ℝ)).constSmooth

/-- `stdSymplectic1D` is a closed, fiberwise nondegenerate symplectic two-form. -/
theorem isSymplectic_stdSymplectic1D : stdSymplectic1D.IsSymplectic :=
  (stdSymplecticForm (V := ℝ)).isSymplectic_constSmooth.mpullback_subtype_val CotangentR1

theorem stdSymplectic1D_eval₂ (x : CotangentR1) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    SmoothBundleForm.eval₂ stdSymplectic1D x v w =
      (openTangentEquiv x v).1 * (openTangentEquiv x w).2 -
        (openTangentEquiv x v).2 * (openTangentEquiv x w).1 := by
  rw [stdSymplectic1D, SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, SymplecticForm.fromTangentSpace_constSmooth_apply]
  change (stdSymplecticForm (V := ℝ)) (openTangentEquiv x v) (openTangentEquiv x w) = _
  simp [stdSymplecticForm_apply, mul_comm]

/-- Fiberwise-linear Hamiltonian `Y^ℓ(q, p) = Y(q) * p` on `T*ℝ \ 0` induced by `Y ∈ C^∞(ℝ, ℝ)`. -/
@[expose] def linearHamiltonian1D (Y : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) : C^∞⟮𝓘(ℝ, ℝ × ℝ), CotangentR1; ℝ⟯ :=
  ⟨fun x ↦ Y x.1.1 * x.1.2, (Y.contMDiff.comp CotangentR1.contMDiff_q).mul CotangentR1.contMDiff_p⟩

@[simp] theorem linearHamiltonian1D_apply (Y : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x : CotangentR1) :
    linearHamiltonian1D Y x = Y x.1.1 * x.1.2 := rfl

lemma mvfderiv_linearHamiltonian1D (Y : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x : CotangentR1)
    (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (linearHamiltonian1D Y) x w =
      deriv Y x.1.1 * x.1.2 * (openTangentEquiv x w).1 + Y x.1.1 * (openTangentEquiv x w).2 := by
  have hY := (Y.contMDiff.contDiff.differentiable (by simp) x.1.1).hasDerivAt
  have hm := (hY.hasFDerivAt.comp (x : ℝ × ℝ) hasFDerivAt_fst).mul
    (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) _)
  rw [mvfderiv_opens_to_space (g := fun y : CotangentR1 ↦ linearHamiltonian1D Y y)
      (funext fun _ ↦ rfl) hm w]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, toSpanSingleton_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply]
  ring

/-- Exact Hamiltonian vector field `X_{Y^ℓ}(q, p) = Y(q) ∂_q - p Y'(q) ∂_p` on `T*ℝ \ 0`. -/
theorem hamiltonianVectorField_linearHamiltonian1D (Y : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x : CotangentR1) :
    openTangentEquiv x (stdSymplectic1D.hamiltonianVectorField (linearHamiltonian1D Y) x) =
      (Y x.1.1, -x.1.2 * deriv Y x.1.1) := by
  have hev := isSymplectic_stdSymplectic1D.isNondegenerate.eval₂_hamiltonianVectorField
    (linearHamiltonian1D Y) x
  have h1 := hev ((openTangentEquiv x).symm (0, 1))
  have h2 := hev ((openTangentEquiv x).symm (1, 0))
  simp only [stdSymplectic1D_eval₂, mvfderiv_linearHamiltonian1D,
    ContinuousLinearEquiv.apply_symm_apply] at h1 h2
  refine Prod.ext ?_ ?_ <;> linarith

/-- `stdSymplectic1D` scales by `s` under `(q, p) ↦ (q, s * p)`. -/
theorem mpullback_stdSymplectic1D_smul (s : ℝˣ) :
    SmoothForm.mpullback (fun x : CotangentR1 ↦ s • x) (contMDiff_const_smul s) stdSymplectic1D =
      unitsRealCharacter.eval s • stdSymplectic1D := by
  rw [SmoothBundleForm.ext_eval₂_iff]; intro x v w
  have hsmul : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : CotangentR1 ↦ s • y) x :=
    (contMDiff_const_smul (n := ∞) s x).mdifferentiableAt (by simp)
  have hG : HasFDerivAt (fun v : ℝ × ℝ ↦ (v.1, (s : ℝ) * v.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((s : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (x : ℝ × ℝ) := hasFDerivAt_fst.prodMk
    ((hasFDerivAt_snd (p := (x : ℝ × ℝ)) :
      HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) _).const_mul (s : ℝ))
  have hmf := mfderiv_opens_to_opens hsmul rfl hG
  rw [SmoothForm.eval₂_mpullback, stdSymplectic1D_eval₂, hmf v, hmf w, eval₂_smul_form,
    stdSymplectic1D_eval₂, unitsRealCharacter_eval]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', smul_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

/-- Every 1D fiberwise-linear Hamiltonian `Y^ℓ` on `T*ℝ \ 0` admits the scaling symmetry
`cotangentR1Quotient` with character `unitsRealCharacter`. -/
theorem isSymplecticScalingAction_linearHamiltonian1D (Y : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) :
    IsSymplecticScalingAction cotangentR1Quotient unitsRealCharacter stdSymplectic1D
      (linearHamiltonian1D Y) where
  isSymplectic := isSymplectic_stdSymplectic1D
  mpullback_symplectic := mpullback_stdSymplectic1D_smul
  hamiltonian_mem := by
    rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]; intro s x
    simp only [linearHamiltonian1D_apply, CotangentR1.smul_fst, CotangentR1.smul_snd,
      unitsRealCharacter_eval]; ring

/-- Unit generator `1 ∈ Lie(ℝˣ) = GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ`. -/
@[expose] def unitLieOne : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ := (1 : ℝ)

/-- Fundamental vector field of `1 ∈ Lie(ℝˣ)` on `T*ℝ \ 0`: `Δ(q, p) = p ∂_p = (0, p)`. -/
theorem fundamentalVectorField_cotangentR1 (x : CotangentR1) :
    openTangentEquiv x (fundamentalVectorField (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) 𝓘(ℝ, ℝ × ℝ) unitLieOne x) =
      (0, x.1.2) := by
  rw [fundamentalVectorField_apply]
  have horb : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝˣ ↦ s • x) (1 : ℝˣ) :=
    ((contMDiff_smul (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)).comp
      (contMDiff_id.prodMk (contMDiff_const (c := x)))).mdifferentiableAt (by simp)
  have hev : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (1 : ℝˣ) (fun s : ℝˣ ↦ s • x) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ (x.1.1, s * x.1.2) := by
    filter_upwards [Units.isOpen.mem_nhds (1 : ℝˣ).isUnit] with u hu
    have hmem : u ∈ (Units.isOpenEmbedding_val.toOpenPartialHomeomorph).target := by
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨hu.unit, hu.unit_spec⟩
    have hinv : ((Units.isOpenEmbedding_val.toOpenPartialHomeomorph).symm u : ℝˣ).val = u :=
      Units.isOpenEmbedding_val.toOpenPartialHomeomorph.right_inv hmem
    simp only [writtenInExtChartAt, extChartAt, Function.comp_apply,
      TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
    exact Prod.ext rfl (by
      change ((Units.isOpenEmbedding_val.toOpenPartialHomeomorph).symm u : ℝˣ).val * x.1.2 = _
      rw [hinv])
  have hG : HasFDerivAt (fun s : ℝ ↦ (x.1.1, s * x.1.2))
      ((0 : ℝ →L[ℝ] ℝ).prod (x.1.2 • ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ) :=
    (hasFDerivAt_const x.1.1 _).prodMk ((hasFDerivAt_id _).mul_const x.1.2)
  have h1x : (1 : ℝˣ) • x = x := one_smul _ _
  have hval : (extChartAt 𝓘(ℝ, ℝ) (1 : ℝˣ)) (1 : ℝˣ) = (1 : ℝ) := by simp [extChartAt]
  have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝˣ ↦ s • x) (1 : ℝˣ) =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) ((1 : ℝˣ) • x)).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (1 : ℝˣ) (fun s : ℝˣ ↦ s • x))
          (1 : ℝ)).comp (tangentSpaceCastModel 𝓘(ℝ, ℝ) (1 : ℝˣ)).toContinuousLinearMap) := by
    rw [mfderiv, ite_eq_left_of_eq_true _ _ (eq_true horb), modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, hval]
  have hcast_eq (w : ℝ × ℝ) :
      openTangentEquiv x ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) ((1 : ℝˣ) • x)).symm w) = w := by
    rw [h1x, openTangentEquiv_eq_tangentSpaceCastModel, ContinuousLinearEquiv.apply_symm_apply]
  rw [hmf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, hcast_eq, hev.fderiv_eq,
    hG.fderiv]
  change ((0 : ℝ →L[ℝ] ℝ).prod (x.1.2 • ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ) = (0, x.1.2); simp

/-- **Erratum 1 compiling counterexample** (`arXiv:2307.04177v1`, Section 3 `\label{charac}` /
`\label{D1}` / Theorem `\label{reductionPoisson}`(b)–(c)): on `(CotangentR1, stdSymplectic1D)`
with `H(q, p) = p` (`Y = 1`), `d(p_S)(X_H)(0, 1) = +1`, whereas `scalingKirillovBracket`
(`H_{[h₁, h₂]} = -\{H_{h₁}, H_{h₂}\}_S`) has symbol `-1 ≠ +1`; `paperKirillovBracket`
(`H_{[h₁, h₂]} = +\{H_{h₁}, H_{h₂}\}_S`) gives `+1`. -/
theorem erratum1_sign_counterexample :
    let H₁ : C^∞⟮𝓘(ℝ, ℝ × ℝ), CotangentR1; ℝ⟯ := linearHamiltonian1D 1
    let hSymp := isSymplecticScalingAction_linearHamiltonian1D 1
    let x₀ : CotangentR1 := CotangentR1.mk 0 1
    let hH_sec := cotangentR1Quotient.homogeneousToSectionFun unitsRealCharacter
      ⟨H₁, hSymp.hamiltonian_mem⟩
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) cotangentR1Quotient.proj x₀
        (stdSymplectic1D.hamiltonianVectorField H₁ x₀) = (1 : ℝ) ∧
    (cotangentR1Quotient.isKirillovBracket_scalingKirillovBracket unitsRealCharacter
        hSymp.isPoissonScalingAction.isHomogeneousBracket).symbolVectorField hH_sec
        (cotangentR1Quotient.proj x₀) = (-1 : ℝ) ∧
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) cotangentR1Quotient.proj x₀
        (stdSymplectic1D.hamiltonianVectorField H₁ x₀) ≠
      (cotangentR1Quotient.isKirillovBracket_scalingKirillovBracket unitsRealCharacter
          hSymp.isPoissonScalingAction.isHomogeneousBracket).symbolVectorField hH_sec
        (cotangentR1Quotient.proj x₀) ∧
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) cotangentR1Quotient.proj x₀
        (stdSymplectic1D.hamiltonianVectorField H₁ x₀) =
      hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket.symbolVectorField
        hSymp.isPoissonScalingAction.reducedSection (cotangentR1Quotient.proj x₀) := by
  intro H₁ hSymp x₀ hH_sec
  have hX : openTangentEquiv x₀ (stdSymplectic1D.hamiltonianVectorField H₁ x₀) = (1, 0) := by
    simpa [H₁, deriv_const x₀.1.1 (1 : ℝ)] using hamiltonianVectorField_linearHamiltonian1D 1 x₀
  have hfwd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) cotangentR1Quotient.proj x₀
      (stdSymplectic1D.hamiltonianVectorField H₁ x₀) = (1 : ℝ) := by
    have h := mfderiv_opens_to_space (g := cotangentR1Quotient.proj)
      (funext fun _ ↦ rfl) hasFDerivAt_fst (stdSymplectic1D.hamiltonianVectorField H₁ x₀)
    rw [NormedSpace.fromTangentSpace_apply, hX] at h; exact h
  have hneg_sym :
      (cotangentR1Quotient.isKirillovBracket_scalingKirillovBracket unitsRealCharacter
          hSymp.isPoissonScalingAction.isHomogeneousBracket).symbolVectorField hH_sec
        (cotangentR1Quotient.proj x₀) = (-1 : ℝ) := by
    rw [← cotangentR1Quotient.mfderiv_proj_poissonHamiltonian_eq_symbol unitsRealCharacter
      hSymp.isPoissonScalingAction.isHomogeneousBracket ⟨H₁, hSymp.hamiltonian_mem⟩ x₀,
      SmoothTwoForm.hamiltonianVectorField_symplecticPoissonBracket stdSymplectic1D
        isSymplectic_stdSymplectic1D.isClosed isSymplectic_stdSymplectic1D.isNondegenerate H₁ x₀,
      map_neg, hfwd]; rfl
  refine ⟨hfwd, hneg_sym, ?_, hSymp.mfderiv_proj_hamiltonianVectorField x₀⟩
  rw [hfwd, hneg_sym]; intro h; have h' : (1 : ℝ) = -1 := h; norm_num at h'

/-- **Erratum 2 compiling counterexample** (`arXiv:2307.04177v1`, Section 7.2 `\label{ad}` and
`\label{exp}`): on `(CotangentR1, stdSymplectic1D)` with `H(q, p) = q * p` and `F(q, p) = p`:
- (a) At `x₁ = (1, 2)`, `dF(Δ) = 2 = F(x₁) ≠ 1`, so `A(Δ) = Δ(F)` (`\label{ad}`) fails `A(Δ) = 1`;
- (b) From `x₀ = (1, 1)` with horizontal lift `φ(t) = (e^t, 1)`, `{F, H}_S(φ t) = -1` and
  `{H, F}_S(φ t) = 1`; `Γ_true(t) = (e^t, e^{-t})` is a global integral curve of `X_H`, whereas
  `Γ_paper(t) = (e^t, e^t)` (`\label{exp}`) fails `IsMIntegralCurveAt` at `t = 0`. -/
theorem erratum2_connection_and_exp_counterexample :
    let H : C^∞⟮𝓘(ℝ, ℝ × ℝ), CotangentR1; ℝ⟯ := linearHamiltonian1D ⟨id, contMDiff_id⟩
    let F : C^∞⟮𝓘(ℝ, ℝ × ℝ), CotangentR1; ℝ⟯ := linearHamiltonian1D 1
    let Δ := fundamentalVectorField (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) 𝓘(ℝ, ℝ × ℝ) unitLieOne
    let x₁ : CotangentR1 := CotangentR1.mk 1 (Units.mk0 2 two_ne_zero)
    let x₀ : CotangentR1 := CotangentR1.mk 1 1
    let φ : ℝ → CotangentR1 := fun t ↦ CotangentR1.mk (Real.exp t) 1
    let Γ_true : ℝ → CotangentR1 := fun t ↦
      CotangentR1.mk (Real.exp t) (Units.mk0 (Real.exp (-t)) (Real.exp_ne_zero _))
    let Γ_paper : ℝ → CotangentR1 := fun t ↦
      CotangentR1.mk (Real.exp t) (Units.mk0 (Real.exp t) (Real.exp_ne_zero _))
    (mvfderiv 𝓘(ℝ, ℝ × ℝ) F x₁ (Δ x₁) = 2 ∧ mvfderiv 𝓘(ℝ, ℝ × ℝ) F x₁ (Δ x₁) = F x₁ ∧
      ∀ A : TangentSpace 𝓘(ℝ, ℝ × ℝ) x₁ → ℝ,
        A (Δ x₁) = mvfderiv 𝓘(ℝ, ℝ × ℝ) F x₁ (Δ x₁) → A (Δ x₁) ≠ 1) ∧
    ((∀ t, stdSymplectic1D.poissonBracket F H (φ t) = -1) ∧
      (∀ t, stdSymplectic1D.poissonBracket H F (φ t) = 1) ∧ Γ_true 0 = x₀ ∧
      (∀ t, Γ_true t = Units.mk0 (Real.exp ((F x₀)⁻¹ *
          ∫ u in (0 : ℝ)..t, stdSymplectic1D.poissonBracket F H (φ u)))
        (Real.exp_ne_zero _) • φ t) ∧
      IsMIntegralCurve Γ_true (stdSymplectic1D.hamiltonianVectorField H) ∧
      (∀ t, Γ_paper t = Units.mk0 (Real.exp ((F x₀)⁻¹ *
          ∫ u in (0 : ℝ)..t, stdSymplectic1D.poissonBracket H F (φ u)))
        (Real.exp_ne_zero _) • φ t) ∧
      ¬ IsMIntegralCurveAt Γ_paper (stdSymplectic1D.hamiltonianVectorField H) 0) := by
  intro H F Δ x₁ x₀ φ Γ_true Γ_paper
  have hXH (x : CotangentR1) :
      openTangentEquiv x (stdSymplectic1D.hamiltonianVectorField H x) = (x.1.1, -x.1.2) := by
    simpa [H, deriv_id x.1.1] using hamiltonianVectorField_linearHamiltonian1D ⟨id, contMDiff_id⟩ x
  have hXH_symm (x : CotangentR1) : stdSymplectic1D.hamiltonianVectorField H x =
      (openTangentEquiv x).symm (x.1.1, -x.1.2) := by
    rw [← hXH x, ContinuousLinearEquiv.symm_apply_apply]
  have hdF (x : CotangentR1) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      mvfderiv 𝓘(ℝ, ℝ × ℝ) F x w = (openTangentEquiv x w).2 := by
    simpa [F, deriv_const x.1.1 (1 : ℝ)] using mvfderiv_linearHamiltonian1D 1 x w
  have hΔ : openTangentEquiv x₁ (Δ x₁) = (0, 2) := by
    simpa [Δ, x₁, CotangentR1.mk] using fundamentalVectorField_cotangentR1 x₁
  have hval : mvfderiv 𝓘(ℝ, ℝ × ℝ) F x₁ (Δ x₁) = 2 := by rw [hdF, hΔ]
  have hFx₁ : F x₁ = 2 := by simp [F, x₁, CotangentR1.mk]
  have hPB_FH (t : ℝ) : stdSymplectic1D.poissonBracket F H (φ t) = -1 := by
    rw [isSymplectic_stdSymplectic1D.isNondegenerate.poissonBracket_eq_mvfderiv, hdF, hXH]
    simp [φ, CotangentR1.mk]
  have hPB_HF (t : ℝ) : stdSymplectic1D.poissonBracket H F (φ t) = 1 := by
    rw [← SmoothTwoForm.neg_poissonBracket, hPB_FH]; ring
  have hFx₀ : F x₀ = 1 := by simp [F, x₀, CotangentR1.mk]
  refine ⟨⟨hval, hval.trans hFx₁.symm, fun A hA ↦ by rw [hA, hval]; norm_num⟩,
    hPB_FH, hPB_HF, Subtype.ext (by simp [Γ_true, x₀, CotangentR1.mk]), fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ ?_, fun hic ↦ ?_⟩
  · rw [hFx₀, inv_one, one_mul,
      show (∫ u in (0 : ℝ)..t, stdSymplectic1D.poissonBracket F H (φ u)) = -t by
        simp [hPB_FH, intervalIntegral.integral_const]]
    exact Subtype.ext (Prod.ext rfl (by simp [Γ_true, φ, CotangentR1.mk]))
  · rw [hXH_symm, hasMFDerivAt_curve_opens_iff]
    refine ((Real.hasDerivAt_exp t).prodMk
      ((hasDerivAt_neg t).exp.congr_deriv (by simp [Γ_true, CotangentR1.mk]))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp [Γ_true, CotangentR1.mk])
  · rw [hFx₀, inv_one, one_mul,
      show (∫ u in (0 : ℝ)..t, stdSymplectic1D.poissonBracket H F (φ u)) = t by
        simp [hPB_HF, intervalIntegral.integral_const]]
    exact Subtype.ext (Prod.ext rfl (by simp [Γ_paper, φ, CotangentR1.mk]))
  · have hmf := hic.hasMFDerivAt; rw [hXH_symm, hasMFDerivAt_curve_opens_iff] at hmf
    have hd_paper : HasDerivAt (fun u ↦ (Γ_paper u : ℝ × ℝ)) (Real.exp 0, Real.exp 0) 0 :=
      ((Real.hasDerivAt_exp 0).prodMk (Real.hasDerivAt_exp 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by simp [Γ_paper, CotangentR1.mk])
    have h2 := congrArg Prod.snd (hmf.unique hd_paper)
    simp [Γ_paper, CotangentR1.mk] at h2; linarith

/-! ### 2. 4D Projective Cotangent System & Joint Intended-Domain Non-Vacuity Witness -/

/-- Additive real line `(ℝ, +)` packaged as a multiplicative Lie group. -/
@[ext] structure TransRealGroup where
  /-- Underlying real translation parameter. -/
  val : ℝ

namespace TransRealGroup
instance instInhabited : Inhabited TransRealGroup := ⟨⟨0⟩⟩
instance instCommGroup : CommGroup TransRealGroup where
  mul a b := ⟨a.val + b.val⟩; one := ⟨0⟩; inv a := ⟨-a.val⟩
  mul_assoc a b c := TransRealGroup.ext (add_assoc a.val b.val c.val)
  one_mul a := TransRealGroup.ext (zero_add a.val)
  mul_one a := TransRealGroup.ext (add_zero a.val)
  inv_mul_cancel a := TransRealGroup.ext (neg_add_cancel a.val)
  mul_comm a b := TransRealGroup.ext (add_comm a.val b.val)
@[simp] theorem val_one : (1 : TransRealGroup).val = 0 := rfl
@[simp] theorem val_mul (a b : TransRealGroup) : (a * b).val = a.val + b.val := rfl
@[simp] theorem val_inv (a : TransRealGroup) : a⁻¹.val = -a.val := rfl
instance instTopologicalSpace : TopologicalSpace TransRealGroup :=
  TopologicalSpace.induced TransRealGroup.val inferInstance
private def homeoReal : TransRealGroup ≃ₜ ℝ :=
  ⟨⟨TransRealGroup.val, TransRealGroup.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    continuous_induced_dom, continuous_induced_rng.mpr continuous_id⟩
theorem isOpenEmbedding_val : Topology.IsOpenEmbedding TransRealGroup.val :=
  homeoReal.isOpenEmbedding
instance instChartedSpace : ChartedSpace ℝ TransRealGroup :=
  isOpenEmbedding_val.singletonChartedSpace
instance instIsManifold : IsManifold 𝓘(ℝ, ℝ) ∞ TransRealGroup :=
  isOpenEmbedding_val.isManifold_singleton
instance instT2Space : T2Space TransRealGroup := isOpenEmbedding_val.t2Space
theorem contMDiff_val : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ TransRealGroup.val :=
  contMDiff_isOpenEmbedding isOpenEmbedding_val
instance instLieGroup : LieGroup 𝓘(ℝ, ℝ) ∞ TransRealGroup where
  contMDiff_mul := ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_val
    ((contMDiff_val.comp contMDiff_fst).add (contMDiff_val.comp contMDiff_snd))
  contMDiff_inv := ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_val contMDiff_val.neg
end TransRealGroup

/-- Open chart `U₁ = {(q₁, q₂, p₁, p₂) ∈ T*(ℝ²) \ 0 | p₁ ≠ 0}` carrying commuting `ℝˣ`-scaling on
`(p₁, p₂)` and `TransRealGroup`-translation on `q₂`. -/
abbrev CotangentR2U1 : TopologicalSpace.Opens R4 :=
  ⟨{v | v.2.1 ≠ 0}, isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const⟩

namespace CotangentR2U1
/-- Construct a point `((q₁, q₂), (p₁, p₂))` of `U₁` from `q₁, q₂, p₂ ∈ ℝ` and `p₁ ∈ ℝˣ`. -/
@[expose] def mk (q₁ q₂ : ℝ) (p₁ : ℝˣ) (p₂ : ℝ) : CotangentR2U1 :=
  ⟨((q₁, q₂), ((p₁ : ℝ), p₂)), p₁.ne_zero⟩
scoped instance instNonempty : Nonempty CotangentR2U1 := ⟨mk 0 0 1 0⟩
scoped instance instNonemptySubtype : Nonempty {v : R4 // v ∈ (CotangentR2U1 : Set R4)} :=
  ⟨mk 0 0 1 0⟩
theorem contMDiff_q : ContMDiff 𝓘(ℝ, R4) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x : CotangentR2U1 ↦ x.1.1) :=
  contDiff_fst.contMDiff.comp contMDiff_subtype_val
theorem contMDiff_q₁ : ContMDiff 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) ∞ (fun x : CotangentR2U1 ↦ x.1.1.1) :=
  contDiff_fst.contMDiff.comp contMDiff_q
theorem contMDiff_q₂ : ContMDiff 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) ∞ (fun x : CotangentR2U1 ↦ x.1.1.2) :=
  contDiff_snd.contMDiff.comp contMDiff_q
theorem contMDiff_p₁ : ContMDiff 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) ∞ (fun x : CotangentR2U1 ↦ x.1.2.1) :=
  contDiff_fst.contMDiff.comp (contDiff_snd.contMDiff.comp contMDiff_subtype_val)
theorem contMDiff_p₂ : ContMDiff 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) ∞ (fun x : CotangentR2U1 ↦ x.1.2.2) :=
  contDiff_snd.contMDiff.comp (contDiff_snd.contMDiff.comp contMDiff_subtype_val)
/-- Fiberwise scaling action of `ℝˣ` on `CotangentR2U1`. -/
scoped instance instMulActionScale : MulAction ℝˣ CotangentR2U1 where
  smul s x := ⟨(x.1.1, ((s : ℝ) * x.1.2.1, (s : ℝ) * x.1.2.2)), mul_ne_zero s.ne_zero x.2⟩
  one_smul _ := Subtype.ext (Prod.ext rfl (Prod.ext (one_mul _) (one_mul _)))
  mul_smul _ _ _ := Subtype.ext (Prod.ext rfl (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)))
/-- Translational `TransRealGroup`-action on the `q₂` coordinate of `CotangentR2U1`. -/
scoped instance instMulActionStd : MulAction TransRealGroup CotangentR2U1 where
  smul g x := ⟨((x.1.1.1, x.1.1.2 + g.val), x.1.2), x.2⟩
  one_smul _ := Subtype.ext (Prod.ext (Prod.ext rfl (add_zero _)) rfl)
  mul_smul g₁ g₂ x := Subtype.ext (Prod.ext (Prod.ext rfl (by
    change x.1.1.2 + (g₁.val + g₂.val) = x.1.1.2 + g₂.val + g₁.val; ring)) rfl)
scoped instance instSMulCommClass : SMulCommClass TransRealGroup ℝˣ CotangentR2U1 :=
  ⟨fun _ _ _ ↦ rfl⟩
scoped instance instContMDiffSMulScale : ContMDiffSMul 𝓘(ℝ, ℝ) 𝓘(ℝ, R4) ∞ ℝˣ CotangentR2U1 where
  contMDiff_smul := contMDiff_opens_mk CotangentR2U1
    ((contMDiff_q.comp contMDiff_snd).prodMk_space
      (((Units.contMDiff_val.comp contMDiff_fst).mul (contMDiff_p₁.comp contMDiff_snd)).prodMk_space
        ((Units.contMDiff_val.comp contMDiff_fst).mul (contMDiff_p₂.comp contMDiff_snd))))
scoped instance instContMDiffSMulStd :
    ContMDiffSMul 𝓘(ℝ, ℝ) 𝓘(ℝ, R4) ∞ TransRealGroup CotangentR2U1 where
  contMDiff_smul := contMDiff_opens_mk CotangentR2U1
    (((contMDiff_q₁.comp contMDiff_snd).prodMk_space
      ((contMDiff_q₂.comp contMDiff_snd).add
        (TransRealGroup.contMDiff_val.comp contMDiff_fst))).prodMk_space
      ((contMDiff_p₁.comp contMDiff_snd).prodMk_space (contMDiff_p₂.comp contMDiff_snd)))
scoped instance instContMDiffConstSMulScale : ContMDiffConstSMul 𝓘(ℝ, R4) ∞ ℝˣ CotangentR2U1 :=
  ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s⟩
scoped instance instContMDiffConstSMulStd :
    ContMDiffConstSMul 𝓘(ℝ, R4) ∞ TransRealGroup CotangentR2U1 :=
  ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) g⟩
end CotangentR2U1

open scoped CotangentR2U1

/-- Open submanifold `P = U₁ / G ≅ {(q₁, (p₁, p₂)) ∈ ℝ × ℝ² | p₁ ≠ 0}` with `ℝˣ`-scaling. -/
abbrev ReducedP4 : TopologicalSpace.Opens (ℝ × (ℝ × ℝ)) :=
  ⟨{v | v.2.1 ≠ 0}, isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const⟩

namespace ReducedP4
/-- Construct a point `(q₁, (p₁, p₂))` of `P`. -/
@[expose] def mk (q₁ : ℝ) (p₁ : ℝˣ) (p₂ : ℝ) : ReducedP4 := ⟨(q₁, ((p₁ : ℝ), p₂)), p₁.ne_zero⟩
scoped instance instNonempty : Nonempty ReducedP4 := ⟨mk 0 1 0⟩
scoped instance instNonemptySubtype :
    Nonempty {v : ℝ × (ℝ × ℝ) // v ∈ (ReducedP4 : Set (ℝ × (ℝ × ℝ)))} := ⟨mk 0 1 0⟩
theorem contMDiff_q₁ : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ReducedP4 ↦ p.1.1) :=
  contDiff_fst.contMDiff.comp contMDiff_subtype_val
theorem contMDiff_p₁ : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ReducedP4 ↦ p.1.2.1) :=
  contDiff_fst.contMDiff.comp (contDiff_snd.contMDiff.comp contMDiff_subtype_val)
theorem contMDiff_p₂ : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ReducedP4 ↦ p.1.2.2) :=
  contDiff_snd.contMDiff.comp (contDiff_snd.contMDiff.comp contMDiff_subtype_val)
/-- Fiberwise scaling action of `ℝˣ` on `ReducedP4`. -/
scoped instance instMulActionScale : MulAction ℝˣ ReducedP4 where
  smul s p := ⟨(p.1.1, ((s : ℝ) * p.1.2.1, (s : ℝ) * p.1.2.2)), mul_ne_zero s.ne_zero p.2⟩
  one_smul _ := Subtype.ext (Prod.ext rfl (Prod.ext (one_mul _) (one_mul _)))
  mul_smul _ _ _ := Subtype.ext (Prod.ext rfl (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)))
scoped instance instContMDiffSMulScale :
    ContMDiffSMul 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ∞ ℝˣ ReducedP4 where
  contMDiff_smul := contMDiff_opens_mk ReducedP4
    ((contMDiff_q₁.comp contMDiff_snd).prodMk_space
      (((Units.contMDiff_val.comp contMDiff_fst).mul (contMDiff_p₁.comp contMDiff_snd)).prodMk_space
        ((Units.contMDiff_val.comp contMDiff_fst).mul (contMDiff_p₂.comp contMDiff_snd))))
scoped instance instContMDiffConstSMulScale :
    ContMDiffConstSMul 𝓘(ℝ, ℝ × (ℝ × ℝ)) ∞ ℝˣ ReducedP4 :=
  ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s⟩
end ReducedP4

open scoped ReducedP4

/-- Local projective cotangent chart `C = U₁ / ℝˣ ≅ (ℝ × ℝ) × ℝ` with coordinates
`((q₁, q₂), p̃₂)` (`p̃₂ = p₂ / p₁`, Example `ex:projective0`) and translation on `q₂`. -/
abbrev ProjCotangentR2Chart := (ℝ × ℝ) × ℝ

instance instMulActionStdProjCotangentR2Chart :
    MulAction TransRealGroup ProjCotangentR2Chart where
  smul g c := ((c.1.1, c.1.2 + g.val), c.2)
  one_smul _ := Prod.ext (Prod.ext rfl (add_zero _)) rfl
  mul_smul g₁ g₂ c := Prod.ext (Prod.ext rfl (by
    change c.1.2 + (g₁.val + g₂.val) = c.1.2 + g₂.val + g₁.val; ring)) rfl
instance instContMDiffSMulStdProjCotangentR2Chart :
    ContMDiffSMul 𝓘(ℝ, ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ TransRealGroup ProjCotangentR2Chart where
  contMDiff_smul :=
    ((contDiff_fst.contMDiff.comp (contDiff_fst.contMDiff.comp contMDiff_snd)).prodMk_space
      ((contDiff_snd.contMDiff.comp (contDiff_fst.contMDiff.comp contMDiff_snd)).add
        (TransRealGroup.contMDiff_val.comp contMDiff_fst))).prodMk_space
      (contDiff_snd.contMDiff.comp contMDiff_snd)
instance instContMDiffConstSMulStdProjCotangentR2Chart :
    ContMDiffConstSMul 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ TransRealGroup ProjCotangentR2Chart :=
  ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) g⟩

private def swapCoords4 : R4 ≃ₗ[ℝ] R4 where
  toFun v := ((v.1.1, v.2.1), (v.1.2, v.2.2))
  invFun v := ((v.1.1, v.2.1), (v.1.2, v.2.2))
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Constant symplectic bilinear form `dq₁ ∧ dp₁ + dq₂ ∧ dp₂` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
def sympForm4 : SymplecticForm R4 :=
  ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))).transport swapCoords4

private lemma sympForm4_apply (v w : R4) :
    sympForm4 v w = (v.1.1 * w.2.1 - v.2.1 * w.1.1) + (v.1.2 * w.2.2 - v.2.2 * w.1.2) := by
  change (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))
    (swapCoords4.symm v) (swapCoords4.symm w) = _
  simp [swapCoords4, mul_comm]

/-- Canonical 4D symplectic form `ω₄ = dq₁ ∧ dp₁ + dq₂ ∧ dp₂` on `CotangentR2U1`. -/
def stdSymplectic4D : SmoothTwoForm 𝓘(ℝ, R4) CotangentR2U1 :=
  SmoothForm.mpullback Subtype.val contMDiff_subtype_val sympForm4.constSmooth

theorem isSymplectic_stdSymplectic4D : stdSymplectic4D.IsSymplectic :=
  sympForm4.isSymplectic_constSmooth.mpullback_subtype_val CotangentR2U1

theorem stdSymplectic4D_eval₂ (x : CotangentR2U1) (v w : TangentSpace 𝓘(ℝ, R4) x) :
    SmoothBundleForm.eval₂ stdSymplectic4D x v w =
      sympForm4 (openTangentEquiv x v) (openTangentEquiv x w) := by
  rw [stdSymplectic4D, SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, SymplecticForm.fromTangentSpace_constSmooth_apply]; rfl

/-- Standard quotient `q_std4 : U₁ → P = U₁ / G`, `(q₁, q₂, p₁, p₂) ↦ (q₁, p₁, p₂)`. -/
@[expose] def q_std4 : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) TransRealGroup
    𝓘(ℝ, R4) CotangentR2U1 𝓘(ℝ, ℝ × (ℝ × ℝ)) ReducedP4 :=
  mkGlobalQuotient (fun x : CotangentR2U1 ↦ ⟨(x.1.1.1, x.1.2), x.2⟩)
    (contMDiff_opens_mk ReducedP4 (CotangentR2U1.contMDiff_q₁.prodMk_space
      (CotangentR2U1.contMDiff_p₁.prodMk_space CotangentR2U1.contMDiff_p₂))) (fun _ _ ↦ rfl)
    (fun g₁ g₂ x h ↦ by
      have hq₂ : x.1.1.2 + g₁.val = x.1.1.2 + g₂.val :=
        congrArg (fun z : CotangentR2U1 ↦ z.1.1.2) h
      ext; linarith)
    (fun p : ReducedP4 ↦ ⟨((p.1.1, 0), p.1.2), p.2⟩)
    (contMDiff_opens_mk CotangentR2U1
      ((ReducedP4.contMDiff_q₁.prodMk_space contMDiff_const).prodMk_space
        (ReducedP4.contMDiff_p₁.prodMk_space ReducedP4.contMDiff_p₂))) (fun _ ↦ rfl)
    (fun x ↦ ⟨x.1.1.2⟩)
    (ContMDiff.of_comp_isOpenEmbedding TransRealGroup.isOpenEmbedding_val
      CotangentR2U1.contMDiff_q₂)
    (fun _ ↦ Subtype.ext <| Prod.ext (Prod.ext rfl (zero_add _)) rfl)

/-- Scaling quotient `q_S4 : U₁ → C = U₁ / ℝˣ`, `(q₁, q₂, p₁, p₂) ↦ (q₁, q₂, p₂ / p₁)`
(Example `ex:projective0`, affine chart of `ℙ(T*(ℝ²))`). -/
@[expose] def q_S4 : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ
    𝓘(ℝ, R4) CotangentR2U1 𝓘(ℝ, (ℝ × ℝ) × ℝ) ProjCotangentR2Chart :=
  mkGlobalQuotient (fun x : CotangentR2U1 ↦ (x.1.1, x.1.2.2 / x.1.2.1))
    (CotangentR2U1.contMDiff_q.prodMk_space
      (CotangentR2U1.contMDiff_p₂.div₀ CotangentR2U1.contMDiff_p₁ fun x ↦ x.2))
    (fun s x ↦ Prod.ext rfl (mul_div_mul_left x.1.2.2 x.1.2.1 s.ne_zero))
    (fun _ _ x h ↦
      Units.ext (mul_right_cancel₀ x.2 (congrArg (fun z : CotangentR2U1 ↦ z.1.2.1) h)))
    (fun c : ProjCotangentR2Chart ↦ ⟨(c.1, (1, c.2)), one_ne_zero⟩)
    (contMDiff_opens_mk CotangentR2U1
      (contDiff_fst.contMDiff.prodMk_space (contMDiff_const.prodMk_space contDiff_snd.contMDiff)))
    (fun _ ↦ by simp) (fun x ↦ Units.mk0 x.1.2.1 x.2)
    (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val CotangentR2U1.contMDiff_p₁)
    (fun x ↦ Subtype.ext <| Prod.ext rfl (Prod.ext (mul_one _) (mul_div_cancel₀ _ x.2)))

/-- Induced scaling quotient `q_P4 : P → K₁ = ℝ × ℝ`, `(q₁, p₁, p₂) ↦ (q₁, p₂ / p₁)`. -/
@[expose] def q_P4 : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ
    𝓘(ℝ, ℝ × (ℝ × ℝ)) ReducedP4 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  mkGlobalQuotient (fun p : ReducedP4 ↦ (p.1.1, p.1.2.2 / p.1.2.1))
    (ReducedP4.contMDiff_q₁.prodMk_space
      (ReducedP4.contMDiff_p₂.div₀ ReducedP4.contMDiff_p₁ fun p ↦ p.2))
    (fun s p ↦ Prod.ext rfl (mul_div_mul_left p.1.2.2 p.1.2.1 s.ne_zero))
    (fun _ _ p h ↦ Units.ext (mul_right_cancel₀ p.2 (congrArg (fun z : ReducedP4 ↦ z.1.2.1) h)))
    (fun k : ℝ × ℝ ↦ ⟨(k.1, (1, k.2)), one_ne_zero⟩)
    (contMDiff_opens_mk ReducedP4
      (contDiff_fst.contMDiff.prodMk_space (contMDiff_const.prodMk_space contDiff_snd.contMDiff)))
    (fun _ ↦ by simp) (fun p ↦ Units.mk0 p.1.2.1 p.2)
    (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ReducedP4.contMDiff_p₁)
    (fun p ↦ Subtype.ext <| Prod.ext rfl (Prod.ext (mul_one _) (mul_div_cancel₀ _ p.2)))

/-- Induced standard quotient `q_C4 : C → K₂ = ℝ × ℝ`, `((q₁, q₂), p̃₂) ↦ (q₁, p̃₂)`. -/
@[expose] def q_C4 : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) TransRealGroup
    𝓘(ℝ, (ℝ × ℝ) × ℝ) ProjCotangentR2Chart 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  mkGlobalQuotient (fun c : ProjCotangentR2Chart ↦ (c.1.1, c.2))
    ((contDiff_fst.contMDiff.comp contDiff_fst.contMDiff).prodMk_space contDiff_snd.contMDiff)
    (fun _ _ ↦ rfl)
    (fun g₁ g₂ c h ↦ by
      have hq₂ : c.1.2 + g₁.val = c.1.2 + g₂.val :=
        congrArg (fun z : ProjCotangentR2Chart ↦ z.1.2) h
      ext; linarith)
    (fun k : ℝ × ℝ ↦ ((k.1, 0), k.2))
    ((contDiff_fst.contMDiff.prodMk_space contMDiff_const).prodMk_space contDiff_snd.contMDiff)
    (fun _ ↦ rfl) (fun c ↦ ⟨c.1.2⟩)
    (ContMDiff.of_comp_isOpenEmbedding TransRealGroup.isOpenEmbedding_val
      (contDiff_snd.contMDiff.comp contDiff_fst.contMDiff))
    (fun _ ↦ Prod.ext (Prod.ext rfl (zero_add _)) rfl)

/-- Fiberwise-linear Hamiltonian `Y^ℓ(q₁, q₂, p₁, p₂) = Y₁(q₁, q₂) p₁ + Y₂(q₁, q₂) p₂` on
`CotangentR2U1` (Example `ex:projective0` and Section 7.2). -/
@[expose] def linearHamiltonian4D (Y₁ Y₂ : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯) :
    C^∞⟮𝓘(ℝ, R4), CotangentR2U1; ℝ⟯ :=
  ⟨fun x ↦ Y₁ x.1.1 * x.1.2.1 + Y₂ x.1.1 * x.1.2.2,
    ((Y₁.contMDiff.comp CotangentR2U1.contMDiff_q).mul CotangentR2U1.contMDiff_p₁).add
      ((Y₂.contMDiff.comp CotangentR2U1.contMDiff_q).mul CotangentR2U1.contMDiff_p₂)⟩

@[simp] theorem linearHamiltonian4D_apply (Y₁ Y₂ : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯)
    (x : CotangentR2U1) :
    linearHamiltonian4D Y₁ Y₂ x = Y₁ x.1.1 * x.1.2.1 + Y₂ x.1.1 * x.1.2.2 := rfl

private lemma hasFDerivAt_u4_p₁ (u : R4) :
    HasFDerivAt (fun v : R4 ↦ v.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) u :=
  hasFDerivAt_fst.comp u hasFDerivAt_snd

private lemma hasFDerivAt_u4_p₂ (u : R4) :
    HasFDerivAt (fun v : R4 ↦ v.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) u :=
  hasFDerivAt_snd.comp u hasFDerivAt_snd

theorem mpullback_stdSymplectic4D_scale (s : ℝˣ) :
    SmoothForm.mpullback (fun x : CotangentR2U1 ↦ s • x) (contMDiff_const_smul s) stdSymplectic4D =
      unitsRealCharacter.eval s • stdSymplectic4D := by
  rw [SmoothBundleForm.ext_eval₂_iff]; intro x v w
  have hsmul : MDifferentiableAt 𝓘(ℝ, R4) 𝓘(ℝ, R4) (fun y : CotangentR2U1 ↦ s • y) x :=
    (contMDiff_const_smul (n := ∞) s x).mdifferentiableAt (by simp)
  have hG := hasFDerivAt_fst.prodMk
    (((hasFDerivAt_u4_p₁ x).const_mul (s : ℝ)).prodMk ((hasFDerivAt_u4_p₂ x).const_mul (s : ℝ)))
  have hmf := mfderiv_opens_to_opens hsmul rfl hG
  rw [SmoothForm.eval₂_mpullback, stdSymplectic4D_eval₂, hmf v, hmf w, sympForm4_apply,
    eval₂_smul_form, stdSymplectic4D_eval₂, sympForm4_apply, unitsRealCharacter_eval]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]; ring

theorem mpullback_stdSymplectic4D_std (g : TransRealGroup) :
    SmoothForm.mpullback (fun x : CotangentR2U1 ↦ g • x) (contMDiff_const_smul g) stdSymplectic4D =
      stdSymplectic4D := by
  rw [SmoothBundleForm.ext_eval₂_iff]; intro x v w
  have hsmul : MDifferentiableAt 𝓘(ℝ, R4) 𝓘(ℝ, R4) (fun y : CotangentR2U1 ↦ g • y) x :=
    (contMDiff_const_smul (n := ∞) g x).mdifferentiableAt (by simp)
  have hq1 : HasFDerivAt (fun u : R4 ↦ u.1.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)))
      (x : R4) := hasFDerivAt_fst.comp (x : R4) hasFDerivAt_fst
  have hq2 : HasFDerivAt (fun u : R4 ↦ u.1.2 + g.val)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)))
      (x : R4) := by simpa using (hasFDerivAt_snd.comp (x : R4) hasFDerivAt_fst).add_const g.val
  have hmf := mfderiv_opens_to_opens hsmul rfl ((hq1.prodMk hq2).prodMk hasFDerivAt_snd)
  rw [SmoothForm.eval₂_mpullback, stdSymplectic4D_eval₂, hmf v, hmf w, sympForm4_apply,
    stdSymplectic4D_eval₂, sympForm4_apply]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply]

/-- Every 2D fiberwise-linear Hamiltonian `Y^ℓ` on `U₁ ⊆ T*(ℝ²) \ 0` admits the scaling symmetry
`q_S4` with character `unitsRealCharacter`. -/
theorem isSymplecticScalingAction_linearHamiltonian4D (Y₁ Y₂ : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯) :
    IsSymplecticScalingAction q_S4 unitsRealCharacter stdSymplectic4D
      (linearHamiltonian4D Y₁ Y₂) where
  isSymplectic := isSymplectic_stdSymplectic4D
  mpullback_symplectic := mpullback_stdSymplectic4D_scale
  hamiltonian_mem := by
    rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]; intro s x
    simp only [linearHamiltonian4D_apply, unitsRealCharacter_eval]
    change Y₁ x.1.1 * ((s : ℝ) * x.1.2.1) + Y₂ x.1.1 * ((s : ℝ) * x.1.2.2) = _; ring

lemma mvfderiv_linearHamiltonian4D (Y₁ Y₂ : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯) (x : CotangentR2U1)
    (w : TangentSpace 𝓘(ℝ, R4) x) :
    mvfderiv 𝓘(ℝ, R4) (linearHamiltonian4D Y₁ Y₂) x w =
      (fderiv ℝ Y₁ x.1.1 (1, 0) * x.1.2.1 + fderiv ℝ Y₂ x.1.1 (1, 0) * x.1.2.2) *
        (openTangentEquiv x w).1.1 +
      (fderiv ℝ Y₁ x.1.1 (0, 1) * x.1.2.1 + fderiv ℝ Y₂ x.1.1 (0, 1) * x.1.2.2) *
        (openTangentEquiv x w).1.2 +
      Y₁ x.1.1 * (openTangentEquiv x w).2.1 + Y₂ x.1.1 * (openTangentEquiv x w).2.2 := by
  have hY₁ := (Y₁.contMDiff.contDiff.differentiable (by simp) x.1.1).hasFDerivAt
  have hY₂ := (Y₂.contMDiff.contDiff.differentiable (by simp) x.1.1).hasFDerivAt
  have hG := ((hY₁.comp (x : R4) hasFDerivAt_fst).mul (hasFDerivAt_u4_p₁ x)).add
    ((hY₂.comp (x : R4) hasFDerivAt_fst).mul (hasFDerivAt_u4_p₂ x))
  rw [mvfderiv_opens_to_space (g := fun y : CotangentR2U1 ↦ linearHamiltonian4D Y₁ Y₂ y)
      (funext fun _ ↦ rfl) hG w]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  let u := openTangentEquiv x w
  have hL (Y : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯) : fderiv ℝ Y x.1.1 u.1 =
      fderiv ℝ Y x.1.1 (1, 0) * u.1.1 + fderiv ℝ Y x.1.1 (0, 1) * u.1.2 := by
    conv_lhs =>
      rw [show u.1 = u.1.1 • ((1 : ℝ), (0 : ℝ)) + u.1.2 • ((0 : ℝ), (1 : ℝ)) from
        Prod.ext (by simp) (by simp)]
    simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_eq_mul]; ring
  change (Y₁ x.1.1 * u.2.1 + x.1.2.1 * fderiv ℝ Y₁ x.1.1 u.1) +
    (Y₂ x.1.1 * u.2.2 + x.1.2.2 * fderiv ℝ Y₂ x.1.1 u.1) = _
  rw [hL Y₁, hL Y₂]; ring

/-- Exact Hamiltonian vector field `X_{Y^ℓ} = Y^k ∂_{q^k} - p_j (∂_{q^k} Y^j) ∂_{p_k}` on
`CotangentR2U1`. -/
theorem hamiltonianVectorField_linearHamiltonian4D (Y₁ Y₂ : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯)
    (x : CotangentR2U1) :
    openTangentEquiv x (stdSymplectic4D.hamiltonianVectorField (linearHamiltonian4D Y₁ Y₂) x) =
      ((Y₁ x.1.1, Y₂ x.1.1),
        (-(fderiv ℝ Y₁ x.1.1 (1, 0) * x.1.2.1 + fderiv ℝ Y₂ x.1.1 (1, 0) * x.1.2.2),
         -(fderiv ℝ Y₁ x.1.1 (0, 1) * x.1.2.1 + fderiv ℝ Y₂ x.1.1 (0, 1) * x.1.2.2))) := by
  let e := (openTangentEquiv x).symm
  have hev := isSymplectic_stdSymplectic4D.isNondegenerate.eval₂_hamiltonianVectorField
    (linearHamiltonian4D Y₁ Y₂) x
  have h1 := hev (e ((0, 0), (1, 0))); have h2 := hev (e ((0, 0), (0, 1)))
  have h3 := hev (e ((1, 0), (0, 0))); have h4 := hev (e ((0, 1), (0, 0)))
  simp only [e, stdSymplectic4D_eval₂, sympForm4_apply, mvfderiv_linearHamiltonian4D,
    ContinuousLinearEquiv.apply_symm_apply] at h1 h2 h3 h4
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> linarith

/-- Local section pairing eq. `(\ref{ellp})` (`arXiv:2307.04177v1`, Example `ex:projective0` and
Section 7.2): on the canonical chart section `σ(q₁, q₂, p̃₂) = (q₁, q₂, 1, p̃₂)`, `h_{Y^ℓ}` pairs
with `[σ(c), t]` to `t * (Y₁(q₁, q₂) + Y₂(q₁, q₂) * p̃₂)`. -/
theorem reducedSection_pairing_linearHamiltonian4D (Y₁ Y₂ : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯)
    (c : ProjCotangentR2Chart) (t : ℝ) :
    let hSymp := isSymplecticScalingAction_linearHamiltonian4D Y₁ Y₂
    let x : CotangentR2U1 := CotangentR2U1.mk c.1.1 c.1.2 1 c.2
    q_S4.associatedDualPairing unitsRealCharacter (q_S4.proj x)
        (hSymp.isPoissonScalingAction.reducedSection (q_S4.proj x))
        (q_S4.associatedLineMk unitsRealCharacter x t) =
      t * (Y₁ c.1 + Y₂ c.1 * c.2) := by
  intro hSymp x
  rw [IsPoissonScalingAction.reducedSection_def, q_S4.associatedDualPairing_homogeneousToSectionFun]
  simp [x, CotangentR2U1.mk]

/-- Exact projective cotangent dynamics eq. `(\ref{Y})` (`arXiv:2307.04177v1`, Example
`ex:projective0` and Section 7.2): for every `c = ((q₁, q₂), p̃₂)` in `U₁ / ℝˣ`, the Kirillov
symbol vector field `X_{h_{Y^ℓ}}(c)` equals
`Y₁ ∂_{q₁} + Y₂ ∂_{q₂} + (p̃₂(p̃₂ ∂₁ Y₂ - ∂₂ Y₂) + p̃₂ ∂₁ Y₁ - ∂₂ Y₁) ∂_{p̃₂}`. -/
theorem projectedVectorField_linearHamiltonian4D_eq_Y (Y₁ Y₂ : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯)
    (c : ProjCotangentR2Chart) :
    let hSymp := isSymplecticScalingAction_linearHamiltonian4D Y₁ Y₂
    hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket.symbolVectorField
        hSymp.isPoissonScalingAction.reducedSection c =
      ((Y₁ c.1, Y₂ c.1),
        c.2 * (c.2 * fderiv ℝ Y₂ c.1 (1, 0) - fderiv ℝ Y₂ c.1 (0, 1)) +
          c.2 * fderiv ℝ Y₁ c.1 (1, 0) - fderiv ℝ Y₁ c.1 (0, 1)) := by
  intro hSymp
  let x : CotangentR2U1 := CotangentR2U1.mk c.1.1 c.1.2 1 c.2
  have hprojx : q_S4.proj x = c := by simp [q_S4, x, CotangentR2U1.mk]
  conv_lhs => rw [← hprojx, ← hSymp.mfderiv_proj_hamiltonianVectorField x]
  have hinv : HasFDerivAt (fun u : R4 ↦ u.2.1⁻¹)
      (-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))))
      (x : R4) :=
    ((hasFDerivAt_inv' (𝕜 := ℝ) (x := (1 : ℝ)) one_ne_zero).comp
      (x : R4) (hasFDerivAt_u4_p₁ x)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hdiv : HasFDerivAt (fun u : R4 ↦ u.2.2 / u.2.1)
      ((1 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        c.2 • (-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))))) (x : R4) :=
    ((hasFDerivAt_u4_p₂ x).mul hinv).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [x, CotangentR2U1.mk]; ring)
  have hmf := mfderiv_opens_to_space (g := q_S4.proj) (funext fun _ ↦ rfl)
    (hasFDerivAt_fst.prodMk hdiv)
    (stdSymplectic4D.hamiltonianVectorField (linearHamiltonian4D Y₁ Y₂) x)
  rw [NormedSpace.fromTangentSpace_apply, hamiltonianVectorField_linearHamiltonian4D Y₁ Y₂ x] at hmf
  rw [hmf]
  refine Prod.ext (by simp [x, CotangentR2U1.mk]) ?_
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, x, CotangentR2U1.mk, Units.val_one]; ring

/-- Concrete `G`-invariant Hamiltonian `H(q₁, q₂, p₁, p₂) = q₁ p₁ + q₁² p₂`
(`Y(q₁, q₂) = (q₁, q₁²)`) for the 4D joint non-vacuity witness of Sections 4–6. -/
@[expose] def witnessH4D : C^∞⟮𝓘(ℝ, R4), CotangentR2U1; ℝ⟯ :=
  linearHamiltonian4D
    ⟨fun q : ℝ × ℝ ↦ q.1, contDiff_fst.contMDiff⟩
    ⟨fun q : ℝ × ℝ ↦ q.1 ^ 2, (contDiff_fst.pow 2).contMDiff⟩

/-- **Joint compatibility witness** (Section 4): `(CotangentR2U1, stdSymplectic4D, witnessH4D)`
satisfies `CompatibleSymmetries` for `q_std4` (`TransRealGroup`) and `q_S4` (`ℝˣ`). -/
theorem compatibleSymmetries_witness4D :
    CompatibleSymmetries q_std4 q_S4 unitsRealCharacter stdSymplectic4D witnessH4D :=
  ⟨isSymplecticScalingAction_linearHamiltonian4D _ _, mpullback_stdSymplectic4D_std,
    fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- **Commuting double quotient witness** (Sections 4–6): `q_std4`, `q_S4`, `q_P4`, `q_C4` form a
`CommutingDoubleQuotient` diagram with base manifolds `K₁ = K₂ = ℝ × ℝ`. -/
theorem commutingDoubleQuotient_witness4D : CommutingDoubleQuotient q_std4 q_S4 q_P4 q_C4 :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ Prod.ext (Prod.ext rfl rfl) rfl⟩

/-- Explicit nonvanishing of the contact-projected vector field eq. `(\ref{Y})` for `witnessH4D`:
at `c = ((1, 0), 1)`, the Kirillov symbol vector field equals `((1, 1), 3) ≠ 0`. -/
theorem witness4D_projected_contact_eq :
    let hSymp := compatibleSymmetries_witness4D.symplecticScaling
    let c₀ : ProjCotangentR2Chart := ((1, 0), 1)
    hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket.symbolVectorField
        hSymp.isPoissonScalingAction.reducedSection c₀ = ((1, 1), 3) ∧
      hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket.symbolVectorField
        hSymp.isPoissonScalingAction.reducedSection c₀ ≠ 0 := by
  intro hSymp c₀
  let Y₁₀ : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ := ⟨fun q ↦ q.1, contDiff_fst.contMDiff⟩
  let Y₂₀ : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ := ⟨fun q ↦ q.1 ^ 2, (contDiff_fst.pow 2).contMDiff⟩
  have h1 : fderiv ℝ (Y₁₀ : ℝ × ℝ → ℝ) (1, 0) = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    hasFDerivAt_fst.fderiv
  have h2 : fderiv ℝ (Y₂₀ : ℝ × ℝ → ℝ) (1, 0) =
      (2 • (1 : ℝ) ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ :=
    ((hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((1 : ℝ), (0 : ℝ))).pow 2).fderiv
  have heq := projectedVectorField_linearHamiltonian4D_eq_Y Y₁₀ Y₂₀ c₀
  dsimp only at heq
  have hval : hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket.symbolVectorField
      hSymp.isPoissonScalingAction.reducedSection c₀ = ((1, 1), 3) := by
    let hS := isSymplecticScalingAction_linearHamiltonian4D Y₁₀ Y₂₀
    change hS.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket.symbolVectorField
      hS.isPoissonScalingAction.reducedSection c₀ = ((1, 1), 3)
    rw [heq]; simp only [c₀, Y₁₀, Y₂₀, h1, h2, smul_apply, ContinuousLinearMap.coe_fst',
      nsmul_eq_mul, smul_eq_mul]
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> norm_num
  refine ⟨hval, fun h0 ↦ ?_⟩
  rw [hval] at h0; exact absurd (congrArg (fun v : (ℝ × ℝ) × ℝ ↦ v.1.1) h0) one_ne_zero

/-- **Joint witness exercising Proposition 4.2 and Theorem 4.3** (`stdThenScaling`): on
`CotangentR2U1` with `witnessH4D`, the twice-reduced Kirillov symbol vector field on `K₁ = ℝ × ℝ`
at `(1, 1)` equals `(1, 3) ≠ 0`. -/
theorem witness4D_thm43_stdThenScaling :
    let hP := isPoissonScalingAction_reducedP q_P4
      commutingDoubleQuotient_witness4D.proj_std_smul_scale compatibleSymmetries_witness4D
    let x₀ : CotangentR2U1 := CotangentR2U1.mk 1 0 1 1
    mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, ℝ × ℝ) (q_P4.proj ∘ q_std4.proj) x₀
        (stdSymplectic4D.hamiltonianVectorField witnessH4D x₀) =
      hP.isKirillovBracket_paperKirillovBracket.symbolVectorField hP.reducedSection (1, 1) ∧
    hP.isKirillovBracket_paperKirillovBracket.symbolVectorField hP.reducedSection (1, 1) = (1, 3) ∧
    hP.isKirillovBracket_paperKirillovBracket.symbolVectorField hP.reducedSection (1, 1) ≠ 0 := by
  intro hP x₀
  have hproj : q_P4.proj (q_std4.proj x₀) = (1, 1) := by simp [q_P4, q_std4, x₀, CotangentR2U1.mk]
  have hthm := mfderiv_comp_stdThenScaling q_P4
    commutingDoubleQuotient_witness4D.proj_std_smul_scale compatibleSymmetries_witness4D x₀
  rw [hproj] at hthm
  have hcomp_eq : q_P4.proj ∘ q_std4.proj = q_C4.proj ∘ q_S4.proj := by
    funext y; simp [q_P4, q_std4, q_C4, q_S4]
  have hS_x₀ : q_S4.proj x₀ = ((1, 0), 1) := by simp [q_S4, x₀, CotangentR2U1.mk]
  have hqC_fd : HasFDerivAt q_C4.proj
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) ((1, 0), 1) :=
    (hasFDerivAt_fst.comp (((1 : ℝ), (0 : ℝ)), (1 : ℝ)) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hval : hP.isKirillovBracket_paperKirillovBracket.symbolVectorField hP.reducedSection (1, 1) =
      (1, 3) := by
    rw [← hthm, hcomp_eq,
      mfderiv_comp_apply x₀ ((q_C4.contMDiff_proj _).mdifferentiableAt (by simp))
        ((q_S4.contMDiff_proj x₀).mdifferentiableAt (by simp)),
      compatibleSymmetries_witness4D.symplecticScaling.mfderiv_proj_hamiltonianVectorField x₀,
      hS_x₀, witness4D_projected_contact_eq.1]
    change mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) q_C4.proj ((1, 0), 1)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((1, 0), 1)).symm ((1, 1), 3)) = (1, 3)
    rw [mfderiv_eq_fderiv, hqC_fd.fderiv]; rfl
  refine ⟨hthm, hval, fun h0 ↦ ?_⟩
  rw [hval] at h0; exact absurd (congrArg Prod.fst h0) one_ne_zero

/-- **Joint witness exercising Theorem 5.4** (`scalingThenStd`): on `CotangentR2U1` with
`witnessH4D`, the twice-reduced Kirillov symbol vector field on `K₂ = ℝ × ℝ` at `(1, 1)` equals
`(1, 3) ≠ 0`. -/
theorem witness4D_thm54_scalingThenStd :
    let Q := equivariantContactQuotient q_S4 q_C4
      commutingDoubleQuotient_witness4D.proj_scale_smul_std unitsRealCharacter
    let hCompat := isCompatibleKirillov_contact q_C4
      commutingDoubleQuotient_witness4D.proj_scale_smul_std compatibleSymmetries_witness4D
    let hEquiv := isEquivariantSection_contactReduced q_C4
      commutingDoubleQuotient_witness4D.proj_scale_smul_std compatibleSymmetries_witness4D
    let x₀ : CotangentR2U1 := CotangentR2U1.mk 1 0 1 1
    let X₂ := (Q.isKirillovBracket_reducedKirillovBracket hCompat).symbolVectorField
      (Q.descendSection
        compatibleSymmetries_witness4D.symplecticScaling.isPoissonScalingAction.reducedSection
        hEquiv)
    mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, ℝ × ℝ) (q_C4.proj ∘ q_S4.proj) x₀
        (stdSymplectic4D.hamiltonianVectorField witnessH4D x₀) = X₂ (1, 1) ∧
    X₂ (1, 1) = (1, 3) ∧ X₂ (1, 1) ≠ 0 := by
  intro Q hCompat hEquiv x₀ X₂
  have hproj : q_C4.proj (q_S4.proj x₀) = (1, 1) := by simp [q_C4, q_S4, x₀, CotangentR2U1.mk]
  have hthm := mfderiv_comp_scalingThenStd q_C4
    commutingDoubleQuotient_witness4D.proj_scale_smul_std compatibleSymmetries_witness4D x₀
  rw [hproj] at hthm
  have hcomp_eq : q_C4.proj ∘ q_S4.proj = q_P4.proj ∘ q_std4.proj := by
    funext y; simp [q_P4, q_std4, q_C4, q_S4]
  have hval : X₂ (1, 1) = (1, 3) := by
    rw [← hthm, hcomp_eq, witness4D_thm43_stdThenScaling.1, witness4D_thm43_stdThenScaling.2.1]
  refine ⟨hthm, hval, fun h0 ↦ ?_⟩
  rw [hval] at h0; exact absurd (congrArg Prod.fst h0) one_ne_zero

/-- **Joint witness exercising Theorem 6.1(1)–(4)** (`Equivalence`): on the concrete 4D system
`witness4D`, `baseDiffeomorph` is the identity on `ℝ × ℝ`, `primalLineBundleEquiv` and
`dualLineBundleEquiv` are inhabited and satisfy `pullback_reducedSection_eq`,
`isKirillovEquiv_paperBrackets`, and `mfderiv_baseDiffeomorph_reducedHamiltonian`. -/
theorem witness4D_thm61_equivalence :
    let dq := commutingDoubleQuotient_witness4D
    let hComp := compatibleSymmetries_witness4D
    let Q := equivariantContactQuotient q_S4 q_C4 dq.proj_scale_smul_std unitsRealCharacter
    let hP := isPoissonScalingAction_reducedP q_P4 dq.proj_std_smul_scale hComp
    (∀ k : ℝ × ℝ, dq.baseDiffeomorph k = k) ∧
    (Nonempty (SmoothLineBundleEquiv 𝓘(ℝ, ℝ × ℝ) (q_P4.AssociatedLine unitsRealCharacter)
      𝓘(ℝ, ℝ × ℝ) (IterQuotientLine q_S4 q_C4 dq.proj_scale_smul_std unitsRealCharacter))) ∧
    ((dq.dualLineBundleEquiv unitsRealCharacter).pullbackSectionEquiv
        (Q.descendSection hComp.symplecticScaling.isPoissonScalingAction.reducedSection
          (isEquivariantSection_contactReduced q_C4 dq.proj_scale_smul_std hComp)) =
      hP.reducedSection) ∧
    ((dq.dualLineBundleEquiv unitsRealCharacter).IsKirillovEquiv
        hP.paperKirillovBracket
        (Q.reducedKirillovBracket
          (isCompatibleKirillov_contact q_C4 dq.proj_scale_smul_std hComp))) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) dq.baseDiffeomorph (1, 1)
        (hP.isKirillovBracket_paperKirillovBracket.symbolVectorField hP.reducedSection (1, 1)) =
      (Q.isKirillovBracket_reducedKirillovBracket
        (isCompatibleKirillov_contact q_C4 dq.proj_scale_smul_std hComp)).symbolVectorField
        (Q.descendSection hComp.symplecticScaling.isPoissonScalingAction.reducedSection
          (isEquivariantSection_contactReduced q_C4 dq.proj_scale_smul_std hComp))
        (dq.baseDiffeomorph (1, 1))) := by
  intro dq hComp Q hP
  refine ⟨fun k ↦ ?_, ⟨dq.primalLineBundleEquiv unitsRealCharacter⟩,
    dq.pullback_reducedSection_eq hComp, dq.isKirillovEquiv_paperBrackets hComp,
    dq.mfderiv_baseDiffeomorph_reducedHamiltonian hComp (1, 1)⟩
  let x : CotangentR2U1 := CotangentR2U1.mk k.1 0 1 k.2
  have h1 : q_P4.proj (q_std4.proj x) = k := by simp [q_P4, q_std4, x, CotangentR2U1.mk]
  have h2 : q_C4.proj (q_S4.proj x) = k := by simp [q_C4, q_S4, x, CotangentR2U1.mk]
  conv_lhs => rw [← h1]
  rw [dq.baseDiffeomorph_proj x, h2]

end Papers.arxiv_2307_04177
