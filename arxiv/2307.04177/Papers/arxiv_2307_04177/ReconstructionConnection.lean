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

public import PaperLib.Geometry.Manifold.CartanCalculus
public import Papers.arxiv_2307_04177.ScalingReduction

import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Principal Reconstruction, Scaling Connections, and Induced Contact Forms

Formalization of Sections 7.1 and 7.2.1 of Bravetti, Grillo, Marrero, and Padrón,
*"Kirillov structures and reduction of Hamiltonian systems by scaling and standard symmetries"*
(`arXiv:2307.04177v1`).

## Main contents

1. **General principal reconstruction** (Section 7.1): `injective_mfderiv_smul_const`,
   `fundamentalLinearMap`, `ker_mfderiv_proj_eq_range_fundamental`, `PrincipalConnection`,
   `isMIntegralCurveOn_reconstruct`.
2. **Scaling functions, global trivialization, flat connection, and contact 1-form**
   (Section 7.2.1): `IsScalingFunction`, `scalingGlobalSectionUnits`, `scalingTrivializationUnits`,
   `isScalingFunction_fst_units`, `scalingGlobalSectionPos`, `scalingTrivializationPos`,
   `isScalingFunction_fst_pos`, `mvfderiv_unitsRealCharacter_one`, `mvfderiv_posRealCharacter_one`,
   `mvfderiv_homogeneous_fundamental_apply`, `isCompl_span_fundamental_ker_mvfderiv`,
   `flatScalingConnectionUnits`, `ker_flatScalingConnectionUnits`, `flatScalingConnectionPos`,
   `ker_flatScalingConnectionPos`, `liouvilleOneForm`, `inducedContactForm`,
   `inducedContactFormUnits`, `mpullback_proj_inducedContactForm` (`\label{psl}`),
   `projectedKerDistribution_eq_kerDistribution_inducedContactForm`,
   `isContactForm_inducedContactForm`, `mfderiv_proj_scalingFunction_eq_reebVectorField`
   (`\label{pxxp}`), `mfderiv_proj_hamiltonianVectorField_eq_contactHamiltonian`,
   `inducedContactForm_jacobiBracket_comp_proj` (`\label{braH}`).

## Formalization notes

- **Section 7.2.1 (`\label{ad}`)**: `\label{ad}` writes `A(Δ(x)) = Δ(F)(x)` (`= F(x)`), whereas a
  principal connection on an `ℝˣ`-bundle takes value `1 ∈ Lie(ℝˣ) = ℝ` on `Δ`;
  `A_x(v) = (F x)⁻¹ * dF_x(v)` satisfies `A(Δ) = 1` and `ker A = ker dF`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 1. General principal reconstruction (Section 7.1) -/

section GeneralPrincipalReconstruction

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K] [MulAction G M]

/-- **Injectivity of the infinitesimal orbit map** of a smooth principal quotient:
`q.localCoord (q.proj x)` yields a smooth local left inverse to `g ↦ g • x`. -/
theorem injective_mfderiv_smul_const [LieGroup IG ∞ G] [ContMDiffSMul IG IM ∞ G M]
    (q : SmoothPrincipalQuotient IG G IM M IK K) (x : M) :
    Injective (mfderiv IG IM (fun g : G ↦ g • x) 1) := by
  let k₀ := q.proj x; have hk₀ := q.mem_trivOpen_self k₀
  have hU := (q.contMDiff_proj.continuous.isOpen_preimage _ (q.isOpen_trivOpen k₀)).mem_nhds hk₀
  let ψ : M → G := fun y ↦ q.localCoord k₀ y * (q.localCoord k₀ x)⁻¹
  have hψ : ContMDiffAt IM IG ∞ ψ x :=
    ((q.contMDiffOn_localCoord k₀).contMDiffAt hU).mul contMDiffAt_const
  have horb : ContMDiffAt IG IM ∞ (fun g : G ↦ g • x) 1 :=
    (ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := IM) (n := ∞) x).contMDiffAt
  have hleft : ψ ∘ (fun g : G ↦ g • x) = id := funext fun g ↦ by
    simp only [Function.comp_apply, ψ, q.localCoord_smul k₀ g hk₀, mul_inv_cancel_right, id_eq]
  have hψ_d : HasMFDerivAt IM IG ψ ((1 : G) • x) (mfderiv IM IG ψ ((1 : G) • x)) := by
    rw [one_smul]; exact (hψ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt IG IG (ψ ∘ fun g : G ↦ g • x) 1
      ((mfderiv IM IG ψ x).comp (mfderiv IG IM (fun g : G ↦ g • x) 1)) :=
    Eq.ndrec (motive := fun y ↦ HasMFDerivAt IG IG (ψ ∘ fun g : G ↦ g • x) 1
      ((mfderiv IM IG ψ y).comp (mfderiv IG IM (fun g : G ↦ g • x) 1)))
      (hψ_d.comp (1 : G) (horb.mdifferentiableAt (by simp)).hasMFDerivAt) (one_smul G x)
  have heq := DFunLike.congr_fun
    (h2.mfderiv.symm.trans (by rw [hleft]; exact (hasMFDerivAt_id (1 : G)).mfderiv))
  intro ξ₁ ξ₂ hξ
  have h1 := heq ξ₁; have h2' := heq ξ₂
  change mfderiv IM IG ψ x (mfderiv IG IM (fun g : G ↦ g • x) 1 ξ₁) = ξ₁ at h1
  change mfderiv IM IG ψ x (mfderiv IG IM (fun g : G ↦ g • x) 1 ξ₂) = ξ₂ at h2'
  rw [← h1, ← h2', hξ]

section
variable (IG) (G) (IM)
/-- Continuous linear map `ξ ↦ ξ_M(x)` from `GroupLieAlgebra IG G` to `TangentSpace IM x`. -/
def fundamentalLinearMap (x : M) : GroupLieAlgebra IG G →L[ℝ] TangentSpace IM x :=
  mfderiv IG IM (fun g : G ↦ g • x) 1
end

@[simp] theorem fundamentalLinearMap_apply (x : M) (ξ : GroupLieAlgebra IG G) :
    fundamentalLinearMap IG G IM x ξ = fundamentalVectorField IM ξ x := by
  rw [fundamentalVectorField_apply]; rfl

/-- **Vertical tangent space of a smooth principal quotient**:
`ker(d q.proj_x) = range(fundamentalLinearMap IG G IM x)`. -/
theorem ker_mfderiv_proj_eq_range_fundamental [LieGroup IG ∞ G] [ContMDiffSMul IG IM ∞ G M]
    (q : SmoothPrincipalQuotient IG G IM M IK K) (x : M) :
    LinearMap.ker (mfderiv IM IK q.proj x).toLinearMap =
      LinearMap.range (fundamentalLinearMap IG G IM x).toLinearMap := by
  ext v; rw [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hv
    let k₀ := q.proj x; have hk₀ := q.mem_trivOpen_self k₀
    have hUx := (q.contMDiff_proj.continuous.isOpen_preimage _ (q.isOpen_trivOpen k₀)).mem_nhds hk₀
    let g₀ : G := q.localCoord k₀ x; let τ : M → G := fun y ↦ q.localCoord k₀ y * g₀⁻¹
    let σ_loc : M → M := fun y ↦ g₀ • q.localSection k₀ (q.proj y)
    have hτ : ContMDiffAt IM IG ∞ τ x :=
      ((q.contMDiffOn_localCoord k₀).contMDiffAt hUx).mul contMDiffAt_const
    have hsec_k : ContMDiffAt IK IM ∞ (fun k ↦ g₀ • q.localSection k₀ k) k₀ :=
      (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IM) (n := ∞) g₀).contMDiffAt.comp k₀
        ((q.contMDiffOn_localSection k₀).contMDiffAt ((q.isOpen_trivOpen k₀).mem_nhds hk₀))
    have hsec : ContMDiffAt IM IM ∞ σ_loc x := hsec_k.comp x q.contMDiff_proj.contMDiffAt
    have hρ_ev : (fun y ↦ τ y • σ_loc y) =ᶠ[𝓝 x] id := by
      filter_upwards [hUx] with y hy
      simp only [τ, σ_loc, mul_smul, inv_smul_smul, q.localCoord_smul_localSection k₀ hy, id_eq]
    have hsmul_at : MDifferentiableAt (IG.prod IM) IM (fun p : G × M ↦ p.1 • p.2) (1, x) :=
      (ContMDiffSMul.contMDiff_smul (I := IG) (I' := IM) (n := ∞)).contMDiffAt.mdifferentiableAt
        (by simp)
    have hτ1 : τ x = 1 := mul_inv_cancel g₀
    have hcomp := mfderiv_comp_apply_of_eq x hsmul_at ((hτ.prodMk hsec).mdifferentiableAt (by simp))
      (Prod.ext hτ1 (q.localCoord_smul_localSection k₀ hk₀)) v
    have hsec0 : mfderiv IM IM σ_loc x v = 0 := by
      change mfderiv IM IM ((fun k ↦ g₀ • q.localSection k₀ k) ∘ q.proj) x v = 0
      rw [mfderiv_comp_apply x (hsec_k.mdifferentiableAt (by simp))
        (q.contMDiff_proj.contMDiffAt.mdifferentiableAt (by simp)),
        show mfderiv IM IK q.proj x v = 0 from hv, map_zero]
    let ξ : TangentSpace IG (1 : G) := hτ1 ▸ mfderiv IM IG τ x v
    have hξ_eg : (ξ : EG) = (mfderiv IM IG τ x v : EG) := by
      have hcast : ∀ {a b : G} (hab : a = b) (u : TangentSpace IG a),
          ((hab ▸ u : TangentSpace IG b) : EG) = (u : EG) := by rintro a _ rfl u; rfl
      exact hcast hτ1 (mfderiv IM IG τ x v)
    have hp := mfderiv_prod_eq_add_apply (p := ((1 : G), x))
      (v := ((ξ, (0 : TangentSpace IM x)) :
        TangentSpace (IG.prod IM) ((1 : G), x))) hsmul_at
    dsimp only at hp; rw [ContinuousLinearMap.map_zero, add_zero] at hp
    have hpair_em : (mfderiv IM (IG.prod IM) (fun y ↦ (τ y, σ_loc y)) x v :
        TangentSpace (IG.prod IM) ((1 : G), x)) = (ξ, (0 : TangentSpace IM x)) := by
      rw [DFunLike.congr_fun (mfderiv_prodMk (hτ.mdifferentiableAt (by simp))
        (hsec.mdifferentiableAt (by simp))) v]
      exact Prod.ext hξ_eg.symm hsec0
    have hraw : (mfderiv IM IM (fun y ↦ τ y • σ_loc y) x v : EM) =
        (mfderiv IG IM (fun z : G ↦ z • x) 1 ξ : EM) :=
      (congrArg (fun w ↦ (w : EM)) hcomp).trans
        ((congrArg (fun w ↦ (mfderiv (IG.prod IM) IM (fun p : G × M ↦ p.1 • p.2) (1, x) w : EM))
          hpair_em).trans (congrArg (fun w ↦ (w : EM)) hp))
    exact ⟨ξ, (show mfderiv IM IM (fun y ↦ τ y • σ_loc y) x v =
        fundamentalLinearMap IG G IM x ξ from hraw).symm.trans
      (DFunLike.congr_fun ((hasMFDerivAt_id x).congr_of_eventuallyEq hρ_ev).mfderiv v)⟩
  · rintro ⟨ξ, rfl⟩
    have hc := mfderiv_comp_apply_of_eq (1 : G)
      (q.contMDiff_proj.contMDiffAt.mdifferentiableAt (by simp))
      ((ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := IM) (n := ∞) x).contMDiffAt
        |>.mdifferentiableAt (by simp)) (one_smul G x) ξ
    rw [show q.proj ∘ (fun g : G ↦ g • x) = fun _ : G ↦ q.proj x from
      funext fun g ↦ q.proj_smul g x, mfderiv_const, zero_apply] at hc
    exact hc.symm

/-- A **principal connection** `A : TM → 𝔤` on a smooth principal quotient `q : M → K`
(Section 7.1). -/
structure PrincipalConnection [LieGroup IG ∞ G]
    (q : SmoothPrincipalQuotient IG G IM M IK K) where
  /-- Pointwise connection 1-form `A_x : T_x M →L[ℝ] 𝔤`. -/
  connForm : (x : M) → TangentSpace IM x →L[ℝ] GroupLieAlgebra IG G
  /-- Reproduction of fundamental vector fields: `A_x(ξ_M(x)) = ξ`. -/
  connForm_fundamental : ∀ (x : M) (ξ : GroupLieAlgebra IG G),
    connForm x (fundamentalVectorField IM ξ x) = ξ
  /-- Equivariance under left translation: `A_{g • x}(d(g • ·)_x v) = Ad_g(A_x v)`. -/
  connForm_smul : ∀ (g : G) (x : M) (v : TangentSpace IM x),
    connForm (g • x) (mfderiv IM IM (fun y : M ↦ g • y) x v) =
      Lie.adjointContinuousLinearMap (I := IG) g (connForm x v)

/-- **General principal reconstruction theorem** (Section 7.1, eqs. `\label{2-2}`–`\label{3-2}`):
if `φ` is a horizontal lift of an integral curve `γ` of `X_G` (`φ 0 = x₀`, `A(φ'(t)) = 0`) and `g`
solves `g 0 = 1`, `g'(t) = dL_{g(t)} (A(X(φ t)))`, then `Γ(t) = g(t) • φ(t)` is an integral curve
of `X` with `Γ 0 = x₀`. -/
theorem isMIntegralCurveOn_reconstruct
    [LieGroup IG ∞ G] [ContMDiffSMul IG IM ∞ G M]
    (q : SmoothPrincipalQuotient IG G IM M IK K) (A : PrincipalConnection q)
    {X : (x : M) → TangentSpace IM x}
    (hX_inv : ∀ (g : G) (x : M), mfderiv IM IM (fun y : M ↦ g • y) x (X x) = X (g • x))
    {X_G : (k : K) → TangentSpace IK k}
    (hX_proj : ∀ x : M, mfderiv IM IK q.proj x (X x) = X_G (q.proj x))
    {s : Set ℝ} (hs : IsOpen s) (x₀ : M)
    {γ : ℝ → K} (hγ : IsMIntegralCurveOn γ X_G s)
    {φ : ℝ → M} (hφ_diff : ContMDiffOn 𝓘(ℝ, ℝ) IM 1 φ s) (hφ0 : φ 0 = x₀)
    (hφ_proj : ∀ t ∈ s, q.proj (φ t) = γ t)
    (hφ_horiz : ∀ t ∈ s, A.connForm (φ t) (mfderiv 𝓘(ℝ, ℝ) IM φ t (1 : ℝ)) = 0)
    {g : ℝ → G} (hg_diff : ContMDiffOn 𝓘(ℝ, ℝ) IG 1 g s) (hg0 : g 0 = 1)
    (hg_ode : ∀ t ∈ s, mfderiv 𝓘(ℝ, ℝ) IG g t (1 : ℝ) =
      mfderiv IG IG (fun h : G ↦ g t * h) 1 (A.connForm (φ t) (X (φ t)))) :
    (g 0 • φ 0 = x₀) ∧ IsMIntegralCurveOn (fun t ↦ g t • φ t) X s := by
  refine ⟨by rw [hg0, hφ0, one_smul], fun t ht ↦ ?_⟩
  have hs_nhds := hs.mem_nhds ht
  have hg_at := ((hg_diff t ht).contMDiffAt hs_nhds).mdifferentiableAt one_ne_zero
  have hφ_at := ((hφ_diff t ht).contMDiffAt hs_nhds).mdifferentiableAt one_ne_zero
  let Γ : ℝ → M := fun u ↦ g u • φ u
  have hsmul_at : MDifferentiableAt (IG.prod IM) IM (fun p : G × M ↦ p.1 • p.2) (g t, φ t) :=
    (ContMDiffSMul.contMDiff_smul (I := IG) (I' := IM) (n := ∞)).contMDiffAt.mdifferentiableAt
      (by simp)
  have hΓ_at : MDifferentiableAt 𝓘(ℝ, ℝ) IM Γ t := hsmul_at.comp t (hg_at.prodMk hφ_at)
  have hΓ_deriv : mfderiv 𝓘(ℝ, ℝ) IM Γ t (1 : ℝ) = X (Γ t) := by
    let vg := mfderiv 𝓘(ℝ, ℝ) IG g t (1 : ℝ); let vφ := mfderiv 𝓘(ℝ, ℝ) IM φ t (1 : ℝ)
    have hΓ1 : mfderiv 𝓘(ℝ, ℝ) IM Γ t (1 : ℝ) =
        mfderiv IG IM (fun z : G ↦ z • φ t) (g t) vg +
          mfderiv IM IM (fun z : M ↦ g t • z) (φ t) vφ := by
      have hc := congrArg (fun w ↦ (w : EM))
        (mfderiv_comp_apply t hsmul_at (hg_at.prodMk hφ_at) (1 : ℝ))
      rw [show (mfderiv 𝓘(ℝ, ℝ) (IG.prod IM) (fun u ↦ (g u, φ u)) t (1 : ℝ) :
        TangentSpace (IG.prod IM) (g t, φ t)) = (vg, vφ) from
        DFunLike.congr_fun (mfderiv_prodMk hg_at hφ_at) (1 : ℝ)] at hc
      exact hc.trans (congrArg (fun w ↦ (w : EM)) (mfderiv_prod_eq_add_apply (p := (g t, φ t))
        (v := ((vg, vφ) : TangentSpace (IG.prod IM) (g t, φ t))) hsmul_at))
    let ξ : GroupLieAlgebra IG G := A.connForm (φ t) (X (φ t))
    have hterm1 : mfderiv IG IM (fun z : G ↦ z • φ t) (g t) vg =
        mfderiv IM IM (fun z : M ↦ g t • z) (φ t) (fundamentalVectorField IM ξ (φ t)) := by
      dsimp only [vg]; rw [hg_ode t ht]
      have horb :=
        ContMDiffSMul.contMDiff_smul_const (G := G) (I := IG) (I' := IM) (n := ∞) (φ t)
      have hsmul_g :=
        ((ContMDiffSMul.contMDiff_const_smul (M := M) (I := IG) (I' := IM) (n := ∞) (g t))
          |>.contMDiffAt (x := φ t)).mdifferentiableAt (by simp)
      have hc1 := mfderiv_comp_apply_of_eq (1 : G) (horb.contMDiffAt.mdifferentiableAt (by simp))
        mdifferentiableAt_mul_left (mul_one (g t)) ξ
      have hc2 := mfderiv_comp_apply_of_eq (1 : G) hsmul_g
        (horb.contMDiffAt.mdifferentiableAt (by simp)) (one_smul G (φ t)) ξ
      rw [← fundamentalVectorField_apply] at hc2
      exact hc1.symm.trans ((DFunLike.congr_fun (mfderiv_congr (I := IG) (I' := IM) (x := (1 : G))
        (funext fun h ↦ mul_smul (g t) h (φ t))) ξ).trans hc2)
    suffices hsum : fundamentalVectorField IM ξ (φ t) + vφ = X (φ t) by
      rw [hΓ1, hterm1, ← map_add, hsum, hX_inv (g t) (φ t)]
    let w : TangentSpace IM (φ t) := (fundamentalVectorField IM ξ (φ t) + vφ) - X (φ t)
    suffices hw : w = 0 by exact sub_eq_zero.mp hw
    have hγ_d : mfderiv 𝓘(ℝ, ℝ) IK γ t (1 : ℝ) = X_G (γ t) :=
      (DFunLike.congr_fun (hγ.isMIntegralCurveAt hs_nhds).hasMFDerivAt.mfderiv (1 : ℝ)).trans
        (one_smul ℝ (X_G (γ t)))
    have hproj_φ : (q.proj ∘ φ) =ᶠ[𝓝 t] γ := by
      filter_upwards [hs_nhds] with u hu using hφ_proj u hu
    have hproj_d : mfderiv IM IK q.proj (φ t) vφ = X_G (q.proj (φ t)) := by
      have hc := mfderiv_comp_apply t
        (q.contMDiff_proj.contMDiffAt.mdifferentiableAt (by simp)) hφ_at (1 : ℝ)
      have heq := DFunLike.congr_fun (hproj_φ.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := IK)) (1 : ℝ)
      have hcast : ∀ {a b : K} (hab : a = b) (u : TangentSpace IK a),
          (tangentSpaceCast IK a b u : EK) = (u : EK) := by rintro a _ rfl u; rfl
      have hX_eq : ∀ {a b : K} (hab : a = b), (X_G a : EK) = (X_G b : EK) := by rintro a _ rfl; rfl
      exact hc.symm.trans ((congrArg (fun u ↦ (u : EK)) heq).trans
        ((hcast (hφ_proj t ht).symm _).trans
          ((congrArg (fun u ↦ (u : EK)) hγ_d).trans (hX_eq (hφ_proj t ht).symm))))
    have hw_ker : w ∈ LinearMap.ker (mfderiv IM IK q.proj (φ t)).toLinearMap := by
      have hfund_ker : mfderiv IM IK q.proj (φ t) (fundamentalVectorField IM ξ (φ t)) = 0 := by
        have hm : fundamentalVectorField IM ξ (φ t) ∈
            LinearMap.range (fundamentalLinearMap IG G IM (φ t)).toLinearMap :=
          ⟨ξ, fundamentalLinearMap_apply (φ t) ξ⟩
        rw [← ker_mfderiv_proj_eq_range_fundamental q (φ t)] at hm; exact hm
      rw [LinearMap.mem_ker]
      change mfderiv IM IK q.proj (φ t) ((fundamentalVectorField IM ξ (φ t) + vφ) - X (φ t)) = 0
      rw [map_sub, map_add, hfund_ker, zero_add, hproj_d, hX_proj (φ t), sub_self]
    rw [ker_mfderiv_proj_eq_range_fundamental q (φ t)] at hw_ker; obtain ⟨η, hη⟩ := hw_ker
    have hAw : A.connForm (φ t) w = 0 := by
      change A.connForm (φ t) ((fundamentalVectorField IM ξ (φ t) + vφ) - X (φ t)) = 0
      rw [map_sub, map_add, A.connForm_fundamental, hφ_horiz t ht, add_zero, sub_self]
    have hη0 : η = 0 := by
      have hAη : A.connForm (φ t) (fundamentalLinearMap IG G IM (φ t) η) = η := by
        rw [fundamentalLinearMap_apply]; exact A.connForm_fundamental (φ t) η
      rw [show fundamentalLinearMap IG G IM (φ t) η = w from hη, hAw] at hAη; exact hAη.symm
    rw [← show fundamentalLinearMap IG G IM (φ t) η = w from hη, hη0, map_zero]
  exact (hΓ_at.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring
    (hΓ_deriv.trans (one_smul ℝ (X (Γ t))).symm))).hasMFDerivWithinAt

end GeneralPrincipalReconstruction

/-! ### 2. Scaling functions, global trivialization, flat connection, and contact 1-form
(Section 7.2.1) -/

section ScalingTrivializationAndFlatConnection

section ScalingFunctionDef

variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp] [Group S_grp]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C] [MulAction S_grp S]

/-- A **scaling function** for a smooth principal quotient `q : S → C` with character `χ`
(Section 7.2.1): a nowhere-vanishing `χ`-homogeneous smooth function `F : C^∞(S, ℝ)`. -/
def IsScalingFunction (_q : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (χ : SmoothRealCharacter IS S_grp) (F : C^∞⟮IM, S; ℝ⟯) : Prop :=
  F ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) χ ∧ ∀ x : S, F x ≠ 0

theorem isScalingFunction_iff (q : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (χ : SmoothRealCharacter IS S_grp) (F : C^∞⟮IM, S; ℝ⟯) :
    IsScalingFunction q χ F ↔
      F ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) χ ∧
        ∀ x : S, F x ≠ 0 := by rfl

namespace IsScalingFunction

variable {q : SmoothPrincipalQuotient IS S_grp IM S IC C}
  {χ : SmoothRealCharacter IS S_grp} {F : C^∞⟮IM, S; ℝ⟯}

theorem homogeneous_mem (hF : IsScalingFunction q χ F) :
    F ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) χ := hF.1

theorem apply_ne_zero (hF : IsScalingFunction q χ F) (x : S) : F x ≠ 0 := hF.2 x

theorem apply_smul (hF : IsScalingFunction q χ F) (s : S_grp) (x : S) :
    F (s • x) = χ.eval s * F x := by
  have hm := hF.homogeneous_mem; rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hm
  exact hm s x

end IsScalingFunction

end ScalingFunctionDef

section SmoothGroupDiffeo

variable {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]

private def toUnitsSmooth (f : C^∞⟮IM, S; ℝ⟯) (hf : ∀ x : S, f x ≠ 0) : C^∞⟮IM, S; 𝓘(ℝ, ℝ), ℝˣ⟯ :=
  ⟨fun x ↦ Units.mk0 (f x) (hf x),
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val f.contMDiff⟩

private def toPosRealSmooth (f : C^∞⟮IM, S; ℝ⟯) (hf : ∀ x : S, 0 < f x) :
    C^∞⟮IM, S; 𝓘(ℝ, ℝ), PosRealGroup⟯ :=
  ⟨fun x ↦ ⟨f x, hf x⟩,
    ContMDiff.of_comp_isOpenEmbedding PosRealGroup.isOpenEmbedding_val f.contMDiff⟩

section UnitsTrivialization

variable [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S]
  (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
  {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q unitsRealCharacter F)

private theorem units_inv_smul_smooth :
    ContMDiff IM IM ∞ (fun x : S ↦ (Units.mk0 (F x) (hF.apply_ne_zero x))⁻¹ • x) :=
  ContMDiffSMul.contMDiff_smul.comp
    (((toUnitsSmooth F hF.apply_ne_zero).contMDiff.inv).prodMk contMDiff_id)

omit [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S] in
private theorem units_inv_smul_inv (s : ℝˣ) (x : S) :
    (Units.mk0 (F (s • x)) (hF.apply_ne_zero (s • x)))⁻¹ • (s • x) =
      (Units.mk0 (F x) (hF.apply_ne_zero x))⁻¹ • x := by
  rw [show Units.mk0 (F (s • x)) (hF.apply_ne_zero (s • x)) =
      s * Units.mk0 (F x) (hF.apply_ne_zero x) by ext; simp [hF.apply_smul s x],
    mul_inv_rev, mul_smul, inv_smul_smul]

/-- **Global section `σ : C → S` induced by a scaling function** for `ℝˣ`
(Section 7.2.1, `\label{sigma}`): `σ(q.proj x) = (F x)⁻¹ • x`. -/
def scalingGlobalSectionUnits : C^∞⟮IC, C; IM, S⟯ :=
  (q.existsUnique_contMDiff_comp_proj_eq (units_inv_smul_smooth q hF)
    (units_inv_smul_inv q hF)).choose

theorem scalingGlobalSectionUnits_proj (x : S) :
    scalingGlobalSectionUnits q hF (q.proj x) = (Units.mk0 (F x) (hF.apply_ne_zero x))⁻¹ • x :=
  (q.existsUnique_contMDiff_comp_proj_eq (units_inv_smul_smooth q hF)
    (units_inv_smul_inv q hF)).choose_spec.1 x

@[simp] theorem proj_scalingGlobalSectionUnits (y : C) :
    q.proj (scalingGlobalSectionUnits q hF y) = y := by
  obtain ⟨x, rfl⟩ := q.surjective_proj y; rw [scalingGlobalSectionUnits_proj, q.proj_smul]

@[simp] theorem apply_scalingGlobalSectionUnits (y : C) :
    F (scalingGlobalSectionUnits q hF y) = 1 := by
  obtain ⟨x, rfl⟩ := q.surjective_proj y
  rw [scalingGlobalSectionUnits_proj, hF.apply_smul, unitsRealCharacter_eval,
    Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ (hF.apply_ne_zero x)]

/-- **Global principal bundle trivialization `(F, p_S) : S ≃ₘ ℝˣ × C`** induced by a scaling
function `F` for `ℝˣ` (Section 7.2.1, L2044–2050). -/
def scalingTrivializationUnits : S ≃ₘ⟮IM, 𝓘(ℝ, ℝ).prod IC⟯ (ℝˣ × C) where
  toFun x := (Units.mk0 (F x) (hF.apply_ne_zero x), q.proj x)
  invFun p := p.1 • scalingGlobalSectionUnits q hF p.2
  left_inv x := by dsimp only; rw [scalingGlobalSectionUnits_proj, smul_inv_smul]
  right_inv p := by
    rcases p with ⟨s, y⟩; dsimp only; ext
    · simp [hF.apply_smul]
    · rw [q.proj_smul, proj_scalingGlobalSectionUnits]
  contMDiff_toFun := (toUnitsSmooth F hF.apply_ne_zero).contMDiff.prodMk q.contMDiff_proj
  contMDiff_invFun := ContMDiffSMul.contMDiff_smul.comp
    (contMDiff_fst.prodMk ((scalingGlobalSectionUnits q hF).contMDiff.comp contMDiff_snd))

@[simp] theorem scalingTrivializationUnits_apply (x : S) :
    scalingTrivializationUnits q hF x = (Units.mk0 (F x) (hF.apply_ne_zero x), q.proj x) := by rfl

@[simp] theorem scalingTrivializationUnits_symm_apply (p : ℝˣ × C) :
    (scalingTrivializationUnits q hF).symm p =
      p.1 • scalingGlobalSectionUnits q hF p.2 := by rfl

/-- Inverse formula `(F, p_S)⁻¹(s, p_S x) = (s / F x) • x` (Section 7.2.1, L2049). -/
theorem scalingTrivializationUnits_symm_proj (s : ℝˣ) (x : S) :
    (scalingTrivializationUnits q hF).symm (s, q.proj x) =
      (s * (Units.mk0 (F x) (hF.apply_ne_zero x))⁻¹) • x := by
  rw [scalingTrivializationUnits_symm_apply, scalingGlobalSectionUnits_proj, mul_smul]

theorem scalingGlobalSectionUnits_eq_symm_one (y : C) :
    scalingGlobalSectionUnits q hF y = (scalingTrivializationUnits q hF).symm (1, y) := by
  rw [scalingTrivializationUnits_symm_apply, one_smul]

end UnitsTrivialization

/-- **Converse for trivial `ℝˣ`-bundles** (Section 7.2.1, L2057–2058). -/
theorem isScalingFunction_fst_units [MulAction ℝˣ (ℝˣ × C)]
    {q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ (𝓘(ℝ, ℝ).prod IC) (ℝˣ × C) IC C}
    (hsmul : ∀ (s : ℝˣ) (p : ℝˣ × C), s • p = (s * p.1, p.2)) :
    IsScalingFunction q unitsRealCharacter
      (show C^∞⟮𝓘(ℝ, ℝ).prod IC, ℝˣ × C; ℝ⟯ from
        ⟨fun p : ℝˣ × C ↦ (p.1 : ℝ), Units.contMDiff_val.comp contMDiff_fst⟩) := by
  refine ⟨?_, fun p ↦ Units.ne_zero p.1⟩
  rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]; intro s p
  change (((s • p).1 : ℝˣ) : ℝ) = unitsRealCharacter.eval s * (p.1 : ℝ)
  rw [hsmul, unitsRealCharacter_eval, Units.val_mul]

section PosRealTrivialization

variable [MulAction PosRealGroup S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ PosRealGroup S]
  (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup IM S IC C)
  {F : C^∞⟮IM, S; ℝ⟯}
  (hF_hom : F ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) posRealCharacter)
  (hF_pos : ∀ x : S, 0 < F x)

private theorem pos_inv_smul_smooth :
    ContMDiff IM IM ∞ (fun x : S ↦ (⟨F x, hF_pos x⟩ : PosRealGroup)⁻¹ • x) :=
  ContMDiffSMul.contMDiff_smul.comp (((toPosRealSmooth F hF_pos).contMDiff.inv).prodMk contMDiff_id)

omit [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ PosRealGroup S] in
include hF_hom in
private theorem pos_inv_smul_inv (s : PosRealGroup) (x : S) :
    (⟨F (s • x), hF_pos (s • x)⟩ : PosRealGroup)⁻¹ • (s • x) =
      (⟨F x, hF_pos x⟩ : PosRealGroup)⁻¹ • x := by
  have hm := hF_hom; rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hm
  rw [show (⟨F (s • x), hF_pos (s • x)⟩ : PosRealGroup) = s * ⟨F x, hF_pos x⟩ by ext; simp [hm s x],
    mul_inv_rev, mul_smul, inv_smul_smul]

/-- **Global section `σ : C → S` induced by a positive scaling function** for `PosRealGroup`
(Section 7.2.1, `\label{sigma}`). -/
def scalingGlobalSectionPos : C^∞⟮IC, C; IM, S⟯ :=
  (q.existsUnique_contMDiff_comp_proj_eq (pos_inv_smul_smooth hF_pos)
    (pos_inv_smul_inv hF_hom hF_pos)).choose

theorem scalingGlobalSectionPos_proj (x : S) :
    scalingGlobalSectionPos q hF_hom hF_pos (q.proj x) =
      (⟨F x, hF_pos x⟩ : PosRealGroup)⁻¹ • x :=
  (q.existsUnique_contMDiff_comp_proj_eq (pos_inv_smul_smooth hF_pos)
    (pos_inv_smul_inv hF_hom hF_pos)).choose_spec.1 x

@[simp] theorem proj_scalingGlobalSectionPos (y : C) :
    q.proj (scalingGlobalSectionPos q hF_hom hF_pos y) = y := by
  obtain ⟨x, rfl⟩ := q.surjective_proj y; rw [scalingGlobalSectionPos_proj, q.proj_smul]

@[simp] theorem apply_scalingGlobalSectionPos (y : C) :
    F (scalingGlobalSectionPos q hF_hom hF_pos y) = 1 := by
  obtain ⟨x, rfl⟩ := q.surjective_proj y
  have hm := hF_hom; rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hm
  rw [scalingGlobalSectionPos_proj, hm, posRealCharacter_eval, PosRealGroup.val_inv,
    inv_mul_cancel₀ (hF_pos x).ne']

/-- **Global principal bundle trivialization `(F, p_S) : S ≃ₘ PosRealGroup × C`** induced by a
positive scaling function `F` for `PosRealGroup` (Section 7.2.1, L2044–2050). -/
def scalingTrivializationPos : S ≃ₘ⟮IM, 𝓘(ℝ, ℝ).prod IC⟯ (PosRealGroup × C) where
  toFun x := (⟨F x, hF_pos x⟩, q.proj x)
  invFun p := p.1 • scalingGlobalSectionPos q hF_hom hF_pos p.2
  left_inv x := by dsimp only; rw [scalingGlobalSectionPos_proj, smul_inv_smul]
  right_inv p := by
    rcases p with ⟨s, y⟩; have hm := hF_hom
    rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hm
    dsimp only; ext
    · simp [hm]
    · rw [q.proj_smul, proj_scalingGlobalSectionPos]
  contMDiff_toFun := (toPosRealSmooth F hF_pos).contMDiff.prodMk q.contMDiff_proj
  contMDiff_invFun := ContMDiffSMul.contMDiff_smul.comp
    (contMDiff_fst.prodMk ((scalingGlobalSectionPos q hF_hom hF_pos).contMDiff.comp contMDiff_snd))

@[simp] theorem scalingTrivializationPos_apply (x : S) :
    scalingTrivializationPos q hF_hom hF_pos x = (⟨F x, hF_pos x⟩, q.proj x) := by rfl

@[simp] theorem scalingTrivializationPos_symm_apply (p : PosRealGroup × C) :
    (scalingTrivializationPos q hF_hom hF_pos).symm p =
      p.1 • scalingGlobalSectionPos q hF_hom hF_pos p.2 := by rfl

theorem scalingTrivializationPos_symm_proj (s : PosRealGroup) (x : S) :
    (scalingTrivializationPos q hF_hom hF_pos).symm (s, q.proj x) =
      (s * (⟨F x, hF_pos x⟩ : PosRealGroup)⁻¹) • x := by
  rw [scalingTrivializationPos_symm_apply, scalingGlobalSectionPos_proj, mul_smul]

theorem scalingGlobalSectionPos_eq_symm_one (y : C) :
    scalingGlobalSectionPos q hF_hom hF_pos y =
      (scalingTrivializationPos q hF_hom hF_pos).symm (1, y) := by
  rw [scalingTrivializationPos_symm_apply, one_smul]

end PosRealTrivialization

/-- **Converse for trivial `PosRealGroup`-bundles** (Section 7.2.1, L2057–2058). -/
theorem isScalingFunction_fst_pos [MulAction PosRealGroup (PosRealGroup × C)]
    {q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup (𝓘(ℝ, ℝ).prod IC) (PosRealGroup × C) IC C}
    (hsmul : ∀ (s : PosRealGroup) (p : PosRealGroup × C), s • p = (s * p.1, p.2)) :
    IsScalingFunction q posRealCharacter
      (show C^∞⟮𝓘(ℝ, ℝ).prod IC, PosRealGroup × C; ℝ⟯ from
        ⟨fun p : PosRealGroup × C ↦ p.1.val, PosRealGroup.contMDiff_val.comp contMDiff_fst⟩) := by
  refine ⟨?_, fun p ↦ p.1.pos.ne'⟩
  rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]; intro s p
  change (s • p).1.val = posRealCharacter.eval s * p.1.val
  rw [hsmul, posRealCharacter_eval, PosRealGroup.val_mul]

end SmoothGroupDiffeo

section GeneratorAndFlatConnection

private lemma mvfderiv_openEmbedding_one {G : Type*} [TopologicalSpace G] [One G]
    (e : G → ℝ) (he : Topology.IsOpenEmbedding e) [ChartedSpace ℝ G]
    (hchart : chartAt ℝ (1 : G) = he.toOpenPartialHomeomorph e)
    (he1 : e 1 = 1) (he_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e 1)
    (hrange : ∀ r : ℝ, 0 < r → r ∈ range e) (ξ : TangentSpace 𝓘(ℝ, ℝ) (1 : G)) :
    mvfderiv 𝓘(ℝ, ℝ) e 1 ξ = (ξ : ℝ) := by
  have hwr : ∀ r : ℝ, 0 < r → writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (1 : G) e r = r := fun r hr ↦ by
    change e ((chartAt ℝ (1 : G)).symm r) = r
    rw [hchart]; exact he.toOpenPartialHomeomorph_right_inv e (hrange r hr)
  have hwritten : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (1 : G) e =ᶠ[𝓝 (1 : ℝ)] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds zero_lt_one] with r hr
    exact hwr r hr
  have hfd : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (1 : G) e)
      (ContinuousLinearMap.id ℝ ℝ) (range 𝓘(ℝ, ℝ)) ((extChartAt 𝓘(ℝ, ℝ) (1 : G)) 1) := by
    rw [show (extChartAt 𝓘(ℝ, ℝ) (1 : G)) 1 = (1 : ℝ) by
      change (chartAt ℝ (1 : G)) 1 = 1; rw [hchart]; exact he1]
    exact (hasFDerivWithinAt_id (1 : ℝ) _).congr_of_eventuallyEq
      (hwritten.filter_mono nhdsWithin_le_nhds) (hwr 1 zero_lt_one)
  rw [mvfderiv_apply_eq_mfderiv_apply, he_diff.mfderiv,
    hfd.fderivWithin (by simp [uniqueDiffWithinAt_univ])]; rfl

/-- Derivative of `unitsRealCharacter.eval` at `1 : ℝˣ` identifies `GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ`
with `ℝ`. -/
theorem mvfderiv_unitsRealCharacter_one (ξ : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    mvfderiv 𝓘(ℝ, ℝ) unitsRealCharacter.eval 1 ξ = (ξ : ℝ) := by
  rw [show unitsRealCharacter.eval = (Units.val : ℝˣ → ℝ) from
    funext fun s ↦ unitsRealCharacter_eval s]
  exact mvfderiv_openEmbedding_one Units.val Units.isOpenEmbedding_val rfl rfl
    ((Units.contMDiff_val (𝕜 := ℝ) (R := ℝ) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
    (fun r hr ↦ ⟨Units.mk0 r hr.ne', rfl⟩) ξ

/-- Derivative of `posRealCharacter.eval` at `1 : PosRealGroup` identifies
`GroupLieAlgebra 𝓘(ℝ, ℝ) PosRealGroup` with `ℝ`. -/
theorem mvfderiv_posRealCharacter_one (ξ : GroupLieAlgebra 𝓘(ℝ, ℝ) PosRealGroup) :
    mvfderiv 𝓘(ℝ, ℝ) posRealCharacter.eval 1 ξ = (ξ : ℝ) := by
  rw [show posRealCharacter.eval = PosRealGroup.val from funext fun s ↦ posRealCharacter_eval s]
  exact mvfderiv_openEmbedding_one PosRealGroup.val PosRealGroup.isOpenEmbedding_val rfl rfl
    (PosRealGroup.contMDiff_val.contMDiffAt.mdifferentiableAt (by simp))
    (fun r hr ↦ ⟨⟨r, hr⟩, rfl⟩) ξ

/-- For any commutative Lie group `G`, the adjoint action `Ad_g : 𝔤 →L[ℝ] 𝔤` is the identity. -/
theorem adjointContinuousLinearMap_eq_id_of_commGroup
    {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [CommGroup G]
    [LieGroup IG ∞ G] (g : G) (ξ : GroupLieAlgebra IG G) :
    Lie.adjointContinuousLinearMap (I := IG) g ξ = ξ := by
  have : LieGroup IG 1 G := LieGroup.of_le (m := 1) (n := ∞) (by simp)
  rw [Lie.adjointContinuousLinearMap_apply,
    mfderiv_congr (funext fun h ↦ by simp [mul_comm g h] :
      (Lie.conjDiffeomorph (I := IG) (n := 1) g : G → G) = id), mfderiv_id]; rfl

section FlatConnectionGeneral

variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp] [Group S_grp]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  [MulAction S_grp S] [ContMDiffSMul IS IM ∞ S_grp S]

/-- **Infinitesimal generator identity** `dF_x(Δ(x)) = (dχ_1 ξ) * F(x)` (Section 7.2.1, L2065). -/
theorem mvfderiv_homogeneous_fundamental_apply (χ : SmoothRealCharacter IS S_grp)
    {F : C^∞⟮IM, S; ℝ⟯}
    (hF : F ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) χ)
    (ξ : GroupLieAlgebra IS S_grp) (x : S) :
    mvfderiv IM F x (fundamentalVectorField IM ξ x) = mvfderiv IS χ.eval 1 ξ * F x := by
  have hm := hF; rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hm
  have hchain := mvfderiv_comp_apply (1 : S_grp) (F.contMDiff.mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := IS) (I' := IM) (n := ∞) x).mdifferentiableAt
      (by simp)) ξ
  have hlhs : mvfderiv IS ((F : S → ℝ) ∘ fun s : S_grp ↦ s • x) 1 ξ =
      mvfderiv IM F x (fundamentalVectorField IM ξ x) := by
    rw [fundamentalVectorField_apply]
    exact Eq.ndrec (motive := fun y ↦ mvfderiv IS ((F : S → ℝ) ∘ fun s : S_grp ↦ s • x) 1 ξ =
        mvfderiv IM F y (mfderiv IS IM (fun s : S_grp ↦ s • x) 1 ξ)) hchain (one_smul S_grp x)
  rw [← hlhs, show (F : S → ℝ) ∘ (fun s : S_grp ↦ s • x) = (χ.eval * fun _ : S_grp ↦ F x) from
    funext fun s ↦ hm s x]
  have happ := congrArg (fun L : TangentSpace IS (1 : S_grp) →L[ℝ] ℝ ↦ L ξ)
    (mvfderiv_mul (I := IS) (f := χ.eval) (g := fun _ : S_grp ↦ F x) (x := (1 : S_grp))
      ((χ.contMDiff_val.congr fun s ↦ χ.eval_def s).mdifferentiableAt (by simp))
      mdifferentiableAt_const)
  simp only [mvfderiv_const, smul_zero, zero_add, smul_apply, smul_eq_mul] at happ
  rw [happ, mul_comm]

/-- **Tangent space splitting `T_x S = ℝ Δ(x) ⊕ ker(dF_x)`** induced by a scaling function `F`
(Section 7.2.1, L2068). -/
theorem isCompl_span_fundamental_ker_mvfderiv
    {q : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {χ : SmoothRealCharacter IS S_grp} {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q χ F)
    {ξ : GroupLieAlgebra IS S_grp} (hξ : mvfderiv IS χ.eval 1 ξ = 1) (x : S) :
    IsCompl (Submodule.span ℝ {fundamentalVectorField IM ξ x})
      (LinearMap.ker (mvfderiv IM F x).toLinearMap) := by
  have hdF : mvfderiv IM F x (fundamentalVectorField IM ξ x) = F x := by
    rw [mvfderiv_homogeneous_fundamental_apply χ hF.homogeneous_mem ξ x, hξ, one_mul]
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; rintro v ⟨hv_span, hv_ker⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (by exact hv_span)
    change mvfderiv IM F x (c • fundamentalVectorField IM ξ x) = 0 at hv_ker
    rw [map_smul, hdF, smul_eq_mul] at hv_ker
    rw [(mul_eq_zero.mp hv_ker).resolve_right (hF.apply_ne_zero x), zero_smul]
    exact Submodule.zero_mem _
  · rw [eq_top_iff]; intro v _
    let c : ℝ := (F x)⁻¹ * mvfderiv IM F x v
    have hmem2 : v - c • fundamentalVectorField IM ξ x ∈
        LinearMap.ker (mvfderiv IM F x).toLinearMap := by
      rw [LinearMap.mem_ker]; change mvfderiv IM F x (v - c • fundamentalVectorField IM ξ x) = 0
      rw [map_sub, map_smul, hdF, smul_eq_mul]; dsimp only [c]
      field_simp [hF.apply_ne_zero x]; ring
    rw [(add_sub_cancel (c • fundamentalVectorField IM ξ x) v).symm]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) hmem2

end FlatConnectionGeneral

section FlatConnectionsConcrete

variable {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]

private lemma connForm_smul_of_hom {S_grp : Type*} [TopologicalSpace S_grp]
    [ChartedSpace ℝ S_grp] [CommGroup S_grp] [MulAction S_grp S]
    [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ S_grp S]
    (F : C^∞⟮IM, S; ℝ⟯) (hF_ne : ∀ x : S, F x ≠ 0) (c : ℝ) (hc_ne : c ≠ 0)
    (s : S_grp) (hFs : ∀ y : S, F (s • y) = c * F y) (x : S) (v : TangentSpace IM x) :
    (F (s • x))⁻¹ * mvfderiv IM F (s • x) (mfderiv IM IM (fun y : S ↦ s • y) x v) =
      (F x)⁻¹ * mvfderiv IM F x v := by
  have hchain := mvfderiv_comp_apply x (F.contMDiff.mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) (I' := IM) (n := ∞)
      s).contMDiffAt.mdifferentiableAt (by simp)) v
  rw [← hchain, show (F : S → ℝ) ∘ (fun y : S ↦ s • y) = (c • (F : S → ℝ)) from
      funext fun y ↦ hFs y,
    mvfderiv_const_smul_field, hFs, smul_apply, smul_eq_mul, mul_inv_rev]
  field_simp [hc_ne, hF_ne x]

/-- **Flat principal connection `A_x(v) = (F x)⁻¹ * dF_x(v)`** on an `ℝˣ`-scaling bundle
(Section 7.2.1, repairing `\label{ad}` and proving `\label{ka}`). -/
def flatScalingConnectionUnits [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S]
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q unitsRealCharacter F) :
    PrincipalConnection q where
  connForm x := (F x)⁻¹ • mvfderiv IM F x
  connForm_fundamental x ξ := by
    change (F x)⁻¹ * mvfderiv IM F x (fundamentalVectorField IM ξ x) = ξ
    rw [mvfderiv_homogeneous_fundamental_apply unitsRealCharacter hF.homogeneous_mem ξ x,
      mvfderiv_unitsRealCharacter_one]
    field_simp [hF.apply_ne_zero x]; exact mul_comm _ _
  connForm_smul s x v := by
    rw [adjointContinuousLinearMap_eq_id_of_commGroup]
    exact connForm_smul_of_hom F hF.apply_ne_zero (s : ℝ) (Units.ne_zero s) s
      (fun y ↦ by rw [hF.apply_smul, unitsRealCharacter_eval]) x v

theorem flatScalingConnectionUnits_connForm [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S]
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q unitsRealCharacter F) (x : S) :
    (flatScalingConnectionUnits q hF).connForm x = (F x)⁻¹ • mvfderiv IM F x := by rfl

@[simp] theorem flatScalingConnectionUnits_connForm_apply [MulAction ℝˣ S]
    [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S]
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q unitsRealCharacter F)
    (x : S) (v : TangentSpace IM x) :
    ((flatScalingConnectionUnits q hF).connForm x v : ℝ) = (F x)⁻¹ * mvfderiv IM F x v := by rfl

/-- Kernel characterization `\label{ka}`: `ker(A_x) = ker(dF_x)`. -/
theorem ker_flatScalingConnectionUnits [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S]
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q unitsRealCharacter F) (x : S) :
    LinearMap.ker ((flatScalingConnectionUnits q hF).connForm x).toLinearMap =
      LinearMap.ker (mvfderiv IM F x).toLinearMap := by
  ext v; rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change (F x)⁻¹ * mvfderiv IM F x v = 0 ↔ mvfderiv IM F x v = 0
  rw [mul_eq_zero, inv_eq_zero, or_iff_right (hF.apply_ne_zero x)]

/-- **Flat principal connection `A_x(v) = (F x)⁻¹ * dF_x(v)`** on a `PosRealGroup`-scaling bundle
(Section 7.2.1, repairing `\label{ad}` and proving `\label{ka}`). -/
def flatScalingConnectionPos [MulAction PosRealGroup S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ PosRealGroup S]
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup IM S IC C)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q posRealCharacter F) :
    PrincipalConnection q where
  connForm x := (F x)⁻¹ • mvfderiv IM F x
  connForm_fundamental x ξ := by
    change (F x)⁻¹ * mvfderiv IM F x (fundamentalVectorField IM ξ x) = ξ
    rw [mvfderiv_homogeneous_fundamental_apply posRealCharacter hF.homogeneous_mem ξ x,
      mvfderiv_posRealCharacter_one]
    field_simp [hF.apply_ne_zero x]; exact mul_comm _ _
  connForm_smul s x v := by
    rw [adjointContinuousLinearMap_eq_id_of_commGroup]
    exact connForm_smul_of_hom F hF.apply_ne_zero s.val s.pos.ne' s
      (fun y ↦ by rw [hF.apply_smul, posRealCharacter_eval]) x v

theorem flatScalingConnectionPos_connForm [MulAction PosRealGroup S]
    [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ PosRealGroup S]
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup IM S IC C)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q posRealCharacter F) (x : S) :
    (flatScalingConnectionPos q hF).connForm x = (F x)⁻¹ • mvfderiv IM F x := by rfl

@[simp] theorem flatScalingConnectionPos_connForm_apply [MulAction PosRealGroup S]
    [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ PosRealGroup S]
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup IM S IC C)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q posRealCharacter F)
    (x : S) (v : TangentSpace IM x) :
    ((flatScalingConnectionPos q hF).connForm x v : ℝ) = (F x)⁻¹ * mvfderiv IM F x v := by rfl

theorem ker_flatScalingConnectionPos [MulAction PosRealGroup S]
    [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ PosRealGroup S]
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup IM S IC C)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q posRealCharacter F) (x : S) :
    LinearMap.ker ((flatScalingConnectionPos q hF).connForm x).toLinearMap =
      LinearMap.ker (mvfderiv IM F x).toLinearMap := by
  ext v; rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change (F x)⁻¹ * mvfderiv IM F x v = 0 ↔ mvfderiv IM F x v = 0
  rw [mul_eq_zero, inv_eq_zero, or_iff_right (hF.apply_ne_zero x)]

end FlatConnectionsConcrete

end GeneratorAndFlatConnection

section InducedContactForm

variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp] [Group S_grp]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S] [IsManifold IM ∞ S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]

/-- Pointwise inverse `F⁻¹ : C^∞(S, ℝ)` of a nowhere-vanishing smooth function `F`. -/
def invContMDiffMap (F : C^∞⟮IM, S; ℝ⟯) (hF_ne : ∀ x : S, F x ≠ 0) : C^∞⟮IM, S; ℝ⟯ :=
  ⟨fun x ↦ (F x)⁻¹, F.contMDiff.inv₀ hF_ne⟩

omit [IsManifold IM ∞ S] in
@[simp] theorem invContMDiffMap_apply (F : C^∞⟮IM, S; ℝ⟯) (hF_ne : ∀ x : S, F x ≠ 0) (x : S) :
    invContMDiffMap F hF_ne x = (F x)⁻¹ := by rfl

/-- The **Liouville one-form** `λ = -ι_Δ sig` (Section 7.2.1, L2081). -/
def liouvilleOneForm (sig : SmoothTwoForm IM S)
    (Δ : Cₛ^∞⟮IM; EM, (TangentSpace IM : S → Type _)⟯) : SmoothForm IM S ℝ 1 :=
  -(sig.interior Δ)

private lemma coe_liouvilleOneForm (sig : SmoothTwoForm IM S)
    (Δ : Cₛ^∞⟮IM; EM, (TangentSpace IM : S → Type _)⟯) :
    (liouvilleOneForm sig Δ).1 = -RoughForm.interior Δ sig.1 := by
  funext x; ext v; change -(sig.interior Δ).1 x v = -RoughForm.interior Δ sig.1 x v
  rw [SmoothForm.interior_apply, RoughForm.interior_apply]

@[simp] theorem liouvilleOneForm_apply (sig : SmoothTwoForm IM S)
    (Δ : Cₛ^∞⟮IM; EM, (TangentSpace IM : S → Type _)⟯) (x : S) (v : TangentSpace IM x) :
    (liouvilleOneForm sig Δ).1 x ![v] = -sig.1 x ![Δ x, v] := by
  change -(sig.interior Δ).1 x ![v] = _; rw [SmoothForm.interior_apply]

/-- The **induced contact one-form** `η = σ^* λ` on `C = S / S_grp` (Section 7.2.1, L2080). -/
def inducedContactForm (σ : C^∞⟮IC, C; IM, S⟯) (sig : SmoothTwoForm IM S)
    (Δ : Cₛ^∞⟮IM; EM, (TangentSpace IM : S → Type _)⟯) : SmoothForm IC C ℝ 1 :=
  SmoothForm.mpullback σ σ.contMDiff (liouvilleOneForm sig Δ)

private lemma sig_swap (sig : SmoothTwoForm IM S) (z : S) (u v : TangentSpace IM z) :
    sig.1 z ![u, v] = -sig.1 z ![v, u] := by
  have h := (sig.1 z).map_swap ![v, u] (by decide : (0 : Fin 2) ≠ 1)
  rw [show (![v, u] ∘ Equiv.swap (0 : Fin 2) (1 : Fin 2)) = ![u, v] by
    ext i; fin_cases i <;> rfl] at h; exact h

private lemma pullback_smul_apply {φ : S → C} (hφ : ContMDiff IM IC ∞ φ)
    (η : SmoothForm IC C ℝ 1) (f : C^∞⟮IM, S; ℝ⟯) (α : SmoothForm IM S ℝ 1)
    (heq : SmoothForm.mpullback φ hφ η = f • α) (x : S) (v : TangentSpace IM x) :
    η.1 (φ x) ![mfderiv IM IC φ x v] = f x * α.1 x ![v] := by
  have hp : (SmoothForm.mpullback φ hφ η).1 x ![v] = (f • α).1 x ![v] := by rw [heq]
  rw [SmoothForm.mpullback_apply, SmoothForm.coe_smul_contMDiffMap,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    show (fun i : Fin 1 ↦ mfderiv IM IC φ x (![v] i)) = ![mfderiv IM IC φ x v] by
      ext i; fin_cases i; rfl] at hp
  exact hp

private lemma exists_smul_eq_of_ker_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ₁ φ₂ : E →L[ℝ] ℝ) (hle : ∀ w : E, φ₁ w = 0 → φ₂ w = 0) : ∃ c : ℝ, φ₂ = c • φ₁ := by
  by_cases h1 : ∀ w, φ₁ w = 0
  · refine ⟨0, ContinuousLinearMap.ext fun w ↦ ?_⟩; simp [hle w (h1 w)]
  · push Not at h1; obtain ⟨w₀, hw₀⟩ := h1
    refine ⟨φ₂ w₀ / φ₁ w₀, ContinuousLinearMap.ext fun w ↦ ?_⟩
    have h2 := hle (w - (φ₁ w / φ₁ w₀) • w₀) (by
      rw [map_sub, map_smul, smul_eq_mul]; field_simp [hw₀]; ring)
    rw [map_sub, map_smul, smul_eq_mul] at h2
    rw [smul_apply, smul_eq_mul]; field_simp [hw₀] at h2 ⊢; linarith

section InducedContactFormMain

variable [MulAction S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]
  (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C) (χ : SmoothRealCharacter IS S_grp)
  (sig : SmoothTwoForm IM S) (hsig : sig.IsSymplectic)
  (hsig_scale : ∀ s : S_grp,
    SmoothForm.mpullback (fun x : S ↦ s • x) (contMDiff_const_smul s) sig = χ.eval s • sig)
  (F : C^∞⟮IM, S; ℝ⟯) (hF_hom : ∀ (s : S_grp) (x : S), F (s • x) = χ.eval s * F x)
  (hF_ne : ∀ x : S, F x ≠ 0) (σ : C^∞⟮IC, C; IM, S⟯) (hσ_proj : ∀ y : C, q_S.proj (σ y) = y)
  (hF_σ : ∀ y : C, F (σ y) = 1)
  (hσ_comp : ∀ x : S, ∃ s_x : S_grp, χ.eval s_x = (F x)⁻¹ ∧ σ (q_S.proj x) = s_x • x)
  (Δ : Cₛ^∞⟮IM; EM, (TangentSpace IM : S → Type _)⟯) (hLiouville : IsLiouvilleVectorField sig.1 Δ)
  (hΔ_inv : ∀ (s : S_grp) (x : S), mfderiv IM IM (fun y : S ↦ s • y) x (Δ x) = Δ (s • x))
  (hΔ_span : ∀ (y : S) (v : TangentSpace IM y),
    mfderiv IM IC q_S.proj y v = 0 → ∃ c : ℝ, v = c • Δ y)
  (hdF_Δ : ∀ x : S, mvfderiv IM F x (Δ x) = F x)

include hsig_scale hF_ne hσ_comp hΔ_inv hΔ_span in
private theorem mpullback_proj_inducedContactForm_aux :
    SmoothForm.mpullback q_S.proj q_S.contMDiff_proj (inducedContactForm σ sig Δ) =
      invContMDiffMap F hF_ne • liouvilleOneForm sig Δ := by
  apply Subtype.ext; funext x; ext v
  rw [show v = ![v 0] by ext i; fin_cases i; rfl, SmoothForm.mpullback_apply, inducedContactForm,
    SmoothForm.mpullback_apply, SmoothForm.coe_smul_contMDiffMap,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, invContMDiffMap_apply,
    show (fun i : Fin 1 ↦ mfderiv IC IM σ (q_S.proj x) (mfderiv IM IC q_S.proj x (![v 0] i))) =
      ![mfderiv IC IM σ (q_S.proj x) (mfderiv IM IC q_S.proj x (v 0))] by ext i; fin_cases i; rfl]
  obtain ⟨s_x, hs_val, hs_eq⟩ := hσ_comp x
  have hcomp_d := mfderiv_comp_apply x (σ.contMDiff.mdifferentiableAt (by simp))
    (q_S.contMDiff_proj.mdifferentiableAt (by simp)) (v 0)
  let w₁ : TangentSpace IM (s_x • x) :=
    Eq.ndrec (motive := fun y ↦ TangentSpace IM y) (mfderiv IM IM (σ ∘ q_S.proj) x (v 0)) hs_eq
  let w₂ : TangentSpace IM (s_x • x) := mfderiv IM IM (fun y : S ↦ s_x • y) x (v 0)
  have hproj_w : mfderiv IM IC q_S.proj (s_x • x) (w₁ - w₂) = 0 := by
    have hd1 : (mfderiv IM IC q_S.proj (s_x • x) w₁ : EC) =
        (mfderiv IM IC q_S.proj x (v 0) : EC) := by
      have hc := mfderiv_comp_apply x (q_S.contMDiff_proj.mdifferentiableAt (by simp))
        ((σ.contMDiff.comp q_S.contMDiff_proj).mdifferentiableAt (by simp)) (v 0)
      rw [show q_S.proj ∘ (σ ∘ q_S.proj) = q_S.proj from funext fun y ↦ by
        obtain ⟨s_y, -, hy⟩ := hσ_comp y; simp only [Function.comp_apply, hy, q_S.proj_smul]] at hc
      have hgen : ∀ {y : S} (hy : (σ ∘ q_S.proj) x = y) (u : TangentSpace IM ((σ ∘ q_S.proj) x)),
          (mfderiv IM IC q_S.proj y (hy ▸ u) : EC) =
            (mfderiv IM IC q_S.proj ((σ ∘ q_S.proj) x) u : EC) := by rintro y rfl u; rfl
      exact (hgen hs_eq _).trans (congrArg (fun t ↦ (t : EC)) hc.symm)
    have hd2 : (mfderiv IM IC q_S.proj (s_x • x) w₂ : EC) =
        (mfderiv IM IC q_S.proj x (v 0) : EC) := by
      have hc := mfderiv_comp_apply x (q_S.contMDiff_proj.mdifferentiableAt (by simp))
        ((contMDiff_const_smul (I := IM) (n := ∞) s_x).mdifferentiableAt (by simp)) (v 0)
      rw [show q_S.proj ∘ (fun y : S ↦ s_x • y) = q_S.proj from funext fun y ↦ q_S.proj_smul s_x y]
        at hc
      exact congrArg (fun t ↦ (t : EC)) hc.symm
    rw [map_sub, show mfderiv IM IC q_S.proj (s_x • x) w₁ = mfderiv IM IC q_S.proj (s_x • x) w₂
      from hd1.trans hd2.symm, sub_self]
  obtain ⟨c, hc_eq⟩ := hΔ_span (s_x • x) (w₁ - w₂) hproj_w
  have hlhs_eq : (liouvilleOneForm sig Δ).1 (σ (q_S.proj x))
      ![mfderiv IC IM σ (q_S.proj x) (mfderiv IM IC q_S.proj x (v 0))] =
      (liouvilleOneForm sig Δ).1 (s_x • x) ![w₁] := by
    rw [← hcomp_d]
    have hgen : ∀ {y : S} (hy : σ (q_S.proj x) = y) (u : TangentSpace IM (σ (q_S.proj x))),
        (liouvilleOneForm sig Δ).1 (σ (q_S.proj x)) ![u] =
          (liouvilleOneForm sig Δ).1 y ![hy ▸ u] := by rintro y rfl u; rfl
    exact hgen hs_eq _
  rw [hlhs_eq, eq_add_of_sub_eq hc_eq, liouvilleOneForm_apply]
  have hadd2 : sig.1 (s_x • x) ![Δ (s_x • x), c • Δ (s_x • x) + w₂] =
      sig.1 (s_x • x) ![Δ (s_x • x), w₂] := by
    rw [show ![Δ (s_x • x), c • Δ (s_x • x) + w₂] =
        Function.update ![Δ (s_x • x), w₂] 1 (c • Δ (s_x • x) + w₂) by ext i; fin_cases i <;> rfl,
      (sig.1 (s_x • x)).map_update_add, (sig.1 (s_x • x)).map_update_smul, smul_eq_mul,
      show Function.update ![Δ (s_x • x), w₂] 1 (Δ (s_x • x)) = ![Δ (s_x • x), Δ (s_x • x)] by
        ext i; fin_cases i <;> rfl,
      show Function.update ![Δ (s_x • x), w₂] 1 w₂ = ![Δ (s_x • x), w₂] by
        ext i; fin_cases i <;> rfl,
      (sig.1 (s_x • x)).map_eq_zero_of_eq ![Δ (s_x • x), Δ (s_x • x)] (i := 0) (j := 1)
        rfl (by decide), mul_zero, zero_add]
  rw [hadd2]
  have hpull := congrArg (fun η : RoughForm IM S ℝ 1 ↦ η x ![v 0])
    (mpullback_neg_interior_eq_smul sig (contMDiff_const_smul s_x) (hsig_scale s_x) (hΔ_inv s_x))
  rw [TauCeti.mpullback_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, hs_val, show (fun i : Fin 1 ↦ mfderiv IM IM (fun y : S ↦ s_x • y) x (![v 0] i)) =
      ![w₂] by ext i; fin_cases i; rfl] at hpull
  simpa [liouvilleOneForm, SmoothForm.interior_apply] using hpull

include hsig_scale hF_ne hσ_comp hΔ_inv hΔ_span in
private lemma inducedContactForm_at_unit {z : S} (hFz : F z = 1) (v : TangentSpace IM z) :
    (inducedContactForm σ sig Δ).1 (q_S.proj z) ![mfderiv IM IC q_S.proj z v] =
      (liouvilleOneForm sig Δ).1 z ![v] := by
  simpa [hFz] using pullback_smul_apply q_S.contMDiff_proj (inducedContactForm σ sig Δ)
    (invContMDiffMap F hF_ne) (liouvilleOneForm sig Δ)
    (mpullback_proj_inducedContactForm_aux q_S χ sig hsig_scale F hF_ne σ hσ_comp Δ
      hΔ_inv hΔ_span)
    z v

omit [IsManifold IM ∞ S] [IsManifold IC ∞ C] [ContMDiffConstSMul IM ∞ S_grp S] in
include hσ_proj in
private lemma proj_comp_section_deriv {y : C} (u : TangentSpace IC y) :
    mfderiv IM IC q_S.proj (σ y) (mfderiv IC IM σ y u) = u := by
  have hc := mfderiv_comp_apply y (q_S.contMDiff_proj.mdifferentiableAt (by simp))
    (σ.contMDiff.mdifferentiableAt (by simp)) u
  rw [show q_S.proj ∘ σ = id from funext hσ_proj, mfderiv_id, ContinuousLinearMap.id_apply] at hc
  exact hc.symm

omit [IsManifold IM ∞ S] [IsManifold IC ∞ C] [ContMDiffConstSMul IM ∞ S_grp S] in
include hσ_proj in
private lemma surjective_mfderiv_proj_at_section (y : C) :
    Surjective (mfderiv IM IC q_S.proj (σ y)) := fun u ↦
  ⟨mfderiv IC IM σ y (hσ_proj y ▸ u), by
    have h := proj_comp_section_deriv q_S σ hσ_proj (hσ_proj y ▸ u)
    have h1 : ∀ {c : C} (hc : q_S.proj (σ y) = c) (a : TangentSpace IC (q_S.proj (σ y))),
        (a : EC) = ((hc ▸ a : TangentSpace IC c) : EC) := by rintro c rfl a; rfl
    exact (congrArg (fun t ↦ (t : EC)) h).trans (h1 (hσ_proj y) u).symm⟩

include hsig_scale hF_ne hσ_proj hσ_comp hΔ_inv hΔ_span in
private theorem projectedKerDistribution_eq_kerDistribution_inducedContactForm_aux (c : C) :
    projectedKerDistribution q_S (liouvilleOneForm sig Δ).1 c =
      (inducedContactForm σ sig Δ).kerDistribution c := by
  let lam : RoughForm IM S ℝ 1 := (liouvilleOneForm sig Δ).1
  have hlam : ∀ s : S_grp, TauCeti.mpullback IM IM (fun y : S ↦ s • y) lam = χ.eval s • lam :=
    fun s ↦ by
      dsimp only [lam]; rw [coe_liouvilleOneForm]
      exact mpullback_neg_interior_eq_smul sig (contMDiff_const_smul s) (hsig_scale s) (hΔ_inv s)
  have hpsl := mpullback_proj_inducedContactForm_aux q_S χ sig hsig_scale F hF_ne σ hσ_comp Δ
    hΔ_inv hΔ_span
  have hcomb : projectedKerDistribution q_S lam (q_S.proj (σ c)) =
      (inducedContactForm σ sig Δ).kerDistribution (q_S.proj (σ c)) := by
    rw [projectedKerDistribution_proj_eq q_S χ lam hlam (σ c)]
    ext u; rw [Submodule.mem_map, SmoothForm.mem_kerDistribution]; constructor
    · rintro ⟨v, hv, rfl⟩
      have hp := pullback_smul_apply q_S.contMDiff_proj (inducedContactForm σ sig Δ) _ _ hpsl
        (σ c) v
      rw [RoughForm.mem_ker.mp hv, mul_zero] at hp; exact hp
    · intro hu
      obtain ⟨w, hw⟩ := surjective_mfderiv_proj_at_section q_S σ hσ_proj c u
      refine ⟨w, RoughForm.mem_ker.mpr ?_, hw⟩
      have hp := pullback_smul_apply q_S.contMDiff_proj (inducedContactForm σ sig Δ) _ _ hpsl
        (σ c) w
      rw [hw, hu] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_left (inv_ne_zero (hF_ne (σ c)))
  have hgen : ∀ {y : C} (hy : q_S.proj (σ c) = y),
      (projectedKerDistribution q_S lam (q_S.proj (σ c)) : Submodule ℝ EC) =
        ((inducedContactForm σ sig Δ).kerDistribution (q_S.proj (σ c)) : Submodule ℝ EC) →
      (projectedKerDistribution q_S lam y : Submodule ℝ EC) =
        ((inducedContactForm σ sig Δ).kerDistribution y : Submodule ℝ EC) := by
    rintro y rfl h; exact h
  exact hgen (hσ_proj c) hcomb

omit [ContMDiffConstSMul IM ∞ S_grp S] in
private lemma mextDeriv_inducedContactForm_at_unit
    (hpsl : SmoothForm.mpullback q_S.proj q_S.contMDiff_proj (inducedContactForm σ sig Δ) =
      invContMDiffMap F hF_ne • liouvilleOneForm sig Δ)
    (hsig_cl : sig.IsClosed) (hLiouv : IsLiouvilleVectorField sig.1 Δ)
    {z : S} (hFz : F z = 1) (v w : TangentSpace IM z) :
    mextDeriv (inducedContactForm σ sig Δ).1 (q_S.proj z)
        ![mfderiv IM IC q_S.proj z v, mfderiv IM IC q_S.proj z w] =
      -sig.1 z ![v, w] - mvfderiv IM F z v * (liouvilleOneForm sig Δ).1 z ![w] +
        mvfderiv IM F z w * (liouvilleOneForm sig Δ).1 z ![v] := by
  let finv := invContMDiffMap F hF_ne
  have hd_eq : mextDeriv (TauCeti.mpullback IM IC q_S.proj (inducedContactForm σ sig Δ).1) z
      ![v, w] = mextDeriv (inducedContactForm σ sig Δ).1 (q_S.proj z)
        ![mfderiv IM IC q_S.proj z v, mfderiv IM IC q_S.proj z w] := by
    rw [← mpullback_mextDeriv_at (q_S.contMDiff_proj.of_le (by simp) z)
      ((inducedContactForm σ sig Δ).contMDiff.of_le (by simp) (q_S.proj z)),
      TauCeti.mpullback_apply, show (fun i : Fin 2 ↦ mfderiv IM IC q_S.proj z (![v, w] i)) =
        ![mfderiv IM IC q_S.proj z v, mfderiv IM IC q_S.proj z w] by ext i; fin_cases i <;> rfl]
  have hdinv_eq : ∀ u : TangentSpace IM z, mvfderiv IM finv z u = -mvfderiv IM F z u := fun u ↦ by
    have hm := DFunLike.congr_fun (mvfderiv_mul (I := IM) (f := (F : S → ℝ))
      (g := (finv : S → ℝ)) (x := z)
      (F.contMDiff.mdifferentiableAt (by simp)) (finv.contMDiff.mdifferentiableAt (by simp))) u
    rw [show (F : S → ℝ) * (finv : S → ℝ) = fun _ ↦ (1 : ℝ) from
        funext fun y ↦ mul_inv_cancel₀ (hF_ne y),
      mvfderiv_const, zero_apply, add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      hFz, one_mul, show (finv : S → ℝ) z = 1 by simp [finv, hFz], one_mul] at hm; linarith
  have hleib := mextDeriv_fun_smul_apply
    (finv.contMDiff.mdifferentiableAt (by simp)) ((liouvilleOneForm sig Δ).mdifferentiableAt z) v w
  have hdsig : mextDeriv (liouvilleOneForm sig Δ).1 z ![v, w] = -sig.1 z ![v, w] := by
    have hsig_eq := symplecticForm_eq_neg_mextDeriv_neg_interior sig hsig_cl
      Δ.mdifferentiable hLiouv
    rw [coe_liouvilleOneForm]
    have heval : -sig.1 z ![v, w] = -(-mextDeriv (-RoughForm.interior Δ sig.1)) z ![v, w] := by
      rw [← hsig_eq]
    simpa only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, neg_neg] using heval.symm
  rw [← SmoothForm.coe_mpullback q_S.proj q_S.contMDiff_proj, hpsl,
    SmoothForm.coe_smul_contMDiffMap, hleib, hdinv_eq v, hdinv_eq w,
    show (finv : S → ℝ) z = 1 by simp [finv, hFz], one_mul, hdsig] at hd_eq
  rw [← hd_eq]; ring

include hsig hsig_scale hF_ne hσ_proj hF_σ hσ_comp hLiouville hΔ_inv hΔ_span hdF_Δ in
private theorem isContactForm_inducedContactForm_aux [FiniteDimensional ℝ EM] :
    (inducedContactForm σ sig Δ).IsContactForm := by
  have hpsl := mpullback_proj_inducedContactForm_aux q_S χ sig hsig_scale F hF_ne σ hσ_comp Δ
    hΔ_inv hΔ_span
  rw [SmoothForm.isContactForm_iff]; intro y
  let x : S := σ y; have hxy : q_S.proj x = y := hσ_proj y; have hFx : F x = 1 := hF_σ y
  have hΔ_ne : Δ x ≠ 0 := fun h0 ↦ by
    have h1 := hdF_Δ x; rw [h0, map_zero, hFx] at h1; exact zero_ne_one h1
  have hflat_inj : Injective (sig.flat x) := (hsig.isNondegenerate.isInvertible_flat x).injective
  have hat_y : ∀ w : TangentSpace IM x,
      (inducedContactForm σ sig Δ).1 y ![hxy ▸ mfderiv IM IC q_S.proj x w] =
        (liouvilleOneForm sig Δ).1 x ![w] := fun w ↦ by
    have hp := inducedContactForm_at_unit q_S χ sig hsig_scale F hF_ne σ hσ_comp Δ hΔ_inv hΔ_span
      hFx w
    have hgen : ∀ {c : C} (hc : q_S.proj x = c),
        (inducedContactForm σ sig Δ).1 c ![hc ▸ mfderiv IM IC q_S.proj x w] =
          (liouvilleOneForm sig Δ).1 x ![w] := by rintro c rfl; exact hp
    exact hgen hxy
  constructor
  · obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero (fun h0 ↦
      hΔ_ne (hflat_inj (h0.trans (map_zero _).symm)) : sig.flat x (Δ x) ≠ 0)
    refine ⟨hxy ▸ mfderiv IM IC q_S.proj x v, ?_⟩
    rw [hat_y v, liouvilleOneForm_apply, neg_ne_zero]
    rw [SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply] at hv; exact hv
  · intro u hu0 hu_orth
    let v : TangentSpace IM x := mfderiv IC IM σ y u
    have huv : (mfderiv IM IC q_S.proj x v : EC) = (u : EC) :=
      congrArg (fun t ↦ (t : EC)) (proj_comp_section_deriv q_S σ hσ_proj u)
    have huv' : (hxy ▸ mfderiv IM IC q_S.proj x v : TangentSpace IC y) = u := by
      have : ∀ {c : C} (hc : q_S.proj x = c) (a : TangentSpace IC (q_S.proj x))
          (b : TangentSpace IC c), (a : EC) = (b : EC) → (hc ▸ a : TangentSpace IC c) = b := by
        rintro c rfl a b hab; exact hab
      exact this hxy _ _ huv
    have hdFv : mvfderiv IM F x v = 0 := by
      have hc := mvfderiv_comp_apply y (F.contMDiff.mdifferentiableAt (by simp))
        (σ.contMDiff.mdifferentiableAt (by simp)) u
      rw [show (F : S → ℝ) ∘ σ = fun _ : C ↦ (1 : ℝ) from funext hF_σ, mvfderiv_const,
        zero_apply] at hc; exact hc.symm
    have hlam_v : (liouvilleOneForm sig Δ).1 x ![v] = 0 := by
      have hp := hat_y v; rw [huv', hu0] at hp; exact hp.symm
    have hsig_vw : ∀ w : EM, (sig.flat x (Δ x)) (w : TangentSpace IM x) = 0 →
        (sig.flat x v) (w : TangentSpace IM x) = 0 := by
      intro w hw_lam; let w' : TangentSpace IM x := w
      have hw1 : sig.1 x ![Δ x, w'] = 0 := by
        rw [← SmoothBundleForm.eval₂_apply, ← SmoothTwoForm.flat_apply]; exact hw_lam
      have hu'_ker : (inducedContactForm σ sig Δ).1 y ![hxy ▸ mfderiv IM IC q_S.proj x w'] = 0 := by
        rw [hat_y w', liouvilleOneForm_apply, hw1, neg_zero]
      have hd := mextDeriv_inducedContactForm_at_unit q_S sig F hF_ne σ Δ hpsl
        hsig.isClosed hLiouville hFx v w'
      rw [hdFv, zero_mul, sub_zero, hlam_v, mul_zero, add_zero] at hd
      have hd0 : mextDeriv (inducedContactForm σ sig Δ).1 (q_S.proj x)
          ![mfderiv IM IC q_S.proj x v, mfderiv IM IC q_S.proj x w'] = 0 := by
        have hu := hu_orth (hxy ▸ mfderiv IM IC q_S.proj x w') hu'_ker; rw [← huv'] at hu
        have hgen : ∀ {c : C} (hc : q_S.proj x = c),
            mextDeriv (inducedContactForm σ sig Δ).1 c
              ![hc ▸ mfderiv IM IC q_S.proj x v, hc ▸ mfderiv IM IC q_S.proj x w'] = 0 →
            mextDeriv (inducedContactForm σ sig Δ).1 (q_S.proj x)
              ![mfderiv IM IC q_S.proj x v, mfderiv IM IC q_S.proj x w'] = 0 := by
          rintro c rfl h; exact h
        exact hgen hxy hu
      rw [hd0] at hd
      change (sig.flat x v) w' = 0
      rw [SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply]; exact neg_eq_zero.mp hd.symm
    obtain ⟨c, hc⟩ := exists_smul_eq_of_ker_le (E := EM) (sig.flat x (Δ x)) (sig.flat x v) hsig_vw
    have hv_eq : v = c • Δ x := hflat_inj (hc.trans (map_smul _ c _).symm)
    have hc0 : c = 0 := by
      have h0 := hdFv; rw [hv_eq, map_smul, hdF_Δ x, hFx, smul_eq_mul, mul_one] at h0; exact h0
    have hu_em : (u : EC) = 0 := by rw [← huv, hv_eq, hc0, zero_smul, map_zero]; rfl
    exact hu_em

omit [IsManifold IC ∞ C] in
include hsig hsig_scale hσ_comp in
private lemma mfderiv_proj_hamiltonian_at_section [FiniteDimensional ℝ EM]
    {G : C^∞⟮IM, S; ℝ⟯} (hG_hom : ∀ (s : S_grp) (x : S), G (s • x) = χ.eval s * G x) (z : S) :
    (mfderiv IM IC q_S.proj z (sig.hamiltonianVectorField G z) : EC) =
      (mfderiv IM IC q_S.proj (σ (q_S.proj z)) (sig.hamiltonianVectorField G (σ (q_S.proj z))) :
        EC) := by
  obtain ⟨s_z, -, hs_eq⟩ := hσ_comp z
  have hXG_smul := mfderiv_smul_hamiltonianVectorField_comp sig hsig.isNondegenerate s_z
    (χ.eval s_z) (hsig_scale s_z) G z
  rw [show G.comp (smulMap s_z) = χ.eval s_z • G from
      ContMDiffMap.ext fun w ↦ by simp [smulMap_apply, hG_hom],
    show ⇑(χ.eval s_z • G) = χ.eval s_z • (G : S → ℝ) from rfl,
    SmoothTwoForm.hamiltonianVectorField_const_smul, map_smul] at hXG_smul
  have hXG_eq := smul_right_injective _ (χ.eval_ne_zero s_z) hXG_smul
  have hc := mfderiv_comp_apply z (q_S.contMDiff_proj.mdifferentiableAt (by simp))
    ((contMDiff_const_smul (I := IM) (n := ∞) s_z).mdifferentiableAt (by simp))
    (sig.hamiltonianVectorField G z)
  rw [show q_S.proj ∘ (fun w : S ↦ s_z • w) = q_S.proj from funext fun w ↦ q_S.proj_smul s_z w]
    at hc
  have h1 : (mfderiv IM IC q_S.proj z (sig.hamiltonianVectorField G z) : EC) =
      (mfderiv IM IC q_S.proj (s_z • z) (sig.hamiltonianVectorField G (s_z • z)) : EC) := by
    rw [← hXG_eq]; exact congrArg (fun t ↦ (t : EC)) hc
  rw [h1, ← hs_eq]

omit [IsManifold IC ∞ C] [ContMDiffConstSMul IM ∞ S_grp S] in
include hsig in
private lemma mvfderiv_hamiltonian_self_zero [FiniteDimensional ℝ EM] (G : C^∞⟮IM, S; ℝ⟯) (z : S) :
    mvfderiv IM G z (sig.hamiltonianVectorField G z) = 0 := by
  rw [← hsig.isNondegenerate.eval₂_hamiltonianVectorField, SmoothBundleForm.eval₂_apply]
  exact (sig.1 z).map_eq_zero_of_eq ![sig.hamiltonianVectorField G z,
    sig.hamiltonianVectorField G z] (i := 0) (j := 1) rfl (by decide)

include hsig hsig_scale hF_hom hF_ne hσ_proj hF_σ hσ_comp hLiouville hΔ_inv hΔ_span hdF_Δ in
private theorem mfderiv_proj_scalingFunction_eq_reebVectorField_aux [FiniteDimensional ℝ EM]
    [FiniteDimensional ℝ EC] (x : S) :
    mfderiv IM IC q_S.proj x (sig.hamiltonianVectorField F x) =
      (inducedContactForm σ sig Δ).reebVectorField (q_S.proj x) := by
  have hη := isContactForm_inducedContactForm_aux q_S χ sig hsig hsig_scale F hF_ne σ hσ_proj
    hF_σ hσ_comp Δ hLiouville hΔ_inv hΔ_span hdF_Δ
  have hpsl := mpullback_proj_inducedContactForm_aux q_S χ sig hsig_scale F hF_ne σ hσ_comp Δ
    hΔ_inv hΔ_span
  have hnd := hsig.isNondegenerate
  let z : S := σ (q_S.proj x); have hzy := hσ_proj (q_S.proj x); have hFz := hF_σ (q_S.proj x)
  have hsec_eq : mfderiv IM IC q_S.proj z (sig.hamiltonianVectorField F z) =
      (inducedContactForm σ sig Δ).reebVectorField (q_S.proj z) := by
    rw [hη.eq_reebVectorField_iff]
    have hlam_XF : (liouvilleOneForm sig Δ).1 z ![sig.hamiltonianVectorField F z] = 1 := by
      rw [liouvilleOneForm_apply, sig_swap, neg_neg, ← SmoothBundleForm.eval₂_apply,
        hnd.eval₂_hamiltonianVectorField, hdF_Δ z, hFz]
    refine ⟨by rw [inducedContactForm_at_unit q_S χ sig hsig_scale F hF_ne σ hσ_comp Δ hΔ_inv
        hΔ_span hFz, hlam_XF], fun u ↦ ?_⟩
    obtain ⟨w, rfl⟩ := surjective_mfderiv_proj_at_section q_S σ hσ_proj (q_S.proj x) u
    rw [mextDeriv_inducedContactForm_at_unit q_S sig F hF_ne σ Δ hpsl hsig.isClosed hLiouville hFz,
      mvfderiv_hamiltonian_self_zero sig hsig F z, zero_mul, sub_zero,
      ← SmoothBundleForm.eval₂_apply, hnd.eval₂_hamiltonianVectorField, hlam_XF, mul_one]; ring
  have h1 := mfderiv_proj_hamiltonian_at_section q_S χ sig hsig hsig_scale F σ hσ_comp hF_hom x
  have h2 : (mfderiv IM IC q_S.proj z (sig.hamiltonianVectorField F z) : EC) =
      ((inducedContactForm σ sig Δ).reebVectorField (q_S.proj x) : EC) := by
    rw [← hzy]; exact congrArg (fun t ↦ (t : EC)) hsec_eq
  exact h1.trans h2

include hsig hsig_scale hF_hom hF_ne hσ_proj hF_σ hσ_comp hLiouville hΔ_inv hΔ_span hdF_Δ in
private theorem mfderiv_proj_hamiltonianVectorField_eq_contactHamiltonian_aux
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EC]
    {H : C^∞⟮IM, S; ℝ⟯} (hH_hom : ∀ (s : S_grp) (x : S), H (s • x) = χ.eval s * H x)
    (hdH_Δ : ∀ x : S, mvfderiv IM H x (Δ x) = H x) (x : S) :
    mfderiv IM IC q_S.proj x (sig.hamiltonianVectorField H x) =
      (inducedContactForm σ sig Δ).contactHamiltonianVectorField (H.comp σ) (q_S.proj x) := by
  have hη := isContactForm_inducedContactForm_aux q_S χ sig hsig hsig_scale F hF_ne σ hσ_proj
    hF_σ hσ_comp Δ hLiouville hΔ_inv hΔ_span hdF_Δ
  have hpsl := mpullback_proj_inducedContactForm_aux q_S χ sig hsig_scale F hF_ne σ hσ_comp Δ
    hΔ_inv hΔ_span
  have hnd := hsig.isNondegenerate
  let Y : (y : C) → TangentSpace IC y :=
    fun y ↦ hσ_proj y ▸ mfderiv IM IC q_S.proj (σ y) (sig.hamiltonianVectorField H (σ y))
  have hspec : (inducedContactForm σ sig Δ).IsContactHamiltonianVectorField (H.comp σ) Y := by
    rw [SmoothForm.isContactHamiltonianVectorField_iff]
    intro y; let z : S := σ y; have hzy : q_S.proj z = y := hσ_proj y; have hFz := hF_σ y
    have hH_eq : (H : S → ℝ) = (F : S → ℝ) * ((H.comp σ : C → ℝ) ∘ q_S.proj) := funext fun w ↦ by
      obtain ⟨s_w, hs_val, hs_eq⟩ := hσ_comp w
      simp only [Pi.mul_apply, Function.comp_apply, ContMDiffMap.comp_apply, hs_eq, hH_hom, hs_val]
      field_simp [hF_ne w]
    have hmul_at : ∀ v : TangentSpace IM z, mvfderiv IM H z v =
        mvfderiv IM F z v * (H.comp σ) (q_S.proj z) +
          F z * mvfderiv IC (H.comp σ) (q_S.proj z) (mfderiv IM IC q_S.proj z v) := fun v ↦ by
      have hm := DFunLike.congr_fun (mvfderiv_mul (I := IM) (f := (F : S → ℝ))
        (g := (H.comp σ : C → ℝ) ∘ q_S.proj) (x := z) (F.contMDiff.mdifferentiableAt (by simp))
        (((H.comp σ).contMDiff.comp q_S.contMDiff_proj).mdifferentiableAt (by simp))) v
      rw [← hH_eq] at hm
      rw [hm, add_apply, smul_apply, smul_apply, mvfderiv_comp_apply z
        ((H.comp σ).contMDiff.mdifferentiableAt (by simp))
        (q_S.contMDiff_proj.mdifferentiableAt (by simp)) v]
      simp only [Function.comp_apply, smul_eq_mul]; ring
    have hat_y : ∀ w : TangentSpace IM z,
        (inducedContactForm σ sig Δ).1 y ![hzy ▸ mfderiv IM IC q_S.proj z w] =
          (liouvilleOneForm sig Δ).1 z ![w] := fun w ↦ by
      have hgen : ∀ {c : C} (hc : q_S.proj z = c),
          (inducedContactForm σ sig Δ).1 c ![hc ▸ mfderiv IM IC q_S.proj z w] =
            (liouvilleOneForm sig Δ).1 z ![w] := by
        rintro c rfl
        exact inducedContactForm_at_unit q_S χ sig hsig_scale F hF_ne σ hσ_comp Δ hΔ_inv hΔ_span
          hFz w
      exact hgen hzy
    have hlam_XH :
        (liouvilleOneForm sig Δ).1 z ![sig.hamiltonianVectorField H z] = (H.comp σ) y := by
      rw [liouvilleOneForm_apply, sig_swap, neg_neg, ← SmoothBundleForm.eval₂_apply,
        hnd.eval₂_hamiltonianVectorField, hdH_Δ z, hH_eq, Pi.mul_apply,
        Function.comp_apply, hFz, one_mul, hzy]
    refine ⟨(hat_y (sig.hamiltonianVectorField H z)).trans hlam_XH, fun u ↦ ?_⟩
    obtain ⟨w, hw⟩ := surjective_mfderiv_proj_at_section q_S σ hσ_proj y (hzy.symm ▸ u)
    have hu_eq : u = hzy ▸ mfderiv IM IC q_S.proj z w := by
      rw [hw]; have : ∀ {a b : C} (hab : a = b) (t : TangentSpace IC b),
        t = (hab ▸ (hab.symm ▸ t : TangentSpace IC a) : TangentSpace IC b) := by
          rintro a _ rfl t; rfl
      exact this hzy u
    have hd := mextDeriv_inducedContactForm_at_unit q_S sig F hF_ne σ Δ hpsl
      hsig.isClosed hLiouville hFz (sig.hamiltonianVectorField H z) w
    have hXF_proj := mfderiv_proj_scalingFunction_eq_reebVectorField_aux q_S χ sig hsig hsig_scale
      F hF_hom hF_ne σ hσ_proj hF_σ hσ_comp Δ hLiouville hΔ_inv hΔ_span hdF_Δ z
    have hdF_XH : mvfderiv IM F z (sig.hamiltonianVectorField H z) =
        -mvfderiv IC (H.comp σ) (q_S.proj z)
          ((inducedContactForm σ sig Δ).reebVectorField (q_S.proj z)) := by
      rw [← hnd.eval₂_hamiltonianVectorField, SmoothBundleForm.eval₂_apply, sig_swap,
        ← SmoothBundleForm.eval₂_apply, hnd.eval₂_hamiltonianVectorField, hmul_at,
        mvfderiv_hamiltonian_self_zero sig hsig F z, zero_mul, zero_add, hFz, one_mul, hXF_proj]
    rw [← SmoothBundleForm.eval₂_apply, hnd.eval₂_hamiltonianVectorField, hdF_XH, hmul_at w,
      (inducedContactForm_at_unit q_S χ sig hsig_scale F hF_ne σ hσ_comp Δ hΔ_inv hΔ_span
        hFz w).symm, hlam_XH, hFz, one_mul] at hd
    have hd_y : mextDeriv (inducedContactForm σ sig Δ).1 (q_S.proj z)
        ![mfderiv IM IC q_S.proj z (sig.hamiltonianVectorField H z),
          mfderiv IM IC q_S.proj z w] =
        mvfderiv IC (H.comp σ) (q_S.proj z)
            ((inducedContactForm σ sig Δ).reebVectorField (q_S.proj z)) *
          (inducedContactForm σ sig Δ).1 (q_S.proj z) ![mfderiv IM IC q_S.proj z w] -
        mvfderiv IC (H.comp σ) (q_S.proj z) (mfderiv IM IC q_S.proj z w) := by rw [hd, hzy]; ring
    rw [hu_eq]
    have hgen : ∀ {c : C} (hc : q_S.proj z = c),
        mextDeriv (inducedContactForm σ sig Δ).1 c
          ![hc ▸ mfderiv IM IC q_S.proj z (sig.hamiltonianVectorField H z),
            hc ▸ mfderiv IM IC q_S.proj z w] =
        mvfderiv IC (H.comp σ) c ((inducedContactForm σ sig Δ).reebVectorField c) *
          (inducedContactForm σ sig Δ).1 c ![hc ▸ mfderiv IM IC q_S.proj z w] -
        mvfderiv IC (H.comp σ) c (hc ▸ mfderiv IM IC q_S.proj z w) := by rintro c rfl; exact hd_y
    exact hgen hzy
  have hY_eq := congrFun (hη.isContactHamiltonianVectorField_iff_eq.mp hspec) (q_S.proj x)
  have h1 := mfderiv_proj_hamiltonian_at_section q_S χ sig hsig hsig_scale F σ hσ_comp hH_hom x
  have h2 : (Y (q_S.proj x) : EC) = (mfderiv IM IC q_S.proj (σ (q_S.proj x))
      (sig.hamiltonianVectorField H (σ (q_S.proj x))) : EC) := by
    have : ∀ {c : C} (hc : q_S.proj (σ (q_S.proj x)) = c)
        (a : TangentSpace IC (q_S.proj (σ (q_S.proj x)))), ((hc ▸ a : TangentSpace IC c) : EC) =
          (a : EC) := by rintro c rfl a; rfl
    exact this (hσ_proj (q_S.proj x)) _
  exact (h1.trans h2.symm).trans (congrArg (fun t ↦ (t : EC)) hY_eq)

include hsig hsig_scale hF_hom hF_ne hσ_proj hF_σ hσ_comp hLiouville hΔ_inv hΔ_span hdF_Δ in
private theorem inducedContactForm_jacobiBracket_comp_proj_aux [FiniteDimensional ℝ EM]
    [FiniteDimensional ℝ EC] [T2Space S]
    (hΔ_ker : ∀ y : S, mfderiv IM IC q_S.proj y (Δ y) = 0)
    (h₁ h₂ : C^∞⟮IC, C; ℝ⟯) (x : S) :
    (inducedContactForm σ sig Δ).jacobiBracket h₁ h₂ (q_S.proj x) =
      -(F x)⁻¹ * (SmoothTwoForm.symplecticPoissonBracket sig hsig.isNondegenerate
          (F * h₁.comp q_S.projMap) (F * h₂.comp q_S.projMap) x) := by
  have hη := isContactForm_inducedContactForm_aux q_S χ sig hsig hsig_scale F hF_ne σ hσ_proj
    hF_σ hσ_comp Δ hLiouville hΔ_inv hΔ_span hdF_Δ
  have hnd := hsig.isNondegenerate
  let lift : C^∞⟮IC, C; ℝ⟯ → C^∞⟮IM, S; ℝ⟯ := fun h ↦ F * h.comp q_S.projMap
  have hlift_coe : ∀ h : C^∞⟮IC, C; ℝ⟯, (lift h : S → ℝ) = (F : S → ℝ) * ((h : C → ℝ) ∘ q_S.proj) :=
    fun h ↦ funext fun y ↦ by simp [lift]
  have hlift_hom : ∀ (h : C^∞⟮IC, C; ℝ⟯) (s : S_grp) (y : S),
      lift h (s • y) = χ.eval s * lift h y := fun h s y ↦ by
    simp only [lift, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply,
      SmoothPrincipalQuotient.projMap_apply, hF_hom, q_S.proj_smul]; ring
  have hlift_σ : ∀ h : C^∞⟮IC, C; ℝ⟯, (lift h).comp σ = h := fun h ↦ by
    ext y; simp [lift, hF_σ y, hσ_proj y]
  have hlift_Δ : ∀ (h : C^∞⟮IC, C; ℝ⟯) (y : S), mvfderiv IM (lift h) y (Δ y) = lift h y :=
    fun h y ↦ by
      have hm := DFunLike.congr_fun (mvfderiv_mul (I := IM) (f := (F : S → ℝ))
        (g := (h : C → ℝ) ∘ q_S.proj) (x := y) (F.contMDiff.mdifferentiableAt (by simp))
        ((h.contMDiff.comp q_S.contMDiff_proj).mdifferentiableAt (by simp))) (Δ y)
      rw [hlift_coe h, hm, add_apply, smul_apply, smul_apply, mvfderiv_comp_apply y
        (h.contMDiff.mdifferentiableAt (by simp))
        (q_S.contMDiff_proj.mdifferentiableAt (by simp)) (Δ y), hdF_Δ y, hΔ_ker y, map_zero]
      simp only [Function.comp_apply, smul_eq_mul, mul_zero, zero_add]
      change h (q_S.proj y) * F y = F y * h (q_S.proj y); ring
  let z : S := σ (q_S.proj x); have hzy := hσ_proj (q_S.proj x); have hFz := hF_σ (q_S.proj x)
  have hXH2 := mfderiv_proj_hamiltonianVectorField_eq_contactHamiltonian_aux q_S χ sig hsig
    hsig_scale F hF_hom hF_ne σ hσ_proj hF_σ hσ_comp Δ hLiouville hΔ_inv hΔ_span hdF_Δ
    (hlift_hom h₂) (hlift_Δ h₂) z
  rw [hlift_σ h₂] at hXH2
  have hXF := mfderiv_proj_scalingFunction_eq_reebVectorField_aux q_S χ sig hsig hsig_scale
    F hF_hom hF_ne σ hσ_proj hF_σ hσ_comp Δ hLiouville hΔ_inv hΔ_span hdF_Δ z
  have hz_eq : SmoothTwoForm.symplecticPoissonBracket sig hnd (lift h₁) (lift h₂) z =
      -(inducedContactForm σ sig Δ).jacobiBracket h₁ h₂ (q_S.proj z) := by
    rw [SmoothTwoForm.symplecticPoissonBracket_apply, hnd.poissonBracket_eq_mvfderiv,
      hη.jacobiBracket_eq_neg_mvfderiv]
    have hmul : ∀ (h : C^∞⟮IC, C; ℝ⟯) (v : TangentSpace IM z), mvfderiv IM (lift h) z v =
        mvfderiv IM F z v * h (q_S.proj z) +
          mvfderiv IC h (q_S.proj z) (mfderiv IM IC q_S.proj z v) := fun h v ↦ by
      have hm := DFunLike.congr_fun (mvfderiv_mul (I := IM) (f := (F : S → ℝ))
        (g := (h : C → ℝ) ∘ q_S.proj) (x := z) (F.contMDiff.mdifferentiableAt (by simp))
        ((h.contMDiff.comp q_S.contMDiff_proj).mdifferentiableAt (by simp))) v
      rw [hlift_coe h, hm, add_apply, smul_apply, smul_apply, mvfderiv_comp_apply z
        (h.contMDiff.mdifferentiableAt (by simp))
        (q_S.contMDiff_proj.mdifferentiableAt (by simp)) v]
      simp only [Function.comp_apply, smul_eq_mul, z, hFz, one_mul]; ring
    have hdF_XH2 : mvfderiv IM F z (sig.hamiltonianVectorField (lift h₂) z) =
        -mvfderiv IM (lift h₂) z (sig.hamiltonianVectorField F z) := by
      rw [← hnd.eval₂_hamiltonianVectorField, SmoothBundleForm.eval₂_apply, sig_swap,
        ← SmoothBundleForm.eval₂_apply, hnd.eval₂_hamiltonianVectorField]
    rw [hmul h₁, hXH2, hdF_XH2, hmul h₂, mvfderiv_hamiltonian_self_zero sig hsig F z, zero_mul,
      zero_add, hXF]; ring
  obtain ⟨s_x, hs_val, hs_eq⟩ := hσ_comp x
  have hHom := (mpullback_symplectic_eq_smul_iff_isHomogeneousPoissonBracket
    χ sig hsig).mp hsig_scale
  have hbr := congrArg (fun f : C^∞⟮IM, S; ℝ⟯ ↦ f x)
    (hHom.bracket_comp_smulMap s_x (lift h₁) (lift h₂))
  rw [show (lift h₁).comp (smulMap s_x) = χ.eval s_x • lift h₁ from
      ContMDiffMap.ext fun y ↦ by simp [smulMap_apply, hlift_hom],
    show (lift h₂).comp (smulMap s_x) = χ.eval s_x • lift h₂ from
      ContMDiffMap.ext fun y ↦ by simp [smulMap_apply, hlift_hom],
    map_smul, map_smul, LinearMap.smul_apply] at hbr
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply,
    smulMap_apply, ← hs_eq, hs_val] at hbr
  have hbr' := mul_left_cancel₀ (inv_ne_zero (hF_ne x)) hbr
  change (F x)⁻¹ * SmoothTwoForm.symplecticPoissonBracket sig hnd (lift h₁) (lift h₂) x =
    SmoothTwoForm.symplecticPoissonBracket sig hnd (lift h₁) (lift h₂) z at hbr'
  rw [hz_eq, hzy] at hbr'; exact (neg_eq_iff_eq_neg.mp hbr'.symm).trans (by ring)

end InducedContactFormMain

section InducedContactFormUnits

variable [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S]

/-- The **induced contact one-form** `η = σ^* λ` on `C = S / ℝˣ` determined by a scaling
function `F` (`σ = scalingGlobalSectionUnits q_S hF`,
`Δ = scalingGenerator IM unitsLieOne`). -/
abbrev inducedContactFormUnits
    (q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q_S unitsRealCharacter F)
    (sig : SmoothTwoForm IM S) : SmoothForm IC C ℝ 1 :=
  inducedContactForm (scalingGlobalSectionUnits q_S hF) sig (scalingGenerator IM unitsLieOne)

omit [IsManifold IC ∞ C] in
private lemma scalingGenerator_units_coe :
    ((scalingGenerator IM unitsLieOne : Cₛ^∞⟮IM; EM, (TangentSpace IM : S → Type _)⟯) :
      (x : S) → TangentSpace IM x) = fundamentalVectorField IM unitsLieOne :=
  funext fun x ↦ scalingGenerator_apply unitsLieOne x

omit [IsManifold IM ∞ S] [IsManifold IC ∞ C] in
private lemma units_hσ_comp
    (q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
    {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q_S unitsRealCharacter F) (x : S) :
    ∃ s_x : ℝˣ, unitsRealCharacter.eval s_x = (F x)⁻¹ ∧
      scalingGlobalSectionUnits q_S hF (q_S.proj x) = s_x • x :=
  ⟨(Units.mk0 (F x) (hF.apply_ne_zero x))⁻¹, by simp, scalingGlobalSectionUnits_proj q_S hF x⟩

omit [IsManifold IC ∞ C] in
private lemma units_hΔ_inv [ContMDiffConstSMul IM ∞ ℝˣ S] (s : ℝˣ) (x : S) :
    mfderiv IM IM (fun y : S ↦ s • y) x (scalingGenerator IM unitsLieOne x) =
      scalingGenerator IM unitsLieOne (s • x) := by
  simp only [scalingGenerator_apply]; exact mfderiv_smul_fundamental_eq (IM := IM) s unitsLieOne x

omit [IsManifold IC ∞ C] in
private lemma units_hΔ_span (q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
    (y : S) (v : TangentSpace IM y) (hv : mfderiv IM IC q_S.proj y v = 0) :
    ∃ c : ℝ, v = c • scalingGenerator IM unitsLieOne y := by
  simp only [scalingGenerator_apply]
  exact ker_mfderiv_proj_span_fundamental q_S (ξ := unitsLieOne) (one_ne_zero : (1 : ℝ) ≠ 0) y hv

omit [IsManifold IC ∞ C] in
private lemma units_hd_hom {G : C^∞⟮IM, S; ℝ⟯}
    (hG : G ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) unitsRealCharacter)
    (x : S) : mvfderiv IM G x (scalingGenerator IM unitsLieOne x) = G x := by
  simp only [scalingGenerator_apply]
  exact mvfderiv_homogeneous_fundamental_one_units hG x

variable [ContMDiffConstSMul IM ∞ ℝˣ S]
  (q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C)
  (sig : SmoothTwoForm IM S)
  (hsig_scale : ∀ s : ℝˣ,
    SmoothForm.mpullback (fun x : S ↦ s • x) (contMDiff_const_smul s) sig =
      unitsRealCharacter.eval s • sig)
  {F : C^∞⟮IM, S; ℝ⟯} (hF : IsScalingFunction q_S unitsRealCharacter F)

include hsig_scale in
/-- **Pullback identity `p_S^* η = F⁻¹ • λ`** (Section 7.2.1, `\label{psl}`). -/
theorem mpullback_proj_inducedContactForm :
    SmoothForm.mpullback q_S.proj q_S.contMDiff_proj (inducedContactFormUnits q_S hF sig) =
      invContMDiffMap F hF.apply_ne_zero •
        liouvilleOneForm sig (scalingGenerator IM unitsLieOne) :=
  mpullback_proj_inducedContactForm_aux q_S unitsRealCharacter sig hsig_scale F hF.apply_ne_zero
    (scalingGlobalSectionUnits q_S hF) (units_hσ_comp q_S hF) (scalingGenerator IM unitsLieOne)
    (units_hΔ_inv (IM := IM)) (units_hΔ_span q_S)

include hsig_scale in
/-- **Kernel distribution equality `𝒟 = ⟨η⟩^o`** (Section 7.2.1, L2093): the projected kernel
distribution `projectedKerDistribution q_S λ` coincides with `η.kerDistribution`. -/
theorem projectedKerDistribution_eq_kerDistribution_inducedContactForm (c : C) :
    projectedKerDistribution q_S (liouvilleOneForm sig (scalingGenerator IM unitsLieOne)).1 c =
      (inducedContactFormUnits q_S hF sig).kerDistribution c :=
  projectedKerDistribution_eq_kerDistribution_inducedContactForm_aux q_S unitsRealCharacter sig
    hsig_scale F hF.apply_ne_zero (scalingGlobalSectionUnits q_S hF)
    (proj_scalingGlobalSectionUnits q_S hF) (units_hσ_comp q_S hF)
    (scalingGenerator IM unitsLieOne) (units_hΔ_inv (IM := IM)) (units_hΔ_span q_S) c

include hsig_scale in
/-- **Contactness of `η = σ^* λ`** (Section 7.2.1, L2093): `inducedContactFormUnits q_S hF sig`
is a contact 1-form on `C`. -/
theorem isContactForm_inducedContactForm [IM.Boundaryless] [FiniteDimensional ℝ EM]
    (hsig : sig.IsSymplectic) :
    (inducedContactFormUnits q_S hF sig).IsContactForm :=
  isContactForm_inducedContactForm_aux q_S unitsRealCharacter sig hsig hsig_scale F
    hF.apply_ne_zero (scalingGlobalSectionUnits q_S hF) (proj_scalingGlobalSectionUnits q_S hF)
    (apply_scalingGlobalSectionUnits q_S hF) (units_hσ_comp q_S hF)
    (scalingGenerator IM unitsLieOne)
    ((scalingGenerator_units_coe (IM := IM) (S := S)).symm ▸
      isLiouvilleVectorField_units sig hsig_scale)
    (units_hΔ_inv (IM := IM)) (units_hΔ_span q_S) (units_hd_hom hF.homogeneous_mem)

include hsig_scale in
/-- **Reeb projection** (Section 7.2.1, Remark `\label{pxxp}`):
for `η = σ^* λ`, `d p_S(X_F^sig x) = ℛ_η (p_S x)`. -/
theorem mfderiv_proj_scalingFunction_eq_reebVectorField [IM.Boundaryless]
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EC] (hsig : sig.IsSymplectic) (x : S) :
    mfderiv IM IC q_S.proj x (sig.hamiltonianVectorField F x) =
      (inducedContactFormUnits q_S hF sig).reebVectorField (q_S.proj x) :=
  mfderiv_proj_scalingFunction_eq_reebVectorField_aux q_S unitsRealCharacter sig hsig hsig_scale F
    hF.apply_smul hF.apply_ne_zero (scalingGlobalSectionUnits q_S hF)
    (proj_scalingGlobalSectionUnits q_S hF) (apply_scalingGlobalSectionUnits q_S hF)
    (units_hσ_comp q_S hF) (scalingGenerator IM unitsLieOne)
    ((scalingGenerator_units_coe (IM := IM) (S := S)).symm ▸
      isLiouvilleVectorField_units sig hsig_scale)
    (units_hΔ_inv (IM := IM)) (units_hΔ_span q_S) (units_hd_hom hF.homogeneous_mem) x

include hsig_scale in
/-- **Projection of `X_H^sig` onto the contact Hamiltonian vector field `X_{h_H}^η`**
(Section 7.2.1, L2135): `d p_S(X_H^sig x) = η.contactHamiltonianVectorField (H.comp σ) (p_S x)`. -/
theorem mfderiv_proj_hamiltonianVectorField_eq_contactHamiltonian [IM.Boundaryless]
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EC] (hsig : sig.IsSymplectic)
    {H : C^∞⟮IM, S; ℝ⟯}
    (hH_hom : H ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S)
      unitsRealCharacter) (x : S) :
    mfderiv IM IC q_S.proj x (sig.hamiltonianVectorField H x) =
      (inducedContactFormUnits q_S hF sig).contactHamiltonianVectorField
        (H.comp (scalingGlobalSectionUnits q_S hF)) (q_S.proj x) :=
  mfderiv_proj_hamiltonianVectorField_eq_contactHamiltonian_aux q_S unitsRealCharacter sig hsig
    hsig_scale F hF.apply_smul hF.apply_ne_zero (scalingGlobalSectionUnits q_S hF)
    (proj_scalingGlobalSectionUnits q_S hF) (apply_scalingGlobalSectionUnits q_S hF)
    (units_hσ_comp q_S hF) (scalingGenerator IM unitsLieOne)
    ((scalingGenerator_units_coe (IM := IM) (S := S)).symm ▸
      isLiouvilleVectorField_units sig hsig_scale)
    (units_hΔ_inv (IM := IM)) (units_hΔ_span q_S) (units_hd_hom hF.homogeneous_mem)
    ((SmoothPrincipalQuotient.mem_homogeneousFunctions _ _).mp hH_hom) (units_hd_hom hH_hom) x

include hsig_scale in
/-- **Contact Jacobi bracket relation** (Section 7.2.1, eq. `\label{braH}`):
`η.jacobiBracket h₁ h₂ (p_S x) = -(F x)⁻¹ * {F (h₁ ∘ p_S), F (h₂ ∘ p_S)}_sig x`. -/
theorem inducedContactForm_jacobiBracket_comp_proj [IM.Boundaryless]
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EC] [T2Space S] (hsig : sig.IsSymplectic)
    (h₁ h₂ : C^∞⟮IC, C; ℝ⟯) (x : S) :
    (inducedContactFormUnits q_S hF sig).jacobiBracket h₁ h₂ (q_S.proj x) =
      -(F x)⁻¹ * (SmoothTwoForm.symplecticPoissonBracket sig hsig.isNondegenerate
          (F * h₁.comp q_S.projMap) (F * h₂.comp q_S.projMap) x) :=
  inducedContactForm_jacobiBracket_comp_proj_aux q_S unitsRealCharacter sig hsig hsig_scale F
    hF.apply_smul hF.apply_ne_zero (scalingGlobalSectionUnits q_S hF)
    (proj_scalingGlobalSectionUnits q_S hF) (apply_scalingGlobalSectionUnits q_S hF)
    (units_hσ_comp q_S hF) (scalingGenerator IM unitsLieOne)
    ((scalingGenerator_units_coe (IM := IM) (S := S)).symm ▸
      isLiouvilleVectorField_units sig hsig_scale)
    (units_hΔ_inv (IM := IM)) (units_hΔ_span q_S) (units_hd_hom hF.homogeneous_mem)
    (fun y ↦ by
      simp only [scalingGenerator_apply]
      exact mfderiv_proj_fundamental_eq_zero q_S unitsLieOne y) h₁ h₂ x

end InducedContactFormUnits

end InducedContactForm

end ScalingTrivializationAndFlatConnection

end Papers.arxiv_2307_04177
