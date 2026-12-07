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

public import Papers.arxiv_2307_04177.Equivalence
public import Papers.arxiv_2307_04177.ReconstructionConnection
public import PaperLib.Geometry.Manifold.Kirillov.QuotientLine
public import PaperLib.Geometry.Manifold.Kirillov.SlitLineBundle
public import TauCeti.Geometry.Manifold.Diffeomorph.Cotangent
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Annihilator

import Papers.arxiv_2307_04177.BundleTransport
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-!
# Annihilator Line Subbundle `𝒟⁰ ⊂ T*C` and `q_S.AssociatedLine χ ≅ 𝒟⁰`

This module directly constructs the annihilator line subbundle `𝒟⁰ ⊂ T*C` of the projected contact
distribution `𝒟 = d(q_S)(ker λ)` on `C = S / S_grp` and establishes the global smooth real
line-bundle isomorphism `q_S.AssociatedLine χ ≅ 𝒟⁰` (Sections 5.2–5.3 of `arXiv:2307.04177v3`).

## Source correspondence

- `arXiv:2307.04177v3`, Section 5.2–5.3 (`main.tex:1468-1506`).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold PaperLib.Kirillov Set TauCeti
  TauCeti.CotangentBundle Topology VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 1. The annihilator line subbundle `𝒟⁰ ⊂ T*C` and `AssociatedLine ≅ 𝒟⁰` -/

section AnnihilatorLineSetup

/-- Bundled symplectic scaling-reduction data on a 1D scaling Lie group `S_grp` modeled on `ℝ`,
used to equip the annihilator line subbundle `𝒟⁰ ⊂ T*C` of `𝒟 = d(q_S)(ker λ)` with its canonical
smooth real line bundle structure. -/
structure SymplecticScalingBundleData
    {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace ℝ S_grp]
    [Group S_grp] [LieGroup 𝓘(ℝ, ℝ) ∞ S_grp]
    {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace S] [ChartedSpace HM S] [IsManifold IM ∞ S]
    {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
    [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
    [MulAction S_grp S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ S_grp S]
    [ContMDiffConstSMul IM ∞ S_grp S] where
  /-- Principal scaling quotient `qS : S → C = S / S_grp`. -/
  qS : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) S_grp IM S IC C
  /-- Scaling character `χ : S_grp →* ℝˣ`. -/
  χ : SmoothRealCharacter 𝓘(ℝ, ℝ) S_grp
  /-- Symplectic 2-form `sig` on `S`. -/
  sig : SmoothTwoForm IM S
  /-- `χ`-homogeneous Hamiltonian `H` on `S`. -/
  H : C^∞⟮IM, S; ℝ⟯
  /-- Symplectic scaling action property. -/
  hSymp : IsSymplecticScalingAction qS χ sig H
  /-- Nonzero Lie algebra generator `ξ ∈ Lie(S_grp)`. -/
  ξ : GroupLieAlgebra 𝓘(ℝ, ℝ) S_grp
  /-- Non-vanishing of `ξ`. -/
  hξ : (ξ : ℝ) ≠ 0
  /-- `S_grp`-invariance of the fundamental vector field `Δ = fundamentalVectorField IM ξ`. -/
  hΔ_scale : ∀ (s : S_grp) (x : S),
    mfderiv IM IM (fun y : S ↦ s • y) x (fundamentalVectorField IM ξ x) =
      fundamentalVectorField IM ξ (s • x)

namespace SymplecticScalingBundleData

/-- Smart constructor when `S_grp` is commutative (such as `ℝˣ` or `PosRealGroup`), filling
`hΔ_scale` automatically via `mfderiv_smul_fundamental_eq`. -/
def ofCommGroup
    {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace ℝ S_grp]
    [CommGroup S_grp] [LieGroup 𝓘(ℝ, ℝ) ∞ S_grp]
    {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace S] [ChartedSpace HM S] [IsManifold IM ∞ S]
    {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
    [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
    [MulAction S_grp S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ S_grp S]
    [ContMDiffConstSMul IM ∞ S_grp S]
    (qS : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) S_grp IM S IC C)
    (χ : SmoothRealCharacter 𝓘(ℝ, ℝ) S_grp)
    (sig : SmoothTwoForm IM S) (H : C^∞⟮IM, S; ℝ⟯)
    (hSymp : IsSymplecticScalingAction qS χ sig H)
    (ξ : GroupLieAlgebra 𝓘(ℝ, ℝ) S_grp) (hξ : (ξ : ℝ) ≠ 0) :
    SymplecticScalingBundleData (S_grp := S_grp) (IM := IM) (S := S) (IC := IC) (C := C) where
  qS := qS
  χ := χ
  sig := sig
  H := H
  hSymp := hSymp
  ξ := ξ
  hξ := hξ
  hΔ_scale := fun s x ↦ mfderiv_smul_fundamental_eq s ξ x

section GeometryAndBundle

variable {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace ℝ S_grp]
  [Group S_grp] [LieGroup 𝓘(ℝ, ℝ) ∞ S_grp]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace S] [ChartedSpace HM S] [IsManifold IM ∞ S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]
  [MulAction S_grp S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ S_grp S]
  [ContMDiffConstSMul IM ∞ S_grp S]
  (d : SymplecticScalingBundleData (S_grp := S_grp) (IM := IM) (S := S) (IC := IC) (C := C))

/-- The scaling generator vector field `Δ = ξ_S` on `S`. -/
def generator : Cₛ^∞⟮IM; EM, (TangentSpace IM : S → Type _)⟯ :=
  scalingGenerator IM d.ξ

@[simp] theorem generator_apply (x : S) :
    d.generator x = fundamentalVectorField IM d.ξ x := by
  rw [generator, scalingGenerator_apply]

/-- The Liouville one-form `λ = -ι_Δ sig` on `S`. -/
def liouvilleForm : SmoothForm IM S ℝ 1 :=
  liouvilleOneForm d.sig d.generator

/-- Smooth cotangent section corresponding to `λ`. -/
def liouvilleCovector : Cₛ^∞⟮IM; EM →L[ℝ] ℝ, (fun x : S ↦ TangentSpace IM x →L[ℝ] ℝ)⟯ :=
  SmoothForm.degreeOneEquiv d.liouvilleForm

@[simp] theorem liouvilleCovector_apply (x : S) (v : TangentSpace IM x) :
    d.liouvilleCovector x v = -d.sig.1 x ![d.generator x, v] := by
  rw [liouvilleCovector, SmoothForm.degreeOneEquiv_apply_apply_vec, liouvilleForm,
    liouvilleOneForm_apply]

theorem liouvilleForm_coe :
    d.liouvilleForm.1 = -RoughForm.interior d.generator d.sig.1 := by
  funext x
  ext v
  change (liouvilleOneForm d.sig d.generator).1 x v =
    -(RoughForm.interior d.generator d.sig.1 x v)
  rw [show v = ![v 0] by ext i; fin_cases i; rfl, liouvilleOneForm_apply,
    RoughForm.interior_apply]

theorem liouvilleForm_apply (x : S) (v : TangentSpace IM x) :
    d.liouvilleForm.1 x ![v] = -d.sig.1 x ![d.generator x, v] := by
  rw [liouvilleForm, liouvilleOneForm_apply]

/-- `S_grp`-homogeneity `φ_s^* λ = χ(s) • λ` of the Liouville one-form `λ = -ι_Δ sig`. -/
theorem mpullback_liouvilleForm_scale (s : S_grp) :
    TauCeti.mpullback IM IM (fun y : S ↦ s • y) d.liouvilleForm.1 =
      d.χ.eval s • d.liouvilleForm.1 := by
  rw [d.liouvilleForm_coe]
  exact mpullback_neg_interior_eq_smul d.sig (contMDiff_const_smul s)
    (d.hSymp.mpullback_symplectic s) fun x ↦ by
      simp only [generator_apply]
      exact d.hΔ_scale s x

/-- Evaluation identity `(φ_s^* λ)_x = χ(s) • λ_x` for `liouvilleCovector`. -/
theorem liouvilleCovector_smul_mfderiv (s : S_grp) (x : S) (v : TangentSpace IM x) :
    d.liouvilleCovector (s • x) (mfderiv IM IM (fun y : S ↦ s • y) x v) =
      d.χ.eval s * d.liouvilleCovector x v := by
  have hp := congrArg (fun η : RoughForm IM S ℝ 1 ↦ η x ![v])
    (d.mpullback_liouvilleForm_scale s)
  rw [TauCeti.mpullback_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul] at hp
  have hvec : (fun i : Fin 1 ↦ mfderiv IM IM (fun y : S ↦ s • y) x (![v] i)) =
      ![mfderiv IM IM (fun y : S ↦ s • y) x v] := by ext i; fin_cases i; rfl
  rw [hvec] at hp
  simpa only [liouvilleCovector, SmoothForm.degreeOneEquiv_apply_apply_vec] using hp

/-- The projected contact distribution `𝒟 = d(q_S)(ker λ)` on `C = S / S_grp`. -/
def contactDistribution (c : C) : Submodule ℝ (TangentSpace IC c) :=
  projectedKerDistribution d.qS d.liouvilleForm.1 c

/-- Pointwise non-vanishing of the scaling generator `Δ x ≠ 0`. -/
theorem generator_ne_zero (x : S) : d.generator x ≠ 0 := by
  let c := d.qS.proj x
  have hc : d.qS.proj x ∈ d.qS.trivOpen c := d.qS.mem_trivOpen_self c
  have hU : d.qS.proj ⁻¹' d.qS.trivOpen c ∈ 𝓝 x :=
    ((d.qS.isOpen_trivOpen c).preimage d.qS.contMDiff_proj.continuous).mem_nhds hc
  let τ : S → S_grp := d.qS.localCoord c
  have hτ_smooth : ContMDiffAt IM 𝓘(ℝ, ℝ) ∞ τ x :=
    (d.qS.contMDiffOn_localCoord c).contMDiffAt hU
  have hact_smooth : ContMDiffAt 𝓘(ℝ, ℝ) IM ∞ (fun s : S_grp ↦ s • x) (1 : S_grp) :=
    (contMDiff_smul (I := 𝓘(ℝ, ℝ)) (I' := IM) (n := ∞) (1, x)).comp
      (1 : S_grp) (contMDiffAt_id.prodMk contMDiffAt_const)
  have hcomp_eq :
      (fun s : S_grp ↦ τ (s • x)) =ᶠ[𝓝 (1 : S_grp)] (fun s : S_grp ↦ s * τ x) :=
    Filter.Eventually.of_forall fun s ↦ d.qS.localCoord_smul c s hc
  have hderiv_comp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : S_grp ↦ τ (s • x)) 1 d.ξ =
      mfderiv IM 𝓘(ℝ, ℝ) τ x (d.generator x) := by
    have hτ1 : MDifferentiableAt IM 𝓘(ℝ, ℝ) τ ((1 : S_grp) • x) := by
      simpa only [one_smul] using hτ_smooth.mdifferentiableAt (by simp)
    have hc1 := mfderiv_comp_apply (1 : S_grp) hτ1 (hact_smooth.mdifferentiableAt (by simp)) d.ξ
    have hcast : ∀ (y : S) (hy : y = x) (v : TangentSpace IM y) (w : TangentSpace IM x),
        (v : EM) = (w : EM) → (mfderiv IM 𝓘(ℝ, ℝ) τ y v : ℝ) = mfderiv IM 𝓘(ℝ, ℝ) τ x w := by
      rintro _ rfl _ _ rfl; rfl
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (τ ∘ fun s : S_grp ↦ s • x) 1 d.ξ : ℝ) =
      (mfderiv IM 𝓘(ℝ, ℝ) τ x (d.generator x) : ℝ)
    exact hc1.trans (hcast ((1 : S_grp) • x) (one_smul _ _) _ _ (by
      rw [d.generator_apply, fundamentalVectorField_apply]))
  have hderiv_mul : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : S_grp ↦ s * τ x) 1 d.ξ ≠ 0 := by
    let eR : S_grp ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ S_grp :=
      { toFun := fun s ↦ s * τ x
        invFun := fun s ↦ s * (τ x)⁻¹
        left_inv := fun s ↦ by simp [mul_assoc]
        right_inv := fun s ↦ by simp [mul_assoc]
        contMDiff_toFun := contMDiff_id.mul contMDiff_const
        contMDiff_invFun := contMDiff_id.mul contMDiff_const }
    have hbij : Function.Bijective
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : S_grp ↦ s * τ x) 1) := by
      change Function.Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) eR 1)
      rw [← eR.mfderivToContinuousLinearEquiv_coe (n := ∞) (x := 1) (by simp)]
      exact (eR.mfderivToContinuousLinearEquiv (n := ∞) (by simp) 1).bijective
    intro h0
    apply d.hξ
    have hinj : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : S_grp ↦ s * τ x) 1 d.ξ =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : S_grp ↦ s * τ x) 1 0 := by
      rw [h0, map_zero]
    exact hbij.1 hinj
  intro hgen0
  rw [hgen0, map_zero] at hderiv_comp
  rw [Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) hcomp_eq] at hderiv_comp
  exact hderiv_mul hderiv_comp

/-- Non-vanishing of `d.liouvilleCovector x` (since `sig` is nondegenerate and `Δ x ≠ 0`). -/
theorem liouvilleCovector_ne_zero (x : S) : d.liouvilleCovector x ≠ 0 := by
  have hnd : ∃ w : TangentSpace IM x,
      (d.sig.1 x).toAlternatingMap ![d.generator x, w] ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : d.generator x = 0 :=
      (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp d.hSymp.isSymplectic.isNondegenerate)
        x _ fun w ↦ by simpa [SmoothBundleForm.eval₂_apply] using h w
    exact d.generator_ne_zero x h0
  obtain ⟨w, hw⟩ := hnd
  intro hzero
  have hval : d.liouvilleCovector x w = 0 := by rw [hzero]; rfl
  rw [liouvilleCovector_apply, neg_eq_zero] at hval
  exact hw hval

/-- The scaling generator `Δ x` lies in `ker λ_x`. -/
theorem liouvilleCovector_generator (x : S) :
    d.liouvilleCovector x (d.generator x) = 0 := by
  rw [liouvilleCovector_apply]
  have halt : d.sig.1 x ![d.generator x, d.generator x] = 0 :=
    (d.sig.1 x).map_eq_zero_of_eq _ (by rfl : (![d.generator x, d.generator x] : Fin 2 → _) 0 =
      ![d.generator x, d.generator x] 1) zero_ne_one
  rw [halt, neg_zero]

/-- `ker(d(q_S)_x) ⊆ ker(λ_x)` at every `x : S`. -/
theorem ker_mfderiv_proj_le_ker_liouville (x : S) {v : TangentSpace IM x}
    (hv : mfderiv IM IC d.qS.proj x v = 0) :
    d.liouvilleCovector x v = 0 := by
  obtain ⟨r, rfl⟩ := ker_mfderiv_proj_span_fundamental d.qS d.hξ x hv
  rw [map_smul, ← d.generator_apply, d.liouvilleCovector_generator x, smul_zero]

/-- Surjectivity of `d(q_S)_x` at every `x : S`, with explicit right inverse along any local
section `q_S.localSection c₀`. -/
theorem mfderiv_proj_comp_localSection {c₀ c : C} (hc : c ∈ d.qS.trivOpen c₀)
    (u : TangentSpace IC c) :
    mfderiv IM IC d.qS.proj (d.qS.localSection c₀ c)
      (mfderiv IC IM (d.qS.localSection c₀) c u) = u := by
  have hU : d.qS.trivOpen c₀ ∈ 𝓝 c := (d.qS.isOpen_trivOpen c₀).mem_nhds hc
  have hid : (d.qS.proj ∘ d.qS.localSection c₀) =ᶠ[𝓝 c] id := by
    filter_upwards [hU] with y hy
    exact d.qS.proj_localSection hy
  have hc_eq := Filter.EventuallyEq.mfderiv_eq (I := IC) (I' := IC) hid
  have hcomp := mfderiv_comp_apply c
    ((d.qS.contMDiff_proj (d.qS.localSection c₀ c)).mdifferentiableAt (by simp))
    (((d.qS.contMDiffOn_localSection c₀).contMDiffAt hU).mdifferentiableAt (by simp)) u
  rw [← hcomp, hc_eq, mfderiv_id]
  rfl

/-- Surjectivity of `d(q_S)_x` at every `x : S`. -/
theorem surjective_mfderiv_proj (x : S) :
    Function.Surjective (mfderiv IM IC d.qS.proj x) := by
  intro u
  let c := d.qS.proj x
  have hc : c ∈ d.qS.trivOpen c := d.qS.mem_trivOpen_self c
  let s := d.qS.localCoord c x
  have hsx : s • d.qS.localSection c c = x := d.qS.localCoord_smul_localSection c hc
  let w0 := mfderiv IC IM (d.qS.localSection c) c u
  let w1 := mfderiv IM IM (fun y : S ↦ s • y) (d.qS.localSection c c) w0
  refine ⟨hsx ▸ w1, ?_⟩
  have hchain : mfderiv IM IC d.qS.proj (s • d.qS.localSection c c) w1 =
      mfderiv IM IC d.qS.proj (d.qS.localSection c c) w0 := by
    have hcomp_fn : (fun y : S ↦ d.qS.proj (s • y)) = d.qS.proj :=
      funext (d.qS.proj_smul s)
    have hcomp := mfderiv_comp_apply (d.qS.localSection c c)
      ((d.qS.contMDiff_proj _).mdifferentiableAt (by simp))
      (((contMDiff_const_smul (I := IM) (n := ∞) s) _).mdifferentiableAt (by simp)) w0
    change mfderiv IM IC (fun y : S ↦ d.qS.proj (s • y)) (d.qS.localSection c c) w0 = _ at hcomp
    rw [hcomp_fn] at hcomp
    exact hcomp.symm
  have hcast : ∀ (y : S) (hy : y = x) (v : TangentSpace IM y),
      mfderiv IM IC d.qS.proj x (hy ▸ v) = mfderiv IM IC d.qS.proj y v := by
    rintro _ rfl _; rfl
  rw [hcast (s • d.qS.localSection c c) hsx w1, hchain, d.mfderiv_proj_comp_localSection hc u]

/-- Local chart covector field `β_{c₀}(c) = λ_{σ_{c₀}(c)} ∘ d(σ_{c₀})_c ∈ T*_c C` on
`d.qS.trivOpen c₀`. -/
def localAnnihilatorFrame (c₀ c : C) : TangentSpace IC c →L[ℝ] ℝ :=
  (d.liouvilleCovector (d.qS.localSection c₀ c)).comp
    (mfderiv IC IM (d.qS.localSection c₀) c)

/-- On `d.qS.trivOpen c₀`, pulling back `localAnnihilatorFrame c₀ c` by `d(q_S)_{σ_{c₀}(c)}`
recovers `λ_{σ_{c₀}(c)}`. -/
theorem localAnnihilatorFrame_comp_mfderiv_proj {c₀ c : C} (hc : c ∈ d.qS.trivOpen c₀) :
    (d.localAnnihilatorFrame c₀ c).comp (mfderiv IM IC d.qS.proj (d.qS.localSection c₀ c)) =
      d.liouvilleCovector (d.qS.localSection c₀ c) := by
  ext v
  change d.liouvilleCovector (d.qS.localSection c₀ c)
      (mfderiv IC IM (d.qS.localSection c₀) c
        (mfderiv IM IC d.qS.proj (d.qS.localSection c₀ c) v)) =
    d.liouvilleCovector (d.qS.localSection c₀ c) v
  have hker : mfderiv IM IC d.qS.proj (d.qS.localSection c₀ c)
      (v - mfderiv IC IM (d.qS.localSection c₀) c
        (mfderiv IM IC d.qS.proj (d.qS.localSection c₀ c) v)) = 0 := by
    rw [map_sub]
    have h1 := d.mfderiv_proj_comp_localSection hc
      (mfderiv IM IC d.qS.proj (d.qS.localSection c₀ c) v)
    rw [h1, sub_self]
  have hzero := d.ker_mfderiv_proj_le_ker_liouville (d.qS.localSection c₀ c) hker
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- Canonical annihilator covector `α_x ∈ T*_{q_S x} C` uniquely determined by
`α_x ∘ d(q_S)_x = λ_x`. -/
def covectorAt (x : S) : TangentSpace IC (d.qS.proj x) →L[ℝ] ℝ :=
  d.χ.eval (d.qS.localCoord (d.qS.proj x) x) •
    d.localAnnihilatorFrame (d.qS.proj x) (d.qS.proj x)

/-- Characteristic pullback identity `covectorAt x ∘ d(q_S)_x = λ_x`. -/
theorem covectorAt_comp_mfderiv_proj (x : S) :
    (d.covectorAt x).comp (mfderiv IM IC d.qS.proj x) = d.liouvilleCovector x := by
  let c := d.qS.proj x
  have hc : c ∈ d.qS.trivOpen c := d.qS.mem_trivOpen_self c
  let s := d.qS.localCoord c x
  have hsx : s • d.qS.localSection c c = x := d.qS.localCoord_smul_localSection c hc
  ext v
  simp only [covectorAt, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  have hsx_inv : s⁻¹ • x = d.qS.localSection c c := by
    rw [← hsx, ← mul_smul, inv_mul_cancel, one_smul]
  have hpull : d.liouvilleCovector x v =
      d.χ.eval s * d.liouvilleCovector (d.qS.localSection c c)
        (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v) := by
    have hp := d.liouvilleCovector_smul_mfderiv s⁻¹ x v
    rw [SmoothRealCharacter.eval_inv] at hp
    have hcov : d.liouvilleCovector (s⁻¹ • x) (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v) =
        d.liouvilleCovector (d.qS.localSection c c) (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v) :=
      congrArg (fun y ↦ d.liouvilleCovector y (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v)) hsx_inv
    rw [hcov] at hp
    have hne : d.χ.eval s ≠ 0 := d.χ.eval_ne_zero s
    calc d.liouvilleCovector x v
        = d.χ.eval s * ((d.χ.eval s)⁻¹ * d.liouvilleCovector x v) := by field_simp [hne]
      _ = d.χ.eval s * d.liouvilleCovector (d.qS.localSection c c)
            (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v) := by rw [hp]
  have hproj_chain : mfderiv IM IC d.qS.proj (d.qS.localSection c c)
      (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v) = mfderiv IM IC d.qS.proj x v := by
    have hcomp_fn : d.qS.proj ∘ (fun y : S ↦ s⁻¹ • y) = d.qS.proj :=
      funext (d.qS.proj_smul s⁻¹)
    have hc1 := mfderiv_comp_apply x
      ((d.qS.contMDiff_proj (s⁻¹ • x)).mdifferentiableAt (by simp))
      (((contMDiff_const_smul (I := IM) (n := ∞) s⁻¹) x).mdifferentiableAt (by simp)) v
    rw [hcomp_fn] at hc1
    have hproj_eq : mfderiv IM IC d.qS.proj (s⁻¹ • x)
        (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v) =
        mfderiv IM IC d.qS.proj (d.qS.localSection c c)
          (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v) :=
      congrArg (fun y ↦ mfderiv IM IC d.qS.proj y
        (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v)) hsx_inv
    exact hproj_eq.symm.trans hc1.symm
  rw [hpull]
  have hloc := DFunLike.congr_fun (d.localAnnihilatorFrame_comp_mfderiv_proj hc)
    (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v)
  change d.localAnnihilatorFrame c c
      (mfderiv IM IC d.qS.proj (d.qS.localSection c c)
        (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v)) =
    d.liouvilleCovector (d.qS.localSection c c)
      (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) x v) at hloc
  rw [hproj_chain] at hloc
  rw [hloc]

/-- Uniqueness of `covectorAt`: any covector at `q_S.proj x` pulling back to `λ_x` equals
`covectorAt x`. -/
theorem eq_covectorAt_of_comp_mfderiv_proj {x : S}
    {α : TangentSpace IC (d.qS.proj x) →L[ℝ] ℝ}
    (hα : α.comp (mfderiv IM IC d.qS.proj x) = d.liouvilleCovector x) :
    α = d.covectorAt x := by
  ext u
  obtain ⟨v, rfl⟩ := d.surjective_mfderiv_proj x u
  calc α (mfderiv IM IC d.qS.proj x v)
      = (α.comp (mfderiv IM IC d.qS.proj x)) v := rfl
    _ = d.liouvilleCovector x v := by rw [hα]
    _ = ((d.covectorAt x).comp (mfderiv IM IC d.qS.proj x)) v := by
          rw [d.covectorAt_comp_mfderiv_proj x]
    _ = d.covectorAt x (mfderiv IM IC d.qS.proj x v) := rfl

/-- On `q_S.trivOpen c₀`, `covectorAt x` equals
`χ(localCoord c₀ x) • localAnnihilatorFrame c₀ (q_S.proj x)`. -/
theorem covectorAt_eq_localAnnihilatorFrame {c₀ : C} {x : S}
    (hx : d.qS.proj x ∈ d.qS.trivOpen c₀) :
    d.covectorAt x =
      d.χ.eval (d.qS.localCoord c₀ x) • d.localAnnihilatorFrame c₀ (d.qS.proj x) := by
  refine (d.eq_covectorAt_of_comp_mfderiv_proj ?_).symm
  ext v
  let s := d.qS.localCoord c₀ x
  let y := d.qS.localSection c₀ (d.qS.proj x)
  have hsy : s • y = x := d.qS.localCoord_smul_localSection c₀ hx
  have hsx_inv : s⁻¹ • x = y := by rw [← hsy, ← mul_smul, inv_mul_cancel, one_smul]
  have hp := d.liouvilleCovector_smul_mfderiv s⁻¹ x v
  rw [SmoothRealCharacter.eval_inv] at hp
  have hcov : d.liouvilleCovector (s⁻¹ • x) (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v) =
      d.liouvilleCovector y (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v) :=
    congrArg (fun z ↦ d.liouvilleCovector z (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v)) hsx_inv
  rw [hcov] at hp
  have hpull : d.liouvilleCovector x v =
      d.χ.eval s * d.liouvilleCovector y (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v) := by
    have hne : d.χ.eval s ≠ 0 := d.χ.eval_ne_zero s
    calc d.liouvilleCovector x v
        = d.χ.eval s * ((d.χ.eval s)⁻¹ * d.liouvilleCovector x v) := by field_simp [hne]
      _ = d.χ.eval s * d.liouvilleCovector y (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v) := by
            rw [hp]
  have hproj_chain : mfderiv IM IC d.qS.proj y (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v) =
      mfderiv IM IC d.qS.proj x v := by
    have hcomp_fn : d.qS.proj ∘ (fun z : S ↦ s⁻¹ • z) = d.qS.proj :=
      funext (d.qS.proj_smul s⁻¹)
    have hc1 := mfderiv_comp_apply x
      ((d.qS.contMDiff_proj (s⁻¹ • x)).mdifferentiableAt (by simp))
      (((contMDiff_const_smul (I := IM) (n := ∞) s⁻¹) x).mdifferentiableAt (by simp)) v
    rw [hcomp_fn] at hc1
    have hproj_eq : mfderiv IM IC d.qS.proj (s⁻¹ • x)
        (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v) =
        mfderiv IM IC d.qS.proj y (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v) :=
      congrArg (fun z ↦ mfderiv IM IC d.qS.proj z
        (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v)) hsx_inv
    exact hproj_eq.symm.trans hc1.symm
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  rw [hpull]
  have hloc := DFunLike.congr_fun (d.localAnnihilatorFrame_comp_mfderiv_proj hx)
    (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v)
  change d.localAnnihilatorFrame c₀ (d.qS.proj x)
      (mfderiv IM IC d.qS.proj y (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v)) =
    d.liouvilleCovector y (mfderiv IM IM (fun z : S ↦ s⁻¹ • z) x v) at hloc
  rw [hproj_chain] at hloc
  rw [hloc]

/-- `S_grp`-equivariance of `covectorAt`: `covectorAt (s • x) = χ(s) • covectorAt x`. -/
theorem covectorAt_smul (s : S_grp) (x : S) :
    d.covectorAt (s • x) =
      ((d.qS.proj_smul s x) ▸ (d.χ.eval s • d.covectorAt x) :
        TangentSpace IC (d.qS.proj (s • x)) →L[ℝ] ℝ) := by
  symm
  refine d.eq_covectorAt_of_comp_mfderiv_proj ?_
  ext w
  obtain ⟨v, rfl⟩ := surjective_mfderiv_const_smul (IM := IM) s x w
  have hcomp_fn : d.qS.proj ∘ (fun y : S ↦ s • y) = d.qS.proj := funext (d.qS.proj_smul s)
  have hchain : mfderiv IM IC d.qS.proj (s • x) (mfderiv IM IM (fun y : S ↦ s • y) x v) =
      mfderiv IM IC d.qS.proj x v := by
    have hc1 := mfderiv_comp_apply x
      ((d.qS.contMDiff_proj (s • x)).mdifferentiableAt (by simp))
      (((contMDiff_const_smul (I := IM) (n := ∞) s) x).mdifferentiableAt (by simp)) v
    rw [hcomp_fn] at hc1
    exact hc1.symm
  have hcast_apply : ∀ {c₁ c₂ : C} (hc : c₂ = c₁) (α : TangentSpace IC c₁ →L[ℝ] ℝ)
      (u : TangentSpace IC c₂) (u' : TangentSpace IC c₁), (u : EC) = (u' : EC) →
      (hc ▸ α : TangentSpace IC c₂ →L[ℝ] ℝ) u = α u' := by
    rintro _ _ rfl _ _ _ rfl; rfl
  have hL := hcast_apply (d.qS.proj_smul s x) (d.χ.eval s • d.covectorAt x)
    (mfderiv IM IC d.qS.proj (s • x) (mfderiv IM IM (fun y : S ↦ s • y) x v))
    (mfderiv IM IC d.qS.proj x v) hchain
  have hcov : d.covectorAt x (mfderiv IM IC d.qS.proj x v) = d.liouvilleCovector x v :=
    DFunLike.congr_fun (d.covectorAt_comp_mfderiv_proj x) v
  rw [ContinuousLinearMap.comp_apply]
  exact hL.trans (by
    change d.χ.eval s * d.covectorAt x (mfderiv IM IC d.qS.proj x v) =
      d.liouvilleCovector (s • x) (mfderiv IM IM (fun y : S ↦ s • y) x v)
    rw [hcov, d.liouvilleCovector_smul_mfderiv])

theorem covectorAt_mem_annihilatorSpace (x : S) :
    d.covectorAt x ∈ annihilatorSpace IC d.contactDistribution (d.qS.proj x) := by
  rw [CotangentBundle.mem_annihilatorSpace_iff]
  intro u hu
  rw [contactDistribution, projectedKerDistribution_proj_eq d.qS d.χ d.liouvilleForm.1
    d.mpullback_liouvilleForm_scale x] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  have hv0 : d.liouvilleCovector x v = 0 := by
    rw [liouvilleCovector, SmoothForm.degreeOneEquiv_apply_apply_vec]
    exact RoughForm.mem_ker.mp hv
  rw [← d.covectorAt_comp_mfderiv_proj x, ContinuousLinearMap.comp_apply] at hv0
  exact hv0

theorem covectorAt_ne_zero (x : S) : d.covectorAt x ≠ 0 := by
  intro h0
  apply d.liouvilleCovector_ne_zero x
  rw [← d.covectorAt_comp_mfderiv_proj x, h0, ContinuousLinearMap.zero_comp]

theorem localAnnihilatorFrame_mem_annihilatorSpace {c₀ c : C} (hc : c ∈ d.qS.trivOpen c₀) :
    d.localAnnihilatorFrame c₀ c ∈ annihilatorSpace IC d.contactDistribution c := by
  let x := d.qS.localSection c₀ c
  have hx : d.qS.proj x = c := d.qS.proj_localSection hc
  have hx_mem : d.qS.proj x ∈ d.qS.trivOpen c₀ := hx ▸ hc
  have heq := d.covectorAt_eq_localAnnihilatorFrame hx_mem
  have hmem := d.covectorAt_mem_annihilatorSpace x
  rw [hx] at hmem
  have hsmul : d.localAnnihilatorFrame c₀ c =
      (d.χ.eval (d.qS.localCoord c₀ x))⁻¹ • d.covectorAt x := by
    rw [heq, hx, smul_smul, inv_mul_cancel₀ (d.χ.eval_ne_zero _), one_smul]
  rw [hsmul]
  exact Submodule.smul_mem _ _ hmem

theorem localAnnihilatorFrame_ne_zero {c₀ c : C} (hc : c ∈ d.qS.trivOpen c₀) :
    d.localAnnihilatorFrame c₀ c ≠ 0 := by
  intro h0
  apply d.liouvilleCovector_ne_zero (d.qS.localSection c₀ c)
  rw [← d.localAnnihilatorFrame_comp_mfderiv_proj hc]
  ext v
  simp only [zero_apply]
  exact congrFun (congrArg DFunLike.coe h0) _

private theorem annihilatorSpace_eq_span_aux {c₀ c : C} (hc : c ∈ d.qS.trivOpen c₀)
    {γ : TangentSpace IC c →L[ℝ] ℝ} (hγ : γ ∈ annihilatorSpace IC d.contactDistribution c) :
    γ ∈ Submodule.span ℝ (Set.range fun (_ : Fin 1) ↦ d.localAnnihilatorFrame c₀ c) := by
  let x := d.qS.localSection c₀ c
  have hx : d.qS.proj x = c := d.qS.proj_localSection hc
  have hlam_ne : d.liouvilleCovector x ≠ 0 := d.liouvilleCovector_ne_zero x
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : TangentSpace IM x, d.liouvilleCovector x w₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hlam_ne
    ext w; exact h w
  let r : ℝ :=
    γ (hx ▸ mfderiv IM IC d.qS.proj x w₀) / d.liouvilleCovector x w₀
  have hγ_eq : γ = r • d.localAnnihilatorFrame c₀ c := by
    ext u
    let v : TangentSpace IM x := mfderiv IC IM (d.qS.localSection c₀) c u
    have hv_proj : mfderiv IM IC d.qS.proj x v = hx.symm ▸ u := by
      have hpr := d.mfderiv_proj_comp_localSection hc u
      change mfderiv IM IC d.qS.proj x v = u at hpr
      have hcast : ∀ (c₁ c₂ : C) (heq : c₁ = c₂) (a : TangentSpace IC c₁),
          (a : EC) = ((heq ▸ a : TangentSpace IC c₂) : EC) := by rintro _ _ rfl _; rfl
      exact hpr.trans (hcast c (d.qS.proj x) hx.symm u)
    let z : TangentSpace IM x :=
      v - (d.liouvilleCovector x v / d.liouvilleCovector x w₀) • w₀
    have hz_ker : d.liouvilleCovector x z = 0 := by
      simp only [z, map_sub, map_smul, smul_eq_mul]
      rw [div_mul_cancel₀ _ hw₀, sub_self]
    have hz_D : mfderiv IM IC d.qS.proj x z ∈ d.contactDistribution (d.qS.proj x) := by
      rw [contactDistribution, projectedKerDistribution_proj_eq d.qS d.χ
        d.liouvilleForm.1 d.mpullback_liouvilleForm_scale x]
      refine ⟨z, ?_, rfl⟩
      rw [SetLike.mem_coe, RoughForm.mem_ker]
      simpa only [liouvilleCovector, SmoothForm.degreeOneEquiv_apply_apply_vec] using hz_ker
    have hcast_D : ∀ {c₁ c₂ : C} (heq : c₁ = c₂) (v : TangentSpace IC c₁),
        v ∈ d.contactDistribution c₁ →
        (heq ▸ v : TangentSpace IC c₂) ∈ d.contactDistribution c₂ := by
      rintro _ _ rfl _ hv; exact hv
    have hγz : γ (hx ▸ mfderiv IM IC d.qS.proj x z) = 0 :=
      (CotangentBundle.mem_annihilatorSpace_iff.mp hγ) _ (hcast_D hx _ hz_D)
    have hcast_eq : ∀ {c₁ c₂ : C} (heq : c₁ = c₂) (heq' : c₂ = c₁) (a : TangentSpace IC c₂),
        (heq ▸ (heq' ▸ a) : TangentSpace IC c₂) = a := by
      intro _ _ heq heq' a; subst heq; rw [Subsingleton.elim heq' rfl]
    have hcast_sub_smul : ∀ {c₁ c₂ : C} (heq : c₁ = c₂) (a b : TangentSpace IC c₁) (t : ℝ),
        (heq ▸ (a - t • b) : TangentSpace IC c₂) = (heq ▸ a) - t • (heq ▸ b) := by
      rintro _ _ rfl _ _ _; rfl
    have hγu : γ (hx ▸ mfderiv IM IC d.qS.proj x v) = γ u := by
      rw [hv_proj, hcast_eq hx hx.symm u]
    have hlin_z : γ (hx ▸ mfderiv IM IC d.qS.proj x z) =
        γ u - (d.liouvilleCovector x v / d.liouvilleCovector x w₀) *
          γ (hx ▸ mfderiv IM IC d.qS.proj x w₀) := by
      have hz_lin : mfderiv IM IC d.qS.proj x z =
          mfderiv IM IC d.qS.proj x v -
            (d.liouvilleCovector x v / d.liouvilleCovector x w₀) •
              mfderiv IM IC d.qS.proj x w₀ := by
        simp only [z, map_sub, map_smul]
      rw [hz_lin, hcast_sub_smul, map_sub, map_smul, smul_eq_mul, hγu]
    rw [hγz] at hlin_z
    symm at hlin_z
    rw [sub_eq_zero] at hlin_z
    simp only [smul_apply, smul_eq_mul]
    rw [hlin_z]
    change (d.liouvilleCovector x v / d.liouvilleCovector x w₀) *
        γ (hx ▸ mfderiv IM IC d.qS.proj x w₀) =
      r * d.liouvilleCovector (d.qS.localSection c₀ c)
        (mfderiv IC IM (d.qS.localSection c₀) c u)
    dsimp only [r, x, v]
    ring
  rw [hγ_eq]
  exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)

theorem annihilatorSpace_eq_span_localAnnihilatorFrame {c₀ c : C} (hc : c ∈ d.qS.trivOpen c₀) :
    Submodule.span ℝ (Set.range fun (_ : Fin 1) ↦ d.localAnnihilatorFrame c₀ c) =
      annihilatorSpace IC d.contactDistribution c := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, rfl⟩
    exact d.localAnnihilatorFrame_mem_annihilatorSpace hc
  · intro γ hγ
    exact d.annihilatorSpace_eq_span_aux hc hγ

/-- Local smooth subbundle frame on `d.qS.trivOpen c₀` for
`annihilatorSpace IC d.contactDistribution`. -/
theorem isSubbundleFrameOn_localAnnihilatorFrame (c₀ : C) :
    IsSubbundleFrameOn (EC →L[ℝ] ℝ) (annihilatorSpace IC d.contactDistribution)
      (fun (_ : Fin 1) c ↦ d.localAnnihilatorFrame c₀ c) (d.qS.trivOpen c₀) := by
  have hsmooth : CMDiff[d.qS.trivOpen c₀] ∞
      (fun c ↦ (TotalSpace.mk' (EC →L[ℝ] ℝ) c (d.localAnnihilatorFrame c₀ c) :
        CotangentBundle IC C)) := by
    intro c₁ hc₁
    have hU : d.qS.trivOpen c₀ ∈ 𝓝 c₁ := (d.qS.isOpen_trivOpen c₀).mem_nhds hc₁
    have hΨ : ContMDiffAt IC (IM.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
        (fun c ↦ (TotalSpace.mk' (EM →L[ℝ] ℝ) (d.qS.localSection c₀ c)
          (d.liouvilleCovector (d.qS.localSection c₀ c)) : CotangentBundle IM S)) c₁ :=
      (d.liouvilleCovector.contMDiff _).comp c₁
        ((d.qS.contMDiffOn_localSection c₀).contMDiffAt hU)
    have hpull := CotangentBundle.contMDiffAt_mk_comp_mfderiv
      (Ψ := fun c ↦ TotalSpace.mk' (EM →L[ℝ] ℝ) (d.qS.localSection c₀ c)
        (d.liouvilleCovector (d.qS.localSection c₀ c)))
      (g := id) (f := d.qS.localSection c₀) (z₀ := c₁) (fun _ ↦ rfl) hΨ contMDiffAt_id
      ((d.qS.contMDiffOn_localSection c₀).contMDiffAt hU) (by simp)
    exact hpull.contMDiffWithinAt
  refine ⟨?_, ?_, ?_⟩
  · intro _; exact hsmooth.continuousOn
  · intro c hc
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have hg0 : g 0 • d.localAnnihilatorFrame c₀ c = 0 := by
      simpa using hg
    exact (smul_eq_zero.mp hg0).resolve_right (d.localAnnihilatorFrame_ne_zero hc)
  · intro c hc
    exact d.annihilatorSpace_eq_span_localAnnihilatorFrame hc

/-- `annihilatorSpace IC d.contactDistribution` has smooth local rank-1 frames near every point
of `C = S / S_grp`. -/
theorem hasLocalContMDiffSubbundleFrames_annihilator :
    HasLocalContMDiffSubbundleFrames IC ∞ (EC →L[ℝ] ℝ) (Fin 1)
      (annihilatorSpace IC d.contactDistribution) := by
  rw [hasLocalContMDiffSubbundleFrames_iff]
  intro c₀
  refine ⟨d.qS.trivOpen c₀, d.qS.isOpen_trivOpen c₀, d.qS.mem_trivOpen_self c₀,
    fun (_ : Fin 1) c ↦ d.localAnnihilatorFrame c₀ c,
    d.isSubbundleFrameOn_localAnnihilatorFrame c₀, fun _ c₁ hc₁ ↦ ?_⟩
  have hU : d.qS.trivOpen c₀ ∈ 𝓝 c₁ := (d.qS.isOpen_trivOpen c₀).mem_nhds hc₁
  have hΨ : ContMDiffAt IC (IM.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun c ↦ (TotalSpace.mk' (EM →L[ℝ] ℝ) (d.qS.localSection c₀ c)
        (d.liouvilleCovector (d.qS.localSection c₀ c)) : CotangentBundle IM S)) c₁ :=
    (d.liouvilleCovector.contMDiff _).comp c₁
      ((d.qS.contMDiffOn_localSection c₀).contMDiffAt hU)
  exact (CotangentBundle.contMDiffAt_mk_comp_mfderiv
    (Ψ := fun c ↦ TotalSpace.mk' (EM →L[ℝ] ℝ) (d.qS.localSection c₀ c)
      (d.liouvilleCovector (d.qS.localSection c₀ c)))
    (g := id) (f := d.qS.localSection c₀) (z₀ := c₁) (fun _ ↦ rfl) hΨ contMDiffAt_id
    ((d.qS.contMDiffOn_localSection c₀).contMDiffAt hU) (by simp)).contMDiffWithinAt

/-! #### Nominal fiber type `AnnihilatorLine` (`𝒟⁰`) -/

/-- Fiber of the annihilator line subbundle `𝒟⁰ ⊂ T*C` over `c : C`, wrapping
`annihilatorSpace IC d.contactDistribution c` so it carries a canonical `ContMDiffVectorBundle ∞ ℝ`
structure with model fiber `ℝ`. -/
@[ext]
structure AnnihilatorLine (c : C) where
  /-- Underlying covector in `annihilatorSpace IC d.contactDistribution c`. -/
  toAnnihilator : annihilatorSpace IC d.contactDistribution c

namespace AnnihilatorLine

variable {d}

instance instTopologicalSpace (c : C) : TopologicalSpace (d.AnnihilatorLine c) :=
  TopologicalSpace.induced AnnihilatorLine.toAnnihilator inferInstance

instance instAddCommGroup (c : C) : AddCommGroup (d.AnnihilatorLine c) where
  add a b := ⟨a.toAnnihilator + b.toAnnihilator⟩
  add_assoc a b c := AnnihilatorLine.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _a := AnnihilatorLine.ext (zero_add _)
  add_zero _a := AnnihilatorLine.ext (add_zero _)
  nsmul n a := ⟨n • a.toAnnihilator⟩
  nsmul_zero _a := AnnihilatorLine.ext (zero_nsmul _)
  nsmul_succ n a := AnnihilatorLine.ext (succ_nsmul _ _)
  neg a := ⟨-a.toAnnihilator⟩
  zsmul n a := ⟨n • a.toAnnihilator⟩
  zsmul_zero' _a := AnnihilatorLine.ext (zero_zsmul _)
  zsmul_succ' n a := AnnihilatorLine.ext (SubNegMonoid.zsmul_succ' n a.toAnnihilator)
  zsmul_neg' n a := AnnihilatorLine.ext (SubNegMonoid.zsmul_neg' n a.toAnnihilator)
  neg_add_cancel _a := AnnihilatorLine.ext (neg_add_cancel _)
  add_comm _a _b := AnnihilatorLine.ext (add_comm _ _)

instance instModule (c : C) : Module ℝ (d.AnnihilatorLine c) where
  smul r a := ⟨r • a.toAnnihilator⟩
  one_smul _a := AnnihilatorLine.ext (one_smul _ _)
  mul_smul _r _s _a := AnnihilatorLine.ext (mul_smul _ _ _)
  smul_zero _r := AnnihilatorLine.ext (smul_zero _)
  smul_add _r _a _b := AnnihilatorLine.ext (smul_add _ _ _)
  add_smul _r _s _a := AnnihilatorLine.ext (add_smul _ _ _)
  zero_smul a := AnnihilatorLine.ext (zero_smul ℝ a.toAnnihilator)

/-- Fiberwise `ℝ`-linear equivalence
`d.AnnihilatorLine c ≃ₗ[ℝ] annihilatorSpace IC d.contactDistribution c`. -/
@[expose]
def toAnnihilatorLinearEquiv (c : C) :
    d.AnnihilatorLine c ≃ₗ[ℝ] annihilatorSpace IC d.contactDistribution c where
  toFun := AnnihilatorLine.toAnnihilator
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isInducing_toAnnihilator (c : C) :
    Topology.IsInducing (toAnnihilatorLinearEquiv (d := d) c) :=
  ⟨rfl⟩

@[simp] theorem toAnnihilator_zero (c : C) :
    (0 : d.AnnihilatorLine c).toAnnihilator = 0 := rfl

@[simp] theorem toAnnihilator_add (c : C) (a b : d.AnnihilatorLine c) :
    (a + b).toAnnihilator = a.toAnnihilator + b.toAnnihilator := rfl

@[simp] theorem toAnnihilator_smul (c : C) (r : ℝ) (a : d.AnnihilatorLine c) :
    (r • a).toAnnihilator = r • a.toAnnihilator := rfl

@[simp] theorem toAnnihilator_neg (c : C) (a : d.AnnihilatorLine c) :
    (-a).toAnnihilator = -a.toAnnihilator := rfl

/-- Total-space topology on `TotalSpace ℝ d.AnnihilatorLine`, induced from `TotalSpace (Fin 1 → ℝ)`
of the TauCeti annihilator subbundle. -/
instance instTopologicalSpaceTotalSpace : TopologicalSpace (TotalSpace ℝ d.AnnihilatorLine) :=
  TopologicalSpace.induced
    (fun z : TotalSpace ℝ d.AnnihilatorLine ↦
      (⟨z.proj, z.2.toAnnihilator⟩ :
        TotalSpace (Fin 1 → ℝ) (fun c ↦ annihilatorSpace IC d.contactDistribution c)))
    inferInstance

/-- Homeomorphism between `TotalSpace ℝ d.AnnihilatorLine` and the underlying TauCeti
annihilator subbundle total space. -/
@[expose]
def totalSpaceHomeomorph :
    TotalSpace ℝ d.AnnihilatorLine ≃ₜ
      TotalSpace (Fin 1 → ℝ) (fun c ↦ annihilatorSpace IC d.contactDistribution c) where
  toFun z := ⟨z.proj, z.2.toAnnihilator⟩
  invFun w := ⟨w.proj, ⟨w.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Canonical continuous linear equivalence `(Fin 1 → ℝ) ≃L[ℝ] ℝ` on the model fiber. -/
@[expose]
def modelFin1EquivReal : (Fin 1 → ℝ) ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

/-- Open partial homeomorphism underlying a transported trivialization of `d.AnnihilatorLine`. -/
@[expose]
def annihilatorOpenPartialHomeomorph
    (e : Trivialization (Fin 1 → ℝ)
      (π (Fin 1 → ℝ) (fun c ↦ annihilatorSpace IC d.contactDistribution c))) :
    OpenPartialHomeomorph (TotalSpace ℝ d.AnnihilatorLine) (C × ℝ) :=
  (totalSpaceHomeomorph.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph).trans
    (Homeomorph.prodCongr (Homeomorph.refl C)
      modelFin1EquivReal.toHomeomorph).toOpenPartialHomeomorph

/-- Transported bundle `Trivialization` of `d.AnnihilatorLine`. -/
@[expose]
def annihilatorTrivialization
    (e : Trivialization (Fin 1 → ℝ)
      (π (Fin 1 → ℝ) (fun c ↦ annihilatorSpace IC d.contactDistribution c))) :
    Trivialization ℝ (π ℝ d.AnnihilatorLine) where
  toOpenPartialHomeomorph := annihilatorOpenPartialHomeomorph e
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := by
    ext z
    simp only [annihilatorOpenPartialHomeomorph, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_univ, Set.preimage_univ, and_true, true_and, e.source_eq]
    rfl
  target_eq := by
    ext ⟨b, w⟩
    simp only [annihilatorOpenPartialHomeomorph, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      Homeomorph.prodCongr_symm, Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.refl_symm,
      Homeomorph.refl_apply, id_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and,
      and_true, e.target_eq, Set.mem_prod]
  proj_toFun z hz := by
    have hz₁ : totalSpaceHomeomorph z ∈ e.source := by
      rw [annihilatorOpenPartialHomeomorph, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.trans_source] at hz
      exact hz.1.2
    exact e.proj_toFun (totalSpaceHomeomorph z) hz₁

instance instFiberBundle : FiberBundle ℝ d.AnnihilatorLine :=
  let := d.hasLocalContMDiffSubbundleFrames_annihilator.fiberBundle
  { totalSpaceMk_isInducing' := fun c ↦ by
      have h1 : IsInducing
          (fun v : annihilatorSpace IC d.contactDistribution c ↦
            (⟨c, v⟩ : TotalSpace (Fin 1 → ℝ)
              (fun c ↦ annihilatorSpace IC d.contactDistribution c))) :=
        FiberBundle.totalSpaceMk_isInducing' c
      have hcomp :
          (totalSpaceHomeomorph (d := d) ∘ fun v : d.AnnihilatorLine c ↦
            (⟨c, v⟩ : TotalSpace ℝ d.AnnihilatorLine)) =
          (fun v : annihilatorSpace IC d.contactDistribution c ↦
            (⟨c, v⟩ : TotalSpace (Fin 1 → ℝ)
              (fun c ↦ annihilatorSpace IC d.contactDistribution c))) ∘
            toAnnihilatorLinearEquiv c := rfl
      exact (totalSpaceHomeomorph.isInducing.of_comp_iff).mp
        (hcomp ▸ h1.comp (isInducing_toAnnihilator c))
    trivializationAtlas' :=
      {e' | ∃ e ∈ trivializationAtlas (Fin 1 → ℝ)
          (fun c ↦ annihilatorSpace IC d.contactDistribution c),
        annihilatorTrivialization e = e'}
    trivializationAt' := fun c ↦ annihilatorTrivialization
      (trivializationAt (Fin 1 → ℝ) (fun c ↦ annihilatorSpace IC d.contactDistribution c) c)
    mem_baseSet_trivializationAt' := fun c ↦ mem_baseSet_trivializationAt (Fin 1 → ℝ)
      (fun c ↦ annihilatorSpace IC d.contactDistribution c) c
    trivialization_mem_atlas' := fun c ↦
      ⟨trivializationAt (Fin 1 → ℝ) (fun c ↦ annihilatorSpace IC d.contactDistribution c) c,
        trivialization_mem_atlas (Fin 1 → ℝ)
          (fun c ↦ annihilatorSpace IC d.contactDistribution c) c, rfl⟩ }

instance instVectorBundle : VectorBundle ℝ ℝ d.AnnihilatorLine :=
  let := d.hasLocalContMDiffSubbundleFrames_annihilator.fiberBundle
  let := d.hasLocalContMDiffSubbundleFrames_annihilator.vectorBundle
  transportVectorBundleOf (fun c ↦ annihilatorSpace IC d.contactDistribution c) d.AnnihilatorLine
    toAnnihilatorLinearEquiv totalSpaceHomeomorph (fun _ ↦ rfl)
    modelFin1EquivReal rfl

instance instContMDiffVectorBundle : ContMDiffVectorBundle ∞ ℝ d.AnnihilatorLine IC :=
  let := d.hasLocalContMDiffSubbundleFrames_annihilator.fiberBundle
  let := d.hasLocalContMDiffSubbundleFrames_annihilator.vectorBundle
  let := d.hasLocalContMDiffSubbundleFrames_annihilator.contMDiffVectorBundle
  transportContMDiffVectorBundleOf IC
    (fun c ↦ annihilatorSpace IC d.contactDistribution c) d.AnnihilatorLine
    toAnnihilatorLinearEquiv totalSpaceHomeomorph (fun _ ↦ rfl)
    modelFin1EquivReal rfl

/-- Canonical inclusion `TotalSpace ℝ d.AnnihilatorLine → CotangentBundle IC C` into `T*C`. -/
@[expose]
def inclusion (z : TotalSpace ℝ d.AnnihilatorLine) : CotangentBundle IC C :=
  TotalSpace.mk' (EC →L[ℝ] ℝ) z.proj (z.2.toAnnihilator : TangentSpace IC z.proj →L[ℝ] ℝ)

@[simp] theorem proj_inclusion (z : TotalSpace ℝ d.AnnihilatorLine) :
    (inclusion z).proj = z.proj := rfl

@[simp] theorem inclusion_mk (c : C) (v : d.AnnihilatorLine c) :
    inclusion ⟨c, v⟩ =
      TotalSpace.mk' (EC →L[ℝ] ℝ) c (v.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ) :=
  rfl

theorem inclusion_injective : Function.Injective (inclusion (d := d)) := by
  rintro ⟨c₁, v₁⟩ ⟨c₂, v₂⟩ h
  have hc : c₁ = c₂ := TotalSpace.mk.inj h |>.1
  subst hc
  have hv : (v₁.toAnnihilator : TangentSpace IC c₁ →L[ℝ] ℝ) = v₂.toAnnihilator :=
    eq_of_heq (TotalSpace.mk.inj h).2
  exact TotalSpace.ext rfl (heq_of_eq (AnnihilatorLine.ext (Subtype.ext hv)))

theorem range_inclusion :
    Set.range (inclusion (d := d)) =
      {w : CotangentBundle IC C | w.2 ∈ annihilatorSpace IC d.contactDistribution w.proj} := by
  ext w
  constructor
  · rintro ⟨⟨c, v⟩, rfl⟩
    exact v.toAnnihilator.2
  · intro hw
    exact ⟨⟨w.proj, ⟨⟨w.2, hw⟩⟩⟩, rfl⟩

/-- `inclusion : TotalSpace ℝ d.AnnihilatorLine → CotangentBundle IC C` is `C^∞`. -/
theorem contMDiff_inclusion :
    ContMDiff (IC.prod 𝓘(ℝ, ℝ)) (IC.prod 𝓘(ℝ, EC →L[ℝ] ℝ)) ∞ (inclusion (d := d)) := by
  let := d.hasLocalContMDiffSubbundleFrames_annihilator.fiberBundle
  let := d.hasLocalContMDiffSubbundleFrames_annihilator.vectorBundle
  let := VectorBundle.restrictScalars ℝ ℝ (Fin 1 → ℝ)
    fun c ↦ annihilatorSpace IC d.contactDistribution c
  let := d.hasLocalContMDiffSubbundleFrames_annihilator.contMDiffVectorBundle
  have h1 := d.hasLocalContMDiffSubbundleFrames_annihilator.contMDiff_totalSpace_inclusion
  have h2 : ContMDiff (IC.prod 𝓘(ℝ, ℝ)) (IC.prod 𝓘(ℝ, Fin 1 → ℝ)) ∞
      (totalSpaceHomeomorph (d := d)) :=
    contMDiff_transportSwapOf IC
      (fun c ↦ annihilatorSpace IC d.contactDistribution c) d.AnnihilatorLine
      toAnnihilatorLinearEquiv totalSpaceHomeomorph (fun _ ↦ rfl)
      modelFin1EquivReal (fun _ ↦ rfl)
  exact h1.comp h2

/-- A map into `TotalSpace ℝ d.AnnihilatorLine` is `C^∞` if and only if its composition with
`inclusion` into `CotangentBundle IC C` is `C^∞`. -/
theorem contMDiffAt_iff_inclusion {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {f : N → TotalSpace ℝ d.AnnihilatorLine} {x₀ : N} :
    ContMDiffAt IN (IC.prod 𝓘(ℝ, ℝ)) ∞ f x₀ ↔
      ContMDiffAt IN (IC.prod 𝓘(ℝ, EC →L[ℝ] ℝ)) ∞ (fun x ↦ inclusion (f x)) x₀ := by
  constructor
  · intro hf
    exact (contMDiff_inclusion (d := d) (f x₀)).comp x₀ hf
  · intro hf
    let := d.hasLocalContMDiffSubbundleFrames_annihilator.fiberBundle
    let := d.hasLocalContMDiffSubbundleFrames_annihilator.vectorBundle
    let := VectorBundle.restrictScalars ℝ ℝ (Fin 1 → ℝ)
      fun c ↦ annihilatorSpace IC d.contactDistribution c
    let := d.hasLocalContMDiffSubbundleFrames_annihilator.contMDiffVectorBundle
    have hsub : ContMDiffAt IN (IC.prod 𝓘(ℝ, Fin 1 → ℝ)) ∞
        (fun x ↦ totalSpaceHomeomorph (d := d) (f x)) x₀ :=
      d.hasLocalContMDiffSubbundleFrames_annihilator.contMDiffAt_totalSpace_mk
        (k := ∞) le_rfl (b := fun x ↦ (f x).proj)
        (w := fun x ↦ ((f x).2.toAnnihilator : TangentSpace IC (f x).proj →L[ℝ] ℝ))
        hf (fun x ↦ (f x).2.toAnnihilator.2)
    have hback := (contMDiff_transportSwap_symmOf IC
      (fun c ↦ annihilatorSpace IC d.contactDistribution c) d.AnnihilatorLine
      toAnnihilatorLinearEquiv totalSpaceHomeomorph (fun _ ↦ rfl)
      modelFin1EquivReal (fun _ ↦ rfl) (totalSpaceHomeomorph (d := d) (f x₀))).comp x₀ hsub
    exact hback.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (totalSpaceHomeomorph (d := d)).symm_apply_apply (f x))

end AnnihilatorLine

/-- Construct a point of `d.AnnihilatorLine (d.qS.proj x)` from `d.covectorAt x`. -/
@[expose]
def annihilatorAt (x : S) : d.AnnihilatorLine (d.qS.proj x) :=
  ⟨⟨d.covectorAt x, d.covectorAt_mem_annihilatorSpace x⟩⟩

theorem annihilatorAt_ne_zero (x : S) : d.annihilatorAt x ≠ 0 := by
  intro h0
  apply d.covectorAt_ne_zero x
  have h1 := congrArg (fun a : d.AnnihilatorLine (d.qS.proj x) ↦
    (a.toAnnihilator : TangentSpace IC (d.qS.proj x) →L[ℝ] ℝ)) h0
  exact h1

/-- Smoothness of `x ↦ TotalSpace.mk' ℝ (d.qS.proj x) (d.annihilatorAt x)` on `S`. -/
theorem contMDiff_annihilatorAt :
    ContMDiff IM (IC.prod 𝓘(ℝ, ℝ)) ∞
      (fun x : S ↦ (⟨d.qS.proj x, d.annihilatorAt x⟩ : TotalSpace ℝ d.AnnihilatorLine)) := by
  intro x₀
  rw [AnnihilatorLine.contMDiffAt_iff_inclusion]
  let c₀ := d.qS.proj x₀
  have hc₀ : c₀ ∈ d.qS.trivOpen c₀ := d.qS.mem_trivOpen_self c₀
  have hU : d.qS.proj ⁻¹' d.qS.trivOpen c₀ ∈ 𝓝 x₀ :=
    ((d.qS.isOpen_trivOpen c₀).preimage d.qS.contMDiff_proj.continuous).mem_nhds hc₀
  have hsec_U : d.qS.trivOpen c₀ ∈ 𝓝 c₀ := (d.qS.isOpen_trivOpen c₀).mem_nhds hc₀
  have hΨ : ContMDiffAt IM (IM.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x : S ↦ (TotalSpace.mk' (EM →L[ℝ] ℝ) (d.qS.localSection c₀ (d.qS.proj x))
        (d.liouvilleCovector (d.qS.localSection c₀ (d.qS.proj x))) :
        CotangentBundle IM S)) x₀ :=
    (d.liouvilleCovector.contMDiff _).comp x₀
      (((d.qS.contMDiffOn_localSection c₀).contMDiffAt hsec_U).comp x₀
        (d.qS.contMDiff_proj x₀))
  have hframe_at : ContMDiffAt IM (IC.prod 𝓘(ℝ, EC →L[ℝ] ℝ)) ∞
      (fun x : S ↦ (TotalSpace.mk' (EC →L[ℝ] ℝ) (d.qS.proj x)
        (d.localAnnihilatorFrame c₀ (d.qS.proj x)) : CotangentBundle IC C)) x₀ :=
    CotangentBundle.contMDiffAt_mk_comp_mfderiv
      (Ψ := fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ) (d.qS.localSection c₀ (d.qS.proj x))
        (d.liouvilleCovector (d.qS.localSection c₀ (d.qS.proj x))))
      (g := d.qS.proj) (f := d.qS.localSection c₀) (z₀ := x₀) (fun _ ↦ rfl) hΨ
      (d.qS.contMDiff_proj x₀) ((d.qS.contMDiffOn_localSection c₀).contMDiffAt hsec_U) (by simp)
  have hχ : ContMDiffAt IM 𝓘(ℝ, ℝ) ∞
      (fun x : S ↦ d.χ.eval (d.qS.localCoord c₀ x)) x₀ :=
    ((d.χ.contMDiff_val _).comp x₀
      ((d.qS.contMDiffOn_localCoord c₀).contMDiffAt hU)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ SmoothRealCharacter.eval_def d.χ _)
  have hsmul : ContMDiffAt IM (IC.prod 𝓘(ℝ, EC →L[ℝ] ℝ)) ∞
      (fun x : S ↦ (TotalSpace.mk' (EC →L[ℝ] ℝ) (d.qS.proj x)
        (d.χ.eval (d.qS.localCoord c₀ x) • d.localAnnihilatorFrame c₀ (d.qS.proj x)) :
        CotangentBundle IC C)) x₀ :=
    hχ.smul_totalSpace hframe_at
  refine hsmul.congr_of_eventuallyEq ?_
  filter_upwards [hU] with x hx
  refine CotangentBundle.ext rfl fun u ↦ ?_
  simp only [AnnihilatorLine.inclusion_mk, annihilatorAt]
  exact DFunLike.congr_fun (d.covectorAt_eq_localAnnihilatorFrame hx) u

/-! #### `AssociatedLine ≅ 𝒟⁰` -/

private lemma mem_annihilatorSpace_cast {c₁ c₂ : C} (hc : c₁ = c₂)
    {α : TangentSpace IC c₁ →L[ℝ] ℝ} (hα : α ∈ annihilatorSpace IC d.contactDistribution c₁) :
    (hc ▸ α : TangentSpace IC c₂ →L[ℝ] ℝ) ∈ annihilatorSpace IC d.contactDistribution c₂ := by
  subst hc
  exact hα

private lemma covectorAt_eq_of_smul {s : S_grp} {x₀ x : S} (h : s • x₀ = x) (u : EC) :
    (d.covectorAt x : TangentSpace IC (d.qS.proj x) →L[ℝ] ℝ) u =
      d.χ.eval s * (d.covectorAt x₀ : TangentSpace IC (d.qS.proj x₀) →L[ℝ] ℝ) u := by
  subst h
  have h1 := d.covectorAt_smul s x₀
  have hcast : ∀ {c₁ c₂ : C} (hc : c₂ = c₁) (α : TangentSpace IC c₁ →L[ℝ] ℝ) (u' : EC),
      ((hc ▸ α : TangentSpace IC c₂ →L[ℝ] ℝ)) u' = α u' := by
    rintro _ _ rfl _ _; rfl
  have hc := DFunLike.congr_fun h1 u
  exact hc.trans ((hcast (d.qS.proj_smul s x₀) (d.χ.eval s • d.covectorAt x₀) u).trans
    (by rfl))

private lemma covectorAt_localSection_eq {c₀ c : C} (hc : c ∈ d.qS.trivOpen c₀)
    (x₀ : S) (hx_sec : d.qS.localSection c₀ c = x₀) (hx₀ : d.qS.proj x₀ = c) (u : EC) :
    (d.covectorAt x₀ : TangentSpace IC (d.qS.proj x₀) →L[ℝ] ℝ) u =
      (d.localAnnihilatorFrame c₀ c : TangentSpace IC c →L[ℝ] ℝ) u := by
  subst hx₀
  have hloc := d.covectorAt_eq_localAnnihilatorFrame (c₀ := c₀) (x := x₀)
    (by rw [← hx_sec, d.qS.proj_localSection hc]; exact hc)
  have hcoord : d.qS.localCoord c₀ x₀ = 1 := by
    rw [← hx_sec]; exact d.qS.localCoord_localSection c₀ hc
  rw [hcoord, SmoothRealCharacter.eval_one, one_smul] at hloc
  exact DFunLike.congr_fun hloc u

/-- Fiberwise `ℝ`-linear equivalence `q_S.AssociatedLine χ c ≃ₗ[ℝ] d.AnnihilatorLine c`
characterized by `[x, t] ↦ t • d.annihilatorAt x`. -/
def associatedLineFiberEquiv (c : C) :
    d.qS.AssociatedLine d.χ c ≃ₗ[ℝ] d.AnnihilatorLine c :=
  let eL := (d.qS.associatedLineCore d.χ).localTriv c
  have hc : c ∈ eL.baseSet := by
    rw [d.qS.baseSet_localTriv_associatedLineCore]; exact d.qS.mem_trivOpen_self c
  let x₀ := d.qS.localSection c c
  have hx₀ : d.qS.proj x₀ = c := d.qS.proj_localSection (d.qS.mem_trivOpen_self c)
  let v₀ : d.AnnihilatorLine c :=
    ⟨⟨hx₀ ▸ d.covectorAt x₀,
      d.mem_annihilatorSpace_cast hx₀ (d.covectorAt_mem_annihilatorSpace x₀)⟩⟩
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    apply d.covectorAt_ne_zero x₀
    have h1 : (v₀.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ) = 0 := by
      rw [h0, AnnihilatorLine.toAnnihilator_zero]; rfl
    have hcast : ∀ (c₁ c₂ : C) (hc' : c₁ = c₂) (α : TangentSpace IC c₁ →L[ℝ] ℝ),
        ((hc' ▸ α : TangentSpace IC c₂ →L[ℝ] ℝ) : EC →L[ℝ] ℝ) = α := by rintro _ _ rfl _; rfl
    change ((hx₀ ▸ d.covectorAt x₀ : TangentSpace IC c →L[ℝ] ℝ) : EC →L[ℝ] ℝ) = 0 at h1
    rw [hcast _ _ hx₀] at h1
    exact h1
  let e₁ : d.qS.AssociatedLine d.χ c ≃ₗ[ℝ] ℝ :=
    { toLinearMap := eL.linearMapAt ℝ c
      invFun := eL.symmₗ ℝ c
      left_inv := fun v ↦ Trivialization.symmₗ_linearMapAt eL hc v
      right_inv := fun r ↦ Trivialization.linearMapAt_symmₗ eL hc r }
  let toFun_lin : ℝ →ₗ[ℝ] d.AnnihilatorLine c :=
    { toFun := fun r ↦ r • v₀
      map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ v₀
      map_smul' := fun r₁ r₂ ↦ smul_eq_mul r₁ r₂ ▸ mul_smul r₁ r₂ v₀ }
  have hbij : Function.Bijective toFun_lin := by
    constructor
    · intro r₁ r₂ h
      have hsub : (r₁ - r₂) • v₀ = 0 := by
        rw [sub_smul]
        change toFun_lin r₁ - toFun_lin r₂ = 0
        rw [h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀_ne)
    · intro w
      have hspan := d.annihilatorSpace_eq_span_localAnnihilatorFrame (d.qS.mem_trivOpen_self c)
      have hw_mem : (w.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ) ∈
          Submodule.span ℝ (Set.range fun (_ : Fin 1) ↦ d.localAnnihilatorFrame c c) := by
        rw [hspan]; exact w.toAnnihilator.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
      obtain ⟨r, hr⟩ := hw_mem
      have hr' : (∑ i : Fin 1, r i • d.localAnnihilatorFrame c c) =
          (w.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ) := hr
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hr'
      refine ⟨r 0, AnnihilatorLine.ext (Subtype.ext ?_)⟩
      ext u
      have hcast : ∀ (c₁ c₂ : C) (hc' : c₁ = c₂) (α : TangentSpace IC c₁ →L[ℝ] ℝ) (u' : EC),
          (hc' ▸ α : TangentSpace IC c₂ →L[ℝ] ℝ) u' = α u' := by rintro _ _ rfl _ _; rfl
      change r 0 * (hx₀ ▸ d.covectorAt x₀ : TangentSpace IC c →L[ℝ] ℝ) u =
        (w.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ) u
      rw [hcast _ _ hx₀ (d.covectorAt x₀) u,
        d.covectorAt_localSection_eq (d.qS.mem_trivOpen_self c) x₀ rfl hx₀ u]
      exact DFunLike.congr_fun hr' u
  e₁.trans (LinearEquiv.ofBijective toFun_lin hbij)

@[simp] theorem associatedLineFiberEquiv_associatedLineMk (x : S) (t : ℝ) :
    d.associatedLineFiberEquiv (d.qS.proj x) (d.qS.associatedLineMk d.χ x t) =
      t • d.annihilatorAt x := by
  let c := d.qS.proj x
  have hc : c ∈ d.qS.trivOpen c := d.qS.mem_trivOpen_self c
  let eL := (d.qS.associatedLineCore d.χ).localTriv c
  have heL : c ∈ eL.baseSet := by
    rw [d.qS.baseSet_localTriv_associatedLineCore]; exact hc
  let s := d.qS.localCoord c x
  have hsx : s • d.qS.localSection c c = x := d.qS.localCoord_smul_localSection c hc
  have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eL heL)
    (d.qS.associatedLineMk d.χ x t)
  have hcoord : (eL ⟨c, d.qS.associatedLineMk d.χ x t⟩).2 = d.χ.eval s * t :=
    d.qS.associatedLineCore_localTriv_mk d.χ hc t
  let x₀ := d.qS.localSection c c
  have hx₀ : d.qS.proj x₀ = c := d.qS.proj_localSection hc
  let v₀ : d.AnnihilatorLine c :=
    ⟨⟨hx₀ ▸ d.covectorAt x₀,
      d.mem_annihilatorSpace_cast hx₀ (d.covectorAt_mem_annihilatorSpace x₀)⟩⟩
  have hlhs : d.associatedLineFiberEquiv c (d.qS.associatedLineMk d.χ x t) =
      (d.χ.eval s * t) • v₀ := by
    change ((eL.linearMapAt ℝ c) (d.qS.associatedLineMk d.χ x t)) • v₀ = (d.χ.eval s * t) • v₀
    rw [hlin, hcoord]
  rw [hlhs]
  apply AnnihilatorLine.ext
  apply Subtype.ext
  change (d.χ.eval s * t) • ((v₀.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ) : EC →L[ℝ] ℝ) =
    t • (d.covectorAt x : TangentSpace IC c →L[ℝ] ℝ)
  ext u
  have hcast : ∀ (c₁ c₂ : C) (hc' : c₁ = c₂) (α : TangentSpace IC c₁ →L[ℝ] ℝ) (u' : EC),
      (hc' ▸ α : TangentSpace IC c₂ →L[ℝ] ℝ) u' = α u' := by rintro _ _ rfl _ _; rfl
  have hcov_u : (d.covectorAt x : TangentSpace IC c →L[ℝ] ℝ) u =
      d.χ.eval s * (d.covectorAt x₀ : TangentSpace IC (d.qS.proj x₀) →L[ℝ] ℝ) u :=
    d.covectorAt_eq_of_smul hsx u
  change (d.χ.eval s * t) * (hx₀ ▸ d.covectorAt x₀ : TangentSpace IC c →L[ℝ] ℝ) u =
    t * (d.covectorAt x : TangentSpace IC c →L[ℝ] ℝ) u
  rw [hcast _ _ hx₀ (d.covectorAt x₀) u, hcov_u]
  simp only [mul_assoc, mul_left_comm]

theorem associatedLineFiberEquiv_symmₗ_one {c₀ c : C} (hc : c ∈ d.qS.trivOpen c₀) :
    ((d.associatedLineFiberEquiv c
        (((d.qS.associatedLineCore d.χ).localTriv c₀).symmₗ ℝ c 1)).toAnnihilator :
      TangentSpace IC c →L[ℝ] ℝ) = d.localAnnihilatorFrame c₀ c := by
  let x₀ := d.qS.localSection c₀ c
  have hx₀ : d.qS.proj x₀ = c := d.qS.proj_localSection hc
  let eL := (d.qS.associatedLineCore d.χ).localTriv c₀
  have hmk : eL.symmₗ ℝ (d.qS.proj x₀) 1 = d.qS.associatedLineMk d.χ x₀ 1 := by
    have hbase : d.qS.proj x₀ ∈ eL.baseSet := by
      rw [d.qS.baseSet_localTriv_associatedLineCore, hx₀]; exact hc
    have hL2 : (eL.linearMapAt ℝ (d.qS.proj x₀)) (d.qS.associatedLineMk d.χ x₀ 1) = 1 := by
      rw [congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eL hbase)]
      rw [d.qS.associatedLineCore_localTriv_mk d.χ (hx₀.symm ▸ hc) 1,
        d.qS.localCoord_localSection c₀ hc, SmoothRealCharacter.eval_one, mul_one]
    have hsym := congrArg (eL.symmₗ ℝ (d.qS.proj x₀)) hL2
    rw [Trivialization.symmₗ_linearMapAt eL hbase] at hsym
    exact hsym.symm
  ext u
  have hval : ((d.associatedLineFiberEquiv (d.qS.proj x₀)
      (eL.symmₗ ℝ (d.qS.proj x₀) 1)).toAnnihilator : TangentSpace IC (d.qS.proj x₀) →L[ℝ] ℝ) u =
      d.localAnnihilatorFrame c₀ (d.qS.proj x₀) u := by
    rw [hmk, d.associatedLineFiberEquiv_associatedLineMk x₀ 1, one_smul]
    change (d.covectorAt x₀ : TangentSpace IC (d.qS.proj x₀) →L[ℝ] ℝ) u =
      (d.localAnnihilatorFrame c₀ (d.qS.proj x₀) : TangentSpace IC (d.qS.proj x₀) →L[ℝ] ℝ) u
    rw [d.covectorAt_localSection_eq hc x₀ rfl hx₀ u, hx₀]
  rw [← hx₀]
  exact hval

private lemma associatedLineEquiv_symm_coord {c₀ c : C} (hc : c ∈ d.qS.trivOpen c₀)
    (v : d.AnnihilatorLine c) (t : ℝ)
    (ht : t • d.localAnnihilatorFrame c₀ c = (v.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ)) :
    (((d.qS.associatedLineCore d.χ).localTriv c₀)
      ⟨c, (d.associatedLineFiberEquiv c).symm v⟩).2 = t := by
  let eL := (d.qS.associatedLineCore d.χ).localTriv c₀
  have hc_base : c ∈ eL.baseSet := by
    rw [d.qS.baseSet_localTriv_associatedLineCore]; exact hc
  have hfib : (d.associatedLineFiberEquiv c).symm v = eL.symmₗ ℝ c t := by
    apply (d.associatedLineFiberEquiv c).injective
    rw [LinearEquiv.apply_symm_apply]
    apply AnnihilatorLine.ext
    apply Subtype.ext
    have hm : eL.symmₗ ℝ c t = t • eL.symmₗ ℝ c 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    change (v.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ) =
      ((d.associatedLineFiberEquiv c (eL.symmₗ ℝ c t)).toAnnihilator : TangentSpace IC c →L[ℝ] ℝ)
    rw [hm, map_smul]
    change (v.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ) =
      t • ((d.associatedLineFiberEquiv c (eL.symmₗ ℝ c 1)).toAnnihilator :
        TangentSpace IC c →L[ℝ] ℝ)
    rw [← ht, d.associatedLineFiberEquiv_symmₗ_one hc]
  change (eL ⟨c, (d.associatedLineFiberEquiv c).symm v⟩).2 = t
  rw [hfib, ← congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eL hc_base)
    (eL.symmₗ ℝ c t), Trivialization.linearMapAt_symmₗ eL hc_base]

private lemma associatedLineEquiv_symm_coord_ratio {c₀ c : C}
    (hc : c ∈ d.qS.trivOpen c₀)
    (eC : Trivialization (EC →L[ℝ] ℝ)
      (π (EC →L[ℝ] ℝ) (fun y : C ↦ TangentSpace IC y →L[ℝ] ℝ)))
    [eC.IsLinear ℝ] (hceC : c ∈ eC.baseSet) (u₀ : EC)
    (v : d.AnnihilatorLine c)
    (hden : (eC (TotalSpace.mk' (EC →L[ℝ] ℝ) c (d.localAnnihilatorFrame c₀ c))).2 u₀ ≠ 0) :
    (((d.qS.associatedLineCore d.χ).localTriv c₀)
        ⟨c, (d.associatedLineFiberEquiv c).symm v⟩).2 =
      (eC (AnnihilatorLine.inclusion ⟨c, v⟩)).2 u₀ /
        (eC (TotalSpace.mk' (EC →L[ℝ] ℝ) c (d.localAnnihilatorFrame c₀ c))).2 u₀ := by
  have hspan := d.annihilatorSpace_eq_span_localAnnihilatorFrame hc
  have hw_mem : (v.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ) ∈
      Submodule.span ℝ (Set.range fun (_ : Fin 1) ↦ d.localAnnihilatorFrame c₀ c) := by
    rw [hspan]; exact v.toAnnihilator.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
  obtain ⟨r, hr_eq⟩ := hw_mem
  have hr0 : r 0 • d.localAnnihilatorFrame c₀ c =
      (v.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ) := by
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] using
      hr_eq
  have hnum_eq : (eC (AnnihilatorLine.inclusion ⟨c, v⟩)).2 u₀ =
      r 0 * (eC (TotalSpace.mk' (EC →L[ℝ] ℝ) c (d.localAnnihilatorFrame c₀ c))).2 u₀ := by
    have hlin1 := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eC hceC)
      (v.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ)
    have hlin2 := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eC hceC)
      (d.localAnnihilatorFrame c₀ c)
    change (eC ⟨c, (v.toAnnihilator : TangentSpace IC c →L[ℝ] ℝ)⟩).2 u₀ =
      r 0 * (eC ⟨c, d.localAnnihilatorFrame c₀ c⟩).2 u₀
    rw [← hlin1, ← hlin2, ← hr0, map_smul, smul_apply, smul_eq_mul]
  rw [hnum_eq, mul_div_cancel_right₀ _ hden]
  exact d.associatedLineEquiv_symm_coord hc v (r 0) hr0

private lemma contMDiffAt_localAnnihilatorFrame (c₀ : C) :
    ContMDiffAt IC (IC.prod 𝓘(ℝ, EC →L[ℝ] ℝ)) ∞
      (fun c ↦ (TotalSpace.mk' (EC →L[ℝ] ℝ) c (d.localAnnihilatorFrame c₀ c) :
        CotangentBundle IC C)) c₀ := by
  have hc₀ : c₀ ∈ d.qS.trivOpen c₀ := d.qS.mem_trivOpen_self c₀
  have hsec_U : d.qS.trivOpen c₀ ∈ 𝓝 c₀ := (d.qS.isOpen_trivOpen c₀).mem_nhds hc₀
  have hΨ : ContMDiffAt IC (IM.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun c ↦ (TotalSpace.mk' (EM →L[ℝ] ℝ) (d.qS.localSection c₀ c)
        (d.liouvilleCovector (d.qS.localSection c₀ c)) : CotangentBundle IM S)) c₀ :=
    (d.liouvilleCovector.contMDiff _).comp c₀
      ((d.qS.contMDiffOn_localSection c₀).contMDiffAt hsec_U)
  exact CotangentBundle.contMDiffAt_mk_comp_mfderiv
    (Ψ := fun c ↦ TotalSpace.mk' (EM →L[ℝ] ℝ) (d.qS.localSection c₀ c)
      (d.liouvilleCovector (d.qS.localSection c₀ c)))
    (g := id) (f := d.qS.localSection c₀) (z₀ := c₀) (fun _ ↦ rfl) hΨ contMDiffAt_id
    ((d.qS.contMDiffOn_localSection c₀).contMDiffAt hsec_U) (by simp)

omit [FiniteDimensional ℝ EC] in
private lemma contMDiffAt_cotangent_triv_eval {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    [TopologicalSpace N] [ChartedSpace HN N]
    {g : N → CotangentBundle IC C} {z₀ : N}
    (hg : ContMDiffAt IN (IC.prod 𝓘(ℝ, EC →L[ℝ] ℝ)) ∞ g z₀) (u₀ : EC) :
    ContMDiffAt IN 𝓘(ℝ, ℝ) ∞
      (fun x ↦ ((trivializationAt (EC →L[ℝ] ℝ) (fun c : C ↦ TangentSpace IC c →L[ℝ] ℝ)
        (g z₀).proj (g x)).2 u₀)) z₀ := by
  have h2 := (Bundle.contMDiffAt_totalSpace_iff.mp hg).2
  exact ((ContinuousLinearMap.apply ℝ ℝ u₀).contDiff.contMDiff.contMDiffAt).comp z₀ h2

/-- Transporting a smooth map into `TotalSpace ℝ d.AnnihilatorLine` along
`associatedLineFiberEquiv.symm` preserves smoothness. -/
theorem contMDiffAt_totalSpace_associatedLineEquiv_symm
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {f : N → TotalSpace ℝ d.AnnihilatorLine} {z₀ : N}
    (hf : ContMDiffAt IN (IC.prod 𝓘(ℝ, ℝ)) ∞ f z₀) :
    ContMDiffAt IN (IC.prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ (⟨(f x).proj, (d.associatedLineFiberEquiv (f x).proj).symm (f x).2⟩ :
        TotalSpace ℝ (d.qS.AssociatedLine d.χ))) z₀ := by
  let c₀ : C := (f z₀).proj
  have hc₀ : c₀ ∈ d.qS.trivOpen c₀ := d.qS.mem_trivOpen_self c₀
  have hproj : ContMDiffAt IN IC ∞ (fun x ↦ (f x).proj) z₀ :=
    (Bundle.contMDiff_proj d.AnnihilatorLine).contMDiffAt.comp z₀ hf
  have hincl : ContMDiffAt IN (IC.prod 𝓘(ℝ, EC →L[ℝ] ℝ)) ∞
      (fun x ↦ AnnihilatorLine.inclusion (f x)) z₀ :=
    AnnihilatorLine.contMDiffAt_iff_inclusion.mp hf
  let eC := trivializationAt (EC →L[ℝ] ℝ) (fun c : C ↦ TangentSpace IC c →L[ℝ] ℝ) c₀
  have hc₀_eC : c₀ ∈ eC.baseSet := FiberBundle.mem_baseSet_trivializationAt' c₀
  let gframe : N → CotangentBundle IC C := fun x ↦
    TotalSpace.mk' (EC →L[ℝ] ℝ) (f x).proj (d.localAnnihilatorFrame c₀ (f x).proj)
  have hframe_comp : ContMDiffAt IN (IC.prod 𝓘(ℝ, EC →L[ℝ] ℝ)) ∞ gframe z₀ :=
    (d.contMDiffAt_localAnnihilatorFrame c₀).comp z₀ hproj
  have hψ₀_ne : (eC (gframe z₀)).2 ≠ 0 := by
    intro h0
    apply d.localAnnihilatorFrame_ne_zero hc₀
    have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eC hc₀_eC)
      (d.localAnnihilatorFrame c₀ c₀)
    have hlin0 : eC.linearMapAt ℝ c₀ (d.localAnnihilatorFrame c₀ c₀) = 0 := by
      rw [hlin]; exact h0
    have hsym := congrArg (eC.symmₗ ℝ c₀) hlin0
    rwa [Trivialization.symmₗ_linearMapAt eC hc₀_eC, map_zero] at hsym
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : EC, (eC (gframe z₀)).2 u₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hψ₀_ne
    ext u; exact h u
  have hnum : ContMDiffAt IN 𝓘(ℝ, ℝ) ∞
      (fun x ↦ (eC (AnnihilatorLine.inclusion (f x))).2 u₀) z₀ :=
    contMDiffAt_cotangent_triv_eval hincl u₀
  have hden : ContMDiffAt IN 𝓘(ℝ, ℝ) ∞ (fun x ↦ (eC (gframe x)).2 u₀) z₀ :=
    contMDiffAt_cotangent_triv_eval hframe_comp u₀
  have hr : ContMDiffAt IN 𝓘(ℝ, ℝ) ∞
      (fun x ↦ (eC (AnnihilatorLine.inclusion (f x))).2 u₀ / (eC (gframe x)).2 u₀) z₀ :=
    hnum.div₀ hden hu₀
  have hden_nhds : ∀ᶠ x in 𝓝 z₀, (eC (gframe x)).2 u₀ ≠ 0 :=
    hden.continuousAt.eventually_ne hu₀
  have hU : (fun x ↦ (f x).proj) ⁻¹' d.qS.trivOpen c₀ ∈ 𝓝 z₀ :=
    hproj.continuousAt.preimage_mem_nhds ((d.qS.isOpen_trivOpen c₀).mem_nhds hc₀)
  have hUeC : (fun x ↦ (f x).proj) ⁻¹' eC.baseSet ∈ 𝓝 z₀ :=
    hproj.continuousAt.preimage_mem_nhds (eC.open_baseSet.mem_nhds hc₀_eC)
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨hproj, ?_⟩
  rw [d.qS.trivializationAt_associatedLine]
  refine hr.congr_of_eventuallyEq ?_
  filter_upwards [hU, hUeC, hden_nhds] with x hx hxeC hdenx
  exact d.associatedLineEquiv_symm_coord_ratio hx eC hxeC u₀ (f x).2 hdenx

/-- Transporting a smooth map into `TotalSpace ℝ (d.qS.AssociatedLine d.χ)` along
`associatedLineFiberEquiv` preserves smoothness. -/
theorem contMDiffAt_totalSpace_associatedLineEquiv
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {g : N → TotalSpace ℝ (d.qS.AssociatedLine d.χ)} {z₀ : N}
    (hg : ContMDiffAt IN (IC.prod 𝓘(ℝ, ℝ)) ∞ g z₀) :
    ContMDiffAt IN (IC.prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ (⟨(g x).proj, d.associatedLineFiberEquiv (g x).proj (g x).2⟩ :
        TotalSpace ℝ d.AnnihilatorLine)) z₀ := by
  rw [AnnihilatorLine.contMDiffAt_iff_inclusion]
  let c₀ := (g z₀).proj
  have hc₀ : c₀ ∈ d.qS.trivOpen c₀ := d.qS.mem_trivOpen_self c₀
  have hproj : ContMDiffAt IN IC ∞ (fun x ↦ (g x).proj) z₀ :=
    (Bundle.contMDiff_proj (d.qS.AssociatedLine d.χ)).contMDiffAt.comp z₀ hg
  have hU : (fun x ↦ (g x).proj) ⁻¹' d.qS.trivOpen c₀ ∈ 𝓝 z₀ :=
    hproj.continuousAt.preimage_mem_nhds ((d.qS.isOpen_trivOpen c₀).mem_nhds hc₀)
  let eL := (d.qS.associatedLineCore d.χ).localTriv c₀
  have hf_coord : ContMDiffAt IN 𝓘(ℝ, ℝ) ∞ (fun x ↦ (eL (g x)).2) z₀ := by
    have h2 := (Bundle.contMDiffAt_totalSpace_iff.mp hg).2
    simpa only [d.qS.trivializationAt_associatedLine] using h2
  have hsec_U : d.qS.trivOpen c₀ ∈ 𝓝 c₀ := (d.qS.isOpen_trivOpen c₀).mem_nhds hc₀
  have hΨ : ContMDiffAt IC (IM.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun c ↦ (TotalSpace.mk' (EM →L[ℝ] ℝ) (d.qS.localSection c₀ c)
        (d.liouvilleCovector (d.qS.localSection c₀ c)) : CotangentBundle IM S)) c₀ :=
    (d.liouvilleCovector.contMDiff _).comp c₀
      ((d.qS.contMDiffOn_localSection c₀).contMDiffAt hsec_U)
  have hframe_at : ContMDiffAt IC (IC.prod 𝓘(ℝ, EC →L[ℝ] ℝ)) ∞
      (fun c ↦ (TotalSpace.mk' (EC →L[ℝ] ℝ) c (d.localAnnihilatorFrame c₀ c) :
        CotangentBundle IC C)) c₀ :=
    CotangentBundle.contMDiffAt_mk_comp_mfderiv
      (Ψ := fun c ↦ TotalSpace.mk' (EM →L[ℝ] ℝ) (d.qS.localSection c₀ c)
        (d.liouvilleCovector (d.qS.localSection c₀ c)))
      (g := id) (f := d.qS.localSection c₀) (z₀ := c₀) (fun _ ↦ rfl) hΨ contMDiffAt_id
      ((d.qS.contMDiffOn_localSection c₀).contMDiffAt hsec_U) (by simp)
  have hsm : ContMDiffAt IN (IC.prod 𝓘(ℝ, EC →L[ℝ] ℝ)) ∞
      (fun x ↦ (TotalSpace.mk' (EC →L[ℝ] ℝ) (g x).proj
        ((eL (g x)).2 • d.localAnnihilatorFrame c₀ (g x).proj) : CotangentBundle IC C)) z₀ :=
    hf_coord.smul_totalSpace (hframe_at.comp z₀ hproj)
  refine hsm.congr_of_eventuallyEq ?_
  filter_upwards [hU] with x hx
  let c := (g x).proj
  have hc_base : c ∈ eL.baseSet := by
    rw [d.qS.baseSet_localTriv_associatedLineCore]; exact hx
  have hg_eq : (g x).2 = (eL ⟨c, (g x).2⟩).2 • eL.symmₗ ℝ c 1 := by
    have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) eL hc_base) (g x).2
    have hsym := congrArg (eL.symmₗ ℝ c) hlin
    rw [Trivialization.symmₗ_linearMapAt eL hc_base] at hsym
    rw [← map_smul, smul_eq_mul, mul_one]
    exact hsym
  exact CotangentBundle.ext rfl fun u ↦ by
    simp only [AnnihilatorLine.inclusion_mk]
    have hact : ((d.associatedLineFiberEquiv c (g x).2).toAnnihilator :
          TangentSpace IC c →L[ℝ] ℝ) =
        (eL (g x)).2 • d.localAnnihilatorFrame c₀ c := by
      conv_lhs => rw [hg_eq]
      rw [map_smul]
      change (eL (g x)).2 • ((d.associatedLineFiberEquiv c (eL.symmₗ ℝ c 1)).toAnnihilator :
        TangentSpace IC c →L[ℝ] ℝ) = (eL (g x)).2 • d.localAnnihilatorFrame c₀ c
      rw [d.associatedLineFiberEquiv_symmₗ_one hx]
    exact DFunLike.congr_fun hact u

/-- **Global smooth real line bundle equivalence `q_S.AssociatedLine χ ≅ 𝒟⁰`** over `id_C`. -/
def associatedLineEquivAnnihilator :
    SmoothLineBundleEquiv IC (d.qS.AssociatedLine d.χ) IC d.AnnihilatorLine where
  baseDiffeomorph := Diffeomorph.refl IC C ∞
  fiberEquiv := d.associatedLineFiberEquiv
  pullbackSectionEquiv :=
    { toFun := fun sec ↦
        ⟨fun c ↦ (d.associatedLineFiberEquiv c).symm (sec c), fun c₀ ↦
          d.contMDiffAt_totalSpace_associatedLineEquiv_symm (sec.contMDiff c₀)⟩
      invFun := fun h ↦
        ⟨fun c ↦ d.associatedLineFiberEquiv c (h c), fun c₀ ↦
          d.contMDiffAt_totalSpace_associatedLineEquiv (h.contMDiff c₀)⟩
      left_inv := fun sec ↦ ContMDiffSection.ext fun c ↦
        (d.associatedLineFiberEquiv c).apply_symm_apply (sec c)
      right_inv := fun h ↦ ContMDiffSection.ext fun c ↦
        (d.associatedLineFiberEquiv c).symm_apply_apply (h c)
      map_add' := fun s₁ s₂ ↦ ContMDiffSection.ext fun c ↦
        map_add (d.associatedLineFiberEquiv c).symm (s₁ c) (s₂ c)
      map_smul' := fun r s ↦ ContMDiffSection.ext fun c ↦
        (d.associatedLineFiberEquiv c).symm.map_smul r (s c) }
  pullbackSectionEquiv_apply _ _ := rfl

end GeometryAndBundle

end SymplecticScalingBundleData

end AnnihilatorLineSetup

end Papers.arxiv_2307_04177
