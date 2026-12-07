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

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2307_04177.ScalingReduction
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ContactType
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cogeodesic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.EulerField
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville

import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Topology.FiberBundle.Separation

/-!
# General Cotangent Bundle Examples: Spherical, Kinetic, and Linear Hamiltonians

Formalizes the general-manifold cotangent bundle examples of Bravetti, Grillo, Marrero, and Padrón,
*"Kirillov structures and reduction of Hamiltonian systems by scaling and standard symmetries"*
(`arXiv:2307.04177v3`), on canonical `TauCeti.CotangentBundle` carriers:

1. **Nominal slit cotangent bundle (`SlitCotangent IQ Q`)**: smooth open submanifold
   `T*Q \ 0_Q ⊆ T*Q` with pulled-back canonical Liouville 1-form `slitCotangentLiouvilleForm`,
   symplectic 2-form `slitCotangentSymplecticForm`, and smooth fiberwise scaling actions of
   `PosRealGroup` (`ℝ⁺`) and `ℝˣ` (`ℝ \ {0}`) satisfying `φ_s^* ω_Q = s • ω_Q`.
2. **Spherical cotangent bundle (`ex:STQ`, `eq:ST*Rn1`, `main.tex:286-319`)**:
   - Principal `PosRealGroup`-bundle quotient `slitCotangentToCosphere : T*Q \ 0_Q → S(T*Q)` onto
     `CotangentBundle.cosphereBundle IQ Q` via radial normalization.
   - Contact 1-form `η_Q = -i^* λ_Q` (`isContactForm_cosphereBundle_neg_liouville`) and Liouville
     vector field `ℒ_{Δ_Q} ω_Q = ω_Q` (`isLiouvilleVectorField_cotangentEuler`).
   - Flat Euclidean diffeomorphism `cosphereBundleEuclideanDiffeomorph` identifying
     `S(T*ℝ^{n+1})` with `ℝ^{n+1} × Sⁿ`.
3. **Kinetic energy, cogeodesic Reeb dynamics, and Jacobi restriction (`main.tex:351-362`)**:
   - Degree-2 homogeneity of `κ_g(α) = ‖α‖² / 2` (`kineticEnergy_posReal_smul`,
     `mvfderiv_kineticEnergy_euler`).
   - Identification of the Reeb vector field `ℛ_{η_Q}` (and Jacobi field `E_{η_Q} = -ℛ_{η_Q}`)
     along the inclusion `i : S(T*Q) → T*Q` with the Hamiltonian vector field `X_{κ_g}^{ω_Q}`
     (`reebVectorField_cosphereBundle_eq_hamiltonian_kineticEnergy`,
     `mfderiv_coe_reebVectorField_cosphereContactForm`).
   - Pushforward of contact Hamiltonian vector fields on `(S(T*Q), η_Q)`
     (`mfderiv_coe_contactHamiltonianVectorField_cosphereContactForm`), contact Jacobi bivector
     restriction (`mextDeriv_cosphereContactForm_contactHamiltonianVectorField`), and contact
     Jacobi bracket restriction (`jacobiBracket_cosphereContactForm_comp_coe`,
     `neg_jacobiBracket_cosphereContactForm_comp_coe`) matching
     `Π = Π_{ω_Q} - Δ_Q ∧ X_{κ_g}^{ω_Q}` and `E = X_{κ_g}^{ω_Q}`.
4. **Fiberwise-linear Hamiltonians and canonical Poisson bracket (`ex:PTQ`, `ex:projective0`,
   `main.tex:377-417, 630-684`)**:
   - Smooth fiberwise-linear Hamiltonian `Y^ℓ(α) = α(Y(π α))` (`cotangentLinearFun`,
     `slitCotangentLinearFun`) for any smooth vector field `Y ∈ 𝔛(Q)`, its `ℝˣ`-homogeneity
     (`slitCotangentLinearFun_units_smul`), local Hamiltonian vector field formula, and the
     general canonical Poisson bracket identity `{Y^ℓ, Z^ℓ}_{ω_Q} = -[Y, Z]^ℓ` on both
     `CotangentBundle IQ Q` (`poissonBracket_cotangentLinearFun`) and `SlitCotangent IQ Q`
     (`poissonBracket_slitCotangentLinearFun`).

## Main declarations

- `Papers.«arxiv-2307.04177».SlitCotangent`,
  `Papers.«arxiv-2307.04177».slitCotangentLiouvilleForm`,
  `Papers.«arxiv-2307.04177».slitCotangentSymplecticForm`,
  `Papers.«arxiv-2307.04177».isSymplectic_slitCotangentSymplecticForm`,
  `Papers.«arxiv-2307.04177».mpullback_posReal_slitCotangentSymplecticForm`,
  `Papers.«arxiv-2307.04177».mpullback_units_slitCotangentSymplecticForm`.
- `Papers.«arxiv-2307.04177».slitCotangentToCosphere`,
  `Papers.«arxiv-2307.04177».isContactForm_cosphereBundle_neg_liouville`,
  `Papers.«arxiv-2307.04177».isLiouvilleVectorField_cotangentEuler`,
  `Papers.«arxiv-2307.04177».cosphereBundleEuclideanDiffeomorph`.
- `Papers.«arxiv-2307.04177».kineticEnergy_posReal_smul`,
  `Papers.«arxiv-2307.04177».mvfderiv_kineticEnergy_euler`,
  `Papers.«arxiv-2307.04177».reebVectorField_cosphereBundle_eq_hamiltonian_kineticEnergy`,
  `Papers.«arxiv-2307.04177».mfderiv_coe_reebVectorField_cosphereContactForm`,
  `Papers.«arxiv-2307.04177».mfderiv_coe_contactHamiltonianVectorField_cosphereContactForm`,
  `Papers.«arxiv-2307.04177».mextDeriv_cosphereContactForm_contactHamiltonianVectorField`,
  `Papers.«arxiv-2307.04177».jacobiBracket_cosphereContactForm_comp_coe`,
  `Papers.«arxiv-2307.04177».neg_jacobiBracket_cosphereContactForm_comp_coe`.
- `Papers.«arxiv-2307.04177».cotangentLinearFun`,
  `Papers.«arxiv-2307.04177».slitCotangentLinearFun`,
  `Papers.«arxiv-2307.04177».slitCotangentLinearFun_units_smul`,
  `Papers.«arxiv-2307.04177».hamiltonianVectorField_cotangentLinearFun`,
  `Papers.«arxiv-2307.04177».poissonBracket_cotangentLinearFun`,
  `Papers.«arxiv-2307.04177».poissonBracket_slitCotangentLinearFun`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 1. Nominal slit cotangent bundle `T*Q \ 0_Q` and fiberwise scaling actions -/

section SlitCotangentDef

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]

/-- The set of nonzero covectors `{z ∈ T*Q | z.2 ≠ 0}` is open in `CotangentBundle IQ Q`. -/
theorem isOpen_slitCotangent_set (IQ : ModelWithCorners ℝ EQ HQ) (Q : Type*)
    [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ 1 Q] :
    IsOpen {z : CotangentBundle IQ Q | z.2 ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  let e := trivializationAt (EQ →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace IQ x →L[ℝ] ℝ) z₀.proj
  have hz₀_src : z₀ ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hcont : ContinuousAt (fun z : CotangentBundle IQ Q ↦ (e z).2) z₀ :=
    (e.continuousOn.snd.continuousAt (e.open_source.mem_nhds hz₀_src))
  have hne : (e z₀).2 ≠ 0 := by
    intro h0
    apply hz₀
    have hb : z₀.proj ∈ e.baseSet := e.mem_source.mp hz₀_src
    have hclm := e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb z₀.2
    have hsymm := e.symmL_continuousLinearMapAt (R := ℝ) hb z₀.2
    have hz₀_mk : (⟨z₀.proj, z₀.2⟩ : CotangentBundle IQ Q) = z₀ := rfl
    rw [hclm, hz₀_mk, h0, map_zero] at hsymm
    exact hsymm.symm
  have hnhds : {z : CotangentBundle IQ Q | (e z).2 ≠ 0} ∈ 𝓝 z₀ :=
    hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hne)
  filter_upwards [e.open_source.mem_nhds hz₀_src, hnhds] with z hz_src hz_ne
  intro hz0
  apply hz_ne
  have hb : z.proj ∈ e.baseSet := e.mem_source.mp hz_src
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb z.2, hz0, map_zero]

/-- The slit cotangent bundle `T*Q \ 0_Q`, packaged as a nominal structure wrapping nonzero
covectors in `CotangentBundle IQ Q`. -/
@[ext]
structure SlitCotangent (IQ : ModelWithCorners ℝ EQ HQ) (Q : Type*)
    [TopologicalSpace Q] [ChartedSpace HQ Q] where
  /-- Underlying covector in `CotangentBundle IQ Q`. -/
  val : CotangentBundle IQ Q
  /-- Non-vanishing of the fiber covector component. -/
  ne_zero : val.2 ≠ 0

namespace SlitCotangent

variable {IQ : ModelWithCorners ℝ EQ HQ} {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]

/-- Fiberwise scaling action of `PosRealGroup` (`ℝ⁺`) on `SlitCotangent IQ Q`. -/
instance instMulActionPosReal : MulAction PosRealGroup (SlitCotangent IQ Q) where
  smul s z := ⟨TotalSpace.mk' (EQ →L[ℝ] ℝ) z.val.proj (s.val • z.val.2),
    smul_ne_zero s.pos.ne' z.ne_zero⟩
  one_smul z := SlitCotangent.ext (CotangentBundle.ext rfl fun v ↦ one_smul ℝ (z.val.2 v))
  mul_smul s t z := SlitCotangent.ext (CotangentBundle.ext rfl fun v ↦
    mul_smul s.val t.val (z.val.2 v))

@[simp] theorem val_posReal_smul (s : PosRealGroup) (z : SlitCotangent IQ Q) :
    (s • z).val = TotalSpace.mk' (EQ →L[ℝ] ℝ) z.val.proj (s.val • z.val.2) := by rfl

/-- Fiberwise scaling action of `ℝˣ` (`ℝ \ {0}`) on `SlitCotangent IQ Q`. -/
instance instMulActionUnits : MulAction ℝˣ (SlitCotangent IQ Q) where
  smul s z := ⟨TotalSpace.mk' (EQ →L[ℝ] ℝ) z.val.proj ((s : ℝ) • z.val.2),
    smul_ne_zero s.ne_zero z.ne_zero⟩
  one_smul z := SlitCotangent.ext (CotangentBundle.ext rfl fun v ↦ one_smul ℝ (z.val.2 v))
  mul_smul s t z := SlitCotangent.ext (CotangentBundle.ext rfl fun v ↦
    mul_smul (s : ℝ) (t : ℝ) (z.val.2 v))

@[simp] theorem val_units_smul (s : ℝˣ) (z : SlitCotangent IQ Q) :
    (s • z).val = TotalSpace.mk' (EQ →L[ℝ] ℝ) z.val.proj ((s : ℝ) • z.val.2) := by rfl

section ManifoldInstances

variable [IsManifold IQ 1 Q]

/-- Subspace topology on `SlitCotangent IQ Q` induced by the inclusion `SlitCotangent.val`. -/
instance instTopologicalSpace : TopologicalSpace (SlitCotangent IQ Q) :=
  TopologicalSpace.induced SlitCotangent.val inferInstance

private def equivSubtype :
    SlitCotangent IQ Q ≃ₜ {z : CotangentBundle IQ Q // z.2 ≠ 0} where
  toFun z := ⟨z.val, z.ne_zero⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_induced_dom

/-- The canonical inclusion `SlitCotangent.val : T*Q \ 0_Q → T*Q` is an open embedding. -/
theorem isOpenEmbedding_val :
    Topology.IsOpenEmbedding (SlitCotangent.val : SlitCotangent IQ Q → CotangentBundle IQ Q) := by
  have heq : (SlitCotangent.val : SlitCotangent IQ Q → CotangentBundle IQ Q) =
      Subtype.val ∘ equivSubtype := rfl
  rw [heq]
  exact (isOpen_slitCotangent_set IQ Q).isOpenEmbedding_subtypeVal.comp
    equivSubtype.isOpenEmbedding

/-- The canonical inclusion `SlitCotangent.val` is a local homeomorphism. -/
theorem isLocalHomeomorph_val :
    IsLocalHomeomorph (SlitCotangent.val : SlitCotangent IQ Q → CotangentBundle IQ Q) :=
  isOpenEmbedding_val.isLocalHomeomorph

/-- Charted-space atlas on `SlitCotangent IQ Q` pulled back from `CotangentBundle IQ Q`. -/
instance instChartedSpace :
    ChartedSpace (ModelProd HQ (EQ →L[ℝ] ℝ)) (SlitCotangent IQ Q) :=
  isLocalHomeomorph_val.chartedSpaceComap

/-- Hausdorff separation on `SlitCotangent IQ Q` inherited from a Hausdorff base manifold `Q`. -/
instance instT2Space [T2Space Q] : T2Space (SlitCotangent IQ Q) :=
  isOpenEmbedding_val.t2Space

/-- `SlitCotangent IQ Q` is boundaryless whenever the base model `IQ` is boundaryless. -/
instance instBoundarylessManifold [IQ.Boundaryless] :
    BoundarylessManifold (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (SlitCotangent IQ Q) :=
  inferInstance

/-- A map into `SlitCotangent IQ Q` is smooth if and only if its composition with
`SlitCotangent.val` into `CotangentBundle IQ Q` is smooth. -/
theorem contMDiff_iff {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {f : M → SlitCotangent IQ Q} :
    ContMDiff IM (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ f ↔
      ContMDiff IM (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ (SlitCotangent.val ∘ f) := by
  rw [isLocalHomeomorph_val.contMDiff_chartedSpaceComap_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isOpenEmbedding_val.isInducing.continuous_iff.mpr h.continuous, h⟩⟩

end ManifoldInstances

section SmoothInstances

variable [IsManifold IQ ∞ Q]

/-- Smooth manifold structure on `SlitCotangent IQ Q`. -/
instance instIsManifold :
    IsManifold (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ (SlitCotangent IQ Q) :=
  isLocalHomeomorph_val.isManifold_chartedSpaceComap

/-- The inclusion `SlitCotangent.val : T*Q \ 0_Q → T*Q` is smooth. -/
theorem contMDiff_val :
    ContMDiff (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞
      (SlitCotangent.val : SlitCotangent IQ Q → CotangentBundle IQ Q) :=
  isLocalHomeomorph_val.contMDiff_chartedSpaceComap

/-- The inclusion `SlitCotangent.val : T*Q \ 0_Q → T*Q` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_val :
    IsLocalDiffeomorph (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞
      (SlitCotangent.val : SlitCotangent IQ Q → CotangentBundle IQ Q) :=
  isLocalHomeomorph_val.isLocalDiffeomorph_chartedSpaceComap

/-- Smoothness of the `PosRealGroup` fiberwise scaling action on `SlitCotangent IQ Q`. -/
instance instContMDiffSMulPosReal :
    ContMDiffSMul 𝓘(ℝ, ℝ) (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ PosRealGroup (SlitCotangent IQ Q) where
  contMDiff_smul :=
    contMDiff_iff.mpr <|
      (PosRealGroup.contMDiff_val.comp contMDiff_fst).smul_totalSpace
        (contMDiff_val.comp contMDiff_snd)

/-- Smoothness of constant `PosRealGroup` fiberwise scaling on `SlitCotangent IQ Q`. -/
instance instContMDiffConstSMulPosReal :
    ContMDiffConstSMul (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ PosRealGroup (SlitCotangent IQ Q) :=
  ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s⟩

/-- Smoothness of the `ℝˣ` fiberwise scaling action on `SlitCotangent IQ Q`. -/
instance instContMDiffSMulUnits :
    ContMDiffSMul 𝓘(ℝ, ℝ) (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ ℝˣ (SlitCotangent IQ Q) where
  contMDiff_smul :=
    contMDiff_iff.mpr <|
      (Units.contMDiff_val.comp contMDiff_fst).smul_totalSpace
        (contMDiff_val.comp contMDiff_snd)

/-- Smoothness of constant `ℝˣ` fiberwise scaling on `SlitCotangent IQ Q`. -/
instance instContMDiffConstSMulUnits :
    ContMDiffConstSMul (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ ℝˣ (SlitCotangent IQ Q) :=
  ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s⟩

/-- At every point of `SlitCotangent IQ Q`, the differential of `SlitCotangent.val` is
bijective. -/
theorem mfderiv_val_bijective (z : SlitCotangent IQ Q) :
    Function.Bijective
      (mfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
        (SlitCotangent.val : SlitCotangent IQ Q → CotangentBundle IQ Q) z) :=
  ((isLocalDiffeomorph_val z).mfderivToContinuousLinearEquiv (by simp)).bijective

end SmoothInstances

end SlitCotangent

end SlitCotangentDef

section SlitCotangentForms

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  (IQ : ModelWithCorners ℝ EQ HQ) (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q]
  [IsManifold IQ ∞ Q]

/-- Canonical Liouville 1-form `λ_Q` restricted to the slit cotangent bundle `T*Q \ 0_Q`. -/
def slitCotangentLiouvilleForm :
    SmoothForm (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (SlitCotangent IQ Q) ℝ 1 :=
  SmoothForm.mpullback SlitCotangent.val SlitCotangent.contMDiff_val
    (CotangentBundle.liouvilleForm IQ Q)

/-- Canonical symplectic 2-form `ω_Q = -dλ_Q` restricted to the slit cotangent bundle
`T*Q \ 0_Q`. -/
def slitCotangentSymplecticForm :
    SmoothTwoForm (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (SlitCotangent IQ Q) :=
  SmoothForm.mpullback SlitCotangent.val SlitCotangent.contMDiff_val
    (CotangentBundle.symplecticForm IQ Q)

theorem slitCotangentSymplecticForm_eq_mpullback :
    slitCotangentSymplecticForm IQ Q =
      SmoothForm.mpullback SlitCotangent.val SlitCotangent.contMDiff_val
        (CotangentBundle.symplecticForm IQ Q) := by rfl

/-- Exactness of the canonical symplectic 2-form on `SlitCotangent IQ Q`: `ω_Q = -dλ_Q`. -/
theorem slitCotangentSymplecticForm_eq_neg_mextDerivₗ :
    slitCotangentSymplecticForm IQ Q =
      -mextDerivₗ (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 1 (slitCotangentLiouvilleForm IQ Q) := by
  rw [slitCotangentSymplecticForm, CotangentBundle.symplecticForm_eq_neg_mextDerivₗ, map_neg,
    ← SmoothForm.mextDerivₗ_mpullback, slitCotangentLiouvilleForm]

/-- The restricted canonical symplectic 2-form on `SlitCotangent IQ Q` is closed and
nondegenerate. -/
theorem isSymplectic_slitCotangentSymplecticForm :
    (slitCotangentSymplecticForm IQ Q).IsSymplectic where
  isClosed := (CotangentBundle.isSymplectic_symplecticForm (I := IQ) (M := Q)).isClosed.mpullback
    SlitCotangent.val SlitCotangent.contMDiff_val
  isNondegenerate := by
    rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro z v hv
    have hbij := SlitCotangent.mfderiv_val_bijective (IQ := IQ) (Q := Q) z
    apply hbij.1
    rw [map_zero]
    apply (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp
      (CotangentBundle.isSymplectic_symplecticForm (I := IQ) (M := Q)).isNondegenerate) z.val
    intro w
    obtain ⟨u, rfl⟩ := hbij.2 w
    have h := hv u
    rwa [slitCotangentSymplecticForm, SmoothForm.eval₂_mpullback] at h

/-- Pointwise rescaling of the Liouville 1-form under fiberwise scaling by any nonzero scalar. -/
private theorem mpullback_scale_slitCotangentLiouvilleForm
    {φ : SlitCotangent IQ Q → SlitCotangent IQ Q}
    (hφ : ContMDiff (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ φ) (c : ℝ)
    (hscale : ∀ z, (φ z).val = TotalSpace.mk' (EQ →L[ℝ] ℝ) z.val.proj (c • z.val.2)) :
    SmoothForm.mpullback φ hφ (slitCotangentLiouvilleForm IQ Q) =
      c • slitCotangentLiouvilleForm IQ Q := by
  apply Subtype.ext
  funext z
  rw [slitCotangentLiouvilleForm, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  exact CotangentBundle.mpullback_liouvilleForm_apply_of_eq_smul
    (SlitCotangent.contMDiff_val.comp hφ) SlitCotangent.contMDiff_val (fun _ ↦ c) hscale z

/-- Homogeneity of the Liouville 1-form under the `PosRealGroup` scaling action:
`φ_s^* λ_Q = s • λ_Q`. -/
theorem mpullback_posReal_slitCotangentLiouvilleForm (s : PosRealGroup) :
    SmoothForm.mpullback (fun z : SlitCotangent IQ Q ↦ s • z)
        (contMDiff_const_smul (I := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (n := ∞) s)
        (slitCotangentLiouvilleForm IQ Q) =
      s.val • slitCotangentLiouvilleForm IQ Q :=
  mpullback_scale_slitCotangentLiouvilleForm IQ Q _ s.val fun _ ↦ rfl

/-- Homogeneity of the canonical symplectic 2-form under the `PosRealGroup` scaling action:
`φ_s^* ω_Q = s • ω_Q`. -/
theorem mpullback_posReal_slitCotangentSymplecticForm (s : PosRealGroup) :
    SmoothForm.mpullback (fun z : SlitCotangent IQ Q ↦ s • z)
        (contMDiff_const_smul (I := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (n := ∞) s)
        (slitCotangentSymplecticForm IQ Q) =
      s.val • slitCotangentSymplecticForm IQ Q := by
  rw [slitCotangentSymplecticForm_eq_neg_mextDerivₗ, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_posReal_slitCotangentLiouvilleForm, map_smul, smul_neg]

/-- Homogeneity of the Liouville 1-form under the `ℝˣ` scaling action: `φ_s^* λ_Q = s • λ_Q`. -/
theorem mpullback_units_slitCotangentLiouvilleForm (s : ℝˣ) :
    SmoothForm.mpullback (fun z : SlitCotangent IQ Q ↦ s • z)
        (contMDiff_const_smul (I := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (n := ∞) s)
        (slitCotangentLiouvilleForm IQ Q) =
      (s : ℝ) • slitCotangentLiouvilleForm IQ Q :=
  mpullback_scale_slitCotangentLiouvilleForm IQ Q _ (s : ℝ) fun _ ↦ rfl

/-- Homogeneity of the canonical symplectic 2-form under the `ℝˣ` scaling action:
`φ_s^* ω_Q = s • ω_Q`. -/
theorem mpullback_units_slitCotangentSymplecticForm (s : ℝˣ) :
    SmoothForm.mpullback (fun z : SlitCotangent IQ Q ↦ s • z)
        (contMDiff_const_smul (I := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (n := ∞) s)
        (slitCotangentSymplecticForm IQ Q) =
      (s : ℝ) • slitCotangentSymplecticForm IQ Q := by
  rw [slitCotangentSymplecticForm_eq_neg_mextDerivₗ, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_units_slitCotangentLiouvilleForm, map_smul, smul_neg]

/-- The Euler vector field `Δ_Q` of the cotangent bundle is a Liouville vector field for the
canonical symplectic 2-form: `ℒ_{Δ_Q} ω_Q = ω_Q`. -/
theorem isLiouvilleVectorField_cotangentEuler :
    IsLiouvilleVectorField (CotangentBundle.symplecticForm IQ Q).1
      (vectorBundleEulerField IQ) :=
  CotangentBundle.isLiouvilleVectorField_vectorBundleEulerField

/-- Restricting smooth Hamiltonians along `SlitCotangent.val` intertwines the canonical Poisson
brackets of `CotangentBundle IQ Q` and `SlitCotangent IQ Q`. -/
theorem slitCotangentSymplecticForm_poissonBracket_comp_val [FiniteDimensional ℝ EQ]
    {F G : CotangentBundle IQ Q → ℝ} (z : SlitCotangent IQ Q)
    (hF : MDifferentiableAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ) F z.val)
    (hG : MDifferentiableAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ) G z.val) :
    (slitCotangentSymplecticForm IQ Q).poissonBracket (F ∘ SlitCotangent.val)
        (G ∘ SlitCotangent.val) z =
      (CotangentBundle.symplecticForm IQ Q).poissonBracket F G z.val := by
  have hbij := SlitCotangent.mfderiv_val_bijective (IQ := IQ) (Q := Q) z
  have hval_diff : MDifferentiableAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
      (SlitCotangent.val : SlitCotangent IQ Q → CotangentBundle IQ Q) z :=
    (SlitCotangent.contMDiff_val z).mdifferentiableAt (by simp)
  have hham (H : CotangentBundle IQ Q → ℝ)
      (hH : MDifferentiableAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ) H z.val) :
      mfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
        (SlitCotangent.val : SlitCotangent IQ Q → CotangentBundle IQ Q) z
        ((slitCotangentSymplecticForm IQ Q).hamiltonianVectorField (H ∘ SlitCotangent.val) z) =
        (CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField H z.val := by
    apply ((CotangentBundle.isSymplectic_symplecticForm
      (I := IQ) (M := Q)).isNondegenerate.isInvertible_flat z.val).injective
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨u, rfl⟩ := hbij.2 w
    rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply,
      (CotangentBundle.isSymplectic_symplecticForm
        (I := IQ) (M := Q)).isNondegenerate.eval₂_hamiltonianVectorField,
      ← mvfderiv_comp_apply z hH hval_diff u]
    have hlhs :=
      (isSymplectic_slitCotangentSymplecticForm IQ Q).isNondegenerate.eval₂_hamiltonianVectorField
        (H ∘ SlitCotangent.val) z u
    rw [slitCotangentSymplecticForm, SmoothForm.eval₂_mpullback] at hlhs
    exact hlhs
  rw [SmoothTwoForm.poissonBracket_def, SmoothTwoForm.poissonBracket_def]
  have hmp := SmoothForm.eval₂_mpullback SlitCotangent.val SlitCotangent.contMDiff_val
    (CotangentBundle.symplecticForm IQ Q) z
    ((slitCotangentSymplecticForm IQ Q).hamiltonianVectorField (F ∘ SlitCotangent.val) z)
    ((slitCotangentSymplecticForm IQ Q).hamiltonianVectorField (G ∘ SlitCotangent.val) z)
  change SmoothBundleForm.eval₂
      (SmoothForm.mpullback SlitCotangent.val SlitCotangent.contMDiff_val
        (CotangentBundle.symplecticForm IQ Q)) z _ _ = _
  rw [hmp, hham F hF, hham G hG]

end SlitCotangentForms

/-! ### 2. Spherical cotangent bundle `S(T*Q)` of a Riemannian manifold -/

section SphericalCotangentBasic

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q]
  [RiemannianBundle (fun x : Q ↦ TangentSpace IQ x)]

/-- Radial normalization map `T*Q \ 0_Q → S(T*Q)`, `α ↦ ‖α‖⁻¹ • α`. -/
@[expose] def slitCotangentNormalize (z : SlitCotangent IQ Q) :
    CotangentBundle.cosphereBundle IQ Q :=
  ⟨TotalSpace.mk' (EQ →L[ℝ] ℝ) z.val.proj (‖z.val.2‖⁻¹ • z.val.2), by
    rw [CotangentBundle.mem_cosphereBundle]
    have hsmul := (NormedSpace.toNormSMulClass (𝕜 := ℝ)
      (E := TangentSpace IQ z.val.proj →L[ℝ] ℝ)).norm_smul (‖z.val.2‖⁻¹) z.val.2
    rw [hsmul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ ((norm_ne_zero_iff (a := z.val.2)).mpr z.ne_zero)]⟩

@[simp] theorem coe_slitCotangentNormalize (z : SlitCotangent IQ Q) :
    (slitCotangentNormalize IQ Q z : CotangentBundle IQ Q) =
      TotalSpace.mk' (EQ →L[ℝ] ℝ) z.val.proj (‖z.val.2‖⁻¹ • z.val.2) := rfl

/-- Radial normalization is invariant under positive fiberwise scaling. -/
theorem slitCotangentNormalize_posReal_smul (s : PosRealGroup) (z : SlitCotangent IQ Q) :
    slitCotangentNormalize IQ Q (s • z) = slitCotangentNormalize IQ Q z := by
  refine Subtype.ext <| CotangentBundle.ext rfl fun v ↦ ?_
  have hnorm : ‖s.val • z.val.2‖ = s.val * ‖z.val.2‖ := by
    have hsmul := (NormedSpace.toNormSMulClass (𝕜 := ℝ)
      (E := TangentSpace IQ z.val.proj →L[ℝ] ℝ)).norm_smul s.val z.val.2
    rw [hsmul, Real.norm_of_nonneg s.pos.le]
  have hcoeff : (s.val * ‖z.val.2‖)⁻¹ * s.val = ‖z.val.2‖⁻¹ := by
    have hs : s.val ≠ 0 := s.pos.ne'
    field_simp
  change (‖s.val • z.val.2‖⁻¹ • (s.val • z.val.2)) v = (‖z.val.2‖⁻¹ • z.val.2) v
  rw [hnorm, smul_smul, hcoeff]

/-- Smoothness of the Riemannian covector norm `z ↦ ‖z.val.2‖` on `SlitCotangent IQ Q`. -/
theorem contMDiff_slitCotangent_norm [FiniteDimensional ℝ EQ] [IsManifold IQ ∞ Q]
    [IsContMDiffRiemannianBundle IQ ∞ EQ (fun x : Q ↦ TangentSpace IQ x)] :
    ContMDiff (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun z : SlitCotangent IQ Q ↦ ‖z.val.2‖) := fun z ↦ by
  have : IsManifold IQ (∞ + 1) Q := IsManifold.of_le (n := ∞) (by simp)
  exact (CotangentBundle.contMDiffAt_norm_snd (n := ∞) z.ne_zero).comp z
    (SlitCotangent.contMDiff_val z)

end SphericalCotangentBasic

section SphericalCotangent

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ) [IQ.Boundaryless]
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  [RiemannianBundle (fun x : Q ↦ TangentSpace IQ x)]
  [IsContMDiffRiemannianBundle IQ ∞ EQ (fun x : Q ↦ TangentSpace IQ x)]

/-- Smoothness of the radial normalization map `T*Q \ 0_Q → S(T*Q)`. -/
theorem contMDiff_slitCotangentNormalize :
    ContMDiff (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
      𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ) ∞
      (slitCotangentNormalize IQ Q) := by
  have hn := contMDiff_slitCotangent_norm IQ Q
  have hinv : ContMDiff (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun z : SlitCotangent IQ Q ↦ ‖z.val.2‖⁻¹) := fun z ↦
    (hn z).inv₀ ((norm_ne_zero_iff (a := z.val.2)).mpr z.ne_zero)
  have hval : ContMDiff (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞
      (fun z : SlitCotangent IQ Q ↦ (slitCotangentNormalize IQ Q z : CotangentBundle IQ Q)) :=
    hinv.smul_totalSpace SlitCotangent.contMDiff_val
  exact (ContMDiff.iff_comp_isImmersion
    CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.isImmersion).mpr
    ⟨hval.continuous.subtype_mk _, hval⟩

/-- The principal `PosRealGroup`-bundle quotient `T*Q \ 0_Q → S(T*Q)` onto the spherical cotangent
bundle of a Riemannian manifold, with global smooth section `S(T*Q) ↪ T*Q \ 0_Q` and radial norm
trivialization `z ↦ ‖z‖`. -/
def slitCotangentToCosphere :
    SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (SlitCotangent IQ Q)
      𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
      (CotangentBundle.cosphereBundle IQ Q) := by
  let σ : CotangentBundle.cosphereBundle IQ Q → SlitCotangent IQ Q :=
    fun z ↦ ⟨z.1, CotangentBundle.snd_ne_zero_of_mem_cosphereBundle z.2⟩
  have hσ : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
      (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ σ :=
    SlitCotangent.contMDiff_iff.mpr CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff
  have hproj_σ : ∀ z : CotangentBundle.cosphereBundle IQ Q,
      slitCotangentNormalize IQ Q (σ z) = z := fun z ↦
    Subtype.ext <| CotangentBundle.ext rfl fun v ↦ by
      change (‖z.1.2‖⁻¹ • z.1.2) v = z.1.2 v
      rw [CotangentBundle.mem_cosphereBundle.mp z.2, inv_one, one_smul]
  let τ : SlitCotangent IQ Q → PosRealGroup :=
    fun z ↦ ⟨‖z.val.2‖, (norm_pos_iff (a := z.val.2)).mpr z.ne_zero⟩
  have hτ : ContMDiff (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞ τ :=
    ContMDiff.of_comp_isOpenEmbedding PosRealGroup.isOpenEmbedding_val
      (contMDiff_slitCotangent_norm IQ Q)
  have hτ_mul : ∀ z : SlitCotangent IQ Q, τ z • σ (slitCotangentNormalize IQ Q z) = z := fun z ↦
    SlitCotangent.ext <| CotangentBundle.ext rfl fun v ↦ by
      change (‖z.val.2‖ • (‖z.val.2‖⁻¹ • z.val.2)) v = z.val.2 v
      rw [smul_smul, mul_inv_cancel₀ ((norm_ne_zero_iff (a := z.val.2)).mpr z.ne_zero), one_smul]
  exact
    { proj := slitCotangentNormalize IQ Q
      contMDiff_proj := contMDiff_slitCotangentNormalize IQ Q
      surjective_proj := fun z ↦ ⟨σ z, hproj_σ z⟩
      proj_smul := slitCotangentNormalize_posReal_smul IQ Q
      exists_smul_eq := fun {x y} h ↦
        ⟨τ y * (τ x)⁻¹, by rw [mul_smul, inv_smul_eq_iff.mpr (hτ_mul x).symm, h, hτ_mul y]⟩
      smul_injective := fun {s₁ s₂ z} h ↦ by
        apply PosRealGroup.ext
        have h2 : s₁.val • z.val.2 = s₂.val • z.val.2 := by
          have := congrArg (fun w : SlitCotangent IQ Q ↦ w.val) h
          exact eq_of_heq (TotalSpace.mk.inj this).2
        exact smul_left_injective ℝ z.ne_zero h2
      exists_local_section := fun b ↦
        ⟨Set.univ, σ, isOpen_univ, Set.mem_univ b, hσ.contMDiffOn, fun k _ ↦ hproj_σ k,
          τ, hτ.contMDiffOn, fun x _ ↦ hτ_mul x⟩ }

@[simp] theorem slitCotangentToCosphere_proj :
    (slitCotangentToCosphere IQ Q).proj = slitCotangentNormalize IQ Q := by rfl

/-- The canonical contact 1-form `η_Q = -i^* λ_Q` on the spherical cotangent bundle `S(T*Q)`. -/
def cosphereContactForm :
    SmoothForm 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
      (CotangentBundle.cosphereBundle IQ Q) ℝ 1 :=
  SmoothForm.mpullback (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q)
    CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff
    (-CotangentBundle.liouvilleForm IQ Q)

/-- The 1-form `η_Q = -i^* λ_Q` is a smooth contact 1-form on the spherical cotangent bundle
`S(T*Q)`. -/
theorem isContactForm_cosphereBundle_neg_liouville :
    (cosphereContactForm IQ Q).IsContactForm :=
  CotangentBundle.isContactForm_mpullback_neg_liouvilleForm_cosphereBundle

/-- Every smooth `PosRealGroup`-homogeneous Hamiltonian `H` on `SlitCotangent IQ Q` defines a
symplectic scaling action on `(T*Q \ 0_Q, ω_Q)` reducing onto `S(T*Q)`. -/
theorem isSymplecticScalingAction_slitCotangentToCosphere
    (H : C^∞⟮IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ), SlitCotangent IQ Q; ℝ⟯)
    (hH : H ∈ SmoothPrincipalQuotient.homogeneousFunctions
      (IP := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (P := SlitCotangent IQ Q) posRealCharacter) :
    IsSymplecticScalingAction (slitCotangentToCosphere IQ Q) posRealCharacter
      (slitCotangentSymplecticForm IQ Q) H where
  isSymplectic := isSymplectic_slitCotangentSymplecticForm IQ Q
  mpullback_symplectic := fun s ↦ by
    simpa [posRealCharacter_eval] using mpullback_posReal_slitCotangentSymplecticForm IQ Q s
  hamiltonian_mem := hH

end SphericalCotangent

section FlatEuclideanCosphere

/-- On a real normed space `E`, the inverse tangent bundle trivialization at any point `a` agrees
at every `x` with `(NormedSpace.fromTangentSpace x).symm`. -/
private lemma symmL_trivializationAt_model_space {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a x : E) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).symmL ℝ x v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v := by
  have htriv := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) (x₀ := a) (x := x)
    (mem_chart_source E a)
  rw [htriv]
  have heq : extChartAt 𝓘(ℝ, E) a = PartialEquiv.refl E := extChartAt_model_space_eq_id ℝ a
  rw [heq]
  simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, modelWithCornersSelf_coe, Set.range_id,
    mfderivWithin_univ]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id x v = _
  rw [mfderiv_id]
  rfl

/-- Auxiliary norm equality between a covector on `TangentSpace 𝓘(ℝ, E) q` (equipped with the flat
Riemannian metric) and the corresponding continuous linear functional on `E`. -/
private lemma opNorm_fromTangentSpace_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q : E) (p : TangentSpace 𝓘(ℝ, E) q →L[ℝ] ℝ) :
    ‖p.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm.toContinuousLinearMap‖ = ‖p‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun v ↦ ?_
    have hnorm : ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm v‖ = ‖v‖ := by
      rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
    simpa [hnorm] using p.le_opNorm ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm v)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hnorm : ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) q v‖ = ‖v‖ :=
      (norm_tangentSpace_vectorSpace (x := q) (v := v)).symm
    let p' := p.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm.toContinuousLinearMap
    have happ := p'.le_opNorm (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v)
    simpa [p', hnorm] using happ

/-- Auxiliary norm equality between a functional `f : E →L[ℝ] ℝ` pulled back to
`TangentSpace 𝓘(ℝ, E) q` and `f` itself. -/
private lemma opNorm_comp_fromTangentSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q : E) (f : E →L[ℝ] ℝ) :
    ‖f.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toContinuousLinearMap‖ = ‖f‖ := by
  have h := opNorm_fromTangentSpace_symm q
    (f.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toContinuousLinearMap)
  have hcomp :
      (f.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toContinuousLinearMap).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm.toContinuousLinearMap = f := by
    ext v; simp
  rw [hcomp] at h
  exact h.symm

/-- Global smooth diffeomorphism identifying the spherical cotangent bundle of flat Euclidean space
`ℝ^{n+1}` with `ℝ^{n+1} × Sⁿ`. -/
def cosphereBundleEuclideanDiffeomorph (n : ℕ) :
    CotangentBundle.cosphereBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) ≃ₘ⟮
      𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)) ×
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) - 1) → ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))).prod (𝓡 n)⟯
    (EuclideanSpace ℝ (Fin (n + 1)) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let toE : CotangentBundle 𝓘(ℝ, E) E → E :=
    fun z ↦ (InnerProductSpace.toDual ℝ E).symm
      (z.2.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj).symm.toContinuousLinearMap)
  have htoE_norm : ∀ z : CotangentBundle 𝓘(ℝ, E) E, ‖toE z‖ = ‖z.2‖ := fun z ↦ by
    simp only [toE, LinearIsometryEquiv.norm_map, opNorm_fromTangentSpace_symm]
  have htoE_smooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E) ∞ toE := by
    have hsnd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
        (fun z : CotangentBundle 𝓘(ℝ, E) E ↦
          z.2.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj).symm.toContinuousLinearMap) := by
      intro z₀
      have hcoord := ((contMDiffAt_hom_bundle (IB := 𝓘(ℝ, E)) (n := ∞)
        (id : CotangentBundle 𝓘(ℝ, E) E → _)).mp (contMDiffAt_id (x := z₀))).2
      refine hcoord.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      ext v
      simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_apply, id_eq]
      exact congrArg z.2 (symmL_trivializationAt_model_space z₀.proj z.proj v).symm
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.contMDiff.comp hsnd
  let toFun : CotangentBundle.cosphereBundle 𝓘(ℝ, E) E → E × Metric.sphere (0 : E) 1 :=
    fun z ↦ (z.1.proj, ⟨toE z.1, by
      rw [Metric.mem_sphere, dist_zero_right, htoE_norm,
        CotangentBundle.mem_cosphereBundle.mp z.2]⟩)
  let invFun : E × Metric.sphere (0 : E) 1 → CotangentBundle.cosphereBundle 𝓘(ℝ, E) E :=
    fun p ↦ ⟨TotalSpace.mk' (E →L[ℝ] ℝ) p.1
      ((InnerProductSpace.toDual ℝ E (p.2 : E)).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).toContinuousLinearMap), by
      rw [CotangentBundle.mem_cosphereBundle, opNorm_comp_fromTangentSpace,
        LinearIsometryEquiv.norm_map]
      simp⟩
  have htoFun_smooth :
      ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ)
        (𝓘(ℝ, E).prod (𝓡 n)) ∞ toFun := by
    refine ((Bundle.contMDiff_proj _).comp
      CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff).prodMk ?_
    exact (htoE_smooth.comp
      CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff).codRestrict_sphere _
  have hinvFun_val_smooth :
      ContMDiff (𝓘(ℝ, E).prod (𝓡 n)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun p : E × Metric.sphere (0 : E) 1 ↦ (invFun p : CotangentBundle 𝓘(ℝ, E) E)) := by
    intro p₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_fst, ?_⟩
    have hdual : ContMDiffAt (𝓘(ℝ, E).prod (𝓡 n)) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
        (fun p : E × Metric.sphere (0 : E) 1 ↦ InnerProductSpace.toDual ℝ E (p.2 : E)) p₀ :=
      ((InnerProductSpace.toDual ℝ E).toContinuousLinearMap.contDiff.contMDiff.comp
        (contMDiff_coe_sphere.comp contMDiff_snd)) p₀
    refine hdual.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
    ext v
    simp only [invFun, ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_apply]
    rw [symmL_trivializationAt_model_space p₀.1 p.1 v,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have hinvFun_smooth :
      ContMDiff (𝓘(ℝ, E).prod (𝓡 n))
        𝓘(ℝ, Fin (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) ∞ invFun :=
    (ContMDiff.iff_comp_isImmersion
      CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.isImmersion).mpr
      ⟨hinvFun_val_smooth.continuous.subtype_mk _, hinvFun_val_smooth⟩
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun z ↦ Subtype.ext <|
        CotangentBundle.ext rfl fun v ↦ by simp [toFun, invFun, toE]
      right_inv := fun p ↦ Prod.ext rfl <| Subtype.ext <| by
        have hcomp :
            ((InnerProductSpace.toDual ℝ E (p.2 : E)).comp
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).toContinuousLinearMap).comp
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm.toContinuousLinearMap =
              InnerProductSpace.toDual ℝ E (p.2 : E) := by
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.apply_symm_apply]
        simp [toFun, invFun, toE, hcomp]
      contMDiff_toFun := htoFun_smooth
      contMDiff_invFun := hinvFun_smooth }

end FlatEuclideanCosphere

/-! ### 3. Kinetic energy and Reeb / cogeodesic vector field on `S(T*Q)` -/

section KineticEnergyHomogeneity

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q]
  [RiemannianBundle (fun x : Q ↦ TangentSpace IQ x)]

/-- Degree-2 homogeneity of the Riemannian kinetic energy `κ_g(α) = ‖α‖² / 2` under positive
fiberwise scaling. -/
theorem kineticEnergy_posReal_smul (s : PosRealGroup) (z : SlitCotangent IQ Q) :
    CotangentBundle.kineticEnergy IQ Q (s • z).val =
      s.val ^ 2 * CotangentBundle.kineticEnergy IQ Q z.val := by
  rw [CotangentBundle.kineticEnergy_apply, CotangentBundle.kineticEnergy_apply]
  have hsmul := (NormedSpace.toNormSMulClass (𝕜 := ℝ)
    (E := TangentSpace IQ z.val.proj →L[ℝ] ℝ)).norm_smul s.val z.val.2
  change ‖s.val • z.val.2‖ ^ 2 / 2 = s.val ^ 2 * (‖z.val.2‖ ^ 2 / 2)
  rw [hsmul, Real.norm_of_nonneg s.pos.le]
  ring

/-- Degree-2 homogeneity of the Riemannian kinetic energy under `ℝˣ` fiberwise scaling. -/
theorem kineticEnergy_units_smul (s : ℝˣ) (z : SlitCotangent IQ Q) :
    CotangentBundle.kineticEnergy IQ Q (s • z).val =
      (s : ℝ) ^ 2 * CotangentBundle.kineticEnergy IQ Q z.val := by
  rw [CotangentBundle.kineticEnergy_apply, CotangentBundle.kineticEnergy_apply]
  have hsmul := (NormedSpace.toNormSMulClass (𝕜 := ℝ)
    (E := TangentSpace IQ z.val.proj →L[ℝ] ℝ)).norm_smul (s : ℝ) z.val.2
  change ‖(s : ℝ) • z.val.2‖ ^ 2 / 2 = (s : ℝ) ^ 2 * (‖z.val.2‖ ^ 2 / 2)
  rw [hsmul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Euler homogeneity identity for the kinetic energy: `dκ_g(Δ_Q) = 2 κ_g`. -/
theorem mvfderiv_kineticEnergy_euler [FiniteDimensional ℝ EQ] [IsManifold IQ ∞ Q]
    [IsContMDiffRiemannianBundle IQ ∞ EQ (fun x : Q ↦ TangentSpace IQ x)]
    (z : CotangentBundle IQ Q) :
    mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (CotangentBundle.kineticEnergy IQ Q) z
        (vectorBundleEulerField IQ z) =
      2 * CotangentBundle.kineticEnergy IQ Q z := by
  rw [CotangentBundle.mvfderiv_kineticEnergy_vectorBundleEulerField,
    CotangentBundle.kineticEnergy_apply]
  ring

end KineticEnergyHomogeneity

section KineticEnergyReeb

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ) [IQ.Boundaryless]
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  [RiemannianBundle (fun x : Q ↦ TangentSpace IQ x)]
  [IsContMDiffRiemannianBundle IQ ∞ EQ (fun x : Q ↦ TangentSpace IQ x)]

/-- The pushforward of the contact Jacobi vector field `E_{η_Q} = -ℛ_{η_Q}` of `η_Q = -i^* λ_Q`
along the inclusion `i : S(T*Q) → T*Q` equals the cogeodesic Hamiltonian vector field
`X_{κ_g}^{ω_Q}`. -/
theorem reebVectorField_cosphereBundle_eq_hamiltonian_kineticEnergy
    (z : CotangentBundle.cosphereBundle IQ Q) :
    mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
        (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
        (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z
        (-(cosphereContactForm IQ Q).reebVectorField z) =
      (CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
        (CotangentBundle.kineticEnergy IQ Q) z := by
  rw [map_neg, cosphereContactForm, CotangentBundle.mfderiv_coe_reebVectorField_neg_cosphereBundle,
    neg_neg]

/-- Direct pushforward formula for the Reeb vector field `ℛ_{η_Q}` of `η_Q = -i^* λ_Q`:
`di(ℛ_{η_Q}) = -X_{κ_g}^{ω_Q}`. -/
theorem mfderiv_coe_reebVectorField_cosphereContactForm
    (z : CotangentBundle.cosphereBundle IQ Q) :
    mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
        (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
        (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z
        ((cosphereContactForm IQ Q).reebVectorField z) =
      -(CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
        (CotangentBundle.kineticEnergy IQ Q) z :=
  CotangentBundle.mfderiv_coe_reebVectorField_neg_cosphereBundle z

private theorem mextDeriv_cosphereContactForm_apply (z : CotangentBundle.cosphereBundle IQ Q)
    (u w : TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ) z) :
    mextDeriv (cosphereContactForm IQ Q).1 z ![u, w] =
      SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm IQ Q) z
        (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
          (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
          (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z u)
        (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
          (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
          (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z w) := by
  have hd :
      mextDerivₗ 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ) 1
          (cosphereContactForm IQ Q) =
        SmoothForm.mpullback
          (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q)
          CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff
          (CotangentBundle.symplecticForm IQ Q) := by
    rw [cosphereContactForm, SmoothForm.mextDerivₗ_mpullback, map_neg,
      ← CotangentBundle.symplecticForm_eq_neg_mextDerivₗ]
  rw [← mextDerivₗ_apply 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ) 1,
    ← SmoothBundleForm.eval₂_apply, hd, SmoothForm.eval₂_mpullback]

private theorem mvfderiv_comp_coe_reebVectorField
    (F : C^∞⟮IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ), CotangentBundle IQ Q; ℝ⟯)
    (z : CotangentBundle.cosphereBundle IQ Q) :
    mvfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
        (F ∘ Subtype.val) z ((cosphereContactForm IQ Q).reebVectorField z) =
      -mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) F z
        ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
          (CotangentBundle.kineticEnergy IQ Q) z) := by
  have hF : MDifferentiableAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ) F z :=
    (F.contMDiff z).mdifferentiableAt (by simp)
  have hcoe : MDifferentiableAt
      𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
      (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
      (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z :=
    (CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff z).mdifferentiableAt (by simp)
  rw [mvfderiv_comp_apply z hF hcoe, mfderiv_coe_reebVectorField_cosphereContactForm, map_neg]

/-- Pushforward of the contact Hamiltonian vector field of `F ∘ i` on `(S(T*Q), η_Q)` along the
inclusion `i : S(T*Q) → T*Q`:
`di(X_{F ∘ i}^{η_Q}) = -X_F^{ω_Q} + dκ_g(X_F^{ω_Q}) Δ_Q + (dF(Δ_Q) - F) X_{κ_g}^{ω_Q}`. -/
theorem mfderiv_coe_contactHamiltonianVectorField_cosphereContactForm
    (F : C^∞⟮IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ), CotangentBundle IQ Q; ℝ⟯)
    (z : CotangentBundle.cosphereBundle IQ Q) :
    mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
        (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
        (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z
        ((cosphereContactForm IQ Q).contactHamiltonianVectorField (F ∘ Subtype.val) z) =
      -(CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField F z +
        mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (CotangentBundle.kineticEnergy IQ Q) z
          ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField F z) •
          vectorBundleEulerField IQ z.1 +
        (mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) F z (vectorBundleEulerField IQ z.1) - F z) •
          (CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
            (CotangentBundle.kineticEnergy IQ Q) z := by
  let IT := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)
  let IS := 𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
  let XF := (CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField F z.1
  let Xκ := (CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
    (CotangentBundle.kineticEnergy IQ Q) z.1
  let Δz : TangentSpace IT z.1 := vectorBundleEulerField IQ z.1
  let a : ℝ := mvfderiv IT (CotangentBundle.kineticEnergy IQ Q) z.1 XF
  let b : ℝ := mvfderiv IT F z.1 Δz - F z.1
  let V : TangentSpace IT z.1 := -XF + a • Δz + b • Xκ
  have hz1 : ‖z.1.2‖ = 1 := CotangentBundle.mem_cosphereBundle.1 z.2
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := IQ) (M := Q)).isNondegenerate
  have hκ_Δ : mvfderiv IT (CotangentBundle.kineticEnergy IQ Q) z.1 Δz = 1 := by
    rw [CotangentBundle.mvfderiv_kineticEnergy_vectorBundleEulerField, hz1, one_pow]
  have hκ_Xκ : mvfderiv IT (CotangentBundle.kineticEnergy IQ Q) z.1 Xκ = 0 := by
    rw [← hnd.eval₂_hamiltonianVectorField, SmoothBundleForm.eval₂_self]
  have hV_ker : mvfderiv IT (CotangentBundle.kineticEnergy IQ Q) z.1 V = 0 := by
    simp only [V, map_add, map_neg, map_smul, smul_eq_mul, hκ_Δ, hκ_Xκ, a]
    ring
  have hV_mem : V ∈ (mfderiv IS IT
      (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z).range := by
    rw [CotangentBundle.range_mfderiv_coe_cosphereBundle]
    rw [CotangentBundle.mvfderiv_kineticEnergy
      (CotangentBundle.snd_ne_zero_of_mem_cosphereBundle z.2), hz1, one_smul,
      mvfderiv_apply_eq_mfderiv_apply] at hV_ker
    exact hV_ker
  obtain ⟨u, hu⟩ := hV_mem
  change mfderiv IS IT
    (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z u = V at hu
  have hη_eq : ∀ w : TangentSpace IS z,
      (cosphereContactForm IQ Q).1 z ![w] =
        -(CotangentBundle.liouvilleForm IQ Q).1 z.1
          ![mfderiv IS IT
            (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z w] := by
    intro w
    have hfun :
        (fun i : Fin 1 ↦ mfderiv IS IT
          (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z (![w] i)) =
          ![mfderiv IS IT
            (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z w] := by
      ext i; fin_cases i; rfl
    rw [cosphereContactForm, SmoothForm.mpullback_apply, hfun]
    rfl
  have hη_u : (cosphereContactForm IQ Q).1 z ![u] = F z := by
    rw [hη_eq, hu]
    have hlam_Xκ : (CotangentBundle.liouvilleForm IQ Q).1 z.1 ![Xκ] = 1 := by
      rw [CotangentBundle.liouvilleForm_hamiltonianVectorField_kineticEnergy, hz1, one_pow]
    have hlam_XF : (CotangentBundle.liouvilleForm IQ Q).1 z.1 ![XF] = mvfderiv IT F z.1 Δz := by
      have h := congrArg (fun α ↦ α z.1 ![XF])
        (CotangentBundle.symplecticForm_interior_vectorBundleEulerField (I := IQ) (M := Q))
      simp only [RoughForm.interior_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply] at h
      rw [← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_swap,
        hnd.eval₂_hamiltonianVectorField, neg_inj] at h
      exact h.symm
    have hlam_Δ : (CotangentBundle.liouvilleForm IQ Q).1 z.1 ![Δz] = 0 := by
      have h := congrArg (fun α ↦ α z.1 ![Δz])
        (CotangentBundle.symplecticForm_interior_vectorBundleEulerField (I := IQ) (M := Q))
      simp only [RoughForm.interior_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply] at h
      rw [← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_self] at h
      linarith
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec]
    simp only [V, map_add, map_neg, map_smul, smul_eq_mul,
      SmoothForm.degreeOneEquiv_apply_apply_vec, hlam_XF, hlam_Δ, hlam_Xκ, b]
    ring
  have ha_eq :
      a = mvfderiv IS (F ∘ Subtype.val) z ((cosphereContactForm IQ Q).reebVectorField z) := by
    rw [mvfderiv_comp_coe_reebVectorField]
    dsimp only [a, XF, Xκ]
    rw [← hnd.eval₂_hamiltonianVectorField, SmoothBundleForm.eval₂_swap,
      hnd.eval₂_hamiltonianVectorField]
  have hdη_u : ∀ w : TangentSpace IS z,
      mextDeriv (cosphereContactForm IQ Q).1 z ![u, w] =
        mvfderiv IS (F ∘ Subtype.val) z ((cosphereContactForm IQ Q).reebVectorField z) *
          (cosphereContactForm IQ Q).1 z ![w] - mvfderiv IS (F ∘ Subtype.val) z w := by
    intro w
    set W := mfderiv IS IT
      (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z w
    have hW_κ : mvfderiv IT (CotangentBundle.kineticEnergy IQ Q) z.1 W = 0 := by
      have hW_mem : W ∈ (mfderiv IS IT
          (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z).range :=
        ⟨w, rfl⟩
      rw [CotangentBundle.range_mfderiv_coe_cosphereBundle] at hW_mem
      rw [CotangentBundle.mvfderiv_kineticEnergy
        (CotangentBundle.snd_ne_zero_of_mem_cosphereBundle z.2), hz1, one_smul,
        mvfderiv_apply_eq_mfderiv_apply]
      exact hW_mem
    have hF : MDifferentiableAt IT 𝓘(ℝ) F z := (F.contMDiff z).mdifferentiableAt (by simp)
    have hcoe : MDifferentiableAt IS IT
        (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z :=
      (CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff z).mdifferentiableAt (by simp)
    have hdF_W : mvfderiv IT F z.1 W = mvfderiv IS (F ∘ Subtype.val) z w :=
      (mvfderiv_comp_apply z hF hcoe w).symm
    have hω_XF : SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm IQ Q) z.1 XF W =
        mvfderiv IT F z.1 W :=
      hnd.eval₂_hamiltonianVectorField F z.1 W
    have hω_Xκ : SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm IQ Q) z.1 Xκ W = 0 := by
      rw [hnd.eval₂_hamiltonianVectorField, hW_κ]
    have hω_Δ : SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm IQ Q) z.1 Δz W =
        (cosphereContactForm IQ Q).1 z ![w] := by
      rw [hη_eq w, SmoothBundleForm.eval₂_apply]
      have h := congrArg (fun α ↦ α z.1 ![W])
        (CotangentBundle.symplecticForm_interior_vectorBundleEulerField (I := IQ) (M := Q))
      simp only [RoughForm.interior_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply] at h
      exact h
    rw [mextDeriv_cosphereContactForm_apply, hu]
    change SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm IQ Q) z.1 V W = _
    rw [← SmoothForm.bilinFormAt_apply]
    simp only [V, map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, smul_eq_mul, SmoothForm.bilinFormAt_apply,
      hω_XF, hω_Δ, hω_Xκ, hdF_W, ha_eq]
    ring
  have hu_eq :
      u = (cosphereContactForm IQ Q).contactHamiltonianVectorField (F ∘ Subtype.val) z := by
    apply ((isContactForm_cosphereBundle_neg_liouville IQ Q).isInvertible_contactFlat z).injective
    rw [(isContactForm_cosphereBundle_neg_liouville IQ Q).contactFlat_contactHamiltonianVectorField]
    ext w
    simp only [SmoothForm.contactFlat_apply, hη_u, hdη_u w, sub_apply, smul_apply,
      SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul, Function.comp_apply]
    ring
  rw [← hu_eq]
  exact hu

/-- Contact Jacobi bivector restriction on `(S(T*Q), η_Q)`:
`dη_Q(X_{F ∘ i}^{η_Q}, X_{G ∘ i}^{η_Q}) = {F, G}_{ω_Q} + dF(Δ_Q) dG(X_{κ_g}^{ω_Q}) -
dF(X_{κ_g}^{ω_Q}) dG(Δ_Q)`. -/
theorem mextDeriv_cosphereContactForm_contactHamiltonianVectorField
    (F G : C^∞⟮IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ), CotangentBundle IQ Q; ℝ⟯)
    (z : CotangentBundle.cosphereBundle IQ Q) :
    mextDeriv (cosphereContactForm IQ Q).1 z
        ![(cosphereContactForm IQ Q).contactHamiltonianVectorField (F ∘ Subtype.val) z,
          (cosphereContactForm IQ Q).contactHamiltonianVectorField (G ∘ Subtype.val) z] =
      SmoothTwoForm.symplecticPoissonBracket (CotangentBundle.symplecticForm IQ Q)
        CotangentBundle.isSymplectic_symplecticForm.isNondegenerate F G z +
        (mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) F z (vectorBundleEulerField IQ z.1) *
          mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) G z
            ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
              (CotangentBundle.kineticEnergy IQ Q) z) -
        mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) F z
            ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
              (CotangentBundle.kineticEnergy IQ Q) z) *
          mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) G z (vectorBundleEulerField IQ z.1)) := by
  have hη := isContactForm_cosphereBundle_neg_liouville IQ Q
  have hF : MDifferentiableAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ) F z :=
    (F.contMDiff z).mdifferentiableAt (by simp)
  have hcoe : MDifferentiableAt
      𝓘(ℝ, Fin (Module.finrank ℝ (EQ × (EQ →L[ℝ] ℝ)) - 1) → ℝ)
      (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
      (Subtype.val : CotangentBundle.cosphereBundle IQ Q → CotangentBundle IQ Q) z :=
    (CotangentBundle.isSmoothEmbedding_coe_cosphereBundle.contMDiff z).mdifferentiableAt (by simp)
  have hdκG :
      mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (CotangentBundle.kineticEnergy IQ Q) z
          ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField G z) =
        -mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) G z
          ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
            (CotangentBundle.kineticEnergy IQ Q) z) := by
    rw [← CotangentBundle.isSymplectic_symplecticForm.isNondegenerate.eval₂_hamiltonianVectorField,
      SmoothBundleForm.eval₂_swap,
      CotangentBundle.isSymplectic_symplecticForm.isNondegenerate.eval₂_hamiltonianVectorField]
  rw [hη.mextDeriv_contactHamiltonianVectorField_left, hη.apply_contactHamiltonianVectorField,
    mvfderiv_comp_coe_reebVectorField, mvfderiv_comp_apply z hF hcoe,
    mfderiv_coe_contactHamiltonianVectorField_cosphereContactForm,
    SmoothTwoForm.symplecticPoissonBracket_apply,
    CotangentBundle.isSymplectic_symplecticForm.isNondegenerate.poissonBracket_eq_mvfderiv]
  simp only [Function.comp_apply, map_add, map_neg, map_smul, smul_eq_mul, hdκG]
  ring

/-- Contact Jacobi bracket restriction on `(S(T*Q), η_Q)`:
`{F ∘ i, G ∘ i}_{η_Q} = {F, G}_{ω_Q} + (dF(Δ_Q) dG(X_{κ_g}^{ω_Q}) -
dF(X_{κ_g}^{ω_Q}) dG(Δ_Q)) - F dG(X_{κ_g}^{ω_Q}) + G dF(X_{κ_g}^{ω_Q})`. -/
theorem jacobiBracket_cosphereContactForm_comp_coe
    (F G : C^∞⟮IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ), CotangentBundle IQ Q; ℝ⟯)
    (z : CotangentBundle.cosphereBundle IQ Q) :
    (cosphereContactForm IQ Q).jacobiBracket (F ∘ Subtype.val) (G ∘ Subtype.val) z =
      SmoothTwoForm.symplecticPoissonBracket (CotangentBundle.symplecticForm IQ Q)
        CotangentBundle.isSymplectic_symplecticForm.isNondegenerate F G z +
        (mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) F z (vectorBundleEulerField IQ z.1) *
          mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) G z
            ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
              (CotangentBundle.kineticEnergy IQ Q) z) -
        mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) F z
            ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
              (CotangentBundle.kineticEnergy IQ Q) z) *
          mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) G z (vectorBundleEulerField IQ z.1)) -
        F z * mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) G z
          ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
            (CotangentBundle.kineticEnergy IQ Q) z) +
        G z * mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) F z
          ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
            (CotangentBundle.kineticEnergy IQ Q) z) := by
  rw [SmoothForm.jacobiBracket_def, mextDeriv_cosphereContactForm_contactHamiltonianVectorField,
    mvfderiv_comp_coe_reebVectorField, mvfderiv_comp_coe_reebVectorField]
  simp only [Function.comp_apply]
  ring

/-- Paper-sign Jacobi bracket restriction on `(S(T*Q), η_Q)` matching the Jacobi pair
`Π = Π_{ω_Q} - Δ_Q ∧ X_{κ_g}^{ω_Q}` and `E = X_{κ_g}^{ω_Q}`:
`-{F ∘ i, G ∘ i}_{η_Q} = (-{F, G}_{ω_Q} - (dF(Δ_Q) dG(X_{κ_g}^{ω_Q}) -
dF(X_{κ_g}^{ω_Q}) dG(Δ_Q))) + F dG(X_{κ_g}^{ω_Q}) - G dF(X_{κ_g}^{ω_Q})`. -/
theorem neg_jacobiBracket_cosphereContactForm_comp_coe
    (F G : C^∞⟮IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ), CotangentBundle IQ Q; ℝ⟯)
    (z : CotangentBundle.cosphereBundle IQ Q) :
    -(cosphereContactForm IQ Q).jacobiBracket (F ∘ Subtype.val) (G ∘ Subtype.val) z =
      (-SmoothTwoForm.symplecticPoissonBracket (CotangentBundle.symplecticForm IQ Q)
        CotangentBundle.isSymplectic_symplecticForm.isNondegenerate F G z -
        (mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) F z (vectorBundleEulerField IQ z.1) *
          mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) G z
            ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
              (CotangentBundle.kineticEnergy IQ Q) z) -
        mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) F z
            ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
              (CotangentBundle.kineticEnergy IQ Q) z) *
          mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) G z (vectorBundleEulerField IQ z.1))) +
        F z * mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) G z
          ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
            (CotangentBundle.kineticEnergy IQ Q) z) -
        G z * mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) F z
          ((CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField
            (CotangentBundle.kineticEnergy IQ Q) z) := by
  rw [jacobiBracket_cosphereContactForm_comp_coe]
  ring

end KineticEnergyReeb

/-! ### 4. Fiberwise-linear Hamiltonians `Y^ℓ` and canonical Poisson bracket -/

section FiberwiseLinear

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]

/-- Coordinate expression of a smooth vector field `Y` in the preferred chart at `x₀`:
`q ↦ d(extChartAt IQ x₀) (Y ((extChartAt IQ x₀).symm q))`. -/
@[expose] def cotangentChartVecField (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) (x₀ : Q) :
    EQ → EQ :=
  VectorField.mpullbackWithin 𝓘(ℝ, EQ) IQ (extChartAt IQ x₀).symm Y (Set.range IQ)

/-- On the chart target at `x₀`, the tangent trivialization applied to `Y` agrees with the
inverse-chart pullback `cotangentChartVecField Y x₀`. -/
private lemma trivializationAt_apply_eq_chartVecField
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) (x₀ : Q) {q : EQ}
    (hq : q ∈ (extChartAt IQ x₀).target) :
    (trivializationAt EQ (TangentSpace IQ) x₀).continuousLinearMapAt ℝ
        ((extChartAt IQ x₀).symm q) (Y ((extChartAt IQ x₀).symm q)) =
      cotangentChartVecField Y x₀ q := by
  have hx_ext : (extChartAt IQ x₀).symm q ∈ (extChartAt IQ x₀).source :=
    (extChartAt IQ x₀).map_target hq
  have hx : (extChartAt IQ x₀).symm q ∈ (chartAt HQ x₀).source := by
    simpa [extChartAt_source] using hx_ext
  have hb : (extChartAt IQ x₀).symm q ∈ (trivializationAt EQ (TangentSpace IQ) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hx
  have htriv := TangentBundle.symmL_trivializationAt (I := IQ) hx
  rw [(extChartAt IQ x₀).right_inv hq] at htriv
  let L : TangentSpace 𝓘(ℝ, EQ) q →L[ℝ] TangentSpace IQ ((extChartAt IQ x₀).symm q) :=
    mfderivWithin 𝓘(ℝ, EQ) IQ (extChartAt IQ x₀).symm (Set.range IQ) q
  let R : TangentSpace IQ ((extChartAt IQ x₀).symm q) →L[ℝ] TangentSpace 𝓘(ℝ, EQ) q :=
    (trivializationAt EQ (TangentSpace IQ) x₀).continuousLinearMapAt ℝ ((extChartAt IQ x₀).symm q)
  have hRL : R.comp L = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EQ) q) := by
    apply ContinuousLinearMap.ext
    intro v
    change (trivializationAt EQ (TangentSpace IQ) x₀).continuousLinearMapAt ℝ
      ((extChartAt IQ x₀).symm q) (L v) = v
    have hLv : L v = (trivializationAt EQ (TangentSpace IQ) x₀).symmL ℝ
        ((extChartAt IQ x₀).symm q) v :=
      congrArg (fun f : EQ →L[ℝ] TangentSpace IQ ((extChartAt IQ x₀).symm q) ↦ f v) htriv.symm
    rw [hLv]
    exact (trivializationAt EQ (TangentSpace IQ) x₀).continuousLinearMapAt_symmL hb v
  have hLR : L.comp R = ContinuousLinearMap.id ℝ (TangentSpace IQ ((extChartAt IQ x₀).symm q)) := by
    apply ContinuousLinearMap.ext
    intro v
    change L (R v) = v
    have hLv : L (R v) =
        (trivializationAt EQ (TangentSpace IQ) x₀).symmL ℝ ((extChartAt IQ x₀).symm q) (R v) :=
      congrArg (fun f : EQ →L[ℝ] TangentSpace IQ ((extChartAt IQ x₀).symm q) ↦ f (R v)) htriv.symm
    rw [hLv]
    exact (trivializationAt EQ (TangentSpace IQ) x₀).symmL_continuousLinearMapAt hb v
  have hinv : L.inverse = R := ContinuousLinearMap.inverse_eq hLR hRL
  change R (Y ((extChartAt IQ x₀).symm q)) = L.inverse (Y ((extChartAt IQ x₀).symm q))
  rw [hinv]

/-- In the preferred chart of `CotangentBundle IQ Q` at `z₀`, the fiberwise-linear function
`z ↦ z.2 (Y z.proj)` reads `(q, p) ↦ p (cotangentChartVecField Y z₀.proj q)`. -/
private lemma linearFun_comp_extChartAt_symm
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) (z₀ : CotangentBundle IQ Q)
    {w : EQ × (EQ →L[ℝ] ℝ)}
    (hw : w ∈ (extChartAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) z₀).target) :
    ((extChartAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) z₀).symm w).2
        (Y ((extChartAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) z₀).symm w).proj) =
      w.2 (cotangentChartVecField Y z₀.proj w.1) := by
  have hq : w.1 ∈ (extChartAt IQ z₀.proj).target := fst_mem_extChartAt_target z₀ hw
  rw [CotangentBundle.extChartAt_symm_apply z₀ w.2 hq]
  simp only [ContinuousLinearMap.comp_apply]
  rw [trivializationAt_apply_eq_chartVecField Y z₀.proj hq]

/-- Smoothness of the fiberwise-linear function `z ↦ z.2 (Y z.proj)` on `CotangentBundle IQ Q`. -/
theorem contMDiff_cotangentLinearFun (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) :
    ContMDiff (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun z : CotangentBundle IQ Q ↦ z.2 (Y z.proj)) := by
  intro z₀
  have hY : ContMDiffAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (IQ.prod 𝓘(ℝ, EQ)) ∞
      (fun z : CotangentBundle IQ Q ↦ TotalSpace.mk' EQ z.proj (Y z.proj)) z₀ :=
    (Y.contMDiff z₀.proj).comp z₀ (Bundle.contMDiff_proj _ z₀)
  have happ := (contMDiffAt_id (I := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (x := z₀)).clm_bundle_apply
    (F₁ := EQ) (E₁ := TangentSpace IQ) (F₂ := ℝ) (E₂ := Bundle.Trivial Q ℝ) hY
  exact (Bundle.contMDiffAt_totalSpace_iff.mp happ).2.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ rfl)

/-- Fiberwise-linear smooth Hamiltonian `Y^ℓ(α) = α(Y(π α))` on `CotangentBundle IQ Q` associated
to a smooth vector field `Y ∈ 𝔛(Q)`. -/
@[expose] def cotangentLinearFun (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) :
    C^∞⟮IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ), CotangentBundle IQ Q; ℝ⟯ :=
  ⟨fun z ↦ z.2 (Y z.proj), contMDiff_cotangentLinearFun Y⟩

@[simp] theorem cotangentLinearFun_apply (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯)
    (z : CotangentBundle IQ Q) :
    cotangentLinearFun Y z = z.2 (Y z.proj) := rfl

/-- Restriction of the fiberwise-linear smooth Hamiltonian `Y^ℓ` to `SlitCotangent IQ Q`. -/
@[expose] def slitCotangentLinearFun (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) :
    C^∞⟮IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ), SlitCotangent IQ Q; ℝ⟯ :=
  ⟨fun z ↦ cotangentLinearFun Y z.val,
    (cotangentLinearFun Y).contMDiff.comp SlitCotangent.contMDiff_val⟩

@[simp] theorem slitCotangentLinearFun_apply (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯)
    (z : SlitCotangent IQ Q) :
    slitCotangentLinearFun Y z = z.val.2 (Y z.val.proj) := rfl

/-- Homogeneity of degree 1 of `Y^ℓ` under the `ℝˣ` fiberwise scaling action:
`Y^ℓ(s • z) = s * Y^ℓ(z)`. -/
theorem slitCotangentLinearFun_units_smul (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯)
    (s : ℝˣ) (z : SlitCotangent IQ Q) :
    slitCotangentLinearFun Y (s • z) = (s : ℝ) * slitCotangentLinearFun Y z := by
  change ((s : ℝ) • z.val.2) (Y z.val.proj) = (s : ℝ) * z.val.2 (Y z.val.proj)
  rfl

/-- `slitCotangentLinearFun Y` belongs to the space of `unitsRealCharacter`-homogeneous smooth
functions on `SlitCotangent IQ Q`. -/
theorem slitCotangentLinearFun_mem_units_homogeneousFunctions
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) :
    slitCotangentLinearFun Y ∈ SmoothPrincipalQuotient.homogeneousFunctions
      (IP := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (P := SlitCotangent IQ Q) unitsRealCharacter := by
  rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]
  intro s z
  rw [unitsRealCharacter_eval, slitCotangentLinearFun_units_smul]

/-- Homogeneity of degree 1 of `Y^ℓ` under the `PosRealGroup` fiberwise scaling action:
`Y^ℓ(s • z) = s * Y^ℓ(z)`. -/
theorem slitCotangentLinearFun_posReal_smul (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯)
    (s : PosRealGroup) (z : SlitCotangent IQ Q) :
    slitCotangentLinearFun Y (s • z) = s.val * slitCotangentLinearFun Y z := by
  change (s.val • z.val.2) (Y z.val.proj) = s.val * z.val.2 (Y z.val.proj)
  rfl

/-- `slitCotangentLinearFun Y` belongs to the space of `posRealCharacter`-homogeneous smooth
functions on `SlitCotangent IQ Q`. -/
theorem slitCotangentLinearFun_mem_posReal_homogeneousFunctions
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) :
    slitCotangentLinearFun Y ∈ SmoothPrincipalQuotient.homogeneousFunctions
      (IP := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (P := SlitCotangent IQ Q) posRealCharacter := by
  rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]
  intro s z
  rw [posRealCharacter_eval, slitCotangentLinearFun_posReal_smul]

section PoissonBracket

variable [FiniteDimensional ℝ EQ]

/-- Differential of `cotangentLinearFun Y` at `z₀` in the preferred chart at `z₀`:
`d(Y^ℓ)_{z₀}(δq, δp) = δp(Y(x₀)) + p₀(D(cotangentChartVecField Y x₀)(q₀) δq)`. -/
private lemma mvfderiv_cotangentLinearFun_apply
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) (z₀ : CotangentBundle IQ Q)
    (v : TangentSpace (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) z₀) :
    mvfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (cotangentLinearFun Y) z₀ v =
      v.2 (cotangentChartVecField Y z₀.proj (extChartAt IQ z₀.proj z₀.proj)) +
        (extChartAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) z₀ z₀).2
          (fderivWithin ℝ (cotangentChartVecField Y z₀.proj) (Set.range IQ)
            (extChartAt IQ z₀.proj z₀.proj) v.1) := by
  let I' := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)
  let q₀ : EQ := extChartAt IQ z₀.proj z₀.proj
  have hq₀ : (extChartAt I' z₀ z₀).1 = q₀ := by simp [I', q₀]
  have hYdiff : DifferentiableWithinAt ℝ (cotangentChartVecField Y z₀.proj) (Set.range IQ) q₀ := by
    have hmd : MDifferentiableWithinAt IQ IQ.tangent (fun x ↦ (Y x : TangentBundle IQ Q))
        Set.univ z₀.proj :=
      ((Y.contMDiff z₀.proj).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    simpa [cotangentChartVecField, q₀] using hmd.differentiableWithinAt_mpullbackWithin_vectorField
  have h1 : HasFDerivWithinAt (fun w : EQ × (EQ →L[ℝ] ℝ) ↦ w.2)
      (ContinuousLinearMap.snd ℝ EQ (EQ →L[ℝ] ℝ)) (Set.range I') (extChartAt I' z₀ z₀) :=
    (ContinuousLinearMap.snd ℝ EQ (EQ →L[ℝ] ℝ)).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun w : EQ × (EQ →L[ℝ] ℝ) ↦ cotangentChartVecField Y z₀.proj w.1)
      ((fderivWithin ℝ (cotangentChartVecField Y z₀.proj) (Set.range IQ) q₀).comp
        (ContinuousLinearMap.fst ℝ EQ (EQ →L[ℝ] ℝ)))
      (Set.range I') (extChartAt I' z₀ z₀) := by
    have hmaps : MapsTo Prod.fst (Set.range I') (Set.range IQ) := by
      rintro _ ⟨⟨x, y⟩, rfl⟩; exact ⟨x, rfl⟩
    rw [← hq₀]
    exact (hq₀.symm ▸ hYdiff).hasFDerivWithinAt.comp (extChartAt I' z₀ z₀)
      (ContinuousLinearMap.fst ℝ EQ (EQ →L[ℝ] ℝ)).hasFDerivWithinAt hmaps
  have hF_deriv := h1.clm_apply h2
  have hev :
      (cotangentLinearFun Y ∘ (extChartAt I' z₀).symm) =ᶠ[𝓝[Set.range I'] extChartAt I' z₀ z₀]
      (fun w : EQ × (EQ →L[ℝ] ℝ) ↦ w.2 (cotangentChartVecField Y z₀.proj w.1)) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin z₀] with w hw
    exact linearFun_comp_extChartAt_symm Y z₀ hw
  have hval : (cotangentLinearFun Y ∘ (extChartAt I' z₀).symm) (extChartAt I' z₀ z₀) =
      (extChartAt I' z₀ z₀).2 (cotangentChartVecField Y z₀.proj (extChartAt I' z₀ z₀).1) :=
    linearFun_comp_extChartAt_symm Y z₀ (mem_extChartAt_target z₀)
  have hderiv := hF_deriv.congr_of_eventuallyEq hev hval
  let L : TangentSpace I' z₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (cotangentLinearFun Y z₀) :=
    (extChartAt I' z₀ z₀).2.comp
        ((fderivWithin ℝ (cotangentChartVecField Y z₀.proj) (Set.range IQ) q₀).comp
          (ContinuousLinearMap.fst ℝ EQ (EQ →L[ℝ] ℝ))) +
      (ContinuousLinearMap.snd ℝ EQ (EQ →L[ℝ] ℝ)).flip
        (cotangentChartVecField Y z₀.proj (extChartAt I' z₀ z₀).1)
  have hmf : HasMFDerivAt I' 𝓘(ℝ) (cotangentLinearFun Y) z₀ L := by
    refine ⟨(cotangentLinearFun Y).contMDiff.continuous.continuousAt, ?_⟩
    have hL :
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) (cotangentLinearFun Y z₀)).toContinuousLinearMap.comp
          (L.comp (tangentSpaceCastModel I' z₀).symm.toContinuousLinearMap) =
          (extChartAt I' z₀ z₀).2.comp
              ((fderivWithin ℝ (cotangentChartVecField Y z₀.proj) (Set.range IQ) q₀).comp
                (ContinuousLinearMap.fst ℝ EQ (EQ →L[ℝ] ℝ))) +
            (ContinuousLinearMap.snd ℝ EQ (EQ →L[ℝ] ℝ)).flip
              (cotangentChartVecField Y z₀.proj (extChartAt I' z₀ z₀).1) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    rw [hL]
    simpa only [writtenInExtChartAt, Function.comp_def, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq] using hderiv
  rw [mvfderiv_apply_eq_mfderiv_apply, hmf.mfderiv]
  change (extChartAt I' z₀ z₀).2
      (fderivWithin ℝ (cotangentChartVecField Y z₀.proj) (Set.range IQ) q₀ v.1) +
    v.2 (cotangentChartVecField Y z₀.proj (extChartAt I' z₀ z₀).1) = _
  rw [hq₀, add_comm]

/-- Explicit preferred-chart formula for the Hamiltonian vector field of `Y^ℓ` on
`CotangentBundle IQ Q`: at `z₀`, `X_{Y^ℓ}(z₀) = (Y(z₀.proj), -(p₀ ∘ dY_{z₀.proj}))`. -/
theorem hamiltonianVectorField_cotangentLinearFun
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) (z₀ : CotangentBundle IQ Q) :
    (CotangentBundle.symplecticForm IQ Q).hamiltonianVectorField (cotangentLinearFun Y) z₀ =
      (cotangentChartVecField Y z₀.proj (extChartAt IQ z₀.proj z₀.proj),
        -((extChartAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) z₀ z₀).2.comp
          (fderivWithin ℝ (cotangentChartVecField Y z₀.proj) (Set.range IQ)
            (extChartAt IQ z₀.proj z₀.proj)))) := by
  let u : TangentSpace (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) z₀ :=
    (cotangentChartVecField Y z₀.proj (extChartAt IQ z₀.proj z₀.proj),
      -((extChartAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) z₀ z₀).2.comp
        (fderivWithin ℝ (cotangentChartVecField Y z₀.proj) (Set.range IQ)
          (extChartAt IQ z₀.proj z₀.proj))))
  change _ = u
  apply ((CotangentBundle.isSymplectic_symplecticForm
    (I := IQ) (M := Q)).isNondegenerate.isInvertible_flat z₀).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply,
    (CotangentBundle.isSymplectic_symplecticForm
      (I := IQ) (M := Q)).isNondegenerate.eval₂_hamiltonianVectorField,
    mvfderiv_cotangentLinearFun_apply, CotangentBundle.eval₂_symplecticForm]
  have hsymp := strongDualCotangentSymplecticForm_apply (V := EQ) u v
  rw [hsymp]
  simp [u, sub_eq_add_neg]

/-- Smooth Lie bracket of two smooth vector fields on `Q`, packaged as a smooth tangent section. -/
@[expose] def mlieBracketSection (Y Z : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) :
    Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯ :=
  ⟨VectorField.mlieBracket IQ Y Z, VectorField.contMDiff_mlieBracket Y.contMDiff Z.contMDiff⟩

@[simp] theorem mlieBracketSection_apply (Y Z : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯)
    (x : Q) :
    mlieBracketSection Y Z x = VectorField.mlieBracket IQ Y Z x := rfl

/-- **Canonical Poisson bracket of fiberwise-linear Hamiltonians on `T*Q`**:
for any smooth finite-dimensional manifold `Q` and smooth vector fields `Y, Z ∈ 𝔛(Q)`,
`{Y^ℓ, Z^ℓ}_{ω_Q} = -[Y, Z]^ℓ`. -/
theorem poissonBracket_cotangentLinearFun
    (Y Z : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) (z₀ : CotangentBundle IQ Q) :
    (CotangentBundle.symplecticForm IQ Q).poissonBracket
        (cotangentLinearFun Y) (cotangentLinearFun Z) z₀ =
      -cotangentLinearFun (mlieBracketSection Y Z) z₀ := by
  rw [SmoothTwoForm.poissonBracket_def, CotangentBundle.eval₂_symplecticForm,
    hamiltonianVectorField_cotangentLinearFun Y z₀,
    hamiltonianVectorField_cotangentLinearFun Z z₀,
    strongDualCotangentSymplecticForm_apply]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, neg_sub_neg]
  have hbr := VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm (I := IQ)
    (Y : ∀ x : Q, TangentSpace IQ x) (Z : ∀ x : Q, TangentSpace IQ x) Set.univ z₀.proj
  simp only [Set.preimage_univ, Set.univ_inter, VectorField.mlieBracketWithin_univ] at hbr
  let p₀ : EQ →L[ℝ] ℝ := (extChartAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) z₀ z₀).2
  have hp₀ : ∀ u : EQ, p₀ u = z₀.2 u := fun u ↦ by
    simp only [p₀, CotangentBundle.extChartAt_apply, ContinuousLinearMap.comp_apply]
    exact congrArg z₀.2 (TauCeti.Manifold.symmL_trivializationAt_self z₀.proj u)
  let b : EQ := VectorField.lieBracketWithin ℝ
    (cotangentChartVecField Y z₀.proj) (cotangentChartVecField Z z₀.proj)
    (Set.range IQ) (extChartAt IQ z₀.proj z₀.proj)
  have hb_eq : b = VectorField.mlieBracket IQ Y Z z₀.proj := hbr
  have hb_def : b =
      fderivWithin ℝ (cotangentChartVecField Z z₀.proj) (Set.range IQ)
          (extChartAt IQ z₀.proj z₀.proj)
          (cotangentChartVecField Y z₀.proj (extChartAt IQ z₀.proj z₀.proj)) -
        fderivWithin ℝ (cotangentChartVecField Y z₀.proj) (Set.range IQ)
          (extChartAt IQ z₀.proj z₀.proj)
          (cotangentChartVecField Z z₀.proj (extChartAt IQ z₀.proj z₀.proj)) := rfl
  rw [cotangentLinearFun_apply, mlieBracketSection_apply, ← hb_eq, ← hp₀ b, hb_def, map_sub]
  change p₀ _ - p₀ _ = -(p₀ _ - p₀ _)
  ring

/-- **Canonical Poisson bracket of fiberwise-linear Hamiltonians on `T*Q \ 0_Q`**:
`{Y^ℓ, Z^ℓ}_{ω_Q|_{T*Q \ 0_Q}} = -[Y, Z]^ℓ`. -/
theorem poissonBracket_slitCotangentLinearFun
    (Y Z : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) (z₀ : SlitCotangent IQ Q) :
    (slitCotangentSymplecticForm IQ Q).poissonBracket
        (slitCotangentLinearFun Y) (slitCotangentLinearFun Z) z₀ =
      -slitCotangentLinearFun (mlieBracketSection Y Z) z₀ := by
  have hY : MDifferentiableAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ) (cotangentLinearFun Y) z₀.val :=
    ((cotangentLinearFun Y).contMDiff z₀.val).mdifferentiableAt (by simp)
  have hZ : MDifferentiableAt (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ) (cotangentLinearFun Z) z₀.val :=
    ((cotangentLinearFun Z).contMDiff z₀.val).mdifferentiableAt (by simp)
  exact (slitCotangentSymplecticForm_poissonBracket_comp_val IQ Q z₀ hY hZ).trans
    (poissonBracket_cotangentLinearFun Y Z z₀.val)

end PoissonBracket

end FiberwiseLinear

end Papers.arxiv_2307_04177
