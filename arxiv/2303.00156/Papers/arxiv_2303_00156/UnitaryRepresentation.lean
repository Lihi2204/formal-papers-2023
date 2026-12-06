module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian P. C. Lim, "An unitary
   representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$",
   arXiv:2303.00156 (v1), https://arxiv.org/abs/2303.00156. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Papers.arxiv_2303_00156.SurfaceActions
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FinCases

/-!
# Unitary Representation of Inhomogeneous $\mathrm{SL}(2, \mathbb{C})$

Formalizes Section 4 (Eq. `e.u.4`, Theorem `t.b.2`, and the Section 4 continuity discrepancy)
of Adrian P. C. Lim, *An unitary representation of inhomogeneous $\mathrm{SL}(2, \mathbb{C})$
using surfaces in $\mathbb{R}^4$* (`arXiv:2303.00156v1`), under standard Lean axioms:

- Quotient and Hilbert-space isometric lifts (`poincareActVecLIE`, `poincareActSepQuotLIE`,
  `poincareActHilbertLIE`) of the surface-section group action from `SurfaceActions`.
- Packaging as `ContRepresentation ℂ PoincareGroup (QuantumHilbertSpace 𝒱)`
  (`poincareUnitaryRep`) and `ContRepresentation ℂ InhomogeneousSL2C (QuantumHilbertSpace 𝒱)`
  (`unitaryRep`), together with Theorem `t.b.2` (`isUnitary_poincareUnitaryRep`,
  `isUnitary_unitaryRep`).
- Equivariance on single-piece and multi-piece sections (`poincareUnitaryRep_apply_surfaceSection`,
  `unitaryRep_apply_surfaceSection`), concrete `n = 2` verification on `twoFrameSection`
  (`unitaryRep_apply_twoFrameSection`), and counterexamples showing discontinuity along
  translations and boosts whenever `𝒱` is nontrivial (`not_continuous_translation_unitaryRep`,
  `not_continuous_boost_unitaryRep`, `not_stronglyContinuous_unitaryRep`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_00156

open scoped InnerProductSpace ComplexConjugate Matrix

/-! ### Lifting to `QuantumHilbertSpace 𝒱`, `unitaryRep`, and Theorem `t.b.2` -/

section HilbertRepresentation

variable {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]

/-- `poincareActVec Hhat Phat g` bundled as a linear isometric equivalence of
`SurfaceVectorSpace 𝒱`. -/
def poincareActVecLIE (Hhat Phat : ℝ) (g : PoincareGroup) :
    SurfaceVectorSpace 𝒱 ≃ₗᵢ[ℂ] SurfaceVectorSpace 𝒱 where
  toFun := poincareActVec Hhat Phat g
  invFun := poincareActVec Hhat Phat g⁻¹
  map_add' := poincareActVec_add Hhat Phat g
  map_smul' := poincareActVec_smul Hhat Phat g
  left_inv u := by rw [← poincareActVec_mul, inv_mul_cancel, poincareActVec_one]
  right_inv u := by rw [← poincareActVec_mul, mul_inv_cancel, poincareActVec_one]
  norm_map' := norm_poincareActVec Hhat Phat g

@[simp]
theorem poincareActVecLIE_apply (Hhat Phat : ℝ) (g : PoincareGroup)
    (u : SurfaceVectorSpace 𝒱) :
    poincareActVecLIE Hhat Phat g u = poincareActVec Hhat Phat g u := by rfl

private def liftSepQuotCLM {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (e : E ≃ₗᵢ[ℂ] E) : SeparationQuotient E →L[ℂ] SeparationQuotient E :=
  SeparationQuotient.liftCLM
    ((SeparationQuotient.mkCLM ℂ E).comp e.toContinuousLinearEquiv.toContinuousLinearMap)
    fun _ _ h ↦ (h.map ((SeparationQuotient.mkCLM ℂ E).continuous.comp e.continuous)).eq

private theorem liftSepQuotCLM_mk {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (e : E ≃ₗᵢ[ℂ] E) (x : E) :
    liftSepQuotCLM e (SeparationQuotient.mk x) = SeparationQuotient.mk (e x) := by rfl

/-- Lift of `poincareActVecLIE Hhat Phat g` to `SeparationQuotient (SurfaceVectorSpace 𝒱)` via
`SeparationQuotient.liftCLM`. -/
def poincareActSepQuotLIE (Hhat Phat : ℝ) (g : PoincareGroup) :
    SeparationQuotient (SurfaceVectorSpace 𝒱) ≃ₗᵢ[ℂ]
      SeparationQuotient (SurfaceVectorSpace 𝒱) :=
  let e := poincareActVecLIE (𝒱 := 𝒱) Hhat Phat g
  let fwdCLM := liftSepQuotCLM e
  let bwdCLM := liftSepQuotCLM e.symm
  { toFun := fwdCLM
    invFun := bwdCLM
    map_add' := fwdCLM.map_add
    map_smul' := fwdCLM.map_smul
    left_inv := Quotient.ind fun x ↦ by
      change bwdCLM (fwdCLM (SeparationQuotient.mk x)) = SeparationQuotient.mk x
      dsimp only [fwdCLM, bwdCLM]
      rw [liftSepQuotCLM_mk, liftSepQuotCLM_mk, e.symm_apply_apply]
    right_inv := Quotient.ind fun x ↦ by
      change fwdCLM (bwdCLM (SeparationQuotient.mk x)) = SeparationQuotient.mk x
      dsimp only [fwdCLM, bwdCLM]
      rw [liftSepQuotCLM_mk, liftSepQuotCLM_mk, e.apply_symm_apply]
    norm_map' := Quotient.ind fun x ↦ by
      change ‖fwdCLM (SeparationQuotient.mk x)‖ = ‖SeparationQuotient.mk x‖
      dsimp only [fwdCLM]
      rw [liftSepQuotCLM_mk, SeparationQuotient.norm_mk, SeparationQuotient.norm_mk, e.norm_map] }

@[simp]
theorem poincareActSepQuotLIE_mk (Hhat Phat : ℝ) (g : PoincareGroup)
    (u : SurfaceVectorSpace 𝒱) :
    poincareActSepQuotLIE Hhat Phat g (SeparationQuotient.mk u) =
      SeparationQuotient.mk (poincareActVec Hhat Phat g u) := by
  change liftSepQuotCLM (poincareActVecLIE Hhat Phat g) (SeparationQuotient.mk u) = _
  rw [liftSepQuotCLM_mk, poincareActVecLIE_apply]

/-- Unitary action of `g : PoincareGroup` extended to `QuantumHilbertSpace 𝒱`. -/
def poincareActHilbertLIE (Hhat Phat : ℝ) (g : PoincareGroup) :
    QuantumHilbertSpace 𝒱 ≃ₗᵢ[ℂ] QuantumHilbertSpace 𝒱 :=
  have hdense : DenseRange (toHilbertCLM (𝒱 := 𝒱)).toLinearMap := by
    rw [show (⇑(toHilbertCLM (𝒱 := 𝒱)).toLinearMap) = toHilbert from
      funext fun u ↦ (toHilbert_def u).symm]
    exact toHilbert_denseRange
  (poincareActVecLIE Hhat Phat g).toLinearEquiv.extendOfIsometry
    toHilbertCLM.toLinearMap toHilbertCLM.toLinearMap hdense hdense
    fun u ↦ by
      change ‖toHilbertCLM ((poincareActVecLIE Hhat Phat g) u)‖ = ‖toHilbertCLM u‖
      rw [← toHilbert_def, ← toHilbert_def, norm_toHilbert, norm_toHilbert,
        poincareActVecLIE_apply, norm_poincareActVec]

@[simp]
theorem poincareActHilbertLIE_toHilbert (Hhat Phat : ℝ) (g : PoincareGroup)
    (u : SurfaceVectorSpace 𝒱) :
    poincareActHilbertLIE Hhat Phat g (toHilbert u) =
      toHilbert (poincareActVec Hhat Phat g u) := by
  rw [poincareActHilbertLIE, toHilbert_def, toHilbert_def]
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ u

@[simp]
theorem poincareActHilbertLIE_one (Hhat Phat : ℝ) :
    poincareActHilbertLIE (𝒱 := 𝒱) Hhat Phat 1 =
      LinearIsometryEquiv.refl ℂ (QuantumHilbertSpace 𝒱) := by
  ext x
  refine congrFun (toHilbert_denseRange.equalizer
    (poincareActHilbertLIE (𝒱 := 𝒱) Hhat Phat 1).continuous continuous_id ?_) x
  funext u
  simp [poincareActVec_one]

theorem poincareActHilbertLIE_mul (Hhat Phat : ℝ) (g h : PoincareGroup) :
    poincareActHilbertLIE (𝒱 := 𝒱) Hhat Phat (g * h) =
      (poincareActHilbertLIE (𝒱 := 𝒱) Hhat Phat h).trans
        (poincareActHilbertLIE (𝒱 := 𝒱) Hhat Phat g) := by
  ext x
  refine congrFun (toHilbert_denseRange.equalizer
    (poincareActHilbertLIE (𝒱 := 𝒱) Hhat Phat (g * h)).continuous
    ((poincareActHilbertLIE (𝒱 := 𝒱) Hhat Phat g).continuous.comp
      (poincareActHilbertLIE (𝒱 := 𝒱) Hhat Phat h).continuous) ?_) x
  funext u
  simp [poincareActVec_mul]

/-- Algebraic unitary representation of `PoincareGroup` on `QuantumHilbertSpace 𝒱`
(`ContRepresentation ℂ PoincareGroup (QuantumHilbertSpace 𝒱)`, i.e. a group homomorphism into
bounded linear operators; as proved in `not_stronglyContinuous_unitaryRep`, it is not strongly
or weakly continuous in the Lie-group topology whenever `𝒱` is nontrivial). -/
def poincareUnitaryRep (Hhat Phat : ℝ) :
    ContRepresentation ℂ PoincareGroup (QuantumHilbertSpace 𝒱) where
  toMonoidHom :=
    { toFun := fun g ↦
        (poincareActHilbertLIE Hhat Phat g).toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := by
        ext x
        simp
      map_mul' := fun g h ↦ by
        ext x
        simp [poincareActHilbertLIE_mul] }

theorem poincareUnitaryRep_def (Hhat Phat : ℝ) :
    poincareUnitaryRep (𝒱 := 𝒱) Hhat Phat =
      ContRepresentation.ofMonoidHom
        { toFun := fun g ↦
            (poincareActHilbertLIE Hhat Phat g).toContinuousLinearEquiv.toContinuousLinearMap
          map_one' := by ext x; simp
          map_mul' := fun g h ↦ by ext x; simp [poincareActHilbertLIE_mul] } := by rfl

/-- Algebraic unitary representation of `InhomogeneousSL2C` on `QuantumHilbertSpace 𝒱` obtained
by restricting `poincareUnitaryRep` along `inhomSL2CToPoincare` (Eq. `e.u.4`; not strongly or
weakly continuous in the Lie-group topology whenever `𝒱` is nontrivial). -/
def unitaryRep (Hhat Phat : ℝ) :
    ContRepresentation ℂ InhomogeneousSL2C (QuantumHilbertSpace 𝒱) :=
  (poincareUnitaryRep Hhat Phat).restrict inhomSL2CToPoincare

theorem unitaryRep_def (Hhat Phat : ℝ) :
    unitaryRep (𝒱 := 𝒱) Hhat Phat =
      (poincareUnitaryRep Hhat Phat).restrict inhomSL2CToPoincare := by rfl

@[simp]
theorem poincareUnitaryRep_apply_toHilbert (Hhat Phat : ℝ) (g : PoincareGroup)
    (u : SurfaceVectorSpace 𝒱) :
    poincareUnitaryRep Hhat Phat g (toHilbert u) =
      toHilbert (poincareActVec Hhat Phat g u) := by
  change (poincareActHilbertLIE Hhat Phat g).toContinuousLinearEquiv.toContinuousLinearMap
    (toHilbert u) = _
  exact poincareActHilbertLIE_toHilbert Hhat Phat g u

/-- Theorem `t.b.2` for the Poincaré group: `poincareUnitaryRep` is unitary. -/
theorem isUnitary_poincareUnitaryRep (Hhat Phat : ℝ) :
    (poincareUnitaryRep (𝒱 := 𝒱) Hhat Phat).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g v
  exact (poincareActHilbertLIE Hhat Phat g).norm_map v

/-- Theorem `t.b.2`: `unitaryRep` is a unitary representation of inhomogeneous
$\mathrm{SL}(2, \mathbb{C})$ on `QuantumHilbertSpace 𝒱`. -/
theorem isUnitary_unitaryRep (Hhat Phat : ℝ) :
    (unitaryRep (𝒱 := 𝒱) Hhat Phat).IsUnitary :=
  (isUnitary_poincareUnitaryRep Hhat Phat).restrict inhomSL2CToPoincare

@[simp]
theorem poincareUnitaryRep_apply_ofSurfacePiece (Hhat Phat : ℝ) (g : PoincareGroup)
    (s : SurfacePieceSection 𝒱) :
    poincareUnitaryRep Hhat Phat g (ofSurfacePiece s) =
      ofSurfacePiece (poincareActSection Hhat Phat g s) := by
  rw [ofSurfacePiece_def s, ofSurfacePiece_def (poincareActSection Hhat Phat g s),
    poincareUnitaryRep_apply_toHilbert, poincareActVec_elemVector]

/-- Eq. `e.u.4`: action of `unitaryRep Hhat Phat g` on an elementary surface piece section. -/
@[simp]
theorem unitaryRep_apply_ofSurfacePiece (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (s : SurfacePieceSection 𝒱) :
    unitaryRep Hhat Phat g (ofSurfacePiece s) =
      ofSurfacePiece (sl2ActSection Hhat Phat g s) := by
  rw [unitaryRep_def, ContRepresentation.restrict_apply_apply,
    poincareUnitaryRep_apply_ofSurfacePiece Hhat Phat _ s, sl2ActSection_def]

theorem unitaryRep_mul_apply_ofSurfacePiece (Hhat Phat : ℝ) (g h : InhomogeneousSL2C)
    (s : SurfacePieceSection 𝒱) :
    unitaryRep Hhat Phat g (unitaryRep Hhat Phat h (ofSurfacePiece s)) =
      unitaryRep Hhat Phat (g * h) (ofSurfacePiece s) :=
  (congrArg (fun T ↦ T (ofSurfacePiece s)) (map_mul (unitaryRep Hhat Phat) g h)).symm

/-- Equivariance of `poincareUnitaryRep` on arbitrary multi-piece `SurfaceSection 𝒱` families. -/
@[simp]
theorem poincareUnitaryRep_apply_surfaceSection (Hhat Phat : ℝ) (g : PoincareGroup)
    (σ : SurfaceSection 𝒱) :
    poincareUnitaryRep Hhat Phat g σ.toHilbert =
      (poincareActSurfaceSection Hhat Phat g σ).toHilbert := by
  rw [SurfaceSection.toHilbert_def, SurfaceSection.toHilbert_def,
    poincareUnitaryRep_apply_toHilbert, poincareActVec_toVector]

/-- Equivariance of `unitaryRep` on arbitrary multi-piece `SurfaceSection 𝒱` families
(Eq. `e.u.4`). -/
@[simp]
theorem unitaryRep_apply_surfaceSection (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (σ : SurfaceSection 𝒱) :
    unitaryRep Hhat Phat g σ.toHilbert =
      (sl2ActSurfaceSection Hhat Phat g σ).toHilbert := by
  rw [unitaryRep_def, ContRepresentation.restrict_apply_apply,
    SurfaceSection.toHilbert_def, SurfaceSection.toHilbert_def,
    poincareUnitaryRep_apply_toHilbert, sl2ActVec_toVector]

/-- Concrete `n = 2` equivariance and norm-preservation theorem connecting
`MulAction InhomogeneousSL2C SpacelikeSurface` (`g • twoFrameSurface`) to `unitaryRep` on
`twoFrameSection v₀ v₁`. -/
theorem unitaryRep_apply_twoFrameSection (Hhat Phat : ℝ) (g : InhomogeneousSL2C)
    (v₀ v₁ : WithLp 2 (TauCeti.Complexification 𝒱)) :
    let σ' := sl2ActSurfaceSection Hhat Phat g (twoFrameSection v₀ v₁)
    unitaryRep Hhat Phat g (twoFrameSection v₀ v₁).toHilbert = σ'.toHilbert ∧
    σ'.surface = g • twoFrameSurface ∧
    ‖σ'.toHilbert‖ ^ 2 = ‖v₀‖ ^ 2 + 2 * ‖v₁‖ ^ 2 ∧
    (∀ y : Spacetime,
      σ'.fields (Fin.cast (twoFrameSurface_n.symm.trans
          (inhomSL2C_smul_surface_n g twoFrameSurface).symm) 0) y =
        phaseFactor Hhat Phat g stdFrame • v₀) ∧
    (∀ y : Spacetime,
      σ'.fields (Fin.cast (twoFrameSurface_n.symm.trans
          (inhomSL2C_smul_surface_n g twoFrameSurface).symm) 1) y =
        phaseFactor Hhat Phat g ((boostX3 (1 : ℝ) : LorentzGroup4) • stdFrame) • v₁) := by
  intro σ'
  have hrep : unitaryRep Hhat Phat g (twoFrameSection v₀ v₁).toHilbert = σ'.toHilbert :=
    unitaryRep_apply_surfaceSection Hhat Phat g (twoFrameSection v₀ v₁)
  refine ⟨hrep, rfl, ?_, ?_, ?_⟩
  · rw [← hrep, (isUnitary_unitaryRep Hhat Phat).norm_map, norm_sq_twoFrameSection]
  · intro y
    have hact := sl2ActSurfaceSection_fields Hhat Phat g (twoFrameSection v₀ v₁)
      (Fin.cast twoFrameSurface_n.symm 0) y
    have hfr : (twoFrameSection v₀ v₁).surface.frames (Fin.cast twoFrameSurface_n.symm 0) =
        stdFrame := twoFrameSurface_frames_zero
    have hf : (twoFrameSection v₀ v₁).fields (Fin.cast twoFrameSurface_n.symm 0) (g⁻¹ • y) =
        v₀ := by
      have h := SurfaceSection.const_fields twoFrameSurface
        (fun u ↦ ![v₀, v₁] (Fin.cast twoFrameSurface_n u))
        (Fin.cast twoFrameSurface_n.symm 0) (g⁻¹ • y)
      exact h.trans (by simp [Fin.cast])
    exact hact.trans (by rw [hfr, hf])
  · intro y
    have hact := sl2ActSurfaceSection_fields Hhat Phat g (twoFrameSection v₀ v₁)
      (Fin.cast twoFrameSurface_n.symm 1) y
    have hfr : (twoFrameSection v₀ v₁).surface.frames (Fin.cast twoFrameSurface_n.symm 1) =
        (boostX3 (1 : ℝ) : LorentzGroup4) • stdFrame := twoFrameSurface_frames_one
    have hf : (twoFrameSection v₀ v₁).fields (Fin.cast twoFrameSurface_n.symm 1) (g⁻¹ • y) =
        v₁ := by
      have h := SurfaceSection.const_fields twoFrameSurface
        (fun u ↦ ![v₀, v₁] (Fin.cast twoFrameSurface_n u))
        (Fin.cast twoFrameSurface_n.symm 1) (g⁻¹ • y)
      exact h.trans (by simp [Fin.cast])
    exact hact.trans (by rw [hfr, hf])

end HilbertRepresentation

/-! ### Non-Vacuity and Continuity Counterexamples (Section 4) -/

section Counterexamples

private theorem spacetime_zero_apply (i : Fin 4) : (0 : Spacetime) i = 0 := by simp

private noncomputable def unitVec {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [Nontrivial 𝒱] : WithLp 2 (TauCeti.Complexification 𝒱) :=
  let x := (exists_ne (0 : 𝒱)).choose
  WithLp.complexificationOfRealLI (‖x‖⁻¹ • x)

private theorem norm_unitVec {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [Nontrivial 𝒱] : ‖(unitVec : WithLp 2 (TauCeti.Complexification 𝒱))‖ = 1 := by
  dsimp [unitVec]
  rw [LinearIsometry.norm_map, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (exists_ne (0 : 𝒱)).choose_spec)

private noncomputable def stdUnitPiece {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [Nontrivial 𝒱] : SurfacePieceSection 𝒱 :=
  SurfacePieceSection.constRect stdFrame 1
    (by rw [lorentzGroup4_one_apply, stdFrame_f₀])
    (by rw [lorentzGroup4_one_apply, stdFrame_f₁])
    0 0 (spacetime_zero_apply 0) (spacetime_zero_apply 1) 1 1 one_ne_zero one_ne_zero unitVec

private theorem stdUnitPiece_frame {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [Nontrivial 𝒱] : (stdUnitPiece (𝒱 := 𝒱)).frame = stdFrame :=
  SurfacePieceSection.constRect_frame _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem stdUnitPiece_sliceCoord {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [Nontrivial 𝒱] :
    (stdUnitPiece (𝒱 := 𝒱)).sliceCoord = (0, 0) := by
  dsimp only [stdUnitPiece]
  rw [SurfacePieceSection.constRect_sliceCoord, frameCoord_zero]
  rfl

private theorem norm_ofSurfacePiece_stdUnitPiece {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [Nontrivial 𝒱] :
    ‖ofSurfacePiece (stdUnitPiece (𝒱 := 𝒱))‖ = 1 := by
  have h := norm_ofSurfacePiece_constRect stdFrame 1
    (by rw [lorentzGroup4_one_apply, stdFrame_f₀])
    (by rw [lorentzGroup4_one_apply, stdFrame_f₁])
    0 0 (spacetime_zero_apply 0) (spacetime_zero_apply 1) 1 1 one_ne_zero one_ne_zero
    (unitVec (𝒱 := 𝒱))
  change ‖ofSurfacePiece (stdUnitPiece (𝒱 := 𝒱))‖ = _ at h
  simpa [norm_unitVec] using h

private theorem norm_sub_eq_sqrt_two_of_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) :
    ‖x - y‖ = Real.sqrt 2 := by
  have hsq : ‖x - y‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hx, hy, hxy]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp
    (hsq.trans (Real.sq_sqrt (by norm_num)).symm)

private theorem not_continuous_of_zero_indicator {E : Type*} [NormedAddCommGroup E]
    {c : E} (hc : c ≠ 0) {f : ℝ → E} (hf0 : f 0 = c) (hfne : ∀ t : ℝ, t ≠ 0 → f t = 0) :
    ¬ Continuous f := by
  intro hcont
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfc : Filter.Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) Filter.atTop (nhds c) := by
    rw [← hf0]
    exact hcont.continuousAt.tendsto.comp htend
  have hfzero : Filter.Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) = fun _ ↦ 0 := by
      funext n
      refine hfne _ (one_div_ne_zero ?_)
      positivity
    rw [heq]
    exact tendsto_const_nhds
  exact hc (tendsto_nhds_unique hfc hfzero)

/-- Non-degeneracy of the unitary representation and explicit phase formulas along time
translations `t • e₀` and spatial translations `x • e₁` on `stdFrame`. -/
theorem exists_nondegenerate_unitary_orbit {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [Nontrivial 𝒱] (Hhat Phat : ℝ) :
    ∃ v₀ : QuantumHilbertSpace 𝒱,
      ‖v₀‖ = 1 ∧
      (∀ t : ℝ, t ≠ 0 →
        ⟪unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) v₀, v₀⟫_ℂ = 0 ∧
        ‖unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) v₀‖ = 1 ∧
        ‖unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) v₀ - v₀‖ = Real.sqrt 2) ∧
      (∀ t : ℝ, phaseFactor Hhat Phat (inhomSL2CMk (t • e₀) 1) stdFrame =
        Complex.exp (Complex.I * ((Hhat * t : ℝ) : ℂ))) ∧
      (∀ x : ℝ, phaseFactor Hhat Phat (inhomSL2CMk (x • e₁) 1) stdFrame =
        Complex.exp (-Complex.I * ((Phat * x : ℝ) : ℂ))) := by
  let v₀ : QuantumHilbertSpace 𝒱 := ofSurfacePiece (stdUnitPiece (𝒱 := 𝒱))
  have hv₀ : ‖v₀‖ = 1 := norm_ofSurfacePiece_stdUnitPiece
  refine ⟨v₀, hv₀, ?_, ?_, ?_⟩
  · intro t ht
    have hnorm : ‖unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) v₀‖ = 1 := by
      rw [(isUnitary_unitaryRep Hhat Phat).norm_map, hv₀]
    have hslice : (sl2ActSection Hhat Phat (inhomSL2CMk (t • e₀) 1)
        (stdUnitPiece (𝒱 := 𝒱))).sliceCoord ≠ (stdUnitPiece (𝒱 := 𝒱)).sliceCoord := by
      rw [sl2ActSection_def, poincareActSection_sliceCoord, inhomSL2CToPoincare_mk,
        stdUnitPiece_sliceCoord, stdUnitPiece_frame, poincareMk_right, poincareMk_left,
        map_one, Subgroup.coe_one, one_smul, toAdd_ofAdd, frameCoord_smul, frameCoord_stdFrame]
      intro heq
      have h0 := congrArg Prod.fst heq
      simp only [Prod.fst_add, zero_add, Prod.smul_fst, smul_eq_mul, e₀_apply, ↓reduceIte,
        mul_one] at h0
      exact ht h0
    have horth : ⟪unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) v₀, v₀⟫_ℂ = 0 := by
      change ⟪unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) (ofSurfacePiece stdUnitPiece),
        ofSurfacePiece stdUnitPiece⟫_ℂ = 0
      rw [unitaryRep_apply_ofSurfacePiece, ofSurfacePiece_def, ofSurfacePiece_def,
        inner_toHilbert, ← surfaceSesqInner_def]
      exact surfaceSesqInner_elemVector_eq_zero_of_slice_ne hslice.symm
    exact ⟨horth, hnorm, norm_sub_eq_sqrt_two_of_orth hnorm hv₀ horth⟩
  · intro t
    rw [phaseFactor_mk, one_smul, stdFrame_f₀, stdFrame_f₁, minkowskiInner_smul_left,
      minkowskiInner_add_right, minkowskiInner_smul_right, minkowskiInner_smul_right,
      minkowskiInner_e₀_self, show minkowskiInner e₀ e₁ = 0 by
        rw [e₀_def, e₁_def, minkowskiInner_stdBasis]; simp]
    push_cast
    ring_nf
  · intro x
    rw [phaseFactor_mk, one_smul, stdFrame_f₀, stdFrame_f₁, minkowskiInner_smul_left,
      minkowskiInner_add_right, minkowskiInner_smul_right, minkowskiInner_smul_right,
      minkowskiInner_e₁_self, show minkowskiInner e₁ e₀ = 0 by
        rw [e₁_def, e₀_def, minkowskiInner_stdBasis]; simp]
    push_cast
    ring_nf

/-- Explicit one-parameter diagonal $\mathrm{SL}(2, \mathbb{C})$ boost curve in the
$x^3$-direction with rapidity $\zeta$. -/
def sl2BoostX3 (ζ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![((Real.exp (ζ / 2) : ℝ) : ℂ), 0],
      ![0, ((Real.exp (-ζ / 2) : ℝ) : ℂ)]], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, sub_zero, ← Complex.ofReal_mul, ← Real.exp_add]
    norm_cast
    rw [show ζ / 2 + -ζ / 2 = 0 by ring, Real.exp_zero]⟩

theorem sl2BoostX3_def (ζ : ℝ) :
    sl2BoostX3 ζ =
      ⟨Matrix.of ![![((Real.exp (ζ / 2) : ℝ) : ℂ), 0],
          ![0, ((Real.exp (-ζ / 2) : ℝ) : ℂ)]], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, sub_zero, ← Complex.ofReal_mul, ← Real.exp_add]
        norm_cast
        rw [show ζ / 2 + -ζ / 2 = 0 by ring, Real.exp_zero]⟩ := by rfl

theorem continuous_sl2BoostX3 : Continuous sl2BoostX3 := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  fin_cases i <;> fin_cases j <;> dsimp [sl2BoostX3]
  · exact Complex.continuous_ofReal.comp ((Real.continuous_exp).comp (continuous_id.div_const 2))
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp
      ((Real.continuous_exp).comp ((continuous_id.neg).div_const 2))

@[simp]
theorem sl2BoostX3_zero : sl2BoostX3 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2BoostX3]

theorem sl2BoostX3_smul_stdFrame_f₀_three (ζ : ℝ) :
    (sl2BoostX3 ζ • stdFrame).f₀ 3 = Real.sinh ζ := by
  rw [sl2_smul_frame_f₀, stdFrame_f₀]
  change ((spinorToLorentz (sl2BoostX3 ζ) : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) e₀ 3 =
    Real.sinh ζ
  rw [spinorToLorentz_apply, pauliMatrix_e₀, Matrix.mul_one, pauliInv_apply_3]
  simp only [sl2BoostX3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    RCLike.star_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.conj_ofReal, zero_mul, add_zero, zero_add, Complex.sub_re,
    ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.exp_add]
  rw [show ζ / 2 + ζ / 2 = ζ by ring, show -ζ / 2 + -ζ / 2 = -ζ by ring, Real.sinh_eq]

theorem sl2BoostX3_smul_stdFrame_ne {ζ : ℝ} (hζ : ζ ≠ 0) :
    sl2BoostX3 ζ • stdFrame ≠ stdFrame := by
  intro h
  have h3 := congrArg (fun F : SpacelikeFrame ↦ F.f₀ 3) h
  rw [sl2BoostX3_smul_stdFrame_f₀_three, stdFrame_f₀, e₀_apply] at h3
  norm_num at h3
  exact hζ h3

private theorem inner_self_eq_one_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : E} (hv : ‖v‖ = 1) : ⟪v, v⟫_ℂ = 1 := by
  apply Complex.ext
  · rw [Complex.one_re, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ), hv, one_pow]
  · rw [Complex.one_im, ← RCLike.im_to_complex, inner_self_im (𝕜 := ℂ)]

/-- Counterexample (1) showing discontinuity of the Section 4 representation: for nontrivial
`𝒱`, the time-translation orbit `t ↦ unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) v₀` and its
diagonal matrix coefficient fail to be continuous. -/
theorem not_continuous_translation_unitaryRep {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [Nontrivial 𝒱] (Hhat Phat : ℝ) :
    ∃ v₀ : QuantumHilbertSpace 𝒱,
      ‖v₀‖ = 1 ∧
      ¬ Continuous (fun t : ℝ ↦ unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) v₀) ∧
      ¬ Continuous (fun t : ℝ ↦
        ⟪unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) v₀, v₀⟫_ℂ) := by
  obtain ⟨v₀, hv₀, horb, _, _⟩ := exists_nondegenerate_unitary_orbit (𝒱 := 𝒱) Hhat Phat
  have hnot_coeff :
      ¬ Continuous (fun t : ℝ ↦ ⟪unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) v₀, v₀⟫_ℂ) := by
    refine not_continuous_of_zero_indicator (c := (1 : ℂ)) one_ne_zero ?_ ?_
    · rw [zero_smul, inhomSL2CMk_one, map_one, one_apply_eq_self]
      exact inner_self_eq_one_of_norm_eq_one hv₀
    · intro t ht
      exact (horb t ht).1
  refine ⟨v₀, hv₀, ?_, hnot_coeff⟩
  intro hcont
  exact hnot_coeff (hcont.inner continuous_const)

/-- Counterexample (2) showing discontinuity of the Section 4 representation: for nontrivial
`𝒱`, the continuous $\mathrm{SL}(2, \mathbb{C})$ boost curve
`ζ ↦ unitaryRep Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ)) v₀` and its diagonal matrix coefficient
fail to be continuous. -/
theorem not_continuous_boost_unitaryRep {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [Nontrivial 𝒱] (Hhat Phat : ℝ) :
    ∃ v₀ : QuantumHilbertSpace 𝒱,
      ‖v₀‖ = 1 ∧
      (∀ ζ : ℝ, ζ ≠ 0 →
        ⟪unitaryRep Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ)) v₀, v₀⟫_ℂ = 0 ∧
        ‖unitaryRep Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ)) v₀ - v₀‖ = Real.sqrt 2) ∧
      ¬ Continuous (fun ζ : ℝ ↦ unitaryRep Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ)) v₀) ∧
      ¬ Continuous (fun ζ : ℝ ↦
        ⟪unitaryRep Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ)) v₀, v₀⟫_ℂ) := by
  let v₀ : QuantumHilbertSpace 𝒱 := ofSurfacePiece (stdUnitPiece (𝒱 := 𝒱))
  have hv₀ : ‖v₀‖ = 1 := norm_ofSurfacePiece_stdUnitPiece
  have horb : ∀ ζ : ℝ, ζ ≠ 0 →
      ⟪unitaryRep Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ)) v₀, v₀⟫_ℂ = 0 ∧
      ‖unitaryRep Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ)) v₀ - v₀‖ = Real.sqrt 2 := by
    intro ζ hζ
    have hnorm : ‖unitaryRep Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ)) v₀‖ = 1 := by
      rw [(isUnitary_unitaryRep Hhat Phat).norm_map, hv₀]
    have hframe : (sl2ActSection Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ))
        (stdUnitPiece (𝒱 := 𝒱))).frame ≠ (stdUnitPiece (𝒱 := 𝒱)).frame := by
      rw [sl2ActSection_frame, inhomSL2CMk_right, stdUnitPiece_frame]
      exact sl2BoostX3_smul_stdFrame_ne hζ
    have horth : ⟪unitaryRep Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ)) v₀, v₀⟫_ℂ = 0 := by
      change ⟪unitaryRep Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ)) (ofSurfacePiece stdUnitPiece),
        ofSurfacePiece stdUnitPiece⟫_ℂ = 0
      rw [unitaryRep_apply_ofSurfacePiece, ofSurfacePiece_def, ofSurfacePiece_def,
        inner_toHilbert, ← surfaceSesqInner_def]
      exact surfaceSesqInner_elemVector_eq_zero_of_frame_ne hframe.symm
    exact ⟨horth, norm_sub_eq_sqrt_two_of_orth hnorm hv₀ horth⟩
  have hnot_coeff :
      ¬ Continuous (fun ζ : ℝ ↦
        ⟪unitaryRep Hhat Phat (inhomSL2CMk 0 (sl2BoostX3 ζ)) v₀, v₀⟫_ℂ) := by
    refine not_continuous_of_zero_indicator (c := (1 : ℂ)) one_ne_zero ?_ ?_
    · rw [sl2BoostX3_zero, inhomSL2CMk_one, map_one, one_apply_eq_self]
      exact inner_self_eq_one_of_norm_eq_one hv₀
    · intro ζ hζ
      exact (horb ζ hζ).1
  refine ⟨v₀, hv₀, horb, ?_, hnot_coeff⟩
  intro hcont
  exact hnot_coeff (hcont.inner continuous_const)

/-- Counterexample (3) showing discontinuity of the Section 4 representation: neither
`unitaryRep` nor `poincareUnitaryRep` is strongly continuous in the natural product topologies on
`Spacetime × SL(2, ℂ)` and `Spacetime × L` whenever `𝒱` is nontrivial. -/
theorem not_stronglyContinuous_unitaryRep {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [Nontrivial 𝒱] (Hhat Phat : ℝ) :
    ∃ v₀ : QuantumHilbertSpace 𝒱,
      ¬ Continuous (fun p : Spacetime × Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
        unitaryRep Hhat Phat (inhomSL2CMk p.1 p.2) v₀) ∧
      ¬ Continuous (fun p : Spacetime × LorentzGroup4 ↦
        poincareUnitaryRep Hhat Phat (poincareMk p.1 p.2) v₀) := by
  obtain ⟨v₀, _, hnot_sl2, _⟩ := not_continuous_translation_unitaryRep (𝒱 := 𝒱) Hhat Phat
  refine ⟨v₀, ?_, ?_⟩
  · intro hcont
    apply hnot_sl2
    have hcurve : Continuous (fun t : ℝ ↦
        (t • e₀, (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ))) :=
      (continuous_id.smul continuous_const).prodMk continuous_const
    have hcomp := hcont.comp hcurve
    simpa only [Function.comp_def] using hcomp
  · intro hcont
    apply hnot_sl2
    have hcurve : Continuous (fun t : ℝ ↦ (t • e₀, (1 : LorentzGroup4))) :=
      (continuous_id.smul continuous_const).prodMk continuous_const
    have hpoinc : (fun t : ℝ ↦ unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) v₀) =
        fun t : ℝ ↦ poincareUnitaryRep Hhat Phat (poincareMk (t • e₀) 1) v₀ := by
      funext t
      have hg : inhomSL2CToPoincare (inhomSL2CMk (t • e₀) 1) = poincareMk (t • e₀) 1 := by
        rw [inhomSL2CToPoincare_mk, map_one, Subgroup.coe_one]
      rw [unitaryRep_def, ContRepresentation.restrict_apply_apply, hg]
    rw [hpoinc]
    have hcomp := hcont.comp hcurve
    simpa only [Function.comp_def] using hcomp

/-- Counterexample (4) showing weak discontinuity of the Section 4 representation: neither
`unitaryRep` nor `poincareUnitaryRep` is weakly continuous in the natural product topologies on
`Spacetime × SL(2, ℂ)` and `Spacetime × L` whenever `𝒱` is nontrivial. -/
theorem not_weaklyContinuous_unitaryRep {𝒱 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [Nontrivial 𝒱] (Hhat Phat : ℝ) :
    ∃ v₀ : QuantumHilbertSpace 𝒱,
      ¬ Continuous (fun p : Spacetime × Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
        ⟪unitaryRep Hhat Phat (inhomSL2CMk p.1 p.2) v₀, v₀⟫_ℂ) ∧
      ¬ Continuous (fun p : Spacetime × LorentzGroup4 ↦
        ⟪poincareUnitaryRep Hhat Phat (poincareMk p.1 p.2) v₀, v₀⟫_ℂ) := by
  obtain ⟨v₀, _, _, hnot_sl2⟩ := not_continuous_translation_unitaryRep (𝒱 := 𝒱) Hhat Phat
  refine ⟨v₀, ?_, ?_⟩
  · intro hcont
    apply hnot_sl2
    have hcurve : Continuous (fun t : ℝ ↦
        (t • e₀, (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ))) :=
      (continuous_id.smul continuous_const).prodMk continuous_const
    have hcomp := hcont.comp hcurve
    simpa only [Function.comp_def] using hcomp
  · intro hcont
    apply hnot_sl2
    have hcurve : Continuous (fun t : ℝ ↦ (t • e₀, (1 : LorentzGroup4))) :=
      (continuous_id.smul continuous_const).prodMk continuous_const
    have hpoinc :
        (fun t : ℝ ↦ ⟪unitaryRep Hhat Phat (inhomSL2CMk (t • e₀) 1) v₀, v₀⟫_ℂ) =
        fun t : ℝ ↦ ⟪poincareUnitaryRep Hhat Phat (poincareMk (t • e₀) 1) v₀, v₀⟫_ℂ := by
      funext t
      have hg : inhomSL2CToPoincare (inhomSL2CMk (t • e₀) 1) = poincareMk (t • e₀) 1 := by
        rw [inhomSL2CToPoincare_mk, map_one, Subgroup.coe_one]
      rw [unitaryRep_def, ContRepresentation.restrict_apply_apply, hg]
    rw [hpoinc]
    have hcomp := hcont.comp hcurve
    simpa only [Function.comp_def] using hcomp

end Counterexamples

end Papers.arxiv_2303_00156
