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

public import PaperLib.Geometry.Manifold.PoissonManifold.LiePoisson
public import Papers.arxiv_2307_04177.Equivalence
public import TauCeti.Geometry.Manifold.Projectivization.Atlas

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Global Slit Dual `L* \ {0}`, Projective Dual `ℙ(L*)`, and Lie–Kirillov Bracket

Formalizes the global, basis-independent slit dual manifold `SlitDual L`, projective dual manifold
`ProjDual L`, Lie–Poisson bracket `slitLiePoissonBracket L` on `L* \ {0}`, and reduced
Lie–Kirillov structure on `ℙ(L*)` for an arbitrary finite-dimensional real normed Lie algebra `L`
(`arXiv:2307.04177v3`, Examples 3.3, 4.5, and 5.6, Eqs. (20)–(22)). All results are proved under
standard Lean axioms.

## Main declarations

1. **Global slit dual `SlitDual L` and projective dual `ProjDual L`**:
   - `SlitDual L`: nominal open submanifold `{α : L →L[ℝ] ℝ // α ≠ 0}` with smooth `ℝˣ`-scaling.
   - `ProjDual L`: nominal smooth manifold wrapper over `Projectivization ℝ (L →L[ℝ] ℝ)` modeled on
     `Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ`, avoiding orphan instances on `ℙ ℝ (L →L[ℝ] ℝ)`,
     together with `ProjDual.diffeomorphOfBasis` for any chosen dual basis `bDual`.
   - `projDualQuotient`: global `SmoothPrincipalQuotient` from `SlitDual L` onto `ProjDual L`.
2. **Global Lie–Poisson and Lie–Kirillov brackets on `SlitDual L` and `ProjDual L`**:
   - `slitLinearFun`: global linear Hamiltonian `ξ^ℓ(α) = α(ξ)` on `SlitDual L`.
   - `slitLiePoissonBracket L`: restriction of `-(LieAlgebra.liePoissonBracket L)` to `SlitDual L`,
     proved to be a `unitsRealCharacter`-homogeneous Poisson bracket satisfying
     `{ξ₁^ℓ, ξ₂^ℓ} = -([ξ₁, ξ₂])^ℓ` (Eq. (20)).
   - `isPoissonScalingAction_slitDual`, `projDual_lieKirillovBracket_linear`,
     `projDual_symbolVectorField_comp_proj` (Eq. (21)),
     `projDual_projective_ratio_formula` (Eq. (22)), and `exists_projDual_ratio_fun`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti
open PaperLib (NormedLieRing NormedLieAlgebra)
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 1. Global slit dual `SlitDual L` and projective dual `ProjDual L` -/

section SlitDualDef

/-- Nominal open submanifold `L* \ {0}` wrapping nonzero continuous linear functionals on `L`. -/
@[ext]
structure SlitDual (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] where
  /-- Underlying continuous linear functional in `L →L[ℝ] ℝ`. -/
  val : L →L[ℝ] ℝ
  /-- Nonvanishing of the functional. -/
  ne_zero : val ≠ 0

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- The open set `{α : L →L[ℝ] ℝ | α ≠ 0}` of nonzero continuous linear functionals on `L`. -/
theorem isOpen_slitDual_set : IsOpen {α : L →L[ℝ] ℝ | α ≠ 0} :=
  isOpen_ne

namespace SlitDual

instance instNonempty [Nontrivial L] : Nonempty (SlitDual L) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  obtain ⟨α, hα⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hx
  exact ⟨⟨α, fun h ↦ hα (by simp [h])⟩⟩

/-- Linear scaling action `s • α = (s : ℝ) • α` of `ℝˣ` on `SlitDual L`. -/
instance instMulActionUnits : MulAction ℝˣ (SlitDual L) where
  smul s α := ⟨(s : ℝ) • α.val, smul_ne_zero s.ne_zero α.ne_zero⟩
  one_smul α := SlitDual.ext (one_smul ℝ α.val)
  mul_smul s t α := SlitDual.ext (mul_smul (s : ℝ) (t : ℝ) α.val)

@[simp] theorem val_smul (s : ℝˣ) (α : SlitDual L) :
    (s • α).val = (s : ℝ) • α.val := rfl

/-- Subspace topology on `SlitDual L` induced by `SlitDual.val`. -/
instance instTopologicalSpace : TopologicalSpace (SlitDual L) :=
  TopologicalSpace.induced SlitDual.val inferInstance

private def equivSubtype : SlitDual L ≃ₜ {α : L →L[ℝ] ℝ // α ≠ 0} where
  toFun α := ⟨α.val, α.ne_zero⟩
  invFun α := ⟨α.1, α.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_induced_dom

/-- The canonical inclusion `SlitDual.val : SlitDual L → (L →L[ℝ] ℝ)` is an open embedding. -/
theorem isOpenEmbedding_val :
    Topology.IsOpenEmbedding (SlitDual.val : SlitDual L → L →L[ℝ] ℝ) := by
  have hcomp : (SlitDual.val : SlitDual L → L →L[ℝ] ℝ) = Subtype.val ∘ equivSubtype := rfl
  rw [hcomp]
  exact isOpen_slitDual_set.isOpenEmbedding_subtypeVal.comp equivSubtype.isOpenEmbedding

/-- The canonical inclusion `SlitDual.val` is a local homeomorphism. -/
theorem isLocalHomeomorph_val :
    IsLocalHomeomorph (SlitDual.val : SlitDual L → L →L[ℝ] ℝ) :=
  isOpenEmbedding_val.isLocalHomeomorph

/-- Charted-space atlas on `SlitDual L` pulled back along `SlitDual.val`. -/
instance instChartedSpace : ChartedSpace (L →L[ℝ] ℝ) (SlitDual L) :=
  isLocalHomeomorph_val.chartedSpaceComap

/-- Smooth manifold structure on `SlitDual L`. -/
instance instIsManifold : IsManifold 𝓘(ℝ, L →L[ℝ] ℝ) ∞ (SlitDual L) :=
  isLocalHomeomorph_val.isManifold_chartedSpaceComap

/-- Hausdorff separation on `SlitDual L`. -/
instance instT2Space : T2Space (SlitDual L) :=
  isOpenEmbedding_val.t2Space

/-- `SlitDual L` is boundaryless. -/
instance instBoundarylessManifold : BoundarylessManifold 𝓘(ℝ, L →L[ℝ] ℝ) (SlitDual L) :=
  inferInstance

/-- A map into `SlitDual L` is smooth if and only if its composition with `SlitDual.val` is
smooth. -/
theorem contMDiff_iff {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {f : M → SlitDual L} :
    ContMDiff IM 𝓘(ℝ, L →L[ℝ] ℝ) ∞ f ↔
      ContMDiff IM 𝓘(ℝ, L →L[ℝ] ℝ) ∞ (SlitDual.val ∘ f) :=
  ⟨fun hf ↦ isLocalHomeomorph_val.contMDiff_chartedSpaceComap.comp hf,
    fun hf ↦ isLocalHomeomorph_val.contMDiff_chartedSpaceComap_iff.mpr
      ⟨isOpenEmbedding_val.isInducing.continuous_iff.mpr hf.continuous, hf⟩⟩

/-- The canonical inclusion `SlitDual.val` is smooth. -/
theorem contMDiff_val :
    ContMDiff 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, L →L[ℝ] ℝ) ∞ (SlitDual.val : SlitDual L → L →L[ℝ] ℝ) :=
  isLocalHomeomorph_val.contMDiff_chartedSpaceComap

/-- Bundled smooth inclusion `SlitDual L → (L →L[ℝ] ℝ)`. -/
@[expose] def inclMap : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; 𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ⟯ :=
  ⟨SlitDual.val, contMDiff_val⟩

@[simp] theorem inclMap_apply (α : SlitDual L) : inclMap α = α.val := rfl

/-- Joint smoothness of `ℝˣ`-scaling on `SlitDual L`. -/
instance instContMDiffSMulUnits :
    ContMDiffSMul 𝓘(ℝ, ℝ) 𝓘(ℝ, L →L[ℝ] ℝ) ∞ ℝˣ (SlitDual L) where
  contMDiff_smul :=
    contMDiff_iff.mpr <|
      (Units.contMDiff_val.comp contMDiff_fst).smul (contMDiff_val.comp contMDiff_snd)

/-- Smoothness of constant `ℝˣ`-scaling on `SlitDual L`. -/
instance instContMDiffConstSMulUnits :
    ContMDiffConstSMul 𝓘(ℝ, L →L[ℝ] ℝ) ∞ ℝˣ (SlitDual L) :=
  ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s⟩

end SlitDual

end SlitDualDef

section ProjDualDef

/-- Global projective dual space `ℙ(L*)`, wrapped as a nominal structure over
`Projectivization ℝ (L →L[ℝ] ℝ)` so manifold instances never attach to `ℙ ℝ (L →L[ℝ] ℝ)`. -/
@[ext]
structure ProjDual (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] where
  /-- Underlying projective line in `ℙ ℝ (L →L[ℝ] ℝ)`. -/
  val : ℙ ℝ (L →L[ℝ] ℝ)

namespace ProjDual

section Topology

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Subspace topology on `ProjDual L` induced by `ProjDual.val`. -/
instance instTopologicalSpace : TopologicalSpace (ProjDual L) :=
  TopologicalSpace.induced ProjDual.val inferInstance

/-- Canonical homeomorphism `ProjDual L ≃ₜ ℙ ℝ (L →L[ℝ] ℝ)`. -/
@[expose] def equivProjectivization : ProjDual L ≃ₜ ℙ ℝ (L →L[ℝ] ℝ) where
  toFun := ProjDual.val
  invFun := ProjDual.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance instT2Space : T2Space (ProjDual L) :=
  equivProjectivization.isEmbedding.t2Space

instance instNonempty [Nontrivial L] : Nonempty (ProjDual L) :=
  let ⟨α⟩ := (inferInstance : Nonempty (SlitDual L))
  ⟨⟨Projectivization.mk ℝ α.val α.ne_zero⟩⟩

end Topology

section ManifoldStructure

theorem finrank_dual_pos {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [Nontrivial L] : 0 < Module.finrank ℝ (L →L[ℝ] ℝ) := by
  have : Nontrivial (L →L[ℝ] ℝ) := by
    let ⟨α⟩ := (inferInstance : Nonempty (SlitDual L))
    exact ⟨⟨α.val, 0, α.ne_zero⟩⟩
  exact Module.finrank_pos

/-- Canonical linear coordinate identification `(L →L[ℝ] ℝ) ≃L[ℝ] Fin (dim - 1 + 1) → ℝ`. -/
@[expose] def coordEquiv (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [Nontrivial L] :
    (L →L[ℝ] ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1 + 1) → ℝ) :=
  let : NeZero (Module.finrank ℝ (L →L[ℝ] ℝ)) := ⟨(finrank_dual_pos (L := L)).ne'⟩
  ((Module.finBasis ℝ (L →L[ℝ] ℝ)).equivFun.trans
    (Projectivization.finSubOneAddOneLinearEquiv ℝ
      (Module.finrank ℝ (L →L[ℝ] ℝ)))).toContinuousLinearEquiv

/-- Canonical homeomorphism `ProjDual L ≃ₜ ℙ ℝ (Fin (dim - 1 + 1) → ℝ)`. -/
@[expose] def coordHomeomorph (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [Nontrivial L] :
    ProjDual L ≃ₜ ℙ ℝ (Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1 + 1) → ℝ) :=
  equivProjectivization.trans (coordEquiv L).mapProjectivization

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [Nontrivial L]

/-- Smooth charted-space atlas on `ProjDual L` modeled on
`Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ`, pulled back along a canonical basis of `L →L[ℝ] ℝ`. -/
instance instChartedSpace :
    ChartedSpace (Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) (ProjDual L) :=
  (coordHomeomorph L).isLocalHomeomorph.chartedSpaceComap

/-- Smooth manifold structure on `ProjDual L`. -/
instance instIsManifold :
    IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) ∞ (ProjDual L) :=
  (coordHomeomorph L).isLocalHomeomorph.isManifold_chartedSpaceComap

/-- `ProjDual L` is boundaryless. -/
instance instBoundarylessManifold :
    BoundarylessManifold 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) (ProjDual L) :=
  inferInstance

/-- Compactness of `ProjDual L` for finite-dimensional `L`. -/
instance instCompactSpace : CompactSpace (ProjDual L) :=
  equivProjectivization.symm.compactSpace

variable (L) in
/-- Smoothness of `ProjDual.coordHomeomorph L`. -/
theorem contMDiff_coordHomeomorph :
    ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ)
      𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) ∞ (coordHomeomorph L) :=
  (coordHomeomorph L).isLocalHomeomorph.contMDiff_chartedSpaceComap

/-- A map into `ProjDual L` is smooth iff it is continuous and its composition with
`ProjDual.coordHomeomorph L` is smooth. -/
theorem contMDiff_iff {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {f : M → ProjDual L} :
    ContMDiff IM 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) ∞ f ↔
      Continuous f ∧
      ContMDiff IM 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) ∞
        (coordHomeomorph L ∘ f) :=
  (coordHomeomorph L).isLocalHomeomorph.contMDiff_chartedSpaceComap_iff

/-- Any chosen dual basis `bDual : Module.Basis (Fin (n + 1)) ℝ (L →L[ℝ] ℝ)` induces a smooth
diffeomorphism `ProjDual L ≃ₘ ℙ ℝ (Fin (n + 1) → ℝ)`. -/
def diffeomorphOfBasis {n : ℕ} (bDual : Module.Basis (Fin (n + 1)) ℝ (L →L[ℝ] ℝ)) :
    ProjDual L ≃ₘ⟮𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯
      ℙ ℝ (Fin (n + 1) → ℝ) :=
  let eLin : (Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1 + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    (coordEquiv L).symm.toLinearEquiv.trans bDual.equivFun
  let hHomeo := coordHomeomorph L
  let dMap := Projectivization.mapDiffeomorph eLin ∞
  { toFun := fun p ↦ dMap (hHomeo p)
    invFun := fun q ↦ hHomeo.symm (dMap.symm q)
    left_inv := fun p ↦ by
      change hHomeo.symm (dMap.symm (dMap (hHomeo p))) = p
      rw [dMap.symm_apply_apply, hHomeo.symm_apply_apply]
    right_inv := fun q ↦ by
      change dMap (hHomeo (hHomeo.symm (dMap.symm q))) = q
      rw [hHomeo.apply_symm_apply, dMap.apply_symm_apply]
    contMDiff_toFun := dMap.contMDiff.comp (contMDiff_coordHomeomorph L)
    contMDiff_invFun :=
      (contMDiff_iff (f := fun q ↦ hHomeo.symm (dMap.symm q))).mpr
        ⟨hHomeo.symm.continuous.comp dMap.symm.continuous,
          dMap.symm.contMDiff.congr fun q ↦ by
            change hHomeo (hHomeo.symm (dMap.symm q)) = dMap.symm q
            exact hHomeo.apply_symm_apply _⟩ }

end ManifoldStructure

end ProjDual

end ProjDualDef

section ProjDualQuotient

variable (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Canonical projective quotient map `SlitDual L → ProjDual L`, `α ↦ [α]`. -/
@[expose] def projDualMk (α : SlitDual L) : ProjDual L :=
  ⟨Projectivization.mk ℝ α.val α.ne_zero⟩

@[simp] theorem projDualMk_val (α : SlitDual L) :
    (projDualMk L α).val = Projectivization.mk ℝ α.val α.ne_zero := rfl

theorem projDualMk_smul (s : ℝˣ) (α : SlitDual L) :
    projDualMk L (s • α) = projDualMk L α := by
  ext1; simp only [projDualMk_val, SlitDual.val_smul]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ α.ne_zero).mpr ⟨s, rfl⟩

variable [FiniteDimensional ℝ L] [Nontrivial L]

theorem contMDiff_projDualMk :
    ContMDiff 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) ∞
      (projDualMk L) := by
  rw [ProjDual.contMDiff_iff]
  refine ⟨ProjDual.equivProjectivization.continuous_invFun.comp
    (Projectivization.continuous_mk'.comp SlitDual.equivSubtype.continuous), fun α₀ ↦ ?_⟩
  refine Projectivization.contMDiffAt_of_eventually_eq_mk
    (F := fun α : SlitDual L ↦ ProjDual.coordEquiv L α.val) ?_ ?_
  · exact ((ProjDual.coordEquiv L).contDiff.contMDiff.comp SlitDual.contMDiff_val) α₀
  · refine Filter.Eventually.of_forall fun α ↦
      ⟨(ProjDual.coordEquiv L).map_ne_zero_iff.mpr α.ne_zero, ?_⟩
    change (ProjDual.coordEquiv L).mapProjectivization (Projectivization.mk ℝ α.val α.ne_zero) = _
    rw [ContinuousLinearEquiv.mapProjectivization_mk]

/-- Global smooth principal `ℝˣ`-quotient `SlitDual L → ProjDual L`. -/
@[expose] def projDualQuotient :
    SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ 𝓘(ℝ, L →L[ℝ] ℝ) (SlitDual L)
      𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) (ProjDual L) where
  proj := projDualMk L
  contMDiff_proj := contMDiff_projDualMk L
  surjective_proj p := by
    refine ⟨⟨p.val.rep, p.val.rep_ne_zero⟩, ?_⟩
    ext1; exact Projectivization.mk_rep p.val
  proj_smul := projDualMk_smul L
  exists_smul_eq {α β} h := by
    have hmk : Projectivization.mk ℝ α.val α.ne_zero = Projectivization.mk ℝ β.val β.ne_zero :=
      congrArg ProjDual.val h
    obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff ℝ α.val β.val α.ne_zero β.ne_zero).mp hmk
    exact ⟨s⁻¹, SlitDual.ext (inv_smul_eq_iff.mpr hs.symm)⟩
  smul_injective {s₁ s₂ α} h := by
    have hval : (s₁ : ℝ) • α.val = (s₂ : ℝ) • α.val := congrArg SlitDual.val h
    exact Units.ext (smul_left_injective ℝ α.ne_zero hval)
  exists_local_section k₀ := by
    let c := ProjDual.coordEquiv L
    let hHomeo := ProjDual.coordHomeomorph L
    obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen (hHomeo k₀)
    let U : Set (ProjDual L) := hHomeo ⁻¹' Projectivization.affineOpen i
    let σ₀ : ℙ ℝ (Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1 + 1) → ℝ) →
        Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1 + 1) → ℝ :=
      fun x ↦ Fin.insertNth (α := fun _ ↦ ℝ) i 1 (Projectivization.affineChart i x)
    have hσ₀_ne : ∀ x, σ₀ x ≠ 0 := fun x ↦ Fin.insertNth_one_ne_zero i _
    let σ : ProjDual L → SlitDual L := fun k ↦
      ⟨c.symm (σ₀ (hHomeo k)), (c.symm.map_ne_zero_iff).mpr (hσ₀_ne (hHomeo k))⟩
    have hU : IsOpen U := (Projectivization.isOpen_affineOpen i).preimage hHomeo.continuous
    have hσ_smooth : ContMDiffOn 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ)
        𝓘(ℝ, L →L[ℝ] ℝ) ∞ σ U := by
      have hσ₀_on := (Projectivization.contMDiffOn_insertNth_affineChart (𝕜 := ℝ) i ∞).comp
        (ProjDual.contMDiff_coordHomeomorph L).contMDiffOn (fun _ hk ↦ hk)
      have hval_on : ContMDiffOn 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ)
          𝓘(ℝ, L →L[ℝ] ℝ) ∞ (SlitDual.val ∘ σ) U :=
        (c.symm.contDiff.contMDiff.comp_contMDiffOn hσ₀_on)
      intro k hk
      exact SlitDual.isLocalHomeomorph_val.contMDiffWithinAt_chartedSpaceComap_iff.mpr
        ⟨SlitDual.isOpenEmbedding_val.isInducing.continuousWithinAt_iff.mpr
          (hval_on k hk).continuousWithinAt, hval_on k hk⟩
    have hproj_σ : ∀ k ∈ U, projDualMk L (σ k) = k := by
      intro k hk
      apply hHomeo.injective
      have heq1 : hHomeo (projDualMk L (σ k)) =
          c.mapProjectivization (Projectivization.mk ℝ (c.symm (σ₀ (hHomeo k)))
            ((c.symm.map_ne_zero_iff).mpr (hσ₀_ne (hHomeo k)))) := rfl
      rw [heq1, ContinuousLinearEquiv.mapProjectivization_mk]
      have heq2 : Projectivization.mk ℝ (c (c.symm (σ₀ (hHomeo k))))
          ((c.map_ne_zero_iff).mpr ((c.symm.map_ne_zero_iff).mpr (hσ₀_ne (hHomeo k)))) =
          Projectivization.mk ℝ (σ₀ (hHomeo k)) (hσ₀_ne (hHomeo k)) := by
        congr 1; exact c.apply_symm_apply _
      rw [heq2]
      have hleft := (Projectivization.affineChart (K := ℝ) i).left_inv
        (by rw [Projectivization.affineChart_source]; exact hk)
      rwa [Projectivization.affineChart_symm_apply] at hleft
    let τ : SlitDual L → ℝˣ := fun α ↦
      if h : c α.val i ≠ 0 then Units.mk0 (c α.val i) h else 1
    have hcoord_smooth : ContMDiff 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) ∞
        (fun α : SlitDual L ↦ c α.val i) := by
      have hL : ContDiff ℝ ∞ (fun μ : L →L[ℝ] ℝ ↦ c μ i) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
          (c : (L →L[ℝ] ℝ) →L[ℝ] _)).contDiff
      exact hL.contMDiff.comp SlitDual.contMDiff_val
    have hτ_ne : ∀ α ∈ projDualMk L ⁻¹' U, c α.val i ≠ 0 := by
      intro α hα
      have hmem : hHomeo (projDualMk L α) ∈ Projectivization.affineOpen i := hα
      have heq1 : hHomeo (projDualMk L α) =
          Projectivization.mk ℝ (c α.val) (c.map_ne_zero_iff.mpr α.ne_zero) := by
        change c.mapProjectivization (Projectivization.mk ℝ α.val α.ne_zero) = _
        rw [ContinuousLinearEquiv.mapProjectivization_mk]
      rw [heq1, Projectivization.mk_mem_affineOpen_iff] at hmem
      exact hmem
    have hτ_on : ContMDiffOn 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) ∞ τ (projDualMk L ⁻¹' U) := by
      intro α hα
      have hne := hτ_ne α hα
      have h_open : IsOpen {β : SlitDual L | c β.val i ≠ 0} :=
        isOpen_ne_fun hcoord_smooth.continuous continuous_const
      have h_nhds : {β : SlitDual L | c β.val i ≠ 0} ∈ 𝓝 α := h_open.mem_nhds hne
      have hval_at : ContMDiffAt 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) ∞
          (fun β : SlitDual L ↦ (τ β : ℝ)) α :=
        (hcoord_smooth α).congr_of_eventuallyEq (by
          filter_upwards [h_nhds] with β hβ
          simp [τ, hβ])
      have hτ_cont : ContinuousAt τ α :=
        Units.isOpenEmbedding_val.isInducing.continuousAt_iff.mpr hval_at.continuousAt
      have hτ_at : ContMDiffAt 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) ∞ τ α := by
        rw [contMDiffAt_iff]
        refine ⟨hτ_cont, ?_⟩
        simpa [Function.comp_def, Units.chartAt_apply] using (contMDiffAt_iff.mp hval_at).2
      exact hτ_at.contMDiffWithinAt
    refine ⟨U, σ, hU, hi, hσ_smooth, hproj_σ, τ, hτ_on, fun α hα ↦ ?_⟩
    have hne := hτ_ne α hα
    apply SlitDual.ext
    rw [SlitDual.val_smul]
    have hτ_eq : (τ α : ℝ) = c α.val i := by simp [τ, hne]
    rw [hτ_eq]
    have hσ_eq : (σ (projDualMk L α)).val = c.symm (σ₀ (hHomeo (projDualMk L α))) := rfl
    rw [hσ_eq]
    have hproj_eq : hHomeo (projDualMk L α) =
        Projectivization.mk ℝ (c α.val) (c.map_ne_zero_iff.mpr α.ne_zero) := by
      change c.mapProjectivization (Projectivization.mk ℝ α.val α.ne_zero) = _
      rw [ContinuousLinearEquiv.mapProjectivization_mk]
    rw [hproj_eq]
    have hσ₀_eq : σ₀ (Projectivization.mk ℝ (c α.val) (c.map_ne_zero_iff.mpr α.ne_zero)) =
        (c α.val i)⁻¹ • c α.val := by
      simp only [σ₀, Projectivization.affineChart_mk]
      exact Fin.insertNth_one_div_eq_inv_smul i (c α.val) hne
    rw [hσ₀_eq, map_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, c.symm_apply_apply]

@[simp] theorem projDualQuotient_proj :
    (projDualQuotient L).proj = projDualMk L := rfl

end ProjDualQuotient

/-! ### 2. Global Lie–Poisson and Lie–Kirillov brackets on `SlitDual L` and `ProjDual L` -/

section SlitLinearSection

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Global linear Hamiltonian `ξ^ℓ(α) = α(ξ)` on `SlitDual L`. -/
@[expose] def slitLinearFun (ξ : L) : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯ :=
  (LieAlgebra.dualCoord ξ).comp SlitDual.inclMap

@[simp] theorem slitLinearFun_apply (ξ : L) (α : SlitDual L) :
    slitLinearFun ξ α = α.val ξ := by
  simp [slitLinearFun]

theorem slitLinearFun_mem_homogeneous (ξ : L) :
    slitLinearFun ξ ∈ SmoothPrincipalQuotient.homogeneousFunctions
      (IP := 𝓘(ℝ, L →L[ℝ] ℝ)) (P := SlitDual L) unitsRealCharacter := by
  rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]
  intro s α
  simp [slitLinearFun_apply, SlitDual.val_smul]

end SlitLinearSection

section GlobalLieKirillov

variable {L : Type*} [NormedLieRing L] [NormedLieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Zero-extension of a smooth function on `SlitDual L` to `L →L[ℝ] ℝ`. -/
@[expose] def slitDualExtend (f : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) (μ : L →L[ℝ] ℝ) : ℝ :=
  @dite ℝ (μ ≠ 0) (Classical.propDecidable _) (fun h ↦ f ⟨μ, h⟩) (fun _ ↦ 0)

omit [FiniteDimensional ℝ L] in
@[simp] theorem slitDualExtend_apply (f : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) (α : SlitDual L) :
    slitDualExtend f α.val = f α := by
  simp only [slitDualExtend]
  split_ifs
  · rfl
  · exact absurd α.ne_zero ‹_›

omit [FiniteDimensional ℝ L] in
theorem contDiffAt_slitDualExtend (f : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) (α : SlitDual L) :
    ContDiffAt ℝ ∞ (slitDualExtend f) α.val := by
  have hf_at := f.contMDiff α
  have hmem : extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α α = α.val := by
    rw [SlitDual.isLocalHomeomorph_val.extChartAt_chartedSpaceComap_apply α α]
    simp
  have h2 : ContDiffAt ℝ ∞ (⇑f ∘ (extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).symm) α.val := by
    rw [← contDiffWithinAt_univ]
    simpa [hmem] using (contMDiffAt_iff.mp hf_at).2
  refine h2.congr_of_eventuallyEq ?_
  have htgt : (extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).target ∈ 𝓝 α.val := by
    have hopen : IsOpen (extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).target :=
      isOpen_extChartAt_target α
    refine hopen.mem_nhds ?_
    rw [← hmem]
    exact (extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).map_source (mem_extChartAt_source α)
  filter_upwards [htgt] with μ hμ
  let β : SlitDual L := (extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).symm μ
  have hβ_val : β.val = μ := by
    have h1 := (extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).right_inv hμ
    have h2' : extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α β = β.val := by
      rw [SlitDual.isLocalHomeomorph_val.extChartAt_chartedSpaceComap_apply α β]
      simp
    exact h2'.symm.trans h1
  have hμ_ne : μ ≠ 0 := hβ_val ▸ β.ne_zero
  have hβ_eq : β = ⟨μ, hμ_ne⟩ := SlitDual.ext hβ_val
  simp only [Function.comp_apply, slitDualExtend]
  split_ifs
  exact (congrArg f hβ_eq).symm

omit [FiniteDimensional ℝ L] in
theorem mfderiv_slitDual_val (α : SlitDual L) :
    mfderiv 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, L →L[ℝ] ℝ) (SlitDual.val : SlitDual L → L →L[ℝ] ℝ) α =
      (tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α.val).symm.toContinuousLinearMap.comp
        (tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).toContinuousLinearMap := by
  have hmem : extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α α = α.val := by
    rw [SlitDual.isLocalHomeomorph_val.extChartAt_chartedSpaceComap_apply α α]
    simp
  have htgt : (extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).target ∈ 𝓝 α.val := by
    have hopen : IsOpen (extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).target :=
      isOpen_extChartAt_target α
    refine hopen.mem_nhds ?_
    rw [← hmem]
    exact (extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).map_source (mem_extChartAt_source α)
  have hhas : HasMFDerivAt 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, L →L[ℝ] ℝ) SlitDual.val α
      ((tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α.val).symm.toContinuousLinearMap.comp
        (tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).toContinuousLinearMap) := by
    refine ⟨SlitDual.contMDiff_val.continuous.continuousAt, ?_⟩
    rw [hmem]
    have hid : (tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α.val).toContinuousLinearMap ∘L
        ((tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α.val).symm.toContinuousLinearMap.comp
          (tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).toContinuousLinearMap) ∘L
        (tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (L →L[ℝ] ℝ) := by
      ext ν; simp
    rw [hid]
    refine (hasFDerivAt_id α.val).hasFDerivWithinAt.congr_of_eventuallyEq ?_ (by
      dsimp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl, id_eq]
      rw [← hmem, (extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).left_inv (mem_extChartAt_source α)]
      simp)
    filter_upwards [nhdsWithin_le_nhds htgt] with μ hμ
    have h1 := (extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).right_inv hμ
    have h2' : extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α ((extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).symm μ) =
        ((extChartAt 𝓘(ℝ, L →L[ℝ] ℝ) α).symm μ).val := by
      rw [SlitDual.isLocalHomeomorph_val.extChartAt_chartedSpaceComap_apply α _]
      simp
    dsimp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl, id_eq]
    exact h2'.symm.trans h1
  exact hhas.mfderiv

omit [FiniteDimensional ℝ L] in
theorem mvfderiv_eq_fderiv_slitDualExtend (f : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯)
    (α : SlitDual L) (ν : L →L[ℝ] ℝ) :
    mvfderiv 𝓘(ℝ, L →L[ℝ] ℝ) f α ((tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).symm ν) =
      fderiv ℝ (slitDualExtend f) α.val ν := by
  have hf_comp : (f : SlitDual L → ℝ) = slitDualExtend f ∘ SlitDual.val := by
    ext β; exact (slitDualExtend_apply f β).symm
  have hd_ext : MDifferentiableAt 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) (slitDualExtend f) α.val :=
    ((contDiffAt_slitDualExtend f α).differentiableAt (by simp)).mdifferentiableAt
  have hd_val : MDifferentiableAt 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, L →L[ℝ] ℝ)
      (SlitDual.val : SlitDual L → L →L[ℝ] ℝ) α :=
    SlitDual.contMDiff_val.mdifferentiableAt (by simp)
  rw [mvfderiv_apply_eq_mfderiv_apply, hf_comp, mfderiv_comp α hd_ext hd_val,
    mfderiv_slitDual_val]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, mfderiv_eq_fderiv]
  rfl

/-- Basis-free dual gradient on `SlitDual L`: `slitDualGrad f α : L` is uniquely characterized
by `ν (slitDualGrad f α) = mvfderiv 𝓘(ℝ, L →L[ℝ] ℝ) f α ((tangentSpaceCastModel _ α).symm ν)`. -/
@[expose] def slitDualGrad (f : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) (α : SlitDual L) : L :=
  (LieAlgebra.doubleDualEquiv L).symm
    ((mvfderiv 𝓘(ℝ, L →L[ℝ] ℝ) f α).comp
      (tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).symm.toContinuousLinearMap)

theorem slitDualGrad_eq_dualGrad_extend (f : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯)
    (α : SlitDual L) :
    slitDualGrad f α = LieAlgebra.dualGrad (slitDualExtend f) α.val := by
  rw [LieAlgebra.dualGrad_def, slitDualGrad]
  congr 1
  ext ν
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  exact mvfderiv_eq_fderiv_slitDualExtend f α ν

@[simp] theorem apply_slitDualGrad (f : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) (α : SlitDual L)
    (ν : L →L[ℝ] ℝ) :
    ν (slitDualGrad f α) =
      mvfderiv 𝓘(ℝ, L →L[ℝ] ℝ) f α ((tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).symm ν) := by
  rw [slitDualGrad, LieAlgebra.apply_doubleDualEquiv_symm]
  rfl

theorem slitDualGrad_add (f₁ f₂ : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) (α : SlitDual L) :
    slitDualGrad (f₁ + f₂) α = slitDualGrad f₁ α + slitDualGrad f₂ α := by
  apply (LieAlgebra.doubleDualEquiv L).injective
  ext ν
  simp only [LieAlgebra.doubleDualEquiv_apply, map_add, add_apply, apply_slitDualGrad]
  have h := mvfderiv_add (f₁.contMDiff.mdifferentiableAt (by simp) (x := α))
    (f₂.contMDiff.mdifferentiableAt (by simp) (x := α))
  change mvfderiv 𝓘(ℝ, L →L[ℝ] ℝ) (⇑f₁ + ⇑f₂) α _ = _
  rw [h, add_apply]

theorem slitDualGrad_const_smul (c : ℝ) (f : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯)
    (α : SlitDual L) :
    slitDualGrad (c • f) α = c • slitDualGrad f α := by
  apply (LieAlgebra.doubleDualEquiv L).injective
  ext ν
  simp only [LieAlgebra.doubleDualEquiv_apply, map_smul, smul_apply, apply_slitDualGrad]
  have h := mvfderiv_const_smul_field (I := 𝓘(ℝ, L →L[ℝ] ℝ)) (⇑f) α c
  change mvfderiv 𝓘(ℝ, L →L[ℝ] ℝ) (c • ⇑f) α _ = _
  rw [h, smul_apply]

theorem slitDualGrad_mul (f₁ f₂ : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) (α : SlitDual L) :
    slitDualGrad (f₁ * f₂) α = f₁ α • slitDualGrad f₂ α + f₂ α • slitDualGrad f₁ α := by
  apply (LieAlgebra.doubleDualEquiv L).injective
  ext ν
  simp only [LieAlgebra.doubleDualEquiv_apply, map_add, map_smul, add_apply, smul_apply,
    apply_slitDualGrad]
  have h := mvfderiv_mul (f₁.contMDiff.mdifferentiableAt (by simp) (x := α))
    (f₂.contMDiff.mdifferentiableAt (by simp) (x := α))
  change mvfderiv 𝓘(ℝ, L →L[ℝ] ℝ) (⇑f₁ * ⇑f₂) α _ = _
  rw [h, add_apply, smul_apply, smul_apply]

theorem slitDualGrad_comp_inclMap (F : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), L →L[ℝ] ℝ; ℝ⟯) (α : SlitDual L) :
    slitDualGrad (F.comp SlitDual.inclMap) α = LieAlgebra.dualGrad F α.val := by
  rw [LieAlgebra.eq_dualGrad_iff]
  intro ν
  rw [apply_slitDualGrad, mvfderiv_apply_eq_mfderiv_apply]
  have hF := F.contMDiff.mdifferentiableAt (by simp) (x := α.val)
  have hval := SlitDual.contMDiff_val.mdifferentiableAt (by simp) (x := α)
  change mfderiv 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) (⇑F ∘ SlitDual.val) α
    ((tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).symm ν) = fderiv ℝ F α.val ν
  rw [mfderiv_comp α hF hval, mfderiv_slitDual_val]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, mfderiv_eq_fderiv]
  rfl

theorem slitDualGrad_comp_smulMap (s : ℝˣ) (f : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯)
    (α : SlitDual L) :
    slitDualGrad (f.comp (smulMap s)) α = (s : ℝ) • slitDualGrad f (s • α) := by
  apply (LieAlgebra.doubleDualEquiv L).injective
  ext ν
  rw [LieAlgebra.doubleDualEquiv_apply, map_smul, smul_apply, smul_eq_mul,
    LieAlgebra.doubleDualEquiv_apply, apply_slitDualGrad, apply_slitDualGrad]
  have hf := f.contMDiff.mdifferentiableAt (by simp) (x := s • α)
  have hsmul : MDifferentiableAt 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, L →L[ℝ] ℝ)
      (fun β : SlitDual L ↦ s • β) α :=
    (contMDiff_const_smul (n := ∞) s α).mdifferentiableAt (by simp)
  have hsmul_mfderiv :
      (tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) (s • α))
        (mfderiv 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, L →L[ℝ] ℝ) (fun β : SlitDual L ↦ s • β) α
          ((tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).symm ν)) = (s : ℝ) • ν := by
    have hcomp : SlitDual.val ∘ (fun β : SlitDual L ↦ s • β) =
        (fun μ : L →L[ℝ] ℝ ↦ (s : ℝ) • μ) ∘ SlitDual.val := by
      ext β; rfl
    have hsmul_lin : ContMDiff 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, L →L[ℝ] ℝ) ∞
        (fun μ : L →L[ℝ] ℝ ↦ (s : ℝ) • μ) :=
      (contDiff_id.const_smul (s : ℝ)).contMDiff
    have h_l := mfderiv_comp α (SlitDual.contMDiff_val.mdifferentiableAt (by simp)) hsmul
    have h_r := mfderiv_comp α (hsmul_lin.mdifferentiableAt (by simp))
      (SlitDual.contMDiff_val.mdifferentiableAt (by simp))
    have heq : mfderiv 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, L →L[ℝ] ℝ)
        (SlitDual.val ∘ (fun β : SlitDual L ↦ s • β)) α =
        mfderiv 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, L →L[ℝ] ℝ)
          ((fun μ : L →L[ℝ] ℝ ↦ (s : ℝ) • μ) ∘ SlitDual.val) α := by
      rw [hcomp]
    rw [h_l, h_r, mfderiv_slitDual_val, mfderiv_slitDual_val] at heq
    have hv := congrArg (fun T : TangentSpace 𝓘(ℝ, L →L[ℝ] ℝ) α →L[ℝ]
        TangentSpace 𝓘(ℝ, L →L[ℝ] ℝ) (s • α).val ↦
      tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) (s • α).val
        (T ((tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).symm ν))) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hv
    have hlin : tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) (s • α).val
        (mfderiv 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, L →L[ℝ] ℝ) (fun μ : L →L[ℝ] ℝ ↦ (s : ℝ) • μ) α.val
          ((tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α.val).symm ν)) = (s : ℝ) • ν := by
      have hfderiv : fderiv ℝ (fun μ : L →L[ℝ] ℝ ↦ (s : ℝ) • μ) α.val =
          (s : ℝ) • ContinuousLinearMap.id ℝ (L →L[ℝ] ℝ) :=
        ((hasFDerivAt_id α.val).const_smul (s : ℝ)).fderiv
      rw [mfderiv_eq_fderiv, hfderiv]
      simp
      rfl
    exact hv.trans hlin
  have hfun : ⇑(f.comp (smulMap s)) = ⇑f ∘ (fun β : SlitDual L ↦ s • β) := by ext β; simp
  rw [mvfderiv_apply_eq_mfderiv_apply, hfun]
  change mfderiv 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) (⇑f ∘ (fun β : SlitDual L ↦ s • β)) α
      ((tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).symm ν) =
    (s : ℝ) * mvfderiv 𝓘(ℝ, L →L[ℝ] ℝ) f (s • α)
      ((tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) (s • α)).symm ν)
  rw [mfderiv_comp α hf hsmul, ContinuousLinearMap.comp_apply]
  have harg : mfderiv 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, L →L[ℝ] ℝ) (fun β : SlitDual L ↦ s • β) α
      ((tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) α).symm ν) =
      (tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) (s • α)).symm ((s : ℝ) • ν) :=
    (tangentSpaceCastModel 𝓘(ℝ, L →L[ℝ] ℝ) (s • α)).injective
      (hsmul_mfderiv.trans ((tangentSpaceCastModel _ _).apply_symm_apply _).symm)
  rw [harg, ← mvfderiv_apply_eq_mfderiv_apply, map_smul, ContinuousLinearMap.map_smul,
    smul_eq_mul]

private theorem contDiffAt_dualGrad_extend (f : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯)
    (α : SlitDual L) :
    ContDiffAt ℝ ∞ (LieAlgebra.dualGrad (slitDualExtend f)) α.val := by
  have h_eq : LieAlgebra.dualGrad (slitDualExtend f) =
      ((LieAlgebra.doubleDualEquiv L).symm : ((L →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] L) ∘
        fderiv ℝ (slitDualExtend f) := by
    ext μ; rw [LieAlgebra.dualGrad_def]; rfl
  rw [h_eq]
  exact ((LieAlgebra.doubleDualEquiv L).symm.contDiff.contDiffAt).comp α.val
    ((contDiffAt_slitDualExtend f α).fderiv_right (m := ∞) (n := ∞) le_rfl)

theorem contMDiff_slitLiePoissonBracket_raw
    (f g : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) :
    ContMDiff 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) ∞
      (fun α : SlitDual L ↦ -α.val ⁅slitDualGrad f α, slitDualGrad g α⁆) := by
  intro α₀
  have hf_cd := contDiffAt_dualGrad_extend f α₀
  have hg_cd := contDiffAt_dualGrad_extend g α₀
  have hbr_cd : ContDiffAt ℝ ∞
      (fun μ : L →L[ℝ] ℝ ↦
        -μ (PaperLib.NormedLieAlgebra.lieBracketCLM ℝ L
          (LieAlgebra.dualGrad (slitDualExtend f) μ)
          (LieAlgebra.dualGrad (slitDualExtend g) μ))) α₀.val := by
    have h1 : ContDiffAt ℝ ∞
        (fun μ : L →L[ℝ] ℝ ↦
          PaperLib.NormedLieAlgebra.lieBracketCLM ℝ L
            (LieAlgebra.dualGrad (slitDualExtend f) μ)) α₀.val :=
      (PaperLib.NormedLieAlgebra.lieBracketCLM ℝ L).contDiff.contDiffAt.comp α₀.val hf_cd
    have h2 : ContDiffAt ℝ ∞
        (fun μ : L →L[ℝ] ℝ ↦
          PaperLib.NormedLieAlgebra.lieBracketCLM ℝ L
            (LieAlgebra.dualGrad (slitDualExtend f) μ)
            (LieAlgebra.dualGrad (slitDualExtend g) μ)) α₀.val :=
      h1.clm_apply hg_cd
    exact (contDiffAt_id.clm_apply h2).neg
  have hcomp : ContMDiffAt 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) ∞
      (fun α : SlitDual L ↦
        -α.val ⁅LieAlgebra.dualGrad (slitDualExtend f) α.val,
          LieAlgebra.dualGrad (slitDualExtend g) α.val⁆) α₀ := by
    change ContMDiffAt 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) ∞
      ((fun μ : L →L[ℝ] ℝ ↦
        -μ ⁅LieAlgebra.dualGrad (slitDualExtend f) μ,
          LieAlgebra.dualGrad (slitDualExtend g) μ⁆) ∘ SlitDual.val) α₀
    have hbr_m : ContMDiffAt 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) ∞
        (fun μ : L →L[ℝ] ℝ ↦
          -μ ⁅LieAlgebra.dualGrad (slitDualExtend f) μ,
            LieAlgebra.dualGrad (slitDualExtend g) μ⁆) α₀.val := by
      simpa [PaperLib.NormedLieAlgebra.lieBracketCLM_apply] using hbr_cd.contMDiffAt
    exact hbr_m.comp α₀ (SlitDual.contMDiff_val α₀)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ ?_)
  dsimp only
  rw [slitDualGrad_eq_dualGrad_extend, slitDualGrad_eq_dualGrad_extend]

variable (L) in
/-- Left-trivialized **Lie–Poisson bracket** on `SlitDual L`, restricting
`-(LieAlgebra.liePoissonBracket L)` so `{ξ₁^ℓ, ξ₂^ℓ} = -([ξ₁, ξ₂])^ℓ` (Eq. (20)). -/
@[expose] def slitLiePoissonBracket :
    C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯ where
  toFun f :=
    { toFun := fun g ↦
        ⟨fun α ↦ -α.val ⁅slitDualGrad f α, slitDualGrad g α⁆,
          contMDiff_slitLiePoissonBracket_raw f g⟩
      map_add' := fun g₁ g₂ ↦ ContMDiffMap.ext fun α ↦ by
        change -α.val ⁅slitDualGrad f α, slitDualGrad (g₁ + g₂) α⁆ =
          -α.val ⁅slitDualGrad f α, slitDualGrad g₁ α⁆ +
            -α.val ⁅slitDualGrad f α, slitDualGrad g₂ α⁆
        rw [slitDualGrad_add, lie_add, map_add]; ring
      map_smul' := fun r g ↦ ContMDiffMap.ext fun α ↦ by
        change -α.val ⁅slitDualGrad f α, slitDualGrad (r • g) α⁆ =
          r * (-α.val ⁅slitDualGrad f α, slitDualGrad g α⁆)
        rw [slitDualGrad_const_smul, lie_smul, map_smul, smul_eq_mul]; ring }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ ContMDiffMap.ext fun α ↦ by
    change -α.val ⁅slitDualGrad (f₁ + f₂) α, slitDualGrad g α⁆ =
      -α.val ⁅slitDualGrad f₁ α, slitDualGrad g α⁆ +
        -α.val ⁅slitDualGrad f₂ α, slitDualGrad g α⁆
    rw [slitDualGrad_add, add_lie, map_add]; ring
  map_smul' r f := LinearMap.ext fun g ↦ ContMDiffMap.ext fun α ↦ by
    change -α.val ⁅slitDualGrad (r • f) α, slitDualGrad g α⁆ =
      r * (-α.val ⁅slitDualGrad f α, slitDualGrad g α⁆)
    rw [slitDualGrad_const_smul, smul_lie, map_smul, smul_eq_mul]; ring

@[simp] theorem slitLiePoissonBracket_apply
    (f g : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) (α : SlitDual L) :
    slitLiePoissonBracket L f g α = -α.val ⁅slitDualGrad f α, slitDualGrad g α⁆ := rfl

/-- The open inclusion `SlitDual.inclMap` is a smooth Poisson map from `slitLiePoissonBracket L`
to `-(LieAlgebra.liePoissonBracket L)`. -/
theorem isPoissonSmoothMap_slitLiePoissonBracket :
    LinearMap.IsPoissonSmoothMap (-LieAlgebra.liePoissonBracket L) (slitLiePoissonBracket L)
      SlitDual.inclMap := by
  rw [LinearMap.isPoissonSmoothMap_iff]
  intro F G
  ext α
  simp only [ContMDiffMap.comp_apply, SlitDual.inclMap_apply, slitLiePoissonBracket_apply,
    slitDualGrad_comp_inclMap, LinearMap.neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply,
    LieAlgebra.liePoissonBracket_apply]

private theorem apply_fderiv_dualGrad_extend_comm
    (f : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) (α : SlitDual L) (τ ν : L →L[ℝ] ℝ) :
    ν (fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend f)) α.val τ) =
      τ (fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend f)) α.val ν) := by
  have h2 : ContDiffAt ℝ 2 (slitDualExtend f) α.val :=
    (contDiffAt_slitDualExtend f α).of_le (by norm_num)
  have hF_diff : HasFDerivAt (fderiv ℝ (slitDualExtend f))
      (fderiv ℝ (fderiv ℝ (slitDualExtend f)) α.val) α.val :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hgrad_diff : DifferentiableAt ℝ (LieAlgebra.dualGrad (slitDualExtend f)) α.val :=
    (contDiffAt_dualGrad_extend f α).differentiableAt (by simp)
  have hpair (σ δ : L →L[ℝ] ℝ) :
      σ (fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend f)) α.val δ) =
        fderiv ℝ (fderiv ℝ (slitDualExtend f)) α.val δ σ := by
    have h1 : fderiv ℝ (⇑σ ∘ LieAlgebra.dualGrad (slitDualExtend f)) α.val =
        σ.comp (fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend f)) α.val) := by
      rw [fderiv_comp α.val σ.differentiableAt hgrad_diff, σ.fderiv]
    have h2' : (⇑σ ∘ LieAlgebra.dualGrad (slitDualExtend f)) =
        fun μ ↦ fderiv ℝ (slitDualExtend f) μ σ := by
      ext μ; exact LieAlgebra.apply_dualGrad (slitDualExtend f) μ σ
    have h3 := (hF_diff.clm_apply (hasFDerivAt_const σ α.val)).fderiv
    have h4 := congrArg (fun T : (L →L[ℝ] ℝ) →L[ℝ] ℝ ↦ T δ) (h1.symm.trans (by rw [h2', h3]))
    simpa using h4
  rw [hpair ν τ, hpair τ ν]
  exact (h2.isSymmSndFDerivAt (by simp)).eq τ ν

private theorem fderiv_slitDualExtend_bracket
    (f g : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) (α : SlitDual L) (τ : L →L[ℝ] ℝ) :
    fderiv ℝ (slitDualExtend (slitLiePoissonBracket L f g)) α.val τ =
      -τ ⁅slitDualGrad f α, slitDualGrad g α⁆ -
        α.val ⁅slitDualGrad f α, fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend g)) α.val τ⁆ -
        α.val ⁅fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend f)) α.val τ, slitDualGrad g α⁆ := by
  let k : (L →L[ℝ] ℝ) → ℝ := fun μ ↦
    -((id μ) (PaperLib.NormedLieAlgebra.lieBracketCLM ℝ L
      (LieAlgebra.dualGrad (slitDualExtend f) μ)
      (LieAlgebra.dualGrad (slitDualExtend g) μ)))
  have hf_diff : HasFDerivAt (LieAlgebra.dualGrad (slitDualExtend f))
      (fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend f)) α.val) α.val :=
    ((contDiffAt_dualGrad_extend f α).differentiableAt (by simp)).hasFDerivAt
  have hg_diff : HasFDerivAt (LieAlgebra.dualGrad (slitDualExtend g))
      (fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend g)) α.val) α.val :=
    ((contDiffAt_dualGrad_extend g α).differentiableAt (by simp)).hasFDerivAt
  have hlie1 : HasFDerivAt
      (fun ν ↦ PaperLib.NormedLieAlgebra.lieBracketCLM ℝ L
        (LieAlgebra.dualGrad (slitDualExtend f) ν))
      ((PaperLib.NormedLieAlgebra.lieBracketCLM ℝ L).comp
        (fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend f)) α.val)) α.val :=
    (PaperLib.NormedLieAlgebra.lieBracketCLM ℝ L).hasFDerivAt.comp α.val hf_diff
  have hk_pos := (hasFDerivAt_id α.val).clm_apply (hlie1.clm_apply hg_diff)
  have hk_neg : HasFDerivAt k _ α.val := hk_pos.neg
  have hev : slitDualExtend (slitLiePoissonBracket L f g) =ᶠ[𝓝 α.val] k := by
    have hopen : IsOpen {μ : L →L[ℝ] ℝ | μ ≠ 0} := isOpen_ne
    filter_upwards [hopen.mem_nhds α.ne_zero] with μ hμ
    simp only [k, id_eq, PaperLib.NormedLieAlgebra.lieBracketCLM_apply, slitDualExtend]
    split_ifs
    simp [slitDualGrad_eq_dualGrad_extend]
  rw [hev.fderiv_eq, hk_neg.fderiv]
  simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, id_eq,
    PaperLib.NormedLieAlgebra.lieBracketCLM_apply, map_add, ← slitDualGrad_eq_dualGrad_extend]
  abel

variable (L) in
/-- **Theorem**: `slitLiePoissonBracket L` is a genuine Poisson bracket on `SlitDual L`. -/
theorem isPoissonBracket_slitLiePoissonBracket :
    (slitLiePoissonBracket L).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ ContMDiffMap.ext fun α ↦ by simp, fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · ext α
    let σ (k : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) : L →L[ℝ] ℝ :=
      α.val.comp (PaperLib.NormedLieAlgebra.lieBracketCLM ℝ L (slitDualGrad k α))
    have hσ (k : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) (w : L) :
        σ k w = α.val ⁅slitDualGrad k α, w⁆ := by simp [σ]
    have hnest (a b c : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯) :
        slitLiePoissonBracket L a (slitLiePoissonBracket L b c) α =
          α.val ⁅slitDualGrad a α, ⁅slitDualGrad b α, slitDualGrad c α⁆⁆ +
            σ b (fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend c)) α.val (σ a)) -
            σ c (fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend b)) α.val (σ a)) := by
      calc slitLiePoissonBracket L a (slitLiePoissonBracket L b c) α
          = -σ a (slitDualGrad (slitLiePoissonBracket L b c) α) := by
            rw [slitLiePoissonBracket_apply, hσ]
        _ = -fderiv ℝ (slitDualExtend (slitLiePoissonBracket L b c)) α.val (σ a) := by
            rw [← mvfderiv_eq_fderiv_slitDualExtend, ← apply_slitDualGrad]
        _ = -(-σ a ⁅slitDualGrad b α, slitDualGrad c α⁆ -
              α.val ⁅slitDualGrad b α,
                fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend c)) α.val (σ a)⁆ -
              α.val ⁅fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend b)) α.val (σ a),
                slitDualGrad c α⁆) := by
            rw [fderiv_slitDualExtend_bracket b c α (σ a)]
        _ = _ := by
            rw [hσ, hσ, hσ,
              ← lie_skew (fderiv ℝ (LieAlgebra.dualGrad (slitDualExtend b)) α.val (σ a)),
              map_neg]
            ring
    simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    rw [hnest f g h, hnest g h f, hnest h f g,
      apply_fderiv_dualGrad_extend_comm h α (σ f) (σ g),
      apply_fderiv_dualGrad_extend_comm f α (σ g) (σ h),
      apply_fderiv_dualGrad_extend_comm g α (σ h) (σ f)]
    have hjac : α.val ⁅slitDualGrad f α, ⁅slitDualGrad g α, slitDualGrad h α⁆⁆ +
        α.val ⁅slitDualGrad g α, ⁅slitDualGrad h α, slitDualGrad f α⁆⁆ +
        α.val ⁅slitDualGrad h α, ⁅slitDualGrad f α, slitDualGrad g α⁆⁆ = 0 := by
      rw [← map_add, ← map_add, lie_jacobi, map_zero]
    linarith
  · ext α
    simp only [slitLiePoissonBracket_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
      Pi.add_apply, Pi.mul_apply, slitDualGrad_mul, lie_add, lie_smul, map_add, map_smul,
      smul_eq_mul]
    ring

variable (L) in
/-- `slitLiePoissonBracket L` is `unitsRealCharacter`-homogeneous of degree `1` under `ℝˣ`-scaling.
-/
theorem isHomogeneousPoissonBracket_slitLiePoissonBracket :
    IsHomogeneousPoissonBracket unitsRealCharacter (slitLiePoissonBracket L) := by
  rw [isHomogeneousPoissonBracket_iff]
  refine ⟨isPoissonBracket_slitLiePoissonBracket L, fun s f g ↦ ContMDiffMap.ext fun α ↦ ?_⟩
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply,
    smulMap_apply, unitsRealCharacter_eval, slitLiePoissonBracket_apply,
    slitDualGrad_comp_smulMap, lie_smul, smul_lie, map_smul, SlitDual.val_smul, smul_apply]
  ring

theorem slitDualGrad_slitLinearFun (ξ : L) (α : SlitDual L) :
    slitDualGrad (slitLinearFun ξ) α = ξ := by
  rw [slitLinearFun, slitDualGrad_comp_inclMap, LieAlgebra.dualGrad_dualCoord]

/-- Global left-trivialized Lie–Poisson relation Eq. (20):
`{ξ₁^ℓ, ξ₂^ℓ} = -([ξ₁, ξ₂])^ℓ`. -/
theorem slitLiePoissonBracket_linearFun (ξ₁ ξ₂ : L) :
    slitLiePoissonBracket L (slitLinearFun ξ₁) (slitLinearFun ξ₂) = -slitLinearFun ⁅ξ₁, ξ₂⁆ := by
  ext α
  simp [slitLiePoissonBracket_apply, slitDualGrad_slitLinearFun]

section OnProjDual

variable [Nontrivial L]

/-- Every linear Hamiltonian `ξ^ℓ` on `SlitDual L` defines a global Poisson scaling symmetry for
`projDualQuotient L` and `slitLiePoissonBracket L`. -/
theorem isPoissonScalingAction_slitDual (ξ : L) :
    IsPoissonScalingAction (projDualQuotient L) unitsRealCharacter
      (slitLiePoissonBracket L) (slitLinearFun ξ) :=
  ⟨isHomogeneousPoissonBracket_slitLiePoissonBracket L, slitLinearFun_mem_homogeneous ξ⟩

/-- The reduced dual-line-bundle section `h_ξ ∈ Γ(L*)` over `ProjDual L` induced by `ξ^ℓ`. -/
@[expose] def projDualLinearSection (ξ : L) :
    Cₛ^∞⟮𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ); ℝ,
      (projDualQuotient L).AssociatedDualLine unitsRealCharacter⟯ :=
  (projDualQuotient L).homogeneousToSectionFun unitsRealCharacter
    ⟨slitLinearFun ξ, slitLinearFun_mem_homogeneous ξ⟩

/-- Global Lie–Kirillov bracket on `Γ(L*) → ℙ(L*)` evaluated on linear sections (Example 4.5):
`[h_{ξ₁}, h_{ξ₂}]_{scaling} = +h_{[ξ₁, ξ₂]}` (`scalingKirillovBracket`), while
`[h_{ξ₁}, h_{ξ₂}]_{paper} = -h_{[ξ₁, ξ₂]}` (`paperKirillovBracket`). -/
theorem projDual_lieKirillovBracket_linear (ξ₁ ξ₂ : L) :
    (projDualQuotient L).scalingKirillovBracket unitsRealCharacter
        (isHomogeneousPoissonBracket_slitLiePoissonBracket L)
        (projDualLinearSection ξ₁) (projDualLinearSection ξ₂) =
      projDualLinearSection ⁅ξ₁, ξ₂⁆ ∧
    (isPoissonScalingAction_slitDual ξ₁).paperKirillovBracket
        (projDualLinearSection ξ₁) (projDualLinearSection ξ₂) =
      -projDualLinearSection ⁅ξ₁, ξ₂⁆ := by
  constructor <;>
    (apply ((projDualQuotient L).homogeneousFunctionsEquivSections
        unitsRealCharacter).symm.injective
     apply Subtype.ext)
  · simp [projDualLinearSection, slitLiePoissonBracket_linearFun]
  · rw [map_neg, SmoothPrincipalQuotient.homogeneousFunctionsEquivSections_symm_apply,
      SmoothPrincipalQuotient.homogeneousFunctionsEquivSections_symm_apply,
      IsPoissonScalingAction.sectionToHomogeneousFun_paperKirillovBracket,
      projDualLinearSection, projDualLinearSection, projDualLinearSection,
      SmoothPrincipalQuotient.sectionToHomogeneousFun_homogeneousToSectionFun,
      SmoothPrincipalQuotient.sectionToHomogeneousFun_homogeneousToSectionFun,
      SmoothPrincipalQuotient.sectionToHomogeneousFun_homogeneousToSectionFun,
      slitLiePoissonBracket_linearFun]
    rfl

/-- Global Equation (21) (`arXiv:2307.04177v3`, Example 3.3 Lie-group case):
`X_{h_ξ}(f)(p α) = {f ∘ p, ξ^ℓ}(α)` for every smooth `f : ProjDual L → ℝ`. -/
theorem projDual_symbolVectorField_comp_proj (ξ : L)
    (f : C^∞⟮𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ), ProjDual L; ℝ⟯)
    (α : SlitDual L) :
    mvfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) f ((projDualQuotient L).proj α)
        ((isPoissonScalingAction_slitDual ξ).isKirillovBracket_paperKirillovBracket
          |>.symbolVectorField
          (isPoissonScalingAction_slitDual ξ).reducedSection ((projDualQuotient L).proj α)) =
      slitLiePoissonBracket L (f.comp (projDualQuotient L).projMap) (slitLinearFun ξ) α := by
  rw [← (isPoissonScalingAction_slitDual ξ).mfderiv_proj_systemHamiltonian α,
    ← mvfderiv_comp_apply α (f.contMDiff.mdifferentiableAt (by simp))
      (((projDualQuotient L).contMDiff_proj α).mdifferentiableAt (by simp))]
  have hcomp : ⇑f ∘ (projDualQuotient L).proj = ⇑(f.comp (projDualQuotient L).projMap) := by
    ext β; simp
  rw [hcomp, mvfderiv_poissonHamiltonianRight]

/-- **Global projective ratio formula Eq. (22)** (`arXiv:2307.04177v3`, Examples 3.3, 4.5, 5.6):
for arbitrary `ξ, ζ, ν : L` and any smooth
`r : ProjDual L → ℝ` agreeing near `α` with `ζ^ℓ / ν^ℓ` (`ν^ℓ(α) ≠ 0`),
`X_{h_ξ}(r)(p α) = (ζ^ℓ(α) * ([ν, ξ])^ℓ(α) - ν^ℓ(α) * ([ζ, ξ])^ℓ(α)) / (ν^ℓ(α))²`. -/
theorem projDual_projective_ratio_formula (ξ ζ ν : L)
    (r : C^∞⟮𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ), ProjDual L; ℝ⟯)
    {α : SlitDual L} (hν : slitLinearFun ν α ≠ 0)
    (hr : (fun β : SlitDual L ↦ r ((projDualQuotient L).proj β)) =ᶠ[𝓝 α]
      fun β ↦ slitLinearFun ζ β / slitLinearFun ν β) :
    mvfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) r ((projDualQuotient L).proj α)
        ((isPoissonScalingAction_slitDual ξ).isKirillovBracket_paperKirillovBracket
          |>.symbolVectorField
          (isPoissonScalingAction_slitDual ξ).reducedSection ((projDualQuotient L).proj α)) =
      (slitLinearFun ζ α * slitLinearFun ⁅ν, ξ⁆ α -
        slitLinearFun ν α * slitLinearFun ⁅ζ, ξ⁆ α) / (slitLinearFun ν α) ^ 2 := by
  rw [projDual_symbolVectorField_comp_proj]
  have hν_open : {β : SlitDual L | slitLinearFun ν β ≠ 0} ∈ 𝓝 α :=
    (isOpen_ne_fun (slitLinearFun ν).contMDiff.continuous continuous_const).mem_nhds hν
  have hmul_ev :
      ⇑((r.comp (projDualQuotient L).projMap) * slitLinearFun ν) =ᶠ[𝓝 α] ⇑(slitLinearFun ζ) := by
    filter_upwards [hr, hν_open] with β hβ hβν
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply,
      SmoothPrincipalQuotient.projMap_apply]
    rw [hβ]
    exact div_mul_cancel₀ _ hβν
  have hB := (isHomogeneousPoissonBracket_slitLiePoissonBracket L).isPoissonBracket
  have hcongr := hB.apply_congr_of_mvfderiv_eq (g₁ := slitLinearFun ξ) (g₂ := slitLinearFun ξ)
    hmul_ev.mvfderiv_eq rfl
  have hleib := congrArg (fun k : C^∞⟮𝓘(ℝ, L →L[ℝ] ℝ), SlitDual L; ℝ⟯ ↦ k α)
    (hB.leibniz_left (r.comp (projDualQuotient L).projMap) (slitLinearFun ν) (slitLinearFun ξ))
  have hrα : r ((projDualQuotient L).proj α) = slitLinearFun ζ α / slitLinearFun ν α :=
    hr.self_of_nhds
  rw [hleib] at hcongr
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
    ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply, hrα,
    slitLiePoissonBracket_linearFun, ContMDiffMap.coe_neg, Pi.neg_apply] at hcongr
  field_simp [hν] at hcongr ⊢
  linear_combination hcongr

/-- Local existence of a globally smooth projective ratio function `r : ProjDual L → ℝ` agreeing
with `ζ^ℓ / ν^ℓ` on a neighborhood of any `α ∈ SlitDual L` where `ν^ℓ(α) ≠ 0`. -/
theorem exists_projDual_ratio_fun (ζ ν : L) {α : SlitDual L} (hν : slitLinearFun ν α ≠ 0) :
    ∃ r : C^∞⟮𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ), ProjDual L; ℝ⟯,
      (fun β : SlitDual L ↦ r ((projDualQuotient L).proj β)) =ᶠ[𝓝 α]
        fun β ↦ slitLinearFun ζ β / slitLinearFun ν β := by
  let q := projDualQuotient L
  let p₀ := q.proj α
  let σ := q.localSection p₀
  let r₀ : ProjDual L → ℝ := fun p ↦ slitLinearFun ζ (σ p) / slitLinearFun ν (σ p)
  have hσ_on := q.contMDiffOn_localSection p₀
  have hp₀_triv : p₀ ∈ q.trivOpen p₀ := q.mem_trivOpen_self p₀
  have hσ_p₀ : q.proj (σ p₀) = p₀ := q.proj_localSection hp₀_triv
  obtain ⟨s₀, hs₀⟩ := q.exists_smul_eq hσ_p₀
  have hr₀_ne : slitLinearFun ν (σ p₀) ≠ 0 := by
    have h1 : slitLinearFun ν (s₀ • σ p₀) = slitLinearFun ν α := congrArg (slitLinearFun ν) hs₀
    simp only [slitLinearFun_apply, SlitDual.val_smul, smul_apply, smul_eq_mul] at h1
    simp only [slitLinearFun_apply] at hν ⊢
    rw [← h1] at hν
    exact right_ne_zero_of_mul hν
  have hσ_at : ContMDiffAt 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ)
      𝓘(ℝ, L →L[ℝ] ℝ) ∞ σ p₀ :=
    (hσ_on p₀ hp₀_triv).contMDiffAt ((q.isOpen_trivOpen p₀).mem_nhds hp₀_triv)
  have hν_cont_at : ContinuousAt (fun p ↦ slitLinearFun ν (σ p)) p₀ :=
    (slitLinearFun ν).contMDiff.continuous.continuousAt.comp hσ_at.continuousAt
  have hS_nhds : q.trivOpen p₀ ∩ {p : ProjDual L | slitLinearFun ν (σ p) ≠ 0} ∈ 𝓝 p₀ :=
    Filter.inter_mem ((q.isOpen_trivOpen p₀).mem_nhds hp₀_triv) (hν_cont_at.eventually_ne hr₀_ne)
  obtain ⟨φ, hφ_sub⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport
      (I := 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ)) p₀).mem_iff.mp hS_nhds
  let rFun : ProjDual L → ℝ := fun p ↦ φ p * r₀ p
  have hr_smooth : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) 𝓘(ℝ, ℝ) ∞ rFun := by
    intro p
    by_cases hp : p ∈ tsupport φ
    · have hpS := hφ_sub.2 hp
      have hσ_p : ContMDiffAt 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ)
          𝓘(ℝ, L →L[ℝ] ℝ) ∞ σ p :=
        (hσ_on p hpS.1).contMDiffAt ((q.isOpen_trivOpen p₀).mem_nhds hpS.1)
      have hr₀_p : ContMDiffAt 𝓘(ℝ, Fin (Module.finrank ℝ (L →L[ℝ] ℝ) - 1) → ℝ) 𝓘(ℝ, ℝ) ∞ r₀ p :=
        ((slitLinearFun ζ).contMDiff.contMDiffAt.comp p hσ_p).mul
          (((slitLinearFun ν).contMDiff.contMDiffAt.comp p hσ_p).inv₀ hpS.2)
      exact φ.contMDiffAt.mul hr₀_p
    · have hzero : rFun =ᶠ[𝓝 p] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp] with y hy
        simp [rFun, image_eq_zero_of_notMem_tsupport hy]
      exact contMDiffAt_const.congr_of_eventuallyEq hzero
  refine ⟨⟨rFun, hr_smooth⟩, ?_⟩
  have h_nhds : tsupport φ ∩ (fun p ↦ φ p) ⁻¹' {1} ∈ 𝓝 p₀ :=
    φ.eventuallyEq_one.mono fun y hy ↦ ⟨subset_tsupport _ (by simp [hy]), hy⟩
  have hproj_nhds : q.proj ⁻¹' (tsupport φ ∩ (fun p ↦ φ p) ⁻¹' {1}) ∈ 𝓝 α :=
    (q.contMDiff_proj α).continuousAt.preimage_mem_nhds h_nhds
  filter_upwards [hproj_nhds] with β hβ
  have hβ_triv : q.proj β ∈ q.trivOpen p₀ := (hφ_sub.2 hβ.1).1
  have hβ_φ : φ (q.proj β) = 1 := hβ.2
  have hβ_σ : q.proj (σ (q.proj β)) = q.proj β := q.proj_localSection hβ_triv
  obtain ⟨s, hs⟩ := q.exists_smul_eq hβ_σ
  change φ (q.proj β) * (slitLinearFun ζ (σ (q.proj β)) / slitLinearFun ν (σ (q.proj β))) =
    slitLinearFun ζ β / slitLinearFun ν β
  rw [hβ_φ, one_mul]
  conv_rhs => rw [← hs]
  simp only [slitLinearFun_apply, SlitDual.val_smul, smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ s.ne_zero]

end OnProjDual

end GlobalLieKirillov

end Papers.arxiv_2307_04177
