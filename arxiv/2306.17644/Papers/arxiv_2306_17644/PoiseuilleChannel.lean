module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Kelm, Carina Bringedal, Bernd
   Flemisch, "Upscaling and Effective Behavior for Two-Phase Porous-Medium Flow using a Diffuse
   Interface Model", arXiv:2306.17644, https://arxiv.org/abs/2306.17644. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17644.TwoScaleModel

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Poiseuille Channel Cell Geometry and Full Two-Scale Non-Vacuity Witness

Constructs the 2D straight-channel periodic pore cell `channelPoreCell` (`[0, 1] × (1/4, 3/4)` of
width `1/2`, porosity `1/2`, zero-slip walls `y₁ ∈ {1/4, 3/4}`) and proves that the analytical
Poiseuille profile solves the pressure-driven cell problems `IsPressureCellSol`, the trivial
surface-tension cell problem `IsSurfaceTensionCellSol` for constant phase field `u₀ ≡ 1`, the
effective permeability `effectivePerm` (`(48 * M)⁻¹` along `e₀`), the Section 3.2.2 sign-discrepancy
witness `velocity_decomposition_sign_discrepancy_channel`, and a full coupled 2D solution of
`IsTwoScaleModelSol`.

## Main declarations

- **Channel pore cell**: `channelSolid`, `channelPoreCell`, `channelPore_eq`,
  `integral_channelPore_of_proj1`, `porosity_channelPoreCell`,
  `isAdmissiblePoreCell_channelPoreCell`.
- **Poiseuille cell solutions**: `channelPoiseuilleProfile`, `channelPressureVel`,
  `channelPressurePi`, `isPressureCellSol_channelPoreCell_zero`,
  `isPressureCellSol_channelPoreCell_one`, `effectivePerm_channelPoreCell_zero`,
  `isSurfaceTensionCellSol_channelPoreCell_one`.
- **Two-scale and discrepancy witnesses**: `velocity_decomposition_sign_discrepancy_channel`,
  `isTwoScaleModelSol_channelPoreCell_witness`.

## Source correspondence

- `preprint_kelm_20230630.tex` (`arXiv:2306.17644`, 2023-06-30):
  - `\label{eq:velocity_pressure}`, `\label{eq:two_scale_cell_interface}`:
    `channelPoreCell`, `isPressureCellSol_channelPoreCell_zero`,
    `isPressureCellSol_channelPoreCell_one`, `effectivePerm_channelPoreCell_zero`,
    `isSurfaceTensionCellSol_channelPoreCell_one`,
    `velocity_decomposition_sign_discrepancy_channel`, `isTwoScaleModelSol_channelPoreCell_witness`.

## Formalization Notes

- Instantiates the repaired viscous divergence signs (`-re⁻¹ • divMatrix (...)`) and `(re * ca)⁻¹`
  capillary prefactor in `isPressureCellSol_channelPoreCell_zero`,
  `isSurfaceTensionCellSol_channelPoreCell_one`, and `isTwoScaleModelSol_channelPoreCell_witness`,
  and witnesses the nonzero residual (`2 • e₀ ≠ 0`) of the literal positive sign printed in
  `\label{eq:velocity_pressure}` / `\label{eq:two_scale_cell_permeability}` at `y = (1/2, 1/2)` in
  `velocity_decomposition_sign_discrepancy_channel`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_17644

open Filter Function InnerProductSpace Laplacian MeasureTheory Set
open PaperLib.Analysis.PDE
open scoped ContDiff Matrix RealInnerProductSpace Topology

local notation3 "ℝ^" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Channel Geometry and Measure-Preserving Integration -/

section ChannelGeometry

/-- Solid upper and lower slabs `[0, 1] × ([0, 1 / 4] ∪ [3 / 4, 1])` of the 2D straight channel
unit cell. -/
def channelSolid : Set (ℝ^2) :=
  {y | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (y 1 ∈ Set.Icc (0 : ℝ) (1 / 4) ∨ y 1 ∈ Set.Icc (3 / 4 : ℝ) 1)}

theorem channelSolid_def :
    channelSolid = {y : ℝ^2 | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧
      (y 1 ∈ Set.Icc (0 : ℝ) (1 / 4) ∨ y 1 ∈ Set.Icc (3 / 4 : ℝ) 1)} := rfl

@[simp, grind =]
theorem mem_channelSolid_iff {y : ℝ^2} :
    y ∈ channelSolid ↔ y 0 ∈ Set.Icc (0 : ℝ) 1 ∧
      (y 1 ∈ Set.Icc (0 : ℝ) (1 / 4) ∨ y 1 ∈ Set.Icc (3 / 4 : ℝ) 1) := Iff.rfl

/-- Concrete 2D straight-channel periodic pore cell with fluid pore `[0, 1] × (1 / 4, 3 / 4)` and
solid slabs `[0, 1] × ([0, 1 / 4] ∪ [3 / 4, 1])`. -/
def channelPoreCell : PoreCell 2 where
  pore := MeasureTheory.unitCubeIcc 2 \ channelSolid
  solid := channelSolid
  wall := closure (MeasureTheory.unitCubeIcc 2 \ channelSolid) ∩ channelSolid
  normal y := if y 1 ≤ 1 / 2 then EuclideanSpace.single 1 (-1) else EuclideanSpace.single 1 1

theorem channelPoreCell_pore_def :
    channelPoreCell.pore = MeasureTheory.unitCubeIcc 2 \ channelSolid := rfl

theorem channelPoreCell_solid_def : channelPoreCell.solid = channelSolid := rfl

theorem channelPoreCell_wall_def :
    channelPoreCell.wall = closure (MeasureTheory.unitCubeIcc 2 \ channelSolid) ∩ channelSolid :=
      rfl

/-- Exact strip characterization `channelPoreCell.pore = [0, 1] × (1 / 4, 3 / 4)`. -/
theorem channelPore_eq :
    channelPoreCell.pore =
      {y : ℝ^2 | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ y 1 ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)} := by
  ext y
  rw [channelPoreCell_pore_def, Set.mem_sdiff, MeasureTheory.mem_unitCubeIcc_iff,
    Fin.forall_fin_two,
    mem_channelSolid_iff]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨h0, h1⟩, hns⟩
    refine ⟨h0, lt_of_not_ge fun hle ↦ hns ⟨h0, Or.inl ⟨h1.1, hle⟩⟩,
      lt_of_not_ge fun hge ↦ hns ⟨h0, Or.inr ⟨hge, h1.2⟩⟩⟩
  · rintro ⟨h0, h1_lo, h1_hi⟩
    refine ⟨⟨h0, ⟨by linarith, by linarith⟩⟩, ?_⟩
    rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> linarith

private noncomputable def planeMeasEquiv : ℝ^2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma planeMeasEquiv_apply (y : ℝ^2) : planeMeasEquiv y = (y 0, y 1) := rfl

private lemma measurePreserving_planeMeasEquiv :
    MeasurePreserving planeMeasEquiv volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Fubini reduction on `channelPoreCell.pore` for functions depending only on `y 1`. -/
theorem integral_channelPore_of_proj1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ y in channelPoreCell.pore, f (y 1) = ∫ s in (1 / 4 : ℝ)..(3 / 4), f s := by
  have hpre : planeMeasEquiv ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioo (1 / 4 : ℝ) (3 / 4)) =
      channelPoreCell.pore := by
    rw [channelPore_eq]
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, planeMeasEquiv_apply, Set.mem_ofPred_eq]
  change ∫ y in channelPoreCell.pore, (fun p : ℝ × ℝ ↦ f p.2) (planeMeasEquiv y) = _
  rw [← hpre, measurePreserving_planeMeasEquiv.setIntegral_preimage_emb
    planeMeasEquiv.measurableEmbedding (fun p : ℝ × ℝ ↦ f p.2) _,
    Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_fun_snd f,
    MeasureTheory.measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, one_smul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]

private lemma isClosed_channelSolid : IsClosed channelSolid := by
  have heq : channelSolid =
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Icc (0 : ℝ) (1 / 4)) ∪
       ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Icc (3 / 4 : ℝ) 1)) := by
    ext y; simp only [mem_channelSolid_iff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage]; rfl
  rw [heq]
  exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).union
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))

private lemma channelSolid_subset_unitCube : channelSolid ⊆ MeasureTheory.unitCubeIcc 2 := by
  intro y hy
  rw [mem_channelSolid_iff] at hy
  rw [MeasureTheory.mem_unitCubeIcc_iff, Fin.forall_fin_two]
  refine ⟨hy.1, ?_⟩
  rcases hy.2 with h1 | h1
  · exact ⟨h1.1, by linarith [h1.2]⟩
  · exact ⟨by linarith [h1.1], h1.2⟩

/-- `channelPoreCell` has porosity `1 / 2`. -/
@[simp]
theorem porosity_channelPoreCell : channelPoreCell.porosity = 1 / 2 := by
  have hint : ∫ _ in channelPoreCell.pore, (1 : ℝ) = channelPoreCell.porosity := by
    rw [setIntegral_const, smul_eq_mul, mul_one, PoreCell.porosity_def]
  rw [← hint, integral_channelPore_of_proj1 (fun _ : ℝ ↦ (1 : ℝ)), intervalIntegral.integral_const,
    smul_eq_mul, mul_one]
  norm_num

/-- `channelPoreCell` satisfies `IsAdmissiblePoreCell`. -/
theorem isAdmissiblePoreCell_channelPoreCell : IsAdmissiblePoreCell channelPoreCell := by
  rw [isAdmissiblePoreCell_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, channelPoreCell_wall_def, ?_⟩
  · rw [channelPoreCell_pore_def]; exact Set.sdiff_subset
  · rw [channelPoreCell_solid_def]; exact channelSolid_subset_unitCube
  · have hopen_eq : channelPoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2) =
        interior (MeasureTheory.unitCubeIcc 2) \ channelSolid := by
      rw [channelPoreCell_pore_def]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨interior_subset h1, h2⟩, h1⟩⟩
    rw [hopen_eq]; exact isOpen_interior.sdiff isClosed_channelSolid
  · rw [channelPoreCell_pore_def]
    exact (MeasureTheory.measurableSet_unitCubeIcc 2).diff isClosed_channelSolid.measurableSet
  · rw [porosity_channelPoreCell]; norm_num
  · rw [channelPoreCell_pore_def, channelPoreCell_solid_def]; exact Set.disjoint_sdiff_left
  · rw [channelPoreCell_pore_def, channelPoreCell_solid_def]
    exact Set.sdiff_union_of_subset channelSolid_subset_unitCube
  · intro y _; dsimp [channelPoreCell]; split_ifs <;> simp

end ChannelGeometry

/-! ### 2. Poiseuille Cell Velocity, Pressure, and Cell-Problem Solutions -/

section PoiseuilleCellSolutions

/-- Parabolic Poiseuille channel profile `(2 * M)⁻¹ * (s - 1 / 4) * (3 / 4 - s)` vanishing at
`s = 1 / 4` and `s = 3 / 4` with second derivative `-M⁻¹`. -/
def channelPoiseuilleProfile (M s : ℝ) : ℝ :=
  (2 * M)⁻¹ * (s - 1 / 4) * (3 / 4 - s)

theorem channelPoiseuilleProfile_def (M s : ℝ) :
    channelPoiseuilleProfile M s = (2 * M)⁻¹ * (s - 1 / 4) * (3 / 4 - s) := rfl

@[simp, grind =]
theorem channelPoiseuilleProfile_apply (M s : ℝ) :
    channelPoiseuilleProfile M s = (2 * M)⁻¹ * (s - 1 / 4) * (3 / 4 - s) := rfl

/-- `ℤ²`-periodic channel pressure-cell velocity `w j`: Poiseuille profile along `e₀` for `j = 0`
and `0` for `j = 1`. -/
def channelPressureVel (M : ℝ) (j : Fin 2) (y : ℝ^2) : ℝ^2 :=
  if j = 0 then channelPoiseuilleProfile M (Int.fract (y 1)) • EuclideanSpace.single 0 1 else 0

theorem channelPressureVel_def (M : ℝ) (j : Fin 2) (y : ℝ^2) :
    channelPressureVel M j y =
      if j = 0 then channelPoiseuilleProfile M (Int.fract (y 1)) • EuclideanSpace.single 0 1
      else 0 := rfl

@[simp]
theorem channelPressureVel_zero (M : ℝ) (y : ℝ^2) :
    channelPressureVel M 0 y =
      channelPoiseuilleProfile M (Int.fract (y 1)) • EuclideanSpace.single 0 1 := rfl

@[simp]
theorem channelPressureVel_one (M : ℝ) (y : ℝ^2) : channelPressureVel M 1 y = 0 := rfl

/-- `ℤ²`-periodic channel pressure-cell scalar `Pi j`: `0` for `j = 0` and `1 / 2 - fract(y₁)`
for `j = 1`. -/
def channelPressurePi (j : Fin 2) (y : ℝ^2) : ℝ :=
  if j = 0 then 0 else 1 / 2 - Int.fract (y 1)

theorem channelPressurePi_def (j : Fin 2) (y : ℝ^2) :
    channelPressurePi j y = if j = 0 then 0 else 1 / 2 - Int.fract (y 1) := rfl

@[simp]
theorem channelPressurePi_zero (y : ℝ^2) : channelPressurePi 0 y = 0 := rfl

@[simp]
theorem channelPressurePi_one (y : ℝ^2) : channelPressurePi 1 y = 1 / 2 - Int.fract (y 1) := rfl

private lemma isZPeriodic_fract1 {F : Type*} (f : ℝ → F) :
    MeasureTheory.IsZPeriodic (fun y : ℝ^2 ↦ f (Int.fract (y 1))) := by
  intro y k
  have h1 : (y + WithLp.toLp 2 (fun i : Fin 2 ↦ (k i : ℝ))) 1 = y 1 + ((k 1 : ℤ) : ℝ) := rfl
  dsimp only
  rw [h1, Int.fract_add_intCast]

private lemma channel_mem_Ioo_unit {y : ℝ^2}
    (hy : y ∈ channelPoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2) ∨
      y ∈ channelPoreCell.wall) :
    y 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases hy with ⟨hp, _⟩ | hw
  · rw [channelPore_eq] at hp
    exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  · have hbar : channelPoreCell.pore ⊆
        {z : ℝ^2 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} := by
      intro z hz
      rw [channelPore_eq] at hz
      exact ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
    have hclosed : IsClosed
        {z : ℝ^2 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} := by
      have heq : {z : ℝ^2 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} =
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
        ext z; rfl
      rw [heq]
      exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    rw [channelPoreCell_wall_def, ← channelPoreCell_pore_def, ← channelPoreCell_solid_def] at hw
    have hcl := closure_minimal hbar hclosed hw.1
    exact ⟨by linarith [hcl.2.1], by linarith [hcl.2.2]⟩

private lemma channel_wall_proj1_eq {y : ℝ^2} (hy : y ∈ channelPoreCell.wall) :
    y 1 = 1 / 4 ∨ y 1 = 3 / 4 := by
  have hbar : channelPoreCell.pore ⊆
      {z : ℝ^2 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} := by
    intro z hz
    rw [channelPore_eq] at hz
    exact ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  have hclosed : IsClosed
      {z : ℝ^2 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} := by
    have heq : {z : ℝ^2 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} =
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
      ext z; rfl
    rw [heq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  rw [channelPoreCell_wall_def, ← channelPoreCell_pore_def, ← channelPoreCell_solid_def] at hy
  have hcl := closure_minimal hbar hclosed hy.1
  have hs := mem_channelSolid_iff.mp hy.2
  rcases hs.2 with hlo | hhi
  · exact Or.inl (le_antisymm hlo.2 hcl.2.1)
  · exact Or.inr (le_antisymm hcl.2.2 hhi.1)

private lemma channel_nhds_eq_fract {y : ℝ^2} (hy : y 1 ∈ Set.Ioo (0 : ℝ) 1) {F : Type*}
    (f : ℝ → F) :
    (fun z : ℝ^2 ↦ f (Int.fract (z 1))) =ᶠ[𝓝 y] fun z ↦ f (z 1) := by
  have hU : IsOpen ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Ioo (0 : ℝ) 1) :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  refine Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ ?_
  have hz' : z 1 ∈ Set.Ioo (0 : ℝ) 1 := hz
  dsimp only
  rw [Int.fract_eq_self.mpr ⟨hz'.1.le, hz'.2⟩]

private lemma channelPoiseuilleProfile_hasDerivAt (M s : ℝ) :
    HasDerivAt (channelPoiseuilleProfile M) ((2 * M)⁻¹ * (1 - 2 * s)) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (2 * M)⁻¹ * (r - 1 / 4)) ((2 * M)⁻¹ * 1) s :=
    ((hasDerivAt_id' s).sub_const (1 / 4 : ℝ)).const_mul (2 * M)⁻¹
  have h2 : HasDerivAt (fun r : ℝ ↦ (3 / 4 : ℝ) - r) (-1) s := by
    simpa only [zero_sub] using (hasDerivAt_const s (3 / 4 : ℝ)).fun_sub (hasDerivAt_id' s)
  refine (h1.mul h2).congr_deriv ?_
  ring

/-- `channelPressureVel M 0` and `channelPressurePi 0` solve the `j = 0` pressure cell problem on
`channelPoreCell` (`euBar = 1`, `re = 1`, `slip = 0`, `u₀ ≡ 1`) for any `R : ℝ` and `M ≠ 0`. -/
theorem isPressureCellSol_channelPoreCell_zero {R M : ℝ} (hM : M ≠ 0) :
    IsPressureCellSol channelPoreCell R M 1 1 0 (fun _ ↦ 1) 0
      (channelPressureVel M 0) (channelPressurePi 0) := by
  let w := channelPressureVel M 0
  let p := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let wSmooth : ℝ^2 → ℝ^2 :=
    fun z ↦ channelPoiseuilleProfile M (z 1) • EuclideanSpace.single 0 1
  have hwSmooth_cd : ContDiff ℝ ∞ wSmooth :=
    ((contDiff_const.mul (p.contDiff.sub contDiff_const)).mul
      (contDiff_const.sub p.contDiff)).smul contDiff_const
  have hw_nhds : ∀ y, (y ∈ channelPoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2) ∨
      y ∈ channelPoreCell.wall) → w =ᶠ[𝓝 y] wSmooth := fun y hy ↦
    show (fun z : ℝ^2 ↦ channelPoiseuilleProfile M (Int.fract (z 1)) •
        EuclideanSpace.single 0 1) =ᶠ[𝓝 y] wSmooth from
      channel_nhds_eq_fract (channel_mem_Ioo_unit hy)
        (fun s ↦ channelPoiseuilleProfile M s • EuclideanSpace.single 0 1)
  have hwS0_fd : ∀ z : ℝ^2, HasFDerivAt (fun x : ℝ^2 ↦ wSmooth x 0)
      (((2 * M)⁻¹ * (1 - 2 * z 1)) • p) z := fun z ↦
    ((channelPoiseuilleProfile_hasDerivAt M (z 1)).comp_hasFDerivAt z
      p.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [wSmooth, p])
  have hPi0 : channelPressurePi 0 = fun _ ↦ (0 : ℝ) := funext channelPressurePi_zero
  rw [isPressureCellSol_iff, hPi0]
  refine ⟨(show MeasureTheory.IsZPeriodic w from
    isZPeriodic_fract1 (fun s ↦ channelPoiseuilleProfile M s • EuclideanSpace.single 0 1)),
    MeasureTheory.isZPeriodic_const 0, contDiffOn_const, ?_, differentiableOn_const 0,
    integrableOn_zero, by simp, fun y hy ↦ ?_, ?_⟩
  · intro y hy
    exact (hwSmooth_cd.contDiffAt.of_le (by simp)).congr_of_eventuallyEq
      (hw_nhds y (Or.inl hy)) |>.contDiffWithinAt
  · have hw_c2 : ContDiffAt ℝ 2 w y :=
      (hwSmooth_cd.contDiffAt.of_le (by simp)).congr_of_eventuallyEq (hw_nhds y (Or.inl hy))
    have hwS_div : ∀ z : ℝ^2, spatialDiv wSmooth z = 0 := fun z ↦ by
      have hz1 : (fun x : ℝ^2 ↦ wSmooth x 1) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by simp [wSmooth]
      rw [spatialDiv_apply, Fin.sum_univ_two, hz1, partialDeriv_const,
        add_zero, partialDeriv_apply, (hwS0_fd z).fderiv]
      simp [p]
    have hdiv_nhds : spatialDiv w =ᶠ[𝓝 y] 0 := by
      have hsub : ∀ z : ℝ^2, w =ᶠ[𝓝 z] wSmooth → spatialDiv w z = 0 := fun z hz ↦ by
        rw [spatialDiv_apply, Fin.sum_univ_two]
        have h0 : (fun x ↦ w x 0) =ᶠ[𝓝 z] fun x ↦ wSmooth x 0 :=
          hz.mono fun x hx ↦ congrArg (fun v : ℝ^2 ↦ v 0) hx
        have h1 : (fun x ↦ w x 1) =ᶠ[𝓝 z] fun x ↦ wSmooth x 1 :=
          hz.mono fun x hx ↦ congrArg (fun v : ℝ^2 ↦ v 1) hx
        rw [partialDeriv_congr_nhds 0 h0, partialDeriv_congr_nhds 1 h1]
        simpa [spatialDiv_apply, Fin.sum_univ_two] using hwS_div z
      filter_upwards [(hw_nhds y (Or.inl hy)).eventuallyEq_nhds] with z hz
      exact hsub z hz
    have hlap : Δ w y = (-M⁻¹) • EuclideanSpace.single 0 1 := by
      have hwS0_cd : ContDiff ℝ ∞ (fun z : ℝ^2 ↦ wSmooth z 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hwSmooth_cd
      have hpd0 : partialDeriv 0 (fun z : ℝ^2 ↦ wSmooth z 0) = fun _ ↦ 0 :=
        funext fun z ↦ by rw [partialDeriv_apply, (hwS0_fd z).fderiv]; simp [p]
      have hpd1 : partialDeriv 1 (fun z : ℝ^2 ↦ wSmooth z 0) =
          fun z ↦ (2 * M)⁻¹ * (1 - 2 * z 1) :=
        funext fun z ↦ by rw [partialDeriv_apply, (hwS0_fd z).fderiv]; simp [p]
      have hpd11 : partialDeriv 1 (fun z : ℝ^2 ↦ (2 * M)⁻¹ * (1 - 2 * z 1)) y =
          -M⁻¹ := by
        have hder : HasDerivAt (fun s : ℝ ↦ (2 * M)⁻¹ * (1 - 2 * s)) (-M⁻¹) (y 1) := by
          have hd := ((hasDerivAt_const (y 1) (1 : ℝ)).fun_sub
            ((hasDerivAt_id' (y 1)).const_mul (2 : ℝ))).const_mul (2 * M)⁻¹
          refine hd.congr_deriv ?_
          field_simp; ring
        have hfd := hder.comp_hasFDerivAt y p.hasFDerivAt
        rw [partialDeriv_apply, show (fun z : ℝ^2 ↦ (2 * M)⁻¹ * (1 - 2 * z 1)) =
            (fun s ↦ (2 * M)⁻¹ * (1 - 2 * s)) ∘ p from rfl, hfd.fderiv]
        simp [p]
      have hΔwS0 : Δ (fun z : ℝ^2 ↦ wSmooth z 0) y = -M⁻¹ := by
        rw [laplacian_eq_sum_partialDeriv_of_contDiffAt
          (hwS0_cd.contDiffAt.of_le (by simp)), Fin.sum_univ_two, hpd0, hpd1,
          partialDeriv_const, zero_add, hpd11]
      have hΔwS1 : Δ (fun z : ℝ^2 ↦ wSmooth z 1) y = 0 := by
        rw [show (fun z : ℝ^2 ↦ wSmooth z 1) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by
            simp [wSmooth],
          congrFun (laplacian_const (c := (0 : ℝ))) y]; rfl
      rw [(laplacian_congr_nhds (hw_nhds y (Or.inl hy))).eq_of_nhds]
      ext i
      rw [laplacian_vec_apply (hwSmooth_cd.contDiffAt.of_le (by simp)) i]
      fin_cases i
      · simpa using hΔwS0
      · simpa using hΔwS1
    have hstress : (fun z ↦ newtonViscousStress
          (dimlessLinearProp M ((fun _ : ℝ^2 ↦ (1 : ℝ)) z)) 0 (gradMatrix w z)) =
        fun z ↦ newtonViscousStress M 0 (gradMatrix w z) := by
      funext z; simp
    have hgrad_div : spatialGrad (spatialDiv w) y = 0 := by
      rw [TauCeti.PDE.spatialGrad_congr_nhds hdiv_nhds,
        show (0 : ℝ^2 → ℝ) = fun _ ↦ (0 : ℝ) from rfl, TauCeti.PDE.spatialGrad_const]
    have hvisc : divMatrix
        (fun z ↦ newtonViscousStress
          (dimlessLinearProp M ((fun _ : ℝ^2 ↦ (1 : ℝ)) z)) 0
          (gradMatrix w z)) y =
        -EuclideanSpace.single 0 1 := by
      rw [hstress, divMatrix_newtonViscousStress_const M hw_c2, hgrad_div, smul_zero, add_zero,
        hlap, smul_smul, mul_neg, mul_inv_cancel₀ hM, neg_one_smul]
    have hdiv_R : spatialDiv
        (fun z ↦ dimlessLinearProp R ((fun _ : ℝ^2 ↦ (1 : ℝ)) z) • w z) y = 0 := by
      have hfun : (fun z : ℝ^2 ↦ dimlessLinearProp R (1 : ℝ) • w z) = fun z ↦ R • w z := by
        funext z; simp
      rw [hfun]
      have hwd : DifferentiableAt ℝ w y := hw_c2.differentiableAt (by norm_num)
      rw [TauCeti.PDE.spatialDiv_const_smul R hwd, hdiv_nhds.eq_of_nhds, Pi.zero_apply, mul_zero]
    refine ⟨?_, hdiv_R⟩
    rw [hvisc, TauCeti.PDE.spatialGrad_const]
    simp
  · rw [isNavierSlipBC_zero_iff rfl]
    intro y hy
    have hw_c1 : ContDiffAt ℝ 1 w y :=
      (hwSmooth_cd.contDiffAt.of_le (by simp)).congr_of_eventuallyEq (hw_nhds y (Or.inr hy))
    refine ⟨hw_c1.differentiableAt one_ne_zero, ?_⟩
    have hy1 := channel_mem_Ioo_unit (Or.inr hy)
    have hfrac : Int.fract (y 1) = y 1 := Int.fract_eq_self.mpr ⟨hy1.1.le, hy1.2⟩
    rcases channel_wall_proj1_eq hy with hw1 | hw1
    · change channelPressureVel M 0 y = 0
      rw [channelPressureVel_zero, hfrac, hw1, channelPoiseuilleProfile_apply,
        show (2 * M)⁻¹ * (1 / 4 - 1 / 4) * (3 / 4 - 1 / 4) = 0 by ring, zero_smul]
    · change channelPressureVel M 0 y = 0
      rw [channelPressureVel_zero, hfrac, hw1, channelPoiseuilleProfile_apply,
        show (2 * M)⁻¹ * (3 / 4 - 1 / 4) * (3 / 4 - 3 / 4) = 0 by ring, zero_smul]

/-- `channelPressureVel M 1 = 0` and `channelPressurePi 1` solve the `j = 1` cross-channel
pressure cell problem on `channelPoreCell` (`euBar = 1`, `re = 1`, `slip = 0`) for any smooth
`u₀ : ℝ^2 → ℝ` (`ContDiffOn ℝ 2 u₀`), `R : ℝ`, and `M : ℝ`. -/
theorem isPressureCellSol_channelPoreCell_one {R M : ℝ} (u₀ : ℝ^2 → ℝ)
    (hu₀ : ContDiffOn ℝ 2 u₀ (channelPoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2))) :
    IsPressureCellSol channelPoreCell R M 1 1 0 u₀ 1
      (channelPressureVel M 1) (channelPressurePi 1) := by
  let Pi1 : ℝ^2 → ℝ := channelPressurePi 1
  let PiSmooth : ℝ^2 → ℝ := fun z ↦ 1 / 2 - z 1
  have hPiS_diff : Differentiable ℝ PiSmooth :=
    (differentiable_const (1 / 2 : ℝ)).sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable
  have hPi_nhds : ∀ y ∈ channelPoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2),
      Pi1 =ᶠ[𝓝 y] PiSmooth := fun y hy ↦
    show (fun z : ℝ^2 ↦ 1 / 2 - Int.fract (z 1)) =ᶠ[𝓝 y] PiSmooth from
      channel_nhds_eq_fract (channel_mem_Ioo_unit (Or.inl hy)) (fun s ↦ 1 / 2 - s)
  have hw1 : channelPressureVel M 1 = fun _ ↦ (0 : ℝ^2) := funext (channelPressureVel_one M)
  have hPi1_eq : ∀ y ∈ channelPoreCell.pore, Pi1 y = PiSmooth y := fun y hy ↦ by
    rw [channelPore_eq] at hy
    have hfrac : Int.fract (y 1) = y 1 :=
      Int.fract_eq_self.mpr ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
    simp [Pi1, PiSmooth, hfrac]
  have hint_zero : ∫ y in channelPoreCell.pore, Pi1 y = 0 := by
    have hder : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ x / 2 - x ^ 2 / 2) (1 / 2 - r) r := fun r ↦
      (((hasDerivAt_id' r).div_const 2).fun_sub
        ((hasDerivAt_pow 2 r).div_const 2)).congr_deriv (by ring)
    rw [setIntegral_congr_fun isAdmissiblePoreCell_channelPoreCell.measurableSet_pore hPi1_eq,
      show (fun y : ℝ^2 ↦ PiSmooth y) = fun y ↦ (fun s ↦ 1 / 2 - s) (y 1) from rfl,
      integral_channelPore_of_proj1 (fun s : ℝ ↦ 1 / 2 - s),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s)
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  have hint_on : IntegrableOn Pi1 channelPoreCell.pore := by
    have hs_int : IntegrableOn PiSmooth channelPoreCell.pore :=
      (hPiS_diff.continuous.continuousOn.integrableOn_compact
        (MeasureTheory.isCompact_unitCubeIcc 2)).mono_set
        isAdmissiblePoreCell_channelPoreCell.pore_subset
    exact hs_int.congr_fun (fun y hy ↦ (hPi1_eq y hy).symm)
      isAdmissiblePoreCell_channelPoreCell.measurableSet_pore
  rw [isPressureCellSol_iff, hw1]
  refine ⟨MeasureTheory.isZPeriodic_const 0,
    (show MeasureTheory.IsZPeriodic Pi1 from isZPeriodic_fract1 (fun s ↦ 1 / 2 - s)),
    hu₀, contDiffOn_const, ?_, hint_on, hint_zero, fun y hy ↦ ?_, ?_⟩
  · intro y hy
    exact ((hPiS_diff y).congr_of_eventuallyEq (hPi_nhds y hy)).differentiableWithinAt
  · have hgrad : spatialGrad Pi1 y = -EuclideanSpace.single 1 1 := by
      have hfd : HasFDerivAt PiSmooth (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) y :=
        ((hasFDerivAt_const (1 / 2 : ℝ) y).fun_sub
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).congr_fderiv (by simp)
      rw [TauCeti.PDE.spatialGrad_congr_nhds (hPi_nhds y hy)]
      ext i
      rw [spatialGrad_apply, partialDeriv_apply, hfd.fderiv]
      fin_cases i <;> simp
    have hvs : (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
          (gradMatrix (fun _ : ℝ^2 ↦ (0 : ℝ^2)) z)) = fun _ ↦ 0 := by
      funext z; ext i j
      rw [newtonViscousStress_gradMatrix_apply]
      simp [symmGrad_apply, partialDeriv_const, TauCeti.PDE.spatialDiv_const]
    have hdiv0 : divMatrix
        (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ z)) 0
          (gradMatrix (fun _ : ℝ^2 ↦ (0 : ℝ^2)) z)) y = 0 := by
      rw [hvs]; ext i; simp [divMatrix_apply]
    refine ⟨?_, ?_⟩
    · rw [hgrad, hdiv0, smul_zero, neg_zero, add_neg_cancel, smul_zero]
    · have h0 : (fun z : ℝ^2 ↦ dimlessLinearProp R (u₀ z) • (0 : ℝ^2)) = 0 :=
        funext fun _ ↦ smul_zero _
      rw [h0, TauCeti.PDE.spatialDiv_zero]
  · rw [isNavierSlipBC_zero_iff rfl]
    exact fun _ _ ↦ ⟨differentiableAt_const 0, rfl⟩

/-- Entrywise evaluation of the channel effective permeability tensor for `u₀ ≡ 1` and
`channelPressureVel M`: `(0, 0)` equals `(48 * M)⁻¹` and all other entries vanish. -/
theorem effectivePerm_channelPoreCell_zero (M : ℝ) :
    effectivePerm channelPoreCell 0 (fun _ ↦ 1) (channelPressureVel M) =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (48 * M)⁻¹ else 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · rw [effectivePerm_apply, Matrix.of_apply]
    have hcongr : ∀ y ∈ channelPoreCell.pore,
        phaseIndicator 0 (1 : ℝ) * (channelPressureVel M 0 y) 0 =
          channelPoiseuilleProfile M (y 1) := fun y hy ↦ by
      rw [channelPore_eq] at hy
      have hfrac : Int.fract (y 1) = y 1 :=
        Int.fract_eq_self.mpr ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
      simp [channelPressureVel_zero, hfrac]
    change channelPoreCell.porosity⁻¹ *
        ∫ y in channelPoreCell.pore, phaseIndicator 0 (1 : ℝ) * (channelPressureVel M 0 y) 0 =
      if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then (48 * M)⁻¹ else 0
    simp only [and_self, ↓reduceIte]
    rw [setIntegral_congr_fun isAdmissiblePoreCell_channelPoreCell.measurableSet_pore hcongr,
      integral_channelPore_of_proj1 (channelPoiseuilleProfile M)]
    have hanti : ∀ s : ℝ, HasDerivAt
        (fun r : ℝ ↦ (2 * M)⁻¹ * (-(r ^ 3 / 3) + r ^ 2 / 2 - 3 / 16 * r))
        (channelPoiseuilleProfile M s) s := fun s ↦ by
      have h3 := (hasDerivAt_pow 3 s).div_const (3 : ℝ) |>.neg
      have h2 := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
      have h1 := (hasDerivAt_id' s).const_mul (3 / 16 : ℝ)
      refine (((h3.add h2).sub h1).const_mul (2 * M)⁻¹).congr_deriv ?_
      rw [channelPoiseuilleProfile_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s)
      (((continuous_const.mul (continuous_id.sub continuous_const)).mul
        (continuous_const.sub continuous_id)).intervalIntegrable _ _),
      porosity_channelPoreCell]
    ring
  all_goals simp [effectivePerm_apply]

/-- Evaluation of the `(0, 0)` component of `effectivePerm channelPoreCell 0` for `u₀ ≡ 1`. -/
theorem effectivePerm_channelPoreCell_zero_apply_zero (M : ℝ) :
    effectivePerm channelPoreCell 0 (fun _ ↦ 1) (channelPressureVel M) 0 0 = (48 * M)⁻¹ := by
  rw [effectivePerm_channelPoreCell_zero]; simp

/-- Trivial zero-velocity surface-tension cell solution on `channelPoreCell` for `u₀ ≡ 1`. -/
theorem isSurfaceTensionCellSol_channelPoreCell_one (R M euBar re ca xi slip : ℝ) :
    IsSurfaceTensionCellSol channelPoreCell R M euBar re ca xi slip (fun _ ↦ 1) 0 0 := by
  have hvs0 : (fun z ↦ newtonViscousStress
        (dimlessLinearProp M ((fun _ : ℝ^2 ↦ (1 : ℝ)) z)) 0
        (gradMatrix (0 : ℝ^2 → ℝ^2) z)) = 0 := by
    funext z; ext i j
    rw [newtonViscousStress_gradMatrix_apply]
    simp [symmGrad_apply, partialDeriv_const, TauCeti.PDE.spatialDiv_zero]
  have hcap0 : capillaryTensor (fun _ : ℝ^2 ↦ (1 : ℝ)) = 0 := by
    funext z; ext i j
    simp [capillaryTensor_apply, TauCeti.PDE.spatialGrad_const]
  rw [isSurfaceTensionCellSol_iff]
  refine ⟨MeasureTheory.isZPeriodic_const 0, MeasureTheory.isZPeriodic_const 0, contDiffOn_const,
    contDiffOn_const, differentiableOn_const 0, integrableOn_zero, by simp, fun y _ ↦ ?_, ?_⟩
  · have hdiv0 : divMatrix (0 : ℝ^2 → Matrix (Fin 2) (Fin 2) ℝ) y = 0 := by
      ext i; simp [divMatrix_apply]
    have hgrad0 : spatialGrad (0 : ℝ^2 → ℝ) y = 0 := by
      rw [show (0 : ℝ^2 → ℝ) = fun _ ↦ (0 : ℝ) from rfl, TauCeti.PDE.spatialGrad_const]
    have hmass0 : (fun z : ℝ^2 ↦ dimlessLinearProp R (1 : ℝ) • (0 : ℝ^2 → ℝ^2) z) = 0 :=
      funext fun _ ↦ smul_zero _
    rw [hvs0, hcap0, hdiv0, hgrad0, hmass0, TauCeti.PDE.spatialDiv_zero]
    simp
  · intro y hy
    refine ⟨differentiableAt_const 0, ?_⟩
    change 0 = -(slip • tangentialNormalDeriv (fun _ : ℝ^2 ↦ (0 : ℝ^2))
      (channelPoreCell.normal y) y)
    rw [tangentialNormalDeriv_const, smul_zero, neg_zero]

/-! ### 3. Section 3.2.2 Sign-Discrepancy and Full Two-Scale Model Witnesses -/

/-- On `channelPoreCell` with `u₀ ≡ 1`, `M ≠ 0`, and `j = 0`, the Poiseuille solution of
`IsPressureCellSol` yields literal `\label{eq:velocity_pressure}` /
`\label{eq:two_scale_cell_permeability}` residual equal to `2 • e₀ ≠ 0` at `y₀ = (1 / 2, 1 / 2)`. -/
theorem velocity_decomposition_sign_discrepancy_channel {R M : ℝ} (hM : M ≠ 0) :
    let y₀ : ℝ^2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 1 / 2]
    y₀ ∈ channelPoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2) ∧
    literalPressureCellMomResidual M 1 1 (fun _ ↦ 1) 0 (channelPressureVel M 0)
        (channelPressurePi 0) y₀ =
      (2 : ℝ) • EuclideanSpace.single 0 1 ∧
    literalPressureCellMomResidual M 1 1 (fun _ ↦ 1) 0 (channelPressureVel M 0)
        (channelPressurePi 0) y₀ ≠ 0 := by
  intro y₀
  have hy₀_cube : y₀ ∈ interior (MeasureTheory.unitCubeIcc 2) := by
    let U : Set (ℝ^2) := {z | ∀ i : Fin 2, z i ∈ Set.Ioo (0 : ℝ) 1}
    have hU_open : IsOpen U := by
      rw [show U = ⋂ i : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (0 : ℝ) 1 from by
        ext z; simp [U]]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hU_sub : U ⊆ MeasureTheory.unitCubeIcc 2 := fun z hz ↦
      MeasureTheory.mem_unitCubeIcc_iff.mpr fun i ↦ Set.Ioo_subset_Icc_self (hz i)
    exact interior_maximal hU_sub hU_open fun i ↦ by fin_cases i <;> norm_num [y₀]
  have hy₀_mem : y₀ ∈ channelPoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2) := by
    refine ⟨?_, hy₀_cube⟩
    rw [channelPore_eq]
    exact ⟨⟨by norm_num [y₀], by norm_num [y₀]⟩, by norm_num [y₀], by norm_num [y₀]⟩
  have hPi0 : spatialGrad (channelPressurePi 0) y₀ = 0 := by
    rw [show channelPressurePi 0 = fun _ ↦ (0 : ℝ) from funext channelPressurePi_zero,
      TauCeti.PDE.spatialGrad_const]
  have hne : (1 : ℝ) • (EuclideanSpace.single 0 1 +
      spatialGrad (channelPressurePi 0) y₀) ≠ 0 := by
    rw [hPi0, add_zero, one_smul]
    intro hzero
    have h0 := congrArg (fun v : ℝ^2 ↦ v 0) hzero
    norm_num at h0
  obtain ⟨hres, hres_ne⟩ := velocity_decomposition_sign_discrepancy
    (isPressureCellSol_channelPoreCell_zero (R := R) hM) hy₀_mem hne
  rw [hPi0, add_zero, one_smul] at hres
  exact ⟨hy₀_mem, hres, hres_ne⟩

/-- **Concrete 2D intended-domain non-vacuity witness for `IsTwoScaleModelSol`**: on
`channelPoreCell` (`d = 2`, `φ = 1 / 2`) with `R = 2`, `M = 2`, `euBar = re = ca = xi = sNum = 1`,
`slipBar = 0`, `thetaEq = π / 2`, `I = univ`, `Ω = univ`, linear pressure `p₀(t, x) = -x 0`,
`u₀ ≡ 1`, `S₁ ≡ 1`, `S₂ ≡ 0`, Poiseuille cell velocities `channelPressureVel 2`, `w₀ = 0`,
`Pi₀ = 0`, all coupled macro–micro equations hold with nontrivial velocity `vBar₁ = 96⁻¹ • e₀ ≠ 0`
and effective permeability `(48 * 2)⁻¹ = 96⁻¹ ≠ 0`. -/
theorem isTwoScaleModelSol_channelPoreCell_witness :
    let p₀ : ℝ → ℝ^2 → ℝ := fun _ x ↦ -x 0
    let S₁ : ℝ → ℝ^2 → ℝ := fun _ _ ↦ 1
    let S₂ : ℝ → ℝ^2 → ℝ := fun _ _ ↦ 0
    let vBar₁ : ℝ → ℝ^2 → ℝ^2 := fun _ _ ↦ (96 : ℝ)⁻¹ • EuclideanSpace.single 0 1
    let vBar₂ : ℝ → ℝ^2 → ℝ^2 := fun _ _ ↦ 0
    let u₀ : ℝ → ℝ^2 → ℝ^2 → ℝ := fun _ _ _ ↦ 1
    let w : ℝ → ℝ^2 → Fin 2 → ℝ^2 → ℝ^2 := fun _ _ ↦ channelPressureVel 2
    let Pi : ℝ → ℝ^2 → Fin 2 → ℝ^2 → ℝ := fun _ _ ↦ channelPressurePi
    let w₀ : ℝ → ℝ^2 → ℝ^2 → ℝ^2 := fun _ _ _ ↦ 0
    let Pi₀ : ℝ → ℝ^2 → ℝ^2 → ℝ := fun _ _ _ ↦ 0
    let effK : Fin 2 → ℝ → ℝ^2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k _ _ ↦ effectivePerm channelPoreCell k (fun _ ↦ 1) (channelPressureVel 2)
    let effM : Fin 2 → ℝ → ℝ^2 → ℝ^2 := fun _ _ _ ↦ 0
    IsTwoScaleModelSol channelPoreCell 2 2 1 1 1 1 0 1 (Real.pi / 2) Set.univ Set.univ
      p₀ S₁ S₂ vBar₁ vBar₂ u₀ w Pi w₀ Pi₀ effK effM ∧
      effK 0 0 0 0 0 = 96⁻¹ ∧ vBar₁ 0 0 ≠ 0 := by
  intro p₀ S₁ S₂ vBar₁ vBar₂ u₀ w Pi w₀ Pi₀ effK effM
  have hC := isAdmissiblePoreCell_channelPoreCell
  have hK0 : effectivePerm channelPoreCell 0 (fun _ ↦ 1) (channelPressureVel 2) =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (96 : ℝ)⁻¹ else 0 := by
    simpa [show (48 : ℝ) * 2 = 96 by norm_num] using effectivePerm_channelPoreCell_zero 2
  have hK1 : effectivePerm channelPoreCell 1 (fun _ ↦ 1) (channelPressureVel 2) = 0 := by
    ext i j; simp [effectivePerm_apply]
  have hgradp : ∀ x : ℝ^2, spatialGrad (p₀ 0) x = -EuclideanSpace.single 0 1 := by
    intro x
    have hfd : HasFDerivAt (p₀ 0) (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.neg
    ext i
    rw [spatialGrad_apply, partialDeriv_apply, hfd.fderiv]
    fin_cases i <;> simp
  have hM0 : ∀ k : Fin 2, effectiveSurfTen channelPoreCell k (fun _ ↦ 1) 0 = 0 := fun k ↦ by
    ext i; simp [effectiveSurfTen_apply]
  have hK00 : effK 0 0 0 0 0 = 96⁻¹ := by
    change effectivePerm channelPoreCell 0 (fun _ ↦ 1) (channelPressureVel 2) 0 0 = 96⁻¹
    rw [hK0]; simp
  have hvBar_ne : vBar₁ 0 0 ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun v : ℝ^2 ↦ v 0) hzero
    norm_num [vBar₁] at h0
  refine ⟨?_, hK00, hvBar_ne⟩
  rw [isTwoScaleModelSol_iff]
  refine ⟨hC, fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_⟩
  · have hu_eq : u₀ t x = fun _ ↦ (1 : ℝ) := rfl
    have hpf : IsPhaseFieldCellSol channelPoreCell 1 1 (Real.pi / 2) (S₁ t x) (u₀ t x)
        (fun y ↦ -(∑ j : Fin 2, spatialGrad (p₀ t) x j • w t x j y) - w₀ t x y) := by
      have hvw : (fun y ↦ -(∑ j : Fin 2, spatialGrad (p₀ t) x j • w t x j y) -
          w₀ t x y) = channelPressureVel 2 0 := by
        funext y
        change -(∑ j : Fin 2, spatialGrad (p₀ 0) x j • channelPressureVel 2 j y) -
          (0 : ℝ^2) = channelPressureVel 2 0 y
        rw [hgradp x, Fin.sum_univ_two]
        simp [channelPressureVel_one]
      rw [hvw, hu_eq, isPhaseFieldCellSol_iff]
      refine ⟨MeasureTheory.isZPeriodic_const 1, contDiffOn_const,
        fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun y hy ↦ ?_,
        fun _ _ ↦ ⟨differentiableAt_const 1,
          by simp [TauCeti.Manifold.normalDeriv_def, doubleWell_one]⟩,
        by rw [setIntegral_const, smul_eq_mul, mul_one, ← PoreCell.porosity_def]; simp [S₁]⟩
      obtain ⟨_, _, _, hw_cd, _, _, _, hpde0, _⟩ := isPressureCellSol_iff.mp
        (isPressureCellSol_channelPoreCell_zero (R := 2) (M := 2) (by norm_num))
      have hdiv0 := (hpde0 y hy).2
      have hfun : (fun z : ℝ^2 ↦ dimlessLinearProp 2 (1 : ℝ) • channelPressureVel 2 0 z) =
          fun z ↦ (2 : ℝ) • channelPressureVel 2 0 z := funext fun z ↦ by simp
      have hdiff0 : DifferentiableAt ℝ (channelPressureVel 2 0) y :=
        (hw_cd.contDiffAt (hC.isOpen_pore_inter_interior.mem_nhds hy)).differentiableAt
          (by norm_num)
      refine ⟨hdiff0, ?_⟩
      rw [hfun, TauCeti.PDE.spatialDiv_const_smul 2 hdiff0, mul_eq_zero] at hdiv0
      have hdiv_vel : spatialDiv (channelPressureVel 2 0) y = 0 :=
        hdiv0.resolve_left (by norm_num)
      have hfun1 : (fun z : ℝ^2 ↦ (1 : ℝ) • channelPressureVel 2 0 z) = channelPressureVel 2 0 :=
        funext fun z ↦ one_smul ℝ _
      rw [hfun1, hdiv_vel, congrFun (laplacian_const (c := (1 : ℝ))) y]
      simp [doubleWellDeriv_one]
    have hpdiff : DifferentiableAt ℝ (p₀ t) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.neg
    refine ⟨(phaseSaturation_zero_const hC 1).symm, ?_, by norm_num [S₁, S₂], hpdiff, ?_, ?_,
      rfl, rfl, (hM0 0).symm, (hM0 1).symm, hpf, fun j ↦ ?_,
      isSurfaceTensionCellSol_channelPoreCell_one 2 2 1 1 1 1 0⟩
    · rw [phaseSaturation_one,
        show (fun y : ℝ^2 ↦ (1 : ℝ) - u₀ t x y) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ sub_self 1]
      simp [S₂]
    · ext i
      change vBar₁ t x i =
        -((effectivePerm channelPoreCell 0 (fun _ ↦ 1) (channelPressureVel 2)).toEuclideanLin
          (spatialGrad (p₀ 0) x)) i - (0 : ℝ^2) i
      rw [hgradp x, hK0, map_neg]
      simp only [PiLp.neg_apply, neg_neg]
      change vBar₁ t x i = ((Matrix.of fun a b : Fin 2 ↦
        if a = 0 ∧ b = 0 then (96 : ℝ)⁻¹ else 0) *ᵥ WithLp.ofLp (EuclideanSpace.single 0 1)) i -
        (0 : ℝ^2) i
      rw [Matrix.mulVec, dotProduct]
      fin_cases i <;> simp [vBar₁]
    · ext i
      change vBar₂ t x i =
        -((effectivePerm channelPoreCell 1 (fun _ ↦ 1) (channelPressureVel 2)).toEuclideanLin
          (spatialGrad (p₀ 0) x)) i - (0 : ℝ^2) i
      rw [hK1]
      simp [vBar₂]
    · fin_cases j
      · exact isPressureCellSol_channelPoreCell_zero (R := 2) (by norm_num)
      · exact isPressureCellSol_channelPoreCell_one (u₀ t x) contDiffOn_const
  · refine ⟨differentiableAt_const 1, differentiableAt_const _, ?_,
      differentiableAt_const 0, differentiableAt_const _, ?_⟩
    · rw [show (fun s : ℝ ↦ S₁ s x) = fun _ ↦ (1 : ℝ) from rfl,
        show vBar₁ t = fun _ ↦ (96 : ℝ)⁻¹ • EuclideanSpace.single 0 1 from rfl,
        deriv_const, TauCeti.PDE.spatialDiv_const, add_zero]
    · rw [show (fun s : ℝ ↦ S₂ s x) = fun _ ↦ (0 : ℝ) from rfl,
        show vBar₂ t = fun _ ↦ (0 : ℝ^2) from rfl,
        deriv_const, TauCeti.PDE.spatialDiv_const, add_zero]

end PoiseuilleCellSolutions

end Papers.arxiv_2306_17644
