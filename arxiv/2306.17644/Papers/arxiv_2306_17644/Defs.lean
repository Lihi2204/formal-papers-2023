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

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.ConservativeConvection
public import PaperLib.Analysis.Sobolev.BoundaryTracePoincare
public import PaperLib.Geometry.Foliation.CodimOneEuclidean
public import PaperLib.MeasureTheory.Integral.PeriodicCube

/-!
# Core Definitions and Differential Identities for Two-Phase Diffuse-Interface Flow

Foundational definitions, constitutive laws, double-well potential calculus, spatial tensor
divergence identities, and boundary differential operators on `EuclideanSpace ℝ (Fin d)` for the
pore-scale and periodic-homogenization two-phase Navier–Stokes–Allen–Cahn model of Kelm,
Bringedal, and Flemisch (`arXiv:2306.17644`, 2023-06-30 preprint).

## Main declarations

- **Pore geometry**: `PoreCell`, `PoreCell.porosity`, `PoreCell.periodicPore`,
  `PoreCell.scaledPore`, `PoreCell.periodicWall`, `PoreCell.scaledWall`, `IsAdmissiblePoreCell`,
  `porosity_pos`, `porosity_ne_zero`, `porosity_le_one`, `mem_periodicPore_iff`,
  `mem_scaledPore_iff`, `emptyPoreCell_not_isAdmissiblePoreCell`, `centerSquareSolid`,
  `centerSquarePoreCell`, `isAdmissiblePoreCell_centerSquarePoreCell`,
  `porosity_centerSquarePoreCell`.
- **Fluid properties & constitutive laws**: `FluidProperties`, `FluidProperties.IsPositive`,
  `FluidProperties.densityRatio`, `FluidProperties.viscosityRatio`, `phaseDensity`,
  `phaseViscosity`, `dimlessLinearProp`, `phaseDensity_eq_mul_dimlessLinearProp`,
  `phaseViscosity_eq_mul_dimlessLinearProp`, `phaseIndicator`, `benchmarkFluidProperties`.
- **Double-well & interface**: `doubleWell`, `doubleWellDeriv`, `doubleWellSecondDeriv`,
  `interfaceIndicator`, `hasDerivAt_doubleWell`, `hasDerivAt_doubleWellDeriv`,
  `doubleWell_eq_zero_iff`, `doubleWellDeriv_eq_zero_iff`, `sqrt_two_mul_doubleWell_eq`,
  `doubleWellDeriv_taylor_poly`.
- **Stress, capillary & boundary operators**: `capillaryTensor`,
  `newtonViscousStress_gradMatrix_apply`, `divMatrix_newtonViscousStress_const`,
  `divMatrix_newtonViscousStress`, `divMatrix_capillaryTensor`, `tangentialVel`,
  `normalDerivVec`, `tangentialNormalDeriv` (reusing `newtonViscousStress` and
  `TauCeti.Manifold.normalDeriv`).

## Source correspondence

- `preprint_kelm_20230630.tex`:
  - `\label{sec:pf_model}`, `\label{eq:diff_bc_contact_angle}`:
    `FluidProperties`, `FluidProperties.IsPositive`, `FluidProperties.densityRatio`,
    `FluidProperties.viscosityRatio`, `phaseDensity`, `phaseViscosity`, `dimlessLinearProp`,
    `doubleWell`, `doubleWellDeriv`, `capillaryTensor`, `tangentialVel`, `normalDerivVec`,
    `tangentialNormalDeriv`.
  - `\label{sec:upscaling}`,
    `\label{eq:velocity_surface}`: `PoreCell`, `PoreCell.porosity`, `PoreCell.periodicPore`,
    `PoreCell.scaledPore`, `PoreCell.periodicWall`, `PoreCell.scaledWall`,
    `IsAdmissiblePoreCell`, `doubleWellSecondDeriv`, `interfaceIndicator`,
    `doubleWellDeriv_taylor_poly`, `divMatrix_newtonViscousStress_const`,
    `divMatrix_newtonViscousStress`, `divMatrix_capillaryTensor`, `phaseIndicator`.

## Formalization Notes

1. `\label{eq:cell_mom_dilatation}` prints
   `\nabla_y^2 v_0 - \frac{1}{3} \nabla_y(\nabla_y \cdot v_0)` with `-1/3` instead of `+1/3`.
   Formalized with `+ (1 / 3 : ℝ) • ...` in `divMatrix_newtonViscousStress_const` and
   `divMatrix_newtonViscousStress`.
2. `\label{eq:velocity_pressure}` and `\label{eq:velocity_surface}` omit parentheses around
   `2\varepsilon_y(w_j) - \frac{2}{3}(\nabla_y \cdot w_j) I` inside `\mu(u_0)(...)`, unlike
   `\label{eq:diff_momentum}` and `\label{eq:cell_mom_dilatation}`. Formalized with `\mu` scaling
   the full deviatoric tensor via `newtonViscousStress`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_17644

open Laplacian MeasureTheory PaperLib.Analysis.PDE Set
open scoped ContDiff InnerProductSpace Matrix Pointwise RealInnerProductSpace

/-! ### 1. Unit Cell and Pore Geometry -/

section PoreGeometry

/-- Unit reference cell $Y = [0, 1]^d$ decomposed into local pore space $\mathcal{P}$, solid
matrix $\mathcal{G}$, fluid–solid interface $\Gamma$, and normal vector field $\mathbf{n}$. -/
@[ext]
structure PoreCell (d : ℕ) where
  /-- Local pore space $\mathcal{P} \subseteq [0, 1]^d$. -/
  pore : Set (EuclideanSpace ℝ (Fin d))
  /-- Local solid matrix $\mathcal{G} \subseteq [0, 1]^d$. -/
  solid : Set (EuclideanSpace ℝ (Fin d))
  /-- Fluid–solid interior wall $\Gamma = \overline{\mathcal{P}} \cap \mathcal{G}$. -/
  wall : Set (EuclideanSpace ℝ (Fin d))
  /-- Unit normal vector field on the fluid–solid interface $\Gamma$. -/
  normal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Porosity $\varphi = |\mathcal{P}|$ of a unit cell `C : PoreCell d`. -/
def PoreCell.porosity (C : PoreCell d) : ℝ := MeasureTheory.volume.real C.pore
theorem PoreCell.porosity_def (C : PoreCell d) :
    C.porosity = MeasureTheory.volume.real C.pore := rfl

/-- $\mathbb{Z}^d$-periodic extension $\bigcup_{w \in \mathbb{Z}^d} (w + \mathcal{P})$ of `C.pore`.
-/
def PoreCell.periodicPore (C : PoreCell d) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ w : Fin d → ℤ, MeasureTheory.zLatticeVec w +ᵥ C.pore
theorem PoreCell.periodicPore_def (C : PoreCell d) :
    C.periodicPore = ⋃ w : Fin d → ℤ, MeasureTheory.zLatticeVec w +ᵥ C.pore := rfl

/-- $\varepsilon$-scaled periodic pore domain
$\mathcal{P}^\varepsilon = \varepsilon \mathcal{P}_{\mathrm{per}}$. -/
def PoreCell.scaledPore (C : PoreCell d) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun y ↦ ε • y) '' C.periodicPore
theorem PoreCell.scaledPore_def (C : PoreCell d) (ε : ℝ) :
    C.scaledPore ε = (fun y ↦ ε • y) '' C.periodicPore := rfl

/-- $\mathbb{Z}^d$-periodic extension $\bigcup_{w \in \mathbb{Z}^d} (w + \Gamma)$ of `C.wall`. -/
def PoreCell.periodicWall (C : PoreCell d) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ w : Fin d → ℤ, MeasureTheory.zLatticeVec w +ᵥ C.wall
theorem PoreCell.periodicWall_def (C : PoreCell d) :
    C.periodicWall = ⋃ w : Fin d → ℤ, MeasureTheory.zLatticeVec w +ᵥ C.wall := rfl

/-- $\varepsilon$-scaled periodic wall $\Gamma^\varepsilon = \varepsilon \Gamma_{\mathrm{per}}$. -/
def PoreCell.scaledWall (C : PoreCell d) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun y ↦ ε • y) '' C.periodicWall
theorem PoreCell.scaledWall_def (C : PoreCell d) (ε : ℝ) :
    C.scaledWall ε = (fun y ↦ ε • y) '' C.periodicWall := rfl

@[simp, grind =] theorem mem_periodicPore_iff {C : PoreCell d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ C.periodicPore ↔ ∃ w : Fin d → ℤ, x - MeasureTheory.zLatticeVec w ∈ C.pore := by
  simp only [PoreCell.periodicPore_def, Set.mem_iUnion, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_add_eq_sub]

@[simp, grind =]
theorem mem_scaledPore_iff {C : PoreCell d} {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ C.scaledPore ε ↔ ∃ y ∈ C.periodicPore, ε • y = x := Iff.rfl

/-- Coordinate-scaling characterization of `C.scaledPore ε` when `ε ≠ 0`. -/
theorem mem_scaledPore_iff_inv {C : PoreCell d} {ε : ℝ} (hε : ε ≠ 0)
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ C.scaledPore ε ↔ ε⁻¹ • x ∈ C.periodicPore := by
  rw [mem_scaledPore_iff]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa only [inv_smul_smul₀ hε] using hy,
    fun hx ↦ ⟨ε⁻¹ • x, hx, smul_inv_smul₀ hε x⟩⟩

@[simp, grind =] theorem mem_periodicWall_iff {C : PoreCell d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ C.periodicWall ↔ ∃ w : Fin d → ℤ, x - MeasureTheory.zLatticeVec w ∈ C.wall := by
  simp only [PoreCell.periodicWall_def, Set.mem_iUnion, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_add_eq_sub]

@[simp, grind =]
theorem mem_scaledWall_iff {C : PoreCell d} {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ C.scaledWall ε ↔ ∃ y ∈ C.periodicWall, ε • y = x := Iff.rfl

/-- Coordinate-scaling characterization of `C.scaledWall ε` when `ε ≠ 0`. -/
theorem mem_scaledWall_iff_inv {C : PoreCell d} {ε : ℝ} (hε : ε ≠ 0)
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ C.scaledWall ε ↔ ε⁻¹ • x ∈ C.periodicWall := by
  rw [mem_scaledWall_iff]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa only [inv_smul_smul₀ hε] using hy,
    fun hx ↦ ⟨ε⁻¹ • x, hx, smul_inv_smul₀ hε x⟩⟩

@[simp] theorem scaledPore_one (C : PoreCell d) : C.scaledPore 1 = C.periodicPore := by ext; simp
@[simp] theorem scaledWall_one (C : PoreCell d) : C.scaledWall 1 = C.periodicWall := by ext; simp

theorem vadd_zLatticeVec_mem_periodicPore_iff {C : PoreCell d} (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) : x + MeasureTheory.zLatticeVec k ∈ C.periodicPore ↔ x ∈ C.periodicPore := by
  rw [mem_periodicPore_iff, mem_periodicPore_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w - k, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w + k, ?_⟩⟩
  · rwa [MeasureTheory.zLatticeVec_sub, show x - (MeasureTheory.zLatticeVec w -
      MeasureTheory.zLatticeVec k) = x + MeasureTheory.zLatticeVec k -
      MeasureTheory.zLatticeVec w by abel]
  · rwa [MeasureTheory.zLatticeVec_add, show x + MeasureTheory.zLatticeVec k -
      (MeasureTheory.zLatticeVec w + MeasureTheory.zLatticeVec k) =
      x - MeasureTheory.zLatticeVec w by abel]

/-- Admissibility predicate for a pore-scale unit cell `C : PoreCell d`. -/
def IsAdmissiblePoreCell (C : PoreCell d) : Prop :=
  C.pore ⊆ MeasureTheory.unitCubeIcc d ∧ C.solid ⊆ MeasureTheory.unitCubeIcc d ∧
  IsOpen (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧ MeasurableSet C.pore ∧
  0 < C.porosity ∧ Disjoint C.pore C.solid ∧ C.pore ∪ C.solid = MeasureTheory.unitCubeIcc d ∧
  C.wall = closure C.pore ∩ C.solid ∧ ∀ y ∈ C.wall, ‖C.normal y‖ = 1

theorem isAdmissiblePoreCell_def (C : PoreCell d) : IsAdmissiblePoreCell C =
    (C.pore ⊆ MeasureTheory.unitCubeIcc d ∧ C.solid ⊆ MeasureTheory.unitCubeIcc d ∧
      IsOpen (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧ MeasurableSet C.pore ∧
      0 < C.porosity ∧ Disjoint C.pore C.solid ∧ C.pore ∪ C.solid = MeasureTheory.unitCubeIcc d ∧
      C.wall = closure C.pore ∩ C.solid ∧ ∀ y ∈ C.wall, ‖C.normal y‖ = 1) := rfl

@[simp, grind =] theorem isAdmissiblePoreCell_iff (C : PoreCell d) : IsAdmissiblePoreCell C ↔
    C.pore ⊆ MeasureTheory.unitCubeIcc d ∧ C.solid ⊆ MeasureTheory.unitCubeIcc d ∧
    IsOpen (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧ MeasurableSet C.pore ∧
    0 < C.porosity ∧ Disjoint C.pore C.solid ∧ C.pore ∪ C.solid = MeasureTheory.unitCubeIcc d ∧
    C.wall = closure C.pore ∩ C.solid ∧ ∀ y ∈ C.wall, ‖C.normal y‖ = 1 := Iff.rfl

section AdmissibleAccessors
variable {C : PoreCell d}
theorem IsAdmissiblePoreCell.pore_subset (hC : IsAdmissiblePoreCell C) :
    C.pore ⊆ MeasureTheory.unitCubeIcc d := hC.1
theorem IsAdmissiblePoreCell.solid_subset (hC : IsAdmissiblePoreCell C) :
    C.solid ⊆ MeasureTheory.unitCubeIcc d := hC.2.1
theorem IsAdmissiblePoreCell.isOpen_pore_inter_interior (hC : IsAdmissiblePoreCell C) :
    IsOpen (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) := hC.2.2.1
theorem IsAdmissiblePoreCell.measurableSet_pore (hC : IsAdmissiblePoreCell C) :
    MeasurableSet C.pore := hC.2.2.2.1
/-- Every admissible pore cell has strictly positive porosity. -/
theorem porosity_pos (hC : IsAdmissiblePoreCell C) : 0 < C.porosity := hC.2.2.2.2.1
/-- Every admissible pore cell has nonzero porosity. -/
theorem porosity_ne_zero (hC : IsAdmissiblePoreCell C) : C.porosity ≠ 0 := (porosity_pos hC).ne'
theorem IsAdmissiblePoreCell.disjoint (hC : IsAdmissiblePoreCell C) :
    Disjoint C.pore C.solid := hC.2.2.2.2.2.1
theorem IsAdmissiblePoreCell.union_eq (hC : IsAdmissiblePoreCell C) :
    C.pore ∪ C.solid = MeasureTheory.unitCubeIcc d := hC.2.2.2.2.2.2.1
theorem IsAdmissiblePoreCell.wall_eq (hC : IsAdmissiblePoreCell C) :
    C.wall = closure C.pore ∩ C.solid := hC.2.2.2.2.2.2.2.1
theorem IsAdmissiblePoreCell.norm_normal_eq_one (hC : IsAdmissiblePoreCell C)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ C.wall) : ‖C.normal y‖ = 1 :=
  hC.2.2.2.2.2.2.2.2 y hy
/-- Any pore space contained in the unit cube has porosity at most `1`. -/
theorem porosity_le_one (hsub : C.pore ⊆ MeasureTheory.unitCubeIcc d) : C.porosity ≤ 1 := by
  rw [PoreCell.porosity_def, MeasureTheory.measureReal_def]
  have hle : MeasureTheory.volume C.pore ≤ 1 := by
    simpa only [MeasureTheory.volume_unitCubeIcc] using
      MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hle
end AdmissibleAccessors
/-- Degenerate cell with empty pore space (`porosity = 0`). -/
def emptyPoreCell (d : ℕ) : PoreCell d where
  pore := ∅; solid := MeasureTheory.unitCubeIcc d; wall := ∅; normal := 0

/-- Negative admissibility witness: a cell with empty pore space fails `IsAdmissiblePoreCell`. -/
theorem emptyPoreCell_not_isAdmissiblePoreCell (d : ℕ) :
    ¬ IsAdmissiblePoreCell (emptyPoreCell d) := fun h ↦ by
  have hpos := porosity_pos h; simp [PoreCell.porosity_def, emptyPoreCell] at hpos

/-- Centered square solid obstacle `[1/4, 3/4]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def centerSquareSolid : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)}

/-- Concrete 2D intended-domain unit cell with solid `[1/4, 3/4]^2` and pore
`unitCubeIcc 2 \ [1/4, 3/4]^2`. -/
def centerSquarePoreCell : PoreCell 2 where
  pore := MeasureTheory.unitCubeIcc 2 \ centerSquareSolid
  solid := centerSquareSolid
  wall := closure (MeasureTheory.unitCubeIcc 2 \ centerSquareSolid) ∩ centerSquareSolid
  normal y :=
    if y 0 = 1 / 4 then EuclideanSpace.single 0 1
    else if y 0 = 3 / 4 then EuclideanSpace.single 0 (-1)
    else if y 1 = 1 / 4 then EuclideanSpace.single 1 1 else EuclideanSpace.single 1 (-1)

private lemma isClosed_centerSquareSolid : IsClosed centerSquareSolid := by
  have hpre : centerSquareSolid = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹'
      Set.Icc ((WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ (1 / 4 : ℝ))
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ (3 / 4 : ℝ)) := by
    ext x; simp only [centerSquareSolid, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc,
      Pi.le_def, forall_and]; rfl
  rw [hpre]; exact isClosed_Icc.preimage (EuclideanSpace.equiv (Fin 2) ℝ).continuous

private lemma centerSquareSolid_subset_unitCube : centerSquareSolid ⊆ MeasureTheory.unitCubeIcc 2
  := by
  intro x hx; rw [MeasureTheory.mem_unitCubeIcc_iff]; intro i; have hi := hx i
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- The centered-square 2D obstacle cell has exact porosity `3 / 4`. -/
theorem porosity_centerSquarePoreCell : centerSquarePoreCell.porosity = 3 / 4 := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let a : Fin 2 → ℝ := fun _ ↦ 1 / 4; let b : Fin 2 → ℝ := fun _ ↦ 3 / 4
  have hbox : centerSquareSolid = e ⁻¹' Set.Icc a b := by
    ext x; simp only [centerSquareSolid, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc,
      Pi.le_def, forall_and, e, a, b]; rfl
  have hvol_solid : MeasureTheory.volume centerSquareSolid = ENNReal.ofReal (1 / 4 : ℝ) := by
    have heq : MeasureTheory.volume centerSquareSolid = MeasureTheory.volume (Set.Icc a b) := by
      rw [hbox]; exact (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        isClosed_Icc.measurableSet.nullMeasurableSet
    rw [heq, Real.volume_Icc_pi, Fin.prod_univ_two]
    simp only [a, b]; rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hvol_pore : MeasureTheory.volume centerSquarePoreCell.pore =
      MeasureTheory.volume (MeasureTheory.unitCubeIcc 2) - MeasureTheory.volume centerSquareSolid :=
    MeasureTheory.measure_sdiff centerSquareSolid_subset_unitCube
      isClosed_centerSquareSolid.measurableSet.nullMeasurableSet
      (by rw [hvol_solid]; exact ENNReal.ofReal_ne_top)
  rw [PoreCell.porosity_def, MeasureTheory.measureReal_def, hvol_pore,
    MeasureTheory.volume_unitCubeIcc, hvol_solid,
    show (1 : ENNReal) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
    ← ENNReal.ofReal_sub 1 (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Non-vacuity witness: the centered-square 2D obstacle cell is an admissible pore cell. -/
theorem isAdmissiblePoreCell_centerSquarePoreCell :
    IsAdmissiblePoreCell centerSquarePoreCell := by
  rw [isAdmissiblePoreCell_iff]
  refine ⟨Set.sdiff_subset, centerSquareSolid_subset_unitCube, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · have hopen_eq : centerSquarePoreCell.pore ∩ interior (MeasureTheory.unitCubeIcc 2) =
        interior (MeasureTheory.unitCubeIcc 2) \ centerSquareSolid := by
      ext x; simp only [centerSquarePoreCell, Set.mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨interior_subset h1, h2⟩, h1⟩⟩
    rw [hopen_eq]; exact isOpen_interior.sdiff isClosed_centerSquareSolid
  · exact (MeasureTheory.measurableSet_unitCubeIcc 2).diff isClosed_centerSquareSolid.measurableSet
  · rw [porosity_centerSquarePoreCell]; norm_num
  · exact Set.disjoint_sdiff_left
  · exact Set.sdiff_union_of_subset centerSquareSolid_subset_unitCube
  · intro y _; dsimp [centerSquarePoreCell]; split_ifs <;> simp

end PoreGeometry

/-! ### 2. Fluid Parameters, Linear Constitutive Laws, and Phase Indicators -/

section FluidParameters

/-- Physical and constitutive parameters of the two-phase diffuse-interface model. -/
@[ext]
structure FluidProperties (d : ℕ) where
  /-- Bulk density $\rho_1$ of fluid phase 1 ($u = 1$). -/
  ρ₁ : ℝ
  /-- Bulk density $\rho_2$ of fluid phase 2 ($u = 0$). -/
  ρ₂ : ℝ
  /-- Dynamic viscosity $\mu_1$ of fluid phase 1 ($u = 1$). -/
  μ₁ : ℝ
  /-- Dynamic viscosity $\mu_2$ of fluid phase 2 ($u = 0$). -/
  μ₂ : ℝ
  /-- Interfacial surface tension $\gamma \ge 0$. -/
  γ : ℝ
  /-- Navier slip length $\lambda \ge 0$ on the fluid–solid boundary. -/
  slip : ℝ
  /-- Phase-field mobility / diffusivity parameter $\sigma > 0$. -/
  σ : ℝ
  /-- Diffuse-interface width $\xi > 0$. -/
  ξ : ℝ
  /-- Equilibrium contact angle $\theta_{\mathrm{eq}}$ measured through phase 1. -/
  thetaEq : ℝ
  /-- Gravitational acceleration vector $\mathbf{g} \in \mathbb{R}^d$. -/
  g : EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Physical positivity predicate on fluid parameters. -/
def FluidProperties.IsPositive (P : FluidProperties d) : Prop :=
  0 < P.ρ₁ ∧ 0 < P.ρ₂ ∧ 0 < P.μ₁ ∧ 0 < P.μ₂ ∧ 0 ≤ P.γ ∧ 0 ≤ P.slip ∧ 0 < P.σ ∧ 0 < P.ξ
theorem FluidProperties.isPositive_def (P : FluidProperties d) : P.IsPositive =
    (0 < P.ρ₁ ∧ 0 < P.ρ₂ ∧ 0 < P.μ₁ ∧ 0 < P.μ₂ ∧ 0 ≤ P.γ ∧ 0 ≤ P.slip ∧ 0 < P.σ ∧ 0 < P.ξ) := rfl
@[simp, grind =] theorem FluidProperties.isPositive_iff (P : FluidProperties d) : P.IsPositive ↔
    0 < P.ρ₁ ∧ 0 < P.ρ₂ ∧ 0 < P.μ₁ ∧ 0 < P.μ₂ ∧ 0 ≤ P.γ ∧ 0 ≤ P.slip ∧ 0 < P.σ ∧ 0 < P.ξ :=
  Iff.rfl

/-- Density ratio $R = \rho_1 / \rho_2$. -/
def FluidProperties.densityRatio (P : FluidProperties d) : ℝ := P.ρ₁ / P.ρ₂
theorem FluidProperties.densityRatio_def (P : FluidProperties d) :
    P.densityRatio = P.ρ₁ / P.ρ₂ := rfl

/-- Viscosity ratio $M = \mu_1 / \mu_2$. -/
def FluidProperties.viscosityRatio (P : FluidProperties d) : ℝ := P.μ₁ / P.μ₂
theorem FluidProperties.viscosityRatio_def (P : FluidProperties d) :
    P.viscosityRatio = P.μ₁ / P.μ₂ := rfl

section PositiveAccessors
variable {P : FluidProperties d}
theorem FluidProperties.IsPositive.ρ₁_pos (hP : P.IsPositive) : 0 < P.ρ₁ := hP.1
theorem FluidProperties.IsPositive.ρ₂_pos (hP : P.IsPositive) : 0 < P.ρ₂ := hP.2.1
theorem FluidProperties.IsPositive.μ₁_pos (hP : P.IsPositive) : 0 < P.μ₁ := hP.2.2.1
theorem FluidProperties.IsPositive.μ₂_pos (hP : P.IsPositive) : 0 < P.μ₂ := hP.2.2.2.1
theorem FluidProperties.IsPositive.γ_nonneg (hP : P.IsPositive) : 0 ≤ P.γ := hP.2.2.2.2.1
theorem FluidProperties.IsPositive.slip_nonneg (hP : P.IsPositive) : 0 ≤ P.slip := hP.2.2.2.2.2.1
theorem FluidProperties.IsPositive.σ_pos (hP : P.IsPositive) : 0 < P.σ := hP.2.2.2.2.2.2.1
theorem FluidProperties.IsPositive.ξ_pos (hP : P.IsPositive) : 0 < P.ξ := hP.2.2.2.2.2.2.2
theorem FluidProperties.IsPositive.densityRatio_pos (hP : P.IsPositive) : 0 < P.densityRatio :=
  div_pos hP.ρ₁_pos hP.ρ₂_pos
theorem FluidProperties.IsPositive.viscosityRatio_pos (hP : P.IsPositive) : 0 < P.viscosityRatio :=
  div_pos hP.μ₁_pos hP.μ₂_pos
end PositiveAccessors

/-- Linearly interpolated phase density $\rho(u) = \rho_1 u + \rho_2 (1 - u)$. -/
def phaseDensity (ρ₁ ρ₂ u : ℝ) : ℝ := ρ₁ * u + ρ₂ * (1 - u)
theorem phaseDensity_def (ρ₁ ρ₂ u : ℝ) : phaseDensity ρ₁ ρ₂ u = ρ₁ * u + ρ₂ * (1 - u) := rfl

/-- Linearly interpolated phase viscosity $\mu(u) = \mu_1 u + \mu_2 (1 - u)$. -/
def phaseViscosity (μ₁ μ₂ u : ℝ) : ℝ := μ₁ * u + μ₂ * (1 - u)
theorem phaseViscosity_def (μ₁ μ₂ u : ℝ) : phaseViscosity μ₁ μ₂ u = μ₁ * u + μ₂ * (1 - u) := rfl

/-- Dimensionless linear constitutive law $1 + u (\mathrm{ratio} - 1)$. -/
def dimlessLinearProp (ratio u : ℝ) : ℝ := 1 + u * (ratio - 1)
theorem dimlessLinearProp_def (ratio u : ℝ) :
    dimlessLinearProp ratio u = 1 + u * (ratio - 1) := rfl

/-- Factorization $\rho(u) = \rho_2 (1 + u (\rho_1 / \rho_2 - 1))$ when $\rho_2 \neq 0$. -/
theorem phaseDensity_eq_mul_dimlessLinearProp {ρ₁ ρ₂ : ℝ} (hρ₂ : ρ₂ ≠ 0) (u : ℝ) :
    phaseDensity ρ₁ ρ₂ u = ρ₂ * dimlessLinearProp (ρ₁ / ρ₂) u := by
  simp only [phaseDensity_def, dimlessLinearProp_def]; field_simp; ring

/-- Factorization $\mu(u) = \mu_2 (1 + u (\mu_1 / \mu_2 - 1))$ when $\mu_2 \neq 0$. -/
theorem phaseViscosity_eq_mul_dimlessLinearProp {μ₁ μ₂ : ℝ} (hμ₂ : μ₂ ≠ 0) (u : ℝ) :
    phaseViscosity μ₁ μ₂ u = μ₂ * dimlessLinearProp (μ₁ / μ₂) u := by
  simp only [phaseViscosity_def, dimlessLinearProp_def]; field_simp; ring

@[simp, grind =] theorem phaseDensity_zero (ρ₁ ρ₂ : ℝ) : phaseDensity ρ₁ ρ₂ 0 = ρ₂ := by
  simp [phaseDensity_def]
@[simp, grind =] theorem phaseDensity_one (ρ₁ ρ₂ : ℝ) : phaseDensity ρ₁ ρ₂ 1 = ρ₁ := by
  simp [phaseDensity_def]
@[simp, grind =] theorem phaseViscosity_zero (μ₁ μ₂ : ℝ) : phaseViscosity μ₁ μ₂ 0 = μ₂ := by
  simp [phaseViscosity_def]
@[simp, grind =] theorem phaseViscosity_one (μ₁ μ₂ : ℝ) : phaseViscosity μ₁ μ₂ 1 = μ₁ := by
  simp [phaseViscosity_def]
@[simp, grind =] theorem dimlessLinearProp_zero (ratio : ℝ) : dimlessLinearProp ratio 0 = 1 := by
  simp [dimlessLinearProp_def]
@[simp, grind =] theorem dimlessLinearProp_one (ratio : ℝ) :
    dimlessLinearProp ratio 1 = ratio := by simp [dimlessLinearProp_def]
@[simp] theorem dimlessLinearProp_one_left (u : ℝ) : dimlessLinearProp 1 u = 1 := by
  simp [dimlessLinearProp_def]

private lemma linearInterp_pos_of_mem_Icc {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Set.Icc 0 1) : 0 < a * u + b * (1 - u) := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simpa using hb
  · have h1 : 0 < a * u := mul_pos ha hu0
    have h2 : 0 ≤ b * (1 - u) := mul_nonneg hb.le (sub_nonneg.mpr hu.2)
    linarith

/-- Positive bulk densities imply strictly positive `phaseDensity` on `Set.Icc 0 1`. -/
theorem phaseDensity_pos_of_mem_Icc {ρ₁ ρ₂ u : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hu : u ∈ Set.Icc 0 1) : 0 < phaseDensity ρ₁ ρ₂ u :=
  linearInterp_pos_of_mem_Icc hρ₁ hρ₂ hu

/-- Positive bulk viscosities imply strictly positive `phaseViscosity` on `Set.Icc 0 1`. -/
theorem phaseViscosity_pos_of_mem_Icc {μ₁ μ₂ u : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hu : u ∈ Set.Icc 0 1) : 0 < phaseViscosity μ₁ μ₂ u :=
  linearInterp_pos_of_mem_Icc hμ₁ hμ₂ hu

/-- A positive property ratio implies strictly positive `dimlessLinearProp` on `Set.Icc 0 1`. -/
theorem dimlessLinearProp_pos_of_mem_Icc {ratio u : ℝ} (hr : 0 < ratio)
    (hu : u ∈ Set.Icc 0 1) : 0 < dimlessLinearProp ratio u := by
  rw [show dimlessLinearProp ratio u = ratio * u + 1 * (1 - u) by
    simp only [dimlessLinearProp_def]; ring]
  exact linearInterp_pos_of_mem_Icc hr zero_lt_one hu

private lemma hasDerivAt_linearInterp (a b u : ℝ) :
    HasDerivAt (fun t ↦ a * t + b * (1 - t)) (a - b) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a u :=
    ((hasDerivAt_id' u).const_mul a).congr_deriv (mul_one a)
  have h2 : HasDerivAt (fun t : ℝ ↦ b * (1 - t)) (-b) u :=
    (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).const_mul b).congr_deriv (by ring)
  exact (h1.fun_add h2).congr_deriv (by ring)

/-- Derivative of `phaseDensity ρ₁ ρ₂` at `u` is `ρ₁ - ρ₂`. -/
theorem hasDerivAt_phaseDensity (ρ₁ ρ₂ u : ℝ) : HasDerivAt (phaseDensity ρ₁ ρ₂) (ρ₁ - ρ₂) u :=
  hasDerivAt_linearInterp ρ₁ ρ₂ u
@[simp, grind =] theorem deriv_phaseDensity (ρ₁ ρ₂ u : ℝ) :
    deriv (phaseDensity ρ₁ ρ₂) u = ρ₁ - ρ₂ := (hasDerivAt_phaseDensity ρ₁ ρ₂ u).deriv

/-- Derivative of `phaseViscosity μ₁ μ₂` at `u` is `μ₁ - μ₂`. -/
theorem hasDerivAt_phaseViscosity (μ₁ μ₂ u : ℝ) : HasDerivAt (phaseViscosity μ₁ μ₂) (μ₁ - μ₂) u :=
  hasDerivAt_linearInterp μ₁ μ₂ u
@[simp, grind =] theorem deriv_phaseViscosity (μ₁ μ₂ u : ℝ) :
    deriv (phaseViscosity μ₁ μ₂) u = μ₁ - μ₂ := (hasDerivAt_phaseViscosity μ₁ μ₂ u).deriv

/-- Derivative of `dimlessLinearProp ratio` at `u` is `ratio - 1`. -/
theorem hasDerivAt_dimlessLinearProp (ratio u : ℝ) :
    HasDerivAt (dimlessLinearProp ratio) (ratio - 1) u :=
  (((hasDerivAt_id' u).mul_const (ratio - 1)).const_add (1 : ℝ)).congr_deriv (one_mul _)
@[simp, grind =] theorem deriv_dimlessLinearProp (ratio u : ℝ) :
    deriv (dimlessLinearProp ratio) u = ratio - 1 := (hasDerivAt_dimlessLinearProp ratio u).deriv

theorem contDiff_dimlessLinearProp (ratio : ℝ) : ContDiff ℝ ∞ (dimlessLinearProp ratio) := by
  rw [show dimlessLinearProp ratio = fun u ↦ 1 + u * (ratio - 1) from rfl]
  exact contDiff_const.add (contDiff_id.mul contDiff_const)

/-- Phase indicator $u^{(k)}$ indexed by `Fin 2`: `u` for phase 1 (`0`) and `1 - u` for phase 2
(`1`). -/
def phaseIndicator (k : Fin 2) (u : ℝ) : ℝ := if k = 0 then u else 1 - u
theorem phaseIndicator_def (k : Fin 2) (u : ℝ) :
    phaseIndicator k u = if k = 0 then u else 1 - u := rfl
@[simp, grind =] theorem phaseIndicator_zero (u : ℝ) : phaseIndicator 0 u = u := rfl
@[simp, grind =] theorem phaseIndicator_one (u : ℝ) : phaseIndicator 1 u = 1 - u := rfl
/-- The two phase indicators sum identically to `1`. -/
theorem phaseIndicator_add_eq_one (u : ℝ) : phaseIndicator 0 u + phaseIndicator 1 u = 1 := by simp
theorem phaseIndicator_nonneg_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 1) (k : Fin 2) :
    0 ≤ phaseIndicator k u := by
  fin_cases k
  · exact hu.1
  · exact sub_nonneg.mpr hu.2

/-- Non-vacuity witness for `FluidProperties.IsPositive` (`R = 10`, `M = 2`). -/
def benchmarkFluidProperties : FluidProperties 2 where
  ρ₁ := 10; ρ₂ := 1; μ₁ := 2; μ₂ := 1; γ := 1; slip := 1 / 100; σ := 1; ξ := 1 / 10
  thetaEq := 1; g := EuclideanSpace.single 1 (-1)
/-- `benchmarkFluidProperties` satisfies `FluidProperties.IsPositive`. -/
theorem isPositive_benchmarkFluidProperties : benchmarkFluidProperties.IsPositive := by
  rw [FluidProperties.isPositive_iff]; norm_num [benchmarkFluidProperties]
/-- Negative sharpness witness: zero viscosity violates `FluidProperties.IsPositive`. -/
theorem not_isPositive_zero_viscosity :
    ¬ ({ benchmarkFluidProperties with μ₂ := 0 } : FluidProperties 2).IsPositive := by
  rw [FluidProperties.isPositive_iff]; norm_num
end FluidParameters
/-! ### 3. Double-Well Potential and Interface Indicator -/
section DoubleWellPotential

/-- Double-well potential $P(u) = 8 u^2 (1 - u)^2$ with minima at $u = 0$ and $u = 1$. -/
def doubleWell (u : ℝ) : ℝ := 8 * u ^ 2 * (1 - u) ^ 2
theorem doubleWell_def (u : ℝ) : doubleWell u = 8 * u ^ 2 * (1 - u) ^ 2 := rfl

/-- First derivative $P'(u) = 16 u (1 - u) (1 - 2 u)$ of the double-well potential. -/
def doubleWellDeriv (u : ℝ) : ℝ := 16 * u * (1 - u) * (1 - 2 * u)
theorem doubleWellDeriv_def (u : ℝ) :
    doubleWellDeriv u = 16 * u * (1 - u) * (1 - 2 * u) := rfl

/-- Second derivative $P''(u) = 16 (1 - 6 u + 6 u^2)$ of the double-well potential. -/
def doubleWellSecondDeriv (u : ℝ) : ℝ := 16 * (1 - 6 * u + 6 * u ^ 2)
theorem doubleWellSecondDeriv_def (u : ℝ) :
    doubleWellSecondDeriv u = 16 * (1 - 6 * u + 6 * u ^ 2) := rfl

/-- Interface indicator $\delta(u) = 4 \xi^{-1} u (1 - u)$ for diffuse interface width $\xi > 0$.
-/
def interfaceIndicator (ξ u : ℝ) : ℝ := 4 * ξ⁻¹ * u * (1 - u)
theorem interfaceIndicator_def (ξ u : ℝ) :
    interfaceIndicator ξ u = 4 * ξ⁻¹ * u * (1 - u) := rfl

/-- Derivative formula `HasDerivAt doubleWell (doubleWellDeriv u) u`. -/
theorem hasDerivAt_doubleWell (u : ℝ) : HasDerivAt doubleWell (doubleWellDeriv u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 8 * t ^ 2) (16 * u) u :=
    ((hasDerivAt_pow 2 u).const_mul (8 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - u)) u :=
    (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_pow 2).congr_deriv (by ring)
  exact (h1.fun_mul h2).congr_deriv (by simp only [doubleWellDeriv_def]; ring)

@[simp, grind =] theorem deriv_doubleWell (u : ℝ) : deriv doubleWell u = doubleWellDeriv u :=
  (hasDerivAt_doubleWell u).deriv

/-- Second derivative formula `HasDerivAt doubleWellDeriv (doubleWellSecondDeriv u) u`. -/
theorem hasDerivAt_doubleWellDeriv (u : ℝ) :
    HasDerivAt doubleWellDeriv (doubleWellSecondDeriv u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 16 * t) 16 u :=
    ((hasDerivAt_id' u).const_mul (16 : ℝ)).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) u :=
    ((hasDerivAt_const u (1 : ℝ)).fun_sub
      (((hasDerivAt_id' u).const_mul (2 : ℝ)).congr_deriv (mul_one _))).congr_deriv (by ring)
  exact ((h1.fun_mul h2).fun_mul h3).congr_deriv (by simp only [doubleWellSecondDeriv_def]; ring)

@[simp, grind =] theorem deriv_doubleWellDeriv (u : ℝ) :
    deriv doubleWellDeriv u = doubleWellSecondDeriv u := (hasDerivAt_doubleWellDeriv u).deriv

theorem contDiff_doubleWell : ContDiff ℝ ∞ doubleWell := by
  rw [show doubleWell = fun u ↦ 8 * u ^ 2 * (1 - u) ^ 2 from rfl]
  exact (contDiff_const.mul (contDiff_id.pow 2)).mul ((contDiff_const.sub contDiff_id).pow 2)

theorem contDiff_doubleWellDeriv : ContDiff ℝ ∞ doubleWellDeriv := by
  rw [show doubleWellDeriv = fun u ↦ 16 * u * (1 - u) * (1 - 2 * u) from rfl]
  exact ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).mul
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem doubleWell_nonneg (u : ℝ) : 0 ≤ doubleWell u := by rw [doubleWell_def]; positivity
@[simp] theorem doubleWell_zero : doubleWell 0 = 0 := by simp [doubleWell_def]
@[simp] theorem doubleWell_one : doubleWell 1 = 0 := by simp [doubleWell_def]
theorem doubleWell_half : doubleWell (1 / 2) = 1 / 2 := by rw [doubleWell_def]; norm_num

@[simp, grind =] theorem doubleWell_eq_zero_iff {u : ℝ} : doubleWell u = 0 ↔ u = 0 ∨ u = 1 := by
  rw [doubleWell_def]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).imp (fun h1 ↦ by nlinarith) (fun h2 ↦ by nlinarith),
    by rintro (rfl | rfl) <;> norm_num⟩

@[simp] theorem doubleWellDeriv_zero : doubleWellDeriv 0 = 0 := by simp [doubleWellDeriv_def]
@[simp] theorem doubleWellDeriv_one : doubleWellDeriv 1 = 0 := by simp [doubleWellDeriv_def]
@[simp] theorem doubleWellDeriv_inv_two : doubleWellDeriv 2⁻¹ = 0 := by
  rw [doubleWellDeriv_def]; norm_num
theorem doubleWellDeriv_half : doubleWellDeriv (1 / 2) = 0 := by simp

@[simp, grind =] theorem doubleWellDeriv_eq_zero_iff {u : ℝ} :
    doubleWellDeriv u = 0 ↔ u = 0 ∨ u = 1 ∨ u = 1 / 2 := by
  rw [doubleWellDeriv_def]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl) <;> norm_num⟩
  rcases mul_eq_zero.mp h with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

@[simp] theorem doubleWellSecondDeriv_zero : doubleWellSecondDeriv 0 = 16 := by
  rw [doubleWellSecondDeriv_def]; norm_num
@[simp] theorem doubleWellSecondDeriv_one : doubleWellSecondDeriv 1 = 16 := by
  rw [doubleWellSecondDeriv_def]; norm_num
@[simp] theorem doubleWellSecondDeriv_inv_two : doubleWellSecondDeriv 2⁻¹ = -8 := by
  rw [doubleWellSecondDeriv_def]; norm_num
theorem doubleWellSecondDeriv_half : doubleWellSecondDeriv (1 / 2) = -8 := by simp

/-- Exact square-root identity $\sqrt{2 P(u)} = 4 u (1 - u)$ for $u \in [0, 1]$. -/
theorem sqrt_two_mul_doubleWell_eq {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    Real.sqrt (2 * doubleWell u) = 4 * u * (1 - u) := by
  have hsq : 2 * doubleWell u = (4 * u * (1 - u)) ^ 2 := by rw [doubleWell_def]; ring
  rw [hsq, Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hu.1) (sub_nonneg.mpr hu.2))]

/-- Contact-angle interface identity $\xi^{-1}\sqrt{2 P(u)} = \delta(u)$ for $u \in [0, 1]$. -/
theorem xi_inv_mul_sqrt_two_mul_doubleWell_eq {ξ u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    ξ⁻¹ * Real.sqrt (2 * doubleWell u) = interfaceIndicator ξ u := by
  rw [sqrt_two_mul_doubleWell_eq hu, interfaceIndicator_def]; ring

/-- Exact polynomial Taylor expansion of $P'(u_0 + \varepsilon u_1 + \varepsilon^2 r)$ in powers
of $\varepsilon$. -/
theorem doubleWellDeriv_taylor_poly (u₀ u₁ r ε : ℝ) :
    doubleWellDeriv (u₀ + ε * u₁ + ε ^ 2 * r) =
      doubleWellDeriv u₀ + ε * (u₁ * doubleWellSecondDeriv u₀) +
      ε ^ 2 * (r * doubleWellSecondDeriv u₀ + 48 * (2 * u₀ - 1) * (u₁ + ε * r) ^ 2 +
        32 * ε * (u₁ + ε * r) ^ 3) := by
  simp only [doubleWellDeriv_def, doubleWellSecondDeriv_def]; ring
end DoubleWellPotential
/-! ### 4. Stress, Capillary, and Boundary Differential Operators -/
section StressCapillaryAndBoundary
variable {d : ℕ}

/-- Compressible Newtonian deviatoric strain-rate tensor
$(A + A^\top) - \frac{2}{3}(\operatorname{tr} A) I$. -/
def newtonDeviatoricStress (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (A + Aᵀ) - ((2 / 3 : ℝ) * A.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem newtonDeviatoricStress_def (A : Matrix (Fin d) (Fin d) ℝ) :
    newtonDeviatoricStress A =
      (A + Aᵀ) - ((2 / 3 : ℝ) * A.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

@[simp] theorem newtonDeviatoricStress_apply (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    newtonDeviatoricStress A i j =
      A i j + A j i - (2 / 3 : ℝ) * A.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  simp [newtonDeviatoricStress]

/-- Compressible Newtonian viscous stress tensor
$\mu\,\mathrm{dev}(A) + \eta\,(\operatorname{tr} A)\,I$. -/
def newtonViscousStress (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  μ • newtonDeviatoricStress A + η • (A.trace • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem newtonViscousStress_def (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    newtonViscousStress μ η A =
      μ • newtonDeviatoricStress A + η • (A.trace • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

@[simp] theorem newtonViscousStress_apply (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    newtonViscousStress μ η A i j =
      μ * newtonDeviatoricStress A i j + η * (A.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
  simp [newtonViscousStress]

theorem newtonViscousStress_transpose (μ η : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (newtonViscousStress μ η A)ᵀ = newtonViscousStress μ η A := by
  ext i j
  simp only [Matrix.transpose_apply, newtonViscousStress_apply, newtonDeviatoricStress_apply,
    Matrix.one_apply, eq_comm]
  ring

/-- Coordinate expression of the compressible Newtonian viscous stress tensor
`newtonViscousStress μ 0 (gradMatrix v x)` in terms of `symmGrad` and `spatialDiv`. -/
theorem newtonViscousStress_gradMatrix_apply (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    newtonViscousStress μ 0 (gradMatrix v x) i j =
      μ * ((2 : ℝ) * symmGrad v x i j -
        (2 / 3 : ℝ) * (spatialDiv v x * (1 : Matrix (Fin d) (Fin d) ℝ) i j)) := by
  simp only [newtonViscousStress_apply, newtonDeviatoricStress_apply,
    trace_gradMatrix, symmGrad_apply, gradMatrix_apply,
    Matrix.one_apply, zero_mul, add_zero]
  ring

/-- Korteweg / capillary stress tensor $\nabla u \otimes \nabla u$ at `x`. -/
def capillaryTensor (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (spatialGrad u x) (spatialGrad u x)
theorem capillaryTensor_def (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    capillaryTensor u x =
      Matrix.vecMulVec (spatialGrad u x) (spatialGrad u x) := rfl
@[simp, grind =] theorem capillaryTensor_apply (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    capillaryTensor u x i j = spatialGrad u x i * spatialGrad u x j := rfl
theorem isSymm_capillaryTensor (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (capillaryTensor u x).IsSymm := by ext i j; simp [mul_comm]

private lemma diffAt_partialDeriv_coord {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ContDiffAt ℝ 2 v x) (a b : Fin d) :
    DifferentiableAt ℝ (partialDeriv b (fun y ↦ v y a)) x :=
  (ContDiffAt.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp x hv)
    (m := 1) (by norm_num) b).differentiableAt (by norm_num)

private lemma diffAt_symmGrad_entry {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ContDiffAt ℝ 2 v x) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ symmGrad v y i j) x := by
  rw [show (fun y ↦ symmGrad v y i j) = fun y ↦ (1 / 2 : ℝ) *
      (partialDeriv j (fun z ↦ v z i) y +
        partialDeriv i (fun z ↦ v z j) y) from
    funext fun y ↦ symmGrad_apply v y i j]
  exact ((diffAt_partialDeriv_coord hv i j).fun_add
    (diffAt_partialDeriv_coord hv j i)).const_mul (1 / 2 : ℝ)

private lemma diffAt_spatialDiv {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ContDiffAt ℝ 2 v x) :
    DifferentiableAt ℝ (spatialDiv v) x := by
  rw [show spatialDiv v =
      fun y ↦ ∑ k : Fin d, partialDeriv k (fun z ↦ v z k) y from rfl]
  exact DifferentiableAt.fun_sum fun k _ ↦ diffAt_partialDeriv_coord hv k k

private lemma diffAt_newtonViscousStress_one_entry
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ContDiffAt ℝ 2 v x) (i j : Fin d) :
    DifferentiableAt ℝ
      (fun y ↦ newtonViscousStress 1 0 (gradMatrix v y) i j) x := by
  have hfun : (fun y ↦ newtonViscousStress 1 0 (gradMatrix v y) i j) =
      fun y ↦ (2 : ℝ) * symmGrad v y i j -
        (2 / 3 : ℝ) * ((1 : Matrix (Fin d) (Fin d) ℝ) i j * spatialDiv v y) := by
    funext y; rw [newtonViscousStress_gradMatrix_apply]; ring
  rw [hfun]
  exact ((diffAt_symmGrad_entry hv i j).const_mul 2).fun_sub
    (((diffAt_spatialDiv hv).const_mul _).const_mul (2 / 3 : ℝ))

/-- Constant-viscosity divergence identity for `newtonViscousStress`. -/
theorem divMatrix_newtonViscousStress_const (μ : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ContDiffAt ℝ 2 v x) :
    divMatrix
        (fun y ↦ newtonViscousStress μ 0 (gradMatrix v y)) x =
      μ • (Δ v x + (1 / 3 : ℝ) • spatialGrad (spatialDiv v) x) := by
  have hcoord : ∀ i : Fin d, (2 : ℝ) * divMatrix (symmGrad v) x i =
      Δ v x i + spatialGrad (spatialDiv v) x i := fun i ↦ by
    simpa only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] using
      congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) (two_smul_divMatrix_symmGrad hv)
  ext i
  rw [divMatrix_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  have hterm : ∀ j : Fin d, partialDeriv j
        (fun y ↦ newtonViscousStress μ 0 (gradMatrix v y) i j) x =
      μ * ((2 : ℝ) * partialDeriv j (fun y ↦ symmGrad v y i j) x -
        ((2 / 3 : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) *
          partialDeriv j (spatialDiv v) x) := by
    intro j
    have hfun : (fun y ↦ newtonViscousStress μ 0 (gradMatrix v y) i j) =
        fun y ↦ μ • ((2 : ℝ) • symmGrad v y i j -
          ((2 / 3 : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) • spatialDiv v y) := by
      funext y; rw [newtonViscousStress_gradMatrix_apply]; simp only [smul_eq_mul]; ring
    have hd1 : DifferentiableAt ℝ (fun y ↦ (2 : ℝ) • symmGrad v y i j) x :=
      (diffAt_symmGrad_entry hv i j).const_mul 2
    have hd2 : DifferentiableAt ℝ (fun y ↦
        ((2 / 3 : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) • spatialDiv v y) x :=
      (diffAt_spatialDiv hv).const_mul _
    rw [hfun, partialDeriv_const_smul j μ (hd1.fun_sub hd2),
      partialDeriv_sub j hd1 hd2,
      partialDeriv_const_smul j (2 : ℝ) (diffAt_symmGrad_entry hv i j),
      partialDeriv_const_smul j ((2 / 3 : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
        (diffAt_spatialDiv hv)]
    simp only [smul_eq_mul]
  simp_rw [hterm, sub_eq_add_neg, mul_assoc, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hsum2 : ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
        partialDeriv j (spatialDiv v) x =
      spatialGrad (spatialDiv v) x i := by
    rw [spatialGrad_apply]
    refine (Finset.sum_eq_single i (fun j _ hj ↦ by simp [Matrix.one_apply_ne hj.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp)
  have hsum1 : ∑ j : Fin d, partialDeriv j (fun y ↦ symmGrad v y i j) x =
      divMatrix (symmGrad v) x i := rfl
  rw [hsum1, hsum2, hcoord i]; ring

/-- Product rule for the divergence of the variable-viscosity tensor
`newtonViscousStress (μ ·) 0 (gradMatrix v ·)`. -/
theorem divMatrix_newtonViscousStress {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hμ : DifferentiableAt ℝ μ x) (hv : ContDiffAt ℝ 2 v x) :
    divMatrix
        (fun y ↦ newtonViscousStress (μ y) 0 (gradMatrix v y)) x =
      (newtonViscousStress 1 0 (gradMatrix v x)).toEuclideanLin
          (spatialGrad μ x) +
        μ x • (Δ v x + (1 / 3 : ℝ) • spatialGrad (spatialDiv v) x) := by
  ext i; rw [divMatrix_apply, PiLp.add_apply]
  have hlin : ((newtonViscousStress 1 0
        (gradMatrix v x)).toEuclideanLin (spatialGrad μ x)) i =
      ∑ j : Fin d, partialDeriv j μ x *
        newtonViscousStress 1 0 (gradMatrix v x) i j := by
    change ((newtonViscousStress 1 0 (gradMatrix v x)).mulVec
      (spatialGrad μ x)) i = _
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [spatialGrad_apply, mul_comm]
  have hconst_i : (μ x • (Δ v x +
      (1 / 3 : ℝ) • spatialGrad (spatialDiv v) x)) i =
      ∑ j : Fin d, μ x * partialDeriv j
        (fun y ↦ newtonViscousStress 1 0 (gradMatrix v y) i j) x := by
    have hconst1 := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i)
      (divMatrix_newtonViscousStress_const (1 : ℝ) hv)
    simp only [PiLp.smul_apply, smul_eq_mul, one_mul, divMatrix_apply] at hconst1 ⊢
    rw [← hconst1, Finset.mul_sum]
  rw [hlin, hconst_i, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ newtonViscousStress (μ y) 0 (gradMatrix v y) i j) =
      fun y ↦ μ y * newtonViscousStress 1 0 (gradMatrix v y) i j := by
    funext y; simp
  rw [hfun,
    partialDeriv_fun_mul j hμ (diffAt_newtonViscousStress_one_entry hv i j)]

/-- Divergence of the Korteweg / capillary stress tensor `∇u ⊗ ∇u` for a `C²` scalar field `u`. -/
theorem divMatrix_capillaryTensor {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    divMatrix (capillaryTensor u) x =
      Δ u x • spatialGrad u x +
        (1 / 2 : ℝ) • spatialGrad (fun y ↦ ‖spatialGrad u y‖ ^ 2) x := by
  have hdu : ∀ k : Fin d, DifferentiableAt ℝ (partialDeriv k u) x := fun k ↦
    (ContDiffAt.partialDeriv hu (m := 1) (by norm_num) k).differentiableAt (by norm_num)
  have hnorm_eq : (fun y ↦ ‖spatialGrad u y‖ ^ 2) =
      fun y ↦ ∑ j : Fin d, partialDeriv j u y * partialDeriv j u y := by
    funext y; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, spatialGrad_apply, sq]
  ext i
  rw [divMatrix_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, spatialGrad_apply, spatialGrad_apply,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hu, Finset.sum_mul, hnorm_eq,
    partialDeriv_sum Finset.univ i (fun j _ ↦ (hdu j).fun_mul (hdu j)),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ capillaryTensor u y i j) =
      fun y ↦ partialDeriv i u y * partialDeriv j u y := by
    funext y; simp [capillaryTensor_apply, spatialGrad_apply]
  rw [hfun, partialDeriv_fun_mul j (hdu i) (hdu j),
    partialDeriv_fun_mul i (hdu j) (hdu j), partialDeriv_comm hu j i]
  ring

/-- Tangential projection `v - ⟪v, n⟫_ℝ • n` of a vector `v` relative to unit normal `n`. -/
def tangentialVel (n v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := v - ⟪v, n⟫_ℝ • n
theorem tangentialVel_def (n v : EuclideanSpace ℝ (Fin d)) :
    tangentialVel n v = v - ⟪v, n⟫_ℝ • n := rfl
@[simp] theorem tangentialVel_zero_right (n : EuclideanSpace ℝ (Fin d)) :
    tangentialVel n 0 = 0 := by simp [tangentialVel_def]
theorem tangentialVel_add (n u v : EuclideanSpace ℝ (Fin d)) :
    tangentialVel n (u + v) = tangentialVel n u + tangentialVel n v := by
  simp only [tangentialVel_def, inner_add_left, add_smul]; abel
theorem tangentialVel_sub (n u v : EuclideanSpace ℝ (Fin d)) :
    tangentialVel n (u - v) = tangentialVel n u - tangentialVel n v := by
  simp only [tangentialVel_def, inner_sub_left, sub_smul]; abel
theorem tangentialVel_smul (n : EuclideanSpace ℝ (Fin d)) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    tangentialVel n (c • v) = c • tangentialVel n v := by
  simp only [tangentialVel_def, real_inner_smul_left, smul_sub, smul_smul]

/-- Continuous linear operator implementing `tangentialVel n`. -/
def tangentialVelCLM (n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := tangentialVel n, map_add' := tangentialVel_add n, map_smul' := tangentialVel_smul n }
@[simp] theorem tangentialVelCLM_apply (n v : EuclideanSpace ℝ (Fin d)) :
    tangentialVelCLM n v = tangentialVel n v := rfl
/-- When `‖n‖ = 1`, `tangentialVel n v` is orthogonal to `n`. -/
theorem inner_tangentialVel_eq_zero {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) : ⟪tangentialVel n v, n⟫_ℝ = 0 := by
  rw [tangentialVel_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; ring
theorem tangentialVel_idem {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) : tangentialVel n (tangentialVel n v) = tangentialVel n v := by
  rw [tangentialVel_def, inner_tangentialVel_eq_zero hn v, zero_smul, sub_zero]

/-- Vector-valued directional normal derivative `∂_n v (x) = fderiv ℝ v x n`. -/
def normalDerivVec (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := fderiv ℝ v x n
theorem normalDerivVec_def (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n x : EuclideanSpace ℝ (Fin d)) : normalDerivVec v n x = fderiv ℝ v x n := rfl
@[simp] theorem normalDerivVec_const (c n x : EuclideanSpace ℝ (Fin d)) :
    normalDerivVec (fun _ ↦ c) n x = 0 := by simp [normalDerivVec_def]
theorem normalDerivVec_apply {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {n x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    normalDerivVec v n x i = TauCeti.Manifold.normalDeriv (fun _ ↦ n) (fun y ↦ v y i) x := by
  have hproj : HasFDerivAt (fun y ↦ v y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ v x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hv.hasFDerivAt
  rw [normalDerivVec_def, TauCeti.Manifold.normalDeriv_def, hproj.fderiv]; rfl

/-- Normal derivative of the tangential velocity projection `∂_n (v_t)(x)` for fixed normal `n`. -/
def tangentialNormalDeriv (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (fun y ↦ tangentialVel n (v y)) x n
theorem tangentialNormalDeriv_def (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n x : EuclideanSpace ℝ (Fin d)) :
    tangentialNormalDeriv v n x = fderiv ℝ (fun y ↦ tangentialVel n (v y)) x n := rfl
@[simp] theorem tangentialNormalDeriv_const (c n x : EuclideanSpace ℝ (Fin d)) :
    tangentialNormalDeriv (fun _ ↦ c) n x = 0 := by simp [tangentialNormalDeriv_def]
/-- For differentiable `v`, `tangentialNormalDeriv v n x = tangentialVel n (normalDerivVec v n x)`.
-/
theorem tangentialNormalDeriv_eq_tangentialVel_normalDerivVec
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {n x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) :
    tangentialNormalDeriv v n x = tangentialVel n (normalDerivVec v n x) := by
  have hcomp : HasFDerivAt (fun y ↦ tangentialVel n (v y))
      ((tangentialVelCLM n).comp (fderiv ℝ v x)) x :=
    (tangentialVelCLM n).hasFDerivAt.comp x hv.hasFDerivAt
  rw [tangentialNormalDeriv_def, normalDerivVec_def, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, tangentialVelCLM_apply]
/-- For differentiable `v` and `‖n‖ = 1`, `tangentialNormalDeriv v n x` is orthogonal to `n`. -/
theorem inner_tangentialNormalDeriv_eq_zero
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {n x : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hv : DifferentiableAt ℝ v x) :
    ⟪tangentialNormalDeriv v n x, n⟫_ℝ = 0 := by
  rw [tangentialNormalDeriv_eq_tangentialVel_normalDerivVec hv, inner_tangentialVel_eq_zero hn]
end StressCapillaryAndBoundary
end Papers.arxiv_2306_17644
