module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Litvinenko, Dmitry Logashenko,
   Raul Tempone, Ekaterina Vasilyeva, Gabriel Wittum, "Uncertainty quantification in coastal
   aquifers using the multilevel Monte Carlo method", arXiv:2302.07804 (v1),
   https://arxiv.org/abs/2302.07804v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FracturedDarcy
public import Mathlib.Analysis.Convex.Integral

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Henry Saltwater Intrusion Problem, Constitutive Laws, and Domain

Formalization of Sections 2.1 and 2.2 of Litvinenko, Logashenko, Tempone, Vasilyeva, and Wittum,
"Uncertainty quantification in coastal aquifers using the multilevel Monte Carlo method"
(`arXiv:2302.07804v1`):

1. **Physical parameters**: `HenryParams`, the positivity predicate `IsPhysicalHenryParams`, and
   the benchmark parameter set `standardHenryParams` from Table 1 and Section 2.1.
2. **Two-dimensional rectangular aquifer domain**: $\mathcal{D} = [0, 2] \times [-1, 0]$
   (`henryDomain2D`), its interior (`henryInterior2D`), its Lebesgue area `volume.real = 2`,
   and its four boundary segments (`henryLeftBoundary`, `henryRightBoundary`,
   `henryBottomBoundary`, `henryTopBoundary`).
3. **Constitutive laws and Kozeny--Carman relation**: gravity vector (`henryGravity2D`,
   `henryGravity`), linear brine equation of state (`henryDensity`), isotropic molecular diffusion
   and permeability tensors (`henryDiffusionTensor`, `henryIsoPermTensor`), Kozeny--Carman
   permeability (`kozenyCarmanKappa`, `henryKozenyCarman`), strict convexity
   `strictConvexOn_kozenyCarmanPerm` on $(0, 1)$, and the strict Jensen inequality
   `henryKozenyCarman_integral_lt` for non-constant random porosity fields.
4. **Henry PDE problem, monitoring points, and analytical witnesses**: variable-density Darcy
   velocity (`henryDarcyVelocity`), initial and boundary conditions (`HasHenryBoundaryConditions`),
   time-dependent and steady-state solution structures (`HenrySolution`, `SteadyHenryFlow`),
   the 12 spatial observation wells (`henryMonitoringPoints`), and explicit analytical witnesses
   (`standardHenryHydrostatic_witness`, `standardHenryInflow_witness`, `henryTimeDep_witness`).

## Main declarations

- `Papers.arxiv_2302_07804.HenryParams`,
  `Papers.arxiv_2302_07804.IsPhysicalHenryParams`,
  `Papers.arxiv_2302_07804.standardHenryParams`,
  `Papers.arxiv_2302_07804.isPhysicalHenryParams_standardHenryParams`.
- `Papers.arxiv_2302_07804.henryMinCorner`, `Papers.arxiv_2302_07804.henryMaxCorner`,
  `Papers.arxiv_2302_07804.henryDomain2D`, `Papers.arxiv_2302_07804.henryInterior2D`,
  `Papers.arxiv_2302_07804.volume_real_henryDomain2D`,
  `Papers.arxiv_2302_07804.henryLeftBoundary`, `Papers.arxiv_2302_07804.henryRightBoundary`,
  `Papers.arxiv_2302_07804.henryBottomBoundary`, `Papers.arxiv_2302_07804.henryTopBoundary`.
- `Papers.arxiv_2302_07804.henryGravity2D`, `Papers.arxiv_2302_07804.henryGravity`,
  `Papers.arxiv_2302_07804.henryDensity`, `Papers.arxiv_2302_07804.henryDiffusionTensor`,
  `Papers.arxiv_2302_07804.henryIsoPermTensor`, `Papers.arxiv_2302_07804.kozenyCarmanKappa`,
  `Papers.arxiv_2302_07804.henryKozenyCarman`,
  `Papers.arxiv_2302_07804.strictConvexOn_kozenyCarmanPerm`,
  `Papers.arxiv_2302_07804.henryKozenyCarman_integral_lt`.
- `Papers.arxiv_2302_07804.henryDarcyVelocity`,
  `Papers.arxiv_2302_07804.HasHenryBoundaryConditions`,
  `Papers.arxiv_2302_07804.HenrySolution`, `Papers.arxiv_2302_07804.SteadyHenryFlow`,
  `Papers.arxiv_2302_07804.henryMonitoringPoints`,
  `Papers.arxiv_2302_07804.standardHenryHydrostatic_witness`,
  `Papers.arxiv_2302_07804.standardHenryInflow_witness`,
  `Papers.arxiv_2302_07804.henryTimeDep_witness`.

## Source correspondence

- `Henry_problem_under_uncertainty.tex` (`arXiv:2302.07804v1`):
  - Section 2.1, Table 1, and Eqs. `e_cont_eq`--`eq:12points`:
    `HenryParams`, `standardHenryParams`, `henryDomain2D`, `henryInterior2D`,
    `henryLeftBoundary`--`henryTopBoundary`, `henryGravity2D`, `henryGravity`, `henryDensity`,
    `henryDiffusionTensor`, `henryIsoPermTensor`, `henryDarcyVelocity`,
    `HasHenryBoundaryConditions`, `HenrySolution`, `SteadyHenryFlow`, `henryMonitoringPoints`.
  - Section 2.2, Eqs. `e_perm_of_poro`--`e_perm_Kozeny_Carman`:
    `kozenyCarmanKappa`, `henryKozenyCarman`, `strictConvexOn_kozenyCarmanPerm`,
    `henryKozenyCarman_integral_lt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_07804

open Filter InnerProductSpace Matrix MeasureTheory PaperLib.Analysis.PDE Set TopologicalSpace
open scoped Matrix RealInnerProductSpace Topology

/-! ### Physical Parameters of the Henry Problem -/

section Parameters

/-- Physical parameters of the variable-density Henry saltwater intrusion problem
(Table 1 and Section 2.1 of `arXiv:2302.07804v1`). -/
@[ext]
structure HenryParams where
  /-- Density of pure fresh water $\rho_0$ ($\mathrm{kg}\cdot\mathrm{m}^{-3}$). -/
  rho0 : ℝ
  /-- Density of saline brine $\rho_1$ ($\mathrm{kg}\cdot\mathrm{m}^{-3}$). -/
  rho1 : ℝ
  /-- Gravitational acceleration $g$ ($\mathrm{m}\cdot\mathrm{s}^{-2}$). -/
  gravity : ℝ
  /-- Dynamic viscosity $\mu$ ($\mathrm{kg}\cdot\mathrm{m}^{-1}\cdot\mathrm{s}^{-1}$). -/
  viscosity : ℝ
  /-- Molecular diffusion coefficient $D$ ($\mathrm{m}^2\cdot\mathrm{s}^{-1}$). -/
  diffCoeff : ℝ
  /-- Reference porosity $\mathbb{E}[\phi] \in (0, 1)$. -/
  refPorosity : ℝ
  /-- Reference scalar permeability $K$ ($\mathrm{m}^2$). -/
  refPerm : ℝ
  /-- Prescribed freshwater mass inflow flux $\hat{q}_{\mathrm{in}}$ on $x = 0$. -/
  inflowFlux : ℝ

/-- Physical admissibility conditions on `HenryParams`: positive densities with
`rho0 < rho1`, positive gravity, viscosity, diffusivity, permeability, and reference porosity
strictly inside `(0, 1)`. -/
def IsPhysicalHenryParams (p : HenryParams) : Prop :=
  0 < p.rho0 ∧ p.rho0 < p.rho1 ∧ 0 < p.gravity ∧ 0 < p.viscosity ∧ 0 < p.diffCoeff ∧
    0 < p.refPorosity ∧ p.refPorosity < 1 ∧ 0 < p.refPerm

theorem isPhysicalHenryParams_def (p : HenryParams) :
    IsPhysicalHenryParams p ↔
      0 < p.rho0 ∧ p.rho0 < p.rho1 ∧ 0 < p.gravity ∧ 0 < p.viscosity ∧ 0 < p.diffCoeff ∧
        0 < p.refPorosity ∧ p.refPorosity < 1 ∧ 0 < p.refPerm :=
  Iff.rfl

@[simp, grind =]
theorem isPhysicalHenryParams_iff (p : HenryParams) :
    IsPhysicalHenryParams p ↔
      0 < p.rho0 ∧ p.rho0 < p.rho1 ∧ 0 < p.gravity ∧ 0 < p.viscosity ∧ 0 < p.diffCoeff ∧
        0 < p.refPorosity ∧ p.refPorosity < 1 ∧ 0 < p.refPerm :=
  Iff.rfl

/-- Brine density is strictly positive for physical Henry parameters. -/
theorem IsPhysicalHenryParams.rho1_pos {p : HenryParams} (hp : IsPhysicalHenryParams p) :
    0 < p.rho1 :=
  lt_trans hp.1 hp.2.1

/-- Classical Henry benchmark parameters from Table 1 and Section 2.1 of `arXiv:2302.07804v1`:
$\rho_0 = 1000$, $\rho_1 = 1024.99$, $g = 9.8$, $\mu = 10^{-3}$,
$D = 18.8571 \cdot 10^{-6}$, $\mathbb{E}[\phi] = 0.35$, $K = 1.020408 \cdot 10^{-9}$,
and $\hat{q}_{\mathrm{in}} = 6.6 \cdot 10^{-2}$. -/
def standardHenryParams : HenryParams where
  rho0 := 1000
  rho1 := 1024.99
  gravity := 9.8
  viscosity := 1e-3
  diffCoeff := 18.8571e-6
  refPorosity := 0.35
  refPerm := 1.020408e-9
  inflowFlux := 6.6e-2

theorem standardHenryParams_def :
    standardHenryParams =
      ⟨1000, 1024.99, 9.8, 1e-3, 18.8571e-6, 0.35, 1.020408e-9, 6.6e-2⟩ :=
  rfl

/-- The standard Table 1 Henry parameter set satisfies `IsPhysicalHenryParams`. -/
theorem isPhysicalHenryParams_standardHenryParams :
    IsPhysicalHenryParams standardHenryParams := by
  rw [isPhysicalHenryParams_def, standardHenryParams_def]
  norm_num

end Parameters

/-! ### Two-Dimensional Rectangular Aquifer Domain -/

section Domain

/-- Lower-left corner `(0, -1)` of the 2D Henry rectangular aquifer `[0, 2] × [-1, 0]`. -/
def henryMinCorner : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -1]

/-- Upper-right corner `(2, 0)` of the 2D Henry rectangular aquifer `[0, 2] × [-1, 0]`. -/
def henryMaxCorner : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]

theorem henryMinCorner_def :
    henryMinCorner = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -1] := rfl

theorem henryMaxCorner_def :
    henryMaxCorner = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0] := rfl

@[simp, grind =]
theorem henryMinCorner_zero : henryMinCorner 0 = 0 := by simp [henryMinCorner_def]

@[simp, grind =]
theorem henryMinCorner_one : henryMinCorner 1 = -1 := by simp [henryMinCorner_def]

@[simp, grind =]
theorem henryMaxCorner_zero : henryMaxCorner 0 = 2 := by simp [henryMaxCorner_def]

@[simp, grind =]
theorem henryMaxCorner_one : henryMaxCorner 1 = 0 := by simp [henryMaxCorner_def]

/-- Closed two-dimensional rectangular Henry aquifer domain $\mathcal{D} = [0, 2] \times [-1, 0]$.
-/
def henryDomain2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  euclideanBox henryMinCorner henryMaxCorner

theorem henryDomain2D_def :
    henryDomain2D = euclideanBox henryMinCorner henryMaxCorner := rfl

/-- Open interior $(0, 2) \times (-1, 0)$ of the two-dimensional Henry aquifer domain. -/
def henryInterior2D : Set (EuclideanSpace ℝ (Fin 2)) := interior henryDomain2D

theorem henryInterior2D_def : henryInterior2D = interior henryDomain2D := rfl

@[simp, grind =]
theorem mem_henryDomain2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ henryDomain2D ↔ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 0 := by
  rw [henryDomain2D_def, mem_euclideanBox_iff, Fin.forall_fin_two]
  simp only [henryMinCorner_zero, henryMaxCorner_zero, henryMinCorner_one, henryMaxCorner_one]
  tauto

@[simp, grind =]
theorem mem_henryInterior2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ henryInterior2D ↔ 0 < x 0 ∧ x 0 < 2 ∧ -1 < x 1 ∧ x 1 < 0 := by
  rw [henryInterior2D_def, henryDomain2D_def, interior_euclideanBox,
    Set.mem_ofPred_eq, Fin.forall_fin_two]
  simp only [henryMinCorner_zero, henryMaxCorner_zero, henryMinCorner_one, henryMaxCorner_one]
  tauto

theorem henryInterior2D_subset_henryDomain2D : henryInterior2D ⊆ henryDomain2D :=
  interior_subset

theorem isOpen_henryInterior2D : IsOpen henryInterior2D := isOpen_interior

theorem isClosed_henryDomain2D : IsClosed henryDomain2D :=
  isClosed_euclideanBox henryMinCorner henryMaxCorner

theorem isCompact_henryDomain2D : IsCompact henryDomain2D :=
  isCompact_euclideanBox henryMinCorner henryMaxCorner

theorem measurableSet_henryDomain2D : MeasurableSet henryDomain2D :=
  isClosed_henryDomain2D.measurableSet

theorem closure_henryInterior2D : closure henryInterior2D = henryDomain2D := by
  rw [henryInterior2D_def, henryDomain2D_def]
  refine closure_interior_euclideanBox fun i ↦ ?_
  fin_cases i <;> simp

/-- Two-dimensional Lebesgue area of $\mathcal{D} = [0, 2] \times [-1, 0]$ equals $2$. -/
theorem volume_real_henryDomain2D : MeasureTheory.volume.real henryDomain2D = 2 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  have hpre : henryDomain2D = e ⁻¹' Set.Icc (e henryMinCorner) (e henryMaxCorner) := by
    ext x
    simp only [mem_henryDomain2D_iff, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two]
    have hmin0 : e henryMinCorner 0 = 0 := henryMinCorner_zero
    have hmin1 : e henryMinCorner 1 = -1 := henryMinCorner_one
    have hmax0 : e henryMaxCorner 0 = 2 := henryMaxCorner_zero
    have hmax1 : e henryMaxCorner 1 = 0 := henryMaxCorner_one
    rw [hmin0, hmin1, hmax0, hmax1]
    tauto
  have hvol : volume henryDomain2D = volume (Set.Icc (e henryMinCorner) (e henryMaxCorner)) := by
    rw [hpre]
    exact (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      isClosed_Icc.measurableSet.nullMeasurableSet
  rw [measureReal_def, hvol, Real.volume_Icc_pi, Fin.prod_univ_two]
  have h0 : e henryMaxCorner 0 - e henryMinCorner 0 = 2 := by
    rw [show e henryMaxCorner 0 = henryMaxCorner 0 from rfl,
      show e henryMinCorner 0 = henryMinCorner 0 from rfl,
      henryMaxCorner_zero, henryMinCorner_zero]
    norm_num
  have h1 : e henryMaxCorner 1 - e henryMinCorner 1 = 1 := by
    rw [show e henryMaxCorner 1 = henryMaxCorner 1 from rfl,
      show e henryMinCorner 1 = henryMinCorner 1 from rfl,
      henryMaxCorner_one, henryMinCorner_one]
    norm_num
  rw [h0, h1]
  norm_num

/-- Left freshwater inflow boundary $\{0\} \times [-1, 0]$ of `henryDomain2D`. -/
def henryLeftBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ henryDomain2D | x 0 = 0}

/-- Right seawater Dirichlet boundary $\{2\} \times [-1, 0]$ of `henryDomain2D`. -/
def henryRightBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ henryDomain2D | x 0 = 2}

/-- Bottom impermeable boundary $[0, 2] \times \{-1\}$ of `henryDomain2D`. -/
def henryBottomBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ henryDomain2D | x 1 = -1}

/-- Top impermeable boundary $[0, 2] \times \{0\}$ of `henryDomain2D`. -/
def henryTopBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ henryDomain2D | x 1 = 0}

theorem henryLeftBoundary_def :
    henryLeftBoundary = {x ∈ henryDomain2D | x 0 = 0} := rfl

theorem henryRightBoundary_def :
    henryRightBoundary = {x ∈ henryDomain2D | x 0 = 2} := rfl

theorem henryBottomBoundary_def :
    henryBottomBoundary = {x ∈ henryDomain2D | x 1 = -1} := rfl

theorem henryTopBoundary_def :
    henryTopBoundary = {x ∈ henryDomain2D | x 1 = 0} := rfl

@[simp, grind =]
theorem mem_henryLeftBoundary_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ henryLeftBoundary ↔ x 0 = 0 ∧ -1 ≤ x 1 ∧ x 1 ≤ 0 := by
  rw [henryLeftBoundary_def, Set.mem_ofPred_eq, mem_henryDomain2D_iff]
  constructor
  · rintro ⟨⟨_, _, h1, h2⟩, h0⟩; exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨by linarith, by linarith, h1, h2⟩, h0⟩

@[simp, grind =]
theorem mem_henryRightBoundary_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ henryRightBoundary ↔ x 0 = 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 0 := by
  rw [henryRightBoundary_def, Set.mem_ofPred_eq, mem_henryDomain2D_iff]
  constructor
  · rintro ⟨⟨_, _, h1, h2⟩, h0⟩; exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨by linarith, by linarith, h1, h2⟩, h0⟩

@[simp, grind =]
theorem mem_henryBottomBoundary_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ henryBottomBoundary ↔ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ x 1 = -1 := by
  rw [henryBottomBoundary_def, Set.mem_ofPred_eq, mem_henryDomain2D_iff]
  constructor
  · rintro ⟨⟨h0, h2, _, _⟩, h1⟩; exact ⟨h0, h2, h1⟩
  · rintro ⟨h0, h2, h1⟩; exact ⟨⟨h0, h2, by linarith, by linarith⟩, h1⟩

@[simp, grind =]
theorem mem_henryTopBoundary_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ henryTopBoundary ↔ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ x 1 = 0 := by
  rw [henryTopBoundary_def, Set.mem_ofPred_eq, mem_henryDomain2D_iff]
  constructor
  · rintro ⟨⟨h0, h2, _, _⟩, h1⟩; exact ⟨h0, h2, h1⟩
  · rintro ⟨h0, h2, h1⟩; exact ⟨⟨h0, h2, by linarith, by linarith⟩, h1⟩

theorem henryLeftBoundary_subset_domain : henryLeftBoundary ⊆ henryDomain2D :=
  sep_subset _ _

theorem henryRightBoundary_subset_domain : henryRightBoundary ⊆ henryDomain2D :=
  sep_subset _ _

theorem henryBottomBoundary_subset_domain : henryBottomBoundary ⊆ henryDomain2D :=
  sep_subset _ _

theorem henryTopBoundary_subset_domain : henryTopBoundary ⊆ henryDomain2D :=
  sep_subset _ _

end Domain

/-! ### Constitutive Equations, Tensor Fields, and Kozeny--Carman Law -/

section Constitutive

/-- Two-dimensional downward gravitational acceleration vector `(0, -g)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def henryGravity2D (g : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-g) • EuclideanSpace.single (1 : Fin 2) 1

theorem henryGravity2D_def (g : ℝ) :
    henryGravity2D g = (-g) • EuclideanSpace.single (1 : Fin 2) 1 := rfl

@[simp, grind =]
theorem henryGravity2D_apply (g : ℝ) (i : Fin 2) :
    henryGravity2D g i = if i = 1 then -g else 0 := by
  rw [henryGravity2D_def, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  fin_cases i <;> simp

/-- Downward gravitational acceleration vector `(0, ..., 0, -g)` on `EuclideanSpace ℝ (Fin d)`
for positive spatial dimension `0 < d`. -/
def henryGravity {d : ℕ} (hd : 0 < d) (g : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (-g) • EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ 1

theorem henryGravity_def {d : ℕ} (hd : 0 < d) (g : ℝ) :
    henryGravity hd g = (-g) • EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ 1 := rfl

@[simp, grind =]
theorem henryGravity_apply {d : ℕ} (hd : 0 < d) (g : ℝ) (i : Fin d) :
    henryGravity hd g i = if (i : ℕ) = d - 1 then -g else 0 := by
  rw [henryGravity_def, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  have hfin : i = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ↔ (i : ℕ) = d - 1 := Fin.ext_iff
  by_cases hi : (i : ℕ) = d - 1
  · simp [hfin.mpr hi]
  · simp [mt hfin.mp hi, hi]

theorem henryGravity_two (g : ℝ) :
    henryGravity (by norm_num : 0 < 2) g = henryGravity2D g := rfl

/-- Linear brine density equation of state $\rho(c) = \rho_0 + (\rho_1 - \rho_0) c$
reusing `TauCeti.PDE.linearBrineDensity`. -/
def henryDensity (p : HenryParams) (c : ℝ) : ℝ :=
  TauCeti.PDE.linearBrineDensity p.rho0 p.rho1 c

theorem henryDensity_def (p : HenryParams) (c : ℝ) :
    henryDensity p c = TauCeti.PDE.linearBrineDensity p.rho0 p.rho1 c := rfl

@[simp, grind =]
theorem henryDensity_apply (p : HenryParams) (c : ℝ) :
    henryDensity p c = p.rho0 + (p.rho1 - p.rho0) * c := rfl

theorem henryDensity_zero (p : HenryParams) : henryDensity p 0 = p.rho0 :=
  TauCeti.PDE.linearBrineDensity_zero p.rho0 p.rho1

theorem henryDensity_one (p : HenryParams) : henryDensity p 1 = p.rho1 :=
  TauCeti.PDE.linearBrineDensity_one p.rho0 p.rho1

theorem henryDensity_pos {p : HenryParams} (hp : IsPhysicalHenryParams p) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 < henryDensity p c :=
  TauCeti.PDE.linearBrineDensity_pos hp.1 hp.rho1_pos hc0 hc1

theorem henryDensity_strictMono {p : HenryParams} (hp : IsPhysicalHenryParams p) :
    StrictMono (henryDensity p) :=
  TauCeti.PDE.linearBrineDensity_strictMono hp.2.1

/-- Isotropic molecular diffusion tensor $\mathbf{D}(x) = \phi(x) D \mathbf{I}$
on `EuclideanSpace ℝ (Fin d)`. -/
def henryDiffusionTensor {d : ℕ} (poro : EuclideanSpace ℝ (Fin d) → ℝ) (D : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (poro x * D) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem henryDiffusionTensor_def {d : ℕ} (poro : EuclideanSpace ℝ (Fin d) → ℝ) (D : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    henryDiffusionTensor poro D x = (poro x * D) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

@[simp, grind =]
theorem henryDiffusionTensor_apply {d : ℕ} (poro : EuclideanSpace ℝ (Fin d) → ℝ) (D : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    henryDiffusionTensor poro D x i j = if i = j then poro x * D else 0 := by
  rw [henryDiffusionTensor_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

@[simp]
theorem henryDiffusionTensor_toEuclideanLin {d : ℕ} (poro : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    (henryDiffusionTensor poro D x).toEuclideanLin v = (poro x * D) • v := by
  rw [henryDiffusionTensor_def, map_smul, LinearMap.smul_apply,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp

/-- Isotropic permeability tensor $\mathbf{K}(x) = K(x) \mathbf{I}$
on `EuclideanSpace ℝ (Fin d)`. -/
def henryIsoPermTensor {d : ℕ} (perm : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  perm x • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem henryIsoPermTensor_def {d : ℕ} (perm : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    henryIsoPermTensor perm x = perm x • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

@[simp, grind =]
theorem henryIsoPermTensor_apply {d : ℕ} (perm : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    henryIsoPermTensor perm x i j = if i = j then perm x else 0 := by
  rw [henryIsoPermTensor_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

@[simp]
theorem henryIsoPermTensor_toEuclideanLin {d : ℕ} (perm : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    (henryIsoPermTensor perm x).toEuclideanLin v = perm x • v := by
  rw [henryIsoPermTensor_def, map_smul, LinearMap.smul_apply,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp

/-- Kozeny--Carman scaling constant $\kappa_{KC} = K_{\mathrm{ref}} (1 - \phi_{\mathrm{ref}}^2) /
\phi_{\mathrm{ref}}^3$ determined by $K(\phi_{\mathrm{ref}}) = K_{\mathrm{ref}}$. -/
def kozenyCarmanKappa (p : HenryParams) : ℝ :=
  p.refPerm * (1 - p.refPorosity ^ 2) / p.refPorosity ^ 3

theorem kozenyCarmanKappa_def (p : HenryParams) :
    kozenyCarmanKappa p = p.refPerm * (1 - p.refPorosity ^ 2) / p.refPorosity ^ 3 := rfl

theorem kozenyCarmanKappa_pos {p : HenryParams} (hp : IsPhysicalHenryParams p) :
    0 < kozenyCarmanKappa p := by
  rw [kozenyCarmanKappa_def]
  have h1 : 0 < 1 - p.refPorosity ^ 2 := by nlinarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1]
  exact div_pos (mul_pos hp.2.2.2.2.2.2.2 h1) (pow_pos hp.2.2.2.2.2.1 3)

/-- Kozeny--Carman porosity--permeability law
$K(\phi) = \kappa_{KC} \frac{\phi^3}{1 - \phi^2}$ reusing `TauCeti.PDE.kozenyCarmanPerm`. -/
def henryKozenyCarman (p : HenryParams) (φ : ℝ) : ℝ :=
  TauCeti.PDE.kozenyCarmanPerm (kozenyCarmanKappa p) φ

theorem henryKozenyCarman_def (p : HenryParams) (φ : ℝ) :
    henryKozenyCarman p φ = TauCeti.PDE.kozenyCarmanPerm (kozenyCarmanKappa p) φ := rfl

@[simp, grind =]
theorem henryKozenyCarman_apply (p : HenryParams) (φ : ℝ) :
    henryKozenyCarman p φ = kozenyCarmanKappa p * (φ ^ 3 / (1 - φ ^ 2)) := rfl

/-- Normalization identity $K(\phi_{\mathrm{ref}}) = K_{\mathrm{ref}}$ for physical parameters. -/
theorem henryKozenyCarman_refPorosity {p : HenryParams} (hp : IsPhysicalHenryParams p) :
    henryKozenyCarman p p.refPorosity = p.refPerm := by
  rw [henryKozenyCarman_apply, kozenyCarmanKappa_def]
  have h0 : p.refPorosity ≠ 0 := hp.2.2.2.2.2.1.ne'
  have h1 : 1 - p.refPorosity ^ 2 ≠ 0 := by nlinarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1]
  field_simp

theorem henryKozenyCarman_pos {p : HenryParams} (hp : IsPhysicalHenryParams p) {φ : ℝ}
    (h0 : 0 < φ) (h1 : φ < 1) : 0 < henryKozenyCarman p φ :=
  TauCeti.PDE.kozenyCarmanPerm_pos (kozenyCarmanKappa_pos hp) h0 h1

theorem henryKozenyCarman_strictMonoOn {p : HenryParams} (hp : IsPhysicalHenryParams p) :
    StrictMonoOn (henryKozenyCarman p) (Set.Ioo 0 1) :=
  TauCeti.PDE.kozenyCarmanPerm_strictMonoOn (kozenyCarmanKappa_pos hp)

private abbrev kcAux (φ : ℝ) : ℝ := -φ + (1 - φ)⁻¹ / 2 - (1 + φ)⁻¹ / 2

private abbrev kcAux' (φ : ℝ) : ℝ := -1 + ((1 - φ) ^ 2)⁻¹ / 2 + ((1 + φ) ^ 2)⁻¹ / 2

private abbrev kcAux'' (φ : ℝ) : ℝ := ((1 - φ) ^ 3)⁻¹ - ((1 + φ) ^ 3)⁻¹

private lemma kcAux_eq_div {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) :
    kcAux φ = φ ^ 3 / (1 - φ ^ 2) := by
  have hm : 1 - φ ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hp : 1 + φ ≠ 0 := by linarith
  have hsq : 1 - φ ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma hasDerivAt_kcAux {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) :
    HasDerivAt kcAux (kcAux' φ) φ := by
  have hm : 1 - φ ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hp : 1 + φ ≠ 0 := by linarith
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) φ :=
    (hasDerivAt_const φ (1 : ℝ)).fun_sub (hasDerivAt_id' φ)
  have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) (0 + 1) φ :=
    (hasDerivAt_const φ (1 : ℝ)).fun_add (hasDerivAt_id' φ)
  have hd1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) φ := (hasDerivAt_id' φ).neg
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x)⁻¹ / 2) (-(0 - 1) / (1 - φ) ^ 2 / 2) φ :=
    (hsub.inv hm).div_const (2 : ℝ)
  have hd3 : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹ / 2) (-(0 + 1) / (1 + φ) ^ 2 / 2) φ :=
    (hadd.inv hp).div_const (2 : ℝ)
  exact ((hd1.fun_add hd2).fun_sub hd3).congr_deriv (by ring)

private lemma hasDerivAt_kcAux' {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) :
    HasDerivAt kcAux' (kcAux'' φ) φ := by
  have hm : 1 - φ ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hp : 1 + φ ≠ 0 := by linarith
  have hm2 : (1 - φ) ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hp2 : (1 + φ) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) φ :=
    (hasDerivAt_const φ (1 : ℝ)).fun_sub (hasDerivAt_id' φ)
  have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) (0 + 1) φ :=
    (hasDerivAt_const φ (1 : ℝ)).fun_add (hasDerivAt_id' φ)
  have hpow1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - φ) ^ 1 * (0 - 1)) φ :=
    hsub.pow 2
  have hpow2 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + φ) ^ 1 * (0 + 1)) φ :=
    hadd.pow 2
  have hd1 := (hasDerivAt_const φ (-1 : ℝ)).fun_add ((hpow1.inv hm2).div_const (2 : ℝ))
  have hd2 := (hpow2.inv hp2).div_const (2 : ℝ)
  exact (hd1.fun_add hd2).congr_deriv (by field_simp; ring)

private lemma kcAux''_pos {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) : 0 < kcAux'' φ := by
  have hm_pos : 0 < 1 - φ := sub_pos.mpr h1
  have hmp_lt : 1 - φ < 1 + φ := by linarith
  have hpow_lt : (1 - φ) ^ 3 < (1 + φ) ^ 3 :=
    pow_lt_pow_left₀ hmp_lt hm_pos.le (by norm_num)
  have hinv_lt : ((1 + φ) ^ 3)⁻¹ < ((1 - φ) ^ 3)⁻¹ :=
    inv_strictAnti₀ (pow_pos hm_pos 3) hpow_lt
  exact sub_pos.mpr hinv_lt

/-- **Strict convexity of Kozeny--Carman permeability on `(0, 1)`**: for any `0 < κ`,
`TauCeti.PDE.kozenyCarmanPerm κ` is strictly convex on `Set.Ioo 0 1`. -/
theorem strictConvexOn_kozenyCarmanPerm {κ : ℝ} (hκ : 0 < κ) :
    StrictConvexOn ℝ (Set.Ioo 0 1) (TauCeti.PDE.kozenyCarmanPerm κ) := by
  have haux_cont : ContinuousOn kcAux (Set.Ioo 0 1) := fun x hx ↦
    (hasDerivAt_kcAux hx.1 hx.2).continuousAt.continuousWithinAt
  have haux_d2 : ∀ x ∈ interior (Set.Ioo 0 1), 0 < (deriv^[2] kcAux) x := by
    intro x hx
    rw [interior_Ioo] at hx
    have hev : deriv kcAux =ᶠ[𝓝 x] kcAux' := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hasDerivAt_kcAux hy.1 hy.2).deriv
    have hd2 : HasDerivAt (deriv kcAux) (kcAux'' x) x :=
      (hasDerivAt_kcAux' hx.1 hx.2).congr_of_eventuallyEq hev
    change 0 < deriv (deriv kcAux) x
    rw [hd2.deriv]
    exact kcAux''_pos hx.1 hx.2
  have haux_sc : StrictConvexOn ℝ (Set.Ioo 0 1) kcAux :=
    strictConvexOn_of_deriv2_pos (convex_Ioo 0 1) haux_cont haux_d2
  refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ Set.Ioo 0 1 :=
    (convex_Ioo 0 1) hx hy ha.le hb.le hab
  rw [TauCeti.PDE.kozenyCarmanPerm_def, TauCeti.PDE.kozenyCarmanPerm_def,
    TauCeti.PDE.kozenyCarmanPerm_def, ← kcAux_eq_div hx.1 hx.2, ← kcAux_eq_div hy.1 hy.2,
    ← kcAux_eq_div hmem.1 hmem.2]
  have hsc := haux_sc.2 hx hy hxy ha hb hab
  calc
    κ * kcAux (a • x + b • y) < κ * (a • kcAux x + b • kcAux y) :=
      mul_lt_mul_of_pos_left hsc hκ
    _ = a • (κ * kcAux x) + b • (κ * kcAux y) := by
      simp only [smul_eq_mul]; ring

/-- Strict convexity of `henryKozenyCarman p` on `(0, 1)` for physical parameters `p`. -/
theorem henryKozenyCarman_strictConvexOn {p : HenryParams} (hp : IsPhysicalHenryParams p) :
    StrictConvexOn ℝ (Set.Ioo 0 1) (henryKozenyCarman p) :=
  strictConvexOn_kozenyCarmanPerm (kozenyCarmanKappa_pos hp)

private lemma differentiableAt_kozenyCarmanPerm {κ φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) :
    DifferentiableAt ℝ (TauCeti.PDE.kozenyCarmanPerm κ) φ := by
  have hev : TauCeti.PDE.kozenyCarmanPerm κ =ᶠ[𝓝 φ] fun x ↦ κ * kcAux x := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with x hx
    rw [TauCeti.PDE.kozenyCarmanPerm_def, kcAux_eq_div hx.1 hx.2]
  exact ((hasDerivAt_kcAux h0 h1).const_mul κ).differentiableAt.congr_of_eventuallyEq hev

private lemma integral_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω) (hf_int : MeasureTheory.Integrable f μ) :
    0 < ∫ ω, f ω ∂μ := by
  have hf_nn : 0 ≤ᵐ[μ] f := hf_pos.mono fun _ h ↦ h.le
  have hle : 0 ≤ ∫ ω, f ω ∂μ := MeasureTheory.integral_nonneg_of_ae hf_nn
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hzero : f =ᵐ[μ] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp heq.symm
  obtain ⟨ω, hpos, hz⟩ := (hf_pos.and hzero).exists
  simp only [Pi.zero_apply] at hz
  linarith

/-- **Strict Jensen inequality for Kozeny--Carman permeability**: for physical Henry parameters
`p` and an integrable random porosity `Φ : Ω → ℝ` on a probability space `(Ω, μ)` taking values
`μ`-a.e. in `(0, 1)` with integrable `henryKozenyCarman p ∘ Φ`, if `Φ` is not `μ`-a.e. constant
then `henryKozenyCarman p (∫ ω, Φ ω ∂μ) < ∫ ω, henryKozenyCarman p (Φ ω) ∂μ`. -/
theorem henryKozenyCarman_integral_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {p : HenryParams} (hp : IsPhysicalHenryParams p) {Φ : Ω → ℝ}
    (hΦ_mem : ∀ᵐ ω ∂μ, Φ ω ∈ Set.Ioo 0 1)
    (hΦ_int : MeasureTheory.Integrable Φ μ)
    (hK_int : MeasureTheory.Integrable (fun ω ↦ henryKozenyCarman p (Φ ω)) μ)
    (hΦ_not_const : ¬ ∃ c : ℝ, Φ =ᵐ[μ] fun _ ↦ c) :
    henryKozenyCarman p (∫ ω, Φ ω ∂μ) < ∫ ω, henryKozenyCarman p (Φ ω) ∂μ := by
  let K : ℝ → ℝ := henryKozenyCarman p
  let m : ℝ := ∫ ω, Φ ω ∂μ
  have hm0 : 0 < m :=
    integral_pos_of_ae_pos (hΦ_mem.mono fun _ h ↦ h.1) hΦ_int
  have hm1 : m < 1 := by
    have h1_int : MeasureTheory.Integrable (fun _ : Ω ↦ (1 : ℝ)) μ :=
      MeasureTheory.integrable_const (1 : ℝ)
    have hsub_pos : 0 < ∫ ω, (1 - Φ ω) ∂μ :=
      integral_pos_of_ae_pos (hΦ_mem.mono fun _ h ↦ sub_pos.mpr h.2) (h1_int.sub hΦ_int)
    have hsub_eq : ∫ ω, (1 - Φ ω) ∂μ = 1 - m := by
      rw [MeasureTheory.integral_sub h1_int hΦ_int, MeasureTheory.integral_const]
      simp [m]
    linarith
  have hm_mem : m ∈ Set.Ioo 0 1 := ⟨hm0, hm1⟩
  have hK_sc : StrictConvexOn ℝ (Set.Ioo 0 1) K := henryKozenyCarman_strictConvexOn hp
  have hKm_diff : DifferentiableAt ℝ K m := differentiableAt_kozenyCarmanPerm hm0 hm1
  let d : ℝ := deriv K m
  have htan : ∀ x ∈ Set.Ioo 0 1, K m + d * (x - m) ≤ K x ∧ (K m + d * (x - m) = K x → x = m) := by
    intro x hx
    rcases lt_trichotomy x m with hxm | rfl | hmx
    · have hsl : (K m - K x) / (m - x) < d := by
        simpa [slope_def_field] using hK_sc.slope_lt_deriv hx hm_mem hxm hKm_diff
      have hlt : K m + d * (x - m) < K x := by
        have hmul : K m - K x < d * (m - x) := (div_lt_iff₀ (sub_pos.mpr hxm)).mp hsl
        linarith
      exact ⟨hlt.le, fun heq ↦ False.elim (hlt.ne heq)⟩
    · exact ⟨by simp, fun _ ↦ rfl⟩
    · have hsl : d < (K x - K m) / (x - m) := by
        simpa [slope_def_field] using hK_sc.deriv_lt_slope hm_mem hx hmx hKm_diff
      have hlt : K m + d * (x - m) < K x := by
        have hmul : d * (x - m) < K x - K m := (lt_div_iff₀ (sub_pos.mpr hmx)).mp hsl
        linarith
      exact ⟨hlt.le, fun heq ↦ False.elim (hlt.ne heq)⟩
  let L : Ω → ℝ := fun ω ↦ K m + d * (Φ ω - m)
  have hL1 : MeasureTheory.Integrable (fun _ : Ω ↦ K m) μ :=
    MeasureTheory.integrable_const (K m)
  have hL2 : MeasureTheory.Integrable (fun ω ↦ d * (Φ ω - m)) μ :=
    (hΦ_int.sub (MeasureTheory.integrable_const m)).const_mul d
  have hL_int : MeasureTheory.Integrable L μ := hL1.add hL2
  have hL_integral : ∫ ω, L ω ∂μ = K m := by
    change ∫ ω, ((fun _ : Ω ↦ K m) ω + (fun ω ↦ d * (Φ ω - m)) ω) ∂μ = K m
    rw [MeasureTheory.integral_add hL1 hL2, MeasureTheory.integral_const,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub hΦ_int (MeasureTheory.integrable_const m),
      MeasureTheory.integral_const]
    simp [m]
  have hL_le_ae : L ≤ᵐ[μ] fun ω ↦ K (Φ ω) :=
    hΦ_mem.mono fun ω hω ↦ (htan (Φ ω) hω).1
  have hle : K m ≤ ∫ ω, K (Φ ω) ∂μ :=
    hL_integral ▸ MeasureTheory.integral_mono_ae hL_int hK_int hL_le_ae
  refine lt_of_le_of_ne hle fun heq ↦ hΦ_not_const ⟨m, ?_⟩
  have hdiff_nn : 0 ≤ᵐ[μ] fun ω ↦ K (Φ ω) - L ω :=
    hL_le_ae.mono fun _ h ↦ sub_nonneg.mpr h
  have hdiff_int : MeasureTheory.Integrable (fun ω ↦ K (Φ ω) - L ω) μ :=
    hK_int.sub hL_int
  have hdiff_integral : ∫ ω, (K (Φ ω) - L ω) ∂μ = 0 := by
    rw [MeasureTheory.integral_sub hK_int hL_int, hL_integral, ← heq, sub_self]
  have hdiff_zero : (fun ω ↦ K (Φ ω) - L ω) =ᵐ[μ] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_integral
  filter_upwards [hΦ_mem, hdiff_zero] with ω hω hsub
  exact (htan (Φ ω) hω).2 (sub_eq_zero.mp hsub).symm

end Constitutive

/-! ### Henry PDE System, Boundary Conditions, Monitoring Points, and Witnesses -/

section HenryPDE

/-- Two-dimensional variable-density Darcy volumetric velocity
$\mathbf{q} = -\frac{\mathbf{K}}{\mu}(\nabla p - \rho(c)\mathbf{g})$
reusing `TauCeti.PDE.bulkDarcyVelocity`. -/
def henryDarcyVelocity (p : HenryParams) (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c press : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  TauCeti.PDE.bulkDarcyVelocity (henryIsoPermTensor K) (fun _ _ ↦ p.viscosity)
    (henryDensity p) (henryGravity2D p.gravity) c press t x

theorem henryDarcyVelocity_def (p : HenryParams) (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c press : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    henryDarcyVelocity p K c press t x =
      TauCeti.PDE.bulkDarcyVelocity (henryIsoPermTensor K) (fun _ _ ↦ p.viscosity)
        (henryDensity p) (henryGravity2D p.gravity) c press t x := rfl

@[simp, grind =]
theorem henryDarcyVelocity_apply (p : HenryParams) (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c press : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    henryDarcyVelocity p K c press t x i =
      -(K x / p.viscosity) * (partialDeriv i (press t) x -
        henryDensity p (c t x) * henryGravity2D p.gravity i) := by
  rw [henryDarcyVelocity_def, TauCeti.PDE.bulkDarcyVelocity_def,
    henryIsoPermTensor_toEuclideanLin, PiLp.smul_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, spatialGrad_apply]
  ring

theorem henryDarcyVelocity_zero_coord (p : HenryParams) (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c press : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    henryDarcyVelocity p K c press t x 0 =
      -(K x / p.viscosity) * partialDeriv 0 (press t) x := by
  simp

theorem henryDarcyVelocity_one_coord (p : HenryParams) (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c press : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    henryDarcyVelocity p K c press t x 1 =
      -(K x / p.viscosity) *
        (partialDeriv 1 (press t) x + henryDensity p (c t x) * p.gravity) := by
  simp

/-- Boundary conditions for the 2D Henry problem on `(0, T] × ∂D`
(Section 2.1 of `arXiv:2302.07804v1`):
- Right boundary (`x 0 = 2`): Dirichlet brine mass fraction `c = 1` and hydrostatic seawater
  pressure `press = -p.rho1 * p.gravity * x 1`.
- Left boundary (`x 0 = 0`): Dirichlet freshwater mass fraction `c = 0` and prescribed horizontal
  mass inflow `henryDensity p (c t x) * q t x 0 = p.inflowFlux`.
- Bottom and top boundaries (`x 1 = -1` and `x 1 = 0`): impermeable zero vertical velocity
  `q t x 1 = 0` and zero normal diffusive salt flux `partialDeriv 1 (c t) x = 0`. -/
def HasHenryBoundaryConditions (p : HenryParams) (T : ℝ)
    (c press : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Set.Ioc 0 T,
    (∀ x ∈ henryRightBoundary,
      c t x = 1 ∧ press t x = -p.rho1 * p.gravity * x 1) ∧
    (∀ x ∈ henryLeftBoundary,
      c t x = 0 ∧ henryDensity p (c t x) * q t x 0 = p.inflowFlux) ∧
    (∀ x ∈ henryBottomBoundary,
      q t x 1 = 0 ∧ partialDeriv 1 (c t) x = 0) ∧
    (∀ x ∈ henryTopBoundary,
      q t x 1 = 0 ∧ partialDeriv 1 (c t) x = 0)

theorem hasHenryBoundaryConditions_def (p : HenryParams) (T : ℝ)
    (c press : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    HasHenryBoundaryConditions p T c press q ↔
      ∀ t ∈ Set.Ioc 0 T,
        (∀ x ∈ henryRightBoundary,
          c t x = 1 ∧ press t x = -p.rho1 * p.gravity * x 1) ∧
        (∀ x ∈ henryLeftBoundary,
          c t x = 0 ∧ henryDensity p (c t x) * q t x 0 = p.inflowFlux) ∧
        (∀ x ∈ henryBottomBoundary,
          q t x 1 = 0 ∧ partialDeriv 1 (c t) x = 0) ∧
        (∀ x ∈ henryTopBoundary,
          q t x 1 = 0 ∧ partialDeriv 1 (c t) x = 0) :=
  Iff.rfl

@[simp, grind =]
theorem hasHenryBoundaryConditions_iff (p : HenryParams) (T : ℝ)
    (c press : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    HasHenryBoundaryConditions p T c press q ↔
      ∀ t ∈ Set.Ioc 0 T,
        (∀ x ∈ henryRightBoundary,
          c t x = 1 ∧ press t x = -p.rho1 * p.gravity * x 1) ∧
        (∀ x ∈ henryLeftBoundary,
          c t x = 0 ∧ henryDensity p (c t x) * q t x 0 = p.inflowFlux) ∧
        (∀ x ∈ henryBottomBoundary,
          q t x 1 = 0 ∧ partialDeriv 1 (c t) x = 0) ∧
        (∀ x ∈ henryTopBoundary,
          q t x 1 = 0 ∧ partialDeriv 1 (c t) x = 0) :=
  Iff.rfl

/-- Time-dependent classical solution of the coupled variable-density Henry saltwater intrusion
problem on `[0, T] × henryDomain2D` for parameters `p`, porosity field `poro`, and scalar
permeability field `perm`. -/
structure HenrySolution (p : HenryParams) (poro perm : EuclideanSpace ℝ (Fin 2) → ℝ)
    (T : ℝ) where
  /-- Salt mass fraction `c(t, x) ∈ [0, 1]`. -/
  c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Hydrostatic fluid pressure `press(t, x)`. -/
  press : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Mass fraction bounds `0 ≤ c(t, x) ≤ 1` on `[0, T] × henryDomain2D`. -/
  conc_mem_unit : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ henryDomain2D, c t x ∈ Set.Icc 0 1
  /-- Initial fresh-water condition `c(0, x) = 0` on `henryDomain2D`. -/
  initial_conc : ∀ x ∈ henryDomain2D, c 0 x = 0
  /-- Coupled fluid continuity and salt advection--diffusion equations on `(0, T) × int(D)`. -/
  bulk_pde : TauCeti.PDE.SatisfiesBulkDensityDarcyOn poro
    (henryDiffusionTensor poro p.diffCoeff) (henryDensity p) (Set.Ioo 0 T)
    henryInterior2D c (henryDarcyVelocity p perm c press)
  /-- Prescribed Dirichlet and Neumann boundary conditions on `(0, T] × ∂D`. -/
  boundary_conds : HasHenryBoundaryConditions p T c press
    (henryDarcyVelocity p perm c press)

/-- Steady-state classical solution of the coupled variable-density Henry saltwater intrusion
problem on `henryDomain2D` (without the `t = 0` initial condition). -/
structure SteadyHenryFlow (p : HenryParams) (poro perm : EuclideanSpace ℝ (Fin 2) → ℝ) where
  /-- Steady salt mass fraction `c(x) ∈ [0, 1]`. -/
  c : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Steady hydrostatic fluid pressure `press(x)`. -/
  press : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Mass fraction bounds `0 ≤ c(x) ≤ 1` on `henryDomain2D`. -/
  conc_mem_unit : ∀ x ∈ henryDomain2D, c x ∈ Set.Icc 0 1
  /-- Steady-state fluid continuity and salt advection--diffusion equations on `int(D)`. -/
  bulk_pde : TauCeti.PDE.SatisfiesBulkDensityDarcyOn poro
    (henryDiffusionTensor poro p.diffCoeff) (henryDensity p) Set.univ
    henryInterior2D (fun _ ↦ c)
    (henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press))
  /-- Steady-state boundary conditions on `∂D` for every positive horizon `T`. -/
  boundary_conds : ∀ T : ℝ, HasHenryBoundaryConditions p T (fun _ ↦ c)
    (fun _ ↦ press) (henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press))

/-- Canonical embedding of a steady-state Henry solution into `HenrySolution` on `[0, T]`,
setting `c(0, x) = 0` at `t = 0` and `c(t, x) = s.c x` for `t ≠ 0`. -/
@[simps]
def SteadyHenryFlow.toHenrySolution {p : HenryParams}
    {poro perm : EuclideanSpace ℝ (Fin 2) → ℝ}
    (s : SteadyHenryFlow p poro perm) (T : ℝ) : HenrySolution p poro perm T where
  c := fun t x ↦ if t = 0 then 0 else s.c x
  press := fun _ x ↦ s.press x
  conc_mem_unit := fun t _ x hx ↦ by
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact s.conc_mem_unit x hx
  initial_conc := fun _ _ ↦ by simp
  bulk_pde := by
    intro t ht x hx
    have hnb : Set.Ioo 0 T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hev_c : (fun u ↦ if u = 0 then (0 : ℝ) else s.c x) =ᶠ[𝓝 t] fun _ ↦ s.c x :=
      Eventually.mono hnb fun u hu ↦ ite_eq_right_iff.mpr fun h0 ↦ False.elim (hu.1.ne' h0)
    have hct_pt : ∀ y, (if t = 0 then (0 : ℝ) else s.c y) = s.c y :=
      fun _ ↦ ite_eq_right_iff.mpr fun h0 ↦ False.elim (ht.1.ne' h0)
    have hct_eq : (fun y ↦ if t = 0 then (0 : ℝ) else s.c y) = s.c := funext hct_pt
    have hqt_eq : henryDarcyVelocity p perm (fun u y ↦ if u = 0 then 0 else s.c y)
        (fun _ y ↦ s.press y) t =
        henryDarcyVelocity p perm (fun _ ↦ s.c) (fun _ ↦ s.press) t := by
      ext y i
      rw [henryDarcyVelocity_apply, henryDarcyVelocity_apply, hct_pt y]
    obtain ⟨hd1, hd2, hd3, hd4, hd5, heq1, heq2⟩ := s.bulk_pde t (Set.mem_univ t) x hx
    have hev1 : (fun u ↦ poro x * henryDensity p (if u = 0 then 0 else s.c x)) =ᶠ[𝓝 t]
        fun _ ↦ poro x * henryDensity p (s.c x) :=
      hev_c.fun_comp (fun v ↦ poro x * henryDensity p v)
    have hev2 : (fun u ↦ poro x * henryDensity p (if u = 0 then 0 else s.c x) *
          (if u = 0 then 0 else s.c x)) =ᶠ[𝓝 t]
        fun _ ↦ poro x * henryDensity p (s.c x) * s.c x :=
      hev_c.fun_comp (fun v ↦ poro x * henryDensity p v * v)
    refine ⟨hd1.congr_of_eventuallyEq hev1, hd2.congr_of_eventuallyEq hev2, ?_, ?_, ?_, ?_, ?_⟩
    · simp_rw [hct_pt, hqt_eq]; exact hd3
    · change DifferentiableAt ℝ (fun y ↦ if t = 0 then (0 : ℝ) else s.c y) x
      rw [hct_eq]; exact hd4
    · simp_rw [hct_pt, hqt_eq]; exact hd5
    · rw [hev1.deriv_eq]; simp_rw [hct_pt, hqt_eq]; exact heq1
    · rw [hev2.deriv_eq]; simp_rw [hct_pt, hqt_eq]; exact heq2
  boundary_conds := by
    rw [hasHenryBoundaryConditions_iff]
    intro t ht
    have hct_pt : ∀ y, (if t = 0 then (0 : ℝ) else s.c y) = s.c y :=
      fun _ ↦ ite_eq_right_iff.mpr fun h0 ↦ False.elim (ht.1.ne' h0)
    have hqt_eq : henryDarcyVelocity p perm (fun u y ↦ if u = 0 then 0 else s.c y)
        (fun _ y ↦ s.press y) t =
        henryDarcyVelocity p perm (fun _ ↦ s.c) (fun _ ↦ s.press) t := by
      ext y i
      rw [henryDarcyVelocity_apply, henryDarcyVelocity_apply, hct_pt y]
    simp_rw [hct_pt, hqt_eq]
    exact s.boundary_conds T t ht

/-- The 12 spatial observation well locations `(x, y)_{i=1,...,12}` in `henryInterior2D`
used to monitor salinity evolution (Eq. `eq:12points` of `arXiv:2302.07804v1`). -/
def henryMonitoringPoints : Fin 12 → EuclideanSpace ℝ (Fin 2) :=
  let pt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x y ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]
  ![pt 1.10 (-0.95), pt 1.35 (-0.95), pt 1.60 (-0.95), pt 1.85 (-0.95),
    pt 1.10 (-0.75), pt 1.35 (-0.75), pt 1.60 (-0.75), pt 1.85 (-0.75),
    pt 1.10 (-0.50), pt 1.35 (-0.50), pt 1.60 (-0.50), pt 1.85 (-0.50)]

theorem henryMonitoringPoints_def :
    henryMonitoringPoints =
      let pt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun x y ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]
      ![pt 1.10 (-0.95), pt 1.35 (-0.95), pt 1.60 (-0.95), pt 1.85 (-0.95),
        pt 1.10 (-0.75), pt 1.35 (-0.75), pt 1.60 (-0.75), pt 1.85 (-0.75),
        pt 1.10 (-0.50), pt 1.35 (-0.50), pt 1.60 (-0.50), pt 1.85 (-0.50)] := rfl

/-- All 12 monitoring points lie strictly inside `henryInterior2D`. -/
theorem henryMonitoringPoints_mem_henryInterior2D (i : Fin 12) :
    henryMonitoringPoints i ∈ henryInterior2D := by
  fin_cases i <;> simp [henryMonitoringPoints_def] <;> norm_num

/-- The 12 monitoring points are pairwise distinct. -/
theorem injective_henryMonitoringPoints : Function.Injective henryMonitoringPoints := by
  intro i j hij
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
  fin_cases i <;> fin_cases j <;> simp [henryMonitoringPoints_def] at h0 h1 ⊢
  all_goals linarith

private lemma partialDeriv_coord_zero (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x =
      if i = 0 then 1 else 0 := by
  change partialDeriv i (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y) x =
    if i = 0 then 1 else 0
  rw [partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) i x]
  fin_cases i <;> simp

private lemma partialDeriv_coord_one (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x =
      if i = 1 then 1 else 0 := by
  change partialDeriv i (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y) x =
    if i = 1 then 1 else 0
  rw [partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) i x]
  fin_cases i <;> simp

/-- **Hydrostatic brine equilibrium witness** for the Table 1 Henry parameters with zero inflow:
with uniform brine concentration `c = 1` and hydrostatic seawater pressure
`press(t, x) = -ρ₁ g x₁`, the variable-density Darcy velocity vanishes identically and all bulk
conservation equations and right/top/bottom/flux boundary conditions hold, while replacing
`ρ₁` by the freshwater density `ρ₀` yields a non-vanishing Darcy velocity everywhere. -/
theorem standardHenryHydrostatic_witness :
    let p : HenryParams := { standardHenryParams with inflowFlux := 0 }
    let poro : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ p.refPorosity
    let perm : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ henryKozenyCarman p p.refPorosity
    let c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let press : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ -p.rho1 * p.gravity * x 1
    let pressFresh : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ -p.rho0 * p.gravity * x 1
    IsPhysicalHenryParams p ∧
    (∀ t x, henryDarcyVelocity p perm c press t x = 0) ∧
    TauCeti.PDE.SatisfiesBulkDensityDarcyOn poro (henryDiffusionTensor poro p.diffCoeff)
      (henryDensity p) Set.univ henryInterior2D c (henryDarcyVelocity p perm c press) ∧
    (∀ T : ℝ, ∀ t ∈ Set.Ioc 0 T,
      (∀ x ∈ henryRightBoundary, c t x = 1 ∧ press t x = -p.rho1 * p.gravity * x 1) ∧
      (∀ x ∈ henryLeftBoundary,
        henryDensity p (c t x) * henryDarcyVelocity p perm c press t x 0 = p.inflowFlux) ∧
      (∀ x ∈ henryBottomBoundary,
        henryDarcyVelocity p perm c press t x 1 = 0 ∧ partialDeriv 1 (c t) x = 0) ∧
      (∀ x ∈ henryTopBoundary,
        henryDarcyVelocity p perm c press t x 1 = 0 ∧ partialDeriv 1 (c t) x = 0)) ∧
    (∀ t x, henryDarcyVelocity p perm c pressFresh t x ≠ 0) := by
  intro p poro perm c press pressFresh
  have hp : IsPhysicalHenryParams p := by
    rw [isPhysicalHenryParams_def]
    dsimp only [p, standardHenryParams]
    norm_num
  have hperm_pos : 0 < henryKozenyCarman p p.refPorosity :=
    henryKozenyCarman_pos hp hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1
  have hp1_diff : ∀ x : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
    fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hq_zero : ∀ t x, henryDarcyVelocity p perm c press t x = 0 := by
    intro t x
    ext i
    rw [henryDarcyVelocity_apply]
    have hpd : partialDeriv i (press t) x =
        (-p.rho1 * p.gravity) * (if i = 1 then 1 else 0) := by
      have hfn : press t = fun y : EuclideanSpace ℝ (Fin 2) ↦ (-p.rho1 * p.gravity) • y 1 :=
        funext fun y ↦ by simp [press, smul_eq_mul]
      rw [hfn, partialDeriv_const_smul i (-p.rho1 * p.gravity) (hp1_diff x),
        partialDeriv_coord_one, smul_eq_mul]
    rw [hpd]
    fin_cases i
    · simp [c]
    · simp [c]
  have hbulk : TauCeti.PDE.SatisfiesBulkDensityDarcyOn poro
      (henryDiffusionTensor poro p.diffCoeff) (henryDensity p) Set.univ henryInterior2D
      c (henryDarcyVelocity p perm c press) := by
    intro t _ x _
    have h1 : (fun y ↦ henryDensity p (c t y) • henryDarcyVelocity p perm c press t y) =
        fun _ ↦ 0 := funext fun y ↦ by simp [hq_zero]
    have hgrad_c : ∀ y, spatialGrad (c t) y = 0 := fun y ↦ by
      ext i; simp [c, spatialGrad_apply]
    have h2 : (fun y ↦ (henryDensity p (c t y) * c t y) •
          henryDarcyVelocity p perm c press t y -
        henryDensity p (c t y) • ((henryDiffusionTensor poro p.diffCoeff y).toEuclideanLin
          (spatialGrad (c t) y))) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [hq_zero, hgrad_c]
    dsimp only [c]
    refine ⟨differentiableAt_const _, differentiableAt_const _,
      h1 ▸ differentiableAt_const _, differentiableAt_const _,
      h2 ▸ differentiableAt_const _, ?_, ?_⟩
    · rw [h1]; simp [spatialDiv_apply]
    · rw [h2]; simp [spatialDiv_apply]
  have hbdy : ∀ T : ℝ, ∀ t ∈ Set.Ioc 0 T,
      (∀ x ∈ henryRightBoundary, c t x = 1 ∧ press t x = -p.rho1 * p.gravity * x 1) ∧
      (∀ x ∈ henryLeftBoundary,
        henryDensity p (c t x) * henryDarcyVelocity p perm c press t x 0 = p.inflowFlux) ∧
      (∀ x ∈ henryBottomBoundary,
        henryDarcyVelocity p perm c press t x 1 = 0 ∧ partialDeriv 1 (c t) x = 0) ∧
      (∀ x ∈ henryTopBoundary,
        henryDarcyVelocity p perm c press t x 1 = 0 ∧
          partialDeriv 1 (c t) x = 0) := by
    intro _ t _
    refine ⟨fun x _ ↦ ⟨rfl, rfl⟩, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · simp [hq_zero, p]
    · simp [hq_zero, c]
    · simp [hq_zero, c]
  have hfresh_ne : ∀ t x, henryDarcyVelocity p perm c pressFresh t x ≠ 0 := by
    intro t x h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    rw [henryDarcyVelocity_one_coord] at hcoord
    have hpd : partialDeriv 1 (pressFresh t) x = -p.rho0 * p.gravity := by
      have hfn : pressFresh t =
          fun y : EuclideanSpace ℝ (Fin 2) ↦ (-p.rho0 * p.gravity) • y 1 :=
        funext fun y ↦ by simp [pressFresh, smul_eq_mul]
      rw [hfn, partialDeriv_const_smul 1 (-p.rho0 * p.gravity) (hp1_diff x),
        partialDeriv_coord_one]
      simp [smul_eq_mul]
    rw [hpd] at hcoord
    simp only [c, henryDensity_one, PiLp.zero_apply] at hcoord
    have hfac : -(perm x / p.viscosity) * (-p.rho0 * p.gravity + p.rho1 * p.gravity) =
        -(perm x / p.viscosity) * ((p.rho1 - p.rho0) * p.gravity) := by ring
    rw [hfac] at hcoord
    have hpos : 0 < (perm x / p.viscosity) * ((p.rho1 - p.rho0) * p.gravity) :=
      mul_pos (div_pos hperm_pos hp.2.2.2.1) (mul_pos (sub_pos.mpr hp.2.1) hp.2.2.1)
    linarith
  exact ⟨hp, hq_zero, hbulk, hbdy, hfresh_ne⟩

/-- **Analytical steady-state inflow existence theorem** for physical Henry parameters `p` with
positive freshwater inflow `0 < p.inflowFlux`: there exist positive porosity `poro(x) ∈ (0, 1)`
and permeability `perm(x) > 0` fields together with a non-trivial `SteadyHenryFlow p poro perm`
solution having nonzero Darcy velocity everywhere in `henryDomain2D` and concentration spanning
`0` at `henryMinCorner` to `1` at `henryMaxCorner`. -/
theorem exists_steadyHenryFlow {p : HenryParams} (hp : IsPhysicalHenryParams p)
    (hq : 0 < p.inflowFlux) :
    ∃ (poro perm : EuclideanSpace ℝ (Fin 2) → ℝ) (sol : SteadyHenryFlow p poro perm),
      (∀ x ∈ henryDomain2D, 0 < poro x ∧ poro x < 1) ∧
      (∀ x ∈ henryDomain2D, 0 < perm x) ∧
      (∀ t : ℝ, ∀ x ∈ henryDomain2D,
        henryDarcyVelocity p perm (fun _ ↦ sol.c) (fun _ ↦ sol.press) t x ≠ 0) ∧
      sol.c henryMinCorner = 0 ∧
      sol.c henryMaxCorner = 1 := by
  have hρ0 : 0 < p.rho0 := hp.1
  have hρ01 : p.rho0 < p.rho1 := hp.2.1
  have hg : 0 < p.gravity := hp.2.2.1
  have hμ : 0 < p.viscosity := hp.2.2.2.1
  have hD : 0 < p.diffCoeff := hp.2.2.2.2.1
  have hϕ0 : 0 < p.refPorosity := hp.2.2.2.2.2.1
  have hϕ1 : p.refPorosity < 1 := hp.2.2.2.2.2.2.1
  let β : ℝ := p.inflowFlux / (p.refPorosity * p.rho0 * p.diffCoeff)
  have hβ : 0 < β := by positivity
  let E : ℝ := Real.exp (2 * β) - 1
  have hE : 0 < E := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  let M : ℝ := (p.rho1 - p.rho0) * p.gravity * (β * Real.exp (2 * β) / E)
  have hM : 0 < M := mul_pos (mul_pos (sub_pos.mpr hρ01) hg) (by positivity)
  let A : ℝ := M + 1
  let f : ℝ → ℝ := fun s ↦ (Real.exp (β * s) - 1) / E
  let f' : ℝ → ℝ := fun s ↦ β * Real.exp (β * s) / E
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ f (x 0)
  let poro : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ p.refPorosity * (p.rho0 / henryDensity p (c x))
  let press : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ -henryDensity p (c x) * p.gravity * x 1 + A * (2 - x 0)
  let denomK : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ A + (p.rho1 - p.rho0) * p.gravity * f' (x 0) * x 1
  let perm : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ p.viscosity * p.inflowFlux / (henryDensity p (c x) * denomK x)
  have hf_bounds : ∀ x ∈ henryDomain2D, 0 ≤ c x ∧ c x ≤ 1 := by
    intro x hx
    rw [mem_henryDomain2D_iff] at hx
    have hexp1 : 1 ≤ Real.exp (β * x 0) := Real.one_le_exp (mul_nonneg hβ.le hx.1)
    have hexp2 : Real.exp (β * x 0) ≤ Real.exp (2 * β) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact ⟨div_nonneg (sub_nonneg.mpr hexp1) hE.le, (div_le_one hE).mpr (by linarith)⟩
  have hdens_bounds : ∀ x ∈ henryDomain2D,
      p.rho0 ≤ henryDensity p (c x) ∧ henryDensity p (c x) ≤ p.rho1 := by
    intro x hx
    obtain ⟨hc0, hc1⟩ := hf_bounds x hx
    rw [henryDensity_apply]
    exact ⟨by nlinarith, by nlinarith⟩
  have hdens_pos : ∀ x ∈ henryDomain2D, 0 < henryDensity p (c x) :=
    fun x hx ↦ lt_of_lt_of_le hρ0 (hdens_bounds x hx).1
  have hporo_bounds : ∀ x ∈ henryDomain2D, 0 < poro x ∧ poro x < 1 := by
    intro x hx
    have hd_pos := hdens_pos x hx
    have hd_ge := (hdens_bounds x hx).1
    refine ⟨mul_pos hϕ0 (div_pos hρ0 hd_pos), ?_⟩
    have hdiv_le : p.rho0 / henryDensity p (c x) ≤ 1 := (div_le_one hd_pos).mpr hd_ge
    nlinarith
  have hdenomK_ge : ∀ x ∈ henryDomain2D, 1 ≤ denomK x := by
    intro x hx
    have hx_dom := hx
    rw [mem_henryDomain2D_iff] at hx
    have hexp_le : Real.exp (β * x 0) ≤ Real.exp (2 * β) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hf'_le : f' (x 0) ≤ β * Real.exp (2 * β) / E := by
      dsimp only [f']
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hβ.le) hE.le
    have hcoeff_pos : 0 < (p.rho1 - p.rho0) * p.gravity :=
      mul_pos (sub_pos.mpr hρ01) hg
    have hprod_le : (p.rho1 - p.rho0) * p.gravity * f' (x 0) ≤ M := by
      dsimp only [M]
      nlinarith
    have hneg_x1 : 0 ≤ -x 1 ∧ -x 1 ≤ 1 := ⟨by linarith, by linarith⟩
    have hterm_ge : -M ≤ (p.rho1 - p.rho0) * p.gravity * f' (x 0) * x 1 := by
      have h1 : (p.rho1 - p.rho0) * p.gravity * f' (x 0) * (-x 1) ≤ M * 1 :=
        mul_le_mul hprod_le hneg_x1.2 hneg_x1.1 hM.le
      linarith
    dsimp only [denomK, A]
    linarith
  have hperm_pos : ∀ x ∈ henryDomain2D, 0 < perm x := fun x hx ↦
    div_pos (mul_pos hμ hq) (mul_pos (hdens_pos x hx) (by linarith [hdenomK_ge x hx]))
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (β * u))
        (Real.exp (β * s) * (0 * s + β * 1)) s :=
      (Real.hasDerivAt_exp (β * s)).comp s ((hasDerivAt_const s β).mul (hasDerivAt_id s))
    convert (hexp.sub_const (1 : ℝ)).div_const E using 1
    dsimp only [f']
    ring
  have hc_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt c (f' (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    intro x
    have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hcomp := (hf_deriv (x 0)).hasFDerivAt.comp x hp0
    exact hcomp.congr_fderiv (by ext v; simp [mul_comm])
  have hc_diff : ∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ c x :=
    fun x ↦ (hc_fderiv x).differentiableAt
  have hc_pd : ∀ x (i : Fin 2),
      partialDeriv i c x = if i = 0 then f' (x 0) else 0 := fun x i ↦ by
    rw [partialDeriv_apply, (hc_fderiv x).fderiv]
    fin_cases i <;> simp
  have hpress_pd : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      partialDeriv i press x =
        -(p.rho0 * p.gravity) * (if i = 1 then 1 else 0) -
          ((p.rho1 - p.rho0) * p.gravity) *
            ((if i = 0 then f' (x 0) else 0) * x 1 + c x * (if i = 1 then 1 else 0)) -
          A * (if i = 0 then 1 else 0) := by
    intro x i
    have hp0_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have hp1_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
    let k1 : ℝ := -(p.rho0 * p.gravity)
    let k2 : ℝ := (p.rho1 - p.rho0) * p.gravity
    have hpress_eq : press = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (k1 • y 1 - k2 • (c y * y 1)) + (2 * A - A • y 0) := by
      ext y
      simp only [press, henryDensity_apply, k1, k2, smul_eq_mul]
      ring
    rw [hpress_eq]
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ k1 • y 1) x :=
      hp1_diff.const_smul k1
    have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ k2 • (c y * y 1)) x :=
      ((hc_diff x).fun_mul hp1_diff).const_smul k2
    have h3a : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 2 * A) x :=
      differentiableAt_const (2 * A)
    have h3b : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ A • y 0) x :=
      hp0_diff.const_smul A
    have h3 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * A - A • y 0) x :=
      h3a.fun_sub h3b
    rw [partialDeriv_add i (h1.fun_sub h2) h3,
      partialDeriv_sub i h1 h2,
      partialDeriv_sub i h3a h3b,
      partialDeriv_const, zero_sub,
      partialDeriv_const_smul i k1 hp1_diff,
      partialDeriv_const_smul i k2 ((hc_diff x).fun_mul hp1_diff),
      partialDeriv_const_smul i A hp0_diff,
      partialDeriv_fun_mul i (hc_diff x) hp1_diff,
      partialDeriv_coord_zero, partialDeriv_coord_one, hc_pd x i]
    simp only [k1, k2, smul_eq_mul]
    ring
  have hpress_pd0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      partialDeriv 0 press x = -denomK x := fun x ↦ by
    rw [hpress_pd x 0]
    simp only [zero_ne_one, ↓reduceIte]
    dsimp only [denomK]
    ring
  have hpress_pd1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      partialDeriv 1 press x = -henryDensity p (c x) * p.gravity := fun x ↦ by
    rw [hpress_pd x 1]
    simp only [one_ne_zero, ↓reduceIte, henryDensity_apply]
    ring
  have hq_val : ∀ t, ∀ x ∈ henryDomain2D,
      henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press) t x 0 =
        p.inflowFlux / henryDensity p (c x) ∧
      henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press) t x 1 = 0 := by
    intro t x hx
    have hd_ne : henryDensity p (c x) ≠ 0 := (hdens_pos x hx).ne'
    have hdk_ne : denomK x ≠ 0 := (by linarith [hdenomK_ge x hx] : 0 < denomK x).ne'
    refine ⟨?_, ?_⟩
    · rw [henryDarcyVelocity_zero_coord, hpress_pd0 x]
      dsimp only [perm]
      field_simp [hμ.ne', hd_ne, hdk_ne]
    · rw [henryDarcyVelocity_one_coord, hpress_pd1 x]
      ring
  have hbulk : TauCeti.PDE.SatisfiesBulkDensityDarcyOn poro
      (henryDiffusionTensor poro p.diffCoeff) (henryDensity p) Set.univ henryInterior2D
      (fun _ ↦ c) (henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press)) := by
    intro t _ x hx
    have hnb : henryDomain2D ∈ 𝓝 x :=
      mem_nhds_iff.mpr ⟨henryInterior2D, henryInterior2D_subset_henryDomain2D,
        isOpen_henryInterior2D, hx⟩
    have hq_vec : ∀ y ∈ henryDomain2D,
        henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press) t y =
          (p.inflowFlux / henryDensity p (c y)) • EuclideanSpace.single (0 : Fin 2) 1 := by
      intro y hy
      obtain ⟨hq0, hq1⟩ := hq_val t y hy
      ext i
      fin_cases i
      · simpa using hq0
      · simpa using hq1
    have hgrad_c : ∀ y, spatialGrad c y =
        f' (y 0) • EuclideanSpace.single (0 : Fin 2) 1 := by
      intro y
      ext i
      fin_cases i <;> simp [spatialGrad_apply, hc_pd y]
    have hev_j1 : (fun y ↦ henryDensity p (c y) •
          henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press) t y) =ᶠ[𝓝 x]
        fun _ ↦ p.inflowFlux • EuclideanSpace.single (0 : Fin 2) 1 := by
      filter_upwards [hnb] with y hy
      have hd_ne : henryDensity p (c y) ≠ 0 := (hdens_pos y hy).ne'
      rw [hq_vec y hy, smul_smul, mul_div_cancel₀ _ hd_ne]
    have hev_j2 : (fun y ↦ (henryDensity p (c y) * c y) •
          henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press) t y -
        henryDensity p (c y) • ((henryDiffusionTensor poro p.diffCoeff y).toEuclideanLin
          (spatialGrad c y))) =ᶠ[𝓝 x]
        fun _ ↦ (-p.inflowFlux / E) • EuclideanSpace.single (0 : Fin 2) 1 := by
      filter_upwards [hnb] with y hy
      have hd_ne : henryDensity p (c y) ≠ 0 := (hdens_pos y hy).ne'
      rw [hq_vec y hy, hgrad_c y, henryDiffusionTensor_toEuclideanLin, smul_smul, smul_smul,
        smul_smul, ← sub_smul]
      congr 1
      have h1 : henryDensity p (c y) * c y * (p.inflowFlux / henryDensity p (c y)) =
          c y * p.inflowFlux := by
        field_simp [hd_ne]
      have h2 : henryDensity p (c y) * (poro y * p.diffCoeff) * f' (y 0) =
          p.refPorosity * p.rho0 * p.diffCoeff * f' (y 0) := by
        dsimp only [poro]
        field_simp [hd_ne]
      rw [h1, h2]
      dsimp only [c, f, f', β]
      field_simp [hE.ne', hϕ0.ne', hρ0.ne', hD.ne']
      ring
    have hdiv1 : spatialDiv (fun y ↦ henryDensity p (c y) •
        henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press) t y) x = 0 := by
      rw [spatialDiv_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hev_i : (fun y ↦ (henryDensity p (c y) •
            henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press) t y) i) =ᶠ[𝓝 x]
          fun _ ↦ (p.inflowFlux • EuclideanSpace.single (0 : Fin 2) 1) i :=
        hev_j1.mono fun y hy ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hy
      rw [partialDeriv_congr_nhds i hev_i, partialDeriv_const]
    have hdiv2 : spatialDiv (fun y ↦ (henryDensity p (c y) * c y) •
          henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press) t y -
        henryDensity p (c y) • ((henryDiffusionTensor poro p.diffCoeff y).toEuclideanLin
          (spatialGrad c y))) x = 0 := by
      rw [spatialDiv_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hev_i : (fun y ↦ ((henryDensity p (c y) * c y) •
            henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press) t y -
          henryDensity p (c y) • ((henryDiffusionTensor poro p.diffCoeff y).toEuclideanLin
            (spatialGrad c y))) i) =ᶠ[𝓝 x]
          fun _ ↦ ((-p.inflowFlux / E) • EuclideanSpace.single (0 : Fin 2) 1) i :=
        hev_j2.mono fun y hy ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hy
      rw [partialDeriv_congr_nhds i hev_i, partialDeriv_const]
    refine ⟨differentiableAt_const _, differentiableAt_const _,
      (differentiableAt_const _).congr_of_eventuallyEq hev_j1, hc_diff x,
      (differentiableAt_const _).congr_of_eventuallyEq hev_j2, ?_, ?_⟩
    · rw [hdiv1]; simp
    · rw [hdiv2]; simp
  have hbdy : ∀ T : ℝ, HasHenryBoundaryConditions p T (fun _ ↦ c) (fun _ ↦ press)
      (henryDarcyVelocity p perm (fun _ ↦ c) (fun _ ↦ press)) := by
    intro T t _
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hx_dom := henryRightBoundary_subset_domain hx
      rw [mem_henryRightBoundary_iff] at hx
      have hc2 : c x = 1 := by
        dsimp only [c, f]
        rw [hx.1, mul_comm β 2]
        exact div_self hE.ne'
      refine ⟨hc2, ?_⟩
      dsimp only [press]
      rw [hc2, hx.1, henryDensity_one]
      ring
    · have hx_dom := henryLeftBoundary_subset_domain hx
      rw [mem_henryLeftBoundary_iff] at hx
      have hc0 : c x = 0 := by
        dsimp only [c, f]
        rw [hx.1, mul_zero, Real.exp_zero, sub_self, zero_div]
      obtain ⟨hq0, _⟩ := hq_val t x hx_dom
      exact ⟨hc0, by rw [hq0, mul_div_cancel₀ _ (hdens_pos x hx_dom).ne']⟩
    · have hx_dom := henryBottomBoundary_subset_domain hx
      exact ⟨(hq_val t x hx_dom).2, by simp [hc_pd x 1]⟩
    · have hx_dom := henryTopBoundary_subset_domain hx
      exact ⟨(hq_val t x hx_dom).2, by simp [hc_pd x 1]⟩
  refine ⟨poro, perm, ⟨c, press, hf_bounds, hbulk, hbdy⟩, hporo_bounds, hperm_pos, ?_, ?_, ?_⟩
  · intro t x hx hq0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hq0
    rw [(hq_val t x hx).1, PiLp.zero_apply] at hcoord
    have hpos : 0 < p.inflowFlux / henryDensity p (c x) := div_pos hq (hdens_pos x hx)
    linarith
  · dsimp only [c, f]
    simp
  · dsimp only [c, f]
    simp only [henryMaxCorner_zero]
    rw [mul_comm β 2]
    exact div_self hE.ne'

/-- **Non-degenerate steady-state inflow witness for `standardHenryParams`**: exhibits physical
porosity `poro(x) ∈ (0, 1)` and permeability `perm(x) > 0` fields together with an explicit
`SteadyHenryFlow standardHenryParams poro perm` solution having strictly nonzero Darcy velocity
everywhere in `henryDomain2D`. -/
theorem standardHenryInflow_witness :
    ∃ (poro perm : EuclideanSpace ℝ (Fin 2) → ℝ)
      (sol : SteadyHenryFlow standardHenryParams poro perm),
      (∀ x ∈ henryDomain2D, 0 < poro x ∧ poro x < 1) ∧
      (∀ x ∈ henryDomain2D, 0 < perm x) ∧
      (∀ t : ℝ, ∀ x ∈ henryDomain2D,
        henryDarcyVelocity standardHenryParams perm
          (fun _ ↦ sol.c) (fun _ ↦ sol.press) t x ≠ 0) ∧
      sol.c henryMinCorner = 0 ∧
      sol.c henryMaxCorner = 1 :=
  exists_steadyHenryFlow isPhysicalHenryParams_standardHenryParams
    (by norm_num [standardHenryParams_def])

/-- **Non-vacuity witness for time-dependent `HenrySolution` with `0 < T`**: for every positive
time horizon `0 < T`, there exist physical porosity and permeability fields on `henryDomain2D` and
a `HenrySolution standardHenryParams poro perm T` satisfying `c(0, x) = 0`, `c(T, (2, 0)) = 1`,
all bulk conservation equations on `(0, T) × henryInterior2D`, all boundary conditions on
`(0, T] × ∂D`, and nonzero Darcy velocity on `(0, T) × henryDomain2D`. -/
theorem henryTimeDep_witness {T : ℝ} (hT : 0 < T) :
    ∃ (poro perm : EuclideanSpace ℝ (Fin 2) → ℝ)
      (sol : HenrySolution standardHenryParams poro perm T),
      (∀ x ∈ henryDomain2D, 0 < poro x ∧ poro x < 1) ∧
      (∀ x ∈ henryDomain2D, 0 < perm x) ∧
      sol.c 0 henryMaxCorner = 0 ∧
      sol.c T henryMaxCorner = 1 ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ henryDomain2D,
        henryDarcyVelocity standardHenryParams perm sol.c sol.press t x ≠ 0) := by
  obtain ⟨poro, perm, s, hporo, hperm, hq, _, hmax⟩ := standardHenryInflow_witness
  refine ⟨poro, perm, s.toHenrySolution T, hporo, hperm, by simp, ?_, fun t ht x hx ↦ ?_⟩
  · change (if T = 0 then 0 else s.c henryMaxCorner) = 1
    rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hT.ne' h0), hmax]
  · have hct_pt : ∀ y, (s.toHenrySolution T).c t y = s.c y :=
      fun _ ↦ ite_eq_right_iff.mpr fun h0 ↦ False.elim (ht.1.ne' h0)
    have hpt_eq : (s.toHenrySolution T).press t = s.press := rfl
    have hqt : henryDarcyVelocity standardHenryParams perm
        (s.toHenrySolution T).c (s.toHenrySolution T).press t x =
        henryDarcyVelocity standardHenryParams perm (fun _ ↦ s.c) (fun _ ↦ s.press) t x := by
      ext i
      rw [henryDarcyVelocity_apply, henryDarcyVelocity_apply, hct_pt x, hpt_eq]
    rw [hqt]
    exact hq t x hx

end HenryPDE

end Papers.arxiv_2302_07804
