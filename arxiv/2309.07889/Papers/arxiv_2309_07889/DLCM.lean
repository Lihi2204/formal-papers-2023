module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Blom, Stefan Engblom, "Morphological
   stability for in silico models of avascular tumors", arXiv:2309.07889,
   https://arxiv.org/abs/2309.07889, DOI: https://doi.org/10.1007/s11538-024-01297-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Darcy Law Cell Mechanics (DLCM) Stochastic Tumor Framework

Formalization of the discrete Darcy Law Cell Mechanics (DLCM) stochastic framework and avascular
tumor specification from Sections 2.1–2.2 and Appendix A of Erik Blom and Stefan Engblom,
*Morphological stability for in silico models of avascular tumors* (`arXiv:2309.07889`,
`main.tex`).

## Main declarations

- **States & mesh**: `CellState` (`necrotic | empty | singly | doubly`), `toInt`, `livingCells`,
  `pressureSource`, `isEquilibriumState`, `isTumor`, `VoxelGrid`, `IsPositiveMesh`,
  `VoxelGrid.discreteLaplacian`, `VoxelGrid.laplacianMatrix` (linearity, quadratic form, PSD,
  symmetry, and `SimpleGraph.lapMatrix` agreement).
- **Parameters, PDEs, & rates**: `DlcParams` (`IsNonneg`, `IsPos`), `GrowthPhenotype`,
  `growthPhenotype`, `IsDiscretePressure`, `IsDiscreteOxygen`, `darcyFlux`, `movementRate`,
  `proliferationRate`, `deathRate`, `degradationRate`, `existsUnique_dirichlet`,
  `existsUnique_discretePressure`, `existsUnique_discreteOxygen`.
- **Assumption 2.1 & CTMC**: `IsEquilibriumConfig`, `discretePressure_eq_zero_of_equilibrium`,
  `movementRate_pos_implies_admissible`, `movementRate_pos_interior_lt`, `ctmcGenerator`.
- **4-voxel instantiation**: `lineFourGrid`, `table41Params`, `table41StdParams`, `lineFourState`,
  `lineFourPressure`, `lineFourOxygen`.

## Source correspondence

- `main.tex`, Section 2.1 (`\label{subsec:DLCM}`, 350–502): `\label{eq:cont}`
  (`discreteLaplacian_eq_sum_darcyFlux`), Assumption 2.1 `\label{ass:DLCM}` (`IsEquilibriumConfig`,
  `discretePressure_eq_zero_of_equilibrium`, `movementRate_pos_implies_admissible`),
  `\label{eq:flux}` (`darcyFlux`), `\label{eq:p}` (`IsDiscretePressure`,
  `existsUnique_discretePressure`), `\label{eq:rates}` & boundary `1 -> 1` (473–492, 2427–2442;
  `movementRate`), CTMC (`ctmcGenerator`, `ctmcGenerator_nonneg_of_ne`, `ctmcGenerator_diag_eq`,
  `ctmcGenerator_row_sum`).
- `main.tex`, Section 2.2 (`\label{subsec:DLCM_model}`, 504–604): `CellState`,
  `\label{eq:DLCM_oxygen_law}` (`IsDiscreteOxygen`, `existsUnique_discreteOxygen`),
  `GrowthPhenotype`, `growthPhenotype`, `proliferationRate`, `deathRate`, `degradationRate`,
  `\label{eq:BC_Young-Laplace}` (`IsPressureBoundary`), `\label{tab:model_parameters}` &
  `\label{tab:PDE_parameters_numerical}` (`DlcParams`, `table41Params`, `table41StdParams`).

## Formalization notes

`VoxelGrid.discreteLaplacian` is the PSD graph Laplacian `L = D - W` (agreeing with
`SimpleGraph.lapMatrix`), discretizing `-Δ`; hence `-Δ p = s(u)` and `-Δ c = -λ a(u)` become
`G.discreteLaplacian p = s(u)` and `G.discreteLaplacian c = -λ a(u)`.
-/

@[expose] public section

namespace Papers.arxiv_2309_07889

open Finset Matrix

/-! ### Discrete voxel cell states -/

/-- Discrete cell occupancy state: necrotic (`-1`), empty (`0`), singly (`1`), or doubly (`2`). -/
inductive CellState : Type | necrotic | empty | singly | doubly
  deriving DecidableEq, Repr

namespace CellState

/-- Equivalence between `CellState` and `Fin 4`. -/
def equivFin4 : CellState ≃ Fin 4 where
  toFun | .necrotic => 0 | .empty => 1 | .singly => 2 | .doubly => 3
  invFun | 0 => .necrotic | 1 => .empty | 2 => .singly | 3 => .doubly
  left_inv u := by cases u <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype CellState := Fintype.ofEquiv (Fin 4) equivFin4.symm

/-- Integer occupancy representation `u_i ∈ {-1, 0, 1, 2}` of a voxel state. -/
def toInt : CellState → ℤ
  | .necrotic => -1 | .empty => 0 | .singly => 1 | .doubly => 2

@[simp] theorem toInt_necrotic : CellState.necrotic.toInt = -1 := rfl
@[simp] theorem toInt_empty : CellState.empty.toInt = 0 := rfl
@[simp] theorem toInt_singly : CellState.singly.toInt = 1 := rfl
@[simp] theorem toInt_doubly : CellState.doubly.toInt = 2 := rfl
theorem toInt_injective : Function.Injective toInt := fun a b h ↦ by
  cases a <;> cases b <;> simp_all
@[simp] theorem toInt_inj {a b : CellState} : a.toInt = b.toInt ↔ a = b := toInt_injective.eq_iff
theorem toInt_ge_neg_one (u : CellState) : -1 ≤ u.toInt := by cases u <;> decide
theorem toInt_le_two (u : CellState) : u.toInt ≤ 2 := by cases u <;> decide

/-- Number of living cells in a voxel: `a(u) = max(u, 0)`. -/
def livingCells (u : CellState) : ℝ := max (u.toInt : ℝ) 0
theorem livingCells_def (u : CellState) : u.livingCells = max (u.toInt : ℝ) 0 := rfl
@[simp] theorem livingCells_necrotic : CellState.necrotic.livingCells = 0 := by simp [livingCells]
@[simp] theorem livingCells_empty : CellState.empty.livingCells = 0 := by simp [livingCells]
@[simp] theorem livingCells_singly : CellState.singly.livingCells = 1 := by simp [livingCells]
@[simp] theorem livingCells_doubly : CellState.doubly.livingCells = 2 := by
  norm_num [livingCells]
theorem livingCells_nonneg (u : CellState) : 0 ≤ u.livingCells := le_max_right _ _

/-- Pressure source `s(u)`: `1` above carrying capacity (`u > 1`), else `0`. -/
def pressureSource (u : CellState) : ℝ := if 1 < u.toInt then 1 else 0
theorem pressureSource_def (u : CellState) :
    u.pressureSource = if 1 < u.toInt then 1 else 0 := rfl
@[simp] theorem pressureSource_necrotic : CellState.necrotic.pressureSource = 0 := by
  simp [pressureSource]
@[simp] theorem pressureSource_empty : CellState.empty.pressureSource = 0 := by
  simp [pressureSource]
@[simp] theorem pressureSource_singly : CellState.singly.pressureSource = 0 := by
  simp [pressureSource]
@[simp] theorem pressureSource_doubly : CellState.doubly.pressureSource = 1 := by
  simp [pressureSource]
theorem pressureSource_nonneg (u : CellState) : 0 ≤ u.pressureSource := by cases u <;> norm_num
theorem pressureSource_eq_one_iff {u : CellState} : u.pressureSource = 1 ↔ u = .doubly := by
  cases u <;> norm_num
theorem pressureSource_eq_zero_iff {u : CellState} : u.pressureSource = 0 ↔ u.toInt ≤ 1 := by
  cases u <;> norm_num

/-- Predicate stating that a voxel does not exceed unit carrying capacity (`u ≤ 1`). -/
def isEquilibriumState (u : CellState) : Prop := u.toInt ≤ 1
theorem isEquilibriumState_iff (u : CellState) : u.isEquilibriumState ↔ u.toInt ≤ 1 := Iff.rfl
instance : DecidablePred isEquilibriumState := fun u ↦ inferInstanceAs (Decidable (u.toInt ≤ 1))
@[simp] theorem isEquilibriumState_necrotic : CellState.necrotic.isEquilibriumState := by decide
@[simp] theorem isEquilibriumState_empty : CellState.empty.isEquilibriumState := by decide
@[simp] theorem isEquilibriumState_singly : CellState.singly.isEquilibriumState := by decide
@[simp] theorem not_isEquilibriumState_doubly : ¬ CellState.doubly.isEquilibriumState := by decide
theorem isEquilibriumState_iff_ne_doubly {u : CellState} :
    u.isEquilibriumState ↔ u ≠ .doubly := by cases u <;> decide
theorem isEquilibriumState_iff_pressureSource_eq_zero {u : CellState} :
    u.isEquilibriumState ↔ u.pressureSource = 0 := by cases u <;> norm_num [isEquilibriumState]
/-- Predicate indicating that a voxel belongs to the tumor domain `Ω` (`u ≠ 0`). -/
def isTumor (u : CellState) : Prop := u ≠ .empty
theorem isTumor_iff (u : CellState) : u.isTumor ↔ u ≠ .empty := Iff.rfl
instance : DecidablePred isTumor := fun u ↦ inferInstanceAs (Decidable (u ≠ .empty))
@[simp] theorem isTumor_necrotic : CellState.necrotic.isTumor := by decide
@[simp] theorem not_isTumor_empty : ¬ CellState.empty.isTumor := by decide
@[simp] theorem isTumor_singly : CellState.singly.isTumor := by decide
@[simp] theorem isTumor_doubly : CellState.doubly.isTumor := by decide
theorem isTumor_iff_toInt_ne_zero {u : CellState} : u.isTumor ↔ u.toInt ≠ 0 := by
  cases u <;> decide

end CellState

/-! ### Voxel grids and weighted discrete Laplacian -/

/-- Planar voxel discretization with adjacency graph, centers, symmetric edge conductances,
voxel areas, and external boundary vertices `∂Ω_ext`. -/
@[ext]
structure VoxelGrid (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Adjacency graph of neighboring voxels. -/ adj : SimpleGraph V
  [instDecidableAdj : DecidableRel adj.Adj]
  /-- Planar center coordinate of each voxel. -/ pos : V → EuclideanSpace ℝ (Fin 2)
  /-- Symmetric conductance weight across shared voxel interfaces. -/ conductance : V → V → ℝ
  /-- Area of each planar voxel. -/ voxelArea : V → ℝ
  /-- External domain boundary vertices `∂Ω_ext`. -/ extBoundary : Set V

attribute [local instance] VoxelGrid.instDecidableAdj

section Mesh

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Regularity predicate for a `VoxelGrid`: symmetric nonnegative conductances matching graph
adjacency, strictly positive voxel areas, and nonempty external boundary. -/
def IsPositiveMesh (G : VoxelGrid V) : Prop :=
  (∀ i j, G.conductance i j = G.conductance j i) ∧ (∀ i j, 0 ≤ G.conductance i j) ∧
  (∀ i j, 0 < G.conductance i j ↔ G.adj.Adj i j) ∧ (∀ i, 0 < G.voxelArea i) ∧
  G.extBoundary.Nonempty

theorem isPositiveMesh_iff (G : VoxelGrid V) :
    IsPositiveMesh G ↔
      (∀ i j, G.conductance i j = G.conductance j i) ∧ (∀ i j, 0 ≤ G.conductance i j) ∧
      (∀ i j, 0 < G.conductance i j ↔ G.adj.Adj i j) ∧ (∀ i, 0 < G.voxelArea i) ∧
      G.extBoundary.Nonempty := Iff.rfl
theorem IsPositiveMesh.conductance_symm {G : VoxelGrid V} (hG : IsPositiveMesh G) (i j : V) :
    G.conductance i j = G.conductance j i := hG.1 i j
theorem IsPositiveMesh.conductance_nonneg {G : VoxelGrid V} (hG : IsPositiveMesh G) (i j : V) :
    0 ≤ G.conductance i j := hG.2.1 i j
theorem IsPositiveMesh.conductance_pos_iff {G : VoxelGrid V} (hG : IsPositiveMesh G) (i j : V) :
    0 < G.conductance i j ↔ G.adj.Adj i j := hG.2.2.1 i j
theorem IsPositiveMesh.voxelArea_pos {G : VoxelGrid V} (hG : IsPositiveMesh G) (i : V) :
    0 < G.voxelArea i := hG.2.2.2.1 i
theorem IsPositiveMesh.extBoundary_nonempty {G : VoxelGrid V} (hG : IsPositiveMesh G) :
    G.extBoundary.Nonempty := hG.2.2.2.2
theorem IsPositiveMesh.conductance_eq_zero_of_not_adj {G : VoxelGrid V}
    (hG : IsPositiveMesh G) {i j : V} (h : ¬ G.adj.Adj i j) : G.conductance i j = 0 :=
  le_antisymm (not_lt.mp fun hlt ↦ h ((hG.conductance_pos_iff i j).mp hlt))
    (hG.conductance_nonneg i j)

namespace VoxelGrid

/-- Positive-semidefinite weighted discrete Laplacian `(L f)_i = ∑ j, w_{ij} (f_i - f_j)`,
discretizing `-Δ` in PDE notation. -/
def discreteLaplacian (G : VoxelGrid V) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, G.conductance i j * (f i - f j)

theorem discreteLaplacian_def (G : VoxelGrid V) (f : V → ℝ) (i : V) :
    G.discreteLaplacian f i = ∑ j : V, G.conductance i j * (f i - f j) := rfl
@[simp] theorem discreteLaplacian_zero (G : VoxelGrid V) (i : V) :
    G.discreteLaplacian 0 i = 0 := by simp [discreteLaplacian]
@[simp] theorem discreteLaplacian_const (G : VoxelGrid V) (a : ℝ) (i : V) :
    G.discreteLaplacian (fun _ ↦ a) i = 0 := by simp [discreteLaplacian]
theorem discreteLaplacian_add (G : VoxelGrid V) (f g : V → ℝ) (i : V) :
    G.discreteLaplacian (f + g) i = G.discreteLaplacian f i + G.discreteLaplacian g i := by
  simp only [discreteLaplacian, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem discreteLaplacian_sub (G : VoxelGrid V) (f g : V → ℝ) (i : V) :
    G.discreteLaplacian (f - g) i = G.discreteLaplacian f i - G.discreteLaplacian g i := by
  simp only [discreteLaplacian, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem discreteLaplacian_neg (G : VoxelGrid V) (f : V → ℝ) (i : V) :
    G.discreteLaplacian (-f) i = -G.discreteLaplacian f i := by
  simp only [discreteLaplacian, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem discreteLaplacian_smul (G : VoxelGrid V) (a : ℝ) (f : V → ℝ) (i : V) :
    G.discreteLaplacian (a • f) i = a * G.discreteLaplacian f i := by
  simp only [discreteLaplacian, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `discreteLaplacian G` bundled as an `ℝ`-linear endomorphism on `V → ℝ`. -/
def discreteLaplacianLinear (G : VoxelGrid V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := G.discreteLaplacian
  map_add' f g := by ext i; exact G.discreteLaplacian_add f g i
  map_smul' a f := by ext i; exact G.discreteLaplacian_smul a f i
@[simp] theorem discreteLaplacianLinear_apply (G : VoxelGrid V) (f : V → ℝ) (i : V) :
    G.discreteLaplacianLinear f i = G.discreteLaplacian f i := rfl

/-- Matrix representation of `discreteLaplacian G`: weighted degree minus conductance matrix. -/
def laplacianMatrix (G : VoxelGrid V) : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ ∑ k : V, G.conductance i k) - Matrix.of G.conductance
theorem laplacianMatrix_apply (G : VoxelGrid V) (i j : V) :
    G.laplacianMatrix i j =
      (if i = j then ∑ k : V, G.conductance i k else 0) - G.conductance i j := by
  simp [laplacianMatrix, Matrix.diagonal_apply]
theorem laplacianMatrix_mulVec_apply (G : VoxelGrid V) (f : V → ℝ) (i : V) :
    (G.laplacianMatrix *ᵥ f) i = G.discreteLaplacian f i := by
  rw [laplacianMatrix, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  simp [mulVec, dotProduct, discreteLaplacian, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

end VoxelGrid

theorem isSymm_laplacianMatrix {G : VoxelGrid V} (hG : IsPositiveMesh G) :
    G.laplacianMatrix.IsSymm := by
  refine (Matrix.isSymm_diagonal _).sub ?_; ext i j; exact hG.conductance_symm j i

theorem laplacianMatrix_eq_simpleGraph_lapMatrix {G : VoxelGrid V} (hG : IsPositiveMesh G)
    (hUnit : ∀ i j, G.adj.Adj i j → G.conductance i j = 1) :
    G.laplacianMatrix = G.adj.lapMatrix ℝ := by
  have hcond : ∀ i j, G.conductance i j = if G.adj.Adj i j then 1 else 0 := fun i j ↦ by
    by_cases hij : G.adj.Adj i j <;> simp [hij, hUnit, hG.conductance_eq_zero_of_not_adj]
  rw [VoxelGrid.laplacianMatrix, SimpleGraph.lapMatrix]
  refine congrArg₂ (· - ·) ?_ (by ext i j; simp [SimpleGraph.adjMatrix_apply, hcond])
  ext i j; by_cases hij : i = j <;>
    simp [hij, SimpleGraph.degMatrix, hcond, SimpleGraph.degree_eq_sum_if_adj]

theorem discreteLaplacian_quadratic_form {G : VoxelGrid V} (hG : IsPositiveMesh G) (f g : V → ℝ) :
    ∑ i : V, f i * G.discreteLaplacian g i =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.conductance i j * (f i - f j) * (g i - g j) := by
  have hsum1 : ∑ i : V, f i * G.discreteLaplacian g i =
      ∑ i : V, ∑ j : V, G.conductance i j * f i * (g i - g j) := Finset.sum_congr rfl fun _ _ ↦ by
    simp only [VoxelGrid.discreteLaplacian, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum2 : ∑ i : V, f i * G.discreteLaplacian g i =
      - ∑ i : V, ∑ j : V, G.conductance i j * f j * (g i - g j) := by
    rw [hsum1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hG.conductance_symm j i]; ring
  have hadd : (∑ i : V, ∑ j : V, G.conductance i j * f i * (g i - g j)) -
      (∑ i : V, ∑ j : V, G.conductance i j * f j * (g i - g j)) =
      ∑ i : V, ∑ j : V, G.conductance i j * (f i - f j) * (g i - g j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hsum1, hsum2, hadd]

theorem discreteLaplacian_posSemidef {G : VoxelGrid V} (hG : IsPositiveMesh G) (f : V → ℝ) :
    0 ≤ ∑ i : V, f i * G.discreteLaplacian f i := by
  rw [discreteLaplacian_quadratic_form hG]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  have hsq : 0 ≤ (f i - f j) * (f i - f j) := mul_self_nonneg _
  nlinarith [hG.conductance_nonneg i j]

theorem posSemidef_laplacianMatrix {G : VoxelGrid V} (hG : IsPositiveMesh G) :
    G.laplacianMatrix.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ (fun x ↦ ?_)
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, isSymm_laplacianMatrix hG]
  · simpa [dotProduct, VoxelGrid.laplacianMatrix_mulVec_apply] using
      discreteLaplacian_posSemidef hG x

theorem sum_mul_discreteLaplacian_eq_zero_iff {G : VoxelGrid V} (hG : IsPositiveMesh G)
    (f : V → ℝ) :
    (∑ i : V, f i * G.discreteLaplacian f i = 0) ↔ ∀ i j : V, G.adj.Adj i j → f i = f j := by
  rw [discreteLaplacian_quadratic_form hG]
  have hrow : ∀ i ∈ (Finset.univ : Finset V),
      0 ≤ ∑ j : V, G.conductance i j * (f i - f j) * (f i - f j) := fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ by
      have hsq : 0 ≤ (f i - f j) * (f i - f j) := mul_self_nonneg _
      nlinarith [hG.conductance_nonneg i j]
  constructor
  · intro h i j hij
    have hzero : ∑ i : V, ∑ j : V, G.conductance i j * (f i - f j) * (f i - f j) = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hrow).mp hzero i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by
      have hsq : 0 ≤ (f i - f k) * (f i - f k) := mul_self_nonneg _
      nlinarith [hG.conductance_nonneg i k])).mp hi j (Finset.mem_univ j)
    have hsq0 : (f i - f j) ^ 2 = 0 :=
      (mul_eq_zero.mp (show G.conductance i j * (f i - f j) ^ 2 = 0 by linarith)).resolve_left
        ((hG.conductance_pos_iff i j).mpr hij).ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  · intro h
    have hzero : ∀ i j : V, G.conductance i j * (f i - f j) * (f i - f j) = 0 := fun i j ↦ by
      by_cases hij : G.adj.Adj i j
      · simp [h i j hij]
      · simp [hG.conductance_eq_zero_of_not_adj hij]
    simp [hzero]

theorem eq_of_reachable_of_sum_mul_discreteLaplacian_eq_zero {G : VoxelGrid V}
    (hG : IsPositiveMesh G) {f : V → ℝ}
    (hf : ∑ i : V, f i * G.discreteLaplacian f i = 0)
    {i j : V} (hr : G.adj.Reachable i j) : f i = f j := by
  have hadj := (sum_mul_discreteLaplacian_eq_zero_iff hG f).mp hf
  obtain ⟨w⟩ := hr
  induction w with | nil => rfl | cons h _ ih => exact (hadj _ _ h).trans ih

end Mesh

/-! ### DLCM parameters, phenotypes, discrete PDEs, and rates -/

/-- Parameter bundle for the 2D DLCM avascular tumor model (`tab:model_parameters`). -/
@[ext]
structure DlcParams where
  /-- Migration factor into empty voxels or along boundary `1 → 1`. -/ d1 : ℝ
  /-- Migration factor for `2 → 1` movement. -/ d2 : ℝ
  /-- Oxygen consumption-to-diffusion ratio. -/ lam : ℝ
  /-- External boundary oxygen concentration. -/ cOut : ℝ
  /-- Proliferation rate. -/ muProl : ℝ
  /-- Cell death rate. -/ muDeath : ℝ
  /-- Necrotic degradation rate. -/ muDeg : ℝ
  /-- Oxygen proliferation threshold. -/ kappaProl : ℝ
  /-- Oxygen survival threshold. -/ kappaDeath : ℝ
  /-- Surface tension coefficient. -/ sigma : ℝ

namespace DlcParams

/-- Nonnegativity predicate for `DlcParams` (`tab:model_parameters`). -/
def IsNonneg (p : DlcParams) : Prop :=
  0 ≤ p.d1 ∧ 0 ≤ p.d2 ∧ 0 ≤ p.lam ∧ 0 ≤ p.cOut ∧ 0 ≤ p.muProl ∧
  0 ≤ p.muDeath ∧ 0 ≤ p.muDeg ∧ 0 ≤ p.kappaProl ∧ 0 ≤ p.kappaDeath ∧ 0 ≤ p.sigma
/-- Strict positivity predicate for `DlcParams`. -/
def IsPos (p : DlcParams) : Prop :=
  0 < p.d1 ∧ 0 < p.d2 ∧ 0 < p.lam ∧ 0 < p.cOut ∧ 0 < p.muProl ∧
  0 < p.muDeath ∧ 0 < p.muDeg ∧ 0 < p.kappaProl ∧ 0 < p.kappaDeath ∧ 0 < p.sigma
@[simp] theorem isNonneg_iff (p : DlcParams) :
    p.IsNonneg ↔ 0 ≤ p.d1 ∧ 0 ≤ p.d2 ∧ 0 ≤ p.lam ∧ 0 ≤ p.cOut ∧ 0 ≤ p.muProl ∧
      0 ≤ p.muDeath ∧ 0 ≤ p.muDeg ∧ 0 ≤ p.kappaProl ∧ 0 ≤ p.kappaDeath ∧ 0 ≤ p.sigma := Iff.rfl
@[simp] theorem isPos_iff (p : DlcParams) :
    p.IsPos ↔ 0 < p.d1 ∧ 0 < p.d2 ∧ 0 < p.lam ∧ 0 < p.cOut ∧ 0 < p.muProl ∧
      0 < p.muDeath ∧ 0 < p.muDeg ∧ 0 < p.kappaProl ∧ 0 < p.kappaDeath ∧ 0 < p.sigma := Iff.rfl
theorem IsPos.isNonneg {p : DlcParams} (hp : p.IsPos) : p.IsNonneg :=
  ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.1.le, hp.2.2.2.2.1.le,
   hp.2.2.2.2.2.1.le, hp.2.2.2.2.2.2.1.le, hp.2.2.2.2.2.2.2.1.le,
   hp.2.2.2.2.2.2.2.2.1.le, hp.2.2.2.2.2.2.2.2.2.le⟩

end DlcParams

/-- Cellular growth phenotype determined by oxygen thresholds. -/
inductive GrowthPhenotype : Type | proliferating | quiescent | dying
  deriving DecidableEq, Repr

/-- Phenotype of a living cell at oxygen concentration `conc`. -/
noncomputable def growthPhenotype (params : DlcParams) (conc : ℝ) : GrowthPhenotype :=
  if params.kappaProl ≤ conc then .proliferating
  else if params.kappaDeath ≤ conc then .quiescent else .dying
theorem growthPhenotype_def (params : DlcParams) (conc : ℝ) :
    growthPhenotype params conc = if params.kappaProl ≤ conc then .proliferating
      else if params.kappaDeath ≤ conc then .quiescent else .dying := rfl
@[simp] theorem growthPhenotype_proliferating_iff {params : DlcParams} {conc : ℝ} :
    growthPhenotype params conc = .proliferating ↔ params.kappaProl ≤ conc := by
  unfold growthPhenotype; split_ifs with h1 h2 <;> simp [h1]
theorem growthPhenotype_quiescent_iff {params : DlcParams} {conc : ℝ} :
    growthPhenotype params conc = .quiescent ↔
      params.kappaDeath ≤ conc ∧ conc < params.kappaProl := by
  unfold growthPhenotype; split_ifs with h1 h2 <;> simp_all [not_lt, not_le]
theorem growthPhenotype_dying_iff {params : DlcParams} {conc : ℝ}
    (hk : params.kappaDeath ≤ params.kappaProl) :
    growthPhenotype params conc = .dying ↔ conc < params.kappaDeath := by
  unfold growthPhenotype
  split_ifs with h1 h2 <;> [simp [show ¬ conc < params.kappaDeath by linarith];
    simp [show ¬ conc < params.kappaDeath by linarith]; simp [not_le.mp h2]]

section EquationsAndRates

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Tumor boundary voxel: occupied voxel (`u_i ≠ 0`) adjacent to at least one empty voxel. -/
def IsTumorBoundary (G : VoxelGrid V) (u : V → CellState) (i : V) : Prop :=
  (u i).isTumor ∧ ∃ j : V, G.adj.Adj i j ∧ u j = .empty
theorem isTumorBoundary_iff (G : VoxelGrid V) (u : V → CellState) (i : V) :
    IsTumorBoundary G u i ↔ (u i).isTumor ∧ ∃ j : V, G.adj.Adj i j ∧ u j = .empty := Iff.rfl
instance instDecidableIsTumorBoundary (G : VoxelGrid V) (u : V → CellState) (i : V) :
    Decidable (IsTumorBoundary G u i) :=
  inferInstanceAs (Decidable ((u i).isTumor ∧ ∃ j : V, G.adj.Adj i j ∧ u j = .empty))
/-- Outer Dirichlet pressure boundary: empty voxel adjacent to the tumor domain. -/
def IsPressureBoundary (G : VoxelGrid V) (u : V → CellState) (i : V) : Prop :=
  u i = .empty ∧ ∃ j : V, G.adj.Adj i j ∧ (u j).isTumor
theorem isPressureBoundary_iff (G : VoxelGrid V) (u : V → CellState) (i : V) :
    IsPressureBoundary G u i ↔ u i = .empty ∧ ∃ j : V, G.adj.Adj i j ∧ (u j).isTumor := Iff.rfl

/-- Discrete pressure PDE (`eq:p`, `eq:BC_Young-Laplace`): `L p = s(u)` on tumor voxels,
Young-Laplace Dirichlet `p = pExt - σ * C` on empty interface voxels, and `p = pExt` outside. -/
def IsDiscretePressure (G : VoxelGrid V) (u : V → CellState)
    (p pExt C : V → ℝ) (sigma : ℝ) : Prop :=
  (∀ i, (u i).isTumor → G.discreteLaplacian p i = (u i).pressureSource) ∧
  (∀ i, IsPressureBoundary G u i → p i = pExt i - sigma * C i) ∧
  (∀ i, u i = .empty → ¬ IsPressureBoundary G u i → p i = pExt i)
theorem isDiscretePressure_iff (G : VoxelGrid V) (u : V → CellState)
    (p pExt C : V → ℝ) (sigma : ℝ) :
    IsDiscretePressure G u p pExt C sigma ↔
      (∀ i, (u i).isTumor → G.discreteLaplacian p i = (u i).pressureSource) ∧
      (∀ i, IsPressureBoundary G u i → p i = pExt i - sigma * C i) ∧
      (∀ i, u i = .empty → ¬ IsPressureBoundary G u i → p i = pExt i) := Iff.rfl

/-- Discrete oxygen PDE (`eq:DLCM_oxygen_law`): `L c = -λ a(u)` off `extBoundary` and `c = cOut`
on `extBoundary`. -/
def IsDiscreteOxygen (G : VoxelGrid V) (u : V → CellState) (c : V → ℝ) (lam cOut : ℝ) : Prop :=
  (∀ i, i ∉ G.extBoundary → G.discreteLaplacian c i = -(lam * (u i).livingCells)) ∧
  (∀ i, i ∈ G.extBoundary → c i = cOut)
theorem isDiscreteOxygen_iff (G : VoxelGrid V) (u : V → CellState) (c : V → ℝ) (lam cOut : ℝ) :
    IsDiscreteOxygen G u c lam cOut ↔
      (∀ i, i ∉ G.extBoundary → G.discreteLaplacian c i = -(lam * (u i).livingCells)) ∧
      (∀ i, i ∈ G.extBoundary → c i = cOut) := Iff.rfl

/-- Discrete Darcy pressure-gradient flux `I(i → j) = w_{ij} (p_i - p_j)` (`eq:flux`). -/
def darcyFlux (G : VoxelGrid V) (p : V → ℝ) (i j : V) : ℝ := G.conductance i j * (p i - p j)
theorem darcyFlux_def (G : VoxelGrid V) (p : V → ℝ) (i j : V) :
    darcyFlux G p i j = G.conductance i j * (p i - p j) := rfl
theorem darcyFlux_antisymm {G : VoxelGrid V} (hG : IsPositiveMesh G) (p : V → ℝ) (i j : V) :
    darcyFlux G p i j = -darcyFlux G p j i := by
  simp only [darcyFlux, hG.conductance_symm i j]; ring
theorem discreteLaplacian_eq_sum_darcyFlux (G : VoxelGrid V) (p : V → ℝ) (i : V) :
    G.discreteLaplacian p i = ∑ j : V, darcyFlux G p i j := rfl

/-- Movement rate `R(i → j)` (`eq:rates`) covering `1+/2 → 0` (`d1`), `2 → 1` (`d2`), and
boundary `1 → 1` (`d1`). -/
noncomputable def movementRate (G : VoxelGrid V) (params : DlcParams)
    (u : V → CellState) (p : V → ℝ) (i j : V) : ℝ :=
  if G.adj.Adj i j then
    let flux := max (darcyFlux G p i j) 0
    if 1 ≤ (u i).toInt ∧ u j = .empty then params.d1 * flux
    else if u i = .doubly ∧ u j = .singly then params.d2 * flux
    else if u i = .singly ∧ u j = .singly ∧ IsTumorBoundary G u i then params.d1 * flux else 0
  else 0
theorem movementRate_def (G : VoxelGrid V) (params : DlcParams)
    (u : V → CellState) (p : V → ℝ) (i j : V) :
    movementRate G params u p i j = if G.adj.Adj i j then
      let flux := max (darcyFlux G p i j) 0
      if 1 ≤ (u i).toInt ∧ u j = .empty then params.d1 * flux
      else if u i = .doubly ∧ u j = .singly then params.d2 * flux
      else if u i = .singly ∧ u j = .singly ∧ IsTumorBoundary G u i then params.d1 * flux else 0
    else 0 := rfl
theorem movementRate_nonneg (G : VoxelGrid V) {params : DlcParams} (hp : params.IsNonneg)
    (u : V → CellState) (p : V → ℝ) (i j : V) : 0 ≤ movementRate G params u p i j := by
  unfold movementRate; split_ifs <;> first
    | exact mul_nonneg hp.1 (le_max_right _ _)
    | exact mul_nonneg hp.2.1 (le_max_right _ _) | exact le_rfl

theorem movementRate_eq_zero_of_not_adj (G : VoxelGrid V) (params : DlcParams)
    (u : V → CellState) (p : V → ℝ) {i j : V} (h : ¬ G.adj.Adj i j) :
    movementRate G params u p i j = 0 := by simp [movementRate, h]
theorem movementRate_eq_zero_of_flux_nonpos (G : VoxelGrid V) (params : DlcParams)
    (u : V → CellState) (p : V → ℝ) {i j : V} (hf : darcyFlux G p i j ≤ 0) :
    movementRate G params u p i j = 0 := by
  unfold movementRate; have hmax : max (darcyFlux G p i j) 0 = 0 := max_eq_right hf
  split_ifs <;> simp [hmax]
theorem movementRate_doubly_to_singly (G : VoxelGrid V) (params : DlcParams)
    (u : V → CellState) (p : V → ℝ) {i j : V} (hadj : G.adj.Adj i j) (hi : u i = .doubly)
    (hj : u j = .singly) (hf : 0 ≤ darcyFlux G p i j) :
    movementRate G params u p i j = params.d2 * darcyFlux G p i j := by
  unfold movementRate; simp [hadj, hi, hj, max_eq_left hf]
theorem movementRate_to_empty (G : VoxelGrid V) (params : DlcParams)
    (u : V → CellState) (p : V → ℝ) {i j : V} (hadj : G.adj.Adj i j) (hi : 1 ≤ (u i).toInt)
    (hj : u j = .empty) (hf : 0 ≤ darcyFlux G p i j) :
    movementRate G params u p i j = params.d1 * darcyFlux G p i j := by
  unfold movementRate; simp [hadj, hi, hj, max_eq_left hf]
theorem movementRate_boundary_self (G : VoxelGrid V) (params : DlcParams)
    (u : V → CellState) (p : V → ℝ) {i j : V} (hadj : G.adj.Adj i j) (hi : u i = .singly)
    (hj : u j = .singly) (hb : IsTumorBoundary G u i) (hf : 0 ≤ darcyFlux G p i j) :
    movementRate G params u p i j = params.d1 * darcyFlux G p i j := by
  unfold movementRate; simp [hadj, hi, hj, hb, max_eq_left hf]

/-- Local cell proliferation rate `μ_prol` (`1 → 2`) when `c_i ≥ κ_prol`. -/
noncomputable def proliferationRate (params : DlcParams) (s : CellState) (conc : ℝ) : ℝ :=
  if s = .singly ∧ params.kappaProl ≤ conc then params.muProl else 0
theorem proliferationRate_def (params : DlcParams) (s : CellState) (conc : ℝ) :
    proliferationRate params s conc =
      if s = .singly ∧ params.kappaProl ≤ conc then params.muProl else 0 := rfl

/-- Local cell death rate `a(u_i) * μ_death` when `c_i < κ_death`. -/
noncomputable def deathRate (params : DlcParams) (s : CellState) (conc : ℝ) : ℝ :=
  if (s = .singly ∨ s = .doubly) ∧ conc < params.kappaDeath then
    s.livingCells * params.muDeath else 0
theorem deathRate_def (params : DlcParams) (s : CellState) (conc : ℝ) :
    deathRate params s conc =
      if (s = .singly ∨ s = .doubly) ∧ conc < params.kappaDeath then
        s.livingCells * params.muDeath else 0 := rfl

/-- Local necrotic cell degradation rate `μ_deg` (`-1 → 0`). -/
noncomputable def degradationRate (params : DlcParams) (s : CellState) : ℝ :=
  if s = .necrotic then params.muDeg else 0
theorem degradationRate_def (params : DlcParams) (s : CellState) :
    degradationRate params s = if s = .necrotic then params.muDeg else 0 := rfl

theorem proliferationRate_nonneg {params : DlcParams} (hp : params.IsNonneg)
    (s : CellState) (conc : ℝ) : 0 ≤ proliferationRate params s conc := by
  unfold proliferationRate; split_ifs <;> [exact hp.2.2.2.2.1; exact le_rfl]
theorem deathRate_nonneg {params : DlcParams} (hp : params.IsNonneg)
    (s : CellState) (conc : ℝ) : 0 ≤ deathRate params s conc := by
  unfold deathRate
  split_ifs <;> [exact mul_nonneg s.livingCells_nonneg hp.2.2.2.2.2.1; exact le_rfl]
theorem degradationRate_nonneg {params : DlcParams} (hp : params.IsNonneg) (s : CellState) :
    0 ≤ degradationRate params s := by
  unfold degradationRate; split_ifs <;> [exact hp.2.2.2.2.2.2.1; exact le_rfl]

/-! ### Existence and uniqueness of discrete Dirichlet solutions -/

private def extendZero (S : Set V) [DecidablePred (· ∈ S)] (g : {i : V // i ∈ S} → ℝ)
    (i : V) : ℝ := if hi : i ∈ S then g ⟨i, hi⟩ else 0

theorem existsUnique_dirichlet {G : VoxelGrid V} (hG : IsPositiveMesh G)
    (S : Set V) (hreach : ∀ i ∈ S, ∃ j ∉ S, G.adj.Reachable i j) (rhs b : V → ℝ) :
    ∃! f : V → ℝ, (∀ i ∈ S, G.discreteLaplacian f i = rhs i) ∧ (∀ i ∉ S, f i = b i) := by
  classical
  let T : ({i : V // i ∈ S} → ℝ) →ₗ[ℝ] ({i : V // i ∈ S} → ℝ) :=
    { toFun := fun g ⟨i, _⟩ ↦ G.discreteLaplacian (extendZero S g) i
      map_add' := fun g₁ g₂ ↦ by
        ext ⟨i, _⟩
        have h : extendZero S (g₁ + g₂) = extendZero S g₁ + extendZero S g₂ := by
          ext k; by_cases hk : k ∈ S <;> simp [extendZero, hk]
        rw [h]; exact G.discreteLaplacian_add _ _ i
      map_smul' := fun a g ↦ by
        ext ⟨i, _⟩
        have h : extendZero S (a • g) = a • extendZero S g := by
          ext k; by_cases hk : k ∈ S <;> simp [extendZero, hk]
        rw [h]; exact G.discreteLaplacian_smul a _ i }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro g hg; let f := extendZero S g
    have hsum : ∑ i : V, f i * G.discreteLaplacian f i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_; by_cases hi : i ∈ S
      · have hgi : G.discreteLaplacian f i = 0 := congrFun hg ⟨i, hi⟩; simp [hgi]
      · simp [f, extendZero, hi]
    ext ⟨i, hi⟩; obtain ⟨j, hj, hr⟩ := hreach i hi
    have heq := eq_of_reachable_of_sum_mul_discreteLaplacian_eq_zero hG hsum hr
    simpa [f, extendZero, hi, hj] using heq
  have hT_bij : Function.Bijective T := ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
  obtain ⟨g, hg, hguniq⟩ := hT_bij.existsUnique (fun ⟨i, _⟩ ↦ rhs i - G.discreteLaplacian b i)
  refine ⟨b + extendZero S g, ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [extendZero, hi]⟩, ?_⟩
  · have hgi : G.discreteLaplacian (extendZero S g) i = rhs i - G.discreteLaplacian b i :=
      congrFun hg ⟨i, hi⟩
    rw [G.discreteLaplacian_add]; linarith
  · intro f' ⟨hf'1, hf'2⟩; let g' : {i : V // i ∈ S} → ℝ := fun ⟨i, _⟩ ↦ f' i - b i
    have hg_eq : g' = g := hguniq g' (by
      ext ⟨i, hi⟩; have hext : extendZero S g' = f' - b := by
        ext k; by_cases hk : k ∈ S <;> simp [extendZero, hk, g', hf'2]
      change G.discreteLaplacian (extendZero S g') i = rhs i - G.discreteLaplacian b i
      rw [hext, G.discreteLaplacian_sub, hf'1 i hi])
    ext k; by_cases hk : k ∈ S
    · simp [extendZero, hk, ← congrFun hg_eq ⟨k, hk⟩, g']
    · simp [extendZero, hk, hf'2 k hk]

theorem existsUnique_discretePressure {G : VoxelGrid V} (hG : IsPositiveMesh G)
    (u : V → CellState) (pExt C : V → ℝ) (sigma : ℝ)
    (hreach : ∀ i, (u i).isTumor → ∃ j, u j = .empty ∧ G.adj.Reachable i j) :
    ∃! p : V → ℝ, IsDiscretePressure G u p pExt C sigma := by
  classical
  let S : Set V := {i | (u i).isTumor}
  let b : V → ℝ := fun i ↦ pExt i - if IsPressureBoundary G u i then sigma * C i else 0
  have hS : ∀ i ∈ S, ∃ j ∉ S, G.adj.Reachable i j := fun i hi ↦
    let ⟨j, hj, hr⟩ := hreach i hi; ⟨j, by simp [S, hj], hr⟩
  obtain ⟨p, hp, hpuniq⟩ := existsUnique_dirichlet hG S hS (fun i ↦ (u i).pressureSource) b
  refine ⟨p, ⟨hp.1, fun i hi ↦ ?_, fun i hi hnb ↦ ?_⟩, fun p' hp' ↦ hpuniq p' ⟨hp'.1, ?_⟩⟩
  · simpa [b, hi] using hp.2 i (by simp [S, hi.1])
  · simpa [b, hnb] using hp.2 i (by simp [S, hi])
  · intro i hi; have hnot : u i = .empty := by cases hu : u i <;> simp_all [S]
    by_cases hb : IsPressureBoundary G u i <;>
      [simpa [b, hb] using hp'.2.1 i hb; simpa [b, hb] using hp'.2.2 i hnot hb]

theorem existsUnique_discreteOxygen {G : VoxelGrid V} (hG : IsPositiveMesh G)
    (u : V → CellState) (lam cOut : ℝ)
    (hreach : ∀ i, i ∉ G.extBoundary → ∃ j ∈ G.extBoundary, G.adj.Reachable i j) :
    ∃! c : V → ℝ, IsDiscreteOxygen G u c lam cOut := by
  have hS : ∀ i ∈ G.extBoundaryᶜ, ∃ j ∉ G.extBoundaryᶜ, G.adj.Reachable i j := fun i hi ↦
    let ⟨j, hj, hr⟩ := hreach i hi; ⟨j, by simpa using hj, hr⟩
  obtain ⟨c, hc, hcuniq⟩ := existsUnique_dirichlet hG G.extBoundaryᶜ hS
    (fun i ↦ -(lam * (u i).livingCells)) (fun _ ↦ cOut)
  refine ⟨c, ⟨fun i hi ↦ hc.1 i hi, fun i hi ↦ hc.2 i (by simpa using hi)⟩, ?_⟩
  intro c' hc'; exact hcuniq c' ⟨fun i hi ↦ hc'.1 i hi, fun i hi ↦ hc'.2 i (by simpa using hi)⟩

theorem movementRate_pos_iff {G : VoxelGrid V} {params : DlcParams}
    {u : V → CellState} {p : V → ℝ} {i j : V} :
    0 < movementRate G params u p i j ↔
      G.adj.Adj i j ∧ 0 < darcyFlux G p i j ∧
        ((1 ≤ (u i).toInt ∧ u j = .empty ∧ 0 < params.d1) ∨
         (u i = .doubly ∧ u j = .singly ∧ 0 < params.d2) ∨
         (u i = .singly ∧ u j = .singly ∧ IsTumorBoundary G u i ∧ 0 < params.d1)) := by
  unfold movementRate; by_cases hadj : G.adj.Adj i j
  · simp only [hadj, ↓reduceIte, true_and]; by_cases hflux : 0 < darcyFlux G p i j
    · have hmax : 0 < max (darcyFlux G p i j) 0 := lt_max_of_lt_left hflux
      cases hi : u i <;> cases hj : u j <;> simp [hflux, mul_pos_iff_of_pos_right hmax]
      by_cases hb : IsTumorBoundary G u i <;> simp [hb, mul_pos_iff_of_pos_right hmax]
    · have hmax : max (darcyFlux G p i j) 0 = 0 := max_eq_right (not_lt.mp hflux)
      simp only [hmax, mul_zero, hflux, false_and, iff_false]; split_ifs <;> simp
  · simp [hadj]

theorem movementRate_pos_implies_admissible {G : VoxelGrid V} {params : DlcParams}
    {u : V → CellState} {p : V → ℝ} {i j : V} (hpos : 0 < movementRate G params u p i j) :
    G.adj.Adj i j ∧ 0 < darcyFlux G p i j ∧ 1 ≤ (u i).toInt ∧ 0 ≤ (u j).toInt ∧
      ((u j).toInt < (u i).toInt ∨ (u i = .singly ∧ u j = .singly ∧ IsTumorBoundary G u i)) := by
  obtain ⟨hadj, hflux, hcase⟩ := movementRate_pos_iff.mp hpos; refine ⟨hadj, hflux, ?_⟩
  rcases hcase with ⟨hi, hj, _⟩ | ⟨hi, hj, _⟩ | ⟨hi, hj, hb, _⟩
  · exact ⟨hi, by simp [hj], Or.inl (by simp [hj]; omega)⟩
  · exact ⟨by simp [hi], by simp [hj], Or.inl (by simp [hi, hj])⟩
  · exact ⟨by simp [hi], by simp [hj], Or.inr ⟨hi, hj, hb⟩⟩

theorem movementRate_pos_interior_lt {G : VoxelGrid V} {params : DlcParams}
    {u : V → CellState} {p : V → ℝ} {i j : V}
    (hint : ¬ IsTumorBoundary G u i) (hpos : 0 < movementRate G params u p i j) :
    (u j).toInt < (u i).toInt :=
  (movementRate_pos_implies_admissible hpos).2.2.2.2.resolve_right fun ⟨_, _, hb⟩ ↦ hint hb

theorem discretePressure_eq_zero_of_equilibrium {G : VoxelGrid V} (hG : IsPositiveMesh G)
    {u : V → CellState} {p C : V → ℝ} (heq : ∀ i : V, (u i).isEquilibriumState)
    (hp : IsDiscretePressure G u p (fun _ ↦ 0) C 0)
    (hreach : ∀ i, (u i).isTumor → ∃ j, u j = .empty ∧ G.adj.Reachable i j) :
    ∀ i, p i = 0 := by
  have hsum : ∑ i : V, p i * G.discreteLaplacian p i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases ht : (u i).isTumor
    · rw [hp.1 i ht, CellState.isEquilibriumState_iff_pressureSource_eq_zero.mp (heq i), mul_zero]
    · have hempty : u i = .empty := by cases hu : u i <;> simp_all
      by_cases hb : IsPressureBoundary G u i <;> [simp [hp.2.1 i hb]; simp [hp.2.2 i hempty hb]]
  intro i; by_cases ht : (u i).isTumor
  · obtain ⟨j, hj, hr⟩ := hreach i ht
    have heqp := eq_of_reachable_of_sum_mul_discreteLaplacian_eq_zero hG hsum hr
    by_cases hb : IsPressureBoundary G u j <;>
      [simpa [hp.2.1 j hb] using heqp; simpa [hp.2.2 j hj hb] using heqp]
  · have hempty : u i = .empty := by cases hu : u i <;> simp_all
    by_cases hb : IsPressureBoundary G u i <;> [simpa using hp.2.1 i hb; exact hp.2.2 i hempty hb]

end EquationsAndRates

/-! ### Assumption 2.1 (`ass:DLCM`) -/

section Equilibrium

variable {V : Type*}

/-- Mechanical equilibrium: every voxel is at or below carrying capacity (`u_i ≤ 1`). -/
def IsEquilibriumConfig (u : V → CellState) : Prop := ∀ i : V, (u i).isEquilibriumState
theorem isEquilibriumConfig_iff (u : V → CellState) :
    IsEquilibriumConfig u ↔ ∀ i : V, (u i).isEquilibriumState := Iff.rfl
theorem isEquilibriumConfig_iff_forall_toInt_le_one (u : V → CellState) :
    IsEquilibriumConfig u ↔ ∀ i : V, (u i).toInt ≤ 1 := Iff.rfl
theorem isEquilibriumConfig_iff_pressureSource_eq_zero (u : V → CellState) :
    IsEquilibriumConfig u ↔ ∀ i : V, (u i).pressureSource = 0 := by
  simp [IsEquilibriumConfig, CellState.isEquilibriumState_iff_pressureSource_eq_zero]
theorem isEquilibriumConfig_iff_ne_doubly (u : V → CellState) :
    IsEquilibriumConfig u ↔ ∀ i : V, u i ≠ .doubly := by
  simp [IsEquilibriumConfig, CellState.isEquilibriumState_iff_ne_doubly]

end Equilibrium

/-! ### Continuous-time Markov chain generator -/

section StateUpdates

variable {V : Type*} [DecidableEq V]

/-- Downward occupancy update at source voxel during single-cell migration. -/
def migrateDown : CellState → CellState | .doubly => .singly | .singly => .empty | s => s
/-- Upward occupancy update at target voxel during single-cell migration. -/
def migrateUp : CellState → CellState | .empty => .singly | .singly => .doubly | s => s
/-- Configuration after moving one cell from voxel `i` to voxel `j`. -/
def migrateState (x : V → CellState) (i j : V) : V → CellState :=
  Function.update (Function.update x i (migrateDown (x i))) j (migrateUp (x j))
theorem migrateState_def (x : V → CellState) (i j : V) :
    migrateState x i j =
      Function.update (Function.update x i (migrateDown (x i))) j (migrateUp (x j)) := rfl
/-- Configuration after cell division (`1 → 2`) at voxel `i`. -/
def proliferateState (x : V → CellState) (i : V) : V → CellState := Function.update x i .doubly
theorem proliferateState_def (x : V → CellState) (i : V) :
    proliferateState x i = Function.update x i .doubly := rfl
/-- Occupancy update at voxel `i` upon cell death. -/
def deathTarget : CellState → CellState | .doubly => .singly | .singly => .necrotic | s => s
/-- Configuration after cell death at voxel `i`. -/
def deathState (x : V → CellState) (i : V) : V → CellState :=
  Function.update x i (deathTarget (x i))
theorem deathState_def (x : V → CellState) (i : V) :
    deathState x i = Function.update x i (deathTarget (x i)) := rfl
/-- Configuration after necrotic degradation (`-1 → 0`) at voxel `i`. -/
def degradeState (x : V → CellState) (i : V) : V → CellState := Function.update x i .empty
theorem degradeState_def (x : V → CellState) (i : V) :
    degradeState x i = Function.update x i .empty := rfl

theorem proliferateState_ne_of_proliferationRate_ne_zero {params : DlcParams}
    {x : V → CellState} {c : V → ℝ} {i : V} (h : proliferationRate params (x i) (c i) ≠ 0) :
    proliferateState x i ≠ x := by
  have hi : x i = .singly := by
    unfold proliferationRate at h; split_ifs at h with h1 <;> [exact h1.1; exact absurd rfl h]
  intro heq; have hval := congrFun heq i; simp [proliferateState, hi] at hval

theorem deathState_ne_of_deathRate_ne_zero {params : DlcParams}
    {x : V → CellState} {c : V → ℝ} {i : V} (h : deathRate params (x i) (c i) ≠ 0) :
    deathState x i ≠ x := by
  have hi : x i = .singly ∨ x i = .doubly := by
    unfold deathRate at h; split_ifs at h with h1 <;> [exact h1.1; exact absurd rfl h]
  intro heq; have hval := congrFun heq i
  rcases hi with hxi | hxi <;> simp [deathState, deathTarget, hxi] at hval

theorem degradeState_ne_of_degradationRate_ne_zero {params : DlcParams}
    {x : V → CellState} {i : V} (h : degradationRate params (x i) ≠ 0) :
    degradeState x i ≠ x := by
  have hi : x i = .necrotic := by
    unfold degradationRate at h; split_ifs at h with h1 <;> [exact h1; exact absurd rfl h]
  intro heq; have hval := congrFun heq i; simp [degradeState, hi] at hval

end StateUpdates

section Ctmc

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem migrateState_ne_of_movementRate_ne_zero {G : VoxelGrid V} {params : DlcParams}
    {x : V → CellState} {p : V → ℝ} {i j : V} (h : movementRate G params x p i j ≠ 0) :
    migrateState x i j ≠ x := by
  unfold movementRate at h
  have hadj : G.adj.Adj i j := by by_contra hnot; simp [hnot] at h
  have hi : x i = .singly ∨ x i = .doubly := by
    split_ifs at h with h1 h2 h3
    · cases hxi : x i <;> simp_all
    · exact Or.inr h2.1
    · exact Or.inl h3.1
    · contradiction
  intro heq; have hval := congrFun heq i
  simp only [migrateState, Function.update_of_ne hadj.ne, Function.update_self] at hval
  rcases hi with hxi | hxi <;> simp [hxi, migrateDown] at hval

/-- Sum of rates of all single-event transitions from `x` to `y` (`y ≠ x`). -/
noncomputable def ctmcOffDiagRate (G : VoxelGrid V) (params : DlcParams)
    (p c : V → ℝ) (x y : V → CellState) : ℝ :=
  (∑ i : V, ∑ j : V, if migrateState x i j = y then movementRate G params x p i j else 0) +
  (∑ i : V, if proliferateState x i = y then proliferationRate params (x i) (c i) else 0) +
  (∑ i : V, if deathState x i = y then deathRate params (x i) (c i) else 0) +
  (∑ i : V, if degradeState x i = y then degradationRate params (x i) else 0)
theorem ctmcOffDiagRate_def (G : VoxelGrid V) (params : DlcParams)
    (p c : V → ℝ) (x y : V → CellState) :
    ctmcOffDiagRate G params p c x y =
      (∑ i : V, ∑ j : V, if migrateState x i j = y then movementRate G params x p i j else 0) +
      (∑ i : V, if proliferateState x i = y then proliferationRate params (x i) (c i) else 0) +
      (∑ i : V, if deathState x i = y then deathRate params (x i) (c i) else 0) +
      (∑ i : V, if degradeState x i = y then degradationRate params (x i) else 0) := rfl

/-- Total exit rate out of configuration `x`. -/
noncomputable def ctmcExitRate (G : VoxelGrid V) (params : DlcParams)
    (p c : V → ℝ) (x : V → CellState) : ℝ :=
  (∑ i : V, ∑ j : V, movementRate G params x p i j) +
  (∑ i : V, proliferationRate params (x i) (c i)) +
  (∑ i : V, deathRate params (x i) (c i)) + (∑ i : V, degradationRate params (x i))
theorem ctmcExitRate_def (G : VoxelGrid V) (params : DlcParams) (p c : V → ℝ) (x : V → CellState) :
    ctmcExitRate G params p c x =
      (∑ i : V, ∑ j : V, movementRate G params x p i j) +
      (∑ i : V, proliferationRate params (x i) (c i)) +
      (∑ i : V, deathRate params (x i) (c i)) + (∑ i : V, degradationRate params (x i)) := rfl

private theorem ctmcOffDiagRate_nonneg (G : VoxelGrid V) {params : DlcParams}
    (hp : params.IsNonneg) (p c : V → ℝ) (x y : V → CellState) :
    0 ≤ ctmcOffDiagRate G params p c x y := by
  simp only [ctmcOffDiagRate]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact movementRate_nonneg G hp _ _ _ _; exact le_rfl]
  · exact Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact proliferationRate_nonneg hp _ _; exact le_rfl]
  · exact Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact deathRate_nonneg hp _ _; exact le_rfl]
  · exact Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact degradationRate_nonneg hp _; exact le_rfl]
private theorem sum_erase_ite_eq {α : Type*} [Fintype α] [DecidableEq α]
    {x target : α} {rate : ℝ} (h : rate ≠ 0 → target ≠ x) :
    ∑ y ∈ Finset.univ.erase x, (if target = y then rate else 0) = rate := by
  by_cases hr : rate = 0 <;>
    [simp [hr]; simp [Finset.sum_ite_eq, Finset.mem_erase.mpr ⟨h hr, Finset.mem_univ _⟩]]
theorem sum_erase_ctmcOffDiagRate (G : VoxelGrid V) (params : DlcParams)
    (p c : V → ℝ) (x : V → CellState) :
    ∑ y ∈ Finset.univ.erase x, ctmcOffDiagRate G params p c x y = ctmcExitRate G params p c x := by
  simp only [ctmcOffDiagRate, Finset.sum_add_distrib, ctmcExitRate]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦
      sum_erase_ite_eq (fun hr ↦ migrateState_ne_of_movementRate_ne_zero hr)
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
      sum_erase_ite_eq (fun hr ↦ proliferateState_ne_of_proliferationRate_ne_zero hr)
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
      sum_erase_ite_eq (fun hr ↦ deathState_ne_of_deathRate_ne_zero hr)
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
      sum_erase_ite_eq (fun hr ↦ degradeState_ne_of_degradationRate_ne_zero hr)

/-- Continuous-time Markov chain generator matrix `Q` on `V → CellState`, built via
`ProbabilityTheory.jumpRateMatrix`. -/
noncomputable def ctmcGenerator (G : VoxelGrid V) (params : DlcParams)
    (pressureOf oxygenOf : (V → CellState) → V → ℝ) :
    Matrix (V → CellState) (V → CellState) ℝ :=
  ProbabilityTheory.jumpRateMatrix
    (fun x y ↦ ctmcOffDiagRate G params (pressureOf x) (oxygenOf x) x y)
theorem ctmcGenerator_eq_jumpRateMatrix (G : VoxelGrid V) (params : DlcParams)
    (pressureOf oxygenOf : (V → CellState) → V → ℝ) :
    ctmcGenerator G params pressureOf oxygenOf =
      ProbabilityTheory.jumpRateMatrix
        (fun x y ↦ ctmcOffDiagRate G params (pressureOf x) (oxygenOf x) x y) := rfl
theorem ctmcGenerator_def (G : VoxelGrid V) (params : DlcParams)
    (pressureOf oxygenOf : (V → CellState) → V → ℝ) (x y : V → CellState) :
    ctmcGenerator G params pressureOf oxygenOf x y =
      if y = x then -ctmcExitRate G params (pressureOf x) (oxygenOf x) x
      else ctmcOffDiagRate G params (pressureOf x) (oxygenOf x) x y := by
  rw [ctmcGenerator_eq_jumpRateMatrix, ProbabilityTheory.jumpRateMatrix_def,
    sum_erase_ctmcOffDiagRate]
  simp only [eq_comm]
theorem ctmcGenerator_diag_def (G : VoxelGrid V) (params : DlcParams)
    (pressureOf oxygenOf : (V → CellState) → V → ℝ) (x : V → CellState) :
    ctmcGenerator G params pressureOf oxygenOf x x =
      -ctmcExitRate G params (pressureOf x) (oxygenOf x) x := by
  rw [ctmcGenerator_eq_jumpRateMatrix, ProbabilityTheory.jumpRateMatrix_diag,
    sum_erase_ctmcOffDiagRate]
theorem ctmcGenerator_offDiag_def (G : VoxelGrid V) (params : DlcParams)
    (pressureOf oxygenOf : (V → CellState) → V → ℝ) {x y : V → CellState} (hne : x ≠ y) :
    ctmcGenerator G params pressureOf oxygenOf x y =
      ctmcOffDiagRate G params (pressureOf x) (oxygenOf x) x y :=
  ProbabilityTheory.jumpRateMatrix_of_ne _ hne
theorem ctmcGenerator_nonneg_of_ne (G : VoxelGrid V) {params : DlcParams}
    (hp : params.IsNonneg) (pressureOf oxygenOf : (V → CellState) → V → ℝ)
    {x y : V → CellState} (hne : x ≠ y) :
    0 ≤ ctmcGenerator G params pressureOf oxygenOf x y :=
  (ctmcGenerator_offDiag_def G params pressureOf oxygenOf hne).symm ▸
    ctmcOffDiagRate_nonneg G hp _ _ _ _
theorem hasNonnegOffDiag_ctmcGenerator (G : VoxelGrid V) {params : DlcParams}
    (hp : params.IsNonneg) (pressureOf oxygenOf : (V → CellState) → V → ℝ) :
    ProbabilityTheory.HasNonnegOffDiag (ctmcGenerator G params pressureOf oxygenOf) :=
  fun _ _ hne ↦ ctmcGenerator_nonneg_of_ne G hp pressureOf oxygenOf hne
theorem movementRate_le_ctmcGenerator (G : VoxelGrid V) {params : DlcParams}
    (hp : params.IsNonneg) (pressureOf oxygenOf : (V → CellState) → V → ℝ)
    {x : V → CellState} {i j : V} (hne : migrateState x i j ≠ x) :
    movementRate G params x (pressureOf x) i j ≤
      ctmcGenerator G params pressureOf oxygenOf x (migrateState x i j) := by
  rw [ctmcGenerator_offDiag_def G params pressureOf oxygenOf hne.symm, ctmcOffDiagRate_def]
  have hnn : ∀ a b : V, 0 ≤ if migrateState x a b = migrateState x i j then
      movementRate G params x (pressureOf x) a b else 0 := fun _ _ ↦ by
    split_ifs <;> [exact movementRate_nonneg G hp _ _ _ _; exact le_rfl]
  have hle : movementRate G params x (pressureOf x) i j ≤ ∑ a : V, ∑ b : V,
      if migrateState x a b = migrateState x i j then
        movementRate G params x (pressureOf x) a b else 0 :=
    le_trans (le_trans (by simp) (Finset.single_le_sum (fun b _ ↦ hnn i b) (Finset.mem_univ j)))
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b) (Finset.mem_univ i))
  have h1 : 0 ≤ ∑ a : V, if proliferateState x a = migrateState x i j then
      proliferationRate params (x a) (oxygenOf x a) else 0 := Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact proliferationRate_nonneg hp _ _; exact le_rfl]
  have h2 : 0 ≤ ∑ a : V, if deathState x a = migrateState x i j then
      deathRate params (x a) (oxygenOf x a) else 0 := Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact deathRate_nonneg hp _ _; exact le_rfl]
  have h3 : 0 ≤ ∑ a : V, if degradeState x a = migrateState x i j then
      degradationRate params (x a) else 0 := Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact degradationRate_nonneg hp _; exact le_rfl]
  linarith
theorem ctmcGenerator_diag_eq (G : VoxelGrid V) (params : DlcParams)
    (pressureOf oxygenOf : (V → CellState) → V → ℝ) (x : V → CellState) :
    ctmcGenerator G params pressureOf oxygenOf x x =
      - ∑ y ∈ Finset.univ.erase x, ctmcGenerator G params pressureOf oxygenOf x y := by
  have hsum : ∑ y ∈ Finset.univ.erase x, ctmcGenerator G params pressureOf oxygenOf x y =
      ∑ y ∈ Finset.univ.erase x, ctmcOffDiagRate G params (pressureOf x) (oxygenOf x) x y :=
    Finset.sum_congr rfl fun y hy ↦
      ctmcGenerator_offDiag_def G params pressureOf oxygenOf (Finset.ne_of_mem_erase hy).symm
  rw [hsum, sum_erase_ctmcOffDiagRate, ctmcGenerator_diag_def]
theorem ctmcGenerator_row_sum (G : VoxelGrid V) (params : DlcParams)
    (pressureOf oxygenOf : (V → CellState) → V → ℝ) (x : V → CellState) :
    ∑ y : V → CellState, ctmcGenerator G params pressureOf oxygenOf x y = 0 :=
  ProbabilityTheory.sum_jumpRateMatrix_row _ x
theorem ctmcGenerator_mulVec_apply (G : VoxelGrid V) (params : DlcParams)
    (pressureOf oxygenOf : (V → CellState) → V → ℝ) (g : (V → CellState) → ℝ)
    (x : V → CellState) :
    (ctmcGenerator G params pressureOf oxygenOf *ᵥ g) x =
      ProbabilityTheory.jumpGenerator
        (fun a b ↦ ctmcOffDiagRate G params (pressureOf a) (oxygenOf a) a b) g x :=
  ProbabilityTheory.jumpRateMatrix_mulVec_apply _ g x

end Ctmc

/-! ### Concrete 4-voxel instantiation and Table 4.1 parameters -/

/-- Path adjacency on `Fin 4`: `0 - 1 - 2 - 3`. -/
def lineFourAdj (i j : Fin 4) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val
@[simp] theorem lineFourAdj_iff (i j : Fin 4) :
    lineFourAdj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl
instance : DecidableRel lineFourAdj :=
  fun i j ↦ inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

/-- Simple path graph on `Fin 4`. -/
def lineFourGraph : SimpleGraph (Fin 4) where
  Adj := lineFourAdj
  symm := ⟨fun _ _ h ↦ by rcases h with h1 | h2 <;> [exact Or.inr h1; exact Or.inl h2]⟩
  loopless := ⟨fun _ h ↦ by rcases h with h1 | h2 <;> omega⟩
@[simp] theorem lineFourGraph_adj (i j : Fin 4) :
    lineFourGraph.Adj i j ↔ lineFourAdj i j := Iff.rfl

/-- Concrete 4-voxel planar mesh on `EuclideanSpace ℝ (Fin 2)` with uniform edge conductance `50`,
voxel area `1 / 50`, and external boundary `{3}`. -/
noncomputable def lineFourGrid : VoxelGrid (Fin 4) where
  adj := lineFourGraph
  instDecidableAdj := fun i j ↦ inferInstanceAs (Decidable (lineFourAdj i j))
  pos i := !₂[(i : ℝ) / 10, 0]
  conductance i j := if lineFourAdj i j then 50 else 0
  voxelArea _ := 1 / 50
  extBoundary := {3}
@[simp] theorem lineFourGrid_adj : lineFourGrid.adj = lineFourGraph := rfl
@[simp] theorem lineFourGrid_conductance (i j : Fin 4) :
    lineFourGrid.conductance i j = if lineFourAdj i j then 50 else 0 := rfl
@[simp] theorem lineFourGrid_voxelArea (i : Fin 4) : lineFourGrid.voxelArea i = 1 / 50 := rfl
@[simp] theorem lineFourGrid_extBoundary : lineFourGrid.extBoundary = {3} := rfl

theorem isPositiveMesh_lineFourGrid : IsPositiveMesh lineFourGrid := by
  refine ⟨?_, ?_, ?_, ?_, ⟨3, Set.mem_singleton 3⟩⟩
  · intro i j; simp only [lineFourGrid_conductance, lineFourAdj_iff, or_comm]
  · intro i j; dsimp; split_ifs <;> norm_num
  · intro i j; simp only [lineFourGrid_conductance, lineFourGrid_adj, lineFourGraph_adj]
    split_ifs with h <;> [exact iff_of_true (by norm_num) h; exact iff_of_false (by norm_num) h]
  · intro i; norm_num

/-- Table 4.1 (`tab:PDE_parameters_numerical`) DLCM parameters parameterized by `σ`. -/
noncomputable def table41Params (sigma : ℝ) : DlcParams where
  d1 := 1; d2 := 25; lam := 1; cOut := 1; muProl := 1
  muDeath := 1 / 2; muDeg := 1 / 20; kappaProl := 94 / 100; kappaDeath := 93 / 100; sigma := sigma
@[simp] theorem table41Params_d1 (s : ℝ) : (table41Params s).d1 = 1 := rfl
@[simp] theorem table41Params_d2 (s : ℝ) : (table41Params s).d2 = 25 := rfl
@[simp] theorem table41Params_lam (s : ℝ) : (table41Params s).lam = 1 := rfl
@[simp] theorem table41Params_cOut (s : ℝ) : (table41Params s).cOut = 1 := rfl
@[simp] theorem table41Params_muProl (s : ℝ) : (table41Params s).muProl = 1 := rfl
@[simp] theorem table41Params_muDeath (s : ℝ) : (table41Params s).muDeath = 1 / 2 := rfl
@[simp] theorem table41Params_muDeg (s : ℝ) : (table41Params s).muDeg = 1 / 20 := rfl
@[simp] theorem table41Params_kappaProl (s : ℝ) : (table41Params s).kappaProl = 94 / 100 := rfl
@[simp] theorem table41Params_kappaDeath (s : ℝ) : (table41Params s).kappaDeath = 93 / 100 := rfl
@[simp] theorem table41Params_sigma (s : ℝ) : (table41Params s).sigma = s := rfl

/-- Concrete Table 4.1 DLCM parameter instantiation with positive surface tension `σ = 1 / 500`. -/
noncomputable def table41StdParams : DlcParams := table41Params (1 / 500)
theorem table41StdParams_def : table41StdParams = table41Params (1 / 500) := rfl
theorem isPos_table41StdParams : table41StdParams.IsPos := by
  simp only [DlcParams.isPos_iff, table41StdParams_def, table41Params_d1, table41Params_d2,
    table41Params_lam, table41Params_cOut, table41Params_muProl, table41Params_muDeath,
    table41Params_muDeg, table41Params_kappaProl, table41Params_kappaDeath, table41Params_sigma]
  norm_num

/-- Concrete configuration containing `necrotic`, `doubly`, `singly`, and `empty` voxels. -/
def lineFourState : Fin 4 → CellState
  | 0 => .necrotic | 1 => .doubly | 2 => .singly | 3 => .empty
@[simp] theorem lineFourState_zero : lineFourState 0 = .necrotic := rfl
@[simp] theorem lineFourState_one : lineFourState 1 = .doubly := rfl
@[simp] theorem lineFourState_two : lineFourState 2 = .singly := rfl
@[simp] theorem lineFourState_three : lineFourState 3 = .empty := rfl

/-- Exact discrete pressure field on `lineFourGrid` for `lineFourState` (`pExt = 0`, `C = 0`). -/
noncomputable def lineFourPressure : Fin 4 → ℝ
  | 0 => 2 / 50 | 1 => 2 / 50 | 2 => 1 / 50 | 3 => 0
@[simp] theorem lineFourPressure_zero : lineFourPressure 0 = 2 / 50 := rfl
@[simp] theorem lineFourPressure_one : lineFourPressure 1 = 2 / 50 := rfl
@[simp] theorem lineFourPressure_two : lineFourPressure 2 = 1 / 50 := rfl
@[simp] theorem lineFourPressure_three : lineFourPressure 3 = 0 := rfl

/-- Exact discrete oxygen field on `lineFourGrid` for `lineFourState` (`λ = 1`, `c_out = 1`). -/
noncomputable def lineFourOxygen : Fin 4 → ℝ
  | 0 => 9 / 10 | 1 => 9 / 10 | 2 => 47 / 50 | 3 => 1
@[simp] theorem lineFourOxygen_zero : lineFourOxygen 0 = 9 / 10 := rfl
@[simp] theorem lineFourOxygen_one : lineFourOxygen 1 = 9 / 10 := rfl
@[simp] theorem lineFourOxygen_two : lineFourOxygen 2 = 47 / 50 := rfl
@[simp] theorem lineFourOxygen_three : lineFourOxygen 3 = 1 := rfl

theorem isDiscretePressure_lineFour :
    IsDiscretePressure lineFourGrid lineFourState lineFourPressure
      (fun _ ↦ 0) (fun _ ↦ 0) table41StdParams.sigma := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; have hne3 : i ≠ 3 := fun h3 ↦ by simp [h3] at hi
    fin_cases i <;> simp_all [VoxelGrid.discreteLaplacian, Fin.sum_univ_four] <;> norm_num
  · intro i hi; rcases hi with ⟨hempty, -⟩
    have hi3 : i = 3 := by fin_cases i <;> simp_all
    subst hi3; simp
  · intro i hempty hnotb; have hi3 : i = 3 := by fin_cases i <;> simp_all
    subst hi3; exact absurd ⟨rfl, 2, Or.inr rfl, by decide⟩ hnotb
theorem isDiscreteOxygen_lineFour :
    IsDiscreteOxygen lineFourGrid lineFourState lineFourOxygen
      table41StdParams.lam table41StdParams.cOut := by
  refine ⟨?_, ?_⟩
  · intro i hi; have hne3 : i ≠ 3 := fun h3 ↦ hi (by simp [h3])
    fin_cases i <;>
      simp_all [VoxelGrid.discreteLaplacian, Fin.sum_univ_four, table41StdParams_def] <;> norm_num
  · intro i hi; have hi3 : i = 3 := by simpa using hi
    subst hi3; simp [table41StdParams_def]

theorem lineFour_migration_rate_pos :
    0 < movementRate lineFourGrid table41StdParams lineFourState lineFourPressure 1 2 := by
  have hadj : lineFourGrid.adj.Adj 1 2 := Or.inl rfl
  have hflux : darcyFlux lineFourGrid lineFourPressure 1 2 = 1 := by simp [darcyFlux]; norm_num
  rw [movementRate_doubly_to_singly lineFourGrid table41StdParams lineFourState lineFourPressure
    hadj rfl rfl (by linarith), hflux]; norm_num [table41StdParams_def]

theorem lineFour_ctmc_offDiag_pos :
    0 < ctmcGenerator lineFourGrid table41StdParams
      (fun _ ↦ lineFourPressure) (fun _ ↦ lineFourOxygen)
      lineFourState (migrateState lineFourState 1 2) :=
  lt_of_lt_of_le lineFour_migration_rate_pos
    (movementRate_le_ctmcGenerator lineFourGrid isPos_table41StdParams.isNonneg
      (fun _ ↦ lineFourPressure) (fun _ ↦ lineFourOxygen)
      (migrateState_ne_of_movementRate_ne_zero lineFour_migration_rate_pos.ne'))

theorem lineFour_ctmc_row_sum :
    ∑ y : Fin 4 → CellState,
      ctmcGenerator lineFourGrid table41StdParams
        (fun _ ↦ lineFourPressure) (fun _ ↦ lineFourOxygen) lineFourState y = 0 :=
  ctmcGenerator_row_sum _ _ _ _ _

end Papers.arxiv_2309_07889
