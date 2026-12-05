module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Amorim, Miriam Manoel, "Synchrony
   patterns in Laplacian networks", arXiv:2308.09097, https://arxiv.org/abs/2308.09097, DOI:
   https://doi.org/10.1007/s40687-024-00428-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Combinatorics.SpectralGraph.SignedLaplacianInertia
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2308_09097.Defs
public import Papers.arxiv_2308_09097.LaplacianMaps
public import Papers.arxiv_2308_09097.Synchrony
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Homogeneous Six-Cell Network $\tilde{G}_6$ with Sinusoidal and Linear Couplings

Formalization of Section 5.3 of Tiago Amorim and Miriam Manoel, *Synchrony patterns in Laplacian
networks* (`arXiv:2308.09097`, `Laplacian_network.tex`, lines
738–800), proved under standard Lean axioms.

## Main declarations

- **Network, field, Jacobian**: `TildeG6EdgeKind`, `tildeG6Color`, `tildeG6Network`,
  `isBidirected_tildeG6Network`, `isHomogeneous_tildeG6Network`, `tildeG6Field`, `tildeG6Weight`,
  `isAdmissible_tildeG6Field`, `jacobianMatrix_tildeG6Field`, `isLaplacianMap_tildeG6Field`,
  `isLaplacianNetwork_tildeG6Field`.
- **Symmetries, non-exoticity, lattice**: `tildeTau1`, `tildeTau2`, `tildeRho`, `tildeCenter`,
  `cyclePerm`, `mem_autSubgroup_tildeG6Network_iff_ringNetwork`,
  `card_autSubgroup_tildeG6Network`, `autSubgroup_tildeG6Network_eq_closure`,
  `not_isConj_autSubgroup_tildeTau1_tildeTau2`, `tildeTau1_mul_tildeRho_ne_comm`,
  `not_isExotic_tildeG6Network`, `tildeG6_fixedPoint_lattice_inclusions`.
- **Critical-point branches**: `strictMono_add_sin`, `strictMono_two_mul_add_sin`,
  `sin_add_sin_add_two_sin_eq_zero_iff`, `tildeG6Field_eq_zero_on_fix_{tau1,center,tau2}_iff`,
  `tildeG6Field_eq_zero_mem_fix_{tau1,center,tau2}_iff`.
- **Stability dichotomy**: `tildeG6Equilibrium`, `tildeG6EquilibriumEuc`,
  `tildeG6EquilibriumLine`, `tildeG6Cylinder`, `tildeG6FieldEuc`, `tildeG6UnstableVec`,
  `tildeG6Equilibrium_even_inertia`, `tildeG6Equilibrium_odd_inertia`,
  `jacobianMatrix_tildeG6Equilibrium_odd_mulVec_unstableVec`,
  `isSetExpStableOn_univ_tildeG6EquilibriumLine`,
  `isSetAsympStableOn_tildeG6Cylinder_tildeG6EquilibriumLine`,
  `not_isLyapunovStable_tildeG6Equilibrium_of_odd`,
  `not_isSetLyapunovStableOn_univ_tildeG6EquilibriumLine_of_odd`.

## Source correspondence

- Lines 740–763 (network $\tilde{G}_6$, $\phi(\theta)=\sin\theta$, $\psi(\theta)=\theta$, ODE):
  `tildeG6Network`, `isBidirected_tildeG6Network`, `isHomogeneous_tildeG6Network`, `tildeG6Field`,
  `isLaplacianNetwork_tildeG6Field`, `jacobianMatrix_tildeG6Field`.
- Lines 741–744 ($\mathrm{Aut}(\tilde{G}_6)$ generators, order 12, non-conjugacy):
  `card_autSubgroup_tildeG6Network`, `autSubgroup_tildeG6Network_eq_closure`,
  `not_isConj_autSubgroup_tildeTau1_tildeTau2`.
- Line 764 (no exotic synchrony patterns): `not_isExotic_tildeG6Network`.
- Lines 768–771, Diagram `\label{eq:diagram2}`: `mem_fixedPointSet_*_iff`,
  `tildeG6_fixedPoint_lattice_inclusions`.
- Lines 773–797 (critical-point branches): `tildeG6Field_eq_zero_on_fix_{tau1,center,tau2}_iff`,
  `tildeG6Field_eq_zero_mem_fix_{tau1,center,tau2}_iff`.
- Line 798 (even stability / odd instability via Theorem 4.1):
  `tildeG6Equilibrium_even_inertia`, `tildeG6Equilibrium_odd_inertia`,
  `isSetAsympStableOn_tildeG6Cylinder_tildeG6EquilibriumLine`,
  `not_isLyapunovStable_tildeG6Equilibrium_of_odd`,
  `not_isSetLyapunovStableOn_univ_tildeG6EquilibriumLine_of_odd`.

## Formalization Notes

- **Line 742 (`arXiv:2308.09097`)**: The display writes
  $\mathrm{Aut}(\tilde{G}_6) = \mathbb{Z}_2^1 \times \mathbb{Z}_2^2 \times \mathbb{Z}_3$ with
  $\mathbb{Z}_2^1 = \langle(15)(24)\rangle$, $\mathbb{Z}_2^2 = \langle(12)(36)(45)\rangle$, and
  $\mathbb{Z}_3 = \langle(156)(234)\rangle$. They generate $\mathrm{Aut}(\tilde{G}_6)$ of order
  $12$ (`autSubgroup_tildeG6Network_eq_closure`, `card_autSubgroup_tildeG6Network`) and the two
  involutions commute and are non-conjugate (`not_isConj_autSubgroup_tildeTau1_tildeTau2`), but
  $(15)(24)$ inverts $(156)(234)$ (`tildeTau1_mul_tildeRho_ne_comm`, `tildeTau1_conj_tildeRho`),
  so $\mathrm{Aut}(\tilde{G}_6) \cong D_6 \cong S_3 \times \mathbb{Z}_2$ is non-abelian with
  central involution $(14)(25)(36) = (15)(24)(12)(36)(45)$.
- **Line 777 (`arXiv:2308.09097`)**: $\dot{x}_6 = 0$ at $(0, a, b, a, 0, c)$ gives
  $-2c + 2\sin(a - c) = 0$ ($\sin(a - c) = c$); line 777 drops the factor $2$ before
  $\sin(a - c)$, while line 780 uses $a = c + \arcsin c$, matching $\sin(a - c) = c$.
-/

@[expose] public section

namespace Papers.arxiv_2308_09097

/-! ### 1. The Homogeneous Network $\tilde{G}_6$, Vector Field, and Jacobian Laplacian -/

section NetworkAndVectorField

/-- The two coupling edge types of $\tilde{G}_6$: `continuous` (sinusoidal coupling
$\phi(\theta) = \sin\theta$) and `dashed` (linear coupling $\psi(\theta) = \theta$). -/
inductive TildeG6EdgeKind where
  | continuous
  | dashed
  deriving DecidableEq, Repr

instance instFintypeTildeG6EdgeKind : Fintype TildeG6EdgeKind where
  elems := {.continuous, .dashed}
  complete x := by cases x <;> simp

/-- Edge coloring of $\tilde{G}_6$ on `Fin 6` (`0`-indexed cells `0..5` corresponding to paper
cells `1..6`): `continuous` on the 6-cycle `0 - 1 - 5 - 3 - 4 - 2 - 0` and `dashed` on the two
disjoint triangles `{0, 4, 5}` and `{1, 2, 3}`. -/
def tildeG6Color (i j : Fin 6) : Option TildeG6EdgeKind :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 5 | 5, 1 | 2, 4 | 4, 2 | 3, 4 | 4, 3 | 3, 5 | 5, 3 =>
    some .continuous
  | 0, 4 | 4, 0 | 0, 5 | 5, 0 | 4, 5 | 5, 4 | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2 =>
    some .dashed
  | _, _ => none

/-- `tildeG6Color` has no self-loops. -/
theorem tildeG6Color_loopless (c : Fin 6) : tildeG6Color c c = none := by decide +revert

/-- `tildeG6Color` is symmetric in its two cell arguments. -/
theorem tildeG6Color_symm (c d : Fin 6) : tildeG6Color c d = tildeG6Color d c := by decide +revert

/-- The six-cell coupled cell network $\tilde{G}_6$ with two symmetric coupling types. -/
def tildeG6Network : CoupledCellNetwork (Fin 6) :=
  CoupledCellNetwork.ofEdgeColoring tildeG6Color tildeG6Color_loopless

/-- Defining equation for `tildeG6Network`. -/
theorem tildeG6Network_def :
    tildeG6Network = CoupledCellNetwork.ofEdgeColoring tildeG6Color tildeG6Color_loopless := rfl

@[simp, grind =]
theorem tildeG6Network_edge (c d : Fin 6) :
    tildeG6Network.edge c d ↔ (tildeG6Color c d).isSome := Iff.rfl

/-- $\tilde{G}_6$ is bidirected. -/
theorem isBidirected_tildeG6Network : tildeG6Network.IsBidirected :=
  CoupledCellNetwork.isBidirected_ofEdgeColoring tildeG6Color tildeG6Color_symm
    tildeG6Color_loopless

/-- $\tilde{G}_6$ is homogeneous: every cell receives two `continuous` inputs and two `dashed`
inputs. -/
theorem isHomogeneous_tildeG6Network : tildeG6Network.IsHomogeneous :=
  (CoupledCellNetwork.isHomogeneous_ofEdgeColoring_iff tildeG6Color tildeG6Color_loopless).mpr
    (by decide)

/-- The concrete two-coupling ODE vector field on $\tilde{G}_6$ with $\phi(\theta) = \sin\theta$
on `continuous` edges and $\psi(\theta) = \theta$ on `dashed` edges. -/
noncomputable def tildeG6Field (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![Real.sin (x 1 - x 0) + Real.sin (x 2 - x 0) + x 4 + x 5 - 2 * x 0,
    Real.sin (x 0 - x 1) + Real.sin (x 5 - x 1) + x 2 + x 3 - 2 * x 1,
    Real.sin (x 0 - x 2) + Real.sin (x 4 - x 2) + x 1 + x 3 - 2 * x 2,
    Real.sin (x 4 - x 3) + Real.sin (x 5 - x 3) + x 1 + x 2 - 2 * x 3,
    Real.sin (x 2 - x 4) + Real.sin (x 3 - x 4) + x 0 + x 5 - 2 * x 4,
    Real.sin (x 1 - x 5) + Real.sin (x 3 - x 5) + x 0 + x 4 - 2 * x 5]

/-- Defining equation for `tildeG6Field`. -/
theorem tildeG6Field_def (x : Fin 6 → ℝ) :
    tildeG6Field x =
      ![Real.sin (x 1 - x 0) + Real.sin (x 2 - x 0) + x 4 + x 5 - 2 * x 0,
        Real.sin (x 0 - x 1) + Real.sin (x 5 - x 1) + x 2 + x 3 - 2 * x 1,
        Real.sin (x 0 - x 2) + Real.sin (x 4 - x 2) + x 1 + x 3 - 2 * x 2,
        Real.sin (x 4 - x 3) + Real.sin (x 5 - x 3) + x 1 + x 2 - 2 * x 3,
        Real.sin (x 2 - x 4) + Real.sin (x 3 - x 4) + x 0 + x 5 - 2 * x 4,
        Real.sin (x 1 - x 5) + Real.sin (x 3 - x 5) + x 0 + x 4 - 2 * x 5] := rfl

@[simp] theorem tildeG6Field_apply_zero (x : Fin 6 → ℝ) :
    tildeG6Field x 0 = Real.sin (x 1 - x 0) + Real.sin (x 2 - x 0) + x 4 + x 5 - 2 * x 0 := rfl

@[simp] theorem tildeG6Field_apply_one (x : Fin 6 → ℝ) :
    tildeG6Field x 1 = Real.sin (x 0 - x 1) + Real.sin (x 5 - x 1) + x 2 + x 3 - 2 * x 1 := rfl

@[simp] theorem tildeG6Field_apply_two (x : Fin 6 → ℝ) :
    tildeG6Field x 2 = Real.sin (x 0 - x 2) + Real.sin (x 4 - x 2) + x 1 + x 3 - 2 * x 2 := rfl

@[simp] theorem tildeG6Field_apply_three (x : Fin 6 → ℝ) :
    tildeG6Field x 3 = Real.sin (x 4 - x 3) + Real.sin (x 5 - x 3) + x 1 + x 2 - 2 * x 3 := rfl

@[simp] theorem tildeG6Field_apply_four (x : Fin 6 → ℝ) :
    tildeG6Field x 4 = Real.sin (x 2 - x 4) + Real.sin (x 3 - x 4) + x 0 + x 5 - 2 * x 4 := rfl

@[simp] theorem tildeG6Field_apply_five (x : Fin 6 → ℝ) :
    tildeG6Field x 5 = Real.sin (x 1 - x 5) + Real.sin (x 3 - x 5) + x 0 + x 4 - 2 * x 5 := rfl

private noncomputable def tildeG6EdgeTerm (k : Option TildeG6EdgeKind) (θ : ℝ) : ℝ :=
  match k with
  | some .continuous => Real.sin θ
  | some .dashed => θ
  | none => 0

private lemma tildeG6Field_eq_sum (x : Fin 6 → ℝ) (i : Fin 6) :
    tildeG6Field x i = ∑ j : Fin 6, tildeG6EdgeTerm (tildeG6Color j i) (x j - x i) := by
  fin_cases i <;> simp [Fin.sum_univ_six, tildeG6Color, tildeG6EdgeTerm] <;> ring

private lemma tildeG6Field_eq_sum_inputSet (x : Fin 6 → ℝ) (c : Fin 6)
    [Fintype (tildeG6Network.InputSet c)] :
    tildeG6Field x c =
      ∑ e : tildeG6Network.InputSet c,
        tildeG6EdgeTerm (tildeG6Color e.1.1.1 c) (x e.1.1.1 - x c) := by
  classical
  rw [tildeG6Field_eq_sum]
  let s := Finset.univ.filter fun j : Fin 6 ↦ tildeG6Network.edge j c
  have hzero :
      ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ ¬ tildeG6Network.edge j c),
        tildeG6EdgeTerm (tildeG6Color j c) (x j - x c) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp hj).2, tildeG6EdgeTerm]
  have hs : (∑ j : Fin 6, tildeG6EdgeTerm (tildeG6Color j c) (x j - x c)) =
      ∑ j : s, tildeG6EdgeTerm (tildeG6Color j.1 c) (x j.1 - x c) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin 6 ↦ tildeG6Network.edge j c), hzero, add_zero,
      ← Finset.sum_coe_sort s fun j ↦ tildeG6EdgeTerm (tildeG6Color j c) (x j - x c)]
  let heq : tildeG6Network.InputSet c ≃ s :=
    (tildeG6Network.inputSetEquiv c).trans (Equiv.subtypeEquivRight fun j ↦ by simp [s])
  rw [hs]
  exact (Fintype.sum_equiv heq _ _
    fun e ↦ by simp [heq]).symm

/-- `tildeG6Field` is a $\tilde{G}_6$-admissible map. -/
theorem isAdmissible_tildeG6Field : tildeG6Network.IsAdmissible tildeG6Field := by
  classical
  let _ : ∀ u : Fin 6, Fintype (tildeG6Network.InputSet u) := fun _ ↦ Fintype.ofFinite _
  rw [CoupledCellNetwork.isAdmissible_iff]
  refine ⟨fun c x y hxc hin ↦ ?_, fun c d β x y hxcd hin ↦ ?_⟩
  · rw [tildeG6Field_eq_sum_inputSet, tildeG6Field_eq_sum_inputSet]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hin e, hxc]
  · rw [tildeG6Field_eq_sum_inputSet, tildeG6Field_eq_sum_inputSet]
    refine Fintype.sum_equiv β.toEquiv _ _ fun e ↦ ?_
    have hrel : tildeG6Color (β e).1.1.1 (β e).1.1.2 = tildeG6Color e.1.1.1 e.1.1.2 := β.rel_edge e
    rw [(β e).2, e.2] at hrel; rw [← hrel, hin e, hxcd]

/-- Symmetric state-dependent edge-weight matrix `tildeG6Weight x` of the Jacobian of
`tildeG6Field`: `cos (x j - x i)` on `continuous` edges, `1` on `dashed` edges, and `0`
elsewhere. -/
noncomputable def tildeG6Weight (x : Fin 6 → ℝ) (i j : Fin 6) : ℝ :=
  match tildeG6Color i j with
  | some .continuous => Real.cos (x j - x i)
  | some .dashed => 1
  | none => 0

/-- Defining equation for `tildeG6Weight`. -/
theorem tildeG6Weight_def (x : Fin 6 → ℝ) (i j : Fin 6) :
    tildeG6Weight x i j =
      match tildeG6Color i j with
      | some .continuous => Real.cos (x j - x i)
      | some .dashed => 1
      | none => 0 := rfl

@[simp]
theorem tildeG6Weight_diag (x : Fin 6 → ℝ) (i : Fin 6) : tildeG6Weight x i i = 0 := by
  simp [tildeG6Weight, tildeG6Color_loopless]

/-- `tildeG6Weight x` is symmetric in `i` and `j`. -/
theorem tildeG6Weight_symm (x : Fin 6 → ℝ) (i j : Fin 6) :
    tildeG6Weight x i j = tildeG6Weight x j i := by
  dsimp only [tildeG6Weight]; rw [tildeG6Color_symm i j]
  rcases tildeG6Color j i with _ | ⟨_ | _⟩ <;> [rfl; rw [← Real.cos_neg, neg_sub]; rfl]

private lemma hasFDerivAt_tildeG6Field_coord (x : Fin 6 → ℝ) (i : Fin 6) :
    HasFDerivAt (fun y : Fin 6 → ℝ ↦ tildeG6Field y i)
      (∑ j : Fin 6,
        tildeG6Weight x i j •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i)) x := by
  rw [show (fun y : Fin 6 → ℝ ↦ tildeG6Field y i) =
      fun y ↦ ∑ j : Fin 6, tildeG6EdgeTerm (tildeG6Color j i) (y j - y i) from
    funext fun y ↦ tildeG6Field_eq_sum y i]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  let proj : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ := fun m ↦ ContinuousLinearMap.proj m
  have hL : HasFDerivAt (fun y : Fin 6 → ℝ ↦ y j - y i) (proj j - proj i) x :=
    (proj j - proj i).hasFDerivAt
  dsimp only [tildeG6Weight]; rw [tildeG6Color_symm j i]
  cases tildeG6Color i j with
  | none => simpa [tildeG6EdgeTerm] using hasFDerivAt_const (0 : ℝ) x
  | some k => cases k with
    | continuous => exact (Real.hasDerivAt_sin (x j - x i)).comp_hasFDerivAt x hL
    | dashed => simpa [tildeG6EdgeTerm, proj] using hL

/-- The coordinate Jacobian of `tildeG6Field` at `x` equals the signed graph Laplacian
`Matrix.signedGraphLaplacian (tildeG6Weight x)`. -/
theorem jacobianMatrix_tildeG6Field (x : Fin 6 → ℝ) :
    jacobianMatrix tildeG6Field x = Matrix.signedGraphLaplacian (tildeG6Weight x) := by
  ext i j
  rw [jacobianMatrix_apply, (hasFDerivAt_tildeG6Field_coord x i).fderiv,
    FunLike.coe_sum, Finset.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.signedGraphLaplacian_apply_diag, Finset.sum_erase_eq_sub (Finset.mem_univ i),
      tildeG6Weight_diag, sub_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp
    · simp [smul_apply, sub_apply, Pi.single_eq_of_ne hki]
  · rw [Matrix.signedGraphLaplacian_apply_ne _ hij, Finset.sum_eq_single j]
    · simp [smul_apply, sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij]
    · intro k _ hkj; simp [smul_apply, sub_apply, Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- `tildeG6Field` is $C^\infty$ smooth. -/
theorem contDiff_tildeG6Field {n : WithTop ℕ∞} : ContDiff ℝ n tildeG6Field := by
  rw [contDiff_pi]; intro i
  rw [show (fun y : Fin 6 → ℝ ↦ tildeG6Field y i) =
      fun y ↦ ∑ j : Fin 6, tildeG6EdgeTerm (tildeG6Color j i) (y j - y i) from
    funext fun y ↦ tildeG6Field_eq_sum y i]
  refine ContDiff.sum fun j _ ↦ ?_
  have hdiff : ContDiff ℝ n (fun y : Fin 6 → ℝ ↦ y j - y i) :=
    (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) j).sub (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) i)
  rcases tildeG6Color j i with _ | ⟨_ | _⟩
  · exact contDiff_const
  · exact Real.contDiff_sin.comp hdiff
  · exact hdiff

/-- `tildeG6Field` is a Laplacian map. -/
theorem isLaplacianMap_tildeG6Field : IsLaplacianMap tildeG6Field :=
  (isLaplacianMap_iff _).mpr ⟨contDiff_tildeG6Field, fun x ↦ by
    rw [jacobianMatrix_tildeG6Field]
    exact Matrix.isLaplacian_signedGraphLaplacian (tildeG6Weight_symm x)⟩

/-- `(tildeG6Network, tildeG6Field)` is a Laplacian network. -/
theorem isLaplacianNetwork_tildeG6Field : tildeG6Network.IsLaplacianNetwork tildeG6Field :=
  ⟨isBidirected_tildeG6Network, isAdmissible_tildeG6Field, isLaplacianMap_tildeG6Field⟩

/-- The sum of all six components of `tildeG6Field x` vanishes identically. -/
@[simp]
theorem sum_tildeG6Field (x : Fin 6 → ℝ) : ∑ i : Fin 6, tildeG6Field x i = 0 := by
  have hs (a b : ℝ) : Real.sin (a - b) = -Real.sin (b - a) := by rw [← Real.sin_neg, neg_sub]
  simp only [Fin.sum_univ_six, tildeG6Field_apply_zero, tildeG6Field_apply_one,
    tildeG6Field_apply_two, tildeG6Field_apply_three, tildeG6Field_apply_four,
    tildeG6Field_apply_five, hs (x 0) (x 1), hs (x 0) (x 2), hs (x 1) (x 5), hs (x 2) (x 4),
    hs (x 3) (x 4), hs (x 3) (x 5)]
  linarith

end NetworkAndVectorField

/-! ### 2. Automorphism Group $\mathrm{Aut}(\tilde{G}_6)$, Non-Exoticity, and Lattice -/

section SymmetryAndLattice

/-- Reflection $\tau_1 = (15)(24)$ (`0`-indexed: `(0 4)(1 3)`). -/
def tildeTau1 : Equiv.Perm (Fin 6) := Equiv.swap 0 4 * Equiv.swap 1 3

/-- Reflection $\tau_2 = (12)(36)(45)$ (`0`-indexed: `(0 1)(2 5)(3 4)`). -/
def tildeTau2 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 5 * Equiv.swap 3 4

/-- Three-fold rotation $\rho = (156)(234)$ (`0`-indexed: `(0 4 5)(1 2 3)`). -/
def tildeRho : Equiv.Perm (Fin 6) :=
  (Equiv.swap 0 4 * Equiv.swap 4 5) * (Equiv.swap 1 2 * Equiv.swap 2 3)

/-- Central antipodal involution $(14)(25)(36)$ (`0`-indexed: `(0 3)(1 4)(2 5)`). -/
def tildeCenter : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5

/-- Relabeling involution `(2 5)` mapping the standard 6-cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` of
`ringNetwork 6` onto the `continuous` 6-cycle `0 - 1 - 5 - 3 - 4 - 2 - 0` of $\tilde{G}_6$. -/
def cyclePerm : Equiv.Perm (Fin 6) := Equiv.swap 2 5

/-- Defining equation for `tildeTau1`. -/
theorem tildeTau1_def : tildeTau1 = Equiv.swap 0 4 * Equiv.swap 1 3 := rfl
/-- Defining equation for `tildeTau2`. -/
theorem tildeTau2_def : tildeTau2 = Equiv.swap 0 1 * Equiv.swap 2 5 * Equiv.swap 3 4 := rfl
/-- Defining equation for `tildeRho`. -/
theorem tildeRho_def :
    tildeRho = (Equiv.swap 0 4 * Equiv.swap 4 5) * (Equiv.swap 1 2 * Equiv.swap 2 3) := rfl
/-- Defining equation for `tildeCenter`. -/
theorem tildeCenter_def : tildeCenter = Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5 := rfl
/-- Defining equation for `cyclePerm`. -/
theorem cyclePerm_def : cyclePerm = Equiv.swap 2 5 := rfl

/-- `tildeCenter` equals the commuting product `tildeTau1 * tildeTau2`. -/
theorem tildeTau1_mul_tildeTau2 : tildeTau1 * tildeTau2 = tildeCenter :=
  Equiv.ext fun x ↦ by fin_cases x <;> decide

/-- `tildeTau1` and `tildeTau2` commute. -/
theorem tildeTau2_mul_tildeTau1 : tildeTau2 * tildeTau1 = tildeCenter :=
  Equiv.ext fun x ↦ by fin_cases x <;> decide

/-- Non-commutativity witness: `tildeTau1` and `tildeRho` do not commute, showing that
$\mathrm{Aut}(\tilde{G}_6)$ is non-abelian rather than an internal direct product
$\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_3$. -/
theorem tildeTau1_mul_tildeRho_ne_comm : tildeTau1 * tildeRho ≠ tildeRho * tildeTau1 := by
  intro h; have h0 := Equiv.congr_fun h 0; revert h0; decide

/-- `tildeTau1` conjugates `tildeRho` to its inverse `tildeRho⁻¹`. -/
theorem tildeTau1_conj_tildeRho : tildeTau1 * tildeRho * tildeTau1⁻¹ = tildeRho⁻¹ :=
  Equiv.ext fun x ↦ by fin_cases x <;> decide

/-- `tildeTau1` is an automorphism of $\tilde{G}_6$. -/
theorem isAut_tildeTau1 : tildeG6Network.IsAut tildeTau1 :=
  (CoupledCellNetwork.isAut_ofEdgeColoring_iff tildeG6Color tildeG6Color_loopless tildeTau1).mpr
    (by decide)

/-- `tildeTau2` is an automorphism of $\tilde{G}_6$. -/
theorem isAut_tildeTau2 : tildeG6Network.IsAut tildeTau2 :=
  (CoupledCellNetwork.isAut_ofEdgeColoring_iff tildeG6Color tildeG6Color_loopless tildeTau2).mpr
    (by decide)

/-- `tildeRho` is an automorphism of $\tilde{G}_6$. -/
theorem isAut_tildeRho : tildeG6Network.IsAut tildeRho :=
  (CoupledCellNetwork.isAut_ofEdgeColoring_iff tildeG6Color tildeG6Color_loopless tildeRho).mpr
    (by decide)

/-- `tildeCenter` is an automorphism of $\tilde{G}_6$. -/
theorem isAut_tildeCenter : tildeG6Network.IsAut tildeCenter :=
  (CoupledCellNetwork.isAut_ofEdgeColoring_iff tildeG6Color tildeG6Color_loopless tildeCenter).mpr
    (by decide)

/-- `tildeTau1` belongs to `tildeG6Network.autSubgroup`. -/
theorem tildeTau1_mem_autSubgroup : tildeTau1 ∈ tildeG6Network.autSubgroup := isAut_tildeTau1
/-- `tildeTau2` belongs to `tildeG6Network.autSubgroup`. -/
theorem tildeTau2_mem_autSubgroup : tildeTau2 ∈ tildeG6Network.autSubgroup := isAut_tildeTau2
/-- `tildeRho` belongs to `tildeG6Network.autSubgroup`. -/
theorem tildeRho_mem_autSubgroup : tildeRho ∈ tildeG6Network.autSubgroup := isAut_tildeRho
/-- `tildeCenter` belongs to `tildeG6Network.autSubgroup`. -/
theorem tildeCenter_mem_autSubgroup :
    tildeCenter ∈ tildeG6Network.autSubgroup := isAut_tildeCenter

private lemma tildeG6Color_cyclePerm_continuous_iff (u v : Fin 6) :
    tildeG6Color (cyclePerm u) (cyclePerm v) = some .continuous ↔
      (SimpleGraph.cycleGraph 6).Adj u v := by decide +revert

private lemma tildeG6Color_cyclePerm_rotPerm (s u v : Fin 6) :
    tildeG6Color (cyclePerm u) (cyclePerm v) =
      tildeG6Color (cyclePerm (rotPerm s u)) (cyclePerm (rotPerm s v)) := by decide +revert

private lemma tildeG6Color_cyclePerm_reflPerm (a u v : Fin 6) :
    tildeG6Color (cyclePerm u) (cyclePerm v) =
      tildeG6Color (cyclePerm (reflPerm a u)) (cyclePerm (reflPerm a v)) := by decide +revert

/-- Conjugation by `cyclePerm` identifies `tildeG6Network.autSubgroup` with
`(ringNetwork 6).autSubgroup`. -/
theorem mem_autSubgroup_tildeG6Network_iff_ringNetwork (γ : Equiv.Perm (Fin 6)) :
    γ ∈ tildeG6Network.autSubgroup ↔
      cyclePerm.symm * γ * cyclePerm ∈ (ringNetwork 6).autSubgroup := by
  rw [CoupledCellNetwork.mem_autSubgroup_iff, CoupledCellNetwork.mem_autSubgroup_iff,
    tildeG6Network_def, CoupledCellNetwork.isAut_ofEdgeColoring_iff,
    ringNetwork_def, CoupledCellNetwork.isAut_ofSimpleGraph_iff]
  refine ⟨fun h u v ↦ ?_, fun h c d ↦ ?_⟩
  · rw [← tildeG6Color_cyclePerm_continuous_iff, ← tildeG6Color_cyclePerm_continuous_iff]
    simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
    rw [h (cyclePerm u) (cyclePerm v)]
  · have hDih := (isAut_ringNetwork_iff (by decide : 3 ≤ 6) _).mp
      ((CoupledCellNetwork.isAut_ofSimpleGraph_iff _ _).mpr h)
    conv_lhs => rw [← cyclePerm.apply_symm_apply c, ← cyclePerm.apply_symm_apply d]
    conv_rhs =>
      rw [show γ c = cyclePerm ((cyclePerm.symm * γ * cyclePerm) (cyclePerm.symm c)) by
          simp [Equiv.Perm.mul_apply],
        show γ d = cyclePerm ((cyclePerm.symm * γ * cyclePerm) (cyclePerm.symm d)) by
          simp [Equiv.Perm.mul_apply]]
    rcases hDih with ⟨s, hs⟩ | ⟨a, ha⟩
    · rw [hs]; exact tildeG6Color_cyclePerm_rotPerm s _ _
    · rw [ha]; exact tildeG6Color_cyclePerm_reflPerm a _ _

/-- Group isomorphism `tildeG6Network.autSubgroup ≃* (ringNetwork 6).autSubgroup` induced by
conjugation with `cyclePerm`. -/
noncomputable def autSubgroupMulEquivRingSix :
    tildeG6Network.autSubgroup ≃* (ringNetwork 6).autSubgroup := by
  let conj : Equiv.Perm (Fin 6) ≃* Equiv.Perm (Fin 6) :=
    { toFun := fun γ ↦ cyclePerm.symm * γ * cyclePerm
      invFun := fun δ ↦ cyclePerm * δ * cyclePerm.symm
      left_inv := fun γ ↦ Equiv.ext fun x ↦ by simp [Equiv.Perm.mul_apply]
      right_inv := fun δ ↦ Equiv.ext fun x ↦ by simp [Equiv.Perm.mul_apply]
      map_mul' := fun γ₁ γ₂ ↦ Equiv.ext fun x ↦ by simp [Equiv.Perm.mul_apply] }
  have hmap : tildeG6Network.autSubgroup.map conj.toMonoidHom = (ringNetwork 6).autSubgroup := by
    ext δ; simp only [Subgroup.mem_map]
    refine ⟨fun ⟨γ, hγ, heq⟩ ↦ heq ▸ (mem_autSubgroup_tildeG6Network_iff_ringNetwork γ).mp hγ,
      fun hδ ↦ ⟨conj.symm δ, (mem_autSubgroup_tildeG6Network_iff_ringNetwork _).mpr ?_,
        conj.apply_symm_apply δ⟩⟩
    rwa [show cyclePerm.symm * conj.symm δ * cyclePerm = δ from
      Equiv.ext fun x ↦ by simp [conj, Equiv.Perm.mul_apply]]
  exact (tildeG6Network.autSubgroup.equivMapOfInjective conj.toMonoidHom conj.injective).trans
    (MulEquiv.subgroupCongr hmap)

/-- The automorphism group $\mathrm{Aut}(\tilde{G}_6)$ has cardinality $12$. -/
theorem card_autSubgroup_tildeG6Network : Nat.card tildeG6Network.autSubgroup = 12 := by
  rw [Nat.card_congr autSubgroupMulEquivRingSix.toEquiv,
    card_autSubgroup_ringNetwork (by decide : 3 ≤ 6)]

/-- $\mathrm{Aut}(\tilde{G}_6)$ is generated by `tildeTau1`, `tildeTau2`, and `tildeRho`. -/
theorem autSubgroup_tildeG6Network_eq_closure :
    tildeG6Network.autSubgroup = Subgroup.closure {tildeTau1, tildeTau2, tildeRho} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · intro γ hγ
    have hRing := (mem_autSubgroup_tildeG6Network_iff_ringNetwork γ).mp hγ
    rw [autSubgroup_ringNetwork_eq_dihedralSubgroup (by decide : 3 ≤ 6),
      dihedralSubgroup_eq_closure 6] at hRing
    let H := Subgroup.closure ({tildeTau1, tildeTau2, tildeRho} : Set (Equiv.Perm (Fin 6)))
    have hrot : cyclePerm * rotPerm (1 : Fin 6) * cyclePerm.symm ∈ H := by
      rw [show cyclePerm * rotPerm (1 : Fin 6) * cyclePerm.symm =
        tildeTau1 * tildeTau2 * tildeRho from Equiv.ext fun x ↦ by revert x; decide]
      exact H.mul_mem (H.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
    have hrefl : cyclePerm * reflPerm (0 : Fin 6) * cyclePerm.symm ∈ H := by
      rw [show cyclePerm * reflPerm (0 : Fin 6) * cyclePerm.symm = tildeRho⁻¹ * tildeTau1
        from Equiv.ext fun x ↦ by revert x; decide]
      exact H.mul_mem (H.inv_mem (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))
    have hcl : ∀ δ ∈ Subgroup.closure {rotPerm (1 : Fin 6), reflPerm (0 : Fin 6)},
        cyclePerm * δ * cyclePerm.symm ∈ H := fun δ hδ ↦ by
      refine Subgroup.closure_induction
        (p := fun δ _ ↦ cyclePerm * δ * cyclePerm.symm ∈ H) ?_ ?_ ?_ ?_ hδ
      · rintro _ (rfl | h)
        · exact hrot
        · rwa [Set.mem_singleton_iff.mp h]
      · rw [show cyclePerm * 1 * cyclePerm.symm = 1 from
          Equiv.ext fun x ↦ by simp [Equiv.Perm.mul_apply]]
        exact H.one_mem
      · intro δ₁ δ₂ _ _ h₁ h₂
        rw [show cyclePerm * (δ₁ * δ₂) * cyclePerm.symm =
          (cyclePerm * δ₁ * cyclePerm.symm) * (cyclePerm * δ₂ * cyclePerm.symm) from
          Equiv.ext fun x ↦ by simp [Equiv.Perm.mul_apply]]
        exact H.mul_mem h₁ h₂
      · intro δ _ h
        rw [show cyclePerm * δ⁻¹ * cyclePerm.symm = (cyclePerm * δ * cyclePerm.symm)⁻¹ from
          Equiv.ext fun x ↦ by fin_cases x <;> simp [Equiv.Perm.mul_apply, cyclePerm]]
        exact H.inv_mem h
    have hK := hcl _ hRing
    rwa [show cyclePerm * (cyclePerm.symm * γ * cyclePerm) * cyclePerm.symm = γ from
      Equiv.ext fun x ↦ by simp [Equiv.Perm.mul_apply]] at hK
  · rintro γ (rfl | rfl | rfl)
    · exact tildeTau1_mem_autSubgroup
    · exact tildeTau2_mem_autSubgroup
    · exact tildeRho_mem_autSubgroup

private lemma tildeCenter_comm_rotPerm (s x : Fin 6) :
    (tildeCenter * (cyclePerm * rotPerm s * cyclePerm.symm)) x =
      ((cyclePerm * rotPerm s * cyclePerm.symm) * tildeCenter) x := by decide +revert

private lemma tildeCenter_comm_reflPerm (a x : Fin 6) :
    (tildeCenter * (cyclePerm * reflPerm a * cyclePerm.symm)) x =
      ((cyclePerm * reflPerm a * cyclePerm.symm) * tildeCenter) x := by decide +revert

/-- `tildeCenter` commutes with every automorphism of $\tilde{G}_6$. -/
theorem tildeCenter_mul_comm_of_mem_autSubgroup {γ : Equiv.Perm (Fin 6)}
    (hγ : γ ∈ tildeG6Network.autSubgroup) : tildeCenter * γ = γ * tildeCenter := by
  have hRing := (mem_autSubgroup_tildeG6Network_iff_ringNetwork γ).mp hγ
  rw [autSubgroup_ringNetwork_eq_dihedralSubgroup (by decide : 3 ≤ 6),
    mem_dihedralSubgroup_iff, isDihedralPerm_iff] at hRing
  have conj_eq (δ : Equiv.Perm (Fin 6)) (h : cyclePerm.symm * γ * cyclePerm = δ) :
      γ = cyclePerm * δ * cyclePerm.symm := by
    rw [← h]; exact Equiv.ext fun x ↦ by simp [Equiv.Perm.mul_apply]
  rcases hRing with ⟨s, hs⟩ | ⟨a, ha⟩
  · rw [conj_eq _ hs]; exact Equiv.ext (tildeCenter_comm_rotPerm s)
  · rw [conj_eq _ ha]; exact Equiv.ext (tildeCenter_comm_reflPerm a)

/-- `tildeTau1` and `tildeTau2` are not conjugate in `tildeG6Network.autSubgroup`. -/
theorem not_isConj_autSubgroup_tildeTau1_tildeTau2 :
    ¬ IsConj (⟨tildeTau1, tildeTau1_mem_autSubgroup⟩ : tildeG6Network.autSubgroup)
        ⟨tildeTau2, tildeTau2_mem_autSubgroup⟩ := by
  rw [isConj_iff]; rintro ⟨g, hg⟩
  have hperm : g.1 * tildeTau1 * g.1⁻¹ = tildeTau2 := congrArg Subtype.val hg
  have hfix : tildeTau2 (g.1 2) = g.1 2 := by
    rw [← hperm]; simp [Equiv.Perm.mul_apply, (by decide : tildeTau1 2 = 2)]
  exact (by decide : ∀ y : Fin 6, tildeTau2 y ≠ y) (g.1 2) hfix

/-- $\tilde{G}_6$ admits no exotic synchrony patterns: every balanced equivalence relation on
`tildeG6Network` is the orbit relation of a subgroup of $\mathrm{Aut}(\tilde{G}_6)$. -/
theorem not_isExotic_tildeG6Network (R : Setoid (Fin 6)) : ¬ tildeG6Network.IsExotic R := by
  by_cases hbal : tildeG6Network.IsBalanced R
  · rw [CoupledCellNetwork.not_isExotic_iff_forall_exists_aut hbal]; classical
    let R' : Setoid (Fin 6) := R.comap cyclePerm
    have hbal_col := (CoupledCellNetwork.isBalanced_ofEdgeColoring_iff tildeG6Color
      tildeG6Color_loopless R).mp hbal
    have hbal_ring : (ringNetwork 6).IsBalanced R' := by
      rw [ringNetwork_def, CoupledCellNetwork.isBalanced_ofSimpleGraph_iff]
      intro c d hcd u
      have hbij (w : Fin 6) :
          (Finset.univ.filter fun v : Fin 6 ↦
            (SimpleGraph.cycleGraph 6).Adj v w ∧ R'.r v u).card =
            (Finset.univ.filter fun v : Fin 6 ↦
              tildeG6Color v (cyclePerm w) = some .continuous ∧ R.r v (cyclePerm u)).card := by
        refine Finset.card_bij (fun v _ ↦ cyclePerm v) (fun v hv ↦ ?_)
          (fun _ _ _ _ h ↦ cyclePerm.injective h) fun v hv ↦ ?_
        · rcases Finset.mem_filter.mp hv with ⟨_, hadj, hr⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (tildeG6Color_cyclePerm_continuous_iff v w).mpr hadj, hr⟩
        · rcases Finset.mem_filter.mp hv with ⟨_, hcol, hr⟩
          refine ⟨cyclePerm.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
            cyclePerm.apply_symm_apply v⟩
          · rwa [← tildeG6Color_cyclePerm_continuous_iff, cyclePerm.apply_symm_apply]
          · change R.r (cyclePerm (cyclePerm.symm v)) (cyclePerm u)
            rwa [cyclePerm.apply_symm_apply]
      rw [hbij c, hbij d, hbal_col (cyclePerm c) (cyclePerm d) hcd .continuous (cyclePerm u)]
    intro c d hcd
    have hcd' : R'.r (cyclePerm.symm c) (cyclePerm.symm d) := by
      change R.r (cyclePerm (cyclePerm.symm c)) (cyclePerm (cyclePerm.symm d))
      rwa [cyclePerm.apply_symm_apply, cyclePerm.apply_symm_apply]
    obtain ⟨δ, hDih, hpres, hδcd⟩ :=
      exists_dihedralPerm_of_isBalanced_ringNetwork (by decide : 3 ≤ 6) hbal_ring hcd'
    let γ : Equiv.Perm (Fin 6) := cyclePerm * δ * cyclePerm.symm
    have hAut : tildeG6Network.IsAut γ := by
      rw [← CoupledCellNetwork.mem_autSubgroup_iff,
        mem_autSubgroup_tildeG6Network_iff_ringNetwork,
        show cyclePerm.symm * γ * cyclePerm = δ from
          Equiv.ext fun x ↦ by simp [γ, Equiv.Perm.mul_apply],
        CoupledCellNetwork.mem_autSubgroup_iff, isAut_ringNetwork_iff (by decide : 3 ≤ 6)]
      exact hDih
    refine ⟨γ, hAut, fun x ↦ ?_, by simp [γ, Equiv.Perm.mul_apply, hδcd]⟩
    have hx := hpres (cyclePerm.symm x)
    change R.r (cyclePerm (cyclePerm.symm x)) (cyclePerm (δ (cyclePerm.symm x))) at hx
    rwa [cyclePerm.apply_symm_apply] at hx
  · intro hex; exact hbal hex.1

private lemma mem_fixedPointSet_closure_iff {C P : Type*} (S : Set (Equiv.Perm C))
    (x : C → P) :
    x ∈ CoupledCellNetwork.fixedPointSet (Subgroup.closure S) P ↔
      ∀ γ ∈ S, ∀ c, x (γ c) = x c := by
  rw [CoupledCellNetwork.mem_fixedPointSet_iff]
  refine ⟨fun h γ hγ c ↦ h γ (Subgroup.subset_closure hγ) c, fun h σ hσ ↦ ?_⟩
  refine Subgroup.closure_induction (p := fun σ _ ↦ ∀ c, x (σ c) = x c) h (fun _ ↦ rfl)
    (fun _ _ _ _ ih₁ ih₂ c ↦ (ih₁ _).trans (ih₂ c))
    (fun σ _ ih c ↦ (ih (σ⁻¹ c)).symm.trans (by simp)) hσ

private lemma tildeRho_vals :
    tildeRho 0 = 4 ∧ tildeRho 1 = 2 ∧ tildeRho 2 = 3 ∧
      tildeRho 3 = 1 ∧ tildeRho 4 = 5 ∧ tildeRho 5 = 0 := by decide

private lemma tildeTau1_vals :
    tildeTau1 0 = 4 ∧ tildeTau1 1 = 3 ∧ tildeTau1 2 = 2 ∧
      tildeTau1 3 = 1 ∧ tildeTau1 4 = 0 ∧ tildeTau1 5 = 5 := by decide

private lemma tildeTau2_vals :
    tildeTau2 0 = 1 ∧ tildeTau2 1 = 0 ∧ tildeTau2 2 = 5 ∧
      tildeTau2 3 = 4 ∧ tildeTau2 4 = 3 ∧ tildeTau2 5 = 2 := by decide

private lemma tildeCenter_vals :
    tildeCenter 0 = 3 ∧ tildeCenter 1 = 4 ∧ tildeCenter 2 = 5 ∧
      tildeCenter 3 = 0 ∧ tildeCenter 4 = 1 ∧ tildeCenter 5 = 2 := by decide

private lemma fin6_all_iff {P : Fin 6 → Prop} :
    (∀ c, P c) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩, fun ⟨h0, h1, h2, h3, h4, h5⟩ c ↦ by
    fin_cases c <;> assumption⟩

/-- Coordinate characterization of $\mathrm{Fix}\langle(156)(234)\rangle$. -/
theorem mem_fixedPointSet_tildeRho_iff {P : Type*} (x : Fin 6 → P) :
    x ∈ CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeRho}) P ↔
      x 0 = x 4 ∧ x 0 = x 5 ∧ x 1 = x 2 ∧ x 1 = x 3 := by
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := tildeRho_vals
  rw [mem_fixedPointSet_closure_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h04, h05, h12, h13⟩ _ hγ ↦ ?_⟩
  · have h := h tildeRho rfl
    exact ⟨by rw [← h 0, r0], by rw [← h 5, r5], by rw [← h 1, r1], by rw [← h 3, r3]⟩
  · rw [Set.mem_singleton_iff.mp hγ, fin6_all_iff]
    exact ⟨by rw [r0, h04], by rw [r1, h12], by rw [r2, ← h13, h12],
      by rw [r3, h13], by rw [r4, ← h05, h04], by rw [r5, h05]⟩

/-- Coordinate characterization of $\mathrm{Fix}\langle(15)(24)\rangle$. -/
theorem mem_fixedPointSet_tildeTau1_iff {P : Type*} (x : Fin 6 → P) :
    x ∈ CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeTau1}) P ↔
      x 0 = x 4 ∧ x 1 = x 3 := by
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := tildeTau1_vals
  rw [mem_fixedPointSet_closure_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h04, h13⟩ _ hγ ↦ ?_⟩
  · have h := h tildeTau1 rfl; exact ⟨by rw [← h 0, t0], by rw [← h 1, t1]⟩
  · rw [Set.mem_singleton_iff.mp hγ, fin6_all_iff]
    exact ⟨by rw [t0, h04], by rw [t1, h13], by rw [t2],
      by rw [t3, h13], by rw [t4, h04], by rw [t5]⟩

/-- Coordinate characterization of $\mathrm{Fix}\langle(12)(36)(45), (15)(24)\rangle$. -/
theorem mem_fixedPointSet_tildeTau2_tildeTau1_iff {P : Type*} (x : Fin 6 → P) :
    x ∈ CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeTau2, tildeTau1}) P ↔
      x 0 = x 1 ∧ x 0 = x 3 ∧ x 0 = x 4 ∧ x 2 = x 5 := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := tildeTau2_vals
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := tildeTau1_vals
  rw [mem_fixedPointSet_closure_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h03, h04, h25⟩ γ hγ ↦ ?_⟩
  · have ha := h tildeTau2 (by simp); have hb := h tildeTau1 (by simp)
    have ha0 : x 0 = x 1 := by rw [← ha 0, a0]
    exact ⟨ha0, ha0.trans (by rw [← hb 1, b1]), by rw [← hb 0, b0], by rw [← ha 2, a2]⟩
  · rcases Set.mem_insert_iff.mp hγ with rfl | hγ
    · rw [fin6_all_iff]
      exact ⟨by rw [a0, h01], by rw [a1, h01], by rw [a2, h25],
        by rw [a3, ← h04, h03], by rw [a4, ← h03, h04], by rw [a5, h25]⟩
    · rw [Set.mem_singleton_iff.mp hγ, fin6_all_iff]
      exact ⟨by rw [b0, h04], by rw [b1, ← h03, h01], by rw [b2],
        by rw [b3, ← h01, h03], by rw [b4, h04], by rw [b5]⟩

/-- Coordinate characterization of $\mathrm{Fix}\langle(12)(36)(45)\rangle$. -/
theorem mem_fixedPointSet_tildeTau2_iff {P : Type*} (x : Fin 6 → P) :
    x ∈ CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeTau2}) P ↔
      x 0 = x 1 ∧ x 2 = x 5 ∧ x 3 = x 4 := by
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := tildeTau2_vals
  rw [mem_fixedPointSet_closure_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h25, h34⟩ _ hγ ↦ ?_⟩
  · have h := h tildeTau2 rfl; exact ⟨by rw [← h 0, t0], by rw [← h 2, t2], by rw [← h 3, t3]⟩
  · rw [Set.mem_singleton_iff.mp hγ, fin6_all_iff]
    exact ⟨by rw [t0, h01], by rw [t1, h01], by rw [t2, h25],
      by rw [t3, h34], by rw [t4, h34], by rw [t5, h25]⟩

/-- Coordinate characterization of $\mathrm{Fix}\langle(14)(25)(36)\rangle$. -/
theorem mem_fixedPointSet_tildeCenter_iff {P : Type*} (x : Fin 6 → P) :
    x ∈ CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeCenter}) P ↔
      x 0 = x 3 ∧ x 1 = x 4 ∧ x 2 = x 5 := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := tildeCenter_vals
  rw [mem_fixedPointSet_closure_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h03, h14, h25⟩ _ hγ ↦ ?_⟩
  · have h := h tildeCenter rfl
    exact ⟨by rw [← h 0, c0], by rw [← h 1, c1], by rw [← h 2, c2]⟩
  · rw [Set.mem_singleton_iff.mp hγ, fin6_all_iff]
    exact ⟨by rw [c0, h03], by rw [c1, h14], by rw [c2, h25],
      by rw [c3, h03], by rw [c4, h14], by rw [c5, h25]⟩

/-- All four inclusion arrows of the non-trivial synchrony subspace lattice of $\tilde{G}_6$. -/
theorem tildeG6_fixedPoint_lattice_inclusions (P : Type*) :
    CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeRho}) P ⊆
      CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeTau1}) P ∧
    CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeTau2, tildeTau1}) P ⊆
      CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeTau2}) P ∧
    CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeTau2, tildeTau1}) P ⊆
      CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeTau1}) P ∧
    CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeTau2, tildeTau1}) P ⊆
      CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeCenter}) P := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases (mem_fixedPointSet_tildeRho_iff x).mp hx with ⟨h04, _, _, h13⟩
    exact (mem_fixedPointSet_tildeTau1_iff x).mpr ⟨h04, h13⟩
  · rcases (mem_fixedPointSet_tildeTau2_tildeTau1_iff x).mp hx with ⟨h01, h03, h04, h25⟩
    exact (mem_fixedPointSet_tildeTau2_iff x).mpr ⟨h01, h25, h03.symm.trans h04⟩
  · rcases (mem_fixedPointSet_tildeTau2_tildeTau1_iff x).mp hx with ⟨h01, h03, h04, _⟩
    exact (mem_fixedPointSet_tildeTau1_iff x).mpr ⟨h04, h01.symm.trans h03⟩
  · rcases (mem_fixedPointSet_tildeTau2_tildeTau1_iff x).mp hx with ⟨h01, h03, h04, h25⟩
    exact (mem_fixedPointSet_tildeCenter_iff x).mpr ⟨h03, h01.symm.trans h04, h25⟩

end SymmetryAndLattice

/-! ### 3. Critical-Point Classifications on All Three Maximal Synchrony Branches -/

section CriticalPointClassification

private lemma abs_sin_sub_sin_lt_of_lt {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    |Real.sin t₂ - Real.sin t₁| < t₂ - t₁ := by
  let u : ℝ := (t₂ - t₁) / 2
  let m : ℝ := (t₁ + t₂) / 2
  have hu : 0 < u := by dsimp [u]; linarith
  have hid : Real.sin t₂ - Real.sin t₁ = 2 * Real.sin u * Real.cos m := by
    rw [show t₂ = m + u by dsimp [m, u]; ring, show t₁ = m - u by dsimp [m, u]; ring,
      Real.sin_add, Real.sin_sub]; ring
  have hsin : |Real.sin u| < u := by simpa [abs_of_pos hu] using Real.abs_sin_lt_abs hu.ne'
  have hle : |Real.sin u| * |Real.cos m| ≤ |Real.sin u| * 1 :=
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one m) (abs_nonneg _)
  rw [hid, abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
  have h2u : 2 * u = t₂ - t₁ := by dsimp [u]; ring
  linarith

private lemma abs_sin_sub_sin_le (t₁ t₂ : ℝ) : |Real.sin t₂ - Real.sin t₁| ≤ |t₂ - t₁| := by
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · rw [abs_of_pos (sub_pos.mpr h)]; exact (abs_sin_sub_sin_lt_of_lt h).le
  · simp
  · rw [abs_sub_comm (Real.sin t₂), abs_sub_comm t₂, abs_of_pos (sub_pos.mpr h)]
    exact (abs_sin_sub_sin_lt_of_lt h).le

/-- Strict monotonicity of `t ↦ sin t + t` on `ℝ`. -/
theorem strictMono_add_sin : StrictMono (fun t : ℝ ↦ Real.sin t + t) := fun _ _ h ↦ by
  have := neg_lt_of_abs_lt (abs_sin_sub_sin_lt_of_lt h); linarith

/-- Strict monotonicity of `t ↦ 2 * t + sin t` on `ℝ`. -/
theorem strictMono_two_mul_add_sin : StrictMono (fun t : ℝ ↦ 2 * t + Real.sin t) := fun _ _ h ↦ by
  have := strictMono_add_sin h; linarith

/-- Zeros of `b ↦ sin (b + sin b) + 2 * sin b` occur if and only if `b` is an integer multiple of
`π`. -/
theorem sin_add_sin_add_two_sin_eq_zero_iff (b : ℝ) :
    Real.sin (b + Real.sin b) + 2 * Real.sin b = 0 ↔ ∃ k : ℤ, b = k * Real.pi := by
  constructor
  · intro h
    suffices hsin : Real.sin b = 0 by
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin; exact ⟨k, hk.symm⟩
    have habs : |Real.sin (b + Real.sin b) - Real.sin b| ≤ |Real.sin b| := by
      simpa using abs_sin_sub_sin_le b (b + Real.sin b)
    rcases lt_trichotomy (Real.sin b) 0 with hlt | heq | hgt
    · rw [abs_of_neg hlt] at habs; linarith [le_of_abs_le habs]
    · exact heq
    · rw [abs_of_pos hgt] at habs; linarith [neg_le_of_abs_le habs]
  · rintro ⟨k, rfl⟩; simp [Real.sin_int_mul_pi]

/-- Exact classification of critical points of `tildeG6Field` of the gauge-fixed form
`![0, a, b, a, 0, c]` in $\mathrm{Fix}\langle(15)(24)\rangle$. -/
theorem tildeG6Field_eq_zero_on_fix_tau1_iff (a b c : ℝ) :
    tildeG6Field ![0, a, b, a, 0, c] = 0 ↔
      ∃ k : ℤ, a = k * Real.pi ∧ b = k * Real.pi ∧ c = 0 := by
  constructor
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h5 := congrFun h 5
    simp only [tildeG6Field_apply_one, tildeG6Field_apply_two, tildeG6Field_apply_five,
      Pi.zero_apply] at h1 h2 h5
    have h1' : -Real.sin a + Real.sin (c - a) + b + a - 2 * a = 0 := by
      simpa [zero_sub, Real.sin_neg] using h1
    have h2' : -Real.sin b + -Real.sin b + a + a - 2 * b = 0 := by
      simpa [zero_sub, Real.sin_neg] using h2
    have h5' : Real.sin (a - c) + Real.sin (a - c) + 0 + 0 - 2 * c = 0 := by simpa using h5
    have hab : Real.sin b + b = a := by linarith
    have hac : Real.sin (a - c) = c := by linarith
    have hac_eq_b : a - c = b := strictMono_add_sin.injective (by linarith)
    have hca : Real.sin (c - a) = -c := by rw [← neg_sub a c, Real.sin_neg, hac]
    have hsin_eq : Real.sin (b + Real.sin b) + 2 * Real.sin b = 0 := by
      rw [show b + Real.sin b = a by linarith]; linarith
    obtain ⟨k, rfl⟩ := (sin_add_sin_add_two_sin_eq_zero_iff b).mp hsin_eq
    have hsin_k : Real.sin (k * Real.pi) = 0 := Real.sin_int_mul_pi k
    exact ⟨k, by linarith, rfl, by linarith⟩
  · rintro ⟨k, rfl, rfl, rfl⟩; ext i
    have hsin_k : Real.sin (k * Real.pi) = 0 := Real.sin_int_mul_pi k
    have hsin_neg : Real.sin (-(k * Real.pi)) = 0 := by rw [Real.sin_neg, hsin_k, neg_zero]
    fin_cases i <;> simp [hsin_k, hsin_neg] <;> ring

/-- Exact classification of critical points of `tildeG6Field` of the gauge-fixed form
`![0, a, b, 0, a, b]` in $\mathrm{Fix}\langle(14)(25)(36)\rangle$: only `(0, 0, 0, 0, 0, 0)`. -/
theorem tildeG6Field_eq_zero_on_fix_center_iff (a b : ℝ) :
    tildeG6Field ![0, a, b, 0, a, b] = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [tildeG6Field_apply_zero, tildeG6Field_apply_one, Pi.zero_apply] at h0 h1
    have h0' : Real.sin a + Real.sin b + a + b = 0 := by simpa using h0
    have h1' : -Real.sin a + Real.sin (b - a) + b - 2 * a = 0 := by
      simpa [zero_sub, Real.sin_neg] using h1
    have hab : a = -b := strictMono_add_sin.injective (by rw [Real.sin_neg]; linarith)
    have h2a_eq : Real.sin (2 * a) + 2 * a = Real.sin (-a) + (-a) := by
      rw [show b - a = -(2 * a) by linarith, Real.sin_neg] at h1'; rw [Real.sin_neg]; linarith
    have ha0 : a = 0 := by have := strictMono_add_sin.injective h2a_eq; linarith
    exact ⟨ha0, by linarith⟩
  · rintro ⟨rfl, rfl⟩; ext i; fin_cases i <;> simp

/-- Exact classification of critical points of `tildeG6Field` of the gauge-fixed form
`![a, a, 0, b, b, 0]` in $\mathrm{Fix}\langle(12)(36)(45)\rangle$: only `(0, 0, 0, 0, 0, 0)`. -/
theorem tildeG6Field_eq_zero_on_fix_tau2_iff (a b : ℝ) :
    tildeG6Field ![a, a, 0, b, b, 0] = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h3 := congrFun h 3
    simp only [tildeG6Field_apply_zero, tildeG6Field_apply_three, Pi.zero_apply] at h0 h3
    have h0' : -Real.sin a + b - 2 * a = 0 := by simpa [Real.sin_neg] using h0
    have h3' : -Real.sin b + a - 2 * b = 0 := by simpa [Real.sin_neg] using h3
    have hab : a = -b := strictMono_add_sin.injective (by rw [Real.sin_neg]; linarith)
    have h2a : 2 * a + Real.sin a = -a := by linarith
    have ha0 : a = 0 := by
      rcases lt_trichotomy a 0 with hlt | heq | hgt
      · have := strictMono_two_mul_add_sin hlt
        simp only [mul_zero, Real.sin_zero, add_zero] at this; linarith
      · exact heq
      · have := strictMono_two_mul_add_sin hgt
        simp only [mul_zero, Real.sin_zero, add_zero] at this; linarith
    exact ⟨ha0, by linarith⟩
  · rintro ⟨rfl, rfl⟩; ext i; fin_cases i <;> simp

/-- Representative equilibrium `(0, kπ, kπ, kπ, 0, 0)` on $\mathrm{Fix}\langle(15)(24)\rangle$. -/
noncomputable def tildeG6Equilibrium (k : ℤ) : Fin 6 → ℝ :=
  ![0, k * Real.pi, k * Real.pi, k * Real.pi, 0, 0]

/-- Defining equation for `tildeG6Equilibrium`. -/
theorem tildeG6Equilibrium_def (k : ℤ) :
    tildeG6Equilibrium k = ![0, k * Real.pi, k * Real.pi, k * Real.pi, 0, 0] := rfl

@[simp] theorem tildeG6Equilibrium_zero (k : ℤ) : tildeG6Equilibrium k 0 = 0 := rfl
@[simp] theorem tildeG6Equilibrium_one (k : ℤ) : tildeG6Equilibrium k 1 = k * Real.pi := rfl
@[simp] theorem tildeG6Equilibrium_two (k : ℤ) : tildeG6Equilibrium k 2 = k * Real.pi := rfl
@[simp] theorem tildeG6Equilibrium_three (k : ℤ) : tildeG6Equilibrium k 3 = k * Real.pi := rfl
@[simp] theorem tildeG6Equilibrium_four (k : ℤ) : tildeG6Equilibrium k 4 = 0 := rfl
@[simp] theorem tildeG6Equilibrium_five (k : ℤ) : tildeG6Equilibrium k 5 = 0 := rfl

/-- Every `tildeG6Equilibrium k` is an equilibrium of `tildeG6Field`. -/
@[simp]
theorem tildeG6Field_tildeG6Equilibrium (k : ℤ) : tildeG6Field (tildeG6Equilibrium k) = 0 :=
  (tildeG6Field_eq_zero_on_fix_tau1_iff _ _ _).mpr ⟨k, rfl, rfl, rfl⟩

/-- Complete classification of critical points in $\mathrm{Fix}\langle(15)(24)\rangle$ without
gauge fixing: `tildeG6Field x = 0` iff `x` is a uniform shift of `tildeG6Equilibrium k`. -/
theorem tildeG6Field_eq_zero_mem_fix_tau1_iff {x : Fin 6 → ℝ}
    (hx : x ∈ CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeTau1}) ℝ) :
    tildeG6Field x = 0 ↔ ∃ (s : ℝ) (k : ℤ), ∀ i : Fin 6, x i = s + tildeG6Equilibrium k i := by
  rcases (mem_fixedPointSet_tildeTau1_iff x).mp hx with ⟨h04, h13⟩
  have hshift : x + (fun _ ↦ -x 0) = ![0, x 1 - x 0, x 2 - x 0, x 1 - x 0, 0, x 5 - x 0] := by
    ext i; fin_cases i <;> simp [sub_eq_add_neg, ← h04, ← h13]
  constructor
  · intro hf
    rw [← isLaplacianMap_tildeG6Field.apply_add_const x (-x 0), hshift,
      tildeG6Field_eq_zero_on_fix_tau1_iff] at hf
    obtain ⟨k, ha, hb, hc⟩ := hf
    refine ⟨x 0, k, fun i ↦ ?_⟩; fin_cases i <;> simp <;> linarith
  · rintro ⟨s, k, hk⟩
    rw [show x = tildeG6Equilibrium k + fun _ ↦ s from by ext i; simp [hk i, add_comm],
      isLaplacianMap_tildeG6Field.apply_add_const, tildeG6Field_tildeG6Equilibrium]

/-- Complete classification of critical points in $\mathrm{Fix}\langle(14)(25)(36)\rangle$: only
total synchrony equilibria. -/
theorem tildeG6Field_eq_zero_mem_fix_center_iff {x : Fin 6 → ℝ}
    (hx : x ∈ CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeCenter}) ℝ) :
    tildeG6Field x = 0 ↔ ∃ s : ℝ, ∀ i : Fin 6, x i = s := by
  rcases (mem_fixedPointSet_tildeCenter_iff x).mp hx with ⟨h03, h14, h25⟩
  have hshift : x + (fun _ ↦ -x 0) = ![0, x 1 - x 0, x 2 - x 0, 0, x 1 - x 0, x 2 - x 0] := by
    ext i; fin_cases i <;> simp [sub_eq_add_neg, ← h03, ← h14, ← h25]
  constructor
  · intro hf
    rw [← isLaplacianMap_tildeG6Field.apply_add_const x (-x 0), hshift,
      tildeG6Field_eq_zero_on_fix_center_iff] at hf
    rcases hf with ⟨ha, hb⟩; refine ⟨x 0, fun i ↦ ?_⟩; fin_cases i <;> simp <;> linarith
  · rintro ⟨s, hs⟩
    rw [show x = 0 + fun _ ↦ s from by ext i; simp [hs i],
      isLaplacianMap_tildeG6Field.apply_add_const]; ext i; fin_cases i <;> simp

/-- Complete classification of critical points in $\mathrm{Fix}\langle(12)(36)(45)\rangle$: only
total synchrony equilibria. -/
theorem tildeG6Field_eq_zero_mem_fix_tau2_iff {x : Fin 6 → ℝ}
    (hx : x ∈ CoupledCellNetwork.fixedPointSet (Subgroup.closure {tildeTau2}) ℝ) :
    tildeG6Field x = 0 ↔ ∃ s : ℝ, ∀ i : Fin 6, x i = s := by
  rcases (mem_fixedPointSet_tildeTau2_iff x).mp hx with ⟨h01, h25, h34⟩
  have hshift : x + (fun _ ↦ -x 2) = ![x 0 - x 2, x 0 - x 2, 0, x 3 - x 2, x 3 - x 2, 0] := by
    ext i; fin_cases i <;> simp [sub_eq_add_neg, ← h01, ← h25, ← h34]
  constructor
  · intro hf
    rw [← isLaplacianMap_tildeG6Field.apply_add_const x (-x 2), hshift,
      tildeG6Field_eq_zero_on_fix_tau2_iff] at hf
    rcases hf with ⟨ha, hb⟩; refine ⟨x 2, fun i ↦ ?_⟩; fin_cases i <;> simp <;> linarith
  · rintro ⟨s, hs⟩
    rw [show x = 0 + fun _ ↦ s from by ext i; simp [hs i],
      isLaplacianMap_tildeG6Field.apply_add_const]; ext i; fin_cases i <;> simp

end CriticalPointClassification

/-! ### 4. Even/Odd Bronski Inertia and Nonlinear Lyapunov Stability/Instability Dichotomy -/

section StabilityDichotomy

private lemma eq_of_walk_adj_eq {V α : Type*} {G : SimpleGraph V} {f : V → α}
    (hf : ∀ u v, G.Adj u v → f u = f v) : ∀ {u v}, G.Walk u v → f u = f v
  | _, _, .nil => rfl
  | _, _, .cons hadj w => (hf _ _ hadj).trans (eq_of_walk_adj_eq hf w)

private lemma connectedComponentCount_eq_of_equiv_fin {V : Type*} {m : ℕ} (G : SimpleGraph V)
    (f : V → Fin m) (hf : ∀ u v, G.Adj u v → f u = f v)
    (g : Fin m → V) (hfg : ∀ c, f (g c) = c) (hgf : ∀ v, G.Reachable v (g (f v))) :
    G.connectedComponentCount = m := by
  let e : G.ConnectedComponent ≃ Fin m :=
    { toFun := Quot.lift f fun _ _ ⟨w⟩ ↦ eq_of_walk_adj_eq hf w
      invFun := fun c ↦ G.connectedComponentMk (g c)
      left_inv := SimpleGraph.ConnectedComponent.ind fun v ↦
        (SimpleGraph.ConnectedComponent.sound (hgf v)).symm
      right_inv := hfg }
  rw [SimpleGraph.connectedComponentCount_def, Nat.card_congr e, Nat.card_fin]

private lemma cos_int_pi_of_even {m : ℤ} : Real.cos (((m + m : ℤ) : ℝ) * Real.pi) = 1 := by
  rw [show ((m + m : ℤ) : ℝ) * Real.pi = 0 + (m : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_zero]

private lemma cos_int_pi_of_odd {m : ℤ} : Real.cos (((2 * m + 1 : ℤ) : ℝ) * Real.pi) = -1 := by
  rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (m : ℝ) * (2 * Real.pi) by
    push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_pi]

private lemma tildeG6Weight_tildeG6Equilibrium_of_even {k : ℤ} (hk : Even k) (i j : Fin 6) :
    tildeG6Weight (tildeG6Equilibrium k) i j = if (tildeG6Color i j).isSome then 1 else 0 := by
  obtain ⟨m, rfl⟩ := hk
  have hcos : Real.cos ((↑m + ↑m) * Real.pi) = 1 := by
    simpa [Int.cast_add] using cos_int_pi_of_even
  fin_cases i <;> fin_cases j <;> simp [tildeG6Weight, tildeG6Color, hcos]

private lemma tildeG6Weight_tildeG6Equilibrium_of_odd {k : ℤ} (hk : Odd k) (i j : Fin 6) :
    tildeG6Weight (tildeG6Equilibrium k) i j = match tildeG6Color i j with
      | some .continuous => -1 | some .dashed => 1 | none => 0 := by
  obtain ⟨m, rfl⟩ := hk
  have hcos : Real.cos ((2 * (m : ℝ) + 1) * Real.pi) = -1 := by simpa using cos_int_pi_of_odd
  fin_cases i <;> fin_cases j <;> simp [tildeG6Weight, tildeG6Color, hcos]

/-- Hermitian witness for the Jacobian of `tildeG6Field` at any state `x`. -/
theorem isHermitian_jacobianMatrix_tildeG6Field (x : Fin 6 → ℝ) :
    (jacobianMatrix tildeG6Field x).IsHermitian :=
  (isLaplacianMap_tildeG6Field.isLaplacian_jacobianMatrix x).isHermitian

private lemma supportGraph_tildeG6_connected {w : Fin 6 → Fin 6 → ℝ}
    (hw : ∀ i j, w i j = w j i) (hnz : ∀ i j, (tildeG6Color i j).isSome → w i j ≠ 0) :
    (SimpleGraph.supportGraph w hw).connectedComponentCount = 1 := by
  refine connectedComponentCount_eq_of_equiv_fin _ (fun _ ↦ 0) (fun _ _ _ ↦ rfl) (fun _ ↦ 0)
    (fun _ ↦ Subsingleton.elim _ _) fun v ↦ ?_
  have hadj (a b : Fin 6) (h : (tildeG6Color a b).isSome) :
      (SimpleGraph.supportGraph w hw).Adj a b :=
    (SimpleGraph.supportGraph_adj w hw a b).mpr
      ⟨by rintro rfl; simp [tildeG6Color_loopless] at h, hnz a b h⟩
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact (hadj 1 0 (by decide)).reachable
  · exact (hadj 2 0 (by decide)).reachable
  · exact (hadj 3 4 (by decide)).reachable.trans (hadj 4 0 (by decide)).reachable
  · exact (hadj 4 0 (by decide)).reachable
  · exact (hadj 5 0 (by decide)).reachable

/-- For even `k`, `tildeG6Equilibrium k` has Bronski component counts
`(c(G_+), c(G_-), c(G)) = (1, 6, 1)` and exact Jacobian eigenvalue counts
`(n_+, n_-, n_0) = (0, 5, 1)`. -/
theorem tildeG6Equilibrium_even_inertia {k : ℤ} (hk : Even k) :
    let w := tildeG6Weight (tildeG6Equilibrium k)
    let hw := tildeG6Weight_symm (tildeG6Equilibrium k)
    let hJ := isHermitian_jacobianMatrix_tildeG6Field (tildeG6Equilibrium k)
    (SimpleGraph.posWeightGraph w hw).connectedComponentCount = 1 ∧
      (SimpleGraph.negWeightGraph w hw).connectedComponentCount = 6 ∧
      (SimpleGraph.supportGraph w hw).connectedComponentCount = 1 ∧
      hJ.posEigenvalueCount = 0 ∧
      hJ.negEigenvalueCount = 5 ∧
      hJ.zeroEigenvalueCount = 1 := by
  intro w hw hJ
  have hw_eq := tildeG6Weight_tildeG6Equilibrium_of_even hk
  have hcG : (SimpleGraph.supportGraph w hw).connectedComponentCount = 1 :=
    supportGraph_tildeG6_connected hw fun a b h ↦ by
      dsimp [w]; rw [hw_eq a b, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; exact one_ne_zero
  have hcGpos : (SimpleGraph.posWeightGraph w hw).connectedComponentCount = 1 := by
    have heq : SimpleGraph.posWeightGraph w hw = SimpleGraph.supportGraph w hw := by
      ext a b; rw [SimpleGraph.posWeightGraph_adj, SimpleGraph.supportGraph_adj]
      dsimp [w]; rw [hw_eq a b]; by_cases h : (tildeG6Color a b).isSome <;> simp [h]
    rw [heq, hcG]
  have hcGneg : (SimpleGraph.negWeightGraph w hw).connectedComponentCount = 6 := by
    refine connectedComponentCount_eq_of_equiv_fin _ id (fun a b hab ↦ ?_) id (fun _ ↦ rfl)
      (fun _ ↦ SimpleGraph.Reachable.rfl)
    exfalso; rw [SimpleGraph.negWeightGraph_adj] at hab; dsimp [w] at hab; rw [hw_eq a b] at hab
    by_cases h : (tildeG6Color a b).isSome
    · simp [h] at hab; norm_num at hab
    · simp [h] at hab
  have hbr := bronski_inertia_bounds hw
  have hL := Matrix.isHermitian_signedGraphLaplacian hw
  have hcongr : hJ.posEigenvalueCount = hL.posEigenvalueCount ∧
      hJ.negEigenvalueCount = hL.negEigenvalueCount ∧
      hJ.zeroEigenvalueCount = hL.zeroEigenvalueCount := by
    have hmat := jacobianMatrix_tildeG6Field (tildeG6Equilibrium k)
    exact ⟨by congr 1, by congr 1, by congr 1⟩
  rw [hcG, hcGpos, hcGneg, Fintype.card_fin] at hbr
  refine ⟨hcGpos, hcGneg, hcG, ?_, ?_, ?_⟩ <;> omega

/-- For odd `k`, `tildeG6Equilibrium k` has Bronski component counts
`(c(G_+), c(G_-), c(G)) = (2, 1, 1)` and positive eigenvalue multiplicity satisfying
`1 ≤ n_+ ≤ 5`. -/
theorem tildeG6Equilibrium_odd_inertia {k : ℤ} (hk : Odd k) :
    let w := tildeG6Weight (tildeG6Equilibrium k)
    let hw := tildeG6Weight_symm (tildeG6Equilibrium k)
    let hJ := isHermitian_jacobianMatrix_tildeG6Field (tildeG6Equilibrium k)
    (SimpleGraph.posWeightGraph w hw).connectedComponentCount = 2 ∧
      (SimpleGraph.negWeightGraph w hw).connectedComponentCount = 1 ∧
      (SimpleGraph.supportGraph w hw).connectedComponentCount = 1 ∧
      1 ≤ hJ.posEigenvalueCount ∧
      hJ.posEigenvalueCount ≤ 5 := by
  intro w hw hJ
  have hw_eq := tildeG6Weight_tildeG6Equilibrium_of_odd hk
  have hcG : (SimpleGraph.supportGraph w hw).connectedComponentCount = 1 :=
    supportGraph_tildeG6_connected hw fun a b h ↦ by
      dsimp [w]; rw [hw_eq a b]
      cases hc : tildeG6Color a b with
      | none => simp [hc] at h
      | some knd => cases knd <;> norm_num
  have hcGpos : (SimpleGraph.posWeightGraph w hw).connectedComponentCount = 2 := by
    let f : Fin 6 → Fin 2 := ![0, 1, 1, 1, 0, 0]
    refine connectedComponentCount_eq_of_equiv_fin _ f (fun a b hab ↦ ?_) ![0, 1]
      (fun c ↦ by fin_cases c <;> rfl) fun v ↦ ?_
    · rw [SimpleGraph.posWeightGraph_adj] at hab; dsimp [w] at hab; rw [hw_eq a b] at hab
      fin_cases a <;> fin_cases b <;> simp [tildeG6Color, f] at hab ⊢ <;> norm_num at hab
    · have hadj (a b : Fin 6) (hne : a ≠ b) (h : tildeG6Color a b = some .dashed) :
          (SimpleGraph.posWeightGraph w hw).Adj a b :=
        (SimpleGraph.posWeightGraph_adj w hw a b).mpr ⟨hne, by dsimp [w]; rw [hw_eq, h]; norm_num⟩
      fin_cases v
      · exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Reachable.rfl
      · exact (hadj 2 1 (by decide) (by decide)).reachable
      · exact (hadj 3 1 (by decide) (by decide)).reachable
      · exact (hadj 4 0 (by decide) (by decide)).reachable
      · exact (hadj 5 0 (by decide) (by decide)).reachable
  have hcGneg : (SimpleGraph.negWeightGraph w hw).connectedComponentCount = 1 := by
    refine connectedComponentCount_eq_of_equiv_fin _ (fun _ ↦ 0) (fun _ _ _ ↦ rfl) (fun _ ↦ 0)
      (fun _ ↦ Subsingleton.elim _ _) fun v ↦ ?_
    have hadj (a b : Fin 6) (hne : a ≠ b) (h : tildeG6Color a b = some .continuous) :
        (SimpleGraph.negWeightGraph w hw).Adj a b :=
      (SimpleGraph.negWeightGraph_adj w hw a b).mpr ⟨hne, by dsimp [w]; rw [hw_eq, h]; norm_num⟩
    have h10 := (hadj 1 0 (by decide) (by decide)).reachable
    have h20 := (hadj 2 0 (by decide) (by decide)).reachable
    have h42 := (hadj 4 2 (by decide) (by decide)).reachable
    fin_cases v
    · exact SimpleGraph.Reachable.rfl
    · exact h10
    · exact h20
    · exact ((hadj 3 4 (by decide) (by decide)).reachable.trans h42).trans h20
    · exact h42.trans h20
    · exact (hadj 5 1 (by decide) (by decide)).reachable.trans h10
  have hbr := (bronski_inertia_bounds hw).1
  have hL := Matrix.isHermitian_signedGraphLaplacian hw
  have hpos_eq : hJ.posEigenvalueCount = hL.posEigenvalueCount := by
    have hmat := jacobianMatrix_tildeG6Field (tildeG6Equilibrium k); congr 1
  rw [hcG, hcGpos, hcGneg, Fintype.card_fin, ← hpos_eq] at hbr
  exact ⟨hcGpos, hcGneg, hcG, by omega, by omega⟩

/-- Unstable direction `![1, -1, -1, -1, 1, 1]` transverse to total synchrony along which odd-`k`
equilibria have Jacobian eigenvalue `+4`. -/
def tildeG6UnstableVec : Fin 6 → ℝ := ![1, -1, -1, -1, 1, 1]

/-- Defining equation for `tildeG6UnstableVec`. -/
theorem tildeG6UnstableVec_def : tildeG6UnstableVec = ![1, -1, -1, -1, 1, 1] := rfl

/-- For odd `k`, `tildeG6UnstableVec` is an eigenvector of the Jacobian at `tildeG6Equilibrium k`
with strictly positive eigenvalue `4`. -/
theorem jacobianMatrix_tildeG6Equilibrium_odd_mulVec_unstableVec {k : ℤ} (hk : Odd k) :
    (jacobianMatrix tildeG6Field (tildeG6Equilibrium k)).mulVec tildeG6UnstableVec =
      (4 : ℝ) • tildeG6UnstableVec := by
  ext i
  rw [jacobianMatrix_tildeG6Field, Matrix.signedGraphLaplacian_mulVec_apply]
  simp only [tildeG6Weight_tildeG6Equilibrium_of_odd hk]
  fin_cases i <;> simp [Fin.sum_univ_six, tildeG6Color, tildeG6UnstableVec] <;> norm_num

/-- Euclidean realization of `tildeG6Equilibrium k` in `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def tildeG6EquilibriumEuc (k : ℤ) : EuclideanSpace ℝ (Fin 6) :=
  (EuclideanSpace.equiv (Fin 6) ℝ).symm (tildeG6Equilibrium k)

/-- Defining equation for `tildeG6EquilibriumEuc`. -/
theorem tildeG6EquilibriumEuc_def (k : ℤ) :
    tildeG6EquilibriumEuc k = (EuclideanSpace.equiv (Fin 6) ℝ).symm (tildeG6Equilibrium k) := rfl

/-- The 1-dimensional line of uniformly shifted equilibria `s + tildeG6Equilibrium k` in
`EuclideanSpace ℝ (Fin 6)`. -/
def tildeG6EquilibriumLine (k : ℤ) : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | ∃ s : ℝ, ∀ i : Fin 6, x i = s + tildeG6Equilibrium k i}

/-- Defining equation for `tildeG6EquilibriumLine`. -/
theorem tildeG6EquilibriumLine_def (k : ℤ) :
    tildeG6EquilibriumLine k = {x | ∃ s : ℝ, ∀ i : Fin 6, x i = s + tildeG6Equilibrium k i} := rfl

/-- Open phase-difference cylinder around `tildeG6EquilibriumLine k` of radius `ε` across edges of
`tildeG6Network`. -/
def tildeG6Cylinder (k : ℤ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | ∀ i j : Fin 6, tildeG6Network.edge i j →
    |(x j - tildeG6Equilibrium k j) - (x i - tildeG6Equilibrium k i)| < ε}

/-- Defining equation for `tildeG6Cylinder`. -/
theorem tildeG6Cylinder_def (k : ℤ) (ε : ℝ) :
    tildeG6Cylinder k ε = {x | ∀ i j : Fin 6, tildeG6Network.edge i j →
      |(x j - tildeG6Equilibrium k j) - (x i - tildeG6Equilibrium k i)| < ε} := rfl

/-- Euclidean realization of `tildeG6Field` on `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def tildeG6FieldEuc (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  (EuclideanSpace.equiv (Fin 6) ℝ).symm (tildeG6Field (EuclideanSpace.equiv (Fin 6) ℝ x))

/-- Defining equation for `tildeG6FieldEuc`. -/
theorem tildeG6FieldEuc_def (x : EuclideanSpace ℝ (Fin 6)) :
    tildeG6FieldEuc x =
      (EuclideanSpace.equiv (Fin 6) ℝ).symm (tildeG6Field (EuclideanSpace.equiv (Fin 6) ℝ x)) :=
  rfl

@[simp]
theorem tildeG6FieldEuc_apply (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    tildeG6FieldEuc x i = tildeG6Field (EuclideanSpace.equiv (Fin 6) ℝ x) i := rfl

/-- Every point on `tildeG6EquilibriumLine k` is an equilibrium of `tildeG6FieldEuc`. -/
theorem tildeG6FieldEuc_eq_zero_of_mem_tildeG6EquilibriumLine {k : ℤ}
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ tildeG6EquilibriumLine k) :
    tildeG6FieldEuc x = 0 := by
  obtain ⟨s, hs⟩ := hx; ext i
  have hxeq : EuclideanSpace.equiv (Fin 6) ℝ x = tildeG6Equilibrium k + fun _ ↦ s := by
    ext j; change x j = tildeG6Equilibrium k j + s; linarith [hs j]
  rw [tildeG6FieldEuc_apply, hxeq, isLaplacianMap_tildeG6Field.apply_add_const,
    tildeG6Field_tildeG6Equilibrium]; rfl

private lemma tildeG6Field_add_tildeG6Equilibrium_of_even {k : ℤ} (hk : Even k) (y : Fin 6 → ℝ) :
    tildeG6Field (fun i ↦ y i + tildeG6Equilibrium k i) = tildeG6Field y := by
  obtain ⟨m, rfl⟩ := hk
  have hpos (a b : ℝ) : Real.sin (a + (↑m + ↑m) * Real.pi - b) = Real.sin (a - b) := by
    rw [show a + (↑m + ↑m) * Real.pi - b = (a - b) + (m : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  have hneg (a b : ℝ) : Real.sin (a - (b + (↑m + ↑m) * Real.pi)) = Real.sin (a - b) := by
    rw [show a - (b + (↑m + ↑m) * Real.pi) = (a - b) + ((-m : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_add_int_mul_two_pi]
  ext i; fin_cases i <;> simp [hpos, hneg] <;> ring

private noncomputable def tildeG6ProjOrth (k : ℤ) (z : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    ℝ :=
  (z i - tildeG6Equilibrium k i) - (∑ j : Fin 6, (z j - tildeG6Equilibrium k j)) / 6

private lemma sum_tildeG6ProjOrth (k : ℤ) (z : EuclideanSpace ℝ (Fin 6)) :
    ∑ i : Fin 6, tildeG6ProjOrth k z i = 0 := by
  simp only [tildeG6ProjOrth, Fin.sum_univ_six]; ring

private lemma infDist_tildeG6EquilibriumLine_sq (k : ℤ) (z : EuclideanSpace ℝ (Fin 6)) :
    Metric.infDist z (tildeG6EquilibriumLine k) ^ 2 = ∑ i : Fin 6, tildeG6ProjOrth k z i ^ 2 := by
  let s₀ : ℝ := (∑ j : Fin 6, (z j - tildeG6Equilibrium k j)) / 6
  let p : EuclideanSpace ℝ (Fin 6) :=
    (EuclideanSpace.equiv (Fin 6) ℝ).symm (fun i ↦ s₀ + tildeG6Equilibrium k i)
  have hp_mem : p ∈ tildeG6EquilibriumLine k := ⟨s₀, fun _ ↦ rfl⟩
  have hdist_p : dist z p ^ 2 = ∑ i : Fin 6, tildeG6ProjOrth k z i ^ 2 := by
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖z i - (s₀ + tildeG6Equilibrium k i)‖ ^ 2 = tildeG6ProjOrth k z i ^ 2
    rw [Real.norm_eq_abs, sq_abs]; dsimp [tildeG6ProjOrth, s₀]; ring
  have hge : dist z p ≤ Metric.infDist z (tildeG6EquilibriumLine k) := by
    rw [Metric.le_infDist ⟨p, hp_mem⟩]; intro q ⟨s, hs⟩
    have hdist_q : dist z q ^ 2 =
        (∑ i : Fin 6, tildeG6ProjOrth k z i ^ 2) + 6 * (s₀ - s) ^ 2 := by
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
      have hterm (i : Fin 6) : ‖(z - q) i‖ ^ 2 = (tildeG6ProjOrth k z i + (s₀ - s)) ^ 2 := by
        change ‖z i - q i‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs, hs i]
        dsimp [tildeG6ProjOrth, s₀]; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      have hsum0 := sum_tildeG6ProjOrth k z
      simp only [Fin.sum_univ_six] at hsum0 ⊢
      linear_combination 2 * (s₀ - s) * hsum0
    have hsq_le : dist z p ^ 2 ≤ dist z q ^ 2 := by
      rw [hdist_p, hdist_q]; nlinarith [sq_nonneg (s₀ - s)]
    nlinarith [dist_nonneg (x := z) (y := p), dist_nonneg (x := z) (y := q)]
  rw [le_antisymm (Metric.infDist_le_dist_of_mem hp_mem) hge, hdist_p]

private lemma mul_sin_ge_half_sq {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    (1 / 2 : ℝ) * u ^ 2 ≤ u * Real.sin u := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hcoef : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  have hcoef_u : (1 / 2 : ℝ) * u ^ 2 ≤ 2 / Real.pi * u ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg u)
  rcases le_total 0 u with hu0 | hu0
  · have hmul := mul_le_mul_of_nonneg_left (Real.mul_le_sin hu0 ((le_abs_self u).trans hu)) hu0
    linarith [show u * (2 / Real.pi * u) = 2 / Real.pi * u ^ 2 by ring]
  · have hmul := mul_le_mul_of_nonpos_left
      (Real.sin_le_mul (by linarith [(neg_le_abs u).trans hu]) hu0) hu0
    linarith [show u * (2 / Real.pi * u) = 2 / Real.pi * u ^ 2 by ring]

private lemma dot_tildeG6Field_le_neg_two_sum_sq {w : Fin 6 → ℝ}
    (hsum : ∑ i : Fin 6, w i = 0) (hnorm : ∑ i : Fin 6, w i ^ 2 < 1) :
    ∑ i : Fin 6, w i * tildeG6Field w i ≤ -2 * ∑ i : Fin 6, w i ^ 2 := by
  have habs_edge (i j : Fin 6) : |w j - w i| ≤ Real.pi / 2 := by
    by_cases hij : i = j
    · subst hij; simp only [sub_self, abs_zero]; positivity
    · have hpair : w i ^ 2 + w j ^ 2 ≤ ∑ l : Fin 6, w l ^ 2 := by
        simpa [Finset.sum_pair hij] using
          Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j}) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _) fun _ _ _ ↦ sq_nonneg _
      have hsq : (w j - w i) ^ 2 ≤ 2 * (w i ^ 2 + w j ^ 2) := by nlinarith [sq_nonneg (w i + w j)]
      have hpi3 : (2 : ℝ) ≤ (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
      have h2 : (w j - w i) ^ 2 ≤ (Real.pi / 2) ^ 2 := by linarith
      rw [← sq_abs] at h2; nlinarith [abs_nonneg (w j - w i), Real.pi_pos]
  have hc01 := mul_sin_ge_half_sq (habs_edge 0 1)
  have hc02 := mul_sin_ge_half_sq (habs_edge 0 2)
  have hc15 := mul_sin_ge_half_sq (habs_edge 1 5)
  have hc24 := mul_sin_ge_half_sq (habs_edge 2 4)
  have hc34 := mul_sin_ge_half_sq (habs_edge 3 4)
  have hc35 := mul_sin_ge_half_sq (habs_edge 3 5)
  have hs (a b : ℝ) : Real.sin (a - b) = -Real.sin (b - a) := by rw [← Real.sin_neg, neg_sub]
  simp only [Fin.sum_univ_six, tildeG6Field_apply_zero, tildeG6Field_apply_one,
    tildeG6Field_apply_two, tildeG6Field_apply_three, tildeG6Field_apply_four,
    tildeG6Field_apply_five, hs (w 0) (w 1), hs (w 0) (w 2), hs (w 1) (w 5), hs (w 2) (w 4),
    hs (w 3) (w 4), hs (w 3) (w 5)] at hsum ⊢
  nlinarith [sq_nonneg (w 4 - w 0), sq_nonneg (w 5 - w 0), sq_nonneg (w 5 - w 4),
    sq_nonneg (w 2 - w 1), sq_nonneg (w 3 - w 1), sq_nonneg (w 3 - w 2),
    sq_nonneg (w 0 + w 3), sq_nonneg (w 1 + w 4), sq_nonneg (w 2 + w 5)]

private lemma hasDerivAt_tildeG6ProjOrth {k : ℤ} {x : ℝ → EuclideanSpace ℝ (Fin 6)} {t : ℝ}
    (hx : HasDerivWithinAt x (tildeG6FieldEuc (x t)) (Set.Ici t) t) (i : Fin 6) :
    HasDerivWithinAt (fun s ↦ tildeG6ProjOrth k (x s) i)
      (tildeG6Field (EuclideanSpace.equiv (Fin 6) ℝ (x t)) i) (Set.Ici t) t := by
  have hcoord (j : Fin 6) :
      HasDerivWithinAt (fun s ↦ x s j) (tildeG6Field (EuclideanSpace.equiv (Fin 6) ℝ (x t)) j)
        (Set.Ici t) t :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j).comp
      (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt
      t hx
  have hmean :
      HasDerivWithinAt (fun s ↦ (∑ j : Fin 6, (x s j - tildeG6Equilibrium k j)) / 6) 0
        (Set.Ici t) t := by
    have hsum_d := HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hcoord j).sub_const (tildeG6Equilibrium k j)
    rw [sum_tildeG6Field] at hsum_d; simpa using hsum_d.div_const (6 : ℝ)
  have hsub := ((hcoord i).sub_const (tildeG6Equilibrium k i)).sub hmean
  change HasDerivWithinAt (fun s ↦ tildeG6ProjOrth k (x s) i)
    (tildeG6Field (EuclideanSpace.equiv (Fin 6) ℝ (x t)) i - 0) (Set.Ici t) t at hsub
  simpa only [sub_zero] using hsub

/-- For even `k`, the equilibrium line `tildeG6EquilibriumLine k` is exponentially set-stable
under the full nonlinear ODE `dx/dt = tildeG6FieldEuc(x)` on `EuclideanSpace ℝ (Fin 6)`. -/
theorem isSetExpStableOn_univ_tildeG6EquilibriumLine {k : ℤ} (hk : Even k) :
    ODE.IsSetExpStableOn tildeG6FieldEuc Set.univ (tildeG6EquilibriumLine k) := by
  let V : EuclideanSpace ℝ (Fin 6) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin 6, tildeG6ProjOrth k z i ^ 2
  have hV_eq (z : EuclideanSpace ℝ (Fin 6)) :
      V z = (1 / 2 : ℝ) * Metric.infDist z (tildeG6EquilibriumLine k) ^ 2 := by
    dsimp [V]; rw [infDist_tildeG6EquilibriumLine_sq]
  have hV_cont : ContinuousOn V Set.univ := by
    refine Continuous.continuousOn (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_))
    have hcoord (j : Fin 6) : Continuous (fun z : EuclideanSpace ℝ (Fin 6) ↦ z j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j).continuous.comp
        (EuclideanSpace.equiv (Fin 6) ℝ).continuous
    exact (((hcoord i).sub continuous_const).sub
      ((continuous_finsetSum _ fun j _ ↦ (hcoord j).sub continuous_const).div_const 6)).pow 2
  refine ODE.isSetExpStableOn_of_quadratic_lyapunov (V := V) (r₀ := 1) (c₁ := 1 / 2)
    (c₂ := 1 / 2) (c₃ := 2) zero_lt_one (by norm_num) (by norm_num) (by norm_num) hV_cont
    (fun z _ _ ↦ ⟨by rw [hV_eq], by rw [hV_eq]⟩) ?_
  intro x₀ _ x hx t ht hlt
  have hV_deriv :
      HasDerivWithinAt (V ∘ x)
        (∑ i : Fin 6,
          tildeG6ProjOrth k (x t) i * tildeG6Field (EuclideanSpace.equiv (Fin 6) ℝ (x t)) i)
        (Set.Ici t) t := by
    have hsq (i : Fin 6) :
        HasDerivWithinAt (fun s ↦ tildeG6ProjOrth k (x s) i ^ 2)
          (2 * tildeG6ProjOrth k (x t) i *
            tildeG6Field (EuclideanSpace.equiv (Fin 6) ℝ (x t)) i) (Set.Ici t) t := by
      simpa [mul_assoc] using
        (hasDerivAt_tildeG6ProjOrth ((hx.2.2 t ht).mono (Set.Ici_subset_Ici.mpr ht)) i).fun_pow 2
    refine ((HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hsq i).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  let w : Fin 6 → ℝ := tildeG6ProjOrth k (x t)
  have hfield_eq : tildeG6Field (EuclideanSpace.equiv (Fin 6) ℝ (x t)) = tildeG6Field w := by
    let s₀ : ℝ := (∑ j : Fin 6, (x t j - tildeG6Equilibrium k j)) / 6
    rw [show EuclideanSpace.equiv (Fin 6) ℝ (x t) =
        (fun i ↦ w i + tildeG6Equilibrium k i) + fun _ ↦ s₀ from by
      ext i; change x t i = (w i + tildeG6Equilibrium k i) + s₀
      dsimp [w, tildeG6ProjOrth, s₀]; ring,
      isLaplacianMap_tildeG6Field.apply_add_const, tildeG6Field_add_tildeG6Equilibrium_of_even hk]
  have hnorm_lt : ∑ i : Fin 6, w i ^ 2 < 1 := by
    rw [← infDist_tildeG6EquilibriumLine_sq]
    nlinarith [Metric.infDist_nonneg (x := x t) (s := tildeG6EquilibriumLine k)]
  refine ⟨∑ i : Fin 6, w i * tildeG6Field w i, by simpa only [w, hfield_eq] using hV_deriv, ?_⟩
  rw [infDist_tildeG6EquilibriumLine_sq]
  exact dot_tildeG6Field_le_neg_two_sum_sq (sum_tildeG6ProjOrth k (x t)) hnorm_lt

/-- For even `k`, `tildeG6EquilibriumLine k` is asymptotically set-stable on any domain
`X ⊆ EuclideanSpace ℝ (Fin 6)`, in particular on `tildeG6Cylinder k (π / 2)`. -/
theorem isSetAsympStableOn_tildeG6Cylinder_tildeG6EquilibriumLine {k : ℤ} (hk : Even k) :
    ODE.IsSetAsympStableOn tildeG6FieldEuc (tildeG6Cylinder k (Real.pi / 2))
      (tildeG6EquilibriumLine k) := by
  obtain ⟨δ₀, hδ₀, C, hC, c, hc, hbound⟩ :=
    (ODE.isSetExpStableOn_iff.mp (isSetExpStableOn_univ_tildeG6EquilibriumLine hk))
  refine ODE.IsSetExpStableOn.isSetAsympStableOn (ODE.isSetExpStableOn_iff.mpr
    ⟨δ₀, hδ₀, C, hC, c, hc, fun x₀ _ hdist x hx t ht ↦
      hbound x₀ (Set.mem_univ _) hdist x ⟨hx.1, fun _ _ ↦ Set.mem_univ _, hx.2.2⟩ t ht⟩)

private lemma tildeG6Field_along_unstableVec {k : ℤ} (hk : Odd k) (u : ℝ) :
    tildeG6Field (fun i ↦ tildeG6Equilibrium k i + u * tildeG6UnstableVec i) =
      fun i ↦ (2 * Real.sin (2 * u)) * tildeG6UnstableVec i := by
  obtain ⟨m, rfl⟩ := hk
  let πodd : ℝ := ((2 * m + 1 : ℤ) : ℝ) * Real.pi
  have hpos : Real.sin (πodd - u - u) = Real.sin (2 * u) := by
    rw [show πodd - u - u = (Real.pi - 2 * u) + (m : ℝ) * (2 * Real.pi) by
      dsimp [πodd]; push_cast; ring, Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
  have hneg : Real.sin (u - (πodd - u)) = -Real.sin (2 * u) := by
    rw [show u - (πodd - u) = -(πodd - u - u) by ring, Real.sin_neg, hpos]
  rw [show (fun i ↦ tildeG6Equilibrium (2 * m + 1) i + u * tildeG6UnstableVec i) =
      ![u, πodd - u, πodd - u, πodd - u, u, u] from by
    ext i; fin_cases i <;> simp [πodd, tildeG6UnstableVec, sub_eq_add_neg]]
  have hpos' : Real.sin ((πodd - u) - u) = Real.sin (2 * u) := by rwa [sub_sub, ← sub_sub]
  ext i
  fin_cases i <;> simp [tildeG6UnstableVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hpos', hneg] <;> ring

private lemma hasDerivAt_arctan_exp (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.arctan (c * Real.exp (4 * s)))
      (2 * Real.sin (2 * Real.arctan (c * Real.exp (4 * t)))) t := by
  let r : ℝ := c * Real.exp (4 * t)
  have hexp : HasDerivAt (fun s ↦ c * Real.exp (4 * s)) (c * (Real.exp (4 * t) * 4)) t :=
    ((Real.hasDerivAt_exp (4 * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (4 : ℝ))).const_mul c
  refine ((Real.hasDerivAt_arctan r).comp t hexp).congr_deriv ?_
  have h2sin : 2 * Real.sin (2 * Real.arctan r) = 4 * r / (1 + r ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + r ^ 2) * Real.sqrt (1 + r ^ 2) = 1 + r ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc 2 * (2 * (r / Real.sqrt (1 + r ^ 2)) * (1 / Real.sqrt (1 + r ^ 2)))
        = 4 * r / (Real.sqrt (1 + r ^ 2) * Real.sqrt (1 + r ^ 2)) := by ring
      _ = 4 * r / (1 + r ^ 2) := by rw [hsq]
  rw [h2sin]; dsimp [r]; ring

private noncomputable def unstableRay (k : ℤ) (c t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  (EuclideanSpace.equiv (Fin 6) ℝ).symm
    (fun i ↦ tildeG6Equilibrium k i + Real.arctan (c * Real.exp (4 * t)) * tildeG6UnstableVec i)

private lemma hasDerivAt_unstableRay {k : ℤ} (hk : Odd k) (c t : ℝ) :
    HasDerivAt (unstableRay k c) (tildeG6FieldEuc (unstableRay k c t)) t := by
  have hcoord : HasDerivAt
      (fun (s : ℝ) (i : Fin 6) ↦
        tildeG6Equilibrium k i + Real.arctan (c * Real.exp (4 * s)) * tildeG6UnstableVec i)
      (tildeG6Field (EuclideanSpace.equiv (Fin 6) ℝ (unstableRay k c t))) t := by
    rw [hasDerivAt_pi]; intro i
    have hu := ((hasDerivAt_arctan_exp c t).mul_const (tildeG6UnstableVec i)).const_add
      (tildeG6Equilibrium k i)
    let u : ℝ := Real.arctan (c * Real.exp (4 * t))
    have hfl := congrFun (tildeG6Field_along_unstableVec hk u) i
    have harg : EuclideanSpace.equiv (Fin 6) ℝ (unstableRay k c t) =
        fun j ↦ tildeG6Equilibrium k j + u * tildeG6UnstableVec j := rfl
    rwa [harg, hfl]
  exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hcoord

private lemma unstableRay_dist_sq (k : ℤ) (c t : ℝ) :
    ‖unstableRay k c t - tildeG6EquilibriumEuc k‖ ^ 2 =
      6 * Real.arctan (c * Real.exp (4 * t)) ^ 2 ∧
    Metric.infDist (unstableRay k c t) (tildeG6EquilibriumLine k) ^ 2 =
      6 * Real.arctan (c * Real.exp (4 * t)) ^ 2 := by
  have hsum : ∑ i : Fin 6, (Real.arctan (c * Real.exp (4 * t)) * tildeG6UnstableVec i) ^ 2 =
      6 * Real.arctan (c * Real.exp (4 * t)) ^ 2 := by
    simp only [Fin.sum_univ_six, tildeG6UnstableVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  have hmean : ∑ j : Fin 6, (unstableRay k c t j - tildeG6Equilibrium k j) = 0 := by
    rw [Finset.sum_congr rfl fun j _ ↦ show unstableRay k c t j - tildeG6Equilibrium k j =
        Real.arctan (c * Real.exp (4 * t)) * tildeG6UnstableVec j from by
      change (tildeG6Equilibrium k j +
        Real.arctan (c * Real.exp (4 * t)) * tildeG6UnstableVec j) -
        tildeG6Equilibrium k j = _; ring]
    simp only [Fin.sum_univ_six, tildeG6UnstableVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  refine ⟨?_, ?_⟩
  · rw [PiLp.norm_sq_eq_of_L2, ← hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖unstableRay k c t i - tildeG6EquilibriumEuc k i‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
    change (tildeG6Equilibrium k i + Real.arctan (c * Real.exp (4 * t)) * tildeG6UnstableVec i -
      tildeG6Equilibrium k i) ^ 2 = _; ring
  · rw [infDist_tildeG6EquilibriumLine_sq, ← hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [tildeG6ProjOrth]; rw [hmean]
    change ((tildeG6Equilibrium k i + Real.arctan (c * Real.exp (4 * t)) * tildeG6UnstableVec i -
      tildeG6Equilibrium k i) - 0 / 6) ^ 2 = _; ring

private lemma unstableRay_escape_params {δ : ℝ} (hδ : 0 < δ) :
    let c : ℝ := min 1 (δ / 4)
    let T : ℝ := -Real.log c / 4
    0 ≤ T ∧ 6 * Real.arctan (c * Real.exp (4 * 0)) ^ 2 < δ ^ 2 ∧
      1 < 6 * Real.arctan (c * Real.exp (4 * T)) ^ 2 := by
  intro c T
  have hc_pos : 0 < c := lt_min zero_lt_one (by linarith)
  have hT_nonneg : 0 ≤ T := by
    have := Real.log_nonpos hc_pos.le (min_le_left 1 (δ / 4)); dsimp [T]; linarith
  have hexpT : c * Real.exp (4 * T) = 1 := by
    rw [show 4 * T = -Real.log c by dsimp [T]; ring,
      Real.exp_neg, Real.exp_log hc_pos, mul_inv_cancel₀ hc_pos.ne']
  have harc_pos : 0 < Real.arctan c := by rwa [Real.arctan_pos]
  have harc_lt : Real.arctan c < c := Real.arctan_lt_self hc_pos
  have hc_le : c ≤ δ / 4 := min_le_right _ _
  refine ⟨hT_nonneg, ?_, ?_⟩
  · simp only [mul_zero, Real.exp_zero, mul_one]; nlinarith
  · rw [hexpT, Real.arctan_one]; nlinarith [Real.pi_gt_three]

/-- For odd `k`, the equilibrium `tildeG6EquilibriumEuc k` is nonlinearly Lyapunov unstable under
`dx/dt = tildeG6FieldEuc(x)`. -/
theorem not_isLyapunovStable_tildeG6Equilibrium_of_odd {k : ℤ} (hk : Odd k) :
    ¬ ODE.IsLyapunovStable tildeG6FieldEuc (tildeG6EquilibriumEuc k) := by
  rw [ODE.isLyapunovStable_iff]; rintro ⟨_, hstab⟩
  obtain ⟨δ, hδ, htrap⟩ := hstab 1 zero_lt_one
  let c : ℝ := min 1 (δ / 4); let T : ℝ := -Real.log c / 4
  obtain ⟨hT_nonneg, h0, hT⟩ := unstableRay_escape_params hδ
  have hsol : ODE.IsLocalForwardODESol tildeG6FieldEuc Set.univ (unstableRay k c 0) T
      (unstableRay k c) :=
    ⟨hT_nonneg, rfl, fun _ _ ↦ Set.mem_univ _,
      fun s _ ↦ (hasDerivAt_unstableRay hk c s).hasDerivWithinAt⟩
  have hinit : ‖unstableRay k c 0 - tildeG6EquilibriumEuc k‖ < δ := by
    rw [← (unstableRay_dist_sq k c 0).1] at h0
    nlinarith [norm_nonneg (unstableRay k c 0 - tildeG6EquilibriumEuc k)]
  have hT_lt := htrap T hT_nonneg (unstableRay k c) hsol hinit T ⟨hT_nonneg, le_rfl⟩
  rw [← (unstableRay_dist_sq k c T).1] at hT
  nlinarith [norm_nonneg (unstableRay k c T - tildeG6EquilibriumEuc k)]

/-- For odd `k`, the entire shifted equilibrium line `tildeG6EquilibriumLine k` is nonlinearly
set-Lyapunov unstable under `dx/dt = tildeG6FieldEuc(x)`. -/
theorem not_isSetLyapunovStableOn_univ_tildeG6EquilibriumLine_of_odd {k : ℤ} (hk : Odd k) :
    ¬ ODE.IsSetLyapunovStableOn tildeG6FieldEuc Set.univ (tildeG6EquilibriumLine k) := by
  rw [ODE.isSetLyapunovStableOn_iff]; intro hstab
  obtain ⟨δ, hδ, htrap⟩ := hstab 1 zero_lt_one
  let c : ℝ := min 1 (δ / 4); let T : ℝ := -Real.log c / 4
  obtain ⟨hT_nonneg, h0, hT⟩ := unstableRay_escape_params hδ
  have hsol : ODE.IsGlobalForwardODESol tildeG6FieldEuc Set.univ (unstableRay k c 0)
      (unstableRay k c) :=
    ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun s _ ↦ (hasDerivAt_unstableRay hk c s).hasDerivWithinAt⟩
  have hinit : Metric.infDist (unstableRay k c 0) (tildeG6EquilibriumLine k) < δ := by
    rw [← (unstableRay_dist_sq k c 0).2] at h0
    nlinarith [Metric.infDist_nonneg (x := unstableRay k c 0) (s := tildeG6EquilibriumLine k)]
  have hT_lt :=
    htrap (unstableRay k c 0) (Set.mem_univ _) hinit (unstableRay k c) hsol T hT_nonneg
  rw [← (unstableRay_dist_sq k c T).2] at hT
  nlinarith [Metric.infDist_nonneg (x := unstableRay k c T) (s := tildeG6EquilibriumLine k)]

end StabilityDichotomy

end Papers.arxiv_2308_09097
