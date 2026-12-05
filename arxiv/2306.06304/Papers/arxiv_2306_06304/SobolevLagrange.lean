module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Wei Li, Alberto F. Martín,
   "Finite element interpolated neural networks for solving forward and inverse problems",
   arXiv:2306.06304, https://arxiv.org/abs/2306.06304v2, DOI:
   https://doi.org/10.1016/j.cma.2023.116505. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import PaperLib.NumericalAnalysis.Interpolation.TensorHat
public import Papers.arxiv_2306_06304.Defs
public import TauCeti.Analysis.PDE.DirichletProblem

import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Sobolev Variational Formulation and Conforming Nodal $Q_1$ Spaces

Concrete Sobolev $H^1(\Omega)$ / $H^1_0(\Omega)$ realization of the continuous and finite element
convection-diffusion-reaction variational formulation of Badia, Li, and Martín
(`arXiv:2306.06304v2`):

1. **Open unit hypercube and interior tensor-product $Q_1$ hat functions (§2.2)**:
   axis-aligned unit hypercube `FiniteElement.unitOpenBox`, uniform interior grid nodes
   `FiniteElement.unitBoxInteriorNode`, Lipschitz-continuous tensor-product hat shape functions
   `FiniteElement.unitBoxQ1HatCont` satisfying the Kronecker delta relation at the interior nodes
   and vanishing on the topological frontier `frontier (unitOpenBox d)`, open nodal support cells
   `FiniteElement.unitBoxSupportBox`, and strict integral positivity on `unitOpenBox d`.
2. **Conforming Sobolev $H^1(\Omega)$ and $H^1_0(\Omega)$ lifts and `NodalLagrangeSpace` (§2.2)**:
   weak-derivative Sobolev lifts `FiniteElement.unitBoxQ1HatW1p` in `TauCeti.W1p` and zero-trace
   lifts `FiniteElement.unitBoxQ1HatW1p0` in `TauCeti.W1p0` via Rademacher weak differentiability
   and boundary continuity, linear independence in both `W1p` and `W1p0`, conforming nodal spaces
   `FiniteElement.unitIntervalP1ZeroSpace`, `FiniteElement.unitIntervalP1Space`,
   `FiniteElement.unitSquareQ1ZeroSpace`, `FiniteElement.unitSquareQ1Space`,
   `FiniteElement.unitCubeQ1ZeroSpace`, and `FiniteElement.unitCubeQ1Space`, together with almost
   everywhere agreement between abstract nodal synthesis/interpolation and pointwise continuous
   nodal evaluation.
3. **Convection-diffusion-reaction variational problem and 2D benchmark (§2.1, §2.2, §6.1.2)**:
   isotropic scalar diffusion `FiniteElement.isotropicDiffusion`, $L^2$ volume and mixed
   volume-Neumann forcing functionals `FiniteElement.volumeForcing` and
   `FiniteElement.mixedForcing` on `TauCeti.W1p`, bridge theorems linking
   `TauCeti.PDE.energyFormH1L` and `TauCeti.PDE.energyFormH1L0` to
   `FiniteElement.IsWeakLiftedSolution`, `FiniteElement.weakLiftedSolution`,
   `FiniteElement.fullWeakSolution`, and
   `FiniteElement.IsDiscreteWeakSolution`, and the non-symmetric 2D convection-diffusion-reaction
   benchmark `FiniteElement.cdrBenchmarkForm` ($\kappa = 1$, $\boldsymbol{\beta} = (2, 3)^{\top}$,
   $\sigma = 4$) with continuous and discrete Galerkin well-posedness across all mesh resolutions
   $m \in \mathbb{N}$ and strict energy/load positivity on the coarse and refined $Q_1$ spaces.

## Main declarations

* `FiniteElement.unitOpenBox`, `FiniteElement.unitBoxInteriorNode`,
  `FiniteElement.unitBoxSupportBox`, `FiniteElement.unitBoxQ1HatCont`
* `FiniteElement.lipschitzWith_unitBoxQ1HatCont`, `FiniteElement.unitBoxQ1HatCont_node`,
  `FiniteElement.unitBoxQ1HatCont_eq_zero_of_mem_frontier`,
  `FiniteElement.setIntegral_unitBoxQ1HatCont_pos`
* `FiniteElement.unitBoxQ1HatW1p`, `FiniteElement.unitBoxQ1HatW1p0`,
  `FiniteElement.linearIndependent_unitBoxQ1HatW1p`,
  `FiniteElement.linearIndependent_unitBoxQ1HatW1p0`
* `FiniteElement.finTwoGridEquiv`, `FiniteElement.finPowGridEquiv`,
  `FiniteElement.unitIntervalP1ZeroSpace`, `FiniteElement.unitIntervalP1Space`,
  `FiniteElement.unitSquareQ1ZeroSpace`, `FiniteElement.unitSquareQ1Space`,
  `FiniteElement.unitCubeQ1ZeroSpace`, `FiniteElement.unitCubeQ1Space`
* `FiniteElement.isotropicDiffusion`, `FiniteElement.volumeForcing`,
  `FiniteElement.mixedForcing`, `FiniteElement.cdrEnergyForm_eq_setIntegral`,
  `FiniteElement.isCoercive_energyFormH1L_w1p0_of_mass_lower_bound`,
  `FiniteElement.existsUnique_isDiscreteWeakSolution_galerkin`
* `FiniteElement.cdrBenchmarkDrift`, `FiniteElement.cdrBenchmarkForm`,
  `FiniteElement.isCoercive_cdrBenchmarkForm`, `FiniteElement.isCoercive_cdrBenchmarkForm_w1p0`,
  `FiniteElement.isCoercive_cdrBenchmarkForm_unitSquareQ1Space`,
  `FiniteElement.unitSquareConstForcing`,
  `FiniteElement.cdrBenchmarkForm_shape_self_pos`,
  `FiniteElement.cdrBenchmarkForm_unitSquareQ1Space_one_pos`,
  `FiniteElement.unitSquareConstForcing_shape_pos`,
  `FiniteElement.unitSquareConstForcing_unitSquareQ1Space_one_pos`,
  `FiniteElement.existsUnique_cdrBenchmark_weakLiftedSolution`,
  `FiniteElement.existsUnique_cdrBenchmark_discreteWeakSolution`,
  `FiniteElement.cdrBenchmark_discreteWeakSolution_ne_zero`

All declarations below live inside `namespace Papers.arxiv_2306_06304`.

## Source correspondence

* `method-forward.tex`:
  * `\label{subsec:cont-prob}`, `\label{eq:conv_diff_react_weak_residual}`:
    `FiniteElement.isotropicDiffusion`, `FiniteElement.volumeForcing`,
    `FiniteElement.mixedForcing`, `FiniteElement.cdrEnergyForm_eq_setIntegral`,
    `FiniteElement.energyFormH1L_bilinearComp_w1p0_eq`,
    `FiniteElement.isCoercive_energyFormH1L_w1p0_of_mass_lower_bound`,
    `FiniteElement.isWeakLiftedSolution_energyFormH1L_mixedForcing_iff`,
    `FiniteElement.fullWeakSolution_eq_dirichletWeakSolution`
  * `\label{sec:fem-appr}`, `\label{eq:conv_diff_react_fe_weak_form}`:
    `FiniteElement.unitOpenBox`, `FiniteElement.unitBoxInteriorNode`,
    `FiniteElement.unitBoxQ1HatCont`, `FiniteElement.unitBoxQ1HatW1p`,
    `FiniteElement.unitBoxQ1HatW1p0`, `FiniteElement.unitIntervalP1Space`,
    `FiniteElement.unitSquareQ1Space`, `FiniteElement.unitCubeQ1Space`,
    `FiniteElement.unitSquareQ1Space_space_le_w1p0`,
    `FiniteElement.value_interp_unitSquareQ1Space_ae`,
    `FiniteElement.existsUnique_isDiscreteWeakSolution_galerkin`
* `numexp.tex`:
  * `\label{subsubsec:singular_cdr_eq_exp}` (`numexp.tex:112`, $\Omega = (0, 1)^2$, $\kappa = 1$,
    $\boldsymbol{\beta} = [2, 3]^{\top}$, $\sigma = 4$):
    `FiniteElement.cdrBenchmarkDrift`, `FiniteElement.cdrBenchmarkForm`,
    `FiniteElement.isCoercive_cdrBenchmarkForm`, `FiniteElement.isCoercive_cdrBenchmarkForm_w1p0`,
    `FiniteElement.isCoercive_cdrBenchmarkForm_unitSquareQ1Space`,
    `FiniteElement.unitSquareConstForcing`, `FiniteElement.cdrBenchmarkForm_shape_self_pos`,
    `FiniteElement.cdrBenchmarkForm_unitSquareQ1Space_one_pos`,
    `FiniteElement.unitSquareConstForcing_shape_pos`,
    `FiniteElement.unitSquareConstForcing_unitSquareQ1Space_one_pos`,
    `FiniteElement.existsUnique_cdrBenchmark_weakLiftedSolution`,
    `FiniteElement.existsUnique_cdrBenchmark_discreteWeakSolution`,
    `FiniteElement.cdrBenchmark_discreteWeakSolution_ne_zero`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06304

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace FiniteElement

open _root_.FiniteElement

/-! ### 1. Open Unit Hypercube and Interior Tensor-Product $Q_1$ Hat Functions -/

section UnitOpenBox

open PaperLib

/-- The open unit hypercube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitOpenBox (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  openBox (fun _ ↦ 0) (fun _ ↦ 1)

theorem unitOpenBox_def (d : ℕ) :
    unitOpenBox d = openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) := by
  rfl

@[simp, grind =]
theorem mem_unitOpenBox_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitOpenBox d ↔ ∀ k : Fin d, 0 < x k ∧ x k < 1 :=
  mem_openBox_iff

/-- Convexity of the open unit hypercube `(0, 1)^d`. -/
theorem convex_unitOpenBox (d : ℕ) :
    Convex ℝ (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))) :=
  convex_openBox (fun _ ↦ 0) (fun _ ↦ 1)

/-- Boundedness of the open unit hypercube `(0, 1)^d`. -/
theorem isBounded_unitOpenBox (d : ℕ) :
    Bornology.IsBounded (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))) :=
  isBounded_openBox (fun _ ↦ 0) (fun _ ↦ 1)

/-- Nonemptiness of the open unit hypercube `(0, 1)^d`. -/
theorem nonempty_unitOpenBox (d : ℕ) :
    (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  nonempty_openBox fun _ ↦ zero_lt_one

/-- The Lebesgue volume of `(0, 1)^d` equals `1`. -/
@[simp, grind =]
theorem volume_unitOpenBox (d : ℕ) :
    volume (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  rw [unitOpenBox_def, volume_openBox]
  simp

/-- Positivity of the Lebesgue volume of `(0, 1)^d`. -/
theorem volume_unitOpenBox_pos (d : ℕ) :
    0 < volume (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))) :=
  volume_openBox_pos fun _ ↦ zero_lt_one

/-- Finiteness of the Lebesgue volume of `(0, 1)^d`. -/
theorem volume_unitOpenBox_ne_top (d : ℕ) :
    volume (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
  volume_openBox_ne_top (fun _ ↦ 0) (fun _ ↦ 1)

/-- Restricted Lebesgue measure on `unitOpenBox d` is a finite measure. -/
instance instIsFiniteMeasureRestrictUnitOpenBox (d : ℕ) :
    IsFiniteMeasure (volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))) :=
  isFiniteMeasure_restrict.mpr (volume_unitOpenBox_ne_top d)

/-- Every point in the closure of `unitOpenBox d` has coordinates in `[0, 1]`. -/
theorem closure_unitOpenBox_subset (d : ℕ) :
    closure (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {x | ∀ k : Fin d, 0 ≤ x k ∧ x k ≤ 1} := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, 0 ≤ x k ∧ x k ≤ 1} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, 0 ≤ x k ∧ x k ≤ 1} =
        ⋂ k : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) k) ⁻¹' Icc (0 : ℝ) 1 := by
      ext x
      simp [mem_Icc]
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (EuclideanSpace.proj k).continuous
  exact closure_minimal
    (fun x hx k ↦ ⟨(mem_unitOpenBox_iff.mp hx k).1.le, (mem_unitOpenBox_iff.mp hx k).2.le⟩)
    hclosed

/-- Every point on the topological frontier of `unitOpenBox d` has all coordinates in `[0, 1]` and
at least one coordinate equal to `0` or `1`. -/
theorem frontier_unitOpenBox_coord {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))) :
    (∀ k : Fin d, 0 ≤ x k ∧ x k ≤ 1) ∧ ∃ k : Fin d, x k = 0 ∨ x k = 1 := by
  have hcl : ∀ k : Fin d, 0 ≤ x k ∧ x k ≤ 1 := closure_unitOpenBox_subset d hx.1
  have hnot : x ∉ (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))) := by
    have h2 := hx.2
    rwa [(unitOpenBox d).isOpen.interior_eq] at h2
  rw [SetLike.mem_coe, mem_unitOpenBox_iff] at hnot
  push Not at hnot
  obtain ⟨k, hk⟩ := hnot
  refine ⟨hcl, k, ?_⟩
  by_cases h0 : 0 < x k
  · right
    linarith [hk h0, (hcl k).2]
  · left
    linarith [(hcl k).1]

/-- For `1 ≤ d`, the origin `0` lies on `frontier (unitOpenBox d)`, witnessing that the boundary is
nonempty. -/
theorem zero_mem_frontier_unitOpenBox {d : ℕ} (hd : 1 ≤ d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      frontier (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩
  · let r : ℝ := min (1 / 2) (ε / (2 * ((d : ℝ) + 1)))
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_lt_one : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ r),
      mem_unitOpenBox_iff.mpr fun _ ↦ ⟨hr_pos, hr_lt_one⟩, ?_⟩
    rw [dist_zero_left, EuclideanSpace.norm_eq]
    have hsum : ∑ _ : Fin d, ‖r‖ ^ 2 = (d : ℝ) * r ^ 2 := by
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsum, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr_pos.le]
    have hsqrt_le : √(d : ℝ) ≤ (d : ℝ) + 1 := by
      have hsq : (√(d : ℝ)) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg d)]
        nlinarith [ (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ]
      exact le_of_sq_le_sq hsq (by positivity)
    have hr_eps : r ≤ ε / (2 * ((d : ℝ) + 1)) := min_le_right _ _
    calc
      √(d : ℝ) * r ≤ ((d : ℝ) + 1) * (ε / (2 * ((d : ℝ) + 1))) :=
        mul_le_mul hsqrt_le hr_eps hr_pos.le (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  · rw [(unitOpenBox d).isOpen.interior_eq, SetLike.mem_coe, mem_unitOpenBox_iff]
    intro h
    exact (lt_irrefl (0 : ℝ)) (h ⟨0, hd⟩).1

/-- Interior regular-grid Lagrangian node `k ↦ (z_k + 1) / (m + 1)` inside `(0, 1)^d` for a uniform
mesh with `m` interior subdivisions per coordinate direction. -/
def unitBoxInteriorNode (d m : ℕ) (z : Fin d → Fin m) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ (((z k : ℕ) : ℝ) + 1) / ((m : ℝ) + 1))

theorem unitBoxInteriorNode_def (d m : ℕ) (z : Fin d → Fin m) :
    unitBoxInteriorNode d m z =
      WithLp.toLp 2 (fun k ↦ (((z k : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) := by
  rfl

@[simp, grind =]
theorem unitBoxInteriorNode_apply (d m : ℕ) (z : Fin d → Fin m) (k : Fin d) :
    unitBoxInteriorNode d m z k = (((z k : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) := by
  rfl

/-- Every interior grid node `unitBoxInteriorNode d m z` belongs to `unitOpenBox d`. -/
theorem unitBoxInteriorNode_mem_unitOpenBox (d m : ℕ) (z : Fin d → Fin m) :
    unitBoxInteriorNode d m z ∈ unitOpenBox d := by
  rw [mem_unitOpenBox_iff]
  intro k
  rw [unitBoxInteriorNode_apply]
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hzk_lt : ((z k : ℕ) : ℝ) + 1 < (m : ℝ) + 1 := by
    exact_mod_cast Nat.add_lt_add_right (z k).isLt 1
  exact ⟨div_pos (by positivity) hm, (div_lt_one hm).mpr hzk_lt⟩

/-- Distinct grid multi-indices give distinct interior nodes in `EuclideanSpace ℝ (Fin d)`. -/
theorem unitBoxInteriorNode_injective (d m : ℕ) :
    Function.Injective (unitBoxInteriorNode d m) := by
  intro z w h
  ext k
  have hk := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) h
  simp only [unitBoxInteriorNode_apply] at hk
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (((z k : ℕ) : ℝ) + 1) = (((w k : ℕ) : ℝ) + 1) := by
    have h1 := congrArg (· * ((m : ℝ) + 1)) hk
    simpa only [div_mul_cancel₀ _ hm] using h1
  have hcast : ((z k : ℕ) : ℝ) = ((w k : ℕ) : ℝ) := by linarith
  exact Nat.cast_injective hcast

/-- Open support sub-box `∏_k (z_k / (m + 1), (z_k + 2) / (m + 1))` centered at
`unitBoxInteriorNode d m z` inside `unitOpenBox d`. -/
def unitBoxSupportBox (d m : ℕ) (z : Fin d → Fin m) : Opens (EuclideanSpace ℝ (Fin d)) :=
  openBox (fun k ↦ ((z k : ℕ) : ℝ) / ((m : ℝ) + 1))
    (fun k ↦ (((z k : ℕ) : ℝ) + 2) / ((m : ℝ) + 1))

theorem unitBoxSupportBox_def (d m : ℕ) (z : Fin d → Fin m) :
    unitBoxSupportBox d m z =
      openBox (fun k ↦ ((z k : ℕ) : ℝ) / ((m : ℝ) + 1))
        (fun k ↦ (((z k : ℕ) : ℝ) + 2) / ((m : ℝ) + 1)) := by
  rfl

/-- Every nodal support sub-box `unitBoxSupportBox d m z` is contained in `unitOpenBox d`. -/
theorem unitBoxSupportBox_le_unitOpenBox (d m : ℕ) (z : Fin d → Fin m) :
    unitBoxSupportBox d m z ≤ unitOpenBox d := by
  intro x hx
  rw [mem_unitOpenBox_iff]
  rw [unitBoxSupportBox_def, mem_openBox_iff] at hx
  intro k
  have hxk := hx k
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hlo : 0 ≤ ((z k : ℕ) : ℝ) / ((m : ℝ) + 1) := by positivity
  have hhi : (((z k : ℕ) : ℝ) + 2) / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm]
    have hle : (z k : ℕ) + 2 ≤ m + 1 := Nat.add_le_add_right (Nat.succ_le_of_lt (z k).isLt) 1
    exact_mod_cast hle
  exact ⟨hlo.trans_lt hxk.1, hxk.2.trans_le hhi⟩

/-- The node `unitBoxInteriorNode d m z` lies in its support sub-box `unitBoxSupportBox d m z`. -/
theorem unitBoxInteriorNode_mem_unitBoxSupportBox (d m : ℕ) (z : Fin d → Fin m) :
    unitBoxInteriorNode d m z ∈ unitBoxSupportBox d m z := by
  rw [unitBoxSupportBox_def, mem_openBox_iff]
  intro k
  rw [unitBoxInteriorNode_apply]
  have hm : 0 < (m : ℝ) + 1 := by positivity
  exact ⟨div_lt_div_of_pos_right (by linarith) hm, div_lt_div_of_pos_right (by linarith) hm⟩

/-- Multidimensional tensor-product $Q_1$ hat function centered at `unitBoxInteriorNode d m z`:
`x ↦ ∏ k : Fin d, hat1D ((m + 1) * x k - (z k + 1))`. -/
def unitBoxQ1HatCont (d m : ℕ) (z : Fin d → Fin m) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin d, NumericalAnalysis.hat1D (((m : ℝ) + 1) * x k - (((z k : ℕ) : ℝ) + 1))

theorem unitBoxQ1HatCont_def (d m : ℕ) (z : Fin d → Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    unitBoxQ1HatCont d m z x =
      ∏ k : Fin d, NumericalAnalysis.hat1D (((m : ℝ) + 1) * x k - (((z k : ℕ) : ℝ) + 1)) := by
  rfl

/-- Representation of `unitBoxQ1HatCont` via `NumericalAnalysis.tensorHat`. -/
theorem unitBoxQ1HatCont_eq_tensorHat (d m : ℕ) (z : Fin d → Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    unitBoxQ1HatCont d m z x =
      NumericalAnalysis.tensorHat
        (fun k : Fin d ↦ ((m : ℝ) + 1) * x k - (((z k : ℕ) : ℝ) + 1)) := by
  rw [unitBoxQ1HatCont_def, NumericalAnalysis.tensorHat_def]

/-- Nonnegativity of `unitBoxQ1HatCont`. -/
theorem unitBoxQ1HatCont_nonneg (d m : ℕ) (z : Fin d → Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ unitBoxQ1HatCont d m z x := by
  rw [unitBoxQ1HatCont_eq_tensorHat]
  exact NumericalAnalysis.tensorHat_nonneg _

/-- Upper bound `unitBoxQ1HatCont d m z x ≤ 1`. -/
theorem unitBoxQ1HatCont_le_one (d m : ℕ) (z : Fin d → Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    unitBoxQ1HatCont d m z x ≤ 1 := by
  rw [unitBoxQ1HatCont_eq_tensorHat]
  exact NumericalAnalysis.tensorHat_le_one _

/-- Norm bound `‖unitBoxQ1HatCont d m z x‖ ≤ 1`. -/
theorem norm_unitBoxQ1HatCont_le_one (d m : ℕ) (z : Fin d → Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖unitBoxQ1HatCont d m z x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (unitBoxQ1HatCont_nonneg d m z x)]
  exact unitBoxQ1HatCont_le_one d m z x

/-- Global Lipschitz continuity of `unitBoxQ1HatCont d m z` on `EuclideanSpace ℝ (Fin d)` with
constant `d * (m + 1)`. -/
theorem lipschitzWith_unitBoxQ1HatCont (d m : ℕ) (z : Fin d → Fin m) :
    LipschitzWith ((d : ℝ≥0) * ((m : ℝ≥0) + 1)) (unitBoxQ1HatCont d m z) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, unitBoxQ1HatCont_eq_tensorHat, unitBoxQ1HatCont_eq_tensorHat]
  have hm : 0 ≤ (m : ℝ) + 1 := by positivity
  calc
    |NumericalAnalysis.tensorHat (fun k : Fin d ↦ ((m : ℝ) + 1) * x k - (((z k : ℕ) : ℝ) + 1)) -
        NumericalAnalysis.tensorHat (fun k : Fin d ↦ ((m : ℝ) + 1) * y k - (((z k : ℕ) : ℝ) + 1))|
      ≤ ∑ k : Fin d,
          |(((m : ℝ) + 1) * x k - (((z k : ℕ) : ℝ) + 1)) -
            (((m : ℝ) + 1) * y k - (((z k : ℕ) : ℝ) + 1))| :=
        NumericalAnalysis.abs_tensorHat_sub_le_sum _ _
    _ = ∑ k : Fin d, ((m : ℝ) + 1) * |x k - y k| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (((m : ℝ) + 1) * x k - (((z k : ℕ) : ℝ) + 1)) -
            (((m : ℝ) + 1) * y k - (((z k : ℕ) : ℝ) + 1)) = ((m : ℝ) + 1) * (x k - y k) by ring,
          abs_mul, abs_of_nonneg hm]
    _ ≤ ∑ _ : Fin d, ((m : ℝ) + 1) * dist x y := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ hm
        rw [dist_eq_norm]
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) k
    _ = ↑((d : ℝ≥0) * ((m : ℝ≥0) + 1)) * dist x y := by
        simp [mul_assoc]

/-- Continuity of `unitBoxQ1HatCont d m z` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_unitBoxQ1HatCont (d m : ℕ) (z : Fin d → Fin m) :
    Continuous (unitBoxQ1HatCont d m z) :=
  (lipschitzWith_unitBoxQ1HatCont d m z).continuous

/-- Kronecker delta property of `unitBoxQ1HatCont` at the interior grid nodes. -/
@[simp, grind =]
theorem unitBoxQ1HatCont_node (d m : ℕ) (z w : Fin d → Fin m) :
    unitBoxQ1HatCont d m z (unitBoxInteriorNode d m w) = if z = w then 1 else 0 := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have harg : ∀ k : Fin d,
      ((m : ℝ) + 1) * unitBoxInteriorNode d m w k - (((z k : ℕ) : ℝ) + 1) =
        (((w k : ℕ) : ℤ) - ((z k : ℕ) : ℤ) : ℤ) := by
    intro k
    rw [unitBoxInteriorNode_apply, mul_div_cancel₀ _ hm]
    push_cast
    ring
  rw [unitBoxQ1HatCont_def]
  split_ifs with hzw
  · subst hzw
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [harg k, sub_self, Int.cast_zero, NumericalAnalysis.hat1D_zero]
  · have ⟨k, hk⟩ : ∃ k : Fin d, z k ≠ w k := by
      by_contra hall
      push Not at hall
      exact hzw (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    have hzne : ((w k : ℕ) : ℤ) - ((z k : ℕ) : ℤ) ≠ 0 := by
      intro hsub
      apply hk
      exact Fin.ext (Int.ofNat.inj (sub_eq_zero.mp hsub).symm)
    rw [harg k, NumericalAnalysis.hat1D_intCast, ite_eq_right hzne]

/-- Every interior tensor-product hat function `unitBoxQ1HatCont d m z` vanishes identically on
`frontier (unitOpenBox d)`. -/
theorem unitBoxQ1HatCont_eq_zero_of_mem_frontier {d m : ℕ} {z : Fin d → Fin m}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))) :
    unitBoxQ1HatCont d m z x = 0 := by
  obtain ⟨_, k, hk⟩ := frontier_unitOpenBox_coord hx
  rw [unitBoxQ1HatCont_def]
  refine Finset.prod_eq_zero (Finset.mem_univ k)
    (NumericalAnalysis.hat1D_eq_zero_of_one_le_abs ?_)
  rcases hk with hk0 | hk1
  · rw [hk0, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    linarith [ (Nat.cast_nonneg (z k : ℕ) : (0 : ℝ) ≤ (z k : ℕ)) ]
  · rw [hk1, mul_one]
    have hle : ((z k : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (z k).isLt
    exact (by linarith : (1 : ℝ) ≤ ((m : ℝ) + 1) - (((z k : ℕ) : ℝ) + 1)).trans (le_abs_self _)

/-- Strict positivity characterization: `unitBoxQ1HatCont d m z x > 0` if and only if `x` lies in
`unitBoxSupportBox d m z`. -/
theorem unitBoxQ1HatCont_pos_iff (d m : ℕ) (z : Fin d → Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < unitBoxQ1HatCont d m z x ↔ x ∈ unitBoxSupportBox d m z := by
  rw [unitBoxQ1HatCont_eq_tensorHat, NumericalAnalysis.tensorHat_pos_iff, unitBoxSupportBox_def,
    mem_openBox_iff]
  have hm : 0 < (m : ℝ) + 1 := by positivity
  refine forall_congr' fun k ↦ ?_
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(div_lt_iff₀ hm).mpr (by linarith), (lt_div_iff₀ hm).mpr (by linarith)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith [(div_lt_iff₀ hm).mp h1], by linarith [(lt_div_iff₀ hm).mp h2]⟩

/-- Integrability of `unitBoxQ1HatCont d m z` on `unitOpenBox d`. -/
theorem integrableOn_unitBoxQ1HatCont (d m : ℕ) (z : Fin d → Fin m) :
    IntegrableOn (unitBoxQ1HatCont d m z) (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))
      volume :=
  Integrable.of_bound (continuous_unitBoxQ1HatCont d m z).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ norm_unitBoxQ1HatCont_le_one d m z x)

/-- Strict positivity of the integral of every interior $Q_1$ hat function over `unitOpenBox d`. -/
theorem setIntegral_unitBoxQ1HatCont_pos (d m : ℕ) (z : Fin d → Fin m) :
    0 < ∫ x in (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))), unitBoxQ1HatCont d m z x := by
  let Q : Opens (EuclideanSpace ℝ (Fin d)) :=
    openBox (fun k ↦ (((z k : ℕ) : ℝ) + 1 / 2) / ((m : ℝ) + 1))
      (fun k ↦ (((z k : ℕ) : ℝ) + 3 / 2) / ((m : ℝ) + 1))
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hQ_sub : (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    rw [SetLike.mem_coe, mem_unitOpenBox_iff]
    rw [SetLike.mem_coe, mem_openBox_iff] at hx
    intro k
    have hxk := hx k
    have hlo : 0 < (((z k : ℕ) : ℝ) + 1 / 2) / ((m : ℝ) + 1) := by positivity
    have hzk : ((z k : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (z k).isLt
    have hhi : (((z k : ℕ) : ℝ) + 3 / 2) / ((m : ℝ) + 1) < 1 := by
      rw [div_lt_one hm]
      linarith
    exact ⟨hlo.trans hxk.1, hxk.2.trans hhi⟩
  have hQ_lower : ∀ x ∈ (Q : Set (EuclideanSpace ℝ (Fin d))),
      (1 / 2 : ℝ) ^ d ≤ unitBoxQ1HatCont d m z x := by
    intro x hx
    rw [unitBoxQ1HatCont_def, show (1 / 2 : ℝ) ^ d = ∏ _ : Fin d, (1 / 2 : ℝ) by simp]
    gcongr with k _
    have hxk := mem_openBox_iff.mp hx k
    have h1 : (((z k : ℕ) : ℝ) + 1 / 2) < ((m : ℝ) + 1) * x k := by
      simpa [mul_comm] using (div_lt_iff₀ hm).mp hxk.1
    have h2 : ((m : ℝ) + 1) * x k < (((z k : ℕ) : ℝ) + 3 / 2) := by
      simpa [mul_comm] using (lt_div_iff₀ hm).mp hxk.2
    have habs : |((m : ℝ) + 1) * x k - (((z k : ℕ) : ℝ) + 1)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [NumericalAnalysis.hat1D_eq_one_sub_abs_of_abs_le_one (habs.trans (by norm_num))]
    linarith
  have hQ_vol_pos : 0 < (volume (Q : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
    ENNReal.toReal_pos
      (volume_openBox_pos fun k ↦ div_lt_div_of_pos_right (by linarith) hm).ne'
      (volume_openBox_ne_top _ _)
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) ^ d)
      (Q : Set (EuclideanSpace ℝ (Fin d))) volume := by
    have : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
      isFiniteMeasure_restrict.mpr (volume_openBox_ne_top _ _)
    exact integrable_const _
  have hint_Q : IntegrableOn (unitBoxQ1HatCont d m z)
      (Q : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (integrableOn_unitBoxQ1HatCont d m z).mono_set hQ_sub
  calc
    0 < (volume (Q : Set (EuclideanSpace ℝ (Fin d)))).toReal * (1 / 2 : ℝ) ^ d := by positivity
    _ = ∫ _ in (Q : Set (EuclideanSpace ℝ (Fin d))), (1 / 2 : ℝ) ^ d := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    _ ≤ ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), unitBoxQ1HatCont d m z x :=
        setIntegral_mono_on hint_const hint_Q Q.isOpen.measurableSet hQ_lower
    _ ≤ ∫ x in (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))), unitBoxQ1HatCont d m z x :=
        setIntegral_mono_set (integrableOn_unitBoxQ1HatCont d m z)
          (Filter.Eventually.of_forall fun x ↦ unitBoxQ1HatCont_nonneg d m z x)
          (Filter.Eventually.of_forall hQ_sub)

/-- Explicit strict integral positivity of the 2D coarse $Q_1$ hat function (`d = 2`, `m = 1`) on
`unitOpenBox 2`. -/
theorem setIntegral_unitBoxQ1HatCont_two_one_pos (z : Fin 2 → Fin 1) :
    0 < ∫ x in (unitOpenBox 2 : Set (EuclideanSpace ℝ (Fin 2))), unitBoxQ1HatCont 2 1 z x :=
  setIntegral_unitBoxQ1HatCont_pos 2 1 z

end UnitOpenBox

/-! ### 2. Canonical Sobolev Lifts into `TauCeti.W1p` / `TauCeti.W1p0` and `NodalLagrangeSpace` -/

section SobolevQ1Spaces

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

private theorem exists_unitBoxQ1HatW1p (d m : ℕ) (z : Fin d → Fin m) :
    ∃ v : TauCeti.W1p volume (unitOpenBox d) 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))]
        unitBoxQ1HatCont d m z ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (fderiv ℝ (unitBoxQ1HatCont d m z) x) := by
  have hlip := lipschitzWith_unitBoxQ1HatCont d m z
  have hloc : LocallyLipschitzOn (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))
      (unitBoxQ1HatCont d m z) :=
    fun _ _ ↦ ⟨_, Set.univ, Filter.univ_mem, hlip.lipschitzOnWith⟩
  have hweak : TauCeti.HasWeakFDerivOn volume (unitOpenBox d)
      (unitBoxQ1HatCont d m z) (fderiv ℝ (unitBoxQ1HatCont d m z)) :=
    hloc.hasWeakFDerivOn_fderiv
  have hu : MemLp (unitBoxQ1HatCont d m z) 2
      (volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))) :=
    MemLp.of_bound (continuous_unitBoxQ1HatCont d m z).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ norm_unitBoxQ1HatCont_le_one d m z x)
  have hD : MemLp (fderiv ℝ (unitBoxQ1HatCont d m z)) 2
      (volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))) :=
    MemLp.of_bound hweak.locallyIntegrableOn_deriv.aestronglyMeasurable
      ((d : ℝ≥0) * ((m : ℝ≥0) + 1) : ℝ)
      (Filter.Eventually.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hlip)
  exact TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hD hweak

/-- Canonical $H^1((0, 1)^d)$ Sobolev lift of the interior tensor-product hat function
`unitBoxQ1HatCont d m z`. -/
def unitBoxQ1HatW1p (d m : ℕ) (z : Fin d → Fin m) :
    TauCeti.W1p volume (unitOpenBox d) 2 :=
  (exists_unitBoxQ1HatW1p d m z).choose

/-- Almost-everywhere agreement between `W1p.value (unitBoxQ1HatW1p d m z)` and
`unitBoxQ1HatCont d m z` on `unitOpenBox d`. -/
theorem value_unitBoxQ1HatW1p_ae (d m : ℕ) (z : Fin d → Fin m) :
    TauCeti.W1p.value (unitBoxQ1HatW1p d m z)
      =ᵐ[volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))]
      unitBoxQ1HatCont d m z := by
  exact (exists_unitBoxQ1HatW1p d m z).choose_spec.1

/-- Almost-everywhere identification of `W1p.gradient (unitBoxQ1HatW1p d m z)` with the Riesz dual
of `fderiv ℝ (unitBoxQ1HatCont d m z)` on `unitOpenBox d`. -/
theorem gradient_unitBoxQ1HatW1p_ae (d m : ℕ) (z : Fin d → Fin m) :
    TauCeti.W1p.gradient (unitBoxQ1HatW1p d m z)
      =ᵐ[volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (unitBoxQ1HatCont d m z) x) := by
  exact (exists_unitBoxQ1HatW1p d m z).choose_spec.2

/-- Uniqueness characterization of `unitBoxQ1HatW1p d m z` by its almost-everywhere value on
`unitOpenBox d`. -/
theorem eq_unitBoxQ1HatW1p_of_value_ae {d m : ℕ} {z : Fin d → Fin m}
    {v : TauCeti.W1p volume (unitOpenBox d) 2}
    (hv : TauCeti.W1p.value v
      =ᵐ[volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))]
      unitBoxQ1HatCont d m z) :
    v = unitBoxQ1HatW1p d m z :=
  TauCeti.W1p.ext_value (Lp.ext (hv.trans (value_unitBoxQ1HatW1p_ae d m z).symm))

/-- Every interior tensor-product hat lift `unitBoxQ1HatW1p d m z` belongs to the zero-trace
Sobolev subspace `TauCeti.w1p0Submodule volume (unitOpenBox d) 2`. -/
theorem unitBoxQ1HatW1p_mem_w1p0Submodule (d m : ℕ) (z : Fin d → Fin m) :
    unitBoxQ1HatW1p d m z ∈ TauCeti.w1p0Submodule volume (unitOpenBox d) 2 :=
  TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
    (isBounded_unitOpenBox d) (continuous_unitBoxQ1HatCont d m z).continuousOn
    (fun _ hx ↦ unitBoxQ1HatCont_eq_zero_of_mem_frontier hx)
    (value_unitBoxQ1HatW1p_ae d m z)

/-- Canonical zero-trace $H^1_0((0, 1)^d)$ Sobolev lift of `unitBoxQ1HatCont d m z`. -/
def unitBoxQ1HatW1p0 (d m : ℕ) (z : Fin d → Fin m) :
    TauCeti.W1p0 volume (unitOpenBox d) 2 :=
  ⟨unitBoxQ1HatW1p d m z, unitBoxQ1HatW1p_mem_w1p0Submodule d m z⟩

theorem unitBoxQ1HatW1p0_def (d m : ℕ) (z : Fin d → Fin m) :
    unitBoxQ1HatW1p0 d m z =
      ⟨unitBoxQ1HatW1p d m z, unitBoxQ1HatW1p_mem_w1p0Submodule d m z⟩ := by
  rfl

@[simp, grind =]
theorem coe_unitBoxQ1HatW1p0 (d m : ℕ) (z : Fin d → Fin m) :
    (unitBoxQ1HatW1p0 d m z : TauCeti.W1p volume (unitOpenBox d) 2) =
      unitBoxQ1HatW1p d m z := by
  rfl

/-- Almost-everywhere value formula for a finite linear combination of `unitBoxQ1HatW1p`. -/
theorem value_sum_unitBoxQ1HatW1p_ae {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {d m : ℕ} (idx : ι → Fin d → Fin m) :
    ∀ᵐ x ∂volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value (∑ i ∈ s, c i • unitBoxQ1HatW1p d m (idx i)) x =
        ∑ i ∈ s, c i * unitBoxQ1HatCont d m (idx i) x := by
  have hsmul : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value (c i • unitBoxQ1HatW1p d m (idx i)) x =
        c i * unitBoxQ1HatCont d m (idx i) x := fun i _ ↦ by
    filter_upwards [TauCeti.W1p.value_smul_ae (c i) (unitBoxQ1HatW1p d m (idx i)),
      value_unitBoxQ1HatW1p_ae d m (idx i)] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  filter_upwards [TauCeti.W1p.value_finsetSum_ae s
      (fun i ↦ c i • unitBoxQ1HatW1p d m (idx i)),
    s.eventually_all.mpr hsmul] with x hsum hall
  rw [hsum]
  exact Finset.sum_congr rfl hall

private lemma eq_zero_on_open_of_continuous_of_ae_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (hae : g
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (0 : EuclideanSpace ℝ (Fin d) → ℝ))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω) :
    g x₀ = 0 := by
  by_contra hne
  let V : Set (EuclideanSpace ℝ (Fin d)) := (Ω : Set _) ∩ {x | g x ≠ 0}
  have hVopen : IsOpen V := Ω.isOpen.inter (isOpen_compl_singleton.preimage hg)
  have hVpos : volume V ≠ 0 := hVopen.measure_ne_zero volume ⟨x₀, hx₀, hne⟩
  have hnull : ∀ᵐ x ∂volume, x ∈ (Ω : Set _) → g x = 0 :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mp hae
  have hVsub : V ⊆ {x | ¬(x ∈ (Ω : Set _) → g x = 0)} := fun x ⟨hxΩ, hgx⟩ h ↦ hgx (h hxΩ)
  exact hVpos (measure_mono_null hVsub (ae_iff.mp hnull))

/-- Linear independence of the interior $Q_1$ hat family `unitBoxQ1HatW1p d m` in
`TauCeti.W1p volume (unitOpenBox d) 2`. -/
theorem linearIndependent_unitBoxQ1HatW1p (d m : ℕ) :
    LinearIndependent ℝ (unitBoxQ1HatW1p d m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc w
  have hzero_val : TauCeti.W1p.value (0 : TauCeti.W1p volume (unitOpenBox d) 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hae : (fun x ↦ ∑ z : Fin d → Fin m, c z * unitBoxQ1HatCont d m z x)
      =ᵐ[volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))]
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [value_sum_unitBoxQ1HatW1p_ae Finset.univ c (fun z ↦ z),
      Lp.coeFn_zero ℝ 2
        (volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d))))] with x hsum h0
    rw [← hsum, hc, hzero_val]
    exact h0
  have hcont : Continuous (fun x ↦ ∑ z : Fin d → Fin m, c z * unitBoxQ1HatCont d m z x) := by
    have := continuous_unitBoxQ1HatCont d m
    fun_prop
  have heval := eq_zero_on_open_of_continuous_of_ae_eq_zero hcont hae
    (unitBoxInteriorNode_mem_unitOpenBox d m w)
  simpa [unitBoxQ1HatCont_node] using heval

/-- Linear independence of the zero-trace interior $Q_1$ hat family `unitBoxQ1HatW1p0 d m` in
`TauCeti.W1p0 volume (unitOpenBox d) 2`. -/
theorem linearIndependent_unitBoxQ1HatW1p0 (d m : ℕ) :
    LinearIndependent ℝ (unitBoxQ1HatW1p0 d m) :=
  LinearIndependent.of_comp (TauCeti.w1p0Submodule volume (unitOpenBox d) 2).toSubmodule.subtype
    (linearIndependent_unitBoxQ1HatW1p d m)

/-- Conforming zero-trace $Q_1$ nodal Lagrangian finite element space in
`TauCeti.W1p0 volume (unitOpenBox d) 2` indexed via an equivalence `e : Fin N ≃ (Fin d → Fin m)`. -/
def unitBoxQ1ZeroSpaceOfEquiv {d m N : ℕ} (e : Fin N ≃ (Fin d → Fin m)) :
    NodalLagrangeSpace d N (TauCeti.W1p0 volume (unitOpenBox d) 2) where
  node i := unitBoxInteriorNode d m (e i)
  node_injective := (unitBoxInteriorNode_injective d m).comp e.injective
  shapeCont i := unitBoxQ1HatCont d m (e i)
  continuous_shapeCont i := continuous_unitBoxQ1HatCont d m (e i)
  shapeCont_node i j := by simp [e.injective.eq_iff]
  shape i := unitBoxQ1HatW1p0 d m (e i)
  linearIndependent_shape := (linearIndependent_unitBoxQ1HatW1p0 d m).comp e e.injective

/-- Conforming zero-trace $Q_1$ nodal Lagrangian finite element space in
`TauCeti.W1p volume (unitOpenBox d) 2` indexed via an equivalence `e : Fin N ≃ (Fin d → Fin m)`. -/
def unitBoxQ1SpaceOfEquiv {d m N : ℕ} (e : Fin N ≃ (Fin d → Fin m)) :
    NodalLagrangeSpace d N (TauCeti.W1p volume (unitOpenBox d) 2) :=
  (unitBoxQ1ZeroSpaceOfEquiv e).mapLinearInj
    (TauCeti.w1p0Submodule volume (unitOpenBox d) 2).toSubmodule.subtype
    (Submodule.subtype_injective _)

@[simp, grind =]
theorem node_unitBoxQ1SpaceOfEquiv {d m N : ℕ} (e : Fin N ≃ (Fin d → Fin m)) (i : Fin N) :
    (unitBoxQ1SpaceOfEquiv e).node i = unitBoxInteriorNode d m (e i) := by
  rfl

@[simp, grind =]
theorem shapeCont_unitBoxQ1SpaceOfEquiv {d m N : ℕ} (e : Fin N ≃ (Fin d → Fin m)) (i : Fin N) :
    (unitBoxQ1SpaceOfEquiv e).shapeCont i = unitBoxQ1HatCont d m (e i) := by
  rfl

@[simp, grind =]
theorem shape_unitBoxQ1SpaceOfEquiv {d m N : ℕ} (e : Fin N ≃ (Fin d → Fin m)) (i : Fin N) :
    (unitBoxQ1SpaceOfEquiv e).shape i = unitBoxQ1HatW1p d m (e i) := by
  rfl

/-- Every nodal finite element subspace `(unitBoxQ1SpaceOfEquiv e).space` is a conforming subspace
of the zero-trace Sobolev space `w1p0Submodule`. -/
theorem unitBoxQ1SpaceOfEquiv_space_le_w1p0 {d m N : ℕ} (e : Fin N ≃ (Fin d → Fin m)) :
    (unitBoxQ1SpaceOfEquiv e).space ≤
      (TauCeti.w1p0Submodule volume (unitOpenBox d) 2).toSubmodule := by
  rw [unitBoxQ1SpaceOfEquiv, NodalLagrangeSpace.space_mapLinearInj]
  rintro _ ⟨u, -, rfl⟩
  exact u.2

/-- Almost-everywhere agreement on `unitOpenBox d` between the Sobolev finite element synthesis
`elemOfDofs c` and the pointwise continuous expansion `elemCont c`. -/
theorem value_elemOfDofs_unitBoxQ1SpaceOfEquiv_ae {d m N : ℕ}
    (e : Fin N ≃ (Fin d → Fin m)) (c : Fin N → ℝ) :
    TauCeti.W1p.value ((unitBoxQ1SpaceOfEquiv e).elemOfDofs c)
      =ᵐ[volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))]
      (unitBoxQ1SpaceOfEquiv e).elemCont c := by
  rw [(unitBoxQ1SpaceOfEquiv e).elemOfDofs_def]
  exact value_sum_unitBoxQ1HatW1p_ae Finset.univ c e

/-- Almost-everywhere agreement on `unitOpenBox d` between the Sobolev nodal interpolant `interp w`
and the pointwise continuous nodal interpolant `interpCont w`. -/
theorem value_interp_unitBoxQ1SpaceOfEquiv_ae {d m N : ℕ}
    (e : Fin N ≃ (Fin d → Fin m)) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    TauCeti.W1p.value ((unitBoxQ1SpaceOfEquiv e).interp w)
      =ᵐ[volume.restrict (unitOpenBox d : Set (EuclideanSpace ℝ (Fin d)))]
      (unitBoxQ1SpaceOfEquiv e).interpCont w :=
  value_elemOfDofs_unitBoxQ1SpaceOfEquiv_ae e _

/-- Canonical 1D grid index equivalence `Fin m ≃ (Fin 1 → Fin m)`. -/
def finOneGridEquiv (m : ℕ) : Fin m ≃ (Fin 1 → Fin m) :=
  (Equiv.funUnique (Fin 1) (Fin m)).symm

theorem finOneGridEquiv_def (m : ℕ) :
    finOneGridEquiv m = (Equiv.funUnique (Fin 1) (Fin m)).symm := by
  rfl

/-- Canonical 2D row-major grid index equivalence `Fin (m * m) ≃ (Fin 2 → Fin m)`. -/
def finTwoGridEquiv (m : ℕ) : Fin (m * m) ≃ (Fin 2 → Fin m) :=
  finProdFinEquiv.symm.trans (finTwoArrowEquiv (Fin m)).symm

theorem finTwoGridEquiv_def (m : ℕ) :
    finTwoGridEquiv m = finProdFinEquiv.symm.trans (finTwoArrowEquiv (Fin m)).symm := by
  rfl

/-- Canonical `d`-dimensional grid index equivalence `Fin (m ^ d) ≃ (Fin d → Fin m)`. -/
def finPowGridEquiv : (d m : ℕ) → Fin (m ^ d) ≃ (Fin d → Fin m)
  | 0, m =>
      { toFun := fun _ ↦ Fin.elim0
        invFun := fun _ ↦ ⟨0, by simp⟩
        left_inv := fun i ↦ Fin.ext (Nat.lt_one_iff.mp (by simpa using i.isLt)).symm
        right_inv := fun f ↦ funext fun k ↦ Fin.elim0 k }
  | d + 1, m =>
      (finCongr (show m ^ (d + 1) = m * m ^ d by ring)).trans
        (finProdFinEquiv.symm.trans
          ((Equiv.prodCongr (Equiv.refl (Fin m)) (finPowGridEquiv d m)).trans
            (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin m))))

/-- Conforming 1D piecewise linear $P_1$ nodal space with `m` interior nodes in
`TauCeti.W1p0 volume (unitOpenBox 1) 2`. -/
def unitIntervalP1ZeroSpace (m : ℕ) :
    NodalLagrangeSpace 1 m (TauCeti.W1p0 volume (unitOpenBox 1) 2) :=
  unitBoxQ1ZeroSpaceOfEquiv (finOneGridEquiv m)

/-- Conforming 1D piecewise linear $P_1$ nodal space with `m` interior nodes in
`TauCeti.W1p volume (unitOpenBox 1) 2`. -/
def unitIntervalP1Space (m : ℕ) :
    NodalLagrangeSpace 1 m (TauCeti.W1p volume (unitOpenBox 1) 2) :=
  unitBoxQ1SpaceOfEquiv (finOneGridEquiv m)

/-- Conforming 2D bilinear $Q_1$ nodal space with `m * m` interior nodes in
`TauCeti.W1p0 volume (unitOpenBox 2) 2`. -/
def unitSquareQ1ZeroSpace (m : ℕ) :
    NodalLagrangeSpace 2 (m * m) (TauCeti.W1p0 volume (unitOpenBox 2) 2) :=
  unitBoxQ1ZeroSpaceOfEquiv (finTwoGridEquiv m)

/-- Conforming 2D bilinear $Q_1$ nodal space with `m * m` interior nodes in
`TauCeti.W1p volume (unitOpenBox 2) 2`. -/
def unitSquareQ1Space (m : ℕ) :
    NodalLagrangeSpace 2 (m * m) (TauCeti.W1p volume (unitOpenBox 2) 2) :=
  unitBoxQ1SpaceOfEquiv (finTwoGridEquiv m)

/-- Conforming `d`-dimensional multilinear $Q_1$ nodal space with `m ^ d` interior nodes in
`TauCeti.W1p0 volume (unitOpenBox d) 2`. -/
def unitCubeQ1ZeroSpace (d m : ℕ) :
    NodalLagrangeSpace d (m ^ d) (TauCeti.W1p0 volume (unitOpenBox d) 2) :=
  unitBoxQ1ZeroSpaceOfEquiv (finPowGridEquiv d m)

/-- Conforming `d`-dimensional multilinear $Q_1$ nodal space with `m ^ d` interior nodes in
`TauCeti.W1p volume (unitOpenBox d) 2`. -/
def unitCubeQ1Space (d m : ℕ) :
    NodalLagrangeSpace d (m ^ d) (TauCeti.W1p volume (unitOpenBox d) 2) :=
  unitBoxQ1SpaceOfEquiv (finPowGridEquiv d m)

theorem unitSquareQ1Space_def (m : ℕ) :
    unitSquareQ1Space m =
      (unitSquareQ1ZeroSpace m).mapLinearInj
        (TauCeti.w1p0Submodule volume (unitOpenBox 2) 2).toSubmodule.subtype
        (Submodule.subtype_injective _) := by
  rfl

@[simp, grind =]
theorem node_unitSquareQ1Space (m : ℕ) (i : Fin (m * m)) :
    (unitSquareQ1Space m).node i = unitBoxInteriorNode 2 m (finTwoGridEquiv m i) := by
  rfl

@[simp, grind =]
theorem shapeCont_unitSquareQ1Space (m : ℕ) (i : Fin (m * m)) :
    (unitSquareQ1Space m).shapeCont i = unitBoxQ1HatCont 2 m (finTwoGridEquiv m i) := by
  rfl

@[simp, grind =]
theorem shape_unitSquareQ1Space (m : ℕ) (i : Fin (m * m)) :
    (unitSquareQ1Space m).shape i = unitBoxQ1HatW1p 2 m (finTwoGridEquiv m i) := by
  rfl

theorem unitIntervalP1Space_def (m : ℕ) :
    unitIntervalP1Space m =
      (unitIntervalP1ZeroSpace m).mapLinearInj
        (TauCeti.w1p0Submodule volume (unitOpenBox 1) 2).toSubmodule.subtype
        (Submodule.subtype_injective _) := by
  rfl

@[simp, grind =]
theorem node_unitIntervalP1Space (m : ℕ) (i : Fin m) :
    (unitIntervalP1Space m).node i = unitBoxInteriorNode 1 m (finOneGridEquiv m i) := by
  rfl

@[simp, grind =]
theorem shapeCont_unitIntervalP1Space (m : ℕ) (i : Fin m) :
    (unitIntervalP1Space m).shapeCont i = unitBoxQ1HatCont 1 m (finOneGridEquiv m i) := by
  rfl

@[simp, grind =]
theorem shape_unitIntervalP1Space (m : ℕ) (i : Fin m) :
    (unitIntervalP1Space m).shape i = unitBoxQ1HatW1p 1 m (finOneGridEquiv m i) := by
  rfl

/-- `(unitSquareQ1Space m).space` is a conforming subspace of `H^1_0((0, 1)^2)`. -/
theorem unitSquareQ1Space_space_le_w1p0 (m : ℕ) :
    (unitSquareQ1Space m).space ≤
      (TauCeti.w1p0Submodule volume (unitOpenBox 2) 2).toSubmodule :=
  unitBoxQ1SpaceOfEquiv_space_le_w1p0 (finTwoGridEquiv m)

/-- Almost-everywhere agreement between `(unitSquareQ1Space m).interp w` and
`(unitSquareQ1Space m).interpCont w` on `unitOpenBox 2`. -/
theorem value_interp_unitSquareQ1Space_ae (m : ℕ) (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    TauCeti.W1p.value ((unitSquareQ1Space m).interp w)
      =ᵐ[volume.restrict (unitOpenBox 2 : Set (EuclideanSpace ℝ (Fin 2)))]
      (unitSquareQ1Space m).interpCont w :=
  value_interp_unitBoxQ1SpaceOfEquiv_ae (finTwoGridEquiv m) w

open Module in
@[simp]
theorem finrank_unitSquareQ1Space (m : ℕ) :
    finrank ℝ (unitSquareQ1Space m).space = m * m :=
  (unitSquareQ1Space m).finrank_space

open Module in
@[simp]
theorem finrank_unitIntervalP1Space (m : ℕ) :
    finrank ℝ (unitIntervalP1Space m).space = m :=
  (unitIntervalP1Space m).finrank_space

end SobolevQ1Spaces

/-! ### 3. Sobolev Convection-Diffusion-Reaction Variational Problem and 2D Benchmark -/

section ConvectionDiffusionReaction

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

/-- Scalar isotropic diffusion matrix field `x ↦ κ(x) I_d` on `ℝ^d`. -/
def isotropicDiffusion {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  κ x • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem isotropicDiffusion_def {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicDiffusion κ x = κ x • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

@[simp, grind =]
theorem isotropicDiffusion_apply {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicDiffusion κ x = κ x • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

/-- Uniform ellipticity of `isotropicDiffusion κ` on `Ω` when `0 < κ_min ≤ κ(x) ≤ κ_max`. -/
theorem uniformlyEllipticOn_isotropicDiffusion {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {κ_min κ_max : ℝ} (hκ_pos : 0 < κ_min) (hκ_le : κ_min ≤ κ_max)
    (hκ : ∀ x ∈ (Ω : Set _), κ_min ≤ κ x ∧ κ x ≤ κ_max) :
    TauCeti.PDE.UniformlyEllipticOn (Ω : Set _) (isotropicDiffusion κ) κ_min κ_max :=
  TauCeti.PDE.uniformlyEllipticOn_smul_one (Ω : Set _) κ hκ_pos hκ_le fun _ hx ↦ hκ _ hx

/-- Pointwise integral formula `∫_Ω (κ ∇u · ∇v + (β · ∇u) v + σ u v)` for `TauCeti.PDE.energyFormH1`
with isotropic scalar diffusion `isotropicDiffusion κ`, drift `β`, and reaction `σ`. -/
theorem cdrEnergyForm_eq_setIntegral {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 (isotropicDiffusion κ) β σ u v =
      ∫ x in (Ω : Set _),
        (κ x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ +
          ⟪β x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x +
          σ x * TauCeti.W1p.value u x * TauCeti.W1p.value v x) := by
  rw [TauCeti.PDE.energyFormH1_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    isotropicDiffusion_apply, TauCeti.PDE.matrixBilinearForm_smul_one_apply,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Continuous linear volume forcing functional `v ↦ ∫_Ω f(x) v(x)` on `TauCeti.W1p volume Ω 2`
induced by `f ∈ L²(Ω)`. -/
def volumeForcing {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    StrongDual ℝ (TauCeti.W1p volume Ω 2) :=
  (innerSL ℝ f).comp (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

theorem volumeForcing_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    volumeForcing f =
      (innerSL ℝ f).comp (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  rfl

@[simp, grind =]
theorem volumeForcing_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    volumeForcing f v = ∫ x in (Ω : Set _), f x * TauCeti.W1p.value v x := by
  rw [volumeForcing_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p.valueL_apply, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [RCLike.inner_apply, mul_comm])

/-- Dual operator-norm bound `‖volumeForcing f‖ ≤ ‖f‖_{L²(Ω)}`. -/
theorem norm_volumeForcing_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖volumeForcing f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ ?_
  rw [volumeForcing_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p.valueL_apply, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm f (TauCeti.W1p.value v)).trans
    (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le v) (norm_nonneg f))

/-- Evaluating `volumeForcing f` on `v : W1p0` agrees with `TauCeti.PDE.dirichletForcing f v`. -/
@[grind =]
theorem volumeForcing_coe_w1p0 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Ω 2) :
    volumeForcing f v.1 = TauCeti.PDE.dirichletForcing (mu := volume) (Omega := Ω) f v := by
  rw [volumeForcing_apply, TauCeti.PDE.dirichletForcing_apply_eq_setIntegral]

/-- Mixed volume and Neumann boundary forcing functional `v ↦ ∫_Ω f(x) v(x) + η(v)` in
`StrongDual ℝ (TauCeti.W1p volume Ω 2)`. -/
def mixedForcing {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (η : StrongDual ℝ (TauCeti.W1p volume Ω 2)) :
    StrongDual ℝ (TauCeti.W1p volume Ω 2) :=
  volumeForcing f + η

theorem mixedForcing_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (η : StrongDual ℝ (TauCeti.W1p volume Ω 2)) :
    mixedForcing f η = volumeForcing f + η := by
  rfl

@[simp, grind =]
theorem mixedForcing_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (η : StrongDual ℝ (TauCeti.W1p volume Ω 2))
    (v : TauCeti.W1p volume Ω 2) :
    mixedForcing f η v = (∫ x in (Ω : Set _), f x * TauCeti.W1p.value v x) + η v := by
  simp [mixedForcing_def]

/-- Restriction of `TauCeti.PDE.energyFormH1L hcoeff` to `w1p0Submodule` equals
`TauCeti.PDE.energyFormH1L0 hcoeff`. -/
theorem energyFormH1L_bilinearComp_w1p0_eq {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) (β x) (σ x)) ⊤
      (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (TauCeti.PDE.energyFormH1L hcoeff).bilinearComp
        (TauCeti.w1p0Submodule mu Ω 2).toSubmodule.subtypeL
        (TauCeti.w1p0Submodule mu Ω 2).toSubmodule.subtypeL =
      TauCeti.PDE.energyFormH1L0 hcoeff := by
  ext u v
  simp

/-- Mass-floor coercivity (`β² < 4 λ δ`) for `TauCeti.PDE.energyFormH1L` restricted to
`w1p0Submodule` via
`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_mass_lower_bound`. -/
theorem isCoercive_energyFormH1L_w1p0_of_mass_lower_bound {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam beta gamma delta : ℝ}
    (h : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (ha : AEStronglyMeasurable A (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hb : AEStronglyMeasurable β (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : AEStronglyMeasurable σ (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hb_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖β x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖σ x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), delta ≤ σ x)
    (hmass : beta ^ 2 < 4 * lam * delta)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) (β x) (σ x)) ⊤
      (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsCoercive ((TauCeti.PDE.energyFormH1L hcoeff).bilinearComp
      (TauCeti.w1p0Submodule mu Ω 2).toSubmodule.subtypeL
      (TauCeti.w1p0Submodule mu Ω 2).toSubmodule.subtypeL) := by
  rw [energyFormH1L_bilinearComp_w1p0_eq hcoeff]
  exact h.isCoercive_energyFormH1L0_of_mass_lower_bound ha hb hc
    hb_bound hc_bound hc_lower hmass hcoeff

/-- Integral characterization of `IsWeakLiftedSolution` for `TauCeti.PDE.energyFormH1L` and
`mixedForcing f η` on any zero-trace subspace `U_tilde ≤ W1p volume Ω 2`. -/
theorem isWeakLiftedSolution_energyFormH1L_mixedForcing_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) (β x) (σ x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (η : StrongDual ℝ (TauCeti.W1p volume Ω 2))
    (U_tilde : Submodule ℝ (TauCeti.W1p volume Ω 2))
    (u_bar : TauCeti.W1p volume Ω 2) (u_tilde : U_tilde) :
    IsWeakLiftedSolution (TauCeti.PDE.energyFormH1L hcoeff) (mixedForcing f η)
        U_tilde u_bar u_tilde ↔
      ∀ v ∈ U_tilde,
        TauCeti.PDE.energyFormH1 A β σ u_tilde.1 v =
          (∫ x in (Ω : Set _), f x * TauCeti.W1p.value v x) + η v -
            TauCeti.PDE.energyFormH1 A β σ u_bar v := by
  simp [isWeakLiftedSolution_iff]

/-- Compatibility between `FiniteElement.fullWeakSolution` on `w1p0Submodule` and the inhomogeneous
Dirichlet weak solution of
`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq`. -/
theorem fullWeakSolution_eq_dirichletWeakSolution {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) (β x) (σ x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ha : IsCoercive ((TauCeti.PDE.energyFormH1L hcoeff).bilinearComp
      (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL
      (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL))
    (ℓ : StrongDual ℝ (TauCeti.W1p volume Ω 2)) (u_bar : TauCeti.W1p volume Ω 2) :
    fullWeakSolution ha ℓ u_bar - u_bar ∈ TauCeti.w1p0Submodule volume Ω 2 ∧
      ∀ v : TauCeti.W1p0 volume Ω 2,
        TauCeti.PDE.energyFormH1 A β σ (fullWeakSolution ha ℓ u_bar) v.1 = ℓ v.1 := by
  refine ⟨?_, fun v ↦ ?_⟩
  · exact (ClosedSubmodule.mem_toSubmodule_iff _ _).mp (fullWeakSolution_sub_u_bar_mem ha ℓ u_bar)
  · rw [← TauCeti.PDE.energyFormH1L_apply hcoeff]
    exact apply_fullWeakSolution_eq ha ℓ u_bar v.2

/-- Existence and uniqueness of the discrete Galerkin weak solution `u_tilde_h ∈ U_tilde_h`
satisfying `IsDiscreteWeakSolution a ℓ u_bar_h U_tilde_h U_tilde_h u_tilde_h` whenever `a` is
coercive on the complete trial/test subspace `U_tilde_h`. -/
theorem existsUnique_isDiscreteWeakSolution_galerkin {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U →L[ℝ] U →L[ℝ] ℝ} {U_tilde_h : Submodule ℝ U} [CompleteSpace U_tilde_h]
    (ha : IsCoercive (a.bilinearComp U_tilde_h.subtypeL U_tilde_h.subtypeL))
    (ℓ : StrongDual ℝ U) (u_bar_h : U) :
    ∃! u_tilde_h : U, IsDiscreteWeakSolution a ℓ u_bar_h U_tilde_h U_tilde_h u_tilde_h := by
  refine ⟨(weakLiftedSolution ha ℓ u_bar_h).1,
    ⟨(weakLiftedSolution ha ℓ u_bar_h).2,
      isWeakLiftedSolution_iff.mp (isWeakLiftedSolution_weakLiftedSolution ha ℓ u_bar_h)⟩, ?_⟩
  rintro w ⟨hw_mem, hw_eq⟩
  exact congrArg Subtype.val
    (eq_weakLiftedSolution ha (u_tilde := ⟨w, hw_mem⟩) (isWeakLiftedSolution_iff.mpr hw_eq))

/-! ### 4. Concrete 2D Non-Symmetric Convection-Diffusion-Reaction Benchmark (§6.1.2) -/

/-- Constant convection velocity `β = (2, 3)` in `EuclideanSpace ℝ (Fin 2)` from the 2D
convection-diffusion-reaction benchmark. -/
def cdrBenchmarkDrift : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 3]

theorem cdrBenchmarkDrift_def : cdrBenchmarkDrift = WithLp.toLp 2 ![2, 3] := by
  rfl

@[simp, grind =]
theorem norm_cdrBenchmarkDrift_sq : ‖cdrBenchmarkDrift‖ ^ 2 = 13 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [cdrBenchmarkDrift]

/-- Uniform ellipticity with constants `1, 1` of the identity diffusion matrix on
`unitOpenBox 2`. -/
theorem uniformlyEllipticOn_cdrBenchmark :
    TauCeti.PDE.UniformlyEllipticOn (unitOpenBox 2 : Set (EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 :=
  TauCeti.PDE.uniformlyEllipticOn_const_one_one _

/-- Essential boundedness of the pointwise energy integrand for `κ = 1`, `β = (2, 3)`, `σ = 4` on
`unitOpenBox 2`. -/
theorem cdrBenchmarkCoeff_memLp :
    MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ) cdrBenchmarkDrift 4) ⊤
      (volume.restrict (unitOpenBox 2 : Set (EuclideanSpace ℝ (Fin 2)))) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (Lam := 1) (beta := ‖cdrBenchmarkDrift‖) (gamma := 4)
    zero_le_one aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ uniformlyEllipticOn_cdrBenchmark.upper_bound hx η ξ)
    (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by norm_num)

/-- Continuous bilinear Sobolev form on `TauCeti.W1p volume (unitOpenBox 2) 2` for the 2D
convection-diffusion-reaction benchmark `κ = 1`, `β = (2, 3)`, `σ = 4`. -/
def cdrBenchmarkForm :
    TauCeti.W1p volume (unitOpenBox 2) 2 →L[ℝ]
      TauCeti.W1p volume (unitOpenBox 2) 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L cdrBenchmarkCoeff_memLp

theorem cdrBenchmarkForm_def :
    cdrBenchmarkForm = TauCeti.PDE.energyFormH1L cdrBenchmarkCoeff_memLp := by
  rfl

@[simp, grind =]
theorem cdrBenchmarkForm_apply (u v : TauCeti.W1p volume (unitOpenBox 2) 2) :
    cdrBenchmarkForm u v =
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ cdrBenchmarkDrift) (fun _ ↦ 4) u v := by
  rw [cdrBenchmarkForm_def, TauCeti.PDE.energyFormH1L_apply]

/-- Explicit diagonal Gårding-coercivity bound `(1 / 8) ‖u‖_{H¹}² ≤ cdrBenchmarkForm u u` on all of
`TauCeti.W1p volume (unitOpenBox 2) 2`. -/
theorem one_eighth_mul_norm_sq_le_cdrBenchmarkForm_self
    (u : TauCeti.W1p volume (unitOpenBox 2) 2) :
    (1 / 8 : ℝ) * ‖u‖ ^ 2 ≤ cdrBenchmarkForm u u := by
  rw [cdrBenchmarkForm_apply]
  have h := uniformlyEllipticOn_cdrBenchmark
    |>.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound_with_parameter
      (b := fun _ ↦ cdrBenchmarkDrift) (c := fun _ ↦ (4 : ℝ))
      (beta := ‖cdrBenchmarkDrift‖) (gamma := 4) (delta := 4) (eps := 7 / 8)
      aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl) (by norm_num) u
  have hmin : (1 / 8 : ℝ) ≤ min (1 - 7 / 8) (4 - ‖cdrBenchmarkDrift‖ ^ 2 / (4 * (7 / 8))) := by
    rw [norm_cdrBenchmarkDrift_sq]
    norm_num
  exact (mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖u‖)).trans h

/-- Coercivity of `cdrBenchmarkForm` on the full Sobolev space
`TauCeti.W1p volume (unitOpenBox 2) 2`. -/
theorem isCoercive_cdrBenchmarkForm : IsCoercive cdrBenchmarkForm :=
  ⟨1 / 8, by norm_num, fun u ↦ by
    simpa only [sq, mul_assoc] using one_eighth_mul_norm_sq_le_cdrBenchmarkForm_self u⟩

/-- Coercivity of `cdrBenchmarkForm` restricted to `TauCeti.w1p0Submodule volume (unitOpenBox 2) 2`,
proved via the mass-floor criterion `‖β‖² = 13 < 16 = 4 κ σ`. -/
theorem isCoercive_cdrBenchmarkForm_w1p0 :
    IsCoercive (cdrBenchmarkForm.bilinearComp
      (TauCeti.w1p0Submodule volume (unitOpenBox 2) 2).toSubmodule.subtypeL
      (TauCeti.w1p0Submodule volume (unitOpenBox 2) 2).toSubmodule.subtypeL) := by
  exact isCoercive_energyFormH1L_w1p0_of_mass_lower_bound
    (mu := volume) (Ω := unitOpenBox 2)
    (A := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (β := fun _ ↦ cdrBenchmarkDrift) (σ := fun _ ↦ (4 : ℝ))
    (lam := 1) (Lam := 1) (beta := ‖cdrBenchmarkDrift‖) (gamma := 4) (delta := 4)
    uniformlyEllipticOn_cdrBenchmark
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl)
    (by rw [norm_cdrBenchmarkDrift_sq]; norm_num)
    cdrBenchmarkCoeff_memLp

/-- Coercivity of `cdrBenchmarkForm` restricted to the conforming $Q_1$ finite element space
`(unitSquareQ1Space m).space` for every mesh parameter `m : ℕ` (including `m = 2`, `N = 4` DoFs). -/
theorem isCoercive_cdrBenchmarkForm_unitSquareQ1Space (m : ℕ) :
    IsCoercive (cdrBenchmarkForm.bilinearComp
      (unitSquareQ1Space m).space.subtypeL (unitSquareQ1Space m).space.subtypeL) :=
  isCoercive_cdrBenchmarkForm.restrictSubmodule (unitSquareQ1Space m).space

/-- Constant scalar volume forcing `v ↦ ∫_{unitOpenBox 2} c * v(x)` in
`StrongDual ℝ (TauCeti.W1p volume (unitOpenBox 2) 2)`. -/
def unitSquareConstForcing (c : ℝ) :
    StrongDual ℝ (TauCeti.W1p volume (unitOpenBox 2) 2) :=
  volumeForcing (Lp.const 2 (volume.restrict (unitOpenBox 2 : Set (EuclideanSpace ℝ (Fin 2)))) c)

theorem unitSquareConstForcing_def (c : ℝ) :
    unitSquareConstForcing c =
      volumeForcing
        (Lp.const 2 (volume.restrict (unitOpenBox 2 : Set (EuclideanSpace ℝ (Fin 2)))) c) := by
  rfl

@[simp, grind =]
theorem unitSquareConstForcing_apply (c : ℝ) (v : TauCeti.W1p volume (unitOpenBox 2) 2) :
    unitSquareConstForcing c v =
      ∫ x in (unitOpenBox 2 : Set _), c * TauCeti.W1p.value v x := by
  rw [unitSquareConstForcing_def, volumeForcing_apply]
  refine integral_congr_ae ?_
  filter_upwards [
      Lp.coeFn_const 2 (volume.restrict (unitOpenBox 2 : Set (EuclideanSpace ℝ (Fin 2)))) c]
    with x hx
  rw [hx, Function.const_apply]

/-- Strict diagonal energy positivity `0 < cdrBenchmarkForm φ_i φ_i` for every basis shape function
of `unitSquareQ1Space m`. -/
theorem cdrBenchmarkForm_shape_self_pos {m : ℕ} (i : Fin (m * m)) :
    0 < cdrBenchmarkForm ((unitSquareQ1Space m).shape i) ((unitSquareQ1Space m).shape i) := by
  have hne : (unitSquareQ1Space m).shape i ≠ 0 :=
    (unitSquareQ1Space m).linearIndependent_shape.ne_zero i
  have hnorm : 0 < ‖(unitSquareQ1Space m).shape i‖ := norm_pos_iff.mpr hne
  exact (by positivity : 0 < (1 / 8 : ℝ) * ‖(unitSquareQ1Space m).shape i‖ ^ 2).trans_le
    (one_eighth_mul_norm_sq_le_cdrBenchmarkForm_self _)

/-- Strict diagonal energy positivity `0 < cdrBenchmarkForm φ_0 φ_0` for the coarse `m = 1` (`N = 1`
node `(1/2, 1/2)`) $Q_1$ hat basis function on `unitOpenBox 2`. -/
theorem cdrBenchmarkForm_unitSquareQ1Space_one_pos :
    0 < cdrBenchmarkForm ((unitSquareQ1Space 1).shape 0) ((unitSquareQ1Space 1).shape 0) :=
  cdrBenchmarkForm_shape_self_pos 0

/-- Strict unit-load positivity `0 < unitSquareConstForcing 1 φ_i` for every basis shape function of
`unitSquareQ1Space m`. -/
theorem unitSquareConstForcing_shape_pos {m : ℕ} (i : Fin (m * m)) :
    0 < unitSquareConstForcing 1 ((unitSquareQ1Space m).shape i) := by
  rw [unitSquareConstForcing_apply]
  have hae : (fun x ↦ 1 * TauCeti.W1p.value ((unitSquareQ1Space m).shape i) x)
      =ᵐ[volume.restrict (unitOpenBox 2 : Set (EuclideanSpace ℝ (Fin 2)))]
      unitBoxQ1HatCont 2 m (finTwoGridEquiv m i) := by
    filter_upwards [value_unitBoxQ1HatW1p_ae 2 m (finTwoGridEquiv m i)] with x hx
    rw [one_mul, shape_unitSquareQ1Space]
    exact hx
  rw [integral_congr_ae hae]
  exact setIntegral_unitBoxQ1HatCont_pos 2 m (finTwoGridEquiv m i)

/-- Strict unit-load positivity `0 < unitSquareConstForcing 1 φ_0` for the coarse `m = 1` (`N = 1`
node `(1/2, 1/2)`) $Q_1$ hat basis function on `unitOpenBox 2`. -/
theorem unitSquareConstForcing_unitSquareQ1Space_one_pos :
    0 < unitSquareConstForcing 1 ((unitSquareQ1Space 1).shape 0) :=
  unitSquareConstForcing_shape_pos 0

/-- Existence and uniqueness of the continuous lifted weak solution in `w1p0Submodule` for the 2D
convection-diffusion-reaction benchmark with arbitrary `ℓ` and Dirichlet lifting `u_bar`. -/
theorem existsUnique_cdrBenchmark_weakLiftedSolution
    (ℓ : StrongDual ℝ (TauCeti.W1p volume (unitOpenBox 2) 2))
    (u_bar : TauCeti.W1p volume (unitOpenBox 2) 2) :
    ∃! u_tilde : TauCeti.W1p0 volume (unitOpenBox 2) 2,
      IsWeakLiftedSolution cdrBenchmarkForm ℓ
        (TauCeti.w1p0Submodule volume (unitOpenBox 2) 2).toSubmodule u_bar u_tilde :=
  existsUnique_isWeakLiftedSolution isCoercive_cdrBenchmarkForm_w1p0 ℓ u_bar

/-- Existence and uniqueness of the conforming $Q_1$ Galerkin discrete solution in
`(unitSquareQ1Space m).space` for the 2D convection-diffusion-reaction benchmark at every mesh
refinement `m : ℕ` (including `m = 2`, `N = 4` interior DoFs). -/
theorem existsUnique_cdrBenchmark_discreteWeakSolution (m : ℕ)
    (ℓ : StrongDual ℝ (TauCeti.W1p volume (unitOpenBox 2) 2))
    (u_bar_h : TauCeti.W1p volume (unitOpenBox 2) 2) :
    ∃! u_tilde_h : TauCeti.W1p volume (unitOpenBox 2) 2,
      IsDiscreteWeakSolution cdrBenchmarkForm ℓ u_bar_h
        (unitSquareQ1Space m).space (unitSquareQ1Space m).space u_tilde_h :=
  existsUnique_isDiscreteWeakSolution_galerkin
    (isCoercive_cdrBenchmarkForm_unitSquareQ1Space m) ℓ u_bar_h

/-- For any positive mesh subdivision count `1 ≤ m` (in particular `m = 2`, `N = 4` interior DoFs),
the homogeneous-Dirichlet Galerkin solution of `cdrBenchmarkForm` under unit constant forcing is
strictly nonzero. -/
theorem cdrBenchmark_discreteWeakSolution_ne_zero {m : ℕ} (hm : 1 ≤ m)
    {u_tilde_h : TauCeti.W1p volume (unitOpenBox 2) 2}
    (hu : IsDiscreteWeakSolution cdrBenchmarkForm (unitSquareConstForcing 1) 0
      (unitSquareQ1Space m).space (unitSquareQ1Space m).space u_tilde_h) :
    u_tilde_h ≠ 0 := by
  intro h0
  let i₀ : Fin (m * m) := ⟨0, Nat.mul_pos hm hm⟩
  have hmem : (unitSquareQ1Space m).shape i₀ ∈ (unitSquareQ1Space m).space :=
    (unitSquareQ1Space m).shape_mem_space i₀
  have heq := (isDiscreteWeakSolution_iff.mp hu).2 _ hmem
  rw [h0, map_zero, zero_apply, sub_zero] at heq
  exact (unitSquareConstForcing_shape_pos i₀).ne heq

end ConvectionDiffusionReaction

end FiniteElement

end Papers.arxiv_2306_06304
