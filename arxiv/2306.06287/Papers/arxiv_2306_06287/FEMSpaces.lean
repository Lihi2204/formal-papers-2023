module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.MeshQuadrature
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Conforming Space-Time Finite Element Spaces and Piecewise Helpers

Defines the `H¹(Ω_T)`-conforming tensor-product finite element space `V_h^k` (`SpaceTimeFEMFun`),
the normal-zero vector finite element space `[V_h^k]_0^d` (`SpaceTimeNormalZeroFEMFun`), their
vector-space structures, cellwise differential operators (`dt`, `gradX`, `spaceTimeGrad`, `divX`),
terminal time-trace restriction, `L²` membership, and reusable piecewise FTC and `Lp` helpers.

## Main declarations

* **Conforming space `V_h^k`**: `SpaceTimeFEMFun`, `SpaceTimeFEMFun.dt`,
  `SpaceTimeFEMFun.gradX`, `SpaceTimeFEMFun.spaceTimeGrad`,
  `SpaceTimeFEMFun.fderiv_eq_poly_on_cell`, `SpaceTimeFEMFun.differentiableAt_of_mem_cell`,
  `SpaceTimeFEMFun.terminalTrace_mem_piecewise_coordPoly`,
  `SpaceTimeFEMFun.memLp_spaceTimeFEMFun`, `SpaceTimeFEMFun.eq_zero_of_integral_sq_eq_zero`.
* **Normal-zero vector space `[V_h^k]_0^d`**: `SpaceTimeNormalZeroFEMFun`,
  `SpaceTimeNormalZeroFEMFun.divX`, and cellwise linearity lemmas.
* **Piecewise FTC and `L²`/`Lp` helpers**:
  `integral_deriv_mul_add_mul_deriv_eq_zero_of_uniformPartition`,
  `intervalIntegrable_piecewise_uniformPartition`, `memLp_two_of_boxCellBox`,
  `memLp_toLp_add`, `memLp_toLp_smul`, `eq_zero_of_sum_mul_self_eq_zero`.

## Source correspondence

* `arXiv:2306.06287`, Section 3.1:
  * `\eqref{fes-V}`: `SpaceTimeFEMFun`.
  * `\eqref{SD-scalarh}` (`[V_h^k]_0^d` with `σ_h · ν|_{∂Ω} = 0`): `SpaceTimeNormalZeroFEMFun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature
open scoped Polynomial InnerProductSpace

/-! ### Conforming space-time finite element space `V_h^k` (`SpaceTimeFEMFun`) -/

/-- `H¹(Ω_T)`-conforming tensor-product finite element space `V_h^k` (`\eqref{fes-V}`). -/
structure SpaceTimeFEMFun (d : ℕ) (T : ℝ) (N_T N_s k : ℕ) where
  /-- Underlying scalar-valued space-time function. -/
  toFun : EuclideanSpace ℝ (Fin (d + 1)) → ℝ
  /-- Continuity on the closed space-time box `closure Ω_T`. -/
  continuousOn_closure : ContinuousOn toFun
    (closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
  /-- Piecewise `𝒬_k` polynomial structure on each open space-time cell. -/
  cell_mem_coordPoly : ∀ (j : Fin N_T) (α : Fin d → Fin N_s),
    ∃ p ∈ coordPolySubmodule (fun _ : Fin (d + 1) ↦ k),
      Set.EqOn toFun p
        (spaceTimeCellBox T N_T N_s j α : Set (EuclideanSpace ℝ (Fin (d + 1))))
  /-- Vanishing outside the closed space-time box. -/
  eq_zero_of_notMem : ∀ p ∉ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
    toFun p = 0

namespace SpaceTimeFEMFun

variable {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}

instance instFunLike : FunLike (SpaceTimeFEMFun d T N_T N_s k)
    (EuclideanSpace ℝ (Fin (d + 1))) ℝ where
  coe u := u.toFun
  coe_injective u v h := by cases u; cases v; congr

@[ext] theorem ext {u v : SpaceTimeFEMFun d T N_T N_s k} (h : ∀ p, u p = v p) : u = v :=
  DFunLike.ext u v h
@[simp, grind =] theorem toFun_eq_coe (u : SpaceTimeFEMFun d T N_T N_s k) : u.toFun = u := rfl

instance instZero : Zero (SpaceTimeFEMFun d T N_T N_s k) where
  zero := ⟨0, continuousOn_const, fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩
instance instAdd : Add (SpaceTimeFEMFun d T N_T N_s k) where
  add u v := ⟨fun p ↦ u p + v p, u.continuousOn_closure.add v.continuousOn_closure,
    fun j α ↦ let ⟨pu, hu, eu⟩ := u.cell_mem_coordPoly j α
      let ⟨pv, hv, ev⟩ := v.cell_mem_coordPoly j α
      ⟨pu + pv, Submodule.add_mem _ hu hv, fun _ hp ↦ congrArg₂ (· + ·) (eu hp) (ev hp)⟩,
    fun p hp ↦ by
      change u.toFun p + v.toFun p = 0
      rw [u.eq_zero_of_notMem p hp, v.eq_zero_of_notMem p hp, add_zero]⟩
instance instNeg : Neg (SpaceTimeFEMFun d T N_T N_s k) where
  neg u := ⟨fun p ↦ -u p, u.continuousOn_closure.neg,
    fun j α ↦ let ⟨pu, hu, eu⟩ := u.cell_mem_coordPoly j α
      ⟨-pu, Submodule.neg_mem _ hu, fun _ hp ↦ congrArg Neg.neg (eu hp)⟩,
    fun p hp ↦ by change -u.toFun p = 0; rw [u.eq_zero_of_notMem p hp, neg_zero]⟩
instance instSub : Sub (SpaceTimeFEMFun d T N_T N_s k) where
  sub u v := ⟨fun p ↦ u p - v p, u.continuousOn_closure.sub v.continuousOn_closure,
    fun j α ↦ let ⟨pu, hu, eu⟩ := u.cell_mem_coordPoly j α
      let ⟨pv, hv, ev⟩ := v.cell_mem_coordPoly j α
      ⟨pu - pv, Submodule.sub_mem _ hu hv, fun _ hp ↦ congrArg₂ (· - ·) (eu hp) (ev hp)⟩,
    fun p hp ↦ by
      change u.toFun p - v.toFun p = 0
      rw [u.eq_zero_of_notMem p hp, v.eq_zero_of_notMem p hp, sub_self]⟩
instance instSMul : SMul ℝ (SpaceTimeFEMFun d T N_T N_s k) where
  smul c u := ⟨fun p ↦ c * u p, continuousOn_const.mul u.continuousOn_closure,
    fun j α ↦ let ⟨pu, hu, eu⟩ := u.cell_mem_coordPoly j α
      ⟨c • pu, Submodule.smul_mem _ c hu, fun _ hp ↦ congrArg (c * ·) (eu hp)⟩,
    fun p hp ↦ by change c * u.toFun p = 0; rw [u.eq_zero_of_notMem p hp, mul_zero]⟩

@[simp, grind =] theorem zero_apply (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (0 : SpaceTimeFEMFun d T N_T N_s k) p = 0 := rfl
@[simp, grind =] theorem add_apply (u v : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (u + v) p = u p + v p := rfl
@[simp, grind =] theorem neg_apply (u : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (-u) p = -u p := rfl
@[simp, grind =] theorem sub_apply (u v : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (u - v) p = u p - v p := rfl
@[simp, grind =] theorem smul_apply (c : ℝ) (u : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (c • u) p = c * u p := rfl

instance instAddCommGroup : AddCommGroup (SpaceTimeFEMFun d T N_T N_s k) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _; add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
instance instModule : Module ℝ (SpaceTimeFEMFun d T N_T N_s k) where
  one_smul _ := ext fun _ ↦ one_mul _; mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _; smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _; zero_smul _ := ext fun _ ↦ zero_mul _

/-- Time partial derivative `∂_t u` via the Fréchet derivative along `e_0`. -/
noncomputable def dt (u : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := fderiv ℝ u p (EuclideanSpace.single 0 1)
theorem dt_def (u : SpaceTimeFEMFun d T N_T N_s k) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    u.dt p = fderiv ℝ u p (EuclideanSpace.single 0 1) := rfl

/-- Spatial gradient `∇_x u` via the Fréchet derivative along `e_{r.succ}`. -/
noncomputable def gradX (u : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r : Fin d ↦ fderiv ℝ u p (EuclideanSpace.single r.succ 1))
theorem gradX_def (u : SpaceTimeFEMFun d T N_T N_s k) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    u.gradX p = WithLp.toLp 2 (fun r : Fin d ↦ fderiv ℝ u p (EuclideanSpace.single r.succ 1)) :=
  rfl
@[simp, grind =] theorem gradX_apply (u : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) (r : Fin d) :
    u.gradX p r = fderiv ℝ u p (EuclideanSpace.single r.succ 1) := rfl

/-- Full space-time gradient `(∂_t u, ∇_x u)`. -/
noncomputable def spaceTimeGrad (u : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  spaceTimePair (u.dt p) (u.gradX p)
theorem spaceTimeGrad_def (u : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    u.spaceTimeGrad p = spaceTimePair (u.dt p) (u.gradX p) := rfl
@[simp, grind =] theorem spaceTimeGrad_zero_coord (u : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : u.spaceTimeGrad p 0 = u.dt p := rfl
@[simp, grind =] theorem spaceTimeGrad_succ_coord (u : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) (r : Fin d) :
    u.spaceTimeGrad p r.succ = u.gradX p r := rfl
theorem norm_sq_spaceTimeGrad (u : SpaceTimeFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖u.spaceTimeGrad p‖ ^ 2 = (u.dt p) ^ 2 + ‖u.gradX p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]; simp

theorem fderiv_eq_poly_on_cell (u : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p_cell : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hp_eq : Set.EqOn u p_cell
      (spaceTimeCellBox T N_T N_s j α : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : p ∈ spaceTimeCellBox T N_T N_s j α) :
    fderiv ℝ u p = fderiv ℝ p_cell p :=
  (Filter.eventuallyEq_iff_exists_mem.mpr ⟨(spaceTimeCellBox T N_T N_s j α : Set _),
    (spaceTimeCellBox T N_T N_s j α).isOpen.mem_nhds hp, hp_eq⟩).fderiv_eq

theorem differentiableAt_of_mem_cell (u : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : DifferentiableAt ℝ u p := by
  obtain ⟨p_cell, hp_mem, hp_eq⟩ := u.cell_mem_coordPoly j α
  exact ((contDiff_of_mem_coordPolySubmodule hp_mem).differentiable (by simp) p
    ).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(spaceTimeCellBox T N_T N_s j α : Set _),
        (spaceTimeCellBox T N_T N_s j α).isOpen.mem_nhds hp, hp_eq⟩)

@[simp] theorem dt_zero (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (0 : SpaceTimeFEMFun d T N_T N_s k).dt p = 0 := by
  rw [dt_def]; change fderiv ℝ (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p _ = 0; simp
@[simp] theorem gradX_zero (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (0 : SpaceTimeFEMFun d T N_T N_s k).gradX p = 0 := by
  ext r; rw [gradX_apply]; change fderiv ℝ (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p _ = 0; simp
@[simp] theorem spaceTimeGrad_zero (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (0 : SpaceTimeFEMFun d T N_T N_s k).spaceTimeGrad p = 0 := by
  ext i; induction i using Fin.cases with
  | zero => simp [spaceTimeGrad_zero_coord]
  | succ r => simp [spaceTimeGrad_succ_coord]

theorem dt_add_of_mem_cell (u v : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (u + v).dt p = u.dt p + v.dt p := by
  have hf : fderiv ℝ (⇑(u + v)) p = fderiv ℝ u p + fderiv ℝ v p :=
    fderiv_add (u.differentiableAt_of_mem_cell j α hp) (v.differentiableAt_of_mem_cell j α hp)
  simp [dt_def, hf]

theorem dt_smul_of_mem_cell (c : ℝ) (u : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (c • u).dt p = c * u.dt p := by
  have hf : fderiv ℝ (⇑(c • u)) p = c • fderiv ℝ u p :=
    fderiv_const_smul (u.differentiableAt_of_mem_cell j α hp) c
  simp [dt_def, hf]

theorem dt_neg_of_mem_cell (u : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (-u).dt p = -u.dt p := by
  have hf : fderiv ℝ (⇑(-u)) p = -fderiv ℝ u p :=
    (u.differentiableAt_of_mem_cell j α hp).hasFDerivAt.neg.fderiv
  simp [dt_def, hf]

theorem dt_sub_of_mem_cell (u v : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (u - v).dt p = u.dt p - v.dt p := by
  have hf : fderiv ℝ (⇑(u - v)) p = fderiv ℝ u p - fderiv ℝ v p :=
    fderiv_sub (u.differentiableAt_of_mem_cell j α hp) (v.differentiableAt_of_mem_cell j α hp)
  simp [dt_def, hf]

theorem gradX_add_of_mem_cell (u v : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (u + v).gradX p = u.gradX p + v.gradX p := by
  have hf : fderiv ℝ (⇑(u + v)) p = fderiv ℝ u p + fderiv ℝ v p :=
    fderiv_add (u.differentiableAt_of_mem_cell j α hp) (v.differentiableAt_of_mem_cell j α hp)
  ext r; simp [gradX_apply, hf]

theorem gradX_smul_of_mem_cell (c : ℝ) (u : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (c • u).gradX p = c • u.gradX p := by
  have hf : fderiv ℝ (⇑(c • u)) p = c • fderiv ℝ u p :=
    fderiv_const_smul (u.differentiableAt_of_mem_cell j α hp) c
  ext r; simp [gradX_apply, hf]

theorem gradX_neg_of_mem_cell (u : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (-u).gradX p = -u.gradX p := by
  have hf : fderiv ℝ (⇑(-u)) p = -fderiv ℝ u p :=
    (u.differentiableAt_of_mem_cell j α hp).hasFDerivAt.neg.fderiv
  ext r; simp [gradX_apply, hf]

theorem gradX_sub_of_mem_cell (u v : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (u - v).gradX p = u.gradX p - v.gradX p := by
  have hf : fderiv ℝ (⇑(u - v)) p = fderiv ℝ u p - fderiv ℝ v p :=
    fderiv_sub (u.differentiableAt_of_mem_cell j α hp) (v.differentiableAt_of_mem_cell j α hp)
  ext r; simp [gradX_apply, hf]

theorem spaceTimeGrad_add_of_mem_cell (u v : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) :
    (u + v).spaceTimeGrad p = u.spaceTimeGrad p + v.spaceTimeGrad p := by
  ext i; induction i using Fin.cases with
  | zero => exact dt_add_of_mem_cell u v j α hp
  | succ r => simp [gradX_add_of_mem_cell u v j α hp]

theorem spaceTimeGrad_smul_of_mem_cell (c : ℝ) (u : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) :
    (c • u).spaceTimeGrad p = c • u.spaceTimeGrad p := by
  ext i; induction i using Fin.cases with
  | zero => exact dt_smul_of_mem_cell c u j α hp
  | succ r => simp [gradX_smul_of_mem_cell c u j α hp]

theorem spaceTimeGrad_neg_of_mem_cell (u : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) :
    (-u).spaceTimeGrad p = -u.spaceTimeGrad p := by
  ext i; induction i using Fin.cases with
  | zero => exact dt_neg_of_mem_cell u j α hp
  | succ r => simp [gradX_neg_of_mem_cell u j α hp]

theorem spaceTimeGrad_sub_of_mem_cell (u v : SpaceTimeFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) :
    (u - v).spaceTimeGrad p = u.spaceTimeGrad p - v.spaceTimeGrad p := by
  ext i; induction i using Fin.cases with
  | zero => exact dt_sub_of_mem_cell u v j α hp
  | succ r => simp [gradX_sub_of_mem_cell u v j α hp]

/-- Restricting `u ∈ V_h^k` to the terminal time slice `t = T` gives a piecewise spatial
polynomial in `𝒬_k` on every open spatial cell `T_α`. -/
theorem terminalTrace_mem_piecewise_coordPoly {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (u : SpaceTimeFEMFun d T N_T N_s k) :
    ∃ q : (Fin d → Fin N_s) → (EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ α, q α ∈ coordPolySubmodule (fun _ : Fin d ↦ k)) ∧
      (∀ α, Set.EqOn (fun x ↦ u (spaceTimePair T x)) (q α)
        (cartesianCellBox N_s α : Set (EuclideanSpace ℝ (Fin d)))) := by
  let j₀ : Fin N_T := ⟨N_T - 1, by omega⟩
  choose p hp_mem hp_eq using fun α : Fin d → Fin N_s ↦ u.cell_mem_coordPoly j₀ α
  refine ⟨fun α x ↦ p α (spaceTimePair T x),
    fun α ↦ comp_spaceTimePair_mem_coordPolySubmodule T (hp_mem α), fun α x hx ↦ ?_⟩
  have hsub := closure_mono (SetLike.coe_subset_coe.mpr
    (spaceTimeCellBox_le_spaceTimeBox hT hNT hNs j₀ α))
  refine (hp_eq α).of_subset_closure (u.continuousOn_closure.mono hsub)
    ((contDiff_of_mem_coordPolySubmodule (hp_mem α)).continuous.continuousOn)
    subset_closure subset_rfl ?_
  rw [spaceTimeCellBox_def,
    closure_openBox_eq (spaceTimeCellLower_lt_spaceTimeCellUpper hT hNT hNs j₀ α),
    Set.mem_ofPred_eq, Fin.forall_fin_succ]
  refine ⟨⟨?_, ?_⟩, fun r ↦ ?_⟩
  · have hle : (j₀.val : ℝ) ≤ (N_T : ℝ) := by exact_mod_cast (by omega : j₀.val ≤ N_T)
    calc spaceTimeCellLower T N_T N_s j₀ α 0
        = 0 + (j₀.val : ℝ) * ((T - 0) / (N_T : ℝ)) := by
          rw [spaceTimeCellLower_zero, uniformMeshNode_def]
      _ ≤ 0 + (N_T : ℝ) * ((T - 0) / (N_T : ℝ)) := by gcongr
      _ = T := by rw [← uniformMeshNode_def, uniformMeshNode_last 0 T hNT]
  · simp only [spaceTimeCellUpper_zero, spaceTimePair_zero, j₀,
      show N_T - 1 + 1 = N_T by omega, uniformMeshNode_last 0 T hNT, le_refl]
  · have hxr := (mem_cartesianCellBox_iff N_s α x).mp hx r
    simp only [spaceTimeCellLower_succ, spaceTimeCellUpper_succ, spaceTimePair_succ]
    exact ⟨hxr.1.le, hxr.2.le⟩

/-- Every `u ∈ V_h^k` belongs to `L²(Ω_T)`. -/
theorem memLp_spaceTimeFEMFun (u : SpaceTimeFEMFun d T N_T N_s k) :
    MemLp u 2 (volume.restrict (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact u.continuousOn_closure
    (isBounded_openBox 0 (Fin.cons (α := fun _ ↦ ℝ) T (fun _ : Fin d ↦ (1 : ℝ)))).isCompact_closure
    (spaceTimeBox T d).isOpen.measurableSet subset_closure 2

/-- A function `u ∈ V_h^k` whose `L²(Ω_T)` norm squared vanishes is identically zero. -/
theorem eq_zero_of_integral_sq_eq_zero (u : SpaceTimeFEMFun d T N_T N_s k)
    (hz : ∫ p in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))), (u p) ^ 2 = 0) :
    u = 0 := by
  have hopen : ∀ p ∈ (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))), u p = 0 :=
    fun p hp ↦ sq_eq_zero_iff.mp (eq_zero_on_open_of_continuousOn_nonneg_integral_eq_zero
      ((u.continuousOn_closure.mono subset_closure).pow 2) (fun _ _ ↦ sq_nonneg _)
      (IntegrableOn.congr_fun ((memLp_spaceTimeFEMFun u).norm.integrable_sq)
        (fun _ _ ↦ by simp) (spaceTimeBox T d).isOpen.measurableSet) hz p hp)
  have hclos := Set.EqOn.of_subset_closure hopen u.continuousOn_closure continuousOn_const
    subset_closure subset_rfl
  ext p; by_cases hp : p ∈ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))
  · exact hclos hp
  · exact u.eq_zero_of_notMem p hp

end SpaceTimeFEMFun

/-! ### Normal-zero vector finite element space `[V_h^k]_0^d` (`SpaceTimeNormalZeroFEMFun`) -/

/-- Boundary-normal-zero space-time finite element space `[V_h^k]_0^d`: `d`-tuples of functions
in `SpaceTimeFEMFun d T N_T N_s k` whose `r`-th component vanishes on `x_r = 0` and `x_r = 1`. -/
structure SpaceTimeNormalZeroFEMFun (d : ℕ) (T : ℝ) (N_T N_s k : ℕ) where
  /-- Component functions in `V_h^k`. -/
  comp : Fin d → SpaceTimeFEMFun d T N_T N_s k
  /-- Normal boundary vanishing on `x_r = 0` and `x_r = 1` in `closure Ω_T`. -/
  bc_zero : ∀ (r : Fin d) (p : EuclideanSpace ℝ (Fin (d + 1))),
    p ∈ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) →
    (spaceCoord p r = 0 ∨ spaceCoord p r = 1) → comp r p = 0

namespace SpaceTimeNormalZeroFEMFun

variable {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}

instance instFunLike : FunLike (SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin d)) where
  coe σ p := WithLp.toLp 2 (fun r ↦ σ.comp r p)
  coe_injective σ τ h := by
    cases σ; cases τ; congr 1; funext r; ext p
    exact congrArg (fun f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) ↦ f p r) h

@[ext] theorem ext {σ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k}
    (h : ∀ r p, σ.comp r p = τ.comp r p) : σ = τ :=
  DFunLike.ext σ τ fun p ↦ by ext r; exact h r p
@[simp, grind =] theorem coe_apply (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) (r : Fin d) : σ p r = σ.comp r p := rfl

instance instZero : Zero (SpaceTimeNormalZeroFEMFun d T N_T N_s k) := ⟨⟨0, fun _ _ _ _ ↦ rfl⟩⟩
instance instAdd : Add (SpaceTimeNormalZeroFEMFun d T N_T N_s k) where
  add σ τ := ⟨fun r ↦ σ.comp r + τ.comp r, fun r p hp hbc ↦ by
    simp [σ.bc_zero r p hp hbc, τ.bc_zero r p hp hbc]⟩
instance instNeg : Neg (SpaceTimeNormalZeroFEMFun d T N_T N_s k) where
  neg σ := ⟨fun r ↦ -σ.comp r, fun r p hp hbc ↦ by simp [σ.bc_zero r p hp hbc]⟩
instance instSub : Sub (SpaceTimeNormalZeroFEMFun d T N_T N_s k) where
  sub σ τ := ⟨fun r ↦ σ.comp r - τ.comp r, fun r p hp hbc ↦ by
    simp [σ.bc_zero r p hp hbc, τ.bc_zero r p hp hbc]⟩
instance instSMul : SMul ℝ (SpaceTimeNormalZeroFEMFun d T N_T N_s k) where
  smul c σ := ⟨fun r ↦ c • σ.comp r, fun r p hp hbc ↦ by simp [σ.bc_zero r p hp hbc]⟩

@[simp, grind =] theorem comp_zero (r : Fin d) :
    (0 : SpaceTimeNormalZeroFEMFun d T N_T N_s k).comp r = 0 := rfl
@[simp, grind =] theorem comp_add (σ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) (r : Fin d) :
    (σ + τ).comp r = σ.comp r + τ.comp r := rfl
@[simp, grind =] theorem comp_neg (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) (r : Fin d) :
    (-σ).comp r = -σ.comp r := rfl
@[simp, grind =] theorem comp_sub (σ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) (r : Fin d) :
    (σ - τ).comp r = σ.comp r - τ.comp r := rfl
@[simp, grind =] theorem comp_smul (c : ℝ) (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (r : Fin d) : (c • σ).comp r = c • σ.comp r := rfl

@[simp, grind =] theorem zero_apply (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (0 : SpaceTimeNormalZeroFEMFun d T N_T N_s k) p = 0 := by ext r; simp
@[simp, grind =] theorem add_apply (σ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (σ + τ) p = σ p + τ p := by ext r; simp
@[simp, grind =] theorem neg_apply (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (-σ) p = -σ p := by ext r; simp
@[simp, grind =] theorem sub_apply (σ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (σ - τ) p = σ p - τ p := by ext r; simp
@[simp, grind =] theorem smul_apply (c : ℝ) (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : (c • σ) p = c • σ p := by ext r; simp

instance instAddCommGroup : AddCommGroup (SpaceTimeNormalZeroFEMFun d T N_T N_s k) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _; nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _; sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _
instance instModule : Module ℝ (SpaceTimeNormalZeroFEMFun d T N_T N_s k) where
  one_smul _ := ext fun _ _ ↦ one_mul _; mul_smul _ _ _ := ext fun _ _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ _ ↦ mul_zero _; smul_add _ _ _ := ext fun _ _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_mul _ _ _; zero_smul _ := ext fun _ _ ↦ zero_mul _

/-- Spatial divergence `∇_x · σ = ∑ r, ∂_{x_r} σ_r`. -/
noncomputable def divX (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := ∑ r : Fin d, (σ.comp r).gradX p r
theorem divX_def (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : σ.divX p = ∑ r : Fin d, (σ.comp r).gradX p r := rfl
@[simp] theorem divX_zero (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (0 : SpaceTimeNormalZeroFEMFun d T N_T N_s k).divX p = 0 := by simp [divX_def]

theorem divX_add_of_mem_cell (σ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (σ + τ).divX p = σ.divX p + τ.divX p := by
  simp only [divX_def, comp_add, SpaceTimeFEMFun.gradX_add_of_mem_cell _ _ j α hp,
    PiLp.add_apply, Finset.sum_add_distrib]

theorem divX_smul_of_mem_cell (c : ℝ) (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (c • σ).divX p = c * σ.divX p := by
  simp only [divX_def, comp_smul, SpaceTimeFEMFun.gradX_smul_of_mem_cell _ _ j α hp,
    PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem divX_neg_of_mem_cell (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (-σ).divX p = -σ.divX p := by
  simp only [divX_def, comp_neg, SpaceTimeFEMFun.gradX_neg_of_mem_cell _ j α hp,
    PiLp.neg_apply, Finset.sum_neg_distrib]

theorem divX_sub_of_mem_cell (σ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) (j : Fin N_T)
    (α : Fin d → Fin N_s) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s j α) : (σ - τ).divX p = σ.divX p - τ.divX p := by
  simp only [divX_def, comp_sub, SpaceTimeFEMFun.gradX_sub_of_mem_cell _ _ j α hp,
    PiLp.sub_apply, Finset.sum_sub_distrib]

end SpaceTimeNormalZeroFEMFun

/-! ### Reusable piecewise FTC telescoping and `L²` / `Lp` helpers -/

/-- **1D piecewise-smooth fundamental-theorem-of-calculus telescoping**: if `g` is continuous on
each closed subinterval `[x_j, x_{j+1}]` of a uniform `N`-cell partition of `[a, b]` and agrees
there with a `C¹` function `p j` whose derivative matches `g'` on `(x_j, x_{j+1})`, then for any
`C¹` test function `φ` vanishing at `a` and `b`,
`∫ t in a..b, (deriv φ t * g t + φ t * g' t) = 0`. -/
theorem integral_deriv_mul_add_mul_deriv_eq_zero_of_uniformPartition {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 1 ≤ N) {g g' φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφa : φ a = 0)
    (hφb : φ b = 0) (p : Fin N → ℝ → ℝ) (hp : ∀ j : Fin N, ContDiff ℝ 1 (p j))
    (hpg : ∀ j : Fin N, Set.EqOn g (p j)
      (Set.Icc (uniformMeshNode a b N j.val) (uniformMeshNode a b N (j.val + 1))))
    (hpg' : ∀ j : Fin N, Set.EqOn g' (deriv (p j))
      (Set.Ioo (uniformMeshNode a b N j.val) (uniformMeshNode a b N (j.val + 1)))) :
    ∫ t in a..b, (deriv φ t * g t + φ t * g' t) = 0 := by
  let x₀ (j : Fin N) := uniformMeshNode a b N j.val
  let x₁ (j : Fin N) := uniformMeshNode a b N (j.val + 1)
  have hlt (j : Fin N) : x₀ j < x₁ j := by
    dsimp [x₀, x₁]; rw [uniformMeshNode_succ]
    exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN))
  have hcont_d (j : Fin N) : Continuous (fun t ↦ deriv φ t * p j t + φ t * deriv (p j) t) :=
    ((hφ.continuous_deriv le_rfl).mul (hp j).continuous).add
      (hφ.continuous.mul ((hp j).continuous_deriv le_rfl))
  have hae (j : Fin N) : (fun t ↦ deriv φ t * g t + φ t * g' t) =ᵐ[
      volume.restrict (Set.Ioc (x₀ j) (x₁ j))]
      fun t ↦ deriv φ t * p j t + φ t * deriv (p j) t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    dsimp only; rw [hpg j (Set.Ioo_subset_Icc_self ht), hpg' j ht]
  have hint_cell (j : Fin N) : IntervalIntegrable (fun t ↦ deriv φ t * g t + φ t * g' t)
      volume (x₀ j) (x₁ j) := by
    have hpi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (hlt j).le).mp
      ((hcont_d j).intervalIntegrable (μ := volume) (x₀ j) (x₁ j))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hlt j).le).mpr (hpi.congr (hae j).symm)
  have hcell (j : Fin N) :
      ∫ t in (x₀ j)..(x₁ j), (deriv φ t * g t + φ t * g' t) =
        φ (x₁ j) * g (x₁ j) - φ (x₀ j) * g (x₀ j) := by
    have hderiv_pt : ∀ t, HasDerivAt (fun s ↦ φ s * p j s)
        (deriv φ t * p j t + φ t * deriv (p j) t) t := fun t ↦
      ((hφ.differentiable one_ne_zero t).hasDerivAt).mul
        (((hp j).differentiable one_ne_zero t).hasDerivAt)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_pt t)
      ((hcont_d j).intervalIntegrable (μ := volume) (x₀ j) (x₁ j))
    rw [intervalIntegral.integral_of_le (hlt j).le, integral_congr_ae (hae j),
      ← intervalIntegral.integral_of_le (hlt j).le, hftc,
      hpg j (Set.right_mem_Icc.mpr (hlt j).le), hpg j (Set.left_mem_Icc.mpr (hlt j).le)]
  have hsplit : ∀ (m : ℕ) (hm : m ≤ N),
      IntervalIntegrable (fun t ↦ deriv φ t * g t + φ t * g' t) volume
        a (uniformMeshNode a b N m) ∧
      ∫ t in a..(uniformMeshNode a b N m), (deriv φ t * g t + φ t * g' t) =
        φ (uniformMeshNode a b N m) * g (uniformMeshNode a b N m) - φ a * g a := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; obtain ⟨hint_prev, hval_prev⟩ := ih (Nat.le_of_succ_le hm)
      let j : Fin N := ⟨m, hm⟩; have hstep := hint_cell j
      refine ⟨hint_prev.trans hstep, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_prev hstep, hval_prev, hcell j]
      change (φ (uniformMeshNode a b N m) * g (uniformMeshNode a b N m) - φ a * g a) +
        (φ (uniformMeshNode a b N (m + 1)) * g (uniformMeshNode a b N (m + 1)) -
          φ (uniformMeshNode a b N m) * g (uniformMeshNode a b N m)) =
        φ (uniformMeshNode a b N (m + 1)) * g (uniformMeshNode a b N (m + 1)) - φ a * g a
      ring
  have hN_eq := (hsplit N le_rfl).2
  rw [uniformMeshNode_last a b hN, hφa, hφb, zero_mul, zero_mul, sub_zero] at hN_eq
  exact hN_eq

/-- Interval integrability on `[a, b]` for functions agreeing on each open uniform-partition
subinterval with a continuous function. -/
theorem intervalIntegrable_piecewise_uniformPartition {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 1 ≤ N) {f : ℝ → ℝ} (p : Fin N → ℝ → ℝ) (hp : ∀ j : Fin N, Continuous (p j))
    (hf : ∀ j : Fin N, Set.EqOn f (p j)
      (Set.Ioo (uniformMeshNode a b N j.val) (uniformMeshNode a b N (j.val + 1)))) :
    IntervalIntegrable f volume a b := by
  have hstep : ∀ (m : ℕ) (hm : m ≤ N),
      IntervalIntegrable f volume a (uniformMeshNode a b N m) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; let j : Fin N := ⟨m, hm⟩
      let x₀ := uniformMeshNode a b N j.val; let x₁ := uniformMeshNode a b N (j.val + 1)
      have hlt : x₀ < x₁ := by
        dsimp [x₀, x₁]; rw [uniformMeshNode_succ]
        exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN))
      have hae : f =ᵐ[volume.restrict (Set.Ioc x₀ x₁)] p j := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hf j ht
      have hint_j : IntervalIntegrable f volume x₀ x₁ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp
          ((hp j).intervalIntegrable x₀ x₁)).congr hae.symm
      exact (ih (Nat.le_of_succ_le hm)).trans hint_j
  simpa [uniformMeshNode_last a b hN] using hstep N le_rfl

/-- Any function agreeing on each open cell `boxCellBox a b N α` with a globally continuous
function `p α` belongs to `L²` on `openBox a b`. -/
theorem memLp_two_of_boxCellBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ r, a r < b r)
    {N : Fin d → ℕ} (hN : ∀ r, 1 ≤ N r) {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F}
    (p : (∀ r : Fin d, Fin (N r)) → EuclideanSpace ℝ (Fin d) → F)
    (hp_cont : ∀ α, Continuous (p α))
    (hp_eq : ∀ α, Set.EqOn f (p α)
      (boxCellBox a b N α : Set (EuclideanSpace ℝ (Fin d)))) :
    MemLp f 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hcell_int : ∀ α, IntegrableOn (fun x ↦ ‖f x‖ ^ 2)
      (boxCellBox a b N α : Set (EuclideanSpace ℝ (Fin d))) volume := fun α ↦ by
    have hint := (((hp_cont α).norm.pow 2).continuousOn.integrableOn_compact (μ := volume)
      (isBounded_openBox (boxCellLower a b N α) (boxCellUpper a b N α)).isCompact_closure
      ).mono_set subset_closure
    exact hint.congr_fun (fun x hx ↦ by simp [hp_eq α hx])
      (boxCellBox a b N α).isOpen.measurableSet
  have hcell_meas : ∀ α, AEStronglyMeasurable f
      (volume.restrict (boxCellBox a b N α : Set (EuclideanSpace ℝ (Fin d)))) := fun α ↦
    (hp_cont α).aestronglyMeasurable.congr
      ((ae_restrict_mem (boxCellBox a b N α).isOpen.measurableSet).mono fun x hx ↦
        (hp_eq α hx).symm)
  have hmeas_union : AEStronglyMeasurable f
      (volume.restrict (⋃ α, (boxCellBox a b N α : Set (EuclideanSpace ℝ (Fin d))))) :=
    aestronglyMeasurable_iUnion_iff.mpr hcell_meas
  have hmeas : AEStronglyMeasurable f
      (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [Measure.restrict_congr_set (openBox_ae_eq_iUnion_boxCellBox hab hN).symm]
    exact hmeas_union
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr
    (integrableOn_openBox_of_boxCellBox hab hN hcell_int)

/-- `MemLp.toLp` additivity helper for functions matching `f + g` everywhere. -/
theorem memLp_toLp_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (heq : ∀ x, h x = f x + g x) : hh.toLp h = hf.toLp f + hg.toLp g := by
  apply Lp.ext
  filter_upwards [hh.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
    hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, heq x]

/-- `MemLp.toLp` scalar-multiplication helper for functions matching `c * f` everywhere. -/
theorem memLp_toLp_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ) {f h : α → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ)
    (heq : ∀ x, h x = c * f x) : hh.toLp h = c • hf.toLp f := by
  apply Lp.ext
  filter_upwards [hh.coeFn_toLp, Lp.coeFn_smul c (hf.toLp f), hf.coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, heq x]

/-- Positive-weight diagonal quadratic form vanishing forces every coefficient to vanish. -/
theorem eq_zero_of_sum_mul_self_eq_zero {ι : Type*} [Fintype ι] {w c : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hsum : ∑ i : ι, w i * c i * c i = 0) : c = 0 := by
  have hnn : ∀ i, 0 ≤ w i * c i * c i := fun i ↦ by
    rw [mul_assoc]; exact mul_nonneg (hw i).le (mul_self_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hsum
  funext i
  have hm : w i * (c i * c i) = 0 := by simpa only [mul_assoc] using hterm i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hm with hwt | hsq
  · exact absurd hwt (hw i).ne'
  · exact mul_self_eq_zero.mp hsq

end Papers.arxiv_2306_06287
