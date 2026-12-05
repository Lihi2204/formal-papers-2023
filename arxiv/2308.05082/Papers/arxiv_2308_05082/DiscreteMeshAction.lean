module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# General `(n + 1)`D Mesh Discrete Action and Discrete Linear Motions

This module formalizes the general `(n + 1)`-dimensional discrete variational setup and the
discrete linear motions example from Section 2.2.1–2.2.2 (`VariationalPrinciples.tex`).

## Main declarations

* `Papers.arxiv_2308_05082.cellIndices`, `Papers.arxiv_2308_05082.interiorVertices`,
  `Papers.arxiv_2308_05082.cellVertex`, `Papers.arxiv_2308_05082.incidentCells`,
  `Papers.arxiv_2308_05082.card_cellVertex_image`: `(n + 1)`-dimensional hypercube mesh geometry
  and `2 ^ (n + 1)` vertex count.
* `Papers.arxiv_2308_05082.generalDiscreteAction`, `Papers.arxiv_2308_05082.generalDEL`,
  `Papers.arxiv_2308_05082.isStationary_generalDiscreteAction_iff_generalDEL`: general discrete
  Hamilton's principle (`eq:DiscreteS1`, `eq:DEL1`).
* `Papers.arxiv_2308_05082.discreteLinearMotionLd`,
  `Papers.arxiv_2308_05082.discreteLinearMotion_affine_stationary`,
  `Papers.arxiv_2308_05082.discreteLinearMotion_locally_unique_step_banach`,
  `Papers.arxiv_2308_05082.discreteLinearMotion_locally_unique_step`,
  `Papers.arxiv_2308_05082.discreteLinearMotion_unique_trajectory_step`: 1D discrete linear
  motions and Inverse Function Theorem local step uniqueness (`ex:DiscreteLinearMotions`).

## Source correspondence

* `VariationalPrinciples.tex`: Section 2.2 (`eq:DiscreteS1`, `eq:DEL1`, lines 127–175) and
  `ex:DiscreteLinearMotions` (lines 178–206).

## Formalization Notes

None.
-/


@[expose] public section

open Filter ContinuousLinearMap
open scoped Topology

namespace Papers.arxiv_2308_05082

/-! ### 1. General `(n + 1)`D Mesh Discrete Action and DEL Equations (`eq:DiscreteS1`, `eq:DEL1`) -/

section GeneralDiscreteMesh

variable {n : ℕ} {E : Type*}

/-- All lower-corner multi-indices `l ∈ Fin (n + 1) → ℕ` with `l r < N r` for all `r`. -/
def cellIndices (N : Fin (n + 1) → ℕ) : Finset (Fin (n + 1) → ℕ) :=
  Fintype.piFinset fun r ↦ Finset.range (N r)

theorem mem_cellIndices_iff {N l : Fin (n + 1) → ℕ} :
    l ∈ cellIndices N ↔ ∀ r : Fin (n + 1), l r < N r := by
  simp [cellIndices]

/-- Interior grid multi-indices `v` with `0 < v r < N r` for every coordinate `r`. -/
def interiorVertices (N : Fin (n + 1) → ℕ) : Finset (Fin (n + 1) → ℕ) :=
  Fintype.piFinset fun r ↦ Finset.Ioo 0 (N r)

theorem mem_interiorVertices_iff {N v : Fin (n + 1) → ℕ} :
    v ∈ interiorVertices N ↔ ∀ r : Fin (n + 1), 0 < v r ∧ v r < N r := by
  simp [interiorVertices]

/-- Grid vertex multi-index `cellVertex l ε` of the `l`-th cell indexed by
`ε : Fin (n + 1) → Bool`. -/
def cellVertex (l : Fin (n + 1) → ℕ) (ε : Fin (n + 1) → Bool) : Fin (n + 1) → ℕ :=
  fun r ↦ l r + if ε r then 1 else 0

theorem cellVertex_def (l : Fin (n + 1) → ℕ) (ε : Fin (n + 1) → Bool) (r : Fin (n + 1)) :
    cellVertex l ε r = l r + if ε r then 1 else 0 := rfl

/-- Set of cell multi-indices `l ∈ cellIndices N` whose hypercube contains vertex `v`. -/
def incidentCells (N : Fin (n + 1) → ℕ) (v : Fin (n + 1) → ℕ) :
    Finset (Fin (n + 1) → ℕ) :=
  (cellIndices N).filter fun l ↦ ∃ ε : Fin (n + 1) → Bool, cellVertex l ε = v

theorem mem_incidentCells_iff {N v l : Fin (n + 1) → ℕ} :
    l ∈ incidentCells N v ↔ l ∈ cellIndices N ∧ ∃ ε, cellVertex l ε = v := by
  simp [incidentCells]

/-- Within a fixed cell `l`, the map `cellVertex l : (Fin (n + 1) → Bool) → (Fin (n + 1) → ℕ)`
is injective. -/
lemma cellVertex_injective_in_cell (l : Fin (n + 1) → ℕ) :
    Function.Injective (cellVertex l) := by
  intro ε₁ ε₂ h
  ext r
  have hr := congrFun h r
  simp only [cellVertex_def] at hr
  cases h1 : ε₁ r <;> cases h2 : ε₂ r <;> simp_all

/-- Each `(n + 1)`-dimensional mesh cell has `2 ^ (n + 1)` distinct vertex multi-indices. -/
theorem card_cellVertex_image (l : Fin (n + 1) → ℕ) :
    (Finset.univ.image (cellVertex l)).card = 2 ^ (n + 1) := by
  rw [Finset.card_image_of_injective _ (cellVertex_injective_in_cell l)]
  simp

/-- General `(n + 1)`-dimensional discrete action functional
`S_d(U) = ∑_{l ∈ cellIndices N} L_d(l, U(X^l_vrtx)) * Δvol`. -/
def generalDiscreteAction (N : Fin (n + 1) → ℕ) (Δvol : ℝ)
    (Ld : (Fin (n + 1) → ℕ) → ((Fin (n + 1) → Bool) → E) → ℝ)
    (U : (Fin (n + 1) → ℕ) → E) : ℝ :=
  ∑ l ∈ cellIndices N, Ld l (fun ε ↦ U (cellVertex l ε)) * Δvol

theorem generalDiscreteAction_def (N : Fin (n + 1) → ℕ) (Δvol : ℝ)
    (Ld : (Fin (n + 1) → ℕ) → ((Fin (n + 1) → Bool) → E) → ℝ)
    (U : (Fin (n + 1) → ℕ) → E) :
    generalDiscreteAction N Δvol Ld U =
      ∑ l ∈ cellIndices N, Ld l (fun ε ↦ U (cellVertex l ε)) * Δvol := rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete Euler--Lagrange operator at vertex `v`:
`DEL(L_d)_v(U) = ∇_{U(v)} ∑_{l ∈ incidentCells N v} L_d(l, U(X^l_vrtx))`. -/
noncomputable def generalDEL (N : Fin (n + 1) → ℕ)
    (Ld : (Fin (n + 1) → ℕ) → ((Fin (n + 1) → Bool) → E) → ℝ)
    (U : (Fin (n + 1) → ℕ) → E) (v : Fin (n + 1) → ℕ) : StrongDual ℝ E :=
  fderiv ℝ (fun y : E ↦
    ∑ l ∈ incidentCells N v, Ld l (fun ε ↦ if cellVertex l ε = v then y else U (cellVertex l ε)))
    (U v)

theorem generalDEL_def (N : Fin (n + 1) → ℕ)
    (Ld : (Fin (n + 1) → ℕ) → ((Fin (n + 1) → Bool) → E) → ℝ)
    (U : (Fin (n + 1) → ℕ) → E) (v : Fin (n + 1) → ℕ) :
    generalDEL N Ld U v = fderiv ℝ (fun y : E ↦
      ∑ l ∈ incidentCells N v,
        Ld l (fun ε ↦ if cellVertex l ε = v then y else U (cellVertex l ε))) (U v) := rfl

/-- **Discrete Hamilton's principle:**
Assuming `Δvol ≠ 0` and differentiability of every cell Lagrangian `Ld l`, a grid field `U` is a
stationary point of `generalDiscreteAction N Δvol Ld` under all discrete variations `δU` vanishing
on the boundary (`∀ w ∉ interiorVertices N, δU w = 0`) if and only if `generalDEL N Ld U v = 0` at
every interior vertex `v ∈ interiorVertices N`. -/
theorem isStationary_generalDiscreteAction_iff_generalDEL
    {N : Fin (n + 1) → ℕ} {Δvol : ℝ} (hΔ : Δvol ≠ 0)
    {Ld : (Fin (n + 1) → ℕ) → ((Fin (n + 1) → Bool) → E) → ℝ}
    (hLd : ∀ l ∈ cellIndices N, Differentiable ℝ (Ld l))
    (U : (Fin (n + 1) → ℕ) → E) :
    (∀ δU : (Fin (n + 1) → ℕ) → E, (∀ w ∉ interiorVertices N, δU w = 0) →
      HasDerivAt (fun s : ℝ ↦ generalDiscreteAction N Δvol Ld (fun w ↦ U w + s • δU w)) 0 0) ↔
      ∀ v ∈ interiorVertices N, generalDEL N Ld U v = 0 := by
  have hvertex_fderiv : ∀ v : Fin (n + 1) → ℕ,
      HasFDerivAt (fun y : E ↦
        ∑ l ∈ cellIndices N, Ld l (fun ε ↦ if cellVertex l ε = v then y else U (cellVertex l ε)))
        (generalDEL N Ld U v) (U v) := by
    intro v
    let g_cell : (Fin (n + 1) → ℕ) → E → ℝ := fun l y ↦
      Ld l (fun ε ↦ if cellVertex l ε = v then y else U (cellVertex l ε))
    have hsplit : (fun y : E ↦ ∑ l ∈ cellIndices N, g_cell l y) =
        fun y ↦ (∑ l ∈ incidentCells N v, g_cell l y) +
          ∑ l ∈ (cellIndices N).filter (fun l ↦ ¬ ∃ ε, cellVertex l ε = v), g_cell l y := by
      ext y
      rw [incidentCells, Finset.sum_filter_add_sum_filter_not]
    have hconst_non : (fun y : E ↦
        ∑ l ∈ (cellIndices N).filter (fun l ↦ ¬ ∃ ε, cellVertex l ε = v), g_cell l y) =
        fun _ ↦ ∑ l ∈ (cellIndices N).filter (fun l ↦ ¬ ∃ ε, cellVertex l ε = v),
          Ld l (fun ε ↦ U (cellVertex l ε)) := by
      ext y
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hnot : ¬ ∃ ε, cellVertex l ε = v := (Finset.mem_filter.mp hl).2
      dsimp only [g_cell]
      refine congrArg (Ld l) (funext fun ε ↦ ?_)
      rw [ite_eq_right]
      intro h
      exact absurd ⟨ε, h⟩ hnot
    have hinc_diff : DifferentiableAt ℝ (fun y : E ↦ ∑ l ∈ incidentCells N v, g_cell l y)
        (U v) := by
      refine DifferentiableAt.fun_sum fun l hl ↦ ?_
      have hlin : DifferentiableAt ℝ (fun y : E ↦
          fun ε ↦ if cellVertex l ε = v then y else U (cellVertex l ε)) (U v) := by
        rw [differentiableAt_pi]
        intro ε
        by_cases hε : cellVertex l ε = v
        · simp only [hε, ↓reduceIte]
          exact differentiableAt_id
        · simp only [hε, ↓reduceIte]
          exact differentiableAt_const _
      exact (hLd l (Finset.mem_filter.mp hl).1 _).comp (U v) hlin
    have hinc_fd := hinc_diff.hasFDerivAt
    rw [generalDEL_def]
    let c_non : ℝ := ∑ l ∈ (cellIndices N).filter (fun l ↦ ¬ ∃ ε, cellVertex l ε = v),
      Ld l (fun ε ↦ U (cellVertex l ε))
    have hadd := hinc_fd.fun_add (hasFDerivAt_const c_non (U v))
    rw [add_zero] at hadd
    have hsum_eq : (fun y : E ↦ ∑ l ∈ cellIndices N, g_cell l y) =
        fun y ↦ (∑ l ∈ incidentCells N v, g_cell l y) + c_non := by
      rw [hsplit]
      exact congrArg (fun f ↦ fun y ↦ ∑ l ∈ incidentCells N v, g_cell l y + f y) hconst_non
    rw [hsum_eq]
    exact hadd
  have hvar_all : ∀ δU : (Fin (n + 1) → ℕ) → E,
      HasDerivAt (fun s : ℝ ↦ generalDiscreteAction N Δvol Ld (fun w ↦ U w + s • δU w))
        ((∑ l ∈ cellIndices N,
          fderiv ℝ (Ld l) (fun ε ↦ U (cellVertex l ε))
            (fun ε ↦ δU (cellVertex l ε))) * Δvol) 0 := by
    intro δU
    have hterm : ∀ l ∈ cellIndices N,
        HasDerivAt (fun s : ℝ ↦ Ld l (fun ε ↦ U (cellVertex l ε) + s • δU (cellVertex l ε)))
          (fderiv ℝ (Ld l) (fun ε ↦ U (cellVertex l ε)) (fun ε ↦ δU (cellVertex l ε))) 0 := by
      intro l hl
      have hpath : HasDerivAt
          (fun s : ℝ ↦ (fun ε ↦ U (cellVertex l ε)) + s • (fun ε ↦ δU (cellVertex l ε)))
          (fun ε ↦ δU (cellVertex l ε)) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fun ε ↦ δU (cellVertex l ε))).const_add
          (fun ε ↦ U (cellVertex l ε))
      have hLd0 : HasFDerivAt (Ld l) (fderiv ℝ (Ld l) (fun ε ↦ U (cellVertex l ε)))
          ((fun s : ℝ ↦ (fun ε ↦ U (cellVertex l ε)) + s • (fun ε ↦ δU (cellVertex l ε))) 0) := by
        simpa using (hLd l hl (fun ε ↦ U (cellVertex l ε))).hasFDerivAt
      exact hLd0.comp_hasDerivAt (0 : ℝ) hpath
    have hsum := HasDerivAt.fun_sum hterm
    simpa [generalDiscreteAction_def, ← Finset.sum_mul] using hsum.mul_const Δvol
  have hsingle_eq : ∀ (v : Fin (n + 1) → ℕ) (e : E),
      HasDerivAt (fun s : ℝ ↦ generalDiscreteAction N Δvol Ld
          (fun w ↦ U w + s • (Pi.single v e : (Fin (n + 1) → ℕ) → E) w))
        (generalDEL N Ld U v e * Δvol) 0 := by
    intro v e
    have hfun : (fun s : ℝ ↦ generalDiscreteAction N Δvol Ld
          (fun w ↦ U w + s • (Pi.single v e : (Fin (n + 1) → ℕ) → E) w)) =
        fun s ↦ (∑ l ∈ cellIndices N,
          Ld l (fun ε ↦ if cellVertex l ε = v then U v + s • e else U (cellVertex l ε))) *
          Δvol := by
      ext s
      rw [generalDiscreteAction_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hi : (fun ε ↦ U (cellVertex l ε) +
          s • (Pi.single v e : (Fin (n + 1) → ℕ) → E) (cellVertex l ε)) =
          fun ε ↦ if cellVertex l ε = v then U v + s • e else U (cellVertex l ε) := by
        ext ε
        by_cases hε : cellVertex l ε = v
        · simp [hε]
        · simp [hε]
      rw [hi]
    rw [hfun]
    have hline : HasDerivAt (fun s : ℝ ↦ U v + s • e) e (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (U v)
    have hvf : HasFDerivAt
        (fun y : E ↦ ∑ l ∈ cellIndices N,
          Ld l (fun ε ↦ if cellVertex l ε = v then y else U (cellVertex l ε)))
        (generalDEL N Ld U v) ((fun s : ℝ ↦ U v + s • e) 0) := by
      simpa using hvertex_fderiv v
    exact (hvf.comp_hasDerivAt (0 : ℝ) hline).mul_const Δvol
  constructor
  · intro hstat v hv
    apply ContinuousLinearMap.ext; intro e
    let δU : (Fin (n + 1) → ℕ) → E := Pi.single v e
    have hbd : ∀ w ∉ interiorVertices N, δU w = 0 := fun w hw ↦
      Pi.single_eq_of_ne (M := fun _ ↦ E) (fun (hwe : w = v) ↦ hw (hwe ▸ hv)) e
    have h0 := hstat δU hbd
    have heq := (hsingle_eq v e).unique h0
    exact mul_eq_zero.mp heq |>.resolve_right hΔ
  · intro hEL δU hbd
    refine (hvar_all δU).congr_deriv ?_
    have hdec : ∀ l ∈ cellIndices N, ∀ ε : Fin (n + 1) → Bool,
        δU (cellVertex l ε) = ∑ v ∈ interiorVertices N,
          (Pi.single v (δU v) : (Fin (n + 1) → ℕ) → E) (cellVertex l ε) := by
      intro l _ ε
      by_cases hmem : cellVertex l ε ∈ interiorVertices N
      · rw [Finset.sum_eq_single (cellVertex l ε)]
        · simp
        · intro v _ hne
          exact Pi.single_eq_of_ne (M := fun _ ↦ E) (Ne.symm hne) (δU v)
        · intro hnm; exact absurd hmem hnm
      · rw [hbd _ hmem]
        symm
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        exact Pi.single_eq_of_ne (M := fun _ ↦ E)
          (fun (heq : cellVertex l ε = v) ↦ hmem (heq ▸ hv)) (δU v)
    have hlin : (∑ l ∈ cellIndices N,
        fderiv ℝ (Ld l) (fun ε ↦ U (cellVertex l ε)) (fun ε ↦ δU (cellVertex l ε))) =
        ∑ v ∈ interiorVertices N, generalDEL N Ld U v (δU v) := by
      have h1 : (∑ l ∈ cellIndices N,
          fderiv ℝ (Ld l) (fun ε ↦ U (cellVertex l ε)) (fun ε ↦ δU (cellVertex l ε))) =
          ∑ v ∈ interiorVertices N, ∑ l ∈ cellIndices N,
            fderiv ℝ (Ld l) (fun ε ↦ U (cellVertex l ε))
              (fun ε ↦ (Pi.single v (δU v) : (Fin (n + 1) → ℕ) → E) (cellVertex l ε)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have harg : (fun ε ↦ δU (cellVertex l ε)) =
            ∑ v ∈ interiorVertices N,
              (fun ε ↦ (Pi.single v (δU v) : (Fin (n + 1) → ℕ) → E) (cellVertex l ε)) := by
          ext ε; rw [hdec l hl ε, Finset.sum_apply]
        rw [harg, map_sum]
      rw [h1]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hs1 := hvar_all (Pi.single v (δU v))
      have hs2 := hsingle_eq v (δU v)
      exact mul_right_cancel₀ hΔ (hs1.unique hs2)
    rw [hlin]
    have hzero : (∑ v ∈ interiorVertices N, generalDEL N Ld U v (δU v)) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by rw [hEL v hv, zero_apply]
    rw [hzero, zero_mul]

end GeneralDiscreteMesh

/-! ### 2. Discrete Linear Motions (`ex:DiscreteLinearMotions`) -/

section DiscreteLinearMotions

/-- Two-point discrete Lagrangian `L_d(u^i, u^{i+1}) = θ(u^{i+1} - u^i)` depending only on step
increments. -/
def discreteLinearMotionLd {E : Type*} [Sub E] (θ : E → ℝ) (q₀ q₁ : E) : ℝ :=
  θ (q₁ - q₀)

theorem discreteLinearMotionLd_def {E : Type*} [Sub E] (θ : E → ℝ) (q₀ q₁ : E) :
    discreteLinearMotionLd θ q₀ q₁ = θ (q₁ - q₀) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Discrete Euler--Lagrange characterization of increment-only Lagrangians:**
For differentiable `θ : E → ℝ`, a trajectory `q : Fin (N + 1) → E` satisfies
`VariationalIntegrator.IsDiscreteEulerLagrange (discreteLinearMotionLd θ) q` (and equivalently
is stationary for `VariationalIntegrator.discreteActionSum`) if and only if
`Dθ(q_{j+1} - q_j) - Dθ(q_{j+2} - q_{j+1}) = 0` at every interior step. -/
theorem isDiscreteEulerLagrange_discreteLinearMotion_iff {θ : E → ℝ} (hθ : Differentiable ℝ θ)
    {N : ℕ} (q : Fin (N + 1) → E) :
    VariationalIntegrator.IsDiscreteEulerLagrange (discreteLinearMotionLd θ) q ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N),
        fderiv ℝ θ (q j.succ - q j.castSucc) - fderiv ℝ θ (q ⟨j.1 + 2, by omega⟩ - q j.succ) =
          0 := by
  rw [VariationalIntegrator.isDiscreteEulerLagrange_iff]
  refine forall₂_congr fun j hj ↦ ?_
  have hd_right : HasFDerivAt (fun y ↦ discreteLinearMotionLd θ (q j.castSucc) y)
      (fderiv ℝ θ (q j.succ - q j.castSucc)) (q j.succ) := by
    have hsub : HasFDerivAt (fun y : E ↦ y - q j.castSucc) (ContinuousLinearMap.id ℝ E)
        (q j.succ) :=
      ((hasFDerivAt_id (q j.succ)).fun_sub
        (hasFDerivAt_const (q j.castSucc) (q j.succ))).congr_fderiv (sub_zero _)
    have hc := (hθ (q j.succ - q j.castSucc)).hasFDerivAt.comp (q j.succ) hsub
    simpa [Function.comp_def, discreteLinearMotionLd_def] using hc
  have hd_left : HasFDerivAt (fun x ↦ discreteLinearMotionLd θ x (q ⟨j.1 + 2, by omega⟩))
      (-fderiv ℝ θ (q ⟨j.1 + 2, by omega⟩ - q j.succ)) (q j.succ) := by
    have hsub : HasFDerivAt (fun x : E ↦ q ⟨j.1 + 2, by omega⟩ - x)
        (-ContinuousLinearMap.id ℝ E) (q j.succ) :=
      ((hasFDerivAt_const (q ⟨j.1 + 2, by omega⟩) (q j.succ)).fun_sub
        (hasFDerivAt_id (q j.succ))).congr_fderiv (zero_sub _)
    have hc := (hθ (q ⟨j.1 + 2, by omega⟩ - q j.succ)).hasFDerivAt.comp (q j.succ) hsub
    refine (hc.congr_fderiv ?_ : HasFDerivAt (fun x ↦ θ (q ⟨j.1 + 2, by omega⟩ - x)) _ (q j.succ))
    ext v; simp
  rw [hd_right.fderiv, hd_left.fderiv, ← sub_eq_add_neg]

/-- Every discrete affine trajectory `q i = q₀ + i • v₀` solves the DEL equations and is
stationary for `VariationalIntegrator.discreteActionSum (discreteLinearMotionLd θ)` for every
differentiable `θ : E → ℝ`. -/
theorem discreteLinearMotion_affine_stationary {θ : E → ℝ} (hθ : Differentiable ℝ θ)
    {N : ℕ} (q₀ v₀ : E) :
    let q : Fin (N + 1) → E := fun i ↦ q₀ + (i.1 : ℝ) • v₀
    VariationalIntegrator.IsDiscreteEulerLagrange (discreteLinearMotionLd θ) q ∧
      ∀ δq : Fin (N + 1) → E, VariationalIntegrator.IsFixedEndpointVariation δq →
        HasDerivAt (fun ε : ℝ ↦ VariationalIntegrator.discreteActionSum
          (discreteLinearMotionLd θ) (fun i ↦ q i + ε • δq i)) 0 0 := by
  intro q
  have hEL : VariationalIntegrator.IsDiscreteEulerLagrange (discreteLinearMotionLd θ) q := by
    rw [isDiscreteEulerLagrange_discreteLinearMotion_iff hθ]
    intro j hj
    have h1 : q j.succ - q j.castSucc = v₀ := by
      simp [q, Fin.val_succ, Fin.val_castSucc, add_smul]
    have h2 : q ⟨j.1 + 2, by omega⟩ - q j.succ = v₀ := by
      simp [q, Fin.val_succ, add_smul]; module
    rw [h1, h2, sub_self]
  refine ⟨hEL, ?_⟩
  have hdiff : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry (discreteLinearMotionLd θ))
      (q j.castSucc, q j.succ) := fun j ↦ by
    have hfn : Function.uncurry (discreteLinearMotionLd θ) = fun p : E × E ↦ θ (p.2 - p.1) :=
      funext fun ⟨_, _⟩ ↦ rfl
    rw [hfn]
    exact (hθ _).comp _ (differentiableAt_snd.sub differentiableAt_fst)
  exact (VariationalIntegrator.isStationary_discreteActionSum_iff_isDiscreteEulerLagrange
    hdiff).mpr hEL

/-- **Banach-space local uniqueness of discrete linear motion:**
For any `C^2` function `θ : E → ℝ` on a real Banach space whose second Fréchet derivative is a
continuous linear isomorphism `E ≃L[ℝ] StrongDual ℝ E` at every point, the affine update
`u_curr + (u_curr - u_prev)` is the locally unique solution to
`Dθ(u_curr - u_prev) - Dθ(u_next - u_curr) = 0`. -/
theorem discreteLinearMotion_locally_unique_step_banach [CompleteSpace E] {θ : E → ℝ}
    (hθ : ContDiff ℝ 2 θ)
    (hnondeg : ∀ v : E, ∃ H : E ≃L[ℝ] StrongDual ℝ E,
      (H : E →L[ℝ] StrongDual ℝ E) = fderiv ℝ (fderiv ℝ θ) v)
    (u_prev u_curr : E) :
    ∃ W ∈ 𝓝 (u_curr + (u_curr - u_prev)),
      ∀ u_next ∈ W,
        fderiv ℝ θ (u_curr - u_prev) - fderiv ℝ θ (u_next - u_curr) = 0 ↔
          u_next = u_curr + (u_curr - u_prev) := by
  set v₀ : E := u_curr - u_prev
  obtain ⟨H, hH⟩ := hnondeg v₀
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ θ) := hθ.fderiv_right (by norm_num)
  have hcd_at : ContDiffAt ℝ 1 (fderiv ℝ θ) v₀ := hcd1.contDiffAt
  have hfd : HasFDerivAt (fderiv ℝ θ) (H : E →L[ℝ] StrongDual ℝ E) v₀ := by
    rw [hH]
    exact (hcd1.differentiable one_ne_zero v₀).hasFDerivAt
  let φ := hcd_at.toOpenPartialHomeomorph (fderiv ℝ θ) hfd one_ne_zero
  have hmem_src : v₀ ∈ φ.source :=
    hcd_at.mem_toOpenPartialHomeomorph_source hfd one_ne_zero
  have hnhds_v₀ : φ.source ∈ 𝓝 v₀ := φ.open_source.mem_nhds hmem_src
  have hcont_shift : ContinuousAt (fun u : E ↦ u - u_curr) (u_curr + v₀) :=
    continuousAt_id.sub continuousAt_const
  have hshift_eq : (u_curr + v₀) - u_curr = v₀ := add_sub_cancel_left u_curr v₀
  refine ⟨(fun u : E ↦ u - u_curr) ⁻¹' φ.source, ?_, ?_⟩
  · exact hcont_shift.preimage_mem_nhds (hshift_eq.symm ▸ hnhds_v₀)
  · intro u_next hu_next
    constructor
    · intro hzero
      have heq : φ (u_next - u_curr) = φ v₀ := by
        change fderiv ℝ θ (u_next - u_curr) = fderiv ℝ θ v₀
        exact (sub_eq_zero.mp hzero).symm
      have hinj := φ.injOn hu_next hmem_src heq
      exact (eq_add_of_sub_eq hinj).trans (add_comm _ _)
    · rintro rfl
      rw [add_sub_cancel_left, sub_self]

/-- **Local uniqueness of discrete linear motion under nowhere-degenerate Hessian:**
For any `C^2` function `θ : E → ℝ` on a finite-dimensional real normed space `E` whose Hessian
`D²θ(v)` is injective at every `v : E`, there exists a neighborhood `W` of
`u_curr + (u_curr - u_prev)` in which `u_next = u_curr + (u_curr - u_prev)` is the unique solution
to the discrete Euler--Lagrange equation `Dθ(u_curr - u_prev) - Dθ(u_next - u_curr) = 0`. -/
theorem discreteLinearMotion_locally_unique_step [FiniteDimensional ℝ E] {θ : E → ℝ}
    (hθ : ContDiff ℝ 2 θ)
    (hnondeg : ∀ v : E, Function.Injective (fderiv ℝ (fderiv ℝ θ) v))
    (u_prev u_curr : E) :
    ∃ W ∈ 𝓝 (u_curr + (u_curr - u_prev)),
      ∀ u_next ∈ W,
        fderiv ℝ θ (u_curr - u_prev) - fderiv ℝ θ (u_next - u_curr) = 0 ↔
          u_next = u_curr + (u_curr - u_prev) := by
  let eDual : StrongDual ℝ E ≃ₗ[ℝ] Module.Dual ℝ E :=
    LinearEquiv.ofBijective
      { toFun := fun g : StrongDual ℝ E ↦ g.toLinearMap
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun _ _ h ↦ ContinuousLinearMap.coe_inj.mp h,
       fun f ↦ ⟨⟨f, f.continuous_of_finiteDimensional⟩, rfl⟩⟩
  have : FiniteDimensional ℝ (StrongDual ℝ E) := Module.Finite.equiv eDual.symm
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (StrongDual ℝ E) := by
    rw [eDual.finrank_eq, Subspace.dual_finrank_eq]
  refine discreteLinearMotion_locally_unique_step_banach hθ (fun v ↦ ?_) u_prev u_curr
  let A : E →L[ℝ] StrongDual ℝ E := fderiv ℝ (fderiv ℝ θ) v
  have hsurj : Function.Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp (hnondeg v)
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hnondeg v, hsurj⟩).toContinuousLinearEquiv, rfl⟩

/-- **Trajectory form of local step uniqueness for discrete linear motions:**
For any `C^2` function `θ : E → ℝ` with nowhere-degenerate Hessian on a finite-dimensional real
normed space `E`, around the affine continuation `u_curr + (u_curr - u_prev)` there is a
neighborhood `W` such that any trajectory `q` solving
`VariationalIntegrator.IsDiscreteEulerLagrange (discreteLinearMotionLd θ) q` with `q_j = u_prev`,
`q_{j+1} = u_curr`, and `q_{j+2} ∈ W` satisfies `q_{j+2} = u_curr + (u_curr - u_prev)`. -/
theorem discreteLinearMotion_unique_trajectory_step [FiniteDimensional ℝ E] {θ : E → ℝ}
    (hθ : ContDiff ℝ 2 θ)
    (hnondeg : ∀ v : E, Function.Injective (fderiv ℝ (fderiv ℝ θ) v))
    (u_prev u_curr : E) :
    ∃ W ∈ 𝓝 (u_curr + (u_curr - u_prev)),
      ∀ {N : ℕ} (q : Fin (N + 1) → E) (j : Fin N) (hj : j.1 + 1 < N),
        VariationalIntegrator.IsDiscreteEulerLagrange (discreteLinearMotionLd θ) q →
        q j.castSucc = u_prev → q j.succ = u_curr →
        q ⟨j.1 + 2, by omega⟩ ∈ W →
        q ⟨j.1 + 2, by omega⟩ = u_curr + (u_curr - u_prev) := by
  obtain ⟨W, hW, huniq⟩ := discreteLinearMotion_locally_unique_step hθ hnondeg u_prev u_curr
  refine ⟨W, hW, fun q j hj hEL hprev hcurr hmem ↦ ?_⟩
  have hdiff : Differentiable ℝ θ := hθ.differentiable two_ne_zero
  have hstep := (isDiscreteEulerLagrange_discreteLinearMotion_iff hdiff q).mp hEL j hj
  rw [hprev, hcurr] at hstep
  exact (huniq (q ⟨j.1 + 2, by omega⟩) hmem).mp hstep

end DiscreteLinearMotions

end Papers.arxiv_2308_05082
