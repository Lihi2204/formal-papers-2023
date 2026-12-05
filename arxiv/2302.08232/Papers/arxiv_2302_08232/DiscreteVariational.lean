module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen and Sina Ober-Blöbaum, "Learning discrete Lagrangians for variational PDEs from
data and detection of travelling waves", arXiv:2302.08232 (arXiv:2302.08232),
https://arxiv.org/abs/2302.08232, DOI: 10.1007/978-3-031-38271-0_57. Original paper copyright
(c) 2023 Christian Offen and Sina Ober-Blöbaum, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Continuous and Discrete Variational Principles for First-Order Field Theories

This file formalizes Section 2 of Christian Offen and Sina Ober-Blöbaum,
"Learning discrete Lagrangians for variational PDEs from data and detection of travelling waves"
(`arXiv:2302.08232`):

1. **Continuous first-order variational principles**: `continuousAction`, `continuousEL`, first
   variation and stationarity equivalence on closed boxes `Icc a b`, continuous wave equation
   (`waveLagrangian`), and total-divergence gauge freedom (`totalDivLagrangian`).
2. **Discrete variational principles**: `discreteAction` on periodic meshes
   `Fin (N + 1) → ZMod M → E`, `discreteEL` and `discreteELStencil`, discrete Hamilton's principle
   (`isStationary_discreteAction_iff_discreteEL`), discrete wave equation
   (`waveDiscreteLagrangian`), discrete gauge freedom (`gaugeLagrangian`), local solvability via
   the implicit function theorem (`exists_local_solver_discreteEL`), and forward time propagation
   (`waveForwardPropagate`).
3. **Counterexamples to source-formula discrepancies**:
   `exists_critical_discreteActionLiteral_not_discreteEL` and
   `exists_waveDiscretised_not_discreteEL_literal`.

## Main declarations

- `Papers.arxiv_2302_08232.partialDeriv`, `Papers.arxiv_2302_08232.continuousAction`,
  `Papers.arxiv_2302_08232.continuousEL`, `Papers.arxiv_2302_08232.hasDerivAt_continuousAction`,
  `Papers.arxiv_2302_08232.isStationary_continuousAction_iff_continuousEL`
- `Papers.arxiv_2302_08232.waveLagrangian`,
  `Papers.arxiv_2302_08232.continuousEL_waveLagrangian`,
  `Papers.arxiv_2302_08232.continuousEL_waveLagrangian_eq_zero_iff`
- `Papers.arxiv_2302_08232.totalDivLagrangian`,
  `Papers.arxiv_2302_08232.continuousEL_totalDivLagrangian_eq_zero`,
  `Papers.arxiv_2302_08232.continuousEL_eq_zero_iff_of_totalDiv`
- `Papers.arxiv_2302_08232.discreteAction`, `Papers.arxiv_2302_08232.discreteDeriv₁_def`,
  `Papers.arxiv_2302_08232.discreteDeriv₂_def`, `Papers.arxiv_2302_08232.discreteDeriv₃_def`,
  `Papers.arxiv_2302_08232.discreteEL`, `Papers.arxiv_2302_08232.discreteELStencil`,
  `Papers.arxiv_2302_08232.hasDerivAt_discreteAction`,
  `Papers.arxiv_2302_08232.isStationary_discreteAction_iff_discreteEL`
- `Papers.arxiv_2302_08232.discreteActionLiteral`,
  `Papers.arxiv_2302_08232.exists_critical_discreteActionLiteral_not_discreteEL`
- `Papers.arxiv_2302_08232.waveDiscreteLagrangian`,
  `Papers.arxiv_2302_08232.waveDiscretisedResidual`,
  `Papers.arxiv_2302_08232.discreteEL_waveDiscreteLagrangian`,
  `Papers.arxiv_2302_08232.discreteEL_waveDiscreteLagrangian_eq_zero_iff`
- `Papers.arxiv_2302_08232.waveDiscreteLagrangianLiteral`,
  `Papers.arxiv_2302_08232.exists_waveDiscretised_not_discreteEL_literal`
- `Papers.arxiv_2302_08232.gaugeLagrangian`,
  `Papers.arxiv_2302_08232.discreteEL_gaugeLagrangian_eq_zero`,
  `Papers.arxiv_2302_08232.discreteEL_eq_zero_iff_of_gauge`
- `Papers.arxiv_2302_08232.hasFDerivAt_discreteELStencil_second`,
  `Papers.arxiv_2302_08232.exists_local_solver_discreteEL`,
  `Papers.arxiv_2302_08232.waveForwardPropagate`,
  `Papers.arxiv_2302_08232.discreteEL_waveForwardPropagate_eq_zero`

## Source correspondence

Corresponds to `sec:review`, `eq:SGeneral`, `eq:EL`, `ex:wave`, `eq:wavePDE`, `eq:waveL`,
`rem:LGaugeFreedom`, `sec:DiscreteDEL`, `eq:SdGeneral`, `eq:DEL`, `ex:waveDiscrete`,
`eq:waveDiscretised`, `eq:LdWave`, `rem:LdGaugeFreedom`, `eq:LdGaugeFreedom`, and
`rem:SolveDEL` in `LDensityLearning.tex` (`arXiv:2302.08232`).

## Formalization Notes

Two formula discrepancies in Section 2 of `arXiv:2302.08232` are documented with counterexamples
and repaired definitions: (1) the lower summation index `i = 1` in `eq:SdGeneral` (repaired to
`i = 0`), and (2) the denominators `\Delta t^2`, `\Delta x^2` inside the squares in `eq:LdWave`
(repaired to `\Delta t`, `\Delta x`).
-/

@[expose] public section

open scoped Topology ContDiff RealInnerProductSpace
open Set Filter MeasureTheory Finset

namespace Papers.arxiv_2302_08232

/-! ### Part 1: Continuous First-Order Variational Principles -/

section ContinuousBasic

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate partial derivative `u_{x_j}(x)` of `u : (Fin (n + 1) → ℝ) → E`. -/
noncomputable def partialDeriv (u : (Fin (n + 1) → ℝ) → E) (j : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) : E := fderiv ℝ u x (Pi.single j 1)

theorem partialDeriv_def (u : (Fin (n + 1) → ℝ) → E) (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    partialDeriv u j x = fderiv ℝ u x (Pi.single j 1) := rfl

/-- First-order jet `(x, u(x), j ↦ u_{x_j}(x))` of a field `u` at `x`. -/
noncomputable def fieldJet (u : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) := (x, u x, fun j ↦ partialDeriv u j x)

theorem fieldJet_def (u : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) :
    fieldJet u x = (x, u x, fun j ↦ partialDeriv u j x) := rfl

/-- Continuous first-order action functional `∫ x in X, L(x, u(x), j ↦ u_{x_j}(x)) dvolume`. -/
noncomputable def continuousAction (L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ)
    (X : Set (Fin (n + 1) → ℝ)) (u : (Fin (n + 1) → ℝ) → E) : ℝ := ∫ x in X, L (fieldJet u x)

theorem continuousAction_def (L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ)
    (X : Set (Fin (n + 1) → ℝ)) (u : (Fin (n + 1) → ℝ) → E) :
    continuousAction L X u = ∫ x in X, L (x, u x, fun j ↦ partialDeriv u j x) := rfl

/-- Partial derivative of a first-order Lagrangian with respect to `u`. -/
noncomputable def lagrangianDerivU (L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ)
    (x : Fin (n + 1) → ℝ) (q : E) (v : Fin (n + 1) → E) : StrongDual ℝ E :=
  fderiv ℝ (fun w ↦ L (x, w, v)) q

theorem lagrangianDerivU_def (L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ)
    (x : Fin (n + 1) → ℝ) (q : E) (v : Fin (n + 1) → E) :
    lagrangianDerivU L x q v = fderiv ℝ (fun w ↦ L (x, w, v)) q := rfl

/-- Partial derivative of a first-order Lagrangian with respect to `u_{x_j}`. -/
noncomputable def lagrangianDerivV (L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ)
    (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) (q : E) (v : Fin (n + 1) → E) : StrongDual ℝ E :=
  fderiv ℝ (fun w ↦ L (x, q, Function.update v j w)) (v j)

theorem lagrangianDerivV_def (L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ)
    (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) (q : E) (v : Fin (n + 1) → E) :
    lagrangianDerivV L j x q v = fderiv ℝ (fun w ↦ L (x, q, Function.update v j w)) (v j) := rfl

/-- Continuous Euler-Lagrange operator `∂_u L - ∑_j d/dx_j (∂_{v_j} L)` in `StrongDual ℝ E`. -/
noncomputable def continuousEL (L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) : StrongDual ℝ E :=
  lagrangianDerivU L x (u x) (fun j ↦ partialDeriv u j x) -
    ∑ j : Fin (n + 1),
      fderiv ℝ (fun y ↦ lagrangianDerivV L j y (u y) (fun k ↦ partialDeriv u k y)) x
        (Pi.single j 1)

theorem continuousEL_def (L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) :
    continuousEL L u x = lagrangianDerivU L x (u x) (fun j ↦ partialDeriv u j x) -
      ∑ j : Fin (n + 1),
        fderiv ℝ (fun y ↦ lagrangianDerivV L j y (u y) (fun k ↦ partialDeriv u k y)) x
          (Pi.single j 1) := rfl

/-- Stationarity of `u` for `continuousAction L X` under smooth variations compactly supported in
`interior X`. -/
def IsStationaryContinuousAction (L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ)
    (X : Set (Fin (n + 1) → ℝ)) (u : (Fin (n + 1) → ℝ) → E) : Prop :=
  ∀ δu : (Fin (n + 1) → ℝ) → E, ContDiff ℝ ∞ δu → tsupport δu ⊆ interior X →
    HasDerivAt (fun ε : ℝ ↦ continuousAction L X (fun x ↦ u x + ε • δu x)) 0 0

@[simp, grind =]
theorem isStationaryContinuousAction_iff (L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ)
    (X : Set (Fin (n + 1) → ℝ)) (u : (Fin (n + 1) → ℝ) → E) :
    IsStationaryContinuousAction L X u ↔
      ∀ δu : (Fin (n + 1) → ℝ) → E, ContDiff ℝ ∞ δu → tsupport δu ⊆ interior X →
        HasDerivAt (fun ε : ℝ ↦ continuousAction L X (fun x ↦ u x + ε • δu x)) 0 0 := Iff.rfl

private lemma hasDerivAt_affine (a b : E) (t : ℝ) : HasDerivAt (fun ε : ℝ ↦ a + ε • b) b t := by
  have h := ((hasDerivAt_id t).smul_const b).const_add a
  rw [one_smul] at h; exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma partialDeriv_add_smul {u δu : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ}
    (hu : DifferentiableAt ℝ u x) (hδu : DifferentiableAt ℝ δu x) (ε : ℝ) (j : Fin (n + 1)) :
    partialDeriv (fun y ↦ u y + ε • δu y) j x =
      partialDeriv u j x + ε • partialDeriv δu j x := by
  have h : HasFDerivAt (fun y ↦ u y + ε • δu y) (fderiv ℝ u x + ε • fderiv ℝ δu x) x :=
    hu.hasFDerivAt.add (hδu.hasFDerivAt.const_smul ε)
  simp [partialDeriv, h.fderiv]

private lemma fderiv_update_single_eq (v : Fin (n + 1) → E) (j : Fin (n + 1)) :
    HasFDerivAt (fun w : E ↦ Function.update v j w)
      (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ E) j) (v j) := by
  have heq : (fun w : E ↦ Function.update v j w) =
      fun w : E ↦ v + ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ E) j (w - v j) := by
    funext w k; by_cases hk : k = j
    · subst hk; simp [Pi.single_eq_same]
    · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  rw [heq]
  simpa using (hasFDerivAt_const v (v j)).add
    ((ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ E) j).hasFDerivAt.comp (v j)
      ((hasFDerivAt_id (v j)).sub_const (v j)))

private lemma lagrangianDerivU_eq_fderiv_comp {L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ}
    {x : Fin (n + 1) → ℝ} {q : E} {v : Fin (n + 1) → E}
    (hL : DifferentiableAt ℝ L (x, q, v)) (w : E) :
    lagrangianDerivU L x q v w = fderiv ℝ L (x, q, v) (0, w, 0) := by
  have h2 : HasFDerivAt (fun z : E ↦ L (x, z, v))
      ((fderiv ℝ L (x, q, v)).comp
        ((ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) (E × (Fin (n + 1) → E))).comp
          (ContinuousLinearMap.inl ℝ E (Fin (n + 1) → E)))) q :=
    hL.hasFDerivAt.comp q ((hasFDerivAt_prodMk_right x (q, v)).comp q (hasFDerivAt_prodMk_left q v))
  rw [lagrangianDerivU, h2.fderiv]; rfl

private lemma lagrangianDerivV_eq_fderiv_comp {L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ}
    {x : Fin (n + 1) → ℝ} {q : E} {v : Fin (n + 1) → E}
    (hL : DifferentiableAt ℝ L (x, q, v)) (j : Fin (n + 1)) (w : E) :
    lagrangianDerivV L j x q v w = fderiv ℝ L (x, q, v) (0, 0, Pi.single j w) := by
  have h1 := (hasFDerivAt_prodMk_right x (q, Function.update v j (v j))).comp (v j)
    ((hasFDerivAt_prodMk_right q (Function.update v j (v j))).comp (v j)
      (fderiv_update_single_eq v j))
  have hL' : HasFDerivAt L (fderiv ℝ L (x, q, v)) (x, q, Function.update v j (v j)) := by
    simpa only [Function.update_eq_self] using hL.hasFDerivAt
  have h2 : HasFDerivAt (fun z : E ↦ L (x, q, Function.update v j z))
      ((fderiv ℝ L (x, q, v)).comp _) (v j) := hL'.comp (v j) h1
  rw [lagrangianDerivV, h2.fderiv]; rfl

private lemma fderiv_L_zero_eq_sum {L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ}
    {x : Fin (n + 1) → ℝ} {q : E} {v : Fin (n + 1) → E}
    (hL : DifferentiableAt ℝ L (x, q, v)) (dq : E) (dv : Fin (n + 1) → E) :
    fderiv ℝ L (x, q, v) (0, dq, dv) =
      lagrangianDerivU L x q v dq + ∑ j : Fin (n + 1), lagrangianDerivV L j x q v (dv j) := by
  have hdecomp : ((0 : Fin (n + 1) → ℝ), dq, dv) =
      (0, dq, 0) + ∑ j : Fin (n + 1), ((0 : Fin (n + 1) → ℝ), (0 : E), Pi.single j (dv j)) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.snd_sum, Prod.fst_sum]) ?_)
    funext k; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hdecomp, map_add, map_sum, lagrangianDerivU_eq_fderiv_comp hL]
  exact congrArg _
    (Finset.sum_congr rfl fun j _ ↦ (lagrangianDerivV_eq_fderiv_comp hL j (dv j)).symm)

private lemma contDiff_partialDeriv {u : (Fin (n + 1) → ℝ) → E} {k : ℕ∞}
    (hu : ContDiff ℝ (k + 1) u) (j : Fin (n + 1)) : ContDiff ℝ k (partialDeriv u j) :=
  (ContinuousLinearMap.apply ℝ E (Pi.single j (1 : ℝ))).contDiff.comp (hu.fderiv_right (by simp))

private lemma contDiff_fieldJet {u : (Fin (n + 1) → ℝ) → E} {k : ℕ∞}
    (hu : ContDiff ℝ (k + 1) u) : ContDiff ℝ k (fieldJet u) :=
  contDiff_id.prodMk
    ((hu.of_le (by simp)).prodMk (contDiff_pi.2 fun j ↦ contDiff_partialDeriv hu j))

private lemma contDiff_lagrangianDerivU {L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ}
    (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 1 (fun p : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦
      lagrangianDerivU L p.1 p.2.1 p.2.2) := by
  have heq : (fun p : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦
      lagrangianDerivU L p.1 p.2.1 p.2.2) = fun p ↦ (fderiv ℝ L p).comp
        ((ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) (E × (Fin (n + 1) → E))).comp
          (ContinuousLinearMap.inl ℝ E (Fin (n + 1) → E))) := by
    funext ⟨x, q, v⟩; ext w
    exact lagrangianDerivU_eq_fderiv_comp (hL.differentiable (by norm_num) (x, q, v)) w
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ E _ ℝ).flip _).contDiff.comp
    (hL.fderiv_right (by norm_num) : ContDiff ℝ 1 _)

private lemma contDiff_lagrangianDerivV {L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ}
    (hL : ContDiff ℝ 2 L) (j : Fin (n + 1)) :
    ContDiff ℝ 1 (fun p : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦
      lagrangianDerivV L j p.1 p.2.1 p.2.2) := by
  have heq : (fun p : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦
      lagrangianDerivV L j p.1 p.2.1 p.2.2) = fun p ↦ (fderiv ℝ L p).comp
        ((ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) (E × (Fin (n + 1) → E))).comp
          ((ContinuousLinearMap.inr ℝ E (Fin (n + 1) → E)).comp
            (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ E) j))) := by
    funext ⟨x, q, v⟩; ext w
    exact lagrangianDerivV_eq_fderiv_comp (hL.differentiable (by norm_num) (x, q, v)) j w
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ E _ ℝ).flip _).contDiff.comp
    (hL.fderiv_right (by norm_num) : ContDiff ℝ 1 _)

private lemma continuous_sum_univ {X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {m : ℕ} {f : Fin m → X → M}
    (hf : ∀ j, Continuous (f j)) : Continuous (fun x ↦ ∑ j : Fin m, f j x) := by
  induction m with
  | zero => simpa using continuous_const
  | succ m ih => simp_rw [Fin.sum_univ_succ]; exact (hf 0).add (ih fun j ↦ hf j.succ)

private lemma continuous_continuousEL {L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ}
    {u : (Fin (n + 1) → ℝ) → E} (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) :
    Continuous (fun x ↦ continuousEL L u x) := by
  refine ((contDiff_lagrangianDerivU hL).continuous.comp
    (contDiff_fieldJet (k := 1) hu).continuous).sub (continuous_sum_univ fun j ↦ ?_)
  have hP : ContDiff ℝ 1 (fun y ↦ lagrangianDerivV L j y (u y) (fun k ↦ partialDeriv u k y)) :=
    (contDiff_lagrangianDerivV hL j).comp (contDiff_fieldJet (k := 1) hu)
  exact ((hP.fderiv_right (by norm_num) : ContDiff ℝ 0 _).continuous).clm_apply continuous_const

/-- **Continuous First Variation Formula**: on a closed box `Icc a b` (`a ≤ b`) in
`Fin (n + 1) → ℝ`, for a `C^2` Lagrangian `L`, a `C^2` field `u`, and a `C^1` variation `δu`
vanishing on the boundary of `Icc a b`, the directional derivative of `continuousAction` at `u`
along `δu` equals `∫ x in Icc a b, continuousEL L u x (δu x)`. -/
theorem hasDerivAt_continuousAction
    {L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ}
    {u δu : (Fin (n + 1) → ℝ) → E} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) (hδu : ContDiff ℝ 1 δu)
    (hbdry : ∀ j : Fin (n + 1), ∀ y : Fin n → ℝ,
      y ∈ Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j) →
        δu (Fin.insertNth j (b j) y) = 0 ∧ δu (Fin.insertNth j (a j) y) = 0) :
    HasDerivAt (fun ε : ℝ ↦ continuousAction L (Icc a b) (fun x ↦ u x + ε • δu x))
      (∫ x in Icc a b, continuousEL L u x (δu x)) 0 := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hδu1 : Differentiable ℝ δu := hδu.differentiable (by norm_num)
  have hL1 : Differentiable ℝ L := hL.differentiable (by norm_num)
  let F : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun ε x ↦ L (fieldJet (fun y ↦ u y + ε • δu y) x)
  let F' : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun ε x ↦
    fderiv ℝ L (fieldJet (fun y ↦ u y + ε • δu y) x) (0, δu x, fun j ↦ partialDeriv δu j x)
  have hjet_eq : ∀ ε x, fieldJet (fun y ↦ u y + ε • δu y) x =
      (x, u x + ε • δu x, fun j ↦ partialDeriv u j x + ε • partialDeriv δu j x) := fun ε x ↦ by
    simp only [fieldJet]; congr 1; congr 1; funext j
    exact partialDeriv_add_smul (hu1 x) (hδu1 x) ε j
  have hF_deriv : ∀ x : Fin (n + 1) → ℝ, ∀ ε : ℝ, HasDerivAt (F · x) (F' ε x) ε := fun x ε ↦ by
    refine (hL1 _).hasFDerivAt.comp_hasDerivAt ε ?_
    simp_rw [hjet_eq]
    exact (hasDerivAt_const ε x).prodMk ((hasDerivAt_affine (u x) (δu x) ε).prodMk
      (hasDerivAt_pi.2 fun j ↦ hasDerivAt_affine (partialDeriv u j x) (partialDeriv δu j x) ε))
  have hjet_cont : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
      fieldJet (fun y ↦ u y + p.1 • δu y) p.2) := by
    have : (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ fieldJet (fun y ↦ u y + p.1 • δu y) p.2) =
        fun p ↦ (p.2, u p.2 + p.1 • δu p.2,
          fun j ↦ partialDeriv u j p.2 + p.1 • partialDeriv δu j p.2) := by
      funext ⟨ε, x⟩; exact hjet_eq ε x
    rw [this]
    exact continuous_snd.prodMk (((hu.continuous.comp continuous_snd).add
      (continuous_fst.smul (hδu.continuous.comp continuous_snd))).prodMk
      (continuous_pi fun j ↦ ((contDiff_partialDeriv (k := 1) hu j).continuous.comp
        continuous_snd).add (continuous_fst.smul
          ((contDiff_partialDeriv (k := 0) hδu j).continuous.comp continuous_snd))))
  have hF'_cont : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ F' p.1 p.2) :=
    ((hL.fderiv_right (by norm_num) : ContDiff ℝ 1 _).continuous.comp hjet_cont).clm_apply
      (continuous_const.prodMk ((hδu.continuous.comp continuous_snd).prodMk
        (continuous_pi fun j ↦
          (contDiff_partialDeriv (k := 0) hδu j).continuous.comp continuous_snd)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod isCompact_Icc)
    |>.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_cont : ∀ ε : ℝ, Continuous (F ε) := fun ε ↦
    hL.continuous.comp (hjet_cont.comp (continuous_const.prodMk continuous_id))
  have h_deriv_int : HasDerivAt (fun ε : ℝ ↦ ∫ x in Icc a b, F ε x)
      (∫ x in Icc a b, F' 0 x) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      (Eventually.of_forall fun ε ↦ (hF_cont ε).aestronglyMeasurable)
      (hF_cont 0).continuousOn.integrableOn_Icc
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ε hε ↦ hC (ε, x) ⟨hε, hx⟩)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun x ε _ ↦ hF_deriv x ε)).2
  let P : Fin (n + 1) → (Fin (n + 1) → ℝ) → StrongDual ℝ E := fun j x ↦
    lagrangianDerivV L j x (u x) (fun k ↦ partialDeriv u k x)
  have hP_cd : ∀ j, ContDiff ℝ 1 (P j) := fun j ↦
    (contDiff_lagrangianDerivV hL j).comp (contDiff_fieldJet (k := 1) hu)
  let g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j x ↦ P j x (δu x)
  let g' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun j x ↦
    (ContinuousLinearMap.apply ℝ ℝ (δu x)).comp (fderiv ℝ (P j) x) + (P j x).comp (fderiv ℝ δu x)
  have hg_fderiv : ∀ x j, HasFDerivAt (g j) (g' j x) x := fun x j ↦ by
    convert (((hP_cd j).differentiable (by norm_num) x).hasFDerivAt).clm_apply
      (hδu1 x).hasFDerivAt using 1
    ext v; simp [g', add_comm]
  have hdiv_cont : Continuous (fun x ↦ ∑ j : Fin (n + 1), g' j x (Pi.single j 1)) := by
    refine continuous_sum_univ fun j ↦ ?_
    have h1 : Continuous (fderiv ℝ (P j)) :=
      ((hP_cd j).fderiv_right (by norm_num) : ContDiff ℝ 0 _).continuous
    have h2 : Continuous (fderiv ℝ δu) :=
      (hδu.fderiv_right (by norm_num) : ContDiff ℝ 0 _).continuous
    change Continuous (fun x ↦ fderiv ℝ (P j) x (Pi.single j 1) (δu x) +
      P j x (fderiv ℝ δu x (Pi.single j 1)))
    exact ((h1.clm_apply continuous_const).clm_apply hδu.continuous).add
      ((hP_cd j).continuous.clm_apply (h2.clm_apply continuous_const))
  have hdiv_zero : (∫ x in Icc a b, ∑ j : Fin (n + 1), g' j x (Pi.single j 1)) = 0 := by
    rw [integral_divergence_of_hasFDerivAt_off_countable' a b hle g g' ∅ countable_empty
      (fun j ↦ ((hP_cd j).continuous.clm_apply hδu.continuous).continuousOn)
      (fun x _ j ↦ hg_fderiv x j) hdiv_cont.continuousOn.integrableOn_Icc]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [g, (hbdry j y hy).1],
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [g, (hbdry j y hy).2], sub_self]
  have hpointwise : ∀ x, F' 0 x = continuousEL L u x (δu x) +
      ∑ j : Fin (n + 1), g' j x (Pi.single j 1) := fun x ↦ by
    have hF0 : F' 0 x = fderiv ℝ L (fieldJet u x) (0, δu x, fun j ↦ partialDeriv δu j x) := by
      simp [F']
    rw [hF0, fieldJet, fderiv_L_zero_eq_sum (hL1 _)]
    simp only [continuousEL, sub_apply, FunLike.coe_sum, Finset.sum_apply, g', add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, partialDeriv, P]
    rw [Finset.sum_add_distrib]; ring
  have hEL_cont : Continuous (fun x ↦ continuousEL L u x (δu x)) :=
    (continuous_continuousEL hL hu).clm_apply hδu.continuous
  have hint_eq : (∫ x in Icc a b, F' 0 x) = ∫ x in Icc a b, continuousEL L u x (δu x) := by
    calc (∫ x in Icc a b, F' 0 x)
        = ∫ x in Icc a b, (continuousEL L u x (δu x) +
            ∑ j : Fin (n + 1), g' j x (Pi.single j 1)) := by congr 1; funext x; exact hpointwise x
      _ = (∫ x in Icc a b, continuousEL L u x (δu x)) +
            ∫ x in Icc a b, ∑ j : Fin (n + 1), g' j x (Pi.single j 1) :=
          integral_add hEL_cont.continuousOn.integrableOn_Icc
            hdiv_cont.continuousOn.integrableOn_Icc
      _ = ∫ x in Icc a b, continuousEL L u x (δu x) := by rw [hdiv_zero, add_zero]
  rwa [hint_eq] at h_deriv_int

/-- **Continuous Variational Principle (Stationarity Equivalence)**: on a closed box `Icc a b`
(`a ≤ b`), a `C^2` field `u` is stationary for `continuousAction` with respect to all smooth
variations compactly supported in `interior (Icc a b)` iff `continuousEL L u x = 0` on
`interior (Icc a b)`. -/
theorem isStationary_continuousAction_iff_continuousEL
    {L : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ}
    {u : (Fin (n + 1) → ℝ) → E} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u) :
    IsStationaryContinuousAction L (Icc a b) u ↔
      ∀ x ∈ interior (Icc a b), continuousEL L u x = 0 := by
  have hbdry_of_tsupp : ∀ {δu : (Fin (n + 1) → ℝ) → E},
      tsupport δu ⊆ interior (Icc a b) →
      ∀ j : Fin (n + 1), ∀ y : Fin n → ℝ,
        y ∈ Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j) →
          δu (Fin.insertNth j (b j) y) = 0 ∧ δu (Fin.insertNth j (a j) y) = 0 := by
    intro δu hsupp j y _
    have hnotint : ∀ c : ℝ, (c = b j ∨ c = a j) →
        @Fin.insertNth n (fun _ ↦ ℝ) j c y ∉ interior (Icc a b) := by
      intro c hc hmem
      rw [← pi_univ_Icc, interior_pi_set finite_univ] at hmem
      have hj : (@Fin.insertNth n (fun _ ↦ ℝ) j c y) j ∈ interior (Icc (a j) (b j)) :=
        hmem j (Set.mem_univ j)
      rw [interior_Icc, Fin.insertNth_apply_same] at hj
      rcases hc with rfl | rfl
      · exact lt_irrefl _ hj.2
      · exact lt_irrefl _ hj.1
    exact ⟨by by_contra hne; exact hnotint (b j) (Or.inl rfl) (hsupp (subset_tsupport δu hne)),
      by by_contra hne; exact hnotint (a j) (Or.inr rfl) (hsupp (subset_tsupport δu hne))⟩
  constructor
  · intro hstat x₀ hx₀
    by_contra hne
    have hne' : ∃ v : E, continuousEL L u x₀ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext hall)
    obtain ⟨v, hv⟩ := hne'
    let w : E := if 0 < continuousEL L u x₀ v then v else -v
    have hw_pos : 0 < continuousEL L u x₀ w := by
      by_cases hpos : 0 < continuousEL L u x₀ v
      · simp [w, hpos]
      · simp only [w, hpos, ↓reduceIte, map_neg, Left.neg_pos_iff]
        exact lt_of_le_of_ne (le_of_not_gt hpos) hv
    have hEL_cont : Continuous (fun x ↦ continuousEL L u x w) :=
      (continuous_continuousEL hL hu).clm_apply continuous_const
    obtain ⟨φ, hφ_supp, _, hφ_cd, hφ_range, hφ_x₀⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
        ((isOpen_interior.inter (isOpen_lt continuous_const hEL_cont)).mem_nhds ⟨hx₀, hw_pos⟩)
    let δu : (Fin (n + 1) → ℝ) → E := fun x ↦ φ x • w
    have hδu_cd : ContDiff ℝ ∞ δu := hφ_cd.smul contDiff_const
    have hδu_tsupp : tsupport δu ⊆ interior (Icc a b) :=
      (tsupport_smul_subset_left φ (fun _ ↦ w)).trans (hφ_supp.trans inter_subset_left)
    have hint_zero : (∫ x in Icc a b, continuousEL L u x (δu x)) = 0 :=
      (hasDerivAt_continuousAction hle hL hu (hδu_cd.of_le (by exact_mod_cast le_top))
        (hbdry_of_tsupp hδu_tsupp)).unique (hstat δu hδu_cd hδu_tsupp)
    have hnonneg : ∀ x, 0 ≤ continuousEL L u x (δu x) := fun x ↦ by
      simp only [δu, map_smul, smul_eq_mul]
      by_cases hφ0 : φ x = 0
      · simp [hφ0]
      · exact mul_nonneg (hφ_range ⟨x, rfl⟩).1 (hφ_supp (subset_tsupport φ hφ0)).2.le
    have hf_cont : Continuous (fun x ↦ continuousEL L u x (δu x)) := by
      have : (fun x ↦ continuousEL L u x (δu x)) = fun x ↦ φ x * continuousEL L u x w := by
        funext x; simp [δu]
      rw [this]; exact hφ_cd.continuous.mul hEL_cont
    have hf_pos : 0 < continuousEL L u x₀ (δu x₀) := by simpa [δu, hφ_x₀] using hw_pos
    have hsupp_pos : 0 < volume (Function.support (fun x ↦ continuousEL L u x (δu x)) ∩ Icc a b) :=
      lt_of_lt_of_le
        ((isOpen_interior.inter (isOpen_lt continuous_const hf_cont)).measure_pos volume
          ⟨x₀, hx₀, hf_pos⟩)
        (measure_mono fun x ⟨hx1, hx2⟩ ↦ ⟨ne_of_gt hx2, interior_subset hx1⟩)
    have hint_pos : 0 < ∫ x in Icc a b, continuousEL L u x (δu x) :=
      (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnonneg)
        hf_cont.continuousOn.integrableOn_Icc).2 hsupp_pos
    linarith
  · intro hEL δu hδu_cd hδu_tsupp
    have h1 := hasDerivAt_continuousAction hle hL hu (hδu_cd.of_le (by exact_mod_cast le_top))
      (hbdry_of_tsupp hδu_tsupp)
    have hint_zero : (∫ x in Icc a b, continuousEL L u x (δu x)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      by_cases hx : x ∈ interior (Icc a b)
      · rw [hEL x hx]; simp
      · have hδ0 : δu x = 0 := by
          by_contra hne; exact hx (hδu_tsupp (subset_tsupport δu hne))
        rw [hδ0, map_zero]
    rwa [hint_zero] at h1

end ContinuousBasic

/-! ### Part 2: Continuous Wave Equation (Example 1) -/
section ContinuousWave

/-- First-order Lagrangian density `L(u, u_t, u_x) = (1/2) (‖u_t‖^2 - ‖u_x‖^2) - V(u)`. -/
noncomputable def waveLagrangian {E : Type*} [NormedAddCommGroup E] (V : E → ℝ) :
    (Fin 2 → ℝ) × E × (Fin 2 → E) → ℝ :=
  fun p ↦ (1 / 2 : ℝ) * (‖p.2.2 0‖ ^ 2 - ‖p.2.2 1‖ ^ 2) - V p.2.1

theorem waveLagrangian_def {E : Type*} [NormedAddCommGroup E] (V : E → ℝ)
    (p : (Fin 2 → ℝ) × E × (Fin 2 → E)) :
    waveLagrangian V p = (1 / 2 : ℝ) * (‖p.2.2 0‖ ^ 2 - ‖p.2.2 1‖ ^ 2) - V p.2.1 := rfl

/-- Second-order partial derivative `u_{x_j x_k}(x)` of a field `u`. -/
noncomputable def partialDeriv₂ {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (Fin (n + 1) → ℝ) → E) (j k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : E :=
  partialDeriv (partialDeriv u j) k x

theorem partialDeriv₂_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (Fin (n + 1) → ℝ) → E) (j k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    partialDeriv₂ u j k x = partialDeriv (partialDeriv u j) k x := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma lagrangianDerivU_wave (V : E → ℝ) (x : Fin 2 → ℝ) (q : E) (v : Fin 2 → E)
    (hV : DifferentiableAt ℝ V q) :
    lagrangianDerivU (waveLagrangian V) x q v = -InnerProductSpace.toDual ℝ E (gradient V q) := by
  have h2 : HasFDerivAt (fun w : E ↦ waveLagrangian V (x, w, v)) (-fderiv ℝ V q) q :=
    (hV.hasFDerivAt.neg.const_add ((1 / 2 : ℝ) * (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [waveLagrangian, sub_eq_add_neg])
  rw [lagrangianDerivU, h2.fderiv, toDual_gradient]

private lemma lagrangianDerivV_wave_zero (V : E → ℝ) (x : Fin 2 → ℝ) (q : E) (v : Fin 2 → E) :
    lagrangianDerivV (waveLagrangian V) 0 x q v = InnerProductSpace.toDual ℝ E (v 0) := by
  have h2 := (((hasStrictFDerivAt_norm_sq (v 0)).hasFDerivAt.const_mul (1 / 2 : ℝ)).sub_const
    ((1 / 2 : ℝ) * ‖v 1‖ ^ 2 + V q)).congr_of_eventuallyEq (Eventually.of_forall fun w : E ↦ by
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      change waveLagrangian V (x, q, Function.update v 0 w) = _
      simp only [waveLagrangian, Function.update_self, Function.update_of_ne h01]; ring)
  rw [lagrangianDerivV, h2.fderiv]; ext w; simp [InnerProductSpace.toDual_apply_apply]

private lemma lagrangianDerivV_wave_one (V : E → ℝ) (x : Fin 2 → ℝ) (q : E) (v : Fin 2 → E) :
    lagrangianDerivV (waveLagrangian V) 1 x q v = -InnerProductSpace.toDual ℝ E (v 1) := by
  have h2 := (((hasStrictFDerivAt_norm_sq (v 1)).hasFDerivAt.const_mul
    (1 / 2 : ℝ)).neg.const_add ((1 / 2 : ℝ) * ‖v 0‖ ^ 2 - V q)).congr_of_eventuallyEq
    (Eventually.of_forall fun w : E ↦ by
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      change waveLagrangian V (x, q, Function.update v 1 w) =
        ((1 / 2 : ℝ) * ‖v 0‖ ^ 2 - V q) + -((1 / 2 : ℝ) * ‖w‖ ^ 2)
      simp only [waveLagrangian, Function.update_self, Function.update_of_ne h01]; ring)
  rw [lagrangianDerivV, h2.fderiv]; ext w; simp [InnerProductSpace.toDual_apply_apply]

/-- For `waveLagrangian V`, `continuousEL` evaluates to `-toDual (u_{tt} - u_{xx} + ∇V(u))`. -/
theorem continuousEL_waveLagrangian (V : E → ℝ) {u : (Fin 2 → ℝ) → E} {x : Fin 2 → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hV : DifferentiableAt ℝ V (u x)) :
    continuousEL (waveLagrangian V) u x =
      -InnerProductSpace.toDual ℝ E
        (partialDeriv₂ u 0 0 x - partialDeriv₂ u 1 1 x + gradient V (u x)) := by
  let Ldual : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toLinearIsometry.toContinuousLinearMap
  have hdu : ∀ j : Fin 2, DifferentiableAt ℝ (partialDeriv u j) x := fun j ↦ by
    have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (by norm_num) : ContDiffAt ℝ 1 _ x).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ E (Pi.single j (1 : ℝ))).hasFDerivAt.comp x
      hfd.hasFDerivAt).differentiableAt
  have h0 : fderiv ℝ (fun y ↦ lagrangianDerivV (waveLagrangian V) 0 y (u y)
      (fun k ↦ partialDeriv u k y)) x (Pi.single 0 1) =
      InnerProductSpace.toDual ℝ E (partialDeriv₂ u 0 0 x) := by
    have hc := (Ldual.hasFDerivAt.comp x (hdu 0).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦
        lagrangianDerivV_wave_zero V y (u y) (fun k ↦ partialDeriv u k y))
    rw [hc.fderiv]; rfl
  have h1 : fderiv ℝ (fun y ↦ lagrangianDerivV (waveLagrangian V) 1 y (u y)
      (fun k ↦ partialDeriv u k y)) x (Pi.single 1 1) =
      -InnerProductSpace.toDual ℝ E (partialDeriv₂ u 1 1 x) := by
    have hc := ((Ldual.hasFDerivAt.comp x (hdu 1).hasFDerivAt).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦
        lagrangianDerivV_wave_one V y (u y) (fun k ↦ partialDeriv u k y))
    rw [hc.fderiv]; rfl
  rw [continuousEL, lagrangianDerivU_wave V x (u x) _ hV, Fin.sum_univ_two, h0, h1]
  simp only [map_add, map_sub]; abel

/-- Equivalence between `continuousEL (waveLagrangian V) u x = 0` and the nonlinear wave PDE
`u_{tt} - u_{xx} + ∇V(u) = 0`. -/
theorem continuousEL_waveLagrangian_eq_zero_iff (V : E → ℝ) {u : (Fin 2 → ℝ) → E} {x : Fin 2 → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hV : DifferentiableAt ℝ V (u x)) :
    continuousEL (waveLagrangian V) u x = 0 ↔
      partialDeriv₂ u 0 0 x - partialDeriv₂ u 1 1 x + gradient V (u x) = 0 := by
  rw [continuousEL_waveLagrangian V hu hV, neg_eq_zero,
    (InnerProductSpace.toDual ℝ E).map_eq_zero_iff]

end ContinuousWave

/-! ### Part 3: Continuous Total-Divergence Gauge Freedom (Remark 1) -/
section ContinuousGauge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Total-divergence Lagrangian density associated to a flux
`F : (Fin (n + 1) → ℝ) × E → (Fin (n + 1) → ℝ)`. -/
noncomputable def totalDivLagrangian (F : (Fin (n + 1) → ℝ) × E → (Fin (n + 1) → ℝ)) :
    (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ :=
  fun p ↦ ∑ j : Fin (n + 1),
    (fderiv ℝ (fun y ↦ F (y, p.2.1) j) p.1 (Pi.single j 1) +
      fderiv ℝ (fun w ↦ F (p.1, w) j) p.2.1 (p.2.2 j))

theorem totalDivLagrangian_def (F : (Fin (n + 1) → ℝ) × E → (Fin (n + 1) → ℝ))
    (p : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E)) :
    totalDivLagrangian F p = ∑ j : Fin (n + 1),
      (fderiv ℝ (fun y ↦ F (y, p.2.1) j) p.1 (Pi.single j 1) +
        fderiv ℝ (fun w ↦ F (p.1, w) j) p.2.1 (p.2.2 j)) := rfl

private lemma fderiv_prod_fst_apply {F : (Fin (n + 1) → ℝ) × E → ℝ}
    {x : Fin (n + 1) → ℝ} {q : E} (hF : DifferentiableAt ℝ F (x, q)) (dx : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun y ↦ F (y, q)) x dx = fderiv ℝ F (x, q) (dx, 0) := by
  have h : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ F (y, q))
      ((fderiv ℝ F (x, q)).comp (ContinuousLinearMap.inl ℝ (Fin (n + 1) → ℝ) E)) x :=
    hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x q)
  rw [h.fderiv]; rfl

private lemma fderiv_prod_snd_apply {F : (Fin (n + 1) → ℝ) × E → ℝ}
    {x : Fin (n + 1) → ℝ} {q : E} (hF : DifferentiableAt ℝ F (x, q)) (dq : E) :
    fderiv ℝ (fun w ↦ F (x, w)) q dq = fderiv ℝ F (x, q) (0, dq) := by
  have h : HasFDerivAt (fun w : E ↦ F (x, w))
      ((fderiv ℝ F (x, q)).comp (ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) E)) q :=
    hF.hasFDerivAt.comp q (hasFDerivAt_prodMk_right (𝕜 := ℝ) x q)
  rw [h.fderiv]; rfl

/-- The Euler-Lagrange operator of any total-divergence Lagrangian `totalDivLagrangian F` vanishes
identically on `C^2` fields `u` when `F` is `C^2`. -/
theorem continuousEL_totalDivLagrangian_eq_zero
    {F : (Fin (n + 1) → ℝ) × E → (Fin (n + 1) → ℝ)}
    {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ}
    (hF : ContDiff ℝ 2 F) (hu : ContDiffAt ℝ 2 u x) :
    continuousEL (totalDivLagrangian F) u x = 0 := by
  have hFj_cd : ∀ j : Fin (n + 1), ContDiff ℝ 2 (fun p : (Fin (n + 1) → ℝ) × E ↦ F p j) :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j).contDiff.comp hF
  have hFj_diff : ∀ j : Fin (n + 1), Differentiable ℝ (fun p : (Fin (n + 1) → ℝ) × E ↦ F p j) :=
    fun j ↦ (hFj_cd j).differentiable (by norm_num)
  have hFj_fderiv_diff : ∀ j : Fin (n + 1),
      Differentiable ℝ (fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × E ↦ F p j)) :=
    fun j ↦ ((hFj_cd j).fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero
  have hDV : ∀ j y q v, lagrangianDerivV (totalDivLagrangian F) j y q v =
      fderiv ℝ (fun w ↦ F (y, w) j) q := fun j y q v ↦ by
    have hsum : HasFDerivAt (fun w : E ↦ totalDivLagrangian F (y, q, Function.update v j w))
        (∑ k : Fin (n + 1), if k = j then fderiv ℝ (fun z ↦ F (y, z) j) q else 0) (v j) := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte, Function.update_self]
        exact (fderiv ℝ (fun z ↦ F (y, z) k) q).hasFDerivAt.const_add
          (fderiv ℝ (fun z ↦ F (z, q) k) y (Pi.single k 1))
      · simp only [hkj, ↓reduceIte, Function.update_of_ne hkj]
        exact hasFDerivAt_const (𝕜 := ℝ) _ (v j)
    rw [lagrangianDerivV, hsum.fderiv, Finset.sum_ite_eq' Finset.univ j]; simp
  have hDU : ∀ w : E,
      lagrangianDerivU (totalDivLagrangian F) x (u x) (fun k ↦ partialDeriv u k x) w =
        ∑ j : Fin (n + 1),
          (fderiv ℝ (fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × E ↦ F p j)) (x, u x) (0, w)
              (Pi.single j 1, 0) +
            fderiv ℝ (fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × E ↦ F p j)) (x, u x) (0, w)
              (0, partialDeriv u j x)) := fun w ↦ by
    have hsum : HasFDerivAt (fun q : E ↦ totalDivLagrangian F (x, q, fun k ↦ partialDeriv u k x))
        (∑ j : Fin (n + 1),
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ), (0 : E))).comp
            ((fderiv ℝ (fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × E ↦ F p j)) (x, u x)).comp
              (ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) E)) +
           (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin (n + 1) → ℝ), partialDeriv u j x)).comp
            ((fderiv ℝ (fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × E ↦ F p j)) (x, u x)).comp
              (ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) E)))) (u x) := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hfd := (hFj_fderiv_diff j (x, u x)).hasFDerivAt.comp (u x)
        (hasFDerivAt_prodMk_right x (u x))
      refine (((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ), (0 : E))).hasFDerivAt.comp
        (u x) hfd).add ((ContinuousLinearMap.apply ℝ ℝ
          ((0 : Fin (n + 1) → ℝ), partialDeriv u j x)).hasFDerivAt.comp (u x) hfd))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
      change fderiv ℝ (fun z ↦ F (z, q) j) x (Pi.single j 1) +
        fderiv ℝ (fun z ↦ F (x, z) j) q (partialDeriv u j x) = _
      rw [fderiv_prod_fst_apply (hFj_diff j (x, q)), fderiv_prod_snd_apply (hFj_diff j (x, q))]
      rfl
    rw [lagrangianDerivU, hsum.fderiv]; simp
  have hu_diff : DifferentiableAt ℝ u x := hu.differentiableAt two_ne_zero
  have hdivV : ∀ j : Fin (n + 1), ∀ w : E,
      fderiv ℝ (fun y ↦ lagrangianDerivV (totalDivLagrangian F) j y (u y)
          (fun k ↦ partialDeriv u k y)) x (Pi.single j 1) w =
        fderiv ℝ (fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × E ↦ F p j)) (x, u x)
          (Pi.single j 1, partialDeriv u j x) (0, w) := fun j w ↦ by
    have hcomp := (hFj_fderiv_diff j (x, u x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk hu_diff.hasFDerivAt)
    have hpost := (((ContinuousLinearMap.compL ℝ E ((Fin (n + 1) → ℝ) × E) ℝ).flip
      (ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) E)).hasFDerivAt.comp x
      hcomp).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        change lagrangianDerivV (totalDivLagrangian F) j y (u y) (fun k ↦ partialDeriv u k y) = _
        rw [hDV j]; ext z; exact fderiv_prod_snd_apply (hFj_diff j (y, u y)) z)
    rw [hpost.fderiv]; rfl
  ext w
  simp only [continuousEL, sub_apply, FunLike.coe_sum, Finset.sum_apply, zero_apply, hDU w]
  rw [sub_eq_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hdivV j w]
  have hsymm := (hFj_cd j).contDiffAt.isSymmSndFDerivAt (x := (x, u x)) (by simp)
  rw [hsymm (0, w) (Pi.single j 1, 0), hsymm (0, w) (0, partialDeriv u j x)]
  have hadd : (Pi.single j (1 : ℝ), partialDeriv u j x) =
      (Pi.single j (1 : ℝ), (0 : E)) + ((0 : Fin (n + 1) → ℝ), partialDeriv u j x) := by
    ext <;> simp
  rw [hadd, map_add, add_apply]

private lemma fderiv_smul_sub_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L L' : G → ℝ} {g : E → G} {q : E} (s : ℝ)
    (hL : Differentiable ℝ L) (hL' : Differentiable ℝ L') (hg : DifferentiableAt ℝ g q) :
    fderiv ℝ (fun w ↦ s * L (g w) - L' (g w)) q =
      s • fderiv ℝ (fun w ↦ L (g w)) q - fderiv ℝ (fun w ↦ L' (g w)) q := by
  have h1 : DifferentiableAt ℝ (fun w ↦ L (g w)) q := (hL (g q)).comp q hg
  have h2 : DifferentiableAt ℝ (fun w ↦ L' (g w)) q := (hL' (g q)).comp q hg
  exact (((h1.hasFDerivAt.const_mul s).sub h2.hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).fderiv

private lemma continuousEL_smul_sub
    {L L' : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ}
    {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ} (s : ℝ)
    (hL : ContDiff ℝ 2 L) (hL' : ContDiff ℝ 2 L') (hu : ContDiffAt ℝ 2 u x) :
    continuousEL (fun p ↦ s * L p - L' p) u x =
      s • continuousEL L u x - continuousEL L' u x := by
  have hL1 := hL.differentiable (by norm_num)
  have hL'1 := hL'.differentiable (by norm_num)
  have hDU : lagrangianDerivU (fun p ↦ s * L p - L' p) x (u x) (fun k ↦ partialDeriv u k x) =
      s • lagrangianDerivU L x (u x) (fun k ↦ partialDeriv u k x) -
        lagrangianDerivU L' x (u x) (fun k ↦ partialDeriv u k x) :=
    fderiv_smul_sub_comp s hL1 hL'1
      (((hasFDerivAt_prodMk_right x (u x, fun k ↦ partialDeriv u k x)).comp (u x)
        (hasFDerivAt_prodMk_left (u x) _)).differentiableAt)
  have hDV : ∀ j y q v, lagrangianDerivV (fun p ↦ s * L p - L' p) j y q v =
      s • lagrangianDerivV L j y q v - lagrangianDerivV L' j y q v := fun j y q v ↦
    fderiv_smul_sub_comp s hL1 hL'1
      (((hasFDerivAt_prodMk_right y (q, Function.update v j (v j))).comp (v j)
        ((hasFDerivAt_prodMk_right q (Function.update v j (v j))).comp (v j)
          (fderiv_update_single_eq v j))).differentiableAt)
  have hjet : ContDiffAt ℝ 1 (fieldJet u) x :=
    contDiffAt_id.prodMk ((hu.of_le (by norm_num)).prodMk (contDiffAt_pi.2 fun j ↦
      (ContinuousLinearMap.apply ℝ E (Pi.single j (1 : ℝ))).contDiff.contDiffAt.comp x
        (hu.fderiv_right (by norm_num))))
  have hdiv : ∀ j : Fin (n + 1),
      fderiv ℝ (fun y ↦ lagrangianDerivV (fun p ↦ s * L p - L' p) j y (u y)
          (fun k ↦ partialDeriv u k y)) x (Pi.single j 1) =
        s • fderiv ℝ (fun y ↦ lagrangianDerivV L j y (u y)
            (fun k ↦ partialDeriv u k y)) x (Pi.single j 1) -
          fderiv ℝ (fun y ↦ lagrangianDerivV L' j y (u y)
            (fun k ↦ partialDeriv u k y)) x (Pi.single j 1) := fun j ↦ by
    have hd1 : DifferentiableAt ℝ (fun y ↦ lagrangianDerivV L j y (u y)
        (fun k ↦ partialDeriv u k y)) x :=
      ((contDiff_lagrangianDerivV hL j).contDiffAt.comp x hjet).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun y ↦ lagrangianDerivV L' j y (u y)
        (fun k ↦ partialDeriv u k y)) x :=
      ((contDiff_lagrangianDerivV hL' j).contDiffAt.comp x hjet).differentiableAt one_ne_zero
    have hsub := ((hd1.hasFDerivAt.const_smul s).sub hd2.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ hDV j y (u y) (fun k ↦ partialDeriv u k y))
    rw [hsub.fderiv]; simp
  simp only [continuousEL, hDU, hdiv, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]; abel

/-- If `s ≠ 0` and `s * L - L' = totalDivLagrangian F` for a `C^2` flux `F`, then `L` and `L'`
determine equivalent continuous Euler-Lagrange equations. -/
theorem continuousEL_eq_zero_iff_of_totalDiv
    {L L' : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ}
    {F : (Fin (n + 1) → ℝ) × E → (Fin (n + 1) → ℝ)}
    {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ} {s : ℝ} (hs : s ≠ 0)
    (hL : ContDiff ℝ 2 L) (hL' : ContDiff ℝ 2 L') (hF : ContDiff ℝ 2 F)
    (hu : ContDiffAt ℝ 2 u x) (hgauge : ∀ p, s * L p - L' p = totalDivLagrangian F p) :
    continuousEL L u x = 0 ↔ continuousEL L' u x = 0 := by
  have h0 : s • continuousEL L u x - continuousEL L' u x = 0 := by
    rw [← continuousEL_smul_sub s hL hL' hu, show (fun p ↦ s * L p - L' p) = totalDivLagrangian F
      from funext hgauge]
    exact continuousEL_totalDivLagrangian_eq_zero hF hu
  rw [(sub_eq_zero.1 h0).symm, smul_eq_zero]; simp [hs]

end ContinuousGauge

/-! ### Part 4: Discrete Variational Principle & Erratum #1 Counterexample -/
section DiscreteActionDefs

/-- Full discrete action functional on a `(N + 1) × M` periodic space-time mesh:
`S_d(L_d, dt, dx, u) = dt * dx * ∑_{i=0}^{N-1} ∑_{j ∈ ZMod M} L_d(u_j^i, u_j^{i+1}, u_{j+1}^i)`. -/
def discreteAction {E : Type*} {N M : ℕ} [NeZero M] (L_d : E × E × E → ℝ) (dt dx : ℝ)
    (u : Fin (N + 1) → ZMod M → E) : ℝ :=
  dt * dx * ∑ i : Fin N, ∑ j : ZMod M, L_d (u i.castSucc j, u i.succ j, u i.castSucc (j + 1))

theorem discreteAction_def {E : Type*} {N M : ℕ} [NeZero M] (L_d : E × E × E → ℝ) (dt dx : ℝ)
    (u : Fin (N + 1) → ZMod M → E) :
    discreteAction L_d dt dx u = dt * dx * ∑ i : Fin N, ∑ j : ZMod M,
      L_d (u i.castSucc j, u i.succ j, u i.castSucc (j + 1)) := rfl

/-- Truncated discrete action functional with lower summation index `i = 1`:
`dt * dx * ∑_{i=1}^{N-1} ∑_{j ∈ ZMod M} L_d(u_j^i, u_j^{i+1}, u_{j+1}^i)`. -/
def discreteActionLiteral {E : Type*} {N M : ℕ} [NeZero M] (L_d : E × E × E → ℝ) (dt dx : ℝ)
    (u : Fin (N + 1) → ZMod M → E) : ℝ :=
  dt * dx * ∑ i : Fin (N - 1), ∑ j : ZMod M,
    L_d (u ⟨i.1 + 1, by omega⟩ j, u ⟨i.1 + 2, by omega⟩ j, u ⟨i.1 + 1, by omega⟩ (j + 1))

theorem discreteActionLiteral_def {E : Type*} {N M : ℕ} [NeZero M] (L_d : E × E × E → ℝ)
    (dt dx : ℝ) (u : Fin (N + 1) → ZMod M → E) :
    discreteActionLiteral L_d dt dx u = dt * dx * ∑ i : Fin (N - 1), ∑ j : ZMod M,
      L_d (u ⟨i.1 + 1, by omega⟩ j, u ⟨i.1 + 2, by omega⟩ j,
        u ⟨i.1 + 1, by omega⟩ (j + 1)) := rfl

end DiscreteActionDefs
section DiscreteBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial derivative of `L_d : E × E × E → ℝ` with respect to its first slot `u_j^i`. -/
noncomputable def discreteDeriv₁ (L_d : E × E × E → ℝ) (a b c : E) : StrongDual ℝ E :=
  fderiv ℝ (fun w ↦ L_d (w, b, c)) a

theorem discreteDeriv₁_def (L_d : E × E × E → ℝ) (a b c : E) :
    discreteDeriv₁ L_d a b c = fderiv ℝ (fun w ↦ L_d (w, b, c)) a := rfl

/-- Partial derivative of `L_d : E × E × E → ℝ` with respect to its second slot `u_j^{i+1}`. -/
noncomputable def discreteDeriv₂ (L_d : E × E × E → ℝ) (a b c : E) : StrongDual ℝ E :=
  fderiv ℝ (fun w ↦ L_d (a, w, c)) b

theorem discreteDeriv₂_def (L_d : E × E × E → ℝ) (a b c : E) :
    discreteDeriv₂ L_d a b c = fderiv ℝ (fun w ↦ L_d (a, w, c)) b := rfl

/-- Partial derivative of `L_d : E × E × E → ℝ` with respect to its third slot `u_{j+1}^i`. -/
noncomputable def discreteDeriv₃ (L_d : E × E × E → ℝ) (a b c : E) : StrongDual ℝ E :=
  fderiv ℝ (fun w ↦ L_d (a, b, w)) c

theorem discreteDeriv₃_def (L_d : E × E × E → ℝ) (a b c : E) :
    discreteDeriv₃ L_d a b c = fderiv ℝ (fun w ↦ L_d (a, b, w)) c := rfl

/-- Point-stencil discrete Euler-Lagrange operator on the 7 stencil values. -/
noncomputable def discreteELStencil (L_d : E × E × E → ℝ)
    (u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : E) : StrongDual ℝ E :=
  discreteDeriv₁ L_d u_ij u_ip1_j u_i_jp1 + discreteDeriv₂ L_d u_im1_j u_ij u_im1_jp1 +
    discreteDeriv₃ L_d u_i_jm1 u_ip1_jm1 u_ij

theorem discreteELStencil_def (L_d : E × E × E → ℝ)
    (u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : E) :
    discreteELStencil L_d u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 =
      discreteDeriv₁ L_d u_ij u_ip1_j u_i_jp1 + discreteDeriv₂ L_d u_im1_j u_ij u_im1_jp1 +
        discreteDeriv₃ L_d u_i_jm1 u_ip1_jm1 u_ij := rfl

/-- Discrete Euler-Lagrange operator `DEL(L_d)_j^i(u)` at an interior time slice `i`
(`0 < i.1` and `i.1 < N`) and spatial index `j : ZMod M`. -/
noncomputable def discreteEL {N M : ℕ} (L_d : E × E × E → ℝ)
    (u : Fin (N + 1) → ZMod M → E) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N)
    (j : ZMod M) : StrongDual ℝ E :=
  discreteELStencil L_d (u i j) (u ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩ j) (u i (j + 1))
    (u ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi0 Nat.zero_lt_one) i.2⟩ j)
    (u ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi0 Nat.zero_lt_one) i.2⟩ (j + 1))
    (u i (j - 1)) (u ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩ (j - 1))

theorem discreteEL_def {N M : ℕ} (L_d : E × E × E → ℝ)
    (u : Fin (N + 1) → ZMod M → E) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N)
    (j : ZMod M) :
    discreteEL L_d u i hi0 hiN j =
      discreteDeriv₁ L_d (u i j) (u ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩ j) (u i (j + 1)) +
      discreteDeriv₂ L_d
        (u ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi0 Nat.zero_lt_one) i.2⟩ j) (u i j)
        (u ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi0 Nat.zero_lt_one) i.2⟩ (j + 1)) +
      discreteDeriv₃ L_d (u i (j - 1))
        (u ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩ (j - 1)) (u i j) := rfl

/-- Stationarity of `u` for `discreteAction L_d dt dx` with respect to interior variations
vanishing at `i = 0` and `i = N`. -/
def IsStationaryDiscreteAction {N M : ℕ} [NeZero M] (L_d : E × E × E → ℝ) (dt dx : ℝ)
    (u : Fin (N + 1) → ZMod M → E) : Prop :=
  ∀ δu : Fin (N + 1) → ZMod M → E,
    (∀ j, δu 0 j = 0) → (∀ j, δu (Fin.last N) j = 0) →
      HasDerivAt (fun ε : ℝ ↦ discreteAction L_d dt dx (fun i j ↦ u i j + ε • δu i j)) 0 0

@[simp, grind =]
theorem isStationaryDiscreteAction_iff {N M : ℕ} [NeZero M] (L_d : E × E × E → ℝ) (dt dx : ℝ)
    (u : Fin (N + 1) → ZMod M → E) :
    IsStationaryDiscreteAction L_d dt dx u ↔
      ∀ δu : Fin (N + 1) → ZMod M → E,
        (∀ j, δu 0 j = 0) → (∀ j, δu (Fin.last N) j = 0) →
          HasDerivAt (fun ε : ℝ ↦
            discreteAction L_d dt dx (fun i j ↦ u i j + ε • δu i j)) 0 0 := Iff.rfl

private lemma hasDerivAt_L_d_triple {L_d : E × E × E → ℝ} {a b c da db dc : E}
    (hLd : DifferentiableAt ℝ L_d (a, b, c)) :
    HasDerivAt (fun ε : ℝ ↦ L_d (a + ε • da, b + ε • db, c + ε • dc))
      (discreteDeriv₁ L_d a b c da + discreteDeriv₂ L_d a b c db +
        discreteDeriv₃ L_d a b c dc) 0 := by
  have hLd' : HasFDerivAt L_d (fderiv ℝ L_d (a, b, c))
      (a + (0 : ℝ) • da, b + (0 : ℝ) • db, c + (0 : ℝ) • dc) := by
    simpa only [zero_smul, add_zero] using hLd.hasFDerivAt
  have hcomp : HasDerivAt (fun ε : ℝ ↦ L_d (a + ε • da, b + ε • db, c + ε • dc))
      (fderiv ℝ L_d (a, b, c) (da, db, dc)) 0 :=
    hLd'.comp_hasDerivAt 0 ((hasDerivAt_affine a da 0).prodMk
      ((hasDerivAt_affine b db 0).prodMk (hasDerivAt_affine c dc 0)))
  have hD1 : discreteDeriv₁ L_d a b c da = fderiv ℝ L_d (a, b, c) (da, 0, 0) := by
    have h : HasFDerivAt (fun w : E ↦ L_d (w, b, c))
        ((fderiv ℝ L_d (a, b, c)).comp (ContinuousLinearMap.inl ℝ E (E × E))) a :=
      hLd.hasFDerivAt.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a (b, c))
    rw [discreteDeriv₁, h.fderiv]; rfl
  have hD2 : discreteDeriv₂ L_d a b c db = fderiv ℝ L_d (a, b, c) (0, db, 0) := by
    have h : HasFDerivAt (fun w : E ↦ L_d (a, w, c))
        ((fderiv ℝ L_d (a, b, c)).comp
          ((ContinuousLinearMap.inr ℝ E (E × E)).comp (ContinuousLinearMap.inl ℝ E E))) b :=
      hLd.hasFDerivAt.comp b ((hasFDerivAt_prodMk_right (𝕜 := ℝ) a (b, c)).comp b
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) b c))
    rw [discreteDeriv₂, h.fderiv]; rfl
  have hD3 : discreteDeriv₃ L_d a b c dc = fderiv ℝ L_d (a, b, c) (0, 0, dc) := by
    have h : HasFDerivAt (fun w : E ↦ L_d (a, b, w))
        ((fderiv ℝ L_d (a, b, c)).comp
          ((ContinuousLinearMap.inr ℝ E (E × E)).comp (ContinuousLinearMap.inr ℝ E E))) c :=
      hLd.hasFDerivAt.comp c ((hasFDerivAt_prodMk_right (𝕜 := ℝ) a (b, c)).comp c
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) b c))
    rw [discreteDeriv₃, h.fderiv]; rfl
  have hsum : fderiv ℝ L_d (a, b, c) (da, db, dc) =
      discreteDeriv₁ L_d a b c da + discreteDeriv₂ L_d a b c db +
        discreteDeriv₃ L_d a b c dc := by
    rw [hD1, hD2, hD3, ← map_add, ← map_add]; congr 1; ext <;> simp
  rwa [hsum] at hcomp

/-- **Discrete First Variation Formula**: for any differentiable discrete Lagrangian `L_d` and
any interior variation `δu` vanishing at `i = 0` and `i = N`, the directional derivative of
`discreteAction` equals `dt * dx` times the sum of `discreteEL` paired with `δu` over all interior
mesh points. -/
theorem hasDerivAt_discreteAction {N M : ℕ} [NeZero M] {L_d : E × E × E → ℝ} (dt dx : ℝ)
    {u δu : Fin (N + 1) → ZMod M → E} (hLd : Differentiable ℝ L_d)
    (h0 : ∀ j, δu 0 j = 0) (hN : ∀ j, δu (Fin.last N) j = 0) :
    HasDerivAt (fun ε : ℝ ↦ discreteAction L_d dt dx (fun i j ↦ u i j + ε • δu i j))
      (dt * dx * ∑ i : Fin (N - 1), ∑ j : ZMod M,
        discreteEL L_d u ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i.2)⟩
          (Nat.succ_pos i.1) (Nat.add_lt_of_lt_sub i.2) j
          (δu ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i.2)⟩ j)) 0 := by
  have hraw : HasDerivAt (fun ε : ℝ ↦ discreteAction L_d dt dx (fun i j ↦ u i j + ε • δu i j))
      (dt * dx * ∑ i : Fin N, ∑ j : ZMod M,
        (discreteDeriv₁ L_d (u i.castSucc j) (u i.succ j) (u i.castSucc (j + 1)) (δu i.castSucc j) +
          discreteDeriv₂ L_d (u i.castSucc j) (u i.succ j) (u i.castSucc (j + 1)) (δu i.succ j) +
          discreteDeriv₃ L_d (u i.castSucc j) (u i.succ j) (u i.castSucc (j + 1))
            (δu i.castSucc (j + 1)))) 0 :=
    (HasDerivAt.fun_sum fun _ _ ↦ HasDerivAt.fun_sum fun _ _ ↦
      hasDerivAt_L_d_triple (hLd _)).const_mul (dt * dx)
  convert hraw using 2
  cases N with
  | zero => simp
  | succ N' =>
    change (∑ i : Fin N', ∑ j : ZMod M,
        discreteEL L_d u ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.2)⟩
          (Nat.succ_pos i.1) (Nat.succ_lt_succ i.2) j
          (δu ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.2)⟩ j)) = _
    simp only [Finset.sum_add_distrib]
    have hS1 : (∑ i : Fin (N' + 1), ∑ j : ZMod M,
        discreteDeriv₁ L_d (u i.castSucc j) (u i.succ j) (u i.castSucc (j + 1))
          (δu i.castSucc j)) = ∑ i : Fin N', ∑ j : ZMod M,
        discreteDeriv₁ L_d (u ⟨i.1 + 1, by omega⟩ j) (u ⟨i.1 + 1 + 1, by omega⟩ j)
          (u ⟨i.1 + 1, by omega⟩ (j + 1)) (δu ⟨i.1 + 1, by omega⟩ j) := by
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ by
        rw [show (0 : Fin (N' + 1)).castSucc = 0 from rfl, h0 j, map_zero], zero_add]; rfl
    have hS2 : (∑ i : Fin (N' + 1), ∑ j : ZMod M,
        discreteDeriv₂ L_d (u i.castSucc j) (u i.succ j) (u i.castSucc (j + 1))
          (δu i.succ j)) = ∑ i : Fin N', ∑ j : ZMod M,
        discreteDeriv₂ L_d (u ⟨i.1, by omega⟩ j) (u ⟨i.1 + 1, by omega⟩ j)
          (u ⟨i.1, by omega⟩ (j + 1)) (δu ⟨i.1 + 1, by omega⟩ j) := by
      rw [Fin.sum_univ_castSucc]
      have hz : (∑ j : ZMod M, discreteDeriv₂ L_d (u (Fin.last N').castSucc j)
          (u (Fin.last N').succ j) (u (Fin.last N').castSucc (j + 1))
          (δu (Fin.last N').succ j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [show (Fin.last N').succ = Fin.last (N' + 1) from rfl, hN j, map_zero]
      rw [hz, add_zero]; rfl
    have hS3 : (∑ i : Fin (N' + 1), ∑ j : ZMod M,
        discreteDeriv₃ L_d (u i.castSucc j) (u i.succ j) (u i.castSucc (j + 1))
          (δu i.castSucc (j + 1))) = ∑ i : Fin N', ∑ j : ZMod M,
        discreteDeriv₃ L_d (u ⟨i.1 + 1, by omega⟩ (j - 1)) (u ⟨i.1 + 1 + 1, by omega⟩ (j - 1))
          (u ⟨i.1 + 1, by omega⟩ j) (δu ⟨i.1 + 1, by omega⟩ j) := by
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ by
        rw [show (0 : Fin (N' + 1)).castSucc = 0 from rfl, h0 (j + 1), map_zero], zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _
        fun j ↦ ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]; rfl
    rw [hS1, hS2, hS3]
    simp only [discreteEL, discreteELStencil, Nat.add_sub_cancel, add_apply, Finset.sum_add_distrib]

/-- **Discrete Hamilton's Principle**: for nonzero mesh widths `dt ≠ 0`, `dx ≠ 0` and a
differentiable discrete Lagrangian `L_d`, a configuration `u` is stationary for `discreteAction`
with respect to all interior variations iff `discreteEL L_d u i hi0 hiN j = 0` at every interior
mesh point `(i, j)`. -/
theorem isStationary_discreteAction_iff_discreteEL {N M : ℕ} [NeZero M]
    {L_d : E × E × E → ℝ} {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    {u : Fin (N + 1) → ZMod M → E} (hLd : Differentiable ℝ L_d) :
    IsStationaryDiscreteAction L_d dt dx u ↔
      ∀ (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N) (j : ZMod M),
        discreteEL L_d u i hi0 hiN j = 0 := by
  constructor
  · intro hstat i hi0 hiN j
    ext v; classical
    let δu : Fin (N + 1) → ZMod M → E := fun i' j' ↦ if i' = i ∧ j' = j then v else 0
    have h0 : ∀ j', δu 0 j' = 0 := fun j' ↦ by
      have hne : (0 : Fin (N + 1)) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
      simp [δu, hne]
    have hN : ∀ j', δu (Fin.last N) j' = 0 := fun j' ↦ by
      have hne : Fin.last N ≠ i := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
      simp [δu, hne]
    have heq := (hasDerivAt_discreteAction dt dx hLd h0 hN).unique (hstat δu h0 hN)
    have hsum_single : (∑ i' : Fin (N - 1), ∑ j' : ZMod M,
        discreteEL L_d u ⟨i'.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i'.2)⟩
          (Nat.succ_pos i'.1) (Nat.add_lt_of_lt_sub i'.2) j'
          (δu ⟨i'.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i'.2)⟩ j')) =
        discreteEL L_d u i hi0 hiN j v := by
      let i0 : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single j]
        · have hi0_eq : (⟨i0.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i0.2)⟩ :
              Fin (N + 1)) = i := by ext; simp only [i0]; omega
          simp only [δu, hi0_eq, and_self, ↓reduceIte]
        · intro j' _ hj'; simp [δu, hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have hne : (⟨i'.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i'.2)⟩ :
            Fin (N + 1)) ≠ i := by
          intro h; apply hi'; ext; have := congrArg Fin.val h; simp only [i0] at this ⊢; omega
        simp [δu, hne]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hsum_single] at heq
    exact (mul_eq_zero.1 heq).resolve_left (mul_ne_zero hdt hdx)
  · intro hEL δu h0 hN
    have hd := hasDerivAt_discreteAction (u := u) dt dx hLd h0 hN
    have hz : ∀ i : Fin (N - 1), ∀ j : ZMod M,
        discreteEL L_d u ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i.2)⟩
          (Nat.succ_pos i.1) (Nat.add_lt_of_lt_sub i.2) j
          (δu ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i.2)⟩ j) = 0 :=
      fun i j ↦ by rw [hEL]; simp
    simpa [hz] using hd

end DiscreteBasic

/-! ### Part 5: Discrete Wave Equation (Example 2) & Errata #1, #2 Counterexamples -/
section DiscreteWaveDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Repaired discrete wave Lagrangian density
`L_d(a, b, c) = (1/2) ‖(b - a) / dt‖^2 - (1/2) ‖(c - a) / dx‖^2 - V(a)`. -/
noncomputable def waveDiscreteLagrangian (dt dx : ℝ) (V : E → ℝ) : E × E × E → ℝ :=
  fun p ↦ (1 / 2 : ℝ) * ‖dt⁻¹ • (p.2.1 - p.1)‖ ^ 2 -
    (1 / 2 : ℝ) * ‖dx⁻¹ • (p.2.2 - p.1)‖ ^ 2 - V p.1

theorem waveDiscreteLagrangian_def (dt dx : ℝ) (V : E → ℝ) (a b c : E) :
    waveDiscreteLagrangian dt dx V (a, b, c) =
      (1 / 2 : ℝ) * ‖dt⁻¹ • (b - a)‖ ^ 2 - (1 / 2 : ℝ) * ‖dx⁻¹ • (c - a)‖ ^ 2 - V a := rfl

/-- Discrete wave Lagrangian with squared step-width denominators `dt ^ 2` and `dx ^ 2` inside
the difference norms. -/
noncomputable def waveDiscreteLagrangianLiteral (dt dx : ℝ) (V : E → ℝ) : E × E × E → ℝ :=
  fun p ↦ (1 / 2 : ℝ) * ‖(dt ^ 2)⁻¹ • (p.2.1 - p.1)‖ ^ 2 -
    (1 / 2 : ℝ) * ‖(dx ^ 2)⁻¹ • (p.2.2 - p.1)‖ ^ 2 - V p.1

theorem waveDiscreteLagrangianLiteral_def (dt dx : ℝ) (V : E → ℝ) (a b c : E) :
    waveDiscreteLagrangianLiteral dt dx V (a, b, c) =
      (1 / 2 : ℝ) * ‖(dt ^ 2)⁻¹ • (b - a)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖(dx ^ 2)⁻¹ • (c - a)‖ ^ 2 - V a := rfl

private lemma differentiable_waveDiscreteLagrangian (dt dx : ℝ) {V : E → ℝ}
    (hV : Differentiable ℝ V) : Differentiable ℝ (waveDiscreteLagrangian dt dx V) := fun p ↦
  ((((differentiableAt_snd.fst.sub differentiableAt_fst).const_smul dt⁻¹).norm_sq ℝ).const_mul _
    |>.sub ((((differentiableAt_snd.snd.sub differentiableAt_fst).const_smul dx⁻¹).norm_sq
      ℝ).const_mul _)).sub ((hV p.1).comp p differentiableAt_fst)

end DiscreteWaveDefs
section DiscreteWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Discretised wave equation residual at an interior mesh point `(i, j)`. -/
noncomputable def waveDiscretisedResidual {N M : ℕ} (dt dx : ℝ) (V : E → ℝ)
    (u : Fin (N + 1) → ZMod M → E) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N)
    (j : ZMod M) : E :=
  (dt ^ 2)⁻¹ • (u ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi0 Nat.zero_lt_one) i.2⟩ j -
      (2 : ℝ) • u i j + u ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩ j) -
    (dx ^ 2)⁻¹ • (u i (j - 1) - (2 : ℝ) • u i j + u i (j + 1)) + gradient V (u i j)

theorem waveDiscretisedResidual_def {N M : ℕ} (dt dx : ℝ) (V : E → ℝ)
    (u : Fin (N + 1) → ZMod M → E) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N)
    (j : ZMod M) :
    waveDiscretisedResidual dt dx V u i hi0 hiN j =
      (dt ^ 2)⁻¹ • (u ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi0 Nat.zero_lt_one) i.2⟩ j -
          (2 : ℝ) • u i j + u ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩ j) -
        (dx ^ 2)⁻¹ • (u i (j - 1) - (2 : ℝ) • u i j + u i (j + 1)) +
        gradient V (u i j) := rfl

private lemma hasFDerivAt_half_norm_sq_smul_sub_left (c : ℝ) (a b : E) :
    HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * ‖c • (b - w)‖ ^ 2)
      (-((c ^ 2) • InnerProductSpace.toDual ℝ E (b - a))) a := by
  have h1 : HasFDerivAt (fun w : E ↦ c • (b - w)) (-(c • ContinuousLinearMap.id ℝ E)) a :=
    (((hasFDerivAt_id (𝕜 := ℝ) a).neg.const_add b).const_smul c).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [sub_eq_add_neg]) |>.congr_fderiv (by ext v; simp)
  convert h1.norm_sq.const_mul (1 / 2 : ℝ) using 1
  ext v
  simp only [neg_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    real_inner_smul_left, real_inner_smul_right, inner_neg_right, smul_eq_mul]; ring

private lemma hasFDerivAt_half_norm_sq_smul_sub_right (c : ℝ) (a b : E) :
    HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * ‖c • (w - a)‖ ^ 2)
      ((c ^ 2) • InnerProductSpace.toDual ℝ E (b - a)) b := by
  have h1 : HasFDerivAt (fun w : E ↦ c • (w - a)) (c • ContinuousLinearMap.id ℝ E) b := by
    convert ((hasFDerivAt_id (𝕜 := ℝ) b).sub_const a).const_smul c using 1; ext v; simp
  convert h1.norm_sq.const_mul (1 / 2 : ℝ) using 1
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; ring

private lemma discreteDeriv₁_wave (dt dx : ℝ) (V : E → ℝ) (a b c : E)
    (hV : DifferentiableAt ℝ V a) :
    discreteDeriv₁ (waveDiscreteLagrangian dt dx V) a b c =
      -((dt ^ 2)⁻¹ • InnerProductSpace.toDual ℝ E (b - a)) +
        (dx ^ 2)⁻¹ • InnerProductSpace.toDual ℝ E (c - a) -
        InnerProductSpace.toDual ℝ E (gradient V a) := by
  have h3 : HasFDerivAt (fun w ↦ waveDiscreteLagrangian dt dx V (w, b, c))
      (-((dt⁻¹ ^ 2) • InnerProductSpace.toDual ℝ E (b - a)) -
        -((dx⁻¹ ^ 2) • InnerProductSpace.toDual ℝ E (c - a)) - fderiv ℝ V a) a :=
    (((hasFDerivAt_half_norm_sq_smul_sub_left dt⁻¹ a b).sub
      (hasFDerivAt_half_norm_sq_smul_sub_left dx⁻¹ a c)).sub hV.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [discreteDeriv₁, h3.fderiv, toDual_gradient]; simp only [inv_pow, sub_neg_eq_add]

private lemma discreteDeriv₂_wave (dt dx : ℝ) (V : E → ℝ) (a b c : E) :
    discreteDeriv₂ (waveDiscreteLagrangian dt dx V) a b c =
      (dt ^ 2)⁻¹ • InnerProductSpace.toDual ℝ E (b - a) := by
  have h2 : HasFDerivAt (fun w ↦ waveDiscreteLagrangian dt dx V (a, w, c))
      ((dt⁻¹ ^ 2) • InnerProductSpace.toDual ℝ E (b - a)) b :=
    (((hasFDerivAt_half_norm_sq_smul_sub_right dt⁻¹ a b).sub_const
      ((1 / 2 : ℝ) * ‖dx⁻¹ • (c - a)‖ ^ 2)).sub_const (V a)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [discreteDeriv₂, h2.fderiv, inv_pow]

private lemma discreteDeriv₃_wave (dt dx : ℝ) (V : E → ℝ) (a b c : E) :
    discreteDeriv₃ (waveDiscreteLagrangian dt dx V) a b c =
      -((dx ^ 2)⁻¹ • InnerProductSpace.toDual ℝ E (c - a)) := by
  have h2 : HasFDerivAt (fun w ↦ waveDiscreteLagrangian dt dx V (a, b, w))
      (0 - (dx⁻¹ ^ 2) • InnerProductSpace.toDual ℝ E (c - a)) c :=
    (((hasFDerivAt_const (𝕜 := ℝ) ((1 / 2 : ℝ) * ‖dt⁻¹ • (b - a)‖ ^ 2) c).sub
      (hasFDerivAt_half_norm_sq_smul_sub_right dx⁻¹ a c)).sub_const (V a)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [discreteDeriv₃, h2.fderiv, inv_pow, zero_sub]

/-- For `waveDiscreteLagrangian dt dx V`, `discreteEL` equals
`-toDual (waveDiscretisedResidual dt dx V u i hi0 hiN j)`. -/
theorem discreteEL_waveDiscreteLagrangian {N M : ℕ} (dt dx : ℝ) (V : E → ℝ)
    (u : Fin (N + 1) → ZMod M → E) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N)
    (j : ZMod M) (hV : DifferentiableAt ℝ V (u i j)) :
    discreteEL (waveDiscreteLagrangian dt dx V) u i hi0 hiN j =
      -InnerProductSpace.toDual ℝ E (waveDiscretisedResidual dt dx V u i hi0 hiN j) := by
  rw [discreteEL_def, discreteDeriv₁_wave dt dx V _ _ _ hV, discreteDeriv₂_wave,
    discreteDeriv₃_wave, waveDiscretisedResidual]
  simp only [map_add, map_sub, map_smul, smul_add, smul_sub, two_smul]; abel

/-- Equivalence between `discreteEL (waveDiscreteLagrangian dt dx V) = 0` and
`waveDiscretisedResidual = 0`. -/
theorem discreteEL_waveDiscreteLagrangian_eq_zero_iff {N M : ℕ} (dt dx : ℝ) (V : E → ℝ)
    (u : Fin (N + 1) → ZMod M → E) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N)
    (j : ZMod M) (hV : DifferentiableAt ℝ V (u i j)) :
    discreteEL (waveDiscreteLagrangian dt dx V) u i hi0 hiN j = 0 ↔
      waveDiscretisedResidual dt dx V u i hi0 hiN j = 0 := by
  rw [discreteEL_waveDiscreteLagrangian dt dx V u i hi0 hiN j hV, neg_eq_zero,
    (InnerProductSpace.toDual ℝ E).map_eq_zero_iff]

private lemma gradient_half_sq (q : ℝ) : gradient (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) q = q := by
  have h : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) q q := by
    simpa using (hasDerivAt_pow 2 q).const_mul (1 / 2 : ℝ)
  have hg : HasGradientAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) q q := by
    rw [hasGradientAt_iff_hasFDerivAt]; convert h.hasFDerivAt using 1; ext; simp [mul_comm]
  exact hg.gradient

private lemma differentiable_half_sq : Differentiable ℝ (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) :=
  fun q ↦ (by simpa using (hasDerivAt_pow 2 q).const_mul (1 / 2 : ℝ) :
    HasDerivAt _ q q).differentiableAt

/-- Counterexample for the truncated lower summation index `i = 1`: for `E = ℝ`, `N = 2`,
`M = 2`, `dt = 1`, `dx = 1`, and `waveDiscreteLagrangian 1 1 (fun q ↦ (1/2) * q^2)`, there
exists `u` stationary for `discreteActionLiteral` while failing `discreteEL = 0` at `i = 1`. -/
theorem exists_critical_discreteActionLiteral_not_discreteEL :
    ∃ u : Fin 3 → ZMod 2 → ℝ,
      (∀ δu : Fin 3 → ZMod 2 → ℝ,
        (∀ j, δu 0 j = 0) → (∀ j, δu (Fin.last 2) j = 0) →
          HasDerivAt
            (fun ε : ℝ ↦ discreteActionLiteral
              (waveDiscreteLagrangian 1 1 (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2)) 1 1
              (fun i j ↦ u i j + ε • δu i j)) 0 0) ∧
      discreteEL (waveDiscreteLagrangian 1 1 (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2))
        u 1 (by decide) (by decide) 0 ≠ 0 := by
  let V : ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * q ^ 2
  let L_d := waveDiscreteLagrangian 1 1 V
  let u : Fin 3 → ZMod 2 → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  refine ⟨u, ?_, ?_⟩
  · intro δu _ _
    have hLd_diff : Differentiable ℝ L_d :=
      differentiable_waveDiscreteLagrangian 1 1 differentiable_half_sq
    have hderiv : HasDerivAt
        (fun ε : ℝ ↦ discreteActionLiteral L_d 1 1 (fun i j ↦ u i j + ε • δu i j))
        (1 * 1 * ∑ i : Fin 1, ∑ j : ZMod 2,
          (discreteDeriv₁ L_d (u ⟨i.1 + 1, by omega⟩ j) (u ⟨i.1 + 2, by omega⟩ j)
              (u ⟨i.1 + 1, by omega⟩ (j + 1)) (δu ⟨i.1 + 1, by omega⟩ j) +
            discreteDeriv₂ L_d (u ⟨i.1 + 1, by omega⟩ j) (u ⟨i.1 + 2, by omega⟩ j)
              (u ⟨i.1 + 1, by omega⟩ (j + 1)) (δu ⟨i.1 + 2, by omega⟩ j) +
            discreteDeriv₃ L_d (u ⟨i.1 + 1, by omega⟩ j) (u ⟨i.1 + 2, by omega⟩ j)
              (u ⟨i.1 + 1, by omega⟩ (j + 1)) (δu ⟨i.1 + 1, by omega⟩ (j + 1)))) 0 := by
      simp only [discreteActionLiteral]
      refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul (1 * 1)
      exact hasDerivAt_L_d_triple (hLd_diff _)
    have hzero : (1 * 1 * ∑ i : Fin 1, ∑ j : ZMod 2,
        (discreteDeriv₁ L_d (u ⟨i.1 + 1, by omega⟩ j) (u ⟨i.1 + 2, by omega⟩ j)
            (u ⟨i.1 + 1, by omega⟩ (j + 1)) (δu ⟨i.1 + 1, by omega⟩ j) +
          discreteDeriv₂ L_d (u ⟨i.1 + 1, by omega⟩ j) (u ⟨i.1 + 2, by omega⟩ j)
            (u ⟨i.1 + 1, by omega⟩ (j + 1)) (δu ⟨i.1 + 2, by omega⟩ j) +
          discreteDeriv₃ L_d (u ⟨i.1 + 1, by omega⟩ j) (u ⟨i.1 + 2, by omega⟩ j)
            (u ⟨i.1 + 1, by omega⟩ (j + 1)) (δu ⟨i.1 + 1, by omega⟩ (j + 1)))) = 0 := by
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
      have hu1 : ∀ k : ZMod 2, u ⟨i.1 + 1, by omega⟩ k = 0 := fun k ↦ by simp [u]
      have hu2 : ∀ k : ZMod 2, u ⟨i.1 + 2, by omega⟩ k = 0 := fun k ↦ by simp [u]
      simp only [hu1, hu2]
      rw [discreteDeriv₁_wave 1 1 V 0 0 0 (differentiable_half_sq 0),
        discreteDeriv₂_wave, discreteDeriv₃_wave]
      have hg0 : gradient V 0 = 0 := gradient_half_sq 0
      rw [hg0]; simp
    rwa [hzero] at hderiv
  · intro heq
    have hres := (discreteEL_waveDiscreteLagrangian_eq_zero_iff 1 1 V u 1
      (by decide) (by decide) 0 (differentiable_half_sq _)).1 heq
    have h0 : (⟨(1 : Fin 3).1 - 1, by omega⟩ : Fin 3) = 0 := rfl
    have h2 : (⟨(1 : Fin 3).1 + 1, by omega⟩ : Fin 3) = 2 := rfl
    simp only [waveDiscretisedResidual, h0, h2, u, V, gradient_half_sq] at hres
    norm_num at hres

/-- Counterexample for squared step-width denominators: at `dt = 1/40`, `dx = 1/20`,
`V(u) = (1/2) u^2`, `E = ℝ`, there exists an exact solution `u` of `waveDiscretisedResidual = 0`
that fails `discreteEL = 0` for `waveDiscreteLagrangianLiteral`. -/
theorem exists_waveDiscretised_not_discreteEL_literal :
    ∃ u : Fin 3 → ZMod 2 → ℝ,
      (∀ j : ZMod 2,
        waveDiscretisedResidual (1 / 40 : ℝ) (1 / 20 : ℝ)
          (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2) u 1 (by decide) (by decide) j = 0) ∧
      discreteEL
        (waveDiscreteLagrangianLiteral (1 / 40 : ℝ) (1 / 20 : ℝ)
          (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2))
        u 1 (by decide) (by decide) 0 ≠ 0 := by
  let dt : ℝ := 1 / 40
  let dx : ℝ := 1 / 20
  let V : ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * q ^ 2
  let u : Fin 3 → ZMod 2 → ℝ := fun i _ ↦ if i = 2 then 1 - dt ^ 2 else 1
  have h0 : (⟨(1 : Fin 3).1 - 1, by omega⟩ : Fin 3) = 0 := rfl
  have h2 : (⟨(1 : Fin 3).1 + 1, by omega⟩ : Fin 3) = 2 := rfl
  refine ⟨u, ?_, ?_⟩
  · intro j; simp only [waveDiscretisedResidual, h0, h2, gradient_half_sq, u, dt]; norm_num
  · intro heq
    have hlit : waveDiscreteLagrangianLiteral dt dx V =
        waveDiscreteLagrangian (dt ^ 2) (dx ^ 2) V := rfl
    rw [hlit] at heq
    have hres := (discreteEL_waveDiscreteLagrangian_eq_zero_iff (dt ^ 2) (dx ^ 2) V u 1
      (by decide) (by decide) 0 (differentiable_half_sq _)).1 heq
    simp only [waveDiscretisedResidual, h0, h2, V, gradient_half_sq, u, dt] at hres
    norm_num at hres

end DiscreteWave

/-! ### Part 6: Discrete Gauge Freedom (Remark 3) -/
section DiscreteGaugeDefs

/-- Discrete gauge Lagrangian `χ₁(a) - χ₁(b) + χ₂(a) - χ₂(c) + χ₃(b) - χ₃(c) + c₀`. -/
def gaugeLagrangian {E : Type*} (χ₁ χ₂ χ₃ : E → ℝ) (c₀ : ℝ) : E × E × E → ℝ :=
  fun p ↦ χ₁ p.1 - χ₁ p.2.1 + χ₂ p.1 - χ₂ p.2.2 + χ₃ p.2.1 - χ₃ p.2.2 + c₀

theorem gaugeLagrangian_def {E : Type*} (χ₁ χ₂ χ₃ : E → ℝ) (c₀ : ℝ) (a b c : E) :
    gaugeLagrangian χ₁ χ₂ χ₃ c₀ (a, b, c) =
      χ₁ a - χ₁ b + χ₂ a - χ₂ c + χ₃ b - χ₃ c + c₀ := rfl

end DiscreteGaugeDefs
section DiscreteGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every discrete gauge Lagrangian `gaugeLagrangian χ₁ χ₂ χ₃ c₀` has identically vanishing
discrete Euler-Lagrange operator. -/
theorem discreteEL_gaugeLagrangian_eq_zero {N M : ℕ} {χ₁ χ₂ χ₃ : E → ℝ} (c₀ : ℝ)
    (hχ₁ : Differentiable ℝ χ₁) (hχ₂ : Differentiable ℝ χ₂) (hχ₃ : Differentiable ℝ χ₃)
    (u : Fin (N + 1) → ZMod M → E) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N)
    (j : ZMod M) : discreteEL (gaugeLagrangian χ₁ χ₂ χ₃ c₀) u i hi0 hiN j = 0 := by
  have hD1 : ∀ a b c : E, discreteDeriv₁ (gaugeLagrangian χ₁ χ₂ χ₃ c₀) a b c =
      fderiv ℝ χ₁ a + fderiv ℝ χ₂ a := fun a b c ↦
    ((((hχ₁ a).hasFDerivAt.add (hχ₂ a).hasFDerivAt).add_const
      (-χ₁ b - χ₂ c + χ₃ b - χ₃ c + c₀)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        change gaugeLagrangian χ₁ χ₂ χ₃ c₀ (w, b, c) = (χ₁ w + χ₂ w) + _
        simp only [gaugeLagrangian]; ring)).fderiv
  have hD2 : ∀ a b c : E, discreteDeriv₂ (gaugeLagrangian χ₁ χ₂ χ₃ c₀) a b c =
      -fderiv ℝ χ₁ b + fderiv ℝ χ₃ b := fun a b c ↦
    ((((hχ₁ b).hasFDerivAt.neg.add (hχ₃ b).hasFDerivAt).add_const
      (χ₁ a + χ₂ a - χ₂ c - χ₃ c + c₀)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        change gaugeLagrangian χ₁ χ₂ χ₃ c₀ (a, w, c) = (-χ₁ w + χ₃ w) + _
        simp only [gaugeLagrangian]; ring)).fderiv
  have hD3 : ∀ a b c : E, discreteDeriv₃ (gaugeLagrangian χ₁ χ₂ χ₃ c₀) a b c =
      -fderiv ℝ χ₂ c - fderiv ℝ χ₃ c := fun a b c ↦
    ((((hχ₂ c).hasFDerivAt.neg.sub (hχ₃ c).hasFDerivAt).add_const
      (χ₁ a - χ₁ b + χ₂ a + χ₃ b + c₀)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        change gaugeLagrangian χ₁ χ₂ χ₃ c₀ (a, b, w) = (-χ₂ w - χ₃ w) + _
        simp only [gaugeLagrangian]; ring)).fderiv
  rw [discreteEL_def, hD1, hD2, hD3]; abel

private lemma fderiv_sub_smul_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L_d L'_d : G → ℝ} {g : E → G} {q : E} (s : ℝ)
    (hLd : Differentiable ℝ L_d) (hL'd : Differentiable ℝ L'_d) (hg : DifferentiableAt ℝ g q) :
    fderiv ℝ (fun w ↦ L_d (g w) - s * L'_d (g w)) q =
      fderiv ℝ (fun w ↦ L_d (g w)) q - s • fderiv ℝ (fun w ↦ L'_d (g w)) q :=
  ((((hLd (g q)).comp q hg).hasFDerivAt.sub
    (((hL'd (g q)).comp q hg).hasFDerivAt.const_mul s)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).fderiv

private lemma discreteEL_sub_smul {N M : ℕ} {L_d L'_d : E × E × E → ℝ} (s : ℝ)
    (hLd : Differentiable ℝ L_d) (hL'd : Differentiable ℝ L'_d)
    (u : Fin (N + 1) → ZMod M → E) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N)
    (j : ZMod M) : discreteEL (fun p ↦ L_d p - s * L'_d p) u i hi0 hiN j =
      discreteEL L_d u i hi0 hiN j - s • discreteEL L'_d u i hi0 hiN j := by
  have hD1 : ∀ a b c, discreteDeriv₁ (fun p ↦ L_d p - s * L'_d p) a b c =
      discreteDeriv₁ L_d a b c - s • discreteDeriv₁ L'_d a b c := fun a b c ↦
    fderiv_sub_smul_comp s hLd hL'd (hasFDerivAt_prodMk_left a (b, c)).differentiableAt
  have hD2 : ∀ a b c, discreteDeriv₂ (fun p ↦ L_d p - s * L'_d p) a b c =
      discreteDeriv₂ L_d a b c - s • discreteDeriv₂ L'_d a b c := fun a b c ↦
    fderiv_sub_smul_comp s hLd hL'd
      (((hasFDerivAt_prodMk_right a (b, c)).comp b (hasFDerivAt_prodMk_left b c)).differentiableAt)
  have hD3 : ∀ a b c, discreteDeriv₃ (fun p ↦ L_d p - s * L'_d p) a b c =
      discreteDeriv₃ L_d a b c - s • discreteDeriv₃ L'_d a b c := fun a b c ↦
    fderiv_sub_smul_comp s hLd hL'd
      (((hasFDerivAt_prodMk_right a (b, c)).comp c (hasFDerivAt_prodMk_right b c)).differentiableAt)
  simp only [discreteEL_def, hD1, hD2, hD3, smul_add]; abel

/-- If `s ≠ 0` and `L_d - s * L'_d = gaugeLagrangian χ₁ χ₂ χ₃ c₀`, then `L_d` and `L'_d` yield
equivalent discrete Euler-Lagrange equations. -/
theorem discreteEL_eq_zero_iff_of_gauge {N M : ℕ}
    {L_d L'_d : E × E × E → ℝ} {χ₁ χ₂ χ₃ : E → ℝ} {c₀ s : ℝ} (hs : s ≠ 0)
    (hLd : Differentiable ℝ L_d) (hL'd : Differentiable ℝ L'_d)
    (hχ₁ : Differentiable ℝ χ₁) (hχ₂ : Differentiable ℝ χ₂) (hχ₃ : Differentiable ℝ χ₃)
    (u : Fin (N + 1) → ZMod M → E) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N)
    (j : ZMod M) (hgauge : ∀ p, L_d p - s * L'_d p = gaugeLagrangian χ₁ χ₂ χ₃ c₀ p) :
    discreteEL L_d u i hi0 hiN j = 0 ↔ discreteEL L'_d u i hi0 hiN j = 0 := by
  have h0 : discreteEL L_d u i hi0 hiN j - s • discreteEL L'_d u i hi0 hiN j = 0 := by
    rw [← discreteEL_sub_smul s hLd hL'd u i hi0 hiN j,
      show (fun p ↦ L_d p - s * L'_d p) = gaugeLagrangian χ₁ χ₂ χ₃ c₀ from funext hgauge]
    exact discreteEL_gaugeLagrangian_eq_zero c₀ hχ₁ hχ₂ hχ₃ u i hi0 hiN j
  rw [sub_eq_zero.1 h0, smul_eq_zero]; simp [hs]

end DiscreteGauge

/-! ### Part 7: Local Solvability via Implicit Function Theorem & Forward Time Propagation -/
section SolveDEL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uncurried stencil map taking the 6 past/left stencil values `w` and `v = u_j^{i+1}` to
`discreteELStencil L_d`. -/
noncomputable def discreteELStencilUncurried (L_d : E × E × E → ℝ) :
    ((E × E × E × E × E × E) × E) → StrongDual ℝ E :=
  fun p ↦ discreteELStencil L_d p.1.1 p.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2

theorem discreteELStencilUncurried_def (L_d : E × E × E → ℝ)
    (w : E × E × E × E × E × E) (v : E) : discreteELStencilUncurried L_d (w, v) =
      discreteELStencil L_d w.1 v w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 := rfl

/-- The Fréchet derivative of `discreteELStencil L_d` with respect to `v = u_j^{i+1}` equals the
mixed second partial derivative `D₂ (D₁ L_d)(u_j^i, v, u_{j+1}^i)`. -/
theorem hasFDerivAt_discreteELStencil_second {L_d : E × E × E → ℝ}
    {u_ij v u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : E}
    (hd : DifferentiableAt ℝ (fun y ↦ discreteDeriv₁ L_d u_ij y u_i_jp1) v) :
    HasFDerivAt (fun y ↦ discreteELStencil L_d u_ij y u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1)
      (fderiv ℝ (fun y ↦ discreteDeriv₁ L_d u_ij y u_i_jp1) v) v := by
  simpa only [discreteELStencil_def] using
    (hd.hasFDerivAt.add_const (discreteDeriv₂ L_d u_im1_j u_ij u_im1_jp1)).add_const
      (discreteDeriv₃ L_d u_i_jm1 u_ip1_jm1 u_ij)

/-- **Local Solvability of DEL**: on a real Banach space `E`, if the stencil DEL map
`discreteELStencilUncurried L_d` is strictly differentiable at a solution `(w₀, v₀)` and the
mixed second partial derivative `D₁₂ L_d` with respect to `v = u_j^{i+1}` is invertible, then there
exists a local solver `φ : (E × E × E × E × E × E) → E`, strictly differentiable at `w₀` with
`φ w₀ = v₀`, solving `discreteELStencilUncurried L_d (w, φ w) = 0` near `w₀` uniquely near
`(w₀, v₀)`. -/
theorem exists_local_solver_discreteEL [CompleteSpace E]
    {L_d : E × E × E → ℝ} {w₀ : E × E × E × E × E × E} {v₀ : E}
    {F' : ((E × E × E × E × E × E) × E) →L[ℝ] StrongDual ℝ E}
    (hsol : discreteELStencilUncurried L_d (w₀, v₀) = 0)
    (hdiff : HasStrictFDerivAt (discreteELStencilUncurried L_d) F' (w₀, v₀))
    (hinv : (fderiv ℝ (fun y ↦ discreteDeriv₁ L_d w₀.1 y w₀.2.1) v₀).IsInvertible) :
    ∃ φ : (E × E × E × E × E × E) → E, φ w₀ = v₀ ∧
      (∃ φ' : (E × E × E × E × E × E) →L[ℝ] E, HasStrictFDerivAt φ φ' w₀) ∧
      (∀ᶠ w in 𝓝 w₀, discreteELStencilUncurried L_d (w, φ w) = 0) ∧
      (∀ᶠ p in 𝓝 (w₀, v₀), discreteELStencilUncurried L_d p = 0 ↔ φ p.1 = p.2) := by
  have hcomp := hdiff.hasFDerivAt.comp v₀ (hasFDerivAt_prodMk_right w₀ v₀)
  have hd_D1 : DifferentiableAt ℝ (fun y ↦ discreteDeriv₁ L_d w₀.1 y w₀.2.1) v₀ := by
    rw [show (fun y ↦ discreteDeriv₁ L_d w₀.1 y w₀.2.1) =
        fun y ↦ discreteELStencilUncurried L_d (w₀, y) -
          (discreteDeriv₂ L_d w₀.2.2.1 w₀.1 w₀.2.2.2.1 +
            discreteDeriv₃ L_d w₀.2.2.2.2.1 w₀.2.2.2.2.2 w₀.1)
      by funext y; simp only [discreteELStencilUncurried_def, discreteELStencil_def]; abel]
    exact hcomp.differentiableAt.sub_const _
  have hinv' : (F'.comp (ContinuousLinearMap.inr ℝ (E × E × E × E × E × E) E)).IsInvertible := by
    rwa [hcomp.unique (hasFDerivAt_discreteELStencil_second (u_im1_j := w₀.2.2.1)
      (u_im1_jp1 := w₀.2.2.2.1) (u_i_jm1 := w₀.2.2.2.2.1) (u_ip1_jm1 := w₀.2.2.2.2.2) hd_D1)]
  refine ⟨hdiff.implicitFunctionOfProdDomain hinv',
    eq_of_tendsto_nhds (hdiff.tendsto_implicitFunctionOfProdDomain hinv'),
    ⟨_, hdiff.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv'⟩, ?_, ?_⟩
  · simpa only [hsol] using hdiff.eventually_apply_implicitFunctionOfProdDomain hinv'
  · simpa only [hsol] using hdiff.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv'

end SolveDEL
section ForwardPropagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Explicit forward time-propagation sequence for the discrete wave equation starting from two
initial spatial slices `u0 u1 : ZMod M → E`. -/
noncomputable def waveForwardStep {M : ℕ} (dt dx : ℝ) (V : E → ℝ)
    (u0 u1 : ZMod M → E) : ℕ → ZMod M → E
  | 0 => u0
  | 1 => u1
  | n + 2 => fun j ↦
      (2 : ℝ) • waveForwardStep dt dx V u0 u1 (n + 1) j - waveForwardStep dt dx V u0 u1 n j +
        (dt ^ 2 / dx ^ 2) • (waveForwardStep dt dx V u0 u1 (n + 1) (j - 1) -
          (2 : ℝ) • waveForwardStep dt dx V u0 u1 (n + 1) j +
          waveForwardStep dt dx V u0 u1 (n + 1) (j + 1)) -
        (dt ^ 2) • gradient V (waveForwardStep dt dx V u0 u1 (n + 1) j)

/-- Restriction of the forward time-propagation sequence to `Fin (N + 1)`. -/
noncomputable def waveForwardPropagate {N M : ℕ} (dt dx : ℝ) (V : E → ℝ)
    (u0 u1 : ZMod M → E) : Fin (N + 1) → ZMod M → E := fun i ↦ waveForwardStep dt dx V u0 u1 i.1

theorem waveForwardPropagate_def {N M : ℕ} (dt dx : ℝ) (V : E → ℝ)
    (u0 u1 : ZMod M → E) (i : Fin (N + 1)) (j : ZMod M) :
    waveForwardPropagate dt dx V u0 u1 i j = waveForwardStep dt dx V u0 u1 i.1 j := rfl

@[simp, grind =]
theorem waveForwardPropagate_zero {N M : ℕ} (dt dx : ℝ) (V : E → ℝ)
    (u0 u1 : ZMod M → E) (j : ZMod M) :
    waveForwardPropagate (N := N) dt dx V u0 u1 0 j = u0 j := rfl

@[simp, grind =]
theorem waveForwardPropagate_one {N M : ℕ} (hN : 1 ≤ N) (dt dx : ℝ) (V : E → ℝ)
    (u0 u1 : ZMod M → E) (j : ZMod M) :
    waveForwardPropagate (N := N) dt dx V u0 u1 ⟨1, Nat.lt_succ_of_le hN⟩ j = u1 j := rfl

/-- Forward time propagation `waveForwardPropagate` satisfies the discrete wave Euler-Lagrange
equations at every interior mesh point `(i, j)`. -/
theorem discreteEL_waveForwardPropagate_eq_zero {N M : ℕ} {dt dx : ℝ} (hdt : dt ≠ 0)
    (V : E → ℝ) (hV : Differentiable ℝ V) (u0 u1 : ZMod M → E)
    (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N) (j : ZMod M) :
    discreteEL (waveDiscreteLagrangian dt dx V) (waveForwardPropagate dt dx V u0 u1)
      i hi0 hiN j = 0 := by
  rw [discreteEL_waveDiscreteLagrangian_eq_zero_iff dt dx V _ i hi0 hiN j (hV _),
    waveDiscretisedResidual_def]
  obtain ⟨k, hk⟩ : ∃ k, i.1 = k + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi0)
  simp only [waveForwardPropagate_def, hk, Nat.add_sub_cancel, waveForwardStep]
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have hstep :
      waveForwardStep dt dx V u0 u1 k j - (2 : ℝ) • waveForwardStep dt dx V u0 u1 (k + 1) j +
        ((2 : ℝ) • waveForwardStep dt dx V u0 u1 (k + 1) j - waveForwardStep dt dx V u0 u1 k j +
          (dt ^ 2 / dx ^ 2) • (waveForwardStep dt dx V u0 u1 (k + 1) (j - 1) -
            (2 : ℝ) • waveForwardStep dt dx V u0 u1 (k + 1) j +
            waveForwardStep dt dx V u0 u1 (k + 1) (j + 1)) -
          (dt ^ 2) • gradient V (waveForwardStep dt dx V u0 u1 (k + 1) j)) =
      (dt ^ 2 / dx ^ 2) • (waveForwardStep dt dx V u0 u1 (k + 1) (j - 1) -
        (2 : ℝ) • waveForwardStep dt dx V u0 u1 (k + 1) j +
        waveForwardStep dt dx V u0 u1 (k + 1) (j + 1)) -
        (dt ^ 2) • gradient V (waveForwardStep dt dx V u0 u1 (k + 1) j) := by abel
  rw [hstep, smul_sub, smul_smul, smul_smul, show (dt ^ 2)⁻¹ * (dt ^ 2 / dx ^ 2) = (dx ^ 2)⁻¹
    by field_simp [hdt2], inv_mul_cancel₀ hdt2, one_smul]
  abel
end ForwardPropagation

/-! ### Part 8: Intended-Domain Witness on `EuclideanSpace ℝ (Fin 2)` -/
section Witness
/-- Non-degenerate vector-valued intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with
`N = 3`, `M = 4`, `dt = 1/40`, `dx = 1/20`, and quadratic potential `V(q) = (1/2) ‖q‖^2`. -/
theorem witness_euclideanSpace_wave_discrete :
    ∃ u : Fin 4 → ZMod 4 → EuclideanSpace ℝ (Fin 2),
      u 0 0 ≠ 0 ∧
      (∀ (i : Fin 4) (hi0 : 0 < i.1) (hiN : i.1 < 3) (j : ZMod 4),
        discreteEL
          (waveDiscreteLagrangian (1 / 40 : ℝ) (1 / 20 : ℝ)
            (fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖q‖ ^ 2))
          u i hi0 hiN j = 0) ∧
      IsStationaryDiscreteAction
        (waveDiscreteLagrangian (1 / 40 : ℝ) (1 / 20 : ℝ)
          (fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖q‖ ^ 2))
        (1 / 40 : ℝ) (1 / 20 : ℝ) u := by
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (1 / 2 : ℝ) * ‖q‖ ^ 2
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u := waveForwardPropagate (N := 3) (M := 4) (1 / 40 : ℝ) (1 / 20 : ℝ) V
    (fun j ↦ if j = 0 then e0 else e1) (fun j ↦ if j = 0 then e0 + e1 else e0)
  have hV : Differentiable ℝ V := fun q ↦
    ((hasStrictFDerivAt_norm_sq q).hasFDerivAt.const_mul (1 / 2 : ℝ)).differentiableAt
  have hLd := differentiable_waveDiscreteLagrangian (1 / 40 : ℝ) (1 / 20 : ℝ) hV
  have hEL : ∀ (i : Fin 4) (hi0 : 0 < i.1) (hiN : i.1 < 3) (j : ZMod 4),
      discreteEL (waveDiscreteLagrangian (1 / 40 : ℝ) (1 / 20 : ℝ) V) u i hi0 hiN j = 0 :=
    fun i hi0 hiN j ↦ discreteEL_waveForwardPropagate_eq_zero (by norm_num) V hV _ _ i hi0 hiN j
  refine ⟨u, ?_, hEL,
    (isStationary_discreteAction_iff_discreteEL (by norm_num) (by norm_num) hLd).2 hEL⟩
  intro h0
  have hval : ⟪e0, u 0 0⟫ = (1 : ℝ) := by
    change ⟪EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)⟫ = 1; simp
  rw [h0, inner_zero_right] at hval; norm_num at hval
end Witness
end Papers.arxiv_2302_08232
