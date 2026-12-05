module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto and Hildeberto Jardón-Kojakhmetov, "A topological perspective on singular canards
for critical sets with transverse intersections", arXiv:2304.10822 (v2),
https://arxiv.org/abs/2304.10822v2. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_10822.LocalChartStratification

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Planar Slow-Fast Maps, Normal Multipliers, and Discrete Singular Canards

This module formalizes Section 3.1 (`Discrete planar maps`) of Bonetto and Jardón-Kojakhmetov,
covering the Euler discretization map `eulerMap`, its fixed-point critical set `fixedSetEuler`,
tangent and normal multipliers of `D P|_{ε=0}` along critical strata, stratified maps, the
chart-based Euler reduced map, discrete singular canards via the intermediate value theorem, and
the discrete tangency condition `lm_condition_discrete`.

## Main declarations

- **Euler discretization and critical fixed-point set**:
  - `eulerMap`, `fixedSetEuler`, `fixedSetEuler_zero_eq_criticalVariety`,
    `hasFDerivAt_eulerMap_zero`, `fderiv_eulerMap_zero`.
- **Tangential and normal multipliers along critical strata**:
  - `fderiv_eulerMap_zero_tangent`, `normalMultiplier`, `fderiv_eulerMap_zero_fastDir`,
    `abs_normalMultiplier_ne_one_iff`, `erratum_discrete_unit_circle_period_doubling`.
- **Stratified maps and discrete singular canards**:
  - `IsStratifiedMap`, `chartReducedMap`, `relaxedReducedMap`,
    `IsDiscreteSingularCanard`, `LocalTransverseChart.contDiffOn_coord_curveSet`,
    `contDiffOn_chartReducedMap`, `isStratifiedMap_relaxedReducedMap`,
    `prop_singular_canards_discrete_local`, `prop_singular_canards_discrete`,
    `lm_condition_discrete`.

## Source correspondence

- `sections/discussion.tex` (Section 3.1, `arXiv:2304.10822v2`):
  - Euler discretization map and critical set (`discussion.tex:16-22`):
    `eulerMap`, `fixedSetEuler`, `fixedSetEuler_zero_eq_criticalVariety`,
    `hasFDerivAt_eulerMap_zero`.
  - Normal hyperbolicity condition and multipliers of `Id + δ D X₀` (`discussion.tex:22`):
    `fderiv_eulerMap_zero_tangent`, `normalMultiplier`, `fderiv_eulerMap_zero_fastDir`,
    `abs_normalMultiplier_ne_one_iff`.
  - Stratified maps, reduced map, discrete singular canards, and discrete tangency lemma
    (`discussion.tex:26-28`): `IsStratifiedMap`, `chartReducedMap`, `IsDiscreteSingularCanard`,
    `prop_singular_canards_discrete`, `lm_condition_discrete`.

## Formalization Notes

- `sections/discussion.tex` (Section 3.1, line 22,
  `arXiv:2304.10822v2`): The paper states that `D P|_{𝒞, ε=0} = Id + δ D X₀` "has no multipliers
  on the unit circle" and that "for `δ ≠ 0` this coincides with the continuous-time regularity
  condition." Two qualifications are proved in this module:
  1. Along every 1-dimensional critical stratum `V(F_i)`, `Id + δ D X₀` always has the trivial
     tangential multiplier `1` (`fderiv_eulerMap_zero_tangent`), so the non-unit-circle condition
     must refer to the normal (transverse) multiplier `normalMultiplier` rather than all
     eigenvalues of `Id + δ D X₀`.
  2. Even for the normal multiplier `1 + δ μ` (with `μ = ∇F_i(q) · (A₁(q), B₁(q))`), `δ ≠ 0`
     alone is insufficient: when `δ * μ = -2`, the normal multiplier equals `-1` (a period-doubling
     multiplier on `S¹`) despite `μ ≠ 0`. We verify this explicitly on `X₀ = (x y, 0)` at
     `q = (0, -2)` with `δ = 1` (`erratum_discrete_unit_circle_period_doubling`), and prove exact
     equivalence under the small-step hypothesis `|δ * μ| < 2` (`abs_normalMultiplier_ne_one_iff`).
-/

public section

open Filter Function Set Topology
open scoped ContDiff

namespace Papers.arxiv_2304_10822

/-! ### 1. Euler discretization map and critical fixed-point set -/

/-- The Euler discretization map `P(q) = q + δ • (X₀(q) + ε • X₁(q))` of a planar slow-fast
vector field `X₀ + ε X₁` with discretization step `δ`. -/
def eulerMap (X₀ : PlanarPolyVF) (X₁ : (ℝ × ℝ) → (ℝ × ℝ)) (ε δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  q + δ • (X₀.eval q + ε • X₁ q)

/-- Definitional formula for `eulerMap`. -/
theorem eulerMap_def (X₀ : PlanarPolyVF) (X₁ : (ℝ × ℝ) → (ℝ × ℝ)) (ε δ : ℝ) :
    eulerMap X₀ X₁ ε δ = fun q ↦ q + δ • (X₀.eval q + ε • X₁ q) := by rfl

@[simp]
theorem eulerMap_apply (X₀ : PlanarPolyVF) (X₁ : (ℝ × ℝ) → (ℝ × ℝ)) (ε δ : ℝ) (q : ℝ × ℝ) :
    eulerMap X₀ X₁ ε δ q = q + δ • (X₀.eval q + ε • X₁ q) := by rfl

/-- At `ε = 0`, the Euler discretization map reduces to `q ↦ q + δ • X₀.eval q`. -/
theorem eulerMap_zero (X₀ : PlanarPolyVF) (X₁ : (ℝ × ℝ) → (ℝ × ℝ)) (δ : ℝ) (q : ℝ × ℝ) :
    eulerMap X₀ X₁ 0 δ q = q + δ • X₀.eval q := by simp

/-- The fixed-point set `{q ∈ ℝ² | eulerMap X₀ X₁ ε δ q = q}` of the Euler discretization map. -/
def fixedSetEuler (X₀ : PlanarPolyVF) (X₁ : (ℝ × ℝ) → (ℝ × ℝ)) (ε δ : ℝ) : Set (ℝ × ℝ) :=
  {q | eulerMap X₀ X₁ ε δ q = q}

/-- Definitional formula for `fixedSetEuler`. -/
theorem fixedSetEuler_def (X₀ : PlanarPolyVF) (X₁ : (ℝ × ℝ) → (ℝ × ℝ)) (ε δ : ℝ) :
    fixedSetEuler X₀ X₁ ε δ = {q | eulerMap X₀ X₁ ε δ q = q} := by rfl

@[simp]
theorem mem_fixedSetEuler (X₀ : PlanarPolyVF) (X₁ : (ℝ × ℝ) → (ℝ × ℝ)) (ε δ : ℝ) (q : ℝ × ℝ) :
    q ∈ fixedSetEuler X₀ X₁ ε δ ↔ δ = 0 ∨ X₀.eval q + ε • X₁ q = 0 := by
  rw [fixedSetEuler_def, Set.mem_ofPred_eq, eulerMap_apply, add_eq_left, smul_eq_zero]

/-- For nonzero step `δ ≠ 0` and `ε = 0`, the fixed-point set of `eulerMap` coincides with the
critical variety `criticalVariety X₀`. -/
theorem fixedSetEuler_zero_eq_criticalVariety (X₀ : PlanarPolyVF) (X₁ : (ℝ × ℝ) → (ℝ × ℝ))
    {δ : ℝ} (hδ : δ ≠ 0) : fixedSetEuler X₀ X₁ 0 δ = criticalVariety X₀ := by
  ext q; simp [hδ]

/-- Fréchet derivative of `X₀.eval` at `q : ℝ × ℝ`. -/
theorem hasFDerivAt_planarPolyVF_eval (X₀ : PlanarPolyVF) (q : ℝ × ℝ) :
    HasFDerivAt X₀.eval ((evalPlaneDeriv X₀.A q).prod (evalPlaneDeriv X₀.B q)) q :=
  (hasFDerivAt_evalPlane X₀.A q).prodMk (hasFDerivAt_evalPlane X₀.B q)

/-- Fréchet derivative of `eulerMap X₀ X₁ 0 δ` at `q` is `Id + δ • fderiv ℝ X₀.eval q`. -/
theorem hasFDerivAt_eulerMap_zero (X₀ : PlanarPolyVF) (X₁ : (ℝ × ℝ) → (ℝ × ℝ))
    (δ : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (eulerMap X₀ X₁ 0 δ)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) + δ • fderiv ℝ X₀.eval q) q := by
  have hfun : eulerMap X₀ X₁ 0 δ = fun p ↦ p + δ • X₀.eval p := by ext p <;> simp
  rw [hfun]
  exact (hasFDerivAt_id q).add
    ((hasFDerivAt_planarPolyVF_eval X₀ q).differentiableAt.hasFDerivAt.const_smul δ)

/-- Formula for `fderiv ℝ (eulerMap X₀ X₁ 0 δ) q`. -/
theorem fderiv_eulerMap_zero (X₀ : PlanarPolyVF) (X₁ : (ℝ × ℝ) → (ℝ × ℝ))
    (δ : ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (eulerMap X₀ X₁ 0 δ) q =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) + δ • fderiv ℝ X₀.eval q :=
  (hasFDerivAt_eulerMap_zero X₀ X₁ δ q).fderiv

/-! ### 2. Tangential and normal multipliers along critical strata -/

private lemma hasFDerivAt_evalPlane_mul {F_i G : MvPolynomial (Fin 2) ℝ} {q : ℝ × ℝ}
    (hq : evalPlane q F_i = 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ evalPlane p (F_i * G))
      (evalPlane q G • evalPlaneDeriv F_i q) q := by
  have h := (hasFDerivAt_evalPlane F_i q).fun_mul (hasFDerivAt_evalPlane G q)
  have hfun : (fun p : ℝ × ℝ ↦ evalPlane p (F_i * G)) =
      fun p ↦ evalPlane p F_i * evalPlane p G := funext fun p ↦ evalPlane_mul p F_i G
  rw [hfun]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp [hq, mul_comm]

private lemma fderiv_planarPolyVF_eval_of_common_factor {X₀ : PlanarPolyVF}
    {F_i A₁ B₁ : MvPolynomial (Fin 2) ℝ} (hA : X₀.A = F_i * A₁) (hB : X₀.B = F_i * B₁)
    {q : ℝ × ℝ} (hq : evalPlane q F_i = 0) (v : ℝ × ℝ) :
    fderiv ℝ X₀.eval q v = evalPlaneDeriv F_i q v • (evalPlane q A₁, evalPlane q B₁) := by
  have hfd_A := hA ▸ hasFDerivAt_evalPlane_mul (G := A₁) hq
  have hfd_B := hB ▸ hasFDerivAt_evalPlane_mul (G := B₁) hq
  have hX₀_eq : X₀.eval = fun p : ℝ × ℝ ↦ (evalPlane p X₀.A, evalPlane p X₀.B) :=
    funext fun p ↦ PlanarPolyVF.eval_def X₀ p
  rw [hX₀_eq, (hfd_A.prodMk hfd_B).fderiv]
  apply Prod.ext <;> simp [mul_comm]

private lemma evalPlaneDeriv_polyTangentVec (F_i : MvPolynomial (Fin 2) ℝ) (q : ℝ × ℝ) :
    evalPlaneDeriv F_i q (polyTangentVec F_i q) = 0 := by
  simp only [evalPlaneDeriv_apply, polyTangentVec_fst, polyTangentVec_snd]; ring

/-- Along any tangent vector `v ∈ polyTangentLine F_i q` at `q ∈ V(F_i)`, `D P|_{ε=0}(q)`
fixes `v` (trivial tangential multiplier `1` on the unit circle). -/
theorem fderiv_eulerMap_zero_tangent {X₀ : PlanarPolyVF}
    {F_i A₁ B₁ : MvPolynomial (Fin 2) ℝ} (hA : X₀.A = F_i * A₁) (hB : X₀.B = F_i * B₁)
    {q : ℝ × ℝ} (hq : evalPlane q F_i = 0)
    (X₁ : (ℝ × ℝ) → (ℝ × ℝ)) (δ : ℝ) {v : ℝ × ℝ} (hv : v ∈ polyTangentLine F_i q) :
    fderiv ℝ (eulerMap X₀ X₁ 0 δ) q v = v := by
  rw [polyTangentLine_def, Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, rfl⟩
  rw [fderiv_eulerMap_zero, add_apply, ContinuousLinearMap.id_apply, smul_apply,
    fderiv_planarPolyVF_eval_of_common_factor hA hB hq (c • polyTangentVec F_i q),
    map_smul, evalPlaneDeriv_polyTangentVec, smul_zero, zero_smul, smul_zero, add_zero]

/-- The normal (transverse) multiplier `1 + δ * (∇F_i(q) · (A₁(q), B₁(q)))` of
`D P|_{ε=0}(q) = Id + δ D X₀(q)` along `(A₁(q), B₁(q))` for `X₀ = (F_i A₁, F_i B₁)`. -/
noncomputable def normalMultiplier (F_i A₁ B₁ : MvPolynomial (Fin 2) ℝ) (δ : ℝ)
    (q : ℝ × ℝ) : ℝ :=
  1 + δ * evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁)

/-- Definitional formula for `normalMultiplier`. -/
theorem normalMultiplier_def (F_i A₁ B₁ : MvPolynomial (Fin 2) ℝ) (δ : ℝ) :
    normalMultiplier F_i A₁ B₁ δ = fun q ↦
      1 + δ * evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁) := by rfl

@[simp]
theorem normalMultiplier_apply (F_i A₁ B₁ : MvPolynomial (Fin 2) ℝ) (δ : ℝ) (q : ℝ × ℝ) :
    normalMultiplier F_i A₁ B₁ δ q =
      1 + δ * evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁) := by rfl

/-- At `q ∈ V(F_i)` with `X₀ = (F_i A₁, F_i B₁)`, `w = (A₁(q), B₁(q))` is an eigenvector of
`D P|_{ε=0}(q)` with eigenvalue `normalMultiplier F_i A₁ B₁ δ q`. -/
theorem fderiv_eulerMap_zero_fastDir {X₀ : PlanarPolyVF}
    {F_i A₁ B₁ : MvPolynomial (Fin 2) ℝ} (hA : X₀.A = F_i * A₁) (hB : X₀.B = F_i * B₁)
    {q : ℝ × ℝ} (hq : evalPlane q F_i = 0) (X₁ : (ℝ × ℝ) → (ℝ × ℝ)) (δ : ℝ) :
    let w : ℝ × ℝ := (evalPlane q A₁, evalPlane q B₁)
    fderiv ℝ (eulerMap X₀ X₁ 0 δ) q w = normalMultiplier F_i A₁ B₁ δ q • w := by
  intro w
  rw [fderiv_eulerMap_zero, add_apply, ContinuousLinearMap.id_apply, smul_apply,
    fderiv_planarPolyVF_eval_of_common_factor hA hB hq w,
    normalMultiplier_apply, add_smul, one_smul, smul_smul]

/-- For nonzero step `δ ≠ 0` satisfying `|δ * (∇F_i(q) · (A₁(q), B₁(q)))| < 2`, the normal
multiplier avoids the unit circle `S¹` (`|normalMultiplier| ≠ 1`) if and only if the continuous-time
normal eigenvalue `∇F_i(q) · (A₁(q), B₁(q))` is nonzero. -/
theorem abs_normalMultiplier_ne_one_iff (F_i A₁ B₁ : MvPolynomial (Fin 2) ℝ)
    {δ : ℝ} (hδ : δ ≠ 0) {q : ℝ × ℝ}
    (hstep : |δ * evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁)| < 2) :
    |normalMultiplier F_i A₁ B₁ δ q| ≠ 1 ↔
      evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁) ≠ 0 := by
  set d := evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁)
  rw [normalMultiplier_apply, ne_eq, ne_eq, not_iff_not, abs_eq zero_le_one]
  constructor
  · rintro (hpos | hneg)
    · exact (mul_eq_zero.mp (by linarith : δ * d = 0)).resolve_left hδ
    · linarith [(abs_lt.mp hstep).1]
  · intro hd0; left; change 1 + δ * d = 1; rw [hd0, mul_zero, add_zero]

/-- **Erratum / qualification counterexample (`discussion.tex`, line 22)**: For `X₀ = (x y, 0)`
(`F_i = x`, `A₁ = y`, `B₁ = 0`) at `q = (0, -2)` with `δ = 1`, the continuous-time vector field is
normally hyperbolic (`∇F_i(q) · w = -2 ≠ 0`), yet `normalMultiplier = -1` lies on the unit circle
(period-doubling multiplier `-1`), while `Id + δ D X₀(q)` always fixes `T_q V(F_i)` with
tangential multiplier `1`. -/
theorem erratum_discrete_unit_circle_period_doubling :
    let X₀ : PlanarPolyVF := ⟨MvPolynomial.X 0 * MvPolynomial.X 1, 0⟩
    let F_i : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let A₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let B₁ : MvPolynomial (Fin 2) ℝ := 0
    let q : ℝ × ℝ := (0, -2)
    let w : ℝ × ℝ := (evalPlane q A₁, evalPlane q B₁)
    q ∈ criticalVariety X₀ ∧
    polyGrad F_i q ≠ 0 ∧
    w ≠ 0 ∧
    evalPlaneDeriv F_i q w = -2 ∧
    normalMultiplier F_i A₁ B₁ 1 q = -1 ∧
    |normalMultiplier F_i A₁ B₁ 1 q| = 1 ∧
    (∀ X₁ : (ℝ × ℝ) → (ℝ × ℝ), fderiv ℝ (eulerMap X₀ X₁ 0 1) q w = (-1 : ℝ) • w) ∧
    (∀ X₁ : (ℝ × ℝ) → (ℝ × ℝ), ∀ δ : ℝ, ∀ v ∈ polyTangentLine F_i q,
      fderiv ℝ (eulerMap X₀ X₁ 0 δ) q v = v) := by
  intro X₀ F_i A₁ B₁ q w
  have hA : X₀.A = F_i * A₁ := rfl
  have hB : X₀.B = F_i * B₁ := by simp [X₀, B₁]
  have hq : evalPlane q F_i = 0 := by simp [F_i, q]
  have hw_eq : w = (-2, 0) := by simp [w, A₁, B₁, q]
  have hderiv_eq : evalPlaneDeriv F_i q w = -2 := by
    simp [evalPlaneDeriv_apply, polyGrad_X_zero, F_i, hw_eq]
  have hnm : normalMultiplier F_i A₁ B₁ 1 q = -1 := by
    rw [normalMultiplier_apply, hderiv_eq]; norm_num
  refine ⟨by simp [X₀, PlanarPolyVF.eval_def, q], by simp [F_i],
    by rw [hw_eq]; norm_num, hderiv_eq, hnm, by rw [hnm]; norm_num, ?_, ?_⟩
  · intro X₁; rw [fderiv_eulerMap_zero_fastDir hA hB hq X₁ 1, hnm]
  · exact fun X₁ δ v hv ↦ fderiv_eulerMap_zero_tangent hA hB hq X₁ δ hv

/-! ### 3. Stratified maps, chart reduced map, and discrete singular canards -/

/-- A stratified map on a family of strata `S : α → Set (ℝ × ℝ)` assigns a smooth (`C^∞`) map
`M a` on each stratum `S a`. -/
def IsStratifiedMap {α : Type*} (S : α → Set (ℝ × ℝ)) (M : α → (ℝ × ℝ) → (ℝ × ℝ)) : Prop :=
  ∀ a : α, ContDiffOn ℝ ⊤ (M a) (S a)

/-- Definitional equality for `IsStratifiedMap`. -/
theorem isStratifiedMap_def {α : Type*} (S : α → Set (ℝ × ℝ)) (M : α → (ℝ × ℝ) → (ℝ × ℝ)) :
    IsStratifiedMap S M = ∀ a : α, ContDiffOn ℝ ⊤ (M a) (S a) := by rfl

@[simp]
theorem isStratifiedMap_iff {α : Type*} (S : α → Set (ℝ × ℝ)) (M : α → (ℝ × ℝ) → (ℝ × ℝ)) :
    IsStratifiedMap S M ↔ ∀ a : α, ContDiffOn ℝ ⊤ (M a) (S a) := by exact Iff.rfl

/-- The chart-based Euler reduced map along branch `i₀` of `C` induced by a vector field `v` and
step size `δ`: `q ↦ C.param i₀ (C.coord i₀ q + δ * ⟨polyTangentVec (F i₀) p_s, v q⟩)`. -/
noncomputable def chartReducedMap {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) (δ : ℝ)
    (v : (ℝ × ℝ) → (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ × ℝ :=
  C.param i₀
    (C.coord i₀ q + δ *
      ((polyTangentVec (F i₀) p_s).1 * (v q).1 + (polyTangentVec (F i₀) p_s).2 * (v q).2))

/-- Definitional formula for `chartReducedMap`. -/
theorem chartReducedMap_def {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) (δ : ℝ)
    (v : (ℝ × ℝ) → (ℝ × ℝ)) :
    chartReducedMap C i₀ δ v = fun q ↦ C.param i₀ (C.coord i₀ q + δ *
      ((polyTangentVec (F i₀) p_s).1 * (v q).1 + (polyTangentVec (F i₀) p_s).2 * (v q).2)) := by
  rfl

@[simp]
theorem chartReducedMap_apply {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) (δ : ℝ)
    (v : (ℝ × ℝ) → (ℝ × ℝ)) (q : ℝ × ℝ) :
    chartReducedMap C i₀ δ v q = C.param i₀ (C.coord i₀ q + δ *
      ((polyTangentVec (F i₀) p_s).1 * (v q).1 + (polyTangentVec (F i₀) p_s).2 * (v q).2)) := by
  rfl

/-- Stratified family of chart-based Euler reduced maps on the relaxed stratification
`C.relaxedStrata i₀`, assigned from branch vector fields `v : Fin N → (ℝ × ℝ) → (ℝ × ℝ)`. -/
noncomputable def relaxedReducedMap {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) (δ : ℝ)
    (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ)) : RelaxedIndex N i₀ → (ℝ × ℝ) → (ℝ × ℝ)
  | Sum.inl p => chartReducedMap C p.1.1 δ (v p.1.1)
  | Sum.inr () => chartReducedMap C i₀ δ (v i₀)

/-- Definitional formula for `relaxedReducedMap`. -/
theorem relaxedReducedMap_def {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) (δ : ℝ)
    (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ)) :
    relaxedReducedMap C i₀ δ v = fun
      | Sum.inl p => chartReducedMap C p.1.1 δ (v p.1.1)
      | Sum.inr () => chartReducedMap C i₀ δ (v i₀) := by
  funext a; rcases a with p | ⟨⟩ <;> rfl

@[simp]
theorem relaxedReducedMap_apply_inl {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) (δ : ℝ)
    (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ)) (p : {p : Fin N × Bool // p.1 ≠ i₀}) :
    relaxedReducedMap C i₀ δ v (Sum.inl p) = chartReducedMap C p.1.1 δ (v p.1.1) := by rfl

@[simp]
theorem relaxedReducedMap_apply_inr {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) (δ : ℝ)
    (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ)) :
    relaxedReducedMap C i₀ δ v (Sum.inr ()) = chartReducedMap C i₀ δ (v i₀) := by rfl

/-- A discrete-time singular canard for a map `M` on a curve stratum `S` through `p_s`: a 3-step
orbit `orbit 0 ↦ orbit 1 = p_s ↦ orbit 2` inside `S` taking nonzero steps into and out of
`p_s`. -/
def IsDiscreteSingularCanard (S : Set (ℝ × ℝ)) (p_s : ℝ × ℝ) (M : (ℝ × ℝ) → (ℝ × ℝ)) : Prop :=
  ∃ orbit : Fin 3 → ℝ × ℝ,
    orbit 1 = p_s ∧ (∀ k : Fin 3, orbit k ∈ S) ∧
    (∀ k : Fin 2, M (orbit k.castSucc) = orbit k.succ) ∧ orbit 0 ≠ p_s ∧ orbit 2 ≠ p_s

/-- Definitional equality for `IsDiscreteSingularCanard`. -/
theorem isDiscreteSingularCanard_def (S : Set (ℝ × ℝ)) (p_s : ℝ × ℝ)
    (M : (ℝ × ℝ) → (ℝ × ℝ)) :
    IsDiscreteSingularCanard S p_s M =
      (∃ orbit : Fin 3 → ℝ × ℝ,
        orbit 1 = p_s ∧ (∀ k : Fin 3, orbit k ∈ S) ∧
        (∀ k : Fin 2, M (orbit k.castSucc) = orbit k.succ) ∧
        orbit 0 ≠ p_s ∧ orbit 2 ≠ p_s) := by rfl

@[simp]
theorem isDiscreteSingularCanard_iff (S : Set (ℝ × ℝ)) (p_s : ℝ × ℝ)
    (M : (ℝ × ℝ) → (ℝ × ℝ)) :
    IsDiscreteSingularCanard S p_s M ↔
      (∃ orbit : Fin 3 → ℝ × ℝ,
        orbit 1 = p_s ∧ (∀ k : Fin 3, orbit k ∈ S) ∧
        (∀ k : Fin 2, M (orbit k.castSucc) = orbit k.succ) ∧
        orbit 0 ≠ p_s ∧ orbit 2 ≠ p_s) := by exact Iff.rfl

private lemma contDiffWithinAt_coord_of_proj {t₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    {coord : (ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ)} {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ S) (hcoord_cont : Continuous coord) (hγ_cd : ContDiffAt ℝ ⊤ γ t₀)
    (hγ_eq : γ t₀ = q₀) (hcoord_q₀ : coord q₀ = t₀) (hγ_coord : ∀ q ∈ S, γ (coord q) = q)
    (π : (ℝ × ℝ) →L[ℝ] ℝ) {a : ℝ} (ha : a ≠ 0)
    (hderiv : HasDerivAt (fun t ↦ π (γ t)) a t₀) :
    ContDiffWithinAt ℝ ⊤ coord S q₀ := by
  let φ : ℝ → ℝ := fun t ↦ π (γ t)
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    (a • ContinuousLinearMap.id ℝ ℝ) (a⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by simp [inv_mul_cancel_left₀ ha]) (fun y ↦ by simp [mul_inv_cancel_left₀ ha])
  have hφ_cd : ContDiffAt ℝ ⊤ φ t₀ := π.contDiff.contDiffAt.comp t₀ hγ_cd
  have hφ_fd : HasFDerivAt φ (L : ℝ →L[ℝ] ℝ) t₀ := by
    refine hderiv.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_)
    simp [L, mul_comm]
  have hφ_strict : HasStrictFDerivAt φ (L : ℝ →L[ℝ] ℝ) t₀ :=
    hφ_cd.hasStrictFDerivAt hφ_fd (by simp)
  let e := hφ_strict.toOpenPartialHomeomorph φ
  have ht₀_src : t₀ ∈ e.source := hφ_strict.mem_toOpenPartialHomeomorph_source
  have he_t₀ : e t₀ = π q₀ :=
    (hφ_strict.toOpenPartialHomeomorph_coe ▸ congrArg π hγ_eq : e t₀ = π q₀)
  have hπq₀_tgt : π q₀ ∈ e.target := he_t₀ ▸ e.map_source ht₀_src
  have he_symm_t₀ : e.symm (π q₀) = t₀ := by rw [← he_t₀]; exact e.left_inv ht₀_src
  have hg_cd : ContDiffAt ℝ ⊤ (fun q ↦ e.symm (π q)) q₀ :=
    (hφ_strict.contDiffAt_toOpenPartialHomeomorph_symm hπq₀_tgt
      (by rwa [he_symm_t₀])).comp q₀ π.contDiff.contDiffAt
  have hW_open : IsOpen (coord ⁻¹' e.source ∩ π ⁻¹' e.target) :=
    (hcoord_cont.isOpen_preimage _ e.open_source).inter
      (π.continuous.isOpen_preimage _ e.open_target)
  have hev : coord =ᶠ[𝓝[S] q₀] fun q ↦ e.symm (π q) := by
    refine Filter.eventuallyEq_of_mem
      (inter_mem_nhdsWithin S
        (hW_open.mem_nhds ⟨by simpa [hcoord_q₀] using ht₀_src, hπq₀_tgt⟩)) ?_
    rintro q ⟨hqS, hq_src, _⟩
    have he_eq : e (coord q) = π q := by
      have hcoe : e (coord q) = φ (coord q) := hφ_strict.toOpenPartialHomeomorph_coe ▸ rfl
      rw [hcoe]; exact congrArg π (hγ_coord q hqS)
    calc coord q = e.symm (e (coord q)) := (e.left_inv hq_src).symm
      _ = e.symm (π q) := by rw [he_eq]
  exact hg_cd.contDiffWithinAt.congr_of_eventuallyEq_of_mem hev hq₀

/-- The chart coordinate `C.coord i₀` is smooth (`C^∞`) on `C.curveSet i₀` for every
`C : LocalTransverseChart F p_s`. -/
theorem LocalTransverseChart.contDiffOn_coord_curveSet {N : ℕ}
    {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) :
    ContDiffOn ℝ ⊤ (C.coord i₀) (C.curveSet i₀) := by
  intro q₀ hq₀
  let t₀ := C.coord i₀ q₀
  have ht₀ : t₀ ∈ Set.Ioo (-C.radius i₀) (C.radius i₀) := C.coord_mem_Ioo i₀ q₀ hq₀
  have hγ_cd : ContDiffAt ℝ ⊤ (C.param i₀) t₀ :=
    (C.param_contDiff i₀).contDiffAt (isOpen_Ioo.mem_nhds ht₀)
  have hγ_diff : DifferentiableAt ℝ (C.param i₀) t₀ := hγ_cd.differentiableAt (by simp)
  have hproj (π : (ℝ × ℝ) →L[ℝ] ℝ) (hπ : π (deriv (C.param i₀) t₀) ≠ 0) :
      ContDiffWithinAt ℝ ⊤ (C.coord i₀) (C.curveSet i₀) q₀ :=
    contDiffWithinAt_coord_of_proj hq₀ (C.continuous_coord i₀) hγ_cd
      (C.param_coord i₀ q₀ hq₀) rfl (C.param_coord i₀) π hπ
      (π.hasFDerivAt.comp_hasDerivAt t₀ hγ_diff.hasDerivAt)
  by_cases hfst : (deriv (C.param i₀) t₀).1 ≠ 0
  · exact hproj (ContinuousLinearMap.fst ℝ ℝ ℝ) hfst
  · push Not at hfst
    exact hproj (ContinuousLinearMap.snd ℝ ℝ ℝ) fun h0 ↦
      C.param_deriv_ne_zero i₀ t₀ ht₀ (Prod.ext hfst h0)

/-- Local smoothness and invariance of `chartReducedMap C i₀ δ v` on `V' ∩ C.curveSet i₀`
for small step sizes `|δ| < δ₀` whenever `v` is smooth on `V ∩ C.curveSet i₀`. -/
theorem contDiffOn_chartReducedMap {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p_s ∈ V)
    {v : (ℝ × ℝ) → (ℝ × ℝ)} (hv_cd : ContDiffOn ℝ ⊤ v (V ∩ C.curveSet i₀)) :
    ∃ V' : Set (ℝ × ℝ), IsOpen V' ∧ p_s ∈ V' ∧ V' ⊆ V ∧
      ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ →
        ContDiffOn ℝ ⊤ (chartReducedMap C i₀ δ v) (V' ∩ C.curveSet i₀) ∧
        Set.MapsTo (chartReducedMap C i₀ δ v) (V' ∩ C.curveSet i₀) (C.curveSet i₀) := by
  have hr : 0 < C.radius i₀ := C.radius_pos i₀
  obtain ⟨U₁, hU₁_nhds, hU₁_bdd⟩ :
      ∃ U₁ ∈ 𝓝 p_s, ∀ q ∈ U₁ ∩ C.curveSet i₀, ‖v q‖ ≤ ‖v p_s‖ + 1 := by
    have hpre : v ⁻¹' Metric.ball (v p_s) 1 ∈ 𝓝[V ∩ C.curveSet i₀] p_s :=
      hv_cd.continuousOn.continuousWithinAt ⟨hpV, C.mem_curveSet_self i₀⟩
        (Metric.ball_mem_nhds _ one_pos)
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hpV))] at hpre
    obtain ⟨U₁, hU₁_nhds, hU₁_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    refine ⟨U₁ ∩ V, inter_mem hU₁_nhds (hV.mem_nhds hpV), fun q ⟨⟨hq₁, _⟩, hqc⟩ ↦ ?_⟩
    have hdist : ‖v q - v p_s‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hU₁_sub ⟨hq₁, hqc⟩
    calc ‖v q‖ = ‖(v q - v p_s) + v p_s‖ := by ring_nf
      _ ≤ ‖v q - v p_s‖ + ‖v p_s‖ := norm_add_le _ _
      _ ≤ ‖v p_s‖ + 1 := by linarith
  obtain ⟨U₀, hU₀_sub, hU₀_open, hpU₀⟩ := mem_nhds_iff.mp hU₁_nhds
  let V' : Set (ℝ × ℝ) :=
    V ∩ U₀ ∩ C.coord i₀ ⁻¹' Set.Ioo (-(C.radius i₀ / 2)) (C.radius i₀ / 2)
  have h0_coord : C.coord i₀ p_s = 0 :=
    calc C.coord i₀ p_s = C.coord i₀ (C.param i₀ 0) :=
          congrArg (C.coord i₀) (C.param_zero i₀).symm
      _ = 0 := C.coord_param i₀ 0 ⟨neg_lt_zero.mpr hr, hr⟩
  have hpV' : p_s ∈ V' := by
    refine ⟨⟨hpV, hpU₀⟩, ?_⟩
    rw [mem_preimage, h0_coord]
    exact ⟨neg_lt_zero.mpr (half_pos hr), half_pos hr⟩
  let τ := polyTangentVec (F i₀) p_s
  let M : ℝ := (|τ.1| + |τ.2|) * (‖v p_s‖ + 1) + 1
  have hM_pos : 0 < M := by positivity
  let δ₀ : ℝ := (C.radius i₀ / 2) / M
  refine ⟨V', (hV.inter hU₀_open).inter ((C.continuous_coord i₀).isOpen_preimage _ isOpen_Ioo),
    hpV', fun _ hq ↦ hq.1.1, δ₀, div_pos (half_pos hr) hM_pos, fun δ hδ ↦ ?_⟩
  let ψ : (ℝ × ℝ) → ℝ := fun q ↦ C.coord i₀ q + δ * (τ.1 * (v q).1 + τ.2 * (v q).2)
  have hψ_mem : ∀ q ∈ V' ∩ C.curveSet i₀, ψ q ∈ Set.Ioo (-C.radius i₀) (C.radius i₀) := by
    intro q ⟨hqV', hqc⟩
    have hqv : ‖v q‖ ≤ ‖v p_s‖ + 1 := hU₁_bdd q ⟨hU₀_sub hqV'.1.2, hqc⟩
    have hdot : |τ.1 * (v q).1 + τ.2 * (v q).2| < M :=
      calc |τ.1 * (v q).1 + τ.2 * (v q).2|
          ≤ |τ.1 * (v q).1| + |τ.2 * (v q).2| := abs_add_le _ _
        _ = |τ.1| * |(v q).1| + |τ.2| * |(v q).2| := by rw [abs_mul, abs_mul]
        _ ≤ |τ.1| * (‖v p_s‖ + 1) + |τ.2| * (‖v p_s‖ + 1) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (le_trans (norm_fst_le (v q)) hqv) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (le_trans (norm_snd_le (v q)) hqv) (abs_nonneg _))
        _ < M := by dsimp only [M]; linarith
    have hterm : |δ * (τ.1 * (v q).1 + τ.2 * (v q).2)| < C.radius i₀ / 2 := by
      rw [abs_mul]
      calc |δ| * |τ.1 * (v q).1 + τ.2 * (v q).2|
          ≤ |δ| * M := mul_le_mul_of_nonneg_left hdot.le (abs_nonneg _)
        _ < δ₀ * M := mul_lt_mul_of_pos_right hδ hM_pos
        _ = C.radius i₀ / 2 := div_mul_cancel₀ _ hM_pos.ne'
    exact abs_lt.mp <|
      calc |ψ q| ≤ |C.coord i₀ q| + |δ * (τ.1 * (v q).1 + τ.2 * (v q).2)| := abs_add_le _ _
        _ < C.radius i₀ / 2 + C.radius i₀ / 2 := add_lt_add (abs_lt.mpr hqV'.2) hterm
        _ = C.radius i₀ := add_halves _
  have hv_on : ContDiffOn ℝ ⊤ v (V' ∩ C.curveSet i₀) :=
    hv_cd.mono (inter_subset_inter_left _ (inter_subset_left.trans inter_subset_left))
  have hψ_cd : ContDiffOn ℝ ⊤ ψ (V' ∩ C.curveSet i₀) :=
    ((C.contDiffOn_coord_curveSet i₀).mono inter_subset_right).add
      (contDiffOn_const.mul
        ((contDiffOn_const.mul (contDiff_fst.contDiffOn.comp hv_on (mapsTo_univ _ _))).add
          (contDiffOn_const.mul (contDiff_snd.contDiffOn.comp hv_on (mapsTo_univ _ _)))))
  exact ⟨fun q hq ↦ ((C.param_contDiff i₀).contDiffAt
    (isOpen_Ioo.mem_nhds (hψ_mem q hq))).comp_contDiffWithinAt q (hψ_cd q hq),
    fun q hq ↦ C.param_mapsTo i₀ (hψ_mem q hq)⟩

/-- If each branch vector field `v i` is smooth on `V ∩ C.curveSet i`, then on a shrunken open
neighborhood `V'` of `p_s` and for small `|δ| < δ₀`, `relaxedReducedMap C i₀ δ v` is a
stratified map on `fun a ↦ V' ∩ C.relaxedStrata i₀ a`. -/
theorem isStratifiedMap_relaxedReducedMap {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p_s ∈ V)
    (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ))
    (hv_cd : ∀ i : Fin N, ContDiffOn ℝ ⊤ (v i) (V ∩ C.curveSet i)) :
    ∃ V' : Set (ℝ × ℝ), IsOpen V' ∧ p_s ∈ V' ∧ V' ⊆ V ∧
      ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ →
        IsStratifiedMap (fun a ↦ V' ∩ C.relaxedStrata i₀ a)
          (relaxedReducedMap C i₀ δ v) := by
  choose W hW_open hpW hW_sub η hη_pos hW_res using fun i : Fin N ↦
    contDiffOn_chartReducedMap C i hV hpV (hv_cd i)
  let V' : Set (ℝ × ℝ) := V ∩ ⋂ i : Fin N, W i
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let δ₀ : ℝ := Finset.univ.inf' hne η
  refine ⟨V', hV.inter (isOpen_iInter_of_finite hW_open), ⟨hpV, mem_iInter.mpr hpW⟩,
    inter_subset_left, δ₀, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hη_pos i, fun δ hδ a ↦ ?_⟩
  have hδ_i : ∀ i : Fin N, |δ| < η i := fun i ↦
    lt_of_lt_of_le hδ (Finset.inf'_le _ (Finset.mem_univ i))
  have hsub_W : ∀ i : Fin N, V' ⊆ W i := fun i _ hq ↦ mem_iInter.mp hq.2 i
  rcases a with ⟨⟨i, b⟩, _⟩ | ⟨⟩
  · refine (hW_res i δ (hδ_i i)).1.mono (inter_subset_inter (hsub_W i) ?_)
    change C.halfBranch i b ⊆ C.curveSet i
    rw [C.halfBranch_eq_inter_open]
    exact inter_subset_left
  · exact (hW_res i₀ δ (hδ_i i₀)).1.mono (inter_subset_inter (hsub_W i₀) Subset.rfl)

/-- Local discrete singular canard existence along branch `i₀` via the intermediate value
theorem: requires continuity of `v` only on `V ∩ C.curveSet i₀` for an open neighborhood `V` of
`p_s`, tangency `v p_s ∈ polyTangentLine (F i₀) p_s`, and `v p_s ≠ 0`. -/
theorem prop_singular_canards_discrete_local {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p_s ∈ V)
    (v : (ℝ × ℝ) → (ℝ × ℝ))
    (hv_cont : ContinuousOn v (V ∩ C.curveSet i₀))
    (hv_tan : v p_s ∈ polyTangentLine (F i₀) p_s) (hv_ne : v p_s ≠ 0) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
      ∃ orbit : Fin 3 → ℝ × ℝ,
        orbit 1 = p_s ∧
        (∀ k : Fin 3, orbit k ∈ C.curveSet i₀) ∧
        (∀ k : Fin 2, chartReducedMap C i₀ δ v (orbit k.castSucc) = orbit k.succ) ∧
        orbit 0 ≠ p_s ∧ orbit 2 ≠ p_s ∧
        (∃ b : Bool, orbit 0 ∈ C.halfBranch i₀ b ∧ orbit 2 ∈ C.halfBranch i₀ (!b)) := by
  have hr : 0 < C.radius i₀ := C.radius_pos i₀
  let τ : ℝ × ℝ := polyTangentVec (F i₀) p_s
  let g : ℝ → ℝ := fun t ↦ τ.1 * (v (C.param i₀ t)).1 + τ.2 * (v (C.param i₀ t)).2
  have hτ_ne : τ ≠ 0 := (polyTangentVec_ne_zero_iff (F i₀) p_s).mpr
    (C.polyGrad_ne_zero_of_mem_curveSet (C.mem_curveSet_self i₀))
  have hg0_ne : g 0 ≠ 0 := by
    rw [polyTangentLine_def, Submodule.mem_span_singleton] at hv_tan
    rcases hv_tan with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun hc0 ↦ hv_ne (by rw [← hc, hc0, zero_smul])
    have h12 : τ.1 ≠ 0 ∨ τ.2 ≠ 0 := by contrapose! hτ_ne; exact Prod.ext hτ_ne.1 hτ_ne.2
    have hnorm_pos : 0 < τ.1 ^ 2 + τ.2 ^ 2 := by rcases h12 with h1 | h2 <;> positivity
    have hg0_eq : g 0 = c * (τ.1 ^ 2 + τ.2 ^ 2) := by
      dsimp only [g]; rw [C.param_zero i₀, ← hc]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hg0_eq]; exact mul_ne_zero hc_ne hnorm_pos.ne'
  have hparam_cont : ContinuousOn (C.param i₀) (Set.Ioo (-C.radius i₀) (C.radius i₀)) :=
    (C.param_contDiff i₀).continuousOn
  have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-C.radius i₀) (C.radius i₀) := ⟨neg_lt_zero.mpr hr, hr⟩
  have hpre_V : (C.param i₀) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    ((hparam_cont.continuousWithinAt h0_Ioo).continuousAt
      (isOpen_Ioo.mem_nhds h0_Ioo)).preimage_mem_nhds
        (by rw [C.param_zero i₀]; exact hV.mem_nhds hpV)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp hpre_V
  let r₂ : ℝ := min (C.radius i₀ / 2) (ρ₁ / 2)
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hr) (half_pos hρ₁_pos)
  have hIcc_Ioo : Set.Icc (-r₂) r₂ ⊆ Set.Ioo (-C.radius i₀) (C.radius i₀) := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (C.radius i₀ / 2) (ρ₁ / 2)],
      by linarith [ht.2, min_le_left (C.radius i₀ / 2) (ρ₁ / 2)]⟩
  have hIcc_V : Set.MapsTo (C.param i₀) (Set.Icc (-r₂) r₂) (V ∩ C.curveSet i₀) := fun t ht ↦ by
    refine ⟨hρ₁_sub ?_, C.param_mapsTo i₀ (hIcc_Ioo ht)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.mpr ⟨ht.1, ht.2⟩)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ₁_pos))
  have hg_cont_r₂ : ContinuousOn g (Set.Icc (-r₂) r₂) :=
    (continuousOn_const.mul
      (continuous_fst.comp_continuousOn (hv_cont.comp (hparam_cont.mono hIcc_Ioo) hIcc_V))).add
      (continuousOn_const.mul
        (continuous_snd.comp_continuousOn (hv_cont.comp (hparam_cont.mono hIcc_Ioo) hIcc_V)))
  have hg_cont0 : ContinuousAt g 0 :=
    (hg_cont_r₂.mono Ioo_subset_Icc_self).continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₂_pos, hr₂_pos⟩)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_ball⟩ := Metric.mem_nhds_iff.mp
    (hg_cont0.preimage_mem_nhds (Metric.ball_mem_nhds (g 0) (half_pos (abs_pos.mpr hg0_ne))))
  let r₁ : ℝ := min r₂ (ρ₂ / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₂_pos (half_pos hρ₂_pos)
  have hr₁_sub_r₂ : Set.Icc (-r₁) r₁ ⊆ Set.Icc (-r₂) r₂ :=
    Set.Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hg_close : ∀ t ∈ Set.Icc (-r₁) r₁, |g t - g 0| < |g 0| / 2 := fun t ht ↦ by
    have hball : t ∈ Metric.ball 0 ρ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le.mpr ⟨ht.1, ht.2⟩)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ₂_pos))
    simpa [Metric.mem_ball, Real.dist_eq] using hρ₂_ball hball
  have hg_same_sign : ∀ t ∈ Set.Icc (-r₁) r₁, 0 < g t * g 0 := fun t ht ↦ by
    have hcl := abs_lt.mp (hg_close t ht)
    rcases lt_or_gt_of_ne hg0_ne with hneg | hpos
    · have := abs_of_neg hneg; exact mul_pos_of_neg_of_neg (by linarith) hneg
    · have := abs_of_pos hpos; exact mul_pos (by linarith) hpos
  let δ₀ : ℝ := r₁ / (2 * |g 0|)
  refine ⟨δ₀, div_pos hr₁_pos (mul_pos two_pos (abs_pos.mpr hg0_ne)), fun δ hδ_pos hδ_lt ↦ ?_⟩
  have hδ_ne : δ ≠ 0 := abs_pos.mp hδ_pos
  let φ : ℝ → ℝ := fun t ↦ t + δ * g t
  have hbound : ∀ t ∈ Set.Icc (-r₁) r₁, |δ * g t| < r₁ := fun t ht ↦ by
    have hgb : |g t| < (3 / 2) * |g 0| := by
      linarith [abs_sub_abs_le_abs_sub (g t) (g 0), hg_close t ht]
    rw [abs_mul]
    calc |δ| * |g t| ≤ |δ| * ((3 / 2) * |g 0|) :=
          mul_le_mul_of_nonneg_left hgb.le (abs_nonneg _)
      _ < δ₀ * ((3 / 2) * |g 0|) :=
          mul_lt_mul_of_pos_right hδ_lt (mul_pos (by norm_num) (abs_pos.mpr hg0_ne))
      _ = (3 / 4) * r₁ := by dsimp only [δ₀]; field_simp [abs_ne_zero.mpr hg0_ne]; norm_num
      _ < r₁ := by linarith
  have hφ_neg : φ (-r₁) < 0 := by
    have h := (abs_lt.mp (hbound (-r₁) ⟨le_rfl, by linarith⟩)).2; dsimp only [φ]; linarith
  have hφ_pos : 0 < φ r₁ := by
    have h := (abs_lt.mp (hbound r₁ ⟨by linarith, le_rfl⟩)).1; dsimp only [φ]; linarith
  have hφ_cont : ContinuousOn φ (Set.Icc (-r₁) r₁) :=
    continuousOn_id.add (continuousOn_const.mul (hg_cont_r₂.mono hr₁_sub_r₂))
  obtain ⟨t₀, ht₀_mem, hφ_t₀⟩ :=
    intermediate_value_Icc (by linarith : -r₁ ≤ r₁) hφ_cont ⟨hφ_neg.le, hφ_pos.le⟩
  let t₂ : ℝ := δ * g 0
  have ht₀_Ioo : t₀ ∈ Set.Ioo (-C.radius i₀) (C.radius i₀) := hIcc_Ioo (hr₁_sub_r₂ ht₀_mem)
  have ht₂_Ioo : t₂ ∈ Set.Ioo (-C.radius i₀) (C.radius i₀) :=
    hIcc_Ioo (hr₁_sub_r₂ (abs_le.mp (hbound 0 ⟨by linarith, hr₁_pos.le⟩).le))
  have ht₀_eq : t₀ = -(δ * g t₀) := eq_neg_of_add_eq_zero_left hφ_t₀
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0
    have hgt₀_ne : g t₀ ≠ 0 := fun hg0 ↦ by
      have hm := hg_same_sign t₀ ht₀_mem; rw [hg0, zero_mul] at hm; exact lt_irrefl 0 hm
    exact mul_ne_zero hδ_ne hgt₀_ne (by linarith [ht₀_eq, h0])
  have hprod_neg : t₀ * t₂ < 0 := by
    have heq : t₀ * t₂ = -(δ ^ 2 * (g t₀ * g 0)) :=
      calc t₀ * t₂ = -(δ * g t₀) * (δ * g 0) := congrArg₂ (· * ·) ht₀_eq rfl
        _ = -(δ ^ 2 * (g t₀ * g 0)) := by ring
    rw [heq]; exact neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hδ_ne) (hg_same_sign t₀ ht₀_mem))
  let orbit : Fin 3 → ℝ × ℝ := ![C.param i₀ t₀, p_s, C.param i₀ t₂]
  have hbranch : ∃ b : Bool, orbit 0 ∈ C.halfBranch i₀ b ∧ orbit 2 ∈ C.halfBranch i₀ (!b) := by
    rcases lt_or_gt_of_ne ht₀_ne with ht₀_neg | ht₀_pos
    · have ht₂_pos : 0 < t₂ := by
        by_contra hle; push Not at hle; linarith [mul_nonneg_of_nonpos_of_nonpos ht₀_neg.le hle]
      exact ⟨false, ⟨t₀, ⟨ht₀_Ioo.1, ht₀_neg⟩, rfl⟩, ⟨t₂, ⟨ht₂_pos, ht₂_Ioo.2⟩, rfl⟩⟩
    · have ht₂_neg : t₂ < 0 := by
        by_contra hle; push Not at hle; linarith [mul_nonneg ht₀_pos.le hle]
      exact ⟨true, ⟨t₀, ⟨ht₀_pos, ht₀_Ioo.2⟩, rfl⟩, ⟨t₂, ⟨ht₂_Ioo.1, ht₂_neg⟩, rfl⟩⟩
  obtain ⟨b, hb0, hb2⟩ := hbranch
  have h0_coord : C.coord i₀ p_s = 0 :=
    calc C.coord i₀ p_s = C.coord i₀ (C.param i₀ 0) :=
          congrArg (C.coord i₀) (C.param_zero i₀).symm
      _ = 0 := C.coord_param i₀ 0 h0_Ioo
  refine ⟨orbit, rfl, ?_, ?_, ?_, ?_, b, hb0, hb2⟩
  · intro k; fin_cases k
    · exact C.param_mapsTo i₀ ht₀_Ioo
    · exact C.mem_curveSet_self i₀
    · exact C.param_mapsTo i₀ ht₂_Ioo
  · intro k; fin_cases k
    · change chartReducedMap C i₀ δ v (C.param i₀ t₀) = p_s
      rw [chartReducedMap_apply, C.coord_param i₀ t₀ ht₀_Ioo]
      change C.param i₀ (φ t₀) = p_s
      rw [hφ_t₀, C.param_zero i₀]
    · change chartReducedMap C i₀ δ v p_s = C.param i₀ t₂
      rw [chartReducedMap_apply, h0_coord, zero_add]
      dsimp only [t₂, g, τ]
      rw [C.param_zero i₀]
  · intro h; apply ht₀_ne
    calc t₀ = C.coord i₀ (orbit 0) := (C.coord_param i₀ t₀ ht₀_Ioo).symm
      _ = C.coord i₀ p_s := congrArg (C.coord i₀) h
      _ = 0 := h0_coord
  · intro h; apply mul_ne_zero hδ_ne hg0_ne
    calc t₂ = C.coord i₀ (orbit 2) := (C.coord_param i₀ t₂ ht₂_Ioo).symm
      _ = C.coord i₀ p_s := congrArg (C.coord i₀) h
      _ = 0 := h0_coord

/-- **Discrete singular canard existence** (`discussion.tex:26-28`): for any vector field `v`
continuous on `C.curveSet i₀` with `v p_s ∈ polyTangentLine (F i₀) p_s` and `v p_s ≠ 0`, there
exists `δ₀ > 0` such that for all `0 < |δ| < δ₀`, `chartReducedMap C i₀ δ v` admits a discrete
singular canard through `p_s` along `C.curveSet i₀` connecting opposite half-branches. -/
theorem prop_singular_canards_discrete {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    (v : (ℝ × ℝ) → (ℝ × ℝ)) (hv_cont : ContinuousOn v (C.curveSet i₀))
    (hv_tan : v p_s ∈ polyTangentLine (F i₀) p_s) (hv_ne : v p_s ≠ 0) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
      IsDiscreteSingularCanard (C.curveSet i₀) p_s (chartReducedMap C i₀ δ v) ∧
      ∃ orbit : Fin 3 → ℝ × ℝ,
        orbit 1 = p_s ∧ (∀ k : Fin 3, orbit k ∈ C.curveSet i₀) ∧
        (∀ k : Fin 2, chartReducedMap C i₀ δ v (orbit k.castSucc) = orbit k.succ) ∧
        orbit 0 ≠ p_s ∧ orbit 2 ≠ p_s ∧
        (∃ b : Bool, orbit 0 ∈ C.halfBranch i₀ b ∧ orbit 2 ∈ C.halfBranch i₀ (!b)) := by
  obtain ⟨δ₀, hδ₀_pos, hcan⟩ := prop_singular_canards_discrete_local C i₀ isOpen_univ
    (Set.mem_univ p_s) v (by simpa using hv_cont) hv_tan hv_ne
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_lt ↦ ?_⟩
  obtain ⟨orbit, h1, hmem, hstep, h0, h2, hbr⟩ := hcan δ hδ_pos hδ_lt
  exact ⟨⟨orbit, h1, hmem, hstep, h0, h2⟩, orbit, h1, hmem, hstep, h0, h2, hbr⟩

private noncomputable def discreteFiberProj (F_i : MvPolynomial (Fin 2) ℝ)
    (w v : (ℝ × ℝ) → (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ × ℝ :=
  v q - (evalPlaneDeriv F_i q (v q) / evalPlaneDeriv F_i q (w q)) • w q

private lemma contDiffOn_discreteFiberProj {F_i : MvPolynomial (Fin 2) ℝ}
    {V : Set (ℝ × ℝ)} {w X₁ : (ℝ × ℝ) → (ℝ × ℝ)}
    (hw : ContDiffOn ℝ ⊤ w V) (hX₁ : ContDiffOn ℝ ⊤ X₁ V)
    (hdenom : ∀ q ∈ V, evalPlaneDeriv F_i q (w q) ≠ 0) :
    ContDiffOn ℝ ⊤ (discreteFiberProj F_i w X₁) V := by
  have hg0_cd : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ evalPlane q (MvPolynomial.pderiv 0 F_i)) :=
    contDiff_evalPlane _ ⊤
  have hg1_cd : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ evalPlane q (MvPolynomial.pderiv 1 F_i)) :=
    contDiff_evalPlane _ ⊤
  have hX₁1 : ContDiffOn ℝ ⊤ (fun q ↦ (X₁ q).1) V :=
    contDiff_fst.contDiffOn.comp hX₁ (mapsTo_univ _ _)
  have hX₁2 : ContDiffOn ℝ ⊤ (fun q ↦ (X₁ q).2) V :=
    contDiff_snd.contDiffOn.comp hX₁ (mapsTo_univ _ _)
  have hw1 : ContDiffOn ℝ ⊤ (fun q ↦ (w q).1) V :=
    contDiff_fst.contDiffOn.comp hw (mapsTo_univ _ _)
  have hw2 : ContDiffOn ℝ ⊤ (fun q ↦ (w q).2) V :=
    contDiff_snd.contDiffOn.comp hw (mapsTo_univ _ _)
  have hnum_sum : ContDiffOn ℝ ⊤ (fun q ↦
      evalPlane q (MvPolynomial.pderiv 0 F_i) * (X₁ q).1 +
      evalPlane q (MvPolynomial.pderiv 1 F_i) * (X₁ q).2) V :=
    (hg0_cd.contDiffOn.mul hX₁1).add (hg1_cd.contDiffOn.mul hX₁2)
  have hnum : ContDiffOn ℝ ⊤ (fun q ↦ evalPlaneDeriv F_i q (X₁ q)) V := by
    simpa only [evalPlaneDeriv_apply, polyGrad_fst, polyGrad_snd] using hnum_sum
  have hden_sum : ContDiffOn ℝ ⊤ (fun q ↦
      evalPlane q (MvPolynomial.pderiv 0 F_i) * (w q).1 +
      evalPlane q (MvPolynomial.pderiv 1 F_i) * (w q).2) V :=
    (hg0_cd.contDiffOn.mul hw1).add (hg1_cd.contDiffOn.mul hw2)
  have hden : ContDiffOn ℝ ⊤ (fun q ↦ evalPlaneDeriv F_i q (w q)) V := by
    simpa only [evalPlaneDeriv_apply, polyGrad_fst, polyGrad_snd] using hden_sum
  exact hX₁.sub ((hnum.div hden hdenom).smul hw)

/-- **Discrete tangency condition (`ContDiffOn ℝ ⊤` version with normalized fast direction `w`)**
(`discussion.tex:28`): If `X₀ = (F i₀ * A₁, F i₀ * B₁)` has a smooth local fast-direction
normalization `w` on `U₀` (`(A₁(q), B₁(q)) = c(q) • w(q)` with `c(q) ≠ 0` along
`(U₀ ∩ C.curveSet i₀) \ {p_s}`) that is transverse to `V(F i₀)` at `p_s`, `X₁` is `C^∞` on `U₀`
with `X₁(p_s) ≠ 0`, and `X₁(p_s) ∧ T_{p_s} V(F i₀) = 0`, then the fast-fiber oblique projection `v`
of `X₁` along `w` is smooth on an open neighborhood `V ⊆ U₀` of `p_s`, equals `X₁(p_s)` at `p_s`,
projects onto `T_q V(F i₀)` along `range (fderiv ℝ X₀.eval q)` on `V ∩ C.curveSet i₀`, makes
`chartReducedMap C i₀ δ v` smooth and `C.curveSet i₀`-invariant on `V ∩ C.curveSet i₀`, and
yields a discrete singular canard through `p_s` for all `0 < |δ| < δ₀`. -/
theorem prop_mult_discrete_sharp {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    (X₀ : PlanarPolyVF) (A₁ B₁ : MvPolynomial (Fin 2) ℝ)
    (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    (w X₁ : (ℝ × ℝ) → (ℝ × ℝ)) {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hw_cd : ContDiffOn ℝ ⊤ w U₀) (hX₁_cd : ContDiffOn ℝ ⊤ X₁ U₀)
    (hfast : evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0) (hX₁_ne : X₁ p_s ≠ 0)
    (hwedge : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    let v : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦
      X₁ q - (evalPlaneDeriv (F i₀) q (X₁ q) / evalPlaneDeriv (F i₀) q (w q)) • w q
    ∃ V : Set (ℝ × ℝ), V ⊆ U₀ ∧ IsOpen V ∧ p_s ∈ V ∧ ContDiffOn ℝ ⊤ v V ∧ v p_s = X₁ p_s ∧
      (∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q ∧
        (q ≠ p_s → fderiv ℝ X₀.eval q (X₁ q - v q) = fderiv ℝ X₀.eval q (X₁ q))) ∧
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
        ContDiffOn ℝ ⊤ (chartReducedMap C i₀ δ v) (V ∩ C.curveSet i₀) ∧
        Set.MapsTo (chartReducedMap C i₀ δ v) (V ∩ C.curveSet i₀) (C.curveSet i₀) ∧
        IsDiscreteSingularCanard (C.curveSet i₀) p_s (chartReducedMap C i₀ δ v) := by
  intro v
  let denom : (ℝ × ℝ) → ℝ := fun q ↦ evalPlaneDeriv (F i₀) q (w q)
  have hdenom_cont : ContinuousOn denom U₀ := by
    have hsum : ContinuousOn (fun q ↦
        evalPlane q (MvPolynomial.pderiv 0 (F i₀)) * (w q).1 +
        evalPlane q (MvPolynomial.pderiv 1 (F i₀)) * (w q).2) U₀ :=
      ((continuous_evalPlane _).continuousOn.mul
        (continuous_fst.comp_continuousOn hw_cd.continuousOn)).add
        ((continuous_evalPlane _).continuousOn.mul
          (continuous_snd.comp_continuousOn hw_cd.continuousOn))
    simpa only [denom, evalPlaneDeriv_apply, polyGrad_fst, polyGrad_snd] using hsum
  obtain ⟨U₂, hU₂_sub, hU₂_open, hpU₂⟩ := mem_nhds_iff.mp
    (((hdenom_cont p_s hpU₀).continuousAt (hU₀.mem_nhds hpU₀)).eventually_ne hfast)
  let V₀ : Set (ℝ × ℝ) := U₀ ∩ U₂
  have hpV₀ : p_s ∈ V₀ := ⟨hpU₀, hpU₂⟩
  have hV₀_open : IsOpen V₀ := hU₀.inter hU₂_open
  have hdenom_V₀ : ∀ q ∈ V₀, denom q ≠ 0 := fun q hq ↦ hU₂_sub hq.2
  have hv_cd₀ : ContDiffOn ℝ ⊤ v V₀ :=
    contDiffOn_discreteFiberProj (hw_cd.mono inter_subset_left) (hX₁_cd.mono inter_subset_left)
      hdenom_V₀
  have hgrad_ps : polyGrad (F i₀) p_s ≠ 0 :=
    C.polyGrad_ne_zero_of_mem_curveSet (C.mem_curveSet_self i₀)
  have htan_ps : X₁ p_s ∈ polyTangentLine (F i₀) p_s :=
    (wedge2_polyTangentVec_eq_zero_iff hgrad_ps (X₁ p_s)).mp hwedge
  have hv_ps : v p_s = X₁ p_s := by
    have hderiv0 : evalPlaneDeriv (F i₀) p_s (X₁ p_s) = 0 := by
      simpa [evalPlaneDeriv_apply] using (mem_polyTangentLine_iff hgrad_ps (X₁ p_s)).mp htan_ps
    dsimp only [v]; rw [hderiv0, zero_div, zero_smul, sub_zero]
  obtain ⟨V, hV_open, hpV, hV_sub, δ₁, hδ₁_pos, hchart⟩ :=
    contDiffOn_chartReducedMap C i₀ hV₀_open hpV₀ (hv_cd₀.mono inter_subset_left)
  obtain ⟨δ₂, hδ₂_pos, hcan⟩ :=
    prop_singular_canards_discrete_local C i₀ hV_open hpV v
      ((hv_cd₀.mono hV_sub).continuousOn.mono inter_subset_left) (by rwa [hv_ps]) (by rwa [hv_ps])
  refine ⟨V, hV_sub.trans inter_subset_left, hV_open, hpV, hv_cd₀.mono hV_sub, hv_ps, ?_,
    min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
  · intro q ⟨hqV, hqc⟩
    have hden_ne : denom q ≠ 0 := hdenom_V₀ q (hV_sub hqV)
    have hder_vq : evalPlaneDeriv (F i₀) q (v q) = 0 := by
      dsimp only [v]; rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hden_ne, sub_self]
    refine ⟨?_, fun hqp ↦ ?_⟩
    · rw [mem_polyTangentLine_iff (C.polyGrad_ne_zero_of_mem_curveSet hqc)]
      simpa [evalPlaneDeriv_apply] using hder_vq
    · obtain ⟨c, hc, hcw⟩ := halign q ⟨⟨(hV_sub hqV).1, hqc⟩, hqp⟩
      have hder_eq : evalPlaneDeriv (F i₀) q (X₁ q - v q) = evalPlaneDeriv (F i₀) q (X₁ q) := by
        rw [map_sub, hder_vq, sub_zero]
      rw [fderiv_planarPolyVF_eval_of_common_factor hA hB hqc.1 (X₁ q - v q),
        fderiv_planarPolyVF_eval_of_common_factor hA hB hqc.1 (X₁ q), hder_eq]
  · intro δ hδ_pos hδ_lt
    have hδ₁ := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    obtain ⟨orbit, h1, hmem, hstep, h0, h2, _⟩ :=
      hcan δ hδ_pos (lt_of_lt_of_le hδ_lt (min_le_right _ _))
    exact ⟨(hchart δ hδ₁).1, (hchart δ hδ₁).2, orbit, h1, hmem, hstep, h0, h2⟩

/-- **Discrete tangency condition (`ContDiffAt ℝ ⊤` version with normalized fast direction `w`)**
(`discussion.tex:28`, discrete analogue of `\label{lm:condition}`): If `X₀ = (F i₀ * A₁, F i₀ * B₁)`
has a smooth local fast-direction normalization `w` at `p_s` (`(A₁(q), B₁(q)) = c(q) • w(q)` with
`c(q) ≠ 0` along `(U₀ ∩ C.curveSet i₀) \ {p_s}`) that is transverse to `V(F i₀)` at `p_s`, `X₁`
is `C^∞` at `p_s` with `X₁(p_s) ≠ 0`, and `X₁(p_s) ∧ T_{p_s} V(F i₀) = 0`, then on an open
neighborhood `V ⊆ U₀` of `p_s` the fast-fiber oblique projection `v` of `X₁` along `w` is `C^∞`,
equals `X₁(p_s)` at `p_s`, makes `chartReducedMap C i₀ δ v` smooth and `C.curveSet i₀`-invariant on
`V ∩ C.curveSet i₀`, and yields a discrete singular canard through `p_s` for all `0 < |δ| < δ₀`. -/
theorem lm_condition_discrete {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    (X₀ : PlanarPolyVF) (A₁ B₁ : MvPolynomial (Fin 2) ℝ)
    (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    (w X₁ : (ℝ × ℝ) → (ℝ × ℝ)) {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hw_cd : ContDiffAt ℝ ⊤ w p_s) (hX₁_cd : ContDiffAt ℝ ⊤ X₁ p_s)
    (hfast : evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0) (hX₁_ne : X₁ p_s ≠ 0)
    (hwedge : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    let v : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦
      X₁ q - (evalPlaneDeriv (F i₀) q (X₁ q) / evalPlaneDeriv (F i₀) q (w q)) • w q
    ∃ V : Set (ℝ × ℝ), V ⊆ U₀ ∧ IsOpen V ∧ p_s ∈ V ∧ ContDiffOn ℝ ⊤ v V ∧ v p_s = X₁ p_s ∧
      (∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q ∧
        (q ≠ p_s → fderiv ℝ X₀.eval q (X₁ q - v q) = fderiv ℝ X₀.eval q (X₁ q))) ∧
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
        ContDiffOn ℝ ⊤ (chartReducedMap C i₀ δ v) (V ∩ C.curveSet i₀) ∧
        Set.MapsTo (chartReducedMap C i₀ δ v) (V ∩ C.curveSet i₀) (C.curveSet i₀) ∧
        IsDiscreteSingularCanard (C.curveSet i₀) p_s (chartReducedMap C i₀ δ v) := by
  obtain ⟨Vw, hVw_open, hpVw, hw_on⟩ := hw_cd.contDiffOn' le_rfl (by simp)
  obtain ⟨VX, hVX_open, hpVX, hX₁_on⟩ := hX₁_cd.contDiffOn' le_rfl (by simp)
  let U₁ : Set (ℝ × ℝ) := U₀ ∩ Vw ∩ VX
  have hU₁_open : IsOpen U₁ := (hU₀.inter hVw_open).inter hVX_open
  have hpU₁ : p_s ∈ U₁ := ⟨⟨hpU₀, hpVw⟩, hpVX⟩
  obtain ⟨V, hV_sub, hV_open, hpV, hv_cd, hv_ps, htan, δ₀, hδ₀, hcan⟩ :=
    prop_mult_discrete_sharp C i₀ X₀ A₁ B₁ hA hB w X₁ hU₁_open hpU₁
      (hw_on.mono (fun _ hq ↦ ⟨Set.mem_insert_of_mem p_s (Set.mem_univ _), hq.1.2⟩))
      (hX₁_on.mono (fun _ hq ↦ ⟨Set.mem_insert_of_mem p_s (Set.mem_univ _), hq.2⟩))
      hfast hX₁_ne hwedge (fun q hq ↦ halign q ⟨⟨hq.1.1.1.1, hq.1.2⟩, hq.2⟩)
  exact ⟨V, hV_sub.trans (inter_subset_left.trans inter_subset_left), hV_open, hpV, hv_cd, hv_ps,
    htan, δ₀, hδ₀, hcan⟩

/-! ### 4. Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Positive non-degenerate witness for `abs_normalMultiplier_ne_one_iff`: on `X₀ = (x y, 0)`
(`F_i = x`, `A₁ = y`, `B₁ = 0`) at `q = (0, -2)` with small step `δ = 1 / 2`, we have `δ ≠ 0`,
`|δ * μ| = 1 < 2`, `μ = -2 ≠ 0`, and `|normalMultiplier F_i A₁ B₁ (1 / 2) q| = 0 ≠ 1`. -/
theorem positive_normalMultiplier_witness :
    let F_i : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let A₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let B₁ : MvPolynomial (Fin 2) ℝ := 0
    let q : ℝ × ℝ := (0, -2)
    let δ : ℝ := 1 / 2
    δ ≠ 0 ∧
    |δ * evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁)| < 2 ∧
    evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁) ≠ 0 ∧
    |normalMultiplier F_i A₁ B₁ δ q| ≠ 1 := by
  intro F_i A₁ B₁ q δ
  have hder : evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁) = -2 := by
    simp [F_i, A₁, B₁, q, evalPlaneDeriv_apply, polyGrad_X_zero]
  have hstep : |δ * evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁)| < 2 := by
    rw [hder]
    norm_num [δ]
  refine ⟨by norm_num [δ], hstep, by rw [hder]; norm_num, ?_⟩
  exact (abs_normalMultiplier_ne_one_iff F_i A₁ B₁ (by norm_num [δ]) hstep).mpr
    (by rw [hder]; norm_num)

/-- Unconditional joint-hypothesis witness for `lm_condition_discrete` on a concrete `N = 2`
transversely intersecting critical variety `X₀(x, y) = (x (y - x), 0)`, `X₁(x, y) = (0, 1)` at
`p_s = (0, 0)` along branch `F₀ = x` with normalized fast direction `w = (1, 0)`, producing a
concrete `IsDiscreteSingularCanard` orbit. -/
theorem twoBranch_exists_discrete_singularCanard :
    let F : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0]
    let X₁ : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (0, 1)
    let w : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (1, 0)
    ∃ (C : LocalTransverseChart F (0, 0)) (V : Set (ℝ × ℝ)),
      V ⊆ Set.univ ∧ IsOpen V ∧ (0, 0) ∈ V ∧
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
        let v := fun q ↦
          X₁ q - (evalPlaneDeriv (F 0) q (X₁ q) / evalPlaneDeriv (F 0) q (w q)) • w q
        ContDiffOn ℝ ⊤ (chartReducedMap C 0 δ v) (V ∩ C.curveSet 0) ∧
        Set.MapsTo (chartReducedMap C 0 δ v) (V ∩ C.curveSet 0) (C.curveSet 0) ∧
        IsDiscreteSingularCanard (C.curveSet 0) (0, 0) (chartReducedMap C 0 δ v) := by
  let F : Fin 2 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0]
  let X₀ : PlanarPolyVF := ⟨F 0 * F 1, 0⟩
  let X₁ : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (0, 1)
  let w : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (1, 0)
  have hgradF : ∀ i : Fin 2, ∀ q : ℝ × ℝ,
      polyGrad (F i) q = match i with | 0 => (1, 0) | 1 => (-1, 1) := fun i q ↦ by
    fin_cases i <;> simp [F, polyGrad_def, evalPlane_def, MvPolynomial.pderiv_X]
  have hzero : ∀ i : Fin 2, evalPlane (0, 0) (F i) = 0 := fun i ↦ by
    fin_cases i <;> simp [F]
  have hgrad : ∀ i : Fin 2, polyGrad (F i) (0, 0) ≠ 0 := fun i ↦ by
    rw [hgradF]; fin_cases i <;> simp
  have hsmooth : ∀ i : Fin 2, singularLocus (F i) ∩ Set.univ = ∅ := fun i ↦ by
    ext q; simp only [mem_inter_iff, mem_singularLocus, mem_univ, and_true, mem_empty_iff_false,
      iff_false]
    rintro ⟨_, hq⟩; rw [hgradF] at hq; fin_cases i <;> simp at hq
  have hinter : ∀ i j : Fin 2, i ≠ j →
      zeroLocus (F i) ∩ zeroLocus (F j) ∩ Set.univ = {(0, 0)} := fun i j hij ↦ by
    ext q; simp only [mem_inter_iff, mem_zeroLocus, mem_univ, and_true, mem_singleton_iff]
    refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun h ↦ h ▸ ⟨hzero i, hzero j⟩⟩
    have hev : ∀ k : Fin 2, evalPlane q (F k) = 0 →
        k = 0 ∧ q.1 = 0 ∨ k = 1 ∧ q.2 = q.1 := fun k hk ↦ by
      fin_cases k
      · exact Or.inl ⟨rfl, by simpa [F] using hk⟩
      · have hk' : q.2 - q.1 = 0 := by simpa [F] using hk
        exact Or.inr ⟨rfl, by linarith⟩
    rcases hev i hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hev j hj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      first | exact absurd rfl hij | exact Prod.ext (by linarith) (by linarith)
  obtain ⟨C⟩ := exists_localTransverseChart F isOpen_univ (Set.mem_univ (0, 0))
    hzero hgrad hsmooth hinter
  have hw_trans : evalPlaneDeriv (F 0) (0, 0) (w (0, 0)) ≠ 0 := by
    simp [F, w, evalPlaneDeriv_apply]
  have hX₁_tan : wedge2 (X₁ (0, 0)) (polyTangentVec (F 0) (0, 0)) = 0 := by
    simp [F, X₁, polyTangentVec_def]
  have halign : ∀ q ∈ ((Set.univ ∩ C.curveSet 0) \ {(0, 0)}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q (F 1), evalPlane q (0 : MvPolynomial (Fin 2) ℝ)) =
        c • w q := by
    intro q ⟨⟨_, hqC⟩, hq0⟩
    refine ⟨evalPlane q (F 1), fun hq1 ↦ hq0 ?_, by simp [w]⟩
    have hmem : q ∈ zeroLocus (F 1) ∩ zeroLocus (F 0) ∩ C.U :=
      ⟨⟨hq1, hqC.1⟩, C.branchOpen_subset 0 hqC.2⟩
    rwa [C.inter_U_eq 1 0 (by decide), Set.mem_singleton_iff] at hmem
  obtain ⟨V, hV_sub, hV_open, hpV, _, _, _, δ₀, hδ₀, hcan⟩ :=
    lm_condition_discrete C 0 X₀ (F 1) 0 rfl (by simp [X₀]) w X₁ isOpen_univ
      (Set.mem_univ (0, 0)) contDiffAt_const contDiffAt_const hw_trans (by simp [X₁])
      hX₁_tan halign
  exact ⟨C, V, hV_sub, hV_open, hpV, δ₀, hδ₀, hcan⟩

/-- Unconditional joint-hypothesis witness for `isStratifiedMap_relaxedReducedMap`,
`prop_mult_discrete_sharp`, `prop_singular_canards_discrete`, and `IsDiscreteSingularCanard` on
a concrete `N = 4` intersecting system (`X₀ = ((y - x)(y + x)(y - x/2)(y + x/2), 0)`,
`X₁ = (1, 1/2)`) along branch `2` (`y = x / 2`). -/
theorem transcritical_exists_discrete_singularCanard :
    let F : Fin 4 → MvPolynomial (Fin 2) ℝ :=
      ![MvPolynomial.X 1 - MvPolynomial.X 0,
        MvPolynomial.X 1 + MvPolynomial.X 0,
        MvPolynomial.X 1 - MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0,
        MvPolynomial.X 1 + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0]
    let X₁ : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (1, 1 / 2)
    let w : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (1, 0)
    ∃ (C : LocalTransverseChart F (0, 0)) (V V' : Set (ℝ × ℝ)),
      IsOpen V ∧ (0, 0) ∈ V ∧ IsOpen V' ∧ (0, 0) ∈ V' ∧
      (∃ δ₁ > 0, ∀ δ : ℝ, |δ| < δ₁ →
        IsStratifiedMap (fun a ↦ V' ∩ C.relaxedStrata 2 a)
          (relaxedReducedMap C 2 δ (fun _ ↦ X₁))) ∧
      (∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
        let v := fun q ↦
          X₁ q - (evalPlaneDeriv (F 2) q (X₁ q) / evalPlaneDeriv (F 2) q (w q)) • w q
        ContDiffOn ℝ ⊤ (chartReducedMap C 2 δ v) (V ∩ C.curveSet 2) ∧
        Set.MapsTo (chartReducedMap C 2 δ v) (V ∩ C.curveSet 2) (C.curveSet 2) ∧
        IsDiscreteSingularCanard (C.curveSet 2) (0, 0) (chartReducedMap C 2 δ v)) := by
  let F : Fin 4 → MvPolynomial (Fin 2) ℝ :=
    ![MvPolynomial.X 1 - MvPolynomial.X 0,
      MvPolynomial.X 1 + MvPolynomial.X 0,
      MvPolynomial.X 1 - MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0,
      MvPolynomial.X 1 + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0]
  let A₁ : MvPolynomial (Fin 2) ℝ := F 0 * F 1 * F 3
  let X₀ : PlanarPolyVF := ⟨F 2 * A₁, 0⟩
  let X₁ : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (1, 1 / 2)
  let w : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (1, 0)
  have hgradF : ∀ i : Fin 4, ∀ q : ℝ × ℝ,
      polyGrad (F i) q =
        match i with | 0 => (-1, 1) | 1 => (1, 1) | 2 => (-(1 / 2 : ℝ), 1) | 3 => (1 / 2, 1) := by
    intro i q
    fin_cases i <;> simp [F, polyGrad_def, evalPlane_def, MvPolynomial.pderiv_X]
  have hzero : ∀ i : Fin 4, evalPlane (0, 0) (F i) = 0 := fun i ↦ by
    fin_cases i <;> simp [F]
  have hgrad : ∀ i : Fin 4, polyGrad (F i) (0, 0) ≠ 0 := fun i ↦ by
    rw [hgradF]; fin_cases i <;> simp
  have hsmooth : ∀ i : Fin 4, singularLocus (F i) ∩ Set.univ = ∅ := fun i ↦ by
    ext q; simp only [mem_inter_iff, mem_singularLocus, mem_univ, and_true, mem_empty_iff_false,
      iff_false]
    rintro ⟨_, hq⟩; rw [hgradF] at hq; fin_cases i <;> simp at hq
  have hinter : ∀ i j : Fin 4, i ≠ j →
      zeroLocus (F i) ∩ zeroLocus (F j) ∩ Set.univ = {(0, 0)} := fun i j hij ↦ by
    ext q; simp only [mem_inter_iff, mem_zeroLocus, mem_univ, and_true, mem_singleton_iff]
    refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun h ↦ h ▸ ⟨hzero i, hzero j⟩⟩
    have hev : ∀ k : Fin 4, evalPlane q (F k) = 0 →
        k = 0 ∧ q.2 = q.1 ∨ k = 1 ∧ q.2 = -q.1 ∨
          k = 2 ∧ q.2 = q.1 / 2 ∨ k = 3 ∧ q.2 = -q.1 / 2 := fun k hk ↦ by
      fin_cases k <;> simp [F] at hk
      · exact Or.inl ⟨rfl, by linarith⟩
      · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith⟩))
    rcases hev i hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hev j hj with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      first | exact absurd rfl hij | exact Prod.ext (by linarith) (by linarith)
  obtain ⟨C⟩ := exists_localTransverseChart F isOpen_univ (Set.mem_univ (0, 0))
    hzero hgrad hsmooth hinter
  obtain ⟨V', hV'_open, hpV', _, δ₁, hδ₁, hstrat⟩ :=
    isStratifiedMap_relaxedReducedMap C 2 isOpen_univ (Set.mem_univ (0, 0)) (fun _ ↦ X₁)
      (fun i ↦ contDiff_const.contDiffOn)
  have hfast : evalPlaneDeriv (F 2) (0, 0) (w (0, 0)) ≠ 0 := by
    rw [evalPlaneDeriv_apply, hgradF]; norm_num [w]
  have hwedge : wedge2 (X₁ (0, 0)) (polyTangentVec (F 2) (0, 0)) = 0 := by
    simp only [wedge2_def, polyTangentVec_def, X₁]
    rw [hgradF]; norm_num
  have halign : ∀ q ∈ ((Set.univ ∩ C.curveSet 2) \ {(0, 0)}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q (0 : MvPolynomial (Fin 2) ℝ)) =
        c • w q := by
    intro q ⟨⟨_, hqC⟩, hq0⟩
    refine ⟨evalPlane q A₁, ?_, by simp [w]⟩
    have hnot : ∀ j : Fin 4, j ≠ 2 → evalPlane q (F j) ≠ 0 := fun j hj hqj ↦ hq0 (by
      have hmem : q ∈ zeroLocus (F j) ∩ zeroLocus (F 2) ∩ C.U :=
        ⟨⟨hqj, hqC.1⟩, C.branchOpen_subset 2 hqC.2⟩
      rwa [C.inter_U_eq j 2 hj, Set.mem_singleton_iff] at hmem)
    intro h; simp only [A₁, evalPlane_mul, mul_eq_zero] at h
    rcases h with (h | h) | h
    · exact hnot 0 (by decide) h
    · exact hnot 1 (by decide) h
    · exact hnot 3 (by decide) h
  obtain ⟨V, _, hV_open, hpV, _, _, _, δ₀, hδ₀, hcan⟩ :=
    prop_mult_discrete_sharp C 2 X₀ A₁ 0 rfl (by simp [X₀]) w X₁ isOpen_univ
      (Set.mem_univ (0, 0)) contDiff_const.contDiffOn contDiff_const.contDiffOn
      hfast (by norm_num [X₁]) hwedge halign
  exact ⟨C, V, V', hV_open, hpV, hV'_open, hpV', ⟨δ₁, hδ₁, hstrat⟩, ⟨δ₀, hδ₀, hcan⟩⟩

end Papers.arxiv_2304_10822
