module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto and Hildeberto Jardón-Kojakhmetov, "A topological perspective on singular canards
for critical sets with transverse intersections", arXiv:2304.10822 (v1),
https://arxiv.org/abs/2304.10822v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_10822.LocalChartStratification

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Planar Slow-Fast Maps, Normal Multipliers, and Discrete Singular Canards

Section 3.1 (`Discrete planar maps`) of Bonetto and Jardón-Kojakhmetov (`arXiv:2304.10822v1`):
Euler discretization `eulerMap`, critical fixed-point set `fixedSetEuler`, tangent and normal
multipliers of `Id + δ D X₀`, `IsStratifiedMap`, `chartReducedMap`, `relaxedReducedMap`,
`dampedRelaxedReducedMap`, `IsDiscreteSingularCanard`, and `lm_condition_discrete`.

## Source correspondence (`sections/discussion.tex`, Section 3.1)

- Euler discretization and fixed-point set (`discussion.tex:16-22`): `eulerMap`, `fixedSetEuler`,
  `fixedSetEuler_zero_eq_criticalVariety`, `hasFDerivAt_eulerMap_zero`, `fderiv_eulerMap_zero`.
- Multipliers of `Id + δ D X₀` (`discussion.tex:22`): `fderiv_eulerMap_zero_tangent`,
  `normalMultiplier`, `fderiv_eulerMap_zero_fastDir`, `abs_normalMultiplier_ne_one_iff`,
  `erratum_discrete_unit_circle_period_doubling`.
- Stratified maps, reduced map, discrete singular canards, and discrete tangency
  (`discussion.tex:26-28`): `IsStratifiedMap`, `chartReducedMap`, `relaxedReducedMap`,
  `dampedChartMap`, `dampedRelaxedReducedMap`, `IsDiscreteSingularCanard`,
  `isDiscreteSingularCanard_of_halfBranch`, `IsDiscreteSingularCanard.exists_halfBranch_opp`,
  `LocalTransverseChart.contDiffOn_coord_curveSet`, `contDiffOn_chartReducedMap`,
  `contDiffOn_relaxedReducedMap`, `isStratifiedMap_relaxedReducedMap`,
  `isStratifiedMap_dampedRelaxedReducedMap`, `prop_singular_canards_discrete`,
  `prop_singular_canards_discrete_local`, `prop_singular_canards_chartReducedMap`,
  `prop_mult_discrete_sharp`, `lm_condition_discrete`, `lm_condition_discrete_contDiffOn`.

## Formalization Notes

- `sections/discussion.tex` (line 22): along every 1D critical stratum `V(F_i)`, `Id + δ D X₀` has
  trivial tangential multiplier `1` (`fderiv_eulerMap_zero_tangent`), so the non-unit-circle
  hypothesis governs `normalMultiplier = 1 + δ μ` (`μ = ∇F_i(q) · (A₁(q), B₁(q))`), and `δ ≠ 0`
  additionally requires `|δ * μ| < 2` to rule out period-doubling `-1` (`|normalMultiplier| = 1`,
  verified on `X₀ = (x y, 0)` in `erratum_discrete_unit_circle_period_doubling` and
  `abs_normalMultiplier_ne_one_iff`).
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
  rw [show eulerMap X₀ X₁ 0 δ = fun p ↦ p + δ • X₀.eval p by ext p <;> simp]
  exact (hasFDerivAt_id q).add
    ((hasFDerivAt_planarPolyVF_eval X₀ q).differentiableAt.hasFDerivAt.const_smul δ)

/-- Formula for `fderiv ℝ (eulerMap X₀ X₁ 0 δ) q`. -/
theorem fderiv_eulerMap_zero (X₀ : PlanarPolyVF) (X₁ : (ℝ × ℝ) → (ℝ × ℝ)) (δ : ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (eulerMap X₀ X₁ 0 δ) q =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) + δ • fderiv ℝ X₀.eval q :=
  (hasFDerivAt_eulerMap_zero X₀ X₁ δ q).fderiv

/-! ### 2. Tangential and normal multipliers along critical strata -/

private lemma hasFDerivAt_evalPlane_mul {F_i G : MvPolynomial (Fin 2) ℝ} {q : ℝ × ℝ}
    (hq : evalPlane q F_i = 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ evalPlane p (F_i * G))
      (evalPlane q G • evalPlaneDeriv F_i q) q := by
  have h := (hasFDerivAt_evalPlane F_i q).fun_mul (hasFDerivAt_evalPlane G q)
  rw [show (fun p : ℝ × ℝ ↦ evalPlane p (F_i * G)) = fun p ↦ evalPlane p F_i * evalPlane p G from
    funext fun p ↦ evalPlane_mul p F_i G]
  exact h.congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp [hq, mul_comm])

private lemma fderiv_planarPolyVF_eval_of_common_factor {X₀ : PlanarPolyVF}
    {F_i A₁ B₁ : MvPolynomial (Fin 2) ℝ} (hA : X₀.A = F_i * A₁) (hB : X₀.B = F_i * B₁)
    {q : ℝ × ℝ} (hq : evalPlane q F_i = 0) (v : ℝ × ℝ) :
    fderiv ℝ X₀.eval q v = evalPlaneDeriv F_i q v • (evalPlane q A₁, evalPlane q B₁) := by
  have hfd_A := hA ▸ hasFDerivAt_evalPlane_mul (G := A₁) hq
  have hfd_B := hB ▸ hasFDerivAt_evalPlane_mul (G := B₁) hq
  rw [show X₀.eval = fun p : ℝ × ℝ ↦ (evalPlane p X₀.A, evalPlane p X₀.B) from
    funext fun p ↦ PlanarPolyVF.eval_def X₀ p, (hfd_A.prodMk hfd_B).fderiv]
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
  obtain ⟨c, rfl⟩ := (polyTangentLine_def F_i q ▸ Submodule.mem_span_singleton).mp hv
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
    normalMultiplier F_i A₁ B₁ δ =
      fun q ↦ 1 + δ * evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁) := by rfl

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
  refine ⟨?_, fun hd0 ↦ Or.inl (by change 1 + δ * d = 1; rw [hd0, mul_zero, add_zero])⟩
  rintro (hpos | hneg)
  · exact (mul_eq_zero.mp (by linarith : δ * d = 0)).resolve_left hδ
  · linarith [(abs_lt.mp hstep).1]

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
    q ∈ criticalVariety X₀ ∧ polyGrad F_i q ≠ 0 ∧ w ≠ 0 ∧ evalPlaneDeriv F_i q w = -2 ∧
    normalMultiplier F_i A₁ B₁ 1 q = -1 ∧ |normalMultiplier F_i A₁ B₁ 1 q| = 1 ∧
    (∀ X₁ : (ℝ × ℝ) → (ℝ × ℝ), fderiv ℝ (eulerMap X₀ X₁ 0 1) q w = (-1 : ℝ) • w) ∧
    (∀ X₁ : (ℝ × ℝ) → (ℝ × ℝ), ∀ δ : ℝ, ∀ v ∈ polyTangentLine F_i q,
      fderiv ℝ (eulerMap X₀ X₁ 0 δ) q v = v) := by
  intro X₀ F_i A₁ B₁ q w
  have hw_eq : w = (-2, 0) := by simp [w, A₁, B₁, q]
  have hderiv_eq : evalPlaneDeriv F_i q w = -2 := by
    simp [evalPlaneDeriv_apply, polyGrad_X_zero, F_i, hw_eq]
  have hnm : normalMultiplier F_i A₁ B₁ 1 q = -1 := by
    rw [normalMultiplier_apply, hderiv_eq]; norm_num
  exact ⟨by simp [X₀, PlanarPolyVF.eval_def, q], by simp [F_i], by rw [hw_eq]; norm_num,
    hderiv_eq, hnm, by rw [hnm]; norm_num,
    fun X₁ ↦ by
      rw [fderiv_eulerMap_zero_fastDir (B₁ := B₁) rfl (by simp [X₀, B₁]) (by simp [q]) X₁ 1, hnm],
    fun X₁ δ v hv ↦
      fderiv_eulerMap_zero_tangent (B₁ := B₁) rfl (by simp [X₀, B₁]) (by simp [F_i, q]) X₁ δ hv⟩

/-! ### 3. Stratified maps, chart reduced map, and discrete singular canards -/

/-- A stratified map on a family of strata `S : α → Set (ℝ × ℝ)` assigns to each stratum `S a`
a smooth (`C^∞`) self-map `M a` leaving `S a` invariant. -/
def IsStratifiedMap {α : Type*} (S : α → Set (ℝ × ℝ)) (M : α → (ℝ × ℝ) → (ℝ × ℝ)) : Prop :=
  ∀ a : α, Set.MapsTo (M a) (S a) (S a) ∧ ContDiffOn ℝ ∞ (M a) (S a)

/-- Definitional equality for `IsStratifiedMap`. -/
theorem isStratifiedMap_def {α : Type*} (S : α → Set (ℝ × ℝ)) (M : α → (ℝ × ℝ) → (ℝ × ℝ)) :
    IsStratifiedMap S M = ∀ a, Set.MapsTo (M a) (S a) (S a) ∧ ContDiffOn ℝ ∞ (M a) (S a) := by rfl

@[simp]
theorem isStratifiedMap_iff {α : Type*} (S : α → Set (ℝ × ℝ)) (M : α → (ℝ × ℝ) → (ℝ × ℝ)) :
    IsStratifiedMap S M ↔
      ∀ a, Set.MapsTo (M a) (S a) (S a) ∧ ContDiffOn ℝ ∞ (M a) (S a) := by exact Iff.rfl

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
      ((polyTangentVec (F i₀) p_s).1 * (v q).1 +
        (polyTangentVec (F i₀) p_s).2 * (v q).2)) := by rfl

@[simp]
theorem chartReducedMap_apply {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) (δ : ℝ)
    (v : (ℝ × ℝ) → (ℝ × ℝ)) (q : ℝ × ℝ) :
    chartReducedMap C i₀ δ v q = C.param i₀ (C.coord i₀ q + δ *
      ((polyTangentVec (F i₀) p_s).1 * (v q).1 +
        (polyTangentVec (F i₀) p_s).2 * (v q).2)) := by rfl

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

/-- Cutoff-damped chart-based Euler reduced map along branch `i` of `C`, globalizing
`chartReducedMap` to leave the stratum invariant while agreeing with `chartReducedMap` wherever
`χ (C.coord i q) = 1`. -/
noncomputable def dampedChartMap {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i : Fin N) (χ : ℝ → ℝ) (δ : ℝ)
    (v : (ℝ × ℝ) → (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ × ℝ :=
  C.param i (C.coord i q + δ * χ (C.coord i q) *
    ((polyTangentVec (F i) p_s).1 * (v q).1 + (polyTangentVec (F i) p_s).2 * (v q).2))

/-- Definitional formula for `dampedChartMap`. -/
theorem dampedChartMap_def {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i : Fin N) (χ : ℝ → ℝ) (δ : ℝ)
    (v : (ℝ × ℝ) → (ℝ × ℝ)) :
    dampedChartMap C i χ δ v = fun q ↦ C.param i (C.coord i q + δ * χ (C.coord i q) *
      ((polyTangentVec (F i) p_s).1 * (v q).1 +
        (polyTangentVec (F i) p_s).2 * (v q).2)) := by rfl

@[simp]
theorem dampedChartMap_apply {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i : Fin N) (χ : ℝ → ℝ) (δ : ℝ)
    (v : (ℝ × ℝ) → (ℝ × ℝ)) (q : ℝ × ℝ) :
    dampedChartMap C i χ δ v q = C.param i (C.coord i q + δ * χ (C.coord i q) *
      ((polyTangentVec (F i) p_s).1 * (v q).1 +
        (polyTangentVec (F i) p_s).2 * (v q).2)) := by rfl

/-- Stratified family of cutoff-damped Euler reduced maps on `C.relaxedStrata i₀`. -/
noncomputable def dampedRelaxedReducedMap {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    (χ : RelaxedIndex N i₀ → ℝ → ℝ) (δ : ℝ)
    (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ)) : RelaxedIndex N i₀ → (ℝ × ℝ) → (ℝ × ℝ)
  | Sum.inl p => dampedChartMap C p.1.1 (χ (Sum.inl p)) δ (v p.1.1)
  | Sum.inr () => dampedChartMap C i₀ (χ (Sum.inr ())) δ (v i₀)

@[simp]
theorem dampedRelaxedReducedMap_apply_inl {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    (χ : RelaxedIndex N i₀ → ℝ → ℝ) (δ : ℝ)
    (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ)) (p : {p : Fin N × Bool // p.1 ≠ i₀}) :
    dampedRelaxedReducedMap C i₀ χ δ v (Sum.inl p) =
      dampedChartMap C p.1.1 (χ (Sum.inl p)) δ (v p.1.1) := by rfl

@[simp]
theorem dampedRelaxedReducedMap_apply_inr {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    (χ : RelaxedIndex N i₀ → ℝ → ℝ) (δ : ℝ)
    (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ)) :
    dampedRelaxedReducedMap C i₀ χ δ v (Sum.inr ()) =
      dampedChartMap C i₀ (χ (Sum.inr ())) δ (v i₀) := by rfl

/-- A discrete-time singular canard for a map `M` on a curve stratum `S` through `p_s`: a 3-step
crossing orbit `orbit 0 ↦ orbit 1 = p_s ↦ orbit 2` inside `S` taking nonzero steps into and out
of `p_s` from opposite separated parts of `S \ {p_s}` (ruling out 2-cycles and same-side
bounces). -/
def IsDiscreteSingularCanard (S : Set (ℝ × ℝ)) (p_s : ℝ × ℝ) (M : (ℝ × ℝ) → (ℝ × ℝ)) : Prop :=
  ∃ orbit : Fin 3 → ℝ × ℝ,
    orbit 1 = p_s ∧ (∀ k : Fin 3, orbit k ∈ S) ∧
    (∀ k : Fin 2, M (orbit k.castSucc) = orbit k.succ) ∧ orbit 0 ≠ p_s ∧ orbit 2 ≠ p_s ∧
    ∃ U₀ U₂ : Set (ℝ × ℝ), IsOpen U₀ ∧ IsOpen U₂ ∧ Disjoint U₀ U₂ ∧
      S \ {p_s} ⊆ U₀ ∪ U₂ ∧ orbit 0 ∈ U₀ ∧ orbit 2 ∈ U₂

/-- Definitional equality for `IsDiscreteSingularCanard`. -/
theorem isDiscreteSingularCanard_def (S : Set (ℝ × ℝ)) (p_s : ℝ × ℝ) (M : (ℝ × ℝ) → (ℝ × ℝ)) :
    IsDiscreteSingularCanard S p_s M = (∃ orbit : Fin 3 → ℝ × ℝ,
      orbit 1 = p_s ∧ (∀ k : Fin 3, orbit k ∈ S) ∧
      (∀ k : Fin 2, M (orbit k.castSucc) = orbit k.succ) ∧ orbit 0 ≠ p_s ∧ orbit 2 ≠ p_s ∧
      ∃ U₀ U₂ : Set (ℝ × ℝ), IsOpen U₀ ∧ IsOpen U₂ ∧ Disjoint U₀ U₂ ∧
        S \ {p_s} ⊆ U₀ ∪ U₂ ∧ orbit 0 ∈ U₀ ∧ orbit 2 ∈ U₂) := by rfl

@[simp]
theorem isDiscreteSingularCanard_iff (S : Set (ℝ × ℝ)) (p_s : ℝ × ℝ) (M : (ℝ × ℝ) → (ℝ × ℝ)) :
    IsDiscreteSingularCanard S p_s M ↔ (∃ orbit : Fin 3 → ℝ × ℝ,
      orbit 1 = p_s ∧ (∀ k : Fin 3, orbit k ∈ S) ∧
      (∀ k : Fin 2, M (orbit k.castSucc) = orbit k.succ) ∧ orbit 0 ≠ p_s ∧ orbit 2 ≠ p_s ∧
      ∃ U₀ U₂ : Set (ℝ × ℝ), IsOpen U₀ ∧ IsOpen U₂ ∧ Disjoint U₀ U₂ ∧
        S \ {p_s} ⊆ U₀ ∪ U₂ ∧ orbit 0 ∈ U₀ ∧ orbit 2 ∈ U₂) := by exact Iff.rfl

/-- On a chart branch `C.curveSet i₀`, an orbit passing through `p_s` from `C.halfBranch i₀ b`
to the opposite half-branch `C.halfBranch i₀ (!b)` yields `IsDiscreteSingularCanard`. -/
theorem isDiscreteSingularCanard_of_halfBranch {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) (M : (ℝ × ℝ) → (ℝ × ℝ))
    (orbit : Fin 3 → ℝ × ℝ) (h1 : orbit 1 = p_s) (hmem : ∀ k : Fin 3, orbit k ∈ C.curveSet i₀)
    (hstep : ∀ k : Fin 2, M (orbit k.castSucc) = orbit k.succ)
    {b : Bool} (hb0 : orbit 0 ∈ C.halfBranch i₀ b) (hb2 : orbit 2 ∈ C.halfBranch i₀ (!b)) :
    IsDiscreteSingularCanard (C.curveSet i₀) p_s M := by
  let U₀ := C.coord i₀ ⁻¹' (if b then Set.Ioi 0 else Set.Iio 0)
  let U₂ := C.coord i₀ ⁻¹' (if b then Set.Iio 0 else Set.Ioi 0)
  have hU₀ : IsOpen U₀ :=
    (C.continuous_coord i₀).isOpen_preimage _ (by cases b <;> simp [isOpen_Ioi, isOpen_Iio])
  have hU₂ : IsOpen U₂ :=
    (C.continuous_coord i₀).isOpen_preimage _ (by cases b <;> simp [isOpen_Ioi, isOpen_Iio])
  have hdisj : Disjoint U₀ U₂ := Set.disjoint_left.mpr fun q h0 h2 ↦ by
    cases b <;> simp only [U₀, U₂, Bool.false_eq_true, ↓reduceIte, mem_preimage, mem_Iio,
      mem_Ioi] at h0 h2 <;> linarith
  have hsub : C.curveSet i₀ \ {p_s} ⊆ U₀ ∪ U₂ := fun q ⟨hqC, hq_ne⟩ ↦ by
    rw [C.curveSet_eq_union] at hqC
    rcases hqC with (hf | ht) | rfl
    · rw [C.halfBranch_eq_inter_open] at hf
      cases b <;> [exact Or.inl hf.2.2; exact Or.inr hf.2.2]
    · rw [C.halfBranch_eq_inter_open] at ht
      cases b <;> [exact Or.inr ht.2.1; exact Or.inl ht.2.1]
    · exact absurd rfl hq_ne
  have hb0' := C.halfBranch_eq_inter_open i₀ b ▸ hb0
  have hb2' := C.halfBranch_eq_inter_open i₀ (!b) ▸ hb2
  refine ⟨orbit, h1, hmem, hstep, fun h ↦ C.not_mem_halfBranch i₀ b (h ▸ hb0),
    fun h ↦ C.not_mem_halfBranch i₀ (!b) (h ▸ hb2), U₀, U₂, hU₀, hU₂, hdisj, hsub, ?_, ?_⟩
  · cases b <;> [exact hb0'.2.2; exact hb0'.2.1]
  · cases b <;> [exact hb2'.2.1; exact hb2'.2.2]

/-- Every `IsDiscreteSingularCanard` on a chart branch `C.curveSet i₀` visits opposite half-branches
`C.halfBranch i₀ b` and `C.halfBranch i₀ (!b)`. -/
theorem IsDiscreteSingularCanard.exists_halfBranch_opp {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) {M : (ℝ × ℝ) → (ℝ × ℝ)}
    (h : IsDiscreteSingularCanard (C.curveSet i₀) p_s M) :
    ∃ orbit : Fin 3 → ℝ × ℝ,
      orbit 1 = p_s ∧ (∀ k : Fin 3, orbit k ∈ C.curveSet i₀) ∧
      (∀ k : Fin 2, M (orbit k.castSucc) = orbit k.succ) ∧ orbit 0 ≠ p_s ∧ orbit 2 ≠ p_s ∧
      (∃ b : Bool, orbit 0 ∈ C.halfBranch i₀ b ∧ orbit 2 ∈ C.halfBranch i₀ (!b)) := by
  rcases h with ⟨orbit, h1, hmem, hstep, h0_ne, h2_ne, U₀, U₂, hU₀, hU₂, hdisj, hsub, h0_U, h2_U⟩
  have mem_half : ∀ q ∈ C.curveSet i₀, q ≠ p_s → ∃ b : Bool, q ∈ C.halfBranch i₀ b := by
    intro q hqC hq_ne; rw [C.curveSet_eq_union] at hqC
    rcases hqC with (hf | ht) | rfl; exacts [⟨false, hf⟩, ⟨true, ht⟩, absurd rfl hq_ne]
  obtain ⟨b₀, hb₀⟩ := mem_half (orbit 0) (hmem 0) h0_ne
  obtain ⟨b₂, hb₂⟩ := mem_half (orbit 2) (hmem 2) h2_ne
  refine ⟨orbit, h1, hmem, hstep, h0_ne, h2_ne, b₀, hb₀, ?_⟩
  by_cases hbeq : b₂ = b₀
  · subst hbeq
    have hpre : IsPreconnected (C.halfBranch i₀ b₂) :=
      (by cases b₂ <;> simp [isPreconnected_Ioo] :
        IsPreconnected (if b₂ then Set.Ioo 0 (C.radius i₀) else Set.Ioo (-C.radius i₀) 0)).image
        (C.param i₀) ((C.param_contDiff i₀).continuousOn.mono fun t ht ↦ by
          cases b₂ <;> [exact ⟨ht.1, lt_trans ht.2 (C.radius_pos i₀)⟩;
            exact ⟨lt_trans (neg_lt_zero.mpr (C.radius_pos i₀)) ht.1, ht.2⟩])
    have hhb_sub : C.halfBranch i₀ b₂ ⊆ U₀ ∪ U₂ := fun q hq ↦
      hsub ⟨(C.halfBranch_eq_inter_open i₀ b₂ ▸ hq).1, fun hqp ↦
        C.not_mem_halfBranch i₀ b₂ (hqp ▸ hq)⟩
    rcases hpre.subset_or_subset hU₀ hU₂ hdisj hhb_sub with hsub0 | hsub2
    · exact absurd h2_U (Set.disjoint_left.mp hdisj (hsub0 hb₂))
    · exact absurd (hsub2 hb₀) (Set.disjoint_left.mp hdisj h0_U)
  · cases b₀ <;> cases b₂ <;> first | exact absurd rfl hbeq | exact hb₂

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
  have hφ_strict : HasStrictFDerivAt φ (L : ℝ →L[ℝ] ℝ) t₀ :=
    (π.contDiff.contDiffAt.comp t₀ hγ_cd).hasStrictFDerivAt
      (hderiv.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp [L, mul_comm]))
      (by simp)
  let e := hφ_strict.toOpenPartialHomeomorph φ
  have ht₀_src : t₀ ∈ e.source := hφ_strict.mem_toOpenPartialHomeomorph_source
  have he_t₀ : e t₀ = π q₀ := hφ_strict.toOpenPartialHomeomorph_coe ▸ congrArg π hγ_eq
  have hπq₀_tgt : π q₀ ∈ e.target := he_t₀ ▸ e.map_source ht₀_src
  have hg_cd : ContDiffAt ℝ ⊤ (fun q ↦ e.symm (π q)) q₀ :=
    (hφ_strict.contDiffAt_toOpenPartialHomeomorph_symm hπq₀_tgt (by
      rw [← he_t₀, e.left_inv ht₀_src]; exact π.contDiff.contDiffAt.comp t₀ hγ_cd)).comp q₀
      π.contDiff.contDiffAt
  refine hg_cd.contDiffWithinAt.congr_of_eventuallyEq_of_mem (Filter.eventuallyEq_of_mem
    (inter_mem_nhdsWithin S (((hcoord_cont.isOpen_preimage _ e.open_source).inter
      (π.continuous.isOpen_preimage _ e.open_target)).mem_nhds
        ⟨by simpa [hcoord_q₀] using ht₀_src, hπq₀_tgt⟩)) ?_) hq₀
  rintro q ⟨hqS, hq_src, _⟩
  have he_eq : e (coord q) = π q := by
    rw [show e (coord q) = φ (coord q) from hφ_strict.toOpenPartialHomeomorph_coe ▸ rfl]
    exact congrArg π (hγ_coord q hqS)
  dsimp only; rw [← he_eq, e.left_inv hq_src]

/-- The chart coordinate `C.coord i₀` is `C^ω` (real-analytic, hence `C^∞`) on `C.curveSet i₀`
for every `C : LocalTransverseChart F p_s`. -/
theorem LocalTransverseChart.contDiffOn_coord_curveSet {N : ℕ}
    {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) :
    ContDiffOn ℝ ⊤ (C.coord i₀) (C.curveSet i₀) := by
  intro q₀ hq₀
  let t₀ := C.coord i₀ q₀
  have ht₀ : t₀ ∈ Set.Ioo (-C.radius i₀) (C.radius i₀) := C.coord_mem_Ioo i₀ q₀ hq₀
  have hγ_cd : ContDiffAt ℝ ⊤ (C.param i₀) t₀ :=
    (C.param_contDiff i₀).contDiffAt (isOpen_Ioo.mem_nhds ht₀)
  have hproj (π : (ℝ × ℝ) →L[ℝ] ℝ) (hπ : π (deriv (C.param i₀) t₀) ≠ 0) :
      ContDiffWithinAt ℝ ⊤ (C.coord i₀) (C.curveSet i₀) q₀ :=
    contDiffWithinAt_coord_of_proj hq₀ (C.continuous_coord i₀) hγ_cd (C.param_coord i₀ q₀ hq₀)
      rfl (C.param_coord i₀) π hπ (π.hasFDerivAt.comp_hasDerivAt t₀
        (hγ_cd.differentiableAt (by simp)).hasDerivAt)
  by_cases hfst : (deriv (C.param i₀) t₀).1 ≠ 0
  · exact hproj (ContinuousLinearMap.fst ℝ ℝ ℝ) hfst
  · exact hproj (ContinuousLinearMap.snd ℝ ℝ ℝ) fun h0 ↦
      C.param_deriv_ne_zero i₀ t₀ ht₀ (Prod.ext (not_ne_iff.mp hfst) h0)

private lemma dot_lt_bound (τ v : ℝ × ℝ) {M : ℝ} (hv : ‖v‖ ≤ M) :
    |τ.1 * v.1 + τ.2 * v.2| < (|τ.1| + |τ.2|) * M + 1 :=
  (abs_add_le _ _).trans_lt (by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left ((norm_fst_le v).trans hv) (abs_nonneg τ.1)
    have h2 := mul_le_mul_of_nonneg_left ((norm_snd_le v).trans hv) (abs_nonneg τ.2)
    rw [Real.norm_eq_abs] at h1 h2; linarith)

private lemma chartReducedMap_core {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p_s ∈ V)
    {v : (ℝ × ℝ) → (ℝ × ℝ)} (hv_cont : ContinuousOn v (V ∩ C.curveSet i₀)) :
    ∃ V' : Set (ℝ × ℝ), IsOpen V' ∧ p_s ∈ V' ∧ V' ⊆ V ∧
      ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ →
        Set.MapsTo (chartReducedMap C i₀ δ v) (V' ∩ C.curveSet i₀) (C.curveSet i₀) ∧
        ∀ (n : ℕ∞ω) (W : Set (ℝ × ℝ)), W ⊆ V' → ContDiffOn ℝ n v (W ∩ C.curveSet i₀) →
          ContDiffOn ℝ n (chartReducedMap C i₀ δ v) (W ∩ C.curveSet i₀) := by
  obtain ⟨U₁, hU₁_nhds, hU₁_bdd⟩ :
      ∃ U₁ ∈ 𝓝 p_s, ∀ q ∈ U₁ ∩ C.curveSet i₀, ‖v q‖ ≤ ‖v p_s‖ + 1 := by
    have hpre := hv_cont.continuousWithinAt ⟨hpV, C.mem_curveSet_self i₀⟩
      (Metric.ball_mem_nhds _ one_pos)
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hpV))] at hpre
    obtain ⟨U₁, hU₁_nhds, hU₁_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    refine ⟨U₁ ∩ V, inter_mem hU₁_nhds (hV.mem_nhds hpV), fun q ⟨⟨hq₁, _⟩, hqc⟩ ↦ ?_⟩
    have hd : ‖v q - v p_s‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hU₁_sub ⟨hq₁, hqc⟩
    linarith [norm_add_le (v q - v p_s) (v p_s), show ‖v q‖ = ‖(v q - v p_s) + v p_s‖ by ring_nf]
  obtain ⟨U₀, hU₀_sub, hU₀_open, hpU₀⟩ := mem_nhds_iff.mp hU₁_nhds
  let V' : Set (ℝ × ℝ) :=
    V ∩ U₀ ∩ C.coord i₀ ⁻¹' Set.Ioo (-(C.radius i₀ / 2)) (C.radius i₀ / 2)
  have h0c : C.coord i₀ p_s = 0 := (congrArg (C.coord i₀) (C.param_zero i₀)).symm.trans
    (C.coord_param i₀ 0 ⟨neg_lt_zero.mpr (C.radius_pos i₀), C.radius_pos i₀⟩)
  let τ := polyTangentVec (F i₀) p_s
  let M : ℝ := (|τ.1| + |τ.2|) * (‖v p_s‖ + 1) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨V', (hV.inter hU₀_open).inter ((C.continuous_coord i₀).isOpen_preimage _ isOpen_Ioo),
    ⟨⟨hpV, hpU₀⟩, by rw [mem_preimage, h0c]; constructor <;> linarith [C.radius_pos i₀]⟩,
    fun _ hq ↦ hq.1.1, (C.radius i₀ / 2) / M, div_pos (half_pos (C.radius_pos i₀)) hM_pos,
    fun δ hδ ↦ ?_⟩
  let ψ : (ℝ × ℝ) → ℝ := fun q ↦ C.coord i₀ q + δ * (τ.1 * (v q).1 + τ.2 * (v q).2)
  have hψ_mem : ∀ q ∈ V' ∩ C.curveSet i₀, ψ q ∈ Set.Ioo (-C.radius i₀) (C.radius i₀) :=
    fun q ⟨hqV', hqc⟩ ↦ by
      have hterm : |δ * (τ.1 * (v q).1 + τ.2 * (v q).2)| < C.radius i₀ / 2 := by
        rw [abs_mul]
        calc |δ| * |τ.1 * (v q).1 + τ.2 * (v q).2| ≤ |δ| * M := mul_le_mul_of_nonneg_left
              (dot_lt_bound τ (v q) (hU₁_bdd q ⟨hU₀_sub hqV'.1.2, hqc⟩)).le (abs_nonneg _)
          _ < ((C.radius i₀ / 2) / M) * M := mul_lt_mul_of_pos_right hδ hM_pos
          _ = C.radius i₀ / 2 := div_mul_cancel₀ _ hM_pos.ne'
      exact abs_lt.mp <| (abs_add_le _ _).trans_lt
        (by simpa only [add_halves] using add_lt_add (abs_lt.mpr hqV'.2) hterm)
  refine ⟨fun q hq ↦ C.param_mapsTo i₀ (hψ_mem q hq), fun n W hWV' hv_on ↦ ?_⟩
  have hψ_cd : ContDiffOn ℝ n ψ (W ∩ C.curveSet i₀) :=
    (((C.contDiffOn_coord_curveSet i₀).of_le le_top).mono inter_subset_right).add
      (contDiffOn_const.mul ((contDiffOn_const.mul
        (contDiff_fst.contDiffOn.comp hv_on (mapsTo_univ _ _))).add
        (contDiffOn_const.mul (contDiff_snd.contDiffOn.comp hv_on (mapsTo_univ _ _)))))
  exact fun q hq ↦ (((C.param_contDiff i₀).contDiffAt
    (isOpen_Ioo.mem_nhds (hψ_mem q ⟨hWV' hq.1, hq.2⟩))).of_le le_top).comp_contDiffWithinAt
      q (hψ_cd q hq)

/-- Local smoothness (`C^∞`) and invariance of `chartReducedMap C i₀ δ v` on `V' ∩ C.curveSet i₀`
for small step sizes `|δ| < δ₀` whenever `v` is `C^∞` on `V ∩ C.curveSet i₀`. -/
theorem contDiffOn_chartReducedMap {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p_s ∈ V)
    {v : (ℝ × ℝ) → (ℝ × ℝ)} (hv_cd : ContDiffOn ℝ ∞ v (V ∩ C.curveSet i₀)) :
    ∃ V' : Set (ℝ × ℝ), IsOpen V' ∧ p_s ∈ V' ∧ V' ⊆ V ∧
      ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ →
        ContDiffOn ℝ ∞ (chartReducedMap C i₀ δ v) (V' ∩ C.curveSet i₀) ∧
        Set.MapsTo (chartReducedMap C i₀ δ v) (V' ∩ C.curveSet i₀) (C.curveSet i₀) := by
  obtain ⟨V', hV'_open, hpV', hV'_sub, δ₀, hδ₀, hcore⟩ :=
    chartReducedMap_core C i₀ hV hpV hv_cd.continuousOn
  exact ⟨V', hV'_open, hpV', hV'_sub, δ₀, hδ₀, fun δ hδ ↦
    ⟨(hcore δ hδ).2 ∞ V' Subset.rfl (hv_cd.mono (inter_subset_inter_left _ hV'_sub)),
      (hcore δ hδ).1⟩⟩

/-- Local smoothness (`C^∞`) of `relaxedReducedMap C i₀ δ v` on `V' ∩ C.relaxedStrata i₀ a` and
`C.curveSet i₀`-invariance on the merged stratum `Sum.inr ()` for small `|δ| < δ₀`. -/
theorem contDiffOn_relaxedReducedMap {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p_s ∈ V) (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ))
    (hv_cd : ∀ i : Fin N, ContDiffOn ℝ ∞ (v i) (V ∩ C.curveSet i)) :
    ∃ V' : Set (ℝ × ℝ), IsOpen V' ∧ p_s ∈ V' ∧ V' ⊆ V ∧ ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ →
      (∀ a : RelaxedIndex N i₀,
        ContDiffOn ℝ ∞ (relaxedReducedMap C i₀ δ v a) (V' ∩ C.relaxedStrata i₀ a)) ∧
      Set.MapsTo (relaxedReducedMap C i₀ δ v (Sum.inr ()))
        (V' ∩ C.curveSet i₀) (C.curveSet i₀) := by
  choose W hW_open hpW hW_sub η hη_pos hW_res using fun i : Fin N ↦
    contDiffOn_chartReducedMap C i hV hpV (hv_cd i)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  refine ⟨V ∩ ⋂ i : Fin N, W i, hV.inter (isOpen_iInter_of_finite hW_open),
    ⟨hpV, mem_iInter.mpr hpW⟩, inter_subset_left, Finset.univ.inf' hne η,
    (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hη_pos i, fun δ hδ ↦ ?_⟩
  have hδ_i : ∀ i, |δ| < η i := fun i ↦ lt_of_lt_of_le hδ (Finset.inf'_le _ (Finset.mem_univ i))
  have hsub_W : ∀ i, V ∩ ⋂ j : Fin N, W j ⊆ W i := fun i _ hq ↦ mem_iInter.mp hq.2 i
  refine ⟨fun a ↦ ?_, (hW_res i₀ δ (hδ_i i₀)).2.mono_left (inter_subset_inter_left _ (hsub_W i₀))⟩
  rcases a with ⟨⟨i, b⟩, _⟩ | ⟨⟩
  · exact (hW_res i δ (hδ_i i)).1.mono (inter_subset_inter (hsub_W i)
      (by change C.halfBranch i b ⊆ C.curveSet i
          rw [C.halfBranch_eq_inter_open]; exact inter_subset_left))
  · exact (hW_res i₀ δ (hδ_i i₀)).1.mono (inter_subset_inter (hsub_W i₀) Subset.rfl)

private lemma param_preimage_ball {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i : Fin N) {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p_s ∈ V) :
    ∃ r > 0, r < C.radius i ∧ C.param i '' Metric.closedBall 0 r ⊆ V ∧
      Set.MapsTo (C.param i) (Set.Icc (-r) r) (V ∩ C.curveSet i) ∧
      Set.Icc (-r) r ⊆ Set.Ioo (-C.radius i) (C.radius i) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-C.radius i) (C.radius i) :=
    ⟨neg_lt_zero.mpr (C.radius_pos i), C.radius_pos i⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp
    ((((C.param_contDiff i).continuousOn.continuousWithinAt h0).continuousAt
      (isOpen_Ioo.mem_nhds h0)).preimage_mem_nhds (by rw [C.param_zero i]; exact hV.mem_nhds hpV))
  let r : ℝ := min (C.radius i / 2) (ρ / 2)
  have hr_lt : r < C.radius i := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (C.radius_pos i))
  have hsub_I : Set.Icc (-r) r ⊆ Set.Ioo (-C.radius i) (C.radius i) := fun t ht ↦
    ⟨by linarith [ht.1, hr_lt], by linarith [ht.2, hr_lt]⟩
  have hsub_ball : ∀ {t : ℝ}, |t| ≤ r → t ∈ Metric.ball (0 : ℝ) ρ := fun ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt ht (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_pos))
  refine ⟨r, lt_min (half_pos (C.radius_pos i)) (half_pos hρ_pos), hr_lt,
    fun _ ⟨t, ht, heq⟩ ↦ heq ▸ hρ_sub (hsub_ball (by simpa [Real.dist_eq] using ht)),
    fun t ht ↦ ⟨hρ_sub (hsub_ball (abs_le.mpr ht)), C.param_mapsTo i (hsub_I ht)⟩, hsub_I⟩

private lemma contDiffOn_dot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω}
    {S : Set X} {v : X → ℝ × ℝ} (τ : ℝ × ℝ) (hv : ContDiffOn ℝ n v S) :
    ContDiffOn ℝ n (fun q ↦ τ.1 * (v q).1 + τ.2 * (v q).2) S :=
  (contDiffOn_const.mul (contDiff_fst.contDiffOn.comp hv (mapsTo_univ _ _))).add
    (contDiffOn_const.mul (contDiff_snd.contDiffOn.comp hv (mapsTo_univ _ _)))

private lemma chartReducedMap_invariant_of_compact {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i : Fin N)
    {V K : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p_s ∈ V) (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ V ∩ C.branchOpen i) {v : (ℝ × ℝ) → (ℝ × ℝ)}
    (hv_cd : ContDiffOn ℝ ∞ v (V ∩ C.curveSet i))
    (hv_zero : ∀ q ∈ C.curveSet i \ K, v q = 0) :
    (∃ δ_c > 0, ∀ δ : ℝ, |δ| < δ_c →
      Set.MapsTo (chartReducedMap C i δ v) (V ∩ C.curveSet i) (V ∩ C.curveSet i) ∧
      ContDiffOn ℝ ∞ (chartReducedMap C i δ v) (V ∩ C.curveSet i)) ∧
    (v p_s = 0 → ∃ δ_b > 0, ∀ δ : ℝ, |δ| < δ_b → ∀ b : Bool,
      Set.MapsTo (chartReducedMap C i δ v) (V ∩ C.halfBranch i b) (V ∩ C.halfBranch i b)) := by
  have hKc_cpt : IsCompact (K ∩ C.curveSet i) := by
    rw [show K ∩ C.curveSet i = K ∩ zeroLocus (F i) from
      Set.ext fun q ↦ ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, (hK_sub h.1).2⟩⟩]
    exact hK_cpt.inter_right (isClosed_singleton.preimage (continuous_evalPlane (F i)))
  let U_I : Set ℝ := Set.Ioo (-C.radius i) (C.radius i) ∩ C.param i ⁻¹' V
  have hU_I_open : IsOpen U_I := isOpen_iff_mem_nhds.mpr fun t ⟨htI, htV⟩ ↦ inter_mem
    (isOpen_Ioo.mem_nhds htI) ((((C.param_contDiff i).continuousOn.continuousWithinAt
      htI).continuousAt (isOpen_Ioo.mem_nhds htI)).preimage_mem_nhds (hV.mem_nhds htV))
  obtain ⟨margin, hmargin_pos, hmargin_sub⟩ := (hKc_cpt.image_of_continuousOn
    (C.continuous_coord i).continuousOn).exists_thickening_subset_open hU_I_open
      fun _ ⟨q, ⟨hqK, hqC⟩, hqeq⟩ ↦ hqeq ▸ ⟨C.coord_mem_Ioo i q hqC,
        by rw [mem_preimage, C.param_coord i q hqC]; exact (hK_sub hqK).1⟩
  obtain ⟨M₀, hM₀⟩ := hKc_cpt.exists_bound_of_continuousOn
    (hv_cd.continuousOn.mono (inter_subset_inter_left _ (hK_sub.trans inter_subset_left)))
  let τ := polyTangentVec (F i) p_s
  let B : ℝ := (|τ.1| + |τ.2|) * max M₀ 0 + 1
  have hB_pos : 0 < B := by positivity
  have hB : ∀ q ∈ K ∩ C.curveSet i, |τ.1 * (v q).1 + τ.2 * (v q).2| < B := fun q hq ↦
    dot_lt_bound τ (v q) ((hM₀ q hq).trans (le_max_left _ _))
  have hstep_m : ∀ δ : ℝ, |δ| < margin / B → ∀ q ∈ K ∩ C.curveSet i,
      C.coord i q + δ * (τ.1 * (v q).1 + τ.2 * (v q).2) ∈ U_I := fun δ hδ q hq ↦
    hmargin_sub (Metric.mem_thickening_iff.mpr ⟨C.coord i q, ⟨q, hq, rfl⟩, by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
      calc |δ| * |τ.1 * (v q).1 + τ.2 * (v q).2| ≤ |δ| * B :=
            mul_le_mul_of_nonneg_left (hB q hq).le (abs_nonneg _)
        _ < (margin / B) * B := mul_lt_mul_of_pos_right hδ hB_pos
        _ = margin := div_mul_cancel₀ _ hB_pos.ne'⟩)
  refine ⟨⟨margin / B, div_pos hmargin_pos hB_pos, fun δ hδ ↦ ?_⟩, fun hv_ps ↦ ?_⟩
  · let ψ : (ℝ × ℝ) → ℝ := fun q ↦ C.coord i q + δ * (τ.1 * (v q).1 + τ.2 * (v q).2)
    have hψ_U : ∀ q ∈ V ∩ C.curveSet i, ψ q ∈ U_I := fun q ⟨hqV, hqC⟩ ↦ by
      by_cases hqK : q ∈ K
      · exact hstep_m δ hδ q ⟨hqK, hqC⟩
      · rw [show ψ q = C.coord i q by simp [ψ, hv_zero q ⟨hqC, hqK⟩]]
        exact ⟨C.coord_mem_Ioo i q hqC, by rwa [mem_preimage, C.param_coord i q hqC]⟩
    have hψ_cd : ContDiffOn ℝ ∞ ψ (V ∩ C.curveSet i) :=
      (((C.contDiffOn_coord_curveSet i).of_le le_top).mono inter_subset_right).add
        (contDiffOn_const.mul (contDiffOn_dot τ hv_cd))
    exact ⟨fun q hq ↦ ⟨(hψ_U q hq).2, C.param_mapsTo i (hψ_U q hq).1⟩, fun q hq ↦
      (((C.param_contDiff i).contDiffAt (isOpen_Ioo.mem_nhds (hψ_U q hq).1)).of_le
        le_top).comp_contDiffWithinAt q (hψ_cd q hq)⟩
  · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU_I_open 0
      ⟨⟨neg_lt_zero.mpr (C.radius_pos i), C.radius_pos i⟩, by simpa [C.param_zero i] using hpV⟩
    let r : ℝ := ρ / 2
    have hr_pos : 0 < r := half_pos hρ_pos
    let φ : ℝ → ℝ := fun t ↦ τ.1 * (v (C.param i t)).1 + τ.2 * (v (C.param i t)).2
    have hφ_cd : ContDiffOn ℝ 1 φ (Metric.ball 0 ρ) :=
      (contDiffOn_dot τ (hv_cd.comp (((C.param_contDiff i).of_le le_top).mono
        fun t ht ↦ (hρ_sub ht).1) fun t ht ↦ ⟨(hρ_sub ht).2, C.param_mapsTo i (hρ_sub ht).1⟩)).of_le
          (by simp)
    have hIcc_ball : Set.Icc (-r) r ⊆ Metric.ball 0 ρ := fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le.mpr ht) (half_lt_self hρ_pos)
    obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hφ_cd.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl).mono hIcc_ball)
    let K_lip : ℝ := max (max L₀ 0) (B / r) + 1
    have hK_lip_pos : 0 < K_lip := by positivity
    have hφ_bound : ∀ q ∈ K ∩ C.curveSet i, |φ (C.coord i q)| ≤ K_lip * |C.coord i q| := by
      intro q ⟨hqK, hqC⟩
      by_cases ht_Icc : C.coord i q ∈ Set.Icc (-r) r
      · have hmv := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le
          (fun x hx ↦ (hφ_cd.differentiableOn (by simp) x (hIcc_ball hx)).differentiableAt
            (Metric.isOpen_ball.mem_nhds (hIcc_ball hx)))
          (fun x hx ↦ (hL₀ x hx).trans (le_max_left L₀ 0))
          ⟨neg_nonpos.mpr hr_pos.le, hr_pos.le⟩ ht_Icc
        rw [show φ 0 = 0 by simp [φ, C.param_zero i, hv_ps], sub_zero, sub_zero,
          Real.norm_eq_abs, Real.norm_eq_abs] at hmv
        exact hmv.trans (mul_le_mul_of_nonneg_right
          ((le_max_left (max L₀ 0) (B / r)).trans (by dsimp [K_lip]; linarith)) (abs_nonneg _))
      · have hr_lt : r < |C.coord i q| := lt_of_not_ge fun h ↦ ht_Icc (abs_le.mp h)
        have hB_q : |φ (C.coord i q)| < B := by
          simpa [φ, C.param_coord i q hqC] using hB q ⟨hqK, hqC⟩
        calc |φ (C.coord i q)| ≤ (B / r) * r := by rw [div_mul_cancel₀ B hr_pos.ne']; exact hB_q.le
          _ ≤ (B / r) * |C.coord i q| := mul_le_mul_of_nonneg_left hr_lt.le (by positivity)
          _ ≤ K_lip * |C.coord i q| :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
                (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)
    refine ⟨min (margin / B) (1 / K_lip),
      lt_min (div_pos hmargin_pos hB_pos) (one_div_pos.mpr hK_lip_pos),
      fun δ hδ b q ⟨hqV, hqhb⟩ ↦ ?_⟩
    have hqC : q ∈ C.curveSet i := (C.halfBranch_eq_inter_open i b ▸ hqhb).1
    by_cases hqK : q ∈ K
    · have hU_mem := hstep_m δ (lt_of_lt_of_le hδ (min_le_left _ _)) q ⟨hqK, hqC⟩
      have hcoord_hb := (C.halfBranch_eq_inter_open i b ▸ hqhb).2
      have hcoord_ne : C.coord i q ≠ 0 := by
        cases b <;>
          simp only [Bool.false_eq_true, ↓reduceIte, mem_preimage, mem_Ioo] at hcoord_hb <;>
          linarith
      have hst : |δ * (τ.1 * (v q).1 + τ.2 * (v q).2)| < |C.coord i q| := by
        rw [abs_mul, show τ.1 * (v q).1 + τ.2 * (v q).2 = φ (C.coord i q) by
          simp [φ, C.param_coord i q hqC]]
        calc |δ| * |φ (C.coord i q)| ≤ |δ| * (K_lip * |C.coord i q|) :=
              mul_le_mul_of_nonneg_left (hφ_bound q ⟨hqK, hqC⟩) (abs_nonneg _)
          _ < (1 / K_lip) * (K_lip * |C.coord i q|) := mul_lt_mul_of_pos_right
              (lt_of_lt_of_le hδ (min_le_right _ _)) (mul_pos hK_lip_pos (abs_pos.mpr hcoord_ne))
          _ = |C.coord i q| := by field_simp [hK_lip_pos.ne']
      rw [abs_lt] at hst; refine ⟨hU_mem.2, _, ?_, rfl⟩
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hcoord_hb ⊢
      · exact ⟨hU_mem.1.1, by linarith [abs_of_neg hcoord_hb.2]⟩
      · exact ⟨by linarith [abs_of_pos hcoord_hb.1], hU_mem.1.2⟩
    · simp [chartReducedMap_apply, hv_zero q ⟨hqC, hqK⟩, C.param_coord i q hqC, hqV, hqhb]

/-- If each branch vector field `v i` is smooth (`C^∞`) on `V ∩ C.curveSet i`, vanishes at `p_s`
on `i ≠ i₀`, and vanishes outside a compact `K i ⊆ V ∩ C.branchOpen i`, then on an open
neighborhood `V' ⊆ V` of `p_s` and small `|δ| < δ₀`, `relaxedReducedMap C i₀ δ v` is an
`IsStratifiedMap` on `fun a ↦ V' ∩ C.relaxedStrata i₀ a`. -/
theorem isStratifiedMap_relaxedReducedMap {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p_s ∈ V) (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ))
    (hv_cd : ∀ i : Fin N, ContDiffOn ℝ ∞ (v i) (V ∩ C.curveSet i))
    (hv_eq : ∀ i ≠ i₀, v i p_s = 0)
    (hv_supp : ∀ i : Fin N, ∃ K : Set (ℝ × ℝ),
      IsCompact K ∧ K ⊆ V ∩ C.branchOpen i ∧ ∀ q ∈ C.curveSet i \ K, v i q = 0) :
    ∃ V' : Set (ℝ × ℝ), IsOpen V' ∧ p_s ∈ V' ∧ V' ⊆ V ∧ ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ →
      IsStratifiedMap (fun a ↦ V' ∩ C.relaxedStrata i₀ a) (relaxedReducedMap C i₀ δ v) := by
  choose K hK_cpt hK_sub hv_zero using hv_supp
  have hinv := fun i : Fin N ↦ chartReducedMap_invariant_of_compact C i hV hpV (hK_cpt i)
    (hK_sub i) (hv_cd i) (hv_zero i)
  choose δ_c hδ_c_pos hδ_c using fun i : Fin N ↦ (hinv i).1
  have h_hb : ∀ i : Fin N, ∃ δ_b > 0, i ≠ i₀ → ∀ δ : ℝ, |δ| < δ_b → ∀ b : Bool,
      Set.MapsTo (chartReducedMap C i δ (v i)) (V ∩ C.halfBranch i b) (V ∩ C.halfBranch i b) :=
    fun i ↦ by
      by_cases hi : i = i₀
      · exact ⟨1, one_pos, fun hne ↦ absurd hi hne⟩
      · obtain ⟨δ_b, hδ_b_pos, hδ_b⟩ := (hinv i).2 (hv_eq i hi); exact ⟨δ_b, hδ_b_pos, fun _ ↦ hδ_b⟩
  choose δ_b hδ_b_pos hδ_b using h_hb
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  refine ⟨V, hV, hpV, Subset.rfl, min (Finset.univ.inf' hne δ_c) (Finset.univ.inf' hne δ_b),
    lt_min ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδ_c_pos i)
      ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδ_b_pos i), fun δ hδ a ↦ ?_⟩
  have hc : ∀ i, |δ| < δ_c i := fun i ↦
    lt_of_lt_of_le hδ ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
  have hb : ∀ i, |δ| < δ_b i := fun i ↦
    lt_of_lt_of_le hδ ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
  rcases a with ⟨⟨i, b⟩, hi⟩ | ⟨⟩
  · exact ⟨hδ_b i hi δ (hb i) b, (hδ_c i δ (hc i)).2.mono (inter_subset_inter_right _
      (by change C.halfBranch i b ⊆ C.curveSet i
          rw [C.halfBranch_eq_inter_open]; exact inter_subset_left))⟩
  · exact hδ_c i₀ δ (hc i₀)

private lemma dampedChartMap_mapsTo_and_contDiffOn {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i : Fin N)
    {V S : Set (ℝ × ℝ)} (hV : IsOpen V) (hS_sub : S ⊆ C.curveSet i)
    {I_tgt : Set ℝ} (hI_sub : I_tgt ⊆ Set.Ioo (-C.radius i) (C.radius i))
    (hS_I : ∀ q ∈ S, C.coord i q ∈ I_tgt) (hparam_S : Set.MapsTo (C.param i) I_tgt S)
    {c : ℝ} (χ : ContDiffBump c) (hball_I : Metric.closedBall c χ.rOut ⊆ I_tgt)
    (hball_V : C.param i '' Metric.closedBall c χ.rOut ⊆ V)
    {margin : ℝ} (hmargin_pos : 0 < margin)
    (hmargin : ∀ t ∈ Metric.ball c χ.rOut, ∀ η : ℝ, |η| < margin → t + η ∈ I_tgt)
    {v : (ℝ × ℝ) → (ℝ × ℝ)} (hv_cd : ContDiffOn ℝ ∞ v (V ∩ C.curveSet i)) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ →
      Set.MapsTo (dampedChartMap C i χ δ v) S S ∧ ContDiffOn ℝ ∞ (dampedChartMap C i χ δ v) S := by
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall c χ.rOut).image_of_continuousOn
    ((C.param_contDiff i).continuousOn.mono (hball_I.trans hI_sub))).exists_bound_of_continuousOn
      (hv_cd.continuousOn.mono (Set.subset_inter hball_V
        fun _ ⟨_, ht, heq⟩ ↦ heq ▸ C.param_mapsTo i (hI_sub (hball_I ht))))
  let τ := polyTangentVec (F i) p_s
  let B : ℝ := (|τ.1| + |τ.2|) * max M₀ 0 + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨margin / B, div_pos hmargin_pos hB_pos, fun δ hδ ↦ ?_⟩
  let ψ : (ℝ × ℝ) → ℝ := fun q ↦ C.coord i q + δ * χ (C.coord i q) * (τ.1 * (v q).1 + τ.2 * (v q).2)
  have hψ_mem : ∀ q ∈ S, ψ q ∈ I_tgt := fun q hqS ↦ by
    by_cases hball : C.coord i q ∈ Metric.ball c χ.rOut
    · have hdot := dot_lt_bound τ (v q) ((hM₀ q ⟨C.coord i q, Metric.ball_subset_closedBall hball,
        C.param_coord i q (hS_sub hqS)⟩).trans (le_max_left M₀ 0))
      have hstep : |δ * χ (C.coord i q) * (τ.1 * (v q).1 + τ.2 * (v q).2)| < margin := by
        rw [abs_mul, abs_mul, abs_of_nonneg χ.nonneg]
        calc |δ| * χ (C.coord i q) * |τ.1 * (v q).1 + τ.2 * (v q).2| ≤ |δ| * 1 * B :=
              mul_le_mul (mul_le_mul_of_nonneg_left χ.le_one (abs_nonneg _)) hdot.le
                (abs_nonneg _) (by positivity)
          _ < (margin / B) * B := by rw [mul_one]; exact mul_lt_mul_of_pos_right hδ hB_pos
          _ = margin := div_mul_cancel₀ _ hB_pos.ne'
      exact hmargin (C.coord i q) hball _ hstep
    · simp [ψ, χ.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using hball), hS_I q hqS]
  have hcoord_sub : ∀ {T : Set (ℝ × ℝ)}, T ⊆ S → ContDiffOn ℝ ∞ (C.coord i) T := fun hTS ↦
    ((C.contDiffOn_coord_curveSet i).of_le le_top).mono (hTS.trans hS_sub)
  refine ⟨fun q hq ↦ hparam_S (hψ_mem q hq), fun q₀ hq₀ ↦ ?_⟩
  by_cases hq₀V : q₀ ∈ V
  · have hcoord_on : ContDiffOn ℝ ∞ (C.coord i) (S ∩ V) := hcoord_sub inter_subset_left
    have hψ_on : ContDiffOn ℝ ∞ ψ (S ∩ V) := hcoord_on.add ((contDiffOn_const.mul
      ((χ.contDiff (n := (⊤ : ℕ∞))).contDiffOn.comp hcoord_on (mapsTo_univ _ _))).mul
        (contDiffOn_dot τ (hv_cd.mono fun _ hq ↦ ⟨hq.2, hS_sub hq.1⟩)))
    exact (((fun q hq ↦ (((C.param_contDiff i).contDiffAt (isOpen_Ioo.mem_nhds
      (hI_sub (hψ_mem q hq.1)))).of_le le_top).comp_contDiffWithinAt q (hψ_on q hq)) :
        ContDiffOn ℝ ∞ (dampedChartMap C i χ δ v) (S ∩ V)) q₀ ⟨hq₀, hq₀V⟩).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin S (hV.mem_nhds hq₀V))
  · let W : Set (ℝ × ℝ) := (C.coord i) ⁻¹' (Metric.closedBall c χ.rOut)ᶜ
    have hq₀W : q₀ ∈ W := fun hm ↦
      hq₀V (hball_V ⟨C.coord i q₀, hm, C.param_coord i q₀ (hS_sub hq₀)⟩)
    have hid_cd : ContDiffOn ℝ ∞ (fun q ↦ C.param i (C.coord i q)) (S ∩ W) := fun q hq ↦
      (((C.param_contDiff i).contDiffAt (isOpen_Ioo.mem_nhds
        (hI_sub (hS_I q hq.1)))).of_le le_top).comp_contDiffWithinAt q
          (hcoord_sub inter_subset_left q hq)
    have hWS : ContDiffOn ℝ ∞ (dampedChartMap C i χ δ v) (S ∩ W) := hid_cd.congr fun q hq ↦ by
      have hnot : ¬ dist (C.coord i q) c ≤ χ.rOut := by simpa [W] using hq.2
      simp [dampedChartMap_apply, χ.zero_of_le_dist (by linarith)]
    exact (hWS q₀ ⟨hq₀, hq₀W⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin S
      (((C.continuous_coord i).isOpen_preimage _
        Metric.isClosed_closedBall.isOpen_compl).mem_nhds hq₀W))

/-- **Stratified-map construction on the relaxed stratification**: for branch vector fields `v`
smooth (`C^∞`) on `V ∩ C.curveSet i`, there exist bump cutoffs `χ`, `r₀ > 0`, and `δ₀ > 0` such
that `dampedRelaxedReducedMap C i₀ χ δ v` is an `IsStratifiedMap` on `C.relaxedStrata i₀` for
all `|δ| < δ₀` while agreeing with `chartReducedMap C i₀ δ (v i₀)` for `|C.coord i₀ q| ≤ r₀/2`. -/
theorem isStratifiedMap_dampedRelaxedReducedMap {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p_s ∈ V) (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ))
    (hv_cd : ∀ i : Fin N, ContDiffOn ℝ ∞ (v i) (V ∩ C.curveSet i)) :
    ∃ (χ : RelaxedIndex N i₀ → ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ r₀ < C.radius i₀ ∧
      (∀ t ∈ Set.Icc (-r₀ / 2) (r₀ / 2), χ (Sum.inr ()) t = 1) ∧
      (∀ t : ℝ, r₀ ≤ |t| → χ (Sum.inr ()) t = 0) ∧
      ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ →
        IsStratifiedMap (C.relaxedStrata i₀) (dampedRelaxedReducedMap C i₀ χ δ v) := by
  choose r hr_pos hr_lt hr_V _ _ using fun i : Fin N ↦ param_preimage_ball C i hV hpV
  let χ_inr : ContDiffBump (0 : ℝ) :=
    ⟨r i₀ / 2, r i₀, half_pos (hr_pos i₀), half_lt_self (hr_pos i₀)⟩
  let χ_inl : ∀ p : {p : Fin N × Bool // p.1 ≠ i₀},
      ContDiffBump (if p.1.2 then r p.1.1 / 2 else -(r p.1.1 / 2)) :=
    fun p ↦ ⟨r p.1.1 / 8, r p.1.1 / 4, by linarith [hr_pos p.1.1], by linarith [hr_pos p.1.1]⟩
  let χ : RelaxedIndex N i₀ → ℝ → ℝ := fun | Sum.inl p => χ_inl p | Sum.inr () => χ_inr
  have h_inr := dampedChartMap_mapsTo_and_contDiffOn C i₀ hV Subset.rfl Subset.rfl
    (C.coord_mem_Ioo i₀) (C.param_mapsTo i₀) χ_inr
    (fun t ht ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at ht
      exact ⟨by linarith [hr_lt i₀], by linarith [hr_lt i₀]⟩)
    (hr_V i₀) (margin := C.radius i₀ - r i₀) (sub_pos.mpr (hr_lt i₀))
    (fun t ht η hη ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      rw [abs_lt] at hη; exact ⟨by linarith, by linarith⟩) (hv_cd i₀)
  have h_inl (p : {p : Fin N × Bool // p.1 ≠ i₀}) : ∃ δ_p > 0, ∀ δ : ℝ, |δ| < δ_p →
      Set.MapsTo (dampedChartMap C p.1.1 (χ (Sum.inl p)) δ (v p.1.1))
        (C.halfBranch p.1.1 p.1.2) (C.halfBranch p.1.1 p.1.2) ∧
      ContDiffOn ℝ ∞ (dampedChartMap C p.1.1 (χ (Sum.inl p)) δ (v p.1.1))
        (C.halfBranch p.1.1 p.1.2) := by
    rcases p with ⟨⟨j, b⟩, hj⟩
    let I_tgt : Set ℝ := if b then Set.Ioo 0 (C.radius j) else Set.Ioo (-C.radius j) 0
    have hI_sub : I_tgt ⊆ Set.Ioo (-C.radius j) (C.radius j) := fun t ht ↦ by
      cases b <;> [exact ⟨ht.1, by linarith [ht.2, C.radius_pos j]⟩;
        exact ⟨by linarith [ht.1, C.radius_pos j], ht.2⟩]
    refine dampedChartMap_mapsTo_and_contDiffOn C j (S := C.halfBranch j b) hV
      (by rw [C.halfBranch_eq_inter_open]; exact inter_subset_left) hI_sub
      (fun _ ⟨t, ht, hteq⟩ ↦ hteq ▸ by rwa [C.coord_param j t (hI_sub ht)])
      (fun t ht ↦ ⟨t, ht, rfl⟩) (χ_inl ⟨(j, b), hj⟩)
      (fun t ht ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht; dsimp [χ_inl] at ht
        cases b <;> simp only [I_tgt, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at ht ⊢ <;>
          constructor <;> linarith [hr_lt j, hr_pos j])
      (Set.Subset.trans (Set.image_mono fun t ht ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht; dsimp [χ_inl] at ht
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> constructor <;>
          linarith [hr_pos j]) (hr_V j)) (margin := r j / 4) (by linarith [hr_pos j])
      (fun t ht η hη ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; rw [abs_lt] at hη; dsimp [χ_inl] at ht
        cases b <;> simp only [I_tgt, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at ht ⊢ <;>
          constructor <;> linarith [hr_lt j, hr_pos j]) (hv_cd j)
  obtain ⟨δ_inr, hδ_inr_pos, hδ_inr⟩ := h_inr
  choose δ_p hδ_p_pos hδ_p using h_inl
  let η : Fin N × Bool → ℝ := fun p ↦ if h : p.1 ≠ i₀ then δ_p ⟨p, h⟩ else δ_inr
  have hne : (Finset.univ : Finset (Fin N × Bool)).Nonempty := ⟨(i₀, true), Finset.mem_univ _⟩
  refine ⟨χ, r i₀, hr_pos i₀, hr_lt i₀,
    fun t ht ↦ χ_inr.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; dsimp [χ_inr]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩),
    fun t ht ↦ χ_inr.zero_of_le_dist (by simpa [Real.dist_eq, sub_zero] using ht),
    min δ_inr (Finset.univ.inf' hne η), lt_min hδ_inr_pos ((Finset.lt_inf'_iff hne).mpr fun p _ ↦
      by dsimp only [η]; split <;> [exact hδ_p_pos _; exact hδ_inr_pos]), fun δ hδ a ↦ ?_⟩
  rcases a with p | ⟨⟩
  · have hle : Finset.univ.inf' hne η ≤ η p.1 := Finset.inf'_le η (Finset.mem_univ p.1)
    have hη_eq : η p.1 = δ_p p := by dsimp only [η]; split <;> [rfl; exact absurd p.2 ‹_›]
    exact hδ_p p δ (lt_of_lt_of_le hδ ((min_le_right _ _).trans (hη_eq ▸ hle)))
  · exact hδ_inr δ (lt_of_lt_of_le hδ (min_le_left _ _))

/-- Local discrete singular canard existence along branch `i₀` via the intermediate value
theorem: requires continuity of `v` only on `V ∩ C.curveSet i₀` for an open neighborhood `V` of
`p_s`, tangency `v p_s ∈ polyTangentLine (F i₀) p_s`, and `v p_s ≠ 0`. -/
theorem prop_singular_canards_discrete_local {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hpV : p_s ∈ V)
    (v : (ℝ × ℝ) → (ℝ × ℝ)) (hv_cont : ContinuousOn v (V ∩ C.curveSet i₀))
    (hv_tan : v p_s ∈ polyTangentLine (F i₀) p_s) (hv_ne : v p_s ≠ 0) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
      ∃ orbit : Fin 3 → ℝ × ℝ,
        orbit 1 = p_s ∧ (∀ k : Fin 3, orbit k ∈ C.curveSet i₀) ∧
        (∀ k : Fin 2, chartReducedMap C i₀ δ v (orbit k.castSucc) = orbit k.succ) ∧
        orbit 0 ≠ p_s ∧ orbit 2 ≠ p_s ∧
        (∃ b : Bool, orbit 0 ∈ C.halfBranch i₀ b ∧ orbit 2 ∈ C.halfBranch i₀ (!b)) := by
  let τ : ℝ × ℝ := polyTangentVec (F i₀) p_s
  let g : ℝ → ℝ := fun t ↦ τ.1 * (v (C.param i₀ t)).1 + τ.2 * (v (C.param i₀ t)).2
  have hτ_ne : τ ≠ 0 := (polyTangentVec_ne_zero_iff (F i₀) p_s).mpr
    (C.polyGrad_ne_zero_of_mem_curveSet (C.mem_curveSet_self i₀))
  have hg0_ne : g 0 ≠ 0 := by
    obtain ⟨c, hc⟩ := (polyTangentLine_def (F i₀) p_s ▸ Submodule.mem_span_singleton).mp hv_tan
    have hnorm_pos : 0 < τ.1 ^ 2 + τ.2 ^ 2 := by
      have hne : τ.1 ≠ 0 ∨ τ.2 ≠ 0 := by contrapose! hτ_ne; exact Prod.ext hτ_ne.1 hτ_ne.2
      rcases hne with h | h <;> positivity
    rw [show g 0 = c * (τ.1 ^ 2 + τ.2 ^ 2) by
      dsimp [g, τ]; rw [C.param_zero i₀, ← hc]; simp [polyTangentVec_def]; ring]
    exact mul_ne_zero (fun hc0 ↦ hv_ne (by rw [← hc, hc0, zero_smul])) hnorm_pos.ne'
  obtain ⟨r₂, hr₂_pos, _, _, hIcc_V, hIcc_Ioo⟩ := param_preimage_ball C i₀ hV hpV
  have hv_Icc : ContinuousOn (fun t ↦ v (C.param i₀ t)) (Set.Icc (-r₂) r₂) :=
    hv_cont.comp ((C.param_contDiff i₀).continuousOn.mono hIcc_Ioo) hIcc_V
  have hg_cont_r₂ : ContinuousOn g (Set.Icc (-r₂) r₂) :=
    (continuousOn_const.mul (continuous_fst.comp_continuousOn hv_Icc)).add
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hv_Icc))
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_ball⟩ := Metric.mem_nhds_iff.mp
    (((hg_cont_r₂.mono Ioo_subset_Icc_self).continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₂_pos, hr₂_pos⟩)).preimage_mem_nhds
        (Metric.ball_mem_nhds (g 0) (half_pos (abs_pos.mpr hg0_ne))))
  let r₁ : ℝ := min r₂ (ρ₂ / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₂_pos (half_pos hρ₂_pos)
  have hr₁_sub_r₂ : Set.Icc (-r₁) r₁ ⊆ Set.Icc (-r₂) r₂ :=
    Set.Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hg_same_sign : ∀ t ∈ Set.Icc (-r₁) r₁, 0 < g t * g 0 ∧ |g t| < (3 / 2) * |g 0| :=
    fun t ht ↦ by
      have habs : |g t - g 0| < |g 0| / 2 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hρ₂_ball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          exact lt_of_le_of_lt (abs_le.mpr ht)
            (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ₂_pos)))
      have hcl := abs_lt.mp habs
      refine ⟨?_, by linarith [abs_sub_abs_le_abs_sub (g t) (g 0)]⟩
      rcases lt_or_gt_of_ne hg0_ne with hneg | hpos
      · exact mul_pos_of_neg_of_neg (by linarith [abs_of_neg hneg]) hneg
      · exact mul_pos (by linarith [abs_of_pos hpos]) hpos
  let δ₀ : ℝ := r₁ / (2 * |g 0|)
  refine ⟨δ₀, div_pos hr₁_pos (mul_pos two_pos (abs_pos.mpr hg0_ne)), fun δ hδ_pos hδ_lt ↦ ?_⟩
  have hδ_ne : δ ≠ 0 := abs_pos.mp hδ_pos
  have hbound : ∀ t ∈ Set.Icc (-r₁) r₁, |δ * g t| < r₁ := fun t ht ↦ by
    rw [abs_mul]
    calc |δ| * |g t| ≤ |δ| * ((3 / 2) * |g 0|) :=
          mul_le_mul_of_nonneg_left (hg_same_sign t ht).2.le (abs_nonneg _)
      _ < δ₀ * ((3 / 2) * |g 0|) :=
          mul_lt_mul_of_pos_right hδ_lt (mul_pos (by norm_num) (abs_pos.mpr hg0_ne))
      _ = (3 / 4) * r₁ := by dsimp [δ₀]; field_simp [abs_ne_zero.mpr hg0_ne]; norm_num
      _ < r₁ := by linarith
  obtain ⟨t₀, ht₀_mem, hφ_t₀⟩ := intermediate_value_Icc (by linarith : -r₁ ≤ r₁)
    (continuousOn_id.add (continuousOn_const.mul (hg_cont_r₂.mono hr₁_sub_r₂)))
    (⟨by linarith [(abs_lt.mp (hbound (-r₁) ⟨le_rfl, by linarith⟩)).2],
      by linarith [(abs_lt.mp (hbound r₁ ⟨by linarith, le_rfl⟩)).1]⟩ :
        (0 : ℝ) ∈ Set.Icc (-r₁ + δ * g (-r₁)) (r₁ + δ * g r₁))
  let t₂ : ℝ := δ * g 0
  have ht₀_Ioo : t₀ ∈ Set.Ioo (-C.radius i₀) (C.radius i₀) := hIcc_Ioo (hr₁_sub_r₂ ht₀_mem)
  have ht₂_Ioo : t₂ ∈ Set.Ioo (-C.radius i₀) (C.radius i₀) :=
    hIcc_Ioo (hr₁_sub_r₂ (abs_le.mp (hbound 0 ⟨by linarith, hr₁_pos.le⟩).le))
  have ht₀_eq : t₀ = -(δ * g t₀) := eq_neg_of_add_eq_zero_left hφ_t₀
  have hgt₀_sign := (hg_same_sign t₀ ht₀_mem).1
  have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ absurd (by linarith [ht₀_eq, h0] : δ * g t₀ = 0)
    (mul_ne_zero hδ_ne fun hg0 ↦ by rw [hg0, zero_mul] at hgt₀_sign; exact lt_irrefl 0 hgt₀_sign)
  have hprod_neg : t₀ * t₂ < 0 := by
    rw [show t₀ * t₂ = -(δ ^ 2 * (g t₀ * g 0)) from
      (congrArg (· * (δ * g 0)) ht₀_eq).trans (by ring)]
    exact neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hδ_ne) hgt₀_sign)
  obtain ⟨b, hb0, hb2⟩ : ∃ b : Bool,
      C.param i₀ t₀ ∈ C.halfBranch i₀ b ∧ C.param i₀ t₂ ∈ C.halfBranch i₀ (!b) := by
    rcases lt_or_gt_of_ne ht₀_ne with ht₀_neg | ht₀_pos
    · exact ⟨false, ⟨t₀, ⟨ht₀_Ioo.1, ht₀_neg⟩, rfl⟩, ⟨t₂, ⟨by
        by_contra hle; linarith [mul_nonneg_of_nonpos_of_nonpos ht₀_neg.le (not_lt.mp hle)],
        ht₂_Ioo.2⟩, rfl⟩⟩
    · exact ⟨true, ⟨t₀, ⟨ht₀_pos, ht₀_Ioo.2⟩, rfl⟩, ⟨t₂, ⟨ht₂_Ioo.1, by
        by_contra hle; linarith [mul_nonneg ht₀_pos.le (not_lt.mp hle)]⟩, rfl⟩⟩
  have h0_coord : C.coord i₀ p_s = 0 := (congrArg (C.coord i₀) (C.param_zero i₀)).symm.trans
    (C.coord_param i₀ 0 ⟨neg_lt_zero.mpr (C.radius_pos i₀), C.radius_pos i₀⟩)
  refine ⟨![C.param i₀ t₀, p_s, C.param i₀ t₂], rfl,
    fun k ↦ by fin_cases k; exacts [C.param_mapsTo i₀ ht₀_Ioo, C.mem_curveSet_self i₀,
      C.param_mapsTo i₀ ht₂_Ioo],
    fun k ↦ by
      fin_cases k
      · change chartReducedMap C i₀ δ v (C.param i₀ t₀) = p_s
        rw [chartReducedMap_apply, C.coord_param i₀ t₀ ht₀_Ioo]
        exact (congrArg (C.param i₀) hφ_t₀).trans (C.param_zero i₀)
      · change chartReducedMap C i₀ δ v p_s = C.param i₀ t₂
        rw [chartReducedMap_apply, h0_coord, zero_add]; dsimp [t₂, g, τ]; rw [C.param_zero i₀],
    fun h ↦ ht₀_ne
      ((C.coord_param i₀ t₀ ht₀_Ioo).symm.trans ((congrArg (C.coord i₀) h).trans h0_coord)),
    fun h ↦ mul_ne_zero hδ_ne hg0_ne ((C.coord_param i₀ t₂ ht₂_Ioo).symm.trans
      ((congrArg (C.coord i₀) h).trans h0_coord)), b, hb0, hb2⟩

/-- **Discrete singular canard existence for an abstract stratified map** (`discussion.tex:26-28`):
if `M` is a stratified map on `C.relaxedStrata i₀` (smooth and stratum-invariant on every stratum)
such that `M (Sum.inr ()) p_s ≠ p_s` and on some chart interval `[-r₁, r₁] ⊆ (-C.radius i₀,
C.radius i₀)` the coordinate displacement satisfies
`|C.coord i₀ (M (Sum.inr ()) (C.param i₀ t)) - t| < r₁`, then `M (Sum.inr ())` admits a discrete
singular canard through `p_s` along `C.curveSet i₀` crossing between opposite half-branches. -/
theorem prop_singular_canards_discrete {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N)
    (M : RelaxedIndex N i₀ → (ℝ × ℝ) → (ℝ × ℝ))
    (hM_strat : IsStratifiedMap (C.relaxedStrata i₀) M) (hM_ne : M (Sum.inr ()) p_s ≠ p_s)
    (hM_step : ∃ r₁ ∈ Set.Ioo 0 (C.radius i₀),
      ∀ t ∈ Set.Icc (-r₁) r₁, |C.coord i₀ (M (Sum.inr ()) (C.param i₀ t)) - t| < r₁) :
    IsDiscreteSingularCanard (C.curveSet i₀) p_s (M (Sum.inr ())) := by
  obtain ⟨hM_maps, hM_cd⟩ := hM_strat (Sum.inr ())
  obtain ⟨r₁, hr₁, hbound⟩ := hM_step
  have hIcc_Ioo : Set.Icc (-r₁) r₁ ⊆ Set.Ioo (-C.radius i₀) (C.radius i₀) := fun t ht ↦
    ⟨by linarith [ht.1, hr₁.2], by linarith [ht.2, hr₁.2]⟩
  let f : ℝ → ℝ := fun t ↦ C.coord i₀ (M (Sum.inr ()) (C.param i₀ t))
  have hf_cont : ContinuousOn f (Set.Icc (-r₁) r₁) := (C.continuous_coord i₀).comp_continuousOn
    (hM_cd.continuousOn.comp ((C.param_contDiff i₀).continuousOn.mono hIcc_Ioo)
      fun t ht ↦ C.param_mapsTo i₀ (hIcc_Ioo ht))
  have hm_mem : M (Sum.inr ()) p_s ∈ C.curveSet i₀ := hM_maps (C.mem_curveSet_self i₀)
  have hf0_eq : f 0 = C.coord i₀ (M (Sum.inr ()) p_s) := by simp [f, C.param_zero i₀]
  have hf0_ne : f 0 ≠ 0 := fun h0 ↦ hM_ne <|
    (C.param_coord i₀ _ hm_mem).symm.trans (by rw [← hf0_eq, h0, C.param_zero i₀])
  have hf0_Ioo : f 0 ∈ Set.Ioo (-C.radius i₀) (C.radius i₀) := by
    have h := abs_lt.mp (by simpa [f] using hbound 0 ⟨neg_nonpos.mpr hr₁.1.le, hr₁.1.le⟩)
    exact hIcc_Ioo ⟨h.1.le, h.2.le⟩
  have mk_canard : ∀ {t₀ : ℝ} {b : Bool}, t₀ ∈ Set.Ioo (-C.radius i₀) (C.radius i₀) → f t₀ = 0 →
      C.param i₀ t₀ ∈ C.halfBranch i₀ b → M (Sum.inr ()) p_s ∈ C.halfBranch i₀ (!b) →
      IsDiscreteSingularCanard (C.curveSet i₀) p_s (M (Sum.inr ())) := fun {t₀ b} ht₀ hft₀ h0 hb2 ↦
    isDiscreteSingularCanard_of_halfBranch C i₀ (M (Sum.inr ()))
      ![C.param i₀ t₀, p_s, M (Sum.inr ()) p_s] rfl
      (fun k ↦ by fin_cases k; exacts [C.param_mapsTo i₀ ht₀, C.mem_curveSet_self i₀, hm_mem])
      (fun k ↦ by
        fin_cases k
        · exact (C.param_coord i₀ _ (hM_maps (C.param_mapsTo i₀ ht₀))).symm.trans
            (by change C.param i₀ (f t₀) = p_s; rw [hft₀, C.param_zero i₀])
        · rfl) h0 hb2
  rcases lt_or_gt_of_ne hf0_ne with hf0_neg | hf0_pos
  · have hfr₁ : 0 < f r₁ := by
      have h := (abs_lt.mp (hbound r₁ ⟨by linarith [hr₁.1], le_rfl⟩)).1; dsimp [f] at h ⊢; linarith
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc hr₁.1.le
      (hf_cont.mono (Set.Icc_subset_Icc_left (by linarith [hr₁.1]))) ⟨hf0_neg.le, hfr₁.le⟩
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ hf0_ne (by simpa [← h0] using ht₀_eq)
    exact mk_canard (b := true)
      ⟨lt_trans (neg_lt_zero.mpr (C.radius_pos i₀)) ht₀_pos, lt_of_le_of_lt ht₀.2 hr₁.2⟩
      ht₀_eq ⟨t₀, ⟨ht₀_pos, lt_of_le_of_lt ht₀.2 hr₁.2⟩, rfl⟩
      ⟨f 0, ⟨hf0_Ioo.1, hf0_neg⟩, by rw [hf0_eq, C.param_coord i₀ _ hm_mem]⟩
  · have hfnr₁ : f (-r₁) < 0 := by
      have h := (abs_lt.mp (hbound (-r₁) ⟨le_rfl, by linarith [hr₁.1]⟩)).2
      dsimp [f] at h ⊢; linarith
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc (neg_nonpos.mpr hr₁.1.le)
      (hf_cont.mono (Set.Icc_subset_Icc_right hr₁.1.le)) ⟨hfnr₁.le, hf0_pos.le⟩
    have ht₀_neg : t₀ < 0 := lt_of_le_of_ne ht₀.2 fun h0 ↦ hf0_ne (by simpa [h0] using ht₀_eq)
    exact mk_canard (b := false)
      ⟨lt_of_lt_of_le (neg_lt_neg hr₁.2) ht₀.1, lt_trans ht₀_neg (C.radius_pos i₀)⟩
      ht₀_eq ⟨t₀, ⟨lt_of_lt_of_le (neg_lt_neg hr₁.2) ht₀.1, ht₀_neg⟩, rfl⟩
      ⟨f 0, ⟨hf0_pos, hf0_Ioo.2⟩, by rw [hf0_eq, C.param_coord i₀ _ hm_mem]⟩

/-- **Chart-based Euler discrete singular canard existence** (`discussion.tex:26-28`): for any
vector field `v` continuous on `C.curveSet i₀` with `v p_s ∈ polyTangentLine (F i₀) p_s` and
`v p_s ≠ 0`, there exists `δ₀ > 0` such that for all `0 < |δ| < δ₀`, `chartReducedMap C i₀ δ v`
admits a discrete singular canard through `p_s` along `C.curveSet i₀` connecting opposite
half-branches. -/
theorem prop_singular_canards_chartReducedMap {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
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
  obtain ⟨orbit, h1, hmem, hstep, h0, h2, b, hb0, hb2⟩ := hcan δ hδ_pos hδ_lt
  exact ⟨isDiscreteSingularCanard_of_halfBranch C i₀ (chartReducedMap C i₀ δ v)
    orbit h1 hmem hstep hb0 hb2, orbit, h1, hmem, hstep, h0, h2, b, hb0, hb2⟩

private noncomputable def discreteFiberProj (F_i : MvPolynomial (Fin 2) ℝ)
    (w v : (ℝ × ℝ) → (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ × ℝ :=
  v q - (evalPlaneDeriv F_i q (v q) / evalPlaneDeriv F_i q (w q)) • w q

private lemma evalPlaneDeriv_contDiffOn {F_i : MvPolynomial (Fin 2) ℝ} {n : ℕ∞ω}
    {V : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ × ℝ} (hf : ContDiffOn ℝ n f V) :
    ContDiffOn ℝ n (fun q ↦ evalPlaneDeriv F_i q (f q)) V := by
  rw [show (fun q ↦ evalPlaneDeriv F_i q (f q)) =
      (fun q ↦ evalPlane q (MvPolynomial.pderiv 0 F_i)) * (Prod.fst ∘ f) +
      (fun q ↦ evalPlane q (MvPolynomial.pderiv 1 F_i)) * (Prod.snd ∘ f) from
    funext fun q ↦ by simp [evalPlaneDeriv_apply]]
  exact ((contDiff_evalPlane _ n).contDiffOn.mul (contDiff_fst.contDiffOn.comp hf
    (mapsTo_univ _ _))).add ((contDiff_evalPlane _ n).contDiffOn.mul
      (contDiff_snd.contDiffOn.comp hf (mapsTo_univ _ _)))

private lemma contDiffOn_discreteFiberProj {F_i : MvPolynomial (Fin 2) ℝ} {n : ℕ∞ω}
    {V : Set (ℝ × ℝ)} {w X₁ : (ℝ × ℝ) → (ℝ × ℝ)}
    (hw : ContDiffOn ℝ n w V) (hX₁ : ContDiffOn ℝ n X₁ V)
    (hdenom : ∀ q ∈ V, evalPlaneDeriv F_i q (w q) ≠ 0) :
    ContDiffOn ℝ n (discreteFiberProj F_i w X₁) V :=
  hX₁.sub (((evalPlaneDeriv_contDiffOn hX₁).div (evalPlaneDeriv_contDiffOn hw) hdenom).smul hw)

private lemma discreteFiberProj_spec {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) (X₀ : PlanarPolyVF)
    (A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    {w X₁ : (ℝ × ℝ) → (ℝ × ℝ)} {U₀ V : Set (ℝ × ℝ)} (hVU₀ : V ⊆ U₀)
    (hdenom : ∀ q ∈ V, evalPlaneDeriv (F i₀) q (w q) ≠ 0)
    (hwedge : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    discreteFiberProj (F i₀) w X₁ p_s = X₁ p_s ∧
    ∀ q ∈ V ∩ C.curveSet i₀, discreteFiberProj (F i₀) w X₁ q ∈ polyTangentLine (F i₀) q ∧
      (q ≠ p_s → X₁ q - discreteFiberProj (F i₀) w X₁ q ∈
        LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap) := by
  have hgrad_ps := C.polyGrad_ne_zero_of_mem_curveSet (C.mem_curveSet_self i₀)
  have hd0 : evalPlaneDeriv (F i₀) p_s (X₁ p_s) = 0 := by
    simpa [evalPlaneDeriv_apply] using (mem_polyTangentLine_iff hgrad_ps (X₁ p_s)).mp
      ((wedge2_polyTangentVec_eq_zero_iff hgrad_ps (X₁ p_s)).mp hwedge)
  refine ⟨by simp [discreteFiberProj, hd0], fun q ⟨hqV, hqc⟩ ↦ ?_⟩
  have hden_ne := hdenom q hqV
  have hder_vq : evalPlaneDeriv (F i₀) q (discreteFiberProj (F i₀) w X₁ q) = 0 := by
    simp only [discreteFiberProj]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hden_ne, sub_self]
  refine ⟨(mem_polyTangentLine_iff (C.polyGrad_ne_zero_of_mem_curveSet hqc) _).mpr
    (by simpa [evalPlaneDeriv_apply] using hder_vq), fun hqp ↦ ?_⟩
  obtain ⟨c, hc, hcw⟩ := halign q ⟨⟨hVU₀ hqV, hqc⟩, hqp⟩
  refine ⟨((evalPlaneDeriv (F i₀) q (X₁ q) / evalPlaneDeriv (F i₀) q (w q)) /
    (c * evalPlaneDeriv (F i₀) q (w q))) • w q, ?_⟩
  change fderiv ℝ X₀.eval q _ = X₁ q - discreteFiberProj (F i₀) w X₁ q
  rw [fderiv_planarPolyVF_eval_of_common_factor hA hB hqc.1, hcw, smul_smul,
    show X₁ q - discreteFiberProj (F i₀) w X₁ q = (evalPlaneDeriv (F i₀) q (X₁ q) /
      evalPlaneDeriv (F i₀) q (w q)) • w q by dsimp only [discreteFiberProj]; abel]
  congr 1; rw [map_smul, smul_eq_mul]; field_simp [hc, hden_ne]

private lemma prop_mult_discrete_core {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) (X₀ : PlanarPolyVF)
    (A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    (w X₁ : (ℝ × ℝ) → (ℝ × ℝ)) {U₀ U₁ : Set (ℝ × ℝ)}
    (hU₁ : IsOpen U₁) (hpU₁ : p_s ∈ U₁) (hU₁_sub : U₁ ⊆ U₀)
    (hw_cont : ContinuousOn w U₁) (hX₁_cont : ContinuousOn X₁ U₁)
    (hfast : evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0) (hX₁_ne : X₁ p_s ≠ 0)
    (hwedge : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    let v := discreteFiberProj (F i₀) w X₁
    ∃ V : Set (ℝ × ℝ), V ⊆ U₁ ∧ IsOpen V ∧ p_s ∈ V ∧
      (∀ q ∈ V, evalPlaneDeriv (F i₀) q (w q) ≠ 0) ∧ v p_s = X₁ p_s ∧
      (∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q ∧
        (q ≠ p_s → X₁ q - v q ∈ LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap)) ∧
      ∃ δ₀ > 0, (∀ δ : ℝ, |δ| < δ₀ →
        Set.MapsTo (chartReducedMap C i₀ δ v) (V ∩ C.curveSet i₀) (C.curveSet i₀) ∧
        ∀ (n : ℕ∞ω) (W : Set (ℝ × ℝ)), W ⊆ V → ContDiffOn ℝ n v (W ∩ C.curveSet i₀) →
          ContDiffOn ℝ n (chartReducedMap C i₀ δ v) (W ∩ C.curveSet i₀)) ∧
      (∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
        IsDiscreteSingularCanard (C.curveSet i₀) p_s (chartReducedMap C i₀ δ v)) := by
  intro v
  obtain ⟨U₂, hU₂_sub, hU₂_open, hpU₂⟩ := mem_nhds_iff.mp
    ((((evalPlaneDeriv_contDiffOn (F_i := F i₀) (contDiffOn_zero.mpr hw_cont)).continuousOn p_s
      hpU₁).continuousAt (hU₁.mem_nhds hpU₁)).eventually_ne hfast)
  have hdenom : ∀ q ∈ U₁ ∩ U₂, evalPlaneDeriv (F i₀) q (w q) ≠ 0 := fun q hq ↦ hU₂_sub hq.2
  have hv_cont : ContinuousOn v ((U₁ ∩ U₂) ∩ C.curveSet i₀) :=
    ((contDiffOn_discreteFiberProj (contDiffOn_zero.mpr (hw_cont.mono inter_subset_left))
      (contDiffOn_zero.mpr (hX₁_cont.mono inter_subset_left)) hdenom).continuousOn).mono
        inter_subset_left
  obtain ⟨V, hV_open, hpV, hV_sub, δ₁, hδ₁_pos, hchart⟩ :=
    chartReducedMap_core C i₀ (hU₁.inter hU₂_open) ⟨hpU₁, hpU₂⟩ hv_cont
  obtain ⟨hv_ps, hspec⟩ := discreteFiberProj_spec C i₀ X₀ A₁ B₁ hA hB
    (fun _ hq ↦ hU₁_sub (hV_sub hq).1) (fun q hq ↦ hdenom q (hV_sub hq)) hwedge halign
  have htan : v p_s ∈ polyTangentLine (F i₀) p_s := by
    change discreteFiberProj (F i₀) w X₁ p_s ∈ _; rw [hv_ps]
    exact (wedge2_polyTangentVec_eq_zero_iff
      (C.polyGrad_ne_zero_of_mem_curveSet (C.mem_curveSet_self i₀)) (X₁ p_s)).mp hwedge
  have hv_ne : v p_s ≠ 0 := by
    change discreteFiberProj (F i₀) w X₁ p_s ≠ 0; rw [hv_ps]; exact hX₁_ne
  obtain ⟨δ₂, hδ₂_pos, hcan⟩ := prop_singular_canards_discrete_local C i₀ hV_open hpV v
    (hv_cont.mono (inter_subset_inter_left _ hV_sub)) htan hv_ne
  exact ⟨V, hV_sub.trans inter_subset_left, hV_open, hpV, fun q hq ↦ hdenom q (hV_sub hq),
    hv_ps, hspec, min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos,
    fun δ hδ ↦ hchart δ (lt_of_lt_of_le hδ (min_le_left _ _)), fun δ hδ_pos hδ_lt ↦
      let ⟨orbit, h1, hmem, hstep, _, _, _, hb0, hb2⟩ :=
        hcan δ hδ_pos (lt_of_lt_of_le hδ_lt (min_le_right _ _))
      isDiscreteSingularCanard_of_halfBranch C i₀ _ orbit h1 hmem hstep hb0 hb2⟩

/-- **Discrete tangency condition (`ContDiffOn ℝ ∞` version with normalized fast direction `w`)**
(`discussion.tex:28`): under `C^∞` regularity of `w` and `X₁` on `U₀` and fast-foliation
transversality `evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0`, the oblique projection `v` of `X₁` along
`w` is `C^∞` near `p_s`, equals `X₁ p_s` at `p_s`, makes `chartReducedMap C i₀ δ v` `C^∞` and
`C.curveSet i₀`-invariant on `V ∩ C.curveSet i₀`, and yields a discrete singular canard. -/
theorem prop_mult_discrete_sharp {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) (X₀ : PlanarPolyVF)
    (A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    (w X₁ : (ℝ × ℝ) → (ℝ × ℝ)) {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hw_cd : ContDiffOn ℝ ∞ w U₀) (hX₁_cd : ContDiffOn ℝ ∞ X₁ U₀)
    (hfast : evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0) (hX₁_ne : X₁ p_s ≠ 0)
    (hwedge : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    let v : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦
      X₁ q - (evalPlaneDeriv (F i₀) q (X₁ q) / evalPlaneDeriv (F i₀) q (w q)) • w q
    ∃ V : Set (ℝ × ℝ), V ⊆ U₀ ∧ IsOpen V ∧ p_s ∈ V ∧ ContDiffOn ℝ ∞ v V ∧ v p_s = X₁ p_s ∧
      (∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q ∧
        (q ≠ p_s → X₁ q - v q ∈ LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap)) ∧
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
        ContDiffOn ℝ ∞ (chartReducedMap C i₀ δ v) (V ∩ C.curveSet i₀) ∧
        Set.MapsTo (chartReducedMap C i₀ δ v) (V ∩ C.curveSet i₀) (C.curveSet i₀) ∧
        IsDiscreteSingularCanard (C.curveSet i₀) p_s (chartReducedMap C i₀ δ v) := by
  obtain ⟨V, hV_sub, hV_open, hpV, hdenom, hv_ps, hspec, δ₀, hδ₀, hchart, hcan⟩ :=
    prop_mult_discrete_core C i₀ X₀ A₁ B₁ hA hB w X₁ hU₀ hpU₀ Subset.rfl
      hw_cd.continuousOn hX₁_cd.continuousOn hfast hX₁_ne hwedge halign
  have hv_cdV : ContDiffOn ℝ ∞ (discreteFiberProj (F i₀) w X₁) V :=
    contDiffOn_discreteFiberProj (hw_cd.mono hV_sub) (hX₁_cd.mono hV_sub) hdenom
  exact ⟨V, hV_sub, hV_open, hpV, hv_cdV, hv_ps, hspec, δ₀, hδ₀, fun δ hδ_pos hδ_lt ↦
    ⟨(hchart δ hδ_lt).2 ∞ V Subset.rfl (hv_cdV.mono inter_subset_left),
      (hchart δ hδ_lt).1, hcan δ hδ_pos hδ_lt⟩⟩

private lemma exists_open_nhd_contDiffOn_nat_discrete {n : ℕ} {f : (ℝ × ℝ) → (ℝ × ℝ)}
    {p_s : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f p_s) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p_s ∈ U ∧ ContDiffOn ℝ n f U := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := (hf.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
  obtain ⟨U, hUu, hU_open, hpU⟩ := mem_nhds_iff.mp hu_nhds
  exact ⟨U, hU_open, hpU, hu_cd.mono hUu⟩

/-- **Discrete tangency condition (`ContDiffAt ℝ ∞` version with normalized fast direction `w`)**
(`discussion.tex:28`, discrete analogue of Lemma 2.11): for pointwise `C^∞` `w, X₁` at `p_s` with
fast-foliation transversality, on an open neighborhood `V ⊆ U₀` of `p_s`, for every `n : ℕ`
there exists `V_n ⊆ V` on which `v` and `chartReducedMap C i₀ δ v` are `C^n`, while
`chartReducedMap C i₀ δ v` is `C.curveSet i₀`-invariant on `V ∩ C.curveSet i₀` and yields a
discrete singular canard for all `0 < |δ| < δ₀`. -/
theorem lm_condition_discrete {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) (X₀ : PlanarPolyVF)
    (A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    (w X₁ : (ℝ × ℝ) → (ℝ × ℝ)) {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hw_cd : ContDiffAt ℝ ∞ w p_s) (hX₁_cd : ContDiffAt ℝ ∞ X₁ p_s)
    (hfast : evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0) (hX₁_ne : X₁ p_s ≠ 0)
    (hwedge : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    let v : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦
      X₁ q - (evalPlaneDeriv (F i₀) q (X₁ q) / evalPlaneDeriv (F i₀) q (w q)) • w q
    ∃ V : Set (ℝ × ℝ), V ⊆ U₀ ∧ IsOpen V ∧ p_s ∈ V ∧
      (∀ n : ℕ, ∃ V_n : Set (ℝ × ℝ), V_n ⊆ V ∧ IsOpen V_n ∧ p_s ∈ V_n ∧ ContDiffOn ℝ n v V_n) ∧
      v p_s = X₁ p_s ∧
      (∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q ∧
        (q ≠ p_s → X₁ q - v q ∈ LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap)) ∧
      ∃ δ₀ > 0, (∀ n : ℕ, ∃ V_n : Set (ℝ × ℝ), V_n ⊆ V ∧ IsOpen V_n ∧ p_s ∈ V_n ∧
          ∀ δ : ℝ, |δ| < δ₀ → ContDiffOn ℝ n (chartReducedMap C i₀ δ v) (V_n ∩ C.curveSet i₀)) ∧
        (∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
          Set.MapsTo (chartReducedMap C i₀ δ v) (V ∩ C.curveSet i₀) (C.curveSet i₀) ∧
          IsDiscreteSingularCanard (C.curveSet i₀) p_s (chartReducedMap C i₀ δ v)) := by
  obtain ⟨Uw, hUw_open, hpUw, hw_cd0⟩ := exists_open_nhd_contDiffOn_nat_discrete (n := 0) hw_cd
  obtain ⟨UX, hUX_open, hpUX, hX₁_cd0⟩ := exists_open_nhd_contDiffOn_nat_discrete (n := 0) hX₁_cd
  obtain ⟨V, hV_sub, hV_open, hpV, hdenom, hv_ps, hspec, δ₀, hδ₀, hchart, hcan⟩ :=
    prop_mult_discrete_core C i₀ X₀ A₁ B₁ hA hB w X₁
      ((hU₀.inter hUw_open).inter hUX_open) ⟨⟨hpU₀, hpUw⟩, hpUX⟩ (fun _ hq ↦ hq.1.1)
      (hw_cd0.continuousOn.mono fun _ hq ↦ hq.1.2)
      (hX₁_cd0.continuousOn.mono fun _ hq ↦ hq.2) hfast hX₁_ne hwedge halign
  have hVn (n : ℕ) : ∃ V_n : Set (ℝ × ℝ), V_n ⊆ V ∧ IsOpen V_n ∧ p_s ∈ V_n ∧
      ContDiffOn ℝ n (discreteFiberProj (F i₀) w X₁) V_n ∧ ∀ δ : ℝ, |δ| < δ₀ →
        ContDiffOn ℝ n (chartReducedMap C i₀ δ (discreteFiberProj (F i₀) w X₁))
          (V_n ∩ C.curveSet i₀) := by
    obtain ⟨Uwn, hUwn_open, hpUwn, hw_cdn⟩ := exists_open_nhd_contDiffOn_nat_discrete (n := n) hw_cd
    obtain ⟨UXn, hUXn_open, hpUXn, hX₁_cdn⟩ :=
      exists_open_nhd_contDiffOn_nat_discrete (n := n) hX₁_cd
    have hv_n := contDiffOn_discreteFiberProj (V := V ∩ Uwn ∩ UXn)
      (hw_cdn.mono fun _ hq ↦ hq.1.2) (hX₁_cdn.mono fun _ hq ↦ hq.2) (fun q hq ↦ hdenom q hq.1.1)
    exact ⟨V ∩ Uwn ∩ UXn, fun _ hq ↦ hq.1.1, (hV_open.inter hUwn_open).inter hUXn_open,
      ⟨⟨hpV, hpUwn⟩, hpUXn⟩, hv_n, fun δ hδ ↦
        (hchart δ hδ).2 n (V ∩ Uwn ∩ UXn) (fun _ hq ↦ hq.1.1) (hv_n.mono inter_subset_left)⟩
  exact ⟨V, fun _ hq ↦ (hV_sub hq).1.1, hV_open, hpV,
    fun n ↦ let ⟨V_n, h1, h2, h3, h4, _⟩ := hVn n; ⟨V_n, h1, h2, h3, h4⟩, hv_ps, hspec,
    δ₀, hδ₀, fun n ↦ let ⟨V_n, h1, h2, h3, _, h5⟩ := hVn n; ⟨V_n, h1, h2, h3, h5⟩,
    fun δ hδ_pos hδ_lt ↦ ⟨(hchart δ hδ_lt).1, hcan δ hδ_pos hδ_lt⟩⟩

/-- `ContDiffOn ℝ ∞` version of `lm_condition_discrete`. -/
theorem lm_condition_discrete_contDiffOn {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) (X₀ : PlanarPolyVF)
    (A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F i₀ * A₁) (hB : X₀.B = F i₀ * B₁)
    (w X₁ : (ℝ × ℝ) → (ℝ × ℝ)) {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hw_cd : ContDiffOn ℝ ∞ w U₀) (hX₁_cd : ContDiffOn ℝ ∞ X₁ U₀)
    (hfast : evalPlaneDeriv (F i₀) p_s (w p_s) ≠ 0) (hX₁_ne : X₁ p_s ≠ 0)
    (hwedge : wedge2 (X₁ p_s) (polyTangentVec (F i₀) p_s) = 0)
    (halign : ∀ q ∈ ((U₀ ∩ C.curveSet i₀) \ {p_s}),
      ∃ c : ℝ, c ≠ 0 ∧ (evalPlane q A₁, evalPlane q B₁) = c • w q) :
    let v : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦
      X₁ q - (evalPlaneDeriv (F i₀) q (X₁ q) / evalPlaneDeriv (F i₀) q (w q)) • w q
    ∃ V : Set (ℝ × ℝ), V ⊆ U₀ ∧ IsOpen V ∧ p_s ∈ V ∧ ContDiffOn ℝ ∞ v V ∧ v p_s = X₁ p_s ∧
      (∀ q ∈ V ∩ C.curveSet i₀, v q ∈ polyTangentLine (F i₀) q ∧
        (q ≠ p_s → X₁ q - v q ∈ LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap)) ∧
      ∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
        ContDiffOn ℝ ∞ (chartReducedMap C i₀ δ v) (V ∩ C.curveSet i₀) ∧
        Set.MapsTo (chartReducedMap C i₀ δ v) (V ∩ C.curveSet i₀) (C.curveSet i₀) ∧
        IsDiscreteSingularCanard (C.curveSet i₀) p_s (chartReducedMap C i₀ δ v) :=
  prop_mult_discrete_sharp C i₀ X₀ A₁ B₁ hA hB w X₁ hU₀ hpU₀ hw_cd hX₁_cd
    hfast hX₁_ne hwedge halign

/-! ### 4. Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Positive non-degenerate witness for `abs_normalMultiplier_ne_one_iff`: on `X₀ = (x y, 0)`
(`F_i = x`, `A₁ = y`, `B₁ = 0`) at `q = (0, -2)` with `δ = 1 / 2`, we have `|δ * μ| = 1 < 2`,
`μ = -2 ≠ 0`, and `|normalMultiplier F_i A₁ B₁ (1 / 2) q| = 0 ≠ 1`. -/
theorem positive_normalMultiplier_witness :
    let F_i : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let A₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let B₁ : MvPolynomial (Fin 2) ℝ := 0
    let q : ℝ × ℝ := (0, -2)
    let δ : ℝ := 1 / 2
    δ ≠ 0 ∧ |δ * evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁)| < 2 ∧
    evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁) ≠ 0 ∧
    |normalMultiplier F_i A₁ B₁ δ q| ≠ 1 := by
  intro F_i A₁ B₁ q δ
  have hder : evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁) = -2 := by
    simp [F_i, A₁, B₁, q, evalPlaneDeriv_apply, polyGrad_X_zero]
  have hstep : |δ * evalPlaneDeriv F_i q (evalPlane q A₁, evalPlane q B₁)| < 2 := by
    rw [hder]; norm_num [δ]
  exact ⟨by norm_num [δ], hstep, by rw [hder]; norm_num,
    (abs_normalMultiplier_ne_one_iff F_i A₁ B₁ (by norm_num [δ]) hstep).mpr
      (by rw [hder]; norm_num)⟩

private lemma mk_origin_chart {N : ℕ} (F : Fin N → MvPolynomial (Fin 2) ℝ) {g : Fin N → ℝ × ℝ}
    (hzero : ∀ i : Fin N, evalPlane (0, 0) (F i) = 0)
    (hgrad : ∀ i : Fin N, ∀ q : ℝ × ℝ, polyGrad (F i) q = g i) (hg_ne : ∀ i : Fin N, g i ≠ 0)
    (hinter : ∀ i j : Fin N, i ≠ j → ∀ q, evalPlane q (F i) = 0 → evalPlane q (F j) = 0 →
      q = (0, 0)) : Nonempty (LocalTransverseChart F (0, 0)) :=
  exists_localTransverseChart F isOpen_univ (Set.mem_univ (0, 0)) hzero
    (fun i ↦ by rw [hgrad]; exact hg_ne i) (fun i ↦ by
      ext q; simp only [subset_univ, inf_of_le_left, mem_singularLocus, mem_empty_iff_false,
        iff_false, not_and]; rintro _ hq; rw [hgrad] at hq; exact hg_ne i hq)
    (fun i j hij ↦ by
      ext q; simp only [mem_inter_iff, mem_zeroLocus, mem_univ, and_true, mem_singleton_iff]
      exact ⟨fun ⟨hi, hj⟩ ↦ hinter i j hij q hi hj, fun h ↦ h ▸ ⟨hzero i, hzero j⟩⟩)

/-- Unconditional joint-hypothesis witness for `lm_condition_discrete_contDiffOn` (and
`lm_condition_discrete`) on `X₀(x, y) = (x (y - x), 0)`, `X₁(x, y) = (0, 1)` at `(0, 0)`. -/
theorem twoBranch_exists_discrete_singularCanard :
    let F : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0]
    let X₁ : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (0, 1)
    let w : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (1, 0)
    ∃ (C : LocalTransverseChart F (0, 0)) (V : Set (ℝ × ℝ)),
      V ⊆ Set.univ ∧ IsOpen V ∧ (0, 0) ∈ V ∧ ∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
        let v := fun q ↦
          X₁ q - (evalPlaneDeriv (F 0) q (X₁ q) / evalPlaneDeriv (F 0) q (w q)) • w q
        ContDiffOn ℝ ∞ (chartReducedMap C 0 δ v) (V ∩ C.curveSet 0) ∧
        Set.MapsTo (chartReducedMap C 0 δ v) (V ∩ C.curveSet 0) (C.curveSet 0) ∧
        IsDiscreteSingularCanard (C.curveSet 0) (0, 0) (chartReducedMap C 0 δ v) := by
  intro F X₁ w
  obtain ⟨C⟩ := mk_origin_chart F (g := ![(1, 0), (-1, 1)])
    (fun i ↦ by fin_cases i <;> simp [F])
    (fun i q ↦ by fin_cases i <;> simp [F, polyGrad_def, evalPlane_def, MvPolynomial.pderiv_X])
    (fun i ↦ by fin_cases i <;> simp) fun i j hij q hi hj ↦ by
      fin_cases i <;> fin_cases j <;> simp [F] at hi hj hij <;>
        exact Prod.ext (by linarith) (by linarith)
  obtain ⟨V, hV_sub, hV_open, hpV, _, _, _, δ₀, hδ₀, hcan⟩ := lm_condition_discrete_contDiffOn
    C 0 ⟨F 0 * F 1, 0⟩ (F 1) 0 rfl (by simp) w X₁ isOpen_univ (Set.mem_univ (0, 0))
    contDiff_const.contDiffOn contDiff_const.contDiffOn (by simp [F, w, evalPlaneDeriv_apply])
    (by simp [X₁]) (by simp [F, X₁, polyTangentVec_def])
    (fun q ⟨⟨_, hqC⟩, hq0⟩ ↦ ⟨evalPlane q (F 1), fun hq1 ↦ hq0 (Set.mem_singleton_iff.mp
      (C.inter_U_eq 1 0 (by decide) ▸ ⟨⟨hq1, hqC.1⟩, C.branchOpen_subset 0 hqC.2⟩)), by simp [w]⟩)
  exact ⟨C, V, hV_sub, hV_open, hpV, δ₀, hδ₀, hcan⟩

/-- Unconditional witness for `isStratifiedMap_dampedRelaxedReducedMap`,
`prop_singular_canards_discrete`, `prop_mult_discrete_sharp`, and `IsDiscreteSingularCanard` on
`X₀ = ((y - x)(y + x)(y - x/2)(y + x/2), 0)`, `X₁ = (1, 1/2)` along branch `2` (`y = x / 2`). -/
theorem transcritical_exists_discrete_singularCanard :
    let F : Fin 4 → MvPolynomial (Fin 2) ℝ :=
      ![MvPolynomial.X 1 - MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.X 0,
        MvPolynomial.X 1 - MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0,
        MvPolynomial.X 1 + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0]
    let X₁ : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (1, 1 / 2)
    let w : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (1, 0)
    ∃ (C : LocalTransverseChart F (0, 0)) (V : Set (ℝ × ℝ)) (χ : RelaxedIndex 4 2 → ℝ → ℝ),
      IsOpen V ∧ (0, 0) ∈ V ∧ (∃ δ₁ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₁ →
        IsStratifiedMap (C.relaxedStrata 2) (dampedRelaxedReducedMap C 2 χ δ (fun _ ↦ X₁)) ∧
        IsDiscreteSingularCanard (C.curveSet 2) (0, 0)
          (dampedRelaxedReducedMap C 2 χ δ (fun _ ↦ X₁) (Sum.inr ()))) ∧
      (∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
        let v := fun q ↦
          X₁ q - (evalPlaneDeriv (F 2) q (X₁ q) / evalPlaneDeriv (F 2) q (w q)) • w q
        ContDiffOn ℝ ∞ (chartReducedMap C 2 δ v) (V ∩ C.curveSet 2) ∧
        Set.MapsTo (chartReducedMap C 2 δ v) (V ∩ C.curveSet 2) (C.curveSet 2) ∧
        IsDiscreteSingularCanard (C.curveSet 2) (0, 0) (chartReducedMap C 2 δ v)) := by
  intro F X₁ w
  let A₁ : MvPolynomial (Fin 2) ℝ := F 0 * F 1 * F 3
  let g : Fin 4 → ℝ × ℝ := ![(-1, 1), (1, 1), (-(1 / 2 : ℝ), 1), (1 / 2, 1)]
  have hgradF : ∀ i : Fin 4, ∀ q : ℝ × ℝ, polyGrad (F i) q = g i := fun i q ↦ by
    fin_cases i <;> simp [F, g, polyGrad_def, evalPlane_def, MvPolynomial.pderiv_X]
  obtain ⟨C⟩ := mk_origin_chart F (g := g) (fun i ↦ by fin_cases i <;> simp [F]) hgradF
    (fun i ↦ by fin_cases i <;> simp [g]) fun i j hij q hi hj ↦ by
      fin_cases i <;> fin_cases j <;> simp [F] at hi hj hij <;>
        exact Prod.ext (by linarith) (by linarith)
  obtain ⟨χ, r₀, hr₀_pos, hr₀_lt, hχ_one, _, δ_d, hδ_d_pos, hstrat⟩ :=
    isStratifiedMap_dampedRelaxedReducedMap C 2 isOpen_univ (Set.mem_univ (0, 0)) (fun _ ↦ X₁)
      (fun _ ↦ contDiff_const.contDiffOn)
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  have hr₁_lt : r₁ < C.radius 2 := lt_trans (half_lt_self hr₀_pos) hr₀_lt
  let dot : ℝ := (polyTangentVec (F 2) (0, 0)).1 * (X₁ (0, 0)).1 +
    (polyTangentVec (F 2) (0, 0)).2 * (X₁ (0, 0)).2
  have hdot_eq : dot = -(5 / 4 : ℝ) := by simp [dot, polyTangentVec_def, hgradF, g, X₁]; norm_num
  have hdot_ne : dot ≠ 0 := by rw [hdot_eq]; norm_num
  have halign : ∀ q ∈ ((Set.univ ∩ C.curveSet 2) \ {(0, 0)}), ∃ c : ℝ, c ≠ 0 ∧
      (evalPlane q A₁, evalPlane q (0 : MvPolynomial (Fin 2) ℝ)) = c • w q :=
    fun q ⟨⟨_, hqC⟩, hq0⟩ ↦ ⟨evalPlane q A₁, fun h ↦ by
      have hnot : ∀ j : Fin 4, j ≠ 2 → evalPlane q (F j) ≠ 0 := fun j hj hqj ↦ hq0
        (Set.mem_singleton_iff.mp
          (C.inter_U_eq j 2 hj ▸ ⟨⟨hqj, hqC.1⟩, C.branchOpen_subset 2 hqC.2⟩))
      simp only [A₁, evalPlane_mul, mul_eq_zero] at h; rcases h with (h | h) | h
      exacts [hnot 0 (by decide) h, hnot 1 (by decide) h, hnot 3 (by decide) h], by simp [w]⟩
  obtain ⟨V, _, hV_open, hpV, _, _, _, δ₀, hδ₀, hcan⟩ := prop_mult_discrete_sharp C 2
    ⟨F 2 * A₁, 0⟩ A₁ 0 rfl (by simp) w X₁ isOpen_univ (Set.mem_univ (0, 0))
    contDiff_const.contDiffOn contDiff_const.contDiffOn
    (by rw [evalPlaneDeriv_apply, hgradF]; norm_num [g, w]) (by norm_num [X₁])
    (by simp only [wedge2_def, polyTangentVec_def, X₁]; rw [hgradF]; norm_num [g]) halign
  refine ⟨C, V, χ, hV_open, hpV, ⟨min δ_d (r₁ / (2 * |dot|)),
    lt_min hδ_d_pos (div_pos hr₁_pos (mul_pos two_pos (abs_pos.mpr hdot_ne))),
    fun δ hδ_pos hδ_lt ↦ ?_⟩, δ₀, hδ₀, hcan⟩
  have hM := hstrat δ (lt_of_lt_of_le hδ_lt (min_le_left _ _))
  have hδdot_lt : |δ * dot| < r₁ := by
    rw [abs_mul]; calc |δ| * |dot| < (r₁ / (2 * |dot|)) * |dot| :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le hδ_lt (min_le_right _ _)) (abs_pos.mpr hdot_ne)
      _ = r₁ / 2 := by field_simp [abs_ne_zero.mpr hdot_ne]
      _ < r₁ := half_lt_self hr₁_pos
  refine ⟨hM, prop_singular_canards_discrete C 2 _ hM ?_ ⟨r₁, ⟨hr₁_pos, hr₁_lt⟩, fun t ht ↦ ?_⟩⟩
  · have h0c : C.coord 2 (0, 0) = 0 := (congrArg (C.coord 2) (C.param_zero 2)).symm.trans
      (C.coord_param 2 0 ⟨neg_lt_zero.mpr (C.radius_pos 2), C.radius_pos 2⟩)
    intro heq; have hc := congrArg (C.coord 2) heq
    rw [dampedRelaxedReducedMap_apply_inr, dampedChartMap_apply, h0c,
      hχ_one 0 ⟨by linarith [hr₀_pos], by linarith [hr₀_pos]⟩, mul_one, zero_add] at hc
    change C.coord 2 (C.param 2 (δ * dot)) = 0 at hc
    rw [C.coord_param 2 _ (abs_lt.mp (lt_trans hδdot_lt hr₁_lt))] at hc
    exact mul_ne_zero (abs_pos.mp hδ_pos) hdot_ne hc
  · have h1 := abs_lt.mp hδdot_lt; dsimp only [r₁] at ht h1
    rw [dampedRelaxedReducedMap_apply_inr, dampedChartMap_apply,
      C.coord_param 2 t ⟨by linarith [ht.1, hr₁_lt], by linarith [ht.2, hr₁_lt]⟩,
      hχ_one t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_one]
    change |C.coord 2 (C.param 2 (t + δ * dot)) - t| < r₁
    rw [C.coord_param 2 _ ⟨by linarith [ht.1, hr₀_lt, h1.1], by linarith [ht.2, hr₀_lt, h1.2]⟩]
    simpa [sub_eq_add_neg] using hδdot_lt

private example {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) (v₀ : ℝ × ℝ) :
    ∃ (v : Fin N → (ℝ × ℝ) → (ℝ × ℝ)) (V' : Set (ℝ × ℝ)),
      v i₀ p_s = v₀ ∧ IsOpen V' ∧ p_s ∈ V' ∧ ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ →
        IsStratifiedMap (fun a ↦ V' ∩ C.relaxedStrata i₀ a) (relaxedReducedMap C i₀ δ v) := by
  classical
  obtain ⟨r, hr_pos, _, hr_sub, _, hr_I⟩ :=
    param_preimage_ball C i₀ (C.isOpen_branchOpen i₀) (C.mem_branchOpen i₀)
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let v : Fin N → (ℝ × ℝ) → (ℝ × ℝ) := fun i q ↦ if i = i₀ then χ (C.coord i₀ q) • v₀ else 0
  have hv_cd : ∀ i : Fin N, ContDiffOn ℝ ∞ (v i) (Set.univ ∩ C.curveSet i) := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp only [v, ↓reduceIte, univ_inter]
      exact ((χ.contDiff (n := (⊤ : ℕ∞))).contDiffOn.comp
        ((C.contDiffOn_coord_curveSet i).of_le le_top) (mapsTo_univ _ _)).smul
          contDiffOn_const
    · simpa [v, hi] using (contDiffOn_const (c := (0 : ℝ × ℝ)))
  have hv_supp : ∀ i : Fin N, ∃ K : Set (ℝ × ℝ), IsCompact K ∧
      K ⊆ Set.univ ∩ C.branchOpen i ∧ ∀ q ∈ C.curveSet i \ K, v i q = 0 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; refine ⟨C.param i '' Metric.closedBall 0 r,
        (isCompact_closedBall 0 r).image_of_continuousOn
          ((C.param_contDiff i).continuousOn.mono fun t ht ↦ hr_I (abs_le.mp (by
            simpa [Metric.mem_closedBall, Real.dist_eq] using ht))),
        fun q hq ↦ ⟨mem_univ _, hr_sub hq⟩, fun q ⟨hqC, hqK⟩ ↦ ?_⟩
      have hnot : r < |C.coord i q| := lt_of_not_ge fun hle ↦
        hqK ⟨C.coord i q, by simpa [Metric.mem_closedBall, Real.dist_eq] using hle,
          C.param_coord i q hqC⟩
      simp [v, χ.zero_of_le_dist (by simpa [Real.dist_eq] using hnot.le)]
    · exact ⟨∅, isCompact_empty, empty_subset _, fun q _ ↦ by simp [v, hi]⟩
  obtain ⟨V', hV', hpV', _, δ₀, hδ₀, hs⟩ := isStratifiedMap_relaxedReducedMap C i₀
    isOpen_univ (mem_univ p_s) v hv_cd (fun i hi ↦ by simp [v, hi]) hv_supp
  exact ⟨v, V', by simp [v, (congrArg (C.coord i₀) (C.param_zero i₀)).symm.trans (C.coord_param i₀ 0
    ⟨neg_lt_zero.mpr (C.radius_pos i₀), C.radius_pos i₀⟩),
    χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))], hV', hpV', δ₀, hδ₀, hs⟩

end Papers.arxiv_2304_10822
