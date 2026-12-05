module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "A simple approach to
   nonlinear nonholonomic systems with several examples", arXiv:2305.17136 (v1),
   https://arxiv.org/abs/2305.17136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Nonlinear
public import Papers.arxiv_2305_17136.AmbientMechanics
public import Papers.arxiv_2305_17136.VirtualDisplacements
public import Papers.arxiv_2305_17136.KineticProjection
public import Papers.arxiv_2305_17136.SpecialForms
public import Papers.arxiv_2305_17136.NonlinearConstraintExamples
public import Papers.arxiv_2305_17136.MotionExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Case-1 Errata Counterexamples for `arXiv:2305.17136v1`

Collects explicit, genuine-carrier counterexamples refuting literal printed formulas in
`nonolesempi.tex` (`arXiv:2305.17136v1`) while keeping all standing
physical, rank, and regularity hypotheses satisfied (alongside `statementA_counterexample`,
`printed_even_closure_counterexample`, `printed_twoPointRodParam_dist_sq_ne`, and the worked
examples/acceleration counterexamples in `WorkedExampleErrata.lean`):

- `constrexplaff_counterexample`, `constrexplaff_odd_counterexample`: affine degree-`p` power-root
  formula for even (`p = 2`) and odd (`p = 3`) exponents.
- `ex4_closure_formula_counterexample`, `ex4_planar_closure_no_dim_drop`: 3D even-`N` closure
  denominator/sign (`nonolesempi.tex:550-556`) and planar closure (`nonolesempi.tex:568`).
- `voronec_literal_time_counterexample`, `voronec_literal_affine_counterexample`: literal
  `\label{voronec}` omitting `\partial_t \alpha_{\nu,r}` and affine `\beta_\nu` terms.
- `ex10_restrictedKE_literal_counterexample`, `ex10_eq2_literal_counterexample`: omitted `M_2`
  in `T^*` and spurious `M_2^2` / `\dot{q}_1^2` in Example 10 eq. 2.
- `ex11_rhs_literal_counterexample`: `\pm g \dot{q}_1 R` vs `\sqrt{R}` in Example 11.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Matrix Topology

section Helpers

private lemma coord_pi_diff {d : ℕ} {f : ℝ → Fin d → ℝ} {t : ℝ}
    (h : ∀ i : Fin d, DifferentiableAt ℝ (fun τ ↦ f τ i) t) :
    DifferentiableAt ℝ f t := differentiableAt_pi.mpr h

private lemma coord_diffAt {d : ℕ} (j : Fin d) (v : Fin d → ℝ) :
    DifferentiableAt ℝ (fun w : Fin d → ℝ ↦ w j) v :=
  differentiableAt_pi.mp differentiableAt_id j

private lemma coord_sq_diffAt {d : ℕ} (j : Fin d) (v : Fin d → ℝ) :
    DifferentiableAt ℝ (fun w : Fin d → ℝ ↦ w j ^ 2) v := (coord_diffAt j v).pow 2

private lemma hasDerivAt_const_mul_cos (c τ : ℝ) :
    HasDerivAt (fun s ↦ c * Real.cos s) (-(c * Real.sin τ)) τ := by
  simpa [mul_neg] using (Real.hasDerivAt_cos τ).const_mul c

private lemma hasDerivAt_const_mul_sin (c τ : ℝ) :
    HasDerivAt (fun s ↦ c * Real.sin s) (c * Real.cos τ) τ :=
  (Real.hasDerivAt_sin τ).const_mul c

private lemma partialDeriv_sq_coord_local {d : ℕ} (k j : Fin d) (v : Fin d → ℝ) :
    partialDeriv k (fun w : Fin d → ℝ ↦ (w j) ^ 2) v = if k = j then 2 * v j else 0 := by
  simp_rw [sq]
  rw [partialDeriv_mul k (coord_diffAt j v) (coord_diffAt j v), partialDeriv_coord]
  split_ifs <;> ring

private lemma partialDeriv_sqrt_comp_local {d : ℕ} {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (i : Fin d) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    partialDeriv i (fun y ↦ Real.sqrt (g y)) x = partialDeriv i g x / (2 * Real.sqrt (g x)) := by
  rw [show (fun y ↦ Real.sqrt (g y)) = Real.sqrt ∘ g from rfl,
    partialDeriv_comp_real i (Real.hasDerivAt_sqrt hgx).differentiableAt hg,
    (Real.hasDerivAt_sqrt hgx).deriv]
  ring

private lemma constSpeedAlpha_partialDeriv_local (s : ℝ) (C : ℝ → ℝ) (q : Fin 3 → ℝ)
    (v_m : Fin 2 → ℝ) (t : ℝ) (hR : 0 < (C t) ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2)) (r : Fin 2) :
    partialDeriv r (fun w ↦ constSpeedAlpha s C 0 q w t) v_m =
      -s * v_m r / Real.sqrt ((C t) ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2)) := by
  have h01 := (coord_sq_diffAt 0 v_m).fun_add (coord_sq_diffAt 1 v_m)
  rw [show (fun w ↦ constSpeedAlpha s C 0 q w t) = fun w ↦ s * Real.sqrt _ from
      funext fun w ↦ constSpeedAlpha_apply s C 0 q w t,
    partialDeriv_const_mul,
    partialDeriv_sqrt_comp_local r ((differentiableAt_const (C t ^ 2)).fun_sub h01) hR.ne',
    partialDeriv_sub r (differentiableAt_const _) h01, partialDeriv_const, zero_sub,
    partialDeriv_add r (coord_sq_diffAt 0 v_m) (coord_sq_diffAt 1 v_m),
    partialDeriv_sq_coord_local, partialDeriv_sq_coord_local]
  fin_cases r <;> (norm_num; ring)

end Helpers

/-! ### Affine power-root formula -/

section AffinePowerRoot

/-- Counterexample refuting `\label{constrexplaff}` (`nonolesempi.tex:975`) for `p = 2`: both the
literal `p`-th power on the left and the fixed `(-1)^{p+1}` sign fail on a valid decoupled
quadratic constraint with positive right-hand side. -/
theorem constrexplaff_counterexample :
    ∃ (αMat : Fin 1 → Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ)
      (β : Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ) (q v : Fin (1 + 1) → ℝ) (t : ℝ),
      let rhs := ∑ j : Fin 1, αMat 0 j q t * v (Fin.castAdd 1 j) ^ 2 + β 0 q t
      0 < rhs ∧
      v (Fin.natAdd 1 0) ^ 2 = rhs ∧
      v (Fin.natAdd 1 0) ^ 2 ≠ (1 : ℝ) ^ (2 + 1) * rhs ^ ((1 : ℝ) / 2) ∧
      v (Fin.natAdd 1 0) ^ 2 ≠ (-1 : ℝ) ^ (2 + 1) * rhs ^ ((1 : ℝ) / 2) ∧
      v (Fin.natAdd 1 0) ≠ (-1 : ℝ) ^ (2 + 1) * rhs ^ ((1 : ℝ) / 2) := by
  refine ⟨fun _ _ _ _ ↦ 1, fun _ _ _ ↦ 0, 0, ![2, 2], 0, ?_⟩
  dsimp only
  have hrhs : (∑ j : Fin 1, (1 : ℝ) * (![2, 2] : Fin 2 → ℝ) (Fin.castAdd 1 j) ^ 2 + 0) = 4 := by
    norm_num
  have hpow : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrhs, hpow]
  norm_num

/-- Counterexample refuting `\label{constrexplaff}` (`nonolesempi.tex:975`) for odd `p = 3`:
since `p + 1 = 4` is even, `(\pm 1)^{p+1} = +1` collapses both signs and fails on negative
right-hand side (`v (Fin.natAdd 1 0) < 0`), in addition to the leftover `p`-th power on the
left-hand side. -/
theorem constrexplaff_odd_counterexample :
    ∃ (αMat : Fin 1 → Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ)
      (β : Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ) (q v : Fin (1 + 1) → ℝ) (t : ℝ),
      let rhs := ∑ j : Fin 1, αMat 0 j q t * v (Fin.castAdd 1 j) ^ 3 + β 0 q t
      0 < -rhs ∧
      v (Fin.natAdd 1 0) ^ 3 = rhs ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 →
        v (Fin.natAdd 1 0) ≠ s ^ (3 + 1) * (-rhs) ^ ((1 : ℝ) / 3)) ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 →
        v (Fin.natAdd 1 0) ^ 3 ≠ s ^ (3 + 1) * (-((-rhs) ^ ((1 : ℝ) / 3)))) ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 →
        v (Fin.natAdd 1 0) ^ 3 ≠ s ^ (3 + 1) * (-rhs) ^ ((1 : ℝ) / 3)) := by
  refine ⟨fun _ _ _ _ ↦ 1, fun _ _ _ ↦ 0, 0, ![-2, -2], 0, ?_⟩
  dsimp only
  have hrhs : (∑ j : Fin 1, (1 : ℝ) * (![-2, -2] : Fin 2 → ℝ) (Fin.castAdd 1 j) ^ 3 + 0) =
      -8 := by norm_num
  have hpow : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hrhs]
  simp only [neg_neg, hpow]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    (intro s hs; rcases hs with rfl | rfl <;> norm_num)

end AffinePowerRoot

/-! ### Example 4 closure formulas (`nonolesempi.tex:550-569`) -/

section Example4Closure

/-- Strengthened `N = 4` counterexample for the printed even-`N` 3D closure formulas
(`nonolesempi.tex:551-556`), showing nonzero velocities, nondegenerate `(Ṗ₁ ×₃ Ṗ₃)₀ ≠ 0`,
nonzero printed denominator `ẏ₁ ż₃ - ẏ₄ ż₃ ≠ 0`, all perpendicularity and closure constraints
satisfied, and yet both literal printed expressions for `ẏ₄` and `ż₄` fail. -/
theorem ex4_closure_formula_counterexample :
    ∃ (q v : Fin (3 * 4) → ℝ) (t : ℝ),
      (∀ i : Fin 4, (particleVecEquiv 4).symm v i ≠ 0) ∧
      ((particleVecEquiv 4).symm v 0 ⨯₃ (particleVecEquiv 4).symm v 2) 0 ≠ 0 ∧
      ((particleVecEquiv 4).symm v 0 1 * (particleVecEquiv 4).symm v 2 2 -
        (particleVecEquiv 4).symm v 3 1 * (particleVecEquiv 4).symm v 2 2) ≠ 0 ∧
      (∀ i : Fin 3, perpVelConstraint 4 i q v t = 0) ∧
      closureVelConstraint 4 q v t = 0 ∧
      let V := (particleVecEquiv 4).symm v
      V 3 1 ≠ V 3 0 * (V 0 2 * V 2 0 - V 0 0 * V 2 2) / (V 0 1 * V 2 2 - V 3 1 * V 2 2) ∧
      V 3 2 ≠ V 3 0 * (V 0 1 * V 2 0 - V 0 0 * V 2 1) / (V 0 1 * V 2 2 - V 3 1 * V 2 2) := by
  let P : Fin 4 → Fin 3 → ℝ := ![ ![1, 1, 0], ![1, -1, -1], ![1, 0, 1], ![1, -1, -1] ]
  let v := particleVecEquiv 4 P; refine ⟨0, v, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h0; have h1 := congrFun h0 0; fin_cases i <;> simp [v, P] at h1
  · simp [v, cross_apply, P]
  · simp [v, P]
  · intro i; fin_cases i <;> simp [v, dotProduct, Fin.sum_univ_three, P]
  · simp [v, dotProduct, Fin.sum_univ_three, P]
  · simp [v, P]; norm_num

/-- Planar `y = 0`, `N = 4` nonzero perpendicular chain: closure holds automatically for an entire
one-parameter family scaling `Ṗ₄`, showing `(Ṗ₁ ×₃ Ṗ₃)₀ = 0` and no drop in the number of
independent velocities (`m = 5`). -/
theorem ex4_planar_closure_no_dim_drop :
    ∃ (q : Fin (3 * 4) → ℝ) (v : ℝ → Fin (3 * 4) → ℝ) (t : ℝ),
      (∀ c : ℝ, c ≠ 0 →
        (∀ i : Fin 4, (particleVecEquiv 4).symm (v c) i 1 = 0) ∧
        (∀ i : Fin 4, (particleVecEquiv 4).symm (v c) i ≠ 0) ∧
        ((particleVecEquiv 4).symm (v c) 0 ⨯₃ (particleVecEquiv 4).symm (v c) 2) = 0 ∧
        (∀ i : Fin 3, perpVelConstraint 4 i q (v c) t = 0) ∧
        closureVelConstraint 4 q (v c) t = 0 ∧
        (particleVecEquiv 4).symm (v c) 3 0 = c) := by
  let P : ℝ → Fin 4 → Fin 3 → ℝ := fun c ↦
    ![ ![1, 0, 1], ![1, 0, -1], ![1, 0, 1], ![c, 0, -c] ]
  refine ⟨0, fun c ↦ particleVecEquiv 4 (P c), 0, fun c hc ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp [P]⟩
  · intro i; fin_cases i <;> simp [P]
  · intro i h0; have h1 := congrFun h0 0
    rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) i with
      rfl | rfl | rfl | rfl <;>
      rw [Equiv.symm_apply_apply] at h1
    · simp [P] at h1
    · simp [P] at h1
    · simp [P] at h1
    · exact hc (by simpa [P] using h1)
  · ext k; fin_cases k <;> simp [P]
  · intro i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, P]
  · simp [dotProduct, Fin.sum_univ_three, P]

end Example4Closure

/-! ### Linear Voronec equation (`\label{voronec}`, `nonolesempi.tex:1288-1304`) -/

section LinearVoronecCounterexamples

/-- Counterexample showing literal `\label{voronec}` (omitting `\partial_t \alpha_{\nu,r}`) fails
on a time-dependent homogeneous linear `(LNC)` system satisfying all hypotheses of
`linearVoronecEquations_of_newton`. -/
theorem voronec_literal_time_counterexample :
    ∃ (mMass : Fin 2 → ℝ) (X : (Fin (1 + 1) → ℝ) → ℝ → Fin 2 → ℝ)
      (αMat : Fin 1 → Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ)
      (β : Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ)
      (q : ℝ → Fin (1 + 1) → ℝ) (F Φ : ℝ → Fin 2 → ℝ) (t : ℝ),
      (∀ a : Fin 2, 0 < mMass a) ∧
      (posParamJacobian X (q t) t).rank = 2 ∧
      (∀ a : Fin 2, ContDiffAt ℝ 3 (fun p : (Fin 2 → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t)) ∧
      (∀ ν j : Fin 1, ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × ℝ ↦ αMat ν j p.1 p.2) (q t, t)) ∧
      (∀ ν : Fin 1, ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × ℝ ↦ β ν p.1 p.2) (q t, t)) ∧
      (∀ μ : Fin 1, ∀ q' : Fin 2 → ℝ, β μ q' t = 0) ∧
      (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) ∧
      (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s) ∧
      (∀ᶠ s in 𝓝 t, ∀ ν : Fin 1,
        explicitConstraint (explicitLinearAlpha αMat β) ν (q s) (deriv q s) s = 0) ∧
      SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t ∧
      (∀ w : Fin 1 → ℝ, dotProduct (Φ t) (lncVirtualDisp X αMat (q t) t w) = 0) ∧
      let T := lagrangianKineticEnergy mMass X
      let α := explicitLinearAlpha αMat β
      deriv (fun s ↦ partialDeriv 0 (fun w ↦ restrictedFn T α (q s) w s)
          (projFirst 1 1 (deriv q s))) t -
        partialDeriv (Fin.castAdd 1 0) (fun q' ↦ restrictedFn T α q'
          (projFirst 1 1 (deriv q t)) t) (q t) -
        ∑ ν : Fin 1, αMat ν 0 (q t) t * partialDeriv (Fin.natAdd 1 ν) (fun q' ↦
          restrictedFn T α q' (projFirst 1 1 (deriv q t)) t) (q t) -
        ∑ ν : Fin 1, ∑ j : Fin 1, linearVoronecCoeff αMat ν 0 j (q t) t *
          deriv q t (Fin.castAdd 1 j) * velPartial (Fin.natAdd 1 ν) T (q t) (deriv q t) t ≠
        generalizedForce (F t) X (q t) t (Fin.castAdd 1 0) +
          ∑ ν : Fin 1, αMat ν 0 (q t) t *
            generalizedForce (F t) X (q t) t (Fin.natAdd 1 ν) := by
  let mMass : Fin 2 → ℝ := ![1, 1]
  let X : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun q' _ ↦ q'
  let αMat : Fin 1 → Fin 1 → (Fin 2 → ℝ) → ℝ → ℝ := fun _ _ _ s ↦ s
  let β : Fin 1 → (Fin 2 → ℝ) → ℝ → ℝ := fun _ _ _ ↦ 0
  let q : ℝ → Fin 2 → ℝ := fun τ ↦ ![τ, (1 / 2 : ℝ) * τ ^ 2]
  let F : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let Φ : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  have hq_diff : ∀ s : ℝ, DifferentiableAt ℝ q s := fun s ↦ coord_pi_diff fun i ↦ by
    fin_cases i
    · exact differentiableAt_id
    · exact ((differentiableAt_id).pow 2).const_mul _
  have hdq_eq : deriv q = fun τ ↦ ![1, τ] := by
    ext τ i; rw [← deriv_coord_apply (hq_diff τ) i]; fin_cases i
    · simp [q]
    · have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2)
          ((1 / 2 : ℝ) * (2 * τ ^ (2 - 1) * 1)) τ :=
        (((hasDerivAt_id τ).pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      change deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) τ = τ
      rw [hd.deriv]; ring
  have hα_c : ∀ ν j : Fin 1, ContDiffAt ℝ 2
      (fun p : (Fin 2 → ℝ) × ℝ ↦ αMat ν j p.1 p.2) (q 1, 1) := fun _ _ ↦
    contDiff_snd.contDiffAt
  have hX_c : ∀ a : Fin 2, ContDiffAt ℝ 3 (fun p : (Fin 2 → ℝ) × ℝ ↦ X p.1 p.2 a) (q 1, 1) :=
    fun a ↦ ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) a).comp contDiff_fst).contDiffAt
  have hdq_diff : ∀ s : ℝ, DifferentiableAt ℝ (deriv q) s := fun s ↦ by
    rw [hdq_eq]; exact coord_pi_diff fun i ↦ by fin_cases i <;> [exact differentiableAt_const _;
      exact differentiableAt_id]
  have hconstr : ∀ s : ℝ, ∀ ν : Fin 1,
      explicitConstraint (explicitLinearAlpha αMat β) ν (q s) (deriv q s) s = 0 := fun s _ ↦ by
    rw [explicitConstraint_apply, explicitLinearAlpha_apply, hdq_eq]
    simp [αMat, β, projFirst_apply]
  have hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ 1 := by
    rw [satisfiesNewton_iff]
    have hQ : (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) = fun s ↦ ![1, s] := by
      ext s i; rw [linearMomentum_apply]; change mMass i * deriv q s i = _
      rw [hdq_eq]; fin_cases i <;> simp [mMass]
    rw [hQ]; ext i
    have hlin_d : DifferentiableAt ℝ (fun s : ℝ ↦ (![1, s] : Fin 2 → ℝ)) 1 :=
      coord_pi_diff fun j ↦ by
        fin_cases j <;> [exact differentiableAt_const _; exact differentiableAt_id]
    rw [← deriv_coord_apply hlin_d i]; fin_cases i <;> simp [F, Φ]
  have hv := linearVoronecEquations_of_newton mMass X αMat β q F Φ 1 hX_c hα_c
    (fun _ ↦ contDiffAt_const) (Filter.Eventually.of_forall hq_diff)
    (Filter.Eventually.of_forall hdq_diff) (Filter.Eventually.of_forall hconstr) hnewton
    (fun _ ↦ by simp [Φ, dotProduct]) 0
  have hrank : (posParamJacobian X (q 1) 1).rank = 2 := by
    have hJ : posParamJacobian X (q 1) 1 = 1 := by
      ext a i
      rw [posParamJacobian_apply, posParamPartial_apply, partialDeriv_coord, Matrix.one_apply]
      simp [eq_comm]
    rw [hJ, Matrix.rank_one, Fintype.card_fin]
  refine ⟨mMass, X, αMat, β, q, F, Φ, 1, fun a ↦ by fin_cases a <;> norm_num [mMass], hrank,
    hX_c, hα_c, fun _ ↦ contDiffAt_const, fun _ _ ↦ rfl,
    Filter.Eventually.of_forall hq_diff, Filter.Eventually.of_forall hdq_diff,
    Filter.Eventually.of_forall hconstr, hnewton, fun _ ↦ by simp [Φ, dotProduct], ?_⟩
  have hdt : deriv (fun s ↦ αMat 0 0 (q 1) s) 1 = 1 := by simp [αMat]
  have hvp : velPartial (Fin.natAdd 1 (0 : Fin 1)) (lagrangianKineticEnergy mMass X)
      (q (1 : ℝ)) (deriv q (1 : ℝ)) 1 = 1 := by
    rw [show lagrangianKineticEnergy mMass X = fun _ v _ ↦ diagQuadKineticEnergy mMass v from
      funext₂ fun _ _ ↦ funext fun _ ↦ lagrangianKineticEnergy_id_eq_diagQuadKineticEnergy ..,
      velPartial_diagQuadKineticEnergy, hdq_eq]; simp [mMass]
  have hlin : (∑ ν : Fin 1, (∑ j : Fin 1, linearVoronecCoeff αMat ν 0 j (q 1) 1 *
      deriv q 1 (Fin.castAdd 1 j) + deriv (fun s ↦ αMat ν 0 (q 1) s) 1 -
      partialDeriv (Fin.castAdd 1 0) (fun q' ↦ β ν q' 1) (q 1) +
      ∑ μ : Fin 1, (β μ (q 1) 1 * partialDeriv (Fin.natAdd 1 μ) (fun q' ↦ αMat ν 0 q' 1) (q 1) -
        αMat μ 0 (q 1) 1 * partialDeriv (Fin.natAdd 1 μ) (fun q' ↦ β ν q' 1) (q 1))) *
      velPartial (Fin.natAdd 1 ν) (lagrangianKineticEnergy mMass X) (q 1) (deriv q 1) 1) =
    (∑ ν : Fin 1, ∑ j : Fin 1, linearVoronecCoeff αMat ν 0 j (q 1) 1 *
      deriv q 1 (Fin.castAdd 1 j) * velPartial (Fin.natAdd 1 ν)
      (lagrangianKineticEnergy mMass X) (q 1) (deriv q 1) 1) + 1 := by
    simp only [Fin.sum_univ_one, hdt, show (fun q' ↦ β 0 q' 1) = fun _ ↦ 0 from rfl,
      show (fun q' ↦ αMat 0 0 q' 1) = fun _ ↦ 1 from rfl, partialDeriv_const, β]
    rw [hvp]; ring
  dsimp only at hv ⊢
  intro hbad
  simp only [Fin.sum_univ_one] at hv hbad hlin
  rw [mul_comm (αMat 0 0 (q 1) 1)] at hbad
  linarith [hv, hbad, hlin]

/-- Counterexample showing literal `\label{voronec}` (omitting `\beta_\nu` terms) fails on a
stationary affine `(LNC)` system satisfying all hypotheses of `linearVoronecEquations_of_newton`.
-/
theorem voronec_literal_affine_counterexample :
    ∃ (mMass : Fin 2 → ℝ) (X : (Fin (1 + 1) → ℝ) → ℝ → Fin 2 → ℝ)
      (αMat : Fin 1 → Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ)
      (β : Fin 1 → (Fin (1 + 1) → ℝ) → ℝ → ℝ)
      (q : ℝ → Fin (1 + 1) → ℝ) (F Φ : ℝ → Fin 2 → ℝ) (t : ℝ),
      (∀ a : Fin 2, 0 < mMass a) ∧
      (posParamJacobian X (q t) t).rank = 2 ∧
      (∀ a : Fin 2, ContDiffAt ℝ 3 (fun p : (Fin 2 → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t)) ∧
      (∀ ν j : Fin 1, ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × ℝ ↦ αMat ν j p.1 p.2) (q t, t)) ∧
      (∀ ν : Fin 1, ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × ℝ ↦ β ν p.1 p.2) (q t, t)) ∧
      (∀ ν j : Fin 1, deriv (fun s ↦ αMat ν j (q t) s) t = 0) ∧
      (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) ∧
      (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s) ∧
      (∀ᶠ s in 𝓝 t, ∀ ν : Fin 1,
        explicitConstraint (explicitLinearAlpha αMat β) ν (q s) (deriv q s) s = 0) ∧
      SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t ∧
      (∀ w : Fin 1 → ℝ, dotProduct (Φ t) (lncVirtualDisp X αMat (q t) t w) = 0) ∧
      let T := lagrangianKineticEnergy mMass X
      let α := explicitLinearAlpha αMat β
      deriv (fun s ↦ partialDeriv 0 (fun w ↦ restrictedFn T α (q s) w s)
          (projFirst 1 1 (deriv q s))) t -
        partialDeriv (Fin.castAdd 1 0) (fun q' ↦ restrictedFn T α q'
          (projFirst 1 1 (deriv q t)) t) (q t) -
        ∑ ν : Fin 1, αMat ν 0 (q t) t * partialDeriv (Fin.natAdd 1 ν) (fun q' ↦
          restrictedFn T α q' (projFirst 1 1 (deriv q t)) t) (q t) -
        ∑ ν : Fin 1, ∑ j : Fin 1, linearVoronecCoeff αMat ν 0 j (q t) t *
          deriv q t (Fin.castAdd 1 j) * velPartial (Fin.natAdd 1 ν) T (q t) (deriv q t) t ≠
        generalizedForce (F t) X (q t) t (Fin.castAdd 1 0) +
          ∑ ν : Fin 1, αMat ν 0 (q t) t *
            generalizedForce (F t) X (q t) t (Fin.natAdd 1 ν) := by
  let mMass : Fin 2 → ℝ := ![1, 1]
  let X : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun q' _ ↦ q'
  let αMat : Fin 1 → Fin 1 → (Fin 2 → ℝ) → ℝ → ℝ := fun _ _ _ _ ↦ 0
  let β : Fin 1 → (Fin 2 → ℝ) → ℝ → ℝ := fun _ q' _ ↦ q' 0
  let q : ℝ → Fin 2 → ℝ := fun τ ↦ ![τ, (1 / 2 : ℝ) * τ ^ 2]
  let F : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let Φ : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  have hq_diff : ∀ s : ℝ, DifferentiableAt ℝ q s := fun s ↦ coord_pi_diff fun i ↦ by
    fin_cases i
    · exact differentiableAt_id
    · exact ((differentiableAt_id).pow 2).const_mul _
  have hdq_eq : deriv q = fun τ ↦ ![1, τ] := by
    ext τ i; rw [← deriv_coord_apply (hq_diff τ) i]; fin_cases i
    · simp [q]
    · have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2)
          ((1 / 2 : ℝ) * (2 * τ ^ (2 - 1) * 1)) τ :=
        (((hasDerivAt_id τ).pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      change deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) τ = τ
      rw [hd.deriv]; ring
  have hX_c : ∀ a : Fin 2, ContDiffAt ℝ 3 (fun p : (Fin 2 → ℝ) × ℝ ↦ X p.1 p.2 a) (q 1, 1) :=
    fun a ↦ ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) a).comp contDiff_fst).contDiffAt
  have hβ_c : ∀ ν : Fin 1, ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × ℝ ↦ β ν p.1 p.2) (q 1, 1) :=
    fun _ ↦ ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst).contDiffAt
  have hdq_diff : ∀ s : ℝ, DifferentiableAt ℝ (deriv q) s := fun s ↦ by
    rw [hdq_eq]; exact coord_pi_diff fun i ↦ by fin_cases i <;> [exact differentiableAt_const _;
      exact differentiableAt_id]
  have hconstr : ∀ s : ℝ, ∀ ν : Fin 1,
      explicitConstraint (explicitLinearAlpha αMat β) ν (q s) (deriv q s) s = 0 := fun s _ ↦ by
    rw [explicitConstraint_apply, explicitLinearAlpha_apply, hdq_eq]
    simp [αMat, β, q]
  have hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ 1 := by
    rw [satisfiesNewton_iff]
    have hQ : (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) = fun s ↦ ![1, s] := by
      ext s i; rw [linearMomentum_apply]; change mMass i * deriv q s i = _
      rw [hdq_eq]; fin_cases i <;> simp [mMass]
    rw [hQ]; ext i
    have hlin_d : DifferentiableAt ℝ (fun s : ℝ ↦ (![1, s] : Fin 2 → ℝ)) 1 :=
      coord_pi_diff fun j ↦ by
        fin_cases j <;> [exact differentiableAt_const _; exact differentiableAt_id]
    rw [← deriv_coord_apply hlin_d i]; fin_cases i <;> simp [F, Φ]
  have hv := linearVoronecEquations_of_newton mMass X αMat β q F Φ 1 hX_c
    (fun _ _ ↦ contDiffAt_const) hβ_c (Filter.Eventually.of_forall hq_diff)
    (Filter.Eventually.of_forall hdq_diff) (Filter.Eventually.of_forall hconstr) hnewton
    (fun _ ↦ by simp [Φ, dotProduct]) 0
  have hrank : (posParamJacobian X (q 1) 1).rank = 2 := by
    have hJ : posParamJacobian X (q 1) 1 = 1 := by
      ext a i
      rw [posParamJacobian_apply, posParamPartial_apply, partialDeriv_coord, Matrix.one_apply]
      simp [eq_comm]
    rw [hJ, Matrix.rank_one, Fintype.card_fin]
  refine ⟨mMass, X, αMat, β, q, F, Φ, 1, fun a ↦ by fin_cases a <;> norm_num [mMass], hrank,
    hX_c, fun _ _ ↦ contDiffAt_const, hβ_c, fun _ _ ↦ deriv_const _ _,
    Filter.Eventually.of_forall hq_diff, Filter.Eventually.of_forall hdq_diff,
    Filter.Eventually.of_forall hconstr, hnewton, fun _ ↦ by simp [Φ, dotProduct], ?_⟩
  have hvp : velPartial (Fin.natAdd 1 (0 : Fin 1)) (lagrangianKineticEnergy mMass X)
      (q (1 : ℝ)) (deriv q (1 : ℝ)) 1 = 1 := by
    rw [show lagrangianKineticEnergy mMass X = fun _ v _ ↦ diagQuadKineticEnergy mMass v from
      funext₂ fun _ _ ↦ funext fun _ ↦ lagrangianKineticEnergy_id_eq_diagQuadKineticEnergy ..,
      velPartial_diagQuadKineticEnergy, hdq_eq]; simp [mMass]
  have hlin : (∑ ν : Fin 1, (∑ j : Fin 1, linearVoronecCoeff αMat ν 0 j (q 1) 1 *
      deriv q 1 (Fin.castAdd 1 j) + deriv (fun s ↦ αMat ν 0 (q 1) s) 1 -
      partialDeriv (Fin.castAdd 1 0) (fun q' ↦ β ν q' 1) (q 1) +
      ∑ μ : Fin 1, (β μ (q 1) 1 * partialDeriv (Fin.natAdd 1 μ) (fun q' ↦ αMat ν 0 q' 1) (q 1) -
        αMat μ 0 (q 1) 1 * partialDeriv (Fin.natAdd 1 μ) (fun q' ↦ β ν q' 1) (q 1))) *
      velPartial (Fin.natAdd 1 ν) (lagrangianKineticEnergy mMass X) (q 1) (deriv q 1) 1) =
    (∑ ν : Fin 1, ∑ j : Fin 1, linearVoronecCoeff αMat ν 0 j (q 1) 1 *
      deriv q 1 (Fin.castAdd 1 j) * velPartial (Fin.natAdd 1 ν)
      (lagrangianKineticEnergy mMass X) (q 1) (deriv q 1) 1) - 1 := by
    simp only [Fin.sum_univ_one, show (fun s ↦ αMat 0 0 (q 1) s) = fun _ ↦ 0 from rfl,
      deriv_const, show (fun q' ↦ αMat 0 0 q' 1) = fun _ ↦ 0 from rfl, partialDeriv_const,
      show (fun q' ↦ β 0 q' 1) = fun q' ↦ q' 0 from rfl, partialDeriv_coord]
    rw [hvp]; norm_num
  dsimp only at hv ⊢
  intro hbad
  simp only [Fin.sum_univ_one] at hv hbad hlin
  rw [mul_comm (αMat 0 0 (q 1) 1)] at hbad
  linarith [hv, hbad, hlin]

end LinearVoronecCounterexamples

/-! ### Worked Examples 10–15 and Acceleration Coefficients -/

section WorkedExamplesErrata

/-- Counterexample showing literal `T^*` of Example 10 (omitting `M_2`) fails when `M_2 ≠ 1`. -/
theorem ex10_restrictedKE_literal_counterexample :
    ∃ (M₁ M₂ : ℝ) (q : Fin 4 → ℝ) (v_m : Fin 2 → ℝ) (t : ℝ),
      0 < M₁ ∧ 0 < M₂ ∧ q 0 - q 1 ≠ 0 ∧ q 2 - q 3 ≠ 0 ∧
      restrictedKineticEnergy (ex10MassVec M₁ M₂) ex10Coords
          (explicitLinearAlpha ex10AlphaMat (fun _ _ _ ↦ 0)) q v_m t ≠
        (1 / 2 : ℝ) * M₁ * (1 + (ex10AlphaMat 0 0 q t) ^ 2) * v_m 0 ^ 2 +
          (1 / 2 : ℝ) * (1 + (ex10AlphaMat 1 1 q t) ^ 2) * v_m 1 ^ 2 := by
  refine ⟨1, 2, ![1, 0, 1, 0], ![1, 1], 0,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [ex10_restrictedKineticEnergy]
  simp [ex10AlphaMat_apply]

/-- Counterexample showing literal Example 10 equation 2 (`nonolesempi.tex:1333-1334`, printing an
extra `M_2` and `\dot{q}_1^2`) fails on a genuine two-point trajectory satisfying all hypotheses
of `ex10_equationsOfMotion`. -/
theorem ex10_eq2_literal_counterexample :
    ∃ (M₁ M₂ κ_s g : ℝ) (q : ℝ → Fin (2 + 2) → ℝ) (Φ : ℝ → Fin 4 → ℝ) (t : ℝ),
      0 < M₁ ∧ 0 < M₂ ∧ 0 < κ_s ∧
      q t 0 - q t 1 ≠ 0 ∧ q t 2 - q t 3 ≠ 0 ∧
      (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) ∧
      (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s) ∧
      (∀ᶠ s in 𝓝 t, ∀ ν : Fin 2,
        explicitConstraint (explicitLinearAlpha ex10AlphaMat (fun _ _ _ ↦ 0))
          ν (q s) (deriv q s) s = 0) ∧
      SatisfiesNewton (ex10MassVec M₁ M₂) (fun s ↦ ex10Coords (q s) s)
        (fun s ↦ ex10Force M₁ M₂ κ_s g (ex10Coords (q s) s)) Φ t ∧
      (∀ w : Fin 2 → ℝ, dotProduct (Φ t) (lncVirtualDisp ex10Coords ex10AlphaMat (q t) t w) = 0) ∧
      let α₂₂ := ex10AlphaMat 1 1 (q t) t
      let v₀ := deriv q t 0
      let a₁ := deriv (fun s ↦ deriv q s 1) t
      M₂ * (1 + α₂₂ ^ 2) * a₁ - M₂ * (1 / (q t 0 - q t 1)) * M₂ * (1 + α₂₂ ^ 2) * v₀ ^ 2 ≠
        κ_s * ((q t 0 - q t 1) + α₂₂ * (q t 2 - q t 3)) - M₂ * α₂₂ * g := by
  let c : ℝ := 1 + Real.pi / 4
  let t₀ : ℝ := Real.pi / 4
  let q : ℝ → Fin 4 → ℝ := fun τ ↦
    ![(c - τ) * Real.cos τ + Real.sin τ, Real.sin τ,
      (c - τ) * Real.sin τ - Real.cos τ, -Real.cos τ]
  let dq : ℝ → Fin 4 → ℝ := fun τ ↦
    ![-(c - τ) * Real.sin τ, Real.cos τ, (c - τ) * Real.cos τ, Real.sin τ]
  let ddq : ℝ → Fin 4 → ℝ := fun τ ↦
    ![Real.sin τ - (c - τ) * Real.cos τ, -Real.sin τ,
      -Real.cos τ - (c - τ) * Real.sin τ, Real.cos τ]
  let M₁ : ℝ := 1
  let M₂ : ℝ := 2
  let κ_s : ℝ := 2
  let g : ℝ := Real.sqrt 2
  let Φ : ℝ → Fin 4 → ℝ := fun s ↦
    linearMomentum (ex10MassVec M₁ M₂) (ex10Coords (ddq s) s) -
      ex10Force M₁ M₂ κ_s g (ex10Coords (q s) s)
  have hq_diff : ∀ τ : ℝ, DifferentiableAt ℝ q τ := fun τ ↦ coord_pi_diff fun i ↦ by
    fin_cases i
    · exact (((differentiableAt_const c).sub differentiableAt_id).mul
        Real.differentiableAt_cos).add Real.differentiableAt_sin
    · exact Real.differentiableAt_sin
    · exact (((differentiableAt_const c).sub differentiableAt_id).mul
        Real.differentiableAt_sin).sub Real.differentiableAt_cos
    · exact Real.differentiableAt_cos.neg
  have hdq_eq : deriv q = dq := by
    ext τ i; rw [← deriv_coord_apply (hq_diff τ) i]; fin_cases i
    · have hd : HasDerivAt (fun s ↦ (c - s) * Real.cos s + Real.sin s)
          ((0 - 1) * Real.cos τ + (c - τ) * (-Real.sin τ) + Real.cos τ) τ :=
        ((((hasDerivAt_const τ c).sub (hasDerivAt_id τ)).mul
          (Real.hasDerivAt_cos τ)).add (Real.hasDerivAt_sin τ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      change deriv (fun s ↦ (c - s) * Real.cos s + Real.sin s) τ = dq τ 0
      rw [hd.deriv]; simp [dq]; ring
    · have hd : HasDerivAt (fun s ↦ Real.sin s) (Real.cos τ) τ :=
        (Real.hasDerivAt_sin τ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      change deriv (fun s ↦ Real.sin s) τ = dq τ 1
      rw [hd.deriv]; simp [dq]
    · have hd : HasDerivAt (fun s ↦ (c - s) * Real.sin s - Real.cos s)
          ((0 - 1) * Real.sin τ + (c - τ) * Real.cos τ - (-Real.sin τ)) τ :=
        ((((hasDerivAt_const τ c).sub (hasDerivAt_id τ)).mul
          (Real.hasDerivAt_sin τ)).sub (Real.hasDerivAt_cos τ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      change deriv (fun s ↦ (c - s) * Real.sin s - Real.cos s) τ = dq τ 2
      rw [hd.deriv]; simp [dq]
    · have hd : HasDerivAt (fun s ↦ -Real.cos s) (-(-Real.sin τ)) τ :=
        (Real.hasDerivAt_cos τ).neg.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      change deriv (fun s ↦ -Real.cos s) τ = dq τ 3
      rw [hd.deriv]; simp [dq]
  have hdq_diff : ∀ τ : ℝ, DifferentiableAt ℝ (deriv q) τ := fun τ ↦ by
    rw [hdq_eq]; exact coord_pi_diff fun i ↦ by
      fin_cases i
      · exact (((differentiableAt_const c).sub differentiableAt_id).neg).mul
          Real.differentiableAt_sin
      · exact Real.differentiableAt_cos
      · exact ((differentiableAt_const c).sub differentiableAt_id).mul Real.differentiableAt_cos
      · exact Real.differentiableAt_sin
  have hddq_eq : deriv (deriv q) = ddq := by
    ext τ i; rw [← deriv_coord_apply (hdq_diff τ) i, hdq_eq]; fin_cases i
    · have hd : HasDerivAt (fun s ↦ -(c - s) * Real.sin s)
          (-(0 - 1) * Real.sin τ + -(c - τ) * Real.cos τ) τ :=
        (((hasDerivAt_const τ c).sub (hasDerivAt_id τ)).neg.mul
          (Real.hasDerivAt_sin τ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      change deriv (fun s ↦ -(c - s) * Real.sin s) τ = ddq τ 0
      rw [hd.deriv]; simp [ddq]; ring
    · have hd : HasDerivAt (fun s ↦ Real.cos s) (-Real.sin τ) τ :=
        (Real.hasDerivAt_cos τ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      change deriv (fun s ↦ Real.cos s) τ = ddq τ 1
      rw [hd.deriv]; simp [ddq]
    · have hd : HasDerivAt (fun s ↦ (c - s) * Real.cos s)
          ((0 - 1) * Real.cos τ + (c - τ) * (-Real.sin τ)) τ :=
        (((hasDerivAt_const τ c).sub (hasDerivAt_id τ)).mul
          (Real.hasDerivAt_cos τ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      change deriv (fun s ↦ (c - s) * Real.cos s) τ = ddq τ 2
      rw [hd.deriv]; simp [ddq]; ring
    · have hd : HasDerivAt (fun s ↦ Real.sin s) (Real.cos τ) τ :=
        (Real.hasDerivAt_sin τ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      change deriv (fun s ↦ Real.sin s) τ = ddq τ 3
      rw [hd.deriv]; simp [ddq]
  have hnbhd1 : ∀ᶠ s in 𝓝 t₀, 0 < s ∧ s < Real.pi / 2 :=
    isOpen_Ioo.mem_nhds ⟨div_pos Real.pi_pos (by norm_num),
      by change Real.pi / 4 < Real.pi / 2; linarith [Real.pi_pos]⟩
  have hnbhd2 : ∀ᶠ s in 𝓝 t₀, s < c :=
    isOpen_Iio.mem_nhds (by change Real.pi / 4 < 1 + Real.pi / 4; linarith)
  have hnbhd : ∀ᶠ s in 𝓝 t₀, (0 < s ∧ s < Real.pi / 2) ∧ s < c := hnbhd1.and hnbhd2
  have hconstr : ∀ᶠ s in 𝓝 t₀, ∀ ν : Fin 2,
      explicitConstraint (explicitLinearAlpha ex10AlphaMat (fun _ _ _ ↦ 0))
        ν (q s) (deriv q s) s = 0 := hnbhd.mono fun s ⟨⟨hs0, hs1⟩, hsc⟩ ν ↦ by
    have hcos : Real.cos s ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs1⟩).ne'
    have hsin : Real.sin s ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_pos])).ne'
    have hc_ne : c - s ≠ 0 := by linarith
    rw [explicitConstraint_apply, explicitLinearAlpha_apply, hdq_eq, Fin.sum_univ_two]
    fin_cases ν <;> (simp [ex10AlphaMat_apply, q, dq]; field_simp [hcos, hsin, hc_ne]; ring)
  have hnewton : SatisfiesNewton (ex10MassVec M₁ M₂) (fun s ↦ ex10Coords (q s) s)
      (fun s ↦ ex10Force M₁ M₂ κ_s g (ex10Coords (q s) s)) Φ t₀ := by
    have hperm : ∀ q' t', ex10Coords q' t' = fun k ↦ q' (Equiv.swap (1 : Fin 4) 2 k) :=
      fun q' _ ↦ funext fun k ↦ by
        rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) k with
          rfl | rfl | rfl | rfl <;>
          simp [ex10Coords_apply, Equiv.swap_apply_def]
    rw [satisfiesNewton_iff]
    have hQ : (fun s ↦ linearMomentum (ex10MassVec M₁ M₂)
        (deriv (fun τ ↦ ex10Coords (q τ) τ) s)) =
        fun s ↦ linearMomentum (ex10MassVec M₁ M₂) (ex10Coords (dq s) s) := by
      ext s i; rw [linearMomentum_apply, linearMomentum_apply]; congr 1
      have hcdq : DifferentiableAt ℝ (fun τ ↦ ex10Coords (q τ) τ) s := by
        rw [show (fun τ ↦ ex10Coords (q τ) τ) = fun τ k ↦ q τ (Equiv.swap (1 : Fin 4) 2 k) from
          funext fun τ ↦ hperm (q τ) τ]
        exact coord_pi_diff fun j ↦ differentiableAt_pi.mp (hq_diff s) _
      rw [← deriv_coord_apply hcdq i]
      fin_cases i <;>
        simp [ex10Coords_apply, ← hdq_eq, deriv_coord_apply (hq_diff s)]
    have hQ_d : deriv (fun s ↦ linearMomentum (ex10MassVec M₁ M₂)
        (deriv (fun τ ↦ ex10Coords (q τ) τ) s)) t₀ =
        linearMomentum (ex10MassVec M₁ M₂) (ex10Coords (ddq t₀) t₀) := by
      rw [hQ]; ext i
      have hcd : ∀ j : Fin 4, DifferentiableAt ℝ (fun s ↦ linearMomentum (ex10MassVec M₁ M₂)
          (ex10Coords (dq s) s) j) t₀ := fun j ↦ by
        simp only [linearMomentum_apply, hperm]
        have hdq_c : ∀ k : Fin 4, DifferentiableAt ℝ (fun s ↦ dq s k) t₀ := by
          rw [← hdq_eq]; exact differentiableAt_pi.mp (hdq_diff t₀)
        exact (hdq_c _).const_mul _
      rw [← deriv_coord_apply (coord_pi_diff hcd) i]
      have hdq_d : ∀ k : Fin 4, deriv (fun s ↦ dq s k) t₀ = ddq t₀ k := fun k ↦ by
        rw [← hdq_eq, deriv_coord_apply (hdq_diff t₀), hddq_eq]
      fin_cases i <;>
        simp [linearMomentum_apply, ex10Coords_apply, hdq_d]
    rw [hQ_d]; ext i; simp [Φ]
  have hq01 : q t₀ 0 - q t₀ 1 ≠ 0 := by
    rw [show q t₀ 0 - q t₀ 1 = Real.sqrt 2 / 2 by
      simp [q, t₀, c, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring]
    positivity
  have hq23 : q t₀ 2 - q t₀ 3 ≠ 0 := by
    rw [show q t₀ 2 - q t₀ 3 = Real.sqrt 2 / 2 by
      simp [q, t₀, c, Real.sin_pi_div_four, Real.cos_pi_div_four]]
    positivity
  have hideal : ∀ w : Fin 2 → ℝ,
      dotProduct (Φ t₀) (lncVirtualDisp ex10Coords ex10AlphaMat (q t₀) t₀ w) = 0 := fun w ↦ by
    have h00 : ex10AlphaMat 0 0 (q t₀) t₀ = -1 := by
      rw [ex10AlphaMat_apply]
      have hden : (q t₀ 2 - q t₀ 3) ≠ 0 := hq23
      simp [q, t₀, c, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hne : (Real.sqrt 2 / 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    have h11 : ex10AlphaMat 1 1 (q t₀) t₀ = 1 := by
      rw [ex10AlphaMat_apply]
      simp [q, t₀, c, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hne : (Real.sqrt 2 / 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    have ha0 : ddq t₀ 0 = 0 := by
      simp [ddq, t₀, c, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have ha1 : ddq t₀ 1 = -(Real.sqrt 2 / 2) := by
      simp [ddq, t₀, Real.sin_pi_div_four]
    have ha2 : ddq t₀ 2 = -Real.sqrt 2 := by
      simp [ddq, t₀, c, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
    have ha3 : ddq t₀ 3 = Real.sqrt 2 / 2 := by
      simp [ddq, t₀, Real.cos_pi_div_four]
    have hpos_m : ∀ (k a : Fin 4), posParamPartial ex10Coords (q t₀) t₀ k a =
        if a = (![0, 2, 1, 3] : Fin 4 → Fin 4) k then 1 else 0 := fun k a ↦ by
      rw [posParamPartial_apply]
      have ha : (fun q' ↦ ex10Coords q' t₀ a) =
          fun q' ↦ q' ((![0, 2, 1, 3] : Fin 4 → Fin 4) a) := funext fun q' ↦ by
        rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) a with
          rfl | rfl | rfl | rfl <;>
          simp [ex10Coords_apply]
      have hinv : (k = (![0, 2, 1, 3] : Fin 4 → Fin 4) a) ↔
          (a = (![0, 2, 1, 3] : Fin 4 → Fin 4) k) :=
        (by decide : ∀ x y : Fin 4,
          (x = (![0, 2, 1, 3] : Fin 4 → Fin 4) y) ↔
          (y = (![0, 2, 1, 3] : Fin 4 → Fin 4) x)) k a
      rw [ha, partialDeriv_coord]; simp only [hinv]
    simp only [lncVirtualDisp_apply, dotProduct, Fin.sum_univ_four, lncTangentVec_apply,
      hpos_m, Fin.sum_univ_two, Fin.reduceCastAdd, Fin.reduceNatAdd]
    rw [h00, h11]
    simp [ex10AlphaMat_apply, Φ, linearMomentum_apply, ex10MassVec_apply, ex10Coords_apply,
      ex10Force_apply, M₁, M₂, κ_s, g, ha0, ha1, ha2, ha3, q, t₀, c,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  refine ⟨M₁, M₂, κ_s, g, q, Φ, t₀, by norm_num, by norm_num, by norm_num, hq01, hq23,
    Filter.Eventually.of_forall hq_diff, Filter.Eventually.of_forall hdq_diff, hconstr, hnewton,
    hideal, ?_⟩
  have h11 : ex10AlphaMat 1 1 (q t₀) t₀ = 1 := by
    rw [ex10AlphaMat_apply]
    simp [q, t₀, c, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hne : (Real.sqrt 2 / 2 : ℝ) ≠ 0 := by positivity
    field_simp [hne]; ring
  have hv0 : deriv q t₀ 0 = -(Real.sqrt 2 / 2) := by
    rw [hdq_eq]; simp [dq, t₀, c, Real.sin_pi_div_four]
  have ha1 : deriv (fun s ↦ deriv q s 1) t₀ = -(Real.sqrt 2 / 2) := by
    rw [deriv_coord_apply (hdq_diff t₀) 1, hddq_eq]; simp [ddq, t₀, Real.sin_pi_div_four]
  have hq01' : q t₀ 0 - q t₀ 1 = Real.sqrt 2 / 2 := by
    simp [q, t₀, c, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hq23' : q t₀ 2 - q t₀ 3 = Real.sqrt 2 / 2 := by
    simp [q, t₀, c, Real.sin_pi_div_four, Real.cos_pi_div_four]
  dsimp only
  rw [h11, hv0, ha1, hq01', hq23']
  intro hbad
  dsimp only [M₂, κ_s, g] at hbad
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsq2] at hbad
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Counterexample showing the literal RHS `\pm g \dot{q}_1 R` printed in Example 11
(`nonolesempi.tex:1498`) fails on a genuine constant-speed particle trajectory satisfying all
hypotheses of `ex11_equationsOfMotion`. -/
theorem ex11_rhs_literal_counterexample :
    ∃ (M g s : ℝ) (C : ℝ → ℝ) (q : ℝ → Fin (2 + 1) → ℝ) (Φ : ℝ → Fin 3 → ℝ) (t : ℝ),
      0 < M ∧ 0 < C t ∧ s ^ 2 = 1 ∧ ContDiffAt ℝ 2 C t ∧
      0 < (C t) ^ 2 - (deriv q t 0 ^ 2 + deriv q t 1 ^ 2) ∧
      (∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ) ∧
      (∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (deriv q) τ) ∧
      (∀ᶠ τ in 𝓝 t, explicitConstraint (constSpeedAlpha s C) 0 (q τ) (deriv q τ) τ = 0) ∧
      SatisfiesNewton (fun _ : Fin 3 ↦ M) q (fun _ ↦ ![0, 0, -M * g]) Φ t ∧
      (∀ w : Fin 2 → ℝ, dotProduct (Φ t)
        (nncVirtualDisp (fun q' _ ↦ q') (constSpeedAlpha s C) (q t)
          (projFirst 2 1 (deriv q t)) t w) = 0) ∧
      let v₀ := deriv q t 0; let v₁ := deriv q t 1
      let a₀ := deriv (fun τ ↦ deriv q τ 0) t; let a₁ := deriv (fun τ ↦ deriv q τ 1) t
      let R := (C t) ^ 2 - (v₀ ^ 2 + v₁ ^ 2)
      ((C t) ^ 2 - v₁ ^ 2) * a₀ + v₀ * (v₁ * a₁ - C t * deriv C t) ≠ g * v₀ * R ∧
      ((C t) ^ 2 - v₁ ^ 2) * a₀ + v₀ * (v₁ * a₁ - C t * deriv C t) ≠ -(g * v₀ * R) := by
  let t₀ : ℝ := 2 * Real.pi / 3
  let q : ℝ → Fin 3 → ℝ := fun τ ↦ ![-8 * Real.cos (τ / 4), 0, 8 * Real.sin (τ / 4)]
  let dq : ℝ → Fin 3 → ℝ := fun τ ↦ ![2 * Real.sin (τ / 4), 0, 2 * Real.cos (τ / 4)]
  let ddq : ℝ → Fin 3 → ℝ := fun τ ↦ ![(1 / 2) * Real.cos (τ / 4), 0, -(1 / 2) * Real.sin (τ / 4)]
  let Φ : ℝ → Fin 3 → ℝ := fun τ ↦ ddq τ - ![0, 0, -1]
  have hq_diff : ∀ τ : ℝ, DifferentiableAt ℝ q τ := fun τ ↦ coord_pi_diff fun i ↦ by
    fin_cases i
    · exact ((Real.differentiableAt_cos).comp τ (differentiableAt_id.div_const 4)).const_mul _
    · exact differentiableAt_const _
    · exact ((Real.differentiableAt_sin).comp τ (differentiableAt_id.div_const 4)).const_mul _
  have hdq_eq : deriv q = dq := by
    ext τ i; rw [← deriv_coord_apply (hq_diff τ) i]; fin_cases i
    · have hd : HasDerivAt (fun s ↦ -8 * Real.cos (s / 4))
          (-8 * (-Real.sin (τ / 4) * (1 / 4))) τ :=
        (((Real.hasDerivAt_cos (τ / 4)).comp τ
          ((hasDerivAt_id τ).div_const 4)).const_mul (-8)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      change deriv (fun s ↦ -8 * Real.cos (s / 4)) τ = dq τ 0
      rw [hd.deriv]; simp [dq]; ring
    · simp [q, dq]
    · have hd : HasDerivAt (fun s ↦ 8 * Real.sin (s / 4))
          (8 * (Real.cos (τ / 4) * (1 / 4))) τ :=
        (((Real.hasDerivAt_sin (τ / 4)).comp τ
          ((hasDerivAt_id τ).div_const 4)).const_mul 8).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      change deriv (fun s ↦ 8 * Real.sin (s / 4)) τ = dq τ 2
      rw [hd.deriv]; simp [dq]; ring
  have hdq_diff : ∀ τ : ℝ, DifferentiableAt ℝ (deriv q) τ := fun τ ↦ by
    rw [hdq_eq]; exact coord_pi_diff fun i ↦ by
      fin_cases i
      · exact ((Real.differentiableAt_sin).comp τ (differentiableAt_id.div_const 4)).const_mul _
      · exact differentiableAt_const _
      · exact ((Real.differentiableAt_cos).comp τ (differentiableAt_id.div_const 4)).const_mul _
  have hddq_eq : deriv (deriv q) = ddq := by
    ext τ i; rw [← deriv_coord_apply (hdq_diff τ) i, hdq_eq]; fin_cases i
    · have hd : HasDerivAt (fun s ↦ 2 * Real.sin (s / 4))
          (2 * (Real.cos (τ / 4) * (1 / 4))) τ :=
        (((Real.hasDerivAt_sin (τ / 4)).comp τ
          ((hasDerivAt_id τ).div_const 4)).const_mul 2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      change deriv (fun s ↦ 2 * Real.sin (s / 4)) τ = ddq τ 0
      rw [hd.deriv]; simp [ddq]; ring
    · simp [dq, ddq]
    · have hd : HasDerivAt (fun s ↦ 2 * Real.cos (s / 4))
          (2 * (-Real.sin (τ / 4) * (1 / 4))) τ :=
        (((Real.hasDerivAt_cos (τ / 4)).comp τ
          ((hasDerivAt_id τ).div_const 4)).const_mul 2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      change deriv (fun s ↦ 2 * Real.cos (s / 4)) τ = ddq τ 2
      rw [hd.deriv]; simp [ddq]; ring
  have hnbhd : ∀ᶠ τ in 𝓝 t₀, 0 < τ / 4 ∧ τ / 4 < Real.pi / 2 :=
    ((continuous_id.div_const 4).continuousAt.tendsto.eventually
      (isOpen_Ioo.mem_nhds ⟨by dsimp [t₀]; positivity, by dsimp [t₀]; linarith [Real.pi_pos]⟩))
  have hconstr : ∀ᶠ τ in 𝓝 t₀,
      explicitConstraint (constSpeedAlpha 1 (fun _ ↦ 2)) 0 (q τ) (deriv q τ) τ = 0 :=
    hnbhd.mono fun τ ⟨_, hhi⟩ ↦ by
      have hcpos : 0 ≤ 2 * Real.cos (τ / 4) :=
        mul_nonneg (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩).le
      rw [explicitConstraint_apply, constSpeedAlpha_apply, hdq_eq]
      simp only [projFirst_apply, dq]
      change 2 * Real.cos (τ / 4) -
          1 * Real.sqrt ((2 : ℝ) ^ 2 - ((2 * Real.sin (τ / 4)) ^ 2 + 0 ^ 2)) = 0
      rw [one_mul, show (2 : ℝ) ^ 2 - ((2 * Real.sin (τ / 4)) ^ 2 + 0 ^ 2) =
          (2 * Real.cos (τ / 4)) ^ 2 by
        linear_combination -4 * Real.sin_sq_add_cos_sq (τ / 4), Real.sqrt_sq hcpos, sub_self]
  have hnewton : SatisfiesNewton (fun _ : Fin 3 ↦ 1) q (fun _ ↦ ![0, 0, -1 * 1]) Φ t₀ := by
    rw [satisfiesNewton_iff, show (fun τ ↦ linearMomentum (fun _ : Fin 3 ↦ 1) (deriv q τ)) =
        deriv q from funext fun τ ↦ funext fun i ↦ by simp [linearMomentum_apply], hddq_eq]
    ext i
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
      simp [Φ, ddq]
  have ht_eq : t₀ / 4 = Real.pi / 6 := by dsimp [t₀]; ring
  have hv0 : deriv q t₀ 0 = 1 := by rw [hdq_eq]; simp [dq, ht_eq, Real.sin_pi_div_six]
  have hv1 : deriv q t₀ 1 = 0 := by rw [hdq_eq]; simp [dq]
  have ha0 : deriv (fun τ ↦ deriv q τ 0) t₀ = Real.sqrt 3 / 4 := by
    rw [deriv_coord_apply (hdq_diff t₀) 0, hddq_eq]
    simp [ddq, ht_eq, Real.cos_pi_div_six]; ring
  have hR : 0 < (2 : ℝ) ^ 2 - (deriv q t₀ 0 ^ 2 + deriv q t₀ 1 ^ 2) := by
    rw [hv0, hv1]; norm_num
  have hR' : 0 < (2 : ℝ) ^ 2 - (projFirst 2 1 (deriv q t₀) 0 ^ 2 +
      projFirst 2 1 (deriv q t₀) 1 ^ 2) := by simpa [projFirst_apply] using hR
  have hideal : ∀ w : Fin 2 → ℝ, dotProduct (Φ t₀) (nncVirtualDisp (fun q' _ ↦ q')
      (constSpeedAlpha 1 (fun _ ↦ 2)) (q t₀) (projFirst 2 1 (deriv q t₀)) t₀ w) = 0 := fun w ↦ by
    have hpd0 : partialDeriv 0 (fun u ↦ constSpeedAlpha 1 (fun _ ↦ 2) 0 (q t₀) u t₀)
        (projFirst 2 1 (deriv q t₀)) = -(1 / Real.sqrt 3) := by
      rw [constSpeedAlpha_partialDeriv_local 1 (fun _ ↦ 2) (q t₀) _ t₀ hR' 0]
      simp [projFirst_apply, hv0, hv1]; norm_num; ring
    have hpd1 : partialDeriv 1 (fun u ↦ constSpeedAlpha 1 (fun _ ↦ 2) 0 (q t₀) u t₀)
        (projFirst 2 1 (deriv q t₀)) = 0 := by
      rw [constSpeedAlpha_partialDeriv_local 1 (fun _ ↦ 2) (q t₀) _ t₀ hR' 1]
      simp [projFirst_apply, hv1]
    simp only [nncVirtualDisp_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.sum_univ_one, nncTangentVec_apply, posParamPartial_cartesian, Pi.single_apply,
      Fin.reduceCastAdd, Fin.reduceNatAdd, Fin.reduceEq]
    rw [hpd0, hpd1]
    simp [Φ, ddq, ht_eq, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; rw [hsq3]; ring
  refine ⟨1, 1, 1, fun _ ↦ 2, q, Φ, t₀, zero_lt_one, by norm_num, one_pow 2, contDiffAt_const, hR,
    Filter.Eventually.of_forall hq_diff, Filter.Eventually.of_forall hdq_diff, hconstr, hnewton,
    hideal, ?_⟩
  dsimp only
  rw [hv0, hv1, ha0, deriv_const]
  norm_num
  constructor <;> intro h <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end WorkedExamplesErrata

end Papers.arxiv_2305_17136
