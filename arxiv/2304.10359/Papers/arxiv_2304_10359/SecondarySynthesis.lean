module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yankai Lin, Michelle S. Chong, Carlos
   Murguia, "Secondary Controller Design for the Safety of Nonlinear Systems via Sum-of-Squares
   Programming", arXiv:2304.10359 (v1), https://arxiv.org/abs/2304.10359v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10359.InvariantSetAnalysis

/-!
# Secondary Output-Feedback Controller Synthesis via Sum-of-Squares Programming

This module formalizes Section V (`\label{sec4}`, Eqs. `(16)`–`(19)`) of Yankai Lin, Michelle S.
Chong, and Carlos Murguia, *Secondary Controller Design for the Safety of Nonlinear Systems via
Sum-of-Squares Programming* (`arXiv:2304.10359v1`), in Lean with standard axioms:

1. **Secondary output-feedback closed-loop dynamics `(16)`**:
   polynomial static secondary controller evaluation `evalPolyVec`, closed-loop field
   `secondaryClosedLoopField`, interconnection identity, and `MvPolynomial.aeval` closed-loop
   polynomial realization `secondaryClosedLoopPoly`.
2. **Theorem 2 (`\label{T2}`, Eq. `(17)` `\label{sosT2}`)**: SOS synthesis certificate
   `IsSecondarySynthesisSOSCert` and closed-loop reachability safety
   `secondary_safety_of_sosCert` proved directly via `InvariantSetAnalysis`'s
   `reachableSet_subset_polySuperlevelSet_of_sosCert` applied to `secondaryClosedLoopPoly`.
3. **Corollary 2 (`\label{C2}`, Eq. `(18)` `\label{sosC2}`)**: explicit counterexamples
   (`printed_ellipsoid_sos_counterexample` and `counterexample_cor2_printed_reachableSet`) to the
   printed constraint `xᵀ P x - λ₅(1 - V(x)) ∈ Σ[x]`, repaired containment constraint
   `1 - xᵀ P x - λ₅(1 - V(x)) ∈ Σ[x]`, enclosure/safety `repaired_ellipsoid_synthesis_safety`,
   and minimal-volume optimality `repaired_cor2_minimal_volume` via `InvariantSetAnalysis`'s
   `volume_ellipsoidSet_le_iff_neg_log_det_le`.
4. **Slack-relaxed synthesis `(19)` and alternating search**:
   `IsSlackSecondarySOSCert`, recovery of safety when `ε ≤ 0`, joint block convexity in
   `(h_s, λ₁, λ₂, λ₃, λ₄, ε)` for fixed `V`, block convexity in `(V, λ₂, λ₄, ε)` for fixed
   `(h_s, λ₁, λ₃)`, monotonicity of alternating minimization, and Remark 5 initialization from
   primary safety (`h_s = 0`).
5. **Counterexample to asymptotic stability of the origin**: explicit 1-state polynomial control
   system satisfying all hypotheses of Theorem 2 (`reachableSet ⊆ S`) while admitting a nonzero
   equilibrium trajectory when `a = 0`.

## Main declarations

- `Papers.arxiv_2304_10359.evalPolyVec`,
  `Papers.arxiv_2304_10359.secondaryClosedLoopField`,
  `Papers.arxiv_2304_10359.secondaryClosedLoopField_eq_stackState`,
  `Papers.arxiv_2304_10359.secondaryClosedLoopPoly`,
  `Papers.arxiv_2304_10359.evalPolyField_secondaryClosedLoopPoly`.
- `Papers.arxiv_2304_10359.IsSecondarySynthesisSOSCert`,
  `Papers.arxiv_2304_10359.secondary_safety_of_sosCert`.
- `Papers.arxiv_2304_10359.printed_ellipsoid_sos_counterexample`,
  `Papers.arxiv_2304_10359.counterexample_cor2_printed_reachableSet`,
  `Papers.arxiv_2304_10359.IsRepairedEllipsoidSynthesisSOSCert`,
  `Papers.arxiv_2304_10359.repaired_ellipsoid_synthesis_safety`,
  `Papers.arxiv_2304_10359.repaired_cor2_minimal_volume`.
- `Papers.arxiv_2304_10359.IsSlackSecondarySOSCert`,
  `Papers.arxiv_2304_10359.isSecondarySynthesisSOSCert_of_slack`,
  `Papers.arxiv_2304_10359.convex_slackSecondaryFixedVSet`,
  `Papers.arxiv_2304_10359.convex_slackSecondaryFixedControllerSet`,
  `Papers.arxiv_2304_10359.alternatingSearch_slack_monotone`,
  `Papers.arxiv_2304_10359.isSlackSecondarySOSCert_zero_of_primary`.
- `Papers.arxiv_2304_10359.safety_without_origin_asymptotic_stability`.

## Source correspondence

Corresponds to `arXiv:2304.10359v1` (`root.tex`, Section V
`\label{sec4}`, lines 300–365):
- Eq. `(16)`: `evalPolyVec`, `secondaryClosedLoopField`,
  `secondaryClosedLoopField_eq_stackState`, `secondaryClosedLoopPoly`,
  `evalPolyField_secondaryClosedLoopPoly`.
- Theorem 2, Eq. `(17)`: `IsSecondarySynthesisSOSCert`,
  `secondary_safety_of_sosCert`.
- Corollary 2, Eq. `(18)`:
  `printed_ellipsoid_sos_counterexample`, `counterexample_cor2_printed_reachableSet`,
  `IsRepairedEllipsoidSynthesisSOSCert`, `repaired_ellipsoid_synthesis_safety`,
  `repaired_cor2_minimal_volume`.
- Eq. `(19)`, alternating search, and Remark 5: `IsSlackSecondarySOSCert`,
  `isSecondarySynthesisSOSCert_of_slack`, `convex_slackSecondaryFixedVSet`,
  `convex_slackSecondaryFixedControllerSet`, `alternatingSearch_slack_monotone`,
  `isSlackSecondarySOSCert_zero_of_primary`.
- Section V closing discussion (line 364): `safety_without_origin_asymptotic_stability`.

## Formalization Notes

In Corollary 2 (`\label{C2}`, Eq. `(18)` `\label{sosC2}`), the printed fourth SOS constraint
`xᵀ P x - λ₅(1 - V(x)) ∈ Σ[x]` certifies `V(x) ≤ 1 → xᵀ P x ≥ 0` rather than `xᵀ P x ≤ 1`,
and fails to imply `R̃_a ⊆ E_P` (see `printed_ellipsoid_sos_counterexample` and
`counterexample_cor2_printed_reachableSet`). Replacing it by `1 - xᵀ P x - λ₅(1 - V(x)) ∈ Σ[x]`
yields `E_a ⊆ E_P`, `R̃_a ⊆ E_P ∩ S`, and minimal volume via `-log det(P)` (see
`repaired_ellipsoid_synthesis_safety` and `repaired_cor2_minimal_volume`). See
`README.md#formalization-notes`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2304_10359

private lemma eval_aeval_poly {σ τ : Type*} (v : τ → ℝ) (sub : σ → MvPolynomial τ ℝ)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval v (MvPolynomial.aeval sub p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (sub i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-! ### Secondary output-feedback closed-loop dynamics (16) and polynomial realization -/

section ClosedLoopSecondary

variable {np nc ny nu nxs ns k m : ℕ}

/-- Componentwise evaluation of a polynomial vector `p : Fin k → MvPolynomial (Fin m) ℝ`
at `z : Fin m → ℝ`. -/
@[expose] noncomputable def evalPolyVec (p : Fin k → MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) :
    Fin k → ℝ := fun i ↦ MvPolynomial.eval z (p i)

theorem evalPolyVec_def (p : Fin k → MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) :
    evalPolyVec p z = fun i ↦ MvPolynomial.eval z (p i) := rfl

@[simp, grind =] theorem evalPolyVec_apply (p : Fin k → MvPolynomial (Fin m) ℝ)
    (z : Fin m → ℝ) (i : Fin k) : evalPolyVec p z i = MvPolynomial.eval z (p i) := rfl

@[simp] theorem evalPolyVec_zero (z : Fin m → ℝ) :
    evalPolyVec (0 : Fin k → MvPolynomial (Fin m) ℝ) z = 0 := by ext i; simp

/-- Closed-loop vector field `f̃(x, a) = f(x, a) + g(x) h_s(x_s)` of Eq. `(16)` with static
polynomial secondary controller `h_s : Fin ns → MvPolynomial (Fin nxs) ℝ`. -/
@[expose] noncomputable def secondaryClosedLoopField (P : ControlPlant np ny nu)
    (C : DynamicPrimaryController nc ny nu) (Cs : Matrix (Fin nxs) (Fin ny) ℝ)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (x : Fin (np + nc) → ℝ) (a : Fin (nu + ny) → ℝ) : Fin (np + nc) → ℝ :=
  interconnectedDrift P C x a +
    (interconnectedInputMatrix P Eu x).mulVec
      (evalPolyVec hs (secondaryMeasurement P Cs (plantState x)))

theorem secondaryClosedLoopField_def (P : ControlPlant np ny nu)
    (C : DynamicPrimaryController nc ny nu) (Cs : Matrix (Fin nxs) (Fin ny) ℝ)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (x : Fin (np + nc) → ℝ) (a : Fin (nu + ny) → ℝ) :
    secondaryClosedLoopField P C Cs Eu hs x a =
      interconnectedDrift P C x a +
        (interconnectedInputMatrix P Eu x).mulVec
          (evalPolyVec hs (secondaryMeasurement P Cs (plantState x))) := rfl

@[simp] theorem secondaryClosedLoopField_zero (P : ControlPlant np ny nu)
    (C : DynamicPrimaryController nc ny nu) (Cs : Matrix (Fin nxs) (Fin ny) ℝ)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (x : Fin (np + nc) → ℝ) (a : Fin (nu + ny) → ℝ) :
    secondaryClosedLoopField P C Cs Eu (0 : Fin ns → MvPolynomial (Fin nxs) ℝ) x a =
      interconnectedDrift P C x a := by simp [secondaryClosedLoopField_def]

/-- `secondaryClosedLoopField` agrees with the stacked plant and primary-controller derivatives
under `u = u_p + E_u h_s(C_s h_p(x_p))`. -/
theorem secondaryClosedLoopField_eq_stackState (P : ControlPlant np ny nu)
    (C : DynamicPrimaryController nc ny nu) (Cs : Matrix (Fin nxs) (Fin ny) ℝ)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (x : Fin (np + nc) → ℝ) (a : Fin (nu + ny) → ℝ) :
    stackState
      (plantDeriv P (plantState x)
        (combinedControlInput (primaryControlSignal C (controllerState x) (actuatorAttack a))
          Eu (evalPolyVec hs (secondaryMeasurement P Cs (plantState x)))))
      (primaryControllerDeriv C (controllerState x) (P.hp (plantState x)) (sensorAttack a)) =
      secondaryClosedLoopField P C Cs Eu hs x a :=
  interconnected_closedLoop_eq P C Cs Eu (evalPolyVec hs) x a

/-- Explicit closed-loop polynomial vector field `f̃(x, a) = f(x, a) + g(x) h_s(x_s(x))`
assembled via `MvPolynomial.aeval`. -/
@[expose] noncomputable def secondaryClosedLoopPoly
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ) :
    Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ :=
  fun i ↦ fPoly i + ∑ j : Fin ns,
    liftStatePoly (gPoly i j) * liftStatePoly (MvPolynomial.aeval xsPoly (hs j))

theorem secondaryClosedLoopPoly_def
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ) :
    secondaryClosedLoopPoly fPoly gPoly xsPoly hs =
      fun i ↦ fPoly i + ∑ j : Fin ns,
        liftStatePoly (gPoly i j) * liftStatePoly (MvPolynomial.aeval xsPoly (hs j)) := rfl

@[simp] theorem secondaryClosedLoopPoly_zero
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ) :
    secondaryClosedLoopPoly fPoly gPoly xsPoly (0 : Fin ns → MvPolynomial (Fin nxs) ℝ) =
      fPoly := by ext i; simp [secondaryClosedLoopPoly_def]

/-- `secondaryClosedLoopPoly` is affine in `hs`. -/
theorem secondaryClosedLoopPoly_affine_comb
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    {hs₁ hs₂ : Fin ns → MvPolynomial (Fin nxs) ℝ} {a b : ℝ} (hab : a + b = 1) :
    secondaryClosedLoopPoly fPoly gPoly xsPoly (a • hs₁ + b • hs₂) =
      a • secondaryClosedLoopPoly fPoly gPoly xsPoly hs₁ +
        b • secondaryClosedLoopPoly fPoly gPoly xsPoly hs₂ := by
  ext i
  simp only [secondaryClosedLoopPoly_def, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    liftStatePoly_add, liftStatePoly_smul, smul_add, Finset.smul_sum]
  have hf : fPoly i = a • fPoly i + b • fPoly i := by rw [← add_smul, hab, one_smul]
  conv_lhs => rw [hf]
  have hsum :
      (∑ j : Fin ns, liftStatePoly (m := nu + ny) (gPoly i j) *
        (a • liftStatePoly (m := nu + ny) (MvPolynomial.aeval xsPoly (hs₁ j)) +
          b • liftStatePoly (m := nu + ny) (MvPolynomial.aeval xsPoly (hs₂ j)))) =
      (∑ j : Fin ns, a • (liftStatePoly (m := nu + ny) (gPoly i j) *
          liftStatePoly (m := nu + ny) (MvPolynomial.aeval xsPoly (hs₁ j)))) +
        ∑ j : Fin ns, b • (liftStatePoly (m := nu + ny) (gPoly i j) *
          liftStatePoly (m := nu + ny) (MvPolynomial.aeval xsPoly (hs₂ j))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_add, mul_smul_comm, mul_smul_comm]
  rw [hsum]; abel

/-- Evaluation of `secondaryClosedLoopPoly` reproduces `secondaryClosedLoopField` whenever
`(f, g, x_s)` are realized by `(fPoly, gPoly, xsPoly)`. -/
theorem evalPolyField_secondaryClosedLoopPoly (P : ControlPlant np ny nu)
    (C : DynamicPrimaryController nc ny nu) (Cs : Matrix (Fin nxs) (Fin ny) ℝ)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hf : ∀ x a, interconnectedDrift P C x a = evalPolyField fPoly x a)
    (hg : ∀ x, interconnectedInputMatrix P Eu x = evalPolyMatrix gPoly x)
    (hxs : ∀ x, secondaryMeasurement P Cs (plantState x) = evalPolyVec xsPoly x)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ) (x : Fin (np + nc) → ℝ)
    (a : Fin (nu + ny) → ℝ) :
    evalPolyField (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) x a =
      secondaryClosedLoopField P C Cs Eu hs x a := by
  ext i
  simp only [evalPolyField_apply, secondaryClosedLoopPoly_def, evalStateAttack_add,
    evalStateAttack_sum, evalStateAttack_mul, evalStateAttack_liftStatePoly,
    secondaryClosedLoopField_def, Pi.add_apply, hf x a, hg x, hxs x, Matrix.mulVec, dotProduct,
    evalPolyMatrix_apply, evalPolyVec_apply, eval_aeval_poly, ← evalPolyVec_def]

end ClosedLoopSecondary

/-! ### Theorem 2 (Eq. (17)): Secondary controller SOS synthesis and safety -/

section Theorem2

variable {np nc ny nu nxs ns : ℕ}

/-- Sum-of-squares synthesis certificate of Theorem 2 (`\label{T2}`, Eq. `(17)`
`\label{sosT2}`). -/
@[expose] def IsSecondarySynthesisSOSCert (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ)
    (lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ) : Prop :=
  IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
    IsSumSq (s - lam1 * (1 - V)) ∧
    IsSumSq (1 - V - lam2 * T) ∧
    IsSumSq (-polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) -
      lam3 * (liftStatePoly V - 1) - lam4 * A)

theorem isSecondarySynthesisSOSCert_def (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ)
    (lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ) :
    IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 =
      (IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
        IsSumSq (s - lam1 * (1 - V)) ∧
        IsSumSq (1 - V - lam2 * T) ∧
        IsSumSq (-polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) -
          lam3 * (liftStatePoly V - 1) - lam4 * A)) := rfl

@[simp, grind =] theorem isSecondarySynthesisSOSCert_iff
    {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    {hs : Fin ns → MvPolynomial (Fin nxs) ℝ}
    {V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ} :
    IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 ↔
      IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
        IsSumSq (s - lam1 * (1 - V)) ∧
        IsSumSq (1 - V - lam2 * T) ∧
        IsSumSq (-polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) -
          lam3 * (liftStatePoly V - 1) - lam4 * A) := Iff.rfl

/-- Viewing a Theorem 2 synthesis certificate `(17)` for `(f, g, x_s, h_s)` as a Theorem 1 primary
certificate `(13)` for the closed-loop polynomial vector field `f̃`. -/
theorem IsSecondarySynthesisSOSCert.toPrimarySafetySOSCert
    {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    {hs : Fin ns → MvPolynomial (Fin nxs) ℝ}
    {V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    (hcert : IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4) :
    IsPrimarySafetySOSCert s T V A (secondaryClosedLoopPoly fPoly gPoly xsPoly hs)
      lam1 lam2 lam3 lam4 :=
  isPrimarySafetySOSCert_iff.mpr (isSecondarySynthesisSOSCert_iff.mp hcert)

/-- Set inclusions `T ⊆ E_a ⊆ S` implied by the first two SOS conditions of `(17)`. -/
theorem secondary_sublevel_containment_of_sosCert {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    {hs : Fin ns → MvPolynomial (Fin nxs) ℝ}
    {V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    (hcert : IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4) :
    polySuperlevelSet T ⊆ polySublevelOne V ∧ polySublevelOne V ⊆ polySuperlevelSet s :=
  ⟨hcert.toPrimarySafetySOSCert.init_subset_polySublevelOne,
    hcert.toPrimarySafetySOSCert.polySublevelOne_subset_safe⟩

/-- **Theorem 2**: if `(h_s, V, λ₁, λ₂, λ₃, λ₄)` satisfies the SOS conditions
`(17)`, then the closed-loop reachable set `R̃_a` under `h_s` is contained in `S` and the
closed-loop system `(16)` is safe. -/
theorem secondary_safety_of_sosCert (P : ControlPlant np ny nu)
    (C : DynamicPrimaryController nc ny nu) (Cs : Matrix (Fin nxs) (Fin ny) ℝ)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    (hf : ∀ x a, interconnectedDrift P C x a = evalPolyField fPoly x a)
    (hg : ∀ x, interconnectedInputMatrix P Eu x = evalPolyMatrix gPoly x)
    (hxs : ∀ x, secondaryMeasurement P Cs (plantState x) = evalPolyVec xsPoly x)
    {hs : Fin ns → MvPolynomial (Fin nxs) ℝ}
    {V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    (hcert : IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4) :
    reachableSet (secondaryClosedLoopField P C Cs Eu hs) (polySuperlevelSet T)
        (polyAttackRelation A) ⊆ polySuperlevelSet s ∧
      IsSafeDrivenSystem (secondaryClosedLoopField P C Cs Eu hs) (polySuperlevelSet T)
        (polyAttackRelation A) (polySuperlevelSet s) := by
  have hfeq : secondaryClosedLoopField P C Cs Eu hs =
      evalPolyField (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) :=
    funext fun x ↦ funext fun a ↦
      (evalPolyField_secondaryClosedLoopPoly P C Cs Eu fPoly gPoly xsPoly hf hg hxs hs x a).symm
  have hsub : reachableSet (secondaryClosedLoopField P C Cs Eu hs) (polySuperlevelSet T)
      (polyAttackRelation A) ⊆ polySuperlevelSet s := by
    rw [hfeq]
    exact (reachableSet_subset_polySuperlevelSet_of_sosCert hcert.toPrimarySafetySOSCert).2
  exact ⟨hsub, isSafeDrivenSystem_iff_reachableSet_subset.mpr hsub⟩

end Theorem2

/-! ### Corollary 2 (Eq. (18)): Ellipsoidal outer-approximation repair and volume minimization -/

section Corollary2

/-- **Counterexample to the printed fourth constraint in Eq. `(18)`**:
for `n = 1`, `V(x) = x₀²`, `λ₅ = 0`, and `P = [[2]] ≻ 0`, `xᵀ P x - λ₅(1 - V(x)) = 2 x₀²` is a
sum of squares, yet `x = [1]` satisfies `V(x) = 1 ≤ 1` while `xᵀ P x = 2 > 1`. -/
theorem printed_ellipsoid_sos_counterexample :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (V lam5 : MvPolynomial (Fin 1) ℝ) (x : Fin 1 → ℝ),
      P.PosDef ∧ IsSumSq lam5 ∧ IsSumSq (quadFormPoly P - lam5 * (1 - V)) ∧
        x ∈ polySublevelOne V ∧ x ∉ ellipsoidSet P := by
  refine ⟨!![2], MvPolynomial.X 0 ^ 2, 0, ![1], ?_, IsSumSq.zero, ?_, ?_, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by rw [Fin.eq_zero i, h0]; rfl)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    nlinarith [mul_self_pos.mpr hv0]
  · have hq : quadFormPoly (!![(2 : ℝ)]) - 0 * (1 - MvPolynomial.X 0 ^ 2) =
        MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 0 := by
      simp only [quadFormPoly_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, map_ofNat, zero_mul, sub_zero]
      ring
    rw [hq]
    exact (IsSumSq.mul_self (MvPolynomial.X 0)).add (IsSumSq.mul_self (MvPolynomial.X 0))
  · simp
  · simp [Matrix.mulVec, dotProduct]

/-- **Closed-loop counterexample to printed Corollary 2 (`\label{C2}`, Eq. `(18)`)**: for the
1-state regular plant `ẋ = u`, `y = x`, zero primary controller, `C_s = 1`, `E_u = 1`, secondary
law `h_s(x₀) = x₀ - 2 x₀³`, `s(x) = T(x) = 1 - x₀²`, `A(x, a) = 1 - a_u²`, `V(x) = x₀²`, and
`P = [[2]] ≻ 0`, all four printed Eq. `(18)` SOS constraints hold, yet `[1] ∈ R̃_a ⊆ S` while
`[1] ∉ E_P` (so `R̃_a ⊈ E_P`). -/
theorem counterexample_cor2_printed_reachableSet :
    let P : ControlPlant 1 1 1 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun xp ↦ xp⟩
    let C : DynamicPrimaryController 0 1 1 := ⟨fun _ _ ↦ 0, fun _ ↦ 0⟩
    let Cs : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Eu : Matrix (Fin 1) (Fin 1) ℝ := 1
    let fPoly : Fin (1 + 0) → MvPolynomial (Fin (1 + 0) ⊕ Fin (1 + 1)) ℝ :=
      ![MvPolynomial.X (Sum.inr (Fin.castAdd 1 0))]
    let gPoly : Matrix (Fin (1 + 0)) (Fin 1) (MvPolynomial (Fin (1 + 0)) ℝ) := 1
    let xsPoly : Fin 1 → MvPolynomial (Fin (1 + 0)) ℝ := ![MvPolynomial.X 0]
    let hs : Fin 1 → MvPolynomial (Fin 1) ℝ := ![MvPolynomial.X 0 - 2 * MvPolynomial.X 0 ^ 3]
    let s : MvPolynomial (Fin (1 + 0)) ℝ := 1 - MvPolynomial.X 0 ^ 2
    let T : MvPolynomial (Fin (1 + 0)) ℝ := 1 - MvPolynomial.X 0 ^ 2
    let A : MvPolynomial (Fin (1 + 0) ⊕ Fin (1 + 1)) ℝ :=
      1 - MvPolynomial.X (Sum.inr (Fin.castAdd 1 0)) ^ 2
    let V : MvPolynomial (Fin (1 + 0)) ℝ := MvPolynomial.X 0 ^ 2
    let Pmat : Matrix (Fin (1 + 0)) (Fin (1 + 0)) ℝ := !![2]
    IsRegularControlPlant P ∧
      (∀ x a, interconnectedDrift P C x a = evalPolyField fPoly x a) ∧
      (∀ x, interconnectedInputMatrix P Eu x = evalPolyMatrix gPoly x) ∧
      (∀ x, secondaryMeasurement P Cs (plantState x) = evalPolyVec xsPoly x) ∧
      Pmat.PosDef ∧
      (∃ (lam1 lam2 : MvPolynomial (Fin (1 + 0)) ℝ)
          (lam3 lam4 : MvPolynomial (Fin (1 + 0) ⊕ Fin (1 + 1)) ℝ)
          (lam5 : MvPolynomial (Fin (1 + 0)) ℝ),
        IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 ∧
          IsSumSq lam5 ∧ IsSumSq (quadFormPoly Pmat - lam5 * (1 - V))) ∧
      (![1] : Fin (1 + 0) → ℝ) ∈
        reachableSet (secondaryClosedLoopField P C Cs Eu hs) (polySuperlevelSet T)
          (polyAttackRelation A) ∧
      reachableSet (secondaryClosedLoopField P C Cs Eu hs) (polySuperlevelSet T)
          (polyAttackRelation A) ⊆ polySuperlevelSet s ∧
      (![1] : Fin (1 + 0) → ℝ) ∉ ellipsoidSet Pmat ∧
      ¬ (reachableSet (secondaryClosedLoopField P C Cs Eu hs) (polySuperlevelSet T)
          (polyAttackRelation A) ⊆ ellipsoidSet Pmat) := by
  intro P C Cs Eu fPoly gPoly xsPoly hs s T A V Pmat
  have hf : ∀ x a, interconnectedDrift P C x a = evalPolyField fPoly x a := by
    intro x a; ext i; fin_cases i
    rw [interconnectedDrift_def]
    simp [P, C, fPoly, Fin.addCases, actuatorAttack_apply]
  have hg : ∀ x, interconnectedInputMatrix P Eu x = evalPolyMatrix gPoly x := by
    intro x; ext i j; fin_cases i; fin_cases j
    rw [interconnectedInputMatrix_def]
    simp [P, Eu, gPoly, Fin.addCases, Matrix.one_apply]
  have hxs : ∀ x, secondaryMeasurement P Cs (plantState x) = evalPolyVec xsPoly x := by
    intro x; ext i; fin_cases i
    simp [P, Cs, xsPoly, plantState_apply]
  have hP_posDef : Pmat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp [Pmat], fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by rw [Fin.eq_zero i, h0]; rfl)
    have huniv : (Finset.univ : Finset (Fin (1 + 0))) = {0} := by decide
    simp only [Pmat, star_trivial, dotProduct, Matrix.mulVec, huniv, Finset.sum_singleton,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    nlinarith [mul_self_pos.mpr hv0]
  have hcert : IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V 1 1
      (4 * MvPolynomial.X (Sum.inl 0) ^ 2 + 1) 1 := by
    refine ⟨IsSumSq.one, IsSumSq.one, IsSumSq.one, ?_, ?_, ?_⟩
    · have h1 : s - 1 * (1 - V) = 0 := by dsimp [s, V]; ring
      rw [h1]; exact IsSumSq.zero
    · have h2 : 1 - V - 1 * T = 0 := by dsimp [V, T]; ring
      rw [h2]; exact IsSumSq.zero
    · let d : MvPolynomial (Fin (1 + 0) ⊕ Fin (1 + 1)) ℝ :=
        MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr (Fin.castAdd 1 0))
      have hp : MvPolynomial.pderiv (0 : Fin 1)
          (MvPolynomial.X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ) = 2 * MvPolynomial.X 0 := by
        rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]; ring
      have h3 :
          -polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) -
            (4 * MvPolynomial.X (Sum.inl 0) ^ 2 + 1) * (liftStatePoly V - 1) - 1 * A =
          d * d := by
        dsimp [V, A, fPoly, gPoly, xsPoly, hs, d]
        simp only [polyLieDeriv_def, secondaryClosedLoopPoly_def, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_fin_one, Matrix.one_apply,
          ↓reduceIte, liftStatePoly_def, MvPolynomial.rename_X, MvPolynomial.aeval_X, map_sub,
          map_mul, map_pow, map_one, map_ofNat]
        rw [hp]
        simp only [map_mul, map_ofNat, MvPolynomial.rename_X]
        ring
      rw [h3]; exact IsSumSq.mul_self d
  have hq : IsSumSq (quadFormPoly Pmat - 0 * (1 - V)) := by
    have huniv : (Finset.univ : Finset (Fin (1 + 0))) = {0} := by decide
    have hq_eq : quadFormPoly Pmat - 0 * (1 - V) =
        MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 0 := by
      simp only [Pmat, quadFormPoly_def, huniv, Finset.sum_singleton, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, map_ofNat, zero_mul, sub_zero]
      ring
    rw [hq_eq]
    exact (IsSumSq.mul_self (MvPolynomial.X 0)).add (IsSumSq.mul_self (MvPolynomial.X 0))
  have hmem : (![1] : Fin (1 + 0) → ℝ) ∈
      reachableSet (secondaryClosedLoopField P C Cs Eu hs) (polySuperlevelSet T)
        (polyAttackRelation A) := by
    refine mem_reachableSet_of_equilibrium (a₀ := ![1, 0]) (by simp [T]) (by simp [A]) ?_
    ext i; rw [Fin.eq_zero i]
    rw [secondaryClosedLoopField_def, interconnectedDrift_def, interconnectedInputMatrix_def]
    simp [P, C, Cs, Eu, hs, Fin.addCases, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Fin.ext_iff, secondaryMeasurement_apply, plantState_apply, actuatorAttack_apply]
    norm_num
  have hnotmem : (![1] : Fin (1 + 0) → ℝ) ∉ ellipsoidSet Pmat := by
    simp [Pmat, Matrix.mulVec, dotProduct]
  refine ⟨⟨continuous_const, rfl, continuous_const⟩, hf, hg, hxs, hP_posDef,
    ⟨1, 1, 4 * MvPolynomial.X (Sum.inl 0) ^ 2 + 1, 1, 0, hcert, IsSumSq.zero, hq⟩,
    hmem, (secondary_safety_of_sosCert P C Cs Eu hf hg hxs hcert).1, hnotmem,
    fun hsub ↦ hnotmem (hsub hmem)⟩

section EllipsoidSynthesis

variable {np nc ny nu nxs ns : ℕ}

/-- Repaired SOS certificate for Corollary 2, replacing `xᵀ P x - λ₅(1 - V(x))`
with `1 - xᵀ P x - λ₅(1 - V(x)) ∈ Σ[x]`. -/
@[expose] def IsRepairedEllipsoidSynthesisSOSCert (P : Matrix (Fin (np + nc)) (Fin (np + nc)) ℝ)
    (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ)
    (lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (lam5 : MvPolynomial (Fin (np + nc)) ℝ) : Prop :=
  IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 ∧
    IsSumSq lam5 ∧ IsSumSq ((1 - quadFormPoly P) - lam5 * (1 - V))

theorem isRepairedEllipsoidSynthesisSOSCert_def (P : Matrix (Fin (np + nc)) (Fin (np + nc)) ℝ)
    (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ)
    (lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (lam5 : MvPolynomial (Fin (np + nc)) ℝ) :
    IsRepairedEllipsoidSynthesisSOSCert P s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 lam5 =
      (IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 ∧
        IsSumSq lam5 ∧ IsSumSq ((1 - quadFormPoly P) - lam5 * (1 - V))) := rfl

@[simp, grind =] theorem isRepairedEllipsoidSynthesisSOSCert_iff
    {P : Matrix (Fin (np + nc)) (Fin (np + nc)) ℝ}
    {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    {hs : Fin ns → MvPolynomial (Fin nxs) ℝ}
    {V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {lam5 : MvPolynomial (Fin (np + nc)) ℝ} :
    IsRepairedEllipsoidSynthesisSOSCert P s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 lam5 ↔
      IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 ∧
        IsSumSq lam5 ∧ IsSumSq ((1 - quadFormPoly P) - lam5 * (1 - V)) := Iff.rfl

/-- **Repaired Corollary 2 — Safety and Ellipsoidal Enclosure**: under
`IsRepairedEllipsoidSynthesisSOSCert`, `E_a ⊆ E_P` and `R̃_a ⊆ E_P ∩ S`. -/
theorem repaired_ellipsoid_synthesis_safety (P : ControlPlant np ny nu)
    (C : DynamicPrimaryController nc ny nu) (Cs : Matrix (Fin nxs) (Fin ny) ℝ)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (Pmat : Matrix (Fin (np + nc)) (Fin (np + nc)) ℝ)
    {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    (hf : ∀ x a, interconnectedDrift P C x a = evalPolyField fPoly x a)
    (hg : ∀ x, interconnectedInputMatrix P Eu x = evalPolyMatrix gPoly x)
    (hxs : ∀ x, secondaryMeasurement P Cs (plantState x) = evalPolyVec xsPoly x)
    {hs : Fin ns → MvPolynomial (Fin nxs) ℝ}
    {V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {lam5 : MvPolynomial (Fin (np + nc)) ℝ}
    (hcert : IsRepairedEllipsoidSynthesisSOSCert Pmat s T A fPoly gPoly xsPoly hs V
      lam1 lam2 lam3 lam4 lam5) :
    polySublevelOne V ⊆ ellipsoidSet Pmat ∧
      reachableSet (secondaryClosedLoopField P C Cs Eu hs) (polySuperlevelSet T)
        (polyAttackRelation A) ⊆ ellipsoidSet Pmat ∧
      reachableSet (secondaryClosedLoopField P C Cs Eu hs) (polySuperlevelSet T)
        (polyAttackRelation A) ⊆ polySuperlevelSet s := by
  rcases isRepairedEllipsoidSynthesisSOSCert_iff.mp hcert with ⟨hT2, hlam5, hEll⟩
  have hVP : polySublevelOne V ⊆ ellipsoidSet Pmat := by
    rw [ellipsoidSet_eq_polySublevelOne,
      polySublevelOne_eq_polySuperlevelSet_one_sub (quadFormPoly Pmat)]
    exact s_procedure_sublevelOne hlam5 hEll
  have hfeq : secondaryClosedLoopField P C Cs Eu hs =
      evalPolyField (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) :=
    funext fun x ↦ funext fun a ↦
      (evalPolyField_secondaryClosedLoopPoly P C Cs Eu fPoly gPoly xsPoly hf hg hxs hs x a).symm
  obtain ⟨hRV, hRS⟩ :=
    reachableSet_subset_polySuperlevelSet_of_sosCert hT2.toPrimarySafetySOSCert
  rw [← hfeq] at hRV hRS
  exact ⟨hVP, hRV.trans hVP, hRS⟩

/-- **Repaired Corollary 2 (`\label{C2}`, Eq. `(18)`) — Minimal-Volume Optimality**: if
`(Pmat, h_s, V, λ₁..₅)` attains the minimum `-log det(Pmat)` among all positive-definite `P'`
admitting a repaired certificate `IsRepairedEllipsoidSynthesisSOSCert`, then
`R̃_a ⊆ ellipsoidSet Pmat`, `R̃_a ⊆ S`, and `ellipsoidSet Pmat` has minimal Lebesgue volume among
all feasible `ellipsoidSet P'`. -/
theorem repaired_cor2_minimal_volume (P : ControlPlant np ny nu)
    (C : DynamicPrimaryController nc ny nu) (Cs : Matrix (Fin nxs) (Fin ny) ℝ)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (Pmat : Matrix (Fin (np + nc)) (Fin (np + nc)) ℝ)
    {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    (hf : ∀ x a, interconnectedDrift P C x a = evalPolyField fPoly x a)
    (hg : ∀ x, interconnectedInputMatrix P Eu x = evalPolyMatrix gPoly x)
    (hxs : ∀ x, secondaryMeasurement P Cs (plantState x) = evalPolyVec xsPoly x)
    {hs : Fin ns → MvPolynomial (Fin nxs) ℝ}
    {V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {lam5 : MvPolynomial (Fin (np + nc)) ℝ}
    (hP : Pmat.PosDef)
    (hcert : IsRepairedEllipsoidSynthesisSOSCert Pmat s T A fPoly gPoly xsPoly hs V
      lam1 lam2 lam3 lam4 lam5)
    (hmin : IsLeast {val : ℝ | ∃ (P' : Matrix (Fin (np + nc)) (Fin (np + nc)) ℝ)
        (hs' : Fin ns → MvPolynomial (Fin nxs) ℝ)
        (V' lam1' lam2' : MvPolynomial (Fin (np + nc)) ℝ)
        (lam3' lam4' : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
        (lam5' : MvPolynomial (Fin (np + nc)) ℝ),
      P'.PosDef ∧
        IsRepairedEllipsoidSynthesisSOSCert P' s T A fPoly gPoly xsPoly hs' V'
          lam1' lam2' lam3' lam4' lam5' ∧
        val = -Real.log P'.det} (-Real.log Pmat.det)) :
    reachableSet (secondaryClosedLoopField P C Cs Eu hs) (polySuperlevelSet T)
        (polyAttackRelation A) ⊆ ellipsoidSet Pmat ∧
      reachableSet (secondaryClosedLoopField P C Cs Eu hs) (polySuperlevelSet T)
        (polyAttackRelation A) ⊆ polySuperlevelSet s ∧
      (∀ {P' : Matrix (Fin (np + nc)) (Fin (np + nc)) ℝ}
          {hs' : Fin ns → MvPolynomial (Fin nxs) ℝ}
          {V' lam1' lam2' : MvPolynomial (Fin (np + nc)) ℝ}
          {lam3' lam4' : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
          {lam5' : MvPolynomial (Fin (np + nc)) ℝ},
        P'.PosDef →
          IsRepairedEllipsoidSynthesisSOSCert P' s T A fPoly gPoly xsPoly hs' V'
            lam1' lam2' lam3' lam4' lam5' →
          MeasureTheory.volume (ellipsoidSet Pmat) ≤ MeasureTheory.volume (ellipsoidSet P')) := by
  obtain ⟨_, hreachEll, hreachS⟩ :=
    repaired_ellipsoid_synthesis_safety P C Cs Eu Pmat hf hg hxs hcert
  refine ⟨hreachEll, hreachS, fun {P' hs' V' l1' l2' l3' l4' l5'} hP' hcert' ↦ ?_⟩
  exact (volume_ellipsoidSet_le_iff_neg_log_det_le hP hP').mpr
    (hmin.2 ⟨P', hs', V', l1', l2', l3', l4', l5', hP', hcert', rfl⟩)

/-- **Section V warm-start (`root.tex:364`, Remark 4 `\label{rmk-vol}`)**: any secondary synthesis
certificate `(h_s, V, λ₁..₄)` of `(17)` extends to repaired `(18)` whenever `λ₅ ∈ Σ[x]` certifies
`(1 - xᵀ P x) - λ₅(1 - V(x)) ∈ Σ[x]`. -/
theorem IsSecondarySynthesisSOSCert.toRepairedEllipsoidSynthesisSOSCert
    {Pmat : Matrix (Fin (np + nc)) (Fin (np + nc)) ℝ}
    {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    {hs : Fin ns → MvPolynomial (Fin nxs) ℝ}
    {V lam1 lam2 lam5 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    (hcert : IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4)
    (hlam5 : IsSumSq lam5)
    (hsos5 : IsSumSq ((1 - quadFormPoly Pmat) - lam5 * (1 - V))) :
    IsRepairedEllipsoidSynthesisSOSCert Pmat s T A fPoly gPoly xsPoly hs V
      lam1 lam2 lam3 lam4 lam5 :=
  ⟨hcert, hlam5, hsos5⟩

end EllipsoidSynthesis

end Corollary2

/-! ### Slack-relaxed synthesis (19), block convexity, alternating search, and Remark 5 -/

section SlackRelaxationAndAlternatingSearch

variable {np nc nu ny nxs ns : ℕ}

/-- Slack-relaxed sum-of-squares synthesis condition `(19)` with relaxation
parameter `ε : ℝ`. -/
@[expose] def IsSlackSecondarySOSCert (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ)
    (lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (eps : ℝ) : Prop :=
  IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
    IsSumSq (s - lam1 * (1 - V)) ∧
    IsSumSq (1 - V - lam2 * T) ∧
    IsSumSq (-polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) +
      MvPolynomial.C eps - lam3 * (liftStatePoly V - 1) - lam4 * A)

theorem isSlackSecondarySOSCert_def (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ)
    (lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (eps : ℝ) :
    IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 eps =
      (IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
        IsSumSq (s - lam1 * (1 - V)) ∧
        IsSumSq (1 - V - lam2 * T) ∧
        IsSumSq (-polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) +
          MvPolynomial.C eps - lam3 * (liftStatePoly V - 1) - lam4 * A)) := rfl

@[simp, grind =] theorem isSlackSecondarySOSCert_iff {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    {hs : Fin ns → MvPolynomial (Fin nxs) ℝ}
    {V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {eps : ℝ} :
    IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 eps ↔
      IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
        IsSumSq (s - lam1 * (1 - V)) ∧
        IsSumSq (1 - V - lam2 * T) ∧
        IsSumSq (-polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) +
          MvPolynomial.C eps - lam3 * (liftStatePoly V - 1) - lam4 * A) := Iff.rfl

/-- Whenever `ε ≤ 0`, a slack-relaxed certificate `(19)` yields an exact Theorem 2 certificate
`(17)`. -/
theorem isSecondarySynthesisSOSCert_of_slack {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    {hs : Fin ns → MvPolynomial (Fin nxs) ℝ}
    {V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {eps : ℝ}
    (hslack : IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 eps)
    (heps : eps ≤ 0) :
    IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly hs V lam1 lam2 lam3 lam4 := by
  rcases hslack with ⟨h1, h2, h4, hS, hT, hLie⟩
  refine ⟨h1, h2, h4, hS, hT, ?_⟩
  have hdecomp :
      -polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) -
        lam3 * (liftStatePoly V - 1) - lam4 * A =
      (-polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) +
        MvPolynomial.C eps - lam3 * (liftStatePoly V - 1) - lam4 * A) +
      MvPolynomial.C (Real.sqrt (-eps)) * MvPolynomial.C (Real.sqrt (-eps)) := by
    rw [← map_mul, Real.mul_self_sqrt (neg_nonneg.mpr heps), map_neg]; ring
  rw [hdecomp]
  exact hLie.add (IsSumSq.mul_self _)

/-- Feasible block `(h_s, λ₁, λ₂, λ₃, λ₄, ε)` in `(19)` for a fixed Lyapunov polynomial `V`. -/
@[expose] def slackSecondaryFixedVSet (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (V : MvPolynomial (Fin (np + nc)) ℝ) :
    Set ((Fin ns → MvPolynomial (Fin nxs) ℝ) ×
      MvPolynomial (Fin (np + nc)) ℝ × MvPolynomial (Fin (np + nc)) ℝ ×
      MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ ×
      MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ × ℝ) :=
  {z | IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly z.1 V z.2.1 z.2.2.1 z.2.2.2.1
    z.2.2.2.2.1 z.2.2.2.2.2}

theorem slackSecondaryFixedVSet_def (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (V : MvPolynomial (Fin (np + nc)) ℝ) :
    slackSecondaryFixedVSet s T A fPoly gPoly xsPoly V =
      {z | IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly z.1 V z.2.1 z.2.2.1 z.2.2.2.1
        z.2.2.2.2.1 z.2.2.2.2.2} := rfl

@[simp, grind =] theorem mem_slackSecondaryFixedVSet_iff
    {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    {V : MvPolynomial (Fin (np + nc)) ℝ}
    {z : (Fin ns → MvPolynomial (Fin nxs) ℝ) ×
      MvPolynomial (Fin (np + nc)) ℝ × MvPolynomial (Fin (np + nc)) ℝ ×
      MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ ×
      MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ × ℝ} :
    z ∈ slackSecondaryFixedVSet s T A fPoly gPoly xsPoly V ↔
      IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly z.1 V z.2.1 z.2.2.1 z.2.2.2.1
        z.2.2.2.2.1 z.2.2.2.2.2 := Iff.rfl

/-- **Joint block convexity in `(h_s, λ₁, λ₂, λ₃, λ₄, ε)` for fixed `V`**: no bilinear terms
arise between `h_s` and `λ₁..λ₄`. -/
theorem convex_slackSecondaryFixedVSet (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (V : MvPolynomial (Fin (np + nc)) ℝ) :
    Convex ℝ (slackSecondaryFixedVSet s T A fPoly gPoly xsPoly V) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rcases z₁ with ⟨hs₁, l1₁, l2₁, l3₁, l4₁, e₁⟩
  rcases z₂ with ⟨hs₂, l1₂, l2₂, l3₂, l4₂, e₂⟩
  dsimp only [mem_slackSecondaryFixedVSet_iff, isSlackSecondarySOSCert_iff, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul] at hz₁ hz₂ ⊢
  rcases hz₁ with ⟨h1₁, h2₁, h4₁, hS₁, hT₁, hL₁⟩
  rcases hz₂ with ⟨h1₂, h2₂, h4₂, hS₂, hT₂, hL₂⟩
  have hconvX := Optimization.SumOfSquares.convex_setOf_isSumSq (Fin (np + nc))
  have hconvXA := Optimization.SumOfSquares.convex_setOf_isSumSq (Fin (np + nc) ⊕ Fin (nu + ny))
  refine ⟨hconvX h1₁ h1₂ ha hb hab, hconvX h2₁ h2₂ ha hb hab, hconvXA h4₁ h4₂ ha hb hab,
    ?_, ?_, ?_⟩
  · have hEq : s - (a • l1₁ + b • l1₂) * (1 - V) =
        a • (s - l1₁ * (1 - V)) + b • (s - l1₂ * (1 - V)) := by
      have hs : s = a • s + b • s := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hs]
      simp only [smul_sub, add_mul, smul_mul_assoc]; abel
    rw [hEq]; exact hconvX hS₁ hS₂ ha hb hab
  · have hEq : 1 - V - (a • l2₁ + b • l2₂) * T =
        a • (1 - V - l2₁ * T) + b • (1 - V - l2₂ * T) := by
      have h1V : (1 - V) = a • (1 - V) + b • (1 - V) := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [h1V]
      simp only [smul_sub, add_mul, smul_mul_assoc]; abel
    rw [hEq]; exact hconvX hT₁ hT₂ ha hb hab
  · have hEq :
        -polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly (a • hs₁ + b • hs₂)) +
          MvPolynomial.C (a * e₁ + b * e₂) -
          (a • l3₁ + b • l3₂) * (liftStatePoly V - 1) -
          (a • l4₁ + b • l4₂) * A =
        a • (-polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly hs₁) +
          MvPolynomial.C e₁ - l3₁ * (liftStatePoly V - 1) - l4₁ * A) +
        b • (-polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly hs₂) +
          MvPolynomial.C e₂ - l3₂ * (liftStatePoly V - 1) - l4₂ * A) := by
      rw [secondaryClosedLoopPoly_affine_comb fPoly gPoly xsPoly hab,
        polyLieDeriv_add_right, polyLieDeriv_smul_right, polyLieDeriv_smul_right,
        map_add, map_mul, map_mul, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul]
      simp only [smul_add, smul_sub, smul_neg, add_mul, smul_mul_assoc, neg_add]; abel
    rw [hEq]; exact hconvXA hL₁ hL₂ ha hb hab

/-- Feasible block `(V, λ₂, λ₄, ε)` in `(19)` for fixed `(h_s, λ₁, λ₃)`. -/
@[expose] def slackSecondaryFixedControllerSet (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (lam1 : MvPolynomial (Fin (np + nc)) ℝ)
    (lam3 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ) :
    Set (MvPolynomial (Fin (np + nc)) ℝ × MvPolynomial (Fin (np + nc)) ℝ ×
      MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ × ℝ) :=
  {w | IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly hs w.1 lam1 w.2.1 lam3 w.2.2.1 w.2.2.2}

theorem slackSecondaryFixedControllerSet_def (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (lam1 : MvPolynomial (Fin (np + nc)) ℝ)
    (lam3 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ) :
    slackSecondaryFixedControllerSet s T A fPoly gPoly xsPoly hs lam1 lam3 =
      {w | IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly hs w.1 lam1 w.2.1 lam3
        w.2.2.1 w.2.2.2} := rfl

@[simp, grind =] theorem mem_slackSecondaryFixedControllerSet_iff
    {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    {hs : Fin ns → MvPolynomial (Fin nxs) ℝ}
    {lam1 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {w : MvPolynomial (Fin (np + nc)) ℝ × MvPolynomial (Fin (np + nc)) ℝ ×
      MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ × ℝ} :
    w ∈ slackSecondaryFixedControllerSet s T A fPoly gPoly xsPoly hs lam1 lam3 ↔
      IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly hs w.1 lam1 w.2.1 lam3
        w.2.2.1 w.2.2.2 := Iff.rfl

/-- **Block convexity in `(V, λ₂, λ₄, ε)` for fixed `(h_s, λ₁, λ₃)`** in `(19)`. -/
theorem convex_slackSecondaryFixedControllerSet (s T : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    (hs : Fin ns → MvPolynomial (Fin nxs) ℝ)
    (lam1 : MvPolynomial (Fin (np + nc)) ℝ)
    (lam3 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ) :
    Convex ℝ (slackSecondaryFixedControllerSet s T A fPoly gPoly xsPoly hs lam1 lam3) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rcases w₁ with ⟨V₁, l2₁, l4₁, e₁⟩
  rcases w₂ with ⟨V₂, l2₂, l4₂, e₂⟩
  dsimp only [mem_slackSecondaryFixedControllerSet_iff, isSlackSecondarySOSCert_iff, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul] at hw₁ hw₂ ⊢
  rcases hw₁ with ⟨h1, h2₁, h4₁, hS₁, hT₁, hL₁⟩
  rcases hw₂ with ⟨_, h2₂, h4₂, hS₂, hT₂, hL₂⟩
  have hconvX := Optimization.SumOfSquares.convex_setOf_isSumSq (Fin (np + nc))
  have hconvXA := Optimization.SumOfSquares.convex_setOf_isSumSq (Fin (np + nc) ⊕ Fin (nu + ny))
  refine ⟨h1, hconvX h2₁ h2₂ ha hb hab, hconvXA h4₁ h4₂ ha hb hab, ?_, ?_, ?_⟩
  · have hEq : s - lam1 * (1 - (a • V₁ + b • V₂)) =
        a • (s - lam1 * (1 - V₁)) + b • (s - lam1 * (1 - V₂)) := by
      have hs : s = a • s + b • s := by rw [← add_smul, hab, one_smul]
      have h1 : (1 : MvPolynomial (Fin (np + nc)) ℝ) = a • 1 + b • 1 := by
        rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hs, h1]
      simp only [smul_sub, mul_sub, mul_add, mul_smul_comm]; abel
    rw [hEq]; exact hconvX hS₁ hS₂ ha hb hab
  · have hEq : 1 - (a • V₁ + b • V₂) - (a • l2₁ + b • l2₂) * T =
        a • (1 - V₁ - l2₁ * T) + b • (1 - V₂ - l2₂ * T) := by
      have h1 : (1 : MvPolynomial (Fin (np + nc)) ℝ) = a • 1 + b • 1 := by
        rw [← add_smul, hab, one_smul]
      conv_lhs => rw [h1]
      simp only [smul_sub, add_mul, smul_mul_assoc]; abel
    rw [hEq]; exact hconvX hT₁ hT₂ ha hb hab
  · have hEq :
        -polyLieDeriv (a • V₁ + b • V₂) (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) +
          MvPolynomial.C (a * e₁ + b * e₂) -
          lam3 * (liftStatePoly (a • V₁ + b • V₂) - 1) -
          (a • l4₁ + b • l4₂) * A =
        a • (-polyLieDeriv V₁ (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) +
          MvPolynomial.C e₁ - lam3 * (liftStatePoly V₁ - 1) - l4₁ * A) +
        b • (-polyLieDeriv V₂ (secondaryClosedLoopPoly fPoly gPoly xsPoly hs) +
          MvPolynomial.C e₂ - lam3 * (liftStatePoly V₂ - 1) - l4₂ * A) := by
      have h1 : (1 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ) = a • 1 + b • 1 := by
        rw [← add_smul, hab, one_smul]
      rw [polyLieDeriv_add_left, polyLieDeriv_smul_left, polyLieDeriv_smul_left,
        liftStatePoly_add, liftStatePoly_smul, liftStatePoly_smul,
        map_add, map_mul, map_mul, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul]
      conv_lhs => rw [h1]
      simp only [smul_add, smul_sub, smul_neg, mul_add, mul_sub, add_mul, mul_smul_comm,
        smul_mul_assoc, neg_add]; abel
    rw [hEq]; exact hconvXA hL₁ hL₂ ha hb hab

/-- **Monotonicity of the alternating search algorithm** on `(19)`: each alternating step
preserves feasibility and keeps `ε` non-increasing (`Antitone epsSeq`), so once `ε_K ≤ 0` every
subsequent iterate satisfies `(17)`. -/
theorem alternatingSearch_slack_monotone
    {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ)}
    {xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ}
    (hsSeq : ℕ → Fin ns → MvPolynomial (Fin nxs) ℝ)
    (VSeq : ℕ → MvPolynomial (Fin (np + nc)) ℝ)
    (lam1Seq lam2Seq : ℕ → MvPolynomial (Fin (np + nc)) ℝ)
    (lam3Seq lam4Seq : ℕ → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (epsSeq : ℕ → ℝ)
    (hinit : IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly (hsSeq 0) (VSeq 0)
      (lam1Seq 0) (lam2Seq 0) (lam3Seq 0) (lam4Seq 0) (epsSeq 0))
    (hstep : ∀ k : ℕ, ∃ (lam2Mid : MvPolynomial (Fin (np + nc)) ℝ)
      (lam4Mid : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ) (epsMid : ℝ),
      IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly (hsSeq (k + 1)) (VSeq k)
        (lam1Seq (k + 1)) lam2Mid (lam3Seq (k + 1)) lam4Mid epsMid ∧
      epsMid ≤ epsSeq k ∧
      IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly (hsSeq (k + 1)) (VSeq (k + 1))
        (lam1Seq (k + 1)) (lam2Seq (k + 1)) (lam3Seq (k + 1)) (lam4Seq (k + 1))
        (epsSeq (k + 1)) ∧
      epsSeq (k + 1) ≤ epsMid) :
    Antitone epsSeq ∧
      ∀ {K k : ℕ}, epsSeq K ≤ 0 → K ≤ k →
        IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly (hsSeq k) (VSeq k)
          (lam1Seq k) (lam2Seq k) (lam3Seq k) (lam4Seq k) := by
  have hmono : Antitone epsSeq := antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨_, _, _, _, h1, _, h2⟩ := hstep k; exact h2.trans h1
  have hcert : ∀ k : ℕ, IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly (hsSeq k) (VSeq k)
      (lam1Seq k) (lam2Seq k) (lam3Seq k) (lam4Seq k) (epsSeq k) :=
    Nat.rec hinit fun k _ ↦ by obtain ⟨_, _, _, _, _, hk, _⟩ := hstep k; exact hk
  exact ⟨hmono, fun {K k} hK hKk ↦
    isSecondarySynthesisSOSCert_of_slack (hcert k) ((hmono hKk).trans hK)⟩

/-- **Remark 5 (Primary safety initialization)**: any primary safety certificate `(V, λ₁..λ₄)`
yields an immediate feasible point `(h_s = 0, V, λ₁..λ₄, ε = 0)` for `(19)`. -/
theorem isSlackSecondarySOSCert_zero_of_primary {s T : MvPolynomial (Fin (np + nc)) ℝ}
    {A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    {fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    (gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ))
    (xsPoly : Fin nxs → MvPolynomial (Fin (np + nc)) ℝ)
    {V lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ}
    {lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ}
    (hpri : IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4) :
    IsSlackSecondarySOSCert s T A fPoly gPoly xsPoly 0 V lam1 lam2 lam3 lam4 0 := by
  rcases isPrimarySafetySOSCert_iff.mp hpri with ⟨h1, h2, h4, hS, hT, hLie⟩
  refine ⟨h1, h2, h4, hS, hT, ?_⟩
  simpa [secondaryClosedLoopPoly_zero] using hLie

end SlackRelaxationAndAlternatingSearch

/-! ### Counterexample to asymptotic stability of the origin (Section V closing discussion) -/

section NonAsymptoticCounterexample

/-- Single-integrator plant `ẋ_p = u`, `y = x_p` used to witness safety without asymptotic
stability of the origin. -/
def nonAsymptoticCounterexamplePlant : ControlPlant 1 1 1 where
  fp _ := 0
  gp _ := 1
  hp xp := xp

/-- Zero primary controller `u_p = a_u` for `nonAsymptoticCounterexamplePlant`. -/
def nonAsymptoticCounterexamplePrimary : DynamicPrimaryController 0 1 1 where
  fc _ _ := 0
  hc _ := 0

/-- Cubic secondary controller `h_s(x₀) = x₀ - 2 x₀³` rendering `[-1, 1]` invariant under
`|a_u| ≤ 1` while creating nonzero equilibria `±1 / √2` at `a = 0`. -/
noncomputable def nonAsymptoticCounterexampleSecondary : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  ![MvPolynomial.X 0 - 2 * MvPolynomial.X 0 ^ 3]

/-- **Counterexample to asymptotic stability of the origin (Section V closing remark)**:
for `ẋ = a_u + (x₀ - 2 x₀³)` with `s(x) = 1 - x₀²`, `T(x) = -x₀²`, and `A(x, a) = 1 - a_u²`,
Theorem 2 certifies `reachableSet ⊆ S`, yet for `a = 0` the nonzero equilibrium
`x_eq = [1 / √2] ∈ E_a ⊆ S` yields a constant trajectory `φ(t) ≡ x_eq` that does not converge to
`0` as `t → ∞`. -/
theorem safety_without_origin_asymptotic_stability :
    let s : MvPolynomial (Fin (1 + 0)) ℝ := 1 - MvPolynomial.X 0 ^ 2
    let T : MvPolynomial (Fin (1 + 0)) ℝ := -MvPolynomial.X 0 ^ 2
    let A : MvPolynomial (Fin (1 + 0) ⊕ Fin (1 + 1)) ℝ :=
      1 - MvPolynomial.X (Sum.inr (Fin.castAdd 1 0)) ^ 2
    let V : MvPolynomial (Fin (1 + 0)) ℝ := MvPolynomial.X 0 ^ 2
    IsRegularControlPlant nonAsymptoticCounterexamplePlant ∧
      reachableSet (secondaryClosedLoopField nonAsymptoticCounterexamplePlant
        nonAsymptoticCounterexamplePrimary 1 1 nonAsymptoticCounterexampleSecondary)
        (polySuperlevelSet T) (polyAttackRelation A) ⊆ polySuperlevelSet s ∧
      ∃ (xEq : Fin (1 + 0) → ℝ) (φ : ℝ → Fin (1 + 0) → ℝ),
        xEq ≠ 0 ∧ xEq ∈ polySublevelOne V ∧ φ 0 = xEq ∧
          (∀ t, 0 ≤ t → HasDerivWithinAt φ
            (secondaryClosedLoopField nonAsymptoticCounterexamplePlant
              nonAsymptoticCounterexamplePrimary 1 1 nonAsymptoticCounterexampleSecondary
              (φ t) 0) (Set.Ici 0) t) ∧
          ¬ Filter.Tendsto φ Filter.atTop (nhds (0 : Fin (1 + 0) → ℝ)) := by
  intro s T A V
  let fPoly : Fin (1 + 0) → MvPolynomial (Fin (1 + 0) ⊕ Fin (1 + 1)) ℝ :=
    ![MvPolynomial.X (Sum.inr (Fin.castAdd 1 0))]
  let gPoly : Matrix (Fin (1 + 0)) (Fin 1) (MvPolynomial (Fin (1 + 0)) ℝ) := 1
  let xsPoly : Fin 1 → MvPolynomial (Fin (1 + 0)) ℝ := ![MvPolynomial.X 0]
  have hf : ∀ x a,
      interconnectedDrift nonAsymptoticCounterexamplePlant
        nonAsymptoticCounterexamplePrimary x a = evalPolyField fPoly x a := by
    intro x a; ext i; fin_cases i
    rw [interconnectedDrift_def]
    simp [nonAsymptoticCounterexamplePlant, nonAsymptoticCounterexamplePrimary, fPoly,
      Fin.addCases, actuatorAttack_apply]
  have hg : ∀ x,
      interconnectedInputMatrix nonAsymptoticCounterexamplePlant 1 x =
        evalPolyMatrix gPoly x := by
    intro x; ext i j; fin_cases i; fin_cases j
    rw [interconnectedInputMatrix_def]
    simp [nonAsymptoticCounterexamplePlant, gPoly, Fin.addCases, Matrix.one_apply]
  have hxs : ∀ x,
      secondaryMeasurement nonAsymptoticCounterexamplePlant 1 (plantState x) =
        evalPolyVec xsPoly x := by
    intro x; ext i; fin_cases i
    simp [nonAsymptoticCounterexamplePlant, xsPoly, secondaryMeasurement_apply, plantState_apply]
  have hcert : IsSecondarySynthesisSOSCert s T A fPoly gPoly xsPoly
      nonAsymptoticCounterexampleSecondary V 1 1
      (4 * MvPolynomial.X (Sum.inl 0) ^ 2 + 1) 1 := by
    refine ⟨IsSumSq.one, IsSumSq.one, IsSumSq.one, ?_, ?_, ?_⟩
    · have h1 : s - 1 * (1 - V) = 0 := by dsimp [s, V]; ring
      rw [h1]; exact IsSumSq.zero
    · have h2 : 1 - V - 1 * T = 1 := by dsimp [V, T]; ring
      rw [h2]; exact IsSumSq.one
    · let d : MvPolynomial (Fin (1 + 0) ⊕ Fin (1 + 1)) ℝ :=
        MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr (Fin.castAdd 1 0))
      have hp : MvPolynomial.pderiv (0 : Fin 1)
          (MvPolynomial.X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ) = 2 * MvPolynomial.X 0 := by
        rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]; ring
      have h3 :
          -polyLieDeriv V (secondaryClosedLoopPoly fPoly gPoly xsPoly
            nonAsymptoticCounterexampleSecondary) -
            (4 * MvPolynomial.X (Sum.inl 0) ^ 2 + 1) * (liftStatePoly V - 1) - 1 * A = d * d := by
        dsimp [V, A, fPoly, gPoly, xsPoly, nonAsymptoticCounterexampleSecondary, d]
        simp only [polyLieDeriv_def, secondaryClosedLoopPoly_def, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_fin_one, Matrix.one_apply,
          ↓reduceIte, liftStatePoly_def, MvPolynomial.rename_X, MvPolynomial.aeval_X, map_sub,
          map_mul, map_pow, map_one, map_ofNat]
        rw [hp]
        simp only [map_mul, map_ofNat, MvPolynomial.rename_X]
        ring
      rw [h3]; exact IsSumSq.mul_self d
  let xEq : Fin (1 + 0) → ℝ := ![1 / Real.sqrt 2]
  have hxEq_ne : xEq ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp only [xEq, Matrix.cons_val_zero, Pi.zero_apply, one_div, inv_eq_zero,
      Real.sqrt_eq_zero'] at hval
    linarith
  have hxEq_mem : xEq ∈ polySublevelOne V := by
    simp only [mem_polySublevelOne_iff, V, map_pow, MvPolynomial.eval_X, xEq,
      Matrix.cons_val_zero]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hxEq_eq :
      secondaryClosedLoopField nonAsymptoticCounterexamplePlant
        nonAsymptoticCounterexamplePrimary 1 1 nonAsymptoticCounterexampleSecondary
        xEq 0 = 0 := by
    ext i; rw [Fin.eq_zero i]
    have hval : secondaryClosedLoopField nonAsymptoticCounterexamplePlant
        nonAsymptoticCounterexamplePrimary 1 1 nonAsymptoticCounterexampleSecondary xEq 0 0 =
        (1 / Real.sqrt 2) - 2 * (1 / Real.sqrt 2) ^ 3 := by
      rw [secondaryClosedLoopField_def, interconnectedDrift_def, interconnectedInputMatrix_def]
      simp [nonAsymptoticCounterexamplePlant, nonAsymptoticCounterexamplePrimary,
        nonAsymptoticCounterexampleSecondary, Fin.addCases, Matrix.mulVec, dotProduct,
        Matrix.one_apply, Fin.ext_iff, secondaryMeasurement_apply, plantState_apply, xEq]
    rw [hval, Pi.zero_apply]
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have h3 : (1 / Real.sqrt 2) ^ 3 = (1 / Real.sqrt 2) * (1 / 2) := by
      calc (1 / Real.sqrt 2) ^ 3 = (1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ 2 := by ring
        _ = (1 / Real.sqrt 2) * (1 / 2) := by rw [h2]
    rw [h3]; ring
  refine ⟨⟨continuous_const, rfl, continuous_const⟩,
    (secondary_safety_of_sosCert nonAsymptoticCounterexamplePlant
      nonAsymptoticCounterexamplePrimary 1 1 hf hg hxs hcert).1,
    xEq, fun _ ↦ xEq, hxEq_ne, hxEq_mem, rfl, fun t _ ↦ ?_, fun htend ↦ ?_⟩
  · rw [hxEq_eq]; exact hasDerivWithinAt_const t (Set.Ici 0) xEq
  · have hconst : Filter.Tendsto (fun _ : ℝ ↦ xEq) Filter.atTop (nhds xEq) := tendsto_const_nhds
    exact hxEq_ne (tendsto_nhds_unique hconst htend)

end NonAsymptoticCounterexample

end Papers.arxiv_2304_10359
