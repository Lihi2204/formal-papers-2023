module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinsuke Iwao, "On flagged $K$-theoretic
   symmetric polynomials", arXiv:2306.00304 (v1), https://arxiv.org/abs/2306.00304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00304.MainTheorem

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Remarks, `g = 1` Specialization, Counterexample for `\eqref{eq:des_Glm}`, and Witness

This module formalizes Section 3.3 ("Remarks", `main.tex:748-770`) of `arXiv:2306.00304v1`,
including the `g = 1` specialization, the sharp repaired fermionic presentation `desGlmRepairedVev`
and constant-flag skew Grothendieck specialization (`f = fun _ ↦ n`), an explicit counterexample
refuting the literal `\eqref{eq:des_Glm}` display at `main.tex:764` (where `fPrev f i + 1` is
written without `+ 1`), and a concrete `r = 2` non-vacuity witness for Theorem `\ref{thm:main}`.
All declarations hold under standard Lean axioms.

## Main declarations

* `desGlmRepairedDualFactor`, `desGlmRepairedOp`, `desGlmRepairedVev`: simplified fermionic
  presentation of `G_{\lambda/\mu, f}(x)` when `g = fun _ ↦ 1`, retaining `fPrev f i + 1` on
  `1 ≤ i`.
* `flaggedSkewGrothendieck_eq_mainFermionicVev_of_g_eq_one`,
  `flaggedSkewGrothendieckYD_eq_mainFermionicVev_of_g_eq_one`,
  `flaggedSkewGrothendieck_eq_desGlmRepairedVev`,
  `flaggedSkewGrothendieckYD_eq_desGlmRepairedVev`: `g = 1` specialization and sharp repaired
  `desGlmRepairedVev` theorem.
* `skewGrothendieckOp`, `skewGrothendieckVev`, `flaggedSkewGrothendieck_eq_skewGrothendieckVev`:
  constant-flag `f = fun _ ↦ n`, `g = fun _ ↦ 1` specialization (Iwao 2022 §4.2).
* `desGlmLiteralPrimFactor`, `desGlmLiteralOp`, `desGlmLiteralVev`,
  `desGlmLiteralVev_ne_flaggedSkewGrothendieck`: literal transcription of `\eqref{eq:des_Glm}`
  (`main.tex:764`) and concrete counterexample showing discrepancy at `(β^0)` for `r = 2`,
  `λ = (2, 1)`, `μ = (1, 0)`, `f = (1, 1)`, `g = (1, 1)`, `x = 1` (`2 ≠ 1`).
* `theoremMain_nonvacuity_witness`: concrete `r = 2` non-vacuity witness for
  `flaggedSkewGrothendieck = flaggedSkewGrothendieckDouble = mainFermionicVev` with nonzero `β^0`
  evaluation.

## Source correspondence

* Section 3.3 (`main.tex:748-770`, `\eqref{eq:des_Glm}`):
  `flaggedSkewGrothendieck_eq_desGlmRepairedVev`, `flaggedSkewGrothendieck_eq_skewGrothendieckVev`,
  and `desGlmLiteralVev_ne_flaggedSkewGrothendieck`.
* Non-vacuity check on Theorem `\ref{thm:main}` (`main.tex:460-478`):
  `theoremMain_nonvacuity_witness`.

## Formalization Notes

* Section 3.3, `\eqref{eq:des_Glm}` (`main.tex:764`): the last primal factor is printed as
  `e^{H(x^{[f_r/f_{r-1}]})} ψ_{λ_r - r} e^{-H^*(-β)}` instead of
  `e^{H(x^{[f_r/(f_{r-1}+1)]})} ψ_{λ_r - r} e^{-H^*(-β)}`. Disproved by
  `desGlmLiteralVev_ne_flaggedSkewGrothendieck` and repaired by
  `flaggedSkewGrothendieck_eq_desGlmRepairedVev`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00304

open FreeFermion

/-! ### `g = 1` specialization and sharp repaired `\eqref{eq:des_Glm}` -/

section RemarksDefinitions

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Simplified `j`-th dual factor `ψ*_{μ_j - j} e^{H^*(-β)}` when `g = (1, …, 1)`. -/
def desGlmRepairedDualFactor {r : ℕ} (mu : Fin r → ℕ) (j : Fin r) :
    PowerSeries (Module.End R (FockSpace R)) :=
  PowerSeries.C (psiStarEnd ((mu j : ℤ) - ((j : ℤ) + 1))) *
    (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R)))

theorem desGlmRepairedDualFactor_def {r : ℕ} (mu : Fin r → ℕ) (j : Fin r) :
    desGlmRepairedDualFactor (R := R) mu j =
      PowerSeries.C (psiStarEnd ((mu j : ℤ) - ((j : ℤ) + 1))) *
        (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) := by
  rw [desGlmRepairedDualFactor]

/-- Repaired fermionic operator product for `G_{\lambda/\mu, f}(x)` when `g = (1, …, 1)`. -/
def desGlmRepairedOp (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f : Fin r → ℤ) :
    PowerSeries (Module.End R (FockSpace R)) :=
  revProdFin (desGlmRepairedDualFactor mu) * prodFin (mainPrimFactor x lam f)

theorem desGlmRepairedOp_def (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f : Fin r → ℤ) :
    desGlmRepairedOp (R := R) x r lam mu f =
      revProdFin (desGlmRepairedDualFactor mu) * prodFin (mainPrimFactor x lam f) := by
  rw [desGlmRepairedOp]

/-- Repaired fermionic VEV for `G_{\lambda/\mu, f}(x)` (`g = 1`). -/
def desGlmRepairedVev (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f : Fin r → ℤ) :
    PowerSeries R :=
  vevSeries (shiftedDualVacuum R (-(r : ℤ))) (desGlmRepairedOp x r lam mu f)
    (shiftedVacuum (-(r : ℤ)))

theorem desGlmRepairedVev_def (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f : Fin r → ℤ) :
    desGlmRepairedVev x r lam mu f =
      vevSeries (shiftedDualVacuum R (-(r : ℤ))) (desGlmRepairedOp x r lam mu f)
        (shiftedVacuum (-(r : ℤ))) := by
  rw [desGlmRepairedVev]

/-- `YoungDiagram` form of `desGlmRepairedVev`. -/
def desGlmRepairedVevYD (x : ℤ → R) (r : ℕ) (lam mu : YoungDiagram) (f : Fin r → ℤ) :
    PowerSeries R :=
  desGlmRepairedVev x r (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f

theorem desGlmRepairedVevYD_def (x : ℤ → R) (r : ℕ) (lam mu : YoungDiagram) (f : Fin r → ℤ) :
    desGlmRepairedVevYD x r lam mu f =
      desGlmRepairedVev x r (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f := by
  rw [desGlmRepairedVevYD]

/-- Constant-flag `f = (n, …, n)` primal factor for skew Grothendieck polynomials: only `i = 0`
retains `e^{H(x^{[n]})}`, while factors `i ≥ 1` reduce to `ψ_{λ_i - i} e^{-H^*(-β)}`. -/
def skewGrothendieckPrimFactor (x : ℤ → R) {r : ℕ} (lam : Fin r → ℕ) (n : ℤ) (i : Fin r) :
    PowerSeries (Module.End R (FockSpace R)) :=
  (if i.val = 0 then PowerSeries.C (expPosVertex x n 1) else 1) *
    PowerSeries.C (psiEnd ((lam i : ℤ) - ((i : ℤ) + 1))) *
    (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R)))

theorem skewGrothendieckPrimFactor_def (x : ℤ → R) {r : ℕ} (lam : Fin r → ℕ) (n : ℤ) (i : Fin r) :
    skewGrothendieckPrimFactor (R := R) x lam n i =
      (if i.val = 0 then PowerSeries.C (expPosVertex x n 1) else 1) *
        PowerSeries.C (psiEnd ((lam i : ℤ) - ((i : ℤ) + 1))) *
        (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) := by
  rw [skewGrothendieckPrimFactor]

/-- Fermionic operator product for the skew Grothendieck polynomial (`f = const n, g = 1`). -/
def skewGrothendieckOp (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (n : ℤ) :
    PowerSeries (Module.End R (FockSpace R)) :=
  revProdFin (desGlmRepairedDualFactor mu) * prodFin (skewGrothendieckPrimFactor x lam n)

theorem skewGrothendieckOp_def (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (n : ℤ) :
    skewGrothendieckOp (R := R) x r lam mu n =
      revProdFin (desGlmRepairedDualFactor mu) * prodFin (skewGrothendieckPrimFactor x lam n) := by
  rw [skewGrothendieckOp]

/-- Fermionic expectation value for the skew Grothendieck polynomial (`f = const n, g = 1`). -/
def skewGrothendieckVev (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (n : ℤ) :
    PowerSeries R :=
  vevSeries (shiftedDualVacuum R (-(r : ℤ))) (skewGrothendieckOp x r lam mu n)
    (shiftedVacuum (-(r : ℤ)))

theorem skewGrothendieckVev_def (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (n : ℤ) :
    skewGrothendieckVev x r lam mu n =
      vevSeries (shiftedDualVacuum R (-(r : ℤ))) (skewGrothendieckOp x r lam mu n)
        (shiftedVacuum (-(r : ℤ))) := by
  rw [skewGrothendieckVev]

/-- Literal primal factor as printed in `\eqref{eq:des_Glm}` (`main.tex:764`), using
`H(x^{[f_i / f_{i-1}]})` (missing `+ 1` on `f_{i-1}`) for `1 ≤ i`. -/
def desGlmLiteralPrimFactor (x : ℤ → R) {r : ℕ} (lam : Fin r → ℕ) (f : Fin r → ℤ) (i : Fin r) :
    PowerSeries (Module.End R (FockSpace R)) :=
  PowerSeries.C (if i.val = 0 then expPosVertex x (f i) 1 else expPosVertex x (f i) (fPrev f i)) *
    PowerSeries.C (psiEnd ((lam i : ℤ) - ((i : ℤ) + 1))) *
    (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R)))

theorem desGlmLiteralPrimFactor_def (x : ℤ → R) {r : ℕ} (lam : Fin r → ℕ) (f : Fin r → ℤ)
    (i : Fin r) :
    desGlmLiteralPrimFactor (R := R) x lam f i =
      PowerSeries.C (if i.val = 0 then expPosVertex x (f i) 1 else
          expPosVertex x (f i) (fPrev f i)) *
        PowerSeries.C (psiEnd ((lam i : ℤ) - ((i : ℤ) + 1))) *
        (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) := by
  rw [desGlmLiteralPrimFactor]

/-- Literal operator product from `\eqref{eq:des_Glm}` (`main.tex:753-766`). -/
def desGlmLiteralOp (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f : Fin r → ℤ) :
    PowerSeries (Module.End R (FockSpace R)) :=
  revProdFin (desGlmRepairedDualFactor mu) * prodFin (desGlmLiteralPrimFactor x lam f)

theorem desGlmLiteralOp_def (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f : Fin r → ℤ) :
    desGlmLiteralOp (R := R) x r lam mu f =
      revProdFin (desGlmRepairedDualFactor mu) * prodFin (desGlmLiteralPrimFactor x lam f) := by
  rw [desGlmLiteralOp]

/-- Literal vacuum expectation value from `\eqref{eq:des_Glm}` (`main.tex:753-766`). -/
def desGlmLiteralVev (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f : Fin r → ℤ) :
    PowerSeries R :=
  vevSeries (shiftedDualVacuum R (-(r : ℤ))) (desGlmLiteralOp x r lam mu f)
    (shiftedVacuum (-(r : ℤ)))

theorem desGlmLiteralVev_def (x : ℤ → R) (r : ℕ) (lam mu : Fin r → ℕ) (f : Fin r → ℤ) :
    desGlmLiteralVev x r lam mu f =
      vevSeries (shiftedDualVacuum R (-(r : ℤ))) (desGlmLiteralOp x r lam mu f)
        (shiftedVacuum (-(r : ℤ))) := by
  rw [desGlmLiteralVev]

end RemarksDefinitions

section SpecializationProofs

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- When `g = 1` and `0 ≤ f_i`, the flagged skew Grothendieck polynomial `G_{\lambda/\mu, f/g}(x)`
equals `mainFermionicVev x r lam mu f g`. -/
theorem flaggedSkewGrothendieck_eq_mainFermionicVev_of_g_eq_one (x : ℤ → R) (r : ℕ)
    (lam mu : Fin r → ℕ) (f g : Fin r → ℤ)
    (hf : ∀ i : Fin r, 0 ≤ f i) (hg : ∀ j : Fin r, g j = 1) :
    flaggedSkewGrothendieck x r lam mu f g =
      mainFermionicVev x r lam mu f g := by
  rw [flaggedSkewGrothendieck_eq_double_of_g_eq_one x r lam mu f g hf hg]
  exact flaggedSkewGrothendieckDouble_eq_mainFermionicVev x r lam mu f g

/-- `YoungDiagram` form of `flaggedSkewGrothendieck_eq_mainFermionicVev_of_g_eq_one`. -/
theorem flaggedSkewGrothendieckYD_eq_mainFermionicVev_of_g_eq_one (x : ℤ → R) (r : ℕ)
    (lam mu : YoungDiagram) (f g : Fin r → ℤ)
    (hf : ∀ i : Fin r, 0 ≤ f i) (hg : ∀ j : Fin r, g j = 1) :
    flaggedSkewGrothendieckYD x r lam mu f g =
      mainFermionicVevYD x r lam mu f g := by
  rw [flaggedSkewGrothendieckYD_def, mainFermionicVevYD_def]
  exact flaggedSkewGrothendieck_eq_mainFermionicVev_of_g_eq_one x r
    (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f g hf hg

/-- When `g = 1`, each `mainDualFactor` collapses to `desGlmRepairedDualFactor`. -/
theorem mainDualFactor_eq_desGlmRepairedDualFactor (x : ℤ → R) {r : ℕ} (mu : Fin r → ℕ)
    (g : Fin r → ℤ) (hg : ∀ j : Fin r, g j = 1) (j : Fin r) :
    mainDualFactor (R := R) x mu g j = desGlmRepairedDualFactor mu j := by
  rw [mainDualFactor_def, desGlmRepairedDualFactor_def, hg j]
  have hprev : gPrev g j = 1 := by
    rw [gPrev_def]
    split_ifs with hj
    · rfl
    · exact hg ⟨j.val - 1, by omega⟩
  rw [hprev, expPosVertex_pred, map_one, mul_one]

/-- Repaired `\eqref{eq:des_Glm}` for any `f` with `0 ≤ f_i` and `g = 1`. -/
theorem flaggedSkewGrothendieck_eq_desGlmRepairedVev (x : ℤ → R) (r : ℕ)
    (lam mu : Fin r → ℕ) (f : Fin r → ℤ) (hf : ∀ i : Fin r, 0 ≤ f i) :
    flaggedSkewGrothendieck x r lam mu f (fun _ ↦ 1) =
      desGlmRepairedVev x r lam mu f := by
  rw [flaggedSkewGrothendieck_eq_mainFermionicVev_of_g_eq_one x r lam mu f (fun _ ↦ 1)
    hf (fun _ ↦ rfl), mainFermionicVev_def, mainFermionicOp_def,
    desGlmRepairedVev_def, desGlmRepairedOp_def]
  have hdual : mainDualFactor (R := R) x mu (fun _ ↦ 1) = desGlmRepairedDualFactor mu := by
    funext j
    exact mainDualFactor_eq_desGlmRepairedDualFactor x mu (fun _ ↦ 1) (fun _ ↦ rfl) j
  rw [hdual]

/-- `YoungDiagram` form of `flaggedSkewGrothendieck_eq_desGlmRepairedVev`. -/
theorem flaggedSkewGrothendieckYD_eq_desGlmRepairedVev (x : ℤ → R) (r : ℕ)
    (lam mu : YoungDiagram) (f : Fin r → ℤ) (hf : ∀ i : Fin r, 0 ≤ f i) :
    flaggedSkewGrothendieckYD x r lam mu f (fun _ ↦ 1) =
      desGlmRepairedVevYD x r lam mu f := by
  rw [flaggedSkewGrothendieckYD_def, desGlmRepairedVevYD_def]
  exact flaggedSkewGrothendieck_eq_desGlmRepairedVev x r
    (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f hf

/-- Constant-flag specialization (`f_1 = ⋯ = f_r = n`, `g_1 = ⋯ = g_r = 1`, `0 ≤ n`):
recovers the fermionic description of the skew Grothendieck polynomial (Iwao 2022 §4.2). -/
theorem flaggedSkewGrothendieck_eq_skewGrothendieckVev (x : ℤ → R) (r : ℕ)
    (lam mu : Fin r → ℕ) {n : ℤ} (hn : 0 ≤ n) :
    flaggedSkewGrothendieck x r lam mu (fun _ ↦ n) (fun _ ↦ 1) =
      skewGrothendieckVev x r lam mu n := by
  rw [flaggedSkewGrothendieck_eq_desGlmRepairedVev x r lam mu (fun _ ↦ n) (fun _ ↦ hn),
    desGlmRepairedVev_def, desGlmRepairedOp_def,
    skewGrothendieckVev_def, skewGrothendieckOp_def]
  have hprim : mainPrimFactor (R := R) x lam (fun _ ↦ n) = skewGrothendieckPrimFactor x lam n := by
    funext i
    rw [mainPrimFactor_def, skewGrothendieckPrimFactor_def]
    by_cases hi : i.val = 0
    · have hp : fPrev (fun _ : Fin r ↦ n) i = 0 := by simp [fPrev_def, hi]
      rw [hp, zero_add, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    · have hp : fPrev (fun _ : Fin r ↦ n) i = n := by simp [fPrev_def, hi]
      rw [hp, show expPosVertex x n (n + 1) = expPosVertex x ((n + 1) - 1) (n + 1) by simp,
        expPosVertex_pred, map_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
  rw [hprim]

end SpecializationProofs

/-! ### Explicit counterexample for literal `\eqref{eq:des_Glm}` and non-vacuity witness -/

section CounterexampleAndWitness

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma psiShiftSeriesOp_apply_fock_trunc (Z : PowerSeries R) (m : ℤ) (v : FockSpace R)
    (K : ℕ) (hK : ∀ N : ℕ, K ≤ N → psiEnd (R := R) (m - (N : ℤ)) v = 0) :
    psiShiftSeriesOp Z m v =
      ∑ N ∈ Finset.range K, PowerSeries.coeff N Z • psiEnd (m - (N : ℤ)) v := by
  rw [psiShiftSeriesOp_apply_eq_finsum]
  refine finsum_eq_sum_of_support_subset _ fun N hN ↦ ?_
  rw [Function.mem_support] at hN
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hN (by rw [hK N (not_lt.mp hge), smul_zero])

omit [Algebra ℚ R] in
private lemma revProdFin_two_op {M : Type*} [Monoid M] (P : Fin 2 → M) :
    revProdFin P = P 1 * P 0 := by
  rw [revProdFin_succ_last, revProdFin_one]
  rfl

omit [Algebra ℚ R] in
private lemma prodFin_two_op {M : Type*} [Monoid M] (P : Fin 2 → M) :
    prodFin P = P 0 * P 1 := by
  rw [prodFin_succ, prodFin_one]
  rfl

private lemma desGlmLiteral_r2_coeff_zero :
    PowerSeries.coeff 0 (desGlmLiteralVev (fun _ ↦ (1 : R)) 2 ![2, 1] ![1, 0] ![1, 1]) = 2 := by
  let x : ℤ → R := fun _ ↦ 1
  let a : Fin 2 → ℤ := ![1, -1]
  let b : Fin 2 → ℤ := ![0, -2]
  let B0 := psiStarEnd (R := R) (b 0)
  let B1 := psiStarEnd (R := R) (b 1)
  let E := expPosVertex x 1 1
  let Einv := expPosVertex x (1 - 1) (1 + 1)
  have hEinvE : Einv * E = 1 := expPosVertex_inv_mul x 1 1
  have hE_vac : E (shiftedVacuum (R := R) (-2)) = shiftedVacuum (-2) :=
    expPosVertex_shiftedVacuum x 1 1 (-2)
  have h0_rev : ∀ (P : Fin 2 → PowerSeries (Module.End R (FockSpace R))),
      PowerSeries.coeff 0 (revProdFin P) =
        PowerSeries.coeff 0 (P 1) * PowerSeries.coeff 0 (P 0) :=
    fun P ↦ by
      rw [revProdFin_two_op, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton]
  have h0_fwd : ∀ (P : Fin 2 → PowerSeries (Module.End R (FockSpace R))),
      PowerSeries.coeff 0 (prodFin P) =
        PowerSeries.coeff 0 (P 0) * PowerSeries.coeff 0 (P 1) :=
    fun P ↦ by
      rw [prodFin_two_op, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton]
  have hinv0 : PowerSeries.coeff 0 (↑(expNegBetaUnit R)⁻¹ :
      PowerSeries (Module.End R (FockSpace R))) = 1 := by
    rw [expNegBetaUnit_def, val_inv_expNegSingleUnit,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_expSeries (-negSingleHamiltonian (R := R) (-PowerSeries.X))
  have hval0 : PowerSeries.coeff 0 (expNegBetaUnit R :
      PowerSeries (Module.End R (FockSpace R))) = 1 := by
    rw [expNegBetaUnit_def, val_expNegSingleUnit, expNegSingle_def,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_expSeries (negSingleHamiltonian (R := R) (-PowerSeries.X))
  have hdual_0 : PowerSeries.coeff 0 (desGlmRepairedDualFactor (R := R) ![1, 0] 0) = B0 := by
    rw [desGlmRepairedDualFactor_def, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, PowerSeries.coeff_zero_C, hval0, mul_one]
    dsimp [B0, b]
  have hdual_1 : PowerSeries.coeff 0 (desGlmRepairedDualFactor (R := R) ![1, 0] 1) = B1 := by
    rw [desGlmRepairedDualFactor_def, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, PowerSeries.coeff_zero_C, hval0, mul_one]
    dsimp [B1, b]
  have hprim_0 : PowerSeries.coeff 0 (desGlmLiteralPrimFactor (R := R) x ![2, 1] ![1, 1] 0) =
      E * psiEnd (a 0) := by
    rw [desGlmLiteralPrimFactor_def, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_C, hinv0, mul_one]
    dsimp [E, a]
  have hprim_1 : PowerSeries.coeff 0 (desGlmLiteralPrimFactor (R := R) x ![2, 1] ![1, 1] 1) =
      E * psiEnd (a 1) := by
    rw [desGlmLiteralPrimFactor_def, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_C, hinv0, mul_one]
    have hprev : fPrev (![1, 1] : Fin 2 → ℤ) 1 = 1 := by
      simpa using fPrev_succ (![1, 1] : Fin 2 → ℤ) 0
    have hne : ((1 : Fin 2).val = 0) = False := by decide
    simp only [hne, ↓reduceIte, hprev]
    dsimp [E, a]
  rw [desGlmLiteralVev_def, coeff_vevSeries, desGlmLiteralOp_def, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    h0_rev, h0_fwd, hdual_0, hdual_1, hprim_0, hprim_1]
  let P0 : Module.End R (FockSpace R) := E * psiEnd (a 0) * Einv
  let P1 : Module.End R (FockSpace R) := E * (E * psiEnd (a 1) * Einv) * Einv
  have hE2_eq : E * E = expPosEnd (2 • intervalCoupling x 1 1) := by
    dsimp [E]; rw [expPosVertex_def, ← expPosEnd_add, two_smul]
  have hEinv2_eq : Einv * Einv = expPosEnd (-(2 • intervalCoupling x 1 1)) := by
    dsimp [Einv]
    rw [expPosVertex_def, show intervalCoupling x 0 2 = -intervalCoupling x 1 1 from
      (intervalCoupling_neg x 1 1).symm, ← expPosEnd_add, ← neg_add, two_smul]
  have hP0_shift : P0 = psiShiftSeriesOp (grothZUnit x 1 1 : PowerSeries R) (a 0) :=
    expPosVertex_conj_psiEnd x 1 1 (a 0)
  have hconj2 : (expPosEnd (2 • singleVarCoupling (x 1)) * psiEnd (a 1) *
      expPosEnd (-(2 • singleVarCoupling (x 1)))) =
      psiShiftSeriesOp ((grothZUnit x 1 1 : PowerSeries R) ^ 2) (a 1) := by
    have ht : 2 • singleVarCoupling (x 1) =
        powerSumCoupling (fun _ : Fin 2 ↦ x 1) := by
      ext n
      rw [Pi.smul_apply, nsmul_eq_mul, powerSumCoupling_apply]
      cases n with
      | zero => simp
      | succ n =>
        rw [singleVarCoupling_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_succ]
        ring
    have hz : ((grothZUnit x 1 1 : PowerSeries R) ^ 2) =
        ∏ _ : Fin 2, PowerSeries.mk fun k ↦ x 1 ^ k := by
      rw [Finset.prod_const, Finset.card_fin, grothZUnit_def, intervalProdUnit_self,
        inv_oneSubZUnit]
    rw [ht, expPosEnd_powerSum_conj_psiEnd, ← hz]
  have hP1_eq : P1 = psiShiftSeriesOp ((grothZUnit x 1 1 : PowerSeries R) ^ 2) (a 1) := by
    dsimp [P1]
    have hassoc : E * (E * psiEnd (a 1) * Einv) * Einv =
        (E * E) * psiEnd (a 1) * (Einv * Einv) := by simp only [mul_assoc]
    rw [hassoc, hE2_eq, hEinv2_eq, intervalCoupling_self, hconj2]
  have hop : ((B1 * B0 * ((E * psiEnd (a 0)) * (E * psiEnd (a 1)))) : Module.End R (FockSpace R))
        (shiftedVacuum (-2)) =
      (B1 * B0 * (P0 * P1)) (shiftedVacuum (-2)) := by
    have hEinv_eq : Einv * (Einv * (E * E)) = 1 := by
      rw [← mul_assoc Einv E E, hEinvE, one_mul, hEinvE]
    have h1 : (E * psiEnd (a 0)) * (E * psiEnd (a 1)) = P0 * P1 * (E * E) := by
      dsimp [P0, P1]
      calc
        E * psiEnd (a 0) * (E * psiEnd (a 1))
          = (E * psiEnd (a 0) * 1) * (E * psiEnd (a 1) * 1) := by rw [mul_one, mul_one]
        _ = (E * psiEnd (a 0) * (Einv * E)) * (E * psiEnd (a 1) * (Einv * (Einv * (E * E)))) := by
            rw [hEinvE, hEinv_eq]
        _ = (E * psiEnd (a 0) * Einv) * (E * (E * psiEnd (a 1) * Einv) * Einv) * (E * E) := by
            simp only [mul_assoc]
    rw [mul_apply_eq_comp (B1 * B0), mul_apply_eq_comp (B1 * B0), h1, mul_apply_eq_comp _ (E * E),
      mul_apply_eq_comp E E, hE_vac, hE_vac]
  rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) from rfl, hop, hP0_shift, hP1_eq]
  let Z1 : PowerSeries R := (grothZUnit x 1 1 : PowerSeries R)
  let Z2 : PowerSeries R := (grothZUnit x 1 1 : PowerSeries R) ^ 2
  have hK1 : ∀ N : ℕ, 3 ≤ N → psiEnd (R := R) (a 1 - (N : ℤ)) (shiftedVacuum (-2)) = 0 := by
    intro N hN
    have hlt : a 1 - (N : ℤ) < (-2 : ℤ) := by dsimp [a]; lia
    simpa [psi_smul_eq] using psi_smul_shiftedVacuum_of_lt (R := R) (m := -2) hlt
  have hP1v : psiShiftSeriesOp Z2 (a 1) (shiftedVacuum (-2)) =
      ∑ N₁ ∈ Finset.range 3,
        PowerSeries.coeff N₁ Z2 • psiEnd (a 1 - (N₁ : ℤ)) (shiftedVacuum (-2)) :=
    psiShiftSeriesOp_apply_fock_trunc Z2 (a 1) (shiftedVacuum (-2)) 3 hK1
  have hK0 : ∀ N : ℕ, 5 ≤ N →
      psiEnd (R := R) (a 0 - (N : ℤ)) (psiShiftSeriesOp Z2 (a 1) (shiftedVacuum (-2))) = 0 := by
    intro N hN
    rw [hP1v, map_sum]
    refine Finset.sum_eq_zero fun N₁ hN₁ ↦ ?_
    rw [Finset.mem_range] at hN₁
    rw [map_smul, ← mul_apply_eq_comp]
    have hanti : psiEnd (R := R) (a 0 - (N : ℤ)) * psiEnd (a 1 - (N₁ : ℤ)) =
        -(psiEnd (R := R) (a 1 - (N₁ : ℤ)) * psiEnd (a 0 - (N : ℤ))) :=
      eq_neg_of_add_eq_zero_left
        (G := Module.End R (FockSpace R))
        (psiEnd_mul_psiEnd_add (R := R) (a 0 - (N : ℤ)) (a 1 - (N₁ : ℤ)))
    rw [hanti, LinearMap.neg_apply, mul_apply_eq_comp]
    have hlt : a 0 - (N : ℤ) < (-2 : ℤ) := by dsimp [a]; lia
    have hz := psi_smul_shiftedVacuum_of_lt (R := R) (m := -2) hlt
    simp only [psi_smul_eq] at hz
    rw [hz, map_zero, neg_zero, smul_zero]
  have hP01 : (psiShiftSeriesOp Z1 (a 0) * psiShiftSeriesOp Z2 (a 1)) (shiftedVacuum (-2)) =
      ∑ N₀ ∈ Finset.range 5, ∑ N₁ ∈ Finset.range 3,
        (PowerSeries.coeff N₀ Z1 * PowerSeries.coeff N₁ Z2) •
          (((psiEnd (R := R) (a 0 - (N₀ : ℤ)) * psiEnd (a 1 - (N₁ : ℤ))) :
            Module.End R (FockSpace R)) (shiftedVacuum (-2))) := by
    rw [mul_apply_eq_comp, psiShiftSeriesOp_apply_fock_trunc Z1 (a 0) _ 5 hK0, hP1v]
    simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul, mul_apply_eq_comp]
  rw [mul_apply_eq_comp (B1 * B0), hP01, map_sum, map_sum]
  simp_rw [map_sum, map_smul, ← mul_apply_eq_comp]
  have hterm_wick : ∀ N₀ N₁ : ℕ,
      vev (shiftedDualVacuum R (-2))
          ((((B1 * B0 : Module.End R (FockSpace R)) *
              (psiEnd (R := R) (a 0 - (N₀ : ℤ)) * psiEnd (a 1 - (N₁ : ℤ)))) :
              Module.End R (FockSpace R)) (shiftedVacuum (-2))) =
        (Matrix.of fun i j : Fin 2 ↦
          if b j = (if i = 0 then a 0 - (N₀ : ℤ) else a 1 - (N₁ : ℤ)) ∧
            (-2 : ℤ) ≤ (if i = 0 then a 0 - (N₀ : ℤ) else a 1 - (N₁ : ℤ))
          then (1 : R) else 0).det := by
    intro N₀ N₁
    let bF : Fin 2 → ℤ := b
    let aF : Fin 2 → ℤ := fun i ↦ if i = 0 then a 0 - (N₀ : ℤ) else a 1 - (N₁ : ℤ)
    have hB : B1 * B0 = revProdFin (fun j : Fin 2 ↦ psiStarEnd (R := R) (bF j)) := by
      rw [revProdFin_two_op]
    have hA : psiEnd (R := R) (a 0 - (N₀ : ℤ)) * psiEnd (a 1 - (N₁ : ℤ)) =
        prodFin (fun i : Fin 2 ↦ psiEnd (R := R) (aF i)) := by
      rw [prodFin_two_op]
      simp [aF]
    rw [hB, hA, wick_shifted_dual_end (-2) 2 aF bF]
    congr 1
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, vev_shifted_psiStarEnd_psiEnd]
  have hterm_det : ∀ N₀ N₁ : ℕ,
      vev (shiftedDualVacuum R (-2))
          ((((B1 * B0 : Module.End R (FockSpace R)) *
              (psiEnd (R := R) (a 0 - (N₀ : ℤ)) * psiEnd (a 1 - (N₁ : ℤ)))) :
              Module.End R (FockSpace R)) (shiftedVacuum (-2))) =
        if N₀ = 1 ∧ N₁ = 1 then (1 : R) else 0 := by
    intro N₀ N₁
    rw [hterm_wick N₀ N₁, Matrix.det_fin_two]
    simp only [Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    have h00 : (if b 0 = a 0 - (N₀ : ℤ) ∧ (-2 : ℤ) ≤ a 0 - (N₀ : ℤ)
        then (1 : R) else 0) = if N₀ = 1 then 1 else 0 := by
      by_cases h0 : N₀ = 1
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨by dsimp [a, b]; simp [h0],
          by dsimp [a]; simp [h0]⟩ hnot), ite_eq_left_iff.mpr (fun hnot ↦ absurd h0 hnot)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by dsimp [a, b] at h; simp at h; omega) h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    have h11 : (if b 1 = a 1 - (N₁ : ℤ) ∧ (-2 : ℤ) ≤ a 1 - (N₁ : ℤ)
        then (1 : R) else 0) = if N₁ = 1 then 1 else 0 := by
      by_cases h1 : N₁ = 1
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨by dsimp [a, b]; simp [h1],
          by dsimp [a]; simp [h1]⟩ hnot), ite_eq_left_iff.mpr (fun hnot ↦ absurd h1 hnot)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by dsimp [a, b] at h; simp at h; omega) h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    have h10 : (if b 0 = a 1 - (N₁ : ℤ) ∧ (-2 : ℤ) ≤ a 1 - (N₁ : ℤ)
        then (1 : R) else 0) = 0 := by
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      dsimp [a, b] at h
      simp at h
      omega
    rw [h00, h11, h10, mul_zero, sub_zero]
    by_cases h0 : N₀ = 1 <;> by_cases h1 : N₁ = 1 <;> simp [h0, h1]
  simp_rw [hterm_det]
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single 1]
    · simp only [and_self, ↓reduceIte, smul_eq_mul, mul_one]
      have hZ1_eq : Z1 = PowerSeries.mk fun _ : ℕ ↦ (1 : R) := by
        dsimp [Z1]
        rw [grothZUnit_def, intervalProdUnit_self, inv_oneSubZUnit]
        ext k
        simp [x]
      have hZ2_eq : Z2 = (PowerSeries.mk fun _ : ℕ ↦ (1 : R)) ^ 2 := by
        dsimp [Z2]
        rw [← hZ1_eq]
      rw [hZ1_eq, hZ2_eq, PowerSeries.coeff_mk, one_mul, sq,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [PowerSeries.coeff_mk, one_add_one_eq_two]
    · intro N₁ _ hne
      simp [hne]
    · intro hnot
      exact absurd (by simp : (1 : ℕ) ∈ Finset.range 3) hnot
  · intro N₀ _ hne
    exact Finset.sum_eq_zero fun N₁ _ ↦ by simp [hne]
  · intro hnot
    exact absurd (by simp : (1 : ℕ) ∈ Finset.range 5) hnot

omit [Algebra ℚ R] in
private lemma coeff_zero_genSeriesBracket_const1 (p q : ℤ) (hq : q ≤ p) :
    PowerSeries.coeff 0 (genSeriesBracket (fun _ ↦ (1 : R)) p q) =
      HahnSeries.ofPowerSeries ℤ R
        ((PowerSeries.mk fun _ : ℕ ↦ (1 : R)) ^ (p - q + 1).toNat) := by
  rw [genSeriesBracket_eq_double_of_le _ hq, genSeriesDoubleBracket_of_le _ hq,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    constantCoeff_oneAddBetaZInvUnit_inv, one_mul, map_prod]
  have hfac : ∀ k : ℤ, PowerSeries.constantCoeff (grothFactorUnit (1 : R) : Laurentβ R) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun _ : ℕ ↦ (1 : R)) := fun _ ↦ by
    rw [val_grothFactorUnit, map_mul, val_oneAddBetaScalarUnit, map_add, map_one, map_mul,
      constantCoeff_betaVar, zero_mul, add_zero, one_mul, inv_oneSubScalarZUnit,
      PowerSeries.constantCoeff_C]
    simp_rw [one_pow]
  rw [Finset.prod_congr rfl (fun k _ ↦ hfac k), Finset.prod_const, Int.card_Icc, ← map_pow,
    show p + 1 - q = p - q + 1 by lia]

omit [Algebra ℚ R] in
private lemma coeff_GBracket_const1 (p q : ℤ) (hq : q ≤ p) (n : ℕ) :
    PowerSeries.coeff 0 (GBracket (fun _ ↦ (1 : R)) p q (n : ℤ)) =
      PowerSeries.coeff n ((PowerSeries.mk fun _ : ℕ ↦ (1 : R)) ^ (p - q + 1).toNat) := by
  rw [GBracket_eq_coeff, coeff_zero_genSeriesBracket_const1 p q hq,
    HahnSeries.ofPowerSeries_apply_coeff]

omit [Algebra ℚ R] in
private lemma coeff_pow_one_const1 (m k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.mk fun _ : ℕ ↦ (1 : R)) ^ m) =
      ((Nat.choose (k + m - 1) k : ℕ) : R) := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    cases k <;> simp
  | succ m ih =>
    cases m with
    | zero =>
      simp [PowerSeries.coeff_mk]
    | succ m =>
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsum : (∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff i ((PowerSeries.mk fun _ : ℕ ↦ (1 : R)) ^ (m + 1)) *
              PowerSeries.coeff (k - i) (PowerSeries.mk fun _ : ℕ ↦ (1 : R))) =
          ∑ i ∈ Finset.range (k + 1), ((Nat.choose (i + m) i : ℕ) : R) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ih i, PowerSeries.coeff_mk, mul_one, show i + (m + 1) - 1 = i + m by omega]
      rw [hsum, ← Nat.cast_sum]
      congr 1
      clear hsum ih
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk, show k + 1 + (m + 1 + 1) - 1 = k + m + 2 by omega,
          show k + (m + 1 + 1) - 1 = k + m + 1 by omega,
          show k + 1 + m = k + m + 1 by omega]
        exact (Nat.choose_succ_succ (k + m + 1) k).symm

omit [Algebra ℚ R] in
private lemma coeff_zero_mul (f g : PowerSeries R) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]

omit [Algebra ℚ R] in
private lemma coeff_GBracket_const1_choose (p q : ℤ) (hq : q ≤ p) (n : ℕ) :
    PowerSeries.coeff 0 (GBracket (fun _ ↦ (1 : R)) p q (n : ℤ)) =
      ((Nat.choose (n + (p - q + 1).toNat - 1) n : ℕ) : R) := by
  rw [coeff_GBracket_const1 p q hq n, coeff_pow_one_const1]

omit [Algebra ℚ R] in
private lemma flaggedSkewGrothendieck_r2_const1_coeff_zero :
    PowerSeries.coeff 0 (flaggedSkewGrothendieck (fun _ ↦ (1 : R)) 2 ![2, 1] ![1, 0]
      ![1, 1] ![1, 1]) = 1 := by
  rw [flaggedSkewGrothendieck_def, Matrix.det_fin_two, map_sub, coeff_zero_mul, coeff_zero_mul]
  have hterm : ∀ (p q m a : ℤ),
      PowerSeries.coeff 0 (betaBinomSum m a (GBracket (fun _ ↦ (1 : R)) p q)) =
        PowerSeries.coeff 0 (GBracket (fun _ ↦ (1 : R)) p q a) := fun p q m a ↦ by
    simp [coeff_betaBinomSum]
  simp only [Matrix.of_apply, Fin.isValue, hterm]
  have h00 : PowerSeries.coeff 0 (GBracket (fun _ ↦ (1 : R)) 1 1 ((1 : ℕ) : ℤ)) = 1 := by
    rw [coeff_GBracket_const1_choose 1 1 (le_refl 1) 1]
    norm_num
  have h01 : PowerSeries.coeff 0 (GBracket (fun _ ↦ (1 : R)) 1 1 ((3 : ℕ) : ℤ)) = 1 := by
    rw [coeff_GBracket_const1_choose 1 1 (le_refl 1) 3]
    norm_num
  have h10 : PowerSeries.coeff 0 (GBracket (fun _ ↦ (1 : R)) 1 1 (-1)) = 0 := by
    rw [GBracket_eq_double_of_le _ (le_refl 1)]
    exact coeff_GDoubleBracket_eq_zero_of_lt _ 1 1 0 (n := -1) (by decide)
  norm_num at *
  rw [h00, h01, h10]
  ring

/-- **Counterexample refuting the literal `\eqref{eq:des_Glm}` display** (`main.tex:764`),
where `e^{H(x^{[f_r/f_{r-1}]})}` lacks `+ 1` on `f_{r-1}`: at `r = 2`, `λ = (2, 1)`, `μ = (1, 0)`,
`f = (1, 1)`, `g = (1, 1)`, and `x = 1`, `[β^0] desGlmLiteralVev = 2 ≠ 1 = [β^0] G_{λ/μ,f}(x)`
over any nontrivial commutative `ℚ`-algebra `R`. -/
theorem desGlmLiteralVev_ne_flaggedSkewGrothendieck [Nontrivial R] :
    desGlmLiteralVev (fun _ ↦ (1 : R)) 2 ![2, 1] ![1, 0] ![1, 1] ≠
      flaggedSkewGrothendieck (fun _ ↦ (1 : R)) 2 ![2, 1] ![1, 0] ![1, 1] ![1, 1] := by
  intro heq
  have hc := congrArg (PowerSeries.coeff 0) heq
  rw [desGlmLiteral_r2_coeff_zero, flaggedSkewGrothendieck_r2_const1_coeff_zero] at hc
  exact one_ne_zero (by linear_combination hc : (1 : R) = 0)

/-- Concrete `r = 2` non-vacuity witness for Theorem `\ref{thm:main}` (`λ = (2, 1)`, `μ = (1, 0)`,
`f = (2, 3)`, `g = (1, 2)`, `x_k = 1`), where `flaggedSkewGrothendieck =
flaggedSkewGrothendieckDouble = mainFermionicVev` holds and has nonzero `β^0` evaluation `4`. -/
theorem theoremMain_nonvacuity_witness [Nontrivial R] :
    let x : ℤ → R := fun _ ↦ 1
    let lam : Fin 2 → ℕ := ![2, 1]
    let mu : Fin 2 → ℕ := ![1, 0]
    let f : Fin 2 → ℤ := ![2, 3]
    let g : Fin 2 → ℤ := ![1, 2]
    (∀ i j : Fin 2, f i < g j - 1 →
      f i + (lam i : ℤ) - (i : ℤ) ≥ g j + (mu j : ℤ) - (j : ℤ)) ∧
    flaggedSkewGrothendieck x 2 lam mu f g = flaggedSkewGrothendieckDouble x 2 lam mu f g ∧
    flaggedSkewGrothendieckDouble x 2 lam mu f g = mainFermionicVev x 2 lam mu f g ∧
    PowerSeries.coeff 0 (mainFermionicVev x 2 lam mu f g) ≠ 0 := by
  refine ⟨fun i j hlt ↦ ?_,
    flaggedSkewGrothendieck_eq_double _ 2 ![2, 1] ![1, 0] ![2, 3] ![1, 2] (fun i j hlt ↦ ?_),
    flaggedSkewGrothendieckDouble_eq_mainFermionicVev _ 2 ![2, 1] ![1, 0] ![2, 3] ![1, 2], ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hlt
  · fin_cases i <;> fin_cases j <;> simp at hlt
  · rw [← flaggedSkewGrothendieckDouble_eq_mainFermionicVev,
      ← flaggedSkewGrothendieck_eq_double _ 2 ![2, 1] ![1, 0] ![2, 3] ![1, 2]
        (fun i j hlt ↦ by fin_cases i <;> fin_cases j <;> simp at hlt),
      flaggedSkewGrothendieck_def, Matrix.det_fin_two, map_sub, coeff_zero_mul, coeff_zero_mul]
    have hterm : ∀ (p q m a : ℤ),
        PowerSeries.coeff 0 (betaBinomSum m a (GBracket (fun _ ↦ (1 : R)) p q)) =
          PowerSeries.coeff 0 (GBracket (fun _ ↦ (1 : R)) p q a) := fun p q m a ↦ by
      simp [coeff_betaBinomSum]
    simp only [Matrix.of_apply, Fin.isValue, hterm]
    have he00 : PowerSeries.coeff 0 (GBracket (fun _ ↦ (1 : R)) 2 1 ((1 : ℕ) : ℤ)) = 2 := by
      rw [coeff_GBracket_const1_choose 2 1 (by decide) 1]
      norm_num
    have he11 : PowerSeries.coeff 0 (GBracket (fun _ ↦ (1 : R)) 3 2 ((1 : ℕ) : ℤ)) = 2 := by
      rw [coeff_GBracket_const1_choose 3 2 (by decide) 1]
      norm_num
    have he01 : PowerSeries.coeff 0 (GBracket (fun _ ↦ (1 : R)) 2 2 ((3 : ℕ) : ℤ)) = 1 := by
      rw [coeff_GBracket_const1_choose 2 2 (by decide) 3]
      norm_num
    have he10 : PowerSeries.coeff 0 (GBracket (fun _ ↦ (1 : R)) 3 1 (-1)) = 0 := by
      rw [GBracket_eq_double_of_le _ (by decide : (1 : ℤ) ≤ 3)]
      exact coeff_GDoubleBracket_eq_zero_of_lt _ 3 1 0 (n := -1) (by decide)
    norm_num at *
    rw [he00, he11, he01, he10]
    intro h4
    have h1 : (1 : R) = 0 := by
      have hm := congrArg (algebraMap ℚ R (1 / 4 : ℚ) * ·) h4
      rw [show (2 * 2 - 1 * 0 : R) = algebraMap ℚ R (4 : ℚ) by
          rw [map_ofNat]; norm_num, ← map_mul, mul_zero] at hm
      norm_num at hm
    exact one_ne_zero h1

end CounterexampleAndWitness

end Papers.arxiv_2306_00304
