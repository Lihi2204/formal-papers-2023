module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, "Existence of Traveling in
   a Nicholson Blowfies Model with Delayed Diffusion Term", arXiv:2304.04847,
   https://arxiv.org/abs/2304.04847v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04847.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bridge Polynomial Analysis and Claim 7 Refutation

Analysis of the cubic bridge polynomial used in Claim 7 of `arXiv:2304.04847`, establishing
the $C^1$ matching correction, the uniform bridge derivative convergence for $\eta_1 > 0$
(and divergence for $\eta_1 < 0$), and the refutation of Claim 7 under standard Lean axioms.

## Main declarations

- `bridgeA`, `bridgeBLit`, `bridgeBCorr`, `bridgePolyLit`, `bridgePolyCorr`:
  literal and $C^1$-corrected cubic bridge coefficients and polynomials on $[-T, T]$.
- `underlinePhiLit`, `underlinePhiLitScaled`, `underlinePhiCorr`, `underlinePhiCorrDD`:
  piecewise candidate functions and weak second derivative for the $C^1$-corrected profile.
- `bridgePolyCorr_match_negT`, `bridgePolyLit_c1_mismatch`, `underlinePhiCorr_hasWeakSecondDeriv`:
  $C^1$ boundary matching, literal $C^1$ mismatch at $-T$, and $W^{2,\infty}_{\mathrm{loc}}$
  regularity of the corrected profile.
- `bridge_claim_pos_eta`, `bridge_claim_neg_eta_diverges`:
  uniform decay on $[-T, T]$ for $\eta_1 > 0$ and exponential divergence for $\eta_1 < 0$.
- `claim_7_repaired_not_quasiLower_eventually`,
  `claim_7_sampleParams_not_quasiLower_forall_pos`,
  `claim_7_literal_not_quasiUpper`, `claim_7_literalScaled_not_quasiUpper`:
  refutations of Claim 7 for both the literal and $C^1$-repaired constructions.

## Source correspondence

- Bridge polynomial and Claim `bridge2`: `main.tex` lines 332–350.
- Claim 7: `main.tex` lines 352–387.
-/

namespace Papers.arxiv_2304_04847

open Filter MeasureTheory Set
open scoped Topology

public section

/-! ## Section 1: Definitions and Basic API -/

/-- Cubic coefficient `a` in the bridge polynomial. -/
noncomputable def bridgeA (η₁ T : ℝ) : ℝ :=
  (η₁ * T * Real.exp (-η₁ * T) + Real.exp (-η₁ * T) - 2) / (16 * T ^ 3)

theorem bridgeA_def : bridgeA = fun η₁ T ↦
    (η₁ * T * Real.exp (-η₁ * T) + Real.exp (-η₁ * T) - 2) / (16 * T ^ 3) := by
  unfold bridgeA; rfl

@[simp]
theorem bridgeA_apply (η₁ T : ℝ) : bridgeA η₁ T =
    (η₁ * T * Real.exp (-η₁ * T) + Real.exp (-η₁ * T) - 2) / (16 * T ^ 3) := by
  unfold bridgeA; rfl

/-- Literal quadratic coefficient `b` from the source paper. -/
noncomputable def bridgeBLit (η₁ T : ℝ) : ℝ :=
  (-η₁ * T * Real.exp (-η₁ * T) + 6 * (Real.exp (-η₁ * T) / 4 - 1 / 2)) / (8 * T ^ 2)

theorem bridgeBLit_def : bridgeBLit = fun η₁ T ↦
    (-η₁ * T * Real.exp (-η₁ * T) + 6 * (Real.exp (-η₁ * T) / 4 - 1 / 2)) / (8 * T ^ 2) := by
  unfold bridgeBLit; rfl

@[simp]
theorem bridgeBLit_apply (η₁ T : ℝ) : bridgeBLit η₁ T =
    (-η₁ * T * Real.exp (-η₁ * T) + 6 * (Real.exp (-η₁ * T) / 4 - 1 / 2)) / (8 * T ^ 2) := by
  unfold bridgeBLit; rfl

/-- Corrected quadratic coefficient `b` giving `C¹` matching at `t = -T`. -/
noncomputable def bridgeBCorr (η₁ T : ℝ) : ℝ :=
  (η₁ * T * Real.exp (-η₁ * T) + 6 * (Real.exp (-η₁ * T) / 4 - 1 / 2)) / (8 * T ^ 2)

theorem bridgeBCorr_def : bridgeBCorr = fun η₁ T ↦
    (η₁ * T * Real.exp (-η₁ * T) + 6 * (Real.exp (-η₁ * T) / 4 - 1 / 2)) / (8 * T ^ 2) := by
  unfold bridgeBCorr; rfl

@[simp]
theorem bridgeBCorr_apply (η₁ T : ℝ) : bridgeBCorr η₁ T =
    (η₁ * T * Real.exp (-η₁ * T) + 6 * (Real.exp (-η₁ * T) / 4 - 1 / 2)) / (8 * T ^ 2) := by
  unfold bridgeBCorr; rfl

/-- Literal bridge cubic polynomial from the source paper. -/
noncomputable def bridgePolyLit (η₁ T t : ℝ) : ℝ :=
  bridgeA η₁ T * (t - T) ^ 3 + bridgeBLit η₁ T * (t - T) ^ 2 + 1 / 2

theorem bridgePolyLit_def (η₁ T : ℝ) : bridgePolyLit η₁ T = fun t ↦
    bridgeA η₁ T * (t - T) ^ 3 + bridgeBLit η₁ T * (t - T) ^ 2 + 1 / 2 := by
  unfold bridgePolyLit; rfl

@[simp]
theorem bridgePolyLit_apply (η₁ T t : ℝ) : bridgePolyLit η₁ T t =
    bridgeA η₁ T * (t - T) ^ 3 + bridgeBLit η₁ T * (t - T) ^ 2 + 1 / 2 := by
  unfold bridgePolyLit; rfl

/-- Corrected `C¹` bridge cubic polynomial. -/
noncomputable def bridgePolyCorr (η₁ T t : ℝ) : ℝ :=
  bridgeA η₁ T * (t - T) ^ 3 + bridgeBCorr η₁ T * (t - T) ^ 2 + 1 / 2

theorem bridgePolyCorr_def (η₁ T : ℝ) : bridgePolyCorr η₁ T = fun t ↦
    bridgeA η₁ T * (t - T) ^ 3 + bridgeBCorr η₁ T * (t - T) ^ 2 + 1 / 2 := by
  unfold bridgePolyCorr; rfl

@[simp]
theorem bridgePolyCorr_apply (η₁ T t : ℝ) : bridgePolyCorr η₁ T t =
    bridgeA η₁ T * (t - T) ^ 3 + bridgeBCorr η₁ T * (t - T) ^ 2 + 1 / 2 := by
  unfold bridgePolyCorr; rfl

/-- Piecewise function from Claim 7 in literal (unscaled) form. -/
noncomputable def underlinePhiLit (η₁ T t : ℝ) : ℝ :=
  if t < -T then Real.exp (η₁ * t) / 4
  else if t ≤ T then bridgePolyLit η₁ T t else 1 / 2

theorem underlinePhiLit_def (η₁ T : ℝ) : underlinePhiLit η₁ T = fun t ↦
    if t < -T then Real.exp (η₁ * t) / 4
    else if t ≤ T then bridgePolyLit η₁ T t else 1 / 2 := by
  unfold underlinePhiLit; rfl

@[simp]
theorem underlinePhiLit_apply (η₁ T t : ℝ) : underlinePhiLit η₁ T t =
    if t < -T then Real.exp (η₁ * t) / 4
    else if t ≤ T then bridgePolyLit η₁ T t else 1 / 2 := by
  unfold underlinePhiLit; rfl

/-- Piecewise function from Claim 7 in `Uₑ`-scaled literal form. -/
noncomputable def underlinePhiLitScaled (P : Params) (η₁ T t : ℝ) : ℝ :=
  P.Uₑ * underlinePhiLit η₁ T t

theorem underlinePhiLitScaled_def (P : Params) (η₁ T : ℝ) :
    underlinePhiLitScaled P η₁ T = fun t ↦ P.Uₑ * underlinePhiLit η₁ T t := by
  unfold underlinePhiLitScaled; rfl

@[simp]
theorem underlinePhiLitScaled_apply (P : Params) (η₁ T t : ℝ) :
    underlinePhiLitScaled P η₁ T t = P.Uₑ * underlinePhiLit η₁ T t := by
  unfold underlinePhiLitScaled; rfl

/-- Piecewise function from Claim 7 in `C¹`-corrected and `Uₑ`-scaled form. -/
noncomputable def underlinePhiCorr (P : Params) (η₁ T t : ℝ) : ℝ :=
  P.Uₑ * (if t < -T then Real.exp (η₁ * t) / 4
    else if t ≤ T then bridgePolyCorr η₁ T t else 1 / 2)

theorem underlinePhiCorr_def (P : Params) (η₁ T : ℝ) : underlinePhiCorr P η₁ T = fun t ↦
    P.Uₑ * (if t < -T then Real.exp (η₁ * t) / 4
      else if t ≤ T then bridgePolyCorr η₁ T t else 1 / 2) := by
  unfold underlinePhiCorr; rfl

@[simp]
theorem underlinePhiCorr_apply (P : Params) (η₁ T t : ℝ) : underlinePhiCorr P η₁ T t =
    P.Uₑ * (if t < -T then Real.exp (η₁ * t) / 4
      else if t ≤ T then bridgePolyCorr η₁ T t else 1 / 2) := by
  unfold underlinePhiCorr; rfl

/-- Piecewise weak second derivative of `underlinePhiCorr P η₁ T`. -/
noncomputable def underlinePhiCorrDD (P : Params) (η₁ T t : ℝ) : ℝ :=
  P.Uₑ * (if t < -T then η₁ ^ 2 * Real.exp (η₁ * t) / 4
    else if t ≤ T then 6 * bridgeA η₁ T * (t - T) + 2 * bridgeBCorr η₁ T else 0)

theorem underlinePhiCorrDD_def (P : Params) (η₁ T : ℝ) : underlinePhiCorrDD P η₁ T = fun t ↦
    P.Uₑ * (if t < -T then η₁ ^ 2 * Real.exp (η₁ * t) / 4
      else if t ≤ T then 6 * bridgeA η₁ T * (t - T) + 2 * bridgeBCorr η₁ T else 0) := by
  unfold underlinePhiCorrDD; rfl

@[simp]
theorem underlinePhiCorrDD_apply (P : Params) (η₁ T t : ℝ) : underlinePhiCorrDD P η₁ T t =
    P.Uₑ * (if t < -T then η₁ ^ 2 * Real.exp (η₁ * t) / 4
      else if t ≤ T then 6 * bridgeA η₁ T * (t - T) + 2 * bridgeBCorr η₁ T else 0) := by
  unfold underlinePhiCorrDD; rfl

/-! ## Section 2: Derivatives, `C¹` Matching, and Weak Second Derivative -/

private theorem hasDerivAt_cubic_aux (a b T t : ℝ) :
    HasDerivAt (fun x ↦ a * (x - T) ^ 3 + b * (x - T) ^ 2 + 1 / 2)
      (3 * a * (t - T) ^ 2 + 2 * b * (t - T)) t := by
  have h1 : HasDerivAt (fun x ↦ x - T) 1 t := (hasDerivAt_id t).sub_const T
  convert (((h1.pow 3).const_mul a).add ((h1.pow 2).const_mul b)).add_const (1 / 2) using 1
  ring

private theorem hasDerivAt_quad_aux (a b T t : ℝ) :
    HasDerivAt (fun x ↦ 3 * a * (x - T) ^ 2 + 2 * b * (x - T))
      (6 * a * (t - T) + 2 * b) t := by
  have h1 : HasDerivAt (fun x ↦ x - T) 1 t := (hasDerivAt_id t).sub_const T
  convert ((h1.pow 2).const_mul (3 * a)).add (h1.const_mul (2 * b)) using 1
  ring

theorem hasDerivAt_bridgePolyLit (η₁ T t : ℝ) :
    HasDerivAt (bridgePolyLit η₁ T)
      (3 * bridgeA η₁ T * (t - T) ^ 2 + 2 * bridgeBLit η₁ T * (t - T)) t := by
  rw [bridgePolyLit_def]; exact hasDerivAt_cubic_aux (bridgeA η₁ T) (bridgeBLit η₁ T) T t

theorem deriv_bridgePolyLit (η₁ T t : ℝ) :
    deriv (bridgePolyLit η₁ T) t =
      3 * bridgeA η₁ T * (t - T) ^ 2 + 2 * bridgeBLit η₁ T * (t - T) :=
  (hasDerivAt_bridgePolyLit η₁ T t).deriv

theorem hasDerivAt_deriv_bridgePolyLit (η₁ T t : ℝ) :
    HasDerivAt (deriv (bridgePolyLit η₁ T))
      (6 * bridgeA η₁ T * (t - T) + 2 * bridgeBLit η₁ T) t := by
  rw [show deriv (bridgePolyLit η₁ T) = fun x ↦
      3 * bridgeA η₁ T * (x - T) ^ 2 + 2 * bridgeBLit η₁ T * (x - T) from
    funext (deriv_bridgePolyLit η₁ T)]
  exact hasDerivAt_quad_aux (bridgeA η₁ T) (bridgeBLit η₁ T) T t

theorem deriv_deriv_bridgePolyLit (η₁ T t : ℝ) :
    deriv (deriv (bridgePolyLit η₁ T)) t = 6 * bridgeA η₁ T * (t - T) + 2 * bridgeBLit η₁ T :=
  (hasDerivAt_deriv_bridgePolyLit η₁ T t).deriv

theorem hasDerivAt_bridgePolyCorr (η₁ T t : ℝ) :
    HasDerivAt (bridgePolyCorr η₁ T)
      (3 * bridgeA η₁ T * (t - T) ^ 2 + 2 * bridgeBCorr η₁ T * (t - T)) t := by
  rw [bridgePolyCorr_def]; exact hasDerivAt_cubic_aux (bridgeA η₁ T) (bridgeBCorr η₁ T) T t

theorem deriv_bridgePolyCorr (η₁ T t : ℝ) :
    deriv (bridgePolyCorr η₁ T) t =
      3 * bridgeA η₁ T * (t - T) ^ 2 + 2 * bridgeBCorr η₁ T * (t - T) :=
  (hasDerivAt_bridgePolyCorr η₁ T t).deriv

theorem hasDerivAt_deriv_bridgePolyCorr (η₁ T t : ℝ) :
    HasDerivAt (deriv (bridgePolyCorr η₁ T))
      (6 * bridgeA η₁ T * (t - T) + 2 * bridgeBCorr η₁ T) t := by
  rw [show deriv (bridgePolyCorr η₁ T) = fun x ↦
      3 * bridgeA η₁ T * (x - T) ^ 2 + 2 * bridgeBCorr η₁ T * (x - T) from
    funext (deriv_bridgePolyCorr η₁ T)]
  exact hasDerivAt_quad_aux (bridgeA η₁ T) (bridgeBCorr η₁ T) T t

theorem deriv_deriv_bridgePolyCorr (η₁ T t : ℝ) :
    deriv (deriv (bridgePolyCorr η₁ T)) t = 6 * bridgeA η₁ T * (t - T) + 2 * bridgeBCorr η₁ T :=
  (hasDerivAt_deriv_bridgePolyCorr η₁ T t).deriv

/-- `C¹` boundary matching of the corrected bridge polynomial at `t = -T` and `t = T`. -/
theorem bridgePolyCorr_match_negT (η₁ T : ℝ) (hT : T ≠ 0) :
    bridgePolyCorr η₁ T (-T) = Real.exp (-η₁ * T) / 4 ∧
      deriv (bridgePolyCorr η₁ T) (-T) = (η₁ / 4) * Real.exp (-η₁ * T) ∧
      bridgePolyCorr η₁ T T = 1 / 2 ∧ deriv (bridgePolyCorr η₁ T) T = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [bridgePolyCorr_apply, bridgeA_apply, bridgeBCorr_apply]; field_simp; ring
  · rw [deriv_bridgePolyCorr]; simp only [bridgeA_apply, bridgeBCorr_apply]; field_simp; ring
  · simp [bridgePolyCorr_apply]
  · rw [deriv_bridgePolyCorr]; ring

/-- The source paper's literal quadratic coefficient `bridgeBLit` causes a derivative
(and value) mismatch at `t = -T`, so `underlinePhiLit` is not differentiable at `-T`. -/
theorem bridgePolyLit_c1_mismatch {η₁ T : ℝ} (hη : η₁ ≠ 0) (hT : 0 < T) :
    deriv (bridgePolyLit η₁ T) (-T) = (5 * η₁ / 4) * Real.exp (-η₁ * T) ∧
      deriv (bridgePolyLit η₁ T) (-T) ≠ (η₁ / 4) * Real.exp (-η₁ * T) ∧
      ¬ DifferentiableAt ℝ (underlinePhiLit η₁ T) (-T) := by
  have hderiv : deriv (bridgePolyLit η₁ T) (-T) = (5 * η₁ / 4) * Real.exp (-η₁ * T) := by
    rw [deriv_bridgePolyLit]; simp only [bridgeA_apply, bridgeBLit_apply]; field_simp; ring
  refine ⟨hderiv, ?_, ?_⟩
  · rw [hderiv]; intro heq
    rcases mul_eq_zero.mp (by linarith : (5 * η₁ / 4 - η₁ / 4) * Real.exp (-η₁ * T) = 0) with
      h1 | h2
    · exact hη (by linarith)
    · exact (Real.exp_pos _).ne' h2
  · intro hdiff
    have heq_left : underlinePhiLit η₁ T =ᶠ[𝓝[<] (-T)] fun t ↦ Real.exp (η₁ * t) / 4 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < -T)
      rw [underlinePhiLit_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    have hexp_lim : Tendsto (fun t ↦ Real.exp (η₁ * t) / 4) (𝓝[<] (-T))
        (𝓝 (Real.exp (-η₁ * T) / 4)) := by
      simpa [mul_neg] using
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (η₁ * t) / 4).continuousAt
          (x := -T)).tendsto.mono_left nhdsWithin_le_nhds
    have h_eq : Real.exp (-η₁ * T) / 4 = underlinePhiLit η₁ T (-T) :=
      tendsto_nhds_unique hexp_lim (hdiff.continuousAt.continuousWithinAt.tendsto.congr' heq_left)
    have h_lit : underlinePhiLit η₁ T (-T) =
        Real.exp (-η₁ * T) / 4 - η₁ * T * Real.exp (-η₁ * T) := by
      rw [underlinePhiLit_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr le_rfl),
        ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : -T ≤ T) h]
      simp only [bridgePolyLit_apply, bridgeA_apply, bridgeBLit_apply]; field_simp; ring
    rw [h_lit] at h_eq
    rcases mul_eq_zero.mp (by linarith : η₁ * T * Real.exp (-η₁ * T) = 0) with h1 | h2
    · exact hη ((mul_eq_zero.mp h1).resolve_right hT.ne')
    · exact (Real.exp_pos _).ne' h2

private theorem pw_lt {α : Type*} {t T : ℝ} {a b c : α} (ht : t < -T) :
    (if t < -T then a else if t ≤ T then b else c) = a := ite_eq_left_iff.mpr fun h ↦ absurd ht h

private theorem pw_icc {α : Type*} {t T : ℝ} {a b c : α} (h1 : -T ≤ t) (h2 : t ≤ T) :
    (if t < -T then a else if t ≤ T then b else c) = b := by
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr h1),
    ite_eq_left_iff.mpr fun h ↦ absurd h2 h]

private theorem pw_gt {α : Type*} {t T : ℝ} {a b c : α} (h1 : -T ≤ t) (h2 : T < t) :
    (if t < -T then a else if t ≤ T then b else c) = c := by
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr h1),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h2)]

private noncomputable def underlinePhiCorrD (P : Params) (η₁ T t : ℝ) : ℝ :=
  P.Uₑ * (if t < -T then (η₁ / 4) * Real.exp (η₁ * t)
    else if t ≤ T then 3 * bridgeA η₁ T * (t - T) ^ 2 + 2 * bridgeBCorr η₁ T * (t - T) else 0)

private theorem underlinePhiCorr_of_lt {P : Params} {η₁ T t : ℝ} (ht : t < -T) :
    underlinePhiCorr P η₁ T t = P.Uₑ * (Real.exp (η₁ * t) / 4) := by
  rw [underlinePhiCorr_apply, pw_lt ht]

private theorem underlinePhiCorr_of_Icc {P : Params} {η₁ T t : ℝ} (h1 : -T ≤ t) (h2 : t ≤ T) :
    underlinePhiCorr P η₁ T t = P.Uₑ * bridgePolyCorr η₁ T t := by
  rw [underlinePhiCorr_apply, pw_icc h1 h2]

private theorem underlinePhiCorr_of_gt {P : Params} {η₁ T t : ℝ} (h1 : -T ≤ t) (h2 : T < t) :
    underlinePhiCorr P η₁ T t = P.Uₑ * (1 / 2) := by
  rw [underlinePhiCorr_apply, pw_gt h1 h2]

private theorem underlinePhiCorrD_of_lt {P : Params} {η₁ T t : ℝ} (ht : t < -T) :
    underlinePhiCorrD P η₁ T t = P.Uₑ * ((η₁ / 4) * Real.exp (η₁ * t)) := by
  rw [underlinePhiCorrD, pw_lt ht]

private theorem underlinePhiCorrD_of_Icc {P : Params} {η₁ T t : ℝ} (h1 : -T ≤ t) (h2 : t ≤ T) :
    underlinePhiCorrD P η₁ T t =
      P.Uₑ * (3 * bridgeA η₁ T * (t - T) ^ 2 + 2 * bridgeBCorr η₁ T * (t - T)) := by
  rw [underlinePhiCorrD, pw_icc h1 h2]

private theorem underlinePhiCorrD_of_gt {P : Params} {η₁ T t : ℝ} (h1 : -T ≤ t) (h2 : T < t) :
    underlinePhiCorrD P η₁ T t = 0 := by rw [underlinePhiCorrD, pw_gt h1 h2, mul_zero]

private theorem underlinePhiCorrDD_of_lt {P : Params} {η₁ T t : ℝ} (ht : t < -T) :
    underlinePhiCorrDD P η₁ T t = P.Uₑ * (η₁ ^ 2 * Real.exp (η₁ * t) / 4) := by
  rw [underlinePhiCorrDD_apply, pw_lt ht]

private theorem underlinePhiCorrDD_of_Icc {P : Params} {η₁ T t : ℝ} (h1 : -T ≤ t) (h2 : t ≤ T) :
    underlinePhiCorrDD P η₁ T t =
      P.Uₑ * (6 * bridgeA η₁ T * (t - T) + 2 * bridgeBCorr η₁ T) := by
  rw [underlinePhiCorrDD_apply, pw_icc h1 h2]

private theorem underlinePhiCorrDD_of_gt {P : Params} {η₁ T t : ℝ} (h1 : -T ≤ t) (h2 : T < t) :
    underlinePhiCorrDD P η₁ T t = 0 := by rw [underlinePhiCorrDD_apply, pw_gt h1 h2, mul_zero]

private theorem hasDerivAt_of_left_right {f g₁ g₂ : ℝ → ℝ} {t₀ d : ℝ}
    (h_left : f =ᶠ[𝓝[<] t₀] g₁) (h_val1 : f t₀ = g₁ t₀) (hg₁ : HasDerivAt g₁ d t₀)
    (h_right : f =ᶠ[𝓝[>] t₀] g₂) (h_val2 : f t₀ = g₂ t₀) (hg₂ : HasDerivAt g₂ d t₀) :
    HasDerivAt f d t₀ := by
  rw [hasDerivAt_iff_tendsto_slope,
    show ({t₀}ᶜ : Set ℝ) = Iio t₀ ∪ Ioi t₀ from by ext x; exact ne_iff_lt_or_gt,
    nhdsWithin_union]
  refine Tendsto.sup
    (((hasDerivAt_iff_tendsto_slope.mp hg₁).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)).congr' (by
      filter_upwards [h_left] with x hx; simp [slope, hx, h_val1]))
    (((hasDerivAt_iff_tendsto_slope.mp hg₂).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)).congr' (by
      filter_upwards [h_right] with x hx; simp [slope, hx, h_val2]))

private theorem hasDerivAt_exp_quarter (η₁ t : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (η₁ * x) / 4) ((η₁ / 4) * Real.exp (η₁ * t)) t := by
  have h1 : HasDerivAt (fun x ↦ η₁ * x) η₁ t := by simpa using (hasDerivAt_id t).const_mul η₁
  convert h1.exp.div_const 4 using 1; ring

private theorem hasDerivAt_underlinePhiCorr (P : Params) (η₁ : ℝ) {T : ℝ} (hT : 0 < T)
    (t : ℝ) : HasDerivAt (underlinePhiCorr P η₁ T) (underlinePhiCorrD P η₁ T t) t := by
  have hm := bridgePolyCorr_match_negT η₁ T hT.ne'
  rcases lt_trichotomy t (-T) with ht_lt | rfl | ht_gt
  · rw [underlinePhiCorrD_of_lt ht_lt]
    exact ((hasDerivAt_exp_quarter η₁ t).const_mul P.Uₑ).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds ht_lt] with x hx; exact underlinePhiCorr_of_lt hx
  · have hv2 := underlinePhiCorr_of_Icc (P := P) (η₁ := η₁) (T := T) le_rfl (by linarith)
    have hv1 : underlinePhiCorr P η₁ T (-T) = P.Uₑ * (Real.exp (η₁ * (-T)) / 4) := by
      rw [hv2, hm.1]; ring_nf
    have hdeq := hm.2.1; rw [deriv_bridgePolyCorr] at hdeq
    have hmatch : P.Uₑ * (3 * bridgeA η₁ T * (-T - T) ^ 2 + 2 * bridgeBCorr η₁ T * (-T - T)) =
        P.Uₑ * ((η₁ / 4) * Real.exp (η₁ * (-T))) := by rw [hdeq]; ring_nf
    rw [underlinePhiCorrD_of_Icc le_rfl (by linarith), hmatch]
    refine hasDerivAt_of_left_right ?_ hv1 ((hasDerivAt_exp_quarter η₁ (-T)).const_mul P.Uₑ)
      ?_ hv2 (hmatch ▸ (hasDerivAt_bridgePolyCorr η₁ T (-T)).const_mul P.Uₑ)
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < -T); exact underlinePhiCorr_of_lt hx
    · filter_upwards [inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : -T < T)))] with x hx
      exact underlinePhiCorr_of_Icc hx.1.le hx.2.le
  · rcases lt_trichotomy t T with ht_ltT | ht_eq | ht_gtT
    · rw [underlinePhiCorrD_of_Icc ht_gt.le ht_ltT.le]
      exact ((hasDerivAt_bridgePolyCorr η₁ T t).const_mul P.Uₑ).congr_of_eventuallyEq <| by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht_gt, ht_ltT⟩] with x hx
        exact underlinePhiCorr_of_Icc hx.1.le hx.2.le
    · subst t
      have hv1 := underlinePhiCorr_of_Icc (P := P) (η₁ := η₁) (T := T) (by linarith) le_rfl
      have hv2 : underlinePhiCorr P η₁ T T = P.Uₑ * (1 / 2) := by rw [hv1, hm.2.2.1]
      have hzero : P.Uₑ * (3 * bridgeA η₁ T * (T - T) ^ 2 + 2 * bridgeBCorr η₁ T * (T - T)) =
          0 := by ring
      rw [underlinePhiCorrD_of_Icc (by linarith) le_rfl, hzero]
      refine hasDerivAt_of_left_right ?_ hv1
        (hzero ▸ (hasDerivAt_bridgePolyCorr η₁ T T).const_mul P.Uₑ)
        ?_ hv2 (hasDerivAt_const T (P.Uₑ * (1 / 2)))
      · filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -T < T)))
          self_mem_nhdsWithin] with x hx
        exact underlinePhiCorr_of_Icc hx.1.le hx.2.le
      · filter_upwards [self_mem_nhdsWithin] with x (hx : T < x)
        exact underlinePhiCorr_of_gt (by linarith) hx
    · rw [underlinePhiCorrD_of_gt (by linarith) ht_gtT]
      exact (hasDerivAt_const t (P.Uₑ * (1 / 2))).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds ht_gtT] with x (hx : T < x)
        exact underlinePhiCorr_of_gt (by linarith) hx

private theorem continuous_underlinePhiCorrD (P : Params) (η₁ : ℝ) {T : ℝ} (hT : 0 < T) :
    Continuous (underlinePhiCorrD P η₁ T) := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := T)]
  have hm := bridgePolyCorr_match_negT η₁ T hT.ne'
  have h1 : ContinuousOn (underlinePhiCorrD P η₁ T) (Iic (-T)) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      P.Uₑ * ((η₁ / 4) * Real.exp (η₁ * t))).continuousOn.congr fun t ht ↦ by
      rcases lt_or_eq_of_le ht with hlt | rfl
      · exact underlinePhiCorrD_of_lt hlt
      · have hde := hm.2.1; rw [deriv_bridgePolyCorr] at hde
        rw [underlinePhiCorrD_of_Icc le_rfl (by linarith), hde]; ring_nf
  have h2 : ContinuousOn (underlinePhiCorrD P η₁ T) (Icc (-T) T) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      P.Uₑ * (3 * bridgeA η₁ T * (t - T) ^ 2 + 2 * bridgeBCorr η₁ T * (t - T))).continuousOn.congr
      fun _ ht ↦ underlinePhiCorrD_of_Icc ht.1 ht.2
  have h3 : ContinuousOn (underlinePhiCorrD P η₁ T) (Ici T) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun _ ht ↦ by
      rcases lt_or_eq_of_le ht with hgt | rfl
      · exact underlinePhiCorrD_of_gt (by linarith) hgt
      · rw [underlinePhiCorrD_of_Icc (by linarith) le_rfl]; ring
  refine ContinuousOn.union_of_isClosed ?_ h3 isClosed_Iic isClosed_Ici
  rw [← Set.Iic_union_Icc_eq_Iic (by linarith : -T ≤ T)]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc

theorem contDiff_one_underlinePhiCorr (P : Params) (η₁ : ℝ) {T : ℝ} (hT : 0 < T) :
    ContDiff ℝ 1 (underlinePhiCorr P η₁ T) := by
  rw [contDiff_one_iff_deriv]
  have hd := hasDerivAt_underlinePhiCorr P η₁ hT
  refine ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
  rw [show deriv (underlinePhiCorr P η₁ T) = underlinePhiCorrD P η₁ T from
    funext fun t ↦ (hd t).deriv]
  exact continuous_underlinePhiCorrD P η₁ hT

theorem deriv_underlinePhiCorr_apply (P : Params) (η₁ : ℝ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    deriv (underlinePhiCorr P η₁ T) t =
      P.Uₑ * (if t < -T then (η₁ / 4) * Real.exp (η₁ * t)
        else if t ≤ T then 3 * bridgeA η₁ T * (t - T) ^ 2 + 2 * bridgeBCorr η₁ T * (t - T)
        else 0) :=
  (hasDerivAt_underlinePhiCorr P η₁ hT t).deriv

private theorem hasDerivAt_deriv_underlinePhiCorr_ne (P : Params) (η₁ : ℝ) {T : ℝ}
    (hT : 0 < T) {t : ℝ} (ht1 : t ≠ -T) (ht2 : t ≠ T) :
    HasDerivAt (deriv (underlinePhiCorr P η₁ T)) (underlinePhiCorrDD P η₁ T t) t := by
  rw [show deriv (underlinePhiCorr P η₁ T) = underlinePhiCorrD P η₁ T from
    funext fun x ↦ (hasDerivAt_underlinePhiCorr P η₁ hT x).deriv]
  rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
  · have h1 : HasDerivAt (fun x ↦ η₁ * x) η₁ t := by simpa using (hasDerivAt_id t).const_mul η₁
    rw [underlinePhiCorrDD_of_lt hlt1]
    exact (by convert (h1.exp.const_mul (η₁ / 4)).const_mul P.Uₑ using 1; ring :
        HasDerivAt (fun x ↦ P.Uₑ * ((η₁ / 4) * Real.exp (η₁ * x))) _ t).congr_of_eventuallyEq <|
      by filter_upwards [Iio_mem_nhds hlt1] with x hx; exact underlinePhiCorrD_of_lt hx
  · rcases lt_or_gt_of_ne ht2 with hlt2 | hgt2
    · rw [underlinePhiCorrDD_of_Icc hgt1.le hlt2.le]
      exact ((hasDerivAt_quad_aux (bridgeA η₁ T) (bridgeBCorr η₁ T) T t).const_mul
        P.Uₑ).congr_of_eventuallyEq <| by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩] with x hx
          exact underlinePhiCorrD_of_Icc hx.1.le hx.2.le
    · rw [underlinePhiCorrDD_of_gt (by linarith) hgt2]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds hgt2] with x (hx : T < x)
        exact underlinePhiCorrD_of_gt (by linarith) hx

private theorem hasWeakSecondDeriv_of_two_breaks {φ φ'' g₁ g₂ g₃ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hc1 : ContDiff ℝ 1 φ) (hb0 : ∃ C₀ : ℝ, ∀ t : ℝ, |φ t| ≤ C₀)
    (hb1 : ∃ C₁ : ℝ, ∀ t : ℝ, |deriv φ t| ≤ C₁)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hg₃ : Continuous g₃)
    (heq₁ : ∀ t : ℝ, t < t₁ → φ'' t = g₁ t) (heq₂ : ∀ t : ℝ, t₁ < t → t < t₂ → φ'' t = g₂ t)
    (heq₃ : ∀ t : ℝ, t₂ < t → φ'' t = g₃ t)
    (h_bdd : ∃ M : ℝ, ∀ t : ℝ, t ≠ t₁ → t ≠ t₂ → |φ'' t| ≤ M)
    (h_deriv_ne : ∀ t : ℝ, t ≠ t₁ → t ≠ t₂ → HasDerivAt (deriv φ) (φ'' t) t) :
    HasWeakSecondDeriv φ φ'' := by
  rcases h_bdd with ⟨M, hM⟩
  have hM_ae : ∀ᵐ t ∂volume, |φ'' t| ≤ M := by
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ t₁ by rw [ae_iff]; simp,
      show ∀ᵐ t ∂volume, t ≠ t₂ by rw [ae_iff]; simp] with t ht1 ht2 using hM t ht1 ht2
  let Good : ℝ → ℝ → Prop := fun u v ↦
    IntervalIntegrable φ'' volume u v ∧ deriv φ v - deriv φ u = ∫ t in u..v, φ'' t
  have hGood_trans : ∀ {u c v : ℝ}, Good u c → Good c v → Good u v := fun h1 h2 ↦
    ⟨h1.1.trans h2.1, by
      rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, ← h1.2, ← h2.2]; ring⟩
  have hGood_clean : ∀ u v : ℝ, u ≤ v → (∀ t ∈ Ioo u v, t ≠ t₁ ∧ t ≠ t₂) → Good u v :=
    fun u v huv hne ↦ by
    have hint : IntervalIntegrable φ'' volume u v := by
      rcases eq_or_lt_of_le huv with rfl | _
      · exact IntervalIntegrable.refl
      · by_cases hv1 : v ≤ t₁
        · exact (hg₁.intervalIntegrable u v).congr_uIoo fun t ht ↦
            (heq₁ t (lt_of_lt_of_le (uIoo_of_le huv ▸ ht).2 hv1)).symm
        · by_cases hu2 : t₂ ≤ u
          · exact (hg₃.intervalIntegrable u v).congr_uIoo fun t ht ↦
              (heq₃ t (lt_of_le_of_lt hu2 (uIoo_of_le huv ▸ ht).1)).symm
          · have hu1 : t₁ ≤ u := by by_contra h; exact (hne t₁ ⟨not_le.mp h, not_le.mp hv1⟩).1 rfl
            have hv2 : v ≤ t₂ := by by_contra h; exact (hne t₂ ⟨not_le.mp hu2, not_le.mp h⟩).2 rfl
            exact (hg₂.intervalIntegrable u v).congr_uIoo fun t ht ↦
              (heq₂ t (lt_of_le_of_lt hu1 (uIoo_of_le huv ▸ ht).1)
                (lt_of_lt_of_le (uIoo_of_le huv ▸ ht).2 hv2)).symm
    exact ⟨hint, (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hc1.continuous_deriv le_rfl).continuousOn
      (fun t h ↦ h_deriv_ne t (hne t h).1 (hne t h).2) hint).symm⟩
  have hGood_one : ∀ u v : ℝ, u ≤ v → (∀ t ∈ Ioo u v, t ≠ t₂) → Good u v := fun u v huv hne2 ↦ by
    by_cases h1 : t₁ ∈ Ioo u v
    · exact hGood_trans
        (hGood_clean u t₁ h1.1.le fun t h ↦ ⟨by linarith [h.2], hne2 t ⟨h.1, h.2.trans h1.2⟩⟩)
        (hGood_clean t₁ v h1.2.le fun t h ↦ ⟨by linarith [h.1], hne2 t ⟨h1.1.trans h.1, h.2⟩⟩)
    · exact hGood_clean u v huv fun t h ↦ ⟨fun he ↦ h1 (he ▸ h), hne2 t h⟩
  have hGood_all : ∀ a b : ℝ, a ≤ b → Good a b := fun a b hab ↦ by
    by_cases h2 : t₂ ∈ Ioo a b
    · exact hGood_trans (hGood_one a t₂ h2.1.le fun t h ↦ by linarith [h.2])
        (hGood_one t₂ b h2.2.le fun t h ↦ by linarith [h.1])
    · exact hGood_one a b hab fun t h he ↦ h2 (he ▸ h)
  exact ⟨hc1, hb0, hb1, fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (hGood_all (x - 1) (x + 1) (by linarith)).1.1.mono_set Ioo_subset_Ioc_self⟩,
    ⟨M, hM_ae⟩, fun a b hab ↦ (hGood_all a b hab).2⟩

private theorem pw_scale_bound {P : Params} {f g₁ g₂ : ℝ → ℝ} {T A c₃ : ℝ}
    (heq : ∀ t : ℝ, f t = P.Uₑ * (if t < -T then g₁ t else if t ≤ T then g₂ t else c₃))
    (hg₁ : ∀ t : ℝ, t < -T → |g₁ t| ≤ A) (hg₂ : Continuous g₂) (hc₃ : |c₃| ≤ A) :
    ∃ C : ℝ, ∀ t : ℝ, |f t| ≤ C := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hg₂.continuousOn with ⟨Cm, hCm⟩
  refine ⟨max (P.Uₑ * A) (P.Uₑ * Cm), fun t ↦ ?_⟩
  rw [heq t, abs_mul, abs_of_pos P.Uₑ_pos]
  by_cases ht1 : t < -T
  · rw [pw_lt ht1]
    exact (mul_le_mul_of_nonneg_left (hg₁ t ht1) P.Uₑ_pos.le).trans (le_max_left _ _)
  · by_cases ht2 : t ≤ T
    · rw [pw_icc (not_lt.mp ht1) ht2]
      exact (mul_le_mul_of_nonneg_left (hCm t ⟨not_lt.mp ht1, ht2⟩) P.Uₑ_pos.le).trans
        (le_max_right _ _)
    · rw [pw_gt (not_lt.mp ht1) (not_le.mp ht2)]
      exact (mul_le_mul_of_nonneg_left hc₃ P.Uₑ_pos.le).trans (le_max_left _ _)

/-- `underlinePhiCorr P η₁ T` has weak second derivative `underlinePhiCorrDD P η₁ T`
whenever `0 ≤ η₁` and `0 < T`. -/
theorem underlinePhiCorr_hasWeakSecondDeriv (P : Params) {η₁ T : ℝ} (hη : 0 ≤ η₁)
    (hT : 0 < T) :
    HasWeakSecondDeriv (underlinePhiCorr P η₁ T) (underlinePhiCorrDD P η₁ T) := by
  have hexp : ∀ {t : ℝ}, t < -T → Real.exp (η₁ * t) ≤ 1 := fun ht ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hη (by linarith))
  have hb0 := pw_scale_bound (P := P) (f := underlinePhiCorr P η₁ T)
    (underlinePhiCorr_apply P η₁ T) (A := 1 / 2)
    (fun t ht ↦ by rw [abs_of_pos (by positivity)]; linarith [hexp ht])
    (by rw [bridgePolyCorr_def]; fun_prop) (by norm_num)
  have hb1 := pw_scale_bound (P := P) (f := deriv (underlinePhiCorr P η₁ T))
    (deriv_underlinePhiCorr_apply P η₁ hT) (A := η₁ / 4)
    (fun t ht ↦ by
      rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (by linarith) (hexp ht))
    (by fun_prop) (by rw [abs_zero]; linarith)
  rcases pw_scale_bound (P := P) (f := underlinePhiCorrDD P η₁ T)
      (underlinePhiCorrDD_apply P η₁ T) (A := η₁ ^ 2 / 4)
      (fun t ht ↦ by
        rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg η₁, hexp ht])
      (by fun_prop) (by rw [abs_zero]; positivity) with ⟨M, hM⟩
  exact hasWeakSecondDeriv_of_two_breaks (contDiff_one_underlinePhiCorr P η₁ hT) hb0 hb1
    (by fun_prop) (by fun_prop) continuous_const
    (fun _ ht ↦ underlinePhiCorrDD_of_lt ht) (fun _ h1 h2 ↦ underlinePhiCorrDD_of_Icc h1.le h2.le)
    (fun _ ht ↦ underlinePhiCorrDD_of_gt (by linarith) ht)
    ⟨M, fun t _ _ ↦ hM t⟩ (fun _ ht1 ht2 ↦ hasDerivAt_deriv_underlinePhiCorr_ne P η₁ hT ht1 ht2)

/-! ## Section 3: Bridge Claim (`bridge2`) and Monotonicity -/

private theorem exp_neg_mul_le_one {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)

private theorem exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add]; simp

private theorem mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x] : x ≤ Real.exp x)
    (Real.exp_pos (-x)).le
  rwa [exp_mul_exp_neg] at h

private theorem add_one_mul_exp_neg_lt_one {x : ℝ} (hx : 0 < x) :
    (x + 1) * Real.exp (-x) < 1 := by
  have h := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hx.ne') (Real.exp_pos (-x))
  rwa [exp_mul_exp_neg] at h

theorem bridgeA_neg {η₁ T : ℝ} (hη : 0 < η₁) (hT : 0 < T) : bridgeA η₁ T < 0 := by
  rw [bridgeA_apply]
  have h1 := add_one_mul_exp_neg_lt_one (mul_pos hη hT)
  have : η₁ * T * Real.exp (-η₁ * T) + Real.exp (-η₁ * T) =
      (η₁ * T + 1) * Real.exp (-(η₁ * T)) := by ring_nf
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem bridgeBCorr_neg {η₁ T : ℝ} (hη : 0 < η₁) (hT : 0 < T) : bridgeBCorr η₁ T < 0 := by
  rw [bridgeBCorr_apply]
  have hx := mul_pos hη hT
  have h1 := add_one_mul_exp_neg_lt_one hx
  have h2 : Real.exp (-(η₁ * T)) ≤ 1 := exp_neg_mul_le_one hx.le
  have : η₁ * T * Real.exp (-η₁ * T) + 6 * (Real.exp (-η₁ * T) / 4 - 1 / 2) =
      (η₁ * T + 1) * Real.exp (-(η₁ * T)) + Real.exp (-(η₁ * T)) / 2 - 3 := by ring_nf
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

private theorem abs_bridgeA_le {η₁ T : ℝ} (hη : 0 < η₁) (hT : 0 < T) :
    |bridgeA η₁ T| ≤ 1 / (8 * T ^ 3) := by
  rw [bridgeA_apply, abs_div, abs_of_pos (by positivity : 0 < 16 * T ^ 3),
    show (1 : ℝ) / (8 * T ^ 3) = 2 / (16 * T ^ 3) by ring]
  have hsum := add_one_mul_exp_neg_lt_one (mul_pos hη hT)
  rw [add_mul, one_mul, ← neg_mul] at hsum
  have hp1 : 0 ≤ η₁ * T * Real.exp (-η₁ * T) := by positivity
  have hp2 : 0 ≤ Real.exp (-η₁ * T) := (Real.exp_pos _).le
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

private theorem abs_bridgeBLit_le {η₁ T : ℝ} (hη : 0 < η₁) (hT : 0 < T) :
    |bridgeBLit η₁ T| ≤ 1 / (2 * T ^ 2) := by
  rw [bridgeBLit_apply, abs_div, abs_of_pos (by positivity : 0 < 8 * T ^ 2),
    show (1 : ℝ) / (2 * T ^ 2) = 4 / (8 * T ^ 2) by ring,
    show -η₁ * T * Real.exp (-η₁ * T) = -(η₁ * T * Real.exp (-η₁ * T)) by ring]
  have h1 : η₁ * T * Real.exp (-η₁ * T) ≤ 1 := by
    simpa [neg_mul] using mul_exp_neg_le_one (η₁ * T)
  have h2 : Real.exp (-η₁ * T) ≤ 1 := by
    simpa [neg_mul] using exp_neg_mul_le_one (mul_pos hη hT).le
  have hp1 : 0 ≤ η₁ * T * Real.exp (-η₁ * T) := by positivity
  have hp2 : 0 ≤ Real.exp (-η₁ * T) := (Real.exp_pos _).le
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

private theorem abs_bridgeBCorr_le {η₁ T : ℝ} (hη : 0 < η₁) (hT : 0 < T) :
    |bridgeBCorr η₁ T| ≤ 3 / (8 * T ^ 2) := by
  rw [bridgeBCorr_apply, abs_div, abs_of_pos (by positivity : 0 < 8 * T ^ 2)]
  have hx := mul_pos hη hT
  have h1 := add_one_mul_exp_neg_lt_one hx; rw [add_mul, one_mul, ← neg_mul] at h1
  have h2 : Real.exp (-η₁ * T) ≤ 1 := by simpa [neg_mul] using exp_neg_mul_le_one hx.le
  have hp1 : 0 ≤ η₁ * T * Real.exp (-η₁ * T) := by positivity
  have hp2 : 0 ≤ Real.exp (-η₁ * T) := (Real.exp_pos _).le
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

private theorem cubic_deriv_abs_le {a b T t : ℝ} (ht : t ∈ Icc (-T) T) :
    |3 * a * (t - T) ^ 2 + 2 * b * (t - T)| ≤ 12 * |a| * T ^ 2 + 4 * |b| * T ∧
      |6 * a * (t - T) + 2 * b| ≤ 12 * |a| * T + 2 * |b| := by
  have hT0 : 0 ≤ T := by linarith [ht.1, ht.2]
  have hd : |t - T| ≤ 2 * T := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd2 : |t - T| ^ 2 ≤ 4 * T ^ 2 := by nlinarith [abs_nonneg (t - T)]
  refine ⟨(abs_add_le _ _).trans ?_, (abs_add_le _ _).trans ?_⟩
  · rw [abs_mul, abs_mul, abs_pow, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg a, abs_nonneg b]
  · rw [abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg a]

private theorem bridgePoly_deriv_bound_aux {f : ℝ → ℝ} {a b C T t : ℝ} (hT : 1 ≤ T)
    (ht : t ∈ Icc (-T) T) (hd1 : deriv f t = 3 * a * (t - T) ^ 2 + 2 * b * (t - T))
    (hd2 : deriv (deriv f) t = 6 * a * (t - T) + 2 * b)
    (ha : |a| ≤ 1 / (8 * T ^ 3)) (hb : |b| ≤ C / T ^ 2) (hC : 0 ≤ C) :
    max |deriv f t| |deriv (deriv f) t| ≤ (3 / 2 + 4 * C) / T := by
  have hTpos : 0 < T := by linarith
  have hc := cubic_deriv_abs_le (a := a) (b := b) ht
  rw [hd1, hd2]
  refine max_le ?_ ?_
  · calc |3 * a * (t - T) ^ 2 + 2 * b * (t - T)| ≤ 12 * |a| * T ^ 2 + 4 * |b| * T := hc.1
      _ ≤ 12 * (1 / (8 * T ^ 3)) * T ^ 2 + 4 * (C / T ^ 2) * T := by gcongr
      _ = (3 / 2 + 4 * C) / T := by field_simp; ring
  · have hTsq : (3 / 2 + 2 * C) / T ^ 2 ≤ (3 / 2 + 4 * C) / T := by
      have hTle : T ≤ T ^ 2 := le_self_pow₀ hT (by norm_num)
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
    calc |6 * a * (t - T) + 2 * b| ≤ 12 * |a| * T + 2 * |b| := hc.2
      _ ≤ 12 * (1 / (8 * T ^ 3)) * T + 2 * (C / T ^ 2) := by gcongr
      _ = (3 / 2 + 2 * C) / T ^ 2 := by field_simp; ring
      _ ≤ (3 / 2 + 4 * C) / T := hTsq

private theorem bridgePolyLit_deriv_bound {η₁ T t : ℝ} (hη : 0 < η₁) (hT : 1 ≤ T)
    (ht : t ∈ Icc (-T) T) :
    max |deriv (bridgePolyLit η₁ T) t| |deriv (deriv (bridgePolyLit η₁ T)) t| ≤ 7 / (2 * T) := by
  have hTpos : 0 < T := by linarith
  exact (bridgePoly_deriv_bound_aux (C := 1 / 2) hT ht (deriv_bridgePolyLit η₁ T t)
    (deriv_deriv_bridgePolyLit η₁ T t) (abs_bridgeA_le hη hTpos)
    ((abs_bridgeBLit_le hη hTpos).trans_eq (by ring)) (by norm_num)).trans_eq (by ring)

private theorem bridgePolyCorr_deriv_bound {η₁ T t : ℝ} (hη : 0 < η₁) (hT : 1 ≤ T)
    (ht : t ∈ Icc (-T) T) :
    max |deriv (bridgePolyCorr η₁ T) t| |deriv (deriv (bridgePolyCorr η₁ T)) t| ≤ 3 / T := by
  have hTpos : 0 < T := by linarith
  exact (bridgePoly_deriv_bound_aux (C := 3 / 8) hT ht (deriv_bridgePolyCorr η₁ T t)
    (deriv_deriv_bridgePolyCorr η₁ T t) (abs_bridgeA_le hη hTpos)
    ((abs_bridgeBCorr_le hη hTpos).trans_eq (by ring)) (by norm_num)).trans_eq (by ring)

private theorem uniform_decay_of_div {F : ℝ → ℝ → ℝ} {C : ℝ}
    (hb : ∀ T : ℝ, 1 ≤ T → ∀ t ∈ Icc (-T) T, 0 ≤ F T t ∧ F T t ≤ C / T) :
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t ∈ Icc (-T) T, F T t < ε) ∧
      Tendsto (fun T : ℝ ↦ sSup (F T '' Icc (-T) T)) atTop (𝓝 0) := by
  refine ⟨fun ε hε ↦ ⟨max 1 ((C + 1) / ε), by positivity, fun T hT t ht ↦ ?_⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_id) ?_ ?_⟩
  · have hTpos : 0 < T := by linarith [le_max_left (1 : ℝ) ((C + 1) / ε)]
    have hle : C + 1 ≤ T * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hT)
    exact (hb T ((le_max_left _ _).trans hT) t ht).2.trans_lt
      ((div_lt_iff₀ hTpos).mpr (by linarith))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    apply Real.sSup_nonneg; rintro _ ⟨t, ht, rfl⟩; exact (hb T hT t ht).1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    refine csSup_le ⟨_, 0, ⟨by linarith, by linarith⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩; exact (hb T hT t ht).2

/-- Bridge Claim: for `η₁ > 0`, both `bridgePolyLit η₁` and
`bridgePolyCorr η₁` satisfy uniform `C²` decay on `[-T, T]` as `T → ∞`. -/
theorem bridge_claim_pos_eta {η₁ : ℝ} (hη : 0 < η₁) :
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t ∈ Icc (-T) T,
      max |deriv (bridgePolyLit η₁ T) t| |deriv (deriv (bridgePolyLit η₁ T)) t| < ε) ∧
    Tendsto (fun T : ℝ ↦
      sSup ((fun t ↦ max |deriv (bridgePolyLit η₁ T) t|
        |deriv (deriv (bridgePolyLit η₁ T)) t|) '' Icc (-T) T)) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ t ∈ Icc (-T) T,
      max |deriv (bridgePolyCorr η₁ T) t| |deriv (deriv (bridgePolyCorr η₁ T)) t| < ε) ∧
    Tendsto (fun T : ℝ ↦
      sSup ((fun t ↦ max |deriv (bridgePolyCorr η₁ T) t|
        |deriv (deriv (bridgePolyCorr η₁ T)) t|) '' Icc (-T) T)) atTop (𝓝 0) := by
  have hlit := uniform_decay_of_div (C := 7 / 2) fun T hT t ht ↦
    ⟨le_max_of_le_left (abs_nonneg _), (bridgePolyLit_deriv_bound hη hT ht).trans_eq (by ring)⟩
  have hcorr := uniform_decay_of_div (C := 3) fun T hT t ht ↦
    ⟨le_max_of_le_left (abs_nonneg _), bridgePolyCorr_deriv_bound hη hT ht⟩
  exact ⟨hlit.1, hlit.2, hcorr.1, hcorr.2⟩

private theorem cubic_sSup_ge_negT {f : ℝ → ℝ} {a b T : ℝ} (hT : 1 ≤ T)
    (hd1 : ∀ t, deriv f t = 3 * a * (t - T) ^ 2 + 2 * b * (t - T))
    (hd2 : ∀ t, deriv (deriv f) t = 6 * a * (t - T) + 2 * b) :
    |deriv f (-T)| ≤ sSup ((fun t ↦ max |deriv f t| |deriv (deriv f) t|) '' Icc (-T) T) := by
  have hT0 : 0 ≤ T := by linarith
  have hbdd : BddAbove ((fun t ↦ max |deriv f t| |deriv (deriv f) t|) '' Icc (-T) T) := by
    refine ⟨12 * |a| * T ^ 2 + 4 * |b| * T + 12 * |a| * T + 2 * |b|, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hc := cubic_deriv_abs_le (a := a) (b := b) ht
    have h1 : 0 ≤ 12 * |a| * T ^ 2 + 4 * |b| * T := by positivity
    have h2 : 0 ≤ 12 * |a| * T + 2 * |b| := by positivity
    dsimp only; rw [hd1 t, hd2 t]; exact max_le (by linarith [hc.1]) (by linarith [hc.2])
  exact (le_max_left _ _).trans (le_csSup hbdd ⟨-T, ⟨le_rfl, by linarith⟩, rfl⟩)

/-- For `η₁ < 0`, the bridge derivatives diverge exponentially at `-T`, so the Bridge Claim
fails for both `bridgePolyLit` and `bridgePolyCorr`. -/
theorem bridge_claim_neg_eta_diverges {η₁ : ℝ} (hη : η₁ < 0) :
    Tendsto (fun T : ℝ ↦ |deriv (bridgePolyLit η₁ T) (-T)|) atTop atTop ∧
    Tendsto (fun T : ℝ ↦ |deriv (bridgePolyCorr η₁ T) (-T)|) atTop atTop ∧
    ¬ Tendsto (fun T : ℝ ↦
      sSup ((fun t ↦ max |deriv (bridgePolyLit η₁ T) t|
        |deriv (deriv (bridgePolyLit η₁ T)) t|) '' Icc (-T) T)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun T : ℝ ↦
      sSup ((fun t ↦ max |deriv (bridgePolyCorr η₁ T) t|
        |deriv (deriv (bridgePolyCorr η₁ T)) t|) '' Icc (-T) T)) atTop (𝓝 0) := by
  have hexp_top : Tendsto (fun T : ℝ ↦ Real.exp (-η₁ * T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (neg_pos.mpr hη))
  have hlit_top : Tendsto (fun T : ℝ ↦ |deriv (bridgePolyLit η₁ T) (-T)|) atTop atTop := by
    refine (hexp_top.const_mul_atTop (by linarith : 0 < 5 * (-η₁) / 4)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT0 : T ≠ 0 := by linarith
    have hval : deriv (bridgePolyLit η₁ T) (-T) = (5 * η₁ / 4) * Real.exp (-η₁ * T) := by
      rw [deriv_bridgePolyLit]; simp only [bridgeA_apply, bridgeBLit_apply]; field_simp; ring
    rw [hval, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_neg (by linarith)]; ring
  have hcorr_top : Tendsto (fun T : ℝ ↦ |deriv (bridgePolyCorr η₁ T) (-T)|) atTop atTop := by
    refine (hexp_top.const_mul_atTop (by linarith : 0 < (-η₁) / 4)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    rw [(bridgePolyCorr_match_negT η₁ T (by linarith)).2.1, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_neg (by linarith)]; ring
  have hnot_top : ∀ g : ℝ → ℝ, Tendsto g atTop atTop → ¬ Tendsto g atTop (𝓝 0) := fun g hg h0 ↦ by
    rcases ((tendsto_atTop.mp hg) 1 |>.and (h0.eventually (Iio_mem_nhds zero_lt_one))).exists with
      ⟨T, hTge, hTlt⟩; linarith
  refine ⟨hlit_top, hcorr_top, hnot_top _ (tendsto_atTop_mono' atTop ?_ hlit_top),
    hnot_top _ (tendsto_atTop_mono' atTop ?_ hcorr_top)⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact cubic_sSup_ge_negT hT (deriv_bridgePolyLit η₁ T) (deriv_deriv_bridgePolyLit η₁ T)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact cubic_sSup_ge_negT hT (deriv_bridgePolyCorr η₁ T) (deriv_deriv_bridgePolyCorr η₁ T)

private theorem bridgePolyCorr_deriv_nonneg {η₁ T t : ℝ} (hη : 0 < η₁) (hT : 0 < T)
    (h1 : -T ≤ t) (h2 : t ≤ T) :
    0 ≤ 3 * bridgeA η₁ T * (t - T) ^ 2 + 2 * bridgeBCorr η₁ T * (t - T) := by
  have hb := bridgeBCorr_neg hη hT
  have hL_negT : 3 * bridgeA η₁ T * (-T - T) + 2 * bridgeBCorr η₁ T < 0 := by
    have hd := (bridgePolyCorr_match_negT η₁ T hT.ne').2.1; rw [deriv_bridgePolyCorr] at hd
    have hpos : 0 < (η₁ / 4) * Real.exp (-η₁ * T) := mul_pos (by linarith) (Real.exp_pos _)
    nlinarith
  have hid : 2 * T * (3 * bridgeA η₁ T * (t - T) + 2 * bridgeBCorr η₁ T) =
      (T - t) * (3 * bridgeA η₁ T * (-T - T) + 2 * bridgeBCorr η₁ T) +
        (t + T) * (2 * bridgeBCorr η₁ T) := by ring
  have h1p : 0 ≤ (T - t) * -(3 * bridgeA η₁ T * (-T - T) + 2 * bridgeBCorr η₁ T) :=
    mul_nonneg (by linarith) (by linarith)
  have h2p : 0 ≤ (t + T) * -(2 * bridgeBCorr η₁ T) := mul_nonneg (by linarith) (by linarith)
  rw [show 3 * bridgeA η₁ T * (t - T) ^ 2 + 2 * bridgeBCorr η₁ T * (t - T) =
    (t - T) * (3 * bridgeA η₁ T * (t - T) + 2 * bridgeBCorr η₁ T) by ring]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)

theorem monotoneOn_bridgePolyCorr {η₁ T : ℝ} (hη : 0 < η₁) (hT : 0 < T) :
    MonotoneOn (bridgePolyCorr η₁ T) (Icc (-T) T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc (-T) T) (by rw [bridgePolyCorr_def]; fun_prop)
  · intro t _; exact (hasDerivAt_bridgePolyCorr η₁ T t).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht; rw [deriv_bridgePolyCorr]
    exact bridgePolyCorr_deriv_nonneg hη hT ht.1.le ht.2.le

theorem monotone_underlinePhiCorr (P : Params) {η₁ T : ℝ} (hη : 0 < η₁) (hT : 0 < T) :
    Monotone (underlinePhiCorr P η₁ T) := by
  refine monotone_of_deriv_nonneg
    ((contDiff_one_underlinePhiCorr P η₁ hT).differentiable one_ne_zero) fun t ↦ ?_
  rw [deriv_underlinePhiCorr_apply P η₁ hT t]
  refine mul_nonneg P.Uₑ_pos.le ?_
  by_cases ht1 : t < -T
  · rw [pw_lt ht1]; positivity [hη, Real.exp_pos (η₁ * t)]
  · by_cases ht2 : t ≤ T
    · rw [pw_icc (not_lt.mp ht1) ht2]
      exact bridgePolyCorr_deriv_nonneg hη hT (not_lt.mp ht1) ht2
    · rw [pw_gt (not_lt.mp ht1) (not_le.mp ht2)]

theorem underlinePhiCorr_bounds (P : Params) {η₁ T : ℝ} (hη : 0 < η₁) (hT : 0 < T) (t : ℝ) :
    0 < underlinePhiCorr P η₁ T t ∧ underlinePhiCorr P η₁ T t ≤ P.Uₑ / 2 := by
  have hmono := monotone_underlinePhiCorr P hη hT
  have hm := bridgePolyCorr_match_negT η₁ T hT.ne'
  refine ⟨?_, ?_⟩
  · by_cases ht : t < -T
    · rw [underlinePhiCorr_of_lt ht]; positivity [P.Uₑ_pos, Real.exp_pos (η₁ * t)]
    · have hpos : 0 < underlinePhiCorr P η₁ T (-T) := by
        rw [underlinePhiCorr_of_Icc le_rfl (by linarith), hm.1]
        positivity [P.Uₑ_pos, Real.exp_pos (-η₁ * T)]
      exact lt_of_lt_of_le hpos (hmono (not_lt.mp ht))
  · by_cases ht : T < t
    · rw [underlinePhiCorr_of_gt (by linarith) ht]; linarith
    · have htop : underlinePhiCorr P η₁ T T = P.Uₑ / 2 := by
        rw [underlinePhiCorr_of_Icc (by linarith) le_rfl, hm.2.2.1]; ring
      exact htop ▸ hmono (not_lt.mp ht)

/-! ## Section 4: Claim 7 Refutations -/

/-- Under `P.p / P.δ ≤ exp 1` and `2 √δ < c`, we have `2 - c² / (p - δ) < 0`. -/
theorem two_sub_c_sq_div_p_sub_δ_neg (P : Params) (hc : 2 * Real.sqrt P.δ < P.c) :
    2 - P.c ^ 2 / (P.p - P.δ) < 0 := by
  have hp_lt : P.p < 3 * P.δ :=
    (div_lt_iff₀ P.hδ).mp
      (lt_of_le_of_lt P.h_ratio_le (lt_trans Real.exp_one_lt_d9 (by norm_num)))
  have hpd_pos : 0 < P.p - P.δ := sub_pos.mpr P.δ_lt_p
  have h4δ : 4 * P.δ < P.c ^ 2 := by
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg P.δ]) hc
    rwa [mul_pow, Real.sq_sqrt P.hδ.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  have hgt : 2 < P.c ^ 2 / (P.p - P.δ) := (lt_div_iff₀ hpd_pos).mpr (by linarith)
  linarith

private theorem continuousOn_waveEval (P : Params) {φ g : ℝ → ℝ} {s : Set ℝ}
    (hc1 : ContDiff ℝ 1 φ) (hg_cont : ContinuousOn g s) :
    ContinuousOn (fun t ↦ nicholsonWaveEval P φ (g t) t) s := by
  have hcont_φ := hc1.continuous
  have hcont_dφ := hc1.continuous_deriv le_rfl
  rw [show (fun t ↦ nicholsonWaveEval P φ (g t) t) = fun t ↦
      g t + (-P.c * deriv φ (t + P.r₁) - P.δ * φ (t + P.r₁) +
        P.p * φ (t + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (t + (P.r₁ - P.r₂)))) from by
    ext t; simp [nicholsonWaveEval_apply]; ring]
  exact hg_cont.add (by fun_prop : Continuous fun t ↦
    -P.c * deriv φ (t + P.r₁) - P.δ * φ (t + P.r₁) +
      P.p * φ (t + (P.r₁ - P.r₂)) * Real.exp (-P.a * φ (t + (P.r₁ - P.r₂)))).continuousOn

/-- If `φ ∈ C¹` has second derivative `g` on `(a, b)` and `nicholsonWaveEval P φ (g t₀) t₀ < 0`
at some `t₀ ∈ (a, b)`, then `φ` cannot be a quasi-lower solution. -/
theorem not_isWaveQuasiLowerSolution_of_eval_neg_at (P : Params) (φ g : ℝ → ℝ) {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hc1 : ContDiff ℝ 1 φ) (hg_cont : ContinuousOn g (Ioo a b))
    (hg_deriv : ∀ t ∈ Ioo a b, HasDerivAt (deriv φ) (g t) t)
    (h_neg : nicholsonWaveEval P φ (g t₀) t₀ < 0) :
    ¬ IsWaveQuasiLowerSolution P φ := by
  let E : ℝ → ℝ := fun t ↦ nicholsonWaveEval P φ (g t) t
  have hcont_E := continuousOn_waveEval P hc1 hg_cont
  let ε : ℝ := -E t₀ / 2
  have hε : 0 < ε := by simp only [ε]; linarith [h_neg]
  rcases Metric.continuousAt_iff.mp (hcont_E.continuousAt (isOpen_Ioo.mem_nhds ht₀)) ε hε with
    ⟨δ₁, hδ₁, hball⟩
  let ρ : ℝ := min (δ₁ / 2) (min (t₀ - a) (b - t₀) / 2)
  have hρ : 0 < ρ := by simp only [ρ]; positivity [hδ₁, sub_pos.mpr ht₀.1, sub_pos.mpr ht₀.2]
  let u := t₀ - ρ; let v := t₀ + ρ
  have huv : u < v := by linarith
  have hsub : Icc u v ⊆ Ioo a b := fun t ht ↦ by
    have hρm : ρ ≤ min (t₀ - a) (b - t₀) / 2 := min_le_right _ _
    have h1 := hρm.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h2 := hρm.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hE_le : ∀ t ∈ Icc u v, E t ≤ -ε := fun t ht ↦ by
    have hρδ : ρ ≤ δ₁ / 2 := min_le_left _ _
    have hEd := hball (x := t)
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [Real.dist_eq, abs_lt] at hEd; linarith [hEd.2, show ε = -E t₀ / 2 from rfl]
  rintro hquasi; rw [isWaveQuasiLowerSolution_iff] at hquasi; rcases hquasi with ⟨φ'', hw, h_ae⟩
  have hi_φ'' : IntervalIntegrable φ'' volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mpr
      ((hw.2.2.2.1.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hi_g : IntervalIntegrable g volume u v :=
    (hg_cont.mono hsub).intervalIntegrable_of_Icc huv.le
  have hi_E : IntervalIntegrable E volume u v :=
    (hcont_E.mono hsub).intervalIntegrable_of_Icc huv.le
  have h_ftc2 : ∫ t in u..v, g t = deriv φ v - deriv φ u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv.le
      (hc1.continuous_deriv le_rfl).continuousOn
      (fun t ht ↦ hg_deriv t (hsub ⟨ht.1.le, ht.2.le⟩)) hi_g
  have h_diff_zero : ∫ t in u..v, (φ'' t - g t) = 0 := by
    rw [intervalIntegral.integral_sub hi_φ'' hi_g, ← hw.2.2.2.2.2 u v huv.le, h_ftc2, sub_self]
  have h_wave_nonneg : 0 ≤ ∫ t in u..v, nicholsonWaveEval P φ (φ'' t) t :=
    intervalIntegral.integral_nonneg_of_ae huv.le h_ae
  rw [show (fun t ↦ nicholsonWaveEval P φ (φ'' t) t) = fun t ↦ (φ'' t - g t) + E t from by
      ext t; simp only [E, nicholsonWaveEval_apply]; ring,
    intervalIntegral.integral_add (hi_φ''.sub hi_g) hi_E, h_diff_zero, zero_add] at h_wave_nonneg
  have h_E_neg := intervalIntegral.integral_mono_on huv.le hi_E intervalIntegrable_const hE_le
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_E_neg
  linarith [mul_neg_of_pos_of_neg (by linarith : 0 < v - u) (neg_lt_zero.mpr hε)]

private theorem taylor4_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at h
  rwa [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num] at h

private theorem exp_neg_taylor2 {x : ℝ} (hx : 0 ≤ x) :
    (1 + x + x ^ 2 / 2) * Real.exp (-x) ≤ 1 := by
  have ht : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    linarith [taylor4_le_exp hx, show 0 ≤ x ^ 3 / 6 by positivity]
  have he := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-x)).le; rwa [exp_mul_exp_neg] at he

private theorem exp_neg_taylor3 {x : ℝ} (hx : 0 ≤ x) : (x ^ 3 / 6) * Real.exp (-x) ≤ 1 := by
  have ht : x ^ 3 / 6 ≤ Real.exp x := by
    linarith [taylor4_le_exp hx, show 0 ≤ 1 + x + x ^ 2 / 2 by positivity]
  have he := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-x)).le; rwa [exp_mul_exp_neg] at he

private theorem exp_neg_mul_inv_bound {η₁ : ℝ} (hη : 0 < η₁) {T : ℝ} (hT : 0 < T) :
    T ^ 2 * Real.exp (-η₁ * T) ≤ 6 / (η₁ ^ 3 * T) ∧
      T * Real.exp (-η₁ * T) ≤ 2 / (η₁ ^ 2 * T) := by
  have hx : 0 ≤ η₁ * T := (mul_pos hη hT).le
  have h2 : (η₁ * T) ^ 2 / 2 * Real.exp (-η₁ * T) ≤ 1 := by
    have ht : (1 + η₁ * T + (η₁ * T) ^ 2 / 2) * Real.exp (-η₁ * T) ≤ 1 := by
      simpa [neg_mul] using exp_neg_taylor2 hx
    have hnn : 0 ≤ (1 + η₁ * T) * Real.exp (-η₁ * T) := by positivity
    linarith
  have h3 : (η₁ * T) ^ 3 / 6 * Real.exp (-η₁ * T) ≤ 1 := by
    simpa [neg_mul] using exp_neg_taylor3 hx
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ (by positivity)).mpr ?_⟩
  · linarith [show T ^ 2 * Real.exp (-η₁ * T) * (η₁ ^ 3 * T) =
      6 * ((η₁ * T) ^ 3 / 6 * Real.exp (-η₁ * T)) by ring]
  · linarith [show T * Real.exp (-η₁ * T) * (η₁ ^ 2 * T) =
      2 * ((η₁ * T) ^ 2 / 2 * Real.exp (-η₁ * T)) by ring]

private theorem bridge_eval_at_u_identity (P : Params) {η₁ T : ℝ} (hT : T ≠ 0) :
    let u := P.c / (P.p - P.δ); let s := u - P.r₁; let e := Real.exp (-η₁ * T)
    let d₂ := (-2 * η₁ * T * e - 3 / 2 * e + 3) / (4 * T ^ 2)
    deriv (deriv (bridgePolyCorr η₁ T)) (-T + s) -
        P.c * deriv (bridgePolyCorr η₁ T) (-T + u) +
        (P.p - P.δ) * bridgePolyCorr η₁ T (-T + u) =
      d₂ * (1 / 2 * (2 - P.c ^ 2 / (P.p - P.δ))) +
        bridgeA η₁ T * (6 * s - 3 * P.c * u ^ 2 + (P.p - P.δ) * u ^ 3) +
        (P.p - P.δ) * e / 4 := by
  intro u s e d₂
  have hpd : P.p - P.δ ≠ 0 := (sub_pos.mpr P.δ_lt_p).ne'
  rw [deriv_deriv_bridgePolyCorr, deriv_bridgePolyCorr, bridgePolyCorr_apply]
  simp only [bridgeA_apply, bridgeBCorr_apply, u, s, e, d₂]; field_simp [hT, hpd]; ring

private theorem underlinePhiCorr_waveEval_le_bridge (P : Params) {η₁ T t : ℝ} (hη : 0 < η₁)
    (hT : 0 < T) (ht : t ∈ Ioo (-T) T) (htr : t + P.r₁ ∈ Ioo (-T) T) :
    nicholsonWaveEval P (underlinePhiCorr P η₁ T) (underlinePhiCorrDD P η₁ T t) t ≤
      P.Uₑ * (deriv (deriv (bridgePolyCorr η₁ T)) t -
        P.c * deriv (bridgePolyCorr η₁ T) (t + P.r₁) +
        (P.p - P.δ) * bridgePolyCorr η₁ T (t + P.r₁)) := by
  have hpos := (underlinePhiCorr_bounds P hη hT (t + (P.r₁ - P.r₂))).1
  have hle_phi := monotone_underlinePhiCorr P hη hT
    (by linarith [P.r₂_pos] : t + (P.r₁ - P.r₂) ≤ t + P.r₁)
  have hexp_le : Real.exp (-P.a * underlinePhiCorr P η₁ T (t + (P.r₁ - P.r₂))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [P.ha]) hpos.le)
  have hbirth_le : P.p * underlinePhiCorr P η₁ T (t + (P.r₁ - P.r₂)) *
      Real.exp (-P.a * underlinePhiCorr P η₁ T (t + (P.r₁ - P.r₂))) ≤
        P.p * underlinePhiCorr P η₁ T (t + P.r₁) :=
    (mul_le_of_le_one_right (mul_nonneg P.hp.le hpos.le) hexp_le).trans
      (mul_le_mul_of_nonneg_left hle_phi P.hp.le)
  have hdd : underlinePhiCorrDD P η₁ T t = P.Uₑ * deriv (deriv (bridgePolyCorr η₁ T)) t := by
    rw [underlinePhiCorrDD_of_Icc ht.1.le ht.2.le, deriv_deriv_bridgePolyCorr]
  have hd : deriv (underlinePhiCorr P η₁ T) (t + P.r₁) =
      P.Uₑ * deriv (bridgePolyCorr η₁ T) (t + P.r₁) := by
    rw [deriv_underlinePhiCorr_apply P η₁ hT, pw_icc htr.1.le htr.2.le, deriv_bridgePolyCorr]
  have hval := underlinePhiCorr_of_Icc (P := P) (η₁ := η₁) htr.1.le htr.2.le
  rw [nicholsonWaveEval_apply]
  calc underlinePhiCorrDD P η₁ T t - P.c * deriv (underlinePhiCorr P η₁ T) (t + P.r₁) -
          P.δ * underlinePhiCorr P η₁ T (t + P.r₁) +
          P.p * underlinePhiCorr P η₁ T (t + (P.r₁ - P.r₂)) *
            Real.exp (-P.a * underlinePhiCorr P η₁ T (t + (P.r₁ - P.r₂)))
      ≤ underlinePhiCorrDD P η₁ T t - P.c * deriv (underlinePhiCorr P η₁ T) (t + P.r₁) -
          P.δ * underlinePhiCorr P η₁ T (t + P.r₁) +
          P.p * underlinePhiCorr P η₁ T (t + P.r₁) := by linarith
    _ = _ := by rw [hdd, hd, hval]; ring

private theorem tendsto_zero_of_abs_le_div {f : ℝ → ℝ} {C : ℝ}
    (hb : ∀ T : ℝ, 1 ≤ T → |f T| ≤ C / T) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x := -C)).div_atTop tendsto_id)
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_id) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    rw [neg_div]; exact (abs_le.mp (hb T hT)).1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT; exact (abs_le.mp (hb T hT)).2

/-- Near `t₀ = -T + (c/(p - δ) - r₁)`, for sufficiently large `T`, there is a neighborhood
`(t₀ - ρ, t₀ + ρ)` inside `(-T, T)` on which `nicholsonWaveEval < 0` strictly (handling both
`t + r₁ - r₂ ∈ (-T, T)` and `t + r₁ - r₂ ≤ -T`). -/
theorem underlinePhiCorr_waveEval_neg_on_nhds (P : Params) (hc : 2 * Real.sqrt P.δ < P.c)
    (hr₁ : P.r₁ < P.c / (P.p - P.δ)) {η₁ : ℝ} (hη : 0 < η₁) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      let t₀ := -T + (P.c / (P.p - P.δ) - P.r₁)
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Ioo (t₀ - ρ) (t₀ + ρ),
        t ∈ Ioo (-T) T ∧ t + P.r₁ ∈ Ioo (-T) T ∧
          (t + (P.r₁ - P.r₂) ∈ Ioo (-T) T ∨ t + (P.r₁ - P.r₂) ≤ -T) ∧
          nicholsonWaveEval P (underlinePhiCorr P η₁ T)
            (underlinePhiCorrDD P η₁ T t) t < 0 := by
  let u := P.c / (P.p - P.δ); let s := u - P.r₁
  let L : ℝ := 3 / 4 * (1 / 2 * (2 - P.c ^ 2 / (P.p - P.δ)))
  have hL : L < 0 := mul_neg_of_pos_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (by norm_num) (two_sub_c_sq_div_p_sub_δ_neg P hc))
  let C₁ : ℝ := 6 * s - 3 * P.c * u ^ 2 + (P.p - P.δ) * u ^ 3
  have htend : Tendsto (fun T : ℝ ↦
      T ^ 2 * (deriv (deriv (bridgePolyCorr η₁ T)) (-T + s) -
        P.c * deriv (bridgePolyCorr η₁ T) (-T + u) +
        (P.p - P.δ) * bridgePolyCorr η₁ T (-T + u))) atTop (𝓝 L) := by
    have hev : (fun T : ℝ ↦ T ^ 2 * (deriv (deriv (bridgePolyCorr η₁ T)) (-T + s) -
        P.c * deriv (bridgePolyCorr η₁ T) (-T + u) +
        (P.p - P.δ) * bridgePolyCorr η₁ T (-T + u))) =ᶠ[atTop] fun T : ℝ ↦
          (3 / 4 - 1 / 2 * (η₁ * (T * Real.exp (-η₁ * T))) - 3 / 8 * Real.exp (-η₁ * T)) *
              (1 / 2 * (2 - P.c ^ 2 / (P.p - P.δ))) +
            (T ^ 2 * bridgeA η₁ T) * C₁ + (T ^ 2 * Real.exp (-η₁ * T)) * ((P.p - P.δ) / 4) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hid := bridge_eval_at_u_identity P (η₁ := η₁) (by linarith : T ≠ 0)
      dsimp only at hid; rw [hid]; dsimp only [C₁, u, s]
      field_simp [show T ≠ 0 by linarith]; ring
    have h_e : Tendsto (fun T : ℝ ↦ Real.exp (-η₁ * T)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hη))).congr
        fun T ↦ by simp [neg_mul]
    have h_Te : Tendsto (fun T : ℝ ↦ T * Real.exp (-η₁ * T)) atTop (𝓝 0) :=
      tendsto_zero_of_abs_le_div (C := 2 / η₁ ^ 2) fun T hT ↦
        (abs_of_nonneg (by positivity)).trans_le
          ((exp_neg_mul_inv_bound hη (by linarith)).2.trans_eq (by ring))
    have h_T2e : Tendsto (fun T : ℝ ↦ T ^ 2 * Real.exp (-η₁ * T)) atTop (𝓝 0) :=
      tendsto_zero_of_abs_le_div (C := 6 / η₁ ^ 3) fun T hT ↦
        (abs_of_nonneg (by positivity)).trans_le
          ((exp_neg_mul_inv_bound hη (by linarith)).1.trans_eq (by ring))
    have h_T2a : Tendsto (fun T : ℝ ↦ T ^ 2 * bridgeA η₁ T) atTop (𝓝 0) :=
      tendsto_zero_of_abs_le_div (C := 1 / 8) fun T hT ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg T)]
        exact (mul_le_mul_of_nonneg_left (abs_bridgeA_le hη (by linarith)) (sq_nonneg T)).trans_eq
          (by field_simp [show T ≠ 0 by linarith])
    have h_coeff := ((tendsto_const_nhds (x := (3 / 4 : ℝ))).sub
      ((h_Te.const_mul η₁).const_mul (1 / 2))).sub (h_e.const_mul (3 / 8))
    rw [show (3 / 4 : ℝ) - 1 / 2 * (η₁ * 0) - 3 / 8 * 0 = 3 / 4 by ring] at h_coeff
    have h_lim := ((h_coeff.mul_const (1 / 2 * (2 - P.c ^ 2 / (P.p - P.δ)))).add
      (h_T2a.mul_const C₁)).add (h_T2e.mul_const ((P.p - P.δ) / 4))
    rw [show (3 / 4 : ℝ) * (1 / 2 * (2 - P.c ^ 2 / (P.p - P.δ))) + 0 * C₁ +
      0 * ((P.p - P.δ) / 4) = L by dsimp only [L]; ring] at h_lim
    exact h_lim.congr' hev.symm
  have hev_neg : ∀ᶠ T in atTop, deriv (deriv (bridgePolyCorr η₁ T)) (-T + s) -
      P.c * deriv (bridgePolyCorr η₁ T) (-T + u) +
      (P.p - P.δ) * bridgePolyCorr η₁ T (-T + u) < 0 := by
    filter_upwards [htend.eventually (Iio_mem_nhds hL),
      eventually_ge_atTop (1 : ℝ)] with T hT_lt _
    by_contra hge; push Not at hge
    have hprod := mul_nonneg (sq_nonneg T) hge; linarith [hT_lt, hL]
  rcases eventually_atTop.mp hev_neg with ⟨T₁, hT₁⟩
  refine ⟨max (max T₁ 1) (u / 2 + 1), by positivity, fun T hT ↦ ?_⟩
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT_pos : 0 < T := by linarith [(le_max_right T₁ 1).trans ((le_max_left _ _).trans hT)]
  have hTu : u / 2 + 1 ≤ T := (le_max_right _ _).trans hT
  let t₀ := -T + s
  have ht₀_mem : t₀ ∈ Ioo (-T) T := ⟨by linarith [sub_pos.mpr hr₁], by linarith [P.r₁_pos]⟩
  have ht₀r_mem : t₀ + P.r₁ ∈ Ioo (-T) T := by
    rw [show t₀ + P.r₁ = -T + u by simp [t₀, s]; ring]
    exact ⟨by linarith [hr₁, P.r₁_pos], by linarith⟩
  have heval_t₀ : nicholsonWaveEval P (underlinePhiCorr P η₁ T)
      (underlinePhiCorrDD P η₁ T t₀) t₀ < 0 := by
    have hle := underlinePhiCorr_waveEval_le_bridge P hη hT_pos ht₀_mem ht₀r_mem
    rw [show t₀ + P.r₁ = -T + u by simp [t₀, s]; ring] at hle
    exact lt_of_le_of_lt hle (mul_neg_of_pos_of_neg P.Uₑ_pos (hT₁ T hTT₁))
  let E : ℝ → ℝ := fun t ↦
    nicholsonWaveEval P (underlinePhiCorr P η₁ T) (underlinePhiCorrDD P η₁ T t) t
  have hdd_cont : ContinuousOn (underlinePhiCorrDD P η₁ T) (Ioo (-T) T) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      P.Uₑ * (6 * bridgeA η₁ T * (t - T) + 2 * bridgeBCorr η₁ T)).continuousOn.congr
      fun _ ht ↦ underlinePhiCorrDD_of_Icc ht.1.le ht.2.le
  have hcont_E := continuousOn_waveEval P (contDiff_one_underlinePhiCorr P η₁ hT_pos) hdd_cont
  rcases Metric.continuousAt_iff.mp (hcont_E.continuousAt (isOpen_Ioo.mem_nhds ht₀_mem))
      (-E t₀ / 2) (by linarith [heval_t₀]) with ⟨δ₁, hδ₁, hball⟩
  let ρ : ℝ := min (δ₁ / 2) (min (t₀ - (-T)) (T - (t₀ + P.r₁)) / 2)
  have hρ : 0 < ρ := by
    simp only [ρ]; positivity [hδ₁, sub_pos.mpr ht₀_mem.1, sub_pos.mpr ht₀r_mem.2]
  refine ⟨ρ, hρ, fun t ht ↦ ?_⟩
  have hρm : ρ ≤ min (t₀ - (-T)) (T - (t₀ + P.r₁)) / 2 := min_le_right _ _
  have hρ1 := hρm.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hρ2 := hρm.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have htr_mem : t + P.r₁ ∈ Ioo (-T) T := ⟨by linarith [ht.1, P.r₁_pos], by linarith [ht.2]⟩
  have hneg_t : E t < 0 := by
    have hρδ : ρ ≤ δ₁ / 2 := min_le_left _ _
    have hEd := hball (x := t)
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [Real.dist_eq, abs_lt] at hEd; linarith [hEd.2, heval_t₀]
  refine ⟨⟨by linarith [ht.1], by linarith [ht.2, P.r₁_pos]⟩, htr_mem, ?_, hneg_t⟩
  rcases le_or_gt (t + (P.r₁ - P.r₂)) (-T) with hle | hgt
  · exact Or.inr hle
  · exact Or.inl ⟨hgt, by linarith [htr_mem.2, P.r₂_pos]⟩

/-- Refutation of the `C¹`-repaired Claim 7 for any parameters with `2 √δ < c`,
`r₁ < c / (p - δ)`, and `η₁ > 0` for all sufficiently large `T`. -/
theorem claim_7_repaired_not_quasiLower_eventually (P : Params) (hc : 2 * Real.sqrt P.δ < P.c)
    (hr₁ : P.r₁ < P.c / (P.p - P.δ)) {η₁ : ℝ} (hη : 0 < η₁) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ¬ IsWaveQuasiLowerSolution P (underlinePhiCorr P η₁ T) := by
  rcases underlinePhiCorr_waveEval_neg_on_nhds P hc hr₁ hη with ⟨T₀, hT₀, hneg⟩
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le hT₀ hT
  rcases hneg T hT with ⟨ρ, hρ, hpt⟩
  have ht₀ := hpt (-T + (P.c / (P.p - P.δ) - P.r₁)) ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun t ↦ P.Uₑ * (6 * bridgeA η₁ T * (t - T) + 2 * bridgeBCorr η₁ T)
  refine not_isWaveQuasiLowerSolution_of_eval_neg_at P (underlinePhiCorr P η₁ T) g ht₀.1
    (contDiff_one_underlinePhiCorr P η₁ hTpos) (by fun_prop : Continuous g).continuousOn
    (fun t ht ↦ by
      have hd := hasDerivAt_deriv_underlinePhiCorr_ne P η₁ hTpos ht.1.ne' ht.2.ne
      rwa [underlinePhiCorrDD_of_Icc ht.1.le ht.2.le] at hd) ?_
  dsimp only [g]; rw [← underlinePhiCorrDD_of_Icc ht₀.1.1.le ht₀.1.2.le]; exact ht₀.2.2.2

private theorem sampleParams_fields :
    sampleParams.p = 2 ∧ sampleParams.δ = 1 ∧ sampleParams.a = Real.log 2 ∧
      sampleParams.c = 3 ∧ sampleParams.r₁ = 1 / 100 ∧ sampleParams.r₂ = 1 / 100 ∧
      sampleParams.Uₑ = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [Params.r₁_def]; change (3 : ℝ) * (1 / 300) = 1 / 100; norm_num
  · rw [Params.r₂_def]; change (3 : ℝ) * (1 / 300) = 1 / 100; norm_num
  · rw [Params.Uₑ_def]; change (1 / Real.log 2) * Real.log (2 / 1) = 1
    rw [div_one, one_div_mul_cancel (Real.log_pos one_lt_two).ne']

private theorem sampleParams_neg_smallT {η₁ T : ℝ} (hη : 0 < η₁) (hT : 0 < T)
    (hTle : T ≤ 1 / 2) :
    nicholsonWaveEval sampleParams (underlinePhiCorr sampleParams η₁ T)
      (underlinePhiCorrDD sampleParams η₁ T (3 / 4 * T)) (3 / 4 * T) < 0 := by
  rcases sampleParams_fields with ⟨hp, hδ, _, hc, hr₁, hr₂, hU⟩
  have hbds := underlinePhiCorr_bounds sampleParams hη hT (3 / 4 * T)
  have hd_nn := mul_nonneg (by linarith [hc] : 0 ≤ sampleParams.c)
    ((monotone_underlinePhiCorr sampleParams hη hT).deriv_nonneg
      (x := 3 / 4 * T + sampleParams.r₁))
  have hv_nn := mul_nonneg (by linarith [hδ] : 0 ≤ sampleParams.δ)
    (underlinePhiCorr_bounds sampleParams hη hT (3 / 4 * T + sampleParams.r₁)).1.le
  have hexp_le : Real.exp (-sampleParams.a * underlinePhiCorr sampleParams η₁ T (3 / 4 * T)) ≤
      1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [sampleParams.ha]) hbds.1.le)
  have hbirth : sampleParams.p * underlinePhiCorr sampleParams η₁ T
      (3 / 4 * T + (sampleParams.r₁ - sampleParams.r₂)) *
        Real.exp (-sampleParams.a * underlinePhiCorr sampleParams η₁ T
          (3 / 4 * T + (sampleParams.r₁ - sampleParams.r₂))) ≤ 1 := by
    rw [hr₁, hr₂, sub_self, add_zero, hp]
    calc 2 * underlinePhiCorr sampleParams η₁ T (3 / 4 * T) *
          Real.exp (-sampleParams.a * underlinePhiCorr sampleParams η₁ T (3 / 4 * T))
        ≤ 2 * underlinePhiCorr sampleParams η₁ T (3 / 4 * T) :=
          mul_le_of_le_one_right (by linarith [hbds.1]) hexp_le
      _ ≤ 1 := by linarith [hbds.2, hU]
  have hdd_lt : underlinePhiCorrDD sampleParams η₁ T (3 / 4 * T) < -9 / 8 := by
    rw [underlinePhiCorrDD_of_Icc (by linarith) (by linarith), hU, one_mul,
      show 6 * bridgeA η₁ T * (3 / 4 * T - T) + 2 * bridgeBCorr η₁ T =
        (5 * (η₁ * T) * Real.exp (-η₁ * T) + 9 * Real.exp (-η₁ * T) - 18) / (32 * T ^ 2) by
        simp only [bridgeA_apply, bridgeBCorr_apply]; field_simp [hT.ne']; ring]
    have hx : 0 < η₁ * T := mul_pos hη hT
    have hmul' : (5 * (η₁ * T) + 9) * Real.exp (-η₁ * T) < 9 :=
      calc (5 * (η₁ * T) + 9) * Real.exp (-η₁ * T)
          < 9 * Real.exp (η₁ * T) * Real.exp (-η₁ * T) :=
            mul_lt_mul_of_pos_right (by linarith [Real.add_one_le_exp (η₁ * T)]) (Real.exp_pos _)
        _ = 9 := by rw [mul_assoc, show Real.exp (η₁ * T) * Real.exp (-η₁ * T) = 1 by
            simpa [neg_mul] using exp_mul_exp_neg (η₁ * T), mul_one]
    have h32 : 32 * T ^ 2 ≤ 8 := by nlinarith only [hT, hTle]
    calc (5 * (η₁ * T) * Real.exp (-η₁ * T) + 9 * Real.exp (-η₁ * T) - 18) / (32 * T ^ 2)
        < (-9) / (32 * T ^ 2) := div_lt_div_of_pos_right (by linarith) (by positivity)
      _ ≤ -9 / 8 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [h32])
  rw [nicholsonWaveEval_apply]; linarith

private theorem sampleParams_neg_midT {η₁ T : ℝ} (hη : 3 ≤ η₁) (hT1 : 1 / 2 ≤ T)
    (hT2 : T ≤ 3) :
    nicholsonWaveEval sampleParams (underlinePhiCorr sampleParams η₁ T)
      (underlinePhiCorrDD sampleParams η₁ T 0) 0 < 0 := by
  rcases sampleParams_fields with ⟨hp, hδ, _, hc, hr₁, _, hU⟩
  have hT : 0 < T := by linarith
  have hη_pos : 0 < η₁ := by linarith
  have hle := underlinePhiCorr_waveEval_le_bridge sampleParams (t := 0) hη_pos hT
    ⟨by linarith, by linarith⟩ (by rw [zero_add, hr₁]; exact ⟨by linarith, by linarith⟩)
  rw [hU, one_mul, zero_add, hp, hδ, hc] at hle
  have heq : deriv (deriv (bridgePolyCorr η₁ T)) 0 -
      3 * deriv (bridgePolyCorr η₁ T) sampleParams.r₁ +
      (2 - 1) * bridgePolyCorr η₁ T sampleParams.r₁ =
      (1 - 3 * (1 / 100 : ℝ) + (1 / 100) ^ 2 / 2) * deriv (deriv (bridgePolyCorr η₁ T)) 0 +
        ((-3 + (1 / 100 : ℝ)) * deriv (bridgePolyCorr η₁ T) 0 + bridgePolyCorr η₁ T 0) +
        (-9 * (1 / 100 : ℝ) ^ 2 + (1 / 100) ^ 3) * bridgeA η₁ T := by
    simp only [deriv_deriv_bridgePolyCorr, deriv_bridgePolyCorr, bridgePolyCorr_apply, hr₁]; ring
  have hdd0 : deriv (deriv (bridgePolyCorr η₁ T)) 0 =
      -(η₁ * T * Real.exp (-η₁ * T)) / (8 * T ^ 2) := by
    rw [deriv_deriv_bridgePolyCorr]; simp only [bridgeA_apply, bridgeBCorr_apply]
    field_simp [hT.ne']; ring
  have hmain_eq : (-3 + (1 / 100 : ℝ)) * deriv (bridgePolyCorr η₁ T) 0 + bridgePolyCorr η₁ T 0 =
      (-897 / 50 + 4 * T + (299 / 100 + T) * (η₁ * T * Real.exp (-η₁ * T)) +
        (897 / 100 + 2 * T) * Real.exp (-η₁ * T)) / (16 * T) := by
    rw [deriv_bridgePolyCorr, bridgePolyCorr_apply]; simp only [bridgeA_apply, bridgeBCorr_apply]
    field_simp [hT.ne']; ring
  have hx_ge : 3 * T ≤ η₁ * T := mul_le_mul_of_nonneg_right hη hT.le
  have hx_pos : 0 ≤ η₁ * T := by linarith
  have hpos_e : 0 < Real.exp (-η₁ * T) := Real.exp_pos _
  have hpos_xe : 0 ≤ η₁ * T * Real.exp (-η₁ * T) := mul_nonneg hx_pos hpos_e.le
  have hprod : (1 + η₁ * T + (η₁ * T) ^ 2 / 2) * Real.exp (-η₁ * T) ≤ 1 := by
    simpa [neg_mul] using exp_neg_taylor2 hx_pos
  have hdd_nonpos : (1 - 3 * (1 / 100 : ℝ) + (1 / 100) ^ 2 / 2) *
      deriv (deriv (bridgePolyCorr η₁ T)) 0 ≤ 0 := by
    rw [hdd0]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hpos_xe]) (by positivity))
  have ha_err : (-9 * (1 / 100 : ℝ) ^ 2 + (1 / 100) ^ 3) * bridgeA η₁ T ≤
      9 / (8000 * T ^ 3) := by
    have ha_nn : 0 ≤ -bridgeA η₁ T := neg_nonneg.mpr (bridgeA_neg hη_pos hT).le
    have ha_b : -bridgeA η₁ T ≤ 1 / (8 * T ^ 3) := by
      linarith only [(abs_le.mp (abs_bridgeA_le hη_pos hT)).1]
    calc (-9 * (1 / 100 : ℝ) ^ 2 + (1 / 100) ^ 3) * bridgeA η₁ T
        = (899 / 1000000) * (-bridgeA η₁ T) := by ring
      _ ≤ (9 / 1000) * (1 / (8 * T ^ 3)) := by linarith only [ha_nn, ha_b]
      _ = 9 / (8000 * T ^ 3) := by ring
  have h_mid : (-3 + (1 / 100 : ℝ)) * deriv (bridgePolyCorr η₁ T) 0 + bridgePolyCorr η₁ T 0 +
      (-9 * (1 / 100 : ℝ) ^ 2 + (1 / 100) ^ 3) * bridgeA η₁ T < 0 := by
    rw [hmain_eq]
    rcases le_or_gt T (3 / 2) with hT_mid | hT_hi
    · have hxe_half : η₁ * T * Real.exp (-η₁ * T) ≤ 1 / 2 := by
        have hsq : 2 * (η₁ * T) ≤ 1 + η₁ * T + (η₁ * T) ^ 2 / 2 := by
          nlinarith only [sq_nonneg (η₁ * T - 1)]
        linarith only [mul_le_mul_of_nonneg_right hsq hpos_e.le, hprod]
      have he_b : Real.exp (-η₁ * T) ≤ 8 / 29 := by
        have h29 : 29 / 8 ≤ 1 + η₁ * T + (η₁ * T) ^ 2 / 2 := by nlinarith only [hT1, hx_ge]
        linarith only [mul_le_mul_of_nonneg_right h29 hpos_e.le, hprod]
      have h1 : (299 / 100 + T) * (η₁ * T * Real.exp (-η₁ * T)) ≤ (449 / 100) * (1 / 2) := by
        gcongr; linarith only [hT_mid]
      have h2 : (897 / 100 + 2 * T) * Real.exp (-η₁ * T) ≤ (1197 / 100) * (8 / 29) := by
        gcongr; linarith only [hT_mid]
      have hmain : (-897 / 50 + 4 * T + (299 / 100 + T) * (η₁ * T * Real.exp (-η₁ * T)) +
          (897 / 100 + 2 * T) * Real.exp (-η₁ * T)) / (16 * T) ≤ -1 / 4 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith only [hT_mid, h1, h2])
      have ha_sm : 9 / (8000 * T ^ 3) ≤ 9 / 1000 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
          (by have := pow_le_pow_left₀ (by norm_num) hT1 3; linarith)
      linarith only [ha_err, hmain, ha_sm]
    · have hx92 : 9 / 2 ≤ η₁ * T := by linarith only [hT_hi, hx_ge]
      have hsq_prod : (η₁ * T) ^ 2 / 2 * Real.exp (-η₁ * T) ≤ 1 :=
        (mul_le_mul_of_nonneg_right
          (by linarith only [hx_pos] : (η₁ * T) ^ 2 / 2 ≤ 1 + η₁ * T + (η₁ * T) ^ 2 / 2)
          hpos_e.le).trans hprod
      have hxe_49 : η₁ * T * Real.exp (-η₁ * T) ≤ 4 / 9 := by
        have h2 := mul_le_mul_of_nonneg_right
          (by nlinarith only [hx92] : 9 / 4 * (η₁ * T) ≤ (η₁ * T) ^ 2 / 2) hpos_e.le
        rw [mul_assoc] at h2; linarith only [h2, hsq_prod]
      have he_881 : Real.exp (-η₁ * T) ≤ 8 / 81 := by
        linarith only [mul_le_mul_of_nonneg_right
          (by nlinarith only [hx92] : 81 / 8 ≤ (η₁ * T) ^ 2 / 2) hpos_e.le, hsq_prod]
      have h1 : (299 / 100 + T) * (η₁ * T * Real.exp (-η₁ * T)) ≤ (599 / 100) * (4 / 9) := by
        gcongr; linarith only [hT2]
      have h2 : (897 / 100 + 2 * T) * Real.exp (-η₁ * T) ≤ (1497 / 100) * (8 / 81) := by
        gcongr; linarith only [hT2]
      have hmain : (-897 / 50 + 4 * T + (299 / 100 + T) * (η₁ * T * Real.exp (-η₁ * T)) +
          (897 / 100 + 2 * T) * Real.exp (-η₁ * T)) / (16 * T) ≤ -1 / 30 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith only [hT2, h1, h2])
      have ha_sm : 9 / (8000 * T ^ 3) ≤ 1 / 3000 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
          (by have := pow_le_pow_left₀ (by norm_num) hT_hi.le 3; linarith)
      linarith only [ha_err, hmain, ha_sm]
  linarith only [hle, heq, hdd_nonpos, h_mid]

private theorem sampleParams_neg_largeT {η₁ T : ℝ} (hη : 3 ≤ η₁) (hT : 3 ≤ T) :
    nicholsonWaveEval sampleParams (underlinePhiCorr sampleParams η₁ T)
      (underlinePhiCorrDD sampleParams η₁ T (-T + 299 / 100)) (-T + 299 / 100) < 0 := by
  rcases sampleParams_fields with ⟨hp, hδ, _, hc, hr₁, _, hU⟩
  have hTpos : 0 < T := by linarith
  have hη_pos : 0 < η₁ := by linarith
  have hle := underlinePhiCorr_waveEval_le_bridge sampleParams (t := -T + 299 / 100) hη_pos hTpos
    ⟨by linarith, by linarith⟩ (by rw [hr₁]; exact ⟨by linarith, by linarith⟩)
  rw [hU, one_mul, show (-T + 299 / 100) + sampleParams.r₁ = -T + 3 by rw [hr₁]; ring,
    hp, hδ, hc] at hle
  have hid' : deriv (deriv (bridgePolyCorr η₁ T)) (-T + 299 / 100) -
      3 * deriv (bridgePolyCorr η₁ T) (-T + 3) + (2 - 1) * bridgePolyCorr η₁ T (-T + 3) =
      (-21 + 14 * (η₁ * T * Real.exp (-η₁ * T)) + 21 / 2 * Real.exp (-η₁ * T) +
        2 * (T ^ 2 * Real.exp (-η₁ * T))) / (8 * T ^ 2) + (-1803 / 50) * bridgeA η₁ T := by
    rw [deriv_deriv_bridgePolyCorr, deriv_bridgePolyCorr, bridgePolyCorr_apply]
    simp only [bridgeA_apply, bridgeBCorr_apply]; field_simp [hTpos.ne']; ring
  have ha_bound : (-1803 / 50) * bridgeA η₁ T ≤ 601 / (400 * T ^ 2) := by
    have ha := (abs_le.mp (abs_bridgeA_le hη_pos hTpos)).1
    have h3T : 24 * T ^ 2 ≤ 8 * T ^ 3 := by nlinarith only [hT, hTpos]
    calc (-1803 / 50) * bridgeA η₁ T ≤ (1803 / 50) * (1 / (8 * T ^ 3)) := by linarith only [ha]
      _ ≤ (1803 / 50) * (1 / (24 * T ^ 2)) := by gcongr
      _ = 601 / (400 * T ^ 2) := by ring
  have hx_ge : 3 * T ≤ η₁ * T := mul_le_mul_of_nonneg_right hη hTpos.le
  have hx9 : 9 ≤ η₁ * T := by linarith only [hT, hx_ge]
  have h2sq : 81 ≤ (η₁ * T) ^ 2 := by nlinarith only [hx9]
  have hpos_e : 0 < Real.exp (-η₁ * T) := Real.exp_pos _
  have h3_prod : (η₁ * T) ^ 3 / 6 * Real.exp (-η₁ * T) ≤ 1 := by
    simpa [neg_mul] using exp_neg_taylor3 (by linarith : 0 ≤ η₁ * T)
  have hxe : η₁ * T * Real.exp (-η₁ * T) ≤ 6 / 81 := by
    have h1 : 81 * (η₁ * T) ≤ (η₁ * T) ^ 3 := by rw [pow_succ]; nlinarith only [h2sq, hx9]
    linarith only [mul_le_mul_of_nonneg_right h1 hpos_e.le, h3_prod]
  have he : Real.exp (-η₁ * T) ≤ 6 / 729 := by
    have h1 : 729 ≤ (η₁ * T) ^ 3 := by rw [pow_succ]; nlinarith only [h2sq, hx9]
    linarith only [mul_le_mul_of_nonneg_right h1 hpos_e.le, h3_prod]
  have hT2e : T ^ 2 * Real.exp (-η₁ * T) ≤ 2 / 27 := by
    have h1 : 81 * T ^ 2 ≤ (η₁ * T) ^ 3 := by
      have h9T : 9 * T ^ 2 ≤ (η₁ * T) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hx_ge 2).trans_eq' (by ring)
      rw [pow_succ]; nlinarith only [h9T, hx9, hTpos]
    linarith only [mul_le_mul_of_nonneg_right h1 hpos_e.le, h3_prod]
  have hnum_le : (-21 + 14 * (η₁ * T * Real.exp (-η₁ * T)) + 21 / 2 * Real.exp (-η₁ * T) +
      2 * (T ^ 2 * Real.exp (-η₁ * T))) / (8 * T ^ 2) ≤ (-19) / (8 * T ^ 2) :=
    div_le_div_of_nonneg_right (by linarith only [hxe, he, hT2e]) (by positivity)
  have htot : (-19) / (8 * T ^ 2) + 601 / (400 * T ^ 2) < 0 := by
    rw [show (-19 : ℝ) / (8 * T ^ 2) + 601 / (400 * T ^ 2) = (-349) / (400 * T ^ 2) by ring]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith only [hle, hid', ha_bound, hnum_le, htot]

/-- Refutation of the `C¹`-repaired Claim 7 for `sampleParams` for EVERY `T > 0`
and EVERY `η₁ ≥ 3`. -/
theorem claim_7_sampleParams_not_quasiLower_forall_pos {η₁ T : ℝ} (hη : 3 ≤ η₁) (hT : 0 < T) :
    ¬ IsWaveQuasiLowerSolution sampleParams (underlinePhiCorr sampleParams η₁ T) := by
  let g : ℝ → ℝ := fun t ↦ sampleParams.Uₑ * (6 * bridgeA η₁ T * (t - T) + 2 * bridgeBCorr η₁ T)
  have h_at : ∀ {t₀ : ℝ}, t₀ ∈ Ioo (-T) T → nicholsonWaveEval sampleParams
      (underlinePhiCorr sampleParams η₁ T) (underlinePhiCorrDD sampleParams η₁ T t₀) t₀ < 0 →
      ¬ IsWaveQuasiLowerSolution sampleParams (underlinePhiCorr sampleParams η₁ T) :=
    fun {t₀} ht₀ hneg ↦ by
      refine not_isWaveQuasiLowerSolution_of_eval_neg_at sampleParams
        (underlinePhiCorr sampleParams η₁ T) g ht₀
        (contDiff_one_underlinePhiCorr sampleParams η₁ hT)
        (by fun_prop : Continuous g).continuousOn (fun t ht ↦ by
          have hd := hasDerivAt_deriv_underlinePhiCorr_ne sampleParams η₁ hT ht.1.ne' ht.2.ne
          rwa [underlinePhiCorrDD_of_Icc ht.1.le ht.2.le] at hd) ?_
      dsimp only [g]; rwa [← underlinePhiCorrDD_of_Icc ht₀.1.le ht₀.2.le]
  rcases le_or_gt T (1 / 2) with hT_sm | hT_ge
  · exact h_at ⟨by linarith, by linarith⟩ (sampleParams_neg_smallT (by linarith) hT hT_sm)
  · rcases le_or_gt T 3 with hT_mid | hT_lg
    · exact h_at ⟨by linarith, by linarith⟩ (sampleParams_neg_midT hη hT_ge.le hT_mid)
    · exact h_at ⟨by linarith, by linarith⟩ (sampleParams_neg_largeT hη hT_lg.le)

/-- Refutation of the literal Claim 7 (`underlinePhiLit`) for any `P : Params`, any `η₁ ≠ 0`,
and any `T : ℝ` (regularity failure at `-T`). -/
theorem claim_7_literal_not_quasiUpper (P : Params) {η₁ : ℝ} (hη : η₁ ≠ 0) (T : ℝ) :
    ¬ IsWaveQuasiUpperSolution P (underlinePhiLit η₁ T) := by
  intro hq; rw [isWaveQuasiUpperSolution_iff] at hq; rcases hq with ⟨_, hw, _⟩
  have hdiff : DifferentiableAt ℝ (underlinePhiLit η₁ T) (-T) :=
    (hw.1.differentiable one_ne_zero) (-T)
  rcases lt_trichotomy T 0 with hT_neg | rfl | hT_pos
  · have h_left : underlinePhiLit η₁ T =ᶠ[𝓝[<] (-T)] fun t ↦ Real.exp (η₁ * t) / 4 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < -T)
      rw [underlinePhiLit_apply, pw_lt ht]
    have h_right : underlinePhiLit η₁ T =ᶠ[𝓝[>] (-T)] fun _ ↦ (1 / 2 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : -T < t)
      rw [underlinePhiLit_apply, pw_gt ht.le (by linarith)]
    have h_val : underlinePhiLit η₁ T (-T) = 1 / 2 := by
      rw [underlinePhiLit_apply, pw_gt le_rfl (by linarith)]
    have h_eq : Real.exp (-η₁ * T) / 4 = 1 / 2 := by
      have hlim1 : Tendsto (underlinePhiLit η₁ T) (𝓝[<] (-T)) (𝓝 (1 / 2)) := by
        rw [← h_val]; exact hdiff.continuousAt.continuousWithinAt.tendsto
      have hlim2 : Tendsto (fun t ↦ Real.exp (η₁ * t) / 4) (𝓝[<] (-T))
          (𝓝 (Real.exp (-η₁ * T) / 4)) := by
        simpa [mul_neg] using ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (η₁ * t) / 4)
          |>.continuousAt (x := -T)).tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique hlim2 (hlim1.congr' h_left)
    have hsl := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
    have hL : Tendsto (slope (underlinePhiLit η₁ T) (-T)) (𝓝[<] (-T))
        (𝓝 ((η₁ / 4) * Real.exp (-η₁ * T))) := by
      have hsl_exp := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_exp_quarter η₁ (-T))).mono_left
        (nhdsWithin_mono (-T) (s := Iio (-T)) fun _ hx ↦ ne_of_lt (mem_Iio.mp hx))
      rw [show η₁ * (-T) = -η₁ * T by ring] at hsl_exp
      refine hsl_exp.congr' ?_
      filter_upwards [h_left] with x hx
      rw [slope_def_field, slope_def_field, hx, h_val,
        show Real.exp (η₁ * -T) / 4 = 1 / 2 by convert h_eq using 2; ring]
    have hR : Tendsto (slope (underlinePhiLit η₁ T) (-T)) (𝓝[>] (-T)) (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [h_right] with x hx; rw [slope_def_field, hx, h_val, sub_self, zero_div]
    have hd1 := tendsto_nhds_unique (hsl.mono_left
      (nhdsWithin_mono (-T) (s := Iio (-T)) fun _ hx ↦ ne_of_lt (mem_Iio.mp hx))) hL
    have hd2 := tendsto_nhds_unique (hsl.mono_left
      (nhdsWithin_mono (-T) (s := Ioi (-T)) fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx))) hR
    rcases mul_eq_zero.mp (hd1.symm.trans hd2) with h1 | h2
    · exact hη (by linarith)
    · exact (Real.exp_pos _).ne' h2
  · have hlim : Tendsto (underlinePhiLit η₁ 0) (𝓝[<] 0) (𝓝 (1 / 4)) := by
      have hev : underlinePhiLit η₁ 0 =ᶠ[𝓝[<] 0] fun t ↦ Real.exp (η₁ * t) / 4 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
        rw [underlinePhiLit_apply, pw_lt (by linarith)]
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (η₁ * t) / 4) (𝓝[<] 0) (𝓝 (1 / 4)) := by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (η₁ * t) / 4).continuousAt
          (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0)
      exact h0.congr' hev.symm
    have hval : underlinePhiLit η₁ 0 0 = 1 / 2 := by
      simp [underlinePhiLit_apply, bridgePolyLit_apply]
    have hlim' : Tendsto (underlinePhiLit η₁ 0) (𝓝[<] 0) (𝓝 (1 / 2)) := by
      rw [← hval]; simpa using hdiff.continuousAt.continuousWithinAt.tendsto
    exact absurd (tendsto_nhds_unique hlim hlim') (by norm_num)
  · exact (bridgePolyLit_c1_mismatch hη hT_pos).2.2 hdiff

/-- Refutation of the `Uₑ`-scaled literal Claim 7 (`underlinePhiLitScaled P η₁ T`) for
every `P : Params`, every `η₁ : ℝ`, and every `T : ℝ`. -/
theorem claim_7_literalScaled_not_quasiUpper (P : Params) (η₁ T : ℝ) :
    ¬ IsWaveQuasiUpperSolution P (underlinePhiLitScaled P η₁ T) := by
  intro hq; rw [isWaveQuasiUpperSolution_iff] at hq; rcases hq with ⟨φ'', hw, h_ae⟩
  let a := max (-T) T + P.r₂ + 1; let b := a + 1; have hab : a ≤ b := by linarith
  have hconst_on : ∀ t : ℝ, max (-T) T < t → underlinePhiLitScaled P η₁ T t = P.Uₑ / 2 :=
    fun t ht ↦ by
      rw [underlinePhiLitScaled_apply, underlinePhiLit_apply,
        pw_gt ((le_max_left (-T) T).trans ht.le) ((le_max_right (-T) T).trans_lt ht)]; ring
  have hderiv_zero : ∀ t : ℝ, max (-T) T < t → deriv (underlinePhiLitScaled P η₁ T) t = 0 :=
    fun t ht ↦ ((hasDerivAt_const t (P.Uₑ / 2)).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds ht] with x hx; exact hconst_on x hx).deriv
  let C := (P.Uₑ / 2) * (P.p * Real.exp (-P.a * (P.Uₑ / 2)) - P.δ)
  have hC : 0 < C := by
    have hsq : Real.exp (-P.a * (P.Uₑ / 2)) ^ 2 = P.δ / P.p := by
      rw [← Real.exp_nat_mul]; convert P.exp_neg_a_mul_Uₑ using 2; ring
    have hx_lt_one : Real.exp (-P.a * (P.Uₑ / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr P.ha) (half_pos P.Uₑ_pos))
    have hlt_sq : P.δ / P.p < Real.exp (-P.a * (P.Uₑ / 2)) := by
      rw [← hsq, sq]; nlinarith [Real.exp_pos (-P.a * (P.Uₑ / 2))]
    have hdiff : 0 < P.p * Real.exp (-P.a * (P.Uₑ / 2)) - P.δ := by
      have := mul_lt_mul_of_pos_left hlt_sq P.hp
      rw [mul_div_cancel₀ _ P.hp.ne'] at this; linarith
    exact mul_pos (half_pos P.Uₑ_pos) hdiff
  have heval_on : ∀ t ∈ Icc a b,
      nicholsonWaveEval P (underlinePhiLitScaled P η₁ T) (φ'' t) t = φ'' t + C := fun t ht ↦ by
    have ht1 : max (-T) T < t + P.r₁ := by linarith [ht.1, P.r₁_pos, P.r₂_pos]
    have ht2 : max (-T) T < t + (P.r₁ - P.r₂) := by linarith [ht.1, P.r₁_pos]
    rw [nicholsonWaveEval_apply, hderiv_zero _ ht1, hconst_on _ ht1, hconst_on _ ht2]
    simp only [C]; ring
  have hle_ae : ∀ᵐ t ∂volume.restrict (Icc a b), φ'' t ≤ -C := by
    filter_upwards [ae_restrict_of_ae h_ae, ae_restrict_mem measurableSet_Icc] with t hnt ht
    rw [heval_on t ht] at hnt; linarith
  have hi_φ'' : IntervalIntegrable φ'' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((hw.2.2.2.1.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hint_le :=
    intervalIntegral.integral_mono_ae_restrict hab hi_φ'' intervalIntegrable_const hle_ae
  have hint_zero : ∫ t in a..b, φ'' t = 0 := by
    rw [← hw.2.2.2.2.2 a b hab, hderiv_zero a (by linarith [P.r₂_pos]),
      hderiv_zero b (by linarith [P.r₂_pos]), sub_self]
  rw [hint_zero, intervalIntegral.integral_const, smul_eq_mul,
    show b - a = 1 by simp only [b]; ring] at hint_le
  linarith

private theorem exp_tail_waveEval_pos (P : Params) {φ : ℝ → ℝ} {η₁ T t C : ℝ} (hC : 0 < C)
    (hCE : η₁ ^ 2 - P.c * η₁ * Real.exp (P.r₁ * η₁) - P.δ * Real.exp (P.r₁ * η₁) = 0)
    (h_eq : ∀ {x : ℝ}, x < -T → φ x = C * Real.exp (η₁ * x)) (ht : t < -T - P.r₁) :
    0 < nicholsonWaveEval P φ (deriv (deriv φ) t) t := by
  have ht0 : t < -T := by linarith [P.r₁_pos]
  have ht1 : t + P.r₁ < -T := by linarith
  have ht2 : t + (P.r₁ - P.r₂) < -T := by linarith [P.r₂_pos]
  have hasd : ∀ {x : ℝ}, x < -T → HasDerivAt φ (C * η₁ * Real.exp (η₁ * x)) x := fun {x} hx ↦
    (by convert ((by simpa using (hasDerivAt_id x).const_mul η₁ :
        HasDerivAt (fun y : ℝ ↦ η₁ * y) η₁ x).exp.const_mul C) using 1; ring :
      HasDerivAt (fun y ↦ C * Real.exp (η₁ * y)) _ x).congr_of_eventuallyEq <| by
        filter_upwards [Iio_mem_nhds hx] with y hy; exact h_eq hy
  have hd_eq : ∀ {x : ℝ}, x < -T → deriv φ x = C * η₁ * Real.exp (η₁ * x) :=
    fun hx ↦ (hasd hx).deriv
  have hdd : deriv (deriv φ) t = C * η₁ ^ 2 * Real.exp (η₁ * t) :=
    ((by convert ((by simpa using (hasDerivAt_id t).const_mul η₁ :
        HasDerivAt (fun y : ℝ ↦ η₁ * y) η₁ t).exp.const_mul (C * η₁)) using 1; ring :
      HasDerivAt (fun y ↦ C * η₁ * Real.exp (η₁ * y)) _ t).congr_of_eventuallyEq <| by
        filter_upwards [Iio_mem_nhds ht0] with x hx; exact hd_eq hx).deriv
  have hexp : Real.exp (η₁ * (t + P.r₁)) = Real.exp (η₁ * t) * Real.exp (P.r₁ * η₁) := by
    rw [← Real.exp_add]; ring_nf
  rw [nicholsonWaveEval_apply, hdd, hd_eq ht1, h_eq ht1, h_eq ht2,
    show C * η₁ ^ 2 * Real.exp (η₁ * t) - P.c * (C * η₁ * Real.exp (η₁ * (t + P.r₁))) -
        P.δ * (C * Real.exp (η₁ * (t + P.r₁))) =
      (C * Real.exp (η₁ * t)) * (η₁ ^ 2 - P.c * η₁ * Real.exp (P.r₁ * η₁) -
        P.δ * Real.exp (P.r₁ * η₁)) by rw [hexp]; ring, hCE, mul_zero, zero_add]
  exact mul_pos (mul_pos P.hp (mul_pos hC (Real.exp_pos _))) (Real.exp_pos _)

/-- Whenever `η₁` solves the characteristic equation `(CE)`, on `t < -T - P.r₁` the literal
and scaled exponential tails strictly satisfy `nicholsonWaveEval > 0` (contradicting the
quasi-upper solution inequality `≤ 0`). -/
theorem underlinePhiLit_waveEval_pos_left (P : Params) {η₁ T t : ℝ}
    (hCE : η₁ ^ 2 - P.c * η₁ * Real.exp (P.r₁ * η₁) - P.δ * Real.exp (P.r₁ * η₁) = 0)
    (ht : t < -T - P.r₁) :
    0 < nicholsonWaveEval P (underlinePhiLit η₁ T)
        (deriv (deriv (underlinePhiLit η₁ T)) t) t ∧
      0 < nicholsonWaveEval P (underlinePhiLitScaled P η₁ T)
        (deriv (deriv (underlinePhiLitScaled P η₁ T)) t) t :=
  ⟨exp_tail_waveEval_pos P (C := 1 / 4) (by norm_num) hCE
    (fun hx ↦ by rw [underlinePhiLit_apply, pw_lt hx]; ring) ht,
   exp_tail_waveEval_pos P (C := P.Uₑ / 4) (div_pos P.Uₑ_pos (by norm_num)) hCE
    (fun hx ↦ by rw [underlinePhiLitScaled_apply, underlinePhiLit_apply, pw_lt hx]; ring) ht⟩

end

end Papers.arxiv_2304_04847
