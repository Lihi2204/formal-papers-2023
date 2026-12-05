module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.HaldaneChernFormula

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Transfer
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2311_00918.SpectralProjections
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Haldane Bulk Conductances (`-1` and `+1`) and Verification of Assumption 1

This module evaluates the Haldane Berry curvature integral to $-4\pi$ by single-puncture
Stokes/FTC around the unique stereographic singularity $\mathbf{t}_+ = (1/3, -1/3)$, deduces
$\sigma(H_+, 0) = -1$, constructs the coordinate-swap unitary conjugation mapping $H_+$ to $H_-$
and exchanging $\Lambda_1 \leftrightarrow \Lambda_2$ to obtain $\sigma(H_-, 0) = 1$, and verifies
`Assumption1` for both the unscaled ($\nu \in (0, 1/4]$) and uniformly rescaled ($\nu \in (0, 1]$)
Haldane bulk pairs under standard Lean axioms.

## Main declarations

- `integral_torusUnitBox_haldane_berry`, `bulkConductance_haldaneHPos`: single-puncture FTC
  evaluation giving $\int_{[-1/2, 1/2]^2} \mathbf{n}_s \cdot (\partial_1 \mathbf{n}_s \times
  \partial_2 \mathbf{n}_s) = -4\pi$ and $\sigma(H_+, 0) = -1$ for $s \in (0, 1]$.
- `swapCoordsEquiv`, `swapCoordsEquiv_conj_haldaneH0`, `swapCoordsEquiv_conj_haldaneS`,
  `swapCoordsEquiv_conj_haldaneHPos`, `swapCoordsEquiv_conj_switchOp₁`,
  `swapCoordsEquiv_conj_switchOp₂`: coordinate-swap unitary symmetry $(x_1, x_2) \mapsto
  (x_2, x_1)$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^2)$.
- `mem_traceClass_bulkConductanceOp_haldaneHNeg`, `bulkConductance_haldaneHNeg_eq_neg`,
  `bulkConductance_haldaneHNeg`: trace-class membership and $\sigma(H_-, 0) = 1$.
- `bulkConductance_smul_haldaneHPos`, `bulkConductance_smul_haldaneHNeg`, `assumption1_haldane`,
  `assumption1_haldane_scaled`: positive scaling invariance and verification of `Assumption1` for
  all $\nu \in (0, 1/4]$ (unscaled) and $\nu \in (0, 1]$ (scaled by `haldaneScale ν`).

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`, Section 5,
`\label{thm:3}` verification of `\label{a1}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace lp Matrix

private abbrev R2 := Fin 2 → ℝ

/-! ### 1. Unique Stereographic Singularity and Smooth Gauge Potential -/

private def tPlus : R2 := ![1 / 3, -1 / 3]
private def iccUnitBox : Set R2 := Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)

private lemma two_pi_smul_tPlus : (2 * Real.pi) • tPlus = diracPointPlus := by
  ext i; fin_cases i <;> simp [tPlus, diracPointPlus_def] <;> ring

private lemma two_pi_smul_mem_Icc_pi {t : R2} (ht : t ∈ iccUnitBox) (i : Fin 2) :
    ((2 * Real.pi) • t) i ∈ Set.Icc (-Real.pi) Real.pi := by
  have hi := ht i trivial; rw [Pi.smul_apply, smul_eq_mul]
  constructor <;> nlinarith [Real.pi_pos, hi.1, hi.2]

private lemma haldaneD_zero (s : ℝ) (ξ : R2) : haldaneD s ξ 0 = (haldaneOmega ξ).re := by
  simp [haldaneD_def]

private lemma haldaneD_one (s : ℝ) (ξ : R2) : haldaneD s ξ 1 = (haldaneOmega ξ).im := by
  simp [haldaneD_def]

private lemma haldaneD_two (s : ℝ) (ξ : R2) : haldaneD s ξ 2 = -2 * s * haldaneEta ξ := by
  simp [haldaneD_def]

private lemma haldaneLambda_add_d2_eq_zero_iff {s : ℝ} (hs : s ∈ Set.Ioc 0 1) {t : R2}
    (ht : t ∈ iccUnitBox) :
    haldaneLambda s ((2 * Real.pi) • t) + haldaneD s ((2 * Real.pi) • t) 2 = 0 ↔ t = tPlus := by
  let ξ := (2 * Real.pi) • t
  have hlam : haldaneLambda s ξ = Real.sqrt (haldaneD s ξ 2 ^ 2 + ‖haldaneOmega ξ‖ ^ 2) := by
    rw [haldaneLambda_def, haldaneD_two]; ring_nf
  constructor
  · intro hz
    have hneg : haldaneLambda s ξ = -haldaneD s ξ 2 := eq_neg_of_add_eq_zero_left hz
    have hle : haldaneD s ξ 2 ≤ 0 := by
      linarith [Real.sqrt_nonneg (haldaneD s ξ 2 ^ 2 + ‖haldaneOmega ξ‖ ^ 2), hlam]
    have hsq : haldaneD s ξ 2 ^ 2 + ‖haldaneOmega ξ‖ ^ 2 = haldaneD s ξ 2 ^ 2 := by
      have := congrArg (· ^ 2) hneg
      rwa [hlam, Real.sq_sqrt (by positivity), neg_sq] at this
    have hω0 : haldaneOmega ξ = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
    rcases (haldaneOmega_eq_zero_iff (two_pi_smul_mem_Icc_pi ht)).1 hω0 with h | h
    · ext i; exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (by simpa using congrFun (h.trans two_pi_smul_tPlus.symm) i)
    · exfalso; have hη : haldaneEta ξ = -(3 * Real.sqrt 3 / 2) := by
        dsimp [ξ]; rw [h, haldaneEta_diracPointMinus]
      rw [haldaneD_two, hη] at hle
      nlinarith [hs.1, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  · rintro rfl; rw [two_pi_smul_tPlus, haldaneLambda_def, haldaneOmega_diracPointPlus, norm_zero,
      zero_pow two_ne_zero, add_zero, haldaneD_two, haldaneEta_diracPointPlus,
      Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two hs.1.le) (by positivity))]; ring

private lemma one_add_haldaneUnitVec_two_pos {s : ℝ} (hs : s ∈ Set.Ioc 0 1) {t : R2}
    (ht : t ∈ iccUnitBox) (htp : t ≠ tPlus) : 0 < 1 + haldaneUnitVec s t 2 := by
  have hlam := haldaneLambda_pos_of_mem hs ((2 * Real.pi) • t)
  have hge : 0 ≤ haldaneLambda s ((2 * Real.pi) • t) + haldaneD s ((2 * Real.pi) • t) 2 := by
    have h1 : |haldaneD s ((2 * Real.pi) • t) 2| ≤ haldaneLambda s ((2 * Real.pi) • t) := by
      rw [← Real.sqrt_sq_eq_abs, haldaneLambda_def, haldaneD_two,
        show (-2 * s * haldaneEta ((2 * Real.pi) • t)) ^ 2 =
          (2 * s * haldaneEta ((2 * Real.pi) • t)) ^ 2 by ring]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    linarith [neg_le_abs (haldaneD s ((2 * Real.pi) • t) 2)]
  have hsum : 0 < haldaneLambda s ((2 * Real.pi) • t) + haldaneD s ((2 * Real.pi) • t) 2 :=
    lt_of_le_of_ne hge (fun h ↦ htp ((haldaneLambda_add_d2_eq_zero_iff hs ht).1 h.symm))
  rw [show 1 + haldaneUnitVec s t 2 = (haldaneLambda s ((2 * Real.pi) • t) +
      haldaneD s ((2 * Real.pi) • t) 2) / haldaneLambda s ((2 * Real.pi) • t) by
    rw [haldaneUnitVec_def, Pi.smul_apply, smul_eq_mul]; field_simp [hlam.ne']]; positivity

private def gaugeB (s : ℝ) (j : Fin 2) (t : R2) : ℝ :=
  (haldaneUnitVec s t 0 * haldaneUnitVecDeriv s j t 1 -
    haldaneUnitVec s t 1 * haldaneUnitVecDeriv s j t 0) / (1 + haldaneUnitVec s t 2)

private lemma gaugeB_add_int (s : ℝ) (j : Fin 2) (t : R2) (m : Fin 2 → ℤ) :
    gaugeB s j (t + fun i ↦ (m i : ℝ)) = gaugeB s j t := by
  have hf : fderiv ℝ (haldaneUnitVec s) (t + fun i ↦ (m i : ℝ)) =
      fderiv ℝ (haldaneUnitVec s) t := by
    rw [← fderiv_comp_add_right (fun i ↦ (m i : ℝ))]
    congr 1; exact funext fun x ↦ haldaneUnitVec_add_int s x m
  simp only [gaugeB, haldaneUnitVecDeriv_def, hf, haldaneUnitVec_add_int]

private lemma contDiff_haldaneUnitVecDeriv {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (j : Fin 2) :
    ContDiff ℝ ⊤ (haldaneUnitVecDeriv s j) := by
  have h1 : ContDiff ℝ ⊤ (fderiv ℝ (haldaneUnitVec s)) :=
    (contDiff_haldaneUnitVec hs).fderiv_right (m := ⊤) (by simp)
  simpa only [funext (haldaneUnitVecDeriv_def s j)] using h1.clm_apply contDiff_const

private lemma contDiffAt_gaugeB {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (j : Fin 2) {t : R2}
    (ht : t ∈ iccUnitBox) (htp : t ≠ tPlus) : ContDiffAt ℝ ⊤ (gaugeB s j) t := by
  let p := fun k : Fin 3 ↦ proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  have hn (k : Fin 3) := ((p k).contDiff.comp (contDiff_haldaneUnitVec hs)).contDiffAt (x := t)
  have hd (k : Fin 3) :=
    ((p k).contDiff.comp (contDiff_haldaneUnitVecDeriv hs j)).contDiffAt (x := t)
  exact (((hn 0).mul (hd 1)).sub ((hn 1).mul (hd 0))).div (contDiffAt_const.add (hn 2))
    (one_add_haldaneUnitVec_two_pos hs ht htp).ne'

private lemma hasFDerivAt_haldaneUnitVec_comp {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (k : Fin 3)
    (t : R2) : HasFDerivAt (fun x : R2 ↦ haldaneUnitVec s x k)
      ((proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp (fderiv ℝ (haldaneUnitVec s) t)) t :=
  (proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp t
    ((contDiff_haldaneUnitVec hs).differentiable (by simp) t).hasFDerivAt

private lemma haldaneUnitVecDeriv_comp {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (j : Fin 2) (k : Fin 3)
    (t : R2) :
    haldaneUnitVecDeriv s j t k = fderiv ℝ (fun x ↦ haldaneUnitVec s x k) t (Pi.single j 1) := by
  rw [haldaneUnitVecDeriv_def, (hasFDerivAt_haldaneUnitVec_comp hs k t).fderiv]; rfl

private lemma deriv_haldaneUnitVec_dot {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (j : Fin 2) (t : R2) :
    haldaneUnitVec s t 0 * haldaneUnitVecDeriv s j t 0 +
      haldaneUnitVec s t 1 * haldaneUnitVecDeriv s j t 1 +
      haldaneUnitVec s t 2 * haldaneUnitVecDeriv s j t 2 = 0 := by
  have hc (k : Fin 3) := hasFDerivAt_haldaneUnitVec_comp hs k t
  have hsq := (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  have hzero : HasFDerivAt (fun x : R2 ↦ haldaneUnitVec s x 0 ^ 2 + haldaneUnitVec s x 1 ^ 2 +
      haldaneUnitVec s x 2 ^ 2) (0 : R2 →L[ℝ] ℝ) t :=
    (hasFDerivAt_const (1 : ℝ) t).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simpa [dotProduct, Fin.sum_univ_three, sq] using dotProduct_haldaneUnitVec_self hs x)
  have hap := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (Pi.single j 1)) (hsq.unique hzero)
  simp only [add_apply, smul_apply, comp_apply, proj_apply, smul_eq_mul, zero_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ← haldaneUnitVecDeriv_def] at hap
  linarith

private lemma haldaneUnitVecDeriv_comm {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (k : Fin 3) (t : R2) :
    fderiv ℝ (fun y : R2 ↦ haldaneUnitVecDeriv s 0 y k) t (Pi.single 1 1) =
      fderiv ℝ (fun y : R2 ↦ haldaneUnitVecDeriv s 1 y k) t (Pi.single 0 1) := by
  have hc : ContDiffAt ℝ ⊤ (fun y : R2 ↦ haldaneUnitVec s y k) t :=
    ((proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.comp
      (contDiff_haldaneUnitVec hs)).contDiffAt
  rw [funext (haldaneUnitVecDeriv_comp hs 0 k), funext (haldaneUnitVecDeriv_comp hs 1 k)]
  exact TauCeti.fderiv_fderiv_apply_comm hc (by simp) (Pi.single 0 1) (Pi.single 1 1)

private lemma hasDerivAt_axis0 (f : R2 → ℝ) (t : R2) (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun x : ℝ ↦ f ![x, t 1]) (fderiv ℝ f t (Pi.single 0 1)) (t 0) := by
  have ht : ![t 0, t 1] = t := by ext i; fin_cases i <;> rfl
  exact (by rw [ht]; exact hf.hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f t) ![t 0, t 1]).comp_hasDerivAt (t 0) (hasDerivAt_pi.2 fun i ↦ by
      fin_cases i <;> [simpa using hasDerivAt_id' (t 0); simpa using hasDerivAt_const (t 0) (t 1)])

private lemma hasDerivAt_axis1 (f : R2 → ℝ) (t : R2) (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun y : ℝ ↦ f ![t 0, y]) (fderiv ℝ f t (Pi.single 1 1)) (t 1) := by
  have ht : ![t 0, t 1] = t := by ext i; fin_cases i <;> rfl
  exact (by rw [ht]; exact hf.hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f t) ![t 0, t 1]).comp_hasDerivAt (t 1) (hasDerivAt_pi.2 fun i ↦ by
      fin_cases i <;> [simpa using hasDerivAt_const (t 1) (t 0); simpa using hasDerivAt_id' (t 1)])

private lemma fderiv_gaugeB_axis {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (j a : Fin 2) {t : R2}
    (ht : t ∈ iccUnitBox) (htp : t ≠ tPlus) :
    fderiv ℝ (gaugeB s j) t (Pi.single a 1) =
      (((1 + haldaneUnitVec s t 2) *
          (haldaneUnitVecDeriv s a t 0 * haldaneUnitVecDeriv s j t 1 +
            haldaneUnitVec s t 0 *
              fderiv ℝ (fun y ↦ haldaneUnitVecDeriv s j y 1) t (Pi.single a 1) -
            (haldaneUnitVecDeriv s a t 1 * haldaneUnitVecDeriv s j t 0 +
              haldaneUnitVec s t 1 *
                fderiv ℝ (fun y ↦ haldaneUnitVecDeriv s j y 0) t (Pi.single a 1))) -
          (haldaneUnitVec s t 0 * haldaneUnitVecDeriv s j t 1 -
            haldaneUnitVec s t 1 * haldaneUnitVecDeriv s j t 0) *
            haldaneUnitVecDeriv s a t 2)) / (1 + haldaneUnitVec s t 2) ^ 2 := by
  have hn (k : Fin 3) := hasFDerivAt_haldaneUnitVec_comp hs k t
  have hd (k : Fin 3) : HasFDerivAt (fun y : R2 ↦ haldaneUnitVecDeriv s j y k)
      (fderiv ℝ (fun y ↦ haldaneUnitVecDeriv s j y k) t) t :=
    (((proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.comp
      (contDiff_haldaneUnitVecDeriv hs j)).differentiable (by simp) t).hasFDerivAt
  have hpos := (one_add_haldaneUnitVec_two_pos hs ht htp).ne'
  have hdiv : HasFDerivAt (gaugeB s j) _ t :=
    ((((hn 0).mul (hd 1)).sub ((hn 1).mul (hd 0))).mul ((hasFDerivAt_inv hpos).comp t
      ((hasFDerivAt_const (1 : ℝ) t).add (hn 2)))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [gaugeB, div_eq_mul_inv])
  have hB := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (Pi.single a 1)) hdiv.fderiv
  simp only [add_apply, sub_apply, smul_apply, comp_apply, proj_apply, toSpanSingleton_apply,
    smul_eq_mul, Function.comp_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply,
    ← haldaneUnitVecDeriv_def, zero_add] at hB
  rw [hB]; field_simp [hpos]; ring

private def berryIntegrand (s : ℝ) (t : R2) : ℝ :=
  haldaneUnitVec s t ⬝ᵥ (haldaneUnitVecDeriv s 0 t ⨯₃ haldaneUnitVecDeriv s 1 t)

private lemma curl_gaugeB_eq_berry {s : ℝ} (hs : s ∈ Set.Ioc 0 1) {t : R2} (ht : t ∈ iccUnitBox)
    (htp : t ≠ tPlus) :
    fderiv ℝ (gaugeB s 1) t (Pi.single 0 1) - fderiv ℝ (gaugeB s 0) t (Pi.single 1 1) =
      berryIntegrand s t := by
  have hpos := one_add_haldaneUnitVec_two_pos hs ht htp
  have hunit : haldaneUnitVec s t 0 ^ 2 + haldaneUnitVec s t 1 ^ 2 +
      haldaneUnitVec s t 2 ^ 2 - 1 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using
      sub_eq_zero.2 (dotProduct_haldaneUnitVec_self hs t)
  rw [fderiv_gaugeB_axis hs 1 0 ht htp, fderiv_gaugeB_axis hs 0 1 ht htp,
    haldaneUnitVecDeriv_comm hs 0 t, haldaneUnitVecDeriv_comm hs 1 t,
    berryIntegrand, cross_apply, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]; field_simp [hpos.ne']
  linear_combination (2 + haldaneUnitVec s t 2) *
    (-(haldaneUnitVecDeriv s 0 t 0 * haldaneUnitVecDeriv s 1 t 1 -
        haldaneUnitVecDeriv s 0 t 1 * haldaneUnitVecDeriv s 1 t 0) * hunit +
      (haldaneUnitVec s t 0 * haldaneUnitVecDeriv s 1 t 1 -
        haldaneUnitVec s t 1 * haldaneUnitVecDeriv s 1 t 0) * deriv_haldaneUnitVec_dot hs 0 t -
      (haldaneUnitVec s t 0 * haldaneUnitVecDeriv s 0 t 1 -
        haldaneUnitVec s t 1 * haldaneUnitVecDeriv s 0 t 0) * deriv_haldaneUnitVec_dot hs 1 t)

/-! ### 2. Punctured Square Decomposition and `ε → 0⁺` Boundary Limit -/

private lemma period_x (s : ℝ) (j : Fin 2) (y : ℝ) :
    gaugeB s j ![1 / 2, y] = gaugeB s j ![-1 / 2, y] := by
  simpa [show (![-1 / 2, y] : R2) + (fun i : Fin 2 ↦ ((![(1 : ℤ), 0] i : ℤ) : ℝ)) = ![1 / 2, y]
    from by ext i; fin_cases i <;> simp; norm_num] using gaugeB_add_int s j ![-1 / 2, y] ![1, 0]

private lemma period_y (s : ℝ) (j : Fin 2) (x : ℝ) :
    gaugeB s j ![x, 1 / 2] = gaugeB s j ![x, -1 / 2] := by
  simpa [show (![x, -1 / 2] : R2) + (fun i : Fin 2 ↦ ((![(0 : ℤ), 1] i : ℤ) : ℝ)) = ![x, 1 / 2]
    from by ext i; fin_cases i <;> simp; norm_num] using gaugeB_add_int s j ![x, -1 / 2] ![0, 1]

private lemma mem_iccUnitBox_of_Icc {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : -1 / 2 ≤ u₁) (hu₂ : u₂ ≤ 1 / 2)
    (hv₁ : -1 / 2 ≤ v₁) (hv₂ : v₂ ≤ 1 / 2) {x y : ℝ} (hx : x ∈ Set.Icc u₁ u₂)
    (hy : y ∈ Set.Icc v₁ v₂) : ![x, y] ∈ iccUnitBox := fun i _ ↦ by
  fin_cases i <;> simp <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma contOn_gaugeB_seg {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (j : Fin 2) {γ : ℝ → R2}
    (hγc : Continuous γ) {a b : ℝ} (hγm : ∀ r ∈ Set.Icc a b, γ r ∈ iccUnitBox ∧ γ r ≠ tPlus) :
    ContinuousOn (fun r ↦ gaugeB s j (γ r)) (Set.Icc a b) := fun r hr ↦
  ((contDiffAt_gaugeB hs j (hγm r hr).1 (hγm r hr).2).continuousAt.comp
    (hγc.continuousAt (x := r))).continuousWithinAt

private lemma contOn_fderiv_gaugeB {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (j a : Fin 2) {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : -1 / 2 ≤ u₁) (hu₂ : u₂ ≤ 1 / 2) (hv₁ : -1 / 2 ≤ v₁) (hv₂ : v₂ ≤ 1 / 2)
    (havoid : ∀ p : ℝ × ℝ, p ∈ Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂ → ![p.1, p.2] ≠ tPlus) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (gaugeB s j) ![p.1, p.2] (Pi.single a 1))
      (Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂) := fun p hp ↦
  ((((contDiffAt_gaugeB hs j (mem_iccUnitBox_of_Icc hu₁ hu₂ hv₁ hv₂ hp.1 hp.2)
    (havoid p hp)).fderiv_right (m := ⊤) (by simp)).clm_apply
    (contDiffAt_const (c := (Pi.single a (1 : ℝ) : R2)))).continuousAt.comp
    (f := fun q : ℝ × ℝ ↦ ![q.1, q.2])
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop).continuousAt).continuousWithinAt

private lemma integrableOn_fderiv_gaugeB {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (j a : Fin 2)
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : -1 / 2 ≤ u₁) (hu₂ : u₂ ≤ 1 / 2) (hv₁ : -1 / 2 ≤ v₁) (hv₂ : v₂ ≤ 1 / 2)
    (havoid : ∀ p : ℝ × ℝ, p ∈ Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂ → ![p.1, p.2] ≠ tPlus) :
    IntegrableOn (fun p : ℝ × ℝ ↦ fderiv ℝ (gaugeB s j) ![p.1, p.2] (Pi.single a 1))
      (Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂) :=
  ((contOn_fderiv_gaugeB hs j a hu₁ hu₂ hv₁ hv₂ havoid).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma rect_integral_deriv_x {s : ℝ} (hs : s ∈ Set.Ioc 0 1) {u₁ u₂ v₁ v₂ : ℝ}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (hu₁ : -1 / 2 ≤ u₁) (hu₂ : u₂ ≤ 1 / 2)
    (hv₁ : -1 / 2 ≤ v₁) (hv₂ : v₂ ≤ 1 / 2)
    (havoid : ∀ p : ℝ × ℝ, p ∈ Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂ → ![p.1, p.2] ≠ tPlus) :
    ∫ p : ℝ × ℝ in Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂,
        fderiv ℝ (gaugeB s 1) ![p.1, p.2] (Pi.single 0 1) =
      (∫ y in v₁..v₂, gaugeB s 1 ![u₂, y]) - ∫ y in v₁..v₂, gaugeB s 1 ![u₁, y] := by
  have hcont := contOn_fderiv_gaugeB hs 1 0 hu₁ hu₂ hv₁ hv₂ havoid
  have hi_swap : IntegrableOn (fun q : ℝ × ℝ ↦ fderiv ℝ (gaugeB s 1) ![q.2, q.1] (Pi.single 0 1))
      (Set.Ioc v₁ v₂ ×ˢ Set.Ioc u₁ u₂) (volume.prod volume) := by
    have hcomp : ContinuousOn (fun q : ℝ × ℝ ↦ fderiv ℝ (gaugeB s 1) ![q.2, q.1] (Pi.single 0 1))
        (Set.Icc v₁ v₂ ×ˢ Set.Icc u₁ u₂) :=
      hcont.comp continuous_swap.continuousOn (fun _ hq ↦ ⟨hq.2, hq.1⟩)
    exact Measure.volume_eq_prod ℝ ℝ ▸ (hcomp.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Set.Ioc u₁ u₂) (Set.Ioc v₁ v₂)]
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  rw [setIntegral_prod _ hi_swap, ← intervalIntegral.integral_of_le hv]
  have hsub : (∫ y in v₁..v₂, ∫ x in Set.Ioc u₁ u₂,
      fderiv ℝ (gaugeB s 1) ![x, y] (Pi.single 0 1)) =
      ∫ y in v₁..v₂, (gaugeB s 1 ![u₂, y] - gaugeB s 1 ![u₁, y]) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hv] at hy; rw [← intervalIntegral.integral_of_le hu]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ gaugeB s 1 ![x, y])
      (fun x hx ↦ hasDerivAt_axis0 (gaugeB s 1) ![x, y] ((contDiffAt_gaugeB hs 1
        (mem_iccUnitBox_of_Icc hu₁ hu₂ hv₁ hv₂ (Set.uIcc_of_le hu ▸ hx) hy)
        (havoid (x, y) ⟨Set.uIcc_of_le hu ▸ hx, hy⟩)).differentiableAt (by simp)))
      ((hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, hy⟩).intervalIntegrable_of_Icc hu)
  have hig (u₀ : ℝ) (hu₀ : u₀ ∈ Set.Icc u₁ u₂) :
      IntervalIntegrable (fun y ↦ gaugeB s 1 ![u₀, y]) volume v₁ v₂ :=
    (contOn_gaugeB_seg hs 1 (continuous_pi fun i ↦ by fin_cases i <;> fun_prop) fun y hy ↦
      ⟨mem_iccUnitBox_of_Icc hu₁ hu₂ hv₁ hv₂ hu₀ hy,
        havoid (u₀, y) ⟨hu₀, hy⟩⟩).intervalIntegrable_of_Icc hv
  exact hsub.trans (intervalIntegral.integral_sub (hig u₂ ⟨hu, le_rfl⟩) (hig u₁ ⟨le_rfl, hu⟩))

private lemma rect_integral_deriv_y {s : ℝ} (hs : s ∈ Set.Ioc 0 1) {u₁ u₂ v₁ v₂ : ℝ}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (hu₁ : -1 / 2 ≤ u₁) (hu₂ : u₂ ≤ 1 / 2)
    (hv₁ : -1 / 2 ≤ v₁) (hv₂ : v₂ ≤ 1 / 2)
    (havoid : ∀ p : ℝ × ℝ, p ∈ Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂ → ![p.1, p.2] ≠ tPlus) :
    ∫ p : ℝ × ℝ in Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂,
        fderiv ℝ (gaugeB s 0) ![p.1, p.2] (Pi.single 1 1) =
      (∫ x in u₁..u₂, gaugeB s 0 ![x, v₂]) - ∫ x in u₁..u₂, gaugeB s 0 ![x, v₁] := by
  have hcont := contOn_fderiv_gaugeB hs 0 1 hu₁ hu₂ hv₁ hv₂ havoid
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (Measure.volume_eq_prod ℝ ℝ ▸ integrableOn_fderiv_gaugeB hs 0 1 hu₁ hu₂ hv₁ hv₂ havoid),
    ← intervalIntegral.integral_of_le hu]
  have hsub : (∫ x in u₁..u₂, ∫ y in Set.Ioc v₁ v₂,
      fderiv ℝ (gaugeB s 0) ![x, y] (Pi.single 1 1)) =
      ∫ x in u₁..u₂, (gaugeB s 0 ![x, v₂] - gaugeB s 0 ![x, v₁]) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hu] at hx; rw [← intervalIntegral.integral_of_le hv]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ gaugeB s 0 ![x, y])
      (fun y hy ↦ hasDerivAt_axis1 (gaugeB s 0) ![x, y] ((contDiffAt_gaugeB hs 0
        (mem_iccUnitBox_of_Icc hu₁ hu₂ hv₁ hv₂ hx (Set.uIcc_of_le hv ▸ hy))
        (havoid (x, y) ⟨hx, Set.uIcc_of_le hv ▸ hy⟩)).differentiableAt (by simp)))
      ((hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hx, hy⟩).intervalIntegrable_of_Icc hv)
  have hig (v₀ : ℝ) (hv₀ : v₀ ∈ Set.Icc v₁ v₂) :
      IntervalIntegrable (fun x ↦ gaugeB s 0 ![x, v₀]) volume u₁ u₂ :=
    (contOn_gaugeB_seg hs 0 (continuous_pi fun i ↦ by fin_cases i <;> fun_prop) fun x hx ↦
      ⟨mem_iccUnitBox_of_Icc hu₁ hu₂ hv₁ hv₂ hx hv₀,
        havoid (x, v₀) ⟨hx, hv₀⟩⟩).intervalIntegrable_of_Icc hu
  exact hsub.trans (intervalIntegral.integral_sub (hig v₂ ⟨hv, le_rfl⟩) (hig v₁ ⟨le_rfl, hv⟩))

private lemma continuous_berryIntegrand {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    Continuous (berryIntegrand s) := by
  have hn (k : Fin 3) := (continuous_apply k).comp (contDiff_haldaneUnitVec hs).continuous
  have hd (j : Fin 2) (k : Fin 3) :=
    (continuous_apply k).comp (contDiff_haldaneUnitVecDeriv hs j).continuous
  change Continuous fun t ↦
    haldaneUnitVec s t ⬝ᵥ (haldaneUnitVecDeriv s 0 t ⨯₃ haldaneUnitVecDeriv s 1 t)
  simp_rw [cross_apply, Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]; fun_prop

private lemma integral_punctured_square_eq_boundary {s ε : ℝ} (hs : s ∈ Set.Ioc 0 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 12) :
    let a := 1 / 3 - ε; let b := 1 / 3 + ε; let c := -1 / 3 - ε; let d := -1 / 3 + ε
    let Qp := Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
    let Bp := Set.Ioc a b ×ˢ Set.Ioc c d
    (∫ p in Qp, berryIntegrand s ![p.1, p.2]) - (∫ p in Bp, berryIntegrand s ![p.1, p.2]) =
      (∫ y in c..d, gaugeB s 1 ![a, y]) - (∫ y in c..d, gaugeB s 1 ![b, y]) +
        (∫ x in a..b, gaugeB s 0 ![x, d]) - ∫ x in a..b, gaugeB s 0 ![x, c] := by
  intro a b c d Qp Bp
  let f (p : ℝ × ℝ) : ℝ := berryIntegrand s ![p.1, p.2]
  change (∫ p in Qp, f p) - (∫ p in Bp, f p) = _
  let I12 := Set.Ioc (-1 / 2 : ℝ) (1 / 2)
  have ⟨ha, hab, hb⟩ : -1 / 2 ≤ a ∧ a ≤ b ∧ b ≤ 1 / 2 :=
    ⟨by dsimp [a]; linarith, by dsimp [a, b]; linarith, by dsimp [b]; linarith⟩
  have ⟨hc, hcd, hd⟩ : -1 / 2 ≤ c ∧ c ≤ d ∧ d ≤ 1 / 2 :=
    ⟨by dsimp [c]; linarith, by dsimp [c, d]; linarith, by dsimp [d]; linarith⟩
  have hC_int : IntegrableOn f Qp :=
    (((continuous_berryIntegrand hs).comp (continuous_pi fun i ↦ by
      fin_cases i <;> fun_prop)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hR {u₁ u₂ v₁ v₂ : ℝ} (hu1 : -1 / 2 ≤ u₁) (hu2 : u₂ ≤ 1 / 2)
      (hv1 : -1 / 2 ≤ v₁) (hv2 : v₂ ≤ 1 / 2) : IntegrableOn f (Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂) :=
    hC_int.mono_set (Set.prod_mono (Set.Ioc_subset_Ioc hu1 hu2) (Set.Ioc_subset_Ioc hv1 hv2))
  have hm {x₁ x₂ y₁ y₂ : ℝ} : MeasurableSet (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hux {x₁ x₂ x₃ y₁ y₂ : ℝ} (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃)
      (hi : IntegrableOn f (Set.Ioc x₁ x₃ ×ˢ Set.Ioc y₁ y₂)) :
      (∫ p in Set.Ioc x₁ x₃ ×ˢ Set.Ioc y₁ y₂, f p) =
        (∫ p in Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂, f p) +
        ∫ p in Set.Ioc x₂ x₃ ×ˢ Set.Ioc y₁ y₂, f p := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc h12 h23, Set.union_prod,
      setIntegral_union (Set.disjoint_prod.2 (.inl (Set.Ioc_disjoint_Ioc_of_le le_rfl))) hm
        (hi.mono_set (Set.prod_mono (Set.Ioc_subset_Ioc_right h23) le_rfl))
        (hi.mono_set (Set.prod_mono (Set.Ioc_subset_Ioc_left h12) le_rfl))]
  have huy {x₁ x₂ y₁ y₂ y₃ : ℝ} (h12 : y₁ ≤ y₂) (h23 : y₂ ≤ y₃)
      (hi : IntegrableOn f (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₃)) :
      (∫ p in Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₃, f p) =
        (∫ p in Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂, f p) +
        ∫ p in Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₂ y₃, f p := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc h12 h23, Set.prod_union,
      setIntegral_union (Set.disjoint_prod.2 (.inr (Set.Ioc_disjoint_Ioc_of_le le_rfl))) hm
        (hi.mono_set (Set.prod_mono le_rfl (Set.Ioc_subset_Ioc_right h23)))
        (hi.mono_set (Set.prod_mono le_rfl (Set.Ioc_subset_Ioc_left h12)))]
  have hsplit_Q : (∫ p in Qp, f p) - ∫ p in Bp, f p =
      (∫ p in Set.Ioc (-1 / 2 : ℝ) a ×ˢ I12, f p) + (∫ p in Set.Ioc b (1 / 2) ×ˢ I12, f p) +
        (∫ p in Set.Ioc a b ×ˢ Set.Ioc (-1 / 2 : ℝ) c, f p) +
        ∫ p in Set.Ioc a b ×ˢ Set.Ioc d (1 / 2), f p := by
    have s1 := hux ha (hab.trans hb) hC_int
    have s2 := hux hab hb (hR ha le_rfl le_rfl le_rfl)
    have s3 := huy hc (hcd.trans hd) (hR ha hb le_rfl le_rfl)
    have s4 := huy hcd hd (hR ha hb hc le_rfl)
    dsimp only [Qp, Bp, I12] at s1 s2 s3 s4 ⊢; linarith
  have hav_x {u₁ u₂ v₁ v₂ : ℝ} (hx : ∀ x ∈ Set.Icc u₁ u₂, x < 1 / 3 ∨ 1 / 3 < x) :
      ∀ p : ℝ × ℝ, p ∈ Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂ → ![p.1, p.2] ≠ tPlus := fun p hp h ↦ by
    have h0 : p.1 = 1 / 3 := by simpa [tPlus] using congrFun h 0
    rcases hx p.1 hp.1 with hl | hr <;> linarith
  have hav_y {u₁ u₂ v₁ v₂ : ℝ} (hy : ∀ y ∈ Set.Icc v₁ v₂, y < -1 / 3 ∨ -1 / 3 < y) :
      ∀ p : ℝ × ℝ, p ∈ Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂ → ![p.1, p.2] ≠ tPlus := fun p hp h ↦ by
    have h1 : p.2 = -1 / 3 := by simpa [tPlus] using congrFun h 1
    rcases hy p.2 hp.2 with hl | hr <;> linarith
  have hrect {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : -1 / 2 ≤ u₁) (hu₂ : u₂ ≤ 1 / 2)
      (hv₁ : -1 / 2 ≤ v₁) (hv₂ : v₂ ≤ 1 / 2)
      (hav : ∀ p : ℝ × ℝ, p ∈ Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂ → ![p.1, p.2] ≠ tPlus)
      (hu12 : u₁ ≤ u₂) (hv12 : v₁ ≤ v₂) :
      ∫ p : ℝ × ℝ in Set.Ioc u₁ u₂ ×ˢ Set.Ioc v₁ v₂, f p =
        (∫ y in v₁..v₂, gaugeB s 1 ![u₂, y]) - (∫ y in v₁..v₂, gaugeB s 1 ![u₁, y]) -
          ((∫ x in u₁..u₂, gaugeB s 0 ![x, v₂]) - ∫ x in u₁..u₂, gaugeB s 0 ![x, v₁]) := by
    rw [setIntegral_congr_fun hm (fun p hp ↦ (curl_gaugeB_eq_berry hs
        (mem_iccUnitBox_of_Icc hu₁ hu₂ hv₁ hv₂ (Set.Ioc_subset_Icc_self hp.1)
          (Set.Ioc_subset_Icc_self hp.2))
        (hav p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩)).symm),
      integral_sub (integrableOn_fderiv_gaugeB hs 1 0 hu₁ hu₂ hv₁ hv₂ hav)
        (integrableOn_fderiv_gaugeB hs 0 1 hu₁ hu₂ hv₁ hv₂ hav),
      rect_integral_deriv_x hs hu12 hv12 hu₁ hu₂ hv₁ hv₂ hav,
      rect_integral_deriv_y hs hu12 hv12 hu₁ hu₂ hv₁ hv₂ hav]
  rw [hsplit_Q]; dsimp only [I12]
  rw [hrect le_rfl (hab.trans hb) le_rfl le_rfl
      (hav_x fun _ hx ↦ Or.inl (by dsimp [a] at hx; linarith [hx.2])) ha (by norm_num),
    hrect (ha.trans hab) le_rfl le_rfl le_rfl
      (hav_x fun _ hx ↦ Or.inr (by dsimp [b] at hx; linarith [hx.1])) hb (by norm_num),
    hrect ha hb le_rfl (hcd.trans hd)
      (hav_y fun _ hy ↦ Or.inl (by dsimp [c] at hy; linarith [hy.2])) hab hc,
    hrect ha hb (hc.trans hcd) le_rfl
      (hav_y fun _ hy ↦ Or.inr (by dsimp [d] at hy; linarith [hy.1])) hab hd]
  simp_rw [period_x s 1, period_y s 0]
  have hB1 (u₀ : ℝ) (hu₀ : u₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hne : u₀ ≠ 1 / 3) {p q : ℝ}
      (hp : -1 / 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
      IntervalIntegrable (fun y ↦ gaugeB s 1 ![u₀, y]) volume p q :=
    (contOn_gaugeB_seg hs 1 (continuous_pi fun i ↦ by fin_cases i <;> fun_prop) fun y hy ↦
      ⟨fun i _ ↦ by fin_cases i <;> [exact hu₀; exact ⟨hp.trans hy.1, hy.2.trans hq⟩],
        fun h ↦ hne (by simpa [tPlus] using congrFun h 0)⟩).intervalIntegrable_of_Icc hpq
  have hsplit (u₀ : ℝ) (hu₀ : u₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hne : u₀ ≠ 1 / 3) :
      ∫ y in (-1 / 2 : ℝ)..(1 / 2), gaugeB s 1 ![u₀, y] =
        (∫ y in (-1 / 2 : ℝ)..c, gaugeB s 1 ![u₀, y]) +
        (∫ y in c..d, gaugeB s 1 ![u₀, y]) + ∫ y in d..(1 / 2), gaugeB s 1 ![u₀, y] := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hB1 u₀ hu₀ hne le_rfl (hc.trans hcd) hd) (hB1 u₀ hu₀ hne (hc.trans hcd) hd le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hB1 u₀ hu₀ hne le_rfl hc (hcd.trans hd)) (hB1 u₀ hu₀ hne hc hcd hd)]
  rw [hsplit a ⟨ha, hab.trans hb⟩ (by dsimp [a]; linarith),
    hsplit b ⟨ha.trans hab, hb⟩ (by dsimp [b]; linarith)]; ring

/-! ### 3. Evaluation of the `ε → 0⁺` Limit and `bulkConductance_haldaneHPos = -1` -/

private def d0 (t : R2) : ℝ := 1 + Real.cos (2 * Real.pi * t 0) + Real.cos (2 * Real.pi * t 1)
private def d1 (t : R2) : ℝ := Real.sin (2 * Real.pi * t 0) + Real.sin (2 * Real.pi * t 1)
private def dd0 (j : Fin 2) (t : R2) : ℝ := -(2 * Real.pi) * Real.sin (2 * Real.pi * t j)
private def dd1 (j : Fin 2) (t : R2) : ℝ := (2 * Real.pi) * Real.cos (2 * Real.pi * t j)
private def L0 (u : R2) : ℝ := Real.pi * Real.sqrt 3 * (u 1 - u 0)
private def L1 (u : R2) : ℝ := -Real.pi * (u 0 + u 1)

private lemma d0_eq_haldaneD (s : ℝ) (t : R2) : d0 t = haldaneD s ((2 * Real.pi) • t) 0 := by
  rw [haldaneD_zero, haldaneOmega_def]
  simp only [d0, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I, Complex.add_re, Complex.one_re,
    Complex.exp_ofReal_mul_I_re]

private lemma d1_eq_haldaneD (s : ℝ) (t : R2) : d1 t = haldaneD s ((2 * Real.pi) • t) 1 := by
  rw [haldaneD_one, haldaneOmega_def]
  simp only [d1, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I, Complex.add_im, Complex.one_im,
    zero_add, Complex.exp_ofReal_mul_I_im]

private lemma d0_sq_add_d1_sq (t : R2) :
    d0 t ^ 2 + d1 t ^ 2 = ‖haldaneOmega ((2 * Real.pi) • t)‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← haldaneD_zero 1, ← haldaneD_one 1,
    ← d0_eq_haldaneD 1, ← d1_eq_haldaneD 1]; ring

private lemma d0_tPlus : d0 tPlus = 0 := by
  rw [d0_eq_haldaneD 1, haldaneD_zero, two_pi_smul_tPlus, haldaneOmega_diracPointPlus]; simp

private lemma d1_tPlus : d1 tPlus = 0 := by
  rw [d1_eq_haldaneD 1, haldaneD_one, two_pi_smul_tPlus, haldaneOmega_diracPointPlus]; simp

private lemma fderiv_d0_axis (j : Fin 2) (t : R2) : fderiv ℝ d0 t (Pi.single j 1) = dd0 j t := by
  have hcos (k : Fin 2) : HasFDerivAt (fun x : R2 ↦ Real.cos (2 * Real.pi * x k))
      ((-(2 * Real.pi) * Real.sin (2 * Real.pi * t k)) •
        proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k) t := by
    have hd : HasDerivAt (fun r : ℝ ↦ Real.cos (2 * Real.pi * r))
        (-(2 * Real.pi) * Real.sin (2 * Real.pi * t k)) (t k) :=
      ((hasDerivAt_id (t k)).const_mul (2 * Real.pi)).cos.congr_deriv (by simp; ring)
    exact hd.comp_hasFDerivAt t (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).hasFDerivAt
  have hL := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (Pi.single j 1))
    (((hasFDerivAt_const (1 : ℝ) t).add (hcos 0)).add (hcos 1)).fderiv
  change fderiv ℝ d0 t (Pi.single j 1) = _ at hL
  fin_cases j <;> simp [dd0] at hL ⊢ <;> linarith

private lemma fderiv_d1_axis (j : Fin 2) (t : R2) : fderiv ℝ d1 t (Pi.single j 1) = dd1 j t := by
  have hsin (k : Fin 2) : HasFDerivAt (fun x : R2 ↦ Real.sin (2 * Real.pi * x k))
      (((2 * Real.pi) * Real.cos (2 * Real.pi * t k)) •
        proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k) t := by
    have hd : HasDerivAt (fun r : ℝ ↦ Real.sin (2 * Real.pi * r))
        ((2 * Real.pi) * Real.cos (2 * Real.pi * t k)) (t k) :=
      ((hasDerivAt_id (t k)).const_mul (2 * Real.pi)).sin.congr_deriv (by simp; ring)
    exact hd.comp_hasFDerivAt t (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).hasFDerivAt
  have hL := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (Pi.single j 1)) ((hsin 0).add (hsin 1)).fderiv
  change fderiv ℝ d1 t (Pi.single j 1) = _ at hL
  fin_cases j <;> simp [dd1] at hL ⊢ <;> linarith

private lemma gaugeB_eq_factor {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (j : Fin 2) {t : R2}
    (hω : haldaneOmega ((2 * Real.pi) • t) ≠ 0) :
    gaugeB s j t =
      ((haldaneLambda s ((2 * Real.pi) • t) - haldaneD s ((2 * Real.pi) • t) 2) /
        haldaneLambda s ((2 * Real.pi) • t)) *
        ((d0 t * dd1 j t - d1 t * dd0 j t) / (d0 t ^ 2 + d1 t ^ 2)) := by
  let gInv : R2 → ℝ := fun x ↦ (haldaneLambda s ((2 * Real.pi) • x))⁻¹
  have hgInv_d : Differentiable ℝ gInv := ((contDiff_haldaneLambda_comp_of_mem hs).inv
    fun x ↦ (haldaneLambda_pos_of_mem hs _).ne').differentiable (by simp)
  have hfd (df : R2 → ℝ) (hdf : Differentiable ℝ df) (k : Fin 3)
      (heq : ∀ x, haldaneUnitVec s x k = gInv x * df x) :
      haldaneUnitVecDeriv s j t k =
        gInv t * fderiv ℝ df t (Pi.single j 1) + df t * fderiv ℝ gInv t (Pi.single j 1) := by
    have h := ((hgInv_d t).hasFDerivAt.mul (hdf t).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall heq)
    rw [haldaneUnitVecDeriv_comp hs j k t, h.fderiv]; simp [add_apply, smul_apply, smul_eq_mul]
  have hd0_der := hfd d0 (by
    change Differentiable ℝ (fun t : R2 ↦ 1 + Real.cos (2 * Real.pi * t 0) +
      Real.cos (2 * Real.pi * t 1)); fun_prop) 0 fun x ↦ by
    rw [haldaneUnitVec_def, Pi.smul_apply, smul_eq_mul, d0_eq_haldaneD s x]
  have hd1_der := hfd d1 (by change Differentiable ℝ (fun t : R2 ↦ Real.sin (2 * Real.pi * t 0) +
    Real.sin (2 * Real.pi * t 1)); fun_prop) 1 fun x ↦ by
    rw [haldaneUnitVec_def, Pi.smul_apply, smul_eq_mul, d1_eq_haldaneD s x]
  rw [fderiv_d0_axis] at hd0_der; rw [fderiv_d1_axis] at hd1_der
  have hlam := haldaneLambda_pos_of_mem hs ((2 * Real.pi) • t)
  have hsum_pos : 0 < d0 t ^ 2 + d1 t ^ 2 :=
    d0_sq_add_d1_sq t ▸ sq_pos_of_pos (norm_pos_iff.2 hω)
  have hdot : d0 t ^ 2 + d1 t ^ 2 + haldaneD s ((2 * Real.pi) • t) 2 ^ 2 =
      haldaneLambda s ((2 * Real.pi) • t) ^ 2 := by
    simpa [dotProduct, Fin.sum_univ_three, sq, d0_eq_haldaneD s t, d1_eq_haldaneD s t] using
      dotProduct_haldaneD_self s ((2 * Real.pi) • t)
  have hadd_ne : haldaneLambda s ((2 * Real.pi) • t) + haldaneD s ((2 * Real.pi) • t) 2 ≠ 0 :=
    left_ne_zero_of_mul (b := haldaneLambda s ((2 * Real.pi) • t) -
      haldaneD s ((2 * Real.pi) • t) 2) <| by
        rw [show (_ + _) * (_ - _) = d0 t ^ 2 + d1 t ^ 2 by linear_combination -hdot]
        exact hsum_pos.ne'
  have hden_ne : 1 + gInv t * haldaneD s ((2 * Real.pi) • t) 2 ≠ 0 := by
    rw [show 1 + gInv t * haldaneD s ((2 * Real.pi) • t) 2 = (haldaneLambda s ((2 * Real.pi) • t) +
      haldaneD s ((2 * Real.pi) • t) 2) / haldaneLambda s ((2 * Real.pi) • t) by
      dsimp [gInv]; field_simp [hlam.ne']]
    exact div_ne_zero hadd_ne hlam.ne'
  rw [gaugeB, hd0_der, hd1_der]; simp only [haldaneUnitVec_def, Pi.smul_apply, smul_eq_mul]
  rw [← d0_eq_haldaneD s t, ← d1_eq_haldaneD s t]; dsimp [gInv] at hden_ne ⊢
  field_simp [hlam.ne', hsum_pos.ne', hadd_ne, hden_ne]
  linear_combination (d0 t * dd1 j t - d1 t * dd0 j t) * hdot

private lemma tPlus_add_mem_iccUnitBox {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 12)) {u : R2}
    (hu : ∀ i, |u i| ≤ 1) : tPlus + ε • u ∈ iccUnitBox := fun i _ ↦ by
  have habs (k : Fin 2) : -(1 / 12) ≤ ε * u k ∧ ε * u k ≤ 1 / 12 :=
    abs_le.1 (by rw [abs_mul, abs_of_pos hε.1]; nlinarith [hε.1, hε.2, hu k])
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> dsimp [tPlus] <;> constructor <;>
    linarith [(habs 0).1, (habs 0).2, (habs 1).1, (habs 1).2]

private lemma tPlus_add_ne_tPlus {ε : ℝ} (hε0 : 0 < ε) {u : R2} (hu : ∃ i, |u i| = 1) :
    tPlus + ε • u ≠ tPlus := fun h ↦ by
  obtain ⟨i, hi⟩ := hu; have hi0 := congrFun h i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_eq_left, mul_eq_zero] at hi0
  rcases hi0 with h0 | h0 <;> [linarith; (rw [h0, abs_zero] at hi; norm_num at hi)]

private lemma omega_norm_ge_of_boundary (μ₀ : ℝ)
    (hω : ∀ ξ : R2, (∀ i, ξ i ∈ Set.Icc (-Real.pi) Real.pi) →
      μ₀ * min ‖ξ - diracPointPlus‖ ‖ξ - diracPointMinus‖ ≤ ‖haldaneOmega ξ‖)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 12)) {u : R2} (hu : ∀ i, |u i| ≤ 1)
    (hu1 : ∃ i, |u i| = 1) :
    μ₀ * (2 * Real.pi * ε) ≤ ‖haldaneOmega ((2 * Real.pi) • (tPlus + ε • u))‖ := by
  have hnorm_u : ‖u‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by simpa [Real.norm_eq_abs] using hu i)
    (let ⟨i, hi⟩ := hu1; by simpa [Real.norm_eq_abs, hi] using norm_le_pi_norm u i)
  have hplus : ‖(2 * Real.pi) • (tPlus + ε • u) - diracPointPlus‖ = 2 * Real.pi * ε := by
    rw [← two_pi_smul_tPlus, smul_add, add_sub_cancel_left, smul_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hε.1), hnorm_u, mul_one]
  have hminus : 2 * Real.pi * ε ≤ ‖(2 * Real.pi) • (tPlus + ε • u) - diracPointMinus‖ := by
    have h0' : ((2 * Real.pi) • (tPlus + ε • u) - diracPointMinus) 0 =
        2 * Real.pi * (tPlus 0 + ε * u 0) - (-2 * Real.pi / 3) := by
      simp [diracPointMinus_def]; ring
    have hge : 2 * Real.pi * ε ≤ 2 * Real.pi * (tPlus 0 + ε * u 0) - (-2 * Real.pi / 3) := by
      dsimp [tPlus]
      nlinarith [Real.pi_pos, hε.1, hε.2, mul_le_mul_of_nonneg_left (abs_le.1 (hu 0)).1 hε.1.le]
    exact (hge.trans (le_abs_self _)).trans
      (by rw [← Real.norm_eq_abs, ← h0']; exact norm_le_pi_norm _ 0)
  simpa only [hplus, min_eq_left hminus] using hω ((2 * Real.pi) • (tPlus + ε • u))
    (two_pi_smul_mem_Icc_pi (tPlus_add_mem_iccUnitBox hε hu))

private lemma abs_mul_gaugeB_le {s μ₀ : ℝ} (hs : s ∈ Set.Ioc 0 1) (hμ₀ : 0 < μ₀)
    (hω : ∀ ξ : R2, (∀ i, ξ i ∈ Set.Icc (-Real.pi) Real.pi) →
      μ₀ * min ‖ξ - diracPointPlus‖ ‖ξ - diracPointMinus‖ ≤ ‖haldaneOmega ξ‖)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 12)) {u : R2} (hu : ∀ i, |u i| ≤ 1)
    (hu1 : ∃ i, |u i| = 1) (j : Fin 2) :
    |ε * gaugeB s j (tPlus + ε • u)| ≤ 2 / μ₀ := by
  let t := tPlus + ε • u
  have hω_bd := omega_norm_ge_of_boundary μ₀ hω hε hu hu1
  have hω_pos : 0 < ‖haldaneOmega ((2 * Real.pi) • t)‖ :=
    lt_of_lt_of_le (mul_pos hμ₀ (mul_pos (mul_pos two_pos Real.pi_pos) hε.1)) hω_bd
  have hlam := haldaneLambda_pos_of_mem hs ((2 * Real.pi) • t)
  have hd2_le : |haldaneD s ((2 * Real.pi) • t) 2| ≤ haldaneLambda s ((2 * Real.pi) • t) := by
    rw [← Real.sqrt_sq_eq_abs, haldaneLambda_def, haldaneD_two]
    refine Real.sqrt_le_sqrt ?_
    have h0 : 0 ≤ ‖haldaneOmega ((2 * Real.pi) • t)‖ ^ 2 := sq_nonneg _
    nlinarith
  have hfac1 : |(haldaneLambda s ((2 * Real.pi) • t) - haldaneD s ((2 * Real.pi) • t) 2) /
      haldaneLambda s ((2 * Real.pi) • t)| ≤ 2 := by
    rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
    exact (abs_sub _ _).trans (by linarith [abs_of_pos hlam])
  have hnum_le : |d0 t * dd1 j t - d1 t * dd0 j t| ≤
      2 * Real.pi * ‖haldaneOmega ((2 * Real.pi) • t)‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, ← d0_sq_add_d1_sq]
    have hdd : dd0 j t ^ 2 + dd1 j t ^ 2 = (2 * Real.pi) ^ 2 := by
      dsimp [dd0, dd1]; linear_combination (2 * Real.pi) ^ 2 * Real.sin_sq_add_cos_sq _
    exact (by nlinarith [sq_nonneg (d0 t * dd0 j t + d1 t * dd1 j t)] :
      (d0 t * dd1 j t - d1 t * dd0 j t) ^ 2 ≤
        (d0 t ^ 2 + d1 t ^ 2) * (dd0 j t ^ 2 + dd1 j t ^ 2)).trans_eq (by rw [hdd]; ring)
  have hfac23 : |(d0 t * dd1 j t - d1 t * dd0 j t) / (d0 t ^ 2 + d1 t ^ 2)| ≤ (μ₀ * ε)⁻¹ := by
    have hden_pos : 0 < d0 t ^ 2 + d1 t ^ 2 := d0_sq_add_d1_sq t ▸ sq_pos_of_pos hω_pos
    rw [abs_div, abs_of_pos hden_pos, d0_sq_add_d1_sq, div_le_iff₀ (sq_pos_of_pos hω_pos),
      pow_two, ← mul_assoc]
    refine hnum_le.trans (mul_le_mul_of_nonneg_right ?_ hω_pos.le)
    rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos hμ₀ hε.1)]; linarith [hω_bd]
  rw [gaugeB_eq_factor hs j (norm_pos_iff.1 hω_pos), abs_mul, abs_of_pos hε.1, abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hfac1 hfac23 (abs_nonneg _) zero_le_two)
    hε.1.le).trans_eq (by field_simp [hμ₀.ne', hε.1.ne'])

private lemma sin_two_pi_tPlus (k : Fin 2) :
    Real.sin (2 * Real.pi * tPlus k) = if k = 0 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2) := by
  have hs0 : Real.sin (2 * Real.pi * (1 / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  fin_cases k <;> [simpa [tPlus] using hs0;
    simpa [tPlus, show 2 * Real.pi * (-1 / 3 : ℝ) = -(2 * Real.pi * (1 / 3)) by ring,
      Real.sin_neg] using congrArg Neg.neg hs0]

private lemma cos_two_pi_tPlus (k : Fin 2) : Real.cos (2 * Real.pi * tPlus k) = -1 / 2 := by
  have hc0 : Real.cos (2 * Real.pi * (1 / 3)) = -1 / 2 := by
    rw [show 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  fin_cases k <;> [simpa [tPlus] using hc0;
    simpa [tPlus, show 2 * Real.pi * (-1 / 3 : ℝ) = -(2 * Real.pi * (1 / 3)) by ring,
      Real.cos_neg] using hc0]

private lemma hasDerivAt_tPlus_arg (u : R2) (k : Fin 2) :
    HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * (tPlus k + r * u k)) (2 * Real.pi * u k) 0 := by
  simpa using ((hasDerivAt_const (0 : ℝ) (tPlus k)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (u k))).const_mul (2 * Real.pi)

private lemma tendsto_d0_div (u : R2) :
    Tendsto (fun ε : ℝ ↦ d0 (tPlus + ε • u) / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L0 u)) := by
  have hd : HasDerivAt (fun r : ℝ ↦ d0 (tPlus + r • u)) (L0 u) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((Real.hasDerivAt_cos _).comp 0
      (hasDerivAt_tPlus_arg u 0))).add ((Real.hasDerivAt_cos _).comp 0
      (hasDerivAt_tPlus_arg u 1)) using 1
    · ext r; simp [d0]
    · simp only [zero_mul, add_zero, zero_add, sin_two_pi_tPlus, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, L0]; ring
  simpa [d0_tPlus, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right

private lemma tendsto_d1_div (u : R2) :
    Tendsto (fun ε : ℝ ↦ d1 (tPlus + ε • u) / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L1 u)) := by
  have hd : HasDerivAt (fun r : ℝ ↦ d1 (tPlus + r • u)) (L1 u) 0 := by
    convert ((Real.hasDerivAt_sin _).comp 0 (hasDerivAt_tPlus_arg u 0)).add
      ((Real.hasDerivAt_sin _).comp 0 (hasDerivAt_tPlus_arg u 1)) using 1
    · ext r; simp [d1]
    · simp only [zero_mul, add_zero, cos_two_pi_tPlus, L1]; ring
  simpa [d1_tPlus, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right

private lemma tendsto_mul_gaugeB {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (μ₀ : ℝ)
    (hω : ∀ ξ : R2, (∀ i, ξ i ∈ Set.Icc (-Real.pi) Real.pi) →
      μ₀ * min ‖ξ - diracPointPlus‖ ‖ξ - diracPointMinus‖ ≤ ‖haldaneOmega ξ‖)
    (hμ₀ : 0 < μ₀) {u : R2} (hu : ∀ i, |u i| ≤ 1) (hu1 : ∃ i, |u i| = 1) (j : Fin 2) :
    Tendsto (fun ε : ℝ ↦ ε * gaugeB s j (tPlus + ε • u)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if j = 0 then -Real.sqrt 3 * u 1 / (u 0 ^ 2 - u 0 * u 1 + u 1 ^ 2) else
        Real.sqrt 3 * u 0 / (u 0 ^ 2 - u 0 * u 1 + u 1 ^ 2))) := by
  have hline : Tendsto (fun ε : ℝ ↦ tPlus + ε • u) (nhdsWithin 0 (Set.Ioi 0)) (nhds tPlus) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by convert (by fun_prop : Continuous fun ε : ℝ ↦ tPlus + ε • u).tendsto 0; simp)
  have hlam_p : haldaneLambda s ((2 * Real.pi) • tPlus) = 3 * Real.sqrt 3 * s := by
    have hs0 := hs.1
    rw [two_pi_smul_tPlus, haldaneLambda_def, haldaneOmega_diracPointPlus, norm_zero,
      zero_pow two_ne_zero, add_zero, haldaneEta_diracPointPlus]
    exact (Real.sqrt_sq (by positivity)).trans (by ring)
  have hd2_p : haldaneD s ((2 * Real.pi) • tPlus) 2 = -(3 * Real.sqrt 3 * s) := by
    rw [two_pi_smul_tPlus, haldaneD_two, haldaneEta_diracPointPlus]; ring
  have hlam_p_ne : haldaneLambda s ((2 * Real.pi) • tPlus) ≠ 0 := by
    have hs0 := hs.1; rw [hlam_p]; positivity
  have hfac1 : Tendsto (fun ε : ℝ ↦
      (haldaneLambda s ((2 * Real.pi) • (tPlus + ε • u)) -
        haldaneD s ((2 * Real.pi) • (tPlus + ε • u)) 2) /
        haldaneLambda s ((2 * Real.pi) • (tPlus + ε • u)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 : ℝ)) := by
    have hlam_c : Tendsto (fun ε : ℝ ↦ haldaneLambda s ((2 * Real.pi) • (tPlus + ε • u)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (haldaneLambda s ((2 * Real.pi) • tPlus))) :=
      ((contDiff_haldaneLambda_comp_of_mem hs).continuous.tendsto tPlus).comp hline
    have hd2_c : Tendsto (fun ε : ℝ ↦ haldaneD s ((2 * Real.pi) • (tPlus + ε • u)) 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (haldaneD s ((2 * Real.pi) • tPlus) 2)) :=
      (((continuous_apply 2).comp (contDiff_haldaneD_comp s).continuous).tendsto tPlus).comp hline
    have h2 : (haldaneLambda s ((2 * Real.pi) • tPlus) -
        haldaneD s ((2 * Real.pi) • tPlus) 2) / haldaneLambda s ((2 * Real.pi) • tPlus) = 2 := by
      rw [hlam_p, hd2_p]; field_simp [hlam_p_ne, hs.1.ne']; ring
    have hsub : Tendsto (fun ε : ℝ ↦ haldaneLambda s ((2 * Real.pi) • (tPlus + ε • u)) -
          haldaneD s ((2 * Real.pi) • (tPlus + ε • u)) 2)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (haldaneLambda s ((2 * Real.pi) • tPlus) -
          haldaneD s ((2 * Real.pi) • tPlus) 2)) := hlam_c.sub hd2_c
    have hdiv : Tendsto (fun ε : ℝ ↦ (haldaneLambda s ((2 * Real.pi) • (tPlus + ε • u)) -
          haldaneD s ((2 * Real.pi) • (tPlus + ε • u)) 2) /
          haldaneLambda s ((2 * Real.pi) • (tPlus + ε • u)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((haldaneLambda s ((2 * Real.pi) • tPlus) -
          haldaneD s ((2 * Real.pi) • tPlus) 2) / haldaneLambda s ((2 * Real.pi) • tPlus))) :=
      hsub.div hlam_c hlam_p_ne
    rw [h2] at hdiv; exact hdiv
  have hdd0_c : Continuous (dd0 j) := by
    change Continuous fun t : R2 ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * t j); fun_prop
  have hdd1_c : Continuous (dd1 j) := by
    change Continuous fun t : R2 ↦ (2 * Real.pi) * Real.cos (2 * Real.pi * t j); fun_prop
  have hL2 : L0 u ^ 2 + L1 u ^ 2 = 4 * Real.pi ^ 2 * (u 0 ^ 2 - u 0 * u 1 + u 1 ^ 2) := by
    dsimp [L0, L1]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have huq : 0 < u 0 ^ 2 - u 0 * u 1 + u 1 ^ 2 := by
    have hsq : u 0 ^ 2 - u 0 * u 1 + u 1 ^ 2 = (u 0 - u 1 / 2) ^ 2 + 3 / 4 * u 1 ^ 2 := by ring
    refine lt_of_le_of_ne (by rw [hsq]; positivity) fun h0 ↦ ?_
    have hu1_0 : u 1 = 0 := by nlinarith [sq_nonneg (u 0 - u 1 / 2), sq_nonneg (u 1)]
    have hu0_0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0 - u 1 / 2), hu1_0]
    obtain ⟨i, hi⟩ := hu1; fin_cases i <;> simp [hu0_0, hu1_0] at hi
  have hfull := hfac1.mul ((((tendsto_d0_div u).mul ((hdd1_c.tendsto tPlus).comp hline)).sub
    ((tendsto_d1_div u).mul ((hdd0_c.tendsto tPlus).comp hline))).div
    (((tendsto_d0_div u).pow 2).add ((tendsto_d1_div u).pow 2)) (by rw [hL2]; positivity))
  have hcongr : (fun ε : ℝ ↦
      ((haldaneLambda s ((2 * Real.pi) • (tPlus + ε • u)) -
        haldaneD s ((2 * Real.pi) • (tPlus + ε • u)) 2) /
        haldaneLambda s ((2 * Real.pi) • (tPlus + ε • u))) *
        (((d0 (tPlus + ε • u) / ε) * dd1 j (tPlus + ε • u) -
          (d1 (tPlus + ε • u) / ε) * dd0 j (tPlus + ε • u)) /
          ((d0 (tPlus + ε • u) / ε) ^ 2 + (d1 (tPlus + ε • u) / ε) ^ 2))) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)] fun ε ↦ ε * gaugeB s j (tPlus + ε • u) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 12)] with ε hε
    have hω_pos : 0 < ‖haldaneOmega ((2 * Real.pi) • (tPlus + ε • u))‖ :=
      lt_of_lt_of_le (mul_pos hμ₀ (mul_pos (mul_pos two_pos Real.pi_pos) hε.1))
        (omega_norm_ge_of_boundary μ₀ hω hε hu hu1)
    rw [gaugeB_eq_factor hs j (norm_pos_iff.1 hω_pos)]
    have hden_ne : d0 (tPlus + ε • u) ^ 2 + d1 (tPlus + ε • u) ^ 2 ≠ 0 :=
      d0_sq_add_d1_sq _ ▸ (sq_pos_of_pos hω_pos).ne'
    field_simp [hε.1.ne', hden_ne]
  have hlim_eq : 2 * ((L0 u * dd1 j tPlus - L1 u * dd0 j tPlus) / (L0 u ^ 2 + L1 u ^ 2)) =
      if j = 0 then -Real.sqrt 3 * u 1 / (u 0 ^ 2 - u 0 * u 1 + u 1 ^ 2) else
        Real.sqrt 3 * u 0 / (u 0 ^ 2 - u 0 * u 1 + u 1 ^ 2) := by
    rw [hL2]; fin_cases j <;> simp [dd0, dd1, L0, L1, cos_two_pi_tPlus, sin_two_pi_tPlus] <;>
      field_simp [huq.ne', Real.pi_ne_zero] <;> ring
  rw [← hlim_eq]; exact hfull.congr' hcongr

private lemma integral_quad_inv_add_sub :
    (∫ v in (-1 : ℝ)..1,
        (-2 * Real.sqrt 3 / (v ^ 2 + v + 1) - 2 * Real.sqrt 3 / (v ^ 2 - v + 1))) =
      -4 * Real.pi := by
  let c : ℝ := Real.sqrt 3 / 2
  have hc_pos : 0 < c := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let g (w : ℝ) : ℝ := c / (c ^ 2 + w ^ 2)
  have hg_cont : Continuous g := continuous_const.div (continuous_const.add (continuous_pow 2))
    fun w ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc_pos) (sq_nonneg w)).ne'
  have hshift (a : ℝ) (ha : a = 1 / 2 ∨ a = -1 / 2) :
      (∫ v in (-1 : ℝ)..1, g (v + a)) = Real.pi / 2 := by
    rw [intervalIntegral.integral_comp_add_right g a]; dsimp [g]; rw [integral_div_sq_add_sq]
    rcases ha with rfl | rfl
    · rw [show (-1 + 1 / 2) / c = -(Real.sqrt 3)⁻¹ by dsimp [c]; field_simp; ring,
        show (1 + 1 / 2) / c = Real.sqrt 3 by dsimp [c]; field_simp; nlinarith [hsq3],
        Real.arctan_neg, Real.arctan_sqrt_three, Real.arctan_inv_sqrt_three]; ring
    · rw [show (-1 + -1 / 2) / c = -Real.sqrt 3 by dsimp [c]; field_simp; nlinarith [hsq3],
        show (1 + -1 / 2) / c = (Real.sqrt 3)⁻¹ by dsimp [c]; field_simp; ring,
        Real.arctan_neg, Real.arctan_sqrt_three, Real.arctan_inv_sqrt_three]; ring
  have heq (v : ℝ) : -2 * Real.sqrt 3 / (v ^ 2 + v + 1) - 2 * Real.sqrt 3 / (v ^ 2 - v + 1) =
      (-4 : ℝ) * g (v + 1 / 2) + (-4 : ℝ) * g (v + (-1 / 2)) := by
    have hd1 : c ^ 2 + (v + 1 / 2) ^ 2 = v ^ 2 + v + 1 := by dsimp [c]; nlinarith [hsq3]
    have hd2 : c ^ 2 + (v + (-1 / 2)) ^ 2 = v ^ 2 - v + 1 := by dsimp [c]; nlinarith [hsq3]
    have h1p : 0 < v ^ 2 + v + 1 := by nlinarith [sq_nonneg (v + 1 / 2)]
    have h2p : 0 < v ^ 2 - v + 1 := by nlinarith [sq_nonneg (v - 1 / 2)]
    dsimp [g]; rw [hd1, hd2, show c = Real.sqrt 3 / 2 from rfl]; field_simp [h1p.ne', h2p.ne']; ring
  have hi (a : ℝ) : IntervalIntegrable (fun v ↦ (-4 : ℝ) * g (v + a)) volume (-1) 1 :=
    (Continuous.const_mul (hg_cont.comp (continuous_id.add continuous_const))
      (-4)).intervalIntegrable (-1) 1
  simp_rw [heq]; rw [intervalIntegral.integral_add (hi (1 / 2)) (hi (-1 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hshift (1 / 2) (.inl rfl), hshift (-1 / 2) (.inr rfl)]; ring

private lemma tendsto_boundary_integral_gaugeB {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    Tendsto (fun ε : ℝ ↦
      (∫ y in -1 / 3 - ε..-1 / 3 + ε, gaugeB s 1 ![1 / 3 - ε, y]) -
      (∫ y in -1 / 3 - ε..-1 / 3 + ε, gaugeB s 1 ![1 / 3 + ε, y]) +
      (∫ x in 1 / 3 - ε..1 / 3 + ε, gaugeB s 0 ![x, -1 / 3 + ε]) -
      ∫ x in 1 / 3 - ε..1 / 3 + ε, gaugeB s 0 ![x, -1 / 3 - ε])
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-4 * Real.pi)) := by
  obtain ⟨μ₀, hμ₀, hω⟩ := exists_pos_haldaneOmega_ge_dist
  let g (ε : ℝ) (j : Fin 2) (u : ℝ → R2) (v : ℝ) : ℝ := ε * gaugeB s j (tPlus + ε • u v)
  let F (ε v : ℝ) : ℝ := g ε 1 (fun v ↦ ![-1, v]) v - g ε 1 (fun v ↦ ![1, v]) v +
    g ε 0 (fun v ↦ ![v, 1]) v - g ε 0 (fun v ↦ ![v, -1]) v
  let flim (v : ℝ) : ℝ :=
    -2 * Real.sqrt 3 / (v ^ 2 + v + 1) - 2 * Real.sqrt 3 / (v ^ 2 - v + 1)
  have hmem_Ioo : Set.Ioo (0 : ℝ) (1 / 12) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hbox (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (i : Fin 2) : |(![a, b] : R2) i| ≤ 1 := by
    fin_cases i <;> assumption
  have hs1 {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 12)) (a : ℝ) (ha : |a| = 1) :
      ContinuousOn (g ε 1 fun v ↦ ![a, v]) (Set.Icc (-1) 1) :=
    continuousOn_const.mul <| contOn_gaugeB_seg hs 1
      (continuous_const.add ((continuous_const : Continuous fun _ : ℝ ↦ ε).smul
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)))
      fun v hv ↦ ⟨tPlus_add_mem_iccUnitBox hε (hbox a v ha.le (abs_le.2 hv)),
        tPlus_add_ne_tPlus hε.1 ⟨0, by simpa using ha⟩⟩
  have hs0 {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 12)) (b : ℝ) (hb : |b| = 1) :
      ContinuousOn (g ε 0 fun v ↦ ![v, b]) (Set.Icc (-1) 1) :=
    continuousOn_const.mul <| contOn_gaugeB_seg hs 0
      (continuous_const.add ((continuous_const : Continuous fun _ : ℝ ↦ ε).smul
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)))
      fun v hv ↦ ⟨tPlus_add_mem_iccUnitBox hε (hbox v b (abs_le.2 hv) hb.le),
        tPlus_add_ne_tPlus hε.1 ⟨1, by simpa using hb⟩⟩
  have hF_meas : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (F ε) (volume.restrict (Set.uIoc (-1) 1)) := by
    filter_upwards [hmem_Ioo] with ε hε
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact ((((hs1 hε (-1) (by norm_num)).sub (hs1 hε 1 (by norm_num))).add
      (hs0 hε 1 (by norm_num))).sub (hs0 hε (-1) (by norm_num)) |>.mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_bd : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ᵐ v ∂volume, v ∈ Set.uIoc (-1) 1 → ‖F ε v‖ ≤ 8 / μ₀ := by
    filter_upwards [hmem_Ioo] with ε hε; refine Eventually.of_forall fun v hv ↦ ?_
    have hv' := abs_le.2 (Set.Ioc_subset_Icc_self
      (Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hv))
    have hb (j : Fin 2) {u : R2} (hu : ∀ i, |u i| ≤ 1) (hu1 : ∃ i, |u i| = 1) :=
      abs_mul_gaugeB_le hs hμ₀ hω hε hu hu1 j
    have h4b {a b c d M : ℝ} (ha : |a| ≤ M) (hb' : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M) :
        |a - b + c - d| ≤ 4 * M := by
      have h12 : |a - b| ≤ 2 * M := (abs_sub a b).trans (by linarith)
      have h123 : |a - b + c| ≤ 3 * M := (abs_add_le _ _).trans (by linarith)
      exact (abs_sub _ _).trans (by linarith)
    rw [Real.norm_eq_abs]; dsimp only [F, g]
    exact (h4b (hb 1 (hbox (-1) v (by norm_num) hv') ⟨0, by norm_num⟩)
      (hb 1 (hbox 1 v (by norm_num) hv') ⟨0, by norm_num⟩)
      (hb 0 (hbox v 1 hv' (by norm_num)) ⟨1, by norm_num⟩)
      (hb 0 (hbox v (-1) hv' (by norm_num)) ⟨1, by norm_num⟩)).trans_eq (by ring)
  have hF_lim : ∀ᵐ v ∂volume, v ∈ Set.uIoc (-1) 1 →
      Tendsto (fun ε ↦ F ε v) (nhdsWithin 0 (Set.Ioi 0)) (nhds (flim v)) := by
    refine Eventually.of_forall fun v hv ↦ ?_
    have hv' := abs_le.2 (Set.Ioc_subset_Icc_self
      (Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hv))
    have hl (j : Fin 2) {u : R2} (hu : ∀ i, |u i| ≤ 1) (hu1 : ∃ i, |u i| = 1) :=
      tendsto_mul_gaugeB hs μ₀ hω hμ₀ hu hu1 j
    convert (((hl 1 (hbox (-1) v (by norm_num) hv') ⟨0, by norm_num⟩).sub
      (hl 1 (hbox 1 v (by norm_num) hv') ⟨0, by norm_num⟩)).add
      (hl 0 (hbox v 1 hv' (by norm_num)) ⟨1, by norm_num⟩)).sub
      (hl 0 (hbox v (-1) hv' (by norm_num)) ⟨1, by norm_num⟩) using 2
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, flim]
    rw [show (-1 : ℝ) ^ 2 - -1 * v + v ^ 2 = v ^ 2 + v + 1 by ring,
      show (1 : ℝ) ^ 2 - 1 * v + v ^ 2 = v ^ 2 - v + 1 by ring,
      show v ^ 2 - v * 1 + (1 : ℝ) ^ 2 = v ^ 2 - v + 1 by ring,
      show v ^ 2 - v * -1 + (-1 : ℝ) ^ 2 = v ^ 2 + v + 1 by ring]; ring
  have hbd_lim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 8 / μ₀)
    hF_meas hF_bd intervalIntegrable_const hF_lim
  rw [integral_quad_inv_add_sub] at hbd_lim
  refine hbd_lim.congr' ?_
  filter_upwards [hmem_Ioo] with ε hε
  have hid_v (a : ℝ) : (∫ v in (-1 : ℝ)..1, g ε 1 (fun v ↦ ![a, v]) v) =
      ∫ y in -1 / 3 - ε..-1 / 3 + ε, gaugeB s 1 ![1 / 3 + ε * a, y] := by
    rw [show (fun v ↦ g ε 1 (fun v ↦ ![a, v]) v) =
        fun v ↦ ε * gaugeB s 1 ![1 / 3 + ε * a, -1 / 3 + ε * v] by
      ext v; dsimp [g]; congr 2; ext i; fin_cases i <;> simp [tPlus],
      intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul, show -1 / 3 + ε * (-1) = -1 / 3 - ε by ring,
      show -1 / 3 + ε * 1 = -1 / 3 + ε by ring] using intervalIntegral.smul_integral_comp_add_mul
        (fun y ↦ gaugeB s 1 ![1 / 3 + ε * a, y]) ε (-1 / 3) (a := -1) (b := 1)
  have hid_h (b : ℝ) : (∫ v in (-1 : ℝ)..1, g ε 0 (fun v ↦ ![v, b]) v) =
      ∫ x in 1 / 3 - ε..1 / 3 + ε, gaugeB s 0 ![x, -1 / 3 + ε * b] := by
    rw [show (fun v ↦ g ε 0 (fun v ↦ ![v, b]) v) =
        fun v ↦ ε * gaugeB s 0 ![1 / 3 + ε * v, -1 / 3 + ε * b] by
      ext v; dsimp [g]; congr 2; ext i; fin_cases i <;> simp [tPlus],
      intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul, show 1 / 3 + ε * (-1) = 1 / 3 - ε by ring,
      show 1 / 3 + ε * 1 = 1 / 3 + ε by ring] using intervalIntegral.smul_integral_comp_add_mul
        (fun x ↦ gaugeB s 0 ![x, -1 / 3 + ε * b]) ε (1 / 3) (a := -1) (b := 1)
  have i1m := (hs1 hε (-1) (by norm_num)).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have i1p := (hs1 hε 1 (by norm_num)).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have i0p := (hs0 hε 1 (by norm_num)).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have i0m := (hs0 hε (-1) (by norm_num)).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  dsimp only [F]
  rw [intervalIntegral.integral_sub ((i1m.sub i1p).add i0p) i0m,
    intervalIntegral.integral_add (i1m.sub i1p) i0p,
    intervalIntegral.integral_sub i1m i1p, hid_v (-1), hid_v 1, hid_h 1, hid_h (-1)]
  simp_rw [show 1 / 3 + ε * (-1 : ℝ) = 1 / 3 - ε by ring,
    show 1 / 3 + ε * (1 : ℝ) = 1 / 3 + ε by ring,
    show -1 / 3 + ε * (1 : ℝ) = -1 / 3 + ε by ring,
    show -1 / 3 + ε * (-1 : ℝ) = -1 / 3 - ε by ring]

/-- Evaluation of the Haldane Berry curvature integral on $[-1/2, 1/2]^2$:
$$\int_{[-1/2, 1/2]^2} \mathbf{n}_s(\mathbf{t}) \cdot
(\partial_{t_1}\mathbf{n}_s(\mathbf{t}) \times \partial_{t_2}\mathbf{n}_s(\mathbf{t}))\,
d\mathbf{t} = -4\pi.$$ -/
theorem integral_torusUnitBox_haldane_berry {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    (∫ t in torusUnitBox, haldaneUnitVec s t ⬝ᵥ
        (haldaneUnitVecDeriv s 0 t ⨯₃ haldaneUnitVecDeriv s 1 t)) = -4 * Real.pi := by
  let Qp := Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
  let Bp (ε : ℝ) := Set.Ioc (1 / 3 - ε) (1 / 3 + ε) ×ˢ Set.Ioc (-1 / 3 - ε) (-1 / 3 + ε)
  have hpre : MeasurableEquiv.finTwoArrow ⁻¹' Qp = torusUnitBox := by
    ext t; simp [Qp, torusUnitBox_def, Set.mem_pi, Fin.forall_fin_two]
  have hvol_eq : (∫ t in torusUnitBox, berryIntegrand s t) =
      ∫ p in Qp, berryIntegrand s ![p.1, p.2] := by
    rw [← hpre]
    have hmp := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      MeasurableEquiv.finTwoArrow.measurableEmbedding (fun p : ℝ × ℝ ↦ berryIntegrand s ![p.1, p.2])
      Qp
    refine (setIntegral_congr_fun
      (hpre ▸ by rw [torusUnitBox_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
      fun t _ ↦ by congr 1; ext i; fin_cases i <;> rfl).symm.trans hmp
  have hBp_lim : Tendsto (fun ε : ℝ ↦ ∫ p in Bp ε, berryIntegrand s ![p.1, p.2])
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (((continuous_berryIntegrand hs).comp (continuous_pi fun i ↦ by
        fin_cases i <;> fun_prop)).continuousOn :
        ContinuousOn (fun p : ℝ × ℝ ↦ berryIntegrand s ![p.1, p.2])
          (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)))
    have hbound : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖∫ p in Bp ε, berryIntegrand s ![p.1, p.2]‖ ≤ max M 0 * (4 * ε ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 12)] with ε hε
      have hBp_lt : volume (Bp ε) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
      have hBp_real : volume.real (Bp ε) = 4 * ε ^ 2 := by
        rw [Measure.volume_eq_prod, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
          ← Measure.real_def, ← Measure.real_def, Real.volume_real_Ioc_of_le (by linarith [hε.1]),
          Real.volume_real_Ioc_of_le (by linarith [hε.1])]; ring
      exact (norm_setIntegral_le_of_norm_le_const hBp_lt fun p hp ↦
        (hM p ⟨⟨by linarith [hp.1.1, hε.2], by linarith [hp.1.2, hε.2]⟩,
          ⟨by linarith [hp.2.1, hε.2], by linarith [hp.2.2, hε.2]⟩⟩).trans
          (le_max_left M 0)).trans_eq (by rw [hBp_real])
    exact tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound (tendsto_nhdsWithin_of_tendsto_nhds <| by
        simpa using (by fun_prop : Continuous fun ε : ℝ ↦ max M 0 * (4 * ε ^ 2)).tendsto 0)
  have hlim_const := (tendsto_const_nhds (x := ∫ p in Qp, berryIntegrand s ![p.1, p.2])).sub hBp_lim
  rw [sub_zero] at hlim_const
  have hbd_lim : Tendsto (fun ε : ℝ ↦ (∫ p in Qp, berryIntegrand s ![p.1, p.2]) -
      ∫ p in Bp ε, berryIntegrand s ![p.1, p.2]) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-4 * Real.pi)) :=
    (tendsto_boundary_integral_gaugeB hs).congr' <| by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 12)] with ε hε
      exact (integral_punctured_square_eq_boundary hs hε.1 hε.2).symm
  simpa only [berryIntegrand] using hvol_eq.trans (tendsto_nhds_unique hlim_const hbd_lim)

/-- Exact integer bulk Hall conductance $\sigma(H_+, 0) = -1$ for $s \in (0, 1]$ (`thm:3`
verification of `a1`). -/
theorem bulkConductance_haldaneHPos {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    bulkConductance (haldaneHPos s) 0 = -1 := by
  rw [bulkConductance_haldaneHPos_eq_berry hs, integral_torusUnitBox_haldane_berry hs]; push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp [hpi]

/-! ### 4. Coordinate-Swap Unitary, `haldaneHNeg`, Scaling, and Assumption 1 -/

private lemma memℓp_swap (u : LatticeL2 2) : Memℓp (fun x : ℤ × ℤ ↦ u (x.2, x.1)) 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 <|
    (Equiv.prodComm ℤ ℤ).summable_iff.2 (u.2.summable (by norm_num))

private lemma norm_swap_eq (u : LatticeL2 2) :
    ‖(⟨fun x ↦ u (x.2, x.1), memℓp_swap u⟩ : LatticeL2 2)‖ = ‖u‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    simpa [Real.rpow_two] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (⟨fun x ↦ u (x.2, x.1), memℓp_swap u⟩ : LatticeL2 2)).trans <|
      ((Equiv.prodComm ℤ ℤ).tsum_eq fun x : ℤ × ℤ ↦ ‖u x‖ ^ (2 : ℝ)).trans
        (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u).symm

/-- Unitary coordinate-swap symmetry $(U u)(x_1, x_2) = u(x_2, x_1)$ on
$\ell^2(\mathbb{Z}^2, \mathbb{C}^2)$. -/
def swapCoordsEquiv : LatticeL2 2 ≃ₗᵢ[ℂ] LatticeL2 2 where
  toFun u := ⟨fun x ↦ u (x.2, x.1), memℓp_swap u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨fun x ↦ u (x.2, x.1), memℓp_swap u⟩
  left_inv _ := lp.ext (funext fun _ ↦ rfl)
  right_inv _ := lp.ext (funext fun _ ↦ rfl)
  norm_map' := norm_swap_eq

@[simp]
theorem swapCoordsEquiv_apply (u : LatticeL2 2) (x : ℤ × ℤ) :
    swapCoordsEquiv u x = u (x.2, x.1) := by rfl

@[simp]
theorem swapCoordsEquiv_symm : swapCoordsEquiv.symm = swapCoordsEquiv := by ext u x; rfl

private lemma conjStarAlgEquiv_swapCoords_apply (A : LatticeL2 2 →L[ℂ] LatticeL2 2)
    (u : LatticeL2 2) (x : ℤ × ℤ) :
    swapCoordsEquiv.conjStarAlgEquiv A u x = A (swapCoordsEquiv u) (x.2, x.1) := by
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply]

/-- Coordinate-swap unitary symmetry preserves the nearest-neighbor Hamiltonian $H_0$. -/
theorem swapCoordsEquiv_conj_haldaneH0 :
    swapCoordsEquiv.conjStarAlgEquiv haldaneH0 = haldaneH0 := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun ⟨x1, x2⟩ ↦ PiLp.ext fun i ↦ ?_)
  fin_cases i <;>
    (change (swapCoordsEquiv.conjStarAlgEquiv haldaneH0 u (x1, x2)) _ = (haldaneH0 u (x1, x2)) _;
     rw [conjStarAlgEquiv_swapCoords_apply]; simp [e1Vec_def, e2Vec_def]; ring)

/-- Coordinate-swap unitary symmetry reverses the sign of the next-nearest-neighbor operator
$S(s)$. -/
theorem swapCoordsEquiv_conj_haldaneS (s : ℝ) :
    swapCoordsEquiv.conjStarAlgEquiv (haldaneS s) = -haldaneS s := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun ⟨x1, x2⟩ ↦ PiLp.ext fun i ↦ ?_)
  fin_cases i <;>
    (change (swapCoordsEquiv.conjStarAlgEquiv (haldaneS s) u (x1, x2)) _ =
       (-haldaneS s u (x1, x2)) _;
     rw [conjStarAlgEquiv_swapCoords_apply]; simp [e1Vec_def, e2Vec_def]; ring)

/-- Coordinate-swap unitary symmetry intertwines $H_+(s)$ and $H_-(s)$. -/
theorem swapCoordsEquiv_conj_haldaneHPos (s : ℝ) :
    swapCoordsEquiv.conjStarAlgEquiv (haldaneHPos s) = haldaneHNeg s := by
  rw [haldaneHPos_def, map_add, swapCoordsEquiv_conj_haldaneH0, swapCoordsEquiv_conj_haldaneS,
    haldaneHNeg_def, sub_eq_add_neg]

/-- Coordinate-swap unitary symmetry conjugates $\Lambda_1$ to $\Lambda_2$. -/
theorem swapCoordsEquiv_conj_switchOp₁ :
    swapCoordsEquiv.conjStarAlgEquiv (switchOp₁ 2 0) = switchOp₂ 2 0 := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun x ↦ ?_)
  rw [conjStarAlgEquiv_swapCoords_apply, switchOp₁_def, switchOp₂_def, indOp_apply, indOp_apply,
    swapCoordsEquiv_apply]; by_cases h : 0 ≤ x.2 <;> simp [h]

/-- Coordinate-swap unitary symmetry conjugates $\Lambda_2$ to $\Lambda_1$. -/
theorem swapCoordsEquiv_conj_switchOp₂ :
    swapCoordsEquiv.conjStarAlgEquiv (switchOp₂ 2 0) = switchOp₁ 2 0 := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun x ↦ ?_)
  rw [conjStarAlgEquiv_swapCoords_apply, switchOp₂_def, switchOp₁_def, indOp_apply, indOp_apply,
    swapCoordsEquiv_apply]; by_cases h : 0 ≤ x.1 <;> simp [h]

/-- Coordinate-swap unitary conjugation commutes with forming the Fermi spectral projection
$P_\lambda(H)$. -/
theorem spectralProj_conj_swapCoords (H : LatticeL2 2 →L[ℂ] LatticeL2 2) (lam : ℝ) :
    swapCoordsEquiv.conjStarAlgEquiv (spectralProj H lam) =
      spectralProj (swapCoordsEquiv.conjStarAlgEquiv H) lam := by
  let e : (LatticeL2 2 →L[ℂ] LatticeL2 2) ≃⋆ₐ[ℝ] (LatticeL2 2 →L[ℂ] LatticeL2 2) :=
    swapCoordsEquiv.conjStarAlgEquiv.restrictScalars ℝ
  have he_sa : ∀ X : LatticeL2 2 →L[ℂ] LatticeL2 2, IsSelfAdjoint X ↔ IsSelfAdjoint (e X) :=
    fun X ↦ ⟨fun hX ↦ hX.map e, fun hX ↦ by simpa only [e.symm_apply_apply] using hX.map e.symm⟩
  have htr := cfc_eq_cfc_transfer e swapCoordsEquiv.continuous_conjStarAlgEquiv he_sa
    ((Set.Iio lam).indicator (1 : ℝ → ℝ)) (e H)
  rw [e.symm_apply_apply] at htr
  simpa only [spectralProj_def, e, StarAlgEquiv.restrictScalars_apply] using htr.symm

private lemma conj_bulkConductanceOp_haldaneHPos (s : ℝ) :
    swapCoordsEquiv.conjStarAlgEquiv (bulkConductanceOp (haldaneHPos s) 0) =
      -bulkConductanceOp (haldaneHNeg s) 0 := by
  have hcomm (A B : LatticeL2 2 →L[ℂ] LatticeL2 2) :
      swapCoordsEquiv.conjStarAlgEquiv (opComm A B) =
        opComm (swapCoordsEquiv.conjStarAlgEquiv A) (swapCoordsEquiv.conjStarAlgEquiv B) := by
    simp only [opComm_def, map_sub, map_mul]
  rw [bulkConductanceOp_def, bulkConductanceOp_def, map_mul, hcomm, hcomm, hcomm,
    spectralProj_conj_swapCoords, swapCoordsEquiv_conj_haldaneHPos,
    swapCoordsEquiv_conj_switchOp₁, swapCoordsEquiv_conj_switchOp₂, opComm_swap, mul_neg]

private def swapCoordsOp : LatticeL2 2 →L[ℂ] LatticeL2 2 :=
  swapCoordsEquiv.toLinearIsometry.toContinuousLinearMap

private lemma swapCoordsOp_comp : swapCoordsOp ∘L swapCoordsOp = ContinuousLinearMap.id ℂ _ := by
  ext u x; simp [swapCoordsOp]

private lemma conj_swapCoords_eq_comp (T : LatticeL2 2 →L[ℂ] LatticeL2 2) :
    swapCoordsEquiv.conjStarAlgEquiv T = swapCoordsOp ∘L (T ∘L swapCoordsOp) := by
  ext u x; simp [swapCoordsOp]

private lemma haldaneHPos_nuclearENorm_lt_top {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    (bulkConductanceOp (haldaneHPos s) 0).nuclearENorm < ⊤ := by
  have hT := mem_traceClass_bulkConductanceOp_haldaneHPos hs
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at hT

/-- Trace-class membership of the bulk Hall conductance operator
`bulkConductanceOp (haldaneHNeg s) 0` for $s \in (0, 1]$. -/
theorem mem_traceClass_bulkConductanceOp_haldaneHNeg {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    bulkConductanceOp (haldaneHNeg s) 0 ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 2) (LatticeL2 2)).finiteSubmodule := by
  have hTU := comp_right_mem_traceClass_of_nuclearENorm_lt_top (haldaneHPos_nuclearENorm_lt_top hs)
    swapCoordsOp
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at hTU
  have hUTU := comp_left_mem_traceClass_of_nuclearENorm_lt_top hTU swapCoordsOp
  rw [← conj_swapCoords_eq_comp, conj_bulkConductanceOp_haldaneHPos] at hUTU
  simpa using neg_mem hUTU

/-- Opposite bulk Hall conductances $\sigma(H_-, 0) = -\sigma(H_+, 0)$ via coordinate-swap
symmetry. -/
theorem bulkConductance_haldaneHNeg_eq_neg {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    bulkConductance (haldaneHNeg s) 0 = -bulkConductance (haldaneHPos s) 0 := by
  let T := bulkConductanceOp (haldaneHPos s) 0
  have hTU := comp_right_mem_traceClass_of_nuclearENorm_lt_top (haldaneHPos_nuclearENorm_lt_top hs)
    swapCoordsOp
  have htr : (swapCoordsOp ∘L (T ∘L swapCoordsOp)).operatorTrace = T.operatorTrace := by
    rw [operatorTrace_comp_comm_of_mem_traceClass hTU swapCoordsOp, ContinuousLinearMap.comp_assoc,
      swapCoordsOp_comp, ContinuousLinearMap.comp_id]
  have hneg : bulkConductanceOp (haldaneHNeg s) 0 = -(swapCoordsOp ∘L (T ∘L swapCoordsOp)) := by
    rw [← conj_swapCoords_eq_comp, conj_bulkConductanceOp_haldaneHPos, neg_neg]
  rw [bulkConductance_def, bulkConductance_def, hneg, operatorTrace_neg, htr, mul_neg]

/-- Exact integer bulk Hall conductance $\sigma(H_-, 0) = 1$ for $s \in (0, 1]$ (`thm:3`
verification of `a1`). -/
theorem bulkConductance_haldaneHNeg {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    bulkConductance (haldaneHNeg s) 0 = 1 := by
  rw [bulkConductance_haldaneHNeg_eq_neg hs, bulkConductance_haldaneHPos hs]; norm_num

/-- Positive scaling invariance of the Haldane bulk conductance $\sigma(c H_+, 0) = -1$ for
$c > 0$ and $s \in (0, 1]$. -/
theorem bulkConductance_smul_haldaneHPos {s c : ℝ} (hs : s ∈ Set.Ioc 0 1) (hc : 0 < c) :
    bulkConductance ((c : ℂ) • haldaneHPos s) 0 = -1 := by
  rw [bulkConductance_smul_pos (isSelfAdjoint_haldaneHPos s) hc, bulkConductance_haldaneHPos hs]

/-- Positive scaling invariance of the Haldane bulk conductance $\sigma(c H_-, 0) = 1$ for
$c > 0$ and $s \in (0, 1]$. -/
theorem bulkConductance_smul_haldaneHNeg {s c : ℝ} (hs : s ∈ Set.Ioc 0 1) (hc : 0 < c) :
    bulkConductance ((c : ℂ) • haldaneHNeg s) 0 = 1 := by
  rw [bulkConductance_smul_pos (isSelfAdjoint_haldaneHNeg s) hc, bulkConductance_haldaneHNeg hs]

private lemma isSelfAdjoint_real_smul {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d} (c : ℝ)
    (hH : IsSelfAdjoint H) : IsSelfAdjoint ((c : ℂ) • H) := by
  rw [isSelfAdjoint_iff', map_smulₛₗ, Complex.conj_ofReal, isSelfAdjoint_iff'.1 hH]

private lemma isSpectralGap_smul_pos {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d} {a b c : ℝ}
    (hc : 0 < c) (hG : IsSpectralGap H (Set.Ioo a b)) :
    IsSpectralGap ((c : ℂ) • H) (Set.Ioo (c * a) (c * b)) := by
  rw [isSpectralGap_iff] at hG ⊢
  refine ⟨let ⟨x, hx⟩ := hG.1; ⟨c * x, mul_lt_mul_of_pos_left hx.1 hc,
      mul_lt_mul_of_pos_left hx.2 hc⟩, Set.ordConnected_Ioo, ?_⟩
  have hreal : (c : ℂ) • H = c • H := Complex.coe_smul c H
  have hspec_eq : spectrum ℝ (c • H) = (c * ·) '' spectrum ℝ H := by
    let u : ℝˣ := Units.mk0 c hc.ne'
    rw [show c • H = u • H from (Units.smul_def u H).symm, spectrum.unit_smul_eq_smul H u]; ext r
    simp only [Set.mem_smul_set, Units.smul_def, smul_eq_mul, Set.mem_image, u, Units.val_mk0]
  rw [hreal, hspec_eq, Set.disjoint_left]
  rintro _ ⟨ha, hb⟩ ⟨x, hx, rfl⟩
  exact Set.disjoint_left.1 hG.2.2 ⟨(mul_lt_mul_iff_right₀ hc).1 ha,
    (mul_lt_mul_iff_right₀ hc).1 hb⟩ hx

private lemma assumption1_haldane_of_scale {ν s c lam₀ : ℝ} (hs : s ∈ Set.Ioc 0 1) (hc : 0 < c)
    (hlam₀ : 0 < lam₀) (hl : ∀ ξ, lam₀ * s ≤ haldaneLambda s ξ)
    (hsrP : IsShortRange ν ((c : ℂ) • haldaneHPos s))
    (hsrN : IsShortRange ν ((c : ℂ) • haldaneHNeg s)) :
    Assumption1 ν ((c : ℂ) • haldaneHPos s) ((c : ℂ) • haldaneHNeg s)
      (Set.Ioo (-(c * lam₀ * s)) (c * lam₀ * s)) := by
  have hGp : IsSpectralGap ((c : ℂ) • haldaneHPos s)
      (Set.Ioo (-(c * lam₀ * s)) (c * lam₀ * s)) := by
    convert isSpectralGap_smul_pos hc
      (isSpectralGap_haldaneHPos (mul_pos hlam₀ hs.1) hl) using 2 <;> ring
  have hGn : IsSpectralGap ((c : ℂ) • haldaneHNeg s)
      (Set.Ioo (-(c * lam₀ * s)) (c * lam₀ * s)) := by
    convert isSpectralGap_smul_pos hc
      (isSpectralGap_haldaneHNeg (mul_pos hlam₀ hs.1) hl) using 2 <;> ring
  have hsaP := isSelfAdjoint_real_smul c (isSelfAdjoint_haldaneHPos s)
  have hsaN := isSelfAdjoint_real_smul c (isSelfAdjoint_haldaneHNeg s)
  refine ⟨hsaP, hsaN, hsrP, hsrN, hGp, hGn, fun lam hlam ↦ ?_⟩
  have hpos : 0 < c * lam₀ * s := mul_pos (mul_pos hc hlam₀) hs.1
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(c * lam₀ * s)) (c * lam₀ * s) := ⟨neg_lt_zero.2 hpos, hpos⟩
  rw [bulkConductance_eq_of_isSpectralGap hsaP hGp hlam h0,
    bulkConductance_eq_of_isSpectralGap hsaN hGn hlam h0,
    bulkConductance_smul_haldaneHPos hs hc, bulkConductance_smul_haldaneHNeg hs hc]; norm_num

/-- Verification of Assumption 1 (`\label{a1}`) for the unscaled Haldane bulk pair
$(H_+(s), H_-(s))$ with $\nu \in (0, 1/4]$ and $s \in (0, 1]$. -/
theorem assumption1_haldane :
    ∃ lam₀ > 0, ∀ ν ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      Assumption1 ν (haldaneHPos s) (haldaneHNeg s) (Set.Ioo (-(lam₀ * s)) (lam₀ * s)) := by
  obtain ⟨lam₀, hlam₀, hl⟩ := exists_pos_haldaneLambda_ge
  refine ⟨lam₀, hlam₀, fun ν hν s hs ↦ ?_⟩
  simpa using assumption1_haldane_of_scale hs one_pos hlam₀ (hl s hs)
    (by simpa using isShortRange_haldaneHPos hν.1 hν.2 hs)
    (by simpa using isShortRange_haldaneHNeg hν.1 hν.2 hs)

/-- Verification of Assumption 1 (`\label{a1}`) for the uniformly rescaled Haldane bulk pair
$(c_\nu H_+(s), c_\nu H_-(s))$ for all $\nu \in (0, 1]$ and $s \in (0, 1]$. -/
theorem assumption1_haldane_scaled :
    ∃ lam₀ > 0, ∀ ν ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      Assumption1 ν ((haldaneScale ν : ℂ) • haldaneHPos s)
        ((haldaneScale ν : ℂ) • haldaneHNeg s)
        (Set.Ioo (-(haldaneScale ν * lam₀ * s)) (haldaneScale ν * lam₀ * s)) := by
  obtain ⟨lam₀, hlam₀, hl⟩ := exists_pos_haldaneLambda_ge
  exact ⟨lam₀, hlam₀, fun ν hν s hs ↦ assumption1_haldane_of_scale hs (haldaneScale_pos hν.1)
    hlam₀ (hl s hs) (isShortRange_smul_haldaneHPos hν hs) (isShortRange_smul_haldaneHNeg hν hs)⟩

end Papers.arxiv_2311_00918
