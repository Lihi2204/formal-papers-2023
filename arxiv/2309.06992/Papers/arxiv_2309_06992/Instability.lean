module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Mohamed Maghenem,
and Emmanuel Witrant, "On the Intelligent Proportional Controller Applied to Linear Systems",
arXiv:2309.06992, https://arxiv.org/abs/2309.06992. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_06992.ClosedLoop

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Instability and Lack of Exponential Stability for Delayed iP Control

Formalization of Section IV-B (`\label{thm2}`, Theorem 1) of Mohamed Camil Belhadjoudja, Mohamed
Maghenem, and Emmanuel Witrant, *On the Intelligent Proportional Controller Applied to Linear
Systems* (`arXiv:2309.06992v1`, `MFC.tex`):

* Smooth exponential-mode closed-loop trajectories `(y, u)` constructed from roots of the
  characteristic quasi-polynomial `neutralCharFun (neutralPDClosedLoopCoeff α Kd) α τ`.
* Instability in the sense of Lyapunov whenever a characteristic root lies in the open right
  half-plane (`0 < z.re`), and failure of exponential stability whenever a sequence of
  characteristic roots approaches the imaginary axis (`(z_k).re → 0`).
* Theorem 1:
  1. `not_isExpStableIPClosedLoop_of_gt_succ`: if $a > b + 1$, the closed-loop origin is not
     exponentially stable for any $\alpha \in \mathbb{R}^*$, $K \in \mathbb{R}$, and $\tau > 0$.
  2. `not_isStableIPClosedLoop_of_advanced`: if $a = b + 1$, $\alpha = -\beta_1 / \alpha_1$, and
     at least one lower-order gain does not match $\alpha_i = K_{di}$, the closed-loop system is
     of advanced type and its origin is unstable (hence not exponentially stable).
  3. `not_isStableIPClosedLoop_of_neutral_supercritical` and
     `not_isExpStableIPClosedLoop_of_neutral_critical`: if $a = b + 1$ and
     $\alpha \neq -\beta_1 / \alpha_1$, the origin is unstable when
     $|\alpha_1 / (\alpha_1 + \beta_1 / \alpha)| > 1$ and not exponentially stable when
     $|\alpha_1 / (\alpha_1 + \beta_1 / \alpha)| = 1$.

## Source correspondence

* `MFC.tex` (`arXiv:2309.06992v1`, Section IV-B):
  * Modal trajectory construction & non-decay criteria: `isIPClosedLoopSol_re_mul_exp`,
    `exists_modal_isIPClosedLoopSol`, `not_isStableIPClosedLoop_of_charRoot_re_pos`,
    `not_isExpStableIPClosedLoop_of_charRoot_re_tendsto_zero`.
  * Theorem 1: `not_isExpStableIPClosedLoop_of_gt_succ`,
    `not_isStableIPClosedLoop_of_advanced`, `not_isExpStableIPClosedLoop_of_advanced`,
    `not_isStableIPClosedLoop_of_neutral_supercritical`,
    `not_isExpStableIPClosedLoop_of_neutral_supercritical`,
    `not_isExpStableIPClosedLoop_of_neutral_critical`,
    `ipClosedLoop_instability_and_non_exp_stability`.

## Formalization Notes

* Standing assumptions from Section I (Notation) and Section II,
  namely $\tau > 0$ and $\alpha_1 \beta_1 \neq 0$, are made explicit in all theorem hypotheses.
-/

@[expose] public section

open Filter Polynomial Set
open scoped Topology

namespace Papers.arxiv_2309_06992

section ModalSolutions

private lemma contDiff_re_mul_exp (w z : ℂ) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ (w * Complex.exp (z * (s : ℂ))).re) := by
  have h1 : ContDiff ℝ ⊤ (fun s : ℝ ↦ z * (s : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ ⊤ (fun s : ℝ ↦ w * Complex.exp (z * (s : ℂ))) :=
    contDiff_const.mul h1.cexp
  exact Complex.reCLM.contDiff.comp h2

private lemma hasDerivAt_re_mul_exp_mode (w z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (w * Complex.exp (z * (s : ℂ))).re)
      (w * z * Complex.exp (z * (t : ℂ))).re t := by
  have hd_lin : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) (z * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd_lin.cexp.const_mul w)).congr_deriv
    (by simp only [Complex.reCLM_apply]; congr 1; ring)

private lemma descendingPoly_neutralPDClosedLoopCoeff {a b : ℕ} (hab : b < a)
    (α : Fin (a + 1) → ℝ) (Kd : Fin (b + 2) → ℝ) :
    descendingPoly (neutralPDClosedLoopCoeff α Kd) = descendingPoly α - descendingPoly Kd := by
  ext k
  simp only [Polynomial.coeff_sub, coeff_descendingPoly, neutralPDClosedLoopCoeff_apply]
  by_cases hka : k ≤ a
  · simp only [hka, ↓reduceDIte]
    by_cases hkb : k ≤ b + 1
    · have hkb' : a - (a - k) ≤ b + 1 := by omega
      simp only [hkb', hkb, ↓reduceDIte]
      congr 2; apply Fin.ext; dsimp; omega
    · have hkb' : ¬ (a - (a - k) ≤ b + 1) := by omega
      simp [hkb', hkb]
  · have hkb : ¬ (k ≤ b + 1) := by omega
    simp [hka, hkb]

private lemma neutralCharFun_closedLoop_eq {a b : ℕ} (hab : b < a)
    (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ) (αCtrl K τ : ℝ) (z : ℂ) :
    neutralCharFun (neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)) α τ z =
      (1 - Complex.exp (-(τ : ℂ) * z)) * Polynomial.aeval z (descendingPoly α) +
        (1 / (αCtrl : ℂ)) * ((K : ℂ) + z) * Polynomial.aeval z (descendingPoly β) := by
  rw [neutralCharFun_def, PaperLib.Polynomial.delayQuasiPoly_def,
    descendingPoly_neutralPDClosedLoopCoeff hab, map_sub,
    descendingPoly_ipEquivalentPDGains]
  simp only [map_neg, map_mul, map_add, Polynomial.aeval_C, Polynomial.aeval_X]
  change Polynomial.aeval z (descendingPoly α) -
      (-(((1 / αCtrl : ℝ) : ℂ) * (z + (K : ℂ)) * Polynomial.aeval z (descendingPoly β))) -
    Complex.exp (-(τ : ℂ) * z) * Polynomial.aeval z (descendingPoly α) = _
  push_cast
  ring

/-- Explicit smooth exponential-mode solution `(y, u)` of the delayed iP closed-loop system
associated with complex weights `(w_y, w_u)` and frequency `z : ℂ` satisfying the algebraic modal
compatibility conditions. -/
theorem isIPClosedLoopSol_re_mul_exp {a b : ℕ}
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} {αCtrl K τ : ℝ}
    (hαCtrl : αCtrl ≠ 0) {z w_y w_u : ℂ}
    (hplant_alg : w_y * Polynomial.aeval z (descendingPoly α) =
      w_u * Polynomial.aeval z (descendingPoly β))
    (hctrl_alg : w_u * (1 - Complex.exp (-(τ : ℂ) * z)) =
      -(1 / (αCtrl : ℂ)) * ((K : ℂ) + z) * w_y) :
    IsIPClosedLoopSol α β αCtrl K τ
      (fun t ↦ (w_y * Complex.exp (z * (t : ℂ))).re)
      (fun t ↦ (w_u * Complex.exp (z * (t : ℂ))).re) := by
  let y : ℝ → ℝ := fun t ↦ (w_y * Complex.exp (z * (t : ℂ))).re
  let u : ℝ → ℝ := fun t ↦ (w_u * Complex.exp (z * (t : ℂ))).re
  refine ⟨(contDiff_re_mul_exp w_y z).of_le le_top, (contDiff_re_mul_exp w_u z).of_le le_top,
    fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · change linearDiffOp α (fun s ↦ (w_y * Complex.exp (z * (s : ℂ))).re) t =
      linearDiffOp β (fun s ↦ (w_u * Complex.exp (z * (s : ℂ))).re) t
    rw [linearDiffOp_re_mul_exp, linearDiffOp_re_mul_exp, hplant_alg]
  · rw [ipControlLaw_delayedEstF_eq hαCtrl]
    have hshift : u (t - τ) =
        (w_u * Complex.exp (-(τ : ℂ) * z) * Complex.exp (z * (t : ℂ))).re := by
      dsimp only [u]; congr 1
      rw [Complex.ofReal_sub, mul_sub, sub_eq_neg_add, Complex.exp_add]
      have harg : -(z * (τ : ℂ)) = -(τ : ℂ) * z := by ring
      rw [harg]; ring
    have hderiv : deriv y t = (w_y * z * Complex.exp (z * (t : ℂ))).re :=
      (hasDerivAt_re_mul_exp_mode w_y z t).deriv
    have hlhs : u t - u (t - τ) =
        (w_u * (1 - Complex.exp (-(τ : ℂ) * z)) * Complex.exp (z * (t : ℂ))).re := by
      rw [hshift]; dsimp only [u]; rw [← Complex.sub_re]; congr 1; ring
    have hrhs : -(1 / αCtrl) * (K * y t + deriv y t) =
        ((-(1 / (αCtrl : ℂ)) * ((K : ℂ) + z) * w_y) * Complex.exp (z * (t : ℂ))).re := by
      rw [hderiv]; dsimp only [y]
      have h1 : (K : ℝ) * (w_y * Complex.exp (z * (t : ℂ))).re =
          ((K : ℂ) * w_y * Complex.exp (z * (t : ℂ))).re := by
        rw [← Complex.re_ofReal_mul]; congr 1; ring
      have h2 : -(1 / αCtrl) * (((K : ℂ) * w_y * Complex.exp (z * (t : ℂ))).re +
          (w_y * z * Complex.exp (z * (t : ℂ))).re) =
          (((-(1 / αCtrl) : ℝ) : ℂ) * ((K : ℂ) * w_y * Complex.exp (z * (t : ℂ)) +
            w_y * z * Complex.exp (z * (t : ℂ)))).re := by
        rw [← Complex.add_re, ← Complex.re_ofReal_mul]
      rw [h1, h2]; congr 1; push_cast; ring
    linarith [show u t - u (t - τ) = -(1 / αCtrl) * (K * y t + deriv y t) by
      rw [hlhs, hrhs, hctrl_alg]]

/-- Existence of a nonzero smooth exponential-mode closed-loop solution `(y, u)` for any
characteristic root `z : ℂ` with either `Complex.exp (-(τ : ℂ) * z) ≠ 1` or
`Polynomial.aeval z (descendingPoly β) ≠ 0`. -/
theorem exists_modal_isIPClosedLoopSol {a b : ℕ} (hab : b < a)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} {αCtrl K τ : ℝ}
    (hαCtrl : αCtrl ≠ 0) {z : ℂ}
    (hroot : neutralCharFun (neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)) α τ z = 0)
    (hside : Complex.exp (-(τ : ℂ) * z) ≠ 1 ∨ Polynomial.aeval z (descendingPoly β) ≠ 0) :
    ∃ w_y w_u : ℂ, w_y ≠ 0 ∧ (z.im = 0 → w_y.re ≠ 0) ∧
      IsIPClosedLoopSol α β αCtrl K τ
        (fun t ↦ (w_y * Complex.exp (z * (t : ℂ))).re)
        (fun t ↦ (w_u * Complex.exp (z * (t : ℂ))).re) := by
  have hchar := neutralCharFun_closedLoop_eq hab α β αCtrl K τ z
  rw [hroot] at hchar
  by_cases hexp : Complex.exp (-(τ : ℂ) * z) = 1
  · have hβz : Polynomial.aeval z (descendingPoly β) ≠ 0 :=
      hside.resolve_left (not_not.mpr hexp)
    have hKz : (K : ℂ) + z = 0 := by
      have hmul :
          (1 / (αCtrl : ℂ)) * ((K : ℂ) + z) * Polynomial.aeval z (descendingPoly β) = 0 := by
        rw [hexp, sub_self, zero_mul, zero_add] at hchar
        exact hchar.symm
      have hαc : (1 / (αCtrl : ℂ)) ≠ 0 := one_div_ne_zero (Complex.ofReal_ne_zero.mpr hαCtrl)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hβz)).resolve_left hαc
    refine ⟨Polynomial.aeval z (descendingPoly β), Polynomial.aeval z (descendingPoly α),
      hβz, fun hzim ↦ ?_, isIPClosedLoopSol_re_mul_exp hαCtrl (by ring) ?_⟩
    · have hz_real : z = (z.re : ℂ) := Complex.ext rfl hzim
      have him0 : (Polynomial.aeval z (descendingPoly β)).im = 0 := by
        rw [aeval_descendingPoly, Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hz_real, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
      exact fun hre0 ↦ hβz (Complex.ext hre0 him0)
    · rw [hexp, hKz]; ring
  · have hden : 1 - Complex.exp (-(τ : ℂ) * z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hexp)
    let w_u : ℂ :=
      -(1 / (αCtrl : ℂ)) * ((K : ℂ) + z) / (1 - Complex.exp (-(τ : ℂ) * z))
    refine ⟨1, w_u, one_ne_zero, fun _ ↦ one_ne_zero,
      isIPClosedLoopSol_re_mul_exp hαCtrl ?_ ?_⟩
    · dsimp only [w_u]
      rw [one_mul, div_mul_eq_mul_div, eq_div_iff hden]
      have hneg := add_eq_zero_iff_eq_neg.mp hchar.symm
      calc Polynomial.aeval z (descendingPoly α) * (1 - Complex.exp (-(τ : ℂ) * z))
          = (1 - Complex.exp (-(τ : ℂ) * z)) * Polynomial.aeval z (descendingPoly α) := mul_comm _ _
        _ = -((1 / (αCtrl : ℂ)) * ((K : ℂ) + z) * Polynomial.aeval z (descendingPoly β)) := hneg
        _ = -(1 / (αCtrl : ℂ)) * ((K : ℂ) + z) * Polynomial.aeval z (descendingPoly β) := by ring
    · dsimp only [w_u]
      rw [div_mul_cancel₀ _ hden, mul_one]

end ModalSolutions

section ModalGrowthCriteria

private lemma historySupNorm_re_mul_exp_le {τ : ℝ} (hτ : 0 < τ) (w z : ℂ) :
    ODE.historySupNorm τ (fun t : ℝ ↦ (w * Complex.exp (z * (t : ℂ))).re) ≤
      ‖w‖ * max 1 (Real.exp (-z.re * τ)) := by
  refine ODE.historySupNorm_le_of_forall_le hτ.le fun θ hθ ↦ ?_
  rw [Real.norm_eq_abs]
  calc |(w * Complex.exp (z * (θ : ℂ))).re|
      ≤ ‖w * Complex.exp (z * (θ : ℂ))‖ := Complex.abs_re_le_norm _
    _ = ‖w‖ * Real.exp ((z * (θ : ℂ)).re) := by rw [norm_mul, Complex.norm_exp]
    _ = ‖w‖ * Real.exp (z.re * θ) := by simp
    _ ≤ ‖w‖ * max 1 (Real.exp (-z.re * τ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
        by_cases hz : 0 ≤ z.re
        · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hz hθ.2)).trans
            (le_max_left _ _)
        · push Not at hz
          have hle : z.re * θ ≤ -z.re * τ := by nlinarith [hθ.1]
          exact (Real.exp_le_exp.mpr hle).trans (le_max_right _ _)

private lemma exists_large_time_re_mul_exp_ge {w z : ℂ} (hw : w ≠ 0) (T : ℝ) :
    ∃ t ≥ T, (if z.im = 0 then |w.re| else ‖w‖) * Real.exp (z.re * t) ≤
      |(w * Complex.exp (z * (t : ℂ))).re| := by
  by_cases hzim : z.im = 0
  · simp only [hzim, ↓reduceIte]
    refine ⟨max T 0, le_max_left T 0, ?_⟩
    have hz_eq : z * ((max T 0 : ℝ) : ℂ) = ((z.re * max T 0 : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hzim])
    rw [hz_eq, ← Complex.ofReal_exp, mul_comm w, Complex.re_ofReal_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), mul_comm]
  · simp only [hzim, ↓reduceIte]
    set θ₀ : ℝ := Complex.arg w
    have hw_polar : (‖w‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) = w :=
      Complex.norm_mul_exp_arg_mul_I w
    have hval : ∀ t : ℝ,
        (w * Complex.exp (z * (t : ℂ))).re =
          ‖w‖ * Real.exp (z.re * t) * Real.cos (θ₀ + z.im * t) := fun t ↦ by
      have hexp_eq : w * Complex.exp (z * (t : ℂ)) =
          ((‖w‖ * Real.exp (z.re * t) : ℝ) : ℂ) *
            Complex.exp (((θ₀ + z.im * t : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [← hw_polar]
        have hz_split : z * (t : ℂ) =
            ((z.re * t : ℝ) : ℂ) + ((z.im * t : ℝ) : ℂ) * Complex.I :=
          Complex.ext (by simp) (by simp)
        rw [hz_split, Complex.exp_add]
        have hsum_I : (((θ₀ + z.im * t : ℝ) : ℂ) * Complex.I) =
            (θ₀ : ℂ) * Complex.I + ((z.im * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hsum_I, Complex.exp_add]
        push_cast
        ring
      rw [hexp_eq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_assoc]
    rcases lt_or_gt_of_ne hzim with hneg | hpos
    · obtain ⟨m, hm⟩ := exists_int_lt ((z.im * max T 0 + θ₀) / (2 * Real.pi))
      have hm_lt : (m : ℝ) * (2 * Real.pi) < z.im * max T 0 + θ₀ :=
        (lt_div_iff₀ (by positivity)).mp hm
      let t : ℝ := (2 * (m : ℝ) * Real.pi - θ₀) / z.im
      have ht_ge : max T 0 ≤ t := by
        dsimp only [t]; rw [le_div_iff_of_neg hneg]; linarith
      refine ⟨t, (le_max_left T 0).trans ht_ge, ?_⟩
      rw [hval t]
      have harg : θ₀ + z.im * t = (m : ℝ) * (2 * Real.pi) := by
        dsimp only [t]; rw [mul_div_cancel₀ _ hzim]; ring
      rw [harg, Real.cos_int_mul_two_pi, mul_one, abs_of_pos
        (mul_pos (norm_pos_iff.mpr hw) (Real.exp_pos _))]
    · obtain ⟨m, hm⟩ := exists_int_gt ((z.im * max T 0 + θ₀) / (2 * Real.pi))
      have hm_gt : z.im * max T 0 + θ₀ < (m : ℝ) * (2 * Real.pi) :=
        (div_lt_iff₀ (by positivity)).mp hm
      let t : ℝ := (2 * (m : ℝ) * Real.pi - θ₀) / z.im
      have ht_ge : max T 0 ≤ t := by
        dsimp only [t]; rw [le_div_iff₀ hpos]; linarith
      refine ⟨t, (le_max_left T 0).trans ht_ge, ?_⟩
      rw [hval t]
      have harg : θ₀ + z.im * t = (m : ℝ) * (2 * Real.pi) := by
        dsimp only [t]; rw [mul_div_cancel₀ _ hzim]; ring
      rw [harg, Real.cos_int_mul_two_pi, mul_one, abs_of_pos
        (mul_pos (norm_pos_iff.mpr hw) (Real.exp_pos _))]

/-- Any characteristic root in the open right half-plane (`0 < z.re`) renders the closed-loop
delayed iP system unstable in the sense of Lyapunov (and hence not exponentially stable). -/
theorem not_isStableIPClosedLoop_of_charRoot_re_pos {a b : ℕ} (hab : b < a)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} {αCtrl K τ : ℝ}
    (hαCtrl : αCtrl ≠ 0) (hτ : 0 < τ) {z : ℂ} (hz_re : 0 < z.re)
    (hroot :
      neutralCharFun (neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)) α τ z = 0) :
    ¬ IsStableIPClosedLoop α β αCtrl K τ := by
  have hexp_ne : Complex.exp (-(τ : ℂ) * z) ≠ 1 := by
    intro h1
    have hnorm := congrArg norm h1
    rw [Complex.norm_exp, norm_one] at hnorm
    have hre : (-(τ : ℂ) * z).re = -τ * z.re := by simp
    rw [hre, Real.exp_eq_one_iff] at hnorm
    nlinarith
  obtain ⟨w_y, w_u, hw_ne, hw_real, hsol₀⟩ :=
    exists_modal_isIPClosedLoopSol hab hαCtrl hroot (Or.inl hexp_ne)
  intro hstab
  obtain ⟨δ, hδ, hbound⟩ := hstab 1 zero_lt_one
  let y₀ : ℝ → ℝ := fun t ↦ (w_y * Complex.exp (z * (t : ℂ))).re
  let u₀ : ℝ → ℝ := fun t ↦ (w_u * Complex.exp (z * (t : ℂ))).re
  let D : ℝ := ‖w_y‖ * max 1 (Real.exp (-z.re * τ)) + 1
  have hD_pos : 0 < D := by
    have : 0 ≤ ‖w_y‖ * max 1 (Real.exp (-z.re * τ)) :=
      mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
    dsimp only [D]; linarith
  let c : ℝ := δ / D
  have hc_pos : 0 < c := div_pos hδ hD_pos
  have hnorm : ODE.historySupNorm τ (c • y₀) ≤ δ := by
    rw [ODE.historySupNorm_smul, abs_of_pos hc_pos]
    have hle := historySupNorm_re_mul_exp_le hτ w_y z
    calc c * ODE.historySupNorm τ y₀
        ≤ c * (D - 1) := mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) hc_pos.le
      _ ≤ c * D := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      _ = δ := div_mul_cancel₀ δ hD_pos.ne'
  let cw : ℝ := if z.im = 0 then |w_y.re| else ‖w_y‖
  have hcw_pos : 0 < cw := by
    dsimp only [cw]; split_ifs with hzim
    · exact abs_pos.mpr (hw_real hzim)
    · exact norm_pos_iff.mpr hw_ne
  have ht_ev : ∀ᶠ t : ℝ in atTop, 2 / (c * cw) < Real.exp (z.re * t) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hz_re)).eventually_gt_atTop _
  obtain ⟨T, hT⟩ := eventually_atTop.mp ht_ev
  obtain ⟨t, ht_ge, ht_val⟩ := exists_large_time_re_mul_exp_ge hw_ne (max T 0)
  have hlt := hT t ((le_max_left T 0).trans ht_ge)
  have h1 : 2 < c * (cw * Real.exp (z.re * t)) := by
    have hmul := mul_lt_mul_of_pos_left hlt (mul_pos hc_pos hcw_pos)
    rw [mul_div_cancel₀ _ (mul_pos hc_pos hcw_pos).ne'] at hmul
    linarith
  have hyt : |(c • y₀) t| ≤ 1 :=
    hbound (c • y₀) (c • u₀) (hsol₀.smul c) hnorm t ((le_max_right T 0).trans ht_ge)
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc_pos] at hyt
  dsimp only [cw, y₀] at h1 ht_val
  linarith [mul_le_mul_of_nonneg_left ht_val hc_pos.le]

/-- A sequence of distinct characteristic roots approaching the imaginary axis (`(z_k).re → 0`)
precludes exponential stability of the closed-loop delayed iP system. -/
theorem not_isExpStableIPClosedLoop_of_charRoot_re_tendsto_zero {a b : ℕ} (hab : b < a)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} (hβ0 : β 0 ≠ 0) {αCtrl K τ : ℝ}
    (hαCtrl : αCtrl ≠ 0) (hτ : 0 < τ) {z : ℕ → ℂ} (hinj : Function.Injective z)
    (hroots : ∀ k : ℕ,
      neutralCharFun (neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K)) α τ (z k) = 0)
    (hre_zero : Tendsto (fun k : ℕ ↦ (z k).re) atTop (𝓝 0)) :
    ¬ IsExpStableIPClosedLoop α β αCtrl K τ := by
  intro ⟨κ, hκ, σ, hσ, hbound⟩
  let PβC : ℂ[X] := Polynomial.map (algebraMap ℝ ℂ) (descendingPoly β)
  have hPβC_ne : PβC ≠ 0 := by
    simpa [PβC] using
      (Polynomial.map_injective _ (algebraMap ℝ ℂ).injective).ne (descendingPoly_ne_zero hβ0)
  let badFin : Finset ℕ := PβC.roots.toFinset.preimage z hinj.injOn
  have hev_nonroot : ∀ᶠ k : ℕ in atTop, Polynomial.aeval (z k) (descendingPoly β) ≠ 0 := by
    refine Filter.eventually_atTop.mpr ⟨badFin.sup id + 1, fun k hk hzero ↦ ?_⟩
    have hmem : k ∈ badFin := by
      simp only [badFin, Finset.mem_preimage, Multiset.mem_toFinset,
        Polynomial.mem_roots hPβC_ne, Polynomial.IsRoot]
      simpa [PβC, Polynomial.aeval_def, Polynomial.eval_map] using hzero
    have hle := Finset.le_sup (f := id) hmem
    simp at hle
    omega
  have hev_re : ∀ᶠ k : ℕ in atTop, -(σ / 2) < (z k).re :=
    hre_zero.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨k, hzk_re, hzk_β⟩ := (hev_re.and hev_nonroot).exists
  obtain ⟨w_y, w_u, hw_ne, hw_real, hsol⟩ :=
    exists_modal_isIPClosedLoopSol hab hαCtrl (hroots k) (Or.inr hzk_β)
  let y : ℝ → ℝ := fun t ↦ (w_y * Complex.exp (z k * (t : ℂ))).re
  let u : ℝ → ℝ := fun t ↦ (w_u * Complex.exp (z k * (t : ℂ))).re
  let C_hist : ℝ := ‖w_y‖ * max 1 (Real.exp (-(z k).re * τ))
  let cw : ℝ := if (z k).im = 0 then |w_y.re| else ‖w_y‖
  have hcw_pos : 0 < cw := by
    dsimp only [cw]; split_ifs with hzim
    · exact abs_pos.mpr (hw_real hzim)
    · exact norm_pos_iff.mpr hw_ne
  have hrate_pos : 0 < (z k).re + σ := by linarith
  have ht_ev : ∀ᶠ t : ℝ in atTop,
      (C_hist * κ + 1) / cw < Real.exp (((z k).re + σ) * t) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hrate_pos)).eventually_gt_atTop _
  obtain ⟨T, hT⟩ := eventually_atTop.mp ht_ev
  obtain ⟨t, ht_ge, ht_val⟩ := exists_large_time_re_mul_exp_ge hw_ne (max T 0)
  have ht_nonneg : 0 ≤ t := (le_max_right T 0).trans ht_ge
  have hlt := hT t ((le_max_left T 0).trans ht_ge)
  have hstep1 : C_hist * κ + 1 < cw * Real.exp (((z k).re + σ) * t) := by
    have hmul := mul_lt_mul_of_pos_left hlt hcw_pos
    rw [mul_div_cancel₀ _ hcw_pos.ne'] at hmul
    exact hmul
  have hexp_split : Real.exp (((z k).re + σ) * t) =
      Real.exp ((z k).re * t) * Real.exp (σ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hstep2 : cw * Real.exp (((z k).re + σ) * t) ≤ |y t| * Real.exp (σ * t) := by
    rw [hexp_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht_val (Real.exp_pos _).le
  have hstep3 : |y t| * Real.exp (σ * t) ≤ ODE.historySupNorm τ y * κ := by
    have hb := hbound y u hsol t ht_nonneg
    have hmul := mul_le_mul_of_nonneg_right hb (Real.exp_pos (σ * t)).le
    rw [mul_assoc, ← Real.exp_add, show -σ * t + σ * t = 0 by ring, Real.exp_zero,
      mul_one] at hmul
    exact hmul
  have hstep4 : ODE.historySupNorm τ y * κ ≤ C_hist * κ :=
    mul_le_mul_of_nonneg_right (historySupNorm_re_mul_exp_le hτ w_y (z k)) hκ.le
  linarith

end ModalGrowthCriteria

section TheoremOne

private lemma exists_subseq_injective_tendsto_abs_atTop {z : ℤ → ℂ}
    (hinf : (Set.range z).Infinite) :
    ∃ φ : ℕ → ℤ, Function.Injective (z ∘ φ) ∧ Tendsto (fun n : ℕ ↦ |(φ n : ℝ)|) atTop atTop := by
  have hstep : ∀ (n : ℕ) (prev : Fin n → ℤ),
      ∃ k : ℤ, (n : ℝ) ≤ |(k : ℝ)| ∧ ∀ i : Fin n, z k ≠ z (prev i) := by
    intro n prev
    have hfin_k : {k : ℤ | |(k : ℝ)| < (n : ℝ)}.Finite := by
      refine Set.Finite.subset ((Finset.Icc (-(n : ℤ)) (n : ℤ)).finite_toSet) fun k hk ↦ ?_
      simp only [Finset.coe_Icc, Set.mem_Icc]
      have hk' : |(k : ℝ)| < (n : ℝ) := hk
      rw [abs_lt] at hk'
      exact ⟨by exact_mod_cast hk'.1.le, by exact_mod_cast hk'.2.le⟩
    have hfin_bad : ((z '' {k : ℤ | |(k : ℝ)| < (n : ℝ)}) ∪
        Set.range (fun i : Fin n ↦ z (prev i))).Finite :=
      (hfin_k.image z).union (Set.finite_range _)
    obtain ⟨w, hw_range, hw_not_bad⟩ := (hinf.sdiff hfin_bad).nonempty
    obtain ⟨k, rfl⟩ := hw_range
    refine ⟨k, ?_, fun i hi ↦ hw_not_bad (Or.inr ⟨i, hi.symm⟩)⟩
    by_contra! hlt
    exact hw_not_bad (Or.inl ⟨k, hlt, rfl⟩)
  let snocZ {n : ℕ} (prev : Fin n → ℤ) (k : ℤ) : Fin (n + 1) → ℤ := Fin.snoc prev k
  let build : (n : ℕ) → Fin n → ℤ := Nat.rec (motive := fun n ↦ Fin n → ℤ)
    Fin.elim0
    (fun n prev ↦ snocZ prev (Classical.choose (hstep n prev)))
  have hbuild_spec : ∀ n : ℕ, (∀ i : Fin n, (i : ℝ) ≤ |(Int.cast (build n i) : ℝ)|) ∧
      Function.Injective (fun i : Fin n ↦ z (build n i)) := by
    intro n
    induction n with
    | zero => exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ n ih =>
      have hk := Classical.choose_spec (hstep n (build n))
      refine ⟨fun i ↦ ?_, fun i₁ i₂ heq ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [build, snocZ] using hk.1
        · simpa [build, snocZ] using ih.1 j
      · revert heq
        refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
        · refine Fin.lastCases (fun _ ↦ rfl) (fun j₁ heq ↦ ?_) i₁
          have h1 : z (build n j₁) = z (Classical.choose (hstep n (build n))) := by
            simpa [build, snocZ] using heq
          exact absurd h1.symm (hk.2 j₁)
        · refine Fin.lastCases (fun heq ↦ ?_) (fun j₁ heq ↦ ?_) i₁
          · have h1 : z (Classical.choose (hstep n (build n))) = z (build n j₂) := by
              simpa [build, snocZ] using heq
            exact absurd h1 (hk.2 j₂)
          · have h1 : z (build n j₁) = z (build n j₂) := by
              simpa [build, snocZ] using heq
            exact congrArg Fin.castSucc (ih.2 h1)
  let φ : ℕ → ℤ := fun n ↦ build (n + 1) (Fin.last n)
  have hdrop : ∀ (m d : ℕ) (j : Fin (m + 1)),
      build (m + 1 + d) ⟨(j : ℕ), by omega⟩ = build (m + 1) j := by
    intro m d
    induction d with
    | zero => intro j; rfl
    | succ d ihd =>
      intro j
      have hidx : (⟨(j : ℕ), by omega⟩ : Fin (m + 1 + d + 1)) =
          (⟨(j : ℕ), by omega⟩ : Fin (m + 1 + d)).castSucc := rfl
      rw [hidx]
      change snocZ (build (m + 1 + d)) (Classical.choose (hstep (m + 1 + d) (build (m + 1 + d))))
        (⟨(j : ℕ), by omega⟩ : Fin (m + 1 + d)).castSucc = build (m + 1) j
      simp only [snocZ, Fin.snoc_castSucc]
      exact ihd j
  have hbuild_heq : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (i₁ : Fin n₁) (i₂ : Fin n₂),
      (i₁ : ℕ) = (i₂ : ℕ) → build n₁ i₁ = build n₂ i₂ := by
    rintro n₁ _ rfl i₁ i₂ hi
    congr 1
    exact Fin.ext hi
  refine ⟨φ, fun m n hmn ↦ ?_, tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop⟩
  · by_cases hlt : m < n
    · have him : build (n + 1) ⟨m, by omega⟩ = φ m := by
        rw [← hbuild_heq (show m + 1 + (n - m) = n + 1 by omega)
          ⟨(Fin.last m : ℕ), by omega⟩ ⟨m, by omega⟩ (Fin.val_last m)]
        exact hdrop m (n - m) (Fin.last m)
      have hfin_eq := (hbuild_spec (n + 1)).2 (show z (build (n + 1) ⟨m, by omega⟩) =
        z (build (n + 1) (Fin.last n)) by rw [him]; exact hmn)
      have hval := congrArg Fin.val hfin_eq
      dsimp at hval
      omega
    · by_cases hgt : n < m
      · have him : build (m + 1) ⟨n, by omega⟩ = φ n := by
          rw [← hbuild_heq (show n + 1 + (m - n) = m + 1 by omega)
            ⟨(Fin.last n : ℕ), by omega⟩ ⟨n, by omega⟩ (Fin.val_last n)]
          exact hdrop n (m - n) (Fin.last n)
        have hfin_eq := (hbuild_spec (m + 1)).2 (show z (build (m + 1) ⟨n, by omega⟩) =
          z (build (m + 1) (Fin.last m)) by rw [him]; exact hmn.symm)
        have hval := congrArg Fin.val hfin_eq
        dsimp at hval
        omega
      · omega
  · simpa [φ] using (hbuild_spec (n + 1)).1 (Fin.last n)

private lemma neutral_chain_re_tendsto {a : ℕ} {α c : Fin (a + 1) → ℝ} {τ : ℝ}
    (hαc : α 0 * c 0 ≠ 0) (hτ : 0 < τ) :
    ∃ z : ℕ → ℂ, Function.Injective z ∧
      (∀ n : ℕ, neutralCharFun c α τ (z n) = 0) ∧
      Tendsto (fun n : ℕ ↦ (z n).re) atTop (𝓝 ((1 / τ) * Real.log |α 0 / c 0|)) := by
  obtain ⟨zℤ, g, hgrid, hzero, hinf, ho, _⟩ := exists_neutral_char_root_chain hαc hτ
  obtain ⟨φ, hinj, habs⟩ := exists_subseq_injective_tendsto_abs_atTop hinf
  have hg_zero : Tendsto (fun n : ℕ ↦ (g (φ n)).re) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨kc, _, hkc⟩ := ho (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (habs.eventually_ge_atTop kc)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    calc |(g (φ n)).re| ≤ ‖g (φ n)‖ := Complex.abs_re_le_norm _
      _ ≤ ε / 2 := hkc (φ n) (hN n hn)
      _ < ε := half_lt_self hε
  refine ⟨zℤ ∘ φ, hinj, fun n ↦ hzero (φ n), ?_⟩
  have hre : ∀ n : ℕ, (zℤ (φ n)).re = (1 / τ) * Real.log |α 0 / c 0| + (g (φ n)).re := by
    intro n
    rw [hgrid (φ n), ← Complex.ofReal_one, ← Complex.ofReal_div]
    simp
  simp_rw [Function.comp_apply, hre]
  simpa using tendsto_const_nhds.add hg_zero

/-- **Theorem 1, Part (i)**: if $a > b + 1$, $\alpha_1 \beta_1 \neq 0$,
$\alpha \neq 0$, and $\tau > 0$, then for every $K \in \mathbb{R}$ the origin of the closed-loop
delayed iP system is not exponentially stable. -/
theorem not_isExpStableIPClosedLoop_of_gt_succ {a b : ℕ} (hgt : b + 1 < a)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} (hαβ : α 0 * β 0 ≠ 0)
    {αCtrl : ℝ} (hαCtrl : αCtrl ≠ 0) (K : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ¬ IsExpStableIPClosedLoop α β αCtrl K τ := by
  have hα0 : α 0 ≠ 0 := left_ne_zero_of_mul hαβ
  have hβ0 : β 0 ≠ 0 := right_ne_zero_of_mul hαβ
  have hab : b < a := by omega
  let Kd := ipEquivalentPDGains β αCtrl K
  let c := neutralPDClosedLoopCoeff α Kd
  have hc0 : c 0 = α 0 := by
    simp [c, neutralPDClosedLoopCoeff_apply, Nat.not_le.mpr hgt]
  have hαc : α 0 * c 0 ≠ 0 := by rw [hc0]; exact mul_ne_zero hα0 hα0
  obtain ⟨z, hinj, hroots, hre⟩ := neutral_chain_re_tendsto hαc hτ
  have hlim0 : (1 / τ) * Real.log |α 0 / c 0| = 0 := by
    rw [hc0, div_self hα0, abs_one, Real.log_one, mul_zero]
  rw [hlim0] at hre
  exact not_isExpStableIPClosedLoop_of_charRoot_re_tendsto_zero hab hβ0 hαCtrl hτ hinj hroots hre

/-- **Theorem 1, Part (ii)** (`\label{thm2}`, instability): if $a = b + 1$,
$\alpha_1 \beta_1 \neq 0$, $\alpha = -\beta_1 / \alpha_1$, $\tau > 0$, and at least one
lower-order gain satisfies $\alpha_i \neq K_{di}$, then the closed-loop system is of advanced
type and its origin is unstable. -/
theorem not_isStableIPClosedLoop_of_advanced {a b : ℕ} (heq : a = b + 1)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} (hαβ : α 0 * β 0 ≠ 0)
    {αCtrl : ℝ} (hαCtrl : αCtrl ≠ 0) (K : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hmatch0 : αCtrl = -β 0 / α 0)
    (hex : ∃ i : Fin (a + 1), 1 ≤ (i : ℕ) ∧
      α i ≠ ipEquivalentPDGains β αCtrl K ⟨(i : ℕ), by omega⟩) :
    ¬ IsStableIPClosedLoop α β αCtrl K τ := by
  have hα0 : α 0 ≠ 0 := left_ne_zero_of_mul hαβ
  have hab : b < a := by omega
  let Kd := ipEquivalentPDGains β αCtrl K
  have h0 : α 0 = Kd 0 := by
    dsimp only [Kd]; rw [ipEquivalentPDGains_zero, hmatch0]
    field_simp [hα0, right_ne_zero_of_mul hαβ]
  obtain ⟨a', ha', αRed, _, hprod, hpoly, _⟩ :=
    exists_isAdvancedDelayScalarSol_of_isNeutralPDSol heq hα0 h0 hex τ
  obtain ⟨z, _, hroots, _, hre_top⟩ :=
    exists_re_tendsto_atTop_advancedCharFun ha' hprod hτ
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp hre_top 1).exists
  have hroot_n : neutralCharFun (neutralPDClosedLoopCoeff α Kd) α τ (z n) = 0 := by
    rw [neutralCharFun_def, ← hpoly, ← advancedCharFun_def]
    exact hroots n
  exact not_isStableIPClosedLoop_of_charRoot_re_pos hab hαCtrl hτ (by linarith) hroot_n

/-- **Theorem 1, Part (ii)** (`\label{thm2}`, failure of exponential stability): under the
advanced-type hypotheses of `not_isStableIPClosedLoop_of_advanced`, the closed-loop origin is not
exponentially stable. -/
theorem not_isExpStableIPClosedLoop_of_advanced {a b : ℕ} (heq : a = b + 1)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} (hαβ : α 0 * β 0 ≠ 0)
    {αCtrl : ℝ} (hαCtrl : αCtrl ≠ 0) (K : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hmatch0 : αCtrl = -β 0 / α 0)
    (hex : ∃ i : Fin (a + 1), 1 ≤ (i : ℕ) ∧
      α i ≠ ipEquivalentPDGains β αCtrl K ⟨(i : ℕ), by omega⟩) :
    ¬ IsExpStableIPClosedLoop α β αCtrl K τ :=
  fun h ↦ not_isStableIPClosedLoop_of_advanced heq hαβ hαCtrl K hτ hmatch0 hex
    h.isStableIPClosedLoop

private lemma neutral_coeff_zero_eq {a b : ℕ} (heq : a = b + 1)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} (hα0 : α 0 ≠ 0)
    {αCtrl : ℝ} (hαCtrl : αCtrl ≠ 0) (K : ℝ) (hne0 : αCtrl ≠ -β 0 / α 0) :
    neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0 = α 0 + β 0 / αCtrl ∧
      neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0 ≠ 0 := by
  have hc0 : neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0 = α 0 + β 0 / αCtrl := by
    rw [neutralPDClosedLoopCoeff_of_eq heq]
    change α 0 - ipEquivalentPDGains β αCtrl K 0 = α 0 + β 0 / αCtrl
    rw [ipEquivalentPDGains_zero]; ring
  refine ⟨hc0, ?_⟩
  rw [hc0]; intro hsum
  apply hne0
  have hmul := congrArg (· * αCtrl) hsum
  simp only [zero_mul, add_mul, div_mul_cancel₀ _ hαCtrl] at hmul
  rw [eq_div_iff hα0]; linarith

/-- **Theorem 1, Part (iii)** (`\label{thm2}`, supercritical instability): if $a = b + 1$,
$\alpha_1 \beta_1 \neq 0$, $\alpha \neq -\beta_1 / \alpha_1$, $\tau > 0$, and
$|\alpha_1 / (\alpha_1 + \beta_1 / \alpha)| > 1$, then the closed-loop origin is unstable. -/
theorem not_isStableIPClosedLoop_of_neutral_supercritical {a b : ℕ} (heq : a = b + 1)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} (hαβ : α 0 * β 0 ≠ 0)
    {αCtrl : ℝ} (hαCtrl : αCtrl ≠ 0) (K : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hne0 : αCtrl ≠ -β 0 / α 0)
    (hsuper : 1 < |α 0 / (α 0 + β 0 / αCtrl)|) :
    ¬ IsStableIPClosedLoop α β αCtrl K τ := by
  have hα0 : α 0 ≠ 0 := left_ne_zero_of_mul hαβ
  have hab : b < a := by omega
  obtain ⟨hc0_eq, hc0_ne⟩ := neutral_coeff_zero_eq heq hα0 hαCtrl K hne0
  obtain ⟨z, _, hroots, hre⟩ := neutral_chain_re_tendsto (mul_ne_zero hα0 hc0_ne) hτ
  rw [hc0_eq] at hre
  have hL_pos : 0 < (1 / τ) * Real.log |α 0 / (α 0 + β 0 / αCtrl)| :=
    mul_pos (one_div_pos.mpr hτ) (Real.log_pos hsuper)
  obtain ⟨n, hn⟩ := (hre.eventually (Ioi_mem_nhds (half_lt_self hL_pos))).exists
  exact not_isStableIPClosedLoop_of_charRoot_re_pos hab hαCtrl hτ
    ((half_pos hL_pos).trans hn) (hroots n)

/-- **Theorem 1, Part (iii)** (`\label{thm2}`, supercritical non-exponential stability): under the
supercritical neutral hypotheses of `not_isStableIPClosedLoop_of_neutral_supercritical`, the
closed-loop origin is not exponentially stable. -/
theorem not_isExpStableIPClosedLoop_of_neutral_supercritical {a b : ℕ} (heq : a = b + 1)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} (hαβ : α 0 * β 0 ≠ 0)
    {αCtrl : ℝ} (hαCtrl : αCtrl ≠ 0) (K : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hne0 : αCtrl ≠ -β 0 / α 0)
    (hsuper : 1 < |α 0 / (α 0 + β 0 / αCtrl)|) :
    ¬ IsExpStableIPClosedLoop α β αCtrl K τ :=
  fun h ↦ not_isStableIPClosedLoop_of_neutral_supercritical heq hαβ hαCtrl K hτ hne0 hsuper
    h.isStableIPClosedLoop

/-- **Theorem 1, Part (iii)** (`\label{thm2}`, critical non-exponential stability): if $a = b + 1$,
$\alpha_1 \beta_1 \neq 0$, $\alpha \neq -\beta_1 / \alpha_1$, $\tau > 0$, and
$|\alpha_1 / (\alpha_1 + \beta_1 / \alpha)| = 1$, then the closed-loop origin is not exponentially
stable. -/
theorem not_isExpStableIPClosedLoop_of_neutral_critical {a b : ℕ} (heq : a = b + 1)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} (hαβ : α 0 * β 0 ≠ 0)
    {αCtrl : ℝ} (hαCtrl : αCtrl ≠ 0) (K : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hne0 : αCtrl ≠ -β 0 / α 0)
    (hcrit : |α 0 / (α 0 + β 0 / αCtrl)| = 1) :
    ¬ IsExpStableIPClosedLoop α β αCtrl K τ := by
  have hα0 : α 0 ≠ 0 := left_ne_zero_of_mul hαβ
  have hβ0 : β 0 ≠ 0 := right_ne_zero_of_mul hαβ
  have hab : b < a := by omega
  obtain ⟨hc0_eq, hc0_ne⟩ := neutral_coeff_zero_eq heq hα0 hαCtrl K hne0
  obtain ⟨z, hinj, hroots, hre⟩ := neutral_chain_re_tendsto (mul_ne_zero hα0 hc0_ne) hτ
  rw [hc0_eq, hcrit, Real.log_one, mul_zero] at hre
  exact not_isExpStableIPClosedLoop_of_charRoot_re_tendsto_zero hab hβ0 hαCtrl hτ hinj hroots hre

/-- **Theorem 1**: complete instability and non-exponential stability
classification for a strictly causal linear system ($a > b$, $\alpha_1 \beta_1 \neq 0$) in closed
loop with the delayed intelligent proportional controller ($\alpha \neq 0$, $K \in \mathbb{R}$,
$\tau > 0$). -/
theorem ipClosedLoop_instability_and_non_exp_stability {a b : ℕ} (hab : b < a)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} (hαβ : α 0 * β 0 ≠ 0)
    {αCtrl : ℝ} (hαCtrl : αCtrl ≠ 0) (K : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (b + 1 < a ∨ a = b + 1) ∧
      (b + 1 < a → ¬ IsExpStableIPClosedLoop α β αCtrl K τ) ∧
      (∀ heq : a = b + 1, αCtrl = -β 0 / α 0 →
        (∃ i : Fin (a + 1), 1 ≤ (i : ℕ) ∧
          α i ≠ ipEquivalentPDGains β αCtrl K ⟨(i : ℕ), by omega⟩) →
        ¬ IsStableIPClosedLoop α β αCtrl K τ ∧ ¬ IsExpStableIPClosedLoop α β αCtrl K τ) ∧
      (a = b + 1 → αCtrl ≠ -β 0 / α 0 →
        (1 < |α 0 / (α 0 + β 0 / αCtrl)| →
          ¬ IsStableIPClosedLoop α β αCtrl K τ ∧ ¬ IsExpStableIPClosedLoop α β αCtrl K τ) ∧
        (|α 0 / (α 0 + β 0 / αCtrl)| = 1 →
          ¬ IsExpStableIPClosedLoop α β αCtrl K τ)) :=
  ⟨by omega,
   fun hgt ↦ not_isExpStableIPClosedLoop_of_gt_succ hgt hαβ hαCtrl K hτ,
   fun heq hmatch0 hex ↦
     ⟨not_isStableIPClosedLoop_of_advanced heq hαβ hαCtrl K hτ hmatch0 hex,
      not_isExpStableIPClosedLoop_of_advanced heq hαβ hαCtrl K hτ hmatch0 hex⟩,
   fun heq hne0 ↦
     ⟨fun hsuper ↦
        ⟨not_isStableIPClosedLoop_of_neutral_supercritical heq hαβ hαCtrl K hτ hne0 hsuper,
         not_isExpStableIPClosedLoop_of_neutral_supercritical heq hαβ hαCtrl K hτ hne0 hsuper⟩,
      fun hcrit ↦ not_isExpStableIPClosedLoop_of_neutral_critical heq hαβ hαCtrl K hτ hne0 hcrit⟩⟩

end TheoremOne

end Papers.arxiv_2309_06992
