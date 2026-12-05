module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Polychrou, "Functional separation
   solutions of the Sinh-Gordon type equations", arXiv:2310.06503 (v4),
   https://arxiv.org/abs/2310.06503, DOI: https://doi.org/10.4153/S0008439525100799. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2310_06503.FuncSepBase
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Functional Separation Classification for Generalized Sinh-Gordon Equations

Fourth-order jet compatibility, profile ODE decoupling, Riccati classification,
and integrating transformations for Section 3 of Polychrou
(`arXiv:2310.06503v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_06503.funcSep_fourthOrder_compatibility`, `funcSep_profile_odes_at`,
  `funcSep_profile_coth_ode_at`, `profile_classification_complex_of_odes`,
  `profile_classification_real_of_odes`, `funcSep_profile_classification_complex`,
  `funcSep_profile_classification`, `funcSepProfile_arctan_sinh`, `funcSepProfile_artanh_sin`,
  `funcSepProfile_neg_half_log_tanh_half`, `funcSepProfile_neg_half_log_tan_half`,
  `isFuncSepCompatible_of_sinh_eq_tan`, `isFuncSepCompatible_of_tanh_half_eq_exp`,
  `exists_sinh_eq_tan_of_compatible`, `exists_tanh_half_eq_exp_of_compatible`,
  `funcSep_family_classification`.

## Source correspondence & formalization notes

* `Functionally_separation.tex` (`arXiv:2310.06503v4`,
  lines 146–174, 430–561): Proposition `\label{F(w)}` (`a ≠ 0`, `w_x w_y ≠ 0`, `hjet`),
  `\label{1st equation of F}` (`sinh(2 κ u) ≠ 0`), and Theorem `\label{Family of solutions}`
  (`hdom`).
-/

public section

namespace Papers.arxiv_2310_06503

open Filter PlanarPDE Set
open scoped ContDiff Topology

private lemma diffAt_cd {U : Set ℝ} {n : WithTop ℕ∞} {f : ℝ → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ U) : DifferentiableAt ℝ f u :=
  (hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))

private lemma deriv2_eq (f : ℝ → ℝ) (u : ℝ) : deriv (deriv f) u = iteratedDeriv 2 f u := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma deriv_comp_hd {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) : deriv (fun y ↦ f (g y)) x = f' * g' :=
  (hf.comp x hg).deriv

private lemma I_ne_one : Complex.I ≠ (1 : ℂ) := fun h ↦ by simpa using congrArg Complex.im h

/-! ### 1. Fourth-Order Compatibility and Decoupling for `□_δ w = (2 a / κ) sinh(2 κ w)` -/

/-- Fourth-order compatibility equation (`Functionally_separation.tex` lines 514–523, keeping the
scalar factor `a` uncancelled) derived from `funcSep_nonlinearWave_fourthOrder_compatibility`. -/
theorem funcSep_fourthOrder_compatibility {Ω : Set (ℝ × ℝ)} {U : Set ℝ} {δ κ : ℂ} {a : ℝ}
    {F : ℝ → ℝ} {w : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hU : IsOpen U) (hδ : IsUnitImag δ)
    (hκ : IsUnitImag κ) (hw4 : ContDiffOn ℝ 4 w Ω) (hF2 : ContDiffOn ℝ 2 F U)
    (hwU : MapsTo w Ω U) (hsol : IsGenSinhGordonSol Ω δ κ a w)
    (hcomp : IsFuncSepCompatible Ω F w) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    Complex.ofReal (partialFst w p * partialSnd w p) *
      ((a : ℂ) *
        (4 * Complex.ofReal (F (w p)) * Complex.cosh (2 * κ * (w p : ℂ)) +
          (4 / κ) * Complex.ofReal (F (w p) ^ 2) * Complex.sinh (2 * κ * (w p : ℂ)) +
          (6 / κ) * Complex.ofReal (deriv F (w p)) * Complex.sinh (2 * κ * (w p : ℂ)) -
          8 * κ * Complex.sinh (2 * κ * (w p : ℂ))) +
       Complex.ofReal (iteratedDeriv 2 F (w p) + 2 * F (w p) * deriv F (w p)) *
         (Complex.ofReal (partialFst w p ^ 2) - δ ^ 2 * Complex.ofReal (partialSnd w p ^ 2))) =
      0 := by
  have hd2 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := fun u ↦ by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
  · let Q : ℝ → ℝ := fun t ↦ 2 * a * Real.sinh (2 * t)
    have hd_sh : ∀ u, deriv Q u = 4 * a * Real.cosh (2 * u) := fun u ↦ by
      rw [show Q = fun t ↦ 2 * a * Real.sinh (2 * t) from rfl,
        deriv_comp_hd ((Real.hasDerivAt_sinh (2 * u)).const_mul _) (hd2 u)]; ring
    have hdd_sh : ∀ u, iteratedDeriv 2 Q u = 8 * a * Real.sinh (2 * u) := fun u ↦ by
      rw [← deriv2_eq, funext hd_sh,
        deriv_comp_hd ((Real.hasDerivAt_cosh (2 * u)).const_mul _) (hd2 u)]; ring
    have hw : IsNonlinearWaveSol Ω δ Q w := by
      simpa [Q] using (isGenSinhGordonSol_iff_isNonlinearWaveSol Ω isUnitImag_one a w).mp hsol
    have hQ2 : ContDiffOn ℝ 2 Q U :=
      (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))).contDiffOn
    have hj := funcSep_nonlinearWave_fourthOrder_compatibility hΩ hU hw4 hF2 hwU hQ2 hw hcomp hp
    rw [hd_sh, hdd_sh] at hj
    have hjC := congrArg Complex.ofReal hj; rw [Complex.ofReal_zero] at hjC
    rw [← hδ.coe_unitImagSign, show 2 * (1 : ℂ) * (w p : ℂ) = ((2 * w p : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, div_one, div_one]
    dsimp only [Q] at hjC; push_cast at hjC ⊢; linear_combination hjC
  · let Q : ℝ → ℝ := fun t ↦ 2 * a * Real.sin (2 * t)
    have hd_sn : ∀ u, deriv Q u = 4 * a * Real.cos (2 * u) := fun u ↦ by
      rw [show Q = fun t ↦ 2 * a * Real.sin (2 * t) from rfl,
        deriv_comp_hd ((Real.hasDerivAt_sin (2 * u)).const_mul _) (hd2 u)]; ring
    have hdd_sn : ∀ u, iteratedDeriv 2 Q u = -8 * a * Real.sin (2 * u) := fun u ↦ by
      rw [← deriv2_eq, funext hd_sn,
        deriv_comp_hd ((Real.hasDerivAt_cos (2 * u)).const_mul _) (hd2 u)]; ring
    have hw : IsNonlinearWaveSol Ω δ Q w := by
      simpa [Q, I_ne_one] using
        (isGenSinhGordonSol_iff_isNonlinearWaveSol Ω isUnitImag_I a w).mp hsol
    have hQ2 : ContDiffOn ℝ 2 Q U :=
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contDiffOn
    have hj := funcSep_nonlinearWave_fourthOrder_compatibility hΩ hU hw4 hF2 hwU hQ2 hw hcomp hp
    rw [hd_sn, hdd_sn] at hj
    have hjC := congrArg Complex.ofReal hj; rw [Complex.ofReal_zero] at hjC
    have hdivI : ∀ c : ℂ, c / Complex.I = -c * Complex.I := fun c ↦ by
      rw [div_eq_iff Complex.I_ne_zero]; linear_combination c * Complex.I_sq
    rw [← hδ.coe_unitImagSign, show 2 * Complex.I * (w p : ℂ) = ((2 * w p : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.sinh_mul_I, Complex.cosh_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, hdivI 4, hdivI 6]
    dsimp only [Q] at hjC; push_cast at hjC ⊢
    linear_combination hjC + Complex.ofReal (partialFst w p) * Complex.ofReal (partialSnd w p) *
      (a : ℂ) * (-4 * Complex.ofReal (F (w p)) ^ 2 - 6 * Complex.ofReal (deriv F (w p)) - 8) *
      Complex.sin (2 * (w p : ℂ)) * Complex.I_sq

/-- Decoupling of the two profile ODEs (`\label{1st equation of F}` in cleared form and
`\label{2nd equation of F}`, `Functionally_separation.tex` lines 514–536) at a level `u` (`a ≠ 0`).
-/
theorem funcSep_profile_odes_at {Ω : Set (ℝ × ℝ)} {U : Set ℝ} {δ κ : ℂ} {a : ℝ}
    {F : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {u : ℝ} (hΩ : IsOpen Ω) (hU : IsOpen U) (hδ : IsUnitImag δ)
    (hκ : IsUnitImag κ) (hw4 : ContDiffOn ℝ 4 w Ω) (hF2 : ContDiffOn ℝ 2 F U)
    (hwU : MapsTo w Ω U) (hsol : IsGenSinhGordonSol Ω δ κ a w)
    (hcomp : IsFuncSepCompatible Ω F w) (hnondeg : a ≠ 0)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ Ω) (hp₂ : p₂ ∈ Ω) (hw₁ : w p₁ = u) (hw₂ : w p₂ = u)
    (hgrad₁ : partialFst w p₁ * partialSnd w p₁ ≠ 0)
    (hgrad₂ : partialFst w p₂ * partialSnd w p₂ ≠ 0)
    (hjet : partialFst w p₁ ^ 2 - unitImagSign δ * partialSnd w p₁ ^ 2 ≠
      partialFst w p₂ ^ 2 - unitImagSign δ * partialSnd w p₂ ^ 2) :
    iteratedDeriv 2 F u + 2 * F u * deriv F u = 0 ∧
      4 * Complex.ofReal (F u) * Complex.cosh (2 * κ * (u : ℂ)) +
        (4 / κ) * Complex.ofReal (F u ^ 2) * Complex.sinh (2 * κ * (u : ℂ)) +
        (6 / κ) * Complex.ofReal (deriv F u) * Complex.sinh (2 * κ * (u : ℂ)) -
        8 * κ * Complex.sinh (2 * κ * (u : ℂ)) = 0 := by
  have hc₁ := funcSep_fourthOrder_compatibility hΩ hU hδ hκ hw4 hF2 hwU hsol hcomp hp₁
  have hc₂ := funcSep_fourthOrder_compatibility hΩ hU hδ hκ hw4 hF2 hwU hsol hcomp hp₂
  rw [hw₁] at hc₁; rw [hw₂] at hc₂
  have hl₁ := (mul_eq_zero.mp hc₁).resolve_left (by exact_mod_cast hgrad₁)
  have hl₂ := (mul_eq_zero.mp hc₂).resolve_left (by exact_mod_cast hgrad₂)
  have hdj : (Complex.ofReal (partialFst w p₁ ^ 2) - δ ^ 2 * Complex.ofReal (partialSnd w p₁ ^ 2)) -
      (Complex.ofReal (partialFst w p₂ ^ 2) - δ ^ 2 * Complex.ofReal (partialSnd w p₂ ^ 2)) ≠
        0 := by
    rw [← hδ.coe_unitImagSign]; intro heq; apply hjet
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (by
      simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using heq))
  have h2C : Complex.ofReal (iteratedDeriv 2 F u + 2 * F u * deriv F u) = 0 :=
    (mul_eq_zero.mp (by linear_combination hl₁ - hl₂ :
      Complex.ofReal (iteratedDeriv 2 F u + 2 * F u * deriv F u) *
        ((Complex.ofReal (partialFst w p₁ ^ 2) - δ ^ 2 * Complex.ofReal (partialSnd w p₁ ^ 2)) -
          (Complex.ofReal (partialFst w p₂ ^ 2) - δ ^ 2 * Complex.ofReal (partialSnd w p₂ ^ 2))) =
        0)).resolve_right hdj
  refine ⟨Complex.ofReal_eq_zero.mp h2C, ?_⟩
  rw [h2C, zero_mul, add_zero] at hl₁
  exact (mul_eq_zero.mp hl₁).resolve_left (Complex.ofReal_ne_zero.mpr hnondeg)

/-- Divided `coth` form of the first profile ODE (`\label{1st equation of F}`,
`Functionally_separation.tex` line 526) away from zeros of `sinh(2 κ u)`. -/
theorem funcSep_profile_coth_ode_at {κ : ℂ} {F : ℝ → ℝ} {u : ℝ} (hκ : IsUnitImag κ)
    (hsinh : Complex.sinh (2 * κ * (u : ℂ)) ≠ 0)
    (h1st : 4 * Complex.ofReal (F u) * Complex.cosh (2 * κ * (u : ℂ)) +
      (4 / κ) * Complex.ofReal (F u ^ 2) * Complex.sinh (2 * κ * (u : ℂ)) +
      (6 / κ) * Complex.ofReal (deriv F u) * Complex.sinh (2 * κ * (u : ℂ)) -
      8 * κ * Complex.sinh (2 * κ * (u : ℂ)) = 0) :
    2 * κ * Complex.ofReal (F u) * Complex.coth (2 * κ * (u : ℂ)) +
      3 * Complex.ofReal (deriv F u) + 2 * Complex.ofReal (F u ^ 2) = 4 * κ ^ 2 := by
  apply mul_right_cancel₀ hsinh
  rw [Complex.coth_def, add_mul, add_mul, mul_assoc (2 * κ * Complex.ofReal (F u)),
    div_mul_cancel₀ _ hsinh]
  field_simp [hκ.ne_zero] at h1st; linear_combination (1 / 2 : ℂ) * h1st

/-! ### 2. Riccati Classification of Admissible Profiles (Proposition `\label{F(w)}`) -/

private lemma profile_ode_const_eq_sq {U : Set ℝ} {κ c : ℂ} {F : ℝ → ℝ} (hU : IsOpen U)
    (hκ0 : κ ≠ 0) (hF1 : ContDiffOn ℝ 1 F U) {u₀ : ℝ} (hu₀ : u₀ ∈ U)
    (hF'_eq : ∀ u ∈ U, Complex.ofReal (deriv F u) = c - Complex.ofReal (F u) ^ 2)
    (hP : ∀ u ∈ U, 2 * κ * Complex.ofReal (F u) * Complex.cosh (2 * κ * (u : ℂ)) +
      (3 * c - Complex.ofReal (F u) ^ 2 - 4 * κ ^ 2) * Complex.sinh (2 * κ * (u : ℂ)) = 0) :
    c = κ ^ 2 := by
  have harg : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * κ * (t : ℂ)) (2 * κ) u := fun u ↦ by
    simpa using ((hasDerivAt_id u).ofReal_comp).const_mul (2 * κ)
  have hsh : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.sinh (2 * κ * (t : ℂ)))
      (Complex.cosh (2 * κ * (u : ℂ)) * (2 * κ)) u :=
    fun u ↦ (Complex.hasDerivAt_sinh _).comp u (harg u)
  have hch : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.cosh (2 * κ * (t : ℂ)))
      (Complex.sinh (2 * κ * (u : ℂ)) * (2 * κ)) u :=
    fun u ↦ (Complex.hasDerivAt_cosh _).comp u (harg u)
  let P : ℝ → ℂ := fun u ↦
    2 * κ * Complex.ofReal (F u) * Complex.cosh (2 * κ * (u : ℂ)) +
      (3 * c - Complex.ofReal (F u) ^ 2 - 4 * κ ^ 2) * Complex.sinh (2 * κ * (u : ℂ))
  have hdP : ∀ u ∈ U,
      (2 * Complex.ofReal (F u) ^ 3 - 2 * c * Complex.ofReal (F u) +
        4 * κ ^ 2 * Complex.ofReal (F u)) * Complex.sinh (2 * κ * (u : ℂ)) +
      (-4 * κ * Complex.ofReal (F u) ^ 2 + 8 * c * κ - 8 * κ ^ 3) *
        Complex.cosh (2 * κ * (u : ℂ)) = 0 := fun u hu ↦ by
    have hdF := (diffAt_cd hU hF1 le_rfl hu).hasDerivAt.ofReal_comp
    have hc : HasDerivAt (fun t : ℝ ↦ 3 * c - Complex.ofReal (F t) ^ 2 - 4 * κ ^ 2)
        (0 - 2 * Complex.ofReal (F u) ^ 1 * Complex.ofReal (deriv F u) - 0) u :=
      ((hasDerivAt_const u (3 * c)).sub (hdF.pow 2)).sub (hasDerivAt_const u (4 * κ ^ 2))
    have hev : P =ᶠ[𝓝 u] fun _ ↦ (0 : ℂ) :=
      Filter.eventually_of_mem (hU.mem_nhds hu) fun t ht ↦ hP t ht
    have h0 : deriv P u = 0 := by rw [hev.deriv_eq, deriv_const]
    have hPd := ((hdF.const_mul (2 * κ)).fun_mul (hch u)).fun_add (hc.fun_mul (hsh u))
    change deriv P u = 0 at h0
    rw [hPd.deriv, hF'_eq u hu] at h0
    linear_combination h0
  by_contra hc_ne
  have hS : ∀ u ∈ U, (3 * c - 12 * κ ^ 2) * Complex.sinh (2 * κ * (u : ℂ)) ^ 2 = 8 * κ ^ 2 :=
    fun u hu ↦ by
      have hbez : 4 * (c - κ ^ 2) * (-8 * Complex.cosh (2 * κ * (u : ℂ)) ^ 2 * κ ^ 2 +
          3 * Complex.sinh (2 * κ * (u : ℂ)) ^ 2 * c -
          4 * Complex.sinh (2 * κ * (u : ℂ)) ^ 2 * κ ^ 2) = 0 := by
        linear_combination (4 * Complex.sinh (2 * κ * (u : ℂ)) * (c - κ ^ 2) -
            8 * Complex.cosh (2 * κ * (u : ℂ)) * κ * Complex.ofReal (F u) +
            2 * Complex.sinh (2 * κ * (u : ℂ)) * Complex.ofReal (F u) ^ 2) * hP u hu +
          (-4 * Complex.cosh (2 * κ * (u : ℂ)) * κ +
            Complex.sinh (2 * κ * (u : ℂ)) * Complex.ofReal (F u)) * hdP u hu
      linear_combination (mul_eq_zero.mp hbez).resolve_left
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hc_ne)) +
        8 * κ ^ 2 * Complex.cosh_sq_sub_sinh_sq (2 * κ * (u : ℂ))
  have hα0 : 3 * c - 12 * κ ^ 2 ≠ 0 := fun hα ↦ by
    have h0 := hS u₀ hu₀; rw [hα, zero_mul] at h0
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ0) h0.symm
  have hS0 : Complex.sinh (2 * κ * (u₀ : ℂ)) ≠ 0 := fun h ↦ by
    have h0 := hS u₀ hu₀; rw [h] at h0; norm_num at h0; exact hκ0 h0
  have hev_S2 : (fun t : ℝ ↦ Complex.sinh (2 * κ * (t : ℂ)) ^ 2) =ᶠ[𝓝 u₀]
      fun _ ↦ 8 * κ ^ 2 / (3 * c - 12 * κ ^ 2) := Filter.eventually_of_mem (hU.mem_nhds hu₀)
    fun t ht ↦ by rw [eq_div_iff hα0, mul_comm]; exact hS t ht
  have hSC0 : deriv (fun t : ℝ ↦ Complex.sinh (2 * κ * (t : ℂ)) ^ 2) u₀ = 0 := by
    rw [hev_S2.deriv_eq, deriv_const]
  have hS2d : HasDerivAt (fun t : ℝ ↦ Complex.sinh (2 * κ * (t : ℂ)) ^ 2)
      (2 * Complex.sinh (2 * κ * (u₀ : ℂ)) ^ 1 * (Complex.cosh (2 * κ * (u₀ : ℂ)) * (2 * κ))) u₀ :=
    (hsh u₀).pow 2
  rw [hS2d.deriv] at hSC0
  have hC0 : Complex.cosh (2 * κ * (u₀ : ℂ)) = 0 := (mul_eq_zero.mp (by linear_combination hSC0 :
      (4 * κ * Complex.sinh (2 * κ * (u₀ : ℂ))) * Complex.cosh (2 * κ * (u₀ : ℂ)) = 0)
    ).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hκ0) hS0)
  have hC2_const : ∀ u ∈ U, Complex.cosh (2 * κ * (u : ℂ)) ^ 2 =
      1 + 8 * κ ^ 2 / (3 * c - 12 * κ ^ 2) := fun u hu ↦ by
    have hSu : Complex.sinh (2 * κ * (u : ℂ)) ^ 2 = 8 * κ ^ 2 / (3 * c - 12 * κ ^ 2) := by
      rw [eq_div_iff hα0, mul_comm]; exact hS u hu
    linear_combination Complex.cosh_sq_sub_sinh_sq (2 * κ * (u : ℂ)) + hSu
  have hev_dC2 : (fun t : ℝ ↦ 4 * κ * Complex.sinh (2 * κ * (t : ℂ)) *
      Complex.cosh (2 * κ * (t : ℂ))) =ᶠ[𝓝 u₀] fun _ ↦ (0 : ℂ) :=
    Filter.eventually_of_mem (hU.mem_nhds hu₀) fun t ht ↦ by
      have hev_t : (fun s : ℝ ↦ Complex.cosh (2 * κ * (s : ℂ)) ^ 2) =ᶠ[𝓝 t]
          fun _ ↦ 1 + 8 * κ ^ 2 / (3 * c - 12 * κ ^ 2) :=
        Filter.eventually_of_mem (hU.mem_nhds ht) hC2_const
      have hC2d : HasDerivAt (fun s : ℝ ↦ Complex.cosh (2 * κ * (s : ℂ)) ^ 2)
          (4 * κ * Complex.sinh (2 * κ * (t : ℂ)) * Complex.cosh (2 * κ * (t : ℂ))) t := by
        convert (hch t).pow 2 using 1; ring
      dsimp only
      rw [← hC2d.deriv, hev_t.deriv_eq, deriv_const]
  have h0_2 : deriv ((fun t : ℝ ↦ 4 * κ * Complex.sinh (2 * κ * (t : ℂ))) *
      (fun t : ℝ ↦ Complex.cosh (2 * κ * (t : ℂ)))) u₀ = 0 := by
    change deriv (fun t : ℝ ↦ 4 * κ * Complex.sinh (2 * κ * (t : ℂ)) *
      Complex.cosh (2 * κ * (t : ℂ))) u₀ = 0; rw [hev_dC2.deriv_eq, deriv_const]
  rw [(((hsh u₀).const_mul (4 * κ)).mul (hch u₀)).deriv, hC0] at h0_2
  have hS0_sq : Complex.sinh (2 * κ * (u₀ : ℂ)) ^ 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination h0_2 :
    (8 * κ ^ 2) * Complex.sinh (2 * κ * (u₀ : ℂ)) ^ 2 = 0)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ0))
  have hch0 := Complex.cosh_sq_sub_sinh_sq (2 * κ * (u₀ : ℂ)); rw [hC0,
    hS0_sq] at hch0; norm_num at hch0

/-- Algebraic-analytic classification of the profile ODE system on a connected open interval `U`
(`Functionally_separation.tex` lines 537–542): `F(u) = κ tanh(κ u)` or `F(u) = κ coth(κ u)`. -/
theorem profile_classification_complex_of_odes {U : Set ℝ} {κ : ℂ} {F : ℝ → ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hκ : IsUnitImag κ) (hF2 : ContDiffOn ℝ 2 F U)
    (h2nd : ∀ u ∈ U, iteratedDeriv 2 F u + 2 * F u * deriv F u = 0)
    (h1st : ∀ u ∈ U,
      4 * Complex.ofReal (F u) * Complex.cosh (2 * κ * (u : ℂ)) +
        (4 / κ) * Complex.ofReal (F u ^ 2) * Complex.sinh (2 * κ * (u : ℂ)) +
        (6 / κ) * Complex.ofReal (deriv F u) * Complex.sinh (2 * κ * (u : ℂ)) -
        8 * κ * Complex.sinh (2 * κ * (u : ℂ)) = 0) :
    (∀ u ∈ U, Complex.ofReal (F u) = κ * Complex.tanh (κ * (u : ℂ))) ∨
      (∀ u ∈ U, Complex.ofReal (F u) = κ * Complex.coth (κ * (u : ℂ))) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact Or.inl (by simp)
  have hF1 : ContDiffOn ℝ 1 F U := hF2.of_le (by norm_num)
  have hF'_cd : ContDiffOn ℝ 1 (deriv F) U := hF2.deriv_of_isOpen hU (by norm_num)
  have hd_ric : ∀ u ∈ U, HasDerivAt (fun t ↦ deriv F t + F t ^ 2) 0 u := fun u hu ↦ by
    have hdF' := diffAt_cd hU hF'_cd le_rfl hu; have hdF := diffAt_cd hU hF1 le_rfl hu
    have hp : HasDerivAt (fun t ↦ F t ^ 2) (2 * F u * deriv F u) u :=
      (hdF.hasDerivAt.fun_pow 2).congr_deriv (by ring)
    refine (hdF'.hasDerivAt.fun_add hp).congr_deriv ?_
    rw [deriv2_eq]; linear_combination h2nd u hu
  obtain ⟨c₀, hc₀⟩ := hU.exists_is_const_of_deriv_eq_zero hUc
    (fun u hu ↦ (hd_ric u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hd_ric u hu).deriv)
  let c : ℂ := (c₀ : ℂ); have hκ0 : κ ≠ 0 := hκ.ne_zero
  have hF'_eq : ∀ u ∈ U, Complex.ofReal (deriv F u) = c - Complex.ofReal (F u) ^ 2 := fun u hu ↦ by
    have hC := congrArg Complex.ofReal (hc₀ u hu); rw [Complex.ofReal_add, Complex.ofReal_pow] at hC
    linear_combination hC
  have hP : ∀ u ∈ U, 2 * κ * Complex.ofReal (F u) * Complex.cosh (2 * κ * (u : ℂ)) +
      (3 * c - Complex.ofReal (F u) ^ 2 - 4 * κ ^ 2) * Complex.sinh (2 * κ * (u : ℂ)) = 0 :=
    fun u hu ↦ by
      have h1 := h1st u hu; rw [hF'_eq u hu, Complex.ofReal_pow] at h1
      field_simp [hκ0] at h1; linear_combination (1 / 2 : ℂ) * h1
  have hc_eq : c = κ ^ 2 := profile_ode_const_eq_sq hU hκ0 hF1 hu₀ hF'_eq hP
  let φ₁ : ℝ → ℂ := fun u ↦
    Complex.ofReal (F u) * Complex.cosh (κ * (u : ℂ)) - κ * Complex.sinh (κ * (u : ℂ))
  let φ₂ : ℝ → ℂ := fun u ↦
    Complex.ofReal (F u) * Complex.sinh (κ * (u : ℂ)) - κ * Complex.cosh (κ * (u : ℂ))
  have hprod : ∀ u ∈ U, φ₁ u * φ₂ u = 0 := fun u hu ↦ by
    have hPu := hP u hu; rw [hc_eq, show 2 * κ * (u : ℂ) = 2 * (κ * (u : ℂ)) by ring,
      Complex.sinh_two_mul, Complex.cosh_two_mul] at hPu
    exact (mul_eq_zero.mp (by dsimp [φ₁, φ₂]; linear_combination hPu :
      (-2 : ℂ) * (φ₁ u * φ₂ u) = 0)).resolve_left (by norm_num)
  have hF_c := Complex.continuous_ofReal.comp_continuousOn hF1.continuousOn
  have ha_c : Continuous (fun u : ℝ ↦ κ * (u : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hV₁ : IsOpen (U ∩ {u | φ₁ u ≠ 0}) := ((hF_c.mul
    (Complex.continuous_cosh.comp ha_c).continuousOn).sub (continuous_const.mul
      (Complex.continuous_sinh.comp ha_c)).continuousOn).isOpen_inter_preimage hU isOpen_ne
  have hV₂ : IsOpen (U ∩ {u | φ₂ u ≠ 0}) := ((hF_c.mul
    (Complex.continuous_sinh.comp ha_c).continuousOn).sub (continuous_const.mul
      (Complex.continuous_cosh.comp ha_c)).continuousOn).isOpen_inter_preimage hU isOpen_ne
  have hdisj : Disjoint (U ∩ {u | φ₁ u ≠ 0}) (U ∩ {u | φ₂ u ≠ 0}) :=
    Set.disjoint_left.mpr fun u h₁ h₂ ↦ h₁.2 ((mul_eq_zero.mp (hprod u h₁.1)).resolve_right h₂.2)
  have hbranch : (∀ u ∈ U, φ₁ u = 0) ∨ (∀ u ∈ U, φ₂ u = 0) := by
    by_contra hn; push Not at hn; rcases hn with ⟨⟨u₁, hu₁, hne₁⟩, ⟨u₂, hu₂, hne₂⟩⟩
    have hsub : U ⊆ (U ∩ {u | φ₁ u ≠ 0}) ∪ (U ∩ {u | φ₂ u ≠ 0}) := fun u hu ↦ by
      by_cases h1 : φ₁ u = 0
      · by_cases h2 : φ₂ u = 0
        · exfalso
          have hch0 : κ ^ 2 * (Complex.cosh (κ * (u : ℂ)) ^ 2 -
              Complex.sinh (κ * (u : ℂ)) ^ 2) = 0 := by
            linear_combination κ * Complex.sinh (κ * (u : ℂ)) * sub_eq_zero.mp h1 -
              κ * Complex.cosh (κ * (u : ℂ)) * sub_eq_zero.mp h2
          rw [Complex.cosh_sq_sub_sinh_sq, mul_one] at hch0; exact pow_ne_zero 2 hκ0 hch0
        · exact Or.inr ⟨hu, h2⟩
      · exact Or.inl ⟨hu, h1⟩
    rcases hUc.subset_or_subset hV₁ hV₂ hdisj hsub with hs1 | hs2
    · exact hne₂ ((mul_eq_zero.mp (hprod u₂ hu₂)).resolve_left (hs1 hu₂).2)
    · exact hne₁ ((mul_eq_zero.mp (hprod u₁ hu₁)).resolve_right (hs2 hu₁).2)
  rcases hbranch with hb₁ | hb₂
  · refine Or.inl fun u hu ↦ ?_; have h1 := sub_eq_zero.mp (hb₁ u hu)
    have hch_ne : Complex.cosh (κ * (u : ℂ)) ≠ 0 := fun hch0 ↦ by
      have hsh0 := (mul_eq_zero.mp (by rw [← h1, hch0, mul_zero])).resolve_left hκ0
      have hch := Complex.cosh_sq_sub_sinh_sq (κ * (u : ℂ)); rw [hch0, hsh0] at hch; norm_num at hch
    rw [Complex.tanh_eq_sinh_div_cosh, mul_div_assoc', eq_div_iff hch_ne]; exact h1
  · refine Or.inr fun u hu ↦ ?_; have h2 := sub_eq_zero.mp (hb₂ u hu)
    have hsh_ne : Complex.sinh (κ * (u : ℂ)) ≠ 0 := fun hsh0 ↦ by
      have hch0 := (mul_eq_zero.mp (by rw [← h2, hsh0, mul_zero])).resolve_left hκ0
      have hch := Complex.cosh_sq_sub_sinh_sq (κ * (u : ℂ)); rw [hch0, hsh0] at hch; norm_num at hch
    rw [Complex.coth_def, mul_div_assoc', eq_div_iff hsh_ne]; exact h2

private lemma complex_mul_tanh_re {κ : ℂ} (hκ : IsUnitImag κ) (u : ℝ) :
    (κ * Complex.tanh (κ * (u : ℂ))).re = if κ = 1 then Real.tanh u else -Real.tan u := by
  rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
  · simp only [one_mul, ↓reduceIte, ← Complex.ofReal_tanh, Complex.ofReal_re]
  · simp only [I_ne_one, ↓reduceIte]
    rw [mul_comm Complex.I (u : ℂ), Complex.tanh_mul_I, ← Complex.ofReal_tan,
      show Complex.I * (Complex.ofReal (Real.tan u) * Complex.I) = Complex.ofReal (-Real.tan u)
        by push_cast; linear_combination Complex.tan (u : ℂ) * Complex.I_sq, Complex.ofReal_re]

private lemma complex_mul_coth_re {κ : ℂ} (hκ : IsUnitImag κ) (u : ℝ) :
    (κ * Complex.coth (κ * (u : ℂ))).re = if κ = 1 then Real.coth u else Real.cot u := by
  rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
  · simp only [one_mul, ↓reduceIte, Complex.coth_ofReal, Complex.ofReal_re]
  · simp only [I_ne_one, ↓reduceIte]
    rw [Complex.coth_def, mul_comm Complex.I (u : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show Complex.I * (Complex.ofReal (Real.cos u) / (Complex.ofReal (Real.sin u) * Complex.I)) =
          Complex.ofReal (Real.cot u) by
        rw [Complex.ofReal_cot, Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]; field_simp [Complex.I_ne_zero], Complex.ofReal_re]

private lemma real_branches_of_complex_branches {U : Set ℝ} {κ : ℂ} {F : ℝ → ℝ}
    (hκ : IsUnitImag κ)
    (hcls : (∀ u ∈ U, Complex.ofReal (F u) = κ * Complex.tanh (κ * (u : ℂ))) ∨
      (∀ u ∈ U, Complex.ofReal (F u) = κ * Complex.coth (κ * (u : ℂ)))) :
    (∀ u ∈ U, F u = if κ = 1 then Real.tanh u else -Real.tan u) ∨
      (∀ u ∈ U, F u = if κ = 1 then Real.coth u else Real.cot u) :=
  hcls.imp
    (fun h u hu ↦ by
      have hr := congrArg Complex.re (h u hu)
      rwa [Complex.ofReal_re, complex_mul_tanh_re hκ] at hr)
    (fun h u hu ↦ by
      have hr := congrArg Complex.re (h u hu)
      rwa [Complex.ofReal_re, complex_mul_coth_re hκ] at hr)

/-- Real four-branch form of the ODE classification (`Functionally_separation.tex:537–542`). -/
theorem profile_classification_real_of_odes {U : Set ℝ} {κ : ℂ} {F : ℝ → ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hκ : IsUnitImag κ) (hF2 : ContDiffOn ℝ 2 F U)
    (h2nd : ∀ u ∈ U, iteratedDeriv 2 F u + 2 * F u * deriv F u = 0)
    (h1st : ∀ u ∈ U,
      4 * Complex.ofReal (F u) * Complex.cosh (2 * κ * (u : ℂ)) +
        (4 / κ) * Complex.ofReal (F u ^ 2) * Complex.sinh (2 * κ * (u : ℂ)) +
        (6 / κ) * Complex.ofReal (deriv F u) * Complex.sinh (2 * κ * (u : ℂ)) -
        8 * κ * Complex.sinh (2 * κ * (u : ℂ)) = 0) :
    (∀ u ∈ U, F u = if κ = 1 then Real.tanh u else -Real.tan u) ∨
      (∀ u ∈ U, F u = if κ = 1 then Real.coth u else Real.cot u) :=
  real_branches_of_complex_branches hκ
    (profile_classification_complex_of_odes hU hUc hκ hF2 h2nd h1st)

/-- **Proposition (`\label{F(w)}`, complex unified form, `Functionally_separation.tex` lines
146–160)**: under `a ≠ 0` and `hjet`, either `F(u) = κ tanh(κ u)` or `F(u) = κ coth(κ u)` on `U`.
-/
theorem funcSep_profile_classification_complex {Ω : Set (ℝ × ℝ)} {U : Set ℝ} {δ κ : ℂ}
    {a : ℝ} {F : ℝ → ℝ} {w : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hδ : IsUnitImag δ) (hκ : IsUnitImag κ)
    (hw4 : ContDiffOn ℝ 4 w Ω) (hF2 : ContDiffOn ℝ 2 F U) (hwU : MapsTo w Ω U)
    (hsol : IsGenSinhGordonSol Ω δ κ a w) (hcomp : IsFuncSepCompatible Ω F w) (hnondeg : a ≠ 0)
    (hjet : ∀ u ∈ U, ∃ p₁ ∈ Ω, ∃ p₂ ∈ Ω, w p₁ = u ∧ w p₂ = u ∧
      partialFst w p₁ * partialSnd w p₁ ≠ 0 ∧ partialFst w p₂ * partialSnd w p₂ ≠ 0 ∧
      partialFst w p₁ ^ 2 - unitImagSign δ * partialSnd w p₁ ^ 2 ≠
        partialFst w p₂ ^ 2 - unitImagSign δ * partialSnd w p₂ ^ 2) :
    (∀ u ∈ U, Complex.ofReal (F u) = κ * Complex.tanh (κ * (u : ℂ))) ∨
      (∀ u ∈ U, Complex.ofReal (F u) = κ * Complex.coth (κ * (u : ℂ))) :=
  profile_classification_complex_of_odes hU hUc hκ hF2
    (fun u hu ↦ let ⟨_, hp₁, _, hp₂, hw₁, hw₂, hg₁, hg₂, hj⟩ := hjet u hu
      (funcSep_profile_odes_at hΩ hU hδ hκ hw4 hF2 hwU hsol hcomp hnondeg hp₁ hp₂
        hw₁ hw₂ hg₁ hg₂ hj).1)
    (fun u hu ↦ let ⟨_, hp₁, _, hp₂, hw₁, hw₂, hg₁, hg₂, hj⟩ := hjet u hu
      (funcSep_profile_odes_at hΩ hU hδ hκ hw4 hF2 hwU hsol hcomp hnondeg hp₁ hp₂
        hw₁ hw₂ hg₁ hg₂ hj).2)

/-- **Proposition (`\label{F(w)}`, real branch form, `Functionally_separation.tex` lines 146–160,
537–542)**: `F` agrees on `U` with `if κ = 1 then Real.tanh else -Real.tan` or
`if κ = 1 then Real.coth else Real.cot`. -/
theorem funcSep_profile_classification {Ω : Set (ℝ × ℝ)} {U : Set ℝ} {δ κ : ℂ}
    {a : ℝ} {F : ℝ → ℝ} {w : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hδ : IsUnitImag δ) (hκ : IsUnitImag κ)
    (hw4 : ContDiffOn ℝ 4 w Ω) (hF2 : ContDiffOn ℝ 2 F U) (hwU : MapsTo w Ω U)
    (hsol : IsGenSinhGordonSol Ω δ κ a w) (hcomp : IsFuncSepCompatible Ω F w) (hnondeg : a ≠ 0)
    (hjet : ∀ u ∈ U, ∃ p₁ ∈ Ω, ∃ p₂ ∈ Ω, w p₁ = u ∧ w p₂ = u ∧
      partialFst w p₁ * partialSnd w p₁ ≠ 0 ∧ partialFst w p₂ * partialSnd w p₂ ≠ 0 ∧
      partialFst w p₁ ^ 2 - unitImagSign δ * partialSnd w p₁ ^ 2 ≠
        partialFst w p₂ ^ 2 - unitImagSign δ * partialSnd w p₂ ^ 2) :
    (∀ u ∈ U, F u = if κ = 1 then Real.tanh u else -Real.tan u) ∨
      (∀ u ∈ U, F u = if κ = 1 then Real.coth u else Real.cot u) :=
  real_branches_of_complex_branches hκ
    (funcSep_profile_classification_complex hΩ hU hUc hδ hκ hw4 hF2 hwU hsol hcomp hnondeg hjet)

/-! ### 3. Integration of the Two Solution Families (Theorem `\label{Family of solutions}`) -/

private lemma contDiffOn_artanh_Ioo : ContDiffOn ℝ 2 Real.artanh (Ioo (-1 : ℝ) 1) :=
  (contDiffOn_const.mul (((contDiffOn_const.add contDiffOn_id).div
    (contDiffOn_const.sub contDiffOn_id)
    (fun x hx ↦ (by linarith [hx.2] : (0 : ℝ) < 1 - x).ne')).log
    (fun x hx ↦ div_ne_zero (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne'
      (by linarith [hx.2] : (0 : ℝ) < 1 - x).ne'))).congr
    fun _ hx ↦ Real.artanh_eq_half_log (Ioo_subset_Icc_self hx)

private lemma sin_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin u ∈ Ioo (-1 : ℝ) 1 := by
  have hc := Real.cos_pos_of_mem_Ioo hu; have hs := Real.sin_sq_add_cos_sq u
  exact ⟨by nlinarith [sq_pos_of_pos hc], by nlinarith [sq_pos_of_pos hc]⟩

private lemma tanh_half_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh (t / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr (half_pos ht))
    (Real.cosh_pos _)

private lemma half_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    t / 2 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨half_pos ht.1, by linarith [ht.2]⟩

private lemma tan_half_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Real.pi) : 0 < Real.tan (t / 2) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (half_mem_Ioo ht).1 (half_mem_Ioo ht).2

private lemma isFuncSepCompatible_congr_on {Ω : Set (ℝ × ℝ)} {F₁ F₂ : ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hF : ∀ p ∈ Ω, F₁ (w p) = F₂ (w p)) (hc : IsFuncSepCompatible Ω F₁ w) :
    IsFuncSepCompatible Ω F₂ w := by
  rw [isFuncSepCompatible_iff] at hc ⊢; exact ⟨hc.1, fun p hp ↦ by rw [hc.2 p hp, hF p hp]⟩

private lemma hd_arctan_sinh (s : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan (Real.sinh t)) (1 / Real.cosh s) s :=
  ((Real.hasDerivAt_arctan (Real.sinh s)).comp s (Real.hasDerivAt_sinh s)).congr_deriv
    (by have hch : 1 + Real.sinh s ^ 2 = Real.cosh s ^ 2 := by
          linear_combination -Real.cosh_sq_sub_sinh_sq s
        rw [hch]; field_simp [(Real.cosh_pos s).ne'])

private lemma hd_neg_half_log_tanh {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * Real.log (Real.tanh (s / 2)))
      (-1 * (2 * Real.sinh t)⁻¹) t := by
  refine ((((Real.hasDerivAt_log (tanh_half_pos ht).ne').comp t
    ((Real.hasDerivAt_tanh (t / 2)).comp t
      (by simpa using (hasDerivAt_id t).div_const (2 : ℝ)))).const_mul
      (-(1 / 2 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hsh2 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.sinh_two_mul (t / 2)
  rw [Real.tanh_eq_sinh_div_cosh, hsh2]
  field_simp [(Real.sinh_pos_iff.mpr (half_pos ht)).ne', (Real.cosh_pos (t / 2)).ne']

private lemma hd_neg_half_log_tan {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * Real.log (Real.tan (s / 2)))
      (-1 * (2 * Real.sin t)⁻¹) t := by
  have hc : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(half_mem_Ioo ht).1, Real.pi_pos], (half_mem_Ioo ht).2⟩
  have hs : 0 < Real.sin (t / 2) := Real.sin_pos_of_mem_Ioo
    ⟨(half_mem_Ioo ht).1, by linarith [(half_mem_Ioo ht).2, Real.pi_pos]⟩
  refine ((((Real.hasDerivAt_log (tan_half_pos ht).ne').comp t
    ((Real.hasDerivAt_tan hc.ne').comp t
      (by simpa using (hasDerivAt_id t).div_const (2 : ℝ)))).const_mul
      (-(1 / 2 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hsin2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (t / 2)
  rw [Real.tan_eq_sin_div_cos, hsin2]; field_simp [hs.ne', hc.ne']

private lemma funcSepProfile_neg_half_log_of {U : Set ℝ} (hU : IsOpen U) {g sfn : ℝ → ℝ}
    {cfn u : ℝ} (hu : u ∈ U) (hs : sfn u ≠ 0) (hc : HasDerivAt sfn cfn u)
    (hd1 : ∀ t ∈ U, HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * Real.log (g (s / 2)))
      (-1 * (2 * sfn t)⁻¹) t) :
    funcSepProfile (fun t ↦ -(1 / 2 : ℝ) * Real.log (g (t / 2))) u = cfn / sfn u := by
  have hev : deriv (fun s ↦ -(1 / 2 : ℝ) * Real.log (g (s / 2))) =ᶠ[𝓝 u]
      fun t ↦ -1 * (2 * sfn t)⁻¹ :=
    Filter.eventually_of_mem (hU.mem_nhds hu) fun t ht ↦ (hd1 t ht).deriv
  have hd2 : HasDerivAt (fun t ↦ -1 * (2 * sfn t)⁻¹) (cfn / (2 * sfn u ^ 2)) u :=
    (((hc.const_mul 2).inv (mul_ne_zero two_ne_zero hs)).const_mul (-1 : ℝ)).congr_deriv
      (by field_simp [hs])
  rw [funcSepProfile_apply, ← deriv2_eq, hev.deriv_eq, (hd1 u hu).deriv, hd2.deriv]; field_simp [hs]

private lemma isFuncSepCompatible_neg_half_log_of {Ω : Set (ℝ × ℝ)} {U : Set ℝ} {A B g F : ℝ → ℝ}
    {w : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w Ω)
    (hg : ContDiffOn ℝ 2 (fun t ↦ g (t / 2)) U) (hgpos : ∀ t ∈ U, 0 < g (t / 2))
    (hd : ∀ u ∈ U, deriv (fun t ↦ -(1 / 2 : ℝ) * Real.log (g (t / 2))) u ≠ 0)
    (hinj : Set.InjOn (fun t ↦ g (t / 2)) U) (hwU : MapsTo w Ω U)
    (heq : ∀ p ∈ Ω, g (w p / 2) = Real.exp (-2 * (A p.1 + B p.2)))
    (hprof : ∀ u ∈ U, funcSepProfile (fun t ↦ -(1 / 2 : ℝ) * Real.log (g (t / 2))) u = F u) :
    IsFuncSepCompatible Ω F w := by
  have hadd : IsFuncSepAdditive Ω U (fun t ↦ -(1 / 2 : ℝ) * Real.log (g (t / 2))) A B w := by
    rw [isFuncSepAdditive_iff]
    refine ⟨hw, contDiffOn_const.mul (hg.log fun t ht ↦ (hgpos t ht).ne'), hd,
      fun u hu v hv huv ↦ hinj hu hv <| (Real.log_injOn_pos (hgpos u hu) (hgpos v hv)) <| by
        linear_combination (-2 : ℝ) * huv, hwU, fun p hp ↦ by rw [heq p hp, Real.log_exp]; ring⟩
  exact isFuncSepCompatible_congr_on (fun p hp ↦ hprof (w p) (hwU hp))
    (isFuncSepCompatible_of_isFuncSepAdditive hΩ hU hadd)

/-- First-family integrating transformation (`κ = 1`, `Functionally_separation.tex:554`). -/
theorem funcSepProfile_arctan_sinh (u : ℝ) :
    funcSepProfile (fun t ↦ Real.arctan (Real.sinh t)) u = Real.tanh u := by
  have hd2 : HasDerivAt (fun t ↦ 1 / Real.cosh t) (-Real.sinh u / Real.cosh u ^ 2) u := by
    convert (Real.hasDerivAt_cosh u).inv (Real.cosh_pos u).ne' using 1
    ext t; exact one_div _
  rw [funcSepProfile_apply, ← deriv2_eq,
    show deriv (fun s ↦ Real.arctan (Real.sinh s)) = fun t ↦ 1 / Real.cosh t from
      funext fun t ↦ (hd_arctan_sinh t).deriv, hd2.deriv, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos u).ne']

/-- First-family integrating transformation (`κ = i`) on `(-π / 2, π / 2)`. -/
theorem funcSepProfile_artanh_sin {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    funcSepProfile (fun t ↦ Real.artanh (Real.sin t)) u = -Real.tan u := by
  have hd1 : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun s ↦ Real.artanh (Real.sin s)) (1 / Real.cos t) t := fun t ht ↦
    ((Real.hasDerivAt_artanh (sin_mem_Ioo ht)).comp t (Real.hasDerivAt_sin t)).congr_deriv
      (by have hsq : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 := by
            linear_combination -Real.sin_sq_add_cos_sq t
          rw [hsq]; field_simp [(Real.cos_pos_of_mem_Ioo ht).ne'])
  have hev : deriv (fun s ↦ Real.artanh (Real.sin s)) =ᶠ[𝓝 u] fun t ↦ (Real.cos t)⁻¹ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun t ht ↦ by rw [(hd1 t ht).deriv, one_div]
  have hd2 : HasDerivAt (fun t ↦ (Real.cos t)⁻¹) (Real.sin u / Real.cos u ^ 2) u :=
    ((Real.hasDerivAt_cos u).inv (Real.cos_pos_of_mem_Ioo hu).ne').congr_deriv (by ring)
  rw [funcSepProfile_apply, ← deriv2_eq, hev.deriv_eq, (hd1 u hu).deriv, hd2.deriv,
    Real.tan_eq_sin_div_cos]; field_simp [(Real.cos_pos_of_mem_Ioo hu).ne']

/-- Second-family integrating transformation (`κ = 1`) on `(0, ∞)`. -/
theorem funcSepProfile_neg_half_log_tanh_half {u : ℝ} (hu : 0 < u) :
    funcSepProfile (fun t ↦ -(1 / 2 : ℝ) * Real.log (Real.tanh (t / 2))) u = Real.coth u := by
  rw [Real.coth_def]; exact funcSepProfile_neg_half_log_of isOpen_Ioi hu
    (Real.sinh_pos_iff.mpr hu).ne' (Real.hasDerivAt_sinh u) fun _ ht ↦ hd_neg_half_log_tanh ht

/-- Second-family integrating transformation (`κ = i`) on `(0, π)`. -/
theorem funcSepProfile_neg_half_log_tan_half {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) Real.pi) :
    funcSepProfile (fun t ↦ -(1 / 2 : ℝ) * Real.log (Real.tan (t / 2))) u = Real.cot u := by
  rw [Real.cot_eq_cos_div_sin]; exact funcSepProfile_neg_half_log_of isOpen_Ioo hu
    (Real.sin_pos_of_mem_Ioo hu).ne' (Real.hasDerivAt_sin u) fun _ ht ↦ hd_neg_half_log_tan ht

/-- **Theorem (`\label{Family of solutions}`, first family, `Functionally_separation.tex` lines
161–174, 545–561)**: `sinh(κ w) = tan(κ (A + B))` implies `w_xy = F(w) w_x w_y` with
`F(w) = κ tanh(κ w)`. -/
theorem isFuncSepCompatible_of_sinh_eq_tan {Ω : Set (ℝ × ℝ)} {κ : ℂ} {A B : ℝ → ℝ}
    {w : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hκ : IsUnitImag κ) (hw : ContDiffOn ℝ 2 w Ω)
    (hdom : ∀ p ∈ Ω, (κ = 1 ∧ A p.1 + B p.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∨
        (κ ≠ 1 ∧ w p ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (heq : ∀ p ∈ Ω,
      Complex.sinh (κ * (w p : ℂ)) = Complex.tan (κ * ((A p.1 + B p.2 : ℝ) : ℂ))) :
    IsFuncSepCompatible Ω (fun u ↦ (κ * Complex.tanh (κ * (u : ℂ))).re) w := by
  rw [funext (complex_mul_tanh_re hκ)]
  rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
  · simp only [↓reduceIte]
    have hadd : IsFuncSepAdditive Ω univ (fun t ↦ Real.arctan (Real.sinh t)) A B w := by
      rw [isFuncSepAdditive_iff]
      refine ⟨hw, (Real.contDiff_arctan.comp Real.contDiff_sinh).contDiffOn,
        fun u _ ↦ by rw [(hd_arctan_sinh u).deriv]; positivity,
        fun _ _ _ _ huv ↦ Real.sinh_injective (Real.arctan_injective huv),
        mapsTo_univ _ _, fun p hp ↦ ?_⟩
      have h1 := heq p hp; rw [one_mul, one_mul, ← Complex.ofReal_sinh, ← Complex.ofReal_tan] at h1
      rcases hdom p hp with ⟨_, hab⟩ | ⟨hne, _⟩
      · rw [Complex.ofReal_inj.mp h1, Real.arctan_tan hab.1 hab.2]
      · exact False.elim (hne rfl)
    exact isFuncSepCompatible_congr_on (fun _ _ ↦ funcSepProfile_arctan_sinh _)
      (isFuncSepCompatible_of_isFuncSepAdditive hΩ isOpen_univ hadd)
  · simp only [I_ne_one, ↓reduceIte]
    have hw_mem : ∀ p ∈ Ω, w p ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun p hp ↦
      (hdom p hp).resolve_left (fun h ↦ I_ne_one h.1) |>.2
    have hadd : IsFuncSepAdditive Ω (Ioo (-(Real.pi / 2)) (Real.pi / 2))
        (fun t ↦ Real.artanh (Real.sin t)) A B w := by
      rw [isFuncSepAdditive_iff]
      refine ⟨hw, contDiffOn_artanh_Ioo.comp Real.contDiff_sin.contDiffOn (fun _ ↦ sin_mem_Ioo),
        fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_, hw_mem, fun p hp ↦ ?_⟩
      · rw [deriv_comp_hd (Real.hasDerivAt_artanh (sin_mem_Ioo hu)) (Real.hasDerivAt_sin u)]
        have hc := Real.cos_pos_of_mem_Ioo hu; have hs := Real.sin_sq_add_cos_sq u
        exact mul_ne_zero (inv_ne_zero (by nlinarith [sq_pos_of_pos hc] : 1 - Real.sin u ^ 2 ≠ 0))
          hc.ne'
      · have h1 := congrArg Real.tanh huv
        rw [Real.tanh_artanh (sin_mem_Ioo hu), Real.tanh_artanh (sin_mem_Ioo hv)] at h1
        exact Real.injOn_sin ⟨le_of_lt hu.1, le_of_lt hu.2⟩ ⟨le_of_lt hv.1, le_of_lt hv.2⟩ h1
      · have h1 := heq p hp
        rw [mul_comm Complex.I, Complex.sinh_mul_I, mul_comm Complex.I, Complex.tan_mul_I,
          ← Complex.ofReal_sin, ← Complex.ofReal_tanh] at h1
        rw [Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero h1), Real.artanh_tanh]
    exact isFuncSepCompatible_congr_on (fun p hp ↦ funcSepProfile_artanh_sin (hw_mem p hp))
      (isFuncSepCompatible_of_isFuncSepAdditive hΩ isOpen_Ioo hadd)

/-- **Theorem (`\label{Family of solutions}`, second family, `Functionally_separation.tex` lines
161–174, 545–561)**: `tanh(κ (w / 2)) = κ exp(-2 (A + B))` implies `w_xy = F(w) w_x w_y` with
`F(w) = κ coth(κ w)`. -/
theorem isFuncSepCompatible_of_tanh_half_eq_exp {Ω : Set (ℝ × ℝ)} {κ : ℂ} {A B : ℝ → ℝ}
    {w : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hκ : IsUnitImag κ) (hw : ContDiffOn ℝ 2 w Ω)
    (hdom : ∀ p ∈ Ω, (κ = 1 ∧ 0 < w p) ∨ (κ ≠ 1 ∧ w p ∈ Ioo (0 : ℝ) Real.pi))
    (heq : ∀ p ∈ Ω,
      Complex.tanh (κ * ((w p / 2 : ℝ) : ℂ)) = κ * Complex.exp (-2 * ((A p.1 + B p.2 : ℝ) : ℂ))) :
    IsFuncSepCompatible Ω (fun u ↦ (κ * Complex.coth (κ * (u : ℂ))).re) w := by
  rw [funext (complex_mul_coth_re hκ)]
  rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
  · simp only [↓reduceIte]
    have hw_pos : ∀ p ∈ Ω, 0 < w p := fun p hp ↦ (hdom p hp).resolve_right (fun h ↦ h.1 rfl) |>.2
    refine isFuncSepCompatible_neg_half_log_of (A := A) (B := B) hΩ isOpen_Ioi hw
      (Real.contDiff_tanh.comp (contDiff_id.div_const 2)).contDiffOn (fun _ ↦ tanh_half_pos)
      (fun u hu ↦ by
        rw [(hd_neg_half_log_tanh hu).deriv]
        exact mul_ne_zero (by norm_num)
          (inv_ne_zero (mul_ne_zero two_ne_zero (Real.sinh_pos_iff.mpr hu).ne')))
      (fun u _ v _ h ↦ by
        have h1 : Real.tanh (u / 2) = Real.tanh (v / 2) := h
        linarith [Real.tanh_injective h1])
      hw_pos (fun p hp ↦ ?_)
      (fun _ hu ↦ funcSepProfile_neg_half_log_tanh_half hu)
    have h1 := heq p hp
    rw [one_mul, one_mul, ← Complex.ofReal_tanh, show (-2 : ℂ) * ((A p.1 + B p.2 : ℝ) : ℂ) =
      ((-2 * (A p.1 + B p.2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp] at h1
    exact Complex.ofReal_inj.mp h1
  · simp only [I_ne_one, ↓reduceIte]
    have hw_mem : ∀ p ∈ Ω, w p ∈ Ioo (0 : ℝ) Real.pi := fun p hp ↦
      (hdom p hp).resolve_left (fun h ↦ I_ne_one h.1) |>.2
    have hcos_ne : ∀ t ∈ Ioo (0 : ℝ) Real.pi, Real.cos (t / 2) ≠ 0 := fun t ht ↦
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(half_mem_Ioo ht).1, Real.pi_pos],
        (half_mem_Ioo ht).2⟩).ne'
    refine isFuncSepCompatible_neg_half_log_of (A := A) (B := B) hΩ isOpen_Ioo hw
      (((Real.contDiff_sin.comp (contDiff_id.div_const 2)).contDiffOn.div
        (Real.contDiff_cos.comp (contDiff_id.div_const 2)).contDiffOn hcos_ne).congr
        fun t _ ↦ Real.tan_eq_sin_div_cos (t / 2)) (fun _ ↦ tan_half_pos)
      (fun u hu ↦ by
        rw [(hd_neg_half_log_tan hu).deriv]
        exact mul_ne_zero (by norm_num)
          (inv_ne_zero (mul_ne_zero two_ne_zero (Real.sin_pos_of_mem_Ioo hu).ne')))
      (fun u hu v hv h ↦ by
        have h1 : Real.tan (u / 2) = Real.tan (v / 2) := h
        have hu' : u / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [(half_mem_Ioo hu).1, Real.pi_pos], (half_mem_Ioo hu).2⟩
        have hv' : v / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [(half_mem_Ioo hv).1, Real.pi_pos], (half_mem_Ioo hv).2⟩
        linarith [Real.injOn_tan hu' hv' h1])
      hw_mem (fun p hp ↦ ?_) (fun _ hu ↦ funcSepProfile_neg_half_log_tan_half hu)
    have h1 := heq p hp
    rw [show (-2 : ℂ) * ((A p.1 + B p.2 : ℝ) : ℂ) = ((-2 * (A p.1 + B p.2) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, mul_comm Complex.I ((w p / 2 : ℝ) : ℂ),
      Complex.tanh_mul_I, ← Complex.ofReal_tan, mul_comm _ Complex.I] at h1
    exact Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero h1)

private lemma exists_additive_of_compatible {I J U : Set ℝ} {F f : ℝ → ℝ}
    {w : ℝ × ℝ → ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hIne : I.Nonempty)
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hJne : J.Nonempty) (hU : IsOpen U)
    (hw : ContDiffOn ℝ 2 w (I ×ˢ J)) (hf : ContDiffOn ℝ 2 f U)
    (hf' : ∀ u ∈ U, deriv f u ≠ 0) (hinj : Set.InjOn f U)
    (hprofile : ∀ u ∈ U, funcSepProfile f u = F u)
    (hcomp : IsFuncSepCompatible (I ×ˢ J) F w) (hwU : MapsTo w (I ×ˢ J) U) :
    ∃ A B : ℝ → ℝ, ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
      ∀ p ∈ I ×ˢ J, f (w p) = A p.1 + B p.2 := by
  obtain ⟨x₀, hx₀⟩ := hIne
  obtain ⟨y₀, hy₀⟩ := hJne
  have hg2 : ContDiffOn ℝ 2 (fun q ↦ f (w q)) (I ×ˢ J) := hf.comp hw hwU
  have hadd := isFuncSepAdditive_of_isFuncSepCompatible hI hIc hJ hJc hU hx₀ hy₀ hf hf' hinj
    hprofile hcomp hwU
  refine ⟨_, _, hg2.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx ↦ ⟨hx, hy₀⟩),
    (hg2.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy ↦ ⟨hx₀, hy⟩)).sub
      contDiffOn_const, ((isFuncSepAdditive_iff _ _ _ _ _ _).mp hadd).2.2.2.2.2⟩

private lemma exists_neg_half_log_eq_exp_of {I J U : Set ℝ} {g F : ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hIne : I.Nonempty)
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hJne : J.Nonempty) (hU : IsOpen U)
    (hw : ContDiffOn ℝ 2 w (I ×ˢ J)) (hg : ContDiffOn ℝ 2 (fun t ↦ g (t / 2)) U)
    (hgpos : ∀ t ∈ U, 0 < g (t / 2))
    (hd : ∀ u ∈ U, deriv (fun t ↦ -(1 / 2 : ℝ) * Real.log (g (t / 2))) u ≠ 0)
    (hinj : Set.InjOn (fun t ↦ g (t / 2)) U) (hwU : MapsTo w (I ×ˢ J) U)
    (hprof : ∀ u ∈ U, funcSepProfile (fun t ↦ -(1 / 2 : ℝ) * Real.log (g (t / 2))) u = F u)
    (hcomp : IsFuncSepCompatible (I ×ˢ J) F w) :
    ∃ A B : ℝ → ℝ, ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
      ∀ p ∈ I ×ˢ J, g (w p / 2) = Real.exp (-2 * (A p.1 + B p.2)) := by
  obtain ⟨A, B, hA, hB, hadd⟩ := exists_additive_of_compatible hI hIc hIne hJ hJc hJne hU hw
    (contDiffOn_const.mul (hg.log fun t ht ↦ (hgpos t ht).ne')) hd
    (fun u hu v hv huv ↦ hinj hu hv <| (Real.log_injOn_pos (hgpos u hu) (hgpos v hv)) <| by
      linear_combination (-2 : ℝ) * huv)
    hprof hcomp hwU
  refine ⟨A, B, hA, hB, fun p hp ↦ ?_⟩
  have hlog : Real.log (g (w p / 2)) = -2 * (A p.1 + B p.2) := by
    linear_combination (-2 : ℝ) * hadd p hp
  rw [← Real.exp_log (hgpos (w p) (hwU hp)), hlog]

/-- Forward integration for the first family in Theorem `\label{Family of solutions}`: on an open
nonempty rectangle `I ×ˢ J`, mixed-partial compatibility with `F(u) = κ tanh(κ u)` yields `C^2`
functions `A` on `I` and `B` on `J` satisfying `sinh(κ w) = tan(κ (A + B))`. -/
theorem exists_sinh_eq_tan_of_compatible {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hIne : I.Nonempty) (hJ : IsOpen J) (hJc : Convex ℝ J) (hJne : J.Nonempty)
    {κ : ℂ} (hκ : IsUnitImag κ) {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (I ×ˢ J))
    (hdom : κ ≠ 1 → MapsTo w (I ×ˢ J) (Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hcomp : IsFuncSepCompatible (I ×ˢ J) (fun u ↦ (κ * Complex.tanh (κ * (u : ℂ))).re) w) :
    ∃ A B : ℝ → ℝ, ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
      ∀ p ∈ I ×ˢ J,
        Complex.sinh (κ * (w p : ℂ)) = Complex.tan (κ * Complex.ofReal (A p.1 + B p.2)) := by
  rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
  · obtain ⟨A, B, hA, hB, hadd⟩ := exists_additive_of_compatible
      (f := fun t ↦ Real.arctan (Real.sinh t)) hI hIc hIne hJ hJc hJne isOpen_univ hw
      (Real.contDiff_arctan.comp Real.contDiff_sinh).contDiffOn
      (fun u _ ↦ by rw [(hd_arctan_sinh u).deriv]; positivity)
      (fun _ _ _ _ huv ↦ Real.sinh_injective (Real.arctan_injective huv))
      (fun u _ ↦ by
        rw [funcSepProfile_arctan_sinh, complex_mul_tanh_re isUnitImag_one]
        simp only [↓reduceIte])
      hcomp (mapsTo_univ _ _)
    refine ⟨A, B, hA, hB, fun p hp ↦ ?_⟩
    have hst : Real.sinh (w p) = Real.tan (A p.1 + B p.2) := by rw [← hadd p hp, Real.tan_arctan]
    rw [one_mul, one_mul, ← Complex.ofReal_sinh, hst, Complex.ofReal_tan]
  · have hwU : MapsTo w (I ×ˢ J) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := hdom I_ne_one
    obtain ⟨A, B, hA, hB, hadd⟩ := exists_additive_of_compatible
      (f := fun t ↦ Real.artanh (Real.sin t)) hI hIc hIne hJ hJc hJne isOpen_Ioo hw
      (contDiffOn_artanh_Ioo.comp Real.contDiff_sin.contDiffOn (fun _ ↦ sin_mem_Ioo))
      (fun u hu ↦ by
        rw [deriv_comp_hd (Real.hasDerivAt_artanh (sin_mem_Ioo hu)) (Real.hasDerivAt_sin u)]
        have hc := Real.cos_pos_of_mem_Ioo hu
        have hs := Real.sin_sq_add_cos_sq u
        exact mul_ne_zero (inv_ne_zero (by nlinarith [sq_pos_of_pos hc] : 1 - Real.sin u ^ 2 ≠ 0))
          hc.ne')
      (fun u hu v hv huv ↦ by
        have h1 := congrArg Real.tanh huv
        rw [Real.tanh_artanh (sin_mem_Ioo hu), Real.tanh_artanh (sin_mem_Ioo hv)] at h1
        exact Real.injOn_sin ⟨le_of_lt hu.1, le_of_lt hu.2⟩ ⟨le_of_lt hv.1, le_of_lt hv.2⟩ h1)
      (fun u hu ↦ by
        rw [funcSepProfile_artanh_sin hu, complex_mul_tanh_re isUnitImag_I]
        simp only [I_ne_one, ↓reduceIte])
      hcomp hwU
    refine ⟨A, B, hA, hB, fun p hp ↦ ?_⟩
    have hst : Real.sin (w p) = Real.tanh (A p.1 + B p.2) := by
      rw [← hadd p hp, Real.tanh_artanh (sin_mem_Ioo (hwU hp))]
    rw [mul_comm Complex.I (w p : ℂ), Complex.sinh_mul_I, ← Complex.ofReal_sin, hst,
      mul_comm Complex.I (Complex.ofReal (A p.1 + B p.2)), Complex.tan_mul_I,
      ← Complex.ofReal_tanh]

/-- Forward integration for the second family in Theorem `\label{Family of solutions}`: on an open
nonempty rectangle `I ×ˢ J`, mixed-partial compatibility with `F(u) = κ coth(κ u)` yields `C^2`
functions `A` on `I` and `B` on `J` satisfying `tanh(κ w / 2) = κ exp(-2 (A + B))`. -/
theorem exists_tanh_half_eq_exp_of_compatible {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hIne : I.Nonempty) (hJ : IsOpen J) (hJc : Convex ℝ J) (hJne : J.Nonempty)
    {κ : ℂ} (hκ : IsUnitImag κ) {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (I ×ˢ J))
    (hdom : (κ = 1 ∧ MapsTo w (I ×ˢ J) (Ioi 0)) ∨
      (κ ≠ 1 ∧ MapsTo w (I ×ˢ J) (Ioo 0 Real.pi)))
    (hcomp : IsFuncSepCompatible (I ×ˢ J) (fun u ↦ (κ * Complex.coth (κ * (u : ℂ))).re) w) :
    ∃ A B : ℝ → ℝ, ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
      ∀ p ∈ I ×ˢ J,
        Complex.tanh (κ * ((w p / 2 : ℝ) : ℂ)) =
          κ * Complex.exp (-2 * Complex.ofReal (A p.1 + B p.2)) := by
  rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
  · have hw_pos : MapsTo w (I ×ˢ J) (Ioi 0) :=
      (hdom.resolve_right (fun h ↦ h.1 rfl)).2
    obtain ⟨A, B, hA, hB, hAB⟩ := exists_neg_half_log_eq_exp_of hI hIc hIne hJ hJc hJne
      isOpen_Ioi hw (Real.contDiff_tanh.comp (contDiff_id.div_const 2)).contDiffOn
      (fun _ ↦ tanh_half_pos)
      (fun u hu ↦ by
        rw [(hd_neg_half_log_tanh hu).deriv]
        exact mul_ne_zero (by norm_num)
          (inv_ne_zero (mul_ne_zero two_ne_zero (Real.sinh_pos_iff.mpr hu).ne')))
      (fun u _ v _ h ↦ by
        have h1 : Real.tanh (u / 2) = Real.tanh (v / 2) := h
        linarith [Real.tanh_injective h1])
      hw_pos
      (fun u hu ↦ by
        rw [funcSepProfile_neg_half_log_tanh_half hu, complex_mul_coth_re isUnitImag_one]
        simp only [↓reduceIte])
      hcomp
    refine ⟨A, B, hA, hB, fun p hp ↦ ?_⟩
    rw [one_mul, one_mul, ← Complex.ofReal_tanh, hAB p hp, Complex.ofReal_exp,
      show Complex.ofReal (-2 * (A p.1 + B p.2)) = -2 * Complex.ofReal (A p.1 + B p.2) by
        push_cast; ring]
  · have hw_mem : MapsTo w (I ×ˢ J) (Ioo 0 Real.pi) :=
      (hdom.resolve_left (fun h ↦ I_ne_one h.1)).2
    have hcos_ne : ∀ t ∈ Ioo (0 : ℝ) Real.pi, Real.cos (t / 2) ≠ 0 := fun t ht ↦
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(half_mem_Ioo ht).1, Real.pi_pos],
        (half_mem_Ioo ht).2⟩).ne'
    obtain ⟨A, B, hA, hB, hAB⟩ := exists_neg_half_log_eq_exp_of hI hIc hIne hJ hJc hJne
      isOpen_Ioo hw
      (((Real.contDiff_sin.comp (contDiff_id.div_const 2)).contDiffOn.div
        (Real.contDiff_cos.comp (contDiff_id.div_const 2)).contDiffOn hcos_ne).congr
        fun t _ ↦ Real.tan_eq_sin_div_cos (t / 2))
      (fun _ ↦ tan_half_pos)
      (fun u hu ↦ by
        rw [(hd_neg_half_log_tan hu).deriv]
        exact mul_ne_zero (by norm_num)
          (inv_ne_zero (mul_ne_zero two_ne_zero (Real.sin_pos_of_mem_Ioo hu).ne')))
      (fun u hu v hv h ↦ by
        have h1 : Real.tan (u / 2) = Real.tan (v / 2) := h
        have hu' : u / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [(half_mem_Ioo hu).1, Real.pi_pos], (half_mem_Ioo hu).2⟩
        have hv' : v / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [(half_mem_Ioo hv).1, Real.pi_pos], (half_mem_Ioo hv).2⟩
        linarith [Real.injOn_tan hu' hv' h1])
      hw_mem
      (fun u hu ↦ by
        rw [funcSepProfile_neg_half_log_tan_half hu, complex_mul_coth_re isUnitImag_I]
        simp only [I_ne_one, ↓reduceIte])
      hcomp
    refine ⟨A, B, hA, hB, fun p hp ↦ ?_⟩
    rw [mul_comm Complex.I ((w p / 2 : ℝ) : ℂ), Complex.tanh_mul_I, ← Complex.ofReal_tan,
      hAB p hp, Complex.ofReal_exp, mul_comm _ Complex.I,
      show Complex.ofReal (-2 * (A p.1 + B p.2)) = -2 * Complex.ofReal (A p.1 + B p.2) by
        push_cast; ring]

/-- **Theorem (`\label{Family of solutions}`, forward classification)**: on an open nonempty
rectangle `I ×ˢ J`, any `C^4` solution `w` of `□_δ w = (2 a / κ) sinh(2 κ w)` with `a ≠ 0` that
is functionally separated via a `C^2` profile `F` satisfying the level-set jet condition `hjet`
belongs either to the first family `sinh(κ w) = tan(κ (A + B))` or to the second family
`tanh(κ w / 2) = κ exp(-2 (A + B))`, with range conditions `hdom₁` and `hdom₂` imposed only on the
corresponding branch. -/
theorem funcSep_family_classification {I J U : Set ℝ} {δ κ : ℂ} {a : ℝ} {F : ℝ → ℝ}
    {w : ℝ × ℝ → ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hIne : I.Nonempty)
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hJne : J.Nonempty) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hδ : IsUnitImag δ) (hκ : IsUnitImag κ)
    (hw4 : ContDiffOn ℝ 4 w (I ×ˢ J)) (hF2 : ContDiffOn ℝ 2 F U)
    (hwU : MapsTo w (I ×ˢ J) U) (hsol : IsGenSinhGordonSol (I ×ˢ J) δ κ a w)
    (hcomp : IsFuncSepCompatible (I ×ˢ J) F w) (hnondeg : a ≠ 0)
    (hjet : ∀ u ∈ U, ∃ p₁ ∈ I ×ˢ J, ∃ p₂ ∈ I ×ˢ J, w p₁ = u ∧ w p₂ = u ∧
      partialFst w p₁ * partialSnd w p₁ ≠ 0 ∧ partialFst w p₂ * partialSnd w p₂ ≠ 0 ∧
      partialFst w p₁ ^ 2 - unitImagSign δ * partialSnd w p₁ ^ 2 ≠
        partialFst w p₂ ^ 2 - unitImagSign δ * partialSnd w p₂ ^ 2)
    (hdom₁ : (∀ u ∈ U, Complex.ofReal (F u) = κ * Complex.tanh (κ * (u : ℂ))) →
      κ ≠ 1 → MapsTo w (I ×ˢ J) (Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hdom₂ : (∀ u ∈ U, Complex.ofReal (F u) = κ * Complex.coth (κ * (u : ℂ))) →
      (κ = 1 ∧ MapsTo w (I ×ˢ J) (Ioi 0)) ∨ (κ ≠ 1 ∧ MapsTo w (I ×ˢ J) (Ioo 0 Real.pi))) :
    (∃ A B : ℝ → ℝ, ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
      ∀ p ∈ I ×ˢ J,
        Complex.sinh (κ * (w p : ℂ)) = Complex.tan (κ * Complex.ofReal (A p.1 + B p.2))) ∨
    (∃ A B : ℝ → ℝ, ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
      ∀ p ∈ I ×ˢ J,
        Complex.tanh (κ * ((w p / 2 : ℝ) : ℂ)) =
          κ * Complex.exp (-2 * Complex.ofReal (A p.1 + B p.2))) := by
  rcases funcSep_profile_classification_complex (hI.prod hJ) hU hUc hδ hκ hw4 hF2 hwU hsol
      hcomp hnondeg hjet with hF | hF
  · refine Or.inl (exists_sinh_eq_tan_of_compatible hI hIc hIne hJ hJc hJne hκ
      (hw4.of_le (by norm_num)) (hdom₁ hF) ?_)
    exact isFuncSepCompatible_congr_on (fun p hp ↦
      (Complex.ofReal_re _).symm.trans (congrArg Complex.re (hF (w p) (hwU hp)))) hcomp
  · refine Or.inr (exists_tanh_half_eq_exp_of_compatible hI hIc hIne hJ hJc hJne hκ
      (hw4.of_le (by norm_num)) (hdom₂ hF) ?_)
    exact isFuncSepCompatible_congr_on (fun p hp ↦
      (Complex.ofReal_re _).symm.trans (congrArg Complex.re (hF (w p) (hwU hp)))) hcomp

end Papers.arxiv_2310_06503
