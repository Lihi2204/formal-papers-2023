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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_06503.FunctionalSeparation
public import Papers.arxiv_2310_06503.SeparatedExamples
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Functional Separation Witnesses and Sharpness Counterexamples

Concrete 2D non-degenerate PDE solution witnesses, non-vacuity joint-hypothesis instantiation,
and essentiality counterexamples for Section 3 of Polychrou (`arXiv:2310.06503v4`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_06503.firstFamily_genSinhGordonSol_witness`: global smooth non-degenerate
  witness `w(x, y) = arctan(sinh(x + √5 y))` for the first functional-separation family.
* `Papers.arxiv_2310_06503.secondFamily_genSinhGordonSol_witness`: open-half-plane non-degenerate
  witness `w(x, y) = 2 artanh(exp(-2 (√2 x + y)))` for the second functional-separation family.
* `Papers.arxiv_2310_06503.const_zero_genSinhGordonSol_compatible_arbitrary`: sharpness witness
  showing `w_x w_y ≠ 0` is essential in Proposition `\label{F(w)}`.
* `Papers.arxiv_2310_06503.freeWave_genSinhGordonSol_compatible_zero`: sharpness witness showing
  `a ≠ 0` is essential in Proposition `\label{F(w)}`.
* `Papers.arxiv_2310_06503.funcSep_profile_classification_nonvacuity`: unconditional
  joint-hypothesis witness instantiating all hypotheses of
  `funcSep_profile_classification_complex` and `funcSep_profile_classification` simultaneously.
* `Papers.arxiv_2310_06503.funcSep_profile_classification_hjet_counterexample`: counterexample
  showing the level-set jet-variation hypothesis `hjet` is essential in
  `funcSep_profile_classification` even when all other hypotheses and `IsFuncSepAdditive` hold.

## Source correspondence

* `Functionally_separation.tex` (`arXiv:2310.06503v4`,
  lines 146–174, 430–561):
  * Proposition `\label{F(w)}` (lines 146–160, 452–543):
    `const_zero_genSinhGordonSol_compatible_arbitrary`,
    `freeWave_genSinhGordonSol_compatible_zero`,
    `funcSep_profile_classification_nonvacuity`,
    `funcSep_profile_classification_hjet_counterexample`.
  * Theorem `\label{Family of solutions}` (lines 161–174, 545–561):
    `firstFamily_genSinhGordonSol_witness`, `secondFamily_genSinhGordonSol_witness`.
-/

public section

namespace Papers.arxiv_2310_06503

open Filter PlanarPDE Set
open scoped ContDiff Topology

/-! ### 1. Internal Calculus and Inverse-Function Helpers -/

private lemma partialFst_partialFst_eq (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (partialFst w) p = iteratedPartialFst 2 w p := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedPartialFst_succ', iteratedPartialFst_one]

private lemma partialSnd_partialSnd_eq (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialSnd (partialSnd w) p = iteratedPartialSnd 2 w p := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedPartialSnd_succ', iteratedPartialSnd_one]

private lemma contDiffOn_artanh_Ioo : ContDiffOn ℝ 2 Real.artanh (Ioo (-1 : ℝ) 1) :=
  (contDiffOn_const.mul (((contDiffOn_const.add contDiffOn_id).div
    (contDiffOn_const.sub contDiffOn_id)
    (fun x hx ↦ (by linarith [hx.2] : (0 : ℝ) < 1 - x).ne')).log
    (fun x hx ↦ div_ne_zero (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne'
      (by linarith [hx.2] : (0 : ℝ) < 1 - x).ne'))).congr
    fun _ hx ↦ Real.artanh_eq_half_log (Ioo_subset_Icc_self hx)

private lemma hasDerivAt_arctan_sinh (s : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan (Real.sinh t)) (1 / Real.cosh s) s := by
  have hch : 1 + Real.sinh s ^ 2 = Real.cosh s ^ 2 := by
    linear_combination -Real.cosh_sq_sub_sinh_sq s
  exact ((Real.hasDerivAt_arctan (Real.sinh s)).comp s (Real.hasDerivAt_sinh s)).congr_deriv
    (by rw [hch]; field_simp [(Real.cosh_pos s).ne'])

private lemma hasDerivAt_inv_cosh (s : ℝ) :
    HasDerivAt (fun t ↦ 1 / Real.cosh t) (-Real.sinh s / Real.cosh s ^ 2) s := by
  have hd : HasDerivAt (fun t ↦ (Real.cosh t)⁻¹) (-Real.sinh s / Real.cosh s ^ 2) s :=
    (Real.hasDerivAt_cosh s).inv (Real.cosh_pos s).ne'
  simpa only [one_div] using hd

private def linPhase (a b : ℝ) (p : ℝ × ℝ) : ℝ := a * p.1 + b * p.2
private lemma contDiff_linPhase (a b : ℝ) : ContDiff ℝ ∞ (linPhase a b) :=
  (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
private lemma hasDerivAt_linPhase_fst (a b y x : ℝ) :
    HasDerivAt (fun t ↦ linPhase a b (t, y)) a x := by
  simpa [linPhase] using ((hasDerivAt_id x).const_mul a).add_const (b * y)
private lemma hasDerivAt_linPhase_snd (a b x y : ℝ) :
    HasDerivAt (fun t ↦ linPhase a b (x, t)) b y := by
  simpa [linPhase] using ((hasDerivAt_id y).const_mul b).const_add (a * x)

/-! ### 2. Concrete Solution Witnesses and Sharpness Counterexamples -/

/-- Non-degenerate 2D witness for the first functional-separation family (`δ = 1, κ = i, a = 1`):
`w(x, y) = arctan(sinh(x + √5 y))` solves the hyperbolic sine-Gordon equation
`w_xx - w_yy = 2 sin(2 w)` everywhere on `ℝ × ℝ`, satisfies `w_xy = -tan(w) w_x w_y`, and has
nowhere-vanishing gradient `w_x w_y ≠ 0`. -/
theorem firstFamily_genSinhGordonSol_witness :
    let w : ℝ × ℝ → ℝ := fun p ↦ Real.arctan (Real.sinh (p.1 + Real.sqrt 5 * p.2))
    IsGenSinhGordonSol univ 1 Complex.I 1 w ∧
      IsFuncSepCompatible univ (fun u ↦ -Real.tan u) w ∧
      ∀ p : ℝ × ℝ, partialFst w p * partialSnd w p ≠ 0 := by
  intro w
  let z := linPhase 1 (Real.sqrt 5)
  have hw_z : w = fun p ↦ Real.arctan (Real.sinh (z p)) := by ext p; simp [w, z, linPhase]
  have hw_cd : ContDiffOn ℝ 2 w univ := by
    rw [hw_z]
    exact (Real.contDiff_arctan.comp
      (Real.contDiff_sinh.comp (contDiff_linPhase 1 (Real.sqrt 5)))).contDiffOn.of_le (by norm_num)
  have hwx : ∀ p : ℝ × ℝ, partialFst w p = 1 / Real.cosh (z p) := fun p ↦ by
    have hd := (hasDerivAt_arctan_sinh (z p)).comp p.1
      (hasDerivAt_linPhase_fst 1 (Real.sqrt 5) p.2 p.1)
    dsimp only [Function.comp_def] at hd; rw [partialFst_def, hw_z, hd.deriv, mul_one]
  have hwy : ∀ p : ℝ × ℝ, partialSnd w p = Real.sqrt 5 / Real.cosh (z p) := fun p ↦ by
    have hd := (hasDerivAt_arctan_sinh (z p)).comp p.2
      (hasDerivAt_linPhase_snd 1 (Real.sqrt 5) p.1 p.2)
    dsimp only [Function.comp_def] at hd; rw [partialSnd_def, hw_z, hd.deriv]; ring
  have hwxx : ∀ p : ℝ × ℝ, iteratedPartialFst 2 w p = -Real.sinh (z p) / Real.cosh (z p) ^ 2 :=
    fun p ↦ by
      have hd := (hasDerivAt_inv_cosh (z p)).comp p.1
        (hasDerivAt_linPhase_fst 1 (Real.sqrt 5) p.2 p.1)
      dsimp only [Function.comp_def] at hd
      rw [← partialFst_partialFst_eq, partialFst_def,
        show partialFst w = fun q ↦ 1 / Real.cosh (z q) from funext hwx, hd.deriv, mul_one]
  have hwyy : ∀ p : ℝ × ℝ, iteratedPartialSnd 2 w p =
      -5 * Real.sinh (z p) / Real.cosh (z p) ^ 2 := fun p ↦ by
    have hd := ((hasDerivAt_inv_cosh (z p)).const_mul (Real.sqrt 5)).comp p.2
      (hasDerivAt_linPhase_snd 1 (Real.sqrt 5) p.1 p.2)
    dsimp only [Function.comp_def] at hd
    rw [← partialSnd_partialSnd_eq, partialSnd_def,
      show partialSnd w = fun q ↦ Real.sqrt 5 * (1 / Real.cosh (z q)) from
        funext fun q ↦ by rw [hwy q]; ring, hd.deriv]
    linear_combination (-Real.sinh (z p) / Real.cosh (z p) ^ 2) *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hwxy : ∀ p : ℝ × ℝ, mixedPartial 1 1 w p =
      -Real.sqrt 5 * Real.sinh (z p) / Real.cosh (z p) ^ 2 := fun p ↦ by
    have hd := ((hasDerivAt_inv_cosh (z p)).const_mul (Real.sqrt 5)).comp p.1
      (hasDerivAt_linPhase_fst 1 (Real.sqrt 5) p.2 p.1)
    dsimp only [Function.comp_def] at hd
    rw [mixedPartial_one_one, partialFst_def,
      show partialSnd w = fun q ↦ Real.sqrt 5 * (1 / Real.cosh (z q)) from
        funext fun q ↦ by rw [hwy q]; ring, hd.deriv]; ring
  have hsin2w : ∀ p : ℝ × ℝ, Real.sin (2 * w p) = 2 * Real.sinh (z p) / Real.cosh (z p) ^ 2 := by
    intro p
    have hch : 1 + Real.sinh (z p) ^ 2 = Real.cosh (z p) ^ 2 := by
      linear_combination -Real.cosh_sq_sub_sinh_sq (z p)
    rw [hw_z, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    change 2 * (Real.sinh (z p) / Real.sqrt (1 + Real.sinh (z p) ^ 2)) *
        (1 / Real.sqrt (1 + Real.sinh (z p) ^ 2)) = 2 * Real.sinh (z p) / Real.cosh (z p) ^ 2
    rw [hch, Real.sqrt_sq (Real.cosh_pos _).le]; field_simp [(Real.cosh_pos (z p)).ne']
  refine ⟨?_, ?_, fun p ↦ ?_⟩
  · rw [isGenSinhGordonSol_one_I_iff]
    exact ⟨hw_cd, fun p _ ↦ by
      rw [hwxx, hwyy, hsin2w]; field_simp [(Real.cosh_pos (z p)).ne']; ring⟩
  · rw [isFuncSepCompatible_iff]
    exact ⟨hw_cd, fun p _ ↦ by
      rw [hwxy, show Real.tan (w p) = Real.sinh (z p) from by rw [hw_z]; exact Real.tan_arctan _,
        hwx, hwy]
      field_simp [(Real.cosh_pos (z p)).ne']⟩
  · rw [hwx, hwy]
    exact mul_ne_zero (one_div_ne_zero (Real.cosh_pos _).ne')
      (div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.cosh_pos _).ne')

/-- Non-degenerate 2D witness for the second functional-separation family (`δ = 1, κ = 1, a = 1`):
`w(x, y) = 2 artanh(exp(-2 (√2 x + y)))` solves the hyperbolic sinh-Gordon equation
`w_xx - w_yy = 2 sinh(2 w)` on `{p | 0 < √2 p.1 + p.2}`, satisfies `w_xy = coth(w) w_x w_y`,
and has nowhere-vanishing gradient `w_x w_y ≠ 0`. -/
theorem secondFamily_genSinhGordonSol_witness :
    let Ω : Set (ℝ × ℝ) := {p | 0 < Real.sqrt 2 * p.1 + p.2}
    let w : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.artanh (Real.exp (-2 * (Real.sqrt 2 * p.1 + p.2)))
    IsOpen Ω ∧ Ω.Nonempty ∧ IsGenSinhGordonSol Ω 1 1 1 w ∧
      IsFuncSepCompatible Ω Real.coth w ∧ ∀ p ∈ Ω, partialFst w p * partialSnd w p ≠ 0 := by
  intro Ω w
  let z := linPhase (Real.sqrt 2) 1
  have hΩ_eq : Ω = {p | 0 < z p} := by ext p; simp [Ω, z, linPhase]
  have hΩ : IsOpen Ω := isOpen_lt continuous_const
    ((continuous_const.mul continuous_fst).add continuous_snd)
  have hmem_of_pos : ∀ {s : ℝ}, 0 < s → Real.exp (-2 * s) ∈ Ioo (-1 : ℝ) 1 := fun {s} hs ↦
    ⟨by linarith [Real.exp_pos (-2 * s)], Real.exp_lt_one_iff.mpr (by linarith)⟩
  have ht_mem : ∀ p ∈ Ω, Real.exp (-2 * z p) ∈ Ioo (-1 : ℝ) 1 := fun p hp ↦
    hmem_of_pos (by rwa [hΩ_eq] at hp)
  have hden_ne : ∀ p ∈ Ω, 1 - Real.exp (-2 * z p) ^ 2 ≠ 0 := fun p hp ↦ by
    have ht := ht_mem p hp; nlinarith [ht.1, ht.2]
  have hd_e : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (Real.exp (-2 * s) * (-2)) s :=
    fun s ↦ (Real.hasDerivAt_exp (-2 * s)).comp s
      (((hasDerivAt_id s).const_mul (-2 : ℝ)).congr_deriv (mul_one (-2 : ℝ)))
  have hd_w_z : ∀ s : ℝ, 0 < s → HasDerivAt (fun r ↦ 2 * Real.artanh (Real.exp (-2 * r)))
      (-4 * Real.exp (-2 * s) / (1 - Real.exp (-2 * s) ^ 2)) s := fun s hs ↦ by
    have hmem := hmem_of_pos hs
    have hden0 : 1 - Real.exp (-2 * s) ^ 2 ≠ 0 := by nlinarith [hmem.1, hmem.2]
    have ha : HasDerivAt (Real.artanh ∘ fun r ↦ Real.exp (-2 * r))
        ((1 - Real.exp (-2 * s) ^ 2)⁻¹ * (Real.exp (-2 * s) * (-2))) s :=
      (Real.hasDerivAt_artanh hmem).comp s (hd_e s)
    exact (ha.const_mul 2).congr_deriv (by field_simp [hden0]; ring)
  have hd2_w_z : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun r ↦ -4 * Real.exp (-2 * r) / (1 - Real.exp (-2 * r) ^ 2))
        (8 * Real.exp (-2 * s) * (1 + Real.exp (-2 * s) ^ 2) /
          (1 - Real.exp (-2 * s) ^ 2) ^ 2) s := fun s hs ↦ by
    have hmem := hmem_of_pos hs
    have hden0 : 1 - Real.exp (-2 * s) ^ 2 ≠ 0 := by nlinarith [hmem.1, hmem.2]
    exact (((hd_e s).const_mul (-4)).div
      ((hasDerivAt_const s (1 : ℝ)).sub ((hd_e s).pow 2)) hden0).congr_deriv
      (by dsimp only [Pi.sub_apply, Pi.pow_apply]; field_simp [hden0]; ring)
  have hw_z : w = fun p ↦ 2 * Real.artanh (Real.exp (-2 * z p)) := by ext p; simp [w, z, linPhase]
  have hw_cd : ContDiffOn ℝ 2 w Ω := by
    rw [hw_z]
    exact contDiffOn_const.mul (contDiffOn_artanh_Ioo.comp ((Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_linPhase (Real.sqrt 2) 1))).contDiffOn.of_le (by norm_num))
      ht_mem)
  have hnhds_fst : ∀ p ∈ Ω, {x : ℝ | (x, p.2) ∈ Ω} ∈ 𝓝 p.1 := fun p hp ↦
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hnhds_snd : ∀ p ∈ Ω, {y : ℝ | (p.1, y) ∈ Ω} ∈ 𝓝 p.2 := fun p hp ↦
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hwx : ∀ p ∈ Ω, partialFst w p =
      -4 * Real.sqrt 2 * Real.exp (-2 * z p) / (1 - Real.exp (-2 * z p) ^ 2) := fun p hp ↦ by
    have hd := (hd_w_z (z p) (by rwa [hΩ_eq] at hp)).comp p.1
      (hasDerivAt_linPhase_fst (Real.sqrt 2) 1 p.2 p.1)
    dsimp only [Function.comp_def] at hd; rw [partialFst_def, hw_z]; dsimp only; rw [hd.deriv]; ring
  have hwy : ∀ p ∈ Ω, partialSnd w p =
      -4 * Real.exp (-2 * z p) / (1 - Real.exp (-2 * z p) ^ 2) := fun p hp ↦ by
    have hd := (hd_w_z (z p) (by rwa [hΩ_eq] at hp)).comp p.2
      (hasDerivAt_linPhase_snd (Real.sqrt 2) 1 p.1 p.2)
    dsimp only [Function.comp_def] at hd
    rw [partialSnd_def, hw_z]; dsimp only; rw [hd.deriv, mul_one]
  have hwxx : ∀ p ∈ Ω, iteratedPartialFst 2 w p =
      16 * Real.exp (-2 * z p) * (1 + Real.exp (-2 * z p) ^ 2) /
        (1 - Real.exp (-2 * z p) ^ 2) ^ 2 := fun p hp ↦ by
    have hd := ((hd2_w_z (z p) (by rwa [hΩ_eq] at hp)).comp p.1
      (hasDerivAt_linPhase_fst (Real.sqrt 2) 1 p.2 p.1)).const_mul (Real.sqrt 2)
    dsimp only [Function.comp_def] at hd
    have hev : (fun x ↦ partialFst w (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦
        Real.sqrt 2 * (-4 * Real.exp (-2 * z (x, p.2)) / (1 - Real.exp (-2 * z (x, p.2)) ^ 2)) := by
      filter_upwards [hnhds_fst p hp] with x hx; rw [hwx (x, p.2) hx]; ring
    rw [← partialFst_partialFst_eq, partialFst_def, hev.deriv_eq, hd.deriv]
    linear_combination (8 * Real.exp (-2 * z p) * (1 + Real.exp (-2 * z p) ^ 2) /
      (1 - Real.exp (-2 * z p) ^ 2) ^ 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hwyy : ∀ p ∈ Ω, iteratedPartialSnd 2 w p =
      8 * Real.exp (-2 * z p) * (1 + Real.exp (-2 * z p) ^ 2) /
        (1 - Real.exp (-2 * z p) ^ 2) ^ 2 := fun p hp ↦ by
    have hd := (hd2_w_z (z p) (by rwa [hΩ_eq] at hp)).comp p.2
      (hasDerivAt_linPhase_snd (Real.sqrt 2) 1 p.1 p.2)
    dsimp only [Function.comp_def] at hd
    have hev : (fun y ↦ partialSnd w (p.1, y)) =ᶠ[𝓝 p.2] fun y ↦
        -4 * Real.exp (-2 * z (p.1, y)) / (1 - Real.exp (-2 * z (p.1, y)) ^ 2) := by
      filter_upwards [hnhds_snd p hp] with y hy using hwy (p.1, y) hy
    rw [← partialSnd_partialSnd_eq, partialSnd_def, hev.deriv_eq, hd.deriv, mul_one]
  have hwxy : ∀ p ∈ Ω, mixedPartial 1 1 w p =
      8 * Real.sqrt 2 * Real.exp (-2 * z p) * (1 + Real.exp (-2 * z p) ^ 2) /
        (1 - Real.exp (-2 * z p) ^ 2) ^ 2 := fun p hp ↦ by
    have hd := (hd2_w_z (z p) (by rwa [hΩ_eq] at hp)).comp p.1
      (hasDerivAt_linPhase_fst (Real.sqrt 2) 1 p.2 p.1)
    dsimp only [Function.comp_def] at hd
    have hev : (fun x ↦ partialSnd w (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦
        -4 * Real.exp (-2 * z (x, p.2)) / (1 - Real.exp (-2 * z (x, p.2)) ^ 2) := by
      filter_upwards [hnhds_fst p hp] with x hx using hwy (x, p.2) hx
    rw [mixedPartial_one_one, partialFst_def, hev.deriv_eq, hd.deriv]; ring
  have hsh_half : ∀ p ∈ Ω, Real.sinh (w p / 2) = Real.exp (-2 * z p) * Real.cosh (w p / 2) := by
    intro p hp
    have hth : Real.tanh (w p / 2) = Real.exp (-2 * z p) := by
      rw [hw_z, mul_div_cancel_left₀ _ (by norm_num), Real.tanh_artanh (ht_mem p hp)]
    rwa [Real.tanh_eq_sinh_div_cosh, div_eq_iff (Real.cosh_pos _).ne'] at hth
  have hcosh_sq : ∀ p ∈ Ω,
      Real.cosh (w p / 2) ^ 2 = (1 - Real.exp (-2 * z p) ^ 2)⁻¹ := fun p hp ↦ by
    have h1 := Real.one_sub_tanh_sq (w p / 2)
    rw [hw_z, mul_div_cancel_left₀ _ (by norm_num)] at h1 ⊢
    rw [Real.tanh_artanh (ht_mem p hp), one_div] at h1; rw [h1, inv_inv]
  have hsinh_w : ∀ p ∈ Ω, Real.sinh (w p) =
      2 * Real.exp (-2 * z p) / (1 - Real.exp (-2 * z p) ^ 2) := fun p hp ↦ by
    rw [show w p = 2 * (w p / 2) by ring, Real.sinh_two_mul, hsh_half p hp,
      show 2 * (Real.exp (-2 * z p) * Real.cosh (w p / 2)) * Real.cosh (w p / 2) =
        2 * Real.exp (-2 * z p) * Real.cosh (w p / 2) ^ 2 by ring, hcosh_sq p hp, div_eq_mul_inv]
  have hcosh_w : ∀ p ∈ Ω, Real.cosh (w p) =
      (1 + Real.exp (-2 * z p) ^ 2) / (1 - Real.exp (-2 * z p) ^ 2) := fun p hp ↦ by
    rw [show w p = 2 * (w p / 2) by ring, Real.cosh_two_mul, hsh_half p hp,
      show Real.cosh (w p / 2) ^ 2 + (Real.exp (-2 * z p) * Real.cosh (w p / 2)) ^ 2 =
        (1 + Real.exp (-2 * z p) ^ 2) * Real.cosh (w p / 2) ^ 2 by ring,
      hcosh_sq p hp, div_eq_mul_inv]
  refine ⟨hΩ, ⟨(0, 1), by simp [Ω]⟩, ?_, ?_, ?_⟩
  · rw [isGenSinhGordonSol_one_one_iff]
    exact ⟨hw_cd, fun p hp ↦ by
      rw [hwxx p hp, hwyy p hp, Real.sinh_two_mul, hsinh_w p hp, hcosh_w p hp]
      field_simp [hden_ne p hp]; ring⟩
  · rw [isFuncSepCompatible_iff]
    exact ⟨hw_cd, fun p hp ↦ by
      rw [hwxy p hp, Real.coth_def, hcosh_w p hp, hsinh_w p hp, hwx p hp, hwy p hp]
      field_simp [hden_ne p hp, (Real.exp_pos (-2 * z p)).ne']; ring⟩
  · intro p hp; rw [hwx p hp, hwy p hp]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hexp_ne : Real.exp (-2 * z p) ≠ 0 := (Real.exp_pos _).ne'
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2) hexp_ne)
      (hden_ne p hp)) (div_ne_zero (mul_ne_zero (by norm_num) hexp_ne) (hden_ne p hp))

/-- Sharpness witness for Proposition `\label{F(w)}` (`w_x w_y ≠ 0` is essential): the constant zero
function solves `IsGenSinhGordonSol univ 1 1 1 (fun _ ↦ 0)` (with `a = 1 ≠ 0`) and is compatible
with `w_xy = F(w) w_x w_y` for every function `F` (e.g. `F = fun _ ↦ 42`), which cannot equal
`Real.tanh` or `Real.coth` on `univ` (witnessed away from `0` at `u = 1`). -/
theorem const_zero_genSinhGordonSol_compatible_arbitrary :
    IsGenSinhGordonSol univ 1 1 1 (fun _ ↦ 0) ∧
      IsFuncSepCompatible univ (fun _ ↦ 42) (fun _ ↦ 0) ∧
      (42 : ℝ) ≠ Real.tanh 1 ∧ (42 : ℝ) ≠ Real.coth 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isGenSinhGordonSol_one_one_iff]; exact ⟨contDiffOn_const, fun p _ ↦ by simp⟩
  · rw [isFuncSepCompatible_iff]; exact ⟨contDiffOn_const, fun p _ ↦ by simp [mixedPartial_const]⟩
  · intro h
    have hch : Real.cosh 1 ^ 2 - Real.sinh 1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 1
    have hsh : Real.sinh 1 = 42 * Real.cosh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, eq_div_iff (Real.cosh_pos 1).ne'] at h
      exact h.symm
    rw [hsh] at hch
    nlinarith [sq_pos_of_pos (Real.cosh_pos 1)]
  · have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hsh1 : (3 / 4 : ℝ) ≤ Real.sinh 1 := by rw [Real.sinh_eq]; linarith
    have hch1 : Real.cosh 1 ≤ 2 * Real.sinh 1 := by
      rw [Real.cosh_eq, Real.sinh_eq]; linarith
    intro h
    rw [Real.coth_def, eq_div_iff (by linarith : Real.sinh 1 ≠ 0)] at h
    linarith

/-- Sharpness witness for Proposition `\label{F(w)}` (`a ≠ 0` is essential): when
`δ = 1, κ = 1, a = 0`, the linear wave `w(x, y) = x + y` solves `IsGenSinhGordonSol univ 1 1 0 w`,
has `w_x w_y = 1 ≠ 0` everywhere, and is compatible with `F = 0`, whereas `0 ≠ Real.tanh 1` and
`0 ≠ Real.coth 1`. -/
theorem freeWave_genSinhGordonSol_compatible_zero :
    let w : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    IsGenSinhGordonSol univ 1 1 0 w ∧
      IsFuncSepCompatible univ (fun _ ↦ 0) w ∧
      (∀ p : ℝ × ℝ, partialFst w p * partialSnd w p ≠ 0) ∧
      (0 : ℝ) ≠ Real.tanh (w (1, 0)) ∧ (0 : ℝ) ≠ Real.coth (w (1, 0)) := by
  intro w
  have hw_cd : ContDiffOn ℝ 2 w univ := (contDiff_fst.add contDiff_snd).contDiffOn
  have hwx : ∀ p : ℝ × ℝ, partialFst w p = 1 := fun p ↦ ((hasDerivAt_id p.1).add_const p.2).deriv
  have hwy : ∀ p : ℝ × ℝ, partialSnd w p = 1 := fun p ↦ ((hasDerivAt_id p.2).const_add p.1).deriv
  refine ⟨?_, ?_, fun p ↦ by rw [hwx, hwy]; norm_num, ?_, ?_⟩
  · rw [isGenSinhGordonSol_one_one_iff]
    exact ⟨hw_cd, fun p _ ↦ by
      rw [← partialFst_partialFst_eq, ← partialSnd_partialSnd_eq,
        show partialFst w = fun _ ↦ 1 from funext hwx,
        show partialSnd w = fun _ ↦ 1 from funext hwy, partialFst_const, partialSnd_const]; ring⟩
  · rw [isFuncSepCompatible_iff]
    exact ⟨hw_cd, fun p _ ↦ by
      rw [mixedPartial_one_one, show partialSnd w = fun _ ↦ 1 from funext hwy, partialFst_const]
      ring⟩
  · dsimp [w]; rw [add_zero, Real.tanh_eq_sinh_div_cosh]
    exact (div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)).ne'.symm
  · dsimp [w]; rw [add_zero]; exact (Real.coth_pos_of_pos zero_lt_one).ne'.symm

/-! ### 3. Joint-Hypothesis Non-Vacuity and Jet-Variation Essentiality -/

private noncomputable def example1HypSinDenom (p : ℝ × ℝ) : ℝ :=
  5 * Real.cosh p.2 ^ 2 + Real.sinh (Real.sqrt 5 * p.1) ^ 2

private lemma example1HypSinDenom_pos (p : ℝ × ℝ) : 0 < example1HypSinDenom p := by
  dsimp only [example1HypSinDenom]
  positivity

private lemma example1HypSinSol_partialFst (p : ℝ × ℝ) :
    partialFst example1HypSinSol p =
      10 * Real.cosh (Real.sqrt 5 * p.1) * Real.cosh p.2 / example1HypSinDenom p := by
  have hk0 : Real.sqrt 5 ≠ 0 := by positivity
  have hk2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let q : ℝ → ℝ := fun x ↦ Real.sinh (Real.sqrt 5 * x) / (Real.sqrt 5 * Real.cosh p.2)
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.sqrt 5 * x) (Real.sqrt 5) p.1 :=
    ((hasDerivAt_id p.1).const_mul (Real.sqrt 5)).congr_deriv (mul_one _)
  have h1 : HasDerivAt (fun x ↦ Real.sinh (Real.sqrt 5 * x))
      (Real.cosh (Real.sqrt 5 * p.1) * Real.sqrt 5) p.1 :=
    (Real.hasDerivAt_sinh (Real.sqrt 5 * p.1)).comp p.1 hlin
  have hq : HasDerivAt q (Real.cosh (Real.sqrt 5 * p.1) / Real.cosh p.2) p.1 :=
    (h1.div_const (Real.sqrt 5 * Real.cosh p.2)).congr_deriv
      (by field_simp [hk0, (Real.cosh_pos p.2).ne'])
  have ha := hq.arctan.const_mul 2
  rw [partialFst_def,
    show (fun x ↦ example1HypSinSol (x, p.2)) = fun x ↦ 2 * Real.arctan (q x) from
      funext fun x ↦ example1HypSinSol_apply (x, p.2),
    ha.deriv]
  dsimp only [q, example1HypSinDenom]
  have hden0 : 5 * Real.cosh p.2 ^ 2 + Real.sinh (Real.sqrt 5 * p.1) ^ 2 ≠ 0 :=
    (example1HypSinDenom_pos p).ne'
  field_simp [hk0, (Real.cosh_pos p.2).ne', hden0]
  ring_nf
  simp only [hk2]
  ring

private lemma example1HypSinSol_partialSnd (p : ℝ × ℝ) :
    partialSnd example1HypSinSol p =
      -2 * Real.sqrt 5 * Real.sinh (Real.sqrt 5 * p.1) * Real.sinh p.2 /
        example1HypSinDenom p := by
  have hk0 : Real.sqrt 5 ≠ 0 := by positivity
  have hk2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let q : ℝ → ℝ := fun y ↦ Real.sinh (Real.sqrt 5 * p.1) / (Real.sqrt 5 * Real.cosh y)
  have h1 : HasDerivAt (fun y ↦ Real.sqrt 5 * Real.cosh y) (Real.sqrt 5 * Real.sinh p.2) p.2 :=
    (Real.hasDerivAt_cosh p.2).const_mul (Real.sqrt 5)
  have hq : HasDerivAt q
      (-Real.sinh (Real.sqrt 5 * p.1) * Real.sinh p.2 / (Real.sqrt 5 * Real.cosh p.2 ^ 2)) p.2 := by
    convert (hasDerivAt_const p.2 (Real.sinh (Real.sqrt 5 * p.1))).div h1
      (mul_ne_zero hk0 (Real.cosh_pos p.2).ne') using 1
    field_simp [hk0, (Real.cosh_pos p.2).ne']; ring
  have ha := hq.arctan.const_mul 2
  rw [partialSnd_def,
    show (fun y ↦ example1HypSinSol (p.1, y)) = fun y ↦ 2 * Real.arctan (q y) from
      funext fun y ↦ example1HypSinSol_apply (p.1, y),
    ha.deriv]
  dsimp only [q, example1HypSinDenom]
  have hden0 : 5 * Real.cosh p.2 ^ 2 + Real.sinh (Real.sqrt 5 * p.1) ^ 2 ≠ 0 :=
    (example1HypSinDenom_pos p).ne'
  field_simp [hk0, (Real.cosh_pos p.2).ne', hden0]
  ring_nf
  simp only [hk2]
  ring

private lemma example1HypSinSol_mixedPartial (p : ℝ × ℝ) :
    mixedPartial 1 1 example1HypSinSol p =
      -10 * Real.cosh (Real.sqrt 5 * p.1) * Real.sinh p.2 *
        (5 * Real.cosh p.2 ^ 2 - Real.sinh (Real.sqrt 5 * p.1) ^ 2) /
        example1HypSinDenom p ^ 2 := by
  have hk2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [mixedPartial_one_one, partialFst_def,
    show partialSnd example1HypSinSol = fun r ↦
        -2 * Real.sqrt 5 * Real.sinh r.2 *
          (Real.sinh (Real.sqrt 5 * r.1) / example1HypSinDenom r) from
      funext fun r ↦ by rw [example1HypSinSol_partialSnd r]; ring]
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.sqrt 5 * x) (Real.sqrt 5) p.1 :=
    ((hasDerivAt_id p.1).const_mul (Real.sqrt 5)).congr_deriv (mul_one _)
  have hs : HasDerivAt (fun x ↦ Real.sinh (Real.sqrt 5 * x))
      (Real.sqrt 5 * Real.cosh (Real.sqrt 5 * p.1)) p.1 :=
    ((Real.hasDerivAt_sinh (Real.sqrt 5 * p.1)).comp p.1 hlin).congr_deriv (mul_comm _ _)
  have hd : HasDerivAt (fun x ↦ 5 * Real.cosh p.2 ^ 2 + Real.sinh (Real.sqrt 5 * x) ^ 2)
      (2 * Real.sinh (Real.sqrt 5 * p.1) * (Real.sqrt 5 * Real.cosh (Real.sqrt 5 * p.1))) p.1 := by
    convert (hasDerivAt_const p.1 (5 * Real.cosh p.2 ^ 2)).add (hs.pow 2) using 1; ring
  have hq : HasDerivAt
      (fun x ↦ Real.sinh (Real.sqrt 5 * x) /
        (5 * Real.cosh p.2 ^ 2 + Real.sinh (Real.sqrt 5 * x) ^ 2))
      ((Real.sqrt 5 * Real.cosh (Real.sqrt 5 * p.1) *
          (5 * Real.cosh p.2 ^ 2 + Real.sinh (Real.sqrt 5 * p.1) ^ 2) -
        Real.sinh (Real.sqrt 5 * p.1) *
          (2 * Real.sinh (Real.sqrt 5 * p.1) * (Real.sqrt 5 * Real.cosh (Real.sqrt 5 * p.1)))) /
        (5 * Real.cosh p.2 ^ 2 + Real.sinh (Real.sqrt 5 * p.1) ^ 2) ^ 2) p.1 :=
    hs.div hd (example1HypSinDenom_pos p).ne'
  have hfull := hq.const_mul (-2 * Real.sqrt 5 * Real.sinh p.2)
  have hfn : (fun x ↦ -2 * Real.sqrt 5 * Real.sinh p.2 *
      (Real.sinh (Real.sqrt 5 * x) / example1HypSinDenom (x, p.2))) =
      fun x ↦ -2 * Real.sqrt 5 * Real.sinh p.2 *
        (Real.sinh (Real.sqrt 5 * x) /
          (5 * Real.cosh p.2 ^ 2 + Real.sinh (Real.sqrt 5 * x) ^ 2)) := rfl
  rw [hfn, hfull.deriv]
  dsimp only [example1HypSinDenom]
  have hden0 : 5 * Real.cosh p.2 ^ 2 + Real.sinh (Real.sqrt 5 * p.1) ^ 2 ≠ 0 :=
    (example1HypSinDenom_pos p).ne'
  field_simp [hden0]
  ring_nf
  simp only [hk2]
  ring

private lemma example1HypSinSol_compatible_at {p : ℝ × ℝ}
    (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :
    mixedPartial 1 1 example1HypSinSol p =
      Real.cot (example1HypSinSol p) * partialFst example1HypSinSol p *
        partialSnd example1HypSinSol p := by
  have hk0 : Real.sqrt 5 ≠ 0 := by positivity
  have hk2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hx0 : 0 < p.1 := hp.1
  have hsh_pos : 0 < Real.sinh (Real.sqrt 5 * p.1) :=
    Real.sinh_pos_iff.mpr (mul_pos (by positivity) hx0)
  have hch_pos : 0 < Real.cosh p.2 := Real.cosh_pos p.2
  set u := Real.sinh (Real.sqrt 5 * p.1) / (Real.sqrt 5 * Real.cosh p.2)
  have hu0 : u ≠ 0 := div_ne_zero hsh_pos.ne' (mul_ne_zero hk0 hch_pos.ne')
  have hcot : Real.cot (example1HypSinSol p) = (1 - u ^ 2) / (2 * u) := by
    rw [example1HypSinSol_apply]
    change Real.cot (2 * Real.arctan u) = (1 - u ^ 2) / (2 * u)
    rw [Real.cot_eq_cos_div_sin, Real.cos_two_mul, Real.sin_two_mul,
      Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    have hrt0 : Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
    field_simp [hu0, hrt0]
    rw [hsq]; ring
  rw [example1HypSinSol_mixedPartial, hcot, example1HypSinSol_partialFst,
    example1HypSinSol_partialSnd]
  dsimp only [u, example1HypSinDenom]
  have hden0 : 5 * Real.cosh p.2 ^ 2 + Real.sinh (Real.sqrt 5 * p.1) ^ 2 ≠ 0 :=
    (example1HypSinDenom_pos p).ne'
  field_simp [hk0, hsh_pos.ne', hch_pos.ne', hden0]
  ring_nf
  simp only [hk2]

private lemma example1HypSinSol_jet_formula {t y : ℝ} (ht : 0 < t) :
    let x := Real.arsinh (Real.sqrt 5 * t * Real.cosh y) / Real.sqrt 5
    example1HypSinSol (x, y) = 2 * Real.arctan t ∧
      partialFst example1HypSinSol (x, y) ^ 2 -
          unitImagSign 1 * partialSnd example1HypSinSol (x, y) ^ 2 =
        4 / (1 + t ^ 2) ^ 2 * ((1 + t ^ 2) / Real.cosh y ^ 2 + 4 * t ^ 2) := by
  intro x
  have hk0 : Real.sqrt 5 ≠ 0 := by positivity
  have hk2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hk4 : Real.sqrt 5 ^ 4 = 25 := by
    calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hk2]; norm_num
  have hch_pos : 0 < Real.cosh y := Real.cosh_pos y
  have hshx : Real.sinh (Real.sqrt 5 * x) = Real.sqrt 5 * t * Real.cosh y := by
    dsimp only [x]; rw [mul_div_cancel₀ _ hk0, Real.sinh_arsinh]
  refine ⟨?_, ?_⟩
  · rw [example1HypSinSol_apply]
    dsimp only
    rw [hshx, show Real.sqrt 5 * t * Real.cosh y / (Real.sqrt 5 * Real.cosh y) = t by
      field_simp [hk0, hch_pos.ne']]
  · rw [example1HypSinSol_partialFst, example1HypSinSol_partialSnd, unitImagSign_one]
    have hden_eq : example1HypSinDenom (x, y) = 5 * (1 + t ^ 2) * Real.cosh y ^ 2 := by
      dsimp only [example1HypSinDenom]
      rw [hshx]
      linear_combination (t ^ 2 * Real.cosh y ^ 2) * hk2
    have hchx_sq : Real.cosh (Real.sqrt 5 * x) ^ 2 = 1 + 5 * t ^ 2 * Real.cosh y ^ 2 := by
      have h1 := Real.cosh_sq_sub_sinh_sq (Real.sqrt 5 * x)
      rw [hshx] at h1
      linear_combination h1 + (t ^ 2 * Real.cosh y ^ 2) * hk2
    have hshy_sq : Real.sinh y ^ 2 = Real.cosh y ^ 2 - 1 := by
      linear_combination -Real.cosh_sq_sub_sinh_sq y
    dsimp only
    rw [hden_eq]
    have ht1 : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hch_pos.ne', ht1]
    rw [hchx_sq, hshx, hshy_sq]
    ring_nf
    simp only [hk4]
    ring

/-- Unconditional non-degenerate joint-hypothesis witness instantiating all hypotheses of
`funcSep_profile_classification_complex` and `funcSep_profile_classification` simultaneously
on `Ω = (0, ∞) × (0, ∞)` and `U = (0, π)` with `δ = 1`, `κ = i`, `a = 1`, `F = Real.cot`,
and `w = example1HypSinSol`. -/
theorem funcSep_profile_classification_nonvacuity :
    let Ω : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    let U : Set ℝ := Ioo (0 : ℝ) Real.pi
    IsOpen Ω ∧ Ω.Nonempty ∧ IsOpen U ∧ U.Nonempty ∧ IsPreconnected U ∧
      IsUnitImag 1 ∧ IsUnitImag Complex.I ∧
      ContDiffOn ℝ 4 example1HypSinSol Ω ∧ ContDiffOn ℝ 2 Real.cot U ∧
      MapsTo example1HypSinSol Ω U ∧
      IsGenSinhGordonSol Ω 1 Complex.I 1 example1HypSinSol ∧
      IsFuncSepCompatible Ω Real.cot example1HypSinSol ∧
      ((1 : ℝ) ≠ 0) ∧
      (∀ u ∈ U, ∃ p₁ ∈ Ω, ∃ p₂ ∈ Ω,
        example1HypSinSol p₁ = u ∧ example1HypSinSol p₂ = u ∧
        partialFst example1HypSinSol p₁ * partialSnd example1HypSinSol p₁ ≠ 0 ∧
        partialFst example1HypSinSol p₂ * partialSnd example1HypSinSol p₂ ≠ 0 ∧
        partialFst example1HypSinSol p₁ ^ 2 -
            unitImagSign 1 * partialSnd example1HypSinSol p₁ ^ 2 ≠
          partialFst example1HypSinSol p₂ ^ 2 -
            unitImagSign 1 * partialSnd example1HypSinSol p₂ ^ 2) := by
  intro Ω U
  have hΩ : IsOpen Ω := isOpen_Ioi.prod isOpen_Ioi
  have hΩ_ne : Ω.Nonempty := ⟨(1, 1), by simp [Ω]⟩
  have hU : IsOpen U := isOpen_Ioo
  have hU_ne : U.Nonempty := ⟨Real.pi / 2, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hUc : IsPreconnected U := isPreconnected_Ioo
  have hw4 : ContDiffOn ℝ 4 example1HypSinSol Ω :=
    contDiff_example1HypSinSol.contDiffOn.of_le (by norm_num)
  have hF2 : ContDiffOn ℝ 2 Real.cot U :=
    ((Real.contDiff_cos.contDiffOn (n := 2)).div (Real.contDiff_sin.contDiffOn (n := 2))
      fun u hu ↦ (Real.sin_pos_of_mem_Ioo hu).ne').congr
      fun u _ ↦ Real.cot_eq_cos_div_sin u
  have hmaps : MapsTo example1HypSinSol Ω U := by
    intro p hp
    rw [example1HypSinSol_apply]
    have hq_pos : 0 < Real.sinh (Real.sqrt 5 * p.1) / (Real.sqrt 5 * Real.cosh p.2) :=
      div_pos (Real.sinh_pos_iff.mpr (mul_pos (by positivity) hp.1))
        (mul_pos (by positivity) (Real.cosh_pos p.2))
    have hlt : Real.arctan (Real.sinh (Real.sqrt 5 * p.1) / (Real.sqrt 5 * Real.cosh p.2)) <
        Real.pi / 2 :=
      Real.arctan_lt_pi_div_two _
    exact ⟨by linarith [Real.arctan_pos.mpr hq_pos], by linarith⟩
  have hsol : IsGenSinhGordonSol Ω 1 Complex.I 1 example1HypSinSol :=
    isGenSinhGordonSol_example1HypSinSol.mono (subset_univ Ω)
  have hcomp : IsFuncSepCompatible Ω Real.cot example1HypSinSol := by
    rw [isFuncSepCompatible_iff]
    exact ⟨hw4.of_le (by norm_num), fun p hp ↦ example1HypSinSol_compatible_at hp⟩
  have hnondeg : (1 : ℝ) ≠ 0 := one_ne_zero
  have hgrad_ne : ∀ p ∈ Ω,
      partialFst example1HypSinSol p * partialSnd example1HypSinSol p ≠ 0 := by
    intro p hp
    rw [example1HypSinSol_partialFst, example1HypSinSol_partialSnd]
    have hsh1 : Real.sinh (Real.sqrt 5 * p.1) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos (by positivity) hp.1)).ne'
    have hsh2 : Real.sinh p.2 ≠ 0 := (Real.sinh_pos_iff.mpr hp.2).ne'
    have hden0 : example1HypSinDenom p ≠ 0 := (example1HypSinDenom_pos p).ne'
    have hnum1 : 10 * Real.cosh (Real.sqrt 5 * p.1) * Real.cosh p.2 ≠ 0 := by positivity
    have hnum2 : -2 * Real.sqrt 5 * Real.sinh (Real.sqrt 5 * p.1) * Real.sinh p.2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) hsh1) hsh2
    exact mul_ne_zero (div_ne_zero hnum1 hden0) (div_ne_zero hnum2 hden0)
  refine ⟨hΩ, hΩ_ne, hU, hU_ne, hUc, isUnitImag_one, isUnitImag_I,
    hw4, hF2, hmaps, hsol, hcomp, hnondeg, fun u hu ↦ ?_⟩
  set t := Real.tan (u / 2)
  have ht_pos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hu.1) (by linarith [hu.2])
  have harctan_t : Real.arctan t = u / 2 :=
    Real.arctan_tan (by linarith [hu.1, Real.pi_pos]) (by linarith [hu.2])
  set x₁ := Real.arsinh (Real.sqrt 5 * t * Real.cosh 1) / Real.sqrt 5
  set x₂ := Real.arsinh (Real.sqrt 5 * t * Real.cosh 2) / Real.sqrt 5
  have hx₁_pos : 0 < x₁ := div_pos
    (by simpa using Real.arsinh_strictMono (mul_pos (mul_pos (by positivity) ht_pos)
      (Real.cosh_pos 1))) (by positivity)
  have hx₂_pos : 0 < x₂ := div_pos
    (by simpa using Real.arsinh_strictMono (mul_pos (mul_pos (by positivity) ht_pos)
      (Real.cosh_pos 2))) (by positivity)
  have hp₁ : (x₁, (1 : ℝ)) ∈ Ω := ⟨hx₁_pos, by norm_num⟩
  have hp₂ : (x₂, (2 : ℝ)) ∈ Ω := ⟨hx₂_pos, by norm_num⟩
  have hj₁ := example1HypSinSol_jet_formula (y := 1) ht_pos
  have hj₂ := example1HypSinSol_jet_formula (y := 2) ht_pos
  refine ⟨(x₁, 1), hp₁, (x₂, 2), hp₂,
    by rw [hj₁.1, harctan_t]; ring,
    by rw [hj₂.1, harctan_t]; ring,
    hgrad_ne _ hp₁, hgrad_ne _ hp₂, ?_⟩
  rw [hj₁.2, hj₂.2]
  have hch12 : Real.cosh 1 < Real.cosh 2 := Real.cosh_lt_cosh.mpr (by norm_num)
  have hch_sq : Real.cosh 1 ^ 2 < Real.cosh 2 ^ 2 :=
    sq_lt_sq' (by linarith [Real.cosh_pos 1, Real.cosh_pos 2]) hch12
  have hdiv_lt : (1 + t ^ 2) / Real.cosh 2 ^ 2 < (1 + t ^ 2) / Real.cosh 1 ^ 2 :=
    div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos (Real.cosh_pos 1)) hch_sq
  have hpref : (0 : ℝ) < 4 / (1 + t ^ 2) ^ 2 := by positivity
  exact ne_of_gt (mul_lt_mul_of_pos_left (by linarith) hpref)

private noncomputable def hjetIntegrand (u : ℝ) : ℝ :=
  1 / Real.sqrt (2 - Real.cos (2 * u))

private noncomputable def hjetPhase (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, 1 / Real.sqrt (2 - Real.cos (2 * t))

private lemma hjetDenom_bounds (u : ℝ) : 1 ≤ 2 - Real.cos (2 * u) ∧ 2 - Real.cos (2 * u) ≤ 3 :=
  ⟨by linarith [Real.cos_le_one (2 * u)], by linarith [Real.neg_one_le_cos (2 * u)]⟩

private lemma hjetIntegrand_contDiff : ContDiff ℝ ∞ hjetIntegrand := by
  have hg_cd : ContDiff ℝ ∞ (fun u : ℝ ↦ 2 - Real.cos (2 * u)) :=
    contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hg_ne : ∀ u : ℝ, 2 - Real.cos (2 * u) ≠ 0 := fun u ↦ by
    linarith [(hjetDenom_bounds u).1]
  exact contDiff_const.div (hg_cd.sqrt hg_ne) fun u ↦
    Real.sqrt_ne_zero'.mpr (by linarith [(hjetDenom_bounds u).1])

private lemma hjetPhase_hasDerivAt (u : ℝ) : HasDerivAt hjetPhase (hjetIntegrand u) u :=
  intervalIntegral.integral_hasDerivAt_right
    (hjetIntegrand_contDiff.continuous.intervalIntegrable 0 u)
    (hjetIntegrand_contDiff.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 u))
    hjetIntegrand_contDiff.continuous.continuousAt

private lemma hjetPhase_contDiff : ContDiff ℝ 4 hjetPhase := by
  have hdiff : Differentiable ℝ hjetPhase := fun u ↦ (hjetPhase_hasDerivAt u).differentiableAt
  have hderiv_eq : deriv hjetPhase = hjetIntegrand :=
    funext fun u ↦ (hjetPhase_hasDerivAt u).deriv
  rw [show (4 : WithTop ℕ∞) = (3 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨hdiff, fun hω ↦ absurd hω WithTop.coe_ne_top, ?_⟩
  rw [hderiv_eq]
  exact hjetIntegrand_contDiff.of_le (by norm_num)

private lemma hjetPhase_lower_bound {u v : ℝ} (huv : u ≤ v) :
    (v - u) / Real.sqrt 3 ≤ hjetPhase v - hjetPhase u := by
  have hc : Continuous hjetIntegrand := hjetIntegrand_contDiff.continuous
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) u v)
  have hsub : hjetPhase v - hjetPhase u = ∫ t in u..v, hjetIntegrand t := by
    dsimp only [hjetPhase, hjetIntegrand] at hadj ⊢; linarith
  rw [hsub]
  have hpt : ∀ t ∈ Icc u v, 1 / Real.sqrt 3 ≤ hjetIntegrand t := fun t _ ↦ by
    have hb := hjetDenom_bounds t
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [hb.1]))
      (Real.sqrt_le_sqrt hb.2)
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ 1 / Real.sqrt 3) MeasureTheory.volume u v :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on huv hconst_int
    (hc.intervalIntegrable (μ := MeasureTheory.volume) u v) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith [show (v - u) * (1 / Real.sqrt 3) = (v - u) / Real.sqrt 3 by ring]

private lemma hjetPhase_strictMono : StrictMono hjetPhase := fun u v huv ↦ by
  have h := hjetPhase_lower_bound huv.le
  have hpos : 0 < (v - u) / Real.sqrt 3 :=
    div_pos (sub_pos.mpr huv) (Real.sqrt_pos.mpr (by norm_num))
  linarith

private lemma hjetPhase_surjective : Function.Surjective hjetPhase := fun s ↦ by
  have hz0 : hjetPhase 0 = 0 := intervalIntegral.integral_same
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set a := min 0 (s * Real.sqrt 3) - 1
  set b := max 0 (s * Real.sqrt 3) + 1
  have ha0 : a ≤ 0 := by linarith [min_le_left 0 (s * Real.sqrt 3)]
  have hb0 : 0 ≤ b := by linarith [le_max_left 0 (s * Real.sqrt 3)]
  have hza : hjetPhase a ≤ s := by
    have h := hjetPhase_lower_bound ha0
    rw [hz0, zero_sub, zero_sub, div_le_iff₀ hs3] at h
    have ha_le : a ≤ s * Real.sqrt 3 := by linarith [min_le_right 0 (s * Real.sqrt 3)]
    exact le_of_mul_le_mul_right (by linarith) hs3
  have hzb : s ≤ hjetPhase b := by
    have h := hjetPhase_lower_bound hb0
    rw [hz0, sub_zero, sub_zero, div_le_iff₀ hs3] at h
    have hb_ge : s * Real.sqrt 3 ≤ b := by linarith [le_max_right 0 (s * Real.sqrt 3)]
    exact le_of_mul_le_mul_right (by linarith) hs3
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith : a ≤ b)
    hjetPhase_contDiff.continuous.continuousOn ⟨hza, hzb⟩
  exact ⟨u, hu⟩

/-- Counterexample showing the level-set jet-variation hypothesis `hjet` is essential in
`funcSep_profile_classification` even when `hnondeg`, `w_x w_y ≠ 0`, `IsOpen`, `Nonempty`,
`IsPreconnected`, `ContDiffOn ℝ 4 w`, `ContDiffOn ℝ 2 F`, `IsGenSinhGordonSol`,
`IsFuncSepCompatible`, and `IsFuncSepAdditive` all hold simultaneously. -/
theorem funcSep_profile_classification_hjet_counterexample :
    let z : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, 1 / Real.sqrt (2 - Real.cos (2 * t))
    let w : ℝ × ℝ → ℝ := fun p ↦ Function.invFun z (p.1 + p.2)
    let F : ℝ → ℝ := fun u ↦ Real.sin (2 * u) / (2 - Real.cos (2 * u))
    IsOpen (univ : Set (ℝ × ℝ)) ∧ (univ : Set (ℝ × ℝ)).Nonempty ∧
      IsOpen (univ : Set ℝ) ∧ (univ : Set ℝ).Nonempty ∧ IsPreconnected (univ : Set ℝ) ∧
      IsUnitImag Complex.I ∧ IsUnitImag Complex.I ∧
      ContDiffOn ℝ 4 w univ ∧ ContDiffOn ℝ 2 F univ ∧ MapsTo w univ univ ∧
      IsGenSinhGordonSol univ Complex.I Complex.I 1 w ∧
      IsFuncSepCompatible univ F w ∧
      IsFuncSepAdditive univ univ z id id w ∧
      ((1 : ℝ) ≠ 0) ∧
      (∀ p : ℝ × ℝ, partialFst w p * partialSnd w p ≠ 0) ∧
      ¬ (∀ u, F u = Real.tanh u) ∧ ¬ (∀ u, F u = Real.coth u) ∧
      ¬ (∀ u, F u = -Real.tan u) ∧ ¬ (∀ u, F u = Real.cot u) := by
  intro z w F
  have hz_eq : z = hjetPhase := rfl
  let φ : ℝ → ℝ := Function.invFun z
  have hφ_right : ∀ s : ℝ, hjetPhase (φ s) = s := by
    rw [← hz_eq]; exact Function.rightInverse_invFun hjetPhase_surjective
  have hφ_left : ∀ u : ℝ, φ (hjetPhase u) = u := by
    rw [← hz_eq]; exact Function.leftInverse_invFun hjetPhase_strictMono.injective
  have hφ_cd : ContDiff ℝ 4 φ := by
    rw [contDiff_iff_contDiffAt]
    intro s
    set u := φ s
    have hus : hjetPhase u = s := hφ_right s
    have hg_pos : 0 < hjetIntegrand u :=
      one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith [(hjetDenom_bounds u).1]))
    have hf' := (hjetPhase_hasDerivAt u).hasFDerivAt_equiv hg_pos.ne'
    have hn : (4 : WithTop ℕ∞) ≠ 0 := by norm_num
    have hz_at : ContDiffAt ℝ 4 hjetPhase u := hjetPhase_contDiff.contDiffAt
    have hev := (hz_at.hasStrictFDerivAt hf' hn).localInverse_unique
      (Filter.Eventually.of_forall hφ_left)
    rw [← hus]
    exact (hz_at.to_localInverse hf' hn).congr_of_eventuallyEq hev
  have hφ_d1 : ∀ s : ℝ, HasDerivAt φ (Real.sqrt (2 - Real.cos (2 * φ s))) s := by
    intro s
    have hdiff : DifferentiableAt ℝ φ s := hφ_cd.contDiffAt.differentiableAt (by norm_num)
    have hcomp := (hjetPhase_hasDerivAt (φ s)).comp s hdiff.hasDerivAt
    have hid : hjetPhase ∘ φ = id := funext hφ_right
    rw [hid] at hcomp
    have h1 := hcomp.unique (hasDerivAt_id s)
    dsimp only [hjetIntegrand] at h1
    have hsqrt_pos : 0 < Real.sqrt (2 - Real.cos (2 * φ s)) :=
      Real.sqrt_pos.mpr (by linarith [(hjetDenom_bounds (φ s)).1])
    have hderiv_eq : deriv φ s = Real.sqrt (2 - Real.cos (2 * φ s)) := by
      rw [one_div_mul_eq_div, div_eq_one_iff_eq hsqrt_pos.ne'] at h1
      exact h1
    exact hderiv_eq ▸ hdiff.hasDerivAt
  have hφ_d2 : ∀ s : ℝ, HasDerivAt (deriv φ) (Real.sin (2 * φ s)) s := by
    intro s
    have hderiv_fun : deriv φ = fun r ↦ Real.sqrt (2 - Real.cos (2 * φ r)) :=
      funext fun r ↦ (hφ_d1 r).deriv
    have hg_deriv : ∀ u : ℝ,
        HasDerivAt (fun t ↦ 2 - Real.cos (2 * t)) (2 * Real.sin (2 * u)) u := fun u ↦ by
      have hc := (Real.hasDerivAt_cos (2 * u)).comp u
        (by simpa using (hasDerivAt_id u).const_mul (2 : ℝ))
      exact ((hasDerivAt_const u (2 : ℝ)).sub hc).congr_deriv (by ring)
    have hsqrt_deriv : ∀ u : ℝ,
        HasDerivAt (fun t ↦ Real.sqrt (2 - Real.cos (2 * t)))
          (Real.sin (2 * u) / Real.sqrt (2 - Real.cos (2 * u))) u := fun u ↦ by
      have hne : 2 - Real.cos (2 * u) ≠ 0 := by linarith [(hjetDenom_bounds u).1]
      have hs_ne : Real.sqrt (2 - Real.cos (2 * u)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by linarith [(hjetDenom_bounds u).1])
      exact ((Real.hasDerivAt_sqrt hne).comp u (hg_deriv u)).congr_deriv
        (by field_simp [hs_ne])
    have hcomp := (hsqrt_deriv (φ s)).comp s (hφ_d1 s)
    have hs_ne : Real.sqrt (2 - Real.cos (2 * φ s)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by linarith [(hjetDenom_bounds (φ s)).1])
    rw [hderiv_fun]
    exact hcomp.congr_deriv (div_mul_cancel₀ _ hs_ne)
  have hw4 : ContDiffOn ℝ 4 w univ :=
    (hφ_cd.comp (contDiff_fst.add contDiff_snd)).contDiffOn
  have hF2 : ContDiffOn ℝ 2 F univ :=
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn (n := 2)).div
      ((contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).contDiffOn
        (n := 2))
      fun u _ ↦ by linarith [(hjetDenom_bounds u).1]
  have hwx : ∀ p : ℝ × ℝ, partialFst w p = Real.sqrt (2 - Real.cos (2 * w p)) := fun p ↦ by
    have hd := (hφ_d1 (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)
    rw [partialFst_def]; exact hd.deriv.trans (mul_one _)
  have hwy : ∀ p : ℝ × ℝ, partialSnd w p = Real.sqrt (2 - Real.cos (2 * w p)) := fun p ↦ by
    have hd := (hφ_d1 (p.1 + p.2)).comp p.2 ((hasDerivAt_id p.2).const_add p.1)
    rw [partialSnd_def]; exact hd.deriv.trans (mul_one _)
  have hwx_d : partialFst w = fun q : ℝ × ℝ ↦ deriv φ (q.1 + q.2) :=
    funext fun q ↦ by rw [hwx q, (hφ_d1 (q.1 + q.2)).deriv]
  have hwy_d : partialSnd w = fun q : ℝ × ℝ ↦ deriv φ (q.1 + q.2) :=
    funext fun q ↦ by rw [hwy q, (hφ_d1 (q.1 + q.2)).deriv]
  have hwxx : ∀ p : ℝ × ℝ, iteratedPartialFst 2 w p = Real.sin (2 * w p) := fun p ↦ by
    have hd := (hφ_d2 (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)
    rw [← partialFst_partialFst_eq, partialFst_def, hwx_d]
    exact hd.deriv.trans (mul_one _)
  have hwyy : ∀ p : ℝ × ℝ, iteratedPartialSnd 2 w p = Real.sin (2 * w p) := fun p ↦ by
    have hd := (hφ_d2 (p.1 + p.2)).comp p.2 ((hasDerivAt_id p.2).const_add p.1)
    rw [← partialSnd_partialSnd_eq, partialSnd_def, hwy_d]
    exact hd.deriv.trans (mul_one _)
  have hwxy : ∀ p : ℝ × ℝ, mixedPartial 1 1 w p = Real.sin (2 * w p) := fun p ↦ by
    have hd := (hφ_d2 (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)
    rw [mixedPartial_one_one, partialFst_def, hwy_d]
    exact hd.deriv.trans (mul_one _)
  have hsol : IsGenSinhGordonSol univ Complex.I Complex.I 1 w := by
    rw [isGenSinhGordonSol_I_I_iff]
    exact ⟨hw4.of_le (by norm_num), fun p _ ↦ by rw [hwxx p, hwyy p]; ring⟩
  have hcomp : IsFuncSepCompatible univ F w := by
    rw [isFuncSepCompatible_iff]
    refine ⟨hw4.of_le (by norm_num), fun p _ ↦ ?_⟩
    rw [hwxy p, hwx p, hwy p]
    change Real.sin (2 * w p) =
      (Real.sin (2 * w p) / (2 - Real.cos (2 * w p))) *
        Real.sqrt (2 - Real.cos (2 * w p)) * Real.sqrt (2 - Real.cos (2 * w p))
    have hden0 : 2 - Real.cos (2 * w p) ≠ 0 := by linarith [(hjetDenom_bounds (w p)).1]
    have hsq : Real.sqrt (2 - Real.cos (2 * w p)) ^ 2 = 2 - Real.cos (2 * w p) :=
      Real.sq_sqrt (by linarith [(hjetDenom_bounds (w p)).1])
    field_simp [hden0]
    rw [hsq]
  have hadd : IsFuncSepAdditive univ univ z id id w := by
    rw [isFuncSepAdditive_iff, hz_eq]
    refine ⟨hw4.of_le (by norm_num), hjetPhase_contDiff.contDiffOn.of_le (by norm_num),
      fun u _ ↦ ?_, fun _ _ _ _ huv ↦ hjetPhase_strictMono.injective huv,
      mapsTo_univ _ _, fun p _ ↦ hφ_right (p.1 + p.2)⟩
    rw [(hjetPhase_hasDerivAt u).deriv]
    exact one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith [(hjetDenom_bounds u).1]))
  have hgrad : ∀ p : ℝ × ℝ, partialFst w p * partialSnd w p ≠ 0 := fun p ↦ by
    rw [hwx p, hwy p]
    have hs0 : Real.sqrt (2 - Real.cos (2 * w p)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by linarith [(hjetDenom_bounds (w p)).1])
    exact mul_ne_zero hs0 hs0
  have hF_pi2 : F (Real.pi / 2) = 0 := by
    change Real.sin (2 * (Real.pi / 2)) / (2 - Real.cos (2 * (Real.pi / 2))) = 0
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi]
    norm_num
  have hF_pi4 : F (Real.pi / 4) = 1 / 2 := by
    change Real.sin (2 * (Real.pi / 4)) / (2 - Real.cos (2 * (Real.pi / 4))) = 1 / 2
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  refine ⟨isOpen_univ, univ_nonempty, isOpen_univ, univ_nonempty, isPreconnected_univ,
    isUnitImag_I, isUnitImag_I, hw4, hF2, mapsTo_univ _ _, hsol, hcomp, hadd,
    one_ne_zero, hgrad, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := h (Real.pi / 2)
    rw [hF_pi2, Real.tanh_eq_sinh_div_cosh] at h1
    have hpos : 0 < Real.sinh (Real.pi / 2) / Real.cosh (Real.pi / 2) :=
      div_pos (Real.sinh_pos_iff.mpr (half_pos Real.pi_pos)) (Real.cosh_pos _)
    linarith
  · intro h
    have h1 := h (Real.pi / 2)
    rw [hF_pi2] at h1
    have hpos : 0 < Real.coth (Real.pi / 2) := Real.coth_pos_of_pos (half_pos Real.pi_pos)
    linarith
  · intro h
    have h1 := h (Real.pi / 4)
    rw [hF_pi4, Real.tan_pi_div_four] at h1
    linarith
  · intro h
    have h1 := h (Real.pi / 4)
    rw [hF_pi4, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four] at h1
    have hpos : Real.sqrt 2 / 2 ≠ 0 := by positivity
    rw [div_self hpos] at h1
    linarith

end Papers.arxiv_2310_06503
