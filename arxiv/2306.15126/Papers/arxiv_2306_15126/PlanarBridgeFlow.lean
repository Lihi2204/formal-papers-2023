module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Matthew D. Kvalheim,
   "Koopman Embedding and Super-Linearization Counterexamples with Isolated Equilibria",
   arXiv:2306.15126, https://arxiv.org/abs/2306.15126. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.KoopmanLinearization
public import Papers.arxiv_2306_15126.HyperbolicSaddleBridge

import PaperLib.Analysis.Calculus.HyperbolicTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Symmetry, Monotonicity, and Range Properties of `bridgeWave`

Proves the key analytic properties of `bridgeWave l` needed to establish injectivity, properness,
and hyperbolic flow invariance of the stacked bridge surfaces `Σ^l = range (bridgeEmbed l)`:

1. Reflection symmetry `bridgeWave l (2l - 4 - u) = (-1)^l * bridgeWave l u`
   (`bridgeWave_reflect`).
2. Strict antitonicity on `(-∞, 0]` (`bridgeWave_strictAnti_on_Iic_zero`), positivity for
   `u < -1`, sign-adjusted monotonicity on `[2l - 4, ∞)`, and intermediate-value realization
   for every `y > -1` (`bridgeWave_exists_of_gt_neg_one`).

## Source correspondence

Auxiliary wave-profile lemmas supporting Example 1 (`\label{first_example}`) and Remark 2
(`\label{extended}`) in `bridge.tex` (`arXiv:2306.15126v1`).
-/

@[expose] public section

open Filter Set Topology
open scoped Manifold ContDiff BigOperators

namespace Papers.arxiv_2306_15126

open Dynamics.Flow

/-! ### 1. Symmetry, monotonicity, and range of `bridgeWave` -/

section BridgeWaveProperties

/-- Reflection symmetry `bridgeWave l (2l - 4 - u) = (-1)^l * bridgeWave l u` for `l ≥ 2`. -/
theorem bridgeWave_reflect {l : ℕ} (hl : 2 ≤ l) (u : ℝ) :
    bridgeWave l (2 * (l : ℝ) - 4 - u) = ((-1 : ℝ) ^ l) * bridgeWave l u := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  have hcos_refl : -Real.cos ((Real.pi / 2) * (2 * (l : ℝ) - 4 - u)) =
      ((-1 : ℝ) ^ l) * (-Real.cos ((Real.pi / 2) * u)) := by
    have harg : (Real.pi / 2) * (2 * (l : ℝ) - 4 - u) =
        ((l : ℝ) * Real.pi - (Real.pi / 2) * u) - 2 * Real.pi := by ring
    rw [harg, Real.cos_sub_two_pi, Real.cos_nat_mul_pi_sub]
    ring
  rcases le_or_gt u (-2) with hu1 | hu1
  · have hu1' : 2 * (l : ℝ) - 2 ≤ 2 * (l : ℝ) - 4 - u := by linarith
    rw [bridgeWave_of_le_neg_two hu1, bridgeWave_of_ge_top hl hu1']
    have hdiff : (2 * (l : ℝ) - 4 - u) - (2 * (l : ℝ) - 3) = -u - 1 := by ring
    rw [hdiff]
    ring
  · rcases le_or_gt (-1) u with hu2 | hu2
    · rcases le_or_gt (2 * (l : ℝ) - 2) u with hu3 | hu3
      · have hu3' : 2 * (l : ℝ) - 4 - u ≤ -2 := by linarith
        rw [bridgeWave_of_ge_top hl hu3, bridgeWave_of_le_neg_two hu3']
        have hdiff : -(2 * (l : ℝ) - 4 - u) - 1 = u - (2 * (l : ℝ) - 3) := by ring
        rw [hdiff]
        have hsign : ((-1 : ℝ) ^ l) * ((-1 : ℝ) ^ l) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (Real.pi / 2) * (u - (2 * (l : ℝ) - 3))
            = (((-1 : ℝ) ^ l) * ((-1 : ℝ) ^ l)) * ((Real.pi / 2) * (u - (2 * (l : ℝ) - 3))) := by
                rw [hsign, one_mul]
          _ = ((-1 : ℝ) ^ l) * (((-1 : ℝ) ^ l) * (Real.pi / 2) * (u - (2 * (l : ℝ) - 3))) := by
                ring
      · rcases le_or_gt u (2 * (l : ℝ) - 3) with hu4 | hu4
        · have hu4_lo : -1 ≤ 2 * (l : ℝ) - 4 - u := by linarith
          have hu4_hi : 2 * (l : ℝ) - 4 - u ≤ 2 * (l : ℝ) - 3 := by linarith
          rw [bridgeWave_eq_neg_cos hl hu4_lo hu4_hi, bridgeWave_eq_neg_cos hl hu2 hu4, hcos_refl]
        · have hinner : smoothBlend (2 * (l : ℝ) - 3) (2 * (l : ℝ) - 3 + 1)
              (fun x ↦ -Real.cos ((Real.pi / 2) * x))
              (fun x ↦ ((-1 : ℝ) ^ l) * (Real.pi / 2) * (x - (2 * (l : ℝ) - 3)))
              (2 * (l : ℝ) - 4 - u) =
              -Real.cos ((Real.pi / 2) * (2 * (l : ℝ) - 4 - u)) :=
            smoothBlend_of_le (by linarith) _ _ (by linarith)
          have hlhs : bridgeWave l (2 * (l : ℝ) - 4 - u) =
              smoothBlend (-2) (-1) (fun x ↦ (Real.pi / 2) * (-x - 1))
                (fun x ↦ -Real.cos ((Real.pi / 2) * x)) (2 * (l : ℝ) - 4 - u) :=
            bridgeWave_eq_smoothBlend_left hl (by linarith)
          have hrhs : bridgeWave l u =
              smoothBlend (2 * (l : ℝ) - 3) (2 * (l : ℝ) - 3 + 1)
                (fun x ↦ -Real.cos ((Real.pi / 2) * x))
                (fun x ↦ ((-1 : ℝ) ^ l) * (Real.pi / 2) * (x - (2 * (l : ℝ) - 3))) u := by
            rw [bridgeWave_def, smoothBlend_of_ge (by norm_num : (-2 : ℝ) < -1) _ _ hu2]
          rw [hlhs, hrhs, smoothBlend_def, smoothBlend_def]
          have hs_eq : (u - (2 * (l : ℝ) - 3)) / ((2 * (l : ℝ) - 3 + 1) - (2 * (l : ℝ) - 3)) =
              1 - ((2 * (l : ℝ) - 4 - u) - (-2)) / (-1 - (-2)) := by ring
          have hsign : ((-1 : ℝ) ^ l) * ((-1 : ℝ) ^ l) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          rw [hs_eq, Real.smoothTransition_symm, hcos_refl]
          set t := Real.smoothTransition (((2 * (l : ℝ) - 4 - u) - (-2)) / (-1 - (-2)))
          calc (1 - t) * ((Real.pi / 2) * (-(2 * (l : ℝ) - 4 - u) - 1)) +
                t * (((-1 : ℝ) ^ l) * (-Real.cos ((Real.pi / 2) * u)))
              = (((-1 : ℝ) ^ l) * ((-1 : ℝ) ^ l)) *
                  ((1 - t) * ((Real.pi / 2) * (u - (2 * (l : ℝ) - 3)))) +
                ((-1 : ℝ) ^ l) * (t * (-Real.cos ((Real.pi / 2) * u))) := by
                  rw [hsign, one_mul]; ring
            _ = ((-1 : ℝ) ^ l) * ((1 - (1 - t)) * (-Real.cos ((Real.pi / 2) * u)) +
                  (1 - t) * (((-1 : ℝ) ^ l) * (Real.pi / 2) * (u - (2 * (l : ℝ) - 3)))) := by
                  ring
    · have hu_gt_bnd : 2 * (l : ℝ) - 3 < 2 * (l : ℝ) - 4 - u := by linarith
      have hu_ge_neg1' : -1 ≤ 2 * (l : ℝ) - 4 - u := by linarith
      have hlhs : bridgeWave l (2 * (l : ℝ) - 4 - u) =
          smoothBlend (2 * (l : ℝ) - 3) (2 * (l : ℝ) - 3 + 1)
            (fun x ↦ -Real.cos ((Real.pi / 2) * x))
            (fun x ↦ ((-1 : ℝ) ^ l) * (Real.pi / 2) * (x - (2 * (l : ℝ) - 3)))
            (2 * (l : ℝ) - 4 - u) := by
        rw [bridgeWave_def, smoothBlend_of_ge (by norm_num : (-2 : ℝ) < -1) _ _ hu_ge_neg1']
      have hrhs : bridgeWave l u =
          smoothBlend (-2) (-1) (fun x ↦ (Real.pi / 2) * (-x - 1))
            (fun x ↦ -Real.cos ((Real.pi / 2) * x)) u :=
        bridgeWave_eq_smoothBlend_left hl hu2.le
      rw [hlhs, hrhs, smoothBlend_def, smoothBlend_def]
      have hs_eq : ((2 * (l : ℝ) - 4 - u) - (2 * (l : ℝ) - 3)) /
          ((2 * (l : ℝ) - 3 + 1) - (2 * (l : ℝ) - 3)) =
          1 - (u - (-2)) / (-1 - (-2)) := by ring
      have hsign : ((-1 : ℝ) ^ l) * ((-1 : ℝ) ^ l) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [hs_eq, Real.smoothTransition_symm, hcos_refl]
      set t := Real.smoothTransition ((u - (-2)) / (-1 - (-2)))
      have hlin : (2 * (l : ℝ) - 4 - u) - (2 * (l : ℝ) - 3) = -u - 1 := by ring
      rw [hlin]
      calc (1 - (1 - t)) * (((-1 : ℝ) ^ l) * (-Real.cos ((Real.pi / 2) * u))) +
            (1 - t) * (((-1 : ℝ) ^ l) * (Real.pi / 2) * (-u - 1))
          = ((-1 : ℝ) ^ l) *
              ((1 - t) * ((Real.pi / 2) * (-u - 1)) + t * (-Real.cos ((Real.pi / 2) * u))) := by
              ring

private lemma bridgeWave_strictAnti_Icc_neg_two_neg_one {l : ℕ} (hl : 2 ≤ l) :
    StrictAntiOn (bridgeWave l) (Icc (-2 : ℝ) (-1)) := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  let f : ℝ → ℝ := fun x ↦ (Real.pi / 2) * (-x - 1)
  let g : ℝ → ℝ := fun x ↦ -Real.cos ((Real.pi / 2) * x)
  let b : ℝ → ℝ := smoothBlend (-2) (-1) f g
  have hcos_cd : ContDiff ℝ ∞ (fun x : ℝ ↦ -Real.cos ((Real.pi / 2) * x)) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg
  have hb_cd : ContDiff ℝ ∞ b :=
    contDiff_smoothBlend (contDiff_const.mul (contDiff_id.neg.sub contDiff_const)) hcos_cd
  have heq_on : EqOn (bridgeWave l) b (Icc (-2 : ℝ) (-1)) :=
    fun _ hx ↦ bridgeWave_eq_smoothBlend_left hl hx.2
  refine (strictAntiOn_of_deriv_neg (convex_Icc (-2 : ℝ) (-1))
    hb_cd.continuous.continuousOn fun x hx ↦ ?_).congr heq_on.symm
  rw [interior_Icc, mem_Ioo] at hx
  have hf_d : HasDerivAt f (-(Real.pi / 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t - 1) (-1) x := (hasDerivAt_id x).neg.sub_const 1
    convert h1.const_mul (Real.pi / 2) using 1
    ring
  have hg_d : HasDerivAt g ((Real.pi / 2) * Real.sin ((Real.pi / 2) * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.pi / 2)
    have h2 := ((Real.hasDerivAt_cos ((Real.pi / 2) * x)).comp x h1).neg
    convert h2 using 1
    · rfl
    · ring
  have hs_arg : HasDerivAt (fun t : ℝ ↦ (t - (-2)) / (-1 - (-2))) 1 x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - (-2)) 1 x := (hasDerivAt_id x).sub_const (-2)
    convert h1.div_const (-1 - (-2)) using 1
    norm_num
  have hs_d : HasDerivAt (fun t : ℝ ↦ Real.smoothTransition ((t - (-2)) / (-1 - (-2))))
      (deriv Real.smoothTransition ((x - (-2)) / (-1 - (-2))) * 1) x :=
    hs_arg.smoothTransition
  have hblend_d : HasDerivAt b
      ((0 - deriv Real.smoothTransition ((x - (-2)) / (-1 - (-2))) * 1) * f x +
        (1 - Real.smoothTransition ((x - (-2)) / (-1 - (-2)))) * (-(Real.pi / 2)) +
        ((deriv Real.smoothTransition ((x - (-2)) / (-1 - (-2))) * 1) * g x +
          Real.smoothTransition ((x - (-2)) / (-1 - (-2))) *
            ((Real.pi / 2) * Real.sin ((Real.pi / 2) * x)))) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hs_d |>.mul hf_d).add (hs_d.mul hg_d)
  rw [hblend_d.deriv]
  set s := Real.smoothTransition ((x - (-2)) / (-1 - (-2)))
  set ds := deriv Real.smoothTransition ((x - (-2)) / (-1 - (-2)))
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  have hds0 : 0 ≤ ds := Real.smoothTransition.monotone.deriv_nonneg
  have hsin_neg : Real.sin ((Real.pi / 2) * x) < 0 := by
    rw [← neg_pos, ← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hfg : 0 ≤ f x - g x := by
    let h : ℝ → ℝ := fun t ↦ f t - g t
    have hh_anti : Antitone h := by
      refine antitone_of_deriv_nonpos (fun t ↦ ?_) (fun t ↦ ?_)
      · exact ((contDiff_const.mul (contDiff_id.neg.sub contDiff_const)).sub hcos_cd).differentiable
          (by decide) t
      · have hd : HasDerivAt h
            (-(Real.pi / 2) - (Real.pi / 2) * Real.sin ((Real.pi / 2) * t)) t := by
          have h1 : HasDerivAt (fun r : ℝ ↦ -r - 1) (-1) t := (hasDerivAt_id t).neg.sub_const 1
          have h2 : HasDerivAt (fun r : ℝ ↦ (Real.pi / 2) * r) (Real.pi / 2) t := by
            simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
          convert (h1.const_mul (Real.pi / 2)).sub
            (((Real.hasDerivAt_cos ((Real.pi / 2) * t)).comp t h2).neg) using 1
          · rfl
          · ring
        rw [hd.deriv]
        have hsin_ge : -1 ≤ Real.sin ((Real.pi / 2) * t) := Real.neg_one_le_sin _
        nlinarith [Real.pi_pos]
    have hh_neg1 : h (-1) = 0 := by
      dsimp only [h, f, g]
      have hcos : Real.cos ((Real.pi / 2) * (-1)) = 0 := by
        rw [show (Real.pi / 2) * (-1 : ℝ) = -(Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_pi_div_two]
      rw [hcos]
      ring
    have hle := hh_anti hx.2.le
    rw [hh_neg1] at hle
    exact hle
  have hpi : 0 < Real.pi / 2 := by positivity
  have hneg_term : -(1 - s) + s * Real.sin ((Real.pi / 2) * x) < 0 := by
    rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
    · rw [← hs_zero]; norm_num
    · have hprod : s * Real.sin ((Real.pi / 2) * x) < 0 := mul_neg_of_pos_of_neg hs_pos hsin_neg
      linarith
  have hcomb : (1 - s) * (-(Real.pi / 2)) +
      s * ((Real.pi / 2) * Real.sin ((Real.pi / 2) * x)) < 0 := by
    have hfac : (1 - s) * (-(Real.pi / 2)) +
        s * ((Real.pi / 2) * Real.sin ((Real.pi / 2) * x)) =
        (Real.pi / 2) * (-(1 - s) + s * Real.sin ((Real.pi / 2) * x)) := by ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg hpi hneg_term
  nlinarith

/-- `bridgeWave l` is strictly antitone on `(-∞, 0]` for `l ≥ 2`. -/
theorem bridgeWave_strictAnti_on_Iic_zero {l : ℕ} (hl : 2 ≤ l) :
    StrictAntiOn (bridgeWave l) (Iic (0 : ℝ)) := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  have h1 : StrictAntiOn (bridgeWave l) (Iic (-2 : ℝ)) := by
    intro a ha b hb hab
    rw [mem_Iic] at ha hb
    rw [bridgeWave_of_le_neg_two ha, bridgeWave_of_le_neg_two hb]
    nlinarith [Real.pi_pos]
  have h2 : StrictAntiOn (bridgeWave l) (Icc (-2 : ℝ) (-1)) :=
    bridgeWave_strictAnti_Icc_neg_two_neg_one hl
  have h3 : StrictAntiOn (bridgeWave l) (Icc (-1 : ℝ) 0) := by
    intro a ha b hb hab
    rw [bridgeWave_eq_neg_cos hl ha.1 (by linarith [ha.2]),
      bridgeWave_eq_neg_cos hl hb.1 (by linarith [hb.2])]
    have hsin_a : Real.cos ((Real.pi / 2) * a) = Real.sin ((Real.pi / 2) * a + Real.pi / 2) := by
      rw [Real.sin_add_pi_div_two]
    have hsin_b : Real.cos ((Real.pi / 2) * b) = Real.sin ((Real.pi / 2) * b + Real.pi / 2) := by
      rw [Real.sin_add_pi_div_two]
    rw [hsin_a, hsin_b]
    have hlo_a : -(Real.pi / 2) ≤ (Real.pi / 2) * a + Real.pi / 2 := by
      have : -(Real.pi / 2) ≤ (Real.pi / 2) * a := by nlinarith [Real.pi_pos, ha.1]
      linarith [Real.pi_pos]
    have hhi_b : (Real.pi / 2) * b + Real.pi / 2 ≤ Real.pi / 2 := by
      have : (Real.pi / 2) * b ≤ 0 := by nlinarith [Real.pi_pos, hb.2]
      linarith
    have hlt_ab : (Real.pi / 2) * a + Real.pi / 2 < (Real.pi / 2) * b + Real.pi / 2 := by
      nlinarith [Real.pi_pos]
    have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two hlo_a hhi_b hlt_ab
    linarith
  have h1_le : ∀ {x y : ℝ}, x ≤ -2 → y ≤ -2 → x ≤ y → bridgeWave l y ≤ bridgeWave l x := by
    intro x y hx hy hxy
    rcases lt_or_eq_of_le hxy with hlt | rfl
    · exact (h1 hx hy hlt).le
    · exact le_rfl
  have h2_le : ∀ {x y : ℝ}, -2 ≤ x → x ≤ -1 → -2 ≤ y → y ≤ -1 → x ≤ y →
      bridgeWave l y ≤ bridgeWave l x := by
    intro x y hx1 hx2 hy1 hy2 hxy
    rcases lt_or_eq_of_le hxy with hlt | rfl
    · exact (h2 ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ hlt).le
    · exact le_rfl
  intro a ha b hb hab
  rw [mem_Iic] at ha hb
  rcases le_or_gt a (-2) with ha2 | ha2
  · rcases le_or_gt b (-2) with hb2 | hb2
    · exact h1 ha2 hb2 hab
    · rcases le_or_gt b (-1) with hb1 | hb1
      · exact (h2 ⟨le_rfl, by norm_num⟩ ⟨hb2.le, hb1⟩ hb2).trans_le (h1_le ha2 le_rfl ha2)
      · exact ((h3 ⟨le_rfl, by norm_num⟩ ⟨hb1.le, hb⟩ hb1).trans
          (h2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))).trans_le
          (h1_le ha2 le_rfl ha2)
  · rcases le_or_gt a (-1) with ha1 | ha1
    · rcases le_or_gt b (-1) with hb1 | hb1
      · exact h2 ⟨ha2.le, ha1⟩ ⟨by linarith, hb1⟩ hab
      · exact (h3 ⟨le_rfl, by norm_num⟩ ⟨hb1.le, hb⟩ hb1).trans_le
          (h2_le ha2.le ha1 (by norm_num) le_rfl ha1)
    · exact h3 ⟨ha1.le, ha⟩ ⟨by linarith, hb⟩ hab

theorem bridgeWave_neg_one {l : ℕ} (hl : 2 ≤ l) : bridgeWave l (-1) = 0 := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  rw [bridgeWave_eq_neg_cos hl le_rfl (by linarith)]
  have hcos : Real.cos ((Real.pi / 2) * (-1)) = 0 := by
    rw [show (Real.pi / 2) * (-1 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  rw [hcos, neg_zero]

theorem bridgeWave_zero {l : ℕ} (hl : 2 ≤ l) : bridgeWave l 0 = -1 := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  rw [bridgeWave_eq_neg_cos hl (by norm_num) (by linarith)]
  simp

theorem bridgeWave_pos_of_lt_neg_one {l : ℕ} (hl : 2 ≤ l) {u : ℝ} (hu : u < -1) :
    0 < bridgeWave l u := by
  rw [← bridgeWave_neg_one hl]
  have ha : u ∈ Iic (0 : ℝ) := by rw [mem_Iic]; linarith
  have hb : (-1 : ℝ) ∈ Iic (0 : ℝ) := by rw [mem_Iic]; norm_num
  exact bridgeWave_strictAnti_on_Iic_zero hl ha hb hu

theorem bridgeWave_top_end {l : ℕ} (hl : 2 ≤ l) :
    bridgeWave l (2 * (l : ℝ) - 3) = 0 := by
  have h := bridgeWave_reflect hl (-1)
  have harg : 2 * (l : ℝ) - 4 - (-1) = 2 * (l : ℝ) - 3 := by ring
  rw [harg, bridgeWave_neg_one hl, mul_zero] at h
  exact h

theorem bridgeWave_right_pos_of_gt {l : ℕ} (hl : 2 ≤ l) {u : ℝ}
    (hu : 2 * (l : ℝ) - 3 < u) :
    0 < ((-1 : ℝ) ^ l) * bridgeWave l u := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  have h := bridgeWave_reflect hl (2 * (l : ℝ) - 4 - u)
  have harg : 2 * (l : ℝ) - 4 - (2 * (l : ℝ) - 4 - u) = u := by ring
  rw [harg] at h
  have hsign : ((-1 : ℝ) ^ l) * ((-1 : ℝ) ^ l) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hpos := bridgeWave_pos_of_lt_neg_one hl (by linarith : 2 * (l : ℝ) - 4 - u < -1)
  calc (0 : ℝ) < bridgeWave l (2 * (l : ℝ) - 4 - u) := hpos
    _ = (((-1 : ℝ) ^ l) * ((-1 : ℝ) ^ l)) * bridgeWave l (2 * (l : ℝ) - 4 - u) := by
          rw [hsign, one_mul]
    _ = ((-1 : ℝ) ^ l) * bridgeWave l u := by rw [h, mul_assoc]

theorem bridgeWave_strictMono_or_anti_right {l : ℕ} (hl : 2 ≤ l) :
    StrictMonoOn (fun u ↦ ((-1 : ℝ) ^ l) * bridgeWave l u) (Ici (2 * (l : ℝ) - 4)) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  dsimp only
  have ha' : 2 * (l : ℝ) - 4 - a ∈ Iic (0 : ℝ) := by rw [mem_Iic]; linarith
  have hb' : 2 * (l : ℝ) - 4 - b ∈ Iic (0 : ℝ) := by rw [mem_Iic]; linarith
  have h1 := bridgeWave_reflect hl (2 * (l : ℝ) - 4 - a)
  have h2 := bridgeWave_reflect hl (2 * (l : ℝ) - 4 - b)
  have harg1 : 2 * (l : ℝ) - 4 - (2 * (l : ℝ) - 4 - a) = a := by ring
  have harg2 : 2 * (l : ℝ) - 4 - (2 * (l : ℝ) - 4 - b) = b := by ring
  rw [harg1] at h1
  rw [harg2] at h2
  have hsign : ((-1 : ℝ) ^ l) * ((-1 : ℝ) ^ l) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hanti := bridgeWave_strictAnti_on_Iic_zero hl hb' ha' (by linarith)
  calc ((-1 : ℝ) ^ l) * bridgeWave l a
      = (((-1 : ℝ) ^ l) * ((-1 : ℝ) ^ l)) * bridgeWave l (2 * (l : ℝ) - 4 - a) := by
          rw [h1, mul_assoc]
    _ = bridgeWave l (2 * (l : ℝ) - 4 - a) := by rw [hsign, one_mul]
    _ < bridgeWave l (2 * (l : ℝ) - 4 - b) := hanti
    _ = (((-1 : ℝ) ^ l) * ((-1 : ℝ) ^ l)) * bridgeWave l (2 * (l : ℝ) - 4 - b) := by
          rw [hsign, one_mul]
    _ = ((-1 : ℝ) ^ l) * bridgeWave l b := by rw [h2, mul_assoc]

/-- For every `y > -1`, there exists `u < 0` with `bridgeWave l u = y` (and `u ≤ -1` if `y ≥ 0`,
`u ∈ (-1, 0)` if `y ∈ (-1, 0)`). -/
theorem bridgeWave_exists_of_gt_neg_one {l : ℕ} (hl : 2 ≤ l) {y : ℝ} (hy : -1 < y) :
    ∃ u < (0 : ℝ), bridgeWave l u = y ∧ (0 ≤ y → u ≤ -1) ∧ (y < 0 → -1 < u) := by
  have hcont : Continuous (bridgeWave l) := (contDiff_bridgeWave l).continuous
  let R : ℝ := |y| + 2
  have hR0 : 0 < R := by positivity
  have hpi_R : (Real.pi / 2) * ((2 / Real.pi) * R) = R := by
    field_simp [Real.pi_ne_zero]
  have hlo_le : -2 - (2 / Real.pi) * R ≤ -2 := by
    have : 0 ≤ (2 / Real.pi) * R := mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) hR0.le
    linarith
  have hlo : y ≤ bridgeWave l (-2 - (2 / Real.pi) * R) := by
    rw [bridgeWave_of_le_neg_two hlo_le]
    have hval : (Real.pi / 2) * (-(-2 - (2 / Real.pi) * R) - 1) =
        Real.pi / 2 + (Real.pi / 2) * ((2 / Real.pi) * R) := by ring
    rw [hval, hpi_R]
    have hy_abs : y ≤ |y| := le_abs_self y
    have hpi_pos : 0 < Real.pi / 2 := by positivity
    dsimp only [R] at *
    linarith
  rcases le_or_gt 0 y with hy0 | hy0
  · have hneg1_ge : -2 - (2 / Real.pi) * R ≤ -1 := by linarith
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hneg1_ge hcont.continuousOn
      (⟨by rw [bridgeWave_neg_one hl]; exact hy0, hlo⟩ :
        y ∈ Icc (bridgeWave l (-1)) (bridgeWave l (-2 - (2 / Real.pi) * R)))
    refine ⟨u, by linarith [hu_mem.2], hu_eq, fun _ ↦ hu_mem.2, fun h ↦ absurd hy0 (not_le.mpr h)⟩
  · have h0_eq : bridgeWave l 0 = -1 := bridgeWave_zero hl
    have hneg1_eq : bridgeWave l (-1) = 0 := bridgeWave_neg_one hl
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0)
      hcont.continuousOn
      (⟨by linarith, by linarith⟩ : y ∈ Icc (bridgeWave l 0) (bridgeWave l (-1)))
    have hu_lt0 : u < 0 := by
      rcases lt_or_eq_of_le hu_mem.2 with hlt | rfl
      · exact hlt
      · linarith
    have hu_gt_neg1 : -1 < u := by
      rcases lt_or_eq_of_le hu_mem.1 with hlt | heq
      · exact hlt
      · rw [← heq, hneg1_eq] at hu_eq; linarith
    exact ⟨u, hu_lt0, hu_eq, fun h ↦ absurd h (not_le.mpr hy0), fun _ ↦ hu_gt_neg1⟩

end BridgeWaveProperties

end Papers.arxiv_2306_15126
