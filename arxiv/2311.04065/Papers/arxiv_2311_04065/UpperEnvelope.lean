module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2311_04065.Comparison
public import Papers.arxiv_2311_04065.DeformedODE
public import Papers.arxiv_2311_04065.ExactSolutions
public import TauCeti.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Global Upper Envelope and Derivative Estimates

Formalization of Sections 3.1–3.3 of Halic (`arXiv:2311.04065`):

1. Optimal second-order contact exponent `r₀ = √10 - 5/2` (`vanishingExp`).
2. Global upper envelope `yTildePlus B t` (`\label{eq:tBp}`, Lemma 3.1 `\label{lm:tBp}`).
3. Upper bounds on `heatDelta B t⁻¹` and the right-endpoint derivative `yHeat'(1)`
   (Proposition 3.2 `\label{prop:dery1}`).

## Source correspondence

- `heat-arxiv.tex`, Sections 3.1–3.3 (lines 600–757).
-/

public section

namespace Papers.arxiv_2311_04065

open Filter Set Topology

/-! ### 1. Optimal Second-Order Contact Exponent (`r₀ = √10 - 5/2`) -/

/-- Optimal contact exponent `r₀ = √10 - 5/2` at `y = 1` for the asymptotic approximation
`y^{5/2} - y^{-r}` to `√(y^5 - 5y + 4)`. -/
@[expose] noncomputable def vanishingExp : ℝ := Real.sqrt 10 - 5 / 2

/-- Definitional unfolding of `vanishingExp`. -/
theorem vanishingExp_def : vanishingExp = Real.sqrt 10 - 5 / 2 := rfl

/-- `vanishingExp` lies in `(0, 1)` and satisfies `(r₀ + 5/2)^2 = 10`. -/
theorem vanishingExp_spec :
    0 < vanishingExp ∧ vanishingExp < 1 ∧ (vanishingExp + 5 / 2) ^ 2 = 10 := by
  rw [vanishingExp_def]
  have hlo : (5 : ℝ) / 2 < Real.sqrt 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 10 < 7 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, ?_⟩
  have hsub : Real.sqrt 10 - 5 / 2 + 5 / 2 = Real.sqrt 10 := by ring
  rw [hsub, Real.sq_sqrt (by norm_num)]

/-- The second derivative at `y = 1` of `-5 y + 4 + 2 y^{5/2 - r} - y^{-2r}` vanishes iff
`(r + 5/2)^2 = 10`. -/
theorem second_deriv_diff_at_one_eq_zero (r : ℝ) :
    deriv (deriv (fun y : ℝ ↦ -5 * y + 4 + 2 * y ^ ((5 : ℝ) / 2 - r) - y ^ (-2 * r))) 1 = 0 ↔
      (r + 5 / 2) ^ 2 = 10 := by
  let f : ℝ → ℝ := fun y ↦ -5 * y + 4 + 2 * y ^ ((5 : ℝ) / 2 - r) - y ^ (-2 * r)
  let f' : ℝ → ℝ := fun y ↦
    -5 + 2 * ((5 : ℝ) / 2 - r) * y ^ ((5 : ℝ) / 2 - r - 1) - (-2 * r) * y ^ (-2 * r - 1)
  have hf1 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt f (f' y) y := by
    intro y hy
    have h1 : HasDerivAt (fun w : ℝ ↦ -5 * w + 4) (-5) y := by
      simpa using ((hasDerivAt_id y).const_mul (-5 : ℝ)).add_const 4
    have h2 : HasDerivAt (fun w : ℝ ↦ 2 * w ^ ((5 : ℝ) / 2 - r))
        (2 * (((5 : ℝ) / 2 - r) * y ^ ((5 : ℝ) / 2 - r - 1))) y :=
      (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul 2
    have h3 : HasDerivAt (fun w : ℝ ↦ w ^ (-2 * r)) ((-2 * r) * y ^ (-2 * r - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    refine ((h1.add h2).sub h3).congr_deriv ?_
    dsimp [f']; ring
  have hev : deriv f =ᶠ[𝓝 1] f' := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with y hy using (hf1 y hy).deriv
  have hf2 : HasDerivAt f'
      (2 * ((5 : ℝ) / 2 - r) * ((5 : ℝ) / 2 - r - 1) - (-2 * r) * (-2 * r - 1)) 1 := by
    have ha : HasDerivAt (fun w : ℝ ↦ 2 * ((5 : ℝ) / 2 - r) * w ^ ((5 : ℝ) / 2 - r - 1))
        (2 * ((5 : ℝ) / 2 - r) * (((5 : ℝ) / 2 - r - 1) * (1 : ℝ) ^ ((5 : ℝ) / 2 - r - 1 - 1)))
        1 :=
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).const_mul _
    have hb : HasDerivAt (fun w : ℝ ↦ (-2 * r) * w ^ (-2 * r - 1))
        ((-2 * r) * ((-2 * r - 1) * (1 : ℝ) ^ (-2 * r - 1 - 1))) 1 :=
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).const_mul _
    refine (((hasDerivAt_const (1 : ℝ) (-5 : ℝ)).add ha).sub hb).congr_deriv ?_
    simp only [Real.one_rpow]; ring
  have hd2 : deriv (deriv f) 1 = -2 * ((r + 5 / 2) ^ 2 - 10) := by
    rw [(hf2.congr_of_eventuallyEq hev).deriv]; ring
  change deriv (deriv f) 1 = 0 ↔ _
  rw [hd2]; constructor <;> intro h <;> linarith

/-! ### 2. Global Upper Envelope `yTildePlus` (`\label{eq:tBp}`, Lemma 3.1 `\label{lm:tBp}`) -/

private noncomputable def qPlusSq (t : ℝ) : ℝ :=
  (1 - t ^ 3) * (5 + t ^ 3) / (5 * (1 - t ^ 4))

private lemma qPlusSq_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    9 / 10 < qPlusSq t ∧ qPlusSq t < 1 := by
  have ht4 : t ^ 4 < 1 := pow_lt_one₀ ht0.le ht1 (by decide)
  have hden : 0 < 5 * (1 - t ^ 4) := by linarith
  dsimp [qPlusSq]
  constructor
  · rw [lt_div_iff₀ hden]
    have hdiff : (1 - t ^ 3) * (5 + t ^ 3) - 9 / 10 * (5 * (1 - t ^ 4)) =
        (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2 + 2 * t ^ 3) / 2 := by ring
    have hpos : 0 < (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2 + 2 * t ^ 3) / 2 := by
      have : 0 < 1 - t := sub_pos.mpr ht1
      positivity
    linarith
  · rw [div_lt_one hden]
    have hdiff : 5 * (1 - t ^ 4) - (1 - t ^ 3) * (5 + t ^ 3) =
        t ^ 3 * (1 - t) * (4 - t - t ^ 2) := by ring
    have hpos : 0 < t ^ 3 * (1 - t) * (4 - t - t ^ 2) := by
      have h1 : 0 < 1 - t := sub_pos.mpr ht1
      have h2 : 0 < 4 - t - t ^ 2 := by nlinarith
      positivity
    linarith

private lemma qPlusSq_antitoneOn : AntitoneOn qPlusSq (Ioo 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
  · intro s hs
    have hs4 : s ^ 4 < 1 := pow_lt_one₀ hs.1.le hs.2 (by decide)
    have hden : 5 * (1 - s ^ 4) ≠ 0 := by linarith
    exact ((continuousAt_const.sub (continuousAt_id.pow 3)).mul
      (continuousAt_const.add (continuousAt_id.pow 3))).div
      (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 4)))
      hden |>.continuousWithinAt
  · intro s hs
    rw [interior_Ioo] at hs
    have hs4 : s ^ 4 < 1 := pow_lt_one₀ hs.1.le hs.2 (by decide)
    have hden : 5 * (1 - s ^ 4) ≠ 0 := by linarith
    have hnum : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 3) * (5 + x ^ 3))
        ((-3 * s ^ 2) * (5 + s ^ 3) + (1 - s ^ 3) * (3 * s ^ 2)) s := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 3) (-(3 * s ^ 2)) s := by
        simpa using (hasDerivAt_pow 3 s).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun x : ℝ ↦ 5 + x ^ 3) (3 * s ^ 2) s := by
        simpa using (hasDerivAt_pow 3 s).const_add (5 : ℝ)
      refine (ha.mul hb).congr_deriv ?_; ring
    have hd : HasDerivAt (fun x : ℝ ↦ 5 * (1 - x ^ 4)) (5 * (-(4 * s ^ 3))) s := by
      have h4 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 4) (-(4 * s ^ 3)) s := by
        simpa using (hasDerivAt_pow 4 s).const_sub (1 : ℝ)
      exact h4.const_mul 5
    exact ((hnum.div hd hden).differentiableAt).differentiableWithinAt
  · intro s hs
    rw [interior_Ioo] at hs
    have hs4 : s ^ 4 < 1 := pow_lt_one₀ hs.1.le hs.2 (by decide)
    have hden : 5 * (1 - s ^ 4) ≠ 0 := by linarith
    have hnum : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 3) * (5 + x ^ 3))
        ((-3 * s ^ 2) * (5 + s ^ 3) + (1 - s ^ 3) * (3 * s ^ 2)) s := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 3) (-(3 * s ^ 2)) s := by
        simpa using (hasDerivAt_pow 3 s).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun x : ℝ ↦ 5 + x ^ 3) (3 * s ^ 2) s := by
        simpa using (hasDerivAt_pow 3 s).const_add (5 : ℝ)
      refine (ha.mul hb).congr_deriv ?_; ring
    have hd : HasDerivAt (fun x : ℝ ↦ 5 * (1 - x ^ 4)) (5 * (-(4 * s ^ 3))) s := by
      have h4 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 4) (-(4 * s ^ 3)) s := by
        simpa using (hasDerivAt_pow 4 s).const_sub (1 : ℝ)
      exact h4.const_mul 5
    have hq : deriv qPlusSq s =
        (((-3 * s ^ 2) * (5 + s ^ 3) + (1 - s ^ 3) * (3 * s ^ 2)) * (5 * (1 - s ^ 4)) -
          (1 - s ^ 3) * (5 + s ^ 3) * (5 * (-(4 * s ^ 3)))) / (5 * (1 - s ^ 4)) ^ 2 :=
      (hnum.div hd hden).deriv
    rw [hq]
    have hfac : ((-3 * s ^ 2) * (5 + s ^ 3) + (1 - s ^ 3) * (3 * s ^ 2)) * (5 * (1 - s ^ 4)) -
        (1 - s ^ 3) * (5 + s ^ 3) * (5 * (-(4 * s ^ 3))) =
        -(10 * s ^ 2 * (1 - s) ^ 3 *
          (6 + 8 * s + 6 * s ^ 2 + 3 * s ^ 3 + s ^ 4)) := by ring
    rw [hfac]
    have h1 : 0 < s := hs.1
    have h2 : 0 < 1 - s := sub_pos.mpr hs.2
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-- Scaling factor `q̃_+(t) = √((1 - t³)(5 + t³) / (5(1 - t⁴)))` in `\label{eq:tBp}`. -/
@[expose] noncomputable def tildeQPlus (t : ℝ) : ℝ :=
  Real.sqrt ((1 - t ^ 3) * (5 + t ^ 3) / (5 * (1 - t ^ 4)))

/-- Definitional unfolding of `tildeQPlus`. -/
theorem tildeQPlus_def (t : ℝ) :
    tildeQPlus t = Real.sqrt ((1 - t ^ 3) * (5 + t ^ 3) / (5 * (1 - t ^ 4))) := rfl

/-- For `t ∈ (0, 1)`, `tildeQPlus t ∈ (√(9/10), 1)`. -/
theorem tildeQPlus_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    tildeQPlus t ∈ Set.Ioo (Real.sqrt (9 / 10)) 1 := by
  obtain ⟨hlo, hhi⟩ := qPlusSq_bounds ht0 ht1
  have hnonneg : 0 ≤ (1 - t ^ 3) * (5 + t ^ 3) / (5 * (1 - t ^ 4)) := by
    dsimp [qPlusSq] at hlo; linarith
  rw [tildeQPlus_def]
  refine ⟨Real.sqrt_lt_sqrt (by norm_num) hlo, ?_⟩
  calc Real.sqrt ((1 - t ^ 3) * (5 + t ^ 3) / (5 * (1 - t ^ 4)))
      < Real.sqrt 1 := Real.sqrt_lt_sqrt hnonneg hhi
    _ = 1 := Real.sqrt_one

/-- Boosted parameter `B̃_+ = B / tildeQPlus t` in `\label{eq:tBp}`. -/
@[expose] noncomputable def tildeBPlus (B t : ℝ) : ℝ := B / tildeQPlus t

/-- Definitional unfolding of `tildeBPlus`. -/
theorem tildeBPlus_def (B t : ℝ) : tildeBPlus B t = B / tildeQPlus t := rfl

/-- Strict inequality `B < tildeBPlus B t` for `0 < B` and `0 < t < 1`. -/
theorem lt_tildeBPlus {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    B < tildeBPlus B t := by
  have hq := tildeQPlus_mem_Ioo ht0 ht1
  have hq0 : 0 < tildeQPlus t := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hq.1
  rw [tildeBPlus_def, lt_div_iff₀ hq0]
  nlinarith [hq.2]

private lemma tildeBPlus_pos {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < tildeBPlus B t :=
  hB.trans (lt_tildeBPlus hB ht0 ht1)

/-- Explicit global upper envelope `ỹ_+(x)` from Lemma 3.1. -/
@[expose] noncomputable def yTildePlus (B t x : ℝ) : ℝ :=
  (Real.tanh (Real.artanh (t ^ ((3 : ℝ) / 2)) +
    (3 / 2) * Real.sqrt 2 * tildeBPlus B t * (1 - x))) ^ (-(2 : ℝ) / 3)

/-- Definitional unfolding of `yTildePlus`. -/
theorem yTildePlus_def (B t x : ℝ) :
    yTildePlus B t x =
      (Real.tanh (Real.artanh (t ^ ((3 : ℝ) / 2)) +
        (3 / 2) * Real.sqrt 2 * tildeBPlus B t * (1 - x))) ^ (-(2 : ℝ) / 3) := rfl

/-- Identification of `yTildePlus B t x` with `yDeformed (tildeBPlus B t) 1 1 t⁻¹ x` for `x ≤ 1`. -/
theorem yTildePlus_eq_yDeformed {B t x : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    (hx : x ≤ 1) :
    yTildePlus B t x = yDeformed (tildeBPlus B t) 1 1 t⁻¹ x := by
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  rw [yDeformed_one_one_eq_tanh (tildeBPlus_pos hB ht0 ht1) hT hx, yTildePlus_def]
  have hp : (t⁻¹) ^ (-(3 : ℝ) / 2) = t ^ ((3 : ℝ) / 2) := by
    rw [Real.inv_rpow ht0.le, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
      Real.rpow_neg ht0.le, inv_inv]
  rw [hp]

/-- Right boundary value `yTildePlus B t 1 = t⁻¹`. -/
theorem yTildePlus_at_one {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    yTildePlus B t 1 = t⁻¹ := by
  rw [yTildePlus_eq_yDeformed hB ht0 ht1 le_rfl,
    yDeformed_at_one zero_lt_one zero_lt_one (inv_nonneg.mpr ht0.le)]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma yTildePlus_rpow_three_halves_eq {B t x : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    (hx : x ≤ 1) :
    let u := Real.artanh (t ^ ((3 : ℝ) / 2)) + (3 / 2) * Real.sqrt 2 * tildeBPlus B t * (1 - x)
    0 < u ∧ (yTildePlus B t x) ^ ((3 : ℝ) / 2) = 1 + 2 / (Real.exp (2 * u) - 1) := by
  intro u
  have hs0 : 0 < t ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
  have hs1 : t ^ ((3 : ℝ) / 2) < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
  have hart_pos : 0 < Real.artanh (t ^ ((3 : ℝ) / 2)) :=
    lt_of_lt_of_le hs0 (Real.self_le_artanh hs0.le hs1)
  have htB := tildeBPlus_pos hB ht0 ht1
  have hu_pos : 0 < u := by
    dsimp [u]; have : 0 ≤ 1 - x := sub_nonneg.mpr hx; positivity
  have hth_pos : 0 < Real.tanh u := tanh_pos_of_pos hu_pos
  have he2_gt1 : 1 < Real.exp (2 * u) := Real.one_lt_exp_iff.mpr (by linarith)
  have hth_eq : Real.tanh u = (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
    have he2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
    rw [Real.tanh_eq, Real.exp_neg, he2]; field_simp [(Real.exp_pos u).ne']
  have hpow : (yTildePlus B t x) ^ ((3 : ℝ) / 2) = (Real.tanh u)⁻¹ := by
    change ((Real.tanh u) ^ (-(2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = _
    rw [← Real.rpow_mul hth_pos.le, show (-(2 : ℝ) / 3) * ((3 : ℝ) / 2) = -1 by ring,
      Real.rpow_neg_one]
  refine ⟨hu_pos, ?_⟩
  rw [hpow, hth_eq, inv_div]
  have hden : Real.exp (2 * u) - 1 ≠ 0 := by linarith
  field_simp [hden]; ring

/-- Closed-form left boundary value `yTildePlus B t 0` in Lemma 3.1. -/
theorem yTildePlus_at_zero_eq {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    yTildePlus B t 0 =
      (1 + 2 / (Real.exp (2 * Real.artanh (t ^ ((3 : ℝ) / 2)) +
        3 * Real.sqrt 2 * tildeBPlus B t) - 1)) ^ ((2 : ℝ) / 3) := by
  obtain ⟨_, hp⟩ := yTildePlus_rpow_three_halves_eq hB ht0 ht1 zero_le_one
  have hy0 : 0 ≤ yTildePlus B t 0 := by
    rw [yTildePlus_eq_yDeformed hB ht0 ht1 zero_le_one]
    have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
    exact (yDeformed_pos (tildeBPlus_pos hB ht0 ht1) zero_lt_one zero_lt_one
      (by simpa using Real.one_lt_rpow hT (by norm_num : (0 : ℝ) < 3 / 2)) zero_le_one).le
  have harg : 2 * (Real.artanh (t ^ ((3 : ℝ) / 2)) +
      (3 / 2) * Real.sqrt 2 * tildeBPlus B t * (1 - 0)) =
      2 * Real.artanh (t ^ ((3 : ℝ) / 2)) + 3 * Real.sqrt 2 * tildeBPlus B t := by ring
  rw [harg] at hp
  calc yTildePlus B t 0
      = ((yTildePlus B t 0) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_mul hy0]; norm_num
    _ = _ := by rw [hp]

private lemma yTildePlus_bounds {B t x : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    (hx : x ∈ Icc 0 1) :
    1 < yTildePlus B t 0 ∧ yTildePlus B t 0 ≤ yTildePlus B t x ∧ yTildePlus B t x ≤ t⁻¹ := by
  have htB := tildeBPlus_pos hB ht0 ht1
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hεC : (1 : ℝ) * 1 < (t⁻¹) ^ ((3 : ℝ) / 2) := by
    simpa using Real.one_lt_rpow hT (by norm_num : (0 : ℝ) < 3 / 2)
  obtain ⟨hu, hp⟩ := yTildePlus_rpow_three_halves_eq hB ht0 ht1 zero_le_one
  have he1 : 0 < Real.exp (2 * (Real.artanh (t ^ ((3 : ℝ) / 2)) +
      (3 / 2) * Real.sqrt 2 * tildeBPlus B t * (1 - 0))) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hp_gt1 : 1 < (yTildePlus B t 0) ^ ((3 : ℝ) / 2) := by
    rw [hp]; linarith [div_pos zero_lt_two he1]
  have hy0_pos : 0 < yTildePlus B t 0 := by
    rw [yTildePlus_eq_yDeformed hB ht0 ht1 zero_le_one]
    exact yDeformed_pos htB zero_lt_one zero_lt_one hεC zero_le_one
  have hy0_gt1 : 1 < yTildePlus B t 0 := by
    have h := Real.rpow_lt_rpow zero_le_one hp_gt1 (by norm_num : (0 : ℝ) < 2 / 3)
    rw [Real.one_rpow, ← Real.rpow_mul hy0_pos.le] at h; norm_num at h; exact h
  have hmono : yTildePlus B t 0 ≤ yTildePlus B t x := by
    rw [yTildePlus_eq_yDeformed hB ht0 ht1 zero_le_one, yTildePlus_eq_yDeformed hB ht0 ht1 hx.2]
    exact (strictMonoOn_yDeformed htB zero_lt_one zero_lt_one hεC).monotoneOn
      zero_le_one hx.2 hx.1
  have hleT : yTildePlus B t x ≤ t⁻¹ := by
    rw [yTildePlus_eq_yDeformed hB ht0 ht1 hx.2]
    exact yDeformed_le htB zero_lt_one zero_lt_one hεC hx.2
  exact ⟨hy0_gt1, hmono, hleT⟩

/-- Second-order differential equation satisfied by `yTildePlus B t` on `(0, 1)` (line 694). -/
theorem yTildePlus_hasDerivAt_second {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (deriv (yTildePlus B t))
      (tildeBPlus B t ^ 2 *
        (5 * yTildePlus B t x ^ 4 - 4 * yTildePlus B t x - yTildePlus B t x ^ (-2 : ℝ))) x := by
  have htB := tildeBPlus_pos hB ht0 ht1
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hεC : (1 : ℝ) * 1 < (t⁻¹) ^ ((3 : ℝ) / 2) := by
    simpa using Real.one_lt_rpow hT (by norm_num : (0 : ℝ) < 3 / 2)
  have hev : deriv (yTildePlus B t) =ᶠ[𝓝 x] deriv (yDeformed (tildeBPlus B t) 1 1 t⁻¹) := by
    filter_upwards [Iio_mem_nhds hx.2] with w hw
    have heq : yTildePlus B t =ᶠ[𝓝 w] yDeformed (tildeBPlus B t) 1 1 t⁻¹ := by
      filter_upwards [Iio_mem_nhds hw] with z hz
      exact yTildePlus_eq_yDeformed hB ht0 ht1 (le_of_lt hz)
    exact heq.deriv_eq
  have hd := hasDerivAt_deriv_yDeformed htB zero_lt_one zero_lt_one hεC hx.2.le
  rw [← yTildePlus_eq_yDeformed hB ht0 ht1 hx.2.le] at hd
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [deformedAccel_def]; ring

/-- Nonpositivity of the radiative ODE residue `radResidue B (yTildePlus B t) x ≤ 0` on `(0, 1)`. -/
theorem radResidue_yTildePlus_nonpos {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    radResidue B (yTildePlus B t) x ≤ 0 := by
  obtain ⟨hy0_gt1, hy_ge, hy_le⟩ := yTildePlus_bounds hB ht0 ht1 (Ioo_subset_Icc_self hx)
  set y := yTildePlus B t x
  have hy_gt1 : 1 < y := lt_of_lt_of_le hy0_gt1 hy_ge
  have hy_pos : 0 < y := zero_lt_one.trans hy_gt1
  have hy_inv_mem : y⁻¹ ∈ Ioo 0 1 := ⟨inv_pos.mpr hy_pos, inv_lt_one_of_one_lt₀ hy_gt1⟩
  have ht_le_inv : t ≤ y⁻¹ := (le_inv_comm₀ hy_pos ht0).mp hy_le
  have hq_anti : qPlusSq y⁻¹ ≤ qPlusSq t :=
    qPlusSq_antitoneOn ⟨ht0, ht1⟩ hy_inv_mem ht_le_inv
  have hy2 : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℝ)) by ring, Real.rpow_neg hy_pos.le, Real.rpow_ofNat]
  have hy4_gt1 : 1 < y ^ 4 := one_lt_pow₀ hy_gt1 (by decide)
  have hq_y : qPlusSq y⁻¹ = (5 * y ^ 4 - 4 * y - y ^ (-2 : ℝ)) / (5 * (y ^ 4 - 1)) := by
    dsimp [qPlusSq]; rw [hy2]; field_simp [hy_pos.ne', (sub_pos.mpr hy4_gt1).ne']; ring
  have hq_t : tildeQPlus t ^ 2 = qPlusSq t :=
    Real.sq_sqrt (by
      have hlo : 9 / 10 < (1 - t ^ 3) * (5 + t ^ 3) / (5 * (1 - t ^ 4)) :=
        (qPlusSq_bounds ht0 ht1).1
      linarith)
  have hq_pos : 0 < tildeQPlus t ^ 2 := by
    rw [hq_t]; linarith [(qPlusSq_bounds ht0 ht1).1]
  rw [hq_y, ← hq_t, div_le_iff₀ (by linarith)] at hq_anti
  rw [radResidue_def, (yTildePlus_hasDerivAt_second hB ht0 ht1 hx).deriv, sub_nonpos,
    tildeBPlus_def, div_pow]
  rw [div_mul_eq_mul_div, div_le_iff₀ hq_pos]
  nlinarith [sq_nonneg B]

/-- **Lemma 3.1**: `yHeat B t⁻¹ x ≤ yTildePlus B t x` on `[0, 1]` for `0 < B` and
`0 < t < 1`. -/
theorem yHeat_le_yTildePlus {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ x ∈ Set.Icc 0 1, yHeat B t⁻¹ x ≤ yTildePlus B t x := by
  have htB := tildeBPlus_pos hB ht0 ht1
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hεC : (1 : ℝ) * 1 < (t⁻¹) ^ ((3 : ℝ) / 2) := by
    simpa using Real.one_lt_rpow hT (by norm_num : (0 : ℝ) < 3 / 2)
  have hcont : ContinuousOn (yTildePlus B t) (Icc 0 1) :=
    (continuousOn_yDeformed htB zero_lt_one zero_lt_one hεC |>.mono Icc_subset_Iic_self).congr
      fun x hx ↦ yTildePlus_eq_yDeformed hB ht0 ht1 hx.2
  refine heatBVP_le_of_residue_nonpos hB hT (yHeat_isHeatBVP hB hT) hcont
    (fun x hx ↦ by
      have hb := yTildePlus_bounds hB ht0 ht1 hx
      linarith [hb.1, hb.2.1])
    (fun x hx ↦ ?_)
    (by
      have hb := yTildePlus_bounds hB ht0 ht1 ⟨le_rfl, zero_le_one⟩
      linarith [hb.1])
    (by rw [yTildePlus_at_one hB ht0 ht1])
    (fun x hx ↦ radResidue_yTildePlus_nonpos hB ht0 ht1 hx)
  have hd2 := yTildePlus_hasDerivAt_second hB ht0 ht1 hx
  have hd1 : HasDerivAt (yTildePlus B t)
      (Real.sqrt 2 * deformedSlope (tildeBPlus B t) 1 1 (yTildePlus B t x)) x := by
    have h0 := hasDerivAt_yDeformed htB zero_lt_one zero_lt_one hεC hx.2.le
    rw [← yTildePlus_eq_yDeformed hB ht0 ht1 hx.2.le] at h0
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx.2] with w hw
    exact yTildePlus_eq_yDeformed hB ht0 ht1 hw.le
  exact ⟨hd1.deriv ▸ hd1, hd2.deriv ▸ hd2⟩

/-! ### 3. Derivative Bounds -/

/-- Upper bound `Δ = ((ỹ_+(1/4) - 1) / ((1/4) √2 B))²` on `heatDelta B t⁻¹`. -/
@[expose] noncomputable def deltaUpperBound (B t : ℝ) : ℝ :=
  ((yTildePlus B t (1 / 4) - 1) / ((1 / 4) * Real.sqrt 2 * B)) ^ 2

/-- Definitional unfolding of `deltaUpperBound`. -/
theorem deltaUpperBound_def (B t : ℝ) :
    deltaUpperBound B t = ((yTildePlus B t (1 / 4) - 1) / ((1 / 4) * Real.sqrt 2 * B)) ^ 2 := rfl

/-- Convexity and `yHeat ≤ yTildePlus` yield `heatDelta B t⁻¹ ≤ deltaUpperBound B t`. -/
theorem heatDelta_le_deltaUpperBound {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    heatDelta B t⁻¹ ≤ deltaUpperBound B t := by
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hconv := yHeat_convexOn hB hT
  have hd0 := yHeat_hasDerivWithinAt hB hT (x := 0) ⟨le_rfl, zero_le_one⟩
  rw [yHeat_zero hB hT, heatPoly_one, zero_add] at hd0
  have htend : Tendsto (fun h : ℝ ↦ h⁻¹ • (yHeat B t⁻¹ h - 1)) (𝓝[>] 0)
      (𝓝 (Real.sqrt 2 * B * Real.sqrt (heatDelta B t⁻¹))) := by
    have h0 := hasDerivWithinAt_iff_tendsto_slope.mp hd0
    have hslope_eq : slope (yHeat B t⁻¹) 0 = fun h : ℝ ↦ h⁻¹ • (yHeat B t⁻¹ h - 1) := by
      ext h; simp [slope, vsub_eq_sub, yHeat_zero hB hT]
    rw [hslope_eq] at h0
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1 \ {0}] 0 := by
      refine nhdsWithin_le_iff.mpr ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
      exact ⟨⟨hz.1.le, hz.2.le⟩, hz.1.ne'⟩
    exact h0.mono_left hnhds
  have hq_mem : (1 / 4 : ℝ) ∈ Icc 0 1 := by norm_num
  have hsec_bound : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h⁻¹ • (yHeat B t⁻¹ h - 1) ≤ (yHeat B t⁻¹ (1 / 4) - 1) / (1 / 4) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with h hh
    have h1 : 0 ≤ 1 - 4 * h := by linarith [hh.2]
    have h2 : 0 ≤ 4 * h := by linarith [hh.1]
    have hcomb := hconv.2 ⟨le_rfl, zero_le_one⟩ hq_mem h1 h2 (by ring)
    simp only [yHeat_zero hB hT, smul_eq_mul] at hcomb ⊢
    rw [show (1 - 4 * h) * 0 + 4 * h * (1 / 4 : ℝ) = h by ring] at hcomb
    rw [inv_mul_le_iff₀ hh.1]
    have h4 : h * ((yHeat B t⁻¹ (1 / 4) - 1) / (1 / 4)) =
        (4 * h) * (yHeat B t⁻¹ (1 / 4) - 1) := by ring
    linarith
  have hslope : Real.sqrt 2 * B * Real.sqrt (heatDelta B t⁻¹) ≤
      (yHeat B t⁻¹ (1 / 4) - 1) / (1 / 4) :=
    le_of_tendsto htend hsec_bound
  have hy_ub : yHeat B t⁻¹ (1 / 4) ≤ yTildePlus B t (1 / 4) :=
    yHeat_le_yTildePlus hB ht0 ht1 (1 / 4) hq_mem
  have hrt_le : Real.sqrt (heatDelta B t⁻¹) ≤
      (yTildePlus B t (1 / 4) - 1) / ((1 / 4) * Real.sqrt 2 * B) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (yHeat B t⁻¹ (1 / 4) - 1) / (1 / 4) * ((1 / 4) * Real.sqrt 2 * B) =
      (yHeat B t⁻¹ (1 / 4) - 1) * (Real.sqrt 2 * B) by ring]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
  rwa [Real.sq_sqrt (heatDelta_pos hB hT).le] at hsq

/-- Exponential upper bound on `deltaUpperBound B t` from Proposition 3.2. -/
theorem deltaUpperBound_le {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    deltaUpperBound B t ≤
      15 / (B ^ 2 * (Real.exp (3 * B) - 1) ^ 2) * (1 + 1 / (Real.exp (3 * B) - 1)) ^ 2 := by
  have hq_mem : (1 / 4 : ℝ) ∈ Icc 0 1 := by norm_num
  obtain ⟨hy0_gt1, hy0_le, _⟩ := yTildePlus_bounds hB ht0 ht1 hq_mem
  set Y := yTildePlus B t (1 / 4)
  have hY_gt1 : 1 < Y := lt_of_lt_of_le hy0_gt1 hy0_le
  have hY_pos : 0 < Y := zero_lt_one.trans hY_gt1
  obtain ⟨_, hZ_eq⟩ := yTildePlus_rpow_three_halves_eq hB ht0 ht1 (x := 1 / 4) (by norm_num)
  set Z := Y ^ ((3 : ℝ) / 2)
  have hZ_sq : Z ^ 2 = Y ^ 3 := by
    dsimp [Z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]; norm_num
  have hY3_fac : Y ^ 3 - 1 = (Y - 1) * (Y ^ 2 + Y + 1) := by ring
  have hY_sub : Y - 1 ≤ (Z - 1) * (2 + (Z - 1)) / 3 := by
    have hZ_fac : Z ^ 2 - 1 = (Z - 1) * (2 + (Z - 1)) := by ring
    nlinarith [sq_nonneg (Y - 1)]
  have hs0 : 0 < t ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
  have hs1 : t ^ ((3 : ℝ) / 2) < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
  have hart_pos : 0 < Real.artanh (t ^ ((3 : ℝ) / 2)) :=
    lt_of_lt_of_le hs0 (Real.self_le_artanh hs0.le hs1)
  have hc94 : 3 < (9 / 4 : ℝ) * Real.sqrt 2 := by
    have hsq94 : (3 : ℝ) ^ 2 < ((9 / 4 : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have h3B_lt : 3 * B <
      2 * (Real.artanh (t ^ ((3 : ℝ) / 2)) +
        (3 / 2) * Real.sqrt 2 * tildeBPlus B t * (1 - 1 / 4)) := by
    have htB := lt_tildeBPlus hB ht0 ht1
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  have heB_pos : 0 < Real.exp (3 * B) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hZ_sub_le : Z - 1 ≤ 2 / (Real.exp (3 * B) - 1) := by
    rw [hZ_eq, add_sub_cancel_left]
    exact div_le_div_of_nonneg_left zero_le_two heB_pos (by linarith [Real.exp_lt_exp.mpr h3B_lt])
  have hZ_sub_nonneg : 0 ≤ Z - 1 := by
    rw [hZ_eq, add_sub_cancel_left]
    exact div_nonneg zero_le_two (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))).le
  have hY_sub_le : Y - 1 ≤
      (4 / 3) * (1 / (Real.exp (3 * B) - 1)) * (1 + 1 / (Real.exp (3 * B) - 1)) := by
    calc Y - 1
        ≤ (Z - 1) * (2 + (Z - 1)) / 3 := hY_sub
      _ ≤ (2 / (Real.exp (3 * B) - 1)) * (2 + 2 / (Real.exp (3 * B) - 1)) / 3 := by
          gcongr
      _ = _ := by ring
  have hdiv_le : (Y - 1) / ((1 / 4) * Real.sqrt 2 * B) ≤
      (16 / 3) / (Real.sqrt 2 * B) *
        (1 / (Real.exp (3 * B) - 1)) * (1 + 1 / (Real.exp (3 * B) - 1)) := by
    rw [div_le_iff₀ (by positivity)]
    calc Y - 1
        ≤ (4 / 3) * (1 / (Real.exp (3 * B) - 1)) * (1 + 1 / (Real.exp (3 * B) - 1)) := hY_sub_le
      _ = (16 / 3) / (Real.sqrt 2 * B) *
            (1 / (Real.exp (3 * B) - 1)) * (1 + 1 / (Real.exp (3 * B) - 1)) *
            ((1 / 4) * Real.sqrt 2 * B) := by
          field_simp [hB.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']; ring
  have hsq := pow_le_pow_left₀ (div_nonneg (by linarith) (by positivity)) hdiv_le 2
  rw [deltaUpperBound_def]
  refine hsq.trans ?_
  have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hfac : ((16 / 3) / (Real.sqrt 2 * B) *
      (1 / (Real.exp (3 * B) - 1)) * (1 + 1 / (Real.exp (3 * B) - 1))) ^ 2 =
      (128 / 9) / (B ^ 2 * (Real.exp (3 * B) - 1) ^ 2) *
        (1 + 1 / (Real.exp (3 * B) - 1)) ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, mul_pow, hrt2]
    field_simp [hB.ne', heB_pos.ne']; ring
  rw [hfac]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (sq_nonneg _)

/-- **Proposition 3.2**: two-sided bounds on the
excess slope `yHeat'(1) - √2 B √(T^5 - 5T + 4)` at `x = 1`. -/
theorem deriv_yHeat_at_one_bounds {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    let T := t⁻¹
    let d1 := Real.sqrt 2 * B * Real.sqrt (heatPoly T + heatDelta B T)
    let d0 := Real.sqrt 2 * B * Real.sqrt (T ^ 5 - 5 * T + 4)
    0 ≤ d1 - d0 ∧
    d1 - d0 ≤ Real.sqrt 2 * B * heatDelta B T / (2 * Real.sqrt (T ^ 5 - 5 * T + 4)) ∧
    d1 - d0 ≤ 11 * (1 + 1 / (Real.exp (3 * B) - 1)) ^ 2 /
      (B * (Real.exp (3 * B) - 1) ^ 2 * Real.sqrt (T ^ 5 - 5 * T + 4)) := by
  intro T d1 d0
  have hT : 1 < T := (one_lt_inv₀ ht0).mpr ht1
  have hP : 0 < T ^ 5 - 5 * T + 4 := by
    rw [← heatPoly_def]; exact heatPoly_pos_of_one_lt hT
  have hδ : 0 < heatDelta B T := heatDelta_pos hB hT
  have hP_eq : heatPoly T = T ^ 5 - 5 * T + 4 := heatPoly_def T
  have hrt_lt : Real.sqrt (T ^ 5 - 5 * T + 4) < Real.sqrt (heatPoly T + heatDelta B T) :=
    Real.sqrt_lt_sqrt hP.le (by linarith)
  have hsum_pos : 0 < Real.sqrt (heatPoly T + heatDelta B T) + Real.sqrt (T ^ 5 - 5 * T + 4) := by
    linarith [Real.sqrt_pos.mpr hP]
  have hdiff_eq : Real.sqrt (heatPoly T + heatDelta B T) - Real.sqrt (T ^ 5 - 5 * T + 4) =
      heatDelta B T /
        (Real.sqrt (heatPoly T + heatDelta B T) + Real.sqrt (T ^ 5 - 5 * T + 4)) := by
    rw [eq_div_iff hsum_pos.ne']
    have h1 := Real.sq_sqrt (by linarith : 0 ≤ heatPoly T + heatDelta B T)
    have h2 := Real.sq_sqrt hP.le
    nlinarith
  have hstep1 :
      d1 - d0 ≤ Real.sqrt 2 * B * heatDelta B T / (2 * Real.sqrt (T ^ 5 - 5 * T + 4)) := by
    dsimp [d1, d0]
    rw [← mul_sub, hdiff_eq, mul_div_assoc']
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hδ_ub : heatDelta B T ≤
      15 / (B ^ 2 * (Real.exp (3 * B) - 1) ^ 2) * (1 + 1 / (Real.exp (3 * B) - 1)) ^ 2 :=
    (heatDelta_le_deltaUpperBound hB ht0 ht1).trans (deltaUpperBound_le hB ht0 ht1)
  have hc11 : Real.sqrt 2 * 15 / 2 ≤ 11 := by
    have : (Real.sqrt 2 * 15 / 2) ^ 2 ≤ 11 ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have heB_pos : 0 < Real.exp (3 * B) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  refine ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left hrt_lt.le (by positivity)),
    hstep1, hstep1.trans ?_⟩
  calc Real.sqrt 2 * B * heatDelta B T / (2 * Real.sqrt (T ^ 5 - 5 * T + 4))
      ≤ Real.sqrt 2 * B *
          (15 / (B ^ 2 * (Real.exp (3 * B) - 1) ^ 2) * (1 + 1 / (Real.exp (3 * B) - 1)) ^ 2) /
          (2 * Real.sqrt (T ^ 5 - 5 * T + 4)) := by gcongr
    _ = (Real.sqrt 2 * 15 / 2) * (1 + 1 / (Real.exp (3 * B) - 1)) ^ 2 /
          (B * (Real.exp (3 * B) - 1) ^ 2 * Real.sqrt (T ^ 5 - 5 * T + 4)) := by
        field_simp [hB.ne', heB_pos.ne', (Real.sqrt_pos.mpr hP).ne']
    _ ≤ _ := by gcongr

/-- Explicit exponential bound `deltaUpperBound B t ≤ 100 * B ^ (-2) * exp(-6 B)` for
`1/3 ≤ B`. -/
theorem deltaUpperBound_le_hundred_mul_exp {B t : ℝ} (hB : 1 / 3 ≤ B) (ht0 : 0 < t) (ht1 : t < 1) :
    deltaUpperBound B t ≤ 100 * B ^ (-2 : ℝ) * Real.exp (-6 * B) := by
  have hB_pos : 0 < B := by linarith
  have he1 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have he3B : (8 : ℝ) / 3 ≤ Real.exp (3 * B) :=
    he1.trans (Real.exp_le_exp.mpr (by linarith))
  have he_sub : (5 : ℝ) / 8 * Real.exp (3 * B) ≤ Real.exp (3 * B) - 1 := by linarith
  have he_sub_pos : 0 < Real.exp (3 * B) - 1 := by linarith
  have hfac_le : 1 + 1 / (Real.exp (3 * B) - 1) ≤ 8 / 5 := by
    have : 1 / (Real.exp (3 * B) - 1) ≤ 3 / 5 := by
      rw [div_le_iff₀ he_sub_pos]; linarith
    linarith
  have hB2 : B ^ (-2 : ℝ) = (B ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg hB_pos.le, Real.rpow_ofNat]
  have he6 : Real.exp (-6 * B) = (Real.exp (3 * B) ^ 2)⁻¹ := by
    rw [show -6 * B = -(3 * B + 3 * B) by ring, Real.exp_neg, Real.exp_add, sq]
  refine (deltaUpperBound_le hB_pos ht0 ht1).trans ?_
  rw [hB2, he6]
  calc 15 / (B ^ 2 * (Real.exp (3 * B) - 1) ^ 2) * (1 + 1 / (Real.exp (3 * B) - 1)) ^ 2
      ≤ 15 / (B ^ 2 * ((5 / 8) * Real.exp (3 * B)) ^ 2) * (8 / 5) ^ 2 := by gcongr
    _ = (15 * (8 / 5) ^ 4) * (B ^ 2)⁻¹ * (Real.exp (3 * B) ^ 2)⁻¹ := by
        field_simp [hB_pos.ne', (Real.exp_pos (3 * B)).ne']
    _ ≤ 100 * (B ^ 2)⁻¹ * (Real.exp (3 * B) ^ 2)⁻¹ := by
        have hconst : (15 : ℝ) * (8 / 5) ^ 4 ≤ 100 := by norm_num
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)

/-- Explicit exponential bound `heatDelta B t⁻¹ ≤ 100 * B ^ (-2) * exp(-6 B)` for `1/3 ≤ B`
(line 737). -/
theorem heatDelta_le_hundred_mul_exp {B t : ℝ} (hB : 1 / 3 ≤ B) (ht0 : 0 < t) (ht1 : t < 1) :
    heatDelta B t⁻¹ ≤ 100 * B ^ (-2 : ℝ) * Real.exp (-6 * B) :=
  (heatDelta_le_deltaUpperBound (by linarith) ht0 ht1).trans
    (deltaUpperBound_le_hundred_mul_exp hB ht0 ht1)

end Papers.arxiv_2311_04065
