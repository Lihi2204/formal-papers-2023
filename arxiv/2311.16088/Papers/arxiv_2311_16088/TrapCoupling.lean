module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16088.GrowthRate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Long-Range First-Passage Percolation on the Torus: Trap Coupling and Janson Reweighting

This module builds on `Papers.«arxiv-2311.16088».GrowthRate` to formalize in Lean with standard
Lean axioms Janson's exponential conditioning transform and the star-minimum trap-coupling identity
from Section 3.2 (`sec:floodlb`) of Remco van der Hofstad and Bas Lodewijks, *Long-range
first-passage percolation on the torus*, `arXiv:2311.16088`:

1. **Janson's exponential conditioning transform**: `jansonCondExpMap`, its monotonicity,
   derivative formula, range characterization, measurability, and Janson's Lemma 2.1 distortion
   lower bound `janson_distortion_bound`.
2. **Star-minimum conditioning and edge-configuration reweighting**: `starCompl`, `starMinWeight`,
   `starRate`, `exists_starRate_lower_bound`, `trapEvent`, `reweightEdges`, and measurability /
   continuity lemmas.
3. **Janson star-coupling measure identity**: 1D-Jacobian conditional coupling on star
   coordinates yielding `measureReal_trapEvent`, `sum_measureReal_trapEvent`, and
   `measureReal_trapEvent_and_mem`.

## Main declarations

* `Papers.«arxiv-2311.16088».jansonCondExpMap`,
  `Papers.«arxiv-2311.16088».janson_distortion_bound`
* `Papers.«arxiv-2311.16088».starCompl`, `Papers.«arxiv-2311.16088».starMinWeight`,
  `Papers.«arxiv-2311.16088».starRate`, `Papers.«arxiv-2311.16088».exists_starRate_lower_bound`,
  `Papers.«arxiv-2311.16088».trapEvent`, `Papers.«arxiv-2311.16088».reweightEdges`
* `Papers.«arxiv-2311.16088».measureReal_trapEvent`,
  `Papers.«arxiv-2311.16088».sum_measureReal_trapEvent`,
  `Papers.«arxiv-2311.16088».measureReal_trapEvent_and_mem`

## Source correspondence

* Section 3.2 (`sec:floodlb`, `eq:mui`, `eq:Tboundrad`, `eq:implied2`):
  `jansonCondExpMap`, `janson_distortion_bound`, `starMinWeight`, `starRate`,
  `exists_starRate_lower_bound`, `trapEvent`, `reweightEdges`, `measureReal_trapEvent`,
  `sum_measureReal_trapEvent`, and `measureReal_trapEvent_and_mem`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2311_16088

namespace Papers.arxiv_2311_16088

/-! ### 1. Janson's Exponential Conditioning Transform -/

/-- Janson's exponential conditioning transform
`f(x) = -(1/μ) log(e^{-bμ} + (1 - e^{-bμ}) e^{-μx})` mapping an unconditioned `Exp(μ)` variable
to `(Exp(μ) | ≤ b)`. -/
noncomputable def jansonCondExpMap (μ b x : ℝ) : ℝ :=
  -(1 / μ) * Real.log (Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * x))

theorem jansonCondExpMap_def (μ b x : ℝ) :
    jansonCondExpMap μ b x =
      -(1 / μ) * Real.log (Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * x)) := by
  rfl

@[simp] theorem jansonCondExpMap_zero (μ b : ℝ) : jansonCondExpMap μ b 0 = 0 := by
  simp [jansonCondExpMap]

theorem measurable_jansonCondExpMap (μ b : ℝ) : Measurable (jansonCondExpMap μ b) := by
  unfold jansonCondExpMap
  exact measurable_const.mul
    (Real.measurable_log.comp (measurable_const.add
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))))

private lemma jansonDenom_pos {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b) (x : ℝ) :
    0 < Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * x) := by
  have h1 : Real.exp (-b * μ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h2 : 0 < (1 - Real.exp (-b * μ)) * Real.exp (-μ * x) :=
    mul_pos (sub_pos.mpr h1) (Real.exp_pos _)
  linarith [Real.exp_pos (-b * μ)]

theorem jansonCondExpMap_pos {μ b x : ℝ} (hμ : 0 < μ) (hb : 0 < b) (hx : 0 < x) :
    0 < jansonCondExpMap μ b x := by
  have h1 : Real.exp (-b * μ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hex : Real.exp (-μ * x) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hD_lt : Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * x) < 1 := by
    have := mul_lt_of_lt_one_right (sub_pos.mpr h1) hex
    linarith
  have hlog : Real.log (Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * x)) < 0 :=
    Real.log_neg (jansonDenom_pos hμ hb x) hD_lt
  rw [jansonCondExpMap_def, neg_mul, neg_pos]
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr hμ) hlog

theorem jansonCondExpMap_nonneg {μ b x : ℝ} (hμ : 0 < μ) (hb : 0 < b) (hx : 0 ≤ x) :
    0 ≤ jansonCondExpMap μ b x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact (jansonCondExpMap_pos hμ hb hpos).le

theorem jansonCondExpMap_lt {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b) (x : ℝ) :
    jansonCondExpMap μ b x < b := by
  have h1 : Real.exp (-b * μ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hD_gt : Real.exp (-b * μ) <
      Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * x) := by
    linarith [mul_pos (sub_pos.mpr h1) (Real.exp_pos (-μ * x))]
  have hlog : -b * μ <
      Real.log (Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * x)) := by
    calc -b * μ = Real.log (Real.exp (-b * μ)) := (Real.log_exp _).symm
      _ < Real.log (Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * x)) :=
          Real.log_lt_log (Real.exp_pos _) hD_gt
  rw [jansonCondExpMap_def]
  have hlt : -(1 / μ) * Real.log
      (Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * x)) <
      -(1 / μ) * (-b * μ) := by
    nlinarith [one_div_pos.mpr hμ]
  refine hlt.trans_eq ?_
  field_simp [hμ.ne']

theorem hasDerivAt_jansonCondExpMap {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (jansonCondExpMap μ b)
      ((1 - Real.exp (-b * μ)) * Real.exp (-μ * x) *
        Real.exp (μ * jansonCondExpMap μ b x)) x := by
  let D : ℝ → ℝ := fun t ↦ Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * t)
  have hD_pos : D x ≠ 0 := (jansonDenom_pos hμ hb x).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ -μ * t) (-μ) x := by
    simpa using (hasDerivAt_id x).const_mul (-μ)
  have hD : HasDerivAt D ((1 - Real.exp (-b * μ)) * (Real.exp (-μ * x) * (-μ))) x := by
    have hexp := ((Real.hasDerivAt_exp _).comp x hlin).const_mul (1 - Real.exp (-b * μ))
    simpa [D] using hexp.const_add (Real.exp (-b * μ))
  have hlog : HasDerivAt (fun t ↦ -(1 / μ) * Real.log (D t))
      (-(1 / μ) * (((1 - Real.exp (-b * μ)) * (Real.exp (-μ * x) * (-μ))) / D x)) x :=
    (hD.log hD_pos).const_mul (-(1 / μ))
  have hexp_eq : Real.exp (μ * jansonCondExpMap μ b x) = (D x)⁻¹ := by
    have hmul : μ * jansonCondExpMap μ b x = -Real.log (D x) := by
      dsimp [jansonCondExpMap, D]
      field_simp [hμ.ne']
    rw [hmul, Real.exp_neg, Real.exp_log (jansonDenom_pos hμ hb x)]
  refine hlog.congr_deriv ?_
  rw [hexp_eq]
  field_simp [hμ.ne']

theorem continuous_jansonCondExpMap {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b) :
    Continuous (jansonCondExpMap μ b) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_jansonCondExpMap hμ hb x).continuousAt

theorem strictMono_jansonCondExpMap {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b) :
    StrictMono (jansonCondExpMap μ b) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_jansonCondExpMap hμ hb x).deriv]
  have h1 : Real.exp (-b * μ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact mul_pos (mul_pos (sub_pos.mpr h1) (Real.exp_pos _)) (Real.exp_pos _)

theorem image_Ioi_jansonCondExpMap {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b) :
    jansonCondExpMap μ b '' Ioi 0 = Ioo 0 b := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨jansonCondExpMap_pos hμ hb hx, jansonCondExpMap_lt hμ hb x⟩
  · rintro ⟨hy0, hyb⟩
    have h1 : Real.exp (-b * μ) < Real.exp (-μ * y) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have h2 : Real.exp (-μ * y) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h3 : Real.exp (-b * μ) < 1 := h1.trans h2
    let q : ℝ := (Real.exp (-μ * y) - Real.exp (-b * μ)) / (1 - Real.exp (-b * μ))
    have hq_pos : 0 < q := div_pos (sub_pos.mpr h1) (sub_pos.mpr h3)
    have hq_lt : q < 1 := (div_lt_one (sub_pos.mpr h3)).mpr (by linarith)
    refine ⟨-(1 / μ) * Real.log q, ?_, ?_⟩
    · rw [Set.mem_Ioi, neg_mul, neg_pos]
      exact mul_neg_of_pos_of_neg (one_div_pos.mpr hμ) (Real.log_neg hq_pos hq_lt)
    · have hexp_x : Real.exp (-μ * (-(1 / μ) * Real.log q)) = q := by
        have harg : -μ * (-(1 / μ) * Real.log q) = Real.log q := by field_simp [hμ.ne']
        rw [harg, Real.exp_log hq_pos]
      rw [jansonCondExpMap_def, hexp_x]
      have hD : Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * q = Real.exp (-μ * y) := by
        dsimp [q]; rw [mul_div_cancel₀ _ (sub_pos.mpr h3).ne']; ring
      rw [hD, Real.log_exp]
      field_simp [hμ.ne']

private lemma one_lt_exp_half_mul_one_sub_exp_neg_one :
    (1 : ℝ) < Real.exp (1 / 2 : ℝ) * (1 - Real.exp (-1 : ℝ)) := by
  have he1 : (169 : ℝ) / 64 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hh_sq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hh_gt : (13 : ℝ) / 8 < Real.exp (1 / 2 : ℝ) := by
    by_contra! hle
    have := mul_le_mul hle hle (Real.exp_pos _).le (by norm_num)
    linarith
  have h_eq : Real.exp (1 / 2 : ℝ) * (1 - Real.exp (-1 : ℝ)) =
      Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [mul_sub, mul_one, Real.exp_neg, ← hh_sq, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  rw [h_eq, lt_sub_iff_add_lt]
  have hinv_lt : (Real.exp (1 / 2 : ℝ))⁻¹ < 8 / 13 := by
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 8 / 13)]
    linarith
  linarith

/-- Janson's Lemma 2.1 distortion bound: for `0 < μ`, `0 < b`, `1/2 ≤ θ < 1` with
`2 / (1 - θ) ≤ b * μ`, if `0 < x` and `jansonCondExpMap μ b x ≤ θ * x`, then
`b / θ - 1 / μ < x`. -/
theorem janson_distortion_bound {μ b θ x : ℝ} (hμ : 0 < μ) (hb : 0 < b)
    (hθ_lo : 1 / 2 ≤ θ) (hθ_hi : θ < 1) (hbμ : 2 / (1 - θ) ≤ b * μ)
    (hx : 0 < x) (hfx : jansonCondExpMap μ b x ≤ θ * x) :
    b / θ - 1 / μ < x := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ_lo
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_hi
  have hbμ_gt : 2 < b * μ := lt_of_lt_of_le (by
    rw [lt_div_iff₀ h1θ_pos]; linarith) hbμ
  let u₀ : ℝ := b / θ - 1 / μ
  have hu₀_pos : 0 < u₀ := by
    dsimp [u₀]
    have hmul : 1 < b * μ / θ := by
      have : 2 < b * μ / θ := lt_of_lt_of_le hbμ_gt (le_div_self (by positivity) hθ_pos hθ_hi.le)
      linarith
    have heq : b / θ - 1 / μ = (b * μ / θ - 1) / μ := by field_simp [hμ.ne', hθ_pos.ne']
    rw [heq]
    exact div_pos (sub_pos.mpr hmul) hμ
  have h_exp_gap : Real.exp (-b * μ) < Real.exp (-θ * μ * u₀) - Real.exp (-μ * u₀) := by
    have h1 : -θ * μ * u₀ = -b * μ + θ := by
      dsimp [u₀]; field_simp [hμ.ne', hθ_pos.ne']; ring
    have h2 : -μ * u₀ = (-b * μ + θ) - (b * μ * ((1 - θ) / θ) - (1 - θ)) := by
      dsimp [u₀]; field_simp [hμ.ne', hθ_pos.ne']; ring
    have hgap_ge : 1 < b * μ * ((1 - θ) / θ) - (1 - θ) := by
      have h_bμ1 : 2 ≤ b * μ * (1 - θ) := (div_le_iff₀ h1θ_pos).mp hbμ
      have h_bμ2 : 2 < b * μ * ((1 - θ) / θ) := by
        rw [mul_div_assoc', lt_div_iff₀ hθ_pos]
        have : 2 * θ < 2 := by linarith
        linarith
      linarith
    have hfactor : Real.exp (-θ * μ * u₀) - Real.exp (-μ * u₀) =
        Real.exp (-b * μ) *
          (Real.exp θ * (1 - Real.exp (-(b * μ * ((1 - θ) / θ) - (1 - θ))))) := by
      have h2' : -μ * u₀ = -b * μ + (θ + -(b * μ * ((1 - θ) / θ) - (1 - θ))) := by
        rw [h2]; ring
      rw [h1, h2', Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    have hbig : 1 < Real.exp θ * (1 - Real.exp (-(b * μ * ((1 - θ) / θ) - (1 - θ)))) := by
      have hexp_θ : Real.exp (1 / 2 : ℝ) ≤ Real.exp θ := Real.exp_le_exp.mpr hθ_lo
      have hexp_tail : Real.exp (-(b * μ * ((1 - θ) / θ) - (1 - θ))) ≤ Real.exp (-1 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_neg1_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      refine lt_of_lt_of_le one_lt_exp_half_mul_one_sub_exp_neg_one ?_
      exact mul_le_mul hexp_θ (by linarith) (by linarith) (Real.exp_pos θ).le
    rw [hfactor]
    exact lt_mul_of_one_lt_right (Real.exp_pos _) hbig
  have hfu₀ : θ * u₀ < jansonCondExpMap μ b u₀ := by
    have hD_lt : Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * u₀) <
        Real.exp (-θ * μ * u₀) := by
      have hpos_e : 0 < Real.exp (-b * μ) * Real.exp (-μ * u₀) :=
        mul_pos (Real.exp_pos _) (Real.exp_pos _)
      linarith
    have hlog_lt : Real.log (Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * u₀)) <
        -θ * μ * u₀ := by
      rw [← Real.log_exp (-θ * μ * u₀)]
      exact Real.log_lt_log (jansonDenom_pos hμ hb u₀) hD_lt
    rw [jansonCondExpMap_def]
    have hlt := mul_lt_mul_of_neg_left hlog_lt (neg_lt_zero.mpr (one_div_pos.mpr hμ))
    refine lt_of_eq_of_lt ?_ hlt
    field_simp [hμ.ne']
  by_contra! hx_le
  rcases eq_or_lt_of_le hx_le with rfl | hx_lt
  · linarith
  · let f' : ℝ → ℝ := fun t ↦
      (1 - Real.exp (-b * μ)) * Real.exp (-μ * t) * Real.exp (μ * jansonCondExpMap μ b t)
    have hf'_anti : StrictAnti f' := by
      intro a c hac
      have h1 : Real.exp (-b * μ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hf'_eq : ∀ t, f' t = (1 - Real.exp (-b * μ)) /
          (Real.exp (μ * t - b * μ) + (1 - Real.exp (-b * μ))) := fun t ↦ by
        let D := Real.exp (-b * μ) + (1 - Real.exp (-b * μ)) * Real.exp (-μ * t)
        have hD_pos : 0 < D := jansonDenom_pos hμ hb t
        have hexp_f : Real.exp (μ * jansonCondExpMap μ b t) = D⁻¹ := by
          have : μ * jansonCondExpMap μ b t = -Real.log D := by
            dsimp [jansonCondExpMap, D]; field_simp [hμ.ne']
          rw [this, Real.exp_neg, Real.exp_log hD_pos]
        dsimp [f']
        rw [hexp_f, ← div_eq_mul_inv]
        have hmul :
            (Real.exp (μ * t - b * μ) + (1 - Real.exp (-b * μ))) * Real.exp (-μ * t) = D := by
          rw [add_mul, ← Real.exp_add, show μ * t - b * μ + -μ * t = -b * μ by ring]
        rw [← hmul, mul_div_mul_right _ _ (Real.exp_pos (-μ * t)).ne']
      rw [hf'_eq a, hf'_eq c]
      refine div_lt_div_of_pos_left (sub_pos.mpr h1) ?_ ?_
      · linarith [Real.exp_pos (μ * a - b * μ), sub_pos.mpr h1]
      · linarith [Real.exp_lt_exp.mpr (by nlinarith : μ * a - b * μ < μ * c - b * μ)]
    have hcont : ∀ a c : ℝ, a ≤ c → ContinuousOn (jansonCondExpMap μ b) (Icc a c) :=
      fun _ _ _ ↦ (continuous_jansonCondExpMap hμ hb).continuousOn
    obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (jansonCondExpMap μ b) f' hx
      (hcont 0 x hx.le) fun t _ ↦ hasDerivAt_jansonCondExpMap hμ hb t
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (jansonCondExpMap μ b) f' hx_lt
      (hcont x u₀ hx_lt.le) fun t _ ↦ hasDerivAt_jansonCondExpMap hμ hb t
    have hc₁_le : f' c₁ ≤ θ := by
      rw [hc₁_eq, jansonCondExpMap_zero, sub_zero, sub_zero, div_le_iff₀ hx]
      exact hfx
    have hc₂_gt : θ < f' c₂ := by
      rw [hc₂_eq, lt_div_iff₀ (sub_pos.mpr hx_lt)]
      linarith
    have hc₁_lt_c₂ : c₁ < c₂ := hc₁_mem.2.trans hc₂_mem.1
    linarith [hf'_anti hc₁_lt_c₂]

/-! ### 2. Star-Minimum Conditioning and Edge-Configuration Reweighting -/

/-- Complement of the image of `u : Fin nA ↪ DiscreteTorus d m` inside `DiscreteTorus d m`. -/
def starCompl {d m nA : ℕ} [NeZero m] (u : Fin nA ↪ DiscreteTorus d m) :
    Finset (DiscreteTorus d m) :=
  Finset.univ \ Finset.univ.map u

theorem starCompl_def {d m nA : ℕ} [NeZero m] (u : Fin nA ↪ DiscreteTorus d m) :
    starCompl u = Finset.univ \ Finset.univ.map u := by rfl

theorem starCompl_nonempty_of_lt {d m nA : ℕ} [NeZero m] (u : Fin nA ↪ DiscreteTorus d m)
    (hn : nA < m ^ d) : (starCompl u).Nonempty := by
  rw [starCompl_def, ← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, card_discreteTorus, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

theorem u_ne_starCompl {d m nA : ℕ} [NeZero m] (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA)
    {w : DiscreteTorus d m} (hw : w ∈ starCompl u) : u i ≠ w := fun h ↦
  (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- Continuity of `E ↦ pairWeight p α E x y`. -/
theorem continuous_pairWeight {d m : ℕ} (p : ℝ≥0∞) (α : ℝ) (x y : DiscreteTorus d m) :
    Continuous (fun E : TorusEdge d m → ℝ ↦ pairWeight p α E x y) := by
  by_cases h : x = y
  · subst h; simpa [pairWeight_self] using continuous_const
  · simp_rw [pairWeight_of_ne p α _ h, edgeWeight_def]
    exact continuous_const.mul (continuous_apply (mkTorusEdge h))

/-- Minimum edge weight `U_i = \min_{w ∈ B} T_{u_i, w}` from `u_i` to `B = Aᶜ`
(`0` if `B` is empty). -/
noncomputable def starMinWeight {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA) : ℝ :=
  if hB : (starCompl u).Nonempty then (starCompl u).inf' hB fun w ↦ pairWeight p α E (u i) w
  else 0

theorem starMinWeight_def {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (hB : (starCompl u).Nonempty) (i : Fin nA) :
    starMinWeight p α E u i = (starCompl u).inf' hB fun w ↦ pairWeight p α E (u i) w := by
  simp [starMinWeight, hB]

theorem starMinWeight_nonneg {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ) {E : TorusEdge d m → ℝ}
    (hE : ∀ e, 0 ≤ E e) (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA) :
    0 ≤ starMinWeight p α E u i := by
  by_cases hB : (starCompl u).Nonempty
  · rw [starMinWeight_def p α E u hB i]
    exact Finset.le_inf' _ _ fun w _ ↦ pairWeight_nonneg hE (u i) w
  · simp [starMinWeight, hB]

theorem starMinWeight_le_pairWeight {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA)
    {w : DiscreteTorus d m} (hw : w ∈ starCompl u) :
    starMinWeight p α E u i ≤ pairWeight p α E (u i) w := by
  have hB : (starCompl u).Nonempty := ⟨w, hw⟩
  rw [starMinWeight_def p α E u hB i]
  exact Finset.inf'_le _ hw

theorem continuous_starMinWeight {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA) :
    Continuous (fun E : TorusEdge d m → ℝ ↦ starMinWeight p α E u i) := by
  by_cases hB : (starCompl u).Nonempty
  · simp_rw [starMinWeight_def p α _ u hB i]
    exact Continuous.finset_inf'_apply hB fun w _ ↦ continuous_pairWeight p α (u i) w
  · simpa [starMinWeight, hB] using continuous_const

theorem measurable_starMinWeight {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA) :
    Measurable (fun E : TorusEdge d m → ℝ ↦ starMinWeight p α E u i) := by
  by_cases hB : (starCompl u).Nonempty
  · have heq : (fun E : TorusEdge d m → ℝ ↦ starMinWeight p α E u i) =
        fun E ↦ ⨅ w : ↥(starCompl u), pairWeight p α E (u i) w.1 := by
      ext E
      rw [starMinWeight_def p α E u hB i]
      let _ : Nonempty ↥(starCompl u) := hB.to_subtype
      rw [← Finset.inf'_univ_eq_ciInf (fun w : ↥(starCompl u) ↦ pairWeight p α E (u i) w.1)]
      exact le_antisymm
        (Finset.le_inf' _ _ fun w _ ↦ Finset.inf'_le (fun v ↦ pairWeight p α E (u i) v) w.2)
        (Finset.le_inf' _ _ fun w hw ↦
          Finset.inf'_le (fun v : ↥(starCompl u) ↦ pairWeight p α E (u i) v.1)
            (Finset.mem_univ ⟨w, hw⟩))
    rw [heq]
    refine Measurable.iInf fun w ↦ ?_
    simp_rw [pairWeight_of_ne p α _ (u_ne_starCompl u i w.2), edgeWeight_def]
    exact measurable_const.mul (measurable_pi_apply (mkTorusEdge (u_ne_starCompl u i w.2)))
  · simp [starMinWeight, hB]

/-- Total star rate `μ_i = ∑_{w ∈ B} ‖u_i - w‖_p^{-α}` for `i : Fin nA`. -/
noncomputable def starRate {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA) : ℝ :=
  ∑ w ∈ starCompl u, torusNorm p (u i - w) ^ (-α)

theorem starRate_def {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA) :
    starRate p α u i = ∑ w ∈ starCompl u, torusNorm p (u i - w) ^ (-α) := by rfl

theorem starRate_pos {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (hB : (starCompl u).Nonempty) (i : Fin nA) :
    0 < starRate p α u i := by
  obtain ⟨w₀, hw₀⟩ := hB
  have hne : u i - w₀ ≠ 0 := sub_ne_zero.mpr (u_ne_starCompl u i hw₀)
  rw [starRate_def]
  exact Finset.sum_pos' (fun w _ ↦ Real.rpow_nonneg (torusNorm_nonneg hp _) _)
    ⟨w₀, hw₀, Real.rpow_pos_of_pos (torusNorm_pos_of_ne_zero hp hne) _⟩

theorem starRate_le_torusRateSum {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA) :
    starRate p α u i ≤ torusRateSum d m p α := by
  rw [starRate_def, torusRateSum_eq_sum_erase p α (u i)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ Finset.mem_erase.mpr
    ⟨(u_ne_starCompl u i hw).symm, Finset.mem_univ w⟩) fun w _ _ ↦
    Real.rpow_nonneg (torusNorm_nonneg hp _) _

theorem starRate_eq_torusRateSum_sub {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA) :
    starRate p α u i = torusRateSum d m p α -
      ∑ w ∈ (Finset.univ.map u).erase (u i), torusNorm p (u i - w) ^ (-α) := by
  rw [starRate_def, torusRateSum_eq_sum_erase p α (u i)]
  have hunion : starCompl u ∪ (Finset.univ.map u).erase (u i) = Finset.univ.erase (u i) := by
    ext w
    simp only [starCompl_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro (hwA | ⟨hwi, -⟩)
      · exact ⟨fun h ↦ hwA (h ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩), trivial⟩
      · exact ⟨hwi, trivial⟩
    · rintro ⟨hwi, -⟩
      exact if hwA : w ∈ Finset.univ.map u then Or.inr ⟨hwi, hwA⟩ else Or.inl hwA
  have hdisj : Disjoint (starCompl u) ((Finset.univ.map u).erase (u i)) :=
    Finset.disjoint_left.mpr fun _ hw1 hw2 ↦
      (Finset.mem_sdiff.mp hw1).2 (Finset.mem_of_mem_erase hw2)
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_right]

/-- Uniform spatial lower bound on `starRate p α u i` (`eq:mui`). -/
theorem exists_starRate_lower_bound {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] {nA : ℕ} (u : Fin nA ↪ DiscreteTorus d m)
      (i : Fin nA),
      torusRateSum d m p α - C * ((nA - 1 : ℕ) : ℝ) ^ (1 - α / (d : ℝ)) ≤ starRate p α u i := by
  obtain ⟨C, hC_pos, hC⟩ := exists_subset_rate_sum_bound hd hp hα₀ hαd
  refine ⟨C, hC_pos, fun m _ nA u i ↦ ?_⟩
  rw [starRate_eq_torusRateSum_sub]
  let A : Finset (DiscreteTorus d m) := Finset.univ.map u
  let emb : DiscreteTorus d m ↪ DiscreteTorus d m := ⟨fun w ↦ u i - w, sub_right_injective⟩
  let W : Finset (DiscreteTorus d m) := (A.erase (u i)).map emb
  have h0W : (0 : DiscreteTorus d m) ∉ W := by
    intro h0
    obtain ⟨w, hw, hw0⟩ := Finset.mem_map.mp h0
    exact (Finset.mem_erase.mp hw).1 (sub_eq_zero.mp hw0).symm
  have hui : u i ∈ A := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hcard : W.card = nA - 1 := by
    rw [Finset.card_map, Finset.card_erase_of_mem hui, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hsum_eq : ∑ w ∈ A.erase (u i), torusNorm p (u i - w) ^ (-α) =
      ∑ x ∈ W, torusNorm p x ^ (-α) :=
    (Finset.sum_map (A.erase (u i)) emb fun x ↦ torusNorm p x ^ (-α)).symm
  linarith [hsum_eq ▸ hcard ▸ hC m W h0W]

/-- Disjoint trap event `E_k = {U_k > b, U_i ≤ b for all i < k}`. -/
def trapEvent {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (b : ℝ) (k : Fin nA) : Prop :=
  b < starMinWeight p α E u k ∧ ∀ i : Fin nA, i < k → starMinWeight p α E u i ≤ b

theorem trapEvent_iff {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ) (E : TorusEdge d m → ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (b : ℝ) (k : Fin nA) :
    trapEvent p α E u b k ↔
      b < starMinWeight p α E u k ∧ ∀ i : Fin nA, i < k → starMinWeight p α E u i ≤ b :=
  Iff.rfl

theorem measurableSet_trapEvent {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (b : ℝ) (k : Fin nA) :
    MeasurableSet {E : TorusEdge d m → ℝ | trapEvent p α E u b k} := by
  have hset : {E : TorusEdge d m → ℝ | trapEvent p α E u b k} =
      {E | b < starMinWeight p α E u k} ∩
        ⋂ i : Fin nA, if i < k then {E | starMinWeight p α E u i ≤ b} else Set.univ := by
    ext E
    simp [trapEvent_iff]
  rw [hset]
  refine (measurableSet_lt measurable_const (measurable_starMinWeight p α u k)).inter
    (MeasurableSet.iInter fun i ↦ ?_)
  split_ifs
  · exact measurableSet_le (measurable_starMinWeight p α u i) measurable_const
  · exact MeasurableSet.univ

theorem pairwiseDisjoint_trapEvent {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (b : ℝ) :
    Pairwise (Disjoint on fun k : Fin nA ↦ {E : TorusEdge d m → ℝ | trapEvent p α E u b k}) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro E h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact not_lt_of_ge (h2.2 k₁ hlt) h1.1
  · exact not_lt_of_ge (h1.2 k₂ hlt) h2.1

/-- Canonical star edge `{u_i, w}` for `i : Fin nA` and `w : ↥(starCompl u)`. -/
def starEdge {d m nA : ℕ} [NeZero m] (u : Fin nA ↪ DiscreteTorus d m) :
    (Fin nA × ↥(starCompl u)) ↪ TorusEdge d m where
  toFun iw := mkTorusEdge (u_ne_starCompl u iw.1 iw.2.2)
  inj' iw₁ iw₂ heq := by
    have hs : s(u iw₁.1, iw₁.2.1) = s(u iw₂.1, iw₂.2.1) := by
      simpa [mkTorusEdge_val] using congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (u.injective h1) (Subtype.ext h2)
    · exact absurd (h1 ▸ Finset.mem_map.mpr ⟨iw₁.1, Finset.mem_univ iw₁.1, rfl⟩)
        (Finset.mem_sdiff.mp iw₂.2.2).2

theorem starEdge_val {d m nA : ℕ} [NeZero m] (u : Fin nA ↪ DiscreteTorus d m) (i : Fin nA)
    (w : ↥(starCompl u)) : (starEdge u (i, w)).1 = s(u i, w.1) :=
  mkTorusEdge_val (u_ne_starCompl u i w.2)

/-- Predicate identifying edges incident to both a star center `u i` and `starCompl u`. -/
def isStarEdge {d m nA : ℕ} [NeZero m] (u : Fin nA ↪ DiscreteTorus d m)
    (e : TorusEdge d m) : Prop :=
  ∃ iw : Fin nA × ↥(starCompl u), starEdge u iw = e

theorem isStarEdge_iff {d m nA : ℕ} [NeZero m] (u : Fin nA ↪ DiscreteTorus d m)
    (e : TorusEdge d m) :
    isStarEdge u e ↔ ∃ iw : Fin nA × ↥(starCompl u), starEdge u iw = e := Iff.rfl

private instance instDecidablePredIsStarEdge {d m nA : ℕ} [NeZero m]
    (u : Fin nA ↪ DiscreteTorus d m) : DecidablePred (isStarEdge u) := fun e ↦
  decidable_of_iff (∃ iw : Fin nA × ↥(starCompl u), starEdge u iw = e) (isStarEdge_iff u e).symm

private noncomputable def starEdgeEquiv {d m nA : ℕ} [NeZero m] (u : Fin nA ↪ DiscreteTorus d m) :
    (Fin nA × ↥(starCompl u)) ⊕ {e : TorusEdge d m // ¬isStarEdge u e} ≃
      TorusEdge d m where
  toFun
    | Sum.inl iw => starEdge u iw
    | Sum.inr e => e.1
  invFun e := by
    classical
    exact if h : isStarEdge u e then Sum.inl (Classical.choose h) else Sum.inr ⟨e, h⟩
  left_inv
    | Sum.inl iw => by
      classical
      have h : isStarEdge u (starEdge u iw) := ⟨iw, rfl⟩
      dsimp; rw [dite_eq_left h]; congr 1
      exact (starEdge u).injective (Classical.choose_spec h)
    | Sum.inr e => by
      classical
      simp [e.2]
  right_inv e := by
    classical
    dsimp; split_ifs with h
    · exact Classical.choose_spec h
    · rfl

/-- Reweighted edge configuration `E'` obtained by mapping `U_i` to `f_i(U_i)` (`i < k`),
`U_k` to `U_k + b` (`i = k`), and preserving `U_i` (`i > k`) as well as all non-star edges. -/
noncomputable def reweightEdges {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (b : ℝ) (k : Fin nA) (E : TorusEdge d m → ℝ)
    (e : TorusEdge d m) : ℝ :=
  match (starEdgeEquiv u).symm e with
  | Sum.inl ⟨i, w⟩ =>
    let U := starMinWeight p α E u i
    let U' := if i < k then jansonCondExpMap (starRate p α u i) b U
      else if i = k then U + b else U
    E e + torusNorm p (u i - w.1) ^ (-α) * (U' - U)
  | Sum.inr _ => E e

theorem reweightEdges_starEdge {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (b : ℝ) (k : Fin nA) (E : TorusEdge d m → ℝ)
    (i : Fin nA) (w : ↥(starCompl u)) :
    reweightEdges p α u b k E (starEdge u (i, w)) =
      E (starEdge u (i, w)) + torusNorm p (u i - w.1) ^ (-α) *
        ((if i < k then jansonCondExpMap (starRate p α u i) b (starMinWeight p α E u i)
          else if i = k then starMinWeight p α E u i + b else starMinWeight p α E u i) -
          starMinWeight p α E u i) := by
  unfold reweightEdges
  rw [show (starEdgeEquiv u).symm (starEdge u (i, w)) = Sum.inl (i, w) from
    (starEdgeEquiv u).symm_apply_apply (Sum.inl (i, w))]

theorem reweightEdges_nonStar {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (b : ℝ) (k : Fin nA) (E : TorusEdge d m → ℝ)
    {e : TorusEdge d m} (he : ¬isStarEdge u e) :
    reweightEdges p α u b k E e = E e := by
  unfold reweightEdges
  rw [show (starEdgeEquiv u).symm e = Sum.inr ⟨e, he⟩ from
    (starEdgeEquiv u).symm_apply_apply (Sum.inr ⟨e, he⟩)]

theorem measurable_reweightEdges {d m nA : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (b : ℝ) (k : Fin nA) :
    Measurable (reweightEdges p α u b k : (TorusEdge d m → ℝ) → (TorusEdge d m → ℝ)) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  unfold reweightEdges
  cases (starEdgeEquiv u).symm e with
  | inl iw =>
    rcases iw with ⟨i, w⟩
    refine (measurable_pi_apply e).add (measurable_const.mul (Measurable.sub ?_
      (measurable_starMinWeight p α u i)))
    split_ifs
    · exact (measurable_jansonCondExpMap (starRate p α u i) b).comp
        (measurable_starMinWeight p α u i)
    · exact (measurable_starMinWeight p α u i).add measurable_const
    · exact measurable_starMinWeight p α u i
  | inr _ => exact measurable_pi_apply e

/-! ### 3. Janson Star-Coupling Measure Identity -/

private noncomputable def sectorSplitEquiv {B : Type*} [DecidableEq B] (w₀ : B) :
    (B → ℝ) ≃ᵐ ℝ × ({w : B // w ≠ w₀} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : B ↦ ℝ) (fun w ↦ w = w₀)).trans
    ((MeasurableEquiv.piUnique (fun _ : {w : B // w = w₀} ↦ ℝ)).prodCongr
      (MeasurableEquiv.refl ({w : B // w ≠ w₀} → ℝ)))

private theorem sectorSplitEquiv_symm_apply {B : Type*} [DecidableEq B] (w₀ : B) (t : ℝ)
    (z : {w : B // w ≠ w₀} → ℝ) (w : B) :
    (sectorSplitEquiv w₀).symm (t, z) w = if h : w = w₀ then t else z ⟨w, h⟩ := by
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : B ↦ ℝ) (fun w ↦ w = w₀)).symm
    ((MeasurableEquiv.piUnique (fun _ : {w : B // w = w₀} ↦ ℝ)).symm t, z) w = _
  rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.piUnique_symm_apply]
  dsimp only
  split_ifs <;> simp [uniqueElim]

private theorem measurePreserving_sectorSplitEquiv {B : Type*} [Fintype B] [DecidableEq B]
    (w₀ : B) :
    MeasurePreserving (sectorSplitEquiv w₀)
      (Measure.pi fun _ : B ↦ expMeasure 1)
      ((expMeasure 1).prod (Measure.pi fun _ : {w : B // w ≠ w₀} ↦ expMeasure 1)) := by
  refine MeasurePreserving.symm _ ⟨(sectorSplitEquiv w₀).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : (sectorSplitEquiv w₀).symm ⁻¹' (Set.univ.pi s) =
      s w₀ ×ˢ Set.univ.pi (fun w' : {w : B // w ≠ w₀} ↦ s w'.1) := by
    ext ⟨t, z⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, sectorSplitEquiv_symm_apply]
    constructor
    · intro h
      exact ⟨by simpa using h w₀, fun w' ↦ by
        have hw' := h w'.1
        rwa [dite_eq_right w'.2] at hw'⟩
    · rintro ⟨ht, hz⟩ w
      split_ifs with hw
      · rwa [hw]
      · exact hz ⟨w, hw⟩
  rw [MeasurableEquiv.map_apply, hpre, Measure.prod_prod, Measure.pi_pi]
  refine Eq.trans ?_ (Fintype.prod_subtype_mul_prod_subtype (fun w ↦ w = w₀)
    (fun w ↦ expMeasure 1 (s w)))
  congr 1
  convert (Fintype.prod_unique (fun w : {w : B // w = w₀} ↦ expMeasure 1 (s w.1))).symm

private theorem ae_pairwise_ratio_ne {B : Type*} [Fintype B] {r : B → ℝ}
    (hr : ∀ w, 0 < r w) :
    ∀ᵐ x ∂(Measure.pi fun _ : B ↦ expMeasure 1),
      ∀ w₁ w₂ : B, w₁ ≠ w₂ → x w₁ / r w₁ ≠ x w₂ / r w₂ := by
  classical
  rw [ae_all_iff]; intro w₁
  rw [ae_all_iff]; intro w₂
  by_cases hne : w₁ = w₂
  · exact Filter.Eventually.of_forall fun _ h ↦ (h hne).elim
  · refine Filter.Eventually.mono ?_ fun _ h _ ↦ h
    rw [ae_iff]
    let mp := measurePreserving_sectorSplitEquiv w₁
    let S : Set (ℝ × ({w : B // w ≠ w₁} → ℝ)) :=
      {p | p.1 = (r w₁ / r w₂) * p.2 ⟨w₂, fun h ↦ hne h.symm⟩}
    have hS_meas : MeasurableSet S := show MeasurableSet {p : ℝ × ({w : B // w ≠ w₁} → ℝ) |
        p.1 = (r w₁ / r w₂) * p.2 ⟨w₂, fun h ↦ hne h.symm⟩} from
      (isClosed_eq continuous_fst
        (((continuous_apply (⟨w₂, fun h ↦ hne h.symm⟩ : {w : B // w ≠ w₁}) :
          Continuous fun f : {w : B // w ≠ w₁} → ℝ ↦ f _).comp
            continuous_snd).const_mul (r w₁ / r w₂))).measurableSet
    have hpre : {x : B → ℝ | x w₁ / r w₁ = x w₂ / r w₂} = sectorSplitEquiv w₁ ⁻¹' S := by
      ext x
      have hfst : (sectorSplitEquiv w₁ x).1 = x w₁ :=
        congrArg x (default : {w : B // w = w₁}).2
      have hsnd : (sectorSplitEquiv w₁ x).2 ⟨w₂, fun h ↦ hne h.symm⟩ = x w₂ := rfl
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, hfst, hsnd]
      change x w₁ / r w₁ = x w₂ / r w₂ ↔ x w₁ = (r w₁ / r w₂) * x w₂
      rw [div_eq_iff (hr w₁).ne']
      ring_nf
    have hsub : {x : B → ℝ | ¬x w₁ / r w₁ ≠ x w₂ / r w₂} = sectorSplitEquiv w₁ ⁻¹' S := by
      simpa [not_ne_iff] using hpre
    rw [hsub, mp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply_symm hS_meas]
    have hslice : ∀ f : {w : B // w ≠ w₁} → ℝ,
        (expMeasure 1) ((Prod.mk · f) ⁻¹' S) = 0 := fun f ↦ by
      have heq : (Prod.mk · f) ⁻¹' S = {(r w₁ / r w₂) * f ⟨w₂, fun h ↦ hne h.symm⟩} := by
        ext t; simp [S]
      rw [heq, measure_singleton]
    simp [hslice]

private noncomputable def sectorCoordMap {B : Type*} [DecidableEq B] (w₀ : B) (r : B → ℝ)
    (u : ℝ) (y : {w : B // w ≠ w₀} → ℝ) (w : B) : ℝ :=
  if h : w = w₀ then r w₀ * u else y ⟨w, h⟩ + r w * u

private theorem measurable_sectorCoordMap {B : Type*} [DecidableEq B] (w₀ : B) (r : B → ℝ) :
    Measurable (fun p : ℝ × ({w : B // w ≠ w₀} → ℝ) ↦ sectorCoordMap w₀ r p.1 p.2) := by
  refine measurable_pi_iff.mpr fun w ↦ ?_
  dsimp [sectorCoordMap]
  split_ifs with h
  · exact measurable_fst.const_mul (r w₀)
  · exact ((measurable_pi_apply (⟨w, h⟩ : {w : B // w ≠ w₀})).comp measurable_snd).add
      (measurable_fst.const_mul (r w))

private theorem sectorCoordMap_inf {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B] (w₀ : B)
    {r : B → ℝ} (hr : ∀ w, 0 < r w) (u : ℝ) {y : {w : B // w ≠ w₀} → ℝ} (hy : ∀ w', 0 < y w') :
    (Finset.univ.inf' Finset.univ_nonempty fun w ↦ sectorCoordMap w₀ r u y w / r w) = u := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun w _ ↦ ?_)
  · refine (Finset.inf'_le (fun w ↦ sectorCoordMap w₀ r u y w / r w) (Finset.mem_univ w₀)).trans
      (le_of_eq ?_)
    dsimp [sectorCoordMap]
    rw [dite_eq_left rfl, mul_div_cancel_left₀ _ (hr w₀).ne']
  · dsimp [sectorCoordMap]
    split_ifs with h
    · rw [h, mul_div_cancel_left₀ _ (hr w₀).ne']
    · rw [add_div, mul_div_cancel_left₀ _ (hr w).ne']
      linarith [div_pos (hy ⟨w, h⟩) (hr w)]

private theorem sector_lintegral_eq {B : Type*} [Fintype B] [DecidableEq B] (w₀ : B) {r : B → ℝ}
    (hr : ∀ w, 0 < r w) {G : (B → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in {x : B → ℝ | 0 < x w₀ ∧ ∀ w ≠ w₀, x w₀ / r w₀ < x w / r w},
        G x ∂(Measure.pi fun _ : B ↦ expMeasure 1) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (r w₀ * Real.exp (-(∑ w : B, r w) * u)) *
        (∫⁻ y, G (sectorCoordMap w₀ r u y)
          ∂(Measure.pi fun _ : {w : B // w ≠ w₀} ↦ expMeasure 1)) ∂volume := by
  let ν : Measure (B → ℝ) := Measure.pi fun _ : B ↦ expMeasure 1
  let B' := {w : B // w ≠ w₀}
  let ν' : Measure (B' → ℝ) := Measure.pi fun _ : B' ↦ expMeasure 1
  let U : Set (B → ℝ) := {x | 0 < x w₀ ∧ ∀ w ≠ w₀, x w₀ / r w₀ < x w / r w}
  have hU_meas : MeasurableSet U := by
    have heq : U = {x : B → ℝ | 0 < x w₀} ∩
        ⋂ w : B, if w = w₀ then Set.univ else {x : B → ℝ | x w₀ / r w₀ < x w / r w} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, U]
      refine ⟨fun ⟨h0, hw⟩ ↦ ⟨h0, fun w ↦ by split_ifs with h <;> [exact trivial; exact hw w h]⟩,
        fun ⟨h0, hw⟩ ↦ ⟨h0, fun w hne ↦ by have := hw w; rwa [ite_eq_right hne] at this⟩⟩
    rw [heq]
    refine (measurableSet_lt measurable_const (measurable_pi_apply w₀)).inter
      (MeasurableSet.iInter fun w ↦ ?_)
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_lt
        ((measurable_pi_apply w₀ : Measurable fun x : B → ℝ ↦ x w₀).div_const (r w₀))
        ((measurable_pi_apply w : Measurable fun x : B → ℝ ↦ x w).div_const (r w))
  let mp := measurePreserving_sectorSplitEquiv w₀
  have h_comp : ∫⁻ x in U, G x ∂ν =
      ∫⁻ p, (U.indicator G) ((sectorSplitEquiv w₀).symm p) ∂((expMeasure 1).prod ν') := by
    rw [← lintegral_indicator hU_meas]
    exact (mp.symm.lintegral_comp (hG.indicator hU_meas)).symm
  have hind_meas : Measurable (fun p : ℝ × (B' → ℝ) ↦
      (U.indicator G) ((sectorSplitEquiv w₀).symm p)) :=
    (hG.indicator hU_meas).comp (sectorSplitEquiv w₀).symm.measurable
  rw [h_comp, lintegral_prod _ hind_meas.aemeasurable]
  have houter_meas : Measurable (fun t : ℝ ↦
      ∫⁻ z, (U.indicator G) ((sectorSplitEquiv w₀).symm (t, z)) ∂ν') :=
    hind_meas.lintegral_prod_right
  have hexp_pdf : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  conv_lhs =>
    rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi 1,
      lintegral_withDensity_eq_lintegral_mul _ hexp_pdf houter_meas]
  have hpre_U : ∀ t z, (sectorSplitEquiv w₀).symm (t, z) ∈ U ↔
      0 < t ∧ ∀ w' : B', r w'.1 * (t / r w₀) < z w' := fun t z ↦ by
    have hw0 : (sectorSplitEquiv w₀).symm (t, z) w₀ = t := by
      rw [sectorSplitEquiv_symm_apply, dite_eq_left rfl]
    simp only [U, Set.mem_ofPred_eq, hw0]
    refine ⟨fun ⟨ht, hw⟩ ↦ ⟨ht, fun w' ↦ ?_⟩, fun ⟨ht, hw⟩ ↦ ⟨ht, fun w hne ↦ ?_⟩⟩
    · have hlt := hw w'.1 w'.2
      rwa [sectorSplitEquiv_symm_apply, dite_eq_right w'.2, lt_div_iff₀ (hr w'.1), mul_comm] at hlt
    · rw [sectorSplitEquiv_symm_apply, dite_eq_right hne, lt_div_iff₀ (hr w), mul_comm]
      exact hw ⟨w, hne⟩
  have hdens : ∀ t ∈ Ioi (0 : ℝ), exponentialPDF 1 t *
      (∫⁻ z, (U.indicator G) ((sectorSplitEquiv w₀).symm (t, z)) ∂ν') =
      ENNReal.ofReal (Real.exp (-t)) *
        (ENNReal.ofReal (Real.exp (-∑ w' : B', r w'.1 * (t / r w₀))) *
          ∫⁻ y, G (sectorCoordMap w₀ r (t / r w₀) y) ∂ν') := fun t ht ↦ by
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [exponentialPDF_of_nonneg ht_pos.le, one_mul, one_mul]
    congr 1
    let c : B' → ℝ := fun w' ↦ r w'.1 * (t / r w₀)
    have hc_nn : ∀ w', 0 ≤ c w' := fun w' ↦
      mul_nonneg (hr w'.1).le (div_nonneg ht_pos.le (hr w₀).le)
    let Cset : Set (B' → ℝ) := {z | ∀ w', c w' < z w'}
    have hC_meas : MeasurableSet Cset := by
      have : Cset = ⋂ w', {z : B' → ℝ | c w' < z w'} := by ext z; simp [Cset]
      rw [this]
      exact MeasurableSet.iInter fun w' ↦ measurableSet_lt measurable_const (measurable_pi_apply w')
    have hcongr_z : ∫⁻ z, (U.indicator G) ((sectorSplitEquiv w₀).symm (t, z)) ∂ν' =
        ∫⁻ z in Cset, G ((sectorSplitEquiv w₀).symm (t, z)) ∂ν' := by
      rw [← lintegral_indicator hC_meas]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Cset
      · have hmem : (sectorSplitEquiv w₀).symm (t, z) ∈ U := (hpre_U t z).mpr ⟨ht_pos, hz⟩
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hz]
      · have hnmem : (sectorSplitEquiv w₀).symm (t, z) ∉ U := fun h ↦ hz ((hpre_U t z).mp h).2
        simp [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hz]
    rw [hcongr_z]
    let shift : (B' → ℝ) → (B' → ℝ) := fun z w' ↦ z w' - c w'
    have hshift_meas : Measurable shift :=
      measurable_pi_iff.mpr fun w' ↦ (measurable_pi_apply w').sub measurable_const
    let G_y : (B' → ℝ) → ℝ≥0∞ := fun y ↦ G (sectorCoordMap w₀ r (t / r w₀) y)
    have hGy_meas : Measurable G_y :=
      hG.comp ((measurable_sectorCoordMap w₀ r).comp (measurable_const.prodMk measurable_id))
    have hcomp_z : ∀ z : B' → ℝ, G ((sectorSplitEquiv w₀).symm (t, z)) = G_y (shift z) :=
      fun z ↦ by
        congr 1; ext w
        rw [sectorSplitEquiv_symm_apply]
        dsimp [sectorCoordMap, shift, c]
        split_ifs with h
        · rw [mul_div_cancel₀ _ (hr w₀).ne']
        · ring
    simp_rw [hcomp_z]
    change ∫⁻ z, G_y (shift z) ∂(ν'.restrict Cset) = _
    rw [← lintegral_map hGy_meas hshift_meas, pi_restrict_Ioi_map_sub_expMeasure hc_nn,
      lintegral_smul_measure, smul_eq_mul]
  change ∫⁻ t in Ioi (0 : ℝ),
      exponentialPDF 1 t * ∫⁻ z, (U.indicator G) ((sectorSplitEquiv w₀).symm (t, z)) ∂ν' ∂volume = _
  rw [setLIntegral_congr_fun measurableSet_Ioi hdens]
  let f : ℝ → ℝ := fun u ↦ r w₀ * u
  have hf_img : f '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; constructor
    · rintro ⟨u, hu, rfl⟩; exact mul_pos (hr w₀) hu
    · intro ht; refine ⟨t / r w₀, div_pos ht (hr w₀), mul_div_cancel₀ _ (hr w₀).ne'⟩
  have hf_mono : MonotoneOn f (Ioi (0 : ℝ)) :=
    fun _ _ _ _ huv ↦ mul_le_mul_of_nonneg_left huv (hr w₀).le
  have hf_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (r w₀) (Ioi (0 : ℝ)) u := fun u _ ↦ by
    simpa [f] using ((hasDerivAt_id u).const_mul (r w₀)).hasDerivWithinAt
  nth_rw 1 [← hf_img]
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hf_deriv hf_mono]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := mem_Ioi.mp hu
  have hsum_split : r w₀ + ∑ w' : B', r w'.1 = ∑ w : B, r w := by
    refine Eq.trans ?_ (Fintype.sum_subtype_add_sum_subtype (fun w ↦ w = w₀) r)
    congr 1
    convert (Fintype.sum_unique (fun w : {w : B // w = w₀} ↦ r w.1)).symm
  have hmul_div : r w₀ * u / r w₀ = u := mul_div_cancel_left₀ u (hr w₀).ne'
  dsimp [f]
  simp_rw [hmul_div, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (hr w₀).le, ← ENNReal.ofReal_mul (mul_nonneg (hr w₀).le
    (Real.exp_nonneg _))]
  congr 1
  rw [mul_assoc, ← Real.exp_add, ← hsum_split]
  have hsum_u : ∑ w' : B', r w'.1 * u = (∑ w' : B', r w'.1) * u := (Finset.sum_mul _ _ _).symm
  rw [hsum_u]
  ring_nf

private theorem pi_expMeasure_restrict_inf_eq_smul_map {B : Type*} [Fintype B]
    [Nonempty B] {r : B → ℝ} (hr : ∀ w, 0 < r w) {g g' : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    (hm_I : MeasurableSet I) (hI_sub : I ⊆ Ioi (0 : ℝ)) (hI_ae : g '' Ioi (0 : ℝ) =ᵐ[volume] I)
    (hc : 0 ≤ c) (hg_mono : MonotoneOn g (Ioi (0 : ℝ))) (hg_meas : Measurable g)
    (hg_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt g (g' u) (Ioi (0 : ℝ)) u)
    (hg_eq : ∀ u ∈ Ioi (0 : ℝ),
      g' u * Real.exp (-(∑ w : B, r w) * g u) = c * Real.exp (-(∑ w : B, r w) * u)) :
    let m : (B → ℝ) → ℝ := fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun w ↦ x w / r w
    let Φ : (B → ℝ) → (B → ℝ) := fun x w ↦ x w + r w * (g (m x) - m x)
    ((Measure.pi fun _ : B ↦ expMeasure 1).restrict {x | m x ∈ I}) =
      ENNReal.ofReal c • ((Measure.pi fun _ : B ↦ expMeasure 1).map Φ) := by
  classical
  intro m Φ
  let ν : Measure (B → ℝ) := Measure.pi fun _ : B ↦ expMeasure 1
  let μ : ℝ := ∑ w : B, r w
  have hm_meas : Measurable m := by
    have : m = fun x ↦ ⨅ w : B, x w / r w := by
      ext x; exact Finset.inf'_univ_eq_ciInf _
    rw [this]
    exact Measurable.iInf fun w ↦
      (measurable_pi_apply w : Measurable fun x : B → ℝ ↦ x w).div_const (r w)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun w ↦ (measurable_pi_apply w).add
      (((hg_meas.comp hm_meas).sub hm_meas).const_mul (r w))
  let U : B → Set (B → ℝ) := fun w₀ ↦ {x | 0 < x w₀ ∧ ∀ w ≠ w₀, x w₀ / r w₀ < x w / r w}
  have hU_meas : ∀ w₀, MeasurableSet (U w₀) := fun w₀ ↦ by
    have heq : U w₀ = {x : B → ℝ | 0 < x w₀} ∩
        ⋂ w : B, if w = w₀ then Set.univ else {x : B → ℝ | x w₀ / r w₀ < x w / r w} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, U]
      refine ⟨fun ⟨h0, hw⟩ ↦ ⟨h0, fun w ↦ by split_ifs with h <;> [exact trivial; exact hw w h]⟩,
        fun ⟨h0, hw⟩ ↦ ⟨h0, fun w hne ↦ by have := hw w; rwa [ite_eq_right hne] at this⟩⟩
    rw [heq]
    refine (measurableSet_lt measurable_const (measurable_pi_apply w₀)).inter
      (MeasurableSet.iInter fun w ↦ ?_)
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_lt
        ((measurable_pi_apply w₀ : Measurable fun x : B → ℝ ↦ x w₀).div_const (r w₀))
        ((measurable_pi_apply w : Measurable fun x : B → ℝ ↦ x w).div_const (r w))
  have hU_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset B)) U := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2 w₂ hne.symm, h2.2 w₁ hne]
  have hU_ae : (⋃ w₀ ∈ (Finset.univ : Finset B), U w₀) =ᵐ[ν] Set.univ := by
    filter_upwards [expMeasure_one_ae_pos_all, ae_pairwise_ratio_ne hr] with x hpos hne
    obtain ⟨w₀, -, hw₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun w ↦ x w / r w)
    have hmem : x ∈ ⋃ w₀ ∈ (Finset.univ : Finset B), U w₀ :=
      Set.mem_biUnion (Finset.mem_univ w₀) ⟨hpos w₀, fun w hw ↦ by
        have hle : x w₀ / r w₀ ≤ x w / r w := by
          rw [← hw₀]
          exact Finset.inf'_le (fun v ↦ x v / r v) (Finset.mem_univ w)
        exact lt_of_le_of_ne hle (hne w₀ w hw.symm)⟩
    exact ⟨fun _ ↦ trivial, fun _ ↦ hmem⟩
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.restrict_apply hS, smul_apply, smul_eq_mul, Measure.map_apply hΦ_meas hS]
  change ν (S ∩ m ⁻¹' I) = ENNReal.ofReal c * ν (Φ ⁻¹' S)
  rw [← lintegral_indicator_one (hS.inter (hm_meas hm_I)),
    ← lintegral_indicator_one (hS.preimage hΦ_meas)]
  have hsplit_sum : ∀ F : (B → ℝ) → ℝ≥0∞,
      ∫⁻ x, F x ∂ν = ∑ w₀ : B, ∫⁻ x in U w₀, F x ∂ν := fun F ↦ by
    rw [← setLIntegral_univ, ← setLIntegral_congr hU_ae,
      lintegral_biUnion_finset hU_disj fun w₀ _ ↦ hU_meas w₀]
  have hL_eq : ∫⁻ x, (S ∩ m ⁻¹' I).indicator 1 x ∂ν =
      ∑ w₀ : B, ∫⁻ x in U w₀, (m ⁻¹' I).indicator (S.indicator 1) x ∂ν := by
    have heq_ind : (S ∩ m ⁻¹' I).indicator (1 : (B → ℝ) → ℝ≥0∞) =
        (m ⁻¹' I).indicator (S.indicator 1) := by
      ext x
      by_cases h1 : x ∈ S <;> by_cases h2 : m x ∈ I <;>
        simp [h1, h2]
    rw [heq_ind]
    exact hsplit_sum _
  have hR_eq : ∫⁻ x, (Φ ⁻¹' S).indicator 1 x ∂ν =
      ∑ w₀ : B, ∫⁻ x in U w₀, (S.indicator 1 ∘ Φ) x ∂ν := by
    have heq_ind : (Φ ⁻¹' S).indicator (1 : (B → ℝ) → ℝ≥0∞) = (S.indicator 1 ∘ Φ) := by
      ext x; simp [Set.indicator_apply]
    rw [heq_ind]
    exact hsplit_sum _
  have hS_meas_ind : Measurable (S.indicator (1 : (B → ℝ) → ℝ≥0∞)) :=
    measurable_const.indicator hS
  have hSI_meas_ind : Measurable ((m ⁻¹' I).indicator (S.indicator (1 : (B → ℝ) → ℝ≥0∞))) :=
    hS_meas_ind.indicator (hm_meas hm_I)
  rw [hL_eq, hR_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
  rw [sector_lintegral_eq w₀ hr hSI_meas_ind, sector_lintegral_eq w₀ hr (hS_meas_ind.comp hΦ_meas)]
  let B' := {w : B // w ≠ w₀}
  let ν' : Measure (B' → ℝ) := Measure.pi fun _ : B' ↦ expMeasure 1
  have hinner_lhs : ∀ u ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (r w₀ * Real.exp (-μ * u)) *
        (∫⁻ y, (m ⁻¹' I).indicator (S.indicator 1) (sectorCoordMap w₀ r u y) ∂ν') =
      I.indicator (fun u ↦ ENNReal.ofReal (r w₀ * Real.exp (-μ * u)) *
        ∫⁻ y, S.indicator 1 (sectorCoordMap w₀ r u y) ∂ν') u := fun u _ ↦ by
    by_cases huI : u ∈ I
    · have hae_y : (fun y ↦ (m ⁻¹' I).indicator (S.indicator (1 : (B → ℝ) → ℝ≥0∞))
          (sectorCoordMap w₀ r u y)) =ᵐ[ν']
          fun y ↦ S.indicator 1 (sectorCoordMap w₀ r u y) := by
        filter_upwards [expMeasure_one_ae_pos_all] with y hy
        have hm_eq : m (sectorCoordMap w₀ r u y) = u := sectorCoordMap_inf w₀ hr u hy
        simp [Set.indicator_of_mem, hm_eq, huI]
      rw [Set.indicator_of_mem huI]
      congr 1
      exact lintegral_congr_ae hae_y
    · have hae_y : (fun y ↦ (m ⁻¹' I).indicator (S.indicator (1 : (B → ℝ) → ℝ≥0∞))
          (sectorCoordMap w₀ r u y)) =ᵐ[ν'] fun _ ↦ 0 := by
        filter_upwards [expMeasure_one_ae_pos_all] with y hy
        have hm_eq : m (sectorCoordMap w₀ r u y) = u := sectorCoordMap_inf w₀ hr u hy
        simp [Set.indicator_of_notMem, hm_eq, huI]
      rw [Set.indicator_of_notMem huI, lintegral_congr_ae hae_y, lintegral_zero, mul_zero]
  have hinner_rhs : ∀ u ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (r w₀ * Real.exp (-μ * u)) *
        (∫⁻ y, S.indicator 1 (Φ (sectorCoordMap w₀ r u y)) ∂ν') =
      ENNReal.ofReal (r w₀ * Real.exp (-μ * u)) *
        (∫⁻ y, S.indicator 1 (sectorCoordMap w₀ r (g u) y) ∂ν') := fun u _ ↦ by
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [expMeasure_one_ae_pos_all] with y hy
    have hΦ_eq : Φ (sectorCoordMap w₀ r u y) = sectorCoordMap w₀ r (g u) y := by
      have hm_eq : m (sectorCoordMap w₀ r u y) = u := sectorCoordMap_inf w₀ hr u hy
      ext w
      dsimp [Φ, sectorCoordMap]
      rw [hm_eq]
      split_ifs with hw
      · subst hw; ring
      · ring
    rw [hΦ_eq]
  change (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (r w₀ * Real.exp (-μ * u)) *
      (∫⁻ y, (m ⁻¹' I).indicator (S.indicator 1) (sectorCoordMap w₀ r u y) ∂ν') ∂volume) =
    ENNReal.ofReal c * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (r w₀ * Real.exp (-μ * u)) *
      (∫⁻ y, S.indicator 1 (Φ (sectorCoordMap w₀ r u y)) ∂ν') ∂volume
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_lhs,
    setLIntegral_congr_fun measurableSet_Ioi hinner_rhs,
    setLIntegral_indicator hm_I, Set.inter_comm, Set.inter_eq_right.mpr hI_sub,
    ← setLIntegral_congr hI_ae,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hg_deriv hg_mono,
    ← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have hg'_nn : 0 ≤ g' u := by
    by_contra! hlt
    have hneg := mul_neg_of_neg_of_pos hlt (Real.exp_pos (-μ * g u))
    rw [hg_eq u hu] at hneg
    linarith [mul_nonneg hc (Real.exp_pos (-μ * u)).le]
  rw [← ENNReal.ofReal_mul hg'_nn, ← ENNReal.ofReal_mul hc]
  congr 1
  have : g' u * (r w₀ * Real.exp (-μ * g u)) = r w₀ * (g' u * Real.exp (-μ * g u)) := by ring
  rw [this, hg_eq u hu]
  ring

private noncomputable def edgeStarProdEquiv {d m nA : ℕ} [NeZero m]
    (u : Fin nA ↪ DiscreteTorus d m) :
    (TorusEdge d m → ℝ) ≃ᵐ
      ((Fin nA → ↥(starCompl u) → ℝ) × ({e : TorusEdge d m // ¬isStarEdge u e} → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : TorusEdge d m ↦ ℝ) (starEdgeEquiv u)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans
      ((MeasurableEquiv.curry (Fin nA) ↥(starCompl u) ℝ).prodCongr
        (MeasurableEquiv.refl ({e : TorusEdge d m // ¬isStarEdge u e} → ℝ))))

private theorem measurePreserving_curry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ)
      (Measure.pi fun _ : ι × κ ↦ expMeasure 1)
      (Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ expMeasure 1) := by
  refine MeasurePreserving.symm _ ⟨(MeasurableEquiv.curry ι κ ℝ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  have hpre : (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun i : ι ↦ Set.univ.pi fun j : κ ↦ s (i, j) := by
    ext f; simp [MeasurableEquiv.curry]
  rw [MeasurableEquiv.map_apply, hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p : ι × κ ↦ expMeasure 1 (s p)).symm

private theorem measurePreserving_edgeStarProdEquiv {d m nA : ℕ} [NeZero m]
    (u : Fin nA ↪ DiscreteTorus d m) :
    MeasurePreserving (edgeStarProdEquiv u) (edgeSpaceMeasure d m)
      ((Measure.pi fun _ : Fin nA ↦ Measure.pi fun _ : ↥(starCompl u) ↦ expMeasure 1).prod
        (Measure.pi fun _ : {e : TorusEdge d m // ¬isStarEdge u e} ↦ expMeasure 1)) := by
  rw [edgeSpaceMeasure_def]
  have h1 := (measurePreserving_piCongrLeft (fun _ : TorusEdge d m ↦ expMeasure 1)
    (starEdgeEquiv u)).symm
  have h2 := measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin nA × ↥(starCompl u)) ⊕ {e : TorusEdge d m // ¬isStarEdge u e} ↦ expMeasure 1)
  have h3 := (measurePreserving_curry (Fin nA) ↥(starCompl u)).prod
    (MeasurePreserving.id
      (Measure.pi fun _ : {e : TorusEdge d m // ¬isStarEdge u e} ↦ expMeasure 1))
  exact h3.comp (h2.comp h1)

private theorem edgeSpaceMeasure_restrict_trapEvent_eq {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (α : ℝ) (u : Fin nA ↪ DiscreteTorus d m) (hB : (starCompl u).Nonempty)
    {b : ℝ} (hb : 0 < b) (k : Fin nA) :
    (edgeSpaceMeasure d m).restrict {E | trapEvent p α E u b k} =
      ENNReal.ofReal (∏ i : Fin nA,
        if i < k then 1 - Real.exp (-(starRate p α u i * b))
        else if i = k then Real.exp (-(starRate p α u i * b)) else 1) •
        ((edgeSpaceMeasure d m).map (reweightEdges p α u b k)) := by
  classical
  let B := ↥(starCompl u)
  let _ : Nonempty B := hB.to_subtype
  let νB : Measure (B → ℝ) := Measure.pi fun _ : B ↦ expMeasure 1
  let μStars : Measure (Fin nA → B → ℝ) := Measure.pi fun _ : Fin nA ↦ νB
  let μRem : Measure ({e : TorusEdge d m // ¬isStarEdge u e} → ℝ) :=
    Measure.pi fun _ ↦ expMeasure 1
  let r : Fin nA → B → ℝ := fun i w ↦ torusNorm p (u i - w.1) ^ (-α)
  have hr_pos : ∀ i w, 0 < r i w := fun i w ↦
    Real.rpow_pos_of_pos (torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr (u_ne_starCompl u i w.2))) _
  have hsum_r : ∀ i : Fin nA, ∑ w : B, r i w = starRate p α u i := fun i ↦ by
    rw [starRate_def, ← Finset.sum_attach (starCompl u)]
    rfl
  let mInf : Fin nA → (B → ℝ) → ℝ := fun i x ↦
    Finset.univ.inf' Finset.univ_nonempty fun w ↦ x w / r i w
  let gFun : Fin nA → ℝ → ℝ := fun i ↦
    if i < k then jansonCondExpMap (starRate p α u i) b
    else if i = k then fun t ↦ t + b else id
  let cFun : Fin nA → ℝ := fun i ↦
    if i < k then 1 - Real.exp (-(starRate p α u i * b))
    else if i = k then Real.exp (-(starRate p α u i * b)) else 1
  let IFun : Fin nA → Set ℝ := fun i ↦
    if i < k then Ioc 0 b else if i = k then Ioi b else Ioi (0 : ℝ)
  let Φ : Fin nA → (B → ℝ) → (B → ℝ) := fun i x w ↦ x w + r i w * (gFun i (mInf i x) - mInf i x)
  have hmInf_meas : ∀ i : Fin nA, Measurable (mInf i) := fun i ↦ by
    have : mInf i = fun x ↦ ⨅ w : B, x w / r i w := by
      ext x; exact Finset.inf'_univ_eq_ciInf _
    rw [this]
    exact Measurable.iInf fun w ↦
      (measurable_pi_apply w : Measurable fun x : B → ℝ ↦ x w).div_const (r i w)
  have hg_meas : ∀ i : Fin nA, Measurable (gFun i) := fun i ↦ by
    dsimp [gFun]; split_ifs
    · exact measurable_jansonCondExpMap _ _
    · exact measurable_id.add measurable_const
    · exact measurable_id
  have hstar : ∀ i : Fin nA,
      νB.restrict {x | mInf i x ∈ IFun i} = ENNReal.ofReal (cFun i) • (νB.map (Φ i)) := by
    intro i
    have hμ_pos : 0 < starRate p α u i := starRate_pos hp α u hB i
    dsimp [gFun, cFun, IFun, Φ]
    split_ifs with hik heq
    · have h1 : Real.exp (-(starRate p α u i * b)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hμ_pos hb))
      refine pi_expMeasure_restrict_inf_eq_smul_map (hr_pos i) measurableSet_Ioc
        (fun _ hx ↦ hx.1) ?_ (sub_nonneg.mpr h1.le)
        ((strictMono_jansonCondExpMap hμ_pos hb).monotone.monotoneOn _)
        (measurable_jansonCondExpMap _ _)
        (fun t _ ↦ (hasDerivAt_jansonCondExpMap hμ_pos hb t).hasDerivWithinAt) fun t _ ↦ ?_
      · rw [image_Ioi_jansonCondExpMap hμ_pos hb]
        exact Ioo_ae_eq_Ioc
      · rw [hsum_r i]
        have heq_mul : (1 - Real.exp (-b * starRate p α u i)) *
            Real.exp (-starRate p α u i * t) *
            Real.exp (starRate p α u i * jansonCondExpMap (starRate p α u i) b t) *
            Real.exp (-starRate p α u i * jansonCondExpMap (starRate p α u i) b t) =
            (1 - Real.exp (-(starRate p α u i * b))) *
              Real.exp (-starRate p α u i * t) := by
          rw [mul_assoc _ (Real.exp (starRate p α u i * _)), ← Real.exp_add]
          ring_nf
          simp
        exact heq_mul
    · refine pi_expMeasure_restrict_inf_eq_smul_map (hr_pos i) measurableSet_Ioi
        (fun _ hx ↦ hb.trans hx) ?_ (Real.exp_nonneg _)
        (fun _ _ _ _ h ↦ add_le_add_left h b) (measurable_id.add measurable_const)
        (fun t _ ↦ ((hasDerivAt_id t).add_const b).hasDerivWithinAt) fun t _ ↦ ?_
      · have himg : (fun t : ℝ ↦ t + b) '' Ioi (0 : ℝ) = Ioi b := by
          ext y; constructor
          · rintro ⟨t, ht, rfl⟩; simpa using ht
          · intro hy; exact ⟨y - b, sub_pos.mpr hy, sub_add_cancel y b⟩
        rw [himg]
      · rw [hsum_r i, one_mul, ← Real.exp_add]
        congr 1
        ring
    · refine pi_expMeasure_restrict_inf_eq_smul_map (hr_pos i) measurableSet_Ioi Subset.rfl
        (by simp) zero_le_one (fun _ _ _ _ h ↦ h) measurable_id
        (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt) fun t _ ↦ by
          rw [hsum_r i, one_mul, one_mul]; rfl
  have hpi : μStars.restrict (Set.univ.pi fun i ↦ {x | mInf i x ∈ IFun i}) =
      ENNReal.ofReal (∏ i : Fin nA, cFun i) •
        (μStars.map fun (X : Fin nA → B → ℝ) i ↦ Φ i (X i)) := by
    have hΦ_meas : ∀ i : Fin nA, Measurable (Φ i) := fun i ↦
      measurable_pi_iff.mpr fun w ↦ (measurable_pi_apply w).add
        ((((hg_meas i).comp (hmInf_meas i)).sub (hmInf_meas i)).const_mul (r i w))
    have hc_nn : ∀ i : Fin nA, 0 ≤ cFun i := fun i ↦ by
      dsimp [cFun]; split_ifs
      · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
          nlinarith [starRate_pos hp α u hB i]))
      · exact Real.exp_nonneg _
      · exact zero_le_one
    have hsf_map : ∀ i : Fin nA, SigmaFinite (νB.map (Φ i)) := fun i ↦ by
      have : IsProbabilityMeasure (νB.map (Φ i)) :=
        (Measure.isProbabilityMeasure_map_iff (hΦ_meas i).aemeasurable).mpr inferInstance
      infer_instance
    have hsf_smul : ∀ i : Fin nA, SigmaFinite (ENNReal.ofReal (cFun i) • νB.map (Φ i)) :=
      fun i ↦ by
        refine ⟨⟨⟨fun _ ↦ Set.univ, fun _ ↦ trivial, fun _ ↦ ?_, Set.iUnion_const _⟩⟩⟩
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
          (measure_lt_top _ _)
    rw [Measure.restrict_pi_pi]
    simp_rw [hstar]
    rw [pi_smul_measure _ _ fun _ ↦ ENNReal.ofReal_ne_top,
      Measure.pi_map_pi fun i ↦ (hΦ_meas i).aemeasurable,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hc_nn i]
  let S_stars : Set (Fin nA → B → ℝ) := Set.univ.pi fun i ↦ {x | mInf i x ∈ IFun i}
  let F_stars : (Fin nA → B → ℝ) → (Fin nA → B → ℝ) := fun X i ↦ Φ i (X i)
  have hF_meas : Measurable F_stars :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun w ↦
      ((measurable_pi_apply w : Measurable fun x : B → ℝ ↦ x w).comp
        (measurable_pi_apply i : Measurable fun X : Fin nA → B → ℝ ↦ X i)).add
        ((((hg_meas i).comp ((hmInf_meas i).comp (measurable_pi_apply i))).sub
          ((hmInf_meas i).comp (measurable_pi_apply i))).const_mul (r i w))
  have hprod : (μStars.prod μRem).restrict (S_stars ×ˢ Set.univ) =
      ENNReal.ofReal (∏ i : Fin nA, cFun i) •
        ((μStars.prod μRem).map (Prod.map F_stars id)) := by
    rw [← Measure.restrict_prod_eq_prod_univ, hpi, Measure.prod_smul_left,
      ← Measure.map_prod_map μStars μRem hF_meas measurable_id, Measure.map_id]
  let eqv := edgeStarProdEquiv u
  have hmp := measurePreserving_edgeStarProdEquiv u
  have hS_meas :
      MeasurableSet (S_stars ×ˢ (Set.univ : Set ({e : TorusEdge d m // ¬isStarEdge u e} → ℝ))) :=
    by
    refine (MeasurableSet.univ_pi fun i ↦ ?_).prod MeasurableSet.univ
    have hI_meas : MeasurableSet (IFun i) := by
      dsimp [IFun]; split_ifs <;> simp [measurableSet_Ioc, measurableSet_Ioi]
    exact hmInf_meas i hI_meas
  have hmap_restrict : ((μStars.prod μRem).restrict (S_stars ×ˢ Set.univ)).map eqv.symm =
      (edgeSpaceMeasure d m).restrict (eqv ⁻¹' (S_stars ×ˢ Set.univ)) := by
    refine Measure.ext fun T hT ↦ ?_
    rw [Measure.map_apply eqv.symm.measurable hT,
      Measure.restrict_apply (hT.preimage eqv.symm.measurable),
      Measure.restrict_apply hT]
    have hpre_eq : eqv.symm ⁻¹' T ∩ (S_stars ×ˢ Set.univ) =
        eqv.symm ⁻¹' (T ∩ eqv ⁻¹' (S_stars ×ˢ Set.univ)) := by
      ext z; simp
    rw [hpre_eq, ← hmp.symm.measure_preimage
      (hT.inter (hS_meas.preimage eqv.measurable)).nullMeasurableSet]
  have hm_eq : ∀ E (i : Fin nA),
      mInf i (fun w' ↦ E (starEdge u (i, w'))) = starMinWeight p α E u i := fun E i ↦ by
    rw [starMinWeight_def p α E u hB i]
    dsimp [mInf, r]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun w hw ↦ ?_
      refine (Finset.inf'_le (fun w' : B ↦ E (starEdge u (i, w')) /
          (torusNorm p (u i - w'.1) ^ (-α))) (Finset.mem_univ ⟨w, hw⟩)).trans_eq ?_
      rw [pairWeight_of_ne p α E (u_ne_starCompl u i hw), edgeWeight_def]
      have hn_pos : 0 < torusNorm p (u i - w) :=
        torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr (u_ne_starCompl u i hw))
      have he_eq : mkTorusEdge (u_ne_starCompl u i hw) = starEdge u (i, ⟨w, hw⟩) := rfl
      rw [← he_eq, edgeNorm_mkTorusEdge, div_eq_mul_inv, Real.rpow_neg hn_pos.le, inv_inv, mul_comm]
    · refine Finset.le_inf' _ _ fun w' _ ↦ ?_
      refine (Finset.inf'_le (fun w ↦ pairWeight p α E (u i) w) w'.2).trans_eq ?_
      rw [pairWeight_of_ne p α E (u_ne_starCompl u i w'.2), edgeWeight_def]
      have hn_pos : 0 < torusNorm p (u i - w'.1) :=
        torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr (u_ne_starCompl u i w'.2))
      have he_eq : mkTorusEdge (u_ne_starCompl u i w'.2) = starEdge u (i, w') := rfl
      rw [← he_eq, edgeNorm_mkTorusEdge, div_eq_mul_inv, Real.rpow_neg hn_pos.le, inv_inv, mul_comm]
  have hfst : ∀ E i', (eqv E).1 i' = fun w' ↦ E (starEdge u (i', w')) := by
    intro E i'; ext w'
    change (MeasurableEquiv.curry (Fin nA) B ℝ)
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))
        ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (starEdgeEquiv u)).symm E)).1 i' w' = _
    simp [MeasurableEquiv.curry, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, starEdgeEquiv]
  have hsnd : ∀ E e'', (eqv E).2 e'' = E e''.1 := fun E e'' ↦ by
    change ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (starEdgeEquiv u)).symm E)).2 e'' = _
    simp [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, starEdgeEquiv]
  have hmap_rew : ((μStars.prod μRem).map (Prod.map F_stars id)).map eqv.symm =
      (edgeSpaceMeasure d m).map (reweightEdges p α u b k) := by
    rw [Measure.map_map eqv.symm.measurable (hF_meas.prodMap measurable_id), ← hmp.map_eq,
      Measure.map_map (eqv.symm.measurable.comp (hF_meas.prodMap measurable_id)) eqv.measurable]
    congr 1
    ext E e
    dsimp [Function.comp_apply, Prod.map]
    rcases (starEdgeEquiv u).surjective e with ⟨⟨i, w⟩ | e', rfl⟩
    · have harg : starEdgeEquiv u (Sum.inl (i, w)) = starEdge u (i, w) := rfl
      have hsymm : ∀ X Y, (eqv.symm (X, Y)) (starEdgeEquiv u (Sum.inl (i, w))) = X i w :=
        fun X Y ↦ by
          change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (starEdgeEquiv u))
            ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm
              ((MeasurableEquiv.curry (Fin nA) B ℝ).symm X, Y))
            (starEdgeEquiv u (Sum.inl (i, w))) = X i w
          simp [MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
            MeasurableEquiv.curry]
      rw [hsymm]
      dsimp [F_stars, Φ, r, gFun]
      rw [hfst E i, hm_eq E i, harg, reweightEdges_starEdge p α u b k E i w]
      split_ifs <;> rfl
    · have harg : starEdgeEquiv u (Sum.inr e') = e'.1 := rfl
      have hsymm : ∀ X Y, (eqv.symm (X, Y)) (starEdgeEquiv u (Sum.inr e')) = Y e' :=
        fun X Y ↦ by
          change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (starEdgeEquiv u))
            ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm
              ((MeasurableEquiv.curry (Fin nA) B ℝ).symm X, Y))
            (starEdgeEquiv u (Sum.inr e')) = Y e'
          simp [MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi]
      rw [hsymm, harg, reweightEdges_nonStar p α u b k E e'.2]
      exact hsnd E e'
  have hae_set : eqv ⁻¹' (S_stars ×ˢ Set.univ) =ᵐ[edgeSpaceMeasure d m]
      {E | trapEvent p α E u b k} := by
    filter_upwards [ae_edgeSpaceMeasure_pos] with E hE_pos
    have hstar_pos : ∀ i : Fin nA, 0 < starMinWeight p α E u i := fun i ↦ by
      rw [starMinWeight_def p α E u hB i, Finset.lt_inf'_iff]
      intro w hw
      rw [pairWeight_of_ne p α E (u_ne_starCompl u i hw)]
      exact edgeWeight_pos hp α (hE_pos _)
    have heqv_mem : E ∈ eqv ⁻¹' (S_stars ×ˢ Set.univ) ↔
        ∀ i : Fin nA, starMinWeight p α E u i ∈ IFun i := by
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, S_stars,
        Set.mem_univ_pi, Set.mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      rw [hfst E i, hm_eq E i]
    simp only [heqv_mem, trapEvent_iff]
    constructor
    · intro h; refine ⟨?_, fun i hik ↦ ?_⟩
      · have hk := h k; dsimp [IFun] at hk; simp only [lt_self_iff_false, ↓reduceIte] at hk
        exact hk
      · have hi := h i; dsimp [IFun] at hi; rw [ite_eq_left hik] at hi; exact hi.2
    · rintro ⟨hk, hlt⟩ i
      dsimp [IFun]
      split_ifs with hik heq
      · exact ⟨hstar_pos i, hlt i hik⟩
      · subst heq; exact hk
      · exact hstar_pos i
  have hpush := congrArg (Measure.map eqv.symm) hprod
  rw [hmap_restrict, Measure.map_smul, hmap_rew, Measure.restrict_congr_set hae_set] at hpush
  · exact hpush
  · exact eqv.symm.measurable.aemeasurable

theorem measureReal_trapEvent {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (hB : (starCompl u).Nonempty)
    {b : ℝ} (hb : 0 < b) (k : Fin nA) :
    (edgeSpaceMeasure d m).real {E | trapEvent p α E u b k} =
      ∏ i : Fin nA, if i < k then 1 - Real.exp (-(starRate p α u i * b))
        else if i = k then Real.exp (-(starRate p α u i * b)) else 1 := by
  have h := congrArg (fun ν : Measure (TorusEdge d m → ℝ) ↦ ν.real Set.univ)
    (edgeSpaceMeasure_restrict_trapEvent_eq hp α u hB hb k)
  simp only [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_apply, smul_eq_mul, Measure.map_apply (measurable_reweightEdges p α u b k)
      MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one] at h
  have hprod_nn : 0 ≤ ∏ i : Fin nA,
      if i < k then 1 - Real.exp (-(starRate p α u i * b))
      else if i = k then Real.exp (-(starRate p α u i * b)) else 1 :=
    Finset.prod_nonneg fun i _ ↦ by
      split_ifs
      · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [starRate_pos hp α u hB i]))
      · exact Real.exp_nonneg _
      · exact zero_le_one
  rw [measureReal_def]; simpa [ENNReal.toReal_ofReal hprod_nn] using h

private theorem sum_fin_prod_prefix {n : ℕ} (a : Fin n → ℝ) :
    ∑ k : Fin n, (∏ i : Fin n, if i < k then 1 - a i else if i = k then a i else 1) =
      1 - ∏ i : Fin n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (∏ i : Fin (n + 1),
        if i < 0 then 1 - a i else if i = 0 then a i else 1) = a 0 := by
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero]
    have hsucc : ∀ k : Fin n,
        (∏ i : Fin (n + 1), if i < k.succ then 1 - a i else if i = k.succ then a i else 1) =
          (1 - a 0) * ∏ i : Fin n,
            if i < k then 1 - a i.succ else if i = k then a i.succ else 1 := fun k ↦ by
      rw [Fin.prod_univ_succ]
      have h0_lt : (0 : Fin (n + 1)) < k.succ := Fin.succ_pos k
      rw [ite_eq_left h0_lt]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Fin.succ_lt_succ_iff, Fin.succ_inj]
    rw [h0, Fin.prod_univ_succ]
    simp_rw [hsucc, ← Finset.mul_sum, ih (fun i ↦ a i.succ)]
    ring

theorem sum_measureReal_trapEvent {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (hB : (starCompl u).Nonempty)
    {b : ℝ} (hb : 0 < b) :
    ∑ k : Fin nA, (edgeSpaceMeasure d m).real {E | trapEvent p α E u b k} =
      1 - ∏ i : Fin nA, (1 - Real.exp (-(starRate p α u i * b))) := by
  simp_rw [measureReal_trapEvent hp α u hB hb]
  exact sum_fin_prod_prefix fun i ↦ Real.exp (-(starRate p α u i * b))

theorem measureReal_trapEvent_and_mem {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) {b : ℝ} (hb : 0 < b) (k : Fin nA)
    {A : Set (TorusEdge d m → ℝ)} (hA : MeasurableSet A) :
    (edgeSpaceMeasure d m).real ({E | trapEvent p α E u b k} ∩ A) =
      (edgeSpaceMeasure d m).real {E | trapEvent p α E u b k} *
        (edgeSpaceMeasure d m).real (reweightEdges p α u b k ⁻¹' A) := by
  by_cases hB : (starCompl u).Nonempty
  · have h := congrArg (fun ν : Measure (TorusEdge d m → ℝ) ↦ ν.real A)
      (edgeSpaceMeasure_restrict_trapEvent_eq hp α u hB hb k)
    have hprod : (∏ i : Fin nA,
        if i < k then 1 - Real.exp (-(starRate p α u i * b))
        else if i = k then Real.exp (-(starRate p α u i * b)) else 1) =
        (edgeSpaceMeasure d m).real {E | trapEvent p α E u b k} :=
      (measureReal_trapEvent hp α u hB hb k).symm
    rw [hprod] at h
    rw [measureReal_def, Measure.restrict_apply hA, Set.inter_comm] at h
    rw [measureReal_def, h, measureReal_def, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_reweightEdges p α u b k) hA, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal measureReal_nonneg]
    rfl
  · have hempty : {E : TorusEdge d m → ℝ | trapEvent p α E u b k} = ∅ := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro htrap
      have h0 : starMinWeight p α E u k = 0 := by simp [starMinWeight, hB]
      linarith [htrap.1]
    simp [hempty]

theorem measureReal_Ioi_starMinWeight {d m nA : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (u : Fin nA ↪ DiscreteTorus d m) (hB : (starCompl u).Nonempty) (i : Fin nA)
    {t : ℝ} (ht : 0 ≤ t) :
    (edgeSpaceMeasure d m).real {E | t < starMinWeight p α E u i} =
      Real.exp (-(starRate p α u i * t)) := by
  classical
  let f : ↥(starCompl u) → TorusEdge d m := fun w ↦ starEdge u (i, w)
  have hf_inj : Function.Injective f := fun w₁ w₂ h ↦ by
    have := (starEdge u).injective h
    exact (Prod.ext_iff.mp this).2
  let S : TorusEdge d m → Set ℝ := fun e ↦
    if ∃ w : ↥(starCompl u), f w = e then Ioi (edgeNorm p e ^ (-α) * t) else Set.univ
  have hset : {E : TorusEdge d m → ℝ | t < starMinWeight p α E u i} = Set.univ.pi S := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, S]
    rw [starMinWeight_def p α E u hB i, Finset.lt_inf'_iff]
    constructor
    · intro h e
      split_ifs with he
      · obtain ⟨w, rfl⟩ := he
        have hw := h w.1 w.2
        rw [pairWeight_of_ne p α E (u_ne_starCompl u i w.2), edgeWeight_def] at hw
        have hn_pos : 0 < edgeNorm p (f w) := edgeNorm_pos hp (f w)
        have hmul : edgeNorm p (f w) ^ (-α) * edgeNorm p (f w) ^ α = 1 := by
          rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
        have hw' : t < edgeNorm p (f w) ^ α * E (f w) := hw
        calc edgeNorm p (f w) ^ (-α) * t
            < edgeNorm p (f w) ^ (-α) * (edgeNorm p (f w) ^ α * E (f w)) :=
              mul_lt_mul_of_pos_left hw' (Real.rpow_pos_of_pos hn_pos (-α))
          _ = (edgeNorm p (f w) ^ (-α) * edgeNorm p (f w) ^ α) * E (f w) := by ring
          _ = E (f w) := by rw [hmul, one_mul]
      · trivial
    · intro h w hw
      have he := h (f ⟨w, hw⟩)
      have hex : ∃ w' : ↥(starCompl u), f w' = f ⟨w, hw⟩ := ⟨⟨w, hw⟩, rfl⟩
      rw [ite_eq_left hex] at he
      rw [pairWeight_of_ne p α E (u_ne_starCompl u i hw), edgeWeight_def]
      have hn_pos : 0 < edgeNorm p (f ⟨w, hw⟩) := edgeNorm_pos hp (f ⟨w, hw⟩)
      have hmul : edgeNorm p (f ⟨w, hw⟩) ^ α * edgeNorm p (f ⟨w, hw⟩) ^ (-α) = 1 := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      have heq : f ⟨w, hw⟩ = mkTorusEdge (u_ne_starCompl u i hw) := rfl
      rw [← heq]
      calc t = (edgeNorm p (f ⟨w, hw⟩) ^ α * edgeNorm p (f ⟨w, hw⟩) ^ (-α)) * t := by
            rw [hmul, one_mul]
        _ = edgeNorm p (f ⟨w, hw⟩) ^ α * (edgeNorm p (f ⟨w, hw⟩) ^ (-α) * t) := by ring
        _ < edgeNorm p (f ⟨w, hw⟩) ^ α * E (f ⟨w, hw⟩) :=
            mul_lt_mul_of_pos_left (Set.mem_Ioi.mp he) (Real.rpow_pos_of_pos hn_pos α)
  rw [hset, measureReal_def, edgeSpaceMeasure_def, Measure.pi_pi]
  have hterm : ∀ e : TorusEdge d m, (expMeasure 1) (S e) =
      if ∃ w : ↥(starCompl u), f w = e then
        ENNReal.ofReal (Real.exp (-(edgeNorm p e ^ (-α) * t)))
      else 1 := fun e ↦ by
    dsimp [S]; split_ifs with he
    · rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos,
        ite_eq_left (mul_nonneg (Real.rpow_nonneg (edgeNorm_pos hp e).le _) ht), one_mul]
    · exact measure_univ
  simp_rw [hterm]
  have hprod_eq : (∏ e : TorusEdge d m,
      if ∃ w : ↥(starCompl u), f w = e then
        ENNReal.ofReal (Real.exp (-(edgeNorm p e ^ (-α) * t)))
      else 1) =
      ∏ w : ↥(starCompl u), ENNReal.ofReal (Real.exp (-(edgeNorm p (f w) ^ (-α) * t))) := by
    rw [← Finset.prod_filter (p := fun e ↦ ∃ w : ↥(starCompl u), f w = e)]
    refine Finset.prod_bij (fun e he ↦ (Finset.mem_filter.mp he).2.choose) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro e₁ he₁ e₂ he₂ hc
      have h1 := (Finset.mem_filter.mp he₁).2.choose_spec
      have h2 := (Finset.mem_filter.mp he₂).2.choose_spec
      rw [← h1, ← h2, hc]
    · intro w _
      refine ⟨f w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, rfl⟩⟩, ?_⟩
      exact hf_inj ((⟨w, rfl⟩ : ∃ w', f w' = f w).choose_spec)
    · intro e he
      rw [((Finset.mem_filter.mp he).2.choose_spec)]
  rw [hprod_eq, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _,
    ← Real.exp_sum, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, starRate_def, ← Finset.sum_attach (starCompl u)]
  congr 2
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  change edgeNorm p (mkTorusEdge (u_ne_starCompl u i w.2)) ^ (-α) = _
  rw [edgeNorm_mkTorusEdge]

theorem measureReal_pairWeight_lt_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    {x y : DiscreteTorus d m} (hxy : x ≠ y) {t : ℝ} (ht : 0 ≤ t) :
    (edgeSpaceMeasure d m).real {E | pairWeight p α E x y < t} ≤
      t * torusNorm p (x - y) ^ (-α) := by
  let e : TorusEdge d m := mkTorusEdge hxy
  let s : ℝ := t * torusNorm p (x - y) ^ (-α)
  have hs_nn : 0 ≤ s := mul_nonneg ht (Real.rpow_nonneg (torusNorm_nonneg hp _) _)
  have hpre : {E : TorusEdge d m → ℝ | pairWeight p α E x y < t} =
      Function.eval e ⁻¹' Iio s := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, pairWeight_of_ne p α E hxy,
      edgeWeight_def, e, edgeNorm_mkTorusEdge, s]
    have hn_pos : 0 < torusNorm p (x - y) := torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hxy)
    have hα_pos : 0 < torusNorm p (x - y) ^ α := Real.rpow_pos_of_pos hn_pos α
    have hr_pos : 0 < torusNorm p (x - y) ^ (-α) := Real.rpow_pos_of_pos hn_pos (-α)
    have hmul : torusNorm p (x - y) ^ α * torusNorm p (x - y) ^ (-α) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    constructor
    · intro h
      calc E (mkTorusEdge hxy)
          = (torusNorm p (x - y) ^ α * E (mkTorusEdge hxy)) * torusNorm p (x - y) ^ (-α) := by
            calc E (mkTorusEdge hxy) = 1 * E (mkTorusEdge hxy) := (one_mul _).symm
              _ = (torusNorm p (x - y) ^ α * torusNorm p (x - y) ^ (-α)) *
                  E (mkTorusEdge hxy) := by rw [hmul]
              _ = _ := by ring
        _ < t * torusNorm p (x - y) ^ (-α) := mul_lt_mul_of_pos_right h hr_pos
    · intro h
      calc torusNorm p (x - y) ^ α * E (mkTorusEdge hxy)
          < torusNorm p (x - y) ^ α * (t * torusNorm p (x - y) ^ (-α)) :=
            mul_lt_mul_of_pos_left h hα_pos
        _ = t * (torusNorm p (x - y) ^ α * torusNorm p (x - y) ^ (-α)) := by ring
        _ = t := by rw [hmul, mul_one]
  have hmp : MeasurePreserving (Function.eval e) (edgeSpaceMeasure d m) (expMeasure 1) := by
    rw [edgeSpaceMeasure_def]
    exact measurePreserving_eval (fun _ : TorusEdge d m ↦ expMeasure 1) e
  rw [hpre, hmp.measureReal_preimage measurableSet_Iio.nullMeasurableSet]
  refine (measureReal_mono Set.Iio_subset_Iic_self).trans ?_
  rw [← cdf_eq_real, cdf_expMeasure_eq one_pos s, ite_eq_left hs_nn, one_mul]
  linarith [Real.add_one_le_exp (-s)]

end Papers.arxiv_2311_16088
