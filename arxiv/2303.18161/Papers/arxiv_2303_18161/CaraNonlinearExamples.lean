module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Bäuerle, Tamara Göll, "Nash
   equilibria for relative investors with (non)linear price impact", arXiv:2303.18161v2,
   https://arxiv.org/abs/2303.18161, DOI: https://doi.org/10.1007/s11579-024-00356-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18161.Defs
public import Papers.arxiv_2303_18161.WienerMarket

import Papers.arxiv_2303_18161.CaraLinear
import Papers.arxiv_2303_18161.CaraNonlinear

/-!
# Nonlinear CARA Examples and Multiplicity Counterexamples

Formalizes the remainder of Section 4 (`\label{sec:nonlinear}`) of `arXiv:2303.18161v2`:
1. **Multiplicity of global maxima (`Remark 4.3`)**: constructs an explicit strictly increasing,
   continuous, bounded (hence sublinear) price-impact function `threeMaxImpact` with `g(0) = 0`
   for which `nonlinearCaraAuxObj` attains its global maximum at three distinct points (`2`, `3`,
   `4`).
2. **Signed-power price impact and concrete Wiener-space witnesses (`Example 4.4`)**: proves strict
   monotonicity, continuity, and sublinearity of `signedPowerImpact`, and instantiates Example 4.4
   (`γ = 1/2` and `γ = 1` linear baseline `0 < π^{1,*} < π^{2,*}`) together with the cubic
   superlinear market `g(x) = x^3` on canonical glued Wiener space.

## Main declarations

* `Papers.«arxiv-2303.18161».threeMaxImpact`, `Papers.«arxiv-2303.18161».threeMaxImpact_def`,
  `Papers.«arxiv-2303.18161».threeMaxImpact_zero`,
  `Papers.«arxiv-2303.18161».threeMaxImpact_continuous`,
  `Papers.«arxiv-2303.18161».threeMaxImpact_strictMono`,
  `Papers.«arxiv-2303.18161».threeMaxImpact_tendsto_div_zero`,
  `Papers.«arxiv-2303.18161».exists_strictMono_sublinear_three_global_maxima`,
  `Papers.«arxiv-2303.18161».exists_twoAgent_strictMono_sublinear_three_global_maxima`
* `Papers.«arxiv-2303.18161».signedPowerImpact_strictMono`,
  `Papers.«arxiv-2303.18161».signedPowerImpact_continuous`,
  `Papers.«arxiv-2303.18161».signedPowerImpact_tendsto_div_zero`,
  `Papers.«arxiv-2303.18161».example44Market`, `Papers.«arxiv-2303.18161».example44Params`,
  `Papers.«arxiv-2303.18161».gluedWiener_example44_sublinear_half`,
  `Papers.«arxiv-2303.18161».gluedWiener_example44_linear_baseline`,
  `Papers.«arxiv-2303.18161».gluedWiener_nonlinearCara_superlinear_cubic`

## Source correspondence

* `revision.tex` (`arXiv:2303.18161v2`), Section 4:
  `Remark 4.3` and `Example 4.4` (`\label{fig:sublinear}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 1. Remark 4.3: Three-Maxima Counterexample -/

section Remark43Counterexample

/-- Strictly increasing, continuous, bounded (hence sublinear) price-impact function vanishing at
`0`, for which `a ↦ a (1 + g a) - 2 a ^ 2` attains its global maximum `1` at `a ∈ {2, 3, 4}`. -/
def threeMaxImpact (x : ℝ) : ℝ :=
  if x ≤ 0 then min 0 x / (1 - min 0 x)
  else if x ≤ 3 / 2 then x
  else if x ≤ 2 then 3 / 2 + 4 * (x - 3 / 2)
  else if x ≤ 5 / 2 then 7 / 2 + (7 / 5) * (x - 2)
  else if x ≤ 3 then 21 / 5 + (34 / 15) * (x - 5 / 2)
  else if x ≤ 7 / 2 then 16 / 3 + (23 / 15) * (x - 3)
  else if x ≤ 4 then 61 / 10 + (23 / 10) * (x - 7 / 2)
  else 29 / 4 + (max 4 x - 4) / (1 + (max 4 x - 4))

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».threeMaxImpact`. -/
theorem threeMaxImpact_def (x : ℝ) :
    threeMaxImpact x =
      if x ≤ 0 then min 0 x / (1 - min 0 x)
      else if x ≤ 3 / 2 then x
      else if x ≤ 2 then 3 / 2 + 4 * (x - 3 / 2)
      else if x ≤ 5 / 2 then 7 / 2 + (7 / 5) * (x - 2)
      else if x ≤ 3 then 21 / 5 + (34 / 15) * (x - 5 / 2)
      else if x ≤ 7 / 2 then 16 / 3 + (23 / 15) * (x - 3)
      else if x ≤ 4 then 61 / 10 + (23 / 10) * (x - 7 / 2)
      else 29 / 4 + (max 4 x - 4) / (1 + (max 4 x - 4)) := rfl

/-- `threeMaxImpact 0 = 0`. -/
@[simp]
theorem threeMaxImpact_zero : threeMaxImpact 0 = 0 := by
  simp [threeMaxImpact_def]

/-- `threeMaxImpact` is continuous everywhere on `ℝ`. -/
theorem threeMaxImpact_continuous : Continuous threeMaxImpact := by
  have h1 : Continuous (fun x : ℝ ↦ min 0 x / (1 - min 0 x)) :=
    (continuous_const.min continuous_id).div
      (continuous_const.sub (continuous_const.min continuous_id))
      fun x ↦ by linarith [min_le_left (0 : ℝ) x]
  have h8 : Continuous (fun x : ℝ ↦ 29 / 4 + (max 4 x - 4) / (1 + (max 4 x - 4))) :=
    continuous_const.add (((continuous_const.max continuous_id).sub continuous_const).div
      (continuous_const.add ((continuous_const.max continuous_id).sub continuous_const))
      fun x ↦ by linarith [le_max_left (4 : ℝ) x])
  have c7 : Continuous (fun x : ℝ ↦ if x ≤ 4 then 61 / 10 + (23 / 10) * (x - 7 / 2) else
      29 / 4 + (max 4 x - 4) / (1 + (max 4 x - 4))) :=
    Continuous.if_le (by fun_prop) h8 continuous_id continuous_const fun x hx ↦ by
      rw [hx]; norm_num
  have c6 : Continuous (fun x : ℝ ↦ if x ≤ 7 / 2 then 16 / 3 + (23 / 15) * (x - 3) else
      if x ≤ 4 then 61 / 10 + (23 / 10) * (x - 7 / 2) else
        29 / 4 + (max 4 x - 4) / (1 + (max 4 x - 4))) :=
    Continuous.if_le (by fun_prop) c7 continuous_id continuous_const fun x hx ↦ by
      rw [hx]; norm_num
  have c5 : Continuous (fun x : ℝ ↦ if x ≤ 3 then 21 / 5 + (34 / 15) * (x - 5 / 2) else
      if x ≤ 7 / 2 then 16 / 3 + (23 / 15) * (x - 3) else
        if x ≤ 4 then 61 / 10 + (23 / 10) * (x - 7 / 2) else
          29 / 4 + (max 4 x - 4) / (1 + (max 4 x - 4))) :=
    Continuous.if_le (by fun_prop) c6 continuous_id continuous_const fun x hx ↦ by
      rw [hx]; norm_num
  have c4 : Continuous (fun x : ℝ ↦ if x ≤ 5 / 2 then 7 / 2 + (7 / 5) * (x - 2) else
      if x ≤ 3 then 21 / 5 + (34 / 15) * (x - 5 / 2) else
        if x ≤ 7 / 2 then 16 / 3 + (23 / 15) * (x - 3) else
          if x ≤ 4 then 61 / 10 + (23 / 10) * (x - 7 / 2) else
            29 / 4 + (max 4 x - 4) / (1 + (max 4 x - 4))) :=
    Continuous.if_le (by fun_prop) c5 continuous_id continuous_const fun x hx ↦ by
      rw [hx]; norm_num
  have c3 : Continuous (fun x : ℝ ↦ if x ≤ 2 then 3 / 2 + 4 * (x - 3 / 2) else
      if x ≤ 5 / 2 then 7 / 2 + (7 / 5) * (x - 2) else
        if x ≤ 3 then 21 / 5 + (34 / 15) * (x - 5 / 2) else
          if x ≤ 7 / 2 then 16 / 3 + (23 / 15) * (x - 3) else
            if x ≤ 4 then 61 / 10 + (23 / 10) * (x - 7 / 2) else
              29 / 4 + (max 4 x - 4) / (1 + (max 4 x - 4))) :=
    Continuous.if_le (by fun_prop) c4 continuous_id continuous_const fun x hx ↦ by
      rw [hx]; norm_num
  have c2 : Continuous (fun x : ℝ ↦ if x ≤ 3 / 2 then x else
      if x ≤ 2 then 3 / 2 + 4 * (x - 3 / 2) else
        if x ≤ 5 / 2 then 7 / 2 + (7 / 5) * (x - 2) else
          if x ≤ 3 then 21 / 5 + (34 / 15) * (x - 5 / 2) else
            if x ≤ 7 / 2 then 16 / 3 + (23 / 15) * (x - 3) else
              if x ≤ 4 then 61 / 10 + (23 / 10) * (x - 7 / 2) else
                29 / 4 + (max 4 x - 4) / (1 + (max 4 x - 4))) :=
    Continuous.if_le continuous_id c3 continuous_id continuous_const fun x hx ↦ by
      rw [hx]; norm_num
  exact Continuous.if_le h1 c2 continuous_id continuous_const fun x hx ↦ by
    rw [hx]; norm_num

private lemma strictMono_if_le_aux {c : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : ∀ ⦃x y⦄, x ≤ c → y ≤ c → x < y → g₁ x < g₁ y)
    (h₂ : ∀ ⦃x y⦄, c ≤ x → c ≤ y → x < y → g₂ x < g₂ y) (heq : g₁ c = g₂ c) :
    StrictMono (fun x ↦ if x ≤ c then g₁ x else g₂ x) := by
  intro x y hxy
  by_cases hx : x ≤ c <;> by_cases hy : y ≤ c
  · simpa only [hx, hy, ↓reduceIte] using h₁ hx hy hxy
  · have hcy : c < y := lt_of_not_ge hy
    simp only [hx, hy, ↓reduceIte]
    rcases eq_or_lt_of_le hx with rfl | hxc
    · rw [heq]; exact h₂ le_rfl hcy.le hcy
    · exact (h₁ hx le_rfl hxc).trans (heq ▸ h₂ le_rfl hcy.le hcy)
  · exact absurd (hxy.le.trans hy) hx
  · simpa only [hx, hy, ↓reduceIte] using h₂ (lt_of_not_ge hx).le (lt_of_not_ge hy).le hxy

/-- `threeMaxImpact` is strictly increasing everywhere on `ℝ`. -/
theorem threeMaxImpact_strictMono : StrictMono threeMaxImpact := by
  have sm8 : ∀ ⦃x y : ℝ⦄, 4 ≤ x → 4 ≤ y → x < y →
      29 / 4 + (max 4 x - 4) / (1 + (max 4 x - 4)) <
        29 / 4 + (max 4 y - 4) / (1 + (max 4 y - 4)) := fun x y hx hy hxy ↦ by
    rw [max_eq_right hx, max_eq_right hy]
    have hx1 : 0 < 1 + (x - 4) := by linarith
    have hy1 : 0 < 1 + (y - 4) := by linarith
    rw [add_lt_add_iff_left, div_lt_div_iff₀ hx1 hy1]
    nlinarith
  have sm7 := strictMono_if_le_aux (c := 4)
    (g₁ := fun x ↦ 61 / 10 + (23 / 10) * (x - 7 / 2))
    (fun _ _ _ _ h ↦ by linarith) sm8 (by norm_num)
  have sm6 := strictMono_if_le_aux (c := 7 / 2)
    (g₁ := fun x ↦ 16 / 3 + (23 / 15) * (x - 3))
    (fun _ _ _ _ h ↦ by linarith) (fun _ _ _ _ h ↦ sm7 h) (by norm_num)
  have sm5 := strictMono_if_le_aux (c := 3)
    (g₁ := fun x ↦ 21 / 5 + (34 / 15) * (x - 5 / 2))
    (fun _ _ _ _ h ↦ by linarith) (fun _ _ _ _ h ↦ sm6 h) (by norm_num)
  have sm4 := strictMono_if_le_aux (c := 5 / 2)
    (g₁ := fun x ↦ 7 / 2 + (7 / 5) * (x - 2))
    (fun _ _ _ _ h ↦ by linarith) (fun _ _ _ _ h ↦ sm5 h) (by norm_num)
  have sm3 := strictMono_if_le_aux (c := 2)
    (g₁ := fun x ↦ 3 / 2 + 4 * (x - 3 / 2))
    (fun _ _ _ _ h ↦ by linarith) (fun _ _ _ _ h ↦ sm4 h) (by norm_num)
  have sm2 := strictMono_if_le_aux (c := 3 / 2) (g₁ := fun x ↦ x)
    (fun _ _ _ _ h ↦ h) (fun _ _ _ _ h ↦ sm3 h) (by norm_num)
  have sm1 := strictMono_if_le_aux (c := 0) (g₁ := fun x ↦ min 0 x / (1 - min 0 x))
    (fun x y hx hy hxy ↦ by
      rw [min_eq_right hx, min_eq_right hy]
      have hx1 : 0 < 1 - x := by linarith
      have hy1 : 0 < 1 - y := by linarith
      rw [div_lt_div_iff₀ hx1 hy1]
      nlinarith) (fun _ _ _ _ h ↦ sm2 h) (by norm_num)
  intro x y hxy
  rw [threeMaxImpact_def, threeMaxImpact_def]
  exact sm1 hxy

/-- `threeMaxImpact` is uniformly bounded in `(-1, 33/4]` and hence sublinear. -/
theorem threeMaxImpact_tendsto_div_zero :
    Tendsto (fun x ↦ threeMaxImpact x / x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ threeMaxImpact x / x) atBot (𝓝 0) := by
  have hbd (x : ℝ) : |threeMaxImpact x| ≤ 9 := by
    rw [threeMaxImpact_def]
    split_ifs with h0 h1 h2 h3 h4 h5 h6
    · rw [min_eq_right h0, abs_div, abs_of_nonpos h0, _root_.abs_of_nonneg (by linarith)]
      rw [div_le_iff₀ (by linarith)]; linarith
    · rw [abs_of_nonneg (by by_contra hn; exact h0 (lt_of_not_ge hn).le)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
    · have hx4 : 4 ≤ x := (lt_of_not_ge h6).le
      rw [max_eq_right hx4]
      have hd : 0 < 1 + (x - 4) := by linarith
      have hv : 0 ≤ (x - 4) / (1 + (x - 4)) := div_nonneg (by linarith) hd.le
      have hv1 : (x - 4) / (1 + (x - 4)) ≤ 1 := (div_le_one hd).mpr (by linarith)
      rw [abs_of_nonneg (by linarith)]; linarith
  have hsqueeze (F : Filter ℝ) (hinv : Tendsto (fun x : ℝ ↦ 9 / |x|) F (𝓝 0)) :
      Tendsto (fun x ↦ threeMaxImpact x / x) F (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
      hinv)
    rw [Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_right (hbd x) (abs_nonneg x)
  exact ⟨hsqueeze atTop ((tendsto_const_nhds (x := (9 : ℝ))).div_atTop tendsto_abs_atTop_atTop),
    hsqueeze atBot ((tendsto_const_nhds (x := (9 : ℝ))).div_atTop tendsto_abs_atBot_atTop)⟩

private lemma threeMaxImpact_aux_le_one (a : ℝ) : a * (1 + threeMaxImpact a) - 2 * a ^ 2 ≤ 1 := by
  rw [threeMaxImpact_def]
  split_ifs with h0 h1 h2 h3 h4 h5 h6
  · rw [min_eq_right h0]
    have hd : 0 < 1 - a := by linarith
    have hg0 : 0 ≤ 1 + a / (1 - a) := by
      rw [show 1 + a / (1 - a) = 1 / (1 - a) by field_simp [hd.ne']; ring]
      exact div_nonneg zero_le_one hd.le
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hg0, sq_nonneg a]
  · have ha0 : 0 ≤ a := (lt_of_not_ge h0).le
    nlinarith [sq_nonneg (a - 1 / 2)]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2)
      (by linarith : 0 ≤ 2 * a + 1 / 2)]
  · have ha : 2 ≤ a := (lt_of_not_ge h2).le
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ 3 / 5 * a - 1 / 2)]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h4)
      (by linarith : 0 ≤ 4 / 15 * a - 1 / 3)]
  · have ha : 3 ≤ a := (lt_of_not_ge h4).le
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ 7 / 15 * a - 1 / 3)]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h6)
      (by linarith : 0 ≤ 3 / 10 * a - 1 / 4)]
  · have ha : 4 ≤ a := (lt_of_not_ge h6).le
    rw [max_eq_right ha]
    have hd : 0 < a - 3 := by linarith
    have hdiff : (a - 3) * (1 - (a * (1 + (29 / 4 + (a - 4) / (1 + (a - 4)))) - 2 * a ^ 2)) =
        (a - 4) * (2 * (a - 4) ^ 2 + (35 / 4) * (a - 4) + 15 / 4) := by
      field_simp [hd.ne']; ring
    have hpos : 0 ≤ (a - 4) * (2 * (a - 4) ^ 2 + (35 / 4) * (a - 4) + 15 / 4) :=
      mul_nonneg (sub_nonneg.mpr ha) (by nlinarith [sq_nonneg (a - 4)])
    nlinarith [hdiff ▸ hpos]

/-- Under `StrictMono g`, `Continuous g`, `g 0 = 0`, and sublinearity `g x / x → 0` as `x → ±∞`,
the objective `nonlinearCaraAuxObj` on a concrete glued Wiener market attains its global maximum `1`
at three distinct points `2`, `3`, and `4`. -/
theorem exists_strictMono_sublinear_three_global_maxima :
    let M := gluedWienerMarket 1 (by norm_num) 1 zero_lt_one 1 2 0
      (by norm_num) (by norm_num) (fun _ ↦ 0)
    let Prm : RelativeInvestorParams M.numAgents :=
      { riskTolerance := fun _ ↦ 1
        riskTolerance_pos := fun _ ↦ zero_lt_one
        concernWeight := fun _ ↦ 0
        concernWeight_nonneg := fun _ ↦ le_rfl
        concernWeight_le_one := fun _ ↦ zero_le_one }
    StrictMono threeMaxImpact ∧ Continuous threeMaxImpact ∧ threeMaxImpact 0 = 0 ∧
      Tendsto (fun x ↦ threeMaxImpact x / x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ threeMaxImpact x / x) atBot (𝓝 0) ∧
      (∀ a : ℝ, nonlinearCaraAuxObj M Prm threeMaxImpact M.agentZero 0 a ≤ 1) ∧
      nonlinearCaraAuxObj M Prm threeMaxImpact M.agentZero 0 2 = 1 ∧
      nonlinearCaraAuxObj M Prm threeMaxImpact M.agentZero 0 3 = 1 ∧
      nonlinearCaraAuxObj M Prm threeMaxImpact M.agentZero 0 4 = 1 := by
  let M := gluedWienerMarket 1 (by norm_num) 1 zero_lt_one 1 2 0
    (by norm_num) (by norm_num) (fun _ ↦ 0)
  let Prm : RelativeInvestorParams M.numAgents :=
    { riskTolerance := fun _ ↦ 1
      riskTolerance_pos := fun _ ↦ zero_lt_one
      concernWeight := fun _ ↦ 0
      concernWeight_nonneg := fun _ ↦ le_rfl
      concernWeight_le_one := fun _ ↦ zero_le_one }
  have hobj (a : ℝ) : nonlinearCaraAuxObj M Prm threeMaxImpact M.agentZero 0 a =
      a * (1 + threeMaxImpact a) - 2 * a ^ 2 := by
    rw [nonlinearCaraAuxObj_apply, nonlinearEffectiveImpact_apply]
    simp only [M, Prm, gluedWienerMarket_numAgents, gluedWienerMarket_drift,
      gluedWienerMarket_volatility, Nat.cast_one, div_one, zero_mul, sub_zero, add_zero]
    norm_num
  refine ⟨threeMaxImpact_strictMono, threeMaxImpact_continuous, threeMaxImpact_zero,
    threeMaxImpact_tendsto_div_zero.1, threeMaxImpact_tendsto_div_zero.2,
    fun a ↦ by rw [hobj a]; exact threeMaxImpact_aux_le_one a, ?_, ?_, ?_⟩ <;>
  · rw [hobj]; norm_num [threeMaxImpact_def]

/-- Two-investor (`n = 2`, positive concern weight `1/2`) witness showing that under `StrictMono g`,
`Continuous g`, `g 0 = 0`, and sublinearity `g x / x → 0`, `nonlinearCaraAuxObj` attains its
global maximum `1` at three distinct points `2`, `3`, and `4`. -/
theorem exists_twoAgent_strictMono_sublinear_three_global_maxima :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
    let M := gluedWienerMarket 2 (by norm_num) 1 zero_lt_one 1 2 0
      (by norm_num) (by norm_num) (fun _ ↦ 1)
    let Prm : RelativeInvestorParams M.numAgents :=
      { riskTolerance := fun _ ↦ 1
        riskTolerance_pos := fun _ ↦ zero_lt_one
        concernWeight := fun _ ↦ 1 / 2
        concernWeight_nonneg := fun _ ↦ by norm_num
        concernWeight_le_one := fun _ ↦ by norm_num }
    let g : ℝ → ℝ := fun x ↦ threeMaxImpact (2 * x)
    2 ≤ M.numAgents ∧ StrictMono g ∧ Continuous g ∧ g 0 = 0 ∧
      Tendsto (fun x ↦ g x / x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ g x / x) atBot (𝓝 0) ∧
      (∀ a : ℝ, nonlinearCaraAuxObj M Prm g M.agentZero 0 a ≤ 1) ∧
      nonlinearCaraAuxObj M Prm g M.agentZero 0 2 = 1 ∧
      nonlinearCaraAuxObj M Prm g M.agentZero 0 3 = 1 ∧
      nonlinearCaraAuxObj M Prm g M.agentZero 0 4 = 1 := by
  refine ⟨inferInstance, ?_⟩
  let M := gluedWienerMarket 2 (by norm_num) 1 zero_lt_one 1 2 0
    (by norm_num) (by norm_num) (fun _ ↦ 1)
  let Prm : RelativeInvestorParams M.numAgents :=
    { riskTolerance := fun _ ↦ 1
      riskTolerance_pos := fun _ ↦ zero_lt_one
      concernWeight := fun _ ↦ 1 / 2
      concernWeight_nonneg := fun _ ↦ by norm_num
      concernWeight_le_one := fun _ ↦ by norm_num }
  let g : ℝ → ℝ := fun x ↦ threeMaxImpact (2 * x)
  have hsm : StrictMono g := fun _ _ h ↦ threeMaxImpact_strictMono (by linarith)
  have hcont : Continuous g := threeMaxImpact_continuous.comp (continuous_const.mul continuous_id)
  have h0 : g 0 = 0 := by simp [g]
  have htop : Tendsto (fun x ↦ g x / x) atTop (𝓝 0) := by
    have ht :=
      (threeMaxImpact_tendsto_div_zero.1.comp (tendsto_id.const_mul_atTop two_pos)).const_mul
        (2 : ℝ)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply, id_eq, g]
    field_simp [hx.ne']
  have hbot : Tendsto (fun x ↦ g x / x) atBot (𝓝 0) := by
    have ht :=
      (threeMaxImpact_tendsto_div_zero.2.comp (tendsto_id.const_mul_atBot two_pos)).const_mul
        (2 : ℝ)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply, id_eq, g]
    field_simp [hx.ne']
  have hobj (a : ℝ) : nonlinearCaraAuxObj M Prm g M.agentZero 0 a =
      a * (1 + threeMaxImpact a) - 2 * a ^ 2 := by
    rw [nonlinearCaraAuxObj_apply, nonlinearEffectiveImpact_apply]
    simp only [M, Prm, g, gluedWienerMarket_numAgents, gluedWienerMarket_drift,
      gluedWienerMarket_volatility, Nat.cast_ofNat, zero_div, add_zero, mul_zero, sub_zero]
    rw [show 2 * (a / 2) = a by ring]
    norm_num
  refine ⟨by simp, hsm, hcont, h0, htop, hbot,
    fun a ↦ by rw [hobj a]; exact threeMaxImpact_aux_le_one a, ?_, ?_, ?_⟩ <;>
  · rw [hobj]; norm_num [threeMaxImpact_def]

end Remark43Counterexample

/-! ### 2. Example 4.4 and Concrete Wiener-Space Benchmarks -/

section Example44AndBenchmarks

/-- For `α > 0` and `γ > 0`, `signedPowerImpact α γ` is strictly increasing on `ℝ`. -/
theorem signedPowerImpact_strictMono {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    StrictMono (signedPowerImpact α γ) := by
  intro x y hxy
  rcases lt_or_ge x 0 with hx | hx <;> rcases lt_or_ge y 0 with hy | hy
  · rw [signedPowerImpact_of_neg α γ hx, signedPowerImpact_of_neg α γ hy]
    have hpow := Real.rpow_lt_rpow (neg_pos.mpr hy).le (neg_lt_neg hxy) hγ
    nlinarith
  · rw [signedPowerImpact_of_neg α γ hx, signedPowerImpact_of_nonneg α γ hy]
    have h1 : -α * (-x) ^ γ < 0 := mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hα)
      (Real.rpow_pos_of_pos (neg_pos.mpr hx) γ)
    have h2 : 0 ≤ α * y ^ γ := mul_nonneg hα.le (Real.rpow_nonneg hy γ)
    linarith
  · linarith
  · rw [signedPowerImpact_of_nonneg α γ hx, signedPowerImpact_of_nonneg α γ hy]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hγ) hα

/-- For `γ > 0`, `signedPowerImpact α γ` is continuous everywhere on `ℝ`. -/
theorem signedPowerImpact_continuous (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Continuous (signedPowerImpact α γ) := by
  have heq : signedPowerImpact α γ = fun x ↦ if x ≤ 0 then -α * (-min 0 x) ^ γ else α * x ^ γ := by
    ext x
    by_cases hx : x < 0
    · rw [signedPowerImpact_of_neg α γ hx, ite_eq_left hx.le, min_eq_right hx.le]
    · have hx0 : 0 ≤ x := not_lt.mp hx
      rw [signedPowerImpact_of_nonneg α γ hx0]
      rcases eq_or_lt_of_le hx0 with rfl | hpos
      · simp [hγ.ne']
      · rw [ite_eq_right (not_le_of_gt hpos)]
  rw [heq]
  have hcont1 : Continuous (fun x : ℝ ↦ -α * (-min 0 x) ^ γ) :=
    continuous_const.mul ((Real.continuous_rpow_const hγ.le).comp
      (continuous_const.min continuous_id).neg)
  have hcont2 : Continuous (fun x : ℝ ↦ α * x ^ γ) :=
    continuous_const.mul (Real.continuous_rpow_const hγ.le)
  exact Continuous.if_le hcont1 hcont2 continuous_id continuous_const fun x hx ↦ by
    rw [hx]; simp [hγ.ne']

/-- For `γ < 1`, `signedPowerImpact α γ` is sublinear (`g x / x → 0` as `x → ±∞`). -/
theorem signedPowerImpact_tendsto_div_zero (α : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    Tendsto (fun x ↦ signedPowerImpact α γ x / x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ signedPowerImpact α γ x / x) atBot (𝓝 0) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have htop : Tendsto (fun x ↦ signedPowerImpact α γ x / x) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ α * x ^ (-(1 - γ))) atTop (𝓝 (α * 0)) :=
      tendsto_const_nhds.mul (tendsto_rpow_neg_atTop h1γ)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [signedPowerImpact_of_nonneg α γ hx.le, mul_div_assoc]
    congr 1
    rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx]
    congr 1; ring
  have hbot : Tendsto (fun x ↦ signedPowerImpact α γ x / x) atBot (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ α * (-x) ^ (-(1 - γ))) atBot (𝓝 (α * 0)) :=
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop h1γ).comp tendsto_neg_atBot_atTop)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    rw [signedPowerImpact_of_neg α γ hx, show (-α * (-x) ^ γ) / x = α * ((-x) ^ γ / (-x)) by ring]
    congr 1
    have hnx : 0 < -x := neg_pos.mpr hx
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (-x), ← Real.rpow_add hnx]
    congr 1; ring
  exact ⟨htop, hbot⟩

/-- Canonical two-agent glued Wiener benchmark market (`n = 2`, `T = 1`, `μ = 0.03`, `σ = 0.2`,
`α = 0.01`). -/
def example44Market : PriceImpactMarket (ℕ → C(unitInterval, ℝ)) :=
  gluedWienerMarket 2 (by norm_num) 1 zero_lt_one (3 / 100) (1 / 5) (1 / 100)
    (by norm_num) (by norm_num) (fun _ ↦ 1)

/-- Two-investor preference parameters (`δ₁ = 1, δ₂ = 2, θ₁ = 0.5, θ₂ = 0.7`) for
`example44Market`. -/
def example44Params : RelativeInvestorParams 2 where
  riskTolerance := fun j ↦ if (j : ℕ) = 0 then 1 else 2
  riskTolerance_pos := fun j ↦ by fin_cases j <;> norm_num
  concernWeight := fun j ↦ if (j : ℕ) = 0 then 1 / 2 else 7 / 10
  concernWeight_nonneg := fun j ↦ by fin_cases j <;> norm_num
  concernWeight_le_one := fun j ↦ by fin_cases j <;> norm_num

/-- Sublinear signed-power witness (`γ = 1/2`) on canonical glued Wiener space:
`g = signedPowerImpact (1/100) (1/2)` is continuous, strictly increasing, vanishes at `0`, and
sublinear; for each investor `i` and constant opponent strategy `cOther`, a maximizing strategy `a*`
exists and is optimal over `IsExpQuadVarAdmissible` (and bounded strategies), while failing over
unrestricted `IsAdmissibleStrategy`. -/
theorem gluedWiener_example44_sublinear_half (i : Fin 2) (cOther : Fin 2 → ℝ) :
    let M := example44Market
    let Prm : RelativeInvestorParams M.numAgents := example44Params
    let g := signedPowerImpact (1 / 100) (1 / 2)
    let other : Fin M.numAgents → ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun j _ _ ↦ cOther j
    StrictMono g ∧ Continuous g ∧ g 0 = 0 ∧
      ∃ aStar : ℝ,
        (∀ π_i, IsExpQuadVarAdmissible M π_i →
          nonlinearCaraObjective M Prm g i (Function.update other i π_i) ≤
            nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ aStar))) ∧
        ∃ π_bad, IsAdmissibleStrategy M π_bad ∧
          nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ aStar)) <
            nonlinearCaraObjective M Prm g i (Function.update other i π_bad) := by
  let M := example44Market
  let Prm : RelativeInvestorParams M.numAgents := example44Params
  let g := signedPowerImpact (1 / 100) (1 / 2)
  let other : Fin M.numAgents → ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun j _ _ ↦ cOther j
  have hsm : StrictMono g := signedPowerImpact_strictMono (by norm_num) (by norm_num)
  have hcont : Continuous g := signedPowerImpact_continuous (1 / 100) (by norm_num)
  have h0 : g 0 = 0 := signedPowerImpact_zero (1 / 100) (by norm_num)
  obtain ⟨htop, hbot⟩ := signedPowerImpact_tendsto_div_zero (1 / 100)
    (by norm_num : (1 : ℝ) / 2 < 1)
  obtain ⟨aStar, haStar⟩ := nonlinearCaraAuxObj_exists_max M Prm hcont htop hbot i
    (∑ j ∈ Finset.univ.erase i, cOther j)
  refine ⟨hsm, hcont, h0, aStar,
    fun π_i hπ ↦ nonlinearCara_optimal_of_sublinear_expQuadVarAdmissible M Prm hcont htop hbot other
      (fun _ _ ↦ rfl) haStar hπ,
    nonlinearCara_not_optimal_of_sublinear_admissible M Prm hcont hsm.monotone other
      (fun _ _ ↦ rfl) aStar⟩

/-- Linear baseline (`γ = 1`) on canonical glued Wiener space: verifies the linear Nash equilibrium
on `example44Market` and `example44Params` over `IsExpQuadVarAdmissible` and proves
`0 < π^{1,*} < π^{2,*}`. -/
theorem gluedWiener_example44_linear_baseline :
    let M := example44Market
    let Prm : RelativeInvestorParams M.numAgents := example44Params
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact) ∧
      caraEquilibriumExistsCond M Prm ∧
      GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsExpQuadVarAdmissible M π})
        (caraObjective M Prm) (caraOptimalProfile M Prm) ∧
      0 < caraOptimalStrategy M Prm (0 : Fin 2) ∧
      caraOptimalStrategy M Prm (0 : Fin 2) < caraOptimalStrategy M Prm (1 : Fin 2) := by
  let M := example44Market
  let Prm : RelativeInvestorParams M.numAgents := example44Params
  have hsum2 (f : Fin M.numAgents → ℝ) :
      (∑ j : Fin M.numAgents, f j) =
        f ⟨0, by simp [M, example44Market]⟩ + f ⟨1, by simp [M, example44Market]⟩ := by
    have heq : (2 : ℕ) = M.numAgents := rfl
    rw [← (finCongr heq).sum_comp, Fin.sum_univ_two]
    rfl
  have hBound : ∀ j, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance j * M.impact := by
    intro j; fin_cases j <;> simp [M, example44Market, Prm, example44Params] <;> norm_num
  have hCond : caraEquilibriumExistsCond M Prm := by
    rw [caraEquilibriumExistsCond_iff, caraHatTheta_def, hsum2, hsum2]
    simp only [M, Prm, example44Market, example44Params, gluedWienerMarket_numAgents,
      gluedWienerMarket_volatility, gluedWienerMarket_impact]
    norm_num
  have hlt1 : 1 < M.numAgents := by simp [M, example44Market]
  have h01 : 0 < caraOptimalStrategy M Prm ⟨0, M.numAgents_pos⟩ ∧
      caraOptimalStrategy M Prm ⟨0, M.numAgents_pos⟩ < caraOptimalStrategy M Prm ⟨1, hlt1⟩ := by
    simp only [caraOptimalStrategy_def, caraHatTheta_def, hsum2]
    simp only [M, Prm, example44Market, example44Params, gluedWienerMarket_numAgents,
      gluedWienerMarket_drift, gluedWienerMarket_volatility, gluedWienerMarket_impact]
    norm_num
  exact ⟨inferInstance, hBound, hCond,
    caraOptimalProfile_isNashEquilibrium_of_expQuadVarAdmissible M Prm hBound hCond,
    h01.1, h01.2⟩

/-- Concrete cubic superlinear witness on canonical glued Wiener space: for `g(x) = x^3` on
`example44Market`, `g` is continuous, strictly increasing, vanishes at `0`, and admits neither a
bounded admissible best-response optimal strategy nor a constant Nash equilibrium. -/
theorem gluedWiener_nonlinearCara_superlinear_cubic :
    let M := example44Market
    let Prm : RelativeInvestorParams M.numAgents := example44Params
    let g : ℝ → ℝ := fun x ↦ x ^ 3
    StrictMono g ∧ Continuous g ∧ g 0 = 0 ∧
      (∀ (other : Fin M.numAgents → ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ)
        (cOther : Fin M.numAgents → ℝ) (i : Fin M.numAgents),
        (∀ j, j ≠ i → other j = fun _ _ ↦ cOther j) →
        ∀ π_i, IsAdmissibleStrategy M π_i → IsBoundedStrategy M π_i →
          ∃ a : ℝ, nonlinearCaraObjective M Prm g i (Function.update other i π_i) <
            nonlinearCaraObjective M Prm g i (Function.update other i (fun _ _ ↦ a))) ∧
      (∀ c : Fin M.numAgents → ℝ,
        ¬ GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsAdmissibleStrategy M π})
          (nonlinearCaraObjective M Prm g) (fun j _ _ ↦ c j)) ∧
      (∀ c : Fin M.numAgents → ℝ,
        ¬ GameTheory.IsNashEquilibriumOn (fun _ ↦ {π | IsExpQuadVarAdmissible M π})
          (nonlinearCaraObjective M Prm g) (fun j _ _ ↦ c j)) ∧
      (∀ c : Fin M.numAgents → ℝ,
        ¬ GameTheory.IsNashEquilibriumOn
          (fun _ ↦ {π | IsAdmissibleStrategy M π ∧ IsBoundedStrategy M π})
          (nonlinearCaraObjective M Prm g) (fun j _ _ ↦ c j)) := by
  let M := example44Market
  let Prm : RelativeInvestorParams M.numAgents := example44Params
  let g : ℝ → ℝ := fun x ↦ x ^ 3
  have hsm : StrictMono g := (by decide : Odd 3).strictMono_pow
  have hcont : Continuous g := by fun_prop
  have hsup : Tendsto (fun x ↦ g x / x) atTop atTop := by
    refine ((tendsto_id.atTop_mul_atTop₀ tendsto_id).congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [g, id_eq]; field_simp [hx.ne']
  refine ⟨hsm, hcont, by norm_num,
    fun _ _ _ hOther ↦
      (nonlinearCara_no_optimal_of_bounded_superlinear M Prm hcont (Or.inl hsup) _ hOther).1,
    nonlinearCara_no_constant_nash_of_superlinear M Prm (Or.inl hsup)
      (isAdmissibleStrategy_const M),
    nonlinearCara_no_constant_nash_of_superlinear M Prm (Or.inl hsup)
      (isExpQuadVarAdmissible_const M),
    nonlinearCara_no_constant_nash_of_superlinear M Prm (Or.inl hsup)
      (fun a ↦ ⟨isAdmissibleStrategy_const M a, isBoundedStrategy_const M a⟩)⟩

end Example44AndBenchmarks

end Papers.arxiv_2303_18161

end
