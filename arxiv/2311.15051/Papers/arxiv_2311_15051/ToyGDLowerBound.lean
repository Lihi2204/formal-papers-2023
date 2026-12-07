module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prin Phunyaphibarn, Junghyun Lee, Bohan
   Wang, Huishuai Zhang, Chulhee Yun, "Gradient Descent with Polyak's Momentum Finds Flatter
   Minima via Large Catapults", arXiv:2311.15051 (v3), https://arxiv.org/abs/2311.15051v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2311_15051.ToyRecurrence

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Gradient Descent Elliptical Energy Conservation and Lower Bounds for `arXiv:2311.15051v3`

Non-asymptotic and asymptotic lower bounds on `u_∞` and upper/lower bounds on the asymptotic
sharpness reduction `ΔS_∞` for gradient descent (`β = 0`) on the two-parameter ReLU scalar network
via approximate conservation of the elliptical energy `P_t = (u_t - √(2 / η))^2 + (1 / 2) v_t^2`,
from Prin Phunyaphibarn, Junghyun Lee, Bohan Wang, Huishuai Zhang, and Chulhee Yun,
*Gradient Descent with Polyak's Momentum Finds Flatter Minima via Large Catapults*
(`arXiv:2311.15051v3`).

## Main declarations

- `Papers.arxiv_2311_15051.gd_cubic_aux_ineq`,
  `Papers.arxiv_2311_15051.gd_cubic_aux_eq_at_sqrt`: cubic auxiliary inequality on `[1 / √η, ∞)`
  and tightness at `z = √(2 / η)`.
- `Papers.arxiv_2311_15051.gdEnergy_succ_eq`,
  `Papers.arxiv_2311_15051.gdEnergy_succ_le_one_add`,
  `Papers.arxiv_2311_15051.gdEnergy_succ_le_exp`: one-step GD evolution identity and
  multiplicative / exponential growth bounds for `gdEnergy`.
- `Papers.arxiv_2311_15051.gdPreCrossingEnergyBound`,
  `Papers.arxiv_2311_15051.gdEnergy_zero_le`,
  `Papers.arxiv_2311_15051.gd_nonasymptotic_lower_bound`,
  `Papers.arxiv_2311_15051.gd_uInf_lower_bound`: pre-crossing energy bound, initial energy
  estimate, quantitative non-asymptotic trajectory theorem, and existential small-`ε` theorem.
- `Papers.arxiv_2311_15051.gd_asymptotic_sharpness_bounds`,
  `Papers.arxiv_2311_15051.isBigO_sqrt_sub_uInf_gd`,
  `Papers.arxiv_2311_15051.isBigO_sharpnessDropInf_gd`,
  `Papers.arxiv_2311_15051.gd_nonasymptotic_witness`: uniform `O(√ε)` / `Ω(ε)` asymptotic bounds,
  `C_v = O(1)` oscillation bound, `Asymptotics.IsBigO` corollaries, and trajectory witness.

## Source correspondence

- `901ToyTheory.tex:207-224`: `gd_cubic_aux_ineq`,
  `gd_cubic_aux_eq_at_sqrt`.
- `901ToyTheory.tex:121-124, 192-216`: `gdEnergy_succ_eq`,
  `gdEnergy_succ_le_one_add`, `gdEnergy_succ_le_exp`.
- `901ToyTheory.tex:86-188`:
  `gdPreCrossingEnergyBound`, `gdEnergy_zero_le`, `gd_nonasymptotic_lower_bound`,
  `gd_uInf_lower_bound`, `gd_nonasymptotic_witness`.
- `005ToyExample.tex:191-208`: `gd_asymptotic_sharpness_bounds`,
  `isBigO_sqrt_sub_uInf_gd`, `isBigO_sharpnessDropInf_gd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_15051

open Filter Topology
open scoped ENNReal

/-! ### Cubic Auxiliary Inequality for the Elliptical Energy Increment -/

/-- For every positive learning rate `η > 0` and every `z ≥ 1 / √η`, the rational-quadratic
increment factor `(η^2 / 2) z^2 - 3 η + 2 √(2 η) / z` is bounded above by
`2 η^2 (z - √(2 / η))^2`. -/
theorem gd_cubic_aux_ineq {η z : ℝ} (hη : 0 < η) (hz : 1 / Real.sqrt η ≤ z) :
    (η ^ 2 / 2) * z ^ 2 - 3 * η + 2 * Real.sqrt (2 * η) / z ≤
      2 * η ^ 2 * (z - Real.sqrt (2 / η)) ^ 2 := by
  rw [Real.sqrt_mul (by norm_num) η, Real.sqrt_div (by norm_num) η]
  set s : ℝ := Real.sqrt η
  set r : ℝ := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos.mpr hη
  have hs_sq : s ^ 2 = η := Real.sq_sqrt hη.le
  have hr_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hz_pos : 0 < z := lt_of_lt_of_le (div_pos one_pos hs) hz
  have hw_ge_one : 1 ≤ s * z := by
    have hmul := mul_le_mul_of_nonneg_left hz hs.le
    rwa [mul_one_div_cancel hs.ne'] at hmul
  rw [← hs_sq]
  have h3w : 0 ≤ 3 * (s * z) - 2 * r := by
    have hsq_lt : (2 * r) ^ 2 < (3 * (s * z)) ^ 2 := by nlinarith [hr_sq]
    nlinarith [sq_nonneg (3 * (s * z) - 2 * r), Real.sqrt_nonneg 2]
  have hfac : 0 ≤ s * (s * z - r) ^ 2 * (3 * (s * z) - 2 * r) :=
    mul_nonneg (mul_nonneg hs.le (sq_nonneg _)) h3w
  have hid : 2 * z * (2 * (s ^ 2) ^ 2 * (z - r / s) ^ 2 -
      (((s ^ 2) ^ 2 / 2) * z ^ 2 - 3 * s ^ 2 + 2 * (r * s) / z)) =
      s * (s * z - r) ^ 2 * (3 * (s * z) - 2 * r) +
        s * (r ^ 2 - 2) * (2 * r - 3 * (s * z)) := by
    field_simp [hs.ne', hz_pos.ne']; ring
  rw [hr_sq] at hid
  nlinarith

/-- At `z = √(2 / η)` (`η > 0`), the domain condition `1 / √η ≤ √(2 / η)` holds and both sides of
`gd_cubic_aux_ineq` vanish identically. -/
theorem gd_cubic_aux_eq_at_sqrt {η : ℝ} (hη : 0 < η) :
    1 / Real.sqrt η ≤ Real.sqrt (2 / η) ∧
      (η ^ 2 / 2) * (Real.sqrt (2 / η)) ^ 2 - 3 * η +
          2 * Real.sqrt (2 * η) / Real.sqrt (2 / η) =
        2 * η ^ 2 * (Real.sqrt (2 / η) - Real.sqrt (2 / η)) ^ 2 := by
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one η]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by norm_num) hη.le)
  · rw [Real.sq_sqrt (div_nonneg (by norm_num) hη.le), Real.sqrt_mul (by norm_num) η,
      Real.sqrt_div (by norm_num) η]
    have hs_sq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
    field_simp [hη.ne', hs.ne', hr2.ne']
    nlinarith [hs_sq]

/-! ### One-Step Identity and Exponential Growth Bound for `gdEnergy` -/

private noncomputable abbrev uGD (η ε v₀ : ℝ) (t : ℕ) : ℝ := uSeq η 0 (unstableInitU η ε) v₀ t
private noncomputable abbrev vGD (η ε v₀ : ℝ) (t : ℕ) : ℝ := vSeq η 0 (unstableInitU η ε) v₀ t

private lemma uGD_succ_pos {η ε v₀ : ℝ} {t : ℕ} (hu : 0 ≤ uGD η ε v₀ t) :
    uGD η ε v₀ (t + 1) = (1 - η * (vGD η ε v₀ t) ^ 2) * uGD η ε v₀ t := by
  have h := uSeq_succ_gd η (unstableInitU η ε) v₀ t
  simp only [hu, ↓reduceIte, mul_one] at h
  exact h

private lemma vGD_succ_pos {η ε v₀ : ℝ} {t : ℕ} (hu : 0 ≤ uGD η ε v₀ t) :
    vGD η ε v₀ (t + 1) = (1 - η * (uGD η ε v₀ t) ^ 2) * vGD η ε v₀ t := by
  have h := vSeq_succ_gd η (unstableInitU η ε) v₀ t
  simp only [hu, ↓reduceIte, mul_one] at h
  exact h

private lemma gdEnergy_eq_uv (η ε v₀ : ℝ) (t : ℕ) :
    gdEnergy η ε v₀ t =
      (uGD η ε v₀ t - Real.sqrt (2 / η)) ^ 2 + (1 / 2 : ℝ) * (vGD η ε v₀ t) ^ 2 := by
  rw [gdEnergy_def, ellipticalEnergy_def]

/-- Exact one-step algebraic evolution of the gradient descent elliptical energy `gdEnergy`
whenever `η > 0` and `u_t > 0`. -/
theorem gdEnergy_succ_eq {η ε v₀ : ℝ} {t : ℕ} (hη : 0 < η)
    (hu : 0 < uSeq η 0 (unstableInitU η ε) v₀ t) :
    gdEnergy η ε v₀ (t + 1) =
      gdEnergy η ε v₀ t +
        (uSeq η 0 (unstableInitU η ε) v₀ t) ^ 2 *
          (vSeq η 0 (unstableInitU η ε) v₀ t) ^ 2 *
          (η ^ 2 * (vSeq η 0 (unstableInitU η ε) v₀ t) ^ 2 +
            (η ^ 2 / 2) * (uSeq η 0 (unstableInitU η ε) v₀ t) ^ 2 -
            3 * η + 2 * Real.sqrt (2 * η) / uSeq η 0 (unstableInitU η ε) v₀ t) := by
  rw [gdEnergy_eq_uv η ε v₀ (t + 1), gdEnergy_eq_uv η ε v₀ t,
    uGD_succ_pos hu.le, vGD_succ_pos hu.le]
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hsqrt : η * Real.sqrt (2 / η) = Real.sqrt (2 * η) := by
    rw [Real.sqrt_div (by norm_num) η, Real.sqrt_mul (by norm_num) η]
    have hs_sq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
    field_simp [hs.ne']; nlinarith [hs_sq]
  have hdiv : (uGD η ε v₀ t) ^ 2 * (2 * Real.sqrt (2 * η) / uGD η ε v₀ t) =
      2 * uGD η ε v₀ t * Real.sqrt (2 * η) := by field_simp [hu.ne']
  calc ((1 - η * (vGD η ε v₀ t) ^ 2) * uGD η ε v₀ t - Real.sqrt (2 / η)) ^ 2 +
        (1 / 2 : ℝ) * ((1 - η * (uGD η ε v₀ t) ^ 2) * vGD η ε v₀ t) ^ 2
      = (uGD η ε v₀ t - Real.sqrt (2 / η)) ^ 2 + (1 / 2 : ℝ) * (vGD η ε v₀ t) ^ 2 +
          ((uGD η ε v₀ t) ^ 2 * (vGD η ε v₀ t) ^ 2 *
            (η ^ 2 * (vGD η ε v₀ t) ^ 2 + (η ^ 2 / 2) * (uGD η ε v₀ t) ^ 2 - 3 * η) +
            2 * uGD η ε v₀ t * (vGD η ε v₀ t) ^ 2 * (η * Real.sqrt (2 / η))) := by ring
    _ = (uGD η ε v₀ t - Real.sqrt (2 / η)) ^ 2 + (1 / 2 : ℝ) * (vGD η ε v₀ t) ^ 2 +
          (uGD η ε v₀ t) ^ 2 * (vGD η ε v₀ t) ^ 2 *
            (η ^ 2 * (vGD η ε v₀ t) ^ 2 + (η ^ 2 / 2) * (uGD η ε v₀ t) ^ 2 - 3 * η +
              2 * Real.sqrt (2 * η) / uGD η ε v₀ t) := by
        rw [hsqrt]; linear_combination -(vGD η ε v₀ t) ^ 2 * hdiv

/-- Multiplicative one-step bound `P_{t+1} ≤ (1 + 2 η^2 u_t^2 v_t^2) P_t` for gradient descent
whenever `η > 0` and `u_t ≥ 1 / √η`. -/
theorem gdEnergy_succ_le_one_add {η ε v₀ : ℝ} {t : ℕ} (hη : 0 < η)
    (hu : 1 / Real.sqrt η ≤ uSeq η 0 (unstableInitU η ε) v₀ t) :
    gdEnergy η ε v₀ (t + 1) ≤
      (1 + 2 * η ^ 2 * (uSeq η 0 (unstableInitU η ε) v₀ t) ^ 2 *
        (vSeq η 0 (unstableInitU η ε) v₀ t) ^ 2) * gdEnergy η ε v₀ t := by
  have hu_pos : 0 < uGD η ε v₀ t := lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr hη)) hu
  have hstep := gdEnergy_succ_eq (ε := ε) (v₀ := v₀) hη hu_pos
  have hcub := gd_cubic_aux_ineq hη hu
  have hinner : η ^ 2 * (vGD η ε v₀ t) ^ 2 + (η ^ 2 / 2) * (uGD η ε v₀ t) ^ 2 - 3 * η +
      2 * Real.sqrt (2 * η) / uGD η ε v₀ t ≤
      η ^ 2 * (vGD η ε v₀ t) ^ 2 + 2 * η ^ 2 * (uGD η ε v₀ t - Real.sqrt (2 / η)) ^ 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner
    (by positivity : 0 ≤ (uGD η ε v₀ t) ^ 2 * (vGD η ε v₀ t) ^ 2)
  have halg : gdEnergy η ε v₀ t + (uGD η ε v₀ t) ^ 2 * (vGD η ε v₀ t) ^ 2 *
      (η ^ 2 * (vGD η ε v₀ t) ^ 2 + 2 * η ^ 2 * (uGD η ε v₀ t - Real.sqrt (2 / η)) ^ 2) =
      (1 + 2 * η ^ 2 * (uGD η ε v₀ t) ^ 2 * (vGD η ε v₀ t) ^ 2) * gdEnergy η ε v₀ t := by
    rw [gdEnergy_eq_uv]; ring
  linarith

/-- Exponential one-step bound `P_{t+1} ≤ P_t exp(2 η^2 u_t^2 v_t^2)` for gradient descent
whenever `η > 0` and `u_t ≥ 1 / √η`. -/
theorem gdEnergy_succ_le_exp {η ε v₀ : ℝ} {t : ℕ} (hη : 0 < η)
    (hu : 1 / Real.sqrt η ≤ uSeq η 0 (unstableInitU η ε) v₀ t) :
    gdEnergy η ε v₀ (t + 1) ≤
      gdEnergy η ε v₀ t *
        Real.exp (2 * η ^ 2 * (uSeq η 0 (unstableInitU η ε) v₀ t) ^ 2 *
          (vSeq η 0 (unstableInitU η ε) v₀ t) ^ 2) := by
  let x := 2 * η ^ 2 * (uGD η ε v₀ t) ^ 2 * (vGD η ε v₀ t) ^ 2
  calc gdEnergy η ε v₀ (t + 1)
      ≤ (1 + x) * gdEnergy η ε v₀ t := gdEnergy_succ_le_one_add hη hu
    _ = gdEnergy η ε v₀ t * (x + 1) := by ring
    _ ≤ gdEnergy η ε v₀ t * Real.exp x :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (gdEnergy_nonneg η ε v₀ t)

private lemma gdEnergy_add_le_exp_sum {η ε v₀ : ℝ} (hη : 0 < η) (a d : ℕ)
    (hu : ∀ k < d, 1 / Real.sqrt η ≤ uGD η ε v₀ (a + k)) :
    gdEnergy η ε v₀ (a + d) ≤
      gdEnergy η ε v₀ a *
        Real.exp (2 * η ^ 2 * ∑ k ∈ Finset.range d,
          (uGD η ε v₀ (a + k)) ^ 2 * (vGD η ε v₀ (a + k)) ^ 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := gdEnergy_succ_le_exp (ε := ε) (v₀ := v₀) (t := a + d) hη
      (hu d (Nat.lt_succ_self d))
    have hprev := ih (fun k hk ↦ hu k (Nat.lt_succ_of_lt hk))
    have hidx : a + (d + 1) = a + d + 1 := by omega
    rw [hidx, Finset.sum_range_succ, mul_add, Real.exp_add, ← mul_assoc, ← mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_right hprev (Real.exp_nonneg _))

/-! ### Non-Asymptotic Pre-Crossing and Post-Crossing Energy Analysis -/

/-- Explicit pre-crossing elliptical energy bound expression
`(ε / η + (1 / 2) v₀^2) exp(2 (2 + ε) √((2 + ε) / (2 - ε)) + 2 (2 + ε) √(2 ε / (2 - ε)))`
for gradient descent. -/
noncomputable def gdPreCrossingEnergyBound (η ε v₀ : ℝ) : ℝ :=
  (ε / η + (1 / 2 : ℝ) * v₀ ^ 2) *
    Real.exp (2 * (2 + ε) * Real.sqrt ((2 + ε) / (2 - ε)) +
      2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε)))

/-- Definitional unfolding of `gdPreCrossingEnergyBound`. -/
theorem gdPreCrossingEnergyBound_def (η ε v₀ : ℝ) :
    gdPreCrossingEnergyBound η ε v₀ =
      (ε / η + (1 / 2 : ℝ) * v₀ ^ 2) *
        Real.exp (2 * (2 + ε) * Real.sqrt ((2 + ε) / (2 - ε)) +
          2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) := by rfl

private lemma sqrt_add_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) - Real.sqrt b ≤ Real.sqrt a := by
  have hle : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
    apply Real.sqrt_le_sqrt
    calc a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
      _ ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  linarith

/-- Initial elliptical energy estimate `P_0 ≤ ε / η + (1 / 2) v₀^2` for `η > 0` and `ε ≥ 0`. -/
theorem gdEnergy_zero_le {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε) (v₀ : ℝ) :
    gdEnergy η ε v₀ 0 ≤ ε / η + (1 / 2 : ℝ) * v₀ ^ 2 := by
  rw [gdEnergy_def, ellipticalEnergy_def, uSeq_zero, vSeq_zero, unstableInitU_def]
  have h0 : 0 ≤ Real.sqrt ((2 + ε) / η) - Real.sqrt (2 / η) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hη.le))
  have hle : Real.sqrt ((2 + ε) / η) - Real.sqrt (2 / η) ≤ Real.sqrt (ε / η) := by
    rw [show (2 + ε) / η = ε / η + 2 / η by ring]
    exact sqrt_add_sub_sqrt_le (div_nonneg hε hη.le) (div_nonneg (by norm_num) hη.le)
  have hsq : (Real.sqrt ((2 + ε) / η) - Real.sqrt (2 / η)) ^ 2 ≤ ε / η := by
    calc (Real.sqrt ((2 + ε) / η) - Real.sqrt (2 / η)) ^ 2
        ≤ Real.sqrt (ε / η) ^ 2 := by nlinarith [Real.sqrt_nonneg (ε / η)]
      _ = ε / η := Real.sq_sqrt (div_nonneg hε hη.le)
  linarith

private lemma one_div_sqrt_le_sqrt_two_sub {η ε : ℝ} (hη : 0 < η) (hε1 : ε < 1) :
    1 / Real.sqrt η ≤ Real.sqrt ((2 - ε) / η) := by
  rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one η]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hη.le)

private lemma pre_crossing_invariant {η ε v₀ : ℝ}
    (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hpre : (ε + (1 / 2 : ℝ) * η * v₀ ^ 2) *
      Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) < 1 / 2) :
    ∀ s : ℕ, (s : ℕ∞) < tauU η 0 ε v₀ →
      Real.sqrt ((2 - ε) / η) ≤ uGD η ε v₀ s ∧
      gdEnergy η ε v₀ s ≤
        (ε / η + (1 / 2 : ℝ) * v₀ ^ 2) *
          Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) ∧
      η * (vGD η ε v₀ s) ^ 2 < 1 ∧
      0 < uGD η ε v₀ (s + 1) := by
  intro s
  refine Nat.strongRecOn s fun s ih hs ↦ ?_
  have h2m : 0 < 2 - ε := by linarith
  have hc_pos : 0 < Real.sqrt ((2 - ε) / η) := Real.sqrt_pos.mpr (div_pos h2m hη)
  have hus_ge : Real.sqrt ((2 - ε) / η) ≤ uGD η ε v₀ s := by
    cases s with
    | zero =>
      rw [uGD, uSeq_zero, unstableInitU_def]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hη.le)
    | succ m =>
      have hm_lt : (m : ℕ∞) < tauU η 0 ε v₀ :=
        lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hs
      have hpos : 0 < uGD η ε v₀ (m + 1) := (ih m (Nat.lt_succ_self m) hm_lt).2.2.2
      rw [← Real.sqrt_sq hpos.le]
      exact Real.sqrt_le_sqrt (le_uSeq_sq_of_lt_tauU hs)
  have huk_ge : ∀ k ≤ s, Real.sqrt ((2 - ε) / η) ≤ uGD η ε v₀ k := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hus_ge
    · exact (ih k hlt (lt_trans (Nat.cast_lt.mpr hlt) hs)).1
  have htel := gdEnergy_add_le_exp_sum (ε := ε) (v₀ := v₀) hη 0 s fun k hk ↦ by
    simpa using (one_div_sqrt_le_sqrt_two_sub hη hε1).trans (huk_ge k hk.le)
  simp only [zero_add] at htel
  have hant := uSeq_antitone hη.le le_rfl (unstableInitU η ε) v₀
  have hu0_sq : (uGD η ε v₀ 0) ^ 2 = (2 + ε) / η := by
    rw [uGD, uSeq_zero]; exact unstableInitU_sq hη (by linarith)
  have hsum_uv : 2 * η ^ 2 * ∑ k ∈ Finset.range s, (uGD η ε v₀ k) ^ 2 * (vGD η ε v₀ k) ^ 2 ≤
      2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε)) := by
    have hterm : ∀ k ∈ Finset.range s, (uGD η ε v₀ k) ^ 2 * (vGD η ε v₀ k) ^ 2 ≤
        ((2 + ε) / η) * ((uGD η ε v₀ k - uGD η ε v₀ (k + 1)) /
          (η * Real.sqrt ((2 - ε) / η))) := by
      intro k hk
      have huk_c : Real.sqrt ((2 - ε) / η) ≤ uGD η ε v₀ k := huk_ge k (Finset.mem_range.mp hk).le
      have huk_pos : 0 < uGD η ε v₀ k := lt_of_lt_of_le hc_pos huk_c
      have huk_sq : (uGD η ε v₀ k) ^ 2 ≤ (2 + ε) / η := by
        rw [← hu0_sq]; nlinarith [hant (Nat.zero_le k)]
      have hstep_u := uGD_succ_pos (ε := ε) (v₀ := v₀) huk_pos.le
      have hv_eq : (vGD η ε v₀ k) ^ 2 =
          (uGD η ε v₀ k - uGD η ε v₀ (k + 1)) / (η * uGD η ε v₀ k) := by
        have hne : η * uGD η ε v₀ k ≠ 0 := mul_ne_zero hη.ne' huk_pos.ne'
        field_simp [hne]; linarith
      have hv_le : (vGD η ε v₀ k) ^ 2 ≤
          (uGD η ε v₀ k - uGD η ε v₀ (k + 1)) / (η * Real.sqrt ((2 - ε) / η)) := by
        rw [hv_eq]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hant (Nat.le_succ k)))
          (mul_pos hη hc_pos) (mul_le_mul_of_nonneg_left huk_c hη.le)
      exact (mul_le_mul_of_nonneg_right huk_sq (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hv_le (by positivity))
    have hsum_le := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_range_sub' (uGD η ε v₀) s] at hsum_le
    have hu0_sub_us : uGD η ε v₀ 0 - uGD η ε v₀ s ≤ Real.sqrt (2 * ε / η) := by
      have h1 : uGD η ε v₀ 0 - uGD η ε v₀ s ≤
          Real.sqrt ((2 + ε) / η) - Real.sqrt ((2 - ε) / η) := by
        rw [uGD, uSeq_zero, unstableInitU_def]; linarith
      rw [show (2 + ε) / η = 2 * ε / η + (2 - ε) / η by ring] at h1
      exact h1.trans (sqrt_add_sub_sqrt_le (by positivity) (by positivity))
    have hquot : Real.sqrt (2 * ε / η) / Real.sqrt ((2 - ε) / η) =
        Real.sqrt (2 * ε / (2 - ε)) := by
      rw [← Real.sqrt_div (by positivity : 0 ≤ 2 * ε / η)]
      congr 1; field_simp [hη.ne', h2m.ne']
    calc 2 * η ^ 2 * ∑ k ∈ Finset.range s, (uGD η ε v₀ k) ^ 2 * (vGD η ε v₀ k) ^ 2
        ≤ 2 * η ^ 2 * (((2 + ε) / η) *
            ((uGD η ε v₀ 0 - uGD η ε v₀ s) / (η * Real.sqrt ((2 - ε) / η)))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * (2 + ε) * ((uGD η ε v₀ 0 - uGD η ε v₀ s) / Real.sqrt ((2 - ε) / η)) := by
          field_simp [hη.ne', hc_pos.ne']
      _ ≤ 2 * (2 + ε) * (Real.sqrt (2 * ε / η) / Real.sqrt ((2 - ε) / η)) := by gcongr
      _ = 2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε)) := by rw [hquot]
  have hPs : gdEnergy η ε v₀ s ≤ (ε / η + (1 / 2 : ℝ) * v₀ ^ 2) *
      Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) :=
    htel.trans (mul_le_mul (gdEnergy_zero_le hη hε0.le v₀) (Real.exp_le_exp.mpr hsum_uv)
      (Real.exp_nonneg _) (by positivity))
  have hvs : η * (vGD η ε v₀ s) ^ 2 < 1 := by
    have hv_half : (1 / 2 : ℝ) * (vGD η ε v₀ s) ^ 2 ≤ gdEnergy η ε v₀ s := by
      rw [gdEnergy_eq_uv]; nlinarith [sq_nonneg (uGD η ε v₀ s - Real.sqrt (2 / η))]
    have hmul : (1 / 2 : ℝ) * (η * (vGD η ε v₀ s) ^ 2) ≤
        (ε + (1 / 2 : ℝ) * η * v₀ ^ 2) *
          Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) := by
      calc (1 / 2 : ℝ) * (η * (vGD η ε v₀ s) ^ 2)
          ≤ η * gdEnergy η ε v₀ s := by nlinarith
        _ ≤ η * ((ε / η + (1 / 2 : ℝ) * v₀ ^ 2) *
              Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε)))) :=
            mul_le_mul_of_nonneg_left hPs hη.le
        _ = (ε + (1 / 2 : ℝ) * η * v₀ ^ 2) *
              Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) := by field_simp [hη.ne']
    linarith
  have hus_pos : 0 < uGD η ε v₀ s := lt_of_lt_of_le hc_pos hus_ge
  refine ⟨hus_ge, hPs, hvs, ?_⟩
  rw [uGD_succ_pos hus_pos.le]
  exact mul_pos (by linarith) hus_pos

private lemma gd_tauU_lt_top {η ε v₀ : ℝ}
    (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε < 1) (hv0 : 0 < v₀ ^ 2)
    (hpre : (ε + (1 / 2 : ℝ) * η * v₀ ^ 2) *
      Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) < 1 / 2)
    (hpost :
      Real.sqrt (gdPreCrossingEnergyBound η ε v₀ *
        Real.exp (4 * η * gdPreCrossingEnergyBound η ε v₀ / ε)) ≤
        Real.sqrt (2 / η) - 1 / Real.sqrt η) :
    tauU η 0 ε v₀ < ⊤ := by
  by_contra hge
  have htop : tauU η 0 ε v₀ = ⊤ := top_unique (not_lt.mp hge)
  have h2m : 0 < 2 - ε := by linarith
  have hc_pos : 0 < Real.sqrt ((2 - ε) / η) := Real.sqrt_pos.mpr (div_pos h2m hη)
  have hB_nn : 0 ≤ gdPreCrossingEnergyBound η ε v₀ := by
    rw [gdPreCrossingEnergyBound_def]; positivity
  have hB_le : η * gdPreCrossingEnergyBound η ε v₀ ≤ 1 / 4 := by
    have hsqrt_B : Real.sqrt (gdPreCrossingEnergyBound η ε v₀) ≤ 1 / (2 * Real.sqrt η) := by
      have h1 : Real.sqrt (gdPreCrossingEnergyBound η ε v₀) ≤
          Real.sqrt (2 / η) - 1 / Real.sqrt η :=
        (Real.sqrt_le_sqrt (le_mul_of_one_le_right hB_nn
          (Real.one_le_exp (by positivity)))).trans hpost
      have hr2 : Real.sqrt 2 - 1 ≤ 1 / 2 := by
        have : Real.sqrt 2 ≤ 3 / 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      have h2 : Real.sqrt (2 / η) - 1 / Real.sqrt η ≤ 1 / (2 * Real.sqrt η) := by
        rw [Real.sqrt_div (by norm_num) η,
          show Real.sqrt 2 / Real.sqrt η - 1 / Real.sqrt η =
            (Real.sqrt 2 - 1) / Real.sqrt η by ring,
          show 1 / (2 * Real.sqrt η) = (1 / 2 : ℝ) / Real.sqrt η by ring]
        exact div_le_div_of_nonneg_right hr2 (Real.sqrt_nonneg η)
      exact h1.trans h2
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_B
    have hs : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    rw [Real.mul_self_sqrt hB_nn] at hsq
    have hrhs : 1 / (2 * Real.sqrt η) * (1 / (2 * Real.sqrt η)) = 1 / (4 * η) := by
      have hs2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
      field_simp [hs.ne', hη.ne']; nlinarith [hs2]
    rw [hrhs, le_div_iff₀ (by positivity)] at hsq
    linarith
  let L : ℕ → ℝ := fun t ↦ (η / 4) * (uGD η ε v₀ t) ^ 4 - (uGD η ε v₀ t) ^ 2 + (vGD η ε v₀ t) ^ 2
  have hL0_le : ∀ t : ℕ, L 0 ≤ L t := by
    refine Nat.rec le_rfl fun t ih ↦ ih.trans ?_
    have ht_lt : (t : ℕ∞) < tauU η 0 ε v₀ := by rw [htop]; exact ENat.natCast_lt_top t
    obtain ⟨hut_ge, hPt_le, _, _⟩ := pre_crossing_invariant hη hε0 hε1 hpre t ht_lt
    have hut_pos : 0 < uGD η ε v₀ t := lt_of_lt_of_le hc_pos hut_ge
    have hut_sq : 1 ≤ η * (uGD η ε v₀ t) ^ 2 := by
      have := (div_le_iff₀ hη).mp (le_uSeq_sq_of_lt_tauU ht_lt)
      linarith
    have hPt_B : gdEnergy η ε v₀ t ≤ gdPreCrossingEnergyBound η ε v₀ := by
      rw [gdPreCrossingEnergyBound_def]
      refine hPt_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (2 + ε))
        (Real.sqrt_nonneg ((2 + ε) / (2 - ε)))]
    have hvt_le : η * (vGD η ε v₀ t) ^ 2 ≤ 1 / 2 := by
      have hv_half : (1 / 2 : ℝ) * (vGD η ε v₀ t) ^ 2 ≤ gdEnergy η ε v₀ t := by
        rw [gdEnergy_eq_uv]; nlinarith [sq_nonneg (uGD η ε v₀ t - Real.sqrt (2 / η))]
      nlinarith
    have hdiff : L (t + 1) - L t = (η * (vGD η ε v₀ t) ^ 2) ^ 2 * (uGD η ε v₀ t) ^ 2 *
        ((η * (uGD η ε v₀ t) ^ 2 / 4) * ((η * (vGD η ε v₀ t) ^ 2 - 2) ^ 2 + 2) - 1) := by
      dsimp only [L]
      rw [uGD_succ_pos hut_pos.le, vGD_succ_pos hut_pos.le]; ring
    have hfac : 0 ≤ (η * (uGD η ε v₀ t) ^ 2 / 4) *
        ((η * (vGD η ε v₀ t) ^ 2 - 2) ^ 2 + 2) - 1 := by
      have : (17 / 4 : ℝ) ≤ (η * (vGD η ε v₀ t) ^ 2 - 2) ^ 2 + 2 := by nlinarith
      nlinarith
    have hnn : 0 ≤ L (t + 1) - L t := by rw [hdiff]; positivity
    linarith
  have hant := uSeq_antitone hη.le le_rfl (unstableInitU η ε) v₀
  have hu0_sq : η * (uGD η ε v₀ 0) ^ 2 = 2 + ε := by
    rw [uGD, uSeq_zero, unstableInitU_sq hη (by linarith)]; field_simp [hη.ne']
  have hstep_drop : ∀ t : ℕ, Real.sqrt η * v₀ ^ 2 ≤ uGD η ε v₀ t - uGD η ε v₀ (t + 1) := by
    intro t
    have ht_lt : (t : ℕ∞) < tauU η 0 ε v₀ := by rw [htop]; exact ENat.natCast_lt_top t
    have hut_ge := (pre_crossing_invariant hη hε0 hε1 hpre t ht_lt).1
    have hut_1 : 1 / Real.sqrt η ≤ uGD η ε v₀ t :=
      (one_div_sqrt_le_sqrt_two_sub hη hε1).trans hut_ge
    have hut_pos : 0 < uGD η ε v₀ t := lt_of_lt_of_le hc_pos hut_ge
    have h_lo : 2 - ε ≤ η * (uGD η ε v₀ t) ^ 2 := by
      have := (div_le_iff₀ hη).mp (le_uSeq_sq_of_lt_tauU ht_lt); linarith
    have h_hi : η * (uGD η ε v₀ t) ^ 2 ≤ 2 + ε := by
      rw [← hu0_sq]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hant (Nat.zero_le t)]) hη.le
    have hG_le : (η / 4) * (uGD η ε v₀ t) ^ 4 - (uGD η ε v₀ t) ^ 2 ≤
        (η / 4) * (uGD η ε v₀ 0) ^ 4 - (uGD η ε v₀ 0) ^ 2 := by
      have hid : 4 * η * (((η / 4) * (uGD η ε v₀ t) ^ 4 - (uGD η ε v₀ t) ^ 2) -
          ((η / 4) * (uGD η ε v₀ 0) ^ 4 - (uGD η ε v₀ 0) ^ 2)) =
          (η * (uGD η ε v₀ t) ^ 2 - 2) ^ 2 - (η * (uGD η ε v₀ 0) ^ 2 - 2) ^ 2 := by ring
      have hsq : (η * (uGD η ε v₀ t) ^ 2 - 2) ^ 2 ≤ (η * (uGD η ε v₀ 0) ^ 2 - 2) ^ 2 := by
        rw [hu0_sq]; nlinarith
      nlinarith
    have hvt : v₀ ^ 2 ≤ (vGD η ε v₀ t) ^ 2 := by
      have hLt := hL0_le t
      dsimp only [L] at hLt
      rw [vGD, vSeq_zero] at hLt; linarith
    have hs_eq : η * (1 / Real.sqrt η) = Real.sqrt η := by
      have hs : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
      have hs2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
      field_simp [hs.ne']; nlinarith [hs2]
    have hu_step := uGD_succ_pos (ε := ε) (v₀ := v₀) hut_pos.le
    calc Real.sqrt η * v₀ ^ 2
        = (η * (1 / Real.sqrt η)) * v₀ ^ 2 := by rw [hs_eq]
      _ ≤ (η * uGD η ε v₀ t) * (vGD η ε v₀ t) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hut_1 hη.le) hvt hv0.le (by positivity)
      _ = uGD η ε v₀ t - uGD η ε v₀ (t + 1) := by linarith
  have hdelta : 0 < Real.sqrt η * v₀ ^ 2 := mul_pos (Real.sqrt_pos.mpr hη) hv0
  obtain ⟨N, hN⟩ := exists_nat_gt (uGD η ε v₀ 0 / (Real.sqrt η * v₀ ^ 2))
  have hsum : (N : ℝ) * (Real.sqrt η * v₀ ^ 2) ≤ uGD η ε v₀ 0 - uGD η ε v₀ N := by
    have hle := Finset.sum_le_sum (s := Finset.range N) fun t _ ↦ hstep_drop t
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub' (uGD η ε v₀) N] using hle
  have huN_pos : 0 < uGD η ε v₀ N :=
    lt_of_lt_of_le hc_pos (pre_crossing_invariant hη hε0 hε1 hpre N
      (by rw [htop]; exact ENat.natCast_lt_top N)).1
  linarith [(div_lt_iff₀ hdelta).mp hN]

private lemma gd_energy_tauUNat_le {η ε v₀ : ℝ}
    (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hpre : (ε + (1 / 2 : ℝ) * η * v₀ ^ 2) *
      Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) < 1 / 2)
    (htau : tauU η 0 ε v₀ < ⊤) :
    gdEnergy η ε v₀ (tauUNat η 0 ε v₀) ≤ gdPreCrossingEnergyBound η ε v₀ := by
  have hτ_ne : tauUNat η 0 ε v₀ ≠ 0 := fun h0 ↦ by
    have hsq := uSeq_tauUNat_sq_lt htau
    rw [h0, uSeq_zero, unstableInitU_sq hη (by linarith)] at hsq
    linarith [(div_lt_div_iff_of_pos_right hη).mp hsq]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, tauUNat η 0 ε v₀ = m + 1 := ⟨tauUNat η 0 ε v₀ - 1, by omega⟩
  have hm_lt : (m : ℕ∞) < tauU η 0 ε v₀ := by
    rw [← coe_tauUNat_of_lt_top htau]; exact Nat.cast_lt.mpr (by omega)
  obtain ⟨hum_ge, hPm_le, _, hum1_pos⟩ := pre_crossing_invariant hη hε0 hε1 hpre m hm_lt
  have h2m : 0 < 2 - ε := by linarith
  have hc_pos : 0 < Real.sqrt ((2 - ε) / η) := Real.sqrt_pos.mpr (div_pos h2m hη)
  have hum_pos : 0 < uGD η ε v₀ m := lt_of_lt_of_le hc_pos hum_ge
  have hstep_P := gdEnergy_succ_le_exp (ε := ε) (v₀ := v₀) (t := m) hη
    ((one_div_sqrt_le_sqrt_two_sub hη hε1).trans hum_ge)
  have hant := uSeq_antitone hη.le le_rfl (unstableInitU η ε) v₀
  have hum_sq : (uGD η ε v₀ m) ^ 2 ≤ (2 + ε) / η := by
    have hu0 : (uGD η ε v₀ 0) ^ 2 = (2 + ε) / η := by
      rw [uGD, uSeq_zero]; exact unstableInitU_sq hη (by linarith)
    rw [← hu0]; nlinarith [hant (Nat.zero_le m)]
  have hvm_eq : η * (vGD η ε v₀ m) ^ 2 = (uGD η ε v₀ m - uGD η ε v₀ (m + 1)) / uGD η ε v₀ m := by
    have hu_step := uGD_succ_pos (ε := ε) (v₀ := v₀) hum_pos.le
    field_simp [hum_pos.ne']; linarith
  have hvm_le : η * (vGD η ε v₀ m) ^ 2 ≤ Real.sqrt ((2 + ε) / (2 - ε)) := by
    have hnum_le : uGD η ε v₀ m - uGD η ε v₀ (m + 1) ≤ Real.sqrt ((2 + ε) / η) := by
      have h0 : uGD η ε v₀ 0 = Real.sqrt ((2 + ε) / η) := by rw [uGD, uSeq_zero, unstableInitU_def]
      linarith [hant (Nat.zero_le m)]
    calc η * (vGD η ε v₀ m) ^ 2
        = (uGD η ε v₀ m - uGD η ε v₀ (m + 1)) / uGD η ε v₀ m := hvm_eq
      _ ≤ Real.sqrt ((2 + ε) / η) / Real.sqrt ((2 - ε) / η) :=
          div_le_div₀ (Real.sqrt_nonneg _) hnum_le hc_pos hum_ge
      _ = Real.sqrt ((2 + ε) / (2 - ε)) := by
          rw [← Real.sqrt_div (by positivity : 0 ≤ (2 + ε) / η)]
          congr 1; field_simp [hη.ne', h2m.ne']
  have hexp_term : 2 * η ^ 2 * (uGD η ε v₀ m) ^ 2 * (vGD η ε v₀ m) ^ 2 ≤
      2 * (2 + ε) * Real.sqrt ((2 + ε) / (2 - ε)) := by
    calc 2 * η ^ 2 * (uGD η ε v₀ m) ^ 2 * (vGD η ε v₀ m) ^ 2
        ≤ 2 * η ^ 2 * ((2 + ε) / η) * (vGD η ε v₀ m) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hum_sq (sq_nonneg (vGD η ε v₀ m))
          nlinarith [sq_nonneg η]
      _ = 2 * (2 + ε) * (η * (vGD η ε v₀ m) ^ 2) := by field_simp [hη.ne']
      _ ≤ 2 * (2 + ε) * Real.sqrt ((2 + ε) / (2 - ε)) :=
          mul_le_mul_of_nonneg_left hvm_le (by positivity)
  rw [hm, gdPreCrossingEnergyBound_def]
  calc gdEnergy η ε v₀ (m + 1)
      ≤ ((ε / η + (1 / 2 : ℝ) * v₀ ^ 2) *
          Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε)))) *
          Real.exp (2 * (2 + ε) * Real.sqrt ((2 + ε) / (2 - ε))) :=
        hstep_P.trans (mul_le_mul hPm_le (Real.exp_le_exp.mpr hexp_term)
          (Real.exp_nonneg _) (by positivity))
    _ = (ε / η + (1 / 2 : ℝ) * v₀ ^ 2) *
          Real.exp (2 * (2 + ε) * Real.sqrt ((2 + ε) / (2 - ε)) +
            2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) := by
        rw [mul_assoc, ← Real.exp_add, add_comm (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε)))]

private lemma geom_sum_sq_one_sub_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (d : ℕ) :
    ∑ k ∈ Finset.range d, ((1 - ε) ^ 2) ^ k ≤ 1 / (ε * (2 - ε)) := by
  let r : ℝ := (1 - ε) ^ 2
  have h1mr : 1 - r = ε * (2 - ε) := by dsimp only [r]; ring
  have htel : (1 - r) * ∑ k ∈ Finset.range d, r ^ k = 1 - r ^ d := by
    induction d with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀' (by nlinarith : 0 < ε * (2 - ε)), ← h1mr, htel]
  linarith [pow_nonneg (sq_nonneg (1 - ε)) d]

private lemma post_energy_le_bound {η ε v₀ : ℝ}
    (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε < 1)
    (htau : tauU η 0 ε v₀ < ⊤)
    (hP_tau : gdEnergy η ε v₀ (tauUNat η 0 ε v₀) ≤ gdPreCrossingEnergyBound η ε v₀) :
    gdEnergy η ε v₀ (tauUNat η 0 ε v₀) *
      Real.exp (4 * η ^ 2 * (uGD η ε v₀ (tauUNat η 0 ε v₀)) ^ 2 *
        gdEnergy η ε v₀ (tauUNat η 0 ε v₀) / (ε * (2 - ε))) ≤
      gdPreCrossingEnergyBound η ε v₀ *
        Real.exp (4 * η * gdPreCrossingEnergyBound η ε v₀ / ε) := by
  have h2m : 0 < 2 - ε := by linarith
  have huτ_sq : η * (uGD η ε v₀ (tauUNat η 0 ε v₀)) ^ 2 ≤ 2 - ε := by
    have := (lt_div_iff₀ hη).mp (uSeq_tauUNat_sq_lt htau); linarith
  have hB_nn : 0 ≤ gdPreCrossingEnergyBound η ε v₀ :=
    (gdEnergy_nonneg _ _ _ _).trans hP_tau
  have hexp_le : 4 * η ^ 2 * (uGD η ε v₀ (tauUNat η 0 ε v₀)) ^ 2 *
      gdEnergy η ε v₀ (tauUNat η 0 ε v₀) / (ε * (2 - ε)) ≤
      4 * η * gdPreCrossingEnergyBound η ε v₀ / ε := by
    rw [div_le_div_iff₀ (mul_pos hε0 h2m) hε0]
    have h1 : (uGD η ε v₀ (tauUNat η 0 ε v₀)) ^ 2 * gdEnergy η ε v₀ (tauUNat η 0 ε v₀) ≤
        ((2 - ε) / η) * gdPreCrossingEnergyBound η ε v₀ :=
      mul_le_mul (uSeq_tauUNat_sq_lt htau).le hP_tau (gdEnergy_nonneg _ _ _ _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * η ^ 2 * ε)
    have heq : 4 * η ^ 2 * ε * (((2 - ε) / η) * gdPreCrossingEnergyBound η ε v₀) =
        4 * η * gdPreCrossingEnergyBound η ε v₀ * (ε * (2 - ε)) := by
      field_simp [hη.ne']
    linarith
  exact mul_le_mul hP_tau (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _) hB_nn

private lemma post_crossing_invariant {η ε v₀ : ℝ}
    (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε < 1)
    (htau : tauU η 0 ε v₀ < ⊤)
    (hP_tau : gdEnergy η ε v₀ (tauUNat η 0 ε v₀) ≤ gdPreCrossingEnergyBound η ε v₀)
    (hpost :
      Real.sqrt (gdPreCrossingEnergyBound η ε v₀ *
        Real.exp (4 * η * gdPreCrossingEnergyBound η ε v₀ / ε)) ≤
        Real.sqrt (2 / η) - 1 / Real.sqrt η) :
    (∀ d : ℕ,
      1 / Real.sqrt η ≤ uGD η ε v₀ (tauUNat η 0 ε v₀ + d) ∧
      gdEnergy η ε v₀ (tauUNat η 0 ε v₀ + d) ≤
        gdEnergy η ε v₀ (tauUNat η 0 ε v₀) *
          Real.exp (4 * η ^ 2 * (uGD η ε v₀ (tauUNat η 0 ε v₀)) ^ 2 *
            gdEnergy η ε v₀ (tauUNat η 0 ε v₀) / (ε * (2 - ε)))) ∧
    (∀ k : ℕ,
      (vGD η ε v₀ (tauUNat η 0 ε v₀ + k)) ^ 2 ≤
        (vGD η ε v₀ (tauUNat η 0 ε v₀)) ^ 2 * ((1 - ε) ^ 2) ^ k) := by
  let τ := tauUNat η 0 ε v₀
  let Pτ := gdEnergy η ε v₀ τ
  let M := Pτ * Real.exp (4 * η ^ 2 * (uGD η ε v₀ τ) ^ 2 * Pτ / (ε * (2 - ε)))
  have h2m : 0 < 2 - ε := by linarith
  have hPτ_nn : 0 ≤ Pτ := gdEnergy_nonneg η ε v₀ τ
  have hsqrtM : Real.sqrt M ≤ Real.sqrt (2 / η) - 1 / Real.sqrt η :=
    (Real.sqrt_le_sqrt (post_energy_le_bound hη hε0 hε1 htau hP_tau)).trans hpost
  have hu_of_P : ∀ n : ℕ, gdEnergy η ε v₀ n ≤ M → 1 / Real.sqrt η ≤ uGD η ε v₀ n := by
    intro n hPn
    have hsq : (uGD η ε v₀ n - Real.sqrt (2 / η)) ^ 2 ≤ M := by
      have : (uGD η ε v₀ n - Real.sqrt (2 / η)) ^ 2 ≤ gdEnergy η ε v₀ n := by
        rw [gdEnergy_eq_uv]; nlinarith [sq_nonneg (vGD η ε v₀ n)]
      exact this.trans hPn
    have habs : |uGD η ε v₀ n - Real.sqrt (2 / η)| ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    linarith [neg_abs_le (uGD η ε v₀ n - Real.sqrt (2 / η))]
  have hant := uSeq_antitone hη.le le_rfl (unstableInitU η ε) v₀
  have hv_step : ∀ k : ℕ, 1 / Real.sqrt η ≤ uGD η ε v₀ (τ + k) →
      (vGD η ε v₀ (τ + k + 1)) ^ 2 ≤ (vGD η ε v₀ (τ + k)) ^ 2 * (1 - ε) ^ 2 := by
    intro k huk
    have huk_nn : 0 ≤ uGD η ε v₀ (τ + k) := le_trans (by positivity) huk
    have h_lo : 1 ≤ η * (uGD η ε v₀ (τ + k)) ^ 2 := by
      have hs : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
      have hmul := mul_le_mul_of_nonneg_left huk hs.le
      rw [mul_one_div_cancel hs.ne'] at hmul
      have hsq : 1 ≤ Real.sqrt η ^ 2 * (uGD η ε v₀ (τ + k)) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt hη.le] at hsq
    have h_hi : η * (uGD η ε v₀ (τ + k)) ^ 2 ≤ 2 - ε := by
      have hsq : (uGD η ε v₀ (τ + k)) ^ 2 ≤ (uGD η ε v₀ τ) ^ 2 := by
        nlinarith [hant (Nat.le_add_right τ k)]
      have := (le_div_iff₀ hη).mp (hsq.trans (uSeq_tauUNat_sq_lt htau).le); linarith
    rw [vGD_succ_pos huk_nn, mul_pow, mul_comm ((1 - η * (uGD η ε v₀ (τ + k)) ^ 2) ^ 2)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have hmain : ∀ d : ℕ, 1 / Real.sqrt η ≤ uGD η ε v₀ (τ + d) ∧ gdEnergy η ε v₀ (τ + d) ≤ M := by
    intro d
    refine Nat.strongRecOn d fun d ih ↦ ?_
    rcases eq_zero_or_pos d with rfl | hd_pos
    · simp only [add_zero]
      have h0 : Pτ ≤ M := le_mul_of_one_le_right hPτ_nn (Real.one_le_exp (by positivity))
      exact ⟨hu_of_P τ h0, h0⟩
    · have hvk_le : ∀ k < d,
          (vGD η ε v₀ (τ + k)) ^ 2 ≤ (vGD η ε v₀ τ) ^ 2 * ((1 - ε) ^ 2) ^ k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have hk_lt : k < d := Nat.lt_of_succ_lt hk
          rw [show τ + (k + 1) = τ + k + 1 by omega, pow_succ ((1 - ε) ^ 2) k, ← mul_assoc]
          exact (hv_step k (ih k hk_lt).1).trans
            (mul_le_mul_of_nonneg_right (ihk hk_lt) (sq_nonneg _))
      have htel := gdEnergy_add_le_exp_sum (ε := ε) (v₀ := v₀) hη τ d fun k hk ↦ (ih k hk).1
      have hsum_uv : 2 * η ^ 2 * ∑ k ∈ Finset.range d,
          (uGD η ε v₀ (τ + k)) ^ 2 * (vGD η ε v₀ (τ + k)) ^ 2 ≤
          4 * η ^ 2 * (uGD η ε v₀ τ) ^ 2 * Pτ / (ε * (2 - ε)) := by
        have hterm : ∀ k ∈ Finset.range d,
            (uGD η ε v₀ (τ + k)) ^ 2 * (vGD η ε v₀ (τ + k)) ^ 2 ≤
              (uGD η ε v₀ τ) ^ 2 * ((vGD η ε v₀ τ) ^ 2 * ((1 - ε) ^ 2) ^ k) := by
          intro k hk
          have hk_lt : k < d := Finset.mem_range.mp hk
          have huk_nn : 0 ≤ uGD η ε v₀ (τ + k) := le_trans (by positivity) (ih k hk_lt).1
          have hu_sq : (uGD η ε v₀ (τ + k)) ^ 2 ≤ (uGD η ε v₀ τ) ^ 2 := by
            nlinarith [hant (Nat.le_add_right τ k)]
          exact mul_le_mul hu_sq (hvk_le k hk_lt) (sq_nonneg _) (sq_nonneg _)
        have hsum1 := Finset.sum_le_sum hterm
        rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum1
        have hvτ_le : (vGD η ε v₀ τ) ^ 2 ≤ 2 * Pτ := by
          have : (1 / 2 : ℝ) * (vGD η ε v₀ τ) ^ 2 ≤ gdEnergy η ε v₀ τ := by
            rw [gdEnergy_eq_uv]; nlinarith [sq_nonneg (uGD η ε v₀ τ - Real.sqrt (2 / η))]
          linarith
        calc 2 * η ^ 2 * ∑ k ∈ Finset.range d,
              (uGD η ε v₀ (τ + k)) ^ 2 * (vGD η ε v₀ (τ + k)) ^ 2
            ≤ 2 * η ^ 2 * ((uGD η ε v₀ τ) ^ 2 * ((vGD η ε v₀ τ) ^ 2 *
                ∑ k ∈ Finset.range d, ((1 - ε) ^ 2) ^ k)) :=
              mul_le_mul_of_nonneg_left hsum1 (by positivity)
          _ ≤ 2 * η ^ 2 * ((uGD η ε v₀ τ) ^ 2 * ((2 * Pτ) * (1 / (ε * (2 - ε))))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
              exact mul_le_mul hvτ_le (geom_sum_sq_one_sub_le hε0 hε1 d)
                (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = 4 * η ^ 2 * (uGD η ε v₀ τ) ^ 2 * Pτ / (ε * (2 - ε)) := by ring
      have hPd : gdEnergy η ε v₀ (τ + d) ≤ M :=
        htel.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_uv) hPτ_nn)
      exact ⟨hu_of_P (τ + d) hPd, hPd⟩
  refine ⟨hmain, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ihk =>
    rw [show τ + (k + 1) = τ + k + 1 by omega, pow_succ ((1 - ε) ^ 2) k, ← mul_assoc]
    exact (hv_step k (hmain k).1).trans (mul_le_mul_of_nonneg_right ihk (sq_nonneg _))

/-- Quantitative non-asymptotic lower bound for gradient descent (`β = 0`) on the ReLU scalar
network: under explicit pre-crossing and post-crossing energy smallness conditions on `(η, ε, v₀)`,
the trajectory stays strictly inside `{u > 0}` (`τ₀ = ∞`), crosses `{u^2 < (2 - ε) / η}` in finite
time (`τ_u < ∞`), satisfies `P_{τ_u} ≤ gdPreCrossingEnergyBound η ε v₀`, maintains `u_t ≥ 1 / √η`
and exponential energy control for all `t ≥ τ_u`, and converges to `u_∞` bounded below in terms of
`P_{τ_u}` and `u_{τ_u}`. -/
theorem gd_nonasymptotic_lower_bound {η ε v₀ : ℝ}
    (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε < 1) (hv0 : 0 < v₀ ^ 2)
    (hpre : (ε + (1 / 2 : ℝ) * η * v₀ ^ 2) *
      Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) < 1 / 2)
    (hpost :
      Real.sqrt (gdPreCrossingEnergyBound η ε v₀ *
        Real.exp (4 * η * gdPreCrossingEnergyBound η ε v₀ / ε)) ≤
        Real.sqrt (2 / η) - 1 / Real.sqrt η) :
    (tauZero η 0 (unstableInitU η ε) v₀ = ⊤ ∧ tauU η 0 ε v₀ < ⊤) ∧
    gdEnergy η ε v₀ (tauUNat η 0 ε v₀) ≤ gdPreCrossingEnergyBound η ε v₀ ∧
    (∀ t : ℕ, tauUNat η 0 ε v₀ ≤ t →
      1 / Real.sqrt η ≤ uSeq η 0 (unstableInitU η ε) v₀ t ∧
      gdEnergy η ε v₀ t ≤
        gdEnergy η ε v₀ (tauUNat η 0 ε v₀) *
          Real.exp (4 * η ^ 2 *
            (uSeq η 0 (unstableInitU η ε) v₀ (tauUNat η 0 ε v₀)) ^ 2 *
            gdEnergy η ε v₀ (tauUNat η 0 ε v₀) / (ε * (2 - ε)))) ∧
    Real.sqrt (2 / η) -
      Real.sqrt (gdEnergy η ε v₀ (tauUNat η 0 ε v₀) *
        Real.exp (4 * η ^ 2 *
          (uSeq η 0 (unstableInitU η ε) v₀ (tauUNat η 0 ε v₀)) ^ 2 *
          gdEnergy η ε v₀ (tauUNat η 0 ε v₀) / (ε * (2 - ε)))) ≤
      uInf η 0 (unstableInitU η ε) v₀ := by
  have htau : tauU η 0 ε v₀ < ⊤ := gd_tauU_lt_top hη hε0 hε1 hv0 hpre hpost
  have hP_tau := gd_energy_tauUNat_le hη hε0 hε1 hpre htau
  obtain ⟨hpost_inv, _⟩ := post_crossing_invariant hη hε0 hε1 htau hP_tau hpost
  let τ := tauUNat η 0 ε v₀
  let M := gdEnergy η ε v₀ τ *
    Real.exp (4 * η ^ 2 * (uGD η ε v₀ τ) ^ 2 * gdEnergy η ε v₀ τ / (ε * (2 - ε)))
  have htail : ∀ t : ℕ, τ ≤ t → 1 / Real.sqrt η ≤ uGD η ε v₀ t ∧ gdEnergy η ε v₀ t ≤ M := by
    intro t ht; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; exact hpost_inv d
  have htau0 : tauZero η 0 (unstableInitU η ε) v₀ = ⊤ := by
    rw [tauZero_eq_top_iff]; intro n
    by_cases hn : τ ≤ n
    · exact le_trans (by positivity) (htail n hn).1
    · have hlt : (n : ℕ∞) < tauU η 0 ε v₀ := by
        rw [← coe_tauUNat_of_lt_top htau]; exact Nat.cast_lt.mpr (Nat.lt_of_not_ge hn)
      exact le_trans (Real.sqrt_nonneg _) (pre_crossing_invariant hη hε0 hε1 hpre n hlt).1
  have hant := uSeq_antitone hη.le le_rfl (unstableInitU η ε) v₀
  have hlow_ge : ∀ t : ℕ, τ ≤ t → Real.sqrt (2 / η) - Real.sqrt M ≤ uGD η ε v₀ t := by
    intro t ht
    have hsq : (uGD η ε v₀ t - Real.sqrt (2 / η)) ^ 2 ≤ M := by
      have : (uGD η ε v₀ t - Real.sqrt (2 / η)) ^ 2 ≤ gdEnergy η ε v₀ t := by
        rw [gdEnergy_eq_uv]; nlinarith [sq_nonneg (vGD η ε v₀ t)]
      exact this.trans (htail t ht).2
    have habs : |uGD η ε v₀ t - Real.sqrt (2 / η)| ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    linarith [neg_abs_le (uGD η ε v₀ t - Real.sqrt (2 / η))]
  refine ⟨⟨htau0, htau⟩, hP_tau, htail, ?_⟩
  rw [uInf_def]
  refine le_csInf ⟨uGD η ε v₀ 0, 0, rfl⟩ ?_
  rintro _ ⟨t, rfl⟩
  by_cases ht : τ ≤ t
  · exact hlow_ge t ht
  · exact (hlow_ge τ le_rfl).trans (hant (Nat.le_of_not_ge ht))

/-! ### Uniform Thresholds, Asymptotic Bounds, `C_v = O(1)`, and Concrete Witness -/

private lemma gd_coeffCvENN_le {η ε v₀ : ℝ}
    (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε < 1)
    (htau : tauU η 0 ε v₀ < ⊤)
    (hP_tau : gdEnergy η ε v₀ (tauUNat η 0 ε v₀) ≤ gdPreCrossingEnergyBound η ε v₀)
    (hpost :
      Real.sqrt (gdPreCrossingEnergyBound η ε v₀ *
        Real.exp (4 * η * gdPreCrossingEnergyBound η ε v₀ / ε)) ≤
        Real.sqrt (2 / η) - 1 / Real.sqrt η) :
    coeffCvENN η 0 ε v₀ ≤
      ENNReal.ofReal (2 * gdEnergy η ε v₀ (tauUNat η 0 ε v₀) / (ε * (2 - ε))) := by
  obtain ⟨_, hv_geom⟩ := post_crossing_invariant hη hε0 hε1 htau hP_tau hpost
  let τ := tauUNat η 0 ε v₀
  have hvτ_le : (vGD η ε v₀ τ) ^ 2 ≤ 2 * gdEnergy η ε v₀ τ := by
    rw [gdEnergy_eq_uv]; nlinarith [sq_nonneg (uGD η ε v₀ τ - Real.sqrt (2 / η))]
  have hrange : ∀ d : ℕ, ∑ k ∈ Finset.range d, ENNReal.ofReal ((vGD η ε v₀ (τ + k)) ^ 2) ≤
      ENNReal.ofReal (2 * gdEnergy η ε v₀ τ / (ε * (2 - ε))) := fun d ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    apply ENNReal.ofReal_le_ofReal
    calc ∑ k ∈ Finset.range d, (vGD η ε v₀ (τ + k)) ^ 2
        ≤ (vGD η ε v₀ τ) ^ 2 * ∑ k ∈ Finset.range d, ((1 - ε) ^ 2) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hv_geom k
      _ ≤ (2 * gdEnergy η ε v₀ τ) * (1 / (ε * (2 - ε))) :=
          mul_le_mul hvτ_le (geom_sum_sq_one_sub_le hε0 hε1 d)
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (mul_nonneg zero_le_two (gdEnergy_nonneg _ _ _ _))
      _ = 2 * gdEnergy η ε v₀ τ / (ε * (2 - ε)) := by ring
  rw [coeffCvENN_def, show (1 + (0 : ℝ)) / (1 - 0) = 1 by norm_num,
    ENNReal.ofReal_one, one_mul, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (Finset.sum_le_sum_of_subset fun k hk ↦ ?_).trans (hrange (s.sup id + 1))
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))

private lemma exists_uniform_gd_threshold {η_min η_max K : ℝ}
    (hη_min : 0 < η_min) (hη_le : η_min ≤ η_max) (hK : 0 < K) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ M₂ > 0, ∃ M₃ > 0,
      ∀ ⦃η ε v₀ : ℝ⦄, η ∈ Set.Icc η_min η_max → ε ∈ Set.Ioo 0 ε₀ →
        0 < v₀ ^ 2 → v₀ ^ 2 ≤ K * ε →
          ε ≤ 1 / 2 ∧
          (ε + (1 / 2 : ℝ) * η * v₀ ^ 2) *
            Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) < 1 / 2 ∧
          gdPreCrossingEnergyBound η ε v₀ ≤ M₂ * ε ∧
          gdPreCrossingEnergyBound η ε v₀ *
            Real.exp (4 * η * gdPreCrossingEnergyBound η ε v₀ / ε) ≤ M₃ * ε ∧
          Real.sqrt M₃ * Real.sqrt ε ≤ Real.sqrt (2 / η) - 1 / Real.sqrt η := by
  have hη_max : 0 < η_max := lt_of_lt_of_le hη_min hη_le
  let M₁ : ℝ := (1 + (1 / 2 : ℝ) * η_max * K) * Real.exp 5
  let M₂ : ℝ := (1 / η_min + (1 / 2 : ℝ) * K) * Real.exp 15
  let M₃ : ℝ := M₂ * Real.exp (4 * η_max * M₂)
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  have hM₃ : 0 < M₃ := by positivity
  have hr2_gt : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  let δ_post : ℝ := ((Real.sqrt 2 - 1) / (Real.sqrt η_max * Real.sqrt M₃)) ^ 2
  let ε₀ : ℝ := min (1 / 2) (min (1 / (2 * M₁)) δ_post)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, ⟨hε₀_pos, (min_le_left _ _).trans_lt (by norm_num)⟩, M₂, hM₂, M₃, hM₃, ?_⟩
  intro η ε v₀ ⟨hη_lo, hη_hi⟩ ⟨hε0, hε_lt⟩ hv0_pos hv0_le
  have hη : 0 < η := lt_of_lt_of_le hη_min hη_lo
  have hε_half : ε ≤ 1 / 2 := hε_lt.le.trans (min_le_left _ _)
  have h2m : 0 < 2 - ε := by linarith
  have hs1 : Real.sqrt (2 * ε / (2 - ε)) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one h2m).mpr (by linarith))
  have hs2 : Real.sqrt ((2 + ε) / (2 - ε)) ≤ 2 := by
    conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ h2m]; linarith
  have hexp5 : 2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε)) ≤ 5 := by
    calc 2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))
        ≤ 5 * 1 := mul_le_mul (by linarith) hs1 (Real.sqrt_nonneg _) (by norm_num)
      _ = 5 := mul_one 5
  have hexp15 : 2 * (2 + ε) * Real.sqrt ((2 + ε) / (2 - ε)) +
      2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε)) ≤ 15 := by
    have : 2 * (2 + ε) * Real.sqrt ((2 + ε) / (2 - ε)) ≤ 5 * 2 :=
      mul_le_mul (by linarith) hs2 (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hpre : (ε + (1 / 2 : ℝ) * η * v₀ ^ 2) *
      Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) < 1 / 2 := by
    have hcoef : ε + (1 / 2 : ℝ) * η * v₀ ^ 2 ≤ (1 + (1 / 2 : ℝ) * η_max * K) * ε := by
      have := mul_le_mul hη_hi hv0_le hv0_pos.le hη_max.le; linarith
    have hle : (ε + (1 / 2 : ℝ) * η * v₀ ^ 2) *
        Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) ≤ M₁ * ε := by
      calc (ε + (1 / 2 : ℝ) * η * v₀ ^ 2) *
            Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε)))
          ≤ ((1 + (1 / 2 : ℝ) * η_max * K) * ε) * Real.exp 5 :=
            mul_le_mul hcoef (Real.exp_le_exp.mpr hexp5) (Real.exp_nonneg _) (by positivity)
        _ = M₁ * ε := by dsimp only [M₁]; ring
    have hε_M₁ : ε < 1 / (2 * M₁) :=
      lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(lt_div_iff₀' (by positivity : 0 < 2 * M₁)).mp hε_M₁]
  have hB_le : gdPreCrossingEnergyBound η ε v₀ ≤ M₂ * ε := by
    rw [gdPreCrossingEnergyBound_def]
    have hcoef : ε / η + (1 / 2 : ℝ) * v₀ ^ 2 ≤ (1 / η_min + (1 / 2 : ℝ) * K) * ε := by
      have hdiv := div_le_div_of_nonneg_left hε0.le hη_min hη_lo
      have : ε / η_min = (1 / η_min) * ε := by ring
      linarith
    calc (ε / η + (1 / 2 : ℝ) * v₀ ^ 2) *
          Real.exp (2 * (2 + ε) * Real.sqrt ((2 + ε) / (2 - ε)) +
            2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε)))
        ≤ ((1 / η_min + (1 / 2 : ℝ) * K) * ε) * Real.exp 15 :=
          mul_le_mul hcoef (Real.exp_le_exp.mpr hexp15) (Real.exp_nonneg _) (by positivity)
      _ = M₂ * ε := by dsimp only [M₂]; ring
  have hB_nn : 0 ≤ gdPreCrossingEnergyBound η ε v₀ := by
    rw [gdPreCrossingEnergyBound_def]; positivity
  have hBexp_le : gdPreCrossingEnergyBound η ε v₀ *
      Real.exp (4 * η * gdPreCrossingEnergyBound η ε v₀ / ε) ≤ M₃ * ε := by
    have harg : 4 * η * gdPreCrossingEnergyBound η ε v₀ / ε ≤ 4 * η_max * M₂ := by
      rw [div_le_iff₀ hε0]
      have := mul_le_mul hη_hi hB_le hB_nn hη_max.le; linarith
    calc gdPreCrossingEnergyBound η ε v₀ *
          Real.exp (4 * η * gdPreCrossingEnergyBound η ε v₀ / ε)
        ≤ (M₂ * ε) * Real.exp (4 * η_max * M₂) :=
          mul_le_mul hB_le (Real.exp_le_exp.mpr harg) (Real.exp_nonneg _) (by positivity)
      _ = M₃ * ε := by dsimp only [M₃]; ring
  have hgap : Real.sqrt M₃ * Real.sqrt ε ≤ Real.sqrt (2 / η) - 1 / Real.sqrt η := by
    have hε_post : ε ≤ δ_post :=
      hε_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hs_eps : Real.sqrt ε ≤ (Real.sqrt 2 - 1) / (Real.sqrt η_max * Real.sqrt M₃) := by
      rw [← Real.sqrt_sq (by positivity :
        0 ≤ (Real.sqrt 2 - 1) / (Real.sqrt η_max * Real.sqrt M₃))]
      exact Real.sqrt_le_sqrt hε_post
    have hs_max : 0 < Real.sqrt η_max := Real.sqrt_pos.mpr hη_max
    have hs_M3 : 0 < Real.sqrt M₃ := Real.sqrt_pos.mpr hM₃
    calc Real.sqrt M₃ * Real.sqrt ε
        ≤ Real.sqrt M₃ * ((Real.sqrt 2 - 1) / (Real.sqrt η_max * Real.sqrt M₃)) :=
          mul_le_mul_of_nonneg_left hs_eps hs_M3.le
      _ = (Real.sqrt 2 - 1) / Real.sqrt η_max := by field_simp [hs_max.ne', hs_M3.ne']
      _ ≤ (Real.sqrt 2 - 1) / Real.sqrt η :=
          div_le_div_of_nonneg_left hr2_gt.le (Real.sqrt_pos.mpr hη) (Real.sqrt_le_sqrt hη_hi)
      _ = Real.sqrt (2 / η) - 1 / Real.sqrt η := by rw [Real.sqrt_div (by norm_num) η]; ring
  exact ⟨hε_half, hpre, hB_le, hBexp_le, hgap⟩

/-- For any fixed learning rate `η > 0`, there exists `ε₀ ∈ (0, 1)` such that whenever
`0 < v₀^2 < ε < ε₀`, gradient descent (`β = 0`) satisfies `τ₀ = ∞`, `τ_u < ∞`,
`P_{τ_u} ≤ gdPreCrossingEnergyBound η ε v₀`, and the explicit exponential energy lower bound on
`u_∞`. -/
theorem gd_uInf_lower_bound {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ ⦃ε v₀ : ℝ⦄,
      0 < v₀ ^ 2 → v₀ ^ 2 < ε → ε < ε₀ →
        tauZero η 0 (unstableInitU η ε) v₀ = ⊤ ∧
        tauU η 0 ε v₀ < ⊤ ∧
        gdEnergy η ε v₀ (tauUNat η 0 ε v₀) ≤ gdPreCrossingEnergyBound η ε v₀ ∧
        Real.sqrt (2 / η) -
          Real.sqrt (gdEnergy η ε v₀ (tauUNat η 0 ε v₀) *
            Real.exp (4 * η ^ 2 *
              (uSeq η 0 (unstableInitU η ε) v₀ (tauUNat η 0 ε v₀)) ^ 2 *
              gdEnergy η ε v₀ (tauUNat η 0 ε v₀) / (ε * (2 - ε)))) ≤
          uInf η 0 (unstableInitU η ε) v₀ := by
  obtain ⟨ε₀, hε₀, _, _, M₃, hM₃, huni⟩ := exists_uniform_gd_threshold hη le_rfl zero_lt_one
  refine ⟨ε₀, hε₀, fun ε v₀ hv0_pos hv0_lt hε_lt ↦ ?_⟩
  have hε0 : 0 < ε := lt_trans hv0_pos hv0_lt
  obtain ⟨hε_half, hpre, _, hBexp, hgap⟩ :=
    huni ⟨le_rfl, le_rfl⟩ ⟨hε0, hε_lt⟩ hv0_pos (by linarith)
  have hpost : Real.sqrt (gdPreCrossingEnergyBound η ε v₀ *
      Real.exp (4 * η * gdPreCrossingEnergyBound η ε v₀ / ε)) ≤
      Real.sqrt (2 / η) - 1 / Real.sqrt η := by
    refine (Real.sqrt_le_sqrt hBexp).trans ?_
    rwa [Real.sqrt_mul hM₃.le]
  obtain ⟨⟨htau0, htau⟩, hP_tau, _, huInf⟩ :=
    gd_nonasymptotic_lower_bound hη hε0 (by linarith) hv0_pos hpre hpost
  exact ⟨htau0, htau, hP_tau, huInf⟩

/-- Uniform quantitative and asymptotic characterization for gradient descent (`β = 0`) over any
compact positive learning-rate interval `[η_min, η_max]` (`0 < η_min ≤ η_max`) and initialization
scale `v₀^2 ≤ K ε` (`K > 0`): for sufficiently small `ε ∈ (0, ε₀)`, `u_∞ ≥ √(2 / η) - C₁ √ε`,
`ΔS_∞ ≤ C₂ √ε`, `ΔS_∞ > 2 ε / η`, and the oscillation series `C_v` is finite and uniformly bounded
by `C₃`. -/
theorem gd_asymptotic_sharpness_bounds {η_min η_max K : ℝ}
    (hη_min : 0 < η_min) (hη_le : η_min ≤ η_max) (hK : 0 < K) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ ⦃η ε v₀ : ℝ⦄, η ∈ Set.Icc η_min η_max → ε ∈ Set.Ioo 0 ε₀ →
        0 < v₀ ^ 2 → v₀ ^ 2 ≤ K * ε →
          Real.sqrt (2 / η) - C₁ * Real.sqrt ε ≤
            uInf η 0 (unstableInitU η ε) v₀ ∧
          sharpnessDropInf η 0 ε v₀ ≤ C₂ * Real.sqrt ε ∧
          2 * ε / η < sharpnessDropInf η 0 ε v₀ ∧
          (coeffCvENN η 0 ε v₀ ≠ ⊤ ∧ (coeffCvENN η 0 ε v₀).toReal ≤ C₃) := by
  obtain ⟨ε₀, hε₀, M₂, hM₂, M₃, hM₃, huni⟩ := exists_uniform_gd_threshold hη_min hη_le hK
  let C₁ : ℝ := Real.sqrt M₃
  let C₂ : ℝ := 1 / η_min + 2 * Real.sqrt (2 / η_min) * C₁
  let C₃ : ℝ := 2 * M₂
  refine ⟨ε₀, hε₀, C₁, Real.sqrt_pos.mpr hM₃, C₂, by positivity, C₃, by positivity, ?_⟩
  intro η ε v₀ hη_mem hε_mem hv0_pos hv0_le
  have hη : 0 < η := lt_of_lt_of_le hη_min hη_mem.1
  have hε0 : 0 < ε := hε_mem.1
  obtain ⟨hε_half, hpre, hB_le, hBexp_le, hgap⟩ := huni hη_mem hε_mem hv0_pos hv0_le
  have hε1 : ε < 1 := by linarith
  have hsqrt_M3 : Real.sqrt (gdPreCrossingEnergyBound η ε v₀ *
      Real.exp (4 * η * gdPreCrossingEnergyBound η ε v₀ / ε)) ≤ C₁ * Real.sqrt ε := by
    rw [← Real.sqrt_mul hM₃.le]; exact Real.sqrt_le_sqrt hBexp_le
  have hpost := hsqrt_M3.trans hgap
  obtain ⟨⟨htau0, htau⟩, hP_tau, _, huInf_raw⟩ :=
    gd_nonasymptotic_lower_bound hη hε0 hε1 hv0_pos hpre hpost
  have huInf_C1 : Real.sqrt (2 / η) - C₁ * Real.sqrt ε ≤ uInf η 0 (unstableInitU η ε) v₀ := by
    have hle := (Real.sqrt_le_sqrt (post_energy_le_bound hη hε0 hε1 htau hP_tau)).trans hsqrt_M3
    linarith
  have hdrop_eq := sharpnessDropInf_eq_sq_sub_sq htau0
  have hu0_sq : (unstableInitU η ε) ^ 2 = (2 + ε) / η := unstableInitU_sq hη (by linarith)
  have hdrop_upper : sharpnessDropInf η 0 ε v₀ ≤ C₂ * Real.sqrt ε := by
    have hlow_nn : 0 ≤ Real.sqrt (2 / η) - C₁ * Real.sqrt ε :=
      le_trans (by positivity : 0 ≤ 1 / Real.sqrt η) (by linarith [hgap])
    have huInf_sq : (Real.sqrt (2 / η) - C₁ * Real.sqrt ε) ^ 2 ≤
        (uInf η 0 (unstableInitU η ε) v₀) ^ 2 :=
      mul_self_le_mul_self hlow_nn huInf_C1 |> fun h ↦ by simpa [sq] using h
    have hexp_sq : (Real.sqrt (2 / η) - C₁ * Real.sqrt ε) ^ 2 =
        2 / η - 2 * Real.sqrt (2 / η) * C₁ * Real.sqrt ε + C₁ ^ 2 * ε := by
      calc (Real.sqrt (2 / η) - C₁ * Real.sqrt ε) ^ 2
          = Real.sqrt (2 / η) ^ 2 - 2 * Real.sqrt (2 / η) * C₁ * Real.sqrt ε +
              C₁ ^ 2 * Real.sqrt ε ^ 2 := by ring
        _ = 2 / η - 2 * Real.sqrt (2 / η) * C₁ * Real.sqrt ε + C₁ ^ 2 * ε := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hε0.le]
    have hraw : sharpnessDropInf η 0 ε v₀ ≤
        ε / η + 2 * Real.sqrt (2 / η) * C₁ * Real.sqrt ε := by
      rw [hdrop_eq, hu0_sq]
      have h1 : (2 + ε) / η = 2 / η + ε / η := by ring
      have h2 : 0 ≤ C₁ ^ 2 * ε := by positivity
      linarith
    have heps_sqrt : ε ≤ Real.sqrt ε := by
      have hs1 : Real.sqrt ε ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε1.le
      calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε0.le).symm
        _ ≤ 1 * Real.sqrt ε := mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg ε)
        _ = Real.sqrt ε := one_mul _
    have h1_le : ε / η ≤ (1 / η_min) * Real.sqrt ε := by
      calc ε / η ≤ ε / η_min := div_le_div_of_nonneg_left hε0.le hη_min hη_mem.1
        _ = (1 / η_min) * ε := by ring
        _ ≤ (1 / η_min) * Real.sqrt ε := mul_le_mul_of_nonneg_left heps_sqrt (by positivity)
    have h2_le : Real.sqrt (2 / η) ≤ Real.sqrt (2 / η_min) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) hη_min hη_mem.1)
    have hC1_nn : 0 ≤ C₁ := Real.sqrt_nonneg M₃
    calc sharpnessDropInf η 0 ε v₀
        ≤ ε / η + 2 * Real.sqrt (2 / η) * C₁ * Real.sqrt ε := hraw
      _ ≤ (1 / η_min) * Real.sqrt ε + 2 * Real.sqrt (2 / η_min) * C₁ * Real.sqrt ε := by gcongr
      _ = C₂ * Real.sqrt ε := by dsimp only [C₂]; ring
  have hdrop_lower : 2 * ε / η < sharpnessDropInf η 0 ε v₀ := by
    have huInf_nn := uInf_nonneg_of_tauZero_eq_top htau0
    have huInf_le := uInf_le_uSeq hη.le le_rfl zero_lt_one (unstableInitU η ε) v₀
      (tauUNat η 0 ε v₀)
    have hsq_le : (uInf η 0 (unstableInitU η ε) v₀) ^ 2 ≤
        (uSeq η 0 (unstableInitU η ε) v₀ (tauUNat η 0 ε v₀)) ^ 2 := by nlinarith
    have hsq_lt := hsq_le.trans_lt (uSeq_tauUNat_sq_lt htau)
    rw [hdrop_eq, hu0_sq, show 2 * ε / η = (2 + ε) / η - (2 - ε) / η by ring]
    linarith
  have hCv : coeffCvENN η 0 ε v₀ ≠ ⊤ ∧ (coeffCvENN η 0 ε v₀).toReal ≤ C₃ := by
    have hval : 2 * gdEnergy η ε v₀ (tauUNat η 0 ε v₀) / (ε * (2 - ε)) ≤ C₃ := by
      rw [div_le_iff₀ (mul_pos hε0 (by linarith))]
      have h1 : gdEnergy η ε v₀ (tauUNat η 0 ε v₀) ≤ M₂ * ε := hP_tau.trans hB_le
      have h2 : M₂ * ε ≤ M₂ * (ε * (2 - ε)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hε0.le (by linarith)) hM₂.le
      dsimp only [C₃]; linarith
    have hle := (gd_coeffCvENN_le hη hε0 hε1 htau hP_tau hpost).trans
      (ENNReal.ofReal_le_ofReal hval)
    refine ⟨(lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne, ?_⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact ⟨huInf_C1, hdrop_upper, hdrop_lower, hCv⟩

/-- `Asymptotics.IsBigO` bound `√(2 / η) - u_∞(ε) = O(√ε)` on `𝓝[>] 0` for gradient descent
(`β = 0`) with fixed `η > 0`, `K > 0`, and parameterized initialization `v₀` eventually satisfying
`0 < v₀(ε)^2 ≤ K ε` on `𝓝[>] 0`. -/
theorem isBigO_sqrt_sub_uInf_gd {η K : ℝ} (hη : 0 < η) (hK : 0 < K)
    {v₀ : ℝ → ℝ}
    (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (v₀ ε) ^ 2 ∧ (v₀ ε) ^ 2 ≤ K * ε) :
    (fun ε ↦ Real.sqrt (2 / η) - uInf η 0 (unstableInitU η ε) (v₀ ε)) =O[𝓝[>] (0 : ℝ)]
      Real.sqrt := by
  obtain ⟨ε₀, ⟨hε₀_pos, _⟩, C₁, _, _, _, _, _, hbound⟩ :=
    gd_asymptotic_sharpness_bounds hη le_rfl hK
  refine Asymptotics.IsBigO.of_bound C₁ ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos, hv₀] with ε hε_mem ⟨hv0_pos, hv0_le⟩
  obtain ⟨huInf_ge, _, hdrop_gt, _⟩ := hbound ⟨le_rfl, le_rfl⟩ hε_mem hv0_pos hv0_le
  have hε0 : 0 < ε := hε_mem.1
  have huInf_lt : uInf η 0 (unstableInitU η ε) (v₀ ε) < Real.sqrt (2 / η) := by
    by_contra hge
    have hle := not_lt.mp hge
    have hsq : 2 / η ≤ (uInf η 0 (unstableInitU η ε) (v₀ ε)) ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
    have hdrop_le : sharpnessDropInf η 0 ε (v₀ ε) ≤ ε / η := by
      rw [sharpnessDropInf_def, reluMinSharpness_of_nonneg (unstableInitU_nonneg η ε),
        reluMinSharpness_of_nonneg (le_trans (Real.sqrt_nonneg _) hle),
        unstableInitU_sq hη (by linarith)]
      have : (2 + ε) / η - 2 / η = ε / η := by ring
      linarith
    linarith [div_lt_div_of_pos_right (by linarith : ε < 2 * ε) hη]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Real.sqrt_nonneg ε)]
  linarith

/-- `Asymptotics.IsBigO` bound `ΔS_∞(ε) = O(√ε)` on `𝓝[>] 0` for gradient descent (`β = 0`) with
fixed `η > 0`, `K > 0`, and parameterized initialization `v₀` eventually satisfying
`0 < v₀(ε)^2 ≤ K ε` on `𝓝[>] 0`. -/
theorem isBigO_sharpnessDropInf_gd {η K : ℝ} (hη : 0 < η) (hK : 0 < K)
    {v₀ : ℝ → ℝ}
    (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (v₀ ε) ^ 2 ∧ (v₀ ε) ^ 2 ≤ K * ε) :
    (fun ε ↦ sharpnessDropInf η 0 ε (v₀ ε)) =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  obtain ⟨ε₀, ⟨hε₀_pos, _⟩, _, _, C₂, _, _, _, hbound⟩ :=
    gd_asymptotic_sharpness_bounds hη le_rfl hK
  refine Asymptotics.IsBigO.of_bound C₂ ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos, hv₀] with ε hε_mem ⟨hv0_pos, hv0_le⟩
  obtain ⟨_, hdrop_le, hdrop_gt, _⟩ := hbound ⟨le_rfl, le_rfl⟩ hε_mem hv0_pos hv0_le
  have hε0 : 0 < ε := hε_mem.1
  have hpos : 0 < sharpnessDropInf η 0 ε (v₀ ε) :=
    lt_trans (by positivity : 0 < 2 * ε / η) hdrop_gt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_nonneg (Real.sqrt_nonneg ε)]
  exact hdrop_le

private noncomputable def witnessEps : ℝ := (1 / 100 : ℝ) ^ 150
private noncomputable def witnessV0 : ℝ := (1 / 2 : ℝ) * (1 / 100 : ℝ) ^ 75

/-- Concrete non-degenerate trajectory witness
`(η, ε, v₀) = (1, (1 / 100)^150, (1 / 2)(1 / 100)^75)` satisfying `0 < v₀^2 < ε < 1` together with
both quantitative hypotheses of `gd_nonasymptotic_lower_bound`, verifying genuine non-vacuity on an
actual ReLU gradient descent trajectory. -/
theorem gd_nonasymptotic_witness :
    let η : ℝ := 1
    let ε : ℝ := (1 / 100 : ℝ) ^ 150
    let v₀ : ℝ := (1 / 2 : ℝ) * (1 / 100 : ℝ) ^ 75
    (0 < v₀ ^ 2 ∧ v₀ ^ 2 < ε ∧ ε < 1) ∧
    (ε + (1 / 2 : ℝ) * η * v₀ ^ 2) *
      Real.exp (2 * (2 + ε) * Real.sqrt (2 * ε / (2 - ε))) < 1 / 2 ∧
    Real.sqrt (gdPreCrossingEnergyBound η ε v₀ *
      Real.exp (4 * η * gdPreCrossingEnergyBound η ε v₀ / ε)) ≤
      Real.sqrt (2 / η) - 1 / Real.sqrt η ∧
    tauZero η 0 (unstableInitU η ε) v₀ = ⊤ ∧
    tauU η 0 ε v₀ < ⊤ ∧
    1 ≤ uInf η 0 (unstableInitU η ε) v₀ := by
  change (0 < witnessV0 ^ 2 ∧ witnessV0 ^ 2 < witnessEps ∧ witnessEps < 1) ∧
    (witnessEps + (1 / 2 : ℝ) * 1 * witnessV0 ^ 2) *
      Real.exp (2 * (2 + witnessEps) * Real.sqrt (2 * witnessEps / (2 - witnessEps))) < 1 / 2 ∧
    Real.sqrt (gdPreCrossingEnergyBound 1 witnessEps witnessV0 *
      Real.exp (4 * 1 * gdPreCrossingEnergyBound 1 witnessEps witnessV0 / witnessEps)) ≤
      Real.sqrt (2 / 1) - 1 / Real.sqrt 1 ∧
    tauZero 1 0 (unstableInitU 1 witnessEps) witnessV0 = ⊤ ∧
    tauU 1 0 witnessEps witnessV0 < ⊤ ∧
    1 ≤ uInf 1 0 (unstableInitU 1 witnessEps) witnessV0
  have hε0 : 0 < witnessEps := by unfold witnessEps; positivity
  have hv0_sq : witnessV0 ^ 2 = (1 / 4 : ℝ) * witnessEps := by
    unfold witnessV0 witnessEps; rw [mul_pow, ← pow_mul]; norm_num
  have hv0_pos : 0 < witnessV0 ^ 2 := by rw [hv0_sq]; positivity
  have hε_le : witnessEps ≤ 1 / 10000 := by
    have hsplit : witnessEps = (1 / 100 : ℝ) ^ 2 * (1 / 100 : ℝ) ^ 148 := by
      unfold witnessEps; rw [← pow_add]
    have hpow : (1 / 100 : ℝ) ^ 148 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [show (1 / 100 : ℝ) ^ 2 = 1 / 10000 by norm_num]
  have hε1 : witnessEps < 1 := lt_of_le_of_lt hε_le (by norm_num)
  have hexp_8 : Real.exp (1 / 8) ≤ 8 / 7 := by
    have h1 := Real.add_one_le_exp (-1 / 8 : ℝ)
    have hprod : Real.exp (1 / 8 : ℝ) * Real.exp (-1 / 8 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 8 : ℝ)]
  have hexp1 : Real.exp 1 ≤ 3 := by
    rw [show (1 : ℝ) = (8 : ℕ) * (1 / 8 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) hexp_8 8).trans (by norm_num)
  have hexp_9_2 : Real.exp (9 / 2) ≤ 124 := by
    have h9 : Real.exp (1 / 8) ^ 9 ≤ 10 / 3 :=
      (pow_le_pow_left₀ (Real.exp_nonneg _) hexp_8 9).trans (by norm_num)
    rw [show (9 / 2 : ℝ) = (36 : ℕ) * (1 / 8 : ℝ) by norm_num, Real.exp_nat_mul,
      show Real.exp (1 / 8) ^ 36 = (Real.exp (1 / 8) ^ 9) ^ 4 by rw [← pow_mul]]
    exact (pow_le_pow_left₀ (by positivity) h9 4).trans (by norm_num)
  have h2m : 0 < 2 - witnessEps := by linarith
  have hs1 : Real.sqrt ((2 + witnessEps) / (2 - witnessEps)) ≤ 101 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 101 / 100)]
    apply Real.sqrt_le_sqrt; rw [div_le_iff₀ h2m]; linarith
  have hs2 : Real.sqrt (2 * witnessEps / (2 - witnessEps)) ≤ 1 / 50 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 50)]
    apply Real.sqrt_le_sqrt; rw [div_le_iff₀ h2m]; linarith
  have hexp_sum : 2 * (2 + witnessEps) * Real.sqrt ((2 + witnessEps) / (2 - witnessEps)) +
      2 * (2 + witnessEps) * Real.sqrt (2 * witnessEps / (2 - witnessEps)) ≤ 9 / 2 := by
    have hfac : 2 * (2 + witnessEps) ≤ 20001 / 5000 := by linarith
    have h1 := mul_le_mul hfac hs1 (Real.sqrt_nonneg _) (by norm_num)
    have h2 := mul_le_mul hfac hs2 (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hpre : (witnessEps + (1 / 2 : ℝ) * 1 * witnessV0 ^ 2) *
      Real.exp (2 * (2 + witnessEps) * Real.sqrt (2 * witnessEps / (2 - witnessEps))) < 1 / 2 := by
    have hnn : 0 ≤ 2 * (2 + witnessEps) * Real.sqrt ((2 + witnessEps) / (2 - witnessEps)) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hsub : 2 * (2 + witnessEps) * Real.sqrt (2 * witnessEps / (2 - witnessEps)) ≤ 9 / 2 := by
      linarith
    have hcoef : witnessEps + (1 / 2 : ℝ) * 1 * witnessV0 ^ 2 ≤ (9 / 8 : ℝ) * (1 / 10000) := by
      rw [hv0_sq]; linarith
    have hprod := mul_le_mul hcoef ((Real.exp_le_exp.mpr hsub).trans hexp_9_2)
      (Real.exp_nonneg _) (by norm_num)
    linarith
  have hB_le : gdPreCrossingEnergyBound 1 witnessEps witnessV0 ≤ 140 * witnessEps := by
    rw [gdPreCrossingEnergyBound_def]
    have hcoef : witnessEps / 1 + (1 / 2 : ℝ) * witnessV0 ^ 2 ≤ (9 / 8 : ℝ) * witnessEps := by
      rw [hv0_sq]; linarith
    have hprod := mul_le_mul hcoef ((Real.exp_le_exp.mpr hexp_sum).trans hexp_9_2)
      (Real.exp_nonneg _) (by positivity)
    linarith
  have hpost : Real.sqrt (gdPreCrossingEnergyBound 1 witnessEps witnessV0 *
      Real.exp (4 * 1 * gdPreCrossingEnergyBound 1 witnessEps witnessV0 / witnessEps)) ≤
      Real.sqrt (2 / 1) - 1 / Real.sqrt 1 := by
    have harg : 4 * 1 * gdPreCrossingEnergyBound 1 witnessEps witnessV0 / witnessEps ≤ 560 :=
      (div_le_iff₀ hε0).mpr (by linarith)
    have hexp560 : Real.exp 560 ≤ (100 : ℝ) ^ 140 := by
      rw [show (560 : ℝ) = (560 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul,
        show Real.exp 1 ^ 560 = (Real.exp 1 ^ 4) ^ 140 by rw [← pow_mul]]
      have h4 : Real.exp 1 ^ 4 ≤ 100 :=
        (pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1 4).trans (by norm_num)
      exact pow_le_pow_left₀ (by positivity) h4 140
    have hprod_eps : witnessEps * (100 : ℝ) ^ 140 = (1 / 100 : ℝ) ^ 10 := by
      have hsplit : witnessEps = (1 / 100 : ℝ) ^ 10 * (1 / 100 : ℝ) ^ 140 := by
        unfold witnessEps; rw [← pow_add]
      rw [hsplit, mul_assoc, ← mul_pow]; norm_num
    have h10 : (1 / 100 : ℝ) ^ 10 ≤ 1 / 10000 := by
      rw [show (10 : ℕ) = 2 + 8 by rfl, pow_add]
      have h8 : (1 / 100 : ℝ) ^ 8 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [show (1 / 100 : ℝ) ^ 2 = 1 / 10000 by norm_num]
    have hBexp : gdPreCrossingEnergyBound 1 witnessEps witnessV0 *
        Real.exp (4 * 1 * gdPreCrossingEnergyBound 1 witnessEps witnessV0 / witnessEps) ≤
        1 / 25 := by
      have hm := mul_le_mul hB_le ((Real.exp_le_exp.mpr harg).trans hexp560)
        (Real.exp_nonneg _) (by positivity)
      have heq : (140 * witnessEps) * (100 : ℝ) ^ 140 = 140 * (1 / 100 : ℝ) ^ 10 := by
        rw [mul_assoc, hprod_eps]
      linarith
    have hsqrt_le : Real.sqrt (gdPreCrossingEnergyBound 1 witnessEps witnessV0 *
        Real.exp (4 * 1 * gdPreCrossingEnergyBound 1 witnessEps witnessV0 / witnessEps)) ≤
        1 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 5)]
      exact Real.sqrt_le_sqrt (hBexp.trans (by norm_num))
    have hrhs : (1 / 5 : ℝ) ≤ Real.sqrt (2 / 1) - 1 / Real.sqrt 1 := by
      rw [div_one, Real.sqrt_one, div_one]
      have : (6 / 5 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 / 5)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    exact hsqrt_le.trans hrhs
  obtain ⟨⟨htau0, htau⟩, _, htail, _⟩ :=
    gd_nonasymptotic_lower_bound zero_lt_one hε0 hε1 hv0_pos hpre hpost
  have huInf_one : 1 ≤ uInf 1 0 (unstableInitU 1 witnessEps) witnessV0 := by
    rw [uInf_def]
    refine le_csInf ⟨uGD 1 witnessEps witnessV0 0, 0, rfl⟩ ?_
    rintro _ ⟨t, rfl⟩
    by_cases ht : tauUNat 1 0 witnessEps witnessV0 ≤ t
    · simpa using (htail t ht).1
    · have h1 : 1 ≤ uGD 1 witnessEps witnessV0 (tauUNat 1 0 witnessEps witnessV0) := by
        simpa using (htail (tauUNat 1 0 witnessEps witnessV0) le_rfl).1
      exact h1.trans (uSeq_antitone zero_le_one le_rfl _ _ (Nat.le_of_not_ge ht))
  exact ⟨⟨hv0_pos, by rw [hv0_sq]; linarith, hε1⟩, hpre, hpost, htau0, htau, huInf_one⟩

end Papers.arxiv_2311_15051
