module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08431.LandscapeModel1D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Perturbation Comparison on `Lambda (linK) (2 / 15)` for the 1D Counterexample

Establishes scalar product/series/trigonometric comparison estimates and proves
`costFun_sub_K_K0_ge`, bounding the loss incurred by replacing `k₁` with `3 / 10` inside
`Lambda (linK leA leB leC leQ leR) (2 / 15)` for the Theorem 4.7(b) counterexample.

## Main declarations

* `Papers.arxiv_2303_08431.abs_mul_sub_mul_bd`, `abs_tsum_le_of_bound`,
  `abs_phi0_sq_sub_le`, `abs_sin_div_le`, `abs_one_sub_cos_mul_cos_le`,
  `abs_uTraj_le_of_sc`, `abs_c_cl_le_seventeen`, `sTraj_abs_le_geom`: elementary perturbation and
  geometric trajectory bounds.
* `Papers.arxiv_2303_08431.costFun_sub_K_K0_ge`: lower bound
  `-(1 / 10) * leAlpha^2 * D₀^2 ≤ costFun K - costFun K₀` on `Lambda (linK) (2 / 15)`.

## Source correspondence

* `arxiv.tex`, Section 4.2 (`\label{thm: landscape}`, lines
  489--502), `arXiv:2303.08431v1`.

## Formalization Notes

* Supports the Theorem 4.7(b) counterexample in `LandscapeErrata.lean`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2303_08431

/-! ### 1. Perturbation Helpers and `Lambda (linK) (2 / 15)` Cost Comparison -/

/-- Product perturbation bound `|a b - a' b'| ≤ da Bb + Ba db`. -/
theorem abs_mul_sub_mul_bd {a b a' b' da Ba db Bb : ℝ}
    (hda : |a - a'| ≤ da) (hBa : |a| ≤ Ba) (hdb : |b - b'| ≤ db) (hBb : |b'| ≤ Bb) :
    |a * b - a' * b'| ≤ da * Bb + Ba * db := by
  rw [show a * b - a' * b' = (a - a') * b' + a * (b - b') by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hda hBb (abs_nonneg _) ((abs_nonneg _).trans hda))
    (mul_le_mul hBa hdb (abs_nonneg _) ((abs_nonneg _).trans hBa))

/-- Triangle inequality for summable real series bounded termwise by a summable majorant. -/
theorem abs_tsum_le_of_bound {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hbd : ∀ t, |f t| ≤ g t) : |∑' t : ℕ, f t| ≤ ∑' t : ℕ, g t := by
  rw [abs_le]
  refine ⟨?_, hf.tsum_le_tsum (fun t ↦ (abs_le.mp (hbd t)).2) hg⟩
  rw [neg_le, ← tsum_neg]
  exact hf.neg.tsum_le_tsum (fun t ↦ neg_le.mpr (abs_le.mp (hbd t)).1) hg

private lemma abs_phi0_sub_phi0_le {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |phi0 x - phi0 y| ≤ r * |x - y| := by
  let u := (x + y) / 2
  let v := (x - y) / 2
  have hx_eq : x = u + v := by dsimp [u, v]; ring
  have hy_eq : y = u - v := by dsimp [u, v]; ring
  have hcos : phi0 x - phi0 y = 2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2) := by
    rw [phi0_def, phi0_def]
    nth_rw 1 [hx_eq, hy_eq]
    rw [Real.cos_add, Real.cos_sub]
    dsimp [u, v]; ring
  have hs1 : |Real.sin ((x + y) / 2)| ≤ r := Real.abs_sin_le_abs.trans
    (by rw [abs_div, abs_two]; linarith [abs_add_le x y])
  have hs2 : |Real.sin ((x - y) / 2)| ≤ |x - y| / 2 :=
    Real.abs_sin_le_abs.trans_eq (by rw [abs_div, abs_two])
  rw [hcos, abs_mul, abs_mul, abs_two]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs1 zero_le_two) hs2 (abs_nonneg _)
    (mul_nonneg zero_le_two ((abs_nonneg x).trans hx))).trans_eq (by ring)

/-- Lipschitz bound `|phi0 x ^ 2 - phi0 y ^ 2| ≤ r * |x - y|` on `|x|, |y| ≤ r ≤ 1`. -/
theorem abs_phi0_sq_sub_le {x y r : ℝ} (hr : r ≤ 1) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |phi0 x ^ 2 - phi0 y ^ 2| ≤ r * |x - y| := by
  rw [show phi0 x ^ 2 - phi0 y ^ 2 = (phi0 x + phi0 y) * (phi0 x - phi0 y) by ring, abs_mul]
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hx.trans hr)
  have hy2 : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hy.trans hr)
  have hs1 : |phi0 x + phi0 y| ≤ 1 := by
    rw [abs_of_nonneg (add_nonneg (phi0_nonneg _) (phi0_nonneg _))]
    linarith only [phi0_le_sq_div_two x, phi0_le_sq_div_two y, hx2, hy2]
  exact (mul_le_mul hs1 (abs_phi0_sub_phi0_le hx hy) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

private lemma one_sub_cos_mul_cos_eq_phi0 (u v : ℝ) :
    1 - Real.cos u * Real.cos v = (phi0 (u + v) + phi0 (-u + v)) / 2 := by
  rw [phi0_def, phi0_def, Real.cos_add, show -u + v = v - u by ring, Real.cos_sub]; ring

/-- Bound `|sin(a x) / a| ≤ |x|` for `a > 0`. -/
theorem abs_sin_div_le {a : ℝ} (ha : 0 < a) (x : ℝ) : |Real.sin (a * x) / a| ≤ |x| := by
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
  exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos ha, mul_comm])

private lemma abs_sin_div_sub_le {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    |Real.sin (a * x) / a - Real.sin (a * y) / a| ≤ |x - y| := by
  rw [← sub_div, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  exact (Real.abs_sin_sub_sin_le _ _).trans_eq
    (by rw [← mul_sub, abs_mul, abs_of_pos ha, mul_comm])

/-- Bound `|1 - cos u_t * cos (a s_t)| ≤ ρ^2 / 2` from `|z^{±}_t| ≤ ρ`. -/
theorem abs_one_sub_cos_mul_cos_le {a_cl c_cl a ρ : ℝ} {t : ℕ}
    (hzP : |scTraj a_cl c_cl a 1 t| ≤ ρ) (hzN : |scTraj a_cl c_cl a (-1) t| ≤ ρ) :
    |1 - Real.cos (uTraj a_cl c_cl a t) * Real.cos (a * sTraj a_cl c_cl a t)| ≤ ρ ^ 2 / 2 := by
  have hsc := scTraj_pos_neg_eq_usTraj a_cl c_cl a t
  rw [one_sub_cos_mul_cos_eq_phi0, ← hsc.1, ← hsc.2, abs_div, abs_two]
  have h : ∀ z, |z| ≤ ρ → |phi0 z| ≤ ρ ^ 2 / 2 := fun z hz ↦ (abs_phi0_le_sq_div_two _).trans
    (by rw [← sq_abs]; linarith [pow_le_pow_left₀ (abs_nonneg _) hz 2])
  linarith [abs_add_le (phi0 (scTraj a_cl c_cl a 1 t)) (phi0 (scTraj a_cl c_cl a (-1) t)),
    h _ hzP, h _ hzN]

/-- Bound `|uTraj a_cl c_cl a t| ≤ ρ` from `|z^{±}_t| ≤ ρ`. -/
theorem abs_uTraj_le_of_sc {a_cl c_cl a ρ : ℝ} {t : ℕ}
    (hzP : |scTraj a_cl c_cl a 1 t| ≤ ρ) (hzN : |scTraj a_cl c_cl a (-1) t| ≤ ρ) :
    |uTraj a_cl c_cl a t| ≤ ρ := by
  have hsc := scTraj_pos_neg_eq_usTraj a_cl c_cl a t
  rw [show uTraj a_cl c_cl a t = (scTraj a_cl c_cl a 1 t - scTraj a_cl c_cl a (-1) t) / 2 by
    rw [hsc.1, hsc.2]; ring, abs_div, abs_two]
  linarith [abs_sub (scTraj a_cl c_cl a 1 t) (scTraj a_cl c_cl a (-1) t)]

private lemma abs_a_cl_le_two_thirds {k₁ : ℝ} (hk₁ : |k₁ - 3 / 10| ≤ 2 / 15) :
    |3 / 4 - k₁ / 2| ≤ 2 / 3 := by
  rw [show 3 / 4 - k₁ / 2 = 3 / 5 - (k₁ - 3 / 10) / 2 by ring]
  exact (abs_sub _ _).trans (by rw [abs_of_pos (by norm_num), abs_div, abs_two]; linarith)

/-- Closed-loop nonlinear gain bound `|20 - k₂ / 2| ≤ 17` whenever `|k₂ - 8| ≤ 2`. -/
theorem abs_c_cl_le_seventeen {k₂ : ℝ} (hk₂ : |k₂ - 8| ≤ 2) : |20 - k₂ / 2| ≤ 17 := by
  rw [show 20 - k₂ / 2 = 16 - (k₂ - 8) / 2 by ring]
  exact (abs_sub _ _).trans (by rw [abs_of_pos (by norm_num), abs_div, abs_two]; linarith)

/-- Geometric bound `|sTraj a_cl c_cl leAlpha t| ≤ M * (ρs^t - (ρz^2)^t)`. -/
theorem sTraj_abs_le_geom {a_cl c_cl ρs ρz M : ℝ} (ha_cl : |a_cl| ≤ ρs)
    (hc_cl : |c_cl| ≤ 17) (hzP : ∀ t, |scTraj a_cl c_cl leAlpha 1 t| ≤ ρz ^ t)
    (hzN : ∀ t, |scTraj a_cl c_cl leAlpha (-1) t| ≤ ρz ^ t)
    (hM : 17 / 2 ≤ M * (ρs - ρz ^ 2)) (t : ℕ) :
    |sTraj a_cl c_cl leAlpha t| ≤ M * (ρs ^ t - (ρz ^ 2) ^ t) := by
  have hρs0 : 0 ≤ ρs := (abs_nonneg _).trans ha_cl
  induction t with
  | zero => simp [sTraj_zero]
  | succ t ih =>
    have hcos := (abs_one_sub_cos_mul_cos_le (hzP t) (hzN t)).trans_eq (by rw [pow_right_comm])
    rw [sTraj_succ]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, pow_succ' ρs, pow_succ' (ρz ^ 2)]
    have h1 := mul_le_mul ha_cl ih (abs_nonneg _) hρs0
    have h2 := mul_le_mul hc_cl hcos (abs_nonneg _) (by norm_num)
    nlinarith [pow_nonneg (sq_nonneg ρz) t]

private lemma sTraj_abs_le {a_cl c_cl : ℝ} (ha_cl : |a_cl| ≤ 2 / 3) (hc_cl : |c_cl| ≤ 17)
    (t : ℕ) : |sTraj a_cl c_cl leAlpha t| ≤ 50 * ((2 / 3 : ℝ) ^ t - (49 / 100 : ℝ) ^ t) := by
  simpa [show ((7 / 10 : ℝ) ^ 2) = 49 / 100 by norm_num] using
    sTraj_abs_le_geom (ρs := 2 / 3) (ρz := 7 / 10) (M := 50) ha_cl hc_cl
      (scTraj_abs_le ha_cl hc_cl (by norm_num)) (scTraj_abs_le ha_cl hc_cl (by norm_num))
      (by norm_num) t

private lemma scTraj_diff_le {k₁ k₂ : ℝ} (hk₁ : |k₁ - 3 / 10| ≤ 2 / 15)
    (hc_cl : |20 - k₂ / 2| ≤ 17) {z₀ : ℝ} (hz₀ : |z₀| ≤ 1) (t : ℕ) :
    |scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha z₀ t -
      scTraj (3 / 5) (20 - k₂ / 2) leAlpha z₀ t| ≤ 10 * |k₁ - 3 / 10| * (3 / 4 : ℝ) ^ t := by
  let a_cl := 3 / 4 - k₁ / 2; let c_cl := 20 - k₂ / 2; have ha_cl := abs_a_cl_le_two_thirds hk₁
  have had : |a_cl - 3 / 5| = |k₁ - 3 / 10| / 2 := by
    rw [show a_cl - 3 / 5 = -((k₁ - 3 / 10) / 2) by dsimp [a_cl]; ring, abs_neg, abs_div, abs_two]
  have hz' := scTraj_abs_le_five_eighths (c_cl := c_cl) (z₀ := z₀) hc_cl hz₀
  have hca : |c_cl| * leAlpha ≤ 17 / 1000 := by
    rw [leAlpha_eq]; exact (mul_le_mul_of_nonneg_right hc_cl (by norm_num)).trans (by norm_num)
  induction t with
  | zero => simp [scTraj_zero]
  | succ t ih =>
    set z := scTraj a_cl c_cl leAlpha z₀ t; set z' := scTraj (3 / 5) c_cl leAlpha z₀ t
    have hphi : |phi0 z - phi0 z'| ≤ |z - z'| := by
      rw [phi0_def, phi0_def, show 1 - Real.cos z - (1 - Real.cos z') =
        -(Real.cos z - Real.cos z') by ring, abs_neg]
      exact Real.abs_cos_sub_cos_le z z'
    have h1 := (abs_mul a_cl (z - z')).trans_le (mul_le_mul ha_cl ih (abs_nonneg _) (by norm_num))
    have h2 := (abs_mul (a_cl - 3 / 5) z').trans_le <| (mul_le_mul_of_nonneg_left
      ((hz' t).trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (5 / 8 : ℝ) ≤ 3 / 4) t))
      (abs_nonneg (a_cl - 3 / 5))).trans_eq (by rw [had])
    have h3 : |c_cl * leAlpha * (phi0 z - phi0 z')| ≤
        17 / 1000 * (10 * |k₁ - 3 / 10| * (3 / 4 : ℝ) ^ t) := by
      rw [abs_mul, abs_mul, abs_of_pos leAlpha_pos]
      exact mul_le_mul hca (hphi.trans ih) (abs_nonneg _) (by norm_num)
    rw [scTraj_succ, scTraj_succ, show a_cl * z + c_cl * leAlpha * phi0 z -
        (3 / 5 * z' + c_cl * leAlpha * phi0 z') =
      a_cl * (z - z') + (a_cl - 3 / 5) * z' + c_cl * leAlpha * (phi0 z - phi0 z') by ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [pow_succ']; linarith only [h1, h2, h3,
      mul_nonneg (abs_nonneg (k₁ - 3 / 10)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) t)]

private lemma cos_prod_diff_le {k₁ k₂ : ℝ} (hk₁ : |k₁ - 3 / 10| ≤ 2 / 15)
    (hc_cl : |20 - k₂ / 2| ≤ 17) (t : ℕ) :
    |(1 - Real.cos (uTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha t) *
        Real.cos (leAlpha * sTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha t)) -
      (1 - Real.cos (uTraj (3 / 5) (20 - k₂ / 2) leAlpha t) *
        Real.cos (leAlpha * sTraj (3 / 5) (20 - k₂ / 2) leAlpha t))| ≤
      10 * |k₁ - 3 / 10| * (21 / 40 : ℝ) ^ t := by
  let a_cl := 3 / 4 - k₁ / 2; let c_cl := 20 - k₂ / 2; have ha_cl := abs_a_cl_le_two_thirds hk₁
  have hsc := scTraj_pos_neg_eq_usTraj a_cl c_cl leAlpha t
  have hsc' := scTraj_pos_neg_eq_usTraj (3 / 5) c_cl leAlpha t
  have h7t : (0 : ℝ) ≤ (7 / 10 : ℝ) ^ t := by positivity
  have h7t34 : (7 / 10 : ℝ) ^ t * (3 / 4 : ℝ) ^ t = (21 / 40 : ℝ) ^ t := by
    rw [← mul_pow]; norm_num
  have hbd : ∀ z₀, |z₀| ≤ 1 → |phi0 (scTraj a_cl c_cl leAlpha z₀ t) -
      phi0 (scTraj (3 / 5) c_cl leAlpha z₀ t)| ≤ 10 * |k₁ - 3 / 10| * (21 / 40 : ℝ) ^ t :=
    fun z₀ hz₀ ↦ ((abs_phi0_sub_phi0_le (scTraj_abs_le ha_cl hc_cl hz₀ t)
      (scTraj_abs_le (by norm_num) hc_cl hz₀ t)).trans
      (mul_le_mul_of_nonneg_left (scTraj_diff_le hk₁ hc_cl hz₀ t) h7t)).trans_eq
      (by rw [← mul_assoc, mul_comm ((7 / 10 : ℝ) ^ t), mul_assoc, h7t34])
  have h1 := hbd 1 (by norm_num); have h2 := hbd (-1) (by norm_num)
  dsimp only [a_cl, c_cl] at h1 h2 hsc hsc' ⊢
  rw [one_sub_cos_mul_cos_eq_phi0, one_sub_cos_mul_cos_eq_phi0, ← hsc.1, ← hsc.2,
    ← hsc'.1, ← hsc'.2, show ∀ a b c d : ℝ, (a + b) / 2 - (c + d) / 2 = ((a - c) + (b - d)) / 2
      by intros; ring, abs_div, abs_two]
  linarith [abs_add_le (phi0 (scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha 1 t) -
      phi0 (scTraj (3 / 5) (20 - k₂ / 2) leAlpha 1 t))
    (phi0 (scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha (-1) t) -
      phi0 (scTraj (3 / 5) (20 - k₂ / 2) leAlpha (-1) t))]

private lemma sTraj_diff_le {k₁ k₂ : ℝ} (hk₁ : |k₁ - 3 / 10| ≤ 2 / 15)
    (hc_cl : |20 - k₂ / 2| ≤ 17) (t : ℕ) :
    |sTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha t -
      sTraj (3 / 5) (20 - k₂ / 2) leAlpha t| ≤ 2400 * |k₁ - 3 / 10| * (3 / 4 : ℝ) ^ t := by
  let a_cl := 3 / 4 - k₁ / 2; let c_cl := 20 - k₂ / 2; have ha_cl := abs_a_cl_le_two_thirds hk₁
  have had : |a_cl - 3 / 5| = |k₁ - 3 / 10| / 2 := by
    rw [show a_cl - 3 / 5 = -((k₁ - 3 / 10) / 2) by dsimp [a_cl]; ring, abs_neg, abs_div, abs_two]
  have hs' := sTraj_abs_le (a_cl := 3 / 5) (c_cl := c_cl) (by norm_num) hc_cl
  induction t with
  | zero => simp [sTraj_zero]
  | succ t ih =>
    let s := sTraj a_cl c_cl leAlpha t; let s' := sTraj (3 / 5) c_cl leAlpha t
    let w := 1 - Real.cos (uTraj a_cl c_cl leAlpha t) * Real.cos (leAlpha * s)
    let w' := 1 - Real.cos (uTraj (3 / 5) c_cl leAlpha t) * Real.cos (leAlpha * s')
    have hw_bd := (cos_prod_diff_le hk₁ hc_cl t).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (21 / 40 : ℝ) ≤ 3 / 4) t) (by positivity))
    have hs'_bd : |s'| ≤ 50 * (3 / 4 : ℝ) ^ t := by
      have h23 := pow_le_pow_left₀ (by norm_num) (by norm_num : (2 / 3 : ℝ) ≤ 3 / 4) t
      linarith [hs' t, pow_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 100) t]
    have h1 := (abs_mul a_cl (s - s')).trans_le (mul_le_mul ha_cl ih (abs_nonneg _) (by norm_num))
    have h2 := (abs_mul (a_cl - 3 / 5) s').trans_le
      ((mul_le_mul_of_nonneg_left hs'_bd (abs_nonneg (a_cl - 3 / 5))).trans_eq (by rw [had]))
    have h3 := (abs_mul c_cl (w - w')).trans_le
      (mul_le_mul hc_cl hw_bd (abs_nonneg _) (by norm_num))
    rw [sTraj_succ, sTraj_succ, show (a_cl * s + c_cl * w) - (3 / 5 * s' + c_cl * w') =
      a_cl * (s - s') + (a_cl - 3 / 5) * s' + c_cl * (w - w') by ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [pow_succ']; linarith only [h1, h2, h3,
      mul_nonneg (abs_nonneg (k₁ - 3 / 10)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) t)]

private lemma scF_diff_bounds {k₁ k₂ : ℝ} (hk₁ : |k₁ - 3 / 10| ≤ 2 / 15)
    (hk₂ : |k₂ - 8| ≤ 2 / 15) :
    |scF₁₂ k₁ k₂ - scF₁₂ (3 / 10) k₂| ≤ 30 * |k₁ - 3 / 10| ∧ |scF₁₂ k₁ k₂| ≤ 16 ∧
      |scF₂₂ k₁ k₂ - scF₂₂ (3 / 10) k₂| ≤ 300 * |k₁ - 3 / 10| ∧ |scF₂₂ k₁ k₂| ≤ 361 := by
  let a_cl := 3 / 4 - k₁ / 2; let c_cl := 20 - k₂ / 2
  have ha_cl := abs_a_cl_le_two_thirds hk₁
  have hc_cl := abs_c_cl_le_seventeen (hk₂.trans (by norm_num))
  have hk₂_bd : |k₂| ≤ 9 := (show |k₂| = |8 + (k₂ - 8)| by ring_nf).symm ▸
    (abs_add_le _ _).trans (by rw [abs_of_nonneg (by norm_num)]; linarith)
  have hP1_bd : |scP₁ k₁ - 1| ≤ |k₁ - 3 / 10| := by
    have ha2 : a_cl ^ 2 ≤ 4 / 9 := by rw [← sq_abs]; nlinarith [abs_nonneg a_cl]
    have hden : 0 < 1 - a_cl ^ 2 := by linarith
    rw [scP₁_sub_one_eq hden.ne', abs_of_nonneg (div_nonneg (by positivity) hden.le),
      div_le_iff₀ hden]
    have hsq_le : (k₁ - 3 / 10) ^ 2 ≤ (2 / 15) * |k₁ - 3 / 10| := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hk₁ (abs_nonneg _)
    nlinarith [abs_nonneg (k₁ - 3 / 10)]
  have hF12_diff : |scF₁₂ k₁ k₂ - scF₁₂ (3 / 10) k₂| ≤ 30 * |k₁ - 3 / 10| := by
    rw [scF₁₂_three_tenths, scF₁₂_def,
      show k₁ * k₂ + scP₁ k₁ * (3 / 4 - k₁ / 2) * (20 - k₂ / 2) - 12 =
        (k₁ - 3 / 10) * k₂ + (scP₁ k₁ - 1) * a_cl * c_cl - (k₁ - 3 / 10) / 2 * c_cl by
          dsimp [a_cl, c_cl]; ring]
    have h1 := (abs_mul (k₁ - 3 / 10) k₂).trans_le
      ((mul_le_mul_of_nonneg_left hk₂_bd (abs_nonneg _)).trans_eq (mul_comm _ _))
    have h2 : |(scP₁ k₁ - 1) * a_cl * c_cl| ≤ 12 * |k₁ - 3 / 10| := by
      rw [abs_mul, abs_mul]
      linarith only [mul_le_mul (mul_le_mul hP1_bd ha_cl (abs_nonneg _) (abs_nonneg _)) hc_cl
        (abs_nonneg _) (by positivity), abs_nonneg (k₁ - 3 / 10)]
    have h3 : |(k₁ - 3 / 10) / 2 * c_cl| ≤ 17 / 2 * |k₁ - 3 / 10| := by
      rw [abs_mul, abs_div, abs_two]
      exact (mul_le_mul_of_nonneg_left hc_cl (by positivity)).trans_eq (by ring)
    exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by linarith only [h1, h2, h3, abs_nonneg (k₁ - 3 / 10)])
  have hF12_bd : |scF₁₂ k₁ k₂| ≤ 16 := by
    rw [show scF₁₂ k₁ k₂ = 12 + (scF₁₂ k₁ k₂ - scF₁₂ (3 / 10) k₂) by
      rw [scF₁₂_three_tenths]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by norm_num)]; linarith)
  have hF22_diff : |scF₂₂ k₁ k₂ - scF₂₂ (3 / 10) k₂| ≤ 300 * |k₁ - 3 / 10| := by
    rw [scF₂₂_def, scF₂₂_def, show k₂ ^ 2 + scP₁ k₁ * (20 - k₂ / 2) ^ 2 -
        (k₂ ^ 2 + scP₁ (3 / 10) * (20 - k₂ / 2) ^ 2) = (scP₁ k₁ - 1) * c_cl ^ 2 by
          rw [scP₁_three_tenths]; dsimp [c_cl]; ring, abs_mul, abs_of_nonneg (sq_nonneg c_cl),
      ← sq_abs c_cl]
    have hc2 := (pow_le_pow_left₀ (abs_nonneg _) hc_cl 2).trans (by norm_num : (17 : ℝ) ^ 2 ≤ 289)
    exact (mul_le_mul hP1_bd hc2 (sq_nonneg _) (abs_nonneg _)).trans
      (by linarith [abs_nonneg (k₁ - 3 / 10)])
  have hF22_bd : |scF₂₂ k₁ k₂| ≤ 361 := by
    have h22' : |scF₂₂ (3 / 10) k₂| ≤ 321 := by
      rw [scF₂₂_three_tenths, abs_of_nonneg (by positivity), ← sq_abs (k₂ - 8)]
      linarith [pow_le_pow_left₀ (abs_nonneg _) hk₂ 2]
    rw [show scF₂₂ k₁ k₂ = scF₂₂ (3 / 10) k₂ + (scF₂₂ k₁ k₂ - scF₂₂ (3 / 10) k₂) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  exact ⟨hF12_diff, hF12_bd, hF22_diff, hF22_bd⟩

private def resT1 (a_cl c_cl : ℝ) (t : ℕ) : ℝ :=
  uTraj a_cl c_cl leAlpha t * Real.sin (uTraj a_cl c_cl leAlpha t) *
    (Real.sin (leAlpha * sTraj a_cl c_cl leAlpha t) / leAlpha) +
    sTraj a_cl c_cl leAlpha t *
      (1 - Real.cos (uTraj a_cl c_cl leAlpha t) * Real.cos (leAlpha * sTraj a_cl c_cl leAlpha t))

private def resT2 (a_cl c_cl : ℝ) (t : ℕ) : ℝ :=
  phi0 (scTraj a_cl c_cl leAlpha 1 t) ^ 2 + phi0 (scTraj a_cl c_cl leAlpha (-1) t) ^ 2

private lemma phi0_sq_le_of_le {z r : ℝ} (hr : 0 ≤ r) (hz : |z| ≤ r) (hr1 : r ≤ 1) :
    phi0 z ^ 2 ≤ r ^ 2 / 4 := by
  have hz2 : z ^ 2 ≤ r ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hle : phi0 z ≤ r ^ 2 / 2 := (phi0_le_sq_div_two z).trans (by linarith)
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr, hr1]
  nlinarith [pow_le_pow_left₀ (phi0_nonneg _) hle 2]

private lemma resParts_diff_le {k₁ k₂ : ℝ} (hk₁ : |k₁ - 3 / 10| ≤ 2 / 15)
    (hc_cl : |20 - k₂ / 2| ≤ 17) (t : ℕ) :
    |resT1 (3 / 5) (20 - k₂ / 2) t| ≤ 75 * (49 / 100 : ℝ) ^ t ∧
      |resT1 (3 / 4 - k₁ / 2) (20 - k₂ / 2) t - resT1 (3 / 5) (20 - k₂ / 2) t| ≤
        5100 * |k₁ - 3 / 10| * (3 / 5 : ℝ) ^ t ∧
      |resT2 (3 / 5) (20 - k₂ / 2) t| ≤ (49 / 100 : ℝ) ^ t ∧
      |resT2 (3 / 4 - k₁ / 2) (20 - k₂ / 2) t - resT2 (3 / 5) (20 - k₂ / 2) t| ≤
        20 * |k₁ - 3 / 10| * (3 / 5 : ℝ) ^ t := by
  let a_cl := 3 / 4 - k₁ / 2; let c_cl := 20 - k₂ / 2; have ha_cl := abs_a_cl_le_two_thirds hk₁
  let u := uTraj a_cl c_cl leAlpha t; let s := sTraj a_cl c_cl leAlpha t
  let u' := uTraj (3 / 5) c_cl leAlpha t; let s' := sTraj (3 / 5) c_cl leAlpha t
  let zP := scTraj a_cl c_cl leAlpha 1 t; let zN := scTraj a_cl c_cl leAlpha (-1) t
  let zP' := scTraj (3 / 5) c_cl leAlpha 1 t; let zN' := scTraj (3 / 5) c_cl leAlpha (-1) t
  have hsc := scTraj_pos_neg_eq_usTraj a_cl c_cl leAlpha t
  have hsc' := scTraj_pos_neg_eq_usTraj (3 / 5) c_cl leAlpha t
  have hz : ∀ z₀, |z₀| ≤ 1 → |scTraj a_cl c_cl leAlpha z₀ t| ≤ (7 / 10 : ℝ) ^ t :=
    fun _ h ↦ scTraj_abs_le ha_cl hc_cl h t
  have hz' : ∀ z₀, |z₀| ≤ 1 → |scTraj (3 / 5) c_cl leAlpha z₀ t| ≤ (7 / 10 : ℝ) ^ t :=
    fun _ h ↦ scTraj_abs_le (by norm_num) hc_cl h t
  have hzP := hz 1 (by norm_num); have hzN := hz (-1) (by norm_num)
  have hzP' := hz' 1 (by norm_num); have hzN' := hz' (-1) (by norm_num)
  have hu_bd := abs_uTraj_le_of_sc hzP hzN; have hu'_bd := abs_uTraj_le_of_sc hzP' hzN'
  have hs_bd : |s| ≤ 50 * (2 / 3 : ℝ) ^ t := (sTraj_abs_le ha_cl hc_cl t).trans
    (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 100) t])
  have hs'_bd : |s'| ≤ 50 * (2 / 3 : ℝ) ^ t := (sTraj_abs_le (by norm_num) hc_cl t).trans
    (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 100) t])
  have hd : ∀ z₀, |z₀| ≤ 1 → |scTraj a_cl c_cl leAlpha z₀ t -
      scTraj (3 / 5) c_cl leAlpha z₀ t| ≤ 10 * |k₁ - 3 / 10| * (3 / 4 : ℝ) ^ t :=
    fun _ h ↦ scTraj_diff_le hk₁ hc_cl h t
  have hdu : |u - u'| ≤ 10 * |k₁ - 3 / 10| * (3 / 4 : ℝ) ^ t := by
    rw [show u - u' = ((zP - zP') - (zN - zN')) / 2 by
      dsimp [u, u', zP, zP', zN, zN']; rw [hsc.1, hsc.2, hsc'.1, hsc'.2]; ring, abs_div, abs_two]
    linarith [abs_sub (zP - zP') (zN - zN'), hd 1 (by norm_num), hd (-1) (by norm_num)]
  have hds := sTraj_diff_le hk₁ hc_cl t; have h7t : (0 : ℝ) ≤ (7 / 10 : ℝ) ^ t := by positivity
  have h7t1 : (7 / 10 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h49 : ((7 / 10 : ℝ) ^ t) ^ 2 = (49 / 100 : ℝ) ^ t :=
    (pow_right_comm _ t 2).trans (by norm_num)
  have h23 : (2 / 3 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h21 : (21 / 40 : ℝ) ^ t ≤ (3 / 5 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have h7t34 : (7 / 10 : ℝ) ^ t * (3 / 4 : ℝ) ^ t = (21 / 40 : ℝ) ^ t := by
    rw [← mul_pow]; norm_num
  have h147 : (49 / 100 : ℝ) ^ t * (3 / 4 : ℝ) ^ t ≤ (3 / 5 : ℝ) ^ t := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have h720 : (2 / 3 : ℝ) ^ t * (21 / 40 : ℝ) ^ t ≤ (3 / 5 : ℝ) ^ t := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
  let W := 1 - Real.cos u * Real.cos (leAlpha * s)
  let W' := 1 - Real.cos u' * Real.cos (leAlpha * s')
  have hW' : |W'| ≤ (49 / 100 : ℝ) ^ t / 2 :=
    (abs_one_sub_cos_mul_cos_le hzP' hzN').trans_eq (by rw [h49])
  have hs'50 : |s'| ≤ 50 := hs'_bd.trans (by nlinarith)
  have hus' : |u' * Real.sin u'| ≤ (49 / 100 : ℝ) ^ t := by
    rw [abs_mul]; exact (mul_le_mul hu'_bd (Real.abs_sin_le_abs.trans hu'_bd)
      (abs_nonneg _) h7t).trans_eq (by rw [← sq, h49])
  have hT1' : |resT1 (3 / 5) c_cl t| ≤ 75 * (49 / 100 : ℝ) ^ t := by
    have h1 := (abs_mul _ _).trans_le (mul_le_mul hus'
      ((abs_sin_div_le leAlpha_pos s').trans hs'50) (abs_nonneg _) (by positivity))
    have h2 := (abs_mul _ _).trans_le (mul_le_mul hs'50 hW' (abs_nonneg _) (by norm_num))
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  have hdusin : |u * Real.sin u - u' * Real.sin u'| ≤ 20 * |k₁ - 3 / 10| * (21 / 40 : ℝ) ^ t :=
    (abs_mul_sub_mul_bd hdu hu_bd ((Real.abs_sin_sub_sin_le u u').trans hdu)
      (Real.abs_sin_le_abs.trans hu'_bd)).trans_eq (by rw [← h7t34]; ring)
  have hus_bd : |u * Real.sin u| ≤ (49 / 100 : ℝ) ^ t := by
    rw [abs_mul]; exact (mul_le_mul hu_bd (Real.abs_sin_le_abs.trans hu_bd)
      (abs_nonneg _) h7t).trans_eq (by rw [← sq, h49])
  have hdT1 : |resT1 a_cl c_cl t - resT1 (3 / 5) c_cl t| ≤
      5100 * |k₁ - 3 / 10| * (3 / 5 : ℝ) ^ t := by
    have hpA := abs_mul_sub_mul_bd hdusin hus_bd ((abs_sin_div_sub_le leAlpha_pos s s').trans hds)
      ((abs_sin_div_le leAlpha_pos s').trans hs'50)
    have hpB := abs_mul_sub_mul_bd hds hs_bd (cos_prod_diff_le hk₁ hc_cl t) hW'
    rw [show resT1 a_cl c_cl t - resT1 (3 / 5) c_cl t =
      (u * Real.sin u * (Real.sin (leAlpha * s) / leAlpha) -
        u' * Real.sin u' * (Real.sin (leAlpha * s') / leAlpha)) + (s * W - s' * W') by
        dsimp [resT1, W, W', u, s, u', s']; ring]
    refine (abs_add_le _ _).trans ?_
    nlinarith only [hpA, hpB, h21, h147, h720, abs_nonneg (k₁ - 3 / 10)]
  have hT2' : |resT2 (3 / 5) c_cl t| ≤ (49 / 100 : ℝ) ^ t := by
    dsimp [resT2]; rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith only [phi0_sq_le_of_le h7t hzP' h7t1, phi0_sq_le_of_le h7t hzN' h7t1, h49,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 100) t]
  have hdT2 : |resT2 a_cl c_cl t - resT2 (3 / 5) c_cl t| ≤
      20 * |k₁ - 3 / 10| * (3 / 5 : ℝ) ^ t := by
    have hsqd : ∀ z₀, |z₀| ≤ 1 → |phi0 (scTraj a_cl c_cl leAlpha z₀ t) ^ 2 -
        phi0 (scTraj (3 / 5) c_cl leAlpha z₀ t) ^ 2| ≤ 10 * |k₁ - 3 / 10| * (21 / 40 : ℝ) ^ t :=
      fun z₀ hz₀ ↦ ((abs_phi0_sq_sub_le h7t1 (hz z₀ hz₀) (hz' z₀ hz₀)).trans
        (mul_le_mul_of_nonneg_left (hd z₀ hz₀) h7t)).trans_eq
        (by rw [← mul_assoc, mul_comm ((7 / 10 : ℝ) ^ t), mul_assoc, h7t34])
    dsimp [resT2]; rw [show (phi0 zP ^ 2 + phi0 zN ^ 2) - (phi0 zP' ^ 2 + phi0 zN' ^ 2) =
      (phi0 zP ^ 2 - phi0 zP' ^ 2) + (phi0 zN ^ 2 - phi0 zN' ^ 2) by ring]
    refine (abs_add_le _ _).trans ?_
    nlinarith only [hsqd 1 (by norm_num), hsqd (-1) (by norm_num), h21, abs_nonneg (k₁ - 3 / 10)]
  exact ⟨hT1', hdT1, hT2', hdT2⟩

private lemma resTerm_diff_K_K0_le {k₁ k₂ : ℝ} (hk₁ : |k₁ - 3 / 10| ≤ 2 / 15)
    (hk₂ : |k₂ - 8| ≤ 2 / 15) (t : ℕ) :
    |resTerm k₁ k₂ leAlpha t - resTerm (3 / 10) k₂ leAlpha t| ≤
      175000 * |k₁ - 3 / 10| * (3 / 5 : ℝ) ^ t := by
  let a_cl := 3 / 4 - k₁ / 2; let c_cl := 20 - k₂ / 2
  have hc_cl := abs_c_cl_le_seventeen (hk₂.trans (by norm_num))
  obtain ⟨hF12_d, hF12_b, hF22_d, hF22_b⟩ := scF_diff_bounds hk₁ hk₂
  obtain ⟨hT1', hdT1, hT2', hdT2⟩ := resParts_diff_le hk₁ hc_cl t
  have hsc := scTraj_pos_neg_eq_usTraj a_cl c_cl leAlpha t
  have hsc' := scTraj_pos_neg_eq_usTraj (3 / 5) c_cl leAlpha t
  have h49_le : (49 / 100 : ℝ) ^ t ≤ (3 / 5 : ℝ) ^ t :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have h1 := abs_mul_sub_mul_bd
    (show |2 * scF₁₂ k₁ k₂ - 2 * scF₁₂ (3 / 10) k₂| ≤ 60 * |k₁ - 3 / 10| by
      rw [← mul_sub, abs_mul, abs_two]; linarith)
    (show |2 * scF₁₂ k₁ k₂| ≤ 32 by rw [abs_mul, abs_two]; linarith) hdT1 hT1'
  have h2 := abs_mul_sub_mul_bd
    (show |scF₂₂ k₁ k₂ / 2 - scF₂₂ (3 / 10) k₂ / 2| ≤ 150 * |k₁ - 3 / 10| by
      rw [← sub_div, abs_div, abs_two]; linarith)
    (show |scF₂₂ k₁ k₂ / 2| ≤ 200 by rw [abs_div, abs_two]; linarith) hdT2 hT2'
  rw [show resTerm k₁ k₂ leAlpha t - resTerm (3 / 10) k₂ leAlpha t =
    (2 * scF₁₂ k₁ k₂ * resT1 a_cl c_cl t - 2 * scF₁₂ (3 / 10) k₂ * resT1 (3 / 5) c_cl t) +
      (scF₂₂ k₁ k₂ / 2 * resT2 a_cl c_cl t - scF₂₂ (3 / 10) k₂ / 2 * resT2 (3 / 5) c_cl t) by
    dsimp only [resT1, resT2, a_cl, c_cl]
    rw [resTerm_def, resTerm_def, show (3 / 4 - (3 / 10 : ℝ) / 2) = 3 / 5 by norm_num,
      hsc.1, hsc.2, hsc'.1, hsc'.2]
    ring]
  refine (abs_add_le _ _).trans ?_
  have hmul := mul_le_mul_of_nonneg_left h49_le (abs_nonneg (k₁ - 3 / 10))
  dsimp only [a_cl, c_cl]
  linarith only [h1, h2, hmul,
    mul_nonneg (abs_nonneg (k₁ - 3 / 10)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5) t)]

/-- Lower bound showing replacing `k₁` by `3 / 10` on `Lambda (linK) (2 / 15)` decreases `costFun`
by at most `(1 / 10) * leAlpha^2 * D₀^2`. -/
theorem costFun_sub_K_K0_ge {D₀ : ℝ} (hD₀ : 0 < D₀) {K : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    (hk₁ : |K 0 (Sum.inl 0) - 3 / 10| ≤ 2 / 15) (hk₂ : |K 0 (Sum.inr 0) - 8| ≤ 2 / 15) :
    -(1 / 10 : ℝ) * leAlpha ^ 2 * D₀ ^ 2 ≤
      costFun (leMu0 D₀) leA leB leC leQ leR (lePhi D₀) K -
        costFun (leMu0 D₀) leA leB leC leQ leR (lePhi D₀)
          (Matrix.fromCols ((3 / 10 : ℝ) • 1) (k2 K)) := by
  let k₁ := K 0 (Sum.inl 0); let k₂ := K 0 (Sum.inr 0)
  let K₀ : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromCols ((3 / 10 : ℝ) • 1) (k2 K)
  have hK₀_1 : K₀ 0 (Sum.inl 0) = 3 / 10 := by simp [K₀]
  have hK₀_2 : K₀ 0 (Sum.inr 0) = k₂ := by simp [K₀, k2_apply, k₂]
  have ha_cl := abs_a_cl_le_two_thirds hk₁
  have hc_cl := abs_c_cl_le_seventeen (hk₂.trans (by norm_num))
  have hcostK := costFun_leMu0_eq hD₀ K ha_cl hc_cl
  have hcostK₀ := costFun_leMu0_eq hD₀ K₀ (by rw [hK₀_1]; norm_num) (by rw [hK₀_2]; exact hc_cl)
  rw [hK₀_1, hK₀_2, scP₁_three_tenths] at hcostK₀
  have hsum1 := summable_resTerm ha_cl hc_cl
  have hsum2 := summable_resTerm (by norm_num : |3 / 4 - (3 / 10 : ℝ) / 2| ≤ 2 / 3) hc_cl
  have hres_diff : |∑' t : ℕ, resTerm k₁ k₂ leAlpha t - ∑' t : ℕ, resTerm (3 / 10) k₂ leAlpha t| ≤
      500000 * |k₁ - 3 / 10| := by
    rw [← hsum1.tsum_sub hsum2]
    refine (abs_tsum_le_of_bound (hsum1.sub hsum2)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 5 : ℝ) < 1)).mul_left _)
      (resTerm_diff_K_K0_le hk₁ hk₂)).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 5 : ℝ) < 1)]
    linarith [abs_nonneg (k₁ - 3 / 10)]
  have hsq : -(1 / 10 : ℝ) * leAlpha ^ 2 ≤
      (5 / 4 : ℝ) * (k₁ - 3 / 10) ^ 2 - 500000 * leAlpha ^ 2 * |k₁ - 3 / 10| := by
    have hcs := sq_nonneg (|k₁ - 3 / 10| - 200000 * leAlpha ^ 2)
    rw [sub_sq, sq_abs] at hcs
    rw [leAlpha_eq] at hcs ⊢; norm_num at hcs ⊢; nlinarith
  have hmul : -(500000 * leAlpha ^ 2 * |k₁ - 3 / 10|) ≤ leAlpha ^ 2 *
      (∑' t : ℕ, resTerm k₁ k₂ leAlpha t - ∑' t : ℕ, resTerm (3 / 10) k₂ leAlpha t) := by
    nlinarith [(abs_le.mp hres_diff).1, sq_nonneg leAlpha]
  have hinner : -(1 / 10 : ℝ) * leAlpha ^ 2 ≤ (scP₁ k₁ - 1) + leAlpha ^ 2 *
      (∑' t : ℕ, resTerm k₁ k₂ leAlpha t - ∑' t : ℕ, resTerm (3 / 10) k₂ leAlpha t) :=
    by linarith only [scP₁_sub_one_ge ha_cl, hsq, hmul]
  rw [hcostK, hcostK₀]; nlinarith [sq_nonneg D₀]

end Papers.arxiv_2303_08431

end
end
