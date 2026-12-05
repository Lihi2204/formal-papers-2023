module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01935.EqualMassBifurcation
public import Papers.arxiv_2307_01935.EqualMassTrapezoid

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pairwise Equal-Mass `ℬ_{TP}(r₂)` Pitchfork Interval Bounds at `ℓ₁ = 3 / 4`

Certified rational interval enclosures for the trapezoid Hessian `trapH11`/`trapH22`/`trapH12`,
unit null eigenvector `(P₁₁, P₁₂)`, transversality parameter `k`, and third directional
derivative `3 * l` on `rStar ∈ [0.36, 0.3601]` at `ℓ₁ = 3 / 4` (`arXiv:2307.01935v1`,
Section 5.3.3, lines 1675–1683), proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2307_01935

open Set

/-! ### 1. Private Interval Arithmetic Helpers -/

private def InIv (x a b : ℝ) : Prop := a ≤ x ∧ x ≤ b

private lemma inIv_add {x y a₁ b₁ a₂ b₂ : ℝ} (hx : InIv x a₁ b₁) (hy : InIv y a₂ b₂) :
    InIv (x + y) (a₁ + a₂) (b₁ + b₂) := ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private lemma inIv_sub {x y a₁ b₁ a₂ b₂ : ℝ} (hx : InIv x a₁ b₁) (hy : InIv y a₂ b₂) :
    InIv (x - y) (a₁ - b₂) (b₁ - a₂) := ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private lemma inIv_neg {x a b : ℝ} (hx : InIv x a b) : InIv (-x) (-b) (-a) :=
  ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private lemma inIv_smul_pos {c x a b : ℝ} (hc : 0 ≤ c := by norm_num) (hx : InIv x a b) :
    InIv (c * x) (c * a) (c * b) :=
  ⟨mul_le_mul_of_nonneg_left hx.1 hc, mul_le_mul_of_nonneg_left hx.2 hc⟩

private lemma inIv_smul_neg {c x a b : ℝ} (hc : c ≤ 0 := by norm_num) (hx : InIv x a b) :
    InIv (c * x) (c * b) (c * a) :=
  ⟨mul_le_mul_of_nonpos_left hx.2 hc, mul_le_mul_of_nonpos_left hx.1 hc⟩

private lemma inIv_cmul_pos {c x y a b : ℝ} (hc : 0 ≤ c) (hx : InIv (x * y) a b) :
    InIv (c * x * y) (c * a) (c * b) := by
  simpa only [mul_assoc] using inIv_smul_pos hc hx

private lemma inIv_cmul_neg {c x y a b : ℝ} (hc : c ≤ 0) (hx : InIv (x * y) a b) :
    InIv (c * x * y) (c * b) (c * a) := by
  simpa only [mul_assoc] using inIv_smul_neg hc hx

private lemma inIv_mono {x a b a' b' : ℝ} (hx : InIv x a b) (ha : a' ≤ a) (hb : b ≤ b') :
    InIv x a' b' := ⟨ha.trans hx.1, hx.2.trans hb⟩

private lemma inIv_mul_corners {x y a₁ b₁ a₂ b₂ lo hi : ℝ} (hx : InIv x a₁ b₁) (hy : InIv y a₂ b₂)
    (h1 : lo ≤ a₁ * a₂) (h2 : lo ≤ a₁ * b₂) (h3 : lo ≤ b₁ * a₂) (h4 : lo ≤ b₁ * b₂)
    (h5 : a₁ * a₂ ≤ hi) (h6 : a₁ * b₂ ≤ hi) (h7 : b₁ * a₂ ≤ hi) (h8 : b₁ * b₂ ≤ hi) :
    InIv (x * y) lo hi := by
  have corner {u : ℝ} (hu : u = a₁ ∨ u = b₁) : lo ≤ u * y ∧ u * y ≤ hi := by
    rcases hu with rfl | rfl <;> rcases le_or_gt 0 u with h | h
    · exact ⟨h1.trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans h6⟩
    · exact ⟨h2.trans (mul_le_mul_of_nonpos_left hy.2 h.le),
        (mul_le_mul_of_nonpos_left hy.1 h.le).trans h5⟩
    · exact ⟨h3.trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans h8⟩
    · exact ⟨h4.trans (mul_le_mul_of_nonpos_left hy.2 h.le),
        (mul_le_mul_of_nonpos_left hy.1 h.le).trans h7⟩
  obtain ⟨ha_lo, ha_hi⟩ := corner (Or.inl rfl)
  obtain ⟨hb_lo, hb_hi⟩ := corner (Or.inr rfl)
  rcases le_or_gt 0 y with hy0 | hy0
  · exact ⟨ha_lo.trans (mul_le_mul_of_nonneg_right hx.1 hy0),
      (mul_le_mul_of_nonneg_right hx.2 hy0).trans hb_hi⟩
  · exact ⟨hb_lo.trans (mul_le_mul_of_nonpos_right hx.2 hy0.le),
      (mul_le_mul_of_nonpos_right hx.1 hy0.le).trans ha_hi⟩

private lemma inIv_mul {x y a₁ b₁ a₂ b₂ lo hi : ℝ} (hx : InIv x a₁ b₁) (hy : InIv y a₂ b₂)
    (hlo : lo ≤ min (min (a₁ * a₂) (a₁ * b₂)) (min (b₁ * a₂) (b₁ * b₂)))
    (hhi : max (max (a₁ * a₂) (a₁ * b₂)) (max (b₁ * a₂) (b₁ * b₂)) ≤ hi) :
    InIv (x * y) lo hi :=
  inIv_mul_corners hx hy
    (hlo.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hlo.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (hlo.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hlo.trans ((min_le_right _ _).trans (min_le_right _ _)))
    ((le_max_left _ _ |>.trans (le_max_left _ _)).trans hhi)
    ((le_max_right _ _ |>.trans (le_max_left _ _)).trans hhi)
    ((le_max_left _ _ |>.trans (le_max_right _ _)).trans hhi)
    ((le_max_right _ _ |>.trans (le_max_right _ _)).trans hhi)

private lemma inIv_pow_nonneg {x a b : ℝ} (ha : 0 ≤ a := by norm_num) (hx : InIv x a b)
    (k : ℕ) : InIv (x ^ k) (a ^ k) (b ^ k) :=
  ⟨pow_le_pow_left₀ ha hx.1 k, pow_le_pow_left₀ (ha.trans hx.1) hx.2 k⟩

private lemma inv35_sqrt_iv {x l u a₃ b₃ a₅ b₅ : ℝ} (hl0 : 0 < l := by norm_num)
    (hl : l ^ 2 < x := by norm_num) (hu : x < u ^ 2 := by norm_num) (hlu : l < u := by norm_num)
    (ha₃ : a₃ < 1 / u ^ 3 := by norm_num) (hb₃ : 1 / l ^ 3 < b₃ := by norm_num)
    (ha₅ : a₅ < 1 / u ^ 5 := by norm_num) (hb₅ : 1 / l ^ 5 < b₅ := by norm_num) :
    (a₃ < 1 / Real.sqrt x ^ 3 ∧ 1 / Real.sqrt x ^ 3 < b₃) ∧
      (a₅ < 1 / Real.sqrt x ^ 5 ∧ 1 / Real.sqrt x ^ 5 < b₅) :=
  have hs : l < Real.sqrt x ∧ Real.sqrt x < u :=
    ⟨(Real.lt_sqrt hl0.le).mpr hl, (Real.sqrt_lt' (hl0.trans hlu)).mpr hu⟩
  ⟨⟨ha₃.trans (one_div_lt_one_div_of_lt (pow_pos (hl0.trans hs.1) 3)
      (pow_lt_pow_left₀ hs.2 (hl0.trans hs.1).le (by norm_num))),
    (one_div_lt_one_div_of_lt (pow_pos hl0 3) (pow_lt_pow_left₀ hs.1 hl0.le
      (by norm_num))).trans hb₃⟩,
   ⟨ha₅.trans (one_div_lt_one_div_of_lt (pow_pos (hl0.trans hs.1) 5)
      (pow_lt_pow_left₀ hs.2 (hl0.trans hs.1).le (by norm_num))),
    (one_div_lt_one_div_of_lt (pow_pos hl0 5) (pow_lt_pow_left₀ hs.1 hl0.le
      (by norm_num))).trans hb₅⟩⟩

private lemma trap_deriv_bounds {rStar : ℝ}
    (hr : InIv rStar (36 / 100) (3601 / 10000)) :
    InIv (1 / trapezoidDistSame (3 / 4) rStar) (22811 / 10000) (22817 / 10000) ∧
      InIv (1 / trapezoidDistOpp rStar) (16229 / 10000) (16232 / 10000) ∧
      InIv (1 / trapezoidDistSame (3 / 4) rStar ^ 3) (11869 / 1000) (11878 / 1000) ∧
      InIv (1 / trapezoidDistSame (3 / 4) rStar ^ 5) (61765 / 1000) (61830 / 1000) ∧
      InIv (1 / trapezoidDistOpp rStar ^ 3) (4274 / 1000) (4277 / 1000) ∧
      InIv (1 / trapezoidDistOpp rStar ^ 5) (11258 / 1000) (11265 / 1000) := by
  have hds_lo : (10000 / 22817 : ℝ) < trapezoidDistSame (3 / 4) rStar := by
    rw [trapezoidDistSame_def, Real.lt_sqrt (by norm_num)]; nlinarith [hr.1, hr.2]
  have hds_hi : trapezoidDistSame (3 / 4) rStar < 10000 / 22811 := by
    rw [trapezoidDistSame_def, Real.sqrt_lt' (by norm_num)]; nlinarith [hr.1, hr.2]
  have hdo_lo : (10000 / 16232 : ℝ) < trapezoidDistOpp rStar := by
    rw [trapezoidDistOpp_def, Real.lt_sqrt (by norm_num)]; nlinarith [hr.1, hr.2]
  have hdo_hi : trapezoidDistOpp rStar < 10000 / 16229 := by
    rw [trapezoidDistOpp_def, Real.sqrt_lt' (by norm_num)]; nlinarith [hr.1, hr.2]
  have hds_i : InIv (1 / trapezoidDistSame (3 / 4) rStar) (22811 / 10000) (22817 / 10000) := by
    constructor
    · rw [le_div_iff₀ (by linarith : 0 < trapezoidDistSame (3 / 4) rStar)]; nlinarith
    · rw [div_le_iff₀ (by linarith : 0 < trapezoidDistSame (3 / 4) rStar)]; nlinarith
  have hdo_i : InIv (1 / trapezoidDistOpp rStar) (16229 / 10000) (16232 / 10000) := by
    constructor
    · rw [le_div_iff₀ (by linarith : 0 < trapezoidDistOpp rStar)]; nlinarith
    · rw [div_le_iff₀ (by linarith : 0 < trapezoidDistOpp rStar)]; nlinarith
  obtain ⟨⟨ids3a, ids3b⟩, ⟨ids5a, ids5b⟩⟩ :=
    inv35_sqrt_iv (x := rStar ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4) (l := 43829 / 100000)
      (u := 43838 / 100000) (hl := by nlinarith [hr.1, hr.2]) (hu := by nlinarith [hr.1, hr.2])
      (a₃ := 11869 / 1000) (b₃ := 11878 / 1000) (a₅ := 61765 / 1000) (b₅ := 61830 / 1000)
  obtain ⟨⟨ido3a, ido3b⟩, ⟨ido5a, ido5b⟩⟩ :=
    inv35_sqrt_iv (x := rStar ^ 2 + 1 / 4) (l := 61611 / 100000) (u := 61618 / 100000)
      (hl := by nlinarith [hr.1, hr.2]) (hu := by nlinarith [hr.1, hr.2])
      (a₃ := 4274 / 1000) (b₃ := 4277 / 1000) (a₅ := 11258 / 1000) (b₅ := 11265 / 1000)
  rw [← trapezoidDistSame_def (3 / 4) rStar] at ids3a ids3b ids5a ids5b
  rw [← trapezoidDistOpp_def rStar] at ido3a ido3b ido5a ido5b
  exact ⟨hds_i, hdo_i, ⟨ids3a.le, ids3b.le⟩, ⟨ids5a.le, ids5b.le⟩,
    ⟨ido3a.le, ido3b.le⟩, ⟨ido5a.le, ido5b.le⟩⟩

/-! ### 2. Certified Bounds on `P₁₁`, `P₁₂`, `k`, and `3 * l` -/

/-- Certified bounds on `trapH11`, `trapH22`, `trapH12`, norm `R`, and eigenvector `(P₁₁, P₁₂)`
on `rStar ∈ [0.36, 0.3601]` at `ℓ₁ = 3 / 4`. -/
theorem trap_eigen_bounds (rStar : ℝ) (hr : rStar ∈ Icc (36 / 100) (3601 / 10000)) :
    let a := trapH11 rStar; let b := trapH22 rStar; let c := trapH12 rStar
    let R := Real.sqrt (a ^ 2 + c ^ 2)
    a ∈ Icc (-911 / 500) (-909 / 500) ∧ b ∈ Icc (-9 / 200) (-43 / 1000) ∧
      c ∈ Icc (281 / 1000) (71 / 250) ∧ R ∈ Icc (1839 / 1000) (369 / 200) ∧
      (c / R) ∈ Icc (19 / 125) (31 / 200) ∧ (-a / R) ∈ Icc (197 / 200) (991 / 1000) := by
  intro a b c R
  obtain ⟨_, _, hds3, hds5, hdo3, hdo5⟩ := trap_deriv_bounds hr
  have hr2 : InIv (rStar ^ 2) ((36 / 100) ^ 2) ((3601 / 10000) ^ 2) :=
    inIv_pow_nonneg (by norm_num) hr 2
  have hdiff3 := inIv_sub hds3 hdo3
  have hsum5 := inIv_add hds5 hdo5
  have hdiff5 := inIv_sub hds5 hdo5
  have hr2_sum5 : InIv (rStar ^ 2 * (1 / trapezoidDistSame (3 / 4) rStar ^ 5 +
      1 / trapezoidDistOpp rStar ^ 5)) (94637 / 10000) (94784 / 10000) :=
    inIv_mul hr2 hsum5 (by norm_num) (by norm_num)
  have hr2_diff5 : InIv (rStar ^ 2 * (1 / trapezoidDistSame (3 / 4) rStar ^ 5 -
      1 / trapezoidDistOpp rStar ^ 5)) (6544 / 1000) (6558 / 1000) :=
    inIv_mul hr2 hdiff5 (by norm_num) (by norm_num)
  have ha : InIv a (-911 / 500) (-909 / 500) := by
    rw [show a = trapH11 rStar from rfl, trapH11_def]
    exact inIv_mono (inIv_sub (inIv_smul_pos (c := 3 / 128) (by norm_num) hdiff3)
      (inIv_cmul_pos (c := 27 / 128) (by norm_num) hr2_sum5)) (by norm_num) (by norm_num)
  have hb : InIv b (-9 / 200) (-43 / 1000) := by
    rw [show b = trapH22 rStar from rfl, trapH22_def]
    exact inIv_mono (inIv_sub (inIv_smul_pos (c := 3 / 128) (by norm_num) hdiff3)
      (inIv_cmul_pos (c := 3 / 128) (by norm_num) hr2_sum5)) (by norm_num) (by norm_num)
  have hc : InIv c (281 / 1000) (71 / 250) := by
    rw [show c = trapH12 rStar from rfl, trapH12_def]
    exact inIv_mono (inIv_add (inIv_smul_neg (c := -(3 / 128)) (by norm_num) hdiff3)
      (inIv_cmul_pos (c := 9 / 128) (by norm_num) hr2_diff5)) (by norm_num) (by norm_num)
  have hR_lo : (1839 / 1000 : ℝ) < R := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [ha.2, hc.1]
  have hR_hi : R < 369 / 200 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [ha.1, ha.2, hc.1, hc.2]
  have hR : InIv R (1839 / 1000) (369 / 200) := ⟨hR_lo.le, hR_hi.le⟩
  have hRpos : 0 < R := by linarith [hR.1]
  have hp1 : InIv (c / R) (19 / 125) (31 / 200) :=
    ⟨(le_div_iff₀ hRpos).mpr (by nlinarith [hc.1, hR.2]),
      (div_le_iff₀ hRpos).mpr (by nlinarith [hc.2, hR.1])⟩
  have hp2 : InIv (-a / R) (197 / 200) (991 / 1000) :=
    ⟨(le_div_iff₀ hRpos).mpr (by nlinarith [ha.2, hR.2]),
      (div_le_iff₀ hRpos).mpr (by nlinarith [ha.1, hR.1])⟩
  exact ⟨ha, hb, hc, hR, hp1, hp2⟩

/-- Certified negative bound `k ∈ [-0.78, -0.72]` for the transversality derivative
at `ℓ₁ = 3 / 4`. -/
theorem trap_k_bounds (rStar P₁₁ P₁₂ : ℝ) (hr : rStar ∈ Icc (36 / 100) (3601 / 10000))
    (hp1 : P₁₁ ∈ Icc (19 / 125) (31 / 200)) (hp2 : P₁₂ ∈ Icc (197 / 200) (991 / 1000)) :
    let ds := trapezoidDistSame (3 / 4) rStar; let do_ := trapezoidDistOpp rStar
    let dh11 := -(9 / 128) * rStar * (1 / ds ^ 5 - 1 / do_ ^ 5) -
      (27 / 64) * rStar * (1 / ds ^ 5 + 1 / do_ ^ 5) +
      (135 / 128) * rStar ^ 3 * (1 / ds ^ 7 + 1 / do_ ^ 7)
    let dh22 := -(9 / 128) * rStar * (1 / ds ^ 5 - 1 / do_ ^ 5) -
      (3 / 64) * rStar * (1 / ds ^ 5 + 1 / do_ ^ 5) +
      (15 / 128) * rStar ^ 3 * (1 / ds ^ 7 + 1 / do_ ^ 7)
    let dh12 := (9 / 128) * rStar * (1 / ds ^ 5 - 1 / do_ ^ 5) +
      (9 / 64) * rStar * (1 / ds ^ 5 - 1 / do_ ^ 5) -
      (45 / 128) * rStar ^ 3 * (1 / ds ^ 7 - 1 / do_ ^ 7)
    (P₁₁ ^ 2 * dh11 + 2 * P₁₁ * P₁₂ * dh12 + P₁₂ ^ 2 * dh22) ∈ Icc (-78 / 100) (-72 / 100) := by
  intro ds do_ dh11 dh22 dh12
  obtain ⟨hids, hido, _, hds5, _, hdo5⟩ := trap_deriv_bounds hr
  have hds2 : InIv (1 / ds ^ 2) (5203 / 1000) (5207 / 1000) := by
    simpa [div_pow, one_div] using inIv_mono (inIv_pow_nonneg (by norm_num) hids 2)
      (by norm_num) (by norm_num)
  have hdo2 : InIv (1 / do_ ^ 2) (2633 / 1000) (2635 / 1000) := by
    simpa [div_pow, one_div] using inIv_mono (inIv_pow_nonneg (by norm_num) hido 2)
      (by norm_num) (by norm_num)
  have hds7 : InIv (1 / ds ^ 7) (3213 / 10) (3220 / 10) := by
    rw [show (1 / ds ^ 7 : ℝ) = (1 / ds ^ 5) * (1 / ds ^ 2) by ring]
    exact inIv_mul hds5 hds2 (by norm_num) (by norm_num)
  have hdo7 : InIv (1 / do_ ^ 7) (2964 / 100) (2969 / 100) := by
    rw [show (1 / do_ ^ 7 : ℝ) = (1 / do_ ^ 5) * (1 / do_ ^ 2) by ring]
    exact inIv_mul hdo5 hdo2 (by norm_num) (by norm_num)
  have hr3 : InIv (rStar ^ 3) ((36 / 100) ^ 3) ((3601 / 10000) ^ 3) :=
    inIv_pow_nonneg (by norm_num) hr 3
  have hr_d5 : InIv (rStar * (1 / ds ^ 5 - 1 / do_ ^ 5)) (1818 / 100) (1822 / 100) :=
    inIv_mul hr (inIv_sub hds5 hdo5) (by norm_num) (by norm_num)
  have hr_s5 : InIv (rStar * (1 / ds ^ 5 + 1 / do_ ^ 5)) (2628 / 100) (2633 / 100) :=
    inIv_mul hr (inIv_add hds5 hdo5) (by norm_num) (by norm_num)
  have hr3_s7 : InIv (rStar ^ 3 * (1 / ds ^ 7 + 1 / do_ ^ 7)) (1637 / 100) (1643 / 100) :=
    inIv_mul hr3 (inIv_add hds7 hdo7) (by norm_num) (by norm_num)
  have hr3_d7 : InIv (rStar ^ 3 * (1 / ds ^ 7 - 1 / do_ ^ 7)) (1360 / 100) (1366 / 100) :=
    inIv_mul hr3 (inIv_sub hds7 hdo7) (by norm_num) (by norm_num)
  have h11 : InIv dh11 (4876 / 1000) (4964 / 1000) := inIv_mono (inIv_add (inIv_sub
    (inIv_cmul_neg (c := -(9 / 128)) (by norm_num) hr_d5)
    (inIv_cmul_pos (c := 27 / 64) (by norm_num) hr_s5))
    (inIv_cmul_pos (c := 135 / 128) (by norm_num) hr3_s7)) (by norm_num) (by norm_num)
  have h22 : InIv dh22 (-597 / 1000) (-584 / 1000) := inIv_mono (inIv_add (inIv_sub
    (inIv_cmul_neg (c := -(9 / 128)) (by norm_num) hr_d5)
    (inIv_cmul_pos (c := 3 / 64) (by norm_num) hr_s5))
    (inIv_cmul_pos (c := 15 / 128) (by norm_num) hr3_s7)) (by norm_num) (by norm_num)
  have h12 : InIv dh12 (-968 / 1000) (-937 / 1000) := inIv_mono (inIv_sub (inIv_add
    (inIv_cmul_pos (c := 9 / 128) (by norm_num) hr_d5)
    (inIv_cmul_pos (c := 9 / 64) (by norm_num) hr_d5))
    (inIv_cmul_pos (c := 45 / 128) (by norm_num) hr3_d7)) (by norm_num) (by norm_num)
  have hp1sq := inIv_pow_nonneg (by norm_num) hp1 2
  have hp2sq := inIv_pow_nonneg (by norm_num) hp2 2
  have hp12 : InIv (P₁₁ * P₁₂) (149 / 1000) (154 / 1000) :=
    inIv_mul hp1 hp2 (by norm_num) (by norm_num)
  have t1 : InIv (P₁₁ ^ 2 * dh11) (112 / 1000) (120 / 1000) :=
    inIv_mul hp1sq h11 (by norm_num) (by norm_num)
  have t2 : InIv (2 * (P₁₁ * P₁₂ * dh12)) (2 * (-150 / 1000)) (2 * (-139 / 1000)) :=
    inIv_smul_pos (c := 2) (by norm_num) (inIv_mul hp12 h12 (by norm_num) (by norm_num))
  have t3 : InIv (P₁₂ ^ 2 * dh22) (-590 / 1000) (-562 / 1000) :=
    inIv_mul hp2sq h22 (by norm_num) (by norm_num)
  rw [show P₁₁ ^ 2 * dh11 + 2 * P₁₁ * P₁₂ * dh12 + P₁₂ ^ 2 * dh22 =
    P₁₁ ^ 2 * dh11 + 2 * (P₁₁ * P₁₂ * dh12) + P₁₂ ^ 2 * dh22 by ring]
  exact inIv_mono (inIv_add (inIv_add t1 t2) t3) (by norm_num) (by norm_num)

/-- Certified positive bound `3 * l ∈ [0.03, 0.21]` for the cubic jet coefficient
at `ℓ₁ = 3 / 4`. -/
theorem trap_F3_bounds (rStar P₁₁ P₁₂ : ℝ) (hr : rStar ∈ Icc (36 / 100) (3601 / 10000))
    (hp1 : P₁₁ ∈ Icc (19 / 125) (31 / 200)) (hp2 : P₁₂ ∈ Icc (197 / 200) (991 / 1000)) :
    let ds := trapezoidDistSame (3 / 4) rStar; let do_ := trapezoidDistOpp rStar
    let g1 := -((3 / 4 * P₁₁ - 1 / 4 * P₁₂) * rStar); let g2 := (3 / 32) * (P₁₁ - P₁₂) ^ 2
    let g3 := (3 / 4 * P₁₁ ^ 3 - 1 / 4 * P₁₂ ^ 3) * rStar
    let h1 := -((3 / 4 * P₁₁ + 1 / 4 * P₁₂) * rStar); let h2 := -(3 / 32) * (P₁₁ - P₁₂) ^ 2
    let h3 := (3 / 4 * P₁₁ ^ 3 + 1 / 4 * P₁₂ ^ 3) * rStar
    let q0 := 1 / ds ^ 3; let q1 := -(3 / 2) * g1 / ds ^ 5
    let q2 := -(3 / 2) * g2 / ds ^ 5 + (15 / 4) * g1 ^ 2 / ds ^ 7
    let q3 := -(3 / 2) * g3 / ds ^ 5 + (45 / 4) * g1 * g2 / ds ^ 7 - (105 / 8) * g1 ^ 3 / ds ^ 9
    let hq0 := 1 / do_ ^ 3; let hq1 := -(3 / 2) * h1 / do_ ^ 5
    let hq2 := -(3 / 2) * h2 / do_ ^ 5 + (15 / 4) * h1 ^ 2 / do_ ^ 7
    let hq3 := -(3 / 2) * h3 / do_ ^ 5 + (45 / 4) * h1 * h2 / do_ ^ 7 - (105 / 8) * h1 ^ 3 / do_ ^ 9
    let a1_3 := (-2 * rStar) * (q3 + hq3) + 3 * ((1 / 4) * (P₁₁ - P₁₂)) * (q2 - hq2) +
      3 * (2 * rStar * P₁₁ ^ 2) * (q1 + hq1) + (-(1 / 4) * (P₁₁ - P₁₂) ^ 3) * (q0 - hq0)
    let a2_3 := (-2 * rStar) * (hq3 - q3) + 3 * ((3 / 4) * (P₁₁ - P₁₂)) * (hq2 - q2) +
      3 * (2 * rStar * P₁₂ ^ 2) * (hq1 - q1) + (-(3 / 4) * (P₁₁ - P₁₂) ^ 3) * (hq0 - q0)
    (2 * ((3 / 64 * P₁₁) * a1_3 + (1 / 64 * P₁₂) * a2_3)) ∈ Icc (3 / 100) (21 / 100) := by
  intro ds do_ g1 g2 g3 h1 h2 h3 q0 q1 q2 q3 hq0 hq1 hq2 hq3 a1_3 a2_3
  obtain ⟨hids, hido, hds3, hds5, hdo3, hdo5⟩ := trap_deriv_bounds hr
  have hds2 : InIv (1 / ds ^ 2) (5203 / 1000) (5207 / 1000) := by
    simpa [div_pow, one_div] using inIv_mono (inIv_pow_nonneg (by norm_num) hids 2)
      (by norm_num) (by norm_num)
  have hdo2 : InIv (1 / do_ ^ 2) (2633 / 1000) (2635 / 1000) := by
    simpa [div_pow, one_div] using inIv_mono (inIv_pow_nonneg (by norm_num) hido 2)
      (by norm_num) (by norm_num)
  have hds7 : InIv (1 / ds ^ 7) (3213 / 10) (3220 / 10) := by
    rw [show (1 / ds ^ 7 : ℝ) = (1 / ds ^ 5) * (1 / ds ^ 2) by ring]
    exact inIv_mul hds5 hds2 (by norm_num) (by norm_num)
  have hdo7 : InIv (1 / do_ ^ 7) (2964 / 100) (2969 / 100) := by
    rw [show (1 / do_ ^ 7 : ℝ) = (1 / do_ ^ 5) * (1 / do_ ^ 2) by ring]
    exact inIv_mul hdo5 hdo2 (by norm_num) (by norm_num)
  have hds9 : InIv (1 / ds ^ 9) (16717 / 10) (16767 / 10) := by
    rw [show (1 / ds ^ 9 : ℝ) = (1 / ds ^ 7) * (1 / ds ^ 2) by ring]
    exact inIv_mul hds7 hds2 (by norm_num) (by norm_num)
  have hdo9 : InIv (1 / do_ ^ 9) (1951 / 25) (1956 / 25) := by
    rw [show (1 / do_ ^ 9 : ℝ) = (1 / do_ ^ 7) * (1 / do_ ^ 2) by ring]
    exact inIv_mul hdo7 hdo2 (by norm_num) (by norm_num)
  have hpd := inIv_sub hp1 hp2
  have hpd2 : InIv ((P₁₁ - P₁₂) ^ 2) (6889 / 10000) (704 / 1000) := by
    rw [sq]; exact inIv_mul hpd hpd (by norm_num) (by norm_num)
  have hpd3 : InIv ((P₁₁ - P₁₂) ^ 3) (-591 / 1000) (-571 / 1000) := by
    rw [pow_succ]; exact inIv_mul hpd2 hpd (by norm_num) (by norm_num)
  have hp1_2 := inIv_pow_nonneg (by norm_num) hp1 2
  have hp1_3 := inIv_pow_nonneg (by norm_num) hp1 3
  have hp2_2 := inIv_pow_nonneg (by norm_num) hp2 2
  have hp2_3 := inIv_pow_nonneg (by norm_num) hp2 3
  have hg1 : InIv g1 (23 / 500) (49 / 1000) := inIv_mono (inIv_neg (inIv_mul (inIv_sub
    (inIv_smul_pos (c := 3 / 4) (by norm_num) hp1)
    (inIv_smul_pos (c := 1 / 4) (by norm_num) hp2)) hr
    (lo := -49 / 1000) (hi := -23 / 500) (by norm_num) (by norm_num))) (by norm_num) (by norm_num)
  have hg2 : InIv g2 (8 / 125) (33 / 500) :=
    inIv_mono (inIv_smul_pos (c := 3 / 32) (by norm_num) hpd2) (by norm_num) (by norm_num)
  have hg3 : InIv g3 (-87 / 1000) (-17 / 200) := inIv_mul (inIv_sub
    (inIv_smul_pos (c := 3 / 4) (by norm_num) hp1_3)
    (inIv_smul_pos (c := 1 / 4) (by norm_num) hp2_3)) hr (by norm_num) (by norm_num)
  have hh1 : InIv h1 (-33 / 250) (-129 / 1000) := inIv_mono (inIv_neg (inIv_mul (inIv_add
    (inIv_smul_pos (c := 3 / 4) (by norm_num) hp1)
    (inIv_smul_pos (c := 1 / 4) (by norm_num) hp2)) hr
    (lo := 129 / 1000) (hi := 33 / 250) (by norm_num) (by norm_num))) (by norm_num) (by norm_num)
  have hh2 : InIv h2 (-33 / 500) (-8 / 125) :=
    inIv_mono (inIv_smul_neg (c := -(3 / 32)) (by norm_num) hpd2) (by norm_num) (by norm_num)
  have hh3 : InIv h3 (43 / 500) (89 / 1000) := inIv_mul (inIv_add
    (inIv_smul_pos (c := 3 / 4) (by norm_num) hp1_3)
    (inIv_smul_pos (c := 1 / 4) (by norm_num) hp2_3)) hr (by norm_num) (by norm_num)
  have hg1_2 := inIv_pow_nonneg (by norm_num) hg1 2
  have hg1_3 := inIv_pow_nonneg (by norm_num) hg1 3
  have hh1_2 : InIv (h1 ^ 2) (166 / 10000) (175 / 10000) := by
    rw [sq]; exact inIv_mul hh1 hh1 (by norm_num) (by norm_num)
  have hh1_3 : InIv (h1 ^ 3) (-24 / 10000) (-21 / 10000) := by
    rw [pow_succ]; exact inIv_mul hh1_2 hh1 (by norm_num) (by norm_num)
  have hq1_i : InIv q1 (-909 / 200) (-4261 / 1000) := by
    rw [show q1 = -(3 / 2) * (g1 * (1 / ds ^ 5)) by ring]
    exact inIv_mono (inIv_smul_neg (c := -(3 / 2)) (by norm_num)
      (inIv_mul hg1 hds5 (lo := 2841 / 1000) (hi := 303 / 100) (by norm_num) (by norm_num)))
      (by norm_num) (by norm_num)
  have hq2_i : InIv q2 (-447 / 125) (-121 / 40) := by
    rw [show q2 = -(3 / 2) * (g2 * (1 / ds ^ 5)) + (15 / 4) * (g1 ^ 2 * (1 / ds ^ 7)) by ring]
    exact inIv_mono (inIv_add (inIv_smul_neg (c := -(3 / 2)) (by norm_num)
        (inIv_mul hg2 hds5 (lo := 494 / 125) (hi := 4081 / 1000) (by norm_num) (by norm_num)))
      (inIv_smul_pos (c := 15 / 4) (by norm_num)
        (inIv_mul hg1_2 hds7 (lo := 679 / 1000) (hi := 387 / 500) (by norm_num) (by norm_num))))
      (by norm_num) (by norm_num)
  have hq3_i : InIv q3 (1987 / 125) (17689 / 1000) := by
    rw [show q3 = -(3 / 2) * (g3 * (1 / ds ^ 5)) + (45 / 4) * (g1 * g2 * (1 / ds ^ 7)) -
      (105 / 8) * (g1 ^ 3 * (1 / ds ^ 9)) by ring]
    have hg12 : InIv (g1 * g2) (147 / 50000) (81 / 25000) :=
      inIv_mul hg1 hg2 (by norm_num) (by norm_num)
    exact inIv_mono (inIv_sub (inIv_add
      (inIv_smul_neg (c := -(3 / 2)) (by norm_num)
        (inIv_mul hg3 hds5 (lo := -269 / 50) (hi := -21 / 4) (by norm_num) (by norm_num)))
      (inIv_smul_pos (c := 45 / 4) (by norm_num)
        (inIv_mul hg12 hds7 (lo := 118 / 125) (hi := 261 / 250) (by norm_num) (by norm_num))))
      (inIv_smul_pos (c := 105 / 8) (by norm_num)
        (inIv_mul hg1_3 hds9 (lo := 81 / 500) (hi := 99 / 500) (by norm_num) (by norm_num))))
      (by norm_num) (by norm_num)
  have hhq1_i : InIv hq1 (1089 / 500) (2231 / 1000) := by
    rw [show hq1 = -(3 / 2) * (h1 * (1 / do_ ^ 5)) by ring]
    exact inIv_mono (inIv_smul_neg (c := -(3 / 2)) (by norm_num)
      (inIv_mul hh1 hdo5 (lo := -1487 / 1000) (hi := -363 / 250) (by norm_num) (by norm_num)))
      (by norm_num) (by norm_num)
  have hhq2_i : InIv hq2 (117 / 40) (1533 / 500) := by
    rw [show hq2 = -(3 / 2) * (h2 * (1 / do_ ^ 5)) + (15 / 4) * (h1 ^ 2 * (1 / do_ ^ 7)) by ring]
    exact inIv_mono (inIv_add
      (inIv_smul_neg (c := -(3 / 2)) (by norm_num)
        (inIv_mul hh2 hdo5 (lo := -93 / 125) (hi := -18 / 25) (by norm_num) (by norm_num)))
      (inIv_smul_pos (c := 15 / 4) (by norm_num)
        (inIv_mul hh1_2 hdo7 (lo := 123 / 250) (hi := 13 / 25) (by norm_num) (by norm_num))))
      (by norm_num) (by norm_num)
  have hhq3_i : InIv hq3 (421 / 125) (3963 / 1000) := by
    rw [show hq3 = -(3 / 2) * (h3 * (1 / do_ ^ 5)) + (45 / 4) * (h1 * h2 * (1 / do_ ^ 7)) -
      (105 / 8) * (h1 ^ 3 * (1 / do_ ^ 9)) by ring]
    have hh12 : InIv (h1 * h2) (41 / 5000) (11 / 1250) :=
      inIv_mul hh1 hh2 (by norm_num) (by norm_num)
    exact inIv_mono (inIv_sub (inIv_add
      (inIv_smul_neg (c := -(3 / 2)) (by norm_num)
        (inIv_mul hh3 hdo5 (lo := 121 / 125) (hi := 1003 / 1000) (by norm_num) (by norm_num)))
      (inIv_smul_pos (c := 45 / 4) (by norm_num)
        (inIv_mul hh12 hdo7 (lo := 243 / 1000) (hi := 131 / 500) (by norm_num) (by norm_num))))
      (inIv_smul_pos (c := 105 / 8) (by norm_num)
        (inIv_mul hh1_3 hdo9 (lo := -47 / 250) (hi := -163 / 1000) (by norm_num) (by norm_num))))
      (by norm_num) (by norm_num)
  have hc1_0 := inIv_smul_neg (c := -2) (by norm_num) hr
  have hc1_1 := inIv_smul_pos (c := 1 / 4) (by norm_num) hpd
  have hc1_2 := inIv_cmul_pos (c := 2) (by norm_num)
    (inIv_mul hr hp1_2 (lo := 83 / 10000) (hi := 87 / 10000) (by norm_num) (by norm_num))
  have hc1_3 := inIv_smul_neg (c := -(1 / 4)) (by norm_num) hpd3
  have hc2_1 := inIv_smul_pos (c := 3 / 4) (by norm_num) hpd
  have hc2_2 := inIv_cmul_pos (c := 2) (by norm_num)
    (inIv_mul hr hp2_2 (lo := 349 / 1000) (hi := 177 / 500) (by norm_num) (by norm_num))
  have hc2_3 := inIv_smul_neg (c := -(3 / 4)) (by norm_num) hpd3
  have ha1 : InIv a1_3 (-2187 / 200) (-8663 / 1000) := inIv_mono (inIv_add (inIv_add (inIv_add
    (inIv_mul hc1_0 (inIv_add hq3_i hhq3_i) (lo := -7797 / 500) (hi := -1387 / 100)
      (by norm_num) (by norm_num))
    (inIv_cmul_pos (c := 3) (by norm_num)
      (inIv_mul hc1_1 (inIv_sub hq2_i hhq2_i) (lo := 617 / 500) (hi := 697 / 500)
        (by norm_num) (by norm_num))))
    (inIv_cmul_pos (c := 3) (by norm_num)
      (inIv_mul hc1_2 (inIv_add hq1_i hhq1_i) (lo := -21 / 500) (hi := -33 / 1000)
        (by norm_num) (by norm_num))))
    (inIv_mul hc1_3 (inIv_sub hds3 hdo3) (lo := 1083 / 1000) (hi := 281 / 250)
      (by norm_num) (by norm_num))) (by norm_num) (by norm_num)
  have ha2 : InIv a2_3 (3081 / 500) (2587 / 250) := inIv_mono (inIv_add (inIv_add (inIv_add
    (inIv_mul hc1_0 (inIv_sub hhq3_i hq3_i) (lo := 8591 / 1000) (hi := 5157 / 500)
      (by norm_num) (by norm_num))
    (inIv_cmul_pos (c := 3) (by norm_num)
      (inIv_mul hc2_1 (inIv_sub hhq2_i hq2_i) (lo := -209 / 50) (hi := -3703 / 1000)
        (by norm_num) (by norm_num))))
    (inIv_cmul_pos (c := 3) (by norm_num)
      (inIv_mul hc2_2 (inIv_sub hhq1_i hq1_i) (lo := 2247 / 500) (hi := 2399 / 500)
        (by norm_num) (by norm_num))))
    (inIv_mul hc2_3 (inIv_sub hdo3 hds3) (lo := -3371 / 1000) (hi := -3251 / 1000)
      (by norm_num) (by norm_num))) (by norm_num) (by norm_num)
  have hp1a1 : InIv ((3 / 64 * P₁₁) * a1_3) (-159 / 2000) (-617 / 10000) :=
    inIv_mul (inIv_smul_pos (c := 3 / 64) (by norm_num) hp1) ha1 (by norm_num) (by norm_num)
  have hp2a2 : InIv ((1 / 64 * P₁₂) * a2_3) (237 / 2500) (1603 / 10000) :=
    inIv_mul (inIv_smul_pos (c := 1 / 64) (by norm_num) hp2) ha2 (by norm_num) (by norm_num)
  exact inIv_mono (inIv_smul_pos (c := 2) (by norm_num) (inIv_add hp1a1 hp2a2))
    (by norm_num) (by norm_num)

end Papers.arxiv_2307_01935
