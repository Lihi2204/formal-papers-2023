module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.ExpKorobovSpaces
public import Papers.arxiv_2304_14748.ExpKorobovBounds
public import Papers.arxiv_2304_14748.ExpKorobovExpBounds
public import Papers.arxiv_2304_14748.ExpKorobovExpUWT
public import Papers.arxiv_2304_14748.ExpKorobovExpWT
public import Papers.arxiv_2304_14748.ProductTractability
public import Papers.arxiv_2304_14748.AverageCaseEquiv
public import Papers.arxiv_2304_14748.MainBounds

/-!
# Exponential-Weight Korobov Tractability Theorems (Theorems 5.4–5.8)

Formalizes Theorems 5.4–5.8 from Subsection 5.2 of Geng and Wang (`arXiv:2304.14748v1`,
`main.tex:1533-1832`), completing the necessary directions of `EXP-(s, 1)-WT` (`s ≥ 1`),
`EXP-(1, t)-WT` (`0 < t < 1`), and `EXP-(s, t)-WT` (`s > 1`, `0 < t < 1`) via the product-weight
entropy engine, and assembling all average-case (`\tilde I`) and worst-case (`\mathrm{APP}`)
algebraic and exponential tractability characterizations for `ExpKorobovSpace`.

## Main declarations

* `Papers.arxiv_2304_14748.expKorobovParams_productHyp`: verification of the abstract
  product-weight hypotheses (`ProductTractability`) for `expKorobovWeight`.
* `Papers.arxiv_2304_14748.expKorobov_expSTWT_s_ge_one_t_one_iff`: full characterization of
  `EXP-(s, 1)-WT` (`s ≥ 1`) and `EXP-WT` (`a_j → ∞`).
* `Papers.arxiv_2304_14748.expKorobov_expSTWT_one_lt_one_iff`: full characterization of
  `EXP-(1, t)-WT` (`0 < t < 1`, `a_j / ln j → ∞`).
* `Papers.arxiv_2304_14748.expKorobov_expSTWT_gt_one_lt_one_iff`: full characterization of
  `EXP-(s, t)-WT` (`s > 1`, `0 < t < 1`, `j^{1 - t} a_j ω₀^{a_j} → 0`).
* `Papers.arxiv_2304_14748.thm5_3_expKorobov_worst`: Theorem 5.4.
* `Papers.arxiv_2304_14748.thm5_4_expKorobov_avg_alg`: Theorem 5.5.
* `Papers.arxiv_2304_14748.thm5_5_expKorobov_avg_exp`: Theorem 5.6.
* `Papers.arxiv_2304_14748.thm5_6_expKorobov_worst_alg`: Theorem 5.7 (`main.tex:1751-1789`).
* `Papers.arxiv_2304_14748.thm5_7_expKorobov_worst_exp`: Theorem 5.8 (`main.tex:1797-1832`).

## Source correspondence

From `main.tex` (`arXiv:2304.14748v1`, Section 5, Subsection 5.2):
* Theorem 5.4 (`main.tex:1583-1602`): `thm5_3_expKorobov_worst`.
* Theorem 5.5 (`main.tex:1645-1681`): `thm5_4_expKorobov_avg_alg`.
* Theorem 5.6 (`main.tex:1692-1740`): `thm5_5_expKorobov_avg_exp`.
* Theorem 5.7 (`main.tex:1751-1789`): `thm5_6_expKorobov_worst_alg`.
* Theorem 5.8 (`main.tex:1797-1832`): `thm5_7_expKorobov_worst_exp`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2304_14748

/-! ### 1. Product-Weight Hypothesis Verification and Scaling Equivalences -/

section ExpKorobovProductSetup

/-- Verification of all abstract product-weight hypotheses (`ProductTractability`) for
`expKorobovWeight d ω₀ a b` with `g j = ω₀ ^ a j` and `τ₀ = 1 / 2`. -/
theorem expKorobovParams_productHyp {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    let w : ℕ → ℤ → ℝ := fun j m ↦ (expKorobovUnivariateWeight ω₀ (a j) (b j) m ^ 2)⁻¹
    let g : ℕ → ℝ := fun j ↦ ω₀ ^ (a j)
    ∃ τ₀ C₀ : ℝ,
      g 0 ≤ 1 ∧ Antitone g ∧ (∀ j, 0 < g j) ∧
      (∀ j m, 0 ≤ w j m) ∧ (∀ j, w j 0 = 1) ∧ (∀ j, w j 1 = g j) ∧
      (∀ j, w j (-1) = g j) ∧ (∀ j m, m ≠ 0 → w j m ≤ g j) ∧
      0 < τ₀ ∧ τ₀ < 1 ∧
      (∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
        (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀) ∧
      (∀ d (h : Fin d → ℤ), (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j)) := by
  intro w g
  obtain ⟨b_star, hb_star, hbi⟩ := hp.b_pos_inf
  let τ₀ : ℝ := 1 / 2
  let C₀ : ℝ := 2 * (1 + tailGeomConst ω₀ (a 0 / 2) b_star)
  have hg0 : g 0 ≤ 1 := Real.rpow_le_one hp.ω₀_pos.le hp.ω₀_lt_one.le hp.a_zero_pos.le
  have hg_anti : Antitone g := fun _ _ hmn ↦
    rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le (hp.a_mono hmn)
  have hg_pos : ∀ j, 0 < g j := fun j ↦ Real.rpow_pos_of_pos hp.ω₀_pos (a j)
  have hw_eq : ∀ j m, w j m = ω₀ ^ (a j * |(m : ℝ)| ^ (b j)) := fun j m ↦ by
    dsimp [w]; exact expKorobovUnivariateWeight_inv_sq hp.ω₀_pos (a j) (b j) m
  have hw_nn : ∀ j m, 0 ≤ w j m := fun j m ↦ inv_nonneg.mpr (sq_nonneg _)
  have hw0 : ∀ j, w j 0 = 1 := fun j ↦ by
    rw [hw_eq j 0]; simp [Real.zero_rpow (hp.b_pos j).ne']
  have hw1 : ∀ j, w j 1 = g j := fun j ↦ by rw [hw_eq j 1]; simp [g]
  have hwm1 : ∀ j, w j (-1) = g j := fun j ↦ by rw [hw_eq j (-1)]; simp [g]
  have hw_le : ∀ j m, m ≠ 0 → w j m ≤ g j := fun j m hm ↦ by
    rw [hw_eq j m]; dsimp [g]
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have hpow : (1 : ℝ) ≤ |(m : ℝ)| ^ (b j) := Real.one_le_rpow hm1 (hp.b_pos j).le
    have hexp : a j ≤ a j * |(m : ℝ)| ^ (b j) := le_mul_of_one_le_right (hp.a_pos j).le hpow
    exact rpow_le_rpow_of_le_one_of_le hp.ω₀_pos hp.ω₀_lt_one.le hexp
  have hw_tau : ∀ j, Summable (fun m : ℤ ↦ w j m ^ τ₀) ∧
      (∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀) ≤ C₀ * g j ^ τ₀ := by
    intro j
    have hrpow_eq : ∀ m : ℤ, w j m ^ τ₀ = ω₀ ^ ((a j / 2) * |(m : ℝ)| ^ (b j)) := fun m ↦ by
      rw [hw_eq j m, ← Real.rpow_mul hp.ω₀_pos.le]; congr 1; dsimp [τ₀]; ring
    have hsum : Summable fun m : ℤ ↦ w j m ^ τ₀ := by
      refine (summable_expKorobovUnivariateWeight_inv_sq hp.ω₀_pos hp.ω₀_lt_one
        (half_pos (hp.a_pos j)) (hp.b_pos j)).congr fun m ↦ ?_
      rw [hrpow_eq m, expKorobovUnivariateWeight_inv_sq hp.ω₀_pos]
    have hsum0 : Summable fun m : ℤ ↦ if m = 0 then w j 0 ^ τ₀ else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ by
        simp [h] at hm
    have hne_sum : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else w j m ^ τ₀ := by
      have heq : (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else w j m ^ τ₀) =
          fun m ↦ w j m ^ τ₀ - (if m = 0 then w j 0 ^ τ₀ else 0) := funext fun m ↦ by
        split_ifs with hm <;> simp [hm]
      rw [heq]; exact hsum.sub hsum0
    have hsplit : (∑' m : ℤ, w j m ^ τ₀) =
        1 + ∑' m : ℤ, if m = 0 then (0 : ℝ) else w j m ^ τ₀ := by
      have hfun : (fun m : ℤ ↦ w j m ^ τ₀) =
          fun m ↦ (if m = 0 then w j 0 ^ τ₀ else 0) +
            (if m = 0 then (0 : ℝ) else w j m ^ τ₀) := funext fun m ↦ by
        split_ifs with hm <;> simp [hm]
      have htot := hsum0.tsum_add hne_sum
      rw [← hfun, tsum_ite_eq, hw0 j, Real.one_rpow] at htot; exact htot
    have htsum_ub := tsum_univariate_le_one_add_const hp.ω₀_pos hp.ω₀_lt_one
      (half_pos hp.a_zero_pos) hb_star (div_le_div_of_nonneg_right (hp.a_mono (Nat.zero_le j))
        zero_le_two) (hbi j)
    have htsum_eq : ∑' m : ℤ, w j m ^ τ₀ = ∑' m : ℤ, ω₀ ^ ((a j / 2) * |(m : ℝ)| ^ (b j)) :=
      tsum_congr hrpow_eq
    have hgj_eq : ω₀ ^ (a j / 2) = g j ^ τ₀ := by
      dsimp [g, τ₀]; rw [← Real.rpow_mul hp.ω₀_pos.le, mul_one_div]
    refine ⟨hsum, ?_⟩
    dsimp [C₀] at htsum_ub ⊢; rw [hgj_eq] at htsum_ub; linarith
  have hw_prod : ∀ d (h : Fin d → ℤ),
      (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ = ∏ j : Fin d, w j.1 (h j) := fun d h ↦ by
    rw [expKorobovWeight_inv_sq hp.ω₀_pos]
    calc ω₀ ^ ∑ k : Fin d, a k.1 * |(h k : ℝ)| ^ (b k.1)
        = ∏ k : Fin d, ω₀ ^ (a k.1 * |(h k : ℝ)| ^ (b k.1)) :=
          Real.rpow_sum_of_pos hp.ω₀_pos _ _
      _ = ∏ j : Fin d, w j.1 (h j) := Finset.prod_congr rfl fun j _ ↦ (hw_eq j.1 (h j)).symm
  exact ⟨τ₀, C₀, hg0, hg_anti, hg_pos, hw_nn, hw0, hw1, hwm1, hw_le, by norm_num, by norm_num,
    hw_tau, hw_prod⟩

private lemma isExpSTWT_implies_isAlgSTWT {nComp : ℕ → ℝ → ℕ} {s t : ℝ} (hs : 0 < s)
    (h : IsExpSTWT nComp s t) : IsAlgSTWT nComp s t := by
  intro δ hδ
  obtain ⟨M, hM⟩ := h δ hδ
  refine ⟨M, fun d ε hd hε hε1 hlarge ↦ ?_⟩
  have h1log_le : 1 + Real.log ε⁻¹ ≤ ε⁻¹ := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
    linarith
  have h1log_pos : 0 < 1 + Real.log ε⁻¹ := by
    linarith [Real.log_nonneg ((one_le_inv₀ hε).mpr hε1.le)]
  have hden_le : (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t ≤ ε⁻¹ ^ s + (d : ℝ) ^ t :=
    add_le_add (Real.rpow_le_rpow h1log_pos.le h1log_le hs.le) le_rfl
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hden1_pos : 0 < (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t := by positivity
  have hden2_pos : 0 < ε⁻¹ ^ s + (d : ℝ) ^ t := by positivity
  rw [abs_div, abs_of_pos hden2_pos]
  have h_orig := hM d ε hd hε hε1 hlarge
  rw [abs_div, abs_of_pos hden1_pos] at h_orig
  exact (div_le_div_of_nonneg_left (abs_nonneg _) hden1_pos hden_le).trans_lt h_orig

private lemma expKorobov_qpt_cond_iff {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    (∃ K : ℝ, ∀ d : ℕ, (1 / logPlus (d : ℝ)) *
        ∑ j : Fin d, (ω₀ ^ (a j.1)) * logPlus (ω₀ ^ (a j.1))⁻¹ ≤ K) ↔
      ∃ K : ℝ, ∀ d : ℕ, (1 / logPlus (d : ℝ)) * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1) ≤ K := by
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  let c₁ : ℝ := Real.log ω₀⁻¹
  let c₂ : ℝ := max (a 0)⁻¹ (Real.log ω₀⁻¹)
  have hc₁ : 0 < c₁ := hlogω
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (inv_pos.mpr hp.a_zero_pos) (le_max_left _ _)
  have hpt : ∀ j : ℕ,
      c₁ * (a j * ω₀ ^ (a j)) ≤ (ω₀ ^ (a j)) * logPlus (ω₀ ^ (a j))⁻¹ ∧
        (ω₀ ^ (a j)) * logPlus (ω₀ ^ (a j))⁻¹ ≤ c₂ * (a j * ω₀ ^ (a j)) := fun j ↦ by
    have hinv_log : Real.log (ω₀ ^ (a j))⁻¹ = a j * Real.log ω₀⁻¹ := by
      rw [Real.log_inv, Real.log_rpow hp.ω₀_pos,
        show Real.log ω₀ = -Real.log ω₀⁻¹ by rw [Real.log_inv, neg_neg]]; ring
    have hω_pos : 0 < ω₀ ^ (a j) := Real.rpow_pos_of_pos hp.ω₀_pos _
    have ha_ge : a 0 ≤ a j := hp.a_mono (Nat.zero_le j)
    have hlp_ge : Real.log ω₀⁻¹ * a j ≤ logPlus (ω₀ ^ (a j))⁻¹ := by
      rw [logPlus_def, hinv_log]; linarith [le_max_right (1 : ℝ) (a j * Real.log ω₀⁻¹)]
    have hlp_le : logPlus (ω₀ ^ (a j))⁻¹ ≤ c₂ * a j := by
      rw [logPlus_def, hinv_log]
      refine max_le ?_ ?_
      · calc (1 : ℝ) = (a 0)⁻¹ * a 0 := (inv_mul_cancel₀ hp.a_zero_pos.ne').symm
          _ ≤ c₂ * a j := mul_le_mul (le_max_left _ _) ha_ge hp.a_zero_pos.le hc₂.le
      · exact (mul_comm (a j) (Real.log ω₀⁻¹)).symm ▸
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hp.a_pos j).le
    refine ⟨?_, ?_⟩
    · calc c₁ * (a j * ω₀ ^ (a j)) = ω₀ ^ (a j) * (Real.log ω₀⁻¹ * a j) := by dsimp [c₁]; ring
        _ ≤ ω₀ ^ (a j) * logPlus (ω₀ ^ (a j))⁻¹ := mul_le_mul_of_nonneg_left hlp_ge hω_pos.le
    · calc ω₀ ^ (a j) * logPlus (ω₀ ^ (a j))⁻¹ ≤ ω₀ ^ (a j) * (c₂ * a j) :=
          mul_le_mul_of_nonneg_left hlp_le hω_pos.le
        _ = c₂ * (a j * ω₀ ^ (a j)) := by ring
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨max 0 K / c₁, fun d ↦ ?_⟩
    have hsum : c₁ * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1) ≤
        ∑ j : Fin d, (ω₀ ^ (a j.1)) * logPlus (ω₀ ^ (a j.1))⁻¹ := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ (hpt j.1).1
    have hmul : c₁ * ((1 / logPlus (d : ℝ)) * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1)) ≤
        (1 / logPlus (d : ℝ)) * ∑ j : Fin d, (ω₀ ^ (a j.1)) * logPlus (ω₀ ^ (a j.1))⁻¹ := by
      calc c₁ * ((1 / logPlus (d : ℝ)) * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1))
          = (1 / logPlus (d : ℝ)) * (c₁ * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1)) := by ring
        _ ≤ (1 / logPlus (d : ℝ)) * ∑ j : Fin d, (ω₀ ^ (a j.1)) * logPlus (ω₀ ^ (a j.1))⁻¹ :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (logPlus_pos (d : ℝ)).le)
    have hle := hmul.trans ((hK d).trans (le_max_right 0 K))
    rw [le_div_iff₀ hc₁, mul_comm]; exact hle
  · rintro ⟨K, hK⟩
    refine ⟨c₂ * max 0 K, fun d ↦ ?_⟩
    have hsum : ∑ j : Fin d, (ω₀ ^ (a j.1)) * logPlus (ω₀ ^ (a j.1))⁻¹ ≤
        c₂ * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ (hpt j.1).2
    have hmul : (1 / logPlus (d : ℝ)) *
          ∑ j : Fin d, (ω₀ ^ (a j.1)) * logPlus (ω₀ ^ (a j.1))⁻¹ ≤
        c₂ * ((1 / logPlus (d : ℝ)) * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1)) := by
      calc (1 / logPlus (d : ℝ)) * ∑ j : Fin d, (ω₀ ^ (a j.1)) * logPlus (ω₀ ^ (a j.1))⁻¹
          ≤ (1 / logPlus (d : ℝ)) * (c₂ * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1)) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (logPlus_pos (d : ℝ)).le)
        _ = c₂ * ((1 / logPlus (d : ℝ)) * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1)) := by ring
    exact hmul.trans (mul_le_mul_of_nonneg_left ((hK d).trans (le_max_right 0 K)) hc₂.le)

private lemma expKorobov_algSPT_cond_iff {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    ((1 : EReal) < Filter.liminf (fun j : ℕ ↦
        ((Real.log (ω₀ ^ (a j))⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop ↔
      ((1 / Real.log ω₀⁻¹ : ℝ) : EReal) < Filter.liminf (fun j : ℕ ↦
        ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
    ((1 : EReal) ≤ Filter.liminf (fun j : ℕ ↦
        ((Real.log (ω₀ ^ (a j))⁻¹ / Real.log (j : ℝ) : ℝ) : EReal)) atTop ↔
      ((1 / Real.log ω₀⁻¹ : ℝ) : EReal) ≤ Filter.liminf (fun j : ℕ ↦
        ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop) := by
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  have hlog_eq : ∀ j : ℕ, Real.log (ω₀ ^ (a j))⁻¹ = Real.log ω₀⁻¹ * a j := fun j ↦ by
    rw [Real.log_inv, Real.log_rpow hp.ω₀_pos,
      show Real.log ω₀ = -Real.log ω₀⁻¹ by rw [Real.log_inv, neg_neg]]; ring
  constructor
  · rw [ereal_one_lt_liminf_log_div_iff]
    constructor
    · rintro ⟨α, hα, hev⟩
      have hβ : 1 / Real.log ω₀⁻¹ < α / Real.log ω₀⁻¹ := by
        rw [div_lt_div_iff_of_pos_right hlogω]; exact hα
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hβ) ?_
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hev, Filter.eventually_ge_atTop 2] with j hj hj2
      have hlogj : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
      rw [hlog_eq j] at hj
      refine EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hlogj).mpr ?_)
      rw [div_mul_eq_mul_div, div_le_iff₀ hlogω]; linarith
    · intro hlim
      obtain ⟨β, hβ_gt, hβ_lim⟩ := EReal.exists_between_coe_real hlim
      have hβ : 1 / Real.log ω₀⁻¹ < β := EReal.coe_lt_coe_iff.mp hβ_gt
      have hα : 1 < β * Real.log ω₀⁻¹ := (div_lt_iff₀ hlogω).mp hβ
      refine ⟨β * Real.log ω₀⁻¹, hα, ?_⟩
      filter_upwards [Filter.eventually_lt_of_lt_liminf hβ_lim,
        Filter.eventually_ge_atTop 2] with j hj hj2
      have hlogj : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
      have hj_le : β * Real.log (j : ℝ) ≤ a j :=
        ((lt_div_iff₀ hlogj).mp (EReal.coe_lt_coe_iff.mp hj)).le
      rw [hlog_eq j]; nlinarith
  · rw [ereal_one_le_liminf_log_div_iff]
    constructor
    · intro hall
      by_contra hlt; push Not at hlt
      obtain ⟨β, hlim_lt, hβ_lt⟩ := EReal.exists_between_coe_real hlt
      have hβ : β < 1 / Real.log ω₀⁻¹ := EReal.coe_lt_coe_iff.mp hβ_lt
      have hα : β * Real.log ω₀⁻¹ < 1 := (lt_div_iff₀ hlogω).mp hβ
      have hev_le : ∀ᶠ j : ℕ in atTop, ((β : EReal)) ≤
          ((a j / Real.log (j : ℝ) : ℝ) : EReal) := by
        filter_upwards [hall (β * Real.log ω₀⁻¹) hα,
          Filter.eventually_ge_atTop 2] with j hj hj2
        have hlogj : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
        rw [hlog_eq j] at hj
        refine EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hlogj).mpr ?_)
        have hmul : (β * Real.log (j : ℝ)) * Real.log ω₀⁻¹ ≤ a j * Real.log ω₀⁻¹ := by linarith
        exact le_of_mul_le_mul_right hmul hlogω
      exact not_lt_of_ge (Filter.le_liminf_of_le (by isBoundedDefault) hev_le) hlim_lt
    · intro hlim α hα
      have hβ : α / Real.log ω₀⁻¹ < 1 / Real.log ω₀⁻¹ :=
        (div_lt_div_iff_of_pos_right hlogω).mpr hα
      have hlt_lim : ((α / Real.log ω₀⁻¹ : ℝ) : EReal) <
          Filter.liminf (fun j : ℕ ↦ ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop :=
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hβ) hlim
      filter_upwards [Filter.eventually_lt_of_lt_liminf hlt_lim,
        Filter.eventually_ge_atTop 2] with j hj hj2
      have hlogj : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
      have hj_lt : α / Real.log ω₀⁻¹ < a j / Real.log (j : ℝ) := EReal.coe_lt_coe_iff.mp hj
      have hj_le := ((lt_div_iff₀ hlogj).mp hj_lt).le
      rw [hlog_eq j]
      calc α * Real.log (j : ℝ)
          = (α / Real.log ω₀⁻¹) * Real.log (j : ℝ) * Real.log ω₀⁻¹ := by
            rw [mul_right_comm, div_mul_cancel₀ _ hlogω.ne']
        _ ≤ a j * Real.log ω₀⁻¹ := mul_le_mul_of_nonneg_right hj_le hlogω.le
        _ = Real.log ω₀⁻¹ * a j := mul_comm _ _

private lemma expKorobov_tendsto_a_iff {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    Tendsto (fun j : ℕ ↦ ω₀ ^ (a j)) atTop (𝓝 0) ↔ Tendsto a atTop atTop := by
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  constructor
  · intro hlim
    rw [Filter.tendsto_atTop]
    intro A
    have hpos : 0 < Real.exp (-(A * Real.log ω₀⁻¹)) := Real.exp_pos _
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hlim (Real.exp (-(A * Real.log ω₀⁻¹))) hpos
    refine Filter.eventually_atTop.mpr ⟨J, fun j hj ↦ ?_⟩
    have hlt := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hp.ω₀_pos _)] at hlt
    rw [Real.rpow_def_of_pos hp.ω₀_pos,
      show Real.log ω₀ = -Real.log ω₀⁻¹ by rw [Real.log_inv, neg_neg]] at hlt
    have hexp := Real.exp_lt_exp.mp hlt
    have hmul : A * Real.log ω₀⁻¹ < a j * Real.log ω₀⁻¹ := by linarith
    exact (lt_of_mul_lt_mul_right hmul hlogω.le).le
  · intro htend
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp htend ((Real.log ε⁻¹ + 1) / Real.log ω₀⁻¹))
    refine ⟨J, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hp.ω₀_pos _)]
    have ha_ge := mul_le_mul_of_nonneg_right (hJ j hj) hlogω.le
    rw [div_mul_cancel₀ _ hlogω.ne'] at ha_ge
    rw [Real.rpow_def_of_pos hp.ω₀_pos,
      show Real.log ω₀ = -Real.log ω₀⁻¹ by rw [Real.log_inv, neg_neg]]
    have hlt_exp : Real.log ε⁻¹ < Real.log ω₀⁻¹ * a j := by linarith
    have hexp_lt : Real.exp (-Real.log ω₀⁻¹ * a j) < Real.exp (Real.log ε) := by
      refine Real.exp_lt_exp.mpr ?_
      have hlog_inv : Real.log ε = -Real.log ε⁻¹ := by rw [Real.log_inv, neg_neg]
      linarith
    simpa only [Real.exp_log hε] using hexp_lt

private lemma expKorobov_stwt_lt_one_cond_iff {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {t : ℝ} :
    Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * (ω₀ ^ (a j)) * logPlus (ω₀ ^ (a j))⁻¹)
        atTop (𝓝 0) ↔
      Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) atTop (𝓝 0) := by
  have hlogω : 0 < Real.log ω₀⁻¹ := Real.log_pos ((one_lt_inv₀ hp.ω₀_pos).mpr hp.ω₀_lt_one)
  let c₁ : ℝ := Real.log ω₀⁻¹
  let c₂ : ℝ := max (a 0)⁻¹ (Real.log ω₀⁻¹)
  have hc₁ : 0 < c₁ := hlogω
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (inv_pos.mpr hp.a_zero_pos) (le_max_left _ _)
  have hpt : ∀ j : ℕ,
      c₁ * ((j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) ≤
        (j : ℝ) ^ (1 - t) * (ω₀ ^ (a j)) * logPlus (ω₀ ^ (a j))⁻¹ ∧
      (j : ℝ) ^ (1 - t) * (ω₀ ^ (a j)) * logPlus (ω₀ ^ (a j))⁻¹ ≤
        c₂ * ((j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) := fun j ↦ by
    have hinv_log : Real.log (ω₀ ^ (a j))⁻¹ = a j * Real.log ω₀⁻¹ := by
      rw [Real.log_inv, Real.log_rpow hp.ω₀_pos,
        show Real.log ω₀ = -Real.log ω₀⁻¹ by rw [Real.log_inv, neg_neg]]; ring
    have hlp_ge : Real.log ω₀⁻¹ * a j ≤ logPlus (ω₀ ^ (a j))⁻¹ := by
      rw [logPlus_def, hinv_log]; linarith [le_max_right (1 : ℝ) (a j * Real.log ω₀⁻¹)]
    have hlp_le : logPlus (ω₀ ^ (a j))⁻¹ ≤ c₂ * a j := by
      rw [logPlus_def, hinv_log]
      refine max_le ?_ ?_
      · calc (1 : ℝ) = (a 0)⁻¹ * a 0 := (inv_mul_cancel₀ hp.a_zero_pos.ne').symm
          _ ≤ c₂ * a j := mul_le_mul (le_max_left _ _) (hp.a_mono (Nat.zero_le j))
              hp.a_zero_pos.le hc₂.le
      · exact (mul_comm (a j) (Real.log ω₀⁻¹)).symm ▸
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hp.a_pos j).le
    have hfac_nn : 0 ≤ (j : ℝ) ^ (1 - t) * ω₀ ^ (a j) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_pos_of_pos hp.ω₀_pos _).le
    refine ⟨?_, ?_⟩
    · calc c₁ * ((j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) =
            (j : ℝ) ^ (1 - t) * ω₀ ^ (a j) * (Real.log ω₀⁻¹ * a j) := by dsimp [c₁]; ring
        _ ≤ (j : ℝ) ^ (1 - t) * ω₀ ^ (a j) * logPlus (ω₀ ^ (a j))⁻¹ :=
            mul_le_mul_of_nonneg_left hlp_ge hfac_nn
        _ = (j : ℝ) ^ (1 - t) * (ω₀ ^ (a j)) * logPlus (ω₀ ^ (a j))⁻¹ := by ring
    · calc (j : ℝ) ^ (1 - t) * (ω₀ ^ (a j)) * logPlus (ω₀ ^ (a j))⁻¹ ≤
            (j : ℝ) ^ (1 - t) * ω₀ ^ (a j) * (c₂ * a j) :=
            mul_le_mul_of_nonneg_left hlp_le hfac_nn
        _ = c₂ * ((j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) := by ring
  constructor
  · intro hlim
    have hdiv : Tendsto (fun j : ℕ ↦ c₁⁻¹ * ((j : ℝ) ^ (1 - t) *
        (ω₀ ^ (a j)) * logPlus (ω₀ ^ (a j))⁻¹)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun j ↦ ?_) (fun j ↦ ?_)
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hp.a_pos j).le)
        (Real.rpow_pos_of_pos hp.ω₀_pos _).le
    · rw [← inv_mul_cancel_left₀ hc₁.ne' ((j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j))]
      exact mul_le_mul_of_nonneg_left (hpt j).1 (inv_nonneg.mpr hc₁.le)
  · intro hlim
    have hmul : Tendsto (fun j : ℕ ↦ c₂ * ((j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)))
        atTop (𝓝 0) := by simpa only [mul_zero] using tendsto_const_nhds.mul hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun j ↦ ?_) (fun j ↦ ?_)
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_pos_of_pos hp.ω₀_pos _).le) (logPlus_pos _).le
    · exact (hpt j).2

end ExpKorobovProductSetup

/-! ### 2. Full Characterizations for `EXP-(s, 1)-WT`, `EXP-(1, t)-WT`, `EXP-(s, t)-WT` -/

section FullExpWTCharacterizations

private lemma expKorobov_all_alg_iff {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    let nAll : ErrorCriterion → ℕ → ℝ → ℕ := fun star d ε ↦
      let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b star d ε
    (∀ star : ErrorCriterion,
      (IsAlgSPT (nAll star) ↔
        ((1 / Real.log ω₀⁻¹ : ℝ) : EReal) <
          Filter.liminf (fun j : ℕ ↦ ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
      (IsAlgPT (nAll star) ↔
        ((1 / Real.log ω₀⁻¹ : ℝ) : EReal) <
          Filter.liminf (fun j : ℕ ↦ ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop)) ∧
    (IsAlgQPT (nAll ErrorCriterion.nor) ↔
      ∃ K : ℝ, ∀ d : ℕ, (1 / logPlus (d : ℝ)) * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1) ≤ K) ∧
    (∀ star : ErrorCriterion,
      IsAlgUWT (nAll star) ↔
        ((1 / Real.log ω₀⁻¹ : ℝ) : EReal) ≤
          Filter.liminf (fun j : ℕ ↦ ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
    (∀ star : ErrorCriterion, IsAlgWT (nAll star) ↔ Tendsto a atTop atTop) ∧
    (∀ (star : ErrorCriterion) (s t : ℝ), 0 < s → 1 < t → IsAlgSTWT (nAll star) s t) ∧
    (∀ (star : ErrorCriterion) (s : ℝ), 0 < s →
      (IsAlgSTWT (nAll star) s 1 ↔ Tendsto a atTop atTop) ∧
      (IsAlgWT (nAll star) ↔ Tendsto a atTop atTop)) ∧
    (∀ (star : ErrorCriterion) (s t : ℝ), 0 < s → 0 < t → t < 1 →
      (IsAlgSTWT (nAll star) s t ↔
        Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) atTop (𝓝 0))) := by
  intro nAll
  let _ := factExpKorobovPos hp
  let _ := factExpKorobovSum hp
  let ω : (d : ℕ) → (Fin d → ℤ) → ℝ := fun d ↦ expKorobovWeight d ω₀ a b
  let w : ℕ → ℤ → ℝ := fun j m ↦ (expKorobovUnivariateWeight ω₀ (a j) (b j) m ^ 2)⁻¹
  let g : ℕ → ℝ := fun j ↦ ω₀ ^ (a j)
  obtain ⟨τ₀, C₀, hg0, hg_anti, hg_pos, hw_nn, hw0, hw1, hwm1, hw_le, hτ0, hτ1, hw_tau, hw_prod⟩ :=
    expKorobovParams_productHyp hp
  have heq : ∀ star : ErrorCriterion, prodWorstAll ω star = nAll star := fun star ↦
    funext₂ fun d ε ↦ prodWorstAll_def ω star d ε
  have h1 := product_algSPT_pt_iff ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
    hτ0 hτ1 hw_tau hw_prod
  have h2 := product_algQPT_nor_iff ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
    hτ0 hτ1 hw_tau hw_prod
  have h3 := product_algUWT_iff ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
    hτ0 hτ1 hw_tau hw_prod
  have hcond_lim := expKorobov_algSPT_cond_iff hp
  have hcond_qpt := expKorobov_qpt_cond_iff hp
  have hcond_a := expKorobov_tendsto_a_iff hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro star
    rw [← heq star]
    cases star with
    | abs => exact ⟨h1.1.trans hcond_lim.1, h1.2.2.1.trans hcond_lim.1⟩
    | nor => exact ⟨h1.2.1.trans hcond_lim.1, h1.2.2.2.trans hcond_lim.1⟩
  · rw [← heq .nor]; exact h2.trans hcond_qpt
  · intro star
    rw [← heq star]
    cases star with
    | abs => exact h3.1.trans hcond_lim.2
    | nor => exact h3.2.trans hcond_lim.2
  · intro star
    rw [← heq star]
    have hwt := product_algWT_iff ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hτ1 hw_tau hw_prod zero_lt_one
    cases star with
    | abs => exact hwt.2.1.trans hcond_a
    | nor => exact hwt.2.2.2.trans hcond_a
  · intro star s t hs ht
    rw [← heq star]
    exact product_algSTWT_gt_one ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hτ1 hw_tau hw_prod star hs ht
  · intro star s hs
    rw [← heq star]
    have hwt := product_algWT_iff ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hτ1 hw_tau hw_prod hs
    cases star with
    | abs => exact ⟨hwt.1.trans hcond_a, hwt.2.1.trans hcond_a⟩
    | nor => exact ⟨hwt.2.2.1.trans hcond_a, hwt.2.2.2.trans hcond_a⟩
  · intro star s t hs ht0 ht1
    rw [← heq star]
    have hlt := product_algSTWT_lt_one_iff ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hτ1 hw_tau hw_prod hs ht0 ht1
    have hcond_lt := expKorobov_stwt_lt_one_cond_iff hp (t := t)
    cases star with
    | abs => exact hlt.1.trans hcond_lt
    | nor => exact hlt.2.trans hcond_lt

private lemma expKorobov_entropy_lower_bound {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    ∃ K_lo c_ent C_ent : ℝ, 0 < K_lo ∧ 0 < c_ent ∧ 0 < C_ent ∧
      ∀ d : ℕ, 1 ≤ d →
        ∑ j : Fin d, (ω₀ ^ (a j.1)) * logPlus (ω₀ ^ (a j.1))⁻¹ ≤ K_lo * logPlus (d : ℝ) ∨
        c_ent * ∑ j : Fin d, (ω₀ ^ (a j.1)) * logPlus (ω₀ ^ (a j.1))⁻¹ - C_ent ≤
          Real.log (let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
            expKorobovWorstAll ω₀ a b ErrorCriterion.nor d (1 / 2) : ℝ) := by
  let _ := factExpKorobovPos hp
  let _ := factExpKorobovSum hp
  let ω : (d : ℕ) → (Fin d → ℤ) → ℝ := fun d ↦ expKorobovWeight d ω₀ a b
  let w : ℕ → ℤ → ℝ := fun j m ↦ (expKorobovUnivariateWeight ω₀ (a j) (b j) m ^ 2)⁻¹
  let g : ℕ → ℝ := fun j ↦ ω₀ ^ (a j)
  obtain ⟨τ₀, C₀, hg0, hg_anti, hg_pos, hw_nn, hw0, hw1, hwm1, hw_le, hτ0, hτ1, hw_tau, hw_prod⟩ :=
    expKorobovParams_productHyp hp
  obtain ⟨K_lo, c_ent, C_ent, hK_lo, hc_ent, hC_ent, hent⟩ :=
    product_entropy_lower_bound ω w g τ₀ C₀ hg0 hg_anti hg_pos hw_nn hw0 hw1 hwm1 hw_le
      hτ0 hτ1 hw_tau hw_prod
  refine ⟨K_lo, c_ent, C_ent, hK_lo, hc_ent, hC_ent, fun d hd ↦ ?_⟩
  simpa only [prodWorstAll_def] using hent d hd

private lemma expKorobov_tendsto_a_of_expSTWT_nor {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {s' : ℝ} (hs' : 0 < s')
    (hstwt : IsExpSTWT (fun d ε ↦
      let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε) s' 1) :
    Tendsto a atTop atTop :=
  ((expKorobov_all_alg_iff hp).2.2.2.2.2.1 .nor s' hs').1.mp
    (isExpSTWT_implies_isAlgSTWT hs' hstwt)

/-- **Theorem 5.4 (Part 2) / Theorem 5.6 (Part 4)**: for `s ≥ 1`, `ExpKorobovSpace d ω₀ a b`
is `EXP-(s, 1)-WT` and `EXP-WT` (under `abs` or `nor`) iff `a_j → ∞`. -/
theorem expKorobov_expSTWT_s_ge_one_t_one_iff {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {s : ℝ} (hs : 1 ≤ s) :
    let nAll : ErrorCriterion → ℕ → ℝ → ℕ := fun star d ε ↦
      let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b star d ε
    (IsExpSTWT (nAll .abs) s 1 ↔ Tendsto a atTop atTop) ∧
    (IsExpWT (nAll .abs) ↔ Tendsto a atTop atTop) ∧
    (IsExpSTWT (nAll .nor) s 1 ↔ Tendsto a atTop atTop) ∧
    (IsExpWT (nAll .nor) ↔ Tendsto a atTop atTop) := by
  intro nAll
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun h ↦ expKorobov_tendsto_a_of_expSTWT_nor hp (lt_of_lt_of_le zero_lt_one hs)
      (expKorobov_expSTWT_nor_of_abs hp h),
      fun ht ↦ (expKorobov_expSTWT_s_ge_one_t_one_of_tendsto hp hs ht).2.2.1⟩
  · exact ⟨fun h ↦ expKorobov_tendsto_a_of_expSTWT_nor hp zero_lt_one
      (expKorobov_expSTWT_nor_of_abs hp h),
      fun ht ↦ (expKorobov_expSTWT_s_ge_one_t_one_of_tendsto hp hs ht).1⟩
  · exact ⟨expKorobov_tendsto_a_of_expSTWT_nor hp (lt_of_lt_of_le zero_lt_one hs),
      fun ht ↦ (expKorobov_expSTWT_s_ge_one_t_one_of_tendsto hp hs ht).2.2.2⟩
  · exact ⟨expKorobov_tendsto_a_of_expSTWT_nor hp zero_lt_one,
      fun ht ↦ (expKorobov_expSTWT_s_ge_one_t_one_of_tendsto hp hs ht).2.1⟩

/-- **Theorem 5.6 (Part 6) / Theorem 5.8 (Part 4)**: for `0 < t < 1`,
`ExpKorobovSpace d ω₀ a b` is `EXP-(1, t)-WT` (under `abs` or `nor`) iff `a_j / ln j → ∞`. -/
theorem expKorobov_expSTWT_one_lt_one_iff {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let nAll : ErrorCriterion → ℕ → ℝ → ℕ := fun star d ε ↦
      let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b star d ε
    let P : Prop := Tendsto (fun j : ℕ ↦ a j / Real.log (j : ℝ)) atTop atTop
    (IsExpSTWT (nAll .abs) 1 t ↔ P) ∧ (IsExpSTWT (nAll .nor) 1 t ↔ P) := by
  intro nAll P
  let g : ℕ → ℝ := fun j ↦ ω₀ ^ (a j)
  have hg_pos : ∀ j : ℕ, 0 < g j := fun j ↦ Real.rpow_pos_of_pos hp.ω₀_pos (a j)
  have hnec : IsExpSTWT (nAll .nor) 1 t → P := by
    intro hSTWT; by_contra hnot
    dsimp only [P] at hnot
    rw [Filter.tendsto_atTop, not_forall] at hnot
    obtain ⟨K₀, hK₀_not⟩ := hnot
    rw [Filter.not_eventually] at hK₀_not
    have hK₀ : ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ a j / Real.log (j : ℝ) < K₀ := by
      simpa only [Filter.frequently_atTop, not_le] using hK₀_not
    let K : ℝ := max 1 K₀
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let u : ℝ := (t + 1) / 2
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hu_gt_t : t < u := by dsimp [u]; linarith
    obtain ⟨K_lo, c_ent, C_ent, hK_lo, hc_ent, hC_ent, hent⟩ :=
      expKorobov_entropy_lower_bound hp
    have hfreq_a : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ a (d - 1) ≤ K * Real.log (d : ℝ) := fun N ↦ by
      obtain ⟨j, hjN, hj_lt⟩ := hK₀ (max 2 N)
      refine ⟨j + 1, by omega, ?_⟩
      have hj_pos : (0 : ℝ) < Real.log (j : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < j))
      have ha_le_j : a j ≤ K * Real.log (j : ℝ) :=
        ((div_lt_iff₀ hj_pos).mp (lt_of_lt_of_le hj_lt (le_max_right _ _))).le
      have hlog_le : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < j)) (by exact_mod_cast Nat.le_succ j)
      rw [Nat.add_sub_cancel]
      exact ha_le_j.trans (mul_le_mul_of_nonneg_left hlog_le hK_pos.le)
    by_cases hcase2 : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ a (d - 1) ≤ K * Real.log (d : ℝ) ∧
        ∑ j : Fin d, ω₀ ^ (a j.1) ≤ (Nat.floor ((d : ℝ) ^ u) : ℝ)
    · exact expKorobov_expSTWT_one_lt_one_case2_contra hp ht0 ht1 hSTWT
        ⟨K, hK_pos, fun N ↦ hcase2 N⟩
    · push Not at hcase2
      obtain ⟨N₀, hN₀⟩ := hcase2
      obtain ⟨M, hM⟩ := hSTWT 1 zero_lt_one
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      let C_thr : ℝ := max (4 * K_lo * (1 + t⁻¹) + 1)
        (4 * (1 + Real.log 2 + 1 + C_ent) / c_ent + 1)
      have hC_thr_pos : 0 < C_thr := by positivity
      let D_min : ℕ := max (max N₀ 4) (max (Nat.ceil M)
        (max (Nat.ceil (C_thr ^ (u - t)⁻¹)) (Nat.ceil ((8 : ℝ) ^ u⁻¹))))
      obtain ⟨d, hd_ge, ha_d⟩ := hfreq_a D_min
      have hd_gt_fl : (Nat.floor ((d : ℝ) ^ u) : ℝ) < ∑ j : Fin d, ω₀ ^ (a j.1) :=
        hN₀ d (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hd_ge)) ha_d
      have hd4 : 4 ≤ d := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hd_ge)
      have hd1 : 1 ≤ d := by omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hd_M : M ≤ (1 / 2 : ℝ)⁻¹ + (d : ℝ) := by
        have hM_d : M ≤ (d : ℝ) := (Nat.le_ceil M).trans
          (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd_ge)))
        linarith
      have hfl_gt : (d : ℝ) ^ u - 1 < ∑ j : Fin d, ω₀ ^ (a j.1) :=
        (by linarith [Nat.lt_floor_add_one ((d : ℝ) ^ u)] : (d : ℝ) ^ u - 1 <
          (Nat.floor ((d : ℝ) ^ u) : ℝ)).trans hd_gt_fl
      have hdu_ge8 : (8 : ℝ) ≤ (d : ℝ) ^ u := by
        have hceil := Nat.le_ceil ((8 : ℝ) ^ u⁻¹)
        have hle_d : Nat.ceil ((8 : ℝ) ^ u⁻¹) ≤ d :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hd_ge))
        simpa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8), inv_mul_cancel₀ hu_pos.ne'] using
          Real.rpow_le_rpow (by positivity) (hceil.trans (Nat.cast_le.mpr hle_d)) hu_pos.le
      have hsum_ge : (d : ℝ) ^ u / 2 ≤ ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ := by
        have h1 : (d : ℝ) ^ u / 2 ≤ ∑ j : Fin d, g j.1 := by dsimp [g]; linarith
        exact h1.trans (Finset.sum_le_sum fun j _ ↦
          le_mul_of_one_le_right (hg_pos j.1).le (one_le_logPlus _))
      have hut_pos : 0 < u - t := sub_pos.mpr hu_gt_t
      have hdut_ge : C_thr ≤ (d : ℝ) ^ (u - t) := by
        have hceil := Nat.le_ceil (C_thr ^ (u - t)⁻¹)
        have hle_d : Nat.ceil (C_thr ^ (u - t)⁻¹) ≤ d :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hd_ge))
        simpa [← Real.rpow_mul hC_thr_pos.le, inv_mul_cancel₀ hut_pos.ne'] using
          Real.rpow_le_rpow (by positivity) (hceil.trans (Nat.cast_le.mpr hle_d)) hut_pos.le
      have hdu_eq : (d : ℝ) ^ u = (d : ℝ) ^ (u - t) * (d : ℝ) ^ t := by
        rw [← Real.rpow_add hd_pos]; congr 1; ring
      have hdt_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ t := Real.one_le_rpow hd_ge1 ht0.le
      have hlp_le : logPlus (d : ℝ) ≤ (1 + t⁻¹) * (d : ℝ) ^ t := by
        have hlog_le : Real.log (d : ℝ) ≤ t⁻¹ * (d : ℝ) ^ t := log_le_inv_mul_rpow hd_ge1 ht0
        rw [logPlus_def]; refine max_le ?_ ?_
        · calc (1 : ℝ) ≤ 1 * (d : ℝ) ^ t := by linarith
            _ ≤ (1 + t⁻¹) * (d : ℝ) ^ t :=
                mul_le_mul_of_nonneg_right (by linarith [inv_pos.mpr ht0]) (by positivity)
        · exact hlog_le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have hdu_big1 : 4 * K_lo * (1 + t⁻¹) * (d : ℝ) ^ t < (d : ℝ) ^ u := by
        have h0 : 4 * K_lo * (1 + t⁻¹) < C_thr := by
          dsimp only [C_thr]
          linarith [le_max_left (4 * K_lo * (1 + t⁻¹) + 1)
            (4 * (1 + Real.log 2 + 1 + C_ent) / c_ent + 1)]
        have h1 : 4 * K_lo * (1 + t⁻¹) < (d : ℝ) ^ (u - t) := h0.trans_le hdut_ge
        calc 4 * K_lo * (1 + t⁻¹) * (d : ℝ) ^ t
            < (d : ℝ) ^ (u - t) * (d : ℝ) ^ t := mul_lt_mul_of_pos_right h1 (by positivity)
          _ = (d : ℝ) ^ u := hdu_eq.symm
      have hnot_first : K_lo * logPlus (d : ℝ) < ∑ j : Fin d, g j.1 * logPlus (g j.1)⁻¹ := by
        have h1 : K_lo * logPlus (d : ℝ) ≤ K_lo * ((1 + t⁻¹) * (d : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left hlp_le hK_lo.le
        linarith
      have hright := (hent d hd1).resolve_left (not_le_of_gt hnot_first)
      have hdu_big2 : (4 * (1 + Real.log 2 + 1 + C_ent) / c_ent) * (d : ℝ) ^ t < (d : ℝ) ^ u := by
        have h0 : 4 * (1 + Real.log 2 + 1 + C_ent) / c_ent < C_thr := by
          dsimp only [C_thr]
          linarith [le_max_right (4 * K_lo * (1 + t⁻¹) + 1)
            (4 * (1 + Real.log 2 + 1 + C_ent) / c_ent + 1)]
        have h1 : 4 * (1 + Real.log 2 + 1 + C_ent) / c_ent < (d : ℝ) ^ (u - t) :=
          h0.trans_le hdut_ge
        calc (4 * (1 + Real.log 2 + 1 + C_ent) / c_ent) * (d : ℝ) ^ t
            < (d : ℝ) ^ (u - t) * (d : ℝ) ^ t := mul_lt_mul_of_pos_right h1 (by positivity)
          _ = (d : ℝ) ^ u := hdu_eq.symm
      have hmul_c : 2 * (1 + Real.log 2 + 1 + C_ent) * (d : ℝ) ^ t < c_ent * ((d : ℝ) ^ u / 2) := by
        have h1 := mul_lt_mul_of_pos_left hdu_big2 (half_pos hc_ent)
        rw [show (c_ent / 2) * ((4 * (1 + Real.log 2 + 1 + C_ent) / c_ent) * (d : ℝ) ^ t) =
            2 * (1 + Real.log 2 + 1 + C_ent) * (d : ℝ) ^ t by
          field_simp; ring] at h1
        linarith
      have hden_eq : (1 + Real.log (1 / 2 : ℝ)⁻¹) ^ (1 : ℝ) + (d : ℝ) ^ t =
          (1 + Real.log 2) + (d : ℝ) ^ t := by rw [Real.rpow_one, one_div, inv_inv]
      have hlog_n_gt : (1 + Real.log (1 / 2 : ℝ)⁻¹) ^ (1 : ℝ) + (d : ℝ) ^ t <
          Real.log (nAll .nor d (1 / 2) : ℝ) := by
        rw [hden_eq]
        have h2 : 1 + Real.log 2 + (d : ℝ) ^ t ≤
            (1 + Real.log 2 + 1) * (d : ℝ) ^ t := by nlinarith
        have h3 : (1 + Real.log 2 + 1 + C_ent) * (d : ℝ) ^ t ≤
            2 * (1 + Real.log 2 + 1 + C_ent) * (d : ℝ) ^ t := by nlinarith
        have h4 : C_ent ≤ C_ent * (d : ℝ) ^ t := le_mul_of_one_le_right hC_ent.le hdt_ge1
        change _ < Real.log (let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
          expKorobovWorstAll ω₀ a b ErrorCriterion.nor d (1 / 2) : ℝ)
        dsimp [g] at hright hsum_ge
        linarith [mul_le_mul_of_nonneg_left hsum_ge hc_ent.le]
      have h_ub := hM d (1 / 2) hd1 (by norm_num) (by norm_num) hd_M
      have hden_pos : 0 < (1 + Real.log (1 / 2 : ℝ)⁻¹) ^ (1 : ℝ) + (d : ℝ) ^ t := by
        rw [hden_eq]; positivity
      have hdiv_lt := (div_lt_one hden_pos).mp ((le_abs_self _).trans_lt h_ub)
      linarith
  exact ⟨⟨fun h ↦ hnec (expKorobov_expSTWT_nor_of_abs hp h),
    fun ht ↦ (expKorobov_expSTWT_one_lt_one_of_tendsto hp ht0 ht1 ht).1⟩,
    ⟨hnec, fun ht ↦ (expKorobov_expSTWT_one_lt_one_of_tendsto hp ht0 ht1 ht).2⟩⟩

private lemma expKorobov_stwt_lt_one_cond_of_expSTWT_nor {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {s t : ℝ} (hs : 1 < s) (ht0 : 0 < t) (ht1 : t < 1)
    (hSTWT : IsExpSTWT (fun d ε ↦
      let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b ErrorCriterion.nor d ε) s t) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) atTop (𝓝 0) :=
  ((expKorobov_all_alg_iff hp).2.2.2.2.2.2 .nor s t (zero_lt_one.trans hs) ht0 ht1).mp
    (isExpSTWT_implies_isAlgSTWT (zero_lt_one.trans hs) hSTWT)

/-- **Theorem 5.6 (Part 7) / Theorem 5.8 (Part 5)**: for `s > 1` and `0 < t < 1`,
`ExpKorobovSpace d ω₀ a b` is `EXP-(s, t)-WT` (under `abs` or `nor`) iff
`j^{1 - t} a_j ω₀^{a_j} → 0`. -/
theorem expKorobov_expSTWT_gt_one_lt_one_iff {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) {s t : ℝ} (hs : 1 < s) (ht0 : 0 < t) (ht1 : t < 1) :
    let nAll : ErrorCriterion → ℕ → ℝ → ℕ := fun star d ε ↦
      let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
      expKorobovWorstAll ω₀ a b star d ε
    let P : Prop := Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) atTop (𝓝 0)
    (IsExpSTWT (nAll .abs) s t ↔ P) ∧ (IsExpSTWT (nAll .nor) s t ↔ P) := by
  intro nAll P
  have hnec : IsExpSTWT (nAll .nor) s t → P :=
    expKorobov_stwt_lt_one_cond_of_expSTWT_nor hp hs ht0 ht1
  exact ⟨⟨fun h ↦ hnec (expKorobov_expSTWT_nor_of_abs hp h),
    fun ht ↦ (expKorobov_expSTWT_gt_one_lt_one_of_tendsto hp hs ht0 ht1 ht).1⟩,
    ⟨hnec, fun ht ↦ (expKorobov_expSTWT_gt_one_lt_one_of_tendsto hp hs ht0 ht1 ht).2⟩⟩

end FullExpWTCharacterizations

/-! ### 3. Theorems 5.4, 5.5, 5.6, 5.7, and 5.8 -/

section Theorems53To57

/-- Worst-case information complexity $n^\star(\varepsilon, \mathrm{APP}_{\infty, d}; \Lambda)$
for `ExpKorobovSpace d ω₀ a b` (`IsExpKorobovParams ω₀ a b`). -/
noncomputable abbrev expKorobovWorst {ω₀ : ℝ} {a b : ℕ → ℝ} (hp : IsExpKorobovParams ω₀ a b)
    (Λ : InfoClass) (star : ErrorCriterion) (d : ℕ) (ε : ℝ) : ℕ :=
  let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
  infoComplexity
    (fun n ↦ minWorstCaseErr ℂ (ExpKorobovSpace d ω₀ a b) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b)) n Λ)
    star (initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))) ε

/-- **Theorem 5.4 (`main.tex:1583-1602`)**: for the worst-case $L_\infty$
approximation problem $\mathrm{APP} = \{\mathrm{APP}_{\infty, d}\}_{d \ge 1}$ over
`ExpKorobovSpace d ω₀ a b` (`IsExpKorobovParams ω₀ a b`) with $\Lambda^{\mathrm{all}}$ or
$\Lambda^{\mathrm{std}}$ under `abs` or `nor`:
1. `EXP-SPT` iff `EXP-PT` iff `Summable (fun j ↦ (b j)⁻¹)` and
   `0 < liminf_{j → ∞} (ln a_j) / j`.
2. For `s ≥ 1`, `EXP-(s, 1)-WT` iff `EXP-WT` iff `a_j → ∞`. -/
theorem thm5_3_expKorobov_worst {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    let nWorst := expKorobovWorst hp
    let P₁ : Prop := Summable (fun j : ℕ ↦ (b j)⁻¹) ∧
      (0 : EReal) < Filter.liminf (fun j : ℕ ↦ ((Real.log (a j) / (j : ℝ) : ℝ) : EReal)) atTop
    (∀ (Λ : InfoClass) (star : ErrorCriterion),
      (IsExpSPT (nWorst Λ star) ↔ P₁) ∧ (IsExpPT (nWorst Λ star) ↔ P₁)) ∧
    (∀ (Λ : InfoClass) (star : ErrorCriterion) (s : ℝ), 1 ≤ s →
      (IsExpSTWT (nWorst Λ star) s 1 ↔ Tendsto a atTop atTop) ∧
      (IsExpWT (nWorst Λ star) ↔ Tendsto a atTop atTop)) := by
  intro nWorst P₁
  let _ := factExpKorobovPos hp
  let _ := factExpKorobovSum hp
  let ω : (d : ℕ) → (Fin d → ℤ) → ℝ := fun d ↦ expKorobovWeight d ω₀ a b
  have h1 := expKorobov_expSPT_pt_iff hp
  let nAll : ErrorCriterion → ℕ → ℝ → ℕ := fun s d ε ↦
    let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
    expKorobovWorstAll ω₀ a b s d ε
  have heq_all_std : ∀ (Λ : InfoClass) (star : ErrorCriterion),
      (IsExpSPT (nWorst Λ star) ↔ IsExpSPT (nAll star)) ∧
      (IsExpPT (nWorst Λ star) ↔ IsExpPT (nAll star)) ∧
      (IsExpWT (nWorst Λ star) ↔ IsExpWT (nAll star)) ∧
      (∀ s t : ℝ, 0 < s → 0 < t →
        (IsExpSTWT (nWorst Λ star) s t ↔ IsExpSTWT (nAll star) s t)) := by
    intro Λ star
    have hdef : nAll star = nWorst .all star := rfl
    rw [hdef]
    cases Λ with
    | all => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, fun _ _ _ _ ↦ Iff.rfl⟩
    | std =>
      have h24 := thm2_4_periodic_tractability star ω
      exact ⟨h24.2.2.2.2.2.2.1.symm, h24.2.2.2.2.2.2.2.1.symm,
        h24.2.2.2.2.2.2.2.2.2.1.symm,
        fun s t hs ht ↦ (h24.2.2.2.2.2.2.2.2.2.2.1 s t hs ht).symm⟩
  refine ⟨fun Λ star ↦ ?_, fun Λ star s hs ↦ ?_⟩
  · cases star with
    | abs => exact ⟨(heq_all_std Λ .abs).1.trans h1.1, (heq_all_std Λ .abs).2.1.trans h1.2.2.1⟩
    | nor => exact ⟨(heq_all_std Λ .nor).1.trans h1.2.1, (heq_all_std Λ .nor).2.1.trans h1.2.2.2.1⟩
  · have h2 := expKorobov_expSTWT_s_ge_one_t_one_iff hp hs
    cases star with
    | abs => exact ⟨((heq_all_std Λ .abs).2.2.2 s 1 (by linarith) zero_lt_one).trans h2.1,
        (heq_all_std Λ .abs).2.2.1.trans h2.2.1⟩
    | nor => exact ⟨((heq_all_std Λ .nor).2.2.2 s 1 (by linarith) zero_lt_one).trans h2.2.2.1,
        (heq_all_std Λ .nor).2.2.1.trans h2.2.2.2⟩

/-- **Theorem 5.5 (`main.tex:1645-1681`)**: algebraic tractability of
average-case $L_2$ approximation $\tilde I = \{\tilde I_d\}_{d \ge 1}$ on $C([0,1]^d, \mathbb{R})$
with covariance kernel $K_{d, \mathbf{a}, \mathbf{b}}$ (`IsExpKorobovParams ω₀ a b`) for
$\Lambda^{\mathrm{all}}$ (Parts 1–7). -/
theorem thm5_4_expKorobov_avg_alg {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    let nAvg : ErrorCriterion → ℕ → ℝ → ℕ := fun star d ε ↦
      if 1 ≤ d then
        let _ := factExpKorobovSum hp d
        avgInfoComplexity d
          (periodicGaussianMeasure d (expKorobovWeight d ω₀ a b)
            (expKorobovWeight_holder_summable hp d))
          star ε
      else 0
    (∀ star : ErrorCriterion,
      (IsAlgSPT (nAvg star) ↔
        ((1 / Real.log ω₀⁻¹ : ℝ) : EReal) <
          Filter.liminf (fun j : ℕ ↦ ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
      (IsAlgPT (nAvg star) ↔
        ((1 / Real.log ω₀⁻¹ : ℝ) : EReal) <
          Filter.liminf (fun j : ℕ ↦ ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop)) ∧
    (IsAlgQPT (nAvg ErrorCriterion.nor) ↔
      ∃ K : ℝ, ∀ d : ℕ, (1 / logPlus (d : ℝ)) * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1) ≤ K) ∧
    (∀ star : ErrorCriterion,
      IsAlgUWT (nAvg star) ↔
        ((1 / Real.log ω₀⁻¹ : ℝ) : EReal) ≤
          Filter.liminf (fun j : ℕ ↦ ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
    (∀ star : ErrorCriterion, IsAlgWT (nAvg star) ↔ Tendsto a atTop atTop) ∧
    (∀ (star : ErrorCriterion) (s t : ℝ), 0 < s → 1 < t → IsAlgSTWT (nAvg star) s t) ∧
    (∀ (star : ErrorCriterion) (s : ℝ), 0 < s →
      (IsAlgSTWT (nAvg star) s 1 ↔ Tendsto a atTop atTop) ∧
      (IsAlgWT (nAvg star) ↔ Tendsto a atTop atTop)) ∧
    (∀ (star : ErrorCriterion) (s t : ℝ), 0 < s → 0 < t → t < 1 →
      (IsAlgSTWT (nAvg star) s t ↔
        Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) atTop (𝓝 0))) := by
  intro nAvg
  let _ := factExpKorobovPos hp
  let _ := factExpKorobovSum hp
  let ω : (d : ℕ) → (Fin d → ℤ) → ℝ := fun d ↦ expKorobovWeight d ω₀ a b
  let nAll : ErrorCriterion → ℕ → ℝ → ℕ := fun star d ε ↦
    let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
    expKorobovWorstAll ω₀ a b star d ε
  have heq : ∀ star : ErrorCriterion,
      (IsAlgSPT (nAvg star) ↔ IsAlgSPT (nAll star)) ∧
      (IsAlgPT (nAvg star) ↔ IsAlgPT (nAll star)) ∧
      (IsAlgQPT (nAvg star) ↔ IsAlgQPT (nAll star)) ∧
      (IsAlgWT (nAvg star) ↔ IsAlgWT (nAll star)) ∧
      (∀ s t : ℝ, 0 < s → 0 < t →
        (IsAlgSTWT (nAvg star) s t ↔ IsAlgSTWT (nAll star) s t)) ∧
      (IsAlgUWT (nAvg star) ↔ IsAlgUWT (nAll star)) := fun star ↦ by
    have h := avgCase_tractability_iff_worstCase_all star ω
      (fun d ↦ expKorobovWeight_symm d ω₀ a b)
      (fun d ↦ expKorobovWeight_holder_summable hp d)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hall := expKorobov_all_alg_iff hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro star
    exact ⟨(heq star).1.trans (hall.1 star).1, (heq star).2.1.trans (hall.1 star).2⟩
  · exact (heq .nor).2.2.1.trans hall.2.1
  · intro star; exact (heq star).2.2.2.2.2.trans (hall.2.2.1 star)
  · intro star; exact (heq star).2.2.2.1.trans (hall.2.2.2.1 star)
  · intro star s t hs ht
    exact ((heq star).2.2.2.2.1 s t hs (zero_lt_one.trans ht)).mpr (hall.2.2.2.2.1 star s t hs ht)
  · intro star s hs
    exact ⟨((heq star).2.2.2.2.1 s 1 hs zero_lt_one).trans (hall.2.2.2.2.2.1 star s hs).1,
      (heq star).2.2.2.1.trans (hall.2.2.2.2.2.1 star s hs).2⟩
  · intro star s t hs ht0 ht1
    exact ((heq star).2.2.2.2.1 s t hs ht0).trans (hall.2.2.2.2.2.2 star s t hs ht0 ht1)

/-- **Theorem 5.6 (`main.tex:1692-1740`)**: exponential tractability of
average-case $L_2$ approximation $\tilde I = \{\tilde I_d\}_{d \ge 1}$ on $C([0,1]^d, \mathbb{R})$
with covariance kernel $K_{d, \mathbf{a}, \mathbf{b}}$ (`IsExpKorobovParams ω₀ a b`) for
$\Lambda^{\mathrm{all}}$ under `abs` or `nor` (Parts 1–7). -/
theorem thm5_5_expKorobov_avg_exp {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (star : ErrorCriterion) :
    let nAvg : ℕ → ℝ → ℕ := fun d ε ↦
      if 1 ≤ d then
        let _ := factExpKorobovSum hp d
        avgInfoComplexity d
          (periodicGaussianMeasure d (expKorobovWeight d ω₀ a b)
            (expKorobovWeight_holder_summable hp d))
          star ε
      else 0
    let P₁ : Prop := Summable (fun j : ℕ ↦ (b j)⁻¹) ∧
      (0 : EReal) < Filter.liminf (fun j : ℕ ↦ ((Real.log (a j) / (j : ℝ) : ℝ) : EReal)) atTop
    (IsExpSPT nAvg ↔ P₁) ∧
    (IsExpPT nAvg ↔ P₁) ∧
    (IsExpUWT nAvg ↔
      Tendsto (fun j : ℕ ↦ Real.log (a j) / Real.log (j : ℝ)) atTop atTop) ∧
    (∀ s t : ℝ, 0 < s → 1 < t → IsExpSTWT nAvg s t) ∧
    (∀ s : ℝ, 1 ≤ s →
      (IsExpSTWT nAvg s 1 ↔ Tendsto a atTop atTop) ∧
      (IsExpWT nAvg ↔ Tendsto a atTop atTop)) ∧
    (∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t ≤ 1 →
      (IsExpSTWT nAvg s t ↔ Tendsto (fun j : ℕ ↦ a j / (j : ℝ) ^ ((1 - s) / s)) atTop atTop)) ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      (IsExpSTWT nAvg 1 t ↔ Tendsto (fun j : ℕ ↦ a j / Real.log (j : ℝ)) atTop atTop)) ∧
    (∀ s t : ℝ, 1 < s → 0 < t → t < 1 →
      (IsExpSTWT nAvg s t ↔
        Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) atTop (𝓝 0))) := by
  intro nAvg P₁
  let _ := factExpKorobovPos hp
  let _ := factExpKorobovSum hp
  let ω : (d : ℕ) → (Fin d → ℤ) → ℝ := fun d ↦ expKorobovWeight d ω₀ a b
  have h := avgCase_tractability_iff_worstCase_all star ω
    (fun d ↦ expKorobovWeight_symm d ω₀ a b)
    (fun d ↦ expKorobovWeight_holder_summable hp d)
  let nAll : ErrorCriterion → ℕ → ℝ → ℕ := fun s d ε ↦
    let _ := factExpKorobovPos hp d; let _ := factExpKorobovSum hp d
    expKorobovWorstAll ω₀ a b s d ε
  have hdef : ∀ s : ErrorCriterion, nAll s = fun d ε ↦
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (ω d)) n InfoClass.all)
        s (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε := fun _ ↦ rfl
  rw [← hdef star] at h
  have h1 := expKorobov_expSPT_pt_iff hp
  have h2 := expKorobov_expUWT_iff hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases star with
    | abs => exact h.2.2.2.2.2.2.1.trans h1.1
    | nor => exact h.2.2.2.2.2.2.1.trans h1.2.1
  · cases star with
    | abs => exact h.2.2.2.2.2.2.2.1.trans h1.2.2.1
    | nor => exact h.2.2.2.2.2.2.2.1.trans h1.2.2.2.1
  · cases star with
    | abs => exact h.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.1
    | nor => exact h.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2
  · intro s t hs ht
    exact (h.2.2.2.2.2.2.2.2.2.2.1 s t hs (zero_lt_one.trans ht)).mpr
      (expKorobov_expSTWT_gt_one hp star hs ht)
  · intro s hs
    have h4 := expKorobov_expSTWT_s_ge_one_t_one_iff hp hs
    cases star with
    | abs => exact ⟨(h.2.2.2.2.2.2.2.2.2.2.1 s 1 (by linarith) zero_lt_one).trans h4.1,
        h.2.2.2.2.2.2.2.2.2.1.trans h4.2.1⟩
    | nor => exact ⟨(h.2.2.2.2.2.2.2.2.2.2.1 s 1 (by linarith) zero_lt_one).trans h4.2.2.1,
        h.2.2.2.2.2.2.2.2.2.1.trans h4.2.2.2⟩
  · intro s t hs0 hs1 ht0 ht1
    have h5 := expKorobov_expSTWT_lt_one_s_le_one_t_iff hp hs0 hs1 ht0 ht1
    cases star with
    | abs => exact (h.2.2.2.2.2.2.2.2.2.2.1 s t hs0 ht0).trans h5.1
    | nor => exact (h.2.2.2.2.2.2.2.2.2.2.1 s t hs0 ht0).trans h5.2
  · intro t ht0 ht1
    have h6 := expKorobov_expSTWT_one_lt_one_iff hp ht0 ht1
    cases star with
    | abs => exact (h.2.2.2.2.2.2.2.2.2.2.1 1 t zero_lt_one ht0).trans h6.1
    | nor => exact (h.2.2.2.2.2.2.2.2.2.2.1 1 t zero_lt_one ht0).trans h6.2
  · intro s t hs ht0 ht1
    have h7 := expKorobov_expSTWT_gt_one_lt_one_iff hp hs ht0 ht1
    cases star with
    | abs => exact (h.2.2.2.2.2.2.2.2.2.2.1 s t (zero_lt_one.trans hs) ht0).trans h7.1
    | nor => exact (h.2.2.2.2.2.2.2.2.2.2.1 s t (zero_lt_one.trans hs) ht0).trans h7.2

/-- **Theorem 5.7 (`main.tex:1751-1789`)**: algebraic tractability of worst-case $L_\infty$
approximation $\mathrm{APP} = \{\mathrm{APP}_{\infty, d}\}_{d \ge 1}$ over
`ExpKorobovSpace d ω₀ a b` (`IsExpKorobovParams ω₀ a b`) for both $\Lambda^{\mathrm{std}}$ and
$\Lambda^{\mathrm{all}}$ (Parts 1–6). -/
theorem thm5_6_expKorobov_worst_alg {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) :
    let nWorst := expKorobovWorst hp
    (∀ (Λ : InfoClass) (star : ErrorCriterion),
      (IsAlgSPT (nWorst Λ star) ↔
        ((1 / Real.log ω₀⁻¹ : ℝ) : EReal) <
          Filter.liminf (fun j : ℕ ↦ ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
      (IsAlgPT (nWorst Λ star) ↔
        ((1 / Real.log ω₀⁻¹ : ℝ) : EReal) <
          Filter.liminf (fun j : ℕ ↦ ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop)) ∧
    (∀ Λ : InfoClass, IsAlgQPT (nWorst Λ ErrorCriterion.nor) ↔
      ∃ K : ℝ, ∀ d : ℕ, (1 / logPlus (d : ℝ)) * ∑ j : Fin d, a j.1 * ω₀ ^ (a j.1) ≤ K) ∧
    (∀ (Λ : InfoClass) (star : ErrorCriterion),
      IsAlgUWT (nWorst Λ star) ↔
        ((1 / Real.log ω₀⁻¹ : ℝ) : EReal) ≤
          Filter.liminf (fun j : ℕ ↦ ((a j / Real.log (j : ℝ) : ℝ) : EReal)) atTop) ∧
    (∀ (Λ : InfoClass) (star : ErrorCriterion) (s t : ℝ), 0 < s → 1 < t →
      IsAlgSTWT (nWorst Λ star) s t) ∧
    (∀ (Λ : InfoClass) (star : ErrorCriterion) (s : ℝ), 0 < s →
      (IsAlgSTWT (nWorst Λ star) s 1 ↔ Tendsto a atTop atTop) ∧
      (IsAlgWT (nWorst Λ star) ↔ Tendsto a atTop atTop)) ∧
    (∀ (Λ : InfoClass) (star : ErrorCriterion) (s t : ℝ), 0 < s → 0 < t → t < 1 →
      (IsAlgSTWT (nWorst Λ star) s t ↔
        Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) atTop (𝓝 0))) := by
  intro nWorst
  let _ := factExpKorobovPos hp
  let _ := factExpKorobovSum hp
  let ω : (d : ℕ) → (Fin d → ℤ) → ℝ := fun d ↦ expKorobovWeight d ω₀ a b
  have h54 := thm5_4_expKorobov_avg_alg hp
  have heq : ∀ (Λ : InfoClass) (star : ErrorCriterion),
      (IsAlgSPT (nWorst Λ star) ↔ IsAlgSPT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
        (periodicGaussianMeasure d (expKorobovWeight d ω₀ a b)
          (expKorobovWeight_holder_summable hp d))
        star ε else 0)) ∧
      (IsAlgPT (nWorst Λ star) ↔ IsAlgPT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
        (periodicGaussianMeasure d (expKorobovWeight d ω₀ a b)
          (expKorobovWeight_holder_summable hp d))
        star ε else 0)) ∧
      (IsAlgQPT (nWorst Λ star) ↔ IsAlgQPT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
        (periodicGaussianMeasure d (expKorobovWeight d ω₀ a b)
          (expKorobovWeight_holder_summable hp d))
        star ε else 0)) ∧
      (IsAlgWT (nWorst Λ star) ↔ IsAlgWT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
        (periodicGaussianMeasure d (expKorobovWeight d ω₀ a b)
          (expKorobovWeight_holder_summable hp d))
        star ε else 0)) ∧
      (∀ s t : ℝ, 0 < s → 0 < t →
        (IsAlgSTWT (nWorst Λ star) s t ↔ IsAlgSTWT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
          (periodicGaussianMeasure d (expKorobovWeight d ω₀ a b)
            (expKorobovWeight_holder_summable hp d))
          star ε else 0) s t)) ∧
      (IsAlgUWT (nWorst Λ star) ↔ IsAlgUWT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
        (periodicGaussianMeasure d (expKorobovWeight d ω₀ a b)
          (expKorobovWeight_holder_summable hp d))
        star ε else 0)) := fun Λ star ↦ by
    have havg := avgCase_tractability_iff_worstCase_all star ω
      (fun d ↦ expKorobovWeight_symm d ω₀ a b)
      (fun d ↦ expKorobovWeight_holder_summable hp d)
    have h24 := thm2_4_periodic_tractability star ω
    cases Λ with
    | all => exact ⟨havg.1.symm, havg.2.1.symm, havg.2.2.1.symm, havg.2.2.2.1.symm,
        fun s t hs ht ↦ (havg.2.2.2.2.1 s t hs ht).symm, havg.2.2.2.2.2.1.symm⟩
    | std => exact ⟨h24.1.symm.trans havg.1.symm, h24.2.1.symm.trans havg.2.1.symm,
        h24.2.2.1.symm.trans havg.2.2.1.symm, h24.2.2.2.1.symm.trans havg.2.2.2.1.symm,
        fun s t hs ht ↦ (h24.2.2.2.2.1 s t hs ht).symm.trans (havg.2.2.2.2.1 s t hs ht).symm,
        h24.2.2.2.2.2.1.symm.trans havg.2.2.2.2.2.1.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Λ star; exact ⟨(heq Λ star).1.trans (h54.1 star).1, (heq Λ star).2.1.trans (h54.1 star).2⟩
  · intro Λ; exact (heq Λ .nor).2.2.1.trans h54.2.1
  · intro Λ star; exact (heq Λ star).2.2.2.2.2.trans (h54.2.2.1 star)
  · intro Λ star s t hs ht
    exact ((heq Λ star).2.2.2.2.1 s t hs (zero_lt_one.trans ht)).mpr (h54.2.2.2.2.1 star s t hs ht)
  · intro Λ star s hs
    exact ⟨((heq Λ star).2.2.2.2.1 s 1 hs zero_lt_one).trans (h54.2.2.2.2.2.1 star s hs).1,
      (heq Λ star).2.2.2.1.trans (h54.2.2.2.2.2.1 star s hs).2⟩
  · intro Λ star s t hs ht0 ht1
    exact ((heq Λ star).2.2.2.2.1 s t hs ht0).trans (h54.2.2.2.2.2.2 star s t hs ht0 ht1)

/-- **Theorem 5.8 (`main.tex:1797-1832`)**: exponential tractability of worst-case $L_\infty$
approximation $\mathrm{APP} = \{\mathrm{APP}_{\infty, d}\}_{d \ge 1}$ over
`ExpKorobovSpace d ω₀ a b` (`IsExpKorobovParams ω₀ a b`) for $\Lambda^{\mathrm{std}}$ and
$\Lambda^{\mathrm{all}}$ under `abs` or `nor` (Parts 1–5). -/
theorem thm5_7_expKorobov_worst_exp {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (Λ : InfoClass) (star : ErrorCriterion) :
    let nWorst := expKorobovWorst hp Λ star
    (IsExpUWT nWorst ↔
      Tendsto (fun j : ℕ ↦ Real.log (a j) / Real.log (j : ℝ)) atTop atTop) ∧
    (∀ s t : ℝ, 0 < s → 1 < t → IsExpSTWT nWorst s t) ∧
    (∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t ≤ 1 →
      (IsExpSTWT nWorst s t ↔ Tendsto (fun j : ℕ ↦ a j / (j : ℝ) ^ ((1 - s) / s)) atTop atTop)) ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      (IsExpSTWT nWorst 1 t ↔ Tendsto (fun j : ℕ ↦ a j / Real.log (j : ℝ)) atTop atTop)) ∧
    (∀ s t : ℝ, 1 < s → 0 < t → t < 1 →
      (IsExpSTWT nWorst s t ↔
        Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 - t) * a j * ω₀ ^ (a j)) atTop (𝓝 0))) := by
  intro nWorst
  let _ := factExpKorobovPos hp
  let _ := factExpKorobovSum hp
  let ω : (d : ℕ) → (Fin d → ℤ) → ℝ := fun d ↦ expKorobovWeight d ω₀ a b
  have h55 := thm5_5_expKorobov_avg_exp hp star
  have heq :
      (IsExpUWT nWorst ↔ IsExpUWT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
        (periodicGaussianMeasure d (expKorobovWeight d ω₀ a b)
          (expKorobovWeight_holder_summable hp d))
        star ε else 0)) ∧
      (∀ s t : ℝ, 0 < s → 0 < t →
        (IsExpSTWT nWorst s t ↔ IsExpSTWT (fun d ε ↦ if 1 ≤ d then avgInfoComplexity d
          (periodicGaussianMeasure d (expKorobovWeight d ω₀ a b)
            (expKorobovWeight_holder_summable hp d))
          star ε else 0) s t)) := by
    have havg := avgCase_tractability_iff_worstCase_all star ω
      (fun d ↦ expKorobovWeight_symm d ω₀ a b)
      (fun d ↦ expKorobovWeight_holder_summable hp d)
    have h24 := thm2_4_periodic_tractability star ω
    cases Λ with
    | all => exact ⟨havg.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        fun s t hs ht ↦ (havg.2.2.2.2.2.2.2.2.2.2.1 s t hs ht).symm⟩
    | std => exact ⟨h24.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans havg.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        fun s t hs ht ↦ (h24.2.2.2.2.2.2.2.2.2.2.1 s t hs ht).symm.trans
          (havg.2.2.2.2.2.2.2.2.2.2.1 s t hs ht).symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact heq.1.trans h55.2.2.1
  · intro s t hs ht; exact (heq.2 s t hs (zero_lt_one.trans ht)).mpr (h55.2.2.2.1 s t hs ht)
  · intro s t hs0 hs1 ht0 ht1; exact (heq.2 s t hs0 ht0).trans (h55.2.2.2.2.2.1 s t hs0 hs1 ht0 ht1)
  · intro t ht0 ht1; exact (heq.2 1 t zero_lt_one ht0).trans (h55.2.2.2.2.2.2.1 t ht0 ht1)
  · intro s t hs ht0 ht1
    exact (heq.2 s t (zero_lt_one.trans hs) ht0).trans (h55.2.2.2.2.2.2.2 s t hs ht0 ht1)

end Theorems53To57

end Papers.arxiv_2304_14748
