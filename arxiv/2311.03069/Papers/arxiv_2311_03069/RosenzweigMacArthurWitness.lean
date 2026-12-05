module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Analytical approximations of Lotka-Volterra integrals", arXiv:2311.03069,
   https://arxiv.org/abs/2311.03069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03069/README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Papers.arxiv_2311_03069.RosenzweigMacArthur

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Global Rosenzweig-MacArthur trajectory counterexample and witness

This module constructs global positive Rosenzweig-MacArthur trajectories via `ODE.globalSolution`
to establish both a concrete counterexample when $2 \lambda + a > 1$ ($a = 3, \lambda = 1/2$)
and a concrete intended-domain witness when $2 \lambda + a \le 1$ ($a = 1/4, \lambda = 1/4$)
for Section 3 of Niklas L. P. Lundström and Gunnar J. Söderbacka, "Analytical approximations of
Lotka-Volterra integrals" (arXiv:2311.03069, CC0 1.0).

## Main declarations

* `Papers.arxiv_2311_03069.rosenzweigMacArthur_vanliga_counterexample`: concrete trajectory with
  $a = 3, \lambda = 1/2, m = 1$ ($2 \lambda + a = 4 > 1$) on which the unguarded Padé chain fails.
* `Papers.arxiv_2311_03069.exists_rosenzweigMacArthur_min_witness`: concrete global trajectory
  with $a = 1/4, \lambda = 1/4, m = 1$ ($2 \lambda + a = 3/4 \le 1$) satisfying all predator
  minimum bounds.

## Source correspondence

* `LV_2024_05.tex` lines 1015–1025:
  `Papers.arxiv_2311_03069.rosenzweigMacArthur_vanliga_counterexample`,
  `Papers.arxiv_2311_03069.exists_rosenzweigMacArthur_min_witness`.

## Formalization Notes

* When $2 \lambda + a > 1$, the lower and upper Padé bounds in `\label{eq:vanliga}` reverse
  order and fail, as witnessed by
  `Papers.arxiv_2311_03069.rosenzweigMacArthur_vanliga_counterexample`.
-/

public section

namespace Papers.arxiv_2311_03069

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### Concrete Rosenzweig-MacArthur global trajectories: counterexample and witness -/

private noncomputable def expMin (B t : ℝ) : ℝ := Real.exp (min B t)

private lemma expMin_pos (B t : ℝ) : 0 < expMin B t := Real.exp_pos _

private lemma expMin_le (B t : ℝ) : expMin B t ≤ Real.exp B :=
  Real.exp_le_exp.mpr (min_le_left B t)

private lemma expMin_eq_exp {B t : ℝ} (ht : t ≤ B) : expMin B t = Real.exp t := by
  rw [expMin, min_eq_right ht]

private lemma lipschitzWith_expMin {B : ℝ} {K : ℝ≥0} (hK : Real.exp B ≤ K) :
    LipschitzWith K (expMin B) := by
  have hexp_lip : LipschitzOnWith K Real.exp (Set.Iic B) := by
    refine (convex_Iic B).lipschitzOnWith_of_nnNorm_deriv_le
      (fun _ _ ↦ Real.differentiableAt_exp) fun t ht ↦ ?_
    rw [Real.deriv_exp, Real.nnNorm_of_nonneg (Real.exp_pos t).le]
    exact_mod_cast (Real.exp_le_exp.mpr ht).trans hK
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  have hmin_le : |min B t₁ - min B t₂| ≤ |t₁ - t₂| := by
    rw [abs_le]
    rcases le_total B t₁ with h1 | h1 <;> rcases le_total B t₂ with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;> constructor <;>
      linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
  have hdist := hexp_lip.dist_le_mul (min B t₁) (min_le_left B t₁) (min B t₂) (min_le_left B t₂)
  rw [Real.dist_eq] at hdist ⊢
  exact hdist.trans (mul_le_mul_of_nonneg_left hmin_le K.coe_nonneg)

private noncomputable def rmClampedVF (a lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (expMin 0 p.2 - lam, rmPreyResponse a (expMin 0 p.2) - expMin 4 p.1)

private lemma exp_four_le_81 : Real.exp 4 ≤ 81 := by
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [h4]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4).trans (by norm_num)

private lemma gt_39_lt_exp_four : (39 : ℝ) < Real.exp 4 := by
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have h52 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (5 / 2 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
    pow_lt_pow_left₀ h52 (by norm_num) (by norm_num)
  rw [h4]; linarith [show (39 : ℝ) < (5 / 2 : ℝ) ^ 4 by norm_num]

private lemma lipschitzWith_rmClampedVF {a : ℝ} (ha0 : 0 ≤ a) (ha3 : a ≤ 3) (lam : ℝ) :
    LipschitzWith 88 (rmClampedVF a lam) := by
  have hlip0 : LipschitzWith 1 (expMin 0) := lipschitzWith_expMin (by simp)
  have hlip4 : LipschitzWith 81 (expMin 4) :=
    lipschitzWith_expMin (by exact_mod_cast exp_four_le_81)
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  rw [show ((88 : ℝ≥0) : ℝ) = 88 by norm_num, Prod.dist_eq, max_le_iff]
  set d := dist p₁ p₂
  have hd_nn : 0 ≤ d := dist_nonneg
  have hd1 : |p₁.1 - p₂.1| ≤ d := by rw [← Real.dist_eq]; exact le_max_left _ _
  have hd2 : |p₁.2 - p₂.2| ≤ d := by rw [← Real.dist_eq]; exact le_max_right _ _
  have hs_diff : |expMin 0 p₁.2 - expMin 0 p₂.2| ≤ d := by
    have h := hlip0.dist_le_mul p₁.2 p₂.2
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h; exact h.trans hd2
  have hx_diff : |expMin 4 p₁.1 - expMin 4 p₂.1| ≤ 81 * d := by
    have h := hlip4.dist_le_mul p₁.1 p₂.1
    simp only [NNReal.coe_ofNat, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hd1 (by norm_num))
  refine ⟨?_, ?_⟩
  · rw [rmClampedVF, rmClampedVF, Real.dist_eq]; dsimp only
    rw [show (expMin 0 p₁.2 - lam) - (expMin 0 p₂.2 - lam) =
      expMin 0 p₁.2 - expMin 0 p₂.2 by ring]; linarith
  · rw [rmClampedVF, rmClampedVF, Real.dist_eq]; dsimp only
    set s₁ := expMin 0 p₁.2; set s₂ := expMin 0 p₂.2
    have hs₁_0 : 0 < s₁ := expMin_pos 0 p₁.2; have hs₂_0 : 0 < s₂ := expMin_pos 0 p₂.2
    have hs₁_1 : s₁ ≤ 1 := by simpa using expMin_le 0 p₁.2
    have hs₂_1 : s₂ ≤ 1 := by simpa using expMin_le 0 p₂.2
    have hrm_diff : |rmPreyResponse a s₁ - rmPreyResponse a s₂| ≤ 6 * d := by
      rw [show rmPreyResponse a s₁ - rmPreyResponse a s₂ = (s₁ - s₂) * (1 - a - s₁ - s₂) by
        rw [rmPreyResponse_apply, rmPreyResponse_apply]; ring, abs_mul]
      have hfac : |1 - a - s₁ - s₂| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (s₁ - s₂)]
    have heq_sub : (rmPreyResponse a s₁ - expMin 4 p₁.1) -
        (rmPreyResponse a s₂ - expMin 4 p₂.1) =
        (rmPreyResponse a s₁ - rmPreyResponse a s₂) - (expMin 4 p₁.1 - expMin 4 p₂.1) := by ring
    have htri := heq_sub ▸
      abs_sub (rmPreyResponse a s₁ - rmPreyResponse a s₂) (expMin 4 p₁.1 - expMin 4 p₂.1)
    linarith

private lemma le_of_hasDerivAt_nonpos_above_ray {f f' : ℝ → ℝ} {τ₀ B : ℝ}
    (hf : ∀ τ ≥ τ₀, HasDerivAt f (f' τ) τ) (hB : f τ₀ ≤ B)
    (hstep : ∀ τ > τ₀, B < f τ → f' τ ≤ 0) : ∀ τ ≥ τ₀, f τ ≤ B := by
  intro τ₁ hτ₁; by_contra hgt; push Not at hgt
  have hf_cont : ContinuousOn f (Set.Icc τ₀ τ₁) :=
    fun t ht ↦ (hf t ht.1).continuousAt.continuousWithinAt
  let T : Set ℝ := Set.Icc τ₀ τ₁ ∩ f ⁻¹' Set.Iic B
  have hT_bdd : BddAbove T := ⟨τ₁, fun _ ht ↦ ht.1.2⟩
  have ht₀_mem : sSup T ∈ T :=
    (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
      ⟨τ₀, ⟨le_rfl, hτ₁⟩, hB⟩ hT_bdd
  have hanti : AntitoneOn f (Set.Icc (sSup T) τ₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc (sSup T) τ₁)
      (hf_cont.mono (Set.Icc_subset_Icc_left ht₀_mem.1.1))
      (fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hf t (ht₀_mem.1.1.trans ht.1.le)).hasDerivWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    refine hstep t (lt_of_le_of_lt ht₀_mem.1.1 ht.1) ?_
    by_contra hle; push Not at hle
    exact not_le_of_gt ht.1 (le_csSup hT_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩, hle⟩)
  exact not_le_of_gt hgt
    ((hanti ⟨le_rfl, ht₀_mem.1.2⟩ ⟨ht₀_mem.1.2, le_rfl⟩ ht₀_mem.1.2).trans ht₀_mem.2)

private lemma rmClampedSol_unclamped {a lam x₀ : ℝ}
    (ha0 : 0 < a) (ha3 : a ≤ 3) (hlam_lo : 1 / 4 ≤ lam) (hlam_hi : lam ≤ 1 / 2)
    (hx₀_pos : 0 < x₀) (hx₀_hi : x₀ ≤ 4) :
    let γ := ODE.globalSolution (rmClampedVF a lam)
      (lipschitzWith_rmClampedVF ha0.le ha3 lam) (Real.log x₀, Real.log lam)
    let u : ℝ → ℝ := fun τ ↦ (γ τ).1
    let v : ℝ → ℝ := fun τ ↦ (γ τ).2
    let x : ℝ → ℝ := fun τ ↦ Real.exp (u τ)
    let s : ℝ → ℝ := fun τ ↦ Real.exp (v τ)
    x 0 = x₀ ∧ s 0 = lam ∧ (∀ τ, 0 < x τ ∧ 0 < s τ) ∧
    (∀ τ ≥ -1 / 200, s τ ≤ 1 ∧ u τ < 4 ∧
      HasDerivAt u (s τ - lam) τ ∧
      HasDerivAt v (rmPreyResponse a (s τ) - x τ) τ ∧
      HasDerivAt s ((rmPreyResponse a (s τ) - x τ) * s τ) τ ∧
      HasDerivAt x (1 * (s τ - lam) * x τ) τ) := by
  intro γ u v x s
  have hlam_pos : 0 < lam := by linarith
  have hγ0 : γ 0 = (Real.log x₀, Real.log lam) := ODE.globalSolution_zero _ _ _
  have hγ_d := ODE.hasDerivAt_globalSolution (rmClampedVF a lam)
    (lipschitzWith_rmClampedVF ha0.le ha3 lam) (Real.log x₀, Real.log lam)
  have hu0 : u 0 = Real.log x₀ := by simp [u, hγ0]
  have hv0 : v 0 = Real.log lam := by simp [v, hγ0]
  have hx0 : x 0 = x₀ := by simp [x, hu0, Real.exp_log hx₀_pos]
  have hs0 : s 0 = lam := by simp [s, hv0, Real.exp_log hlam_pos]
  have hu_d : ∀ τ, HasDerivAt u (expMin 0 (v τ) - lam) τ := fun τ ↦ (hγ_d τ).fst
  have hv_d : ∀ τ, HasDerivAt v (rmPreyResponse a (expMin 0 (v τ)) - expMin 4 (u τ)) τ :=
    fun τ ↦ (hγ_d τ).snd
  have hlog_half : Real.log (1 / 2) < -1 / 2 := by
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_three]
      nlinarith [Real.exp_pos (1 / 2)]
    have hlt := Real.log_lt_log (Real.exp_pos (1 / 2)) hexp_half
    rw [Real.log_exp] at hlt
    rw [one_div, Real.log_inv]; linarith
  have hlog4_lt2 : Real.log 4 < 2 := by
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h2]; nlinarith [Real.exp_one_gt_two]
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h4
  have hv_neg_back : ∀ τ ∈ Set.Icc (-1 / 200) 0, v τ ≤ 0 := by
    have hmono := monoOn_Icc_hd (f := fun r ↦ v r + 81 * r) (a := -1 / 200) (b := 0)
      (fun r _ ↦ (hv_d r).add (by simpa using (hasDerivAt_id r).const_mul 81)) fun r _ ↦ by
        have hs_le1 : expMin 0 (v r) ≤ 1 := by simpa using expMin_le 0 (v r)
        have hs_pos : 0 < expMin 0 (v r) := expMin_pos 0 (v r)
        have hrm_nn : 0 ≤ rmPreyResponse a (expMin 0 (v r)) := by
          rw [rmPreyResponse_apply]; exact mul_nonneg (by linarith) (by linarith)
        linarith [expMin_le 4 (u r), exp_four_le_81]
    intro τ hτ
    have hle := hmono hτ ⟨by norm_num, le_rfl⟩ hτ.2
    have hv0_le : v 0 ≤ Real.log (1 / 2) := hv0 ▸ Real.log_le_log hlam_pos hlam_hi
    dsimp only at hle; linarith [hτ.1]
  have hu_lt3_back : ∀ τ ∈ Set.Icc (-1 / 200) 0, u τ < 3 := by
    have hmono := monoOn_Icc_hd (f := fun r ↦ u r + r) (a := -1 / 200) (b := 0)
      (fun r _ ↦ (hu_d r).add (hasDerivAt_id r)) fun r _ ↦ by linarith [expMin_pos 0 (v r)]
    intro τ hτ
    have hle := hmono hτ ⟨by norm_num, le_rfl⟩ hτ.2
    have hu0_le : u 0 ≤ Real.log 4 := hu0 ▸ Real.log_le_log hx₀_pos hx₀_hi
    dsimp only at hle; linarith [hτ.1]
  have hv_le0_fwd : ∀ τ ≥ 0, v τ ≤ 0 := by
    refine le_of_hasDerivAt_nonpos_above_ray (fun τ _ ↦ hv_d τ)
      (by linarith [hv0 ▸ Real.log_le_log hlam_pos hlam_hi, hlog_half]) fun τ _ hgt ↦ ?_
    have h1 : expMin 0 (v τ) = 1 := by rw [expMin, min_eq_left hgt.le, Real.exp_zero]
    rw [h1, rmPreyResponse_apply]; linarith [expMin_pos 4 (u τ)]
  have hv_le0 : ∀ τ ≥ -1 / 200, v τ ≤ 0 := fun τ hτ ↦
    (le_or_gt τ 0).elim (fun hle ↦ hv_neg_back τ ⟨hτ, hle⟩) (fun hgt ↦ hv_le0_fwd τ hgt.le)
  have hs_le1 : ∀ τ ≥ -1 / 200, s τ ≤ 1 := fun τ hτ ↦ Real.exp_le_one_iff.mpr (hv_le0 τ hτ)
  let E : ℝ → ℝ := fun τ ↦ s τ + x τ
  have hE_d : ∀ τ ≥ -1 / 200, HasDerivAt E
      ((rmPreyResponse a (s τ) - expMin 4 (u τ)) * s τ + (s τ - lam) * x τ) τ := fun τ hτ ↦ by
    have hsc : expMin 0 (v τ) = s τ := expMin_eq_exp (hv_le0 τ hτ)
    exact (((hv_d τ).exp).congr_deriv (by rw [hsc]; dsimp only [s]; ring)).add
      (((hu_d τ).exp).congr_deriv (by rw [hsc]; dsimp only [x]; ring))
  have hE_cont : Continuous E :=
    (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun r ↦ (hv_d r).continuousAt)).add
      (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun r ↦ (hu_d r).continuousAt))
  have hE_init : E (-1 / 200) < 25 := by
    have hs_i : s (-1 / 200) ≤ 1 := hs_le1 (-1 / 200) le_rfl
    have hu_i : u (-1 / 200) < 3 := hu_lt3_back (-1 / 200) ⟨le_rfl, by norm_num⟩
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hlt : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
    have hexp3 : Real.exp 3 < 23 := h3 ▸
      (pow_lt_pow_left₀ hlt (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    have hx_i : x (-1 / 200) < 23 := (Real.exp_lt_exp.mpr hu_i).trans hexp3
    dsimp only [E]; linarith
  have hE_le25 : ∀ τ ≥ -1 / 200, E τ ≤ 25 := by
    intro T hT; by_contra hgt; push Not at hgt
    obtain ⟨τs, hτs_gt, hE_eq25, hE_lt_before⟩ :=
      exists_first_hit_ge hE_cont hE_init ⟨T, hT, hgt.le⟩
    have hxs_lt : x τs < Real.exp 4 := by
      have hs_p : 0 < s τs := Real.exp_pos _
      dsimp only [E] at hE_eq25; linarith [gt_39_lt_exp_four]
    have hxc : expMin 4 (u τs) = x τs := expMin_eq_exp (Real.exp_lt_exp.mp hxs_lt).le
    have hE'_neg :
        (rmPreyResponse a (s τs) - expMin 4 (u τs)) * s τs + (s τs - lam) * x τs < 0 := by
      rw [hxc]
      have hid : (rmPreyResponse a (s τs) - x τs) * s τs + (s τs - lam) * x τs =
          rmPreyResponse a (s τs) * s τs - lam * x τs := by ring
      rw [hid, rmPreyResponse_apply]
      have hs_p : 0 < s τs := Real.exp_pos _
      have hs_1 : s τs ≤ 1 := hs_le1 τs hτs_gt.le
      have hrm4 : (1 - s τs) * (s τs + a) ≤ 4 := by
        have : 1 - s τs ≤ 1 := by linarith
        have : s τs + a ≤ 4 := by linarith
        nlinarith
      have hx24 : 24 ≤ x τs := by dsimp only [E] at hE_eq25; linarith
      nlinarith
    obtain ⟨w, hw_ioo, hEw_gt⟩ :=
      exists_Ioo_left_gt_of_hasDerivAt_neg hτs_gt hE'_neg (hE_d τs hτs_gt.le)
    linarith [hE_lt_before w ⟨hw_ioo.1.le, hw_ioo.2⟩]
  refine ⟨hx0, hs0, fun τ ↦ ⟨Real.exp_pos _, Real.exp_pos _⟩, fun τ hτ ↦ ?_⟩
  have hsc : expMin 0 (v τ) = s τ := expMin_eq_exp (hv_le0 τ hτ)
  have hx_lt_e4 : x τ < Real.exp 4 := by
    have hE := hE_le25 τ hτ; have hs_p : 0 < s τ := Real.exp_pos _
    dsimp only [E] at hE; linarith [gt_39_lt_exp_four]
  have hu_lt4 : u τ < 4 := Real.exp_lt_exp.mp hx_lt_e4
  have hu_ode : HasDerivAt u (s τ - lam) τ := hsc ▸ hu_d τ
  have hv_ode : HasDerivAt v (rmPreyResponse a (s τ) - x τ) τ := by
    simpa only [hsc, expMin_eq_exp hu_lt4.le] using hv_d τ
  exact ⟨hs_le1 τ hτ, hu_lt4, hu_ode, hv_ode,
    (hv_ode.exp).congr_deriv (by dsimp only [s]; ring),
    (hu_ode.exp).congr_deriv (by dsimp only [x]; ring)⟩

private lemma isLocalMin_of_strictMono_factor {τ₀ η : ℝ} {y g p : ℝ → ℝ}
    (hη : 0 < η) (hg : StrictMonoOn g (Set.Icc (τ₀ - η) (τ₀ + η))) (hg0 : g τ₀ = 0)
    (hp : ∀ w ∈ Set.Icc (τ₀ - η) (τ₀ + η), 0 ≤ p w)
    (hy : ∀ w ∈ Set.Icc (τ₀ - η) (τ₀ + η), HasDerivAt y (g w * p w) w) :
    IsLocalMin y τ₀ := by
  have hy_l : AntitoneOn y (Set.Icc (τ₀ - η) τ₀) :=
    antiOn_Icc_hd (fun w hw ↦ hy w ⟨hw.1, by linarith [hw.2]⟩) fun w hw ↦ by
      have hw_m : w ∈ Set.Icc (τ₀ - η) (τ₀ + η) := ⟨hw.1.le, by linarith [hw.2]⟩
      exact mul_nonpos_of_nonpos_of_nonneg (hg0 ▸ hg hw_m ⟨by linarith, by linarith⟩ hw.2).le
        (hp w hw_m)
  have hy_r : MonotoneOn y (Set.Icc τ₀ (τ₀ + η)) :=
    monoOn_Icc_hd (fun w hw ↦ hy w ⟨by linarith [hw.1], hw.2⟩) fun w hw ↦ by
      have hw_m : w ∈ Set.Icc (τ₀ - η) (τ₀ + η) := ⟨by linarith [hw.1], hw.2.le⟩
      exact mul_nonneg (hg0 ▸ hg ⟨by linarith, by linarith⟩ hw_m hw.1).le (hp w hw_m)
  filter_upwards [Icc_mem_nhds (by linarith : τ₀ - η < τ₀) (by linarith : τ₀ < τ₀ + η)] with w hw
  exact (le_total w τ₀).elim (fun h ↦ hy_l ⟨hw.1, h⟩ ⟨by linarith, le_rfl⟩ h)
    (fun h ↦ hy_r ⟨le_rfl, by linarith⟩ ⟨h, hw.2⟩ h)

private lemma exists_strictMonoOn_ball {τ₀ : ℝ} {g g' : ℝ → ℝ}
    (hτ₀ : -1 / 200 < τ₀) (hg'_cont : Continuous g') (hg'_pos : 0 < g' τ₀)
    (hg_ode : ∀ τ ≥ -1 / 200, HasDerivAt g (g' τ) τ) :
    ∃ η > 0, -1 / 200 ≤ τ₀ - η ∧ StrictMonoOn g (Set.Icc (τ₀ - η) (τ₀ + η)) := by
  rcases Metric.eventually_nhds_iff.mp (hg'_cont.continuousAt.eventually (Ioi_mem_nhds hg'_pos))
      with ⟨r, hr_pos, hr_ball⟩
  let η : ℝ := min ((τ₀ - (-1 / 200)) / 2) (r / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (half_pos hr_pos)
  have hη_l : -1 / 200 ≤ τ₀ - η := by
    have h1 : η ≤ (τ₀ - (-1 / 200)) / 2 := min_le_left _ _; linarith
  refine ⟨η, hη_pos, hη_l, strictMonoOn_Icc_hd (fun w hw ↦ hg_ode w (by linarith [hw.1]))
    fun w hw ↦ hr_ball (by
      rw [Real.dist_eq, abs_lt]
      have h2 : η ≤ r / 2 := min_le_right _ _
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)⟩

private lemma rm_local_extrema_of_cross {a lam τ₀ : ℝ} {v x s : ℝ → ℝ}
    (hs_eq : ∀ τ, s τ = Real.exp (v τ)) (hx_pos : ∀ τ, 0 < x τ)
    (hx_cont : Continuous x) (hs_cont : Continuous s)
    (hv_ode : ∀ τ ≥ -1 / 200, HasDerivAt v (rmPreyResponse a (s τ) - x τ) τ)
    (hx_ode : ∀ τ ≥ -1 / 200, HasDerivAt x (1 * (s τ - lam) * x τ) τ)
    (hτ₀_gt : -1 / 200 < τ₀) (hs_τ₀ : s τ₀ = lam) :
    (rmPreyResponse a lam < x τ₀ →
      IsLocalMax x τ₀ ∧ ∃ η > 0, ∀ τ ∈ Set.Ioc τ₀ (τ₀ + η), s τ < lam) ∧
    (x τ₀ < rmPreyResponse a lam → IsLocalMin x τ₀) := by
  have hcont_rhs : Continuous fun w ↦ rmPreyResponse a (s w) - x w := by
    simp_rw [rmPreyResponse_apply]
    exact ((continuous_const.sub hs_cont).mul (hs_cont.add continuous_const)).sub hx_cont
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨η, hη_pos, hη_l, hnv_mono⟩ := exists_strictMonoOn_ball (g := fun w ↦ -v w)
      hτ₀_gt hcont_rhs.neg (by dsimp only [Pi.neg_apply]; rw [hs_τ₀]; linarith)
      fun w hw ↦ (hv_ode w hw).neg
    have hs_anti : StrictAntiOn s (Set.Icc (τ₀ - η) (τ₀ + η)) := fun t₁ ht₁ t₂ ht₂ h ↦ by
      rw [hs_eq, hs_eq]; exact Real.exp_lt_exp.mpr (neg_lt_neg_iff.mp (hnv_mono ht₁ ht₂ h))
    have hmin_neg : IsLocalMin (fun w ↦ -x w) τ₀ :=
      isLocalMin_of_strictMono_factor (g := fun w ↦ lam - s w) (p := x) hη_pos
        (fun t₁ ht₁ t₂ ht₂ h ↦ sub_lt_sub_left (hs_anti ht₁ ht₂ h) lam)
        (by rw [hs_τ₀, sub_self]) (fun w _ ↦ (hx_pos w).le) fun w hw ↦
          ((hx_ode w (by linarith [hw.1])).neg).congr_deriv (by ring)
    exact ⟨by simpa using hmin_neg.neg, η, hη_pos, fun τ hτ ↦
      hs_τ₀ ▸ hs_anti ⟨by linarith, by linarith⟩ ⟨by linarith [hτ.1], hτ.2⟩ hτ.1⟩
  · obtain ⟨η, hη_pos, hη_l, hv_mono⟩ := exists_strictMonoOn_ball hτ₀_gt hcont_rhs
      (by rw [hs_τ₀]; linarith) hv_ode
    have hs_mono : StrictMonoOn s (Set.Icc (τ₀ - η) (τ₀ + η)) := fun t₁ ht₁ t₂ ht₂ h ↦ by
      rw [hs_eq, hs_eq]; exact Real.exp_lt_exp.mpr (hv_mono ht₁ ht₂ h)
    exact isLocalMin_of_strictMono_factor (g := fun w ↦ s w - lam) (p := x) hη_pos
      (fun t₁ ht₁ t₂ ht₂ h ↦ sub_lt_sub_right (hs_mono ht₁ ht₂ h) lam)
      (by rw [hs_τ₀, sub_self]) (fun w _ ↦ (hx_pos w).le) fun w hw ↦
        (hx_ode w (by linarith [hw.1])).congr_deriv (by ring)

private lemma rm_not_forever_below_lam {a lam η : ℝ} {u v x s : ℝ → ℝ}
    (ha0 : 0 < a) (hlam_pos : 0 < lam) (hlam_hi : lam ≤ 1 / 2) (hη_pos : 0 < η)
    (hquad : lam * (|1 - a - lam| + lam) ^ 2 / 4 + 1 / 4 ≤ rmPreyResponse a lam)
    (hx_eq : ∀ τ, x τ = Real.exp (u τ)) (hs_eq : ∀ τ, s τ = Real.exp (v τ))
    (hs_cont : Continuous s)
    (hu_ode : ∀ τ ≥ -1 / 200, HasDerivAt u (s τ - lam) τ)
    (hv_ode : ∀ τ ≥ -1 / 200, HasDerivAt v (rmPreyResponse a (s τ) - x τ) τ)
    (hs_ode : ∀ τ ≥ -1 / 200, HasDerivAt s ((rmPreyResponse a (s τ) - x τ) * s τ) τ)
    (hx_ode : ∀ τ ≥ -1 / 200, HasDerivAt x (1 * (s τ - lam) * x τ) τ)
    (hs_lt_all : ∀ τ ≥ η, s τ < lam) : False := by
  have hx_pos : ∀ τ, 0 < x τ := fun τ ↦ hx_eq τ ▸ Real.exp_pos _
  have hs_pos : ∀ τ, 0 < s τ := fun τ ↦ hs_eq τ ▸ Real.exp_pos _
  have hx_anti : AntitoneOn x (Set.Ici η) :=
    antiOn_Ici_hd (fun τ hτ ↦ hx_ode τ (by linarith)) fun τ hτ ↦
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hs_lt_all τ hτ.le]) (hx_pos τ).le
  have hex_below : ∃ τ₂ ≥ η, x τ₂ < rmPreyResponse a lam := by
    by_contra hall_ge; push Not at hall_ge
    let Q : ℝ → ℝ := fun τ ↦ (x τ - rmPreyResponse a lam) / (lam - s τ)
    have hQ_nn : ∀ τ ≥ η, 0 ≤ Q τ := fun τ hτ ↦
      div_nonneg (sub_nonneg.mpr (hall_ge τ hτ)) (sub_nonneg.mpr (hs_lt_all τ hτ).le)
    have hQ_d : ∀ τ ≥ η, HasDerivAt (fun r ↦ Q r + (1 / 4) * r)
        (-x τ - s τ * (Q τ + (1 - a - lam - s τ) / 2) ^ 2 +
          s τ * (1 - a - lam - s τ) ^ 2 / 4 + 1 / 4) τ := fun τ hτ ↦ by
      have hge_m : -1 / 200 ≤ τ := by linarith
      have hden_nz : lam - s τ ≠ 0 := (sub_pos.mpr (hs_lt_all τ hτ)).ne'
      have hq := (((hx_ode τ hge_m).sub_const (rmPreyResponse a lam)).div
        ((hs_ode τ hge_m).const_sub lam) hden_nz).add
        (by simpa using (hasDerivAt_id τ).const_mul (1 / 4))
      refine hq.congr_deriv ?_
      dsimp only [Q]; rw [rmPreyResponse_apply, rmPreyResponse_apply]; field_simp [hden_nz]; ring
    have hQ_anti : AntitoneOn (fun r ↦ Q r + (1 / 4) * r) (Set.Ici η) :=
      antiOn_Ici_hd hQ_d fun r hr ↦ by
        have habs_le : |1 - a - lam - s r| ≤ |1 - a - lam| + lam :=
          (abs_sub _ _).trans (by rw [abs_of_pos (hs_pos r)]; linarith [hs_lt_all r hr.le])
        have hsq_le : (1 - a - lam - s r) ^ 2 ≤ (|1 - a - lam| + lam) ^ 2 := by
          rw [← sq_abs (1 - a - lam - s r)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        have h1 : s r * (1 - a - lam - s r) ^ 2 ≤ lam * (|1 - a - lam| + lam) ^ 2 :=
          mul_le_mul (hs_lt_all r hr.le).le hsq_le (sq_nonneg _) hlam_pos.le
        nlinarith [hs_pos r, hall_ge r hr.le, sq_nonneg (Q r + (1 - a - lam - s r) / 2)]
    let T₁ : ℝ := η + 4 * Q η + 4
    have hT₁_ge : η ≤ T₁ := by linarith [hQ_nn η le_rfl]
    have hle := hQ_anti (le_rfl : η ∈ Set.Ici η) hT₁_ge hT₁_ge
    have hQT_nn := hQ_nn T₁ hT₁_ge
    dsimp only [T₁] at hle hQT_nn; linarith
  rcases hex_below with ⟨τ₂, hτ₂_ge, hx_τ₂_lt⟩
  let m_mid : ℝ := (x τ₂ + rmPreyResponse a lam) / 2
  let K_a : ℝ := |1 - a - lam| + lam + 1
  have hKa_pos : 0 < K_a := by dsimp only [K_a]; positivity
  let δ_s : ℝ := min (lam / 2) ((rmPreyResponse a lam - m_mid) / K_a)
  have hδs_pos : 0 < δ_s := lt_min (half_pos hlam_pos)
    (div_pos (by dsimp only [m_mid]; linarith) hKa_pos)
  have hrm_near : ∀ w ∈ Set.Icc (lam - δ_s) lam, m_mid ≤ rmPreyResponse a w := fun w hw ↦ by
    have hid : rmPreyResponse a lam - rmPreyResponse a w = (lam - w) * (1 - a - lam - w) := by
      rw [rmPreyResponse_apply, rmPreyResponse_apply]; ring
    have hw_nn : 0 ≤ w := by have h1 : δ_s ≤ lam / 2 := min_le_left _ _; linarith [hw.1]
    have habs : |1 - a - lam - w| ≤ K_a :=
      ((abs_sub _ _).trans (by rw [abs_of_nonneg hw_nn])).trans
        (by dsimp only [K_a]; linarith [hw.2])
    have hdiff_le : (lam - w) * (1 - a - lam - w) ≤ δ_s * K_a :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith [hw.2])).trans
        (mul_le_mul (by linarith [hw.1]) habs (abs_nonneg _) hδs_pos.le)
    have hδK : δ_s * K_a ≤ rmPreyResponse a lam - m_mid :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hKa_pos.le).trans_eq
        (div_mul_cancel₀ _ hKa_pos.ne')
    linarith
  have hv_blowup : ∀ {τ_st ε_v : ℝ}, η ≤ τ_st → 0 < ε_v →
      (∀ r ≥ τ_st, ε_v ≤ rmPreyResponse a (s r) - x r) → False := by
    intro τ_st ε_v hτs_ge hε_pos hv_ge
    let g : ℝ → ℝ := fun r ↦ v r - ε_v * r
    have hg_mono : MonotoneOn g (Set.Ici τ_st) :=
      monoOn_Ici_hd (fun r hr ↦ (hv_ode r (by linarith)).sub
        (by simpa using (hasDerivAt_id r).const_mul ε_v)) fun r hr ↦ by linarith [hv_ge r hr.le]
    let T_b : ℝ := τ_st + (|Real.log lam| + |v τ_st| + 1) / ε_v
    have hTb_ge : τ_st ≤ T_b := le_add_of_nonneg_right (div_nonneg (by positivity) hε_pos.le)
    have hle := hg_mono (le_rfl : τ_st ∈ Set.Ici τ_st) hTb_ge hTb_ge
    have hmul : ε_v * (T_b - τ_st) = |Real.log lam| + |v τ_st| + 1 := by
      dsimp only [T_b]; field_simp [hε_pos.ne']; ring
    have hv_lt : v T_b < Real.log lam := by
      have hlt := hs_lt_all T_b (hτs_ge.trans hTb_ge)
      rw [hs_eq] at hlt; exact Real.exp_lt_exp.mp (by rwa [Real.exp_log hlam_pos])
    dsimp only [g] at hle; linarith [le_abs_self (Real.log lam), neg_abs_le (v τ_st)]
  by_cases hex_enter : ∃ τ₃ ≥ τ₂, lam - δ_s < s τ₃
  · rcases hex_enter with ⟨τ₃, hτ₃_ge, hs_τ₃_gt⟩
    let ε_v : ℝ := m_mid - x τ₂
    have hε_pos : 0 < ε_v := by dsimp only [ε_v, m_mid]; linarith
    have hs_stay : ∀ r ≥ τ₃, lam - δ_s ≤ s r := by
      intro r hr; by_contra hlt_r; push Not at hlt_r
      obtain ⟨td, htd_gt, hs_td_eq, hs_gt_before⟩ :=
        exists_first_hit_le hs_cont hs_τ₃_gt ⟨r, hr, hlt_r.le⟩
      have hs'_td_pos : 0 < (rmPreyResponse a (s td) - x td) * s td := by
        have hrm_ge := hrm_near (s td) ⟨hs_td_eq.ge, by linarith [hδs_pos]⟩
        have hx_le := hx_anti hτ₂_ge (hτ₂_ge.trans (hτ₃_ge.trans htd_gt.le))
          (hτ₃_ge.trans htd_gt.le)
        exact mul_pos (by dsimp only [m_mid] at hrm_ge; linarith) (hs_pos td)
      obtain ⟨w, hw_ioo, hsw_lt⟩ := exists_Ioo_left_lt_of_hasDerivAt_pos htd_gt hs'_td_pos
        (hs_ode td (by linarith [hτ₂_ge, hτ₃_ge]))
      linarith [hs_gt_before w ⟨hw_ioo.1.le, hw_ioo.2⟩]
    exact hv_blowup (hτ₂_ge.trans hτ₃_ge) hε_pos fun r hr ↦ by
      have hrm := hrm_near (s r) ⟨hs_stay r hr, (hs_lt_all r (hτ₂_ge.trans (hτ₃_ge.trans hr))).le⟩
      have hx_le := hx_anti hτ₂_ge (hτ₂_ge.trans (hτ₃_ge.trans hr)) (hτ₃_ge.trans hr)
      dsimp only [ε_v]; linarith
  · push Not at hex_enter
    let c₀ : ℝ := (1 - lam) * a
    have hc₀_pos : 0 < c₀ := mul_pos (by linarith) ha0
    let τ₄ : ℝ := τ₂ + (|u τ₂| + |Real.log (c₀ / 2)| + 1) / δ_s
    have hτ₄_ge : τ₂ ≤ τ₄ := le_add_of_nonneg_right (div_nonneg (by positivity) hδs_pos.le)
    have hx_τ₄_lt : x τ₄ < c₀ / 2 := by
      let g : ℝ → ℝ := fun w ↦ u w + δ_s * w
      have hg_anti : AntitoneOn g (Set.Icc τ₂ τ₄) :=
        antiOn_Icc_hd (fun w hw ↦ (hu_ode w (by linarith [hw.1])).add
          (by simpa using (hasDerivAt_id w).const_mul δ_s)) fun w hw ↦
          by linarith [hex_enter w hw.1.le]
      have hle := hg_anti ⟨le_rfl, hτ₄_ge⟩ ⟨hτ₄_ge, le_rfl⟩ hτ₄_ge
      have hmul : δ_s * (τ₄ - τ₂) = |u τ₂| + |Real.log (c₀ / 2)| + 1 := by
        dsimp only [τ₄]; field_simp [hδs_pos.ne']; ring
      have hu_lt : u τ₄ < Real.log (c₀ / 2) := by
        dsimp only [g] at hle; linarith [le_abs_self (u τ₂), neg_abs_le (Real.log (c₀ / 2))]
      rw [hx_eq, ← Real.exp_log (half_pos hc₀_pos)]; exact Real.exp_lt_exp.mpr hu_lt
    exact hv_blowup (hτ₂_ge.trans hτ₄_ge) (half_pos hc₀_pos) fun r hr ↦ by
      have hx_le := hx_anti (hτ₂_ge.trans hτ₄_ge) (hτ₂_ge.trans (hτ₄_ge.trans hr)) hr
      have hsr_pos : 0 < s r := hs_pos r
      have hsr_lt : s r < lam := hs_lt_all r (hτ₂_ge.trans (hτ₄_ge.trans hr))
      have hrm_ge : c₀ ≤ rmPreyResponse a (s r) := by
        rw [rmPreyResponse_apply]; dsimp only [c₀]; nlinarith
      linarith

private lemma exists_rm_return_trajectory {a lam x₀ : ℝ}
    (ha0 : 0 < a) (ha3 : a ≤ 3) (hlam_lo : 1 / 4 ≤ lam) (hlam_hi : lam ≤ 1 / 2)
    (hx₀_gt : rmPreyResponse a lam < x₀) (hx₀_hi : x₀ ≤ 4)
    (hquad : lam * (|1 - a - lam| + lam) ^ 2 / 4 + 1 / 4 ≤ rmPreyResponse a lam) :
    ∃ (x s : ℝ → ℝ) (τ₁ : ℝ),
      0 < τ₁ ∧ x 0 = x₀ ∧ s 0 = lam ∧ s τ₁ = lam ∧
      x τ₁ < rmPreyResponse a lam ∧
      (∀ τ, 0 < x τ ∧ 0 < s τ) ∧
      (∀ τ ≥ -1 / 200, HasDerivAt s ((rmPreyResponse a (s τ) - x τ) * s τ) τ) ∧
      (∀ τ ≥ -1 / 200, HasDerivAt x (1 * (s τ - lam) * x τ) τ) ∧
      (∀ τ ∈ Set.Ioo 0 τ₁, s τ < lam) ∧
      IsLocalMax x 0 ∧ IsLocalMin x τ₁ := by
  have hlam_pos : 0 < lam := by linarith
  have hh_pos : 0 < rmPreyResponse a lam := by
    rw [rmPreyResponse_apply]; exact mul_pos (by linarith) (by linarith)
  have hlip := lipschitzWith_rmClampedVF ha0.le ha3 lam
  let γ := ODE.globalSolution (rmClampedVF a lam) hlip (Real.log x₀, Real.log lam)
  let u : ℝ → ℝ := fun τ ↦ (γ τ).1
  let v : ℝ → ℝ := fun τ ↦ (γ τ).2
  let x : ℝ → ℝ := fun τ ↦ Real.exp (u τ)
  let s : ℝ → ℝ := fun τ ↦ Real.exp (v τ)
  rcases rmClampedSol_unclamped ha0 ha3 hlam_lo hlam_hi (hh_pos.trans hx₀_gt) hx₀_hi with
    ⟨hx0, hs0, hpos, huncl⟩
  have hu_cont : Continuous u :=
    (ODE.continuous_globalSolution_apply (rmClampedVF a lam) hlip _).fst
  have hv_cont : Continuous v :=
    (ODE.continuous_globalSolution_apply (rmClampedVF a lam) hlip _).snd
  have hx_cont : Continuous x := Real.continuous_exp.comp hu_cont
  have hs_cont : Continuous s := Real.continuous_exp.comp hv_cont
  have hu_ode : ∀ τ ≥ -1 / 200, HasDerivAt u (s τ - lam) τ := fun τ hτ ↦ (huncl τ hτ).2.2.1
  have hv_ode : ∀ τ ≥ -1 / 200, HasDerivAt v (rmPreyResponse a (s τ) - x τ) τ :=
    fun τ hτ ↦ (huncl τ hτ).2.2.2.1
  have hs_ode : ∀ τ ≥ -1 / 200, HasDerivAt s ((rmPreyResponse a (s τ) - x τ) * s τ) τ :=
    fun τ hτ ↦ (huncl τ hτ).2.2.2.2.1
  have hx_ode : ∀ τ ≥ -1 / 200, HasDerivAt x (1 * (s τ - lam) * x τ) τ :=
    fun τ hτ ↦ (huncl τ hτ).2.2.2.2.2
  obtain ⟨hmax0, η, hη_pos, hs_η⟩ := (rm_local_extrema_of_cross (fun _ ↦ rfl)
    (fun τ ↦ (hpos τ).1) hx_cont hs_cont hv_ode hx_ode (by norm_num) hs0).1
    (by change rmPreyResponse a lam < x 0; linarith [hx0])
  have hs_η_lt : s η < lam := hs_η η ⟨hη_pos, (zero_add η).ge⟩
  have hret_ex : ∃ T ≥ η, lam ≤ s T := by
    by_contra hall; push Not at hall
    exact rm_not_forever_below_lam ha0 hlam_pos hlam_hi hη_pos hquad (fun _ ↦ rfl) (fun _ ↦ rfl)
      hs_cont hu_ode hv_ode hs_ode hx_ode hall
  obtain ⟨τ₁, hη_lt_τ₁, hs_τ₁, hs_lt_before⟩ := exists_first_hit_ge hs_cont hs_η_lt hret_ex
  have hτ₁_pos : 0 < τ₁ := hη_pos.trans hη_lt_τ₁
  have hs_Ioo : ∀ τ ∈ Set.Ioo 0 τ₁, s τ < lam := fun τ hτ ↦
    (le_or_gt τ η).elim (fun hle ↦ hs_η τ ⟨hτ.1, by linarith⟩)
      (fun hgt ↦ hs_lt_before τ ⟨hgt.le, hτ.2⟩)
  have hx_τ₁_lt : x τ₁ < rmPreyResponse a lam := by
    rcases lt_trichotomy (x τ₁) (rmPreyResponse a lam) with hlt | heq | hgt
    · exact hlt
    · exfalso
      let p_eq : ℝ × ℝ := (Real.log (rmPreyResponse a lam), Real.log lam)
      have hγ_τ₁ : γ τ₁ = p_eq := Prod.ext
        (by change u τ₁ = _; rw [← Real.log_exp (u τ₁)]; exact congrArg Real.log heq)
        (by change v τ₁ = _; rw [← Real.log_exp (v τ₁)]; exact congrArg Real.log hs_τ₁)
      have hvf_zero : rmClampedVF a lam p_eq = (0, 0) := by
        have h2 := Real.log_lt_log hh_pos (by linarith [gt_39_lt_exp_four] :
          rmPreyResponse a lam < Real.exp 4)
        rw [Real.log_exp] at h2
        have hlog_l_le0 : Real.log lam ≤ 0 := Real.log_nonpos hlam_pos.le (by linarith)
        simp only [rmClampedVF, p_eq, expMin_eq_exp hlog_l_le0, expMin_eq_exp h2.le,
          Real.exp_log hlam_pos, Real.exp_log hh_pos, sub_self]
      have hconst_sol : (fun _ : ℝ ↦ p_eq) =
          ODE.globalSolution (rmClampedVF a lam) hlip p_eq :=
        ODE.eq_globalSolution (rmClampedVF a lam) hlip fun t ↦ by
          rw [hvf_zero]; exact hasDerivAt_const t p_eq
      have hflow := ODE.globalSolution_add (rmClampedVF a lam) hlip
        (Real.log x₀, Real.log lam) τ₁ (-τ₁)
      change γ (τ₁ + -τ₁) = ODE.globalSolution (rmClampedVF a lam) hlip (γ τ₁) (-τ₁) at hflow
      rw [add_neg_cancel, hγ_τ₁, ← hconst_sol] at hflow
      have hx0_eq : x 0 = rmPreyResponse a lam := by
        dsimp only [x, u]; rw [congrArg Prod.fst hflow, Real.exp_log hh_pos]
      linarith [hx0]
    · exfalso
      obtain ⟨w, hw_ioo, hsw_gt⟩ := exists_Ioo_left_gt_of_hasDerivAt_neg hτ₁_pos
        (mul_neg_of_neg_of_pos (by rw [hs_τ₁]; linarith) (hpos τ₁).2) (hs_ode τ₁ (by linarith))
      linarith [hs_Ioo w hw_ioo, hs_τ₁]
  exact ⟨x, s, τ₁, hτ₁_pos, hx0, hs0, hs_τ₁, hx_τ₁_lt, hpos, hs_ode, hx_ode, hs_Ioo, hmax0,
    (rm_local_extrema_of_cross (fun _ ↦ rfl) (fun τ ↦ (hpos τ).1) hx_cont hs_cont hv_ode hx_ode
      (by linarith) hs_τ₁).2 hx_τ₁_lt⟩

/-- Counterexample showing that the parameter inequality $2 \lambda + a \le 1$ cannot be omitted in
`rosenzweigMacArthur_predator_min_bounds`: for $a = 3$, $\lambda = 1 / 2 \in (0, 1)$, and $m = 1$
(where $2 \lambda + a = 4 > 1$ and $h(1 / 2) = 7 / 4$), there exist positive functions
$x, s : \mathbb{R} \to \mathbb{R}$ solving $s' = (h(s) - x) s$, $x' = m(s - \lambda) x$ on
$[-1 / 200, \infty)$ starting at $(x(0), s(0)) = (4, 1 / 2)$ ($4 > h(1 / 2)$), together with a
first return $\tau_1 > 0$ to $s(\tau_1) = 1 / 2$ such that $x$ has a local maximum at $0$ and a
local minimum at $\tau_1$ ($x(\tau_1) < h(1 / 2)$), while the unguarded Padé inequality chain fails
at $(x_{\max}, x_{\min}) = (x(0), x(\tau_1))$. -/
theorem rosenzweigMacArthur_vanliga_counterexample :
    let a : ℝ := 3
    let lam : ℝ := 1 / 2
    let m : ℝ := 1
    ∃ (x s : ℝ → ℝ) (τ₁ : ℝ),
      0 < a ∧ 0 < m ∧ 0 < lam ∧ lam < 1 ∧
      0 < τ₁ ∧ x 0 = 4 ∧ s 0 = lam ∧ rmPreyResponse a lam < x 0 ∧
      s τ₁ = lam ∧ x τ₁ < rmPreyResponse a lam ∧
      (∀ τ, 0 < x τ ∧ 0 < s τ) ∧
      (∀ τ ≥ -1 / 200, HasDerivAt s ((rmPreyResponse a (s τ) - x τ) * s τ) τ) ∧
      (∀ τ ≥ -1 / 200, HasDerivAt x (m * (s τ - lam) * x τ) τ) ∧
      (∀ τ ∈ Set.Ioo 0 τ₁, s τ < lam) ∧
      IsLocalMax x 0 ∧ IsLocalMin x τ₁ ∧
      ¬ (let x_max := x 0; let x_min := x τ₁
         let h_lam := rmPreyResponse a lam
         let z₁ := padeLowerBound ((x_max / a) * Real.exp (-x_max / a))
         let z₂ := padeUpperBound ((x_max / h_lam) * Real.exp (-x_max / h_lam))
         let z₀ := padeLinearBound ((x_max / h_lam) * Real.exp (-x_max / h_lam))
         Real.exp (-x_max / a) < z₁ * Real.exp (-x_max / a) ∧
         z₁ * Real.exp (-x_max / a) < x_min / x_max ∧
         x_min / x_max < z₂ * Real.exp (-x_max / h_lam) ∧
         z₂ * Real.exp (-x_max / h_lam) < z₀ * Real.exp (x_max / h_lam) ∧
         z₀ * Real.exp (x_max / h_lam) < Real.exp (1 + x_max / h_lam)) := by
  intro a lam m
  obtain ⟨x, s, τ₁, hτ₁_pos, hx0, hs0, hs1, hx1_lt, hpos, hs_ode, hx_ode, hs_Ioo, hmax, hmin⟩ :=
    exists_rm_return_trajectory (a := 3) (lam := 1 / 2) (x₀ := 4)
      (by norm_num) le_rfl (by norm_num) le_rfl
      (by norm_num [rmPreyResponse_apply]) le_rfl
      (by norm_num [rmPreyResponse_apply])
  refine ⟨x, s, τ₁, by norm_num [a], by norm_num [m], by norm_num [lam], by norm_num [lam],
    hτ₁_pos, hx0, hs0, by rw [hx0]; norm_num [a, lam, rmPreyResponse_apply],
    hs1, hx1_lt, hpos, hs_ode, hx_ode, hs_Ioo, hmax, hmin, ?_⟩
  rintro ⟨h_exp_z1, hz1_lt, hlt_z2, -, -⟩
  have hlt_trans : Real.exp (-x 0 / a) <
      padeUpperBound ((x 0 / rmPreyResponse a lam) * Real.exp (-x 0 / rmPreyResponse a lam)) *
        Real.exp (-x 0 / rmPreyResponse a lam) :=
    (h_exp_z1.trans hz1_lt).trans hlt_z2
  have hh_val : rmPreyResponse a lam = 7 / 4 := by norm_num [a, lam, rmPreyResponse_apply]
  rw [hx0, hh_val, show (a : ℝ) = 3 from rfl] at hlt_trans
  norm_num only at hlt_trans
  set Y_h : ℝ := (16 / 7) * Real.exp (-(16 / 7))
  rcases invIntegralFactor_bounds (by norm_num : (1 : ℝ) < 16 / 7) with ⟨-, -, -, hz2_lt_z0, -⟩
  have hexp_167_gt : (73 / 10 : ℝ) < Real.exp (16 / 7) := by
    have h2 : Real.exp 2 < Real.exp (16 / 7) := Real.exp_lt_exp.mpr (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq := (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 2 ≠ 0)).trans_eq he2.symm
    linarith [show (73 / 10 : ℝ) < (2718 / 1000 : ℝ) ^ 2 by norm_num]
  have hYh_lt : Y_h < 160 / 511 := by
    dsimp only [Y_h]; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith
  have hprod_lt : (Real.exp 1 - 1) * Y_h < 288 / 511 := by
    nlinarith [Real.exp_one_lt_d9, Real.exp_one_gt_two,
      show 0 < Y_h from mul_pos (by norm_num) (Real.exp_pos _)]
  have hz0_lt : padeLinearBound Y_h < 511 / 223 := by
    rw [padeLinearBound_apply, div_lt_iff₀ (by linarith)]; linarith
  have hexp_20_21 : (511 / 223 : ℝ) < Real.exp (20 / 21) := by
    have h521 : (26 / 21 : ℝ) < Real.exp (5 / 21) := by
      linarith [Real.add_one_lt_exp (by norm_num : (5 / 21 : ℝ) ≠ 0)]
    have hpow4 := (pow_lt_pow_left₀ h521 (by norm_num) (by norm_num : 4 ≠ 0)).trans_eq
      (by rw [← Real.exp_nat_mul]; norm_num : Real.exp (5 / 21) ^ 4 = Real.exp (20 / 21))
    linarith [show (511 / 223 : ℝ) < (26 / 21 : ℝ) ^ 4 by norm_num]
  have hz2_mul_lt : padeUpperBound Y_h * Real.exp (-(16 / 7)) < Real.exp (-(4 / 3)) :=
    (mul_lt_mul_of_pos_right (hz2_lt_z0.trans (hz0_lt.trans hexp_20_21)) (Real.exp_pos _)).trans_eq
      (by rw [← Real.exp_add]; norm_num)
  linarith

/-- Concrete intended-domain witness for `rosenzweigMacArthur_predator_min_bounds` and
`general_predator_intersection_bounds`: for $a = 1 / 4$, $\lambda = 1 / 4$, and $m = 1$ (so
$2 \lambda + a = 3 / 4 \le 1$ and $h(1 / 4) = 3 / 8$), there exist positive functions
$x, s : \mathbb{R} \to \mathbb{R}$ constructed via `ODE.globalSolution` solving
$s' = (h(s) - x) s$, $x' = m(s - \lambda) x$ on $[-1 / 200, \infty)$ starting at
$(x(0), s(0)) = (2, 1 / 4)$ and returning to $s(\tau_1) = 1 / 4$ at $\tau_1 > 0$ with
$s(\tau) < 1 / 4$ on $(0, \tau_1)$, a local maximum of $x$ at $0$, a local minimum of $x$ at
$\tau_1$, and all two-sided Lambert-$W$, integral-factor, and Padé bounds satisfied. -/
theorem exists_rosenzweigMacArthur_min_witness :
    let a : ℝ := 1 / 4; let lam : ℝ := 1 / 4; let m : ℝ := 1
    ∃ (x s : ℝ → ℝ) (τ₁ : ℝ),
      0 < τ₁ ∧ x 0 = 2 ∧ s 0 = lam ∧ s τ₁ = lam ∧ x τ₁ < rmPreyResponse a lam ∧
      (∀ τ, 0 < x τ ∧ 0 < s τ) ∧
      (∀ τ ≥ -1 / 200, HasDerivAt s ((rmPreyResponse a (s τ) - x τ) * s τ) τ) ∧
      (∀ τ ≥ -1 / 200, HasDerivAt x (m * (s τ - lam) * x τ) τ) ∧
      (∀ τ ∈ Set.Ioo 0 τ₁, s τ < lam) ∧ IsLocalMax x 0 ∧ IsLocalMin x τ₁ ∧
      (let x₀ := x 0; let x₁ := x τ₁; let h_lam := rmPreyResponse a lam
       let Y_lo := (x₀ / a) * Real.exp (-x₀ / a); let Y_hi := (x₀ / h_lam) * Real.exp (-x₀ / h_lam)
       let z₁ := padeLowerBound Y_lo; let z₂ := padeUpperBound Y_hi; let z₀ := padeLinearBound Y_hi
       (-a * Real.lambertW (-(x₀ / a) * Real.exp (-x₀ / a)) < x₁ ∧
         x₁ < -h_lam * Real.lambertW (-(x₀ / h_lam) * Real.exp (-x₀ / h_lam))) ∧
       (invIntegralFactor (x₀ / a) * x₀ * Real.exp (-x₀ / a) < x₁ ∧
         x₁ < invIntegralFactor (x₀ / h_lam) * x₀ * Real.exp (-x₀ / h_lam)) ∧
       Real.exp (-x₀ / a) < z₁ * Real.exp (-x₀ / a) ∧ z₁ * Real.exp (-x₀ / a) < x₁ / x₀ ∧
       x₁ / x₀ < z₂ * Real.exp (-x₀ / h_lam) ∧
       z₂ * Real.exp (-x₀ / h_lam) < z₀ * Real.exp (-x₀ / h_lam) ∧
       z₀ * Real.exp (-x₀ / h_lam) < Real.exp (1 - x₀ / h_lam) ∧
       z₂ * Real.exp (-x₀ / h_lam) < z₀ * Real.exp (x₀ / h_lam) ∧
       z₀ * Real.exp (x₀ / h_lam) < Real.exp (1 + x₀ / h_lam)) := by
  intro a lam m
  obtain ⟨x, s, τ₁, hτ₁_pos, hx0, hs0, hs1, hx1_lt, hpos, hs_ode, hx_ode, hs_Ioo, hmax, hmin⟩ :=
    exists_rm_return_trajectory (a := 1 / 4) (lam := 1 / 4) (x₀ := 2)
      (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num [rmPreyResponse_apply]) (by norm_num) (by norm_num [rmPreyResponse_apply])
  have hbounds := rosenzweigMacArthur_predator_min_bounds (x := x) (s := s)
    hτ₁_pos (by norm_num [a]) (by norm_num [m]) (by norm_num [lam]) (by norm_num [a, lam])
    (by rw [hx0]; norm_num [a, lam, rmPreyResponse_apply]) (fun τ _ ↦ ⟨(hpos τ).2, (hpos τ).1⟩)
    (fun τ hτ ↦ hs_ode τ (by linarith [hτ.1])) (fun τ hτ ↦ hx_ode τ (by linarith [hτ.1]))
    hs0 hs1 hs_Ioo
  exact ⟨x, s, τ₁, hτ₁_pos, hx0, hs0, hs1, hx1_lt, hpos, hs_ode, hx_ode, hs_Ioo, hmax, hmin,
    hbounds.2.2⟩


end Papers.arxiv_2311_03069

end
