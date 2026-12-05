module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bialas, Zdzislaw Burda, Desmond A.
   Johnston, "R\'enyi Entropy of Zeta-Urns", arXiv:2307.14472 (v1),
   https://arxiv.org/abs/2307.14472, DOI: https://doi.org/10.1103/PhysRevE.108.064108. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2307_14472.GeneratingFn

import PaperLib.Analysis.SpecialFunctions.RealPolylog
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smoothness and Saddle-Point Solution `α(β, r)`

Formalizes joint `C^∞` smoothness of `Real.polylog β (Real.exp (-α))`, `rMap`, and
`generatingFun` on `ℝ × Set.Ioi 0`, and defines and studies the unique fluid-phase saddle-point
solution `saddleAlpha β r` (`α(β, r)`) from *R\'enyi Entropy of Zeta-Urns* (`arXiv:2307.14472v1`):

* `contDiffAt_polylog_exp_neg`, `contDiffAt_rMap`, `contDiffAt_generatingFun`: joint `C^∞`
  smoothness on `ℝ × Set.Ioi 0` via smooth bump functions and `contDiff_tsum`.
* `saddleAlpha`, `saddleAlpha_pos`, `rMap_saddleAlpha`, `saddleAlpha_eq_iff`: unique solution of
  `rMap β α = r` in `(0, ∞)` for `critR β < r < 1`.
* `strictMonoOn_saddleAlpha_r`, `strictAntiOn_saddleAlpha_beta`, `contDiffAt_saddleAlpha`,
  `hasDerivAt_saddleAlpha_r`, `tendsto_saddleAlpha_nhdsGT_critR`, `tendsto_saddleAlpha_nhdsLT_one`:
  monotonicity, `C^∞` implicit-function regularity, radial derivative, and boundary limits.

## Main declarations

* `contDiffAt_polylog_exp_neg`, `contDiffAt_rMap`, `contDiffAt_generatingFun`.
* `saddleAlpha`, `saddleAlpha_pos`, `rMap_saddleAlpha`, `saddleAlpha_eq_iff`,
  `strictMonoOn_saddleAlpha_r`, `strictAntiOn_saddleAlpha_beta`, `contDiffAt_saddleAlpha`,
  `hasDerivAt_saddleAlpha_r`, `tendsto_saddleAlpha_nhdsGT_critR`, `tendsto_saddleAlpha_nhdsLT_one`.

## Source correspondence

* `main.tex` (`arXiv:2307.14472v1`):
  - Eqs. `(\ref{pr1})`--`(\ref{rc})` (`L284-L304`): `saddleAlpha`, `rMap_saddleAlpha`.
  - Section 3 (`L540-L558`) and Appendix (`L572-L600`): `contDiffAt_saddleAlpha`,
    `hasDerivAt_saddleAlpha_r`, `tendsto_saddleAlpha_nhdsGT_critR`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_14472

open scoped BigOperators Finset Topology ContDiff
open Filter

/-! ### Joint `C^∞` Smoothness on `ℝ × Set.Ioi 0` -/

private lemma iteratedFDeriv_eq_zero_of_outside {f : ℝ → ℝ} {c R x : ℝ} (j : ℕ)
    (hx : x ∉ Metric.closedBall c R) (hsupp : ∀ y, y ∉ Metric.closedBall c R → f y = 0) :
    iteratedFDeriv ℝ j f x = 0 := by
  have hz : f =ᶠ[𝓝[Set.univ] x] 0 := by
    rw [nhdsWithin_univ]
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact hsupp y hy
  rw [← iteratedFDerivWithin_univ, hz.iteratedFDerivWithin_eq (hsupp x hx) j,
    iteratedFDerivWithin_univ, iteratedFDeriv_zero]
  rfl

/-- `(β, α) ↦ Real.polylog β (Real.exp (-α))` is jointly `C^∞` on `ℝ × Set.Ioi 0`. -/
theorem contDiffAt_polylog_exp_neg {β₀ α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ Real.polylog p.1 (Real.exp (-p.2))) (β₀, α₀) := by
  let χ₁ : ContDiffBump β₀ := ⟨1, 2, zero_lt_one, by norm_num⟩
  let χ₂ : ContDiffBump α₀ := ⟨α₀ / 3, α₀ / 2, by positivity, by linarith⟩
  let u : ℕ → ℝ → ℝ := fun n b ↦ χ₁ b * Real.exp (-Real.log (n + 1 : ℝ) * b)
  let v : ℕ → ℝ → ℝ := fun n a ↦ χ₂ a * Real.exp (-(n + 1 : ℝ) * a)
  let g : ℕ → ℝ × ℝ → ℝ := fun n p ↦ u n p.1 * v n p.2
  have hu_cd : ∀ n : ℕ, ContDiff ℝ ∞ (u n) := fun n ↦
    (χ₁.contDiff (n := (⊤ : ℕ∞))).mul ((contDiff_const.mul contDiff_id).exp)
  have hv_cd : ∀ n : ℕ, ContDiff ℝ ∞ (v n) := fun n ↦
    (χ₂.contDiff (n := (⊤ : ℕ∞))).mul ((contDiff_const.mul contDiff_id).exp)
  have hc1_supp : ∀ y, y ∉ Metric.closedBall β₀ 2 → (χ₁ : ℝ → ℝ) y = 0 := fun y hy ↦ by
    rw [Metric.mem_closedBall, not_le] at hy; exact χ₁.zero_of_le_dist hy.le
  have hc2_supp : ∀ y, y ∉ Metric.closedBall α₀ (α₀ / 2) → (χ₂ : ℝ → ℝ) y = 0 := fun y hy ↦ by
    rw [Metric.mem_closedBall, not_le] at hy; exact χ₂.zero_of_le_dist hy.le
  have hu_supp : ∀ n b, b ∉ Metric.closedBall β₀ 2 → u n b = 0 := fun n b hb ↦ by
    simp [u, hc1_supp b hb]
  have hv_supp : ∀ n a, a ∉ Metric.closedBall α₀ (α₀ / 2) → v n a = 0 := fun n a ha ↦ by
    simp [v, hc2_supp a ha]
  have hc1_bdd : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, ‖iteratedFDeriv ℝ j χ₁ b‖ ≤ C := by
    intro j
    have hc : Continuous (fun b : ℝ ↦ ‖iteratedFDeriv ℝ j χ₁ b‖) :=
      ((χ₁.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (mod_cast le_top)).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall β₀ 2).bddAbove_image hc.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun b ↦ ?_⟩
    by_cases hb : b ∈ Metric.closedBall β₀ 2
    · exact (hC ⟨b, hb, rfl⟩).trans (le_max_left _ _)
    · simp [iteratedFDeriv_eq_zero_of_outside j hb hc1_supp]
  have hc2_bdd : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, ‖iteratedFDeriv ℝ j χ₂ a‖ ≤ C := by
    intro j
    have hc : Continuous (fun a : ℝ ↦ ‖iteratedFDeriv ℝ j χ₂ a‖) :=
      ((χ₂.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (mod_cast le_top)).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall α₀ (α₀ / 2)).bddAbove_image hc.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun a ↦ ?_⟩
    by_cases ha : a ∈ Metric.closedBall α₀ (α₀ / 2)
    · exact (hC ⟨a, ha, rfl⟩).trans (le_max_left _ _)
    · simp [iteratedFDeriv_eq_zero_of_outside j ha hc2_supp]
  have hu_bnd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ b : ℝ,
      ‖iteratedFDeriv ℝ k (u n) b‖ ≤ C * (n + 1 : ℝ) ^ (|β₀| + 2 + k) := by
    intro k
    choose C₁ hC₁0 hC₁ using hc1_bdd
    refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C₁ i,
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC₁0 i), fun n b ↦ ?_⟩
    by_cases hb : b ∈ Metric.closedBall β₀ 2
    · have hb_abs : |b| ≤ |β₀| + 2 := by
        have h := Metric.mem_closedBall.mp hb
        rw [Real.dist_eq] at h
        linarith [abs_sub_abs_le_abs_sub b β₀]
      have hexp_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (-Real.log (n + 1 : ℝ) * t)) :=
        (contDiff_const.mul contDiff_id).exp
      have hmul := norm_iteratedFDeriv_mul_le (χ₁.contDiff (n := (⊤ : ℕ∞)))
        hexp_cd b (n := k) (WithTop.coe_le_coe.mpr le_top)
      refine hmul.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := hC₁ i b
      have hexp : ‖iteratedFDeriv ℝ (k - i) (fun t : ℝ ↦ Real.exp (-Real.log (n + 1 : ℝ) * t)) b‖ ≤
          (n + 1 : ℝ) ^ (|β₀| + 2 + k) := by
        have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul,
          Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
          abs_of_nonneg (Real.log_nonneg hn1), abs_of_pos (Real.exp_pos _)]
        have hlog_le : Real.log (n + 1 : ℝ) ≤ (n + 1 : ℝ) :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have hpow1 : Real.log (n + 1 : ℝ) ^ (k - i : ℕ) ≤ (n + 1 : ℝ) ^ (k : ℝ) := by
          calc
            Real.log (n + 1 : ℝ) ^ (k - i : ℕ) ≤ (n + 1 : ℝ) ^ (k - i : ℕ) :=
              pow_le_pow_left₀ (Real.log_nonneg hn1) hlog_le _
            _ ≤ (n + 1 : ℝ) ^ k :=
              pow_le_pow_right₀ hn1 (Nat.sub_le k i)
            _ = (n + 1 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
        have hexp_le : Real.exp (-Real.log (n + 1 : ℝ) * b) ≤ (n + 1 : ℝ) ^ (|β₀| + 2) := by
          have harg : -Real.log (n + 1 : ℝ) * b ≤ (|β₀| + 2) * Real.log (n + 1 : ℝ) := by
            nlinarith [neg_abs_le b, Real.log_nonneg hn1]
          calc
            Real.exp (-Real.log (n + 1 : ℝ) * b) ≤ Real.exp ((|β₀| + 2) * Real.log (n + 1 : ℝ)) :=
              Real.exp_le_exp.mpr harg
            _ = (n + 1 : ℝ) ^ (|β₀| + 2) := by
              rw [mul_comm, Real.rpow_def_of_pos (by positivity)]
        calc
          Real.log (n + 1 : ℝ) ^ (k - i : ℕ) * Real.exp (-Real.log (n + 1 : ℝ) * b)
              ≤ (n + 1 : ℝ) ^ (k : ℝ) * (n + 1 : ℝ) ^ (|β₀| + 2) :=
                mul_le_mul hpow1 hexp_le (Real.exp_pos _).le (by positivity)
          _ = (n + 1 : ℝ) ^ (|β₀| + 2 + k) := by
                rw [← Real.rpow_add (by positivity)]; congr 1; ring
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) hexp
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC₁0 i))
    · rw [iteratedFDeriv_eq_zero_of_outside k hb (hu_supp n), norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC₁0 i))
        (by positivity)
  have hv_bnd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ a : ℝ,
      ‖iteratedFDeriv ℝ k (v n) a‖ ≤ C * (n + 1 : ℝ) ^ k * Real.exp (-(α₀ / 2) * (n + 1 : ℝ)) := by
    intro k
    choose C₂ hC₂0 hC₂ using hc2_bdd
    refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C₂ i,
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC₂0 i), fun n a ↦ ?_⟩
    by_cases ha : a ∈ Metric.closedBall α₀ (α₀ / 2)
    · have ha_lo : α₀ / 2 ≤ a := by
        have h := Metric.mem_closedBall.mp ha
        rw [Real.dist_eq, abs_le] at h
        linarith
      have hexp_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (-(n + 1 : ℝ) * t)) :=
        (contDiff_const.mul contDiff_id).exp
      have hmul := norm_iteratedFDeriv_mul_le (χ₂.contDiff (n := (⊤ : ℕ∞)))
        hexp_cd a (n := k) (WithTop.coe_le_coe.mpr le_top)
      refine hmul.trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h2 := hC₂ i a
      have hexp : ‖iteratedFDeriv ℝ (k - i) (fun t : ℝ ↦ Real.exp (-(n + 1 : ℝ) * t)) a‖ ≤
          (n + 1 : ℝ) ^ k * Real.exp (-(α₀ / 2) * (n + 1 : ℝ)) := by
        have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul,
          Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < n + 1), abs_of_pos (Real.exp_pos _)]
        have hpow : (n + 1 : ℝ) ^ (k - i : ℕ) ≤ (n + 1 : ℝ) ^ k :=
          pow_le_pow_right₀ hn1 (Nat.sub_le k i)
        have hexp_le : Real.exp (-(n + 1 : ℝ) * a) ≤ Real.exp (-(α₀ / 2) * (n + 1 : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul hpow hexp_le (Real.exp_pos _).le (by positivity)
      calc
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ₂ a‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun t : ℝ ↦ Real.exp (-(n + 1 : ℝ) * t)) a‖
            ≤ (k.choose i : ℝ) * C₂ i * ((n + 1 : ℝ) ^ k * Real.exp (-(α₀ / 2) * (n + 1 : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hexp
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC₂0 i))
        _ = (k.choose i : ℝ) * C₂ i * (n + 1 : ℝ) ^ k * Real.exp (-(α₀ / 2) * (n + 1 : ℝ)) := by
              ring
    · rw [iteratedFDeriv_eq_zero_of_outside k ha (hv_supp n), norm_zero]
      exact mul_nonneg
        (mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC₂0 i))
          (by positivity))
        (Real.exp_pos _).le
  have hgeom : ∀ c : ℝ, 0 < c → ∀ m : ℕ,
      Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ m * Real.exp (-c * (n + 1 : ℝ))) := by
    intro c hc m
    let r : ℝ := Real.exp (-(c / 2))
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let C : ℝ := ((m + 1).factorial : ℝ) / (c / 2) ^ (m + 1)
    have hle : ∀ n : ℕ, (n + 1 : ℝ) ^ m * Real.exp (-c * (n + 1 : ℝ)) ≤ C * r ^ (n + 1) := by
      intro n
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
      have h1 : (n + 1 : ℝ) ^ m ≤ (n + 1 : ℝ) ^ (m + 1) :=
        pow_le_pow_right₀ hn1 (Nat.le_succ m)
      have hpow : ((c / 2) * (n + 1 : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
          Real.exp ((c / 2) * (n + 1 : ℝ)) :=
        Real.pow_div_factorial_le_exp _ (by positivity) _
      have hpow' : (n + 1 : ℝ) ^ (m + 1) ≤ C * Real.exp ((c / 2) * (n + 1 : ℝ)) := by
        rw [mul_pow, div_le_iff₀ (by positivity)] at hpow
        have hpos : 0 < (c / 2) ^ (m + 1) := by positivity
        dsimp only [C]
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        linarith
      have h2 : (n + 1 : ℝ) ^ m ≤ C * Real.exp ((c / 2) * (n + 1 : ℝ)) := h1.trans hpow'
      have hexp_r : Real.exp (-(c / 2) * (n + 1 : ℝ)) = r ^ (n + 1) := by
        dsimp only [r]
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      calc
        (n + 1 : ℝ) ^ m * Real.exp (-c * (n + 1 : ℝ))
            ≤ C * Real.exp ((c / 2) * (n + 1 : ℝ)) * Real.exp (-c * (n + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = C * Real.exp (-(c / 2) * (n + 1 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ = C * r ^ (n + 1) := by rw [hexp_r]
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) hle ?_
    exact ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective).mul_left C
  have hg_cd : ∀ n : ℕ, ContDiff ℝ ∞ (g n) := fun n ↦
    ((hu_cd n).comp contDiff_fst).mul ((hv_cd n).comp contDiff_snd)
  have hv_sum : ∀ k : ℕ, ∃ B : ℕ → ℝ, Summable B ∧
      ∀ n : ℕ, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ k (g n) p‖ ≤ B n := by
    intro k
    choose Cu hCu0 hCu using hu_bnd
    choose Cv hCv0 hCv using fun i : ℕ ↦ hv_bnd (k - i)
    let K : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cu i * Cv i
    let m : ℕ := Nat.ceil (|β₀| + 2 + 2 * k)
    let B : ℕ → ℝ := fun n ↦ K * ((n + 1 : ℝ) ^ m * Real.exp (-(α₀ / 2) * (n + 1 : ℝ)))
    refine ⟨B, (hgeom (α₀ / 2) (half_pos hα₀) m).mul_left K, fun n p ↦ ?_⟩
    have hmul := norm_iteratedFDeriv_mul_le ((hu_cd n).comp contDiff_fst)
      ((hv_cd n).comp contDiff_snd) p (n := k) (WithTop.coe_le_coe.mpr le_top)
    refine hmul.trans ?_
    have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simp [Prod.norm_def]
    have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simp [Prod.norm_def]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (u n ∘ Prod.fst) p‖ *
            ‖iteratedFDeriv ℝ (k - i) (v n ∘ Prod.snd) p‖ ≤
          (k.choose i : ℝ) * Cu i * Cv i *
            ((n + 1 : ℝ) ^ m * Real.exp (-(α₀ / 2) * (n + 1 : ℝ))) := by
      intro i hi
      have hik_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hfu : ‖iteratedFDeriv ℝ i (u n ∘ Prod.fst) p‖ ≤ ‖iteratedFDeriv ℝ i (u n) p.1‖ := by
        change ‖iteratedFDeriv ℝ i (u n ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) p‖ ≤ _
        rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right (hu_cd n) p
          (WithTop.coe_le_coe.mpr le_top)]
        refine ((iteratedFDeriv ℝ i (u n) p.1).norm_compContinuousLinearMap_le _).trans ?_
        have hprod : (∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖) ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hfst)
        simpa using mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      have hfv : ‖iteratedFDeriv ℝ (k - i) (v n ∘ Prod.snd) p‖ ≤
          ‖iteratedFDeriv ℝ (k - i) (v n) p.2‖ := by
        change ‖iteratedFDeriv ℝ (k - i) (v n ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p‖ ≤ _
        rw [(ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right (hv_cd n) p
          (WithTop.coe_le_coe.mpr le_top)]
        refine ((iteratedFDeriv ℝ (k - i) (v n) p.2).norm_compContinuousLinearMap_le _).trans ?_
        have hprod : (∏ _ : Fin (k - i), ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖) ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hsnd)
        simpa using mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      have hpow_le : (n + 1 : ℝ) ^ (|β₀| + 2 + i) * (n + 1 : ℝ) ^ (k - i : ℕ) ≤
          (n + 1 : ℝ) ^ m := by
        have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
        have h1 : (n + 1 : ℝ) ^ (|β₀| + 2 + i) * (n + 1 : ℝ) ^ (k - i : ℕ) =
            (n + 1 : ℝ) ^ (|β₀| + 2 + i + (k - i : ℕ)) := by
          rw [← Real.rpow_natCast (n + 1 : ℝ) (k - i), ← Real.rpow_add (by positivity)]
        rw [h1, ← Real.rpow_natCast (n + 1 : ℝ) m]
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        have hik : (i : ℝ) + ((k - i : ℕ) : ℝ) ≤ (2 * k : ℝ) := by
          have : (i : ℝ) ≤ k := by exact_mod_cast hik_le
          have : ((k - i : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k i
          linarith
        have hm : |β₀| + 2 + 2 * k ≤ (m : ℝ) := Nat.le_ceil _
        linarith
      calc
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (u n ∘ Prod.fst) p‖ *
            ‖iteratedFDeriv ℝ (k - i) (v n ∘ Prod.snd) p‖
            ≤ (k.choose i : ℝ) * (Cu i * (n + 1 : ℝ) ^ (|β₀| + 2 + i)) *
                (Cv i * (n + 1 : ℝ) ^ (k - i : ℕ) * Real.exp (-(α₀ / 2) * (n + 1 : ℝ))) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (hfu.trans (hCu i n p.1)) (Nat.cast_nonneg _))
                (hfv.trans (hCv i n p.2)) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCu0 i) (by positivity)))
        _ = (k.choose i : ℝ) * Cu i * Cv i *
              (((n + 1 : ℝ) ^ (|β₀| + 2 + i) * (n + 1 : ℝ) ^ (k - i : ℕ)) *
                Real.exp (-(α₀ / 2) * (n + 1 : ℝ))) := by ring
        _ ≤ (k.choose i : ℝ) * Cu i * Cv i *
              ((n + 1 : ℝ) ^ m * Real.exp (-(α₀ / 2) * (n + 1 : ℝ))) := by
              have hle_pos : 0 ≤ (k.choose i : ℝ) * Cu i * Cv i :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCu0 i)) (hCv0 i)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) hle_pos
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    dsimp only [B, K]
    rw [← Finset.sum_mul]
  choose B hB_sum hB_bnd using hv_sum
  have hsum_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ∑' n : ℕ, g n p) :=
    contDiff_tsum hg_cd (fun k _ ↦ hB_sum k) (fun k n p _ ↦ hB_bnd k n p)
  have heq : (fun p : ℝ × ℝ ↦ ∑' n : ℕ, g n p) =ᶠ[nhds (β₀, α₀)]
      (fun p : ℝ × ℝ ↦ Real.polylog p.1 (Real.exp (-p.2))) := by
    have hmem : Set.Ioo (β₀ - 1) (β₀ + 1) ×ˢ Set.Ioo (α₀ - α₀ / 3) (α₀ + α₀ / 3) ∈
        nhds (β₀, α₀) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    filter_upwards [hmem] with p hp
    have h1 : χ₁ p.1 = 1 := χ₁.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(1 : ℝ) ≤ p.1 - β₀ ∧ p.1 - β₀ ≤ 1
      constructor <;> linarith [hp.1.1, hp.1.2])
    have h2 : χ₂ p.2 = 1 := χ₂.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(α₀ / 3) ≤ p.2 - α₀ ∧ p.2 - α₀ ≤ α₀ / 3
      constructor <;> linarith [hp.2.1, hp.2.2])
    rw [Real.polylog_def]
    refine tsum_congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    dsimp only [g, u, v]
    rw [h1, h2, one_mul, one_mul, ← Real.exp_add, Real.rpow_def_of_pos hn,
      ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    push_cast
    ring
  exact hsum_cd.contDiffAt.congr_of_eventuallyEq heq.symm

/-- `rMap` is jointly `C^∞` on `{ (β, α) : 0 < α }`. -/
theorem contDiffAt_rMap {β₀ α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ rMap p.1 p.2) (β₀, α₀) := by
  have h1 := contDiffAt_polylog_exp_neg (β₀ := β₀) hα₀
  have h2 : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ ↦ Real.polylog (p.1 - 1) (Real.exp (-p.2))) (β₀, α₀) :=
    (contDiffAt_polylog_exp_neg (β₀ := β₀ - 1) hα₀).comp (β₀, α₀)
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffAt
  have hne : Real.polylog (β₀ - 1) (Real.exp (-α₀)) ≠ 0 :=
    (Real.polylog_pos (β₀ - 1) ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα₀)⟩).ne'
  exact (h1.div h2 hne).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ rMap_def p.1 p.2)

/-- `generatingFun` is jointly `C^∞` on `{ (β, α) : 0 < α }`. -/
theorem contDiffAt_generatingFun {β₀ α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ generatingFun p.1 p.2) (β₀, α₀) := by
  have hpos : Real.polylog β₀ (Real.exp (-α₀)) ≠ 0 :=
    (Real.polylog_pos β₀ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα₀)⟩).ne'
  exact ((contDiffAt_polylog_exp_neg hα₀).log hpos).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ generatingFun_def p.1 p.2)

/-! ### Saddle-Point Solution `α(β, r)` -/

private lemma exists_unique_rMap_eq (β : ℝ) {r : ℝ} (hr1 : critR β < r) (hr2 : r < 1) :
    ∃! α : ℝ, 0 < α ∧ rMap β α = r := by
  have him : r ∈ rMap β '' Set.Ioi 0 := by rw [image_rMap_Ioi]; exact ⟨hr1, hr2⟩
  rcases him with ⟨α, hα, rfl⟩
  refine ⟨α, ⟨hα, rfl⟩, fun α' hα' ↦ ?_⟩
  exact (strictMonoOn_rMap_alpha β).injOn hα'.1 hα hα'.2

/-- Saddle-point fugacity exponent `α(β, r) > 0` solving `rMap β α = r` in the fluid phase
`critR β < r < 1`, totalized to `0` outside. -/
noncomputable def saddleAlpha (β r : ℝ) : ℝ :=
  if h : critR β < r ∧ r < 1 then
    Classical.choose (exists_unique_rMap_eq β h.1 h.2).exists
  else 0

/-- For `critR β < r < 1`, `0 < saddleAlpha β r`. -/
theorem saddleAlpha_pos {β r : ℝ} (hr1 : critR β < r) (hr2 : r < 1) :
    0 < saddleAlpha β r := by
  simp only [saddleAlpha, hr1, hr2, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unique_rMap_eq β hr1 hr2).exists).1

/-- For `critR β < r < 1`, `rMap β (saddleAlpha β r) = r`. -/
theorem rMap_saddleAlpha {β r : ℝ} (hr1 : critR β < r) (hr2 : r < 1) :
    rMap β (saddleAlpha β r) = r := by
  simp only [saddleAlpha, hr1, hr2, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unique_rMap_eq β hr1 hr2).exists).2

/-- Uniqueness characterization of `saddleAlpha β r` for `critR β < r < 1`. -/
theorem saddleAlpha_eq_iff {β r α : ℝ} (hr1 : critR β < r) (hr2 : r < 1) (hα : 0 < α) :
    saddleAlpha β r = α ↔ rMap β α = r :=
  ⟨fun h ↦ h ▸ rMap_saddleAlpha hr1 hr2,
   fun h ↦ (exists_unique_rMap_eq β hr1 hr2).unique
     ⟨saddleAlpha_pos hr1 hr2, rMap_saddleAlpha hr1 hr2⟩ ⟨hα, h⟩⟩

/-- For fixed `β`, `saddleAlpha β` is strictly increasing on `(critR β, 1)`. -/
theorem strictMonoOn_saddleAlpha_r (β : ℝ) :
    StrictMonoOn (saddleAlpha β) (Set.Ioo (critR β) 1) := by
  intro r₁ hr₁ r₂ hr₂ hr
  by_contra hle
  push Not at hle
  have hrm := (strictMonoOn_rMap_alpha β).monotoneOn
    (saddleAlpha_pos hr₂.1 hr₂.2) (saddleAlpha_pos hr₁.1 hr₁.2) hle
  rw [rMap_saddleAlpha hr₁.1 hr₁.2, rMap_saddleAlpha hr₂.1 hr₂.2] at hrm
  linarith

/-- For fixed `r ∈ (0, 1)`, `β ↦ saddleAlpha β r` is strictly decreasing on the fluid set
`{β : ℝ | critR β < r}`. -/
theorem strictAntiOn_saddleAlpha_beta {r : ℝ} (hr1 : r < 1) :
    StrictAntiOn (fun β ↦ saddleAlpha β r) {β : ℝ | critR β < r} := by
  intro β₁ hβ₁ β₂ hβ₂ hβ
  by_contra hle
  push Not at hle
  have hα₁ : 0 < saddleAlpha β₁ r := saddleAlpha_pos hβ₁ hr1
  have hα₂ : 0 < saddleAlpha β₂ r := saddleAlpha_pos hβ₂ hr1
  have h1 : rMap β₁ (saddleAlpha β₁ r) < rMap β₂ (saddleAlpha β₁ r) :=
    strictMono_rMap_beta hα₁ hβ
  have h2 := (strictMonoOn_rMap_alpha β₂).monotoneOn hα₁ hα₂ hle
  rw [rMap_saddleAlpha hβ₁ hr1] at h1
  rw [rMap_saddleAlpha hβ₂ hr1] at h2
  linarith

/-- Joint `C^∞` smoothness of `(β, r) ↦ saddleAlpha β r` on `{ (β, r) | critR β < r < 1 }`. -/
theorem contDiffAt_saddleAlpha {β₀ r₀ : ℝ} (hr1 : critR β₀ < r₀) (hr2 : r₀ < 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ saddleAlpha p.1 p.2) (β₀, r₀) := by
  let α₀ : ℝ := saddleAlpha β₀ r₀
  have hα₀ : 0 < α₀ := saddleAlpha_pos hr1 hr2
  let F : (ℝ × ℝ) × ℝ → ℝ := fun u ↦ rMap u.1.1 u.2 - u.1.2
  have hF_cd : ContDiffAt ℝ ∞ F ((β₀, r₀), α₀) := by
    have hmap : ContDiffAt ℝ ∞ (fun u : (ℝ × ℝ) × ℝ ↦ rMap u.1.1 u.2) ((β₀, r₀), α₀) :=
      (contDiffAt_rMap hα₀).comp ((β₀, r₀), α₀)
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
    exact hmap.sub (contDiff_snd.comp contDiff_fst).contDiffAt
  have hF_val : F ((β₀, r₀), α₀) = 0 := by
    simp [F, α₀, rMap_saddleAlpha hr1 hr2]
  let d : ℝ := deriv (rMap β₀) α₀
  have hd_pos : 0 < d := deriv_rMap_alpha_pos β₀ hα₀
  have hd_fderiv : fderiv ℝ F ((β₀, r₀), α₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
      d • ContinuousLinearMap.id ℝ ℝ := by
    have hrm := hasDerivAt_rMap_alpha β₀ hα₀
    have hrm_d : HasDerivAt (rMap β₀) d α₀ := by simpa [d, hrm.deriv] using hrm
    have hslice : HasDerivAt (fun a : ℝ ↦ F ((β₀, r₀), a)) d α₀ := by
      simpa [F] using hrm_d.sub_const r₀
    have hf1 : HasFDerivAt (fun a : ℝ ↦ F ((β₀, r₀), a))
        (fderiv ℝ F ((β₀, r₀), α₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) α₀ := by
      have hinr : HasFDerivAt (fun a : ℝ ↦ ((β₀, r₀), a))
          (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) α₀ :=
        (hasFDerivAt_const (β₀, r₀) α₀).prodMk (hasFDerivAt_id α₀)
      exact (hF_cd.differentiableAt (by simp)).hasFDerivAt.comp α₀ hinr
    have hf2 : HasFDerivAt (fun a : ℝ ↦ F ((β₀, r₀), a)) (d • ContinuousLinearMap.id ℝ ℝ) α₀ := by
      convert hslice.hasFDerivAt using 1
      apply ContinuousLinearMap.ext
      intro x
      simp [smul_eq_mul, mul_comm]
    exact hf1.unique hf2
  have hinv : (fderiv ℝ F ((β₀, r₀), α₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [hd_fderiv]
    let e : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun x ↦ d * x
        invFun := fun x ↦ d⁻¹ * x
        left_inv := fun x ↦ by field_simp [hd_pos.ne']
        right_inv := fun x ↦ by field_simp [hd_pos.ne']
        map_add' := fun x y ↦ by ring
        map_smul' := fun c x ↦ by simp; ring
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨e, ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    simp [e, smul_eq_mul]
  let ψ := hF_cd.implicitFunction (by simp) hinv
  have hψ_cd : ContDiffAt ℝ ∞ ψ (β₀, r₀) := hF_cd.contDiffAt_implicitFunction (by simp) hinv
  have hψ_self : ψ (β₀, r₀) = α₀ := hF_cd.implicitFunction_apply_self (by simp) hinv
  have hψ_pos : ∀ᶠ p in nhds (β₀, r₀), 0 < ψ p :=
    (hψ_cd.continuousAt.eventually (Ioi_mem_nhds (hψ_self ▸ hα₀)))
  have hψ_eq : ∀ᶠ p in nhds (β₀, r₀), F (p, ψ p) = F ((β₀, r₀), α₀) :=
    hF_cd.eventually_apply_implicitFunction (by simp) hinv
  have hψ_sa : ∀ᶠ p in nhds (β₀, r₀), ψ p = saddleAlpha p.1 p.2 := by
    filter_upwards [hψ_pos, hψ_eq] with p hp_pos hp_eq
    rw [hF_val] at hp_eq
    have hrp : rMap p.1 (ψ p) = p.2 := sub_eq_zero.mp hp_eq
    have him : p.2 ∈ Set.Ioo (critR p.1) 1 := by
      rw [← image_rMap_Ioi p.1]
      exact ⟨ψ p, hp_pos, hrp⟩
    exact (saddleAlpha_eq_iff him.1 him.2 hp_pos).mpr hrp |>.symm
  exact hψ_cd.congr_of_eventuallyEq (EventuallyEq.symm hψ_sa)

/-- Radial derivative `∂_r α(β, r) = (∂_α rMap(β, α))⁻¹ > 0` for `critR β < r < 1`. -/
theorem hasDerivAt_saddleAlpha_r {β r : ℝ} (hr1 : critR β < r) (hr2 : r < 1) :
    HasDerivAt (saddleAlpha β) (deriv (rMap β) (saddleAlpha β r))⁻¹ r := by
  have hcd : ContDiffAt ℝ ∞ (saddleAlpha β) r :=
    (contDiffAt_saddleAlpha hr1 hr2).comp r ((contDiff_const.prodMk contDiff_id).contDiffAt)
  have hdiff : DifferentiableAt ℝ (saddleAlpha β) r := hcd.differentiableAt (by simp)
  have hcomp : HasDerivAt (fun x ↦ rMap β (saddleAlpha β x))
      (deriv (rMap β) (saddleAlpha β r) * deriv (saddleAlpha β) r) r :=
    (hasDerivAt_rMap_alpha β (saddleAlpha_pos hr1 hr2)).congr_deriv
      ((hasDerivAt_rMap_alpha β (saddleAlpha_pos hr1 hr2)).deriv.symm) |>.comp r
      hdiff.hasDerivAt
  have hid : HasDerivAt (fun x ↦ rMap β (saddleAlpha β x)) 1 r := by
    refine (hasDerivAt_id r).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr1 hr2] with x hx
    exact rMap_saddleAlpha hx.1 hx.2
  have heq : deriv (rMap β) (saddleAlpha β r) * deriv (saddleAlpha β) r = 1 :=
    hcomp.unique hid
  have hval : deriv (saddleAlpha β) r = (deriv (rMap β) (saddleAlpha β r))⁻¹ :=
    eq_inv_of_mul_eq_one_right heq
  exact hval ▸ hdiff.hasDerivAt

/-- As `r → critR β⁺`, `saddleAlpha β r → 0⁺`. -/
theorem tendsto_saddleAlpha_nhdsGT_critR (β : ℝ) :
    Tendsto (saddleAlpha β) (nhdsWithin (critR β) (Set.Ioi (critR β)))
      (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
  · have hrm_gt : critR β < rMap β (ε / 2) := by
      have him : rMap β (ε / 2) ∈ Set.Ioo (critR β) 1 := by
        rw [← image_rMap_Ioi]; exact ⟨ε / 2, half_pos hε, rfl⟩
      exact him.1
    filter_upwards [Ioo_mem_nhdsGT hrm_gt] with r hr
    have hr_lt1 : r < 1 := hr.2.trans (rMap_lt_one β (half_pos hε))
    have hα_pos : 0 < saddleAlpha β r := saddleAlpha_pos hr.1 hr_lt1
    have hα_lt : saddleAlpha β r < ε / 2 := by
      by_contra hle
      push Not at hle
      have hrm := (strictMonoOn_rMap_alpha β).monotoneOn (half_pos hε) hα_pos hle
      rw [rMap_saddleAlpha hr.1 hr_lt1] at hrm
      linarith [hr.2]
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    linarith
  · filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
    exact saddleAlpha_pos hr.1 hr.2

/-- As `r → 1⁻`, `saddleAlpha β r → +∞`. -/
theorem tendsto_saddleAlpha_nhdsLT_one (β : ℝ) :
    Tendsto (saddleAlpha β) (nhdsWithin 1 (Set.Iio 1)) atTop := by
  rw [tendsto_atTop]
  intro M
  let α₀ : ℝ := max M 1
  have hα₀ : 0 < α₀ := by positivity
  have hrm_gt : critR β < rMap β α₀ := by
    have him : rMap β α₀ ∈ Set.Ioo (critR β) 1 := by
      rw [← image_rMap_Ioi]; exact ⟨α₀, hα₀, rfl⟩
    exact him.1
  have hrm_lt1 : rMap β α₀ < 1 := rMap_lt_one β hα₀
  filter_upwards [Ioo_mem_nhdsLT hrm_lt1] with r hr
  have hr_gt : critR β < r := hrm_gt.trans hr.1
  have hle : α₀ ≤ saddleAlpha β r := by
    by_contra hlt
    push Not at hlt
    have hrm := (strictMonoOn_rMap_alpha β).monotoneOn
      (saddleAlpha_pos hr_gt hr.2) hα₀ hlt.le
    rw [rMap_saddleAlpha hr_gt hr.2] at hrm
    linarith [hr.1]
  exact (le_max_left M 1).trans hle

end Papers.arxiv_2307_14472
