module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v2), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.SeriesAndProb

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geometry and Helpers for `(L₀, L₁)`-Smooth AdaGrad-Norm (`arXiv:2305.18471v2`)

Formalization of Lemma 4 (`lem: descent_nonsmooth`, `Appendix.tex:451–457`), ball-chaining
gradient estimates under `(L₀, L₁)`-smoothness, and measurability/integrability infrastructure for
`NonUniformSmoothBase.lean` and `NonUniformSmooth.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_18471

open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace BigOperators Topology

/-! ## Section 1: Descent Lemma and Chaining under `(L₀, L₁)`-Smoothness -/

section L0L1SmoothGeometry

private theorem apply_le_add_inner_add_div_norm_sq_of_segment {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_cont : Continuous (gradient f)) {x y : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient f (x + t • (y - x)) - gradient f x‖ ≤ M * (t * ‖y - x‖)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (M / 2) * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  let dφ : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • (y - x)), y - x⟫
  have hd : ∀ t : ℝ, HasDerivAt φ (dφ t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa only [dφ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hf_diff (x + t • (y - x))).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  have hdφ_cont : Continuous dφ := continuous_inner.comp
    ((hf_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).prodMk
      continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hd t) (hdφ_cont.intervalIntegrable 0 1)
  have hmono : ∫ t in (0 : ℝ)..1, (dφ t - ⟪gradient f x, y - x⟫) ≤
      ∫ t in (0 : ℝ)..1, (M * ‖y - x‖ ^ 2) * t :=
    intervalIntegral.integral_mono_on zero_le_one
      ((hdφ_cont.sub continuous_const).intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht ↦ by
      calc dφ t - ⟪gradient f x, y - x⟫
          = ⟪gradient f (x + t • (y - x)) - gradient f x, y - x⟫ := by simp [dφ, inner_sub_left]
        _ ≤ ‖gradient f (x + t • (y - x)) - gradient f x‖ * ‖y - x‖ := real_inner_le_norm _ _
        _ ≤ (M * (t * ‖y - x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (hlip t ht) (norm_nonneg _)
        _ = (M * ‖y - x‖ ^ 2) * t := by ring
  have hrhs : ∫ t in (0 : ℝ)..1, (M * ‖y - x‖ ^ 2) * t = (M / 2) * ‖y - x‖ ^ 2 := by
    have hid : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (f := fun s : ℝ ↦ s ^ 2 / 2) (f' := fun t : ℝ ↦ t)
        (fun s _ ↦ by simpa using (hasDerivAt_pow 2 s).div_const 2)
        (continuous_id.intervalIntegrable 0 1)
      rw [h]; norm_num
    rw [intervalIntegral.integral_const_mul, hid]; ring
  have hsub : f y - f x - ⟪gradient f x, y - x⟫ =
      ∫ t in (0 : ℝ)..1, (dφ t - ⟪gradient f x, y - x⟫) := by
    rw [intervalIntegral.integral_sub (hdφ_cont.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), hftc]; simp [φ]
  linarith

/-- **Lemma 4 (`lem: descent_nonsmooth`, `Appendix.tex:451–457`)**: quadratic upper bound along
short steps `‖w₁ - w₂‖ ≤ 1 / L₁` for `(L₀, L₁)`-smooth functions. -/
theorem IsL0L1Smooth.apply_le_add_inner_add_div_norm_sq {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw : ‖w₁ - w₂‖ ≤ 1 / L₁) :
    f w₁ ≤ f w₂ + ⟪gradient f w₂, w₁ - w₂⟫ +
      ((L₀ + L₁ * ‖gradient f w₂‖) / 2) * ‖w₁ - w₂‖ ^ 2 := by
  rcases isL0L1Smooth_iff.mp hf with ⟨_, _, hf_diff, hf_lip⟩
  refine apply_le_add_inner_add_div_norm_sq_of_segment hf_diff hf.continuous_gradient fun t ht ↦ ?_
  have hdist : ‖w₂ - (w₂ + t • (w₁ - w₂))‖ = t * ‖w₁ - w₂‖ := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
  have hstep := hf_lip w₂ (w₂ + t • (w₁ - w₂))
    (hdist ▸ (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw)
  rw [norm_sub_rev] at hstep; exact hstep.trans_eq (by rw [hdist]; ring)

/-- Elementary step-chaining bound for `(L₀, L₁)`-smooth gradients over distance `k / L₁`. -/
theorem IsL0L1Smooth.norm_gradient_le_pow_two {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (x y : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : ‖y - x‖ ≤ (k : ℝ) / L₁) :
    L₀ + L₁ * ‖gradient f y‖ ≤ (2 : ℝ) ^ k * (L₀ + L₁ * ‖gradient f x‖) := by
  rcases isL0L1Smooth_iff.mp hf with ⟨hL₀, hL₁, _, hf_lip⟩
  induction k generalizing y with
  | zero => simp only [Nat.cast_zero, zero_div, norm_le_zero_iff, sub_eq_zero] at hk; simp [hk]
  | succ m ih =>
    let r : ℝ := (m : ℝ) / ((m : ℝ) + 1); let z := x + r • (y - x)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hhk : ‖y - x‖ ≤ ((m : ℝ) + 1) / L₁ := by simpa [Nat.cast_succ] using hk
    have hzx : ‖z - x‖ ≤ (m : ℝ) / L₁ := by
      rw [show z - x = r • (y - x) by simp [z], norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hhk (by positivity)).trans_eq
        (by dsimp only [r]; field_simp [hm1_pos.ne'])
    have hzy_eq : z - y = (-(1 / ((m : ℝ) + 1))) • (y - x) := by
      dsimp only [z, r]
      rw [show x + ((m : ℝ) / ((m : ℝ) + 1)) • (y - x) - y =
          ((m : ℝ) / ((m : ℝ) + 1)) • (y - x) - (1 : ℝ) • (y - x) by rw [one_smul]; abel,
        ← sub_smul]; congr 1; field_simp [hm1_pos.ne']; ring
    have hzy : ‖z - y‖ ≤ 1 / L₁ := by
      rw [hzy_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hm1_pos)]
      exact (mul_le_mul_of_nonneg_left hhk (by positivity)).trans_eq (by field_simp [hm1_pos.ne'])
    have hmul_zy : L₁ * ‖gradient f z - gradient f y‖ ≤ L₁ * ‖gradient f z‖ + L₀ :=
      (mul_le_mul_of_nonneg_left ((hf_lip z y hzy).trans (mul_le_mul_of_nonneg_left hzy
        (by positivity))) hL₁.le).trans_eq (by field_simp [hL₁.ne'])
    have htri : ‖gradient f y‖ ≤ ‖gradient f z‖ + ‖gradient f z - gradient f y‖ := by
      simpa [norm_sub_rev] using norm_add_le (gradient f z) (gradient f y - gradient f z)
    calc L₀ + L₁ * ‖gradient f y‖
        ≤ L₀ + L₁ * (‖gradient f z‖ + ‖gradient f z - gradient f y‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left htri hL₁.le) L₀
      _ ≤ 2 * (L₀ + L₁ * ‖gradient f z‖) := by linarith [hmul_zy]
      _ ≤ 2 * ((2 : ℝ) ^ m * (L₀ + L₁ * ‖gradient f x‖)) :=
          mul_le_mul_of_nonneg_left (ih z hzx) (by norm_num)
      _ = (2 : ℝ) ^ (m + 1) * (L₀ + L₁ * ‖gradient f x‖) := by rw [pow_succ']; ring

/-- Local gradient-Lipschitz bound on any ball `‖y - x‖ ≤ R` under `(L₀, L₁)`-smoothness. -/
theorem IsL0L1Smooth.norm_gradient_sub_le_of_norm_le {d : ℕ} {L₀ L₁ R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖y - x‖ ≤ R) :
    ‖gradient f y - gradient f x‖ ≤
      ((2 : ℝ) ^ Nat.ceil (L₁ * R) * (L₀ + L₁ * ‖gradient f x‖)) * ‖y - x‖ := by
  rcases isL0L1Smooth_iff.mp hf with ⟨hL₀, hL₁, _, hf_lip⟩
  set k : ℕ := Nat.ceil (L₁ * R)
  rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk_pos_nat
  · have hR0 := nonpos_of_mul_nonpos_right (Nat.ceil_eq_zero.mp hk0.symm) hL₁
    rw [sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hxy.trans hR0) (norm_nonneg _)))]; simp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
  have hxy_k : ‖y - x‖ ≤ (k : ℝ) / L₁ := (le_div_iff₀ hL₁).mpr
    ((mul_le_mul_of_nonneg_right hxy hL₁.le).trans (mul_comm L₁ R ▸ Nat.le_ceil (L₁ * R)))
  let z : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦ x + ((i : ℝ) / (k : ℝ)) • (y - x)
  have htelesc : gradient f y - gradient f x =
      ∑ i ∈ Finset.range k, (gradient f (z (i + 1)) - gradient f (z i)) := by
    rw [show x = z 0 by simp [z], show y = z k by simp [z, div_self hk_pos.ne'],
      Finset.sum_range_sub (fun i ↦ gradient f (z i)) k]
  have hstep : ∀ i ∈ Finset.range k, ‖gradient f (z (i + 1)) - gradient f (z i)‖ ≤
      ((2 : ℝ) ^ k * (L₀ + L₁ * ‖gradient f x‖)) * (‖y - x‖ / (k : ℝ)) := fun i hi ↦ by
    have hzi_x : ‖z i - x‖ ≤ (k : ℝ) / L₁ := by
      rw [show z i - x = ((i : ℝ) / (k : ℝ)) • (y - x) by simp [z], norm_smul,
        Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one hk_pos).mpr (Nat.cast_le.mpr (Finset.mem_range.mp hi).le))).trans hxy_k
    have hgrad_zi := hf.norm_gradient_le_pow_two x (z i) k hzi_x
    have hzi_diff : z i - z (i + 1) = (-(1 / (k : ℝ))) • (y - x) := by
      dsimp only [z]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
    have hzi_norm : ‖z i - z (i + 1)‖ = ‖y - x‖ / (k : ℝ) := by
      rw [hzi_diff, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (one_div_pos.mpr hk_pos), one_div_mul_eq_div]
    have hlip_i := hf_lip (z i) (z (i + 1))
      (hzi_norm ▸ (div_le_iff₀ hk_pos).mpr (hxy_k.trans_eq (by ring)))
    rw [norm_sub_rev, hzi_norm] at hlip_i
    exact hlip_i.trans (mul_le_mul_of_nonneg_right (by linarith)
      (div_nonneg (norm_nonneg _) hk_pos.le))
  calc ‖gradient f y - gradient f x‖
      = ‖∑ i ∈ Finset.range k, (gradient f (z (i + 1)) - gradient f (z i))‖ := by rw [htelesc]
    _ ≤ ∑ i ∈ Finset.range k, ‖gradient f (z (i + 1)) - gradient f (z i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range k,
          ((2 : ℝ) ^ k * (L₀ + L₁ * ‖gradient f x‖)) * (‖y - x‖ / (k : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = ((2 : ℝ) ^ k * (L₀ + L₁ * ‖gradient f x‖)) * ‖y - x‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hk_pos.ne']

/-- Quadratic descent bound on any ball `‖y - x‖ ≤ R` under `(L₀, L₁)`-smoothness. -/
theorem IsL0L1Smooth.apply_le_of_norm_le {d : ℕ} {L₀ L₁ R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖y - x‖ ≤ R) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ +
      (((2 : ℝ) ^ Nat.ceil (L₁ * R) * (L₀ + L₁ * ‖gradient f x‖)) / 2) * ‖y - x‖ ^ 2 := by
  rcases isL0L1Smooth_iff.mp hf with ⟨_, _, hf_diff, _⟩
  refine apply_le_add_inner_add_div_norm_sq_of_segment hf_diff hf.continuous_gradient fun t ht ↦ ?_
  have hdist : ‖(x + t • (y - x)) - x‖ = t * ‖y - x‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  exact (hf.norm_gradient_sub_le_of_norm_le
    (hdist ▸ (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hxy)).trans_eq (by rw [hdist])

end L0L1SmoothGeometry

/-! ## Section 2: Shared Bounds, Measurability, and Integrability Helpers -/

section SharedHelpers

theorem l0l1_div_le_div_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hd : 0 < d)
    (hdb : d ≤ b) : a / b ≤ c / d :=
  (div_le_div_of_nonneg_left ha hd hdb).trans (div_le_div_of_nonneg_right hac hd.le)

theorem l0l1_inv_sqrt_sub_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v - u) / (Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v)) =
      1 / Real.sqrt u - 1 / Real.sqrt v := by
  rw [show v - u = (Real.sqrt v - Real.sqrt u) * (Real.sqrt u + Real.sqrt v) by
    nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]]
  field_simp [(Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr hv).ne',
    (by positivity : Real.sqrt u + Real.sqrt v ≠ 0)]

theorem l0l1_inv_sqrt_diff_bound {Ω : Type*} {d : ℕ} {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    0 ≤ 1 / Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) -
        1 / Real.sqrt (adaGradNormCond ν₀ g t ω) ∧
      1 / Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) -
        1 / Real.sqrt (adaGradNormCond ν₀ g t ω) ≤ 1 / Real.sqrt ν₀ := by
  have h1 := sub_nonneg.mpr <| one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g _ ω))
    (Real.sqrt_le_sqrt (adaGradNormCond_mono ν₀ g (Nat.sub_le t 1) ω))
  have hpos : 0 < 1 / Real.sqrt (adaGradNormCond ν₀ g t ω) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g t ω))
  have hle := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hν₀)
    (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))
  exact ⟨h1, by linarith⟩

theorem l0l1_sq_div_add_sq_le_one {Ω : Type*} {d : ℕ} {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ‖g t ω‖ ^ 2 / (Real.sqrt (adaGradNormCond ν₀ g t ω) +
      Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2 ≤ 1 := by
  have hp1 := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g t ω)
  have hp2 := Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω)
  have hden : adaGradNormCond ν₀ g t ω ≤ (Real.sqrt (adaGradNormCond ν₀ g t ω) +
      Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) ^ 2 := by
    nlinarith [Real.sq_sqrt (adaGradNormCond_pos hν₀ g t ω).le, hp1, hp2]
  rw [div_le_one (sq_pos_of_pos (by linarith))]
  exact (norm_g_sq_le_adaGradNormCond hν₀.le g ht ω).trans hden

theorem adaGradNorm_l0l1_step_sub_prev_norm_le {Ω : Type*} {d : ℕ} {η ν₀ : ℝ}
    (hν₀ : 0 < ν₀) (hη : 0 < η) (w₁ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ‖adaGradNormIter η w₁ ν₀ g t ω - adaGradNormIter η w₁ ν₀ g (t - 1) ω‖ ≤ η := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp [hη.le]
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    simpa [abs_of_pos hη] using adaGradNormIter_step_norm_le η w₁ hν₀ g (by omega : 1 ≤ k + 1) ω

theorem adaGradNorm_l0l1_norm_grad_iter_bound {Ω : Type*} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L₀ L₁ : ℝ} (hf : IsL0L1Smooth L₀ L₁ f)
    (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : Ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ≤ C := by
  rcases isL0L1Smooth_iff.mp hf with ⟨hL₀, hL₁, _, _⟩
  let k : ℕ := Nat.ceil (L₁ * ((t : ℝ) * |η|))
  refine ⟨((2 : ℝ) ^ k * (L₀ + L₁ * ‖gradient f w₁‖)) / L₁, by positivity, fun ω ↦ ?_⟩
  have hdist : ‖adaGradNormIter η w₁ ν₀ g t ω - w₁‖ ≤ (k : ℝ) / L₁ := (le_div_iff₀ hL₁).mpr
    ((mul_le_mul_of_nonneg_right (adaGradNormIter_sub_init_norm_le η w₁ hν₀ g t ω)
      hL₁.le).trans (mul_comm L₁ _ ▸ Nat.le_ceil _))
  have hpow := hf.norm_gradient_le_pow_two w₁ (adaGradNormIter η w₁ ν₀ g t ω) k hdist
  rw [le_div_iff₀ hL₁]; linarith

section MeasAndInt
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

theorem adaGradNorm_l0l1_measurable_cond (ν₀ : ℝ) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) : Measurable (adaGradNormCond ν₀ g t) :=
  (stronglyMeasurable_adaGradNormCond ν₀ hg t).measurable.mono ((gradFiltration g).le _) le_rfl

theorem adaGradNorm_l0l1_measurable_sqrt_cond (ν₀ : ℝ)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Measurable (fun ω ↦ Real.sqrt (adaGradNormCond ν₀ g t ω)) :=
  Real.continuous_sqrt.measurable.comp (adaGradNorm_l0l1_measurable_cond ν₀ hg t)

theorem adaGradNorm_l0l1_stronglyMeasurable_cond_prev (ν₀ : ℝ)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    {t : ℕ} (ht : 1 ≤ t) :
    StronglyMeasurable[gradFiltration g t] (adaGradNormCond ν₀ g (t - 1)) := by
  have h := stronglyMeasurable_adaGradNormCond ν₀ hg (t - 1); rwa [Nat.sub_add_cancel ht] at h

theorem adaGradNorm_l0l1_measurable_iter (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Measurable (adaGradNormIter η w₁ ν₀ g t) :=
  (stronglyMeasurable_adaGradNormIter η w₁ ν₀ hg t).measurable.mono ((gradFiltration g).le _) le_rfl

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem adaGradNorm_l0l1_integrable_of_bound_meas [IsFiniteMeasure μ] {φ : Ω → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hbd : ∀ ω, |φ ω| ≤ C) : Integrable φ μ :=
  (integrable_const C).mono' hφ.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hbd ω)

theorem adaGradNorm_l0l1_integrable_sq_grad_div_sqrt_cond {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_grad : Continuous (gradient f)) (η ν₀ : ℝ) (w₁ : EuclideanSpace ℝ (Fin d))
    (hν₀ : 0 < ν₀) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    (hgrad_bd : ∀ s, ∃ C, 0 ≤ C ∧ ∀ ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g s ω)‖ ≤ C)
    (t k : ℕ) :
    Integrable (fun ω ↦ ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2 /
      Real.sqrt (adaGradNormCond ν₀ g k ω)) μ := by
  obtain ⟨C, _, hC⟩ := hgrad_bd t
  refine adaGradNorm_l0l1_integrable_of_bound_meas (((hf_grad.measurable.comp
    (adaGradNorm_l0l1_measurable_iter η w₁ ν₀ hg t)).norm.pow_const 2).div
    (adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg k)) (C := C ^ 2 / Real.sqrt ν₀) fun ω ↦ ?_
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
  exact l0l1_div_le_div_nonneg (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2)
    (Real.sqrt_pos.mpr hν₀) (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g k ω))

theorem adaGradNorm_l0l1_integral_log_cond_le {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    (hg2 : ∀ s ≥ 1, Integrable (fun ω ↦ ‖g s ω‖ ^ 2) μ) (T : ℕ) :
    ∫ ω, Real.log (adaGradNormCond ν₀ g T ω) ∂μ ≤
      2 * Real.log (∫ ω, Real.sqrt (adaGradNormCond ν₀ g T ω) ∂μ) := by
  have hlog_pt : ∀ ω, Real.log (adaGradNormCond ν₀ g T ω) =
      2 * Real.log (Real.sqrt (adaGradNormCond ν₀ g T ω)) := fun ω ↦ by
    rw [← Real.sq_sqrt (adaGradNormCond_pos hν₀ g T ω).le, Real.log_pow]; norm_num
  have hj := integral_log_le_log_integral
    (ae_of_all _ fun ω ↦ Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g T ω))
    (integrable_sqrt_adaGradNormCond hν₀ hg hg2 T)
    (((integrable_log_adaGradNormCond hν₀ hg hg2 T).div_const 2).congr
      (ae_of_all _ fun ω ↦ by dsimp only; rw [hlog_pt ω]; ring))
  rw [funext hlog_pt, integral_const_mul]; linarith

omit [IsProbabilityMeasure μ] in
theorem adaGradNorm_l0l1_integrable_div_sqrt_cond {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (T : ℕ)
    {φ : Ω → ℝ} (hφm : Measurable φ) (hφi : Integrable φ μ) (hφ0 : ∀ ω, 0 ≤ φ ω) :
    Integrable (fun ω ↦ φ ω / Real.sqrt (adaGradNormCond ν₀ g T ω)) μ := by
  refine (hφi.div_const (Real.sqrt ν₀)).mono'
    (hφm.div (adaGradNorm_l0l1_measurable_sqrt_cond ν₀ hg T)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hφ0 ω) (Real.sqrt_nonneg _))]
  exact l0l1_div_le_div_nonneg (hφ0 ω) le_rfl (Real.sqrt_pos.mpr hν₀)
    (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g T ω))

theorem adaGradNorm_l0l1_integrable_sqrt_of_nonneg {φ : Ω → ℝ} (hφm : Measurable φ)
    (hφi : Integrable φ μ) (hφ0 : ∀ ω, 0 ≤ φ ω) : Integrable (fun ω ↦ Real.sqrt (φ ω)) μ := by
  refine ((integrable_const (1 : ℝ)).add hφi).mono'
    (Real.continuous_sqrt.measurable.comp hφm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨by linarith [hφ0 ω], by nlinarith [hφ0 ω]⟩

theorem adaGradNorm_l0l1_integral_sqrt_cond_pos {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    (hg2 : ∀ s ≥ 1, Integrable (fun ω ↦ ‖g s ω‖ ^ 2) μ) (T : ℕ) :
    0 < ∫ ω, Real.sqrt (adaGradNormCond ν₀ g T ω) ∂μ :=
  (Real.sqrt_pos.mpr hν₀).trans_le ((by simp : Real.sqrt ν₀ = ∫ _ : Ω, Real.sqrt ν₀ ∂μ) ▸
    integral_mono (integrable_const _) (integrable_sqrt_adaGradNormCond hν₀ hg hg2 T)
      fun ω ↦ Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g T ω))

end MeasAndInt

end SharedHelpers

end Papers.arxiv_2305_18471

end
