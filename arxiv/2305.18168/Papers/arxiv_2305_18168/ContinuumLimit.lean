module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpon Jairuk, Sikarin Yoo-Kong,
   "One-parameter discrete-time Calogero-Moser system", arXiv:2305.18168 (v1),
   https://arxiv.org/abs/2305.18168v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2305_18168.LaxSystem
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Continuum limit and continuous Lagrangian/Hamiltonian structure

Formalization of Section 6 (`\label{CL}`, `main.tex:788–850`,
Eqs. `\label{OCM151}`–`\label{OCM160}`) of Umpon Jairuk and Sikarin Yoo-Kong,
*One-parameter discrete-time Calogero-Moser system* (`arXiv:2305.18168v1`).
-/

public section

namespace Papers.arxiv_2305_18168

section Definitions

/-- Moving-frame particle coordinates `x_i = Z_i + n * Δ` (`main.tex:790`). -/
def movingFramePositions (N : ℕ) (Z : Fin N → ℝ) (n Δ : ℝ) : Fin N → ℝ := fun i ↦ Z i + n * Δ

theorem movingFramePositions_def (N : ℕ) (Z : Fin N → ℝ) (n Δ : ℝ) :
    movingFramePositions N Z n Δ = fun i ↦ Z i + n * Δ := by rfl

@[simp] theorem movingFramePositions_apply (N : ℕ) (Z : Fin N → ℝ) (n Δ : ℝ) (i : Fin N) :
    movingFramePositions N Z n Δ i = Z i + n * Δ := by rfl

/-- Repaired residual of the moving-frame discrete Calogero–Moser equation `\label{OCM151}`
(`main.tex:797–800`), correcting `-` to `+` before the off-diagonal sum and `i, k` to `k ≠ i`. -/
noncomputable def repairedOCM151Residual (N : ℕ) (lam Δ : ℝ) (Z Zt Zut : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ((Z i - Zt i - Δ)⁻¹ + (Z i - Zut i + Δ)⁻¹) + ∑ k ∈ Finset.univ.erase i,
    ((Z i - Zt k - Δ)⁻¹ + (Z i - Zut k + Δ)⁻¹ - (Z i - Z k + lam)⁻¹ - (Z i - Z k - lam)⁻¹)

theorem repairedOCM151Residual_def (N : ℕ) (lam Δ : ℝ) (Z Zt Zut : Fin N → ℝ) (i : Fin N) :
    repairedOCM151Residual N lam Δ Z Zt Zut i =
      ((Z i - Zt i - Δ)⁻¹ + (Z i - Zut i + Δ)⁻¹) + ∑ k ∈ Finset.univ.erase i,
        ((Z i - Zt k - Δ)⁻¹ + (Z i - Zut k + Δ)⁻¹ -
          (Z i - Z k + lam)⁻¹ - (Z i - Z k - lam)⁻¹) := by rfl

/-- One-parameter continuous-time Calogero–Moser equation of motion (Eq. `\label{OCM156}`,
`main.tex:822`, with the summation index corrected to `k ≠ i`). -/
def continuousOneParamCMEq (N : ℕ) (lam g g' : ℝ) (Z ddZ : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, ddZ i + ∑ k ∈ Finset.univ.erase i,
    (g' * (2 * (Z i - Z k)⁻¹ - (Z i - Z k + lam)⁻¹ - (Z i - Z k - lam)⁻¹) +
      2 * g * ((Z i - Z k) ^ 3)⁻¹) = 0

theorem continuousOneParamCMEq_def (N : ℕ) (lam g g' : ℝ) (Z ddZ : Fin N → ℝ) :
    continuousOneParamCMEq N lam g g' Z ddZ ↔ ∀ i : Fin N, ddZ i + ∑ k ∈ Finset.univ.erase i,
      (g' * (2 * (Z i - Z k)⁻¹ - (Z i - Z k + lam)⁻¹ - (Z i - Z k - lam)⁻¹) +
        2 * g * ((Z i - Z k) ^ 3)⁻¹) = 0 := Iff.rfl

@[simp] theorem continuousOneParamCMEq_iff (N : ℕ) (lam g g' : ℝ) (Z ddZ : Fin N → ℝ) :
    continuousOneParamCMEq N lam g g' Z ddZ ↔ ∀ i : Fin N, ddZ i + ∑ k ∈ Finset.univ.erase i,
      (g' * (2 * (Z i - Z k)⁻¹ - (Z i - Z k + lam)⁻¹ - (Z i - Z k - lam)⁻¹) +
        2 * g * ((Z i - Z k) ^ 3)⁻¹) = 0 := Iff.rfl

/-- Standard continuous-time Calogero–Moser equation of motion (Eq. `\label{OCM157}`,
`main.tex:828`, with the summation index corrected to `k ≠ i`). -/
def continuousStandardCMEq (N : ℕ) (g : ℝ) (Z ddZ : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, ddZ i + 2 * g * ∑ k ∈ Finset.univ.erase i, ((Z i - Z k) ^ 3)⁻¹ = 0

theorem continuousStandardCMEq_def (N : ℕ) (g : ℝ) (Z ddZ : Fin N → ℝ) :
    continuousStandardCMEq N g Z ddZ ↔
      ∀ i : Fin N, ddZ i + 2 * g * ∑ k ∈ Finset.univ.erase i, ((Z i - Z k) ^ 3)⁻¹ = 0 := Iff.rfl

@[simp] theorem continuousStandardCMEq_iff (N : ℕ) (g : ℝ) (Z ddZ : Fin N → ℝ) :
    continuousStandardCMEq N g Z ddZ ↔
      ∀ i : Fin N, ddZ i + 2 * g * ∑ k ∈ Finset.univ.erase i, ((Z i - Z k) ^ 3)⁻¹ = 0 := Iff.rfl

/-- Repaired one-parameter continuous-time Calogero–Moser Lagrangian (repaired
`\label{OCM158}`, `main.tex:834`). -/
noncomputable def continuousOneParamCMLagrangian (N : ℕ) (lam g g' : ℝ)
    (Z dZ : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, (dZ i) ^ 2 +
    (1 / 2 : ℝ) * g * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ((Z i - Z k) ^ 2)⁻¹ +
    g' * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
      (Real.log |Z i - Z k + lam| - Real.log |Z i - Z k|)

theorem continuousOneParamCMLagrangian_def (N : ℕ) (lam g g' : ℝ) (Z dZ : Fin N → ℝ) :
    continuousOneParamCMLagrangian N lam g g' Z dZ = (1 / 2 : ℝ) * ∑ i : Fin N, (dZ i) ^ 2 +
      (1 / 2 : ℝ) * g * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ((Z i - Z k) ^ 2)⁻¹ +
      g' * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        (Real.log |Z i - Z k + lam| - Real.log |Z i - Z k|) := by rfl

/-- Repaired `λ → 0` continuous Calogero–Moser Lagrangian (repaired `main.tex:843`). -/
noncomputable def continuousCMLimitLagrangian (N : ℕ) (g : ℝ) (Z dZ : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, (dZ i) ^ 2 +
    (1 / 2 : ℝ) * g * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ((Z i - Z k) ^ 2)⁻¹

theorem continuousCMLimitLagrangian_def (N : ℕ) (g : ℝ) (Z dZ : Fin N → ℝ) :
    continuousCMLimitLagrangian N g Z dZ = (1 / 2 : ℝ) * ∑ i : Fin N, (dZ i) ^ 2 +
      (1 / 2 : ℝ) * g * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ((Z i - Z k) ^ 2)⁻¹ := by rfl

/-- Repaired one-parameter continuous-time Calogero–Moser Hamiltonian (repaired
`\label{OCM160}`, `main.tex:848`). -/
noncomputable def continuousOneParamCMHamiltonian (N : ℕ) (lam g g' : ℝ)
    (Z P : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, (P i) ^ 2 -
    (1 / 2 : ℝ) * g * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ((Z i - Z k) ^ 2)⁻¹ -
    g' * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
      (Real.log |Z i - Z k + lam| - Real.log |Z i - Z k|)

theorem continuousOneParamCMHamiltonian_def (N : ℕ) (lam g g' : ℝ) (Z P : Fin N → ℝ) :
    continuousOneParamCMHamiltonian N lam g g' Z P = (1 / 2 : ℝ) * ∑ i : Fin N, (P i) ^ 2 -
      (1 / 2 : ℝ) * g * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ((Z i - Z k) ^ 2)⁻¹ -
      g' * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        (Real.log |Z i - Z k + lam| - Real.log |Z i - Z k|) := by rfl

end Definitions

section CalculusHelpers

open Filter Topology

private lemma hasDerivAt_fun_inv {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun y ↦ (f y)⁻¹) (-(f x ^ 2)⁻¹ * f') x := (hasDerivAt_inv hx).comp x hf

private lemma hasDerivAt_fun_pow {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun y ↦ f y ^ n) ((n : ℝ) * f x ^ (n - 1) * f') x :=
  (hasDerivAt_pow n (f x)).comp x hf

private lemma hasDerivAt_log_abs {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log |x|) u⁻¹ u := by
  refine ((Real.hasDerivAt_log (abs_ne_zero.mpr hu)).comp u (hasDerivAt_abs hu)).congr_deriv ?_
  rcases lt_or_gt_of_ne hu with hn | hp
  · rw [abs_of_neg hn, sign_neg hn]; simp [inv_neg]
  · rw [abs_of_pos hp, sign_pos hp]; simp

private lemma tendsto_log_abs_add {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun lam : ℝ ↦ Real.log |a + lam|) (𝓝 0) (𝓝 (Real.log |a|)) :=
  (Real.continuousAt_log (abs_ne_zero.mpr ha)).tendsto.comp
    (by simpa using ((tendsto_const_nhds (x := a) (f := 𝓝 (0 : ℝ))).add tendsto_id).abs)

private lemma tendsto_shift_sq_nhdsWithin (t c : ℝ) :
    Tendsto (fun Δ : ℝ ↦ t + c * Δ ^ 2) (𝓝[≠] 0) (𝓝 t) := by
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := t) (f := 𝓝 (0 : ℝ))).add
    (tendsto_const_nhds.mul (tendsto_id.pow 2))

private lemma tendsto_mul_sq_nhdsWithin {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun Δ : ℝ ↦ c * Δ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_shift_sq_nhdsWithin 0 c,
    eventually_nhdsWithin_of_forall fun _ hΔ ↦ mul_ne_zero hc (pow_ne_zero 2 hΔ)⟩

private lemma tendsto_slope_add {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    Tendsto (fun h : ℝ ↦ slope f t (t + h)) (𝓝[≠] 0) (𝓝 (deriv f t)) := by
  refine (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).comp
    (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa using (tendsto_const_nhds (x := t) (f := 𝓝[≠] (0 : ℝ))).add
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  · exact eventually_nhdsWithin_of_forall fun h (hh : h ≠ 0) heq ↦
      hh (by linarith [Set.mem_singleton_iff.mp heq])

end CalculusHelpers

section MovingFrameAndContinuumLimit

open Filter Topology Set

/-- Substituting the moving frame `x_i = Z_i + n Δ`, `xt_i = Zt_i + (n + 1) Δ`,
`xut_i = Zut_i + (n - 1) Δ` turns `oneParamDiscreteCMEq` into `repairedOCM151Residual = 0`
(Eq. `\label{OCM151}`). -/
theorem oneParamDiscreteCM_movingFrame_iff {N : ℕ} (lam Δ n : ℝ) (Z Zt Zut : Fin N → ℝ) :
    oneParamDiscreteCMEq N lam (movingFramePositions N Z n Δ)
        (movingFramePositions N Zt (n + 1) Δ) (movingFramePositions N Zut (n - 1) Δ) ↔
      ∀ i : Fin N, repairedOCM151Residual N lam Δ Z Zt Zut i = 0 := by
  rw [oneParamDiscreteCMEq_iff]; refine forall_congr' fun i ↦ ?_
  simp only [movingFramePositions_apply, repairedOCM151Residual_def]
  have ha (k : Fin N) : Z i + n * Δ - (Zt k + (n + 1) * Δ) = Z i - Zt k - Δ := by ring
  have hb (k : Fin N) : Z i + n * Δ - (Zut k + (n - 1) * Δ) = Z i - Zut k + Δ := by ring
  have hc (k : Fin N) : Z i + n * Δ - (Z k + n * Δ) = Z i - Z k := by ring
  simp_rw [ha, hb, hc]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k ↦ (Z i - Z k + lam)⁻¹ + (Z i - Z k - lam)⁻¹)
      (Finset.mem_univ i), sub_self, zero_add, zero_sub, inv_neg, add_neg_cancel, zero_add,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  simp only [sub_add_eq_sub_sub]

private lemma tendsto_symmSecondDiff {f f' : ℝ → ℝ} {t f'' : ℝ}
    (hf' : ∀ᶠ y in 𝓝 t, HasDerivAt f (f' y) y) (hf'' : HasDerivAt f' f'' t) :
    Tendsto (fun ε : ℝ ↦ (f (t + ε) + f (t - ε) - 2 * f t) / ε ^ 2) (𝓝[≠] 0) (𝓝 f'') := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hf'
  obtain ⟨δ₂, hδ₂, hslope⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hf'') η hη
  have hpos {e : ℝ} (he0 : 0 < e) (he : e < min δ₁ δ₂) :
      dist ((f (t + e) + f (t - e) - 2 * f t) / e ^ 2) f'' < η := by
    have hφ : ∀ s ∈ Icc 0 e, HasDerivAt (fun y ↦ f (t + y) + f (t - y))
        (f' (t + s) - f' (t - s)) s := fun s hs ↦ by
      have hs_abs : |s| < δ₁ := by
        rw [abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 (lt_of_lt_of_le he (min_le_left _ _))
      simpa [sub_eq_add_neg] using
        ((hball (y := t + s) (by simpa [Real.dist_eq, add_sub_cancel_left] using hs_abs)).comp
          s ((hasDerivAt_const_add_iff t).mpr (hasDerivAt_id s))).fun_add
          ((hball (y := t - s) (by simpa [Real.dist_eq, sub_sub_cancel_left, abs_neg] using
            hs_abs)).comp s ((hasDerivAt_const s t).sub (hasDerivAt_id s)))
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (fun y ↦ f (t + y) + f (t - y)) (fun s ↦ f' (t + s) - f' (t - s)) he0
      (fun s hs ↦ (hφ s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hφ s (Ioo_subset_Icc_self hs)) (fun y ↦ y ^ 2) (fun s ↦ 2 * s)
      (continuous_pow 2).continuousOn fun s _ ↦ by simpa using hasDerivAt_pow 2 s
    have hcd2 : |c| < δ₂ := by
      rw [abs_of_pos hc.1]; exact lt_trans hc.2 (lt_of_lt_of_le he (min_le_right _ _))
    have ha := hslope (x := t + c) (by simp [ne_of_gt hc.1])
      (by simpa [Real.dist_eq, add_sub_cancel_left] using hcd2)
    have hb := hslope (x := t - c) (by simp [ne_of_gt hc.1])
      (by simpa [Real.dist_eq, sub_sub_cancel_left, abs_neg] using hcd2)
    rw [add_zero, sub_zero, zero_pow two_ne_zero, sub_zero] at hratio
    have hquot : (f (t + e) + f (t - e) - 2 * f t) / e ^ 2 - f'' =
        ((slope f' t (t + c) - f'') + (slope f' t (t - c) - f'')) / 2 := by
      simp only [slope_def_field, add_sub_cancel_left, sub_sub_cancel_left]
      field_simp [pow_ne_zero 2 (ne_of_gt he0), ne_of_gt hc.1]; linarith [hratio]
    rw [Real.dist_eq] at ha hb ⊢; rw [hquot, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (slope f' t (t + c) - f'') (slope f' t (t - c) - f'')]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {ε} hε0 hε ↦ ?_⟩
  rcases lt_or_gt_of_ne hε0 with hneg | hpos_ε
  · convert hpos (neg_pos.mpr hneg) (by simpa [Real.dist_eq, abs_of_neg hneg] using hε) using 2
    rw [show t + (-ε) = t - ε by ring, show t - (-ε) = t + ε by ring]; ring
  · exact hpos hpos_ε (by simpa [Real.dist_eq, abs_of_pos hpos_ε] using hε)

private lemma tendsto_scaledDiff_div {f : ℝ → ℝ} {t c : ℝ} (hf : DifferentiableAt ℝ f t) :
    Tendsto (fun Δ : ℝ ↦ (f (t + c * Δ ^ 2) - f t) / Δ) (𝓝[≠] 0) (𝓝 0) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hlim := ((tendsto_slope_add hf).comp (tendsto_mul_sq_nhdsWithin hc)).mul
      (Tendsto.mono_left (by simpa using (tendsto_const_nhds (x := c)
        (f := 𝓝 (0 : ℝ))).mul tendsto_id) nhdsWithin_le_nhds)
    rw [mul_zero] at hlim; refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
    field_simp [hΔ, mul_ne_zero hc (pow_ne_zero 2 hΔ)]

/-- Diagonal continuum limit: for a `C^2` trajectory `f` at `t` and
time-step scaling `ε = c * Δ ^ 2` (`c ≠ 0`),
`(Δ ^ 2 / ε ^ 2) * ((f t - f (t + ε) - Δ)⁻¹ + (f t - f (t - ε) + Δ)⁻¹) → f'' t` as `Δ → 0`. -/
theorem tendsto_diag_ocm153 {f : ℝ → ℝ} {t c : ℝ} (hc : c ≠ 0) (hf : ContDiffAt ℝ 2 f t) :
    Tendsto (fun Δ : ℝ ↦ (Δ ^ 2 / (c * Δ ^ 2) ^ 2) *
        ((f t - f (t + c * Δ ^ 2) - Δ)⁻¹ + (f t - f (t - c * Δ ^ 2) + Δ)⁻¹))
      (𝓝[≠] 0) (𝓝 (deriv (deriv f) t)) := by
  have hdiff := hf.differentiableAt (by norm_num)
  have hl1 : Tendsto (fun Δ : ℝ ↦ 1 + (f (t + c * Δ ^ 2) - f t) / Δ) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_scaledDiff_div (c := c) hdiff)
  have hl2 : Tendsto (fun Δ : ℝ ↦ 1 - (f (t - c * Δ ^ 2) - f t) / Δ) (𝓝[≠] 0) (𝓝 1) := by
    simpa [neg_mul, ← sub_eq_add_neg] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_scaledDiff_div (c := -c) hdiff)
  have hlim := ((tendsto_symmSecondDiff ((hf.eventually_differentiableAt (by norm_num)).mono
      fun _ hy ↦ hy.hasDerivAt) hf.differentiableAt_deriv_two.hasDerivAt).comp
    (tendsto_mul_sq_nhdsWithin hc)).mul ((hl1.inv₀ one_ne_zero).mul (hl2.inv₀ one_ne_zero))
  rw [inv_one, mul_one, mul_one] at hlim; refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hl1.eventually_ne one_ne_zero,
    hl2.eventually_ne one_ne_zero] with Δ (hΔ : Δ ≠ 0) hn1 hn2
  have hdiv1 : 1 + (f (t + c * Δ ^ 2) - f t) / Δ =
      -(f t - f (t + c * Δ ^ 2) - Δ) / Δ := by field_simp [hΔ]; ring
  have hdiv2 : 1 - (f (t - c * Δ ^ 2) - f t) / Δ =
      (f t - f (t - c * Δ ^ 2) + Δ) / Δ := by field_simp [hΔ]; ring
  have hd1 : f t - f (t + c * Δ ^ 2) - Δ ≠ 0 :=
    fun h0 ↦ hn1 (by rw [hdiv1, h0, neg_zero, zero_div])
  have hd2 : f t - f (t - c * Δ ^ 2) + Δ ≠ 0 := fun h0 ↦ hn2 (by rw [hdiv2, h0, zero_div])
  dsimp only [Function.comp_apply]; rw [hdiv1, hdiv2]; field_simp [hΔ, hc, hd1, hd2]; ring

private lemma tendsto_sum_shifted_div_sq {f : ℝ → ℝ} {t c : ℝ} (hf : DifferentiableAt ℝ f t) :
    Tendsto (fun Δ : ℝ ↦ (f (t + c * Δ ^ 2) + f (t - c * Δ ^ 2) - 2 * f t) / Δ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  by_cases hc : c = 0
  · subst hc; simp [two_mul]
  · have hlim := (tendsto_const_nhds (x := c)).mul
      (((tendsto_slope_add hf).comp (tendsto_mul_sq_nhdsWithin hc)).sub
        ((tendsto_slope_add hf).comp (tendsto_mul_sq_nhdsWithin (neg_ne_zero.mpr hc))))
    rw [sub_self, mul_zero] at hlim; refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
    rw [show t + -c * Δ ^ 2 = t - c * Δ ^ 2 by ring]
    field_simp [hΔ, mul_ne_zero hc (pow_ne_zero 2 hΔ)]; ring

/-- Off-diagonal continuum limit: for
`u = Z_i(t) - Z_k(t) ≠ 0` and `Z_k` differentiable at `t` with `ε = c * Δ ^ 2`,
`((Z_i(t) - Z_k(t + ε) - Δ)⁻¹ + (Z_i(t) - Z_k(t - ε) + Δ)⁻¹ - 2 * u⁻¹) / Δ ^ 2 → 2 * u⁻³`. -/
theorem tendsto_offDiag_ocm155 {f : ℝ → ℝ} {t c zi : ℝ}
    (hu : zi - f t ≠ 0) (hf : DifferentiableAt ℝ f t) :
    Tendsto (fun Δ : ℝ ↦ ((zi - f (t + c * Δ ^ 2) - Δ)⁻¹ +
        (zi - f (t - c * Δ ^ 2) + Δ)⁻¹ - 2 * (zi - f t)⁻¹) / Δ ^ 2)
      (𝓝[≠] 0) (𝓝 (2 * ((zi - f t) ^ 3)⁻¹)) := by
  let u : ℝ := zi - f t
  let h₁ : ℝ → ℝ := fun Δ ↦ f (t + c * Δ ^ 2) - f t + Δ
  let h₂ : ℝ → ℝ := fun Δ ↦ f (t - c * Δ ^ 2) - f t - Δ
  have hu' : u ≠ 0 := hu
  have hid0 : Tendsto (fun Δ : ℝ ↦ Δ) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh₁_0 : Tendsto h₁ (𝓝[≠] 0) (𝓝 0) := by simpa [h₁] using
    ((hf.continuousAt.tendsto.comp (tendsto_shift_sq_nhdsWithin t c)).sub_const (f t)).add hid0
  have hh₂_0 : Tendsto h₂ (𝓝[≠] 0) (𝓝 0) := by simpa [h₂, sub_eq_add_neg, neg_mul] using
    ((hf.continuousAt.tendsto.comp (tendsto_shift_sq_nhdsWithin t (-c))).sub_const (f t)).sub hid0
  have hh₁_div : Tendsto (fun Δ ↦ h₁ Δ / Δ) (𝓝[≠] 0) (𝓝 1) := by
    have hl := (tendsto_scaledDiff_div (c := c) hf).add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at hl; refine hl.congr' (eventually_nhdsWithin_of_forall fun Δ (hΔ : Δ ≠ 0) ↦ ?_)
    dsimp [h₁]; field_simp [hΔ]
  have hh₂_div : Tendsto (fun Δ ↦ h₂ Δ / Δ) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hl := (tendsto_scaledDiff_div (c := -c) hf).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_sub] at hl; refine hl.congr' (eventually_nhdsWithin_of_forall fun Δ (hΔ : Δ ≠ 0) ↦ ?_)
    dsimp [h₂]; rw [show t + -c * Δ ^ 2 = t - c * Δ ^ 2 by ring]; field_simp [hΔ]
  have hsum_div : Tendsto (fun Δ ↦ (h₁ Δ + h₂ Δ) / Δ ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_sum_shifted_div_sq (c := c) hf).congr fun Δ ↦ by dsimp [h₁, h₂]; ring
  have cU : Tendsto (fun _ : ℝ ↦ u) (𝓝[≠] 0) (𝓝 u) := tendsto_const_nhds
  have hfrac := ((cU.mul hsum_div).sub (((tendsto_const_nhds (x := (2 : ℝ))).mul hh₁_div).mul
      hh₂_div)).div ((cU.mul (cU.sub hh₁_0)).mul (cU.sub hh₂_0))
    (by rw [sub_zero]; exact mul_ne_zero (mul_ne_zero hu' hu') hu')
  rw [show (u * 0 - 2 * 1 * (-1)) / (u * (u - 0) * (u - 0)) = 2 * (u ^ 3)⁻¹ by
    field_simp [hu']; ring] at hfrac
  refine hfrac.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (cU.sub hh₁_0).eventually_ne (by simpa using hu'),
    (cU.sub hh₂_0).eventually_ne (by simpa using hu')] with Δ (hΔ : Δ ≠ 0) hn1 hn2
  rw [show zi - f (t + c * Δ ^ 2) - Δ = u - h₁ Δ by dsimp [u, h₁]; ring,
    show zi - f (t - c * Δ ^ 2) + Δ = u - h₂ Δ by dsimp [u, h₂]; ring]
  change (u * ((h₁ Δ + h₂ Δ) / Δ ^ 2) - 2 * (h₁ Δ / Δ) * (h₂ Δ / Δ)) /
      (u * (u - h₁ Δ) * (u - h₂ Δ)) = ((u - h₁ Δ)⁻¹ + (u - h₂ Δ)⁻¹ - 2 * u⁻¹) / Δ ^ 2
  field_simp [hΔ, hu', hn1, hn2]; ring

/-- Combined continuum limit: for a `C^2` trajectory `Z : Fin N → ℝ → ℝ` with
distinct positions at `t` and time step `ε = c * Δ ^ 2` (`c ≠ 0`), subtracting the
`g'(Δ) = Δ ^ 2 / ε ^ 2` singular `λ`-interaction sum from
`(Δ ^ 2 / ε ^ 2) * repairedOCM151Residual` converges as `Δ → 0` to
`Z_i''(t) + 2 * g * ∑_{k ≠ i} (Z_i(t) - Z_k(t))⁻³` with `g = c⁻²`. -/
theorem tendsto_ocm156_continuumLimit {N : ℕ} {Z : Fin N → ℝ → ℝ} {t lam c : ℝ}
    (hc : c ≠ 0) (hZ : ∀ k : Fin N, ContDiffAt ℝ 2 (Z k) t)
    {i : Fin N} (hsep : ∀ k ∈ Finset.univ.erase i, Z i t - Z k t ≠ 0) :
    Tendsto (fun Δ : ℝ ↦ (Δ ^ 2 / (c * Δ ^ 2) ^ 2) *
          repairedOCM151Residual N lam Δ (fun k ↦ Z k t)
            (fun k ↦ Z k (t + c * Δ ^ 2)) (fun k ↦ Z k (t - c * Δ ^ 2)) i -
        (Δ ^ 2 / (c * Δ ^ 2) ^ 2) * ∑ k ∈ Finset.univ.erase i,
          (2 * (Z i t - Z k t)⁻¹ - (Z i t - Z k t + lam)⁻¹ - (Z i t - Z k t - lam)⁻¹))
      (𝓝[≠] 0) (𝓝 (deriv (deriv (Z i)) t +
        2 * (c ^ 2)⁻¹ * ∑ k ∈ Finset.univ.erase i, ((Z i t - Z k t) ^ 3)⁻¹)) := by
  have hsum := (tendsto_diag_ocm153 hc (hZ i)).add ((tendsto_const_nhds (x := (c ^ 2)⁻¹)).mul
    (tendsto_finsetSum _ fun k hk ↦
      tendsto_offDiag_ocm155 (c := c) (hsep k hk) ((hZ k).differentiableAt (by norm_num))))
  rw [show deriv (deriv (Z i)) t + (c ^ 2)⁻¹ * ∑ k ∈ Finset.univ.erase i,
      (2 * ((Z i t - Z k t) ^ 3)⁻¹) = deriv (deriv (Z i)) t +
      2 * (c ^ 2)⁻¹ * ∑ k ∈ Finset.univ.erase i, ((Z i t - Z k t) ^ 3)⁻¹ by
    rw [← Finset.mul_sum]; ring] at hsum
  refine hsum.congr' ?_; filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
  conv_rhs => rw [repairedOCM151Residual_def, mul_add, add_sub_assoc]
  congr 1; rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hΔ, hc]; ring

/-- Equivalent zero-residual formulation of `tendsto_ocm156_continuumLimit` against the
left-hand side of `continuousOneParamCMEq`. -/
theorem tendsto_ocm156_residual_zero {N : ℕ} {Z : Fin N → ℝ → ℝ} {t lam c : ℝ}
    (hc : c ≠ 0) (hZ : ∀ k : Fin N, ContDiffAt ℝ 2 (Z k) t)
    {i : Fin N} (hsep : ∀ k ∈ Finset.univ.erase i, Z i t - Z k t ≠ 0) :
    Tendsto (fun Δ : ℝ ↦ (Δ ^ 2 / (c * Δ ^ 2) ^ 2) *
          repairedOCM151Residual N lam Δ (fun k ↦ Z k t)
            (fun k ↦ Z k (t + c * Δ ^ 2)) (fun k ↦ Z k (t - c * Δ ^ 2)) i -
        (deriv (deriv (Z i)) t + ∑ k ∈ Finset.univ.erase i,
          ((Δ ^ 2 / (c * Δ ^ 2) ^ 2) *
              (2 * (Z i t - Z k t)⁻¹ - (Z i t - Z k t + lam)⁻¹ - (Z i t - Z k t - lam)⁻¹) +
            2 * (c ^ 2)⁻¹ * ((Z i t - Z k t) ^ 3)⁻¹)))
      (𝓝[≠] 0) (𝓝 0) := by
  have hlim := (tendsto_ocm156_continuumLimit (lam := lam) hc hZ hsep).sub_const
    (deriv (deriv (Z i)) t + 2 * (c ^ 2)⁻¹ * ∑ k ∈ Finset.univ.erase i, ((Z i t - Z k t) ^ 3)⁻¹)
  rw [sub_self] at hlim; refine hlim.congr fun Δ ↦ ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- As `λ → 0` (`λ ≠ 0`), the left-hand side of `continuousOneParamCMEq`
converges to the left-hand side of `continuousStandardCMEq`. -/
theorem tendsto_continuousOneParamCM_zero {N : ℕ} {Z ddZ : Fin N → ℝ} {g g' : ℝ}
    {i : Fin N} (hsep : ∀ k ∈ Finset.univ.erase i, Z i - Z k ≠ 0) :
    Tendsto (fun lam : ℝ ↦ ddZ i + ∑ k ∈ Finset.univ.erase i,
        (g' * (2 * (Z i - Z k)⁻¹ - (Z i - Z k + lam)⁻¹ - (Z i - Z k - lam)⁻¹) +
          2 * g * ((Z i - Z k) ^ 3)⁻¹))
      (𝓝[≠] 0) (𝓝 (ddZ i + 2 * g * ∑ k ∈ Finset.univ.erase i, ((Z i - Z k) ^ 3)⁻¹)) := by
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  rw [Finset.mul_sum]; refine tendsto_const_nhds.add (tendsto_finsetSum _ fun k hk ↦ ?_)
  have hp : Tendsto (fun lam : ℝ ↦ (Z i - Z k + lam)⁻¹) (𝓝 0) (𝓝 (Z i - Z k)⁻¹) := by
    simpa using ((tendsto_const_nhds (x := Z i - Z k) (f := 𝓝 (0 : ℝ))).add
      tendsto_id).inv₀ (by simpa using hsep k hk)
  have hm : Tendsto (fun lam : ℝ ↦ (Z i - Z k - lam)⁻¹) (𝓝 0) (𝓝 (Z i - Z k)⁻¹) := by
    simpa using ((tendsto_const_nhds (x := Z i - Z k) (f := 𝓝 (0 : ℝ))).sub
      tendsto_id).inv₀ (by simpa using hsep k hk)
  have hker := (tendsto_const_nhds (x := g') (f := 𝓝 (0 : ℝ))).mul
    (((tendsto_const_nhds (x := 2 * (Z i - Z k)⁻¹) (f := 𝓝 (0 : ℝ))).sub hp).sub hm)
  rw [show 2 * (Z i - Z k)⁻¹ - (Z i - Z k)⁻¹ - (Z i - Z k)⁻¹ = (0 : ℝ) by ring, mul_zero] at hker
  simpa using hker.add tendsto_const_nhds

end MovingFrameAndContinuumLimit

section RepairedLagrangianAndHamiltonian

open Filter Topology

private lemma erase_lam_ne {N : ℕ} {lam : ℝ} {Z : Fin N → ℝ} {a : Fin N}
    (hlam : ∀ i k : Fin N, k ≠ i → Z i - Z k + lam ≠ 0) :
    (∀ k ∈ Finset.univ.erase a, Z a - Z k + lam ≠ 0) ∧
      (∀ k ∈ Finset.univ.erase a, Z a - Z k - lam ≠ 0) :=
  ⟨fun k hk ↦ hlam a k (Finset.ne_of_mem_erase hk),
    fun k hk h0 ↦ hlam k a (Finset.ne_of_mem_erase hk).symm (by linarith)⟩

private lemma sum_offDiag_update {N : ℕ} (Z : Fin N → ℝ) (a : Fin N) (q : ℝ) (F : ℝ → ℝ → ℝ) :
    ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        F (Function.update Z a q i) (Function.update Z a q k) =
      (∑ i ∈ Finset.univ.erase a, ∑ k ∈ (Finset.univ.erase i).erase a, F (Z i) (Z k)) +
        ∑ k ∈ Finset.univ.erase a, (F q (Z k) + F (Z k) q) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have h1 : ∑ k ∈ Finset.univ.erase a, F (Function.update Z a q a) (Function.update Z a q k) =
      ∑ k ∈ Finset.univ.erase a, F q (Z k) := Finset.sum_congr rfl fun k hk ↦ by
    rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hsplit : ∀ i ∈ Finset.univ.erase a,
      ∑ k ∈ Finset.univ.erase i, F (Function.update Z a q i) (Function.update Z a q k) =
        (∑ k ∈ (Finset.univ.erase i).erase a, F (Z i) (Z k)) + F (Z i) q := fun i hi ↦ by
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr
        ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ a⟩),
      Function.update_of_ne (Finset.ne_of_mem_erase hi), Function.update_self, add_comm]
    exact congrArg (· + F (Z i) q) (Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  rw [h1, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

private lemma hasDerivAt_inv_sq_interaction {N : ℕ} {Z : Fin N → ℝ} {a : Fin N}
    (hsep : ∀ k ∈ Finset.univ.erase a, Z a - Z k ≠ 0) :
    HasDerivAt (fun q ↦ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ((Function.update Z a q i - Function.update Z a q k) ^ 2)⁻¹)
      (-4 * ∑ k ∈ Finset.univ.erase a, ((Z a - Z k) ^ 3)⁻¹) (Z a) := by
  rw [show (fun q ↦ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ((Function.update Z a q i - Function.update Z a q k) ^ 2)⁻¹) =
      fun q ↦ (∑ i ∈ Finset.univ.erase a, ∑ k ∈ (Finset.univ.erase i).erase a,
          ((Z i - Z k) ^ 2)⁻¹) + ∑ k ∈ Finset.univ.erase a, (2 * ((q - Z k) ^ 2)⁻¹) by
    ext q; rw [sum_offDiag_update Z a q (fun x y ↦ ((x - y) ^ 2)⁻¹)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ by
      rw [show (Z k - q) ^ 2 = (q - Z k) ^ 2 by ring]; ring)]
  rw [Finset.mul_sum]; refine (hasDerivAt_const_add_iff _).mpr (HasDerivAt.fun_sum fun k hk ↦ ?_)
  have hsub : HasDerivAt (fun q : ℝ ↦ q - Z k) 1 (Z a) :=
    (hasDerivAt_sub_const_iff (Z k)).mpr (hasDerivAt_id (Z a))
  refine ((hasDerivAt_fun_inv (hasDerivAt_fun_pow hsub 2)
    (pow_ne_zero 2 (hsep k hk))).const_mul 2).congr_deriv ?_; field_simp [hsep k hk]; ring

private lemma hasDerivAt_log_interaction {N : ℕ} {lam : ℝ} {Z : Fin N → ℝ} {a : Fin N}
    (hsep : ∀ k ∈ Finset.univ.erase a, Z a - Z k ≠ 0)
    (hp : ∀ k ∈ Finset.univ.erase a, Z a - Z k + lam ≠ 0)
    (hm : ∀ k ∈ Finset.univ.erase a, Z a - Z k - lam ≠ 0) :
    HasDerivAt (fun q ↦ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        (Real.log |Function.update Z a q i - Function.update Z a q k + lam| -
          Real.log |Function.update Z a q i - Function.update Z a q k|))
      (-∑ k ∈ Finset.univ.erase a,
        (2 * (Z a - Z k)⁻¹ - (Z a - Z k + lam)⁻¹ - (Z a - Z k - lam)⁻¹)) (Z a) := by
  rw [show (fun q ↦ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        (Real.log |Function.update Z a q i - Function.update Z a q k + lam| -
          Real.log |Function.update Z a q i - Function.update Z a q k|)) =
      fun q ↦ (∑ i ∈ Finset.univ.erase a, ∑ k ∈ (Finset.univ.erase i).erase a,
          (Real.log |Z i - Z k + lam| - Real.log |Z i - Z k|)) +
        ∑ k ∈ Finset.univ.erase a,
          (Real.log |q - Z k + lam| + Real.log |q - Z k - lam| - 2 * Real.log |q - Z k|) by
    ext q; rw [sum_offDiag_update Z a q (fun x y ↦ Real.log |x - y + lam| - Real.log |x - y|)]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [show |Z k - q + lam| = |q - Z k - lam| by rw [← abs_neg]; congr 1; ring,
      abs_sub_comm (Z k) q]; ring]
  rw [← Finset.sum_neg_distrib]
  refine (hasDerivAt_const_add_iff _).mpr (HasDerivAt.fun_sum fun k hk ↦ ?_)
  have h3 : HasDerivAt (fun q : ℝ ↦ q - Z k) 1 (Z a) :=
    (hasDerivAt_sub_const_iff (Z k)).mpr (hasDerivAt_id (Z a))
  have hp' :=
    (hasDerivAt_log_abs (hp k hk)).comp (Z a) ((hasDerivAt_add_const_iff lam).mpr h3)
  have hm' :=
    (hasDerivAt_log_abs (hm k hk)).comp (Z a) ((hasDerivAt_sub_const_iff lam).mpr h3)
  refine ((hp'.fun_add hm').fun_sub
    (((hasDerivAt_log_abs (hsep k hk)).comp (Z a) h3).const_mul 2)).congr_deriv ?_; ring

private lemma hasDerivAt_kinetic_add_const (N : ℕ) (v : Fin N → ℝ) (a : Fin N) (C : ℝ) :
    HasDerivAt (fun q ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (Function.update v a q i) ^ 2 + C)
      (v a) (v a) := by
  convert (hasDerivAt_add_const_iff ((1 / 2 : ℝ) * ∑ i ∈ Finset.univ.erase a, (v i) ^ 2 + C)).mpr
    (((hasDerivAt_pow 2 (v a)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)) using 1
  ext q; rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (Function.update v a q i) ^ 2)
    (Finset.mem_univ a), Function.update_self,
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  ring

/-- Partial derivative of `continuousOneParamCMLagrangian` with respect to velocity `dZ a`. -/
theorem hasDerivAt_continuousOneParamCMLagrangian_vel (N : ℕ) (lam g g' : ℝ)
    (Z dZ : Fin N → ℝ) (a : Fin N) :
    HasDerivAt (fun q ↦ continuousOneParamCMLagrangian N lam g g' Z (Function.update dZ a q))
      (dZ a) (dZ a) := by
  convert hasDerivAt_kinetic_add_const N dZ a
    (continuousOneParamCMLagrangian N lam g g' Z dZ - (1 / 2 : ℝ) * ∑ i, (dZ i) ^ 2) using 1
  ext q; simp only [continuousOneParamCMLagrangian_def]; ring

/-- Partial derivative of `continuousOneParamCMLagrangian` with respect to position `Z a`. -/
theorem hasDerivAt_continuousOneParamCMLagrangian_pos {N : ℕ} (lam g g' : ℝ)
    (Z dZ : Fin N → ℝ) (a : Fin N)
    (hsep : ∀ k ∈ Finset.univ.erase a, Z a - Z k ≠ 0)
    (hp : ∀ k ∈ Finset.univ.erase a, Z a - Z k + lam ≠ 0)
    (hm : ∀ k ∈ Finset.univ.erase a, Z a - Z k - lam ≠ 0) :
    HasDerivAt (fun q ↦ continuousOneParamCMLagrangian N lam g g' (Function.update Z a q) dZ)
      (-∑ k ∈ Finset.univ.erase a,
        (g' * (2 * (Z a - Z k)⁻¹ - (Z a - Z k + lam)⁻¹ - (Z a - Z k - lam)⁻¹) +
          2 * g * ((Z a - Z k) ^ 3)⁻¹)) (Z a) := by
  simp_rw [continuousOneParamCMLagrangian_def]
  refine (((hasDerivAt_const (Z a) _).fun_add
      ((hasDerivAt_inv_sq_interaction hsep).const_mul ((1 / 2 : ℝ) * g))).fun_add
    ((hasDerivAt_log_interaction hsep hp hm).const_mul g')).congr_deriv ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Euler–Lagrange theorem for the repaired Lagrangian
`continuousOneParamCMLagrangian`: along a twice-differentiable trajectory `Z` at `t`,
`∂L_λ/∂Z_a - d/dt (∂L_λ/∂Ż_a) = 0` holds for all `a` if and only if `continuousOneParamCMEq`. -/
theorem repaired_ocm158_eulerLagrange {N : ℕ} (lam g g' : ℝ)
    {Z : Fin N → ℝ → ℝ} {ddZ : Fin N → ℝ} {t : ℝ}
    (hsep : ∀ i k : Fin N, k ≠ i → Z i t - Z k t ≠ 0)
    (hlam : ∀ i k : Fin N, k ≠ i → Z i t - Z k t + lam ≠ 0)
    (hddZ : ∀ a : Fin N, HasDerivAt (deriv (Z a)) (ddZ a) t) :
    (∀ a : Fin N,
      deriv (fun q ↦ continuousOneParamCMLagrangian N lam g g'
          (Function.update (fun k ↦ Z k t) a q) (fun k ↦ deriv (Z k) t)) (Z a t) -
        deriv (fun s ↦ deriv (fun q ↦ continuousOneParamCMLagrangian N lam g g'
          (fun k ↦ Z k s) (Function.update (fun k ↦ deriv (Z k) s) a q)) (deriv (Z a) s)) t =
      0) ↔
      continuousOneParamCMEq N lam g g' (fun k ↦ Z k t) ddZ := by
  rw [continuousOneParamCMEq_iff]; refine forall_congr' fun a ↦ ?_
  obtain ⟨hp, hm⟩ := erase_lam_ne (a := a) hlam
  have hd_pos := (hasDerivAt_continuousOneParamCMLagrangian_pos lam g g'
    (fun k ↦ Z k t) (fun k ↦ deriv (Z k) t) a
    (fun k hk ↦ hsep a k (Finset.ne_of_mem_erase hk)) hp hm).deriv
  have hd_vel : (fun s ↦ deriv (fun q ↦ continuousOneParamCMLagrangian N lam g g'
      (fun k ↦ Z k s) (Function.update (fun k ↦ deriv (Z k) s) a q)) (deriv (Z a) s)) =
      deriv (Z a) := funext fun s ↦ (hasDerivAt_continuousOneParamCMLagrangian_vel N lam g g'
    (fun k ↦ Z k s) (fun k ↦ deriv (Z k) s) a).deriv
  rw [hd_pos, hd_vel, (hddZ a).deriv, ← neg_add', neg_eq_zero, add_comm]

/-- As `λ → 0`, `continuousOneParamCMLagrangian` converges to `continuousCMLimitLagrangian`. -/
theorem tendsto_continuousOneParamCMLagrangian_zero {N : ℕ} (g g' : ℝ) (Z dZ : Fin N → ℝ)
    (hsep : ∀ i k : Fin N, k ≠ i → Z i - Z k ≠ 0) :
    Tendsto (fun lam : ℝ ↦ continuousOneParamCMLagrangian N lam g g' Z dZ)
      (𝓝 0) (𝓝 (continuousCMLimitLagrangian N g Z dZ)) := by
  have hsum : Tendsto (fun lam : ℝ ↦ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        (Real.log |Z i - Z k + lam| - Real.log |Z i - Z k|)) (𝓝 0) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i : Fin N, ∑ _k ∈ Finset.univ.erase _i, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun k hk ↦ ?_
    simpa using (tendsto_log_abs_add (hsep i k (Finset.ne_of_mem_erase hk))).sub
      (tendsto_const_nhds (x := Real.log |Z i - Z k|))
  have hlim := (tendsto_const_nhds (x := continuousCMLimitLagrangian N g Z dZ)
    (f := 𝓝 (0 : ℝ))).add ((tendsto_const_nhds (x := g') (f := 𝓝 (0 : ℝ))).mul hsum)
  rw [mul_zero, add_zero] at hlim
  exact hlim.congr fun lam ↦ by
    rw [continuousOneParamCMLagrangian_def, continuousCMLimitLagrangian_def]

/-- Legendre transform identity linking `continuousOneParamCMLagrangian` and
`continuousOneParamCMHamiltonian` when `P = dZ`. -/
theorem continuousOneParamCM_legendre (N : ℕ) (lam g g' : ℝ) (Z dZ : Fin N → ℝ) :
    ∑ i : Fin N, dZ i * dZ i - continuousOneParamCMLagrangian N lam g g' Z dZ =
      continuousOneParamCMHamiltonian N lam g g' Z dZ := by
  rw [continuousOneParamCMLagrangian_def, continuousOneParamCMHamiltonian_def,
    Finset.sum_congr rfl fun i _ ↦ (sq (dZ i)).symm]; ring

/-- Partial derivative of `continuousOneParamCMHamiltonian` with respect to momentum `P a`. -/
theorem hasDerivAt_continuousOneParamCMHamiltonian_mom (N : ℕ) (lam g g' : ℝ)
    (Z P : Fin N → ℝ) (a : Fin N) :
    HasDerivAt (fun q ↦ continuousOneParamCMHamiltonian N lam g g' Z (Function.update P a q))
      (P a) (P a) := by
  convert hasDerivAt_kinetic_add_const N P a
    (continuousOneParamCMHamiltonian N lam g g' Z P - (1 / 2 : ℝ) * ∑ i, (P i) ^ 2) using 1
  ext q; simp only [continuousOneParamCMHamiltonian_def]; ring

/-- Partial derivative of `continuousOneParamCMHamiltonian` with respect to position `Z a`. -/
theorem hasDerivAt_continuousOneParamCMHamiltonian_pos {N : ℕ} (lam g g' : ℝ)
    (Z P : Fin N → ℝ) (a : Fin N)
    (hsep : ∀ k ∈ Finset.univ.erase a, Z a - Z k ≠ 0)
    (hp : ∀ k ∈ Finset.univ.erase a, Z a - Z k + lam ≠ 0)
    (hm : ∀ k ∈ Finset.univ.erase a, Z a - Z k - lam ≠ 0) :
    HasDerivAt (fun q ↦ continuousOneParamCMHamiltonian N lam g g' (Function.update Z a q) P)
      (∑ k ∈ Finset.univ.erase a,
        (g' * (2 * (Z a - Z k)⁻¹ - (Z a - Z k + lam)⁻¹ - (Z a - Z k - lam)⁻¹) +
          2 * g * ((Z a - Z k) ^ 3)⁻¹)) (Z a) := by
  convert ((hasDerivAt_const (Z a) (∑ i : Fin N, (P i) ^ 2)).fun_sub
      (hasDerivAt_continuousOneParamCMLagrangian_pos lam g g' Z P a hsep hp hm)).congr_deriv
    (by ring) using 1
  ext q; rw [continuousOneParamCMHamiltonian_def, continuousOneParamCMLagrangian_def]; ring

/-- Combined Legendre transform and Hamilton's equations for `continuousOneParamCMHamiltonian`:
`P = dZ` yields `∑ P_i dZ_i - L_λ = H_λ`, and Hamilton's equations
`∂H_λ/∂P_a = dZ_a`, `-∂H_λ/∂Z_a = ddZ_a` hold for all `a` iff `P = dZ` and
`continuousOneParamCMEq N lam g g' Z ddZ`. -/
theorem repaired_ocm160_legendre_and_hamilton {N : ℕ} (lam g g' : ℝ)
    {Z P dZ ddZ : Fin N → ℝ}
    (hsep : ∀ i k : Fin N, k ≠ i → Z i - Z k ≠ 0)
    (hlam : ∀ i k : Fin N, k ≠ i → Z i - Z k + lam ≠ 0) :
    (P = dZ →
        ∑ i : Fin N, P i * dZ i - continuousOneParamCMLagrangian N lam g g' Z dZ =
          continuousOneParamCMHamiltonian N lam g g' Z P) ∧
      ((∀ a : Fin N,
          deriv (fun q ↦ continuousOneParamCMHamiltonian N lam g g' Z (Function.update P a q))
            (P a) = dZ a ∧
          -deriv (fun q ↦ continuousOneParamCMHamiltonian N lam g g' (Function.update Z a q) P)
            (Z a) = ddZ a) ↔
        (P = dZ ∧ continuousOneParamCMEq N lam g g' Z ddZ)) := by
  refine ⟨fun hpdz ↦ hpdz ▸ continuousOneParamCM_legendre N lam g g' Z P, ?_⟩
  rw [continuousOneParamCMEq_iff]
  have hdp (a : Fin N) : deriv (fun q ↦ continuousOneParamCMHamiltonian N lam g g'
      Z (Function.update P a q)) (P a) = P a :=
    (hasDerivAt_continuousOneParamCMHamiltonian_mom N lam g g' Z P a).deriv
  have hdz (a : Fin N) := (hasDerivAt_continuousOneParamCMHamiltonian_pos lam g g' Z P a
    (fun k hk ↦ hsep a k (Finset.ne_of_mem_erase hk))
    (erase_lam_ne (a := a) hlam).1 (erase_lam_ne (a := a) hlam).2).deriv
  constructor
  · intro h; refine ⟨funext fun a ↦ by simpa [hdp a] using (h a).1, fun a ↦ ?_⟩
    have ha := (h a).2; rw [hdz a] at ha; linarith
  · rintro ⟨rfl, hcm⟩ a; refine ⟨hdp a, ?_⟩; rw [hdz a]; linarith [hcm a]

end RepairedLagrangianAndHamiltonian

section Counterexamples

open Filter Topology

private lemma fin_two_erase_zero : Finset.univ.erase (0 : Fin 2) = {1} := by decide
private lemma fin_two_erase_one : Finset.univ.erase (1 : Fin 2) = {0} := by decide

private lemma fin_two_offDiag_sum (f : ℝ → ℝ → ℝ) (v : Fin 2 → ℝ) :
    ∑ i : Fin 2, ∑ k ∈ Finset.univ.erase i, f (v i) (v k) = f (v 0) (v 1) + f (v 1) (v 0) := by
  simp only [Fin.sum_univ_two, fin_two_erase_zero, fin_two_erase_one, Finset.sum_singleton]

private lemma lit_cm_pot_eq (q : ℝ) :
    (1 / 2 : ℝ) * 1 * ∑ i : Fin 2, ∑ k ∈ Finset.univ.erase i,
        ((Function.update (![0, 2] : Fin 2 → ℝ) 0 q i -
          Function.update (![0, 2] : Fin 2 → ℝ) 0 q k) ^ 2)⁻¹ +
      1 * ∑ i : Fin 2, ∑ k ∈ Finset.univ.erase i,
        (Real.log |Function.update (![0, 2] : Fin 2 → ℝ) 0 q i -
            Function.update (![0, 2] : Fin 2 → ℝ) 0 q k + 3| +
          Real.log |Function.update (![0, 2] : Fin 2 → ℝ) 0 q i -
            Function.update (![0, 2] : Fin 2 → ℝ) 0 q k|) =
      ((q - 2) ^ 2)⁻¹ + (Real.log |q - 2 + 3| + Real.log |q - 2 - 3| + 2 * Real.log |q - 2|) := by
  rw [fin_two_offDiag_sum (fun x y ↦ ((x - y) ^ 2)⁻¹),
    fin_two_offDiag_sum (fun x y ↦ Real.log |x - y + 3| + Real.log |x - y|)]
  simp only [Function.update_self, Function.update_of_ne one_ne_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, abs_sub_comm 2 q]
  rw [show |2 - q + 3| = |q - 2 - 3| by rw [← abs_neg]; congr 1; ring,
    show (2 - q) ^ 2 = (q - 2) ^ 2 by ring]; ring

private lemma hasDerivAt_lit_cm_pot :
    HasDerivAt (fun q : ℝ ↦ ((q - 2) ^ 2)⁻¹ +
        (Real.log |q - 2 + 3| + Real.log |q - 2 - 3| + 2 * Real.log |q - 2|))
      (1 / 20 : ℝ) 0 := by
  have hsub := (hasDerivAt_sub_const_iff (2 : ℝ)).mpr (hasDerivAt_id (0 : ℝ))
  have hl1 := (hasDerivAt_log_abs (by norm_num)).comp 0 ((hasDerivAt_add_const_iff 3).mpr hsub)
  have hl2 := (hasDerivAt_log_abs (by norm_num)).comp 0 ((hasDerivAt_sub_const_iff 3).mpr hsub)
  have hl3 := ((hasDerivAt_log_abs (by norm_num)).comp 0 hsub).const_mul 2
  refine ((hasDerivAt_fun_inv (hasDerivAt_fun_pow hsub 2) (by norm_num)).fun_add
    ((hl1.fun_add hl2).fun_add hl3)).congr_deriv (by norm_num)

/-- **Refuted Claim (Literal `\label{OCM151}` sign typo in `main.tex:799`)**:
On `N = 2`, `λ = 1`, `Δ = 1`, `Z = ![0, 2]`, `Zt = ![2, 0]`, `Zut = ![2, 0]`,
`repairedOCM151Residual` vanishes identically while the literal expression in `main.tex:798–799`
evaluates to `-8 / 3 ≠ 0` at `i = 0`. -/
theorem ocm151_literal_counterexample (n : ℝ) :
    let Z : Fin 2 → ℝ := ![0, 2]
    let Zt : Fin 2 → ℝ := ![2, 0]
    let Zut : Fin 2 → ℝ := ![2, 0]
    oneParamDiscreteCMEq 2 (1 : ℝ) (movingFramePositions 2 Z n 1)
        (movingFramePositions 2 Zt (n + 1) 1) (movingFramePositions 2 Zut (n - 1) 1) ∧
      (∀ i : Fin 2, repairedOCM151Residual 2 1 1 Z Zt Zut i = 0) ∧
      ((Z 0 - Zt 0 - 1)⁻¹ + (Z 0 - Zut 0 + 1)⁻¹) - ∑ k ∈ Finset.univ.erase (0 : Fin 2),
        ((Z 0 - Zt k - 1)⁻¹ + (Z 0 - Zut k + 1)⁻¹ -
          (Z 0 - Z k + 1)⁻¹ - (Z 0 - Z k - 1)⁻¹) ≠ 0 := by
  dsimp only
  have hres : ∀ i : Fin 2, repairedOCM151Residual 2 1 1 ![0, 2] ![2, 0] ![2, 0] i = 0 := by
    rw [Fin.forall_fin_two]; constructor <;>
      · rw [repairedOCM151Residual_def]; simp only [fin_two_erase_zero, fin_two_erase_one,
          Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨(oneParamDiscreteCM_movingFrame_iff 1 1 n _ _ _).mpr hres, hres, ?_⟩
  simp only [fin_two_erase_zero, Finset.sum_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one]; norm_num

/-- **Refuted Claim (Literal `\label{OCM158}` and `main.tex:843` Lagrangian typos)**:
At `N = 2`, `λ = 3`, `g = 1`, `g' = 1`, `Z 0 t = t + (41 / 40) * t ^ 2`,
`Z 1 t = 2 + 2 * t - (41 / 40) * t ^ 2` at `t = 0`, `continuousOneParamCMEq` holds while the
literal `\label{OCM158}` expression fails the Euler–Lagrange equation (`-1 / 20 ≠ 0`) and fails
the `λ → 0` limit to both repaired `continuousCMLimitLagrangian` and literal `main.tex:843`. -/
theorem ocm158_literal_counterexample :
    let Zt : Fin 2 → ℝ → ℝ :=
      ![fun t ↦ t + (41 / 40 : ℝ) * t ^ 2, fun t ↦ 2 + 2 * t - (41 / 40 : ℝ) * t ^ 2]
    let Z : Fin 2 → ℝ := ![0, 2]
    let dZ : Fin 2 → ℝ := ![1, 2]
    let ddZ : Fin 2 → ℝ := ![41 / 20, -41 / 20]
    let litL : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun lam z dz ↦
      ∑ i : Fin 2, dz i -
        (1 / 2 : ℝ) * 1 * ∑ i : Fin 2, ∑ k ∈ Finset.univ.erase i, ((z i - z k) ^ 2)⁻¹ -
        1 * ∑ i : Fin 2, ∑ k ∈ Finset.univ.erase i,
          (Real.log |z i - z k + lam| + Real.log |z i - z k|)
    continuousOneParamCMEq 2 3 1 1 Z ddZ ∧
      (∀ i : Fin 2, HasDerivAt (Zt i) (dZ i) 0) ∧
      (∀ i : Fin 2, HasDerivAt (deriv (Zt i)) (ddZ i) 0) ∧
      deriv (fun q ↦ litL 3 (Function.update Z 0 q) dZ) (Z 0) -
        deriv (fun s ↦ deriv (fun q ↦ litL 3 (fun k ↦ Zt k s)
          (Function.update (fun k ↦ deriv (Zt k) s) 0 q)) (deriv (Zt 0) s)) 0 ≠ 0 ∧
      Tendsto (fun lam : ℝ ↦ litL lam Z dZ) (𝓝 0) (𝓝 (11 / 4 - 4 * Real.log 2)) ∧
      (11 / 4 - 4 * Real.log 2 ≠ continuousCMLimitLagrangian 2 1 Z dZ) ∧
      (11 / 4 - 4 * Real.log 2 ≠
        ∑ i : Fin 2, dZ i + 1 * ∑ i : Fin 2, ∑ k ∈ Finset.univ.erase i, ((Z i - Z k) ^ 2)⁻¹) := by
  intro Zt Z dZ ddZ litL
  have hd0 (t : ℝ) : HasDerivAt (Zt 0) (1 + (41 / 20 : ℝ) * t) t := by
    dsimp [Zt]; exact ((hasDerivAt_id t).fun_add
      ((hasDerivAt_pow 2 t).const_mul (41 / 40 : ℝ))).congr_deriv (by ring)
  have hd1 (t : ℝ) : HasDerivAt (Zt 1) (2 - (41 / 20 : ℝ) * t) t := by
    dsimp [Zt]; exact (((hasDerivAt_const t 2).fun_add ((hasDerivAt_id t).const_mul 2)).fun_sub
      ((hasDerivAt_pow 2 t).const_mul (41 / 40 : ℝ))).congr_deriv (by ring)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOneParamCMEq_iff, Fin.forall_fin_two]; constructor <;>
      · simp only [Z, ddZ, fin_two_erase_zero, fin_two_erase_one, Finset.sum_singleton,
          Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [Fin.forall_fin_two]; exact ⟨by simpa [dZ] using hd0 0, by simpa [dZ] using hd1 0⟩
  · rw [Fin.forall_fin_two, show deriv (Zt 0) = fun t ↦ 1 + (41 / 20 : ℝ) * t from
        funext fun t ↦ (hd0 t).deriv,
      show deriv (Zt 1) = fun t ↦ 2 - (41 / 20 : ℝ) * t from funext fun t ↦ (hd1 t).deriv]
    refine ⟨?_, ?_⟩
    · refine ((hasDerivAt_const_add_iff (1 : ℝ)).mpr
        ((hasDerivAt_id (0 : ℝ)).const_mul (41 / 20 : ℝ))).congr_deriv ?_
      dsimp [ddZ]; norm_num
    · refine ((hasDerivAt_const (0 : ℝ) 2).fun_sub
        ((hasDerivAt_id (0 : ℝ)).const_mul (41 / 20 : ℝ))).congr_deriv ?_
      dsimp [ddZ]; norm_num
  · have hq (z dz : Fin 2 → ℝ) :
        HasDerivAt (fun q : ℝ ↦ litL 3 z (Function.update dz 0 q)) 1 (dz 0) := by
      convert (hasDerivAt_add_const_iff (litL 3 z dz - dz 0)).mpr (hasDerivAt_id (dz 0)) using 1
      ext q; dsimp [litL]; simp only [Fin.sum_univ_two, Function.update_self,
        Function.update_of_ne one_ne_zero]; ring
    rw [show (fun s : ℝ ↦ deriv (fun q ↦ litL 3 (fun k ↦ Zt k s)
          (Function.update (fun k ↦ deriv (Zt k) s) 0 q)) (deriv (Zt 0) s)) = fun _ ↦ (1 : ℝ)
        from funext fun s ↦ (hq _ _).deriv, deriv_const,
      show (fun q : ℝ ↦ litL 3 (Function.update Z 0 q) dZ) = fun q ↦ (3 : ℝ) - (((q - 2) ^ 2)⁻¹ +
          (Real.log |q - 2 + 3| + Real.log |q - 2 - 3| + 2 * Real.log |q - 2|)) by
        ext q; dsimp [litL, Z, dZ]; rw [sub_sub, lit_cm_pot_eq q, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num]
    simp only [Z, Matrix.cons_val_zero]
    rw [((hasDerivAt_const (0 : ℝ) 3).fun_sub hasDerivAt_lit_cm_pot).deriv]; norm_num
  · have hlim := ((tendsto_const_nhds (x := (11 / 4 : ℝ)) (f := 𝓝 (0 : ℝ))).sub
      (((tendsto_log_abs_add (a := -2) (by norm_num)).add
        (tendsto_log_abs_add (a := 2) (by norm_num))).add
          (tendsto_const_nhds (x := 2 * Real.log 2))))
    rw [show (11 / 4 : ℝ) - (Real.log |-2| + Real.log |(2 : ℝ)| + 2 * Real.log 2) =
        11 / 4 - 4 * Real.log 2 by norm_num; ring] at hlim
    refine hlim.congr fun lam ↦ ?_
    dsimp [litL, Z, dZ]; rw [fin_two_offDiag_sum (fun x y ↦ ((x - y) ^ 2)⁻¹),
      fin_two_offDiag_sum (fun x y ↦ Real.log |x - y + lam| + Real.log |x - y|), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring
  · rw [continuousCMLimitLagrangian_def]
    rw [fin_two_offDiag_sum (fun x y ↦ ((x - y) ^ 2)⁻¹), Fin.sum_univ_two]
    simp only [Z, dZ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [fin_two_offDiag_sum (fun x y ↦ ((x - y) ^ 2)⁻¹), Fin.sum_univ_two]
    simp only [Z, dZ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; linarith

/-- **Refuted Claim (Literal `\label{OCM160}` Hamiltonian typos)**:
At `N = 2`, `λ = 3`, `g = 1`, `g' = 1`, `Z = ![0, 2]`, `P = ![1, 2]`, `dZ = ![1, 2]`, the
literal `\label{OCM160}` Hamiltonian fails `∂H_lit/∂P_0 = dZ 0`, fails the Legendre relation, and
fails `-∂H_lit/∂Z_0 = ddZ 0` on `ddZ = ![41 / 20, -41 / 20]`. -/
theorem ocm160_literal_counterexample :
    let Z : Fin 2 → ℝ := ![0, 2]
    let P : Fin 2 → ℝ := ![1, 2]
    let dZ : Fin 2 → ℝ := ![1, 2]
    let ddZ : Fin 2 → ℝ := ![41 / 20, -41 / 20]
    let litH : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun z p ↦
      ∑ i : Fin 2, (p i) ^ 2 +
        (1 / 2 : ℝ) * 1 * ∑ i : Fin 2, ∑ k ∈ Finset.univ.erase i, ((z i - z k) ^ 2)⁻¹ +
        1 * ∑ i : Fin 2, ∑ k ∈ Finset.univ.erase i,
          (Real.log |z i - z k + 3| + Real.log |z i - z k|)
    deriv (fun q ↦ litH Z (Function.update P 0 q)) (P 0) ≠ dZ 0 ∧
      ∑ i : Fin 2, P i * dZ i - continuousOneParamCMLagrangian 2 3 1 1 Z dZ ≠ litH Z P ∧
      -deriv (fun q ↦ litH (Function.update Z 0 q) P) (Z 0) ≠ ddZ 0 := by
  intro Z P dZ ddZ litH; refine ⟨?_, ?_, ?_⟩
  · have hp : HasDerivAt (fun q : ℝ ↦ litH Z (Function.update P 0 q)) 2 (P 0) := by
      convert (hasDerivAt_add_const_iff (litH Z P - P 0 ^ 2)).mpr (hasDerivAt_pow 2 (P 0)) using 1
      · ext q; dsimp [litH]
        simp only [Fin.sum_univ_two, Function.update_self, Function.update_of_ne one_ne_zero]; ring
      · simp [P]
    rw [hp.deriv]; simp only [dZ, Matrix.cons_val_zero]; norm_num
  · rw [continuousOneParamCMLagrangian_def]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    dsimp [litH, Z, P, dZ]
    rw [fin_two_offDiag_sum (fun x y ↦ ((x - y) ^ 2)⁻¹),
      fin_two_offDiag_sum (fun x y ↦ Real.log |x - y + 3| - Real.log |x - y|),
      fin_two_offDiag_sum (fun x y ↦ Real.log |x - y + 3| + Real.log |x - y|),
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; linarith
  · have hz : (fun q : ℝ ↦ litH (Function.update Z 0 q) P) = fun q ↦ (5 : ℝ) +
        (((q - 2) ^ 2)⁻¹ +
          (Real.log |q - 2 + 3| + Real.log |q - 2 - 3| + 2 * Real.log |q - 2|)) := by
      ext q; dsimp [litH, Z, P]; rw [add_assoc, lit_cm_pot_eq q, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    rw [hz]; simp only [Z, ddZ, Matrix.cons_val_zero,
      ((hasDerivAt_const_add_iff (5 : ℝ)).mpr hasDerivAt_lit_cm_pot).deriv]; norm_num

end Counterexamples

end Papers.arxiv_2305_18168

end
