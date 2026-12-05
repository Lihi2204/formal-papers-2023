module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justino Sánchez, "Existence of solutions
   for a $k$-Hessian equation and its connection with self-similar solutions", arXiv:2305.19364,
   https://arxiv.org/abs/2305.19364v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2305_19364.VolterraOperator

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IsLUB

/-!
# Local Existence and Uniqueness via Banach Fixed Point

Banach fixed-point local existence and uniqueness for the radial $k$-Hessian profile ODE
$c_{n,k} r^{1-n} (r^{n-k} (v')^k)' + \alpha v + \beta r v' = 0$ with $v(0) = a > 0$,
$v'(0) = 0$, formalizing the Banach fixed-point
contraction step of the Appendix and the local uniqueness and origin-asymptotic ingredients of
Section 2 in `arXiv:2305.19364`.

## Main declarations

* `Papers.arxiv_2305_19364.localExistenceDelta`,
  `Papers.arxiv_2305_19364.localExistenceRadius`: explicit invariant ball radius $\delta > 0$
  and contraction interval length $\tilde{r} > 0$.
* `Papers.arxiv_2305_19364.exists_unique_volterraOp_fixedPoint`,
  `volterra_fixedPoint_isRadialProfileODESolution`, `exists_local_radialProfileODESolution`:
  Banach fixed-point local existence and ODE equivalence.
* `Papers.arxiv_2305_19364.IsRadialProfileODESolution.eq_volterraOp_and_origin_limits`,
  `eq_of_near_zero`, `eq_on_Icc_of_deriv_ne_zero`, `eq_of_deriv_ne_zero`, and
  `IsGlobalRadialProfileSolution.eq_of_deriv_ne_zero`: Volterra equivalence, origin limits at
  $0^+$, and uniqueness on $[0, R_0)$ and $[0, \infty)$.

## Source correspondence

* Appendix (`k-Hessian_similarity_solutions.tex`, lines 607–644): choice of $\rho$ and
  $\tilde{r}$ and Banach fixed-point existence.
* Section 2 (`k-Hessian_similarity_solutions.tex`, lines 248–251, 276, 338–373): origin limits
  $\lim_{r \to 0^+} v'(r)/r = \lim_{r \to 0^+} v''(r)$ and ODE uniqueness.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2305_19364

private lemma rpow_one_div_pow_nat {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (k : ℝ))) ^ k = x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hk0, Real.rpow_one]

private lemma pow_nat_rpow_one_div {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ k) ^ (1 / (k : ℝ)) = x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hk0, Real.rpow_one]


private lemma integral_pow_sub_one {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) = s ^ n / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ by simpa [mul_div_cancel_left₀ _ hn0] using (hasDerivAt_pow n τ).div_const (n : ℝ))
    ((continuous_pow (n - 1)).intervalIntegrable 0 s)]
  simp [zero_pow (by omega : n ≠ 0)]

private lemma eq_const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hf hf'
    rcases div_eq_zero_iff.mp hslope.symm with hsub | hden
    · exact sub_eq_zero.mp hsub
    · linarith

private lemma tendsto_nhdsGT_zero_of_continuousOn {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Set.Ico 0 R)) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  (hf 0 ⟨le_rfl, hR⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with _ h1 h2
    exact ⟨h1.le, h2⟩))

private lemma hasDerivAt_integral_of_continuousOn {g : ℝ → ℝ} (R r : ℝ)
    (hg : ContinuousOn g (Set.Icc 0 R)) (hr : r ∈ Set.Ioo 0 R) :
    HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    ((hg r ⟨hr.1.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hr.1 hr.2))

private lemma intervalIntegrable_pow_mul (m : ℕ) {s R : ℝ} (hs0 : 0 ≤ s) (hsR : s ≤ R)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 R)) :
    IntervalIntegrable (fun τ ↦ τ ^ m * h τ) volume 0 s :=
  ((continuous_pow m).continuousOn.mul
    (hh.mono (Set.Icc_subset_Icc_right hsR))).intervalIntegrable_of_Icc hs0

private lemma integral_pow_mul_sub_const {n : ℕ} (hn : 1 ≤ n) {s R : ℝ} (a : ℝ)
    (hs0 : 0 ≤ s) (hsR : s ≤ R) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 R)) :
    ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * (φ τ - a) =
      (∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * φ τ) - a * (s ^ n / (n : ℝ)) := by
  have h1 : ∫ τ in (0 : ℝ)..s, (τ ^ (n - 1) * φ τ - τ ^ (n - 1) * a) =
      (∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * φ τ) - ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * a :=
    intervalIntegral.integral_sub (intervalIntegrable_pow_mul _ hs0 hsR hφ)
      (((continuous_pow (n - 1)).mul continuous_const).intervalIntegrable 0 s)
  simpa only [mul_sub, intervalIntegral.integral_mul_const, integral_pow_sub_one hn s,
    mul_comm (s ^ n / (n : ℝ)) a] using h1

private lemma intervalIntegral_abs_mul_pow_le {n : ℕ} (hn : 1 ≤ n) {s R : ℝ} (B : ℝ)
    (hs0 : 0 ≤ s) (hsR : s ≤ R) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc 0 R)) (hh_bd : ∀ τ ∈ Set.Icc 0 s, |h τ| ≤ B) :
    |∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * h τ| ≤ B * (s ^ n / (n : ℝ)) :=
  (intervalIntegral.abs_integral_le_integral_abs hs0).trans
    ((intervalIntegral.integral_mono_on hs0 (intervalIntegrable_pow_mul _ hs0 hsR hh_cont).abs
      (((continuous_pow (n - 1)).mul continuous_const).intervalIntegrable 0 s) fun τ hτ ↦ by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hτ.1 _)]
        exact mul_le_mul_of_nonneg_left (hh_bd τ hτ) (pow_nonneg hτ.1 _)).trans_eq
      (by dsimp only [Pi.mul_apply]; rw [intervalIntegral.integral_mul_const,
        integral_pow_sub_one hn s, mul_comm]))

private lemma integral_pow_mul_const_bounds {n : ℕ} (hn : 1 ≤ n) {s R a δ : ℝ}
    (hs0 : 0 ≤ s) (hsR : s ≤ R) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 R))
    (hbd : ∀ t ∈ Set.Icc 0 R, |φ t - a| ≤ δ) :
    (a - δ) * (s ^ n / (n : ℝ)) ≤ ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * φ τ ∧
      ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * φ τ ≤ (a + δ) * (s ^ n / (n : ℝ)) := by
  have h1 := intervalIntegral_abs_mul_pow_le hn δ hs0 hsR (hφ.sub continuousOn_const)
    fun τ hτ ↦ hbd τ ⟨hτ.1, hτ.2.trans hsR⟩
  dsimp only [Pi.sub_apply] at h1; rw [integral_pow_mul_sub_const hn a hs0 hsR hφ, abs_le] at h1
  exact ⟨by linarith, by linarith⟩

private lemma integral_abs_le_const_mul_id {g : ℝ → ℝ} {C r : ℝ} (hr : 0 ≤ r)
    (hg : IntervalIntegrable g volume 0 r) (hpt : ∀ s ∈ Set.Icc 0 r, |g s| ≤ C * s) :
    |∫ s in (0 : ℝ)..r, g s| ≤ (1 / 2) * C * r ^ 2 :=
  (intervalIntegral.abs_integral_le_integral_abs hr).trans
    ((intervalIntegral.integral_mono_on hr hg.abs
      ((continuous_const.mul continuous_id).intervalIntegrable 0 r) hpt).trans_eq
      (by dsimp only [Pi.mul_apply, id_eq]; rw [intervalIntegral.integral_const_mul,
        integral_id]; ring))

private lemma integral_abs_le_const_Icc {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hpt : ∀ s ∈ Set.Icc a b, |g s| ≤ C) :
    |∫ s in a..b, g s| ≤ C * (b - a) :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab hg.abs (continuous_const.intervalIntegrable a b)
      hpt).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]))


private lemma intervalIntegrable_volterraGF {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (α β : ℝ)
    {φ : ℝ → ℝ} {ρ r : ℝ} (hφ : ContinuousOn φ (Set.Icc 0 ρ)) (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) :
    IntervalIntegrable (fun s ↦ volterraG n k α (volterraF n k α β φ s)) volume 0 r :=
  ((continuousOn_volterraG_comp hk hn α β hφ).mono
    (Set.Icc_subset_Icc_right hrρ)).intervalIntegrable_of_Icc hr0

/-! ### 4. Banach Fixed-Point Local Existence & Equivalence with Radial ODE -/

/-- Explicit neighborhood radius $\delta > 0$ around $a$ for the Banach fixed-point ball. -/
def localExistenceDelta (n : ℕ) (α β a : ℝ) : ℝ :=
  a / (2 * (1 + 2 * |(n : ℝ) * β / α - 1|))

/-- Explicit local existence interval length $\tilde{r} > 0$. -/
def localExistenceRadius (n k : ℕ) (α β a : ℝ) : ℝ :=
  let δ := localExistenceDelta n α β a; let C_lip := |β / α| + |(1 : ℝ) / (n : ℝ) - β / α|
  let M_inv := (1 / 2) * (|α| * (C_lip * (a + δ)) / hessianRadialConst n k) ^ (1 / (k : ℝ))
  let A_low := |α| * a / (2 * (n : ℝ) * hessianRadialConst n k)
  let M_lip :=
    (C_lip / (2 * (k : ℝ))) * A_low ^ (1 / (k : ℝ) - 1) * (|α| / hessianRadialConst n k)
  min 1 (min (Real.sqrt (δ / (M_inv + 1))) (Real.sqrt (1 / (2 * (M_lip + 1)))))

/-- Positivity of `localExistenceDelta` for $a > 0$. -/
theorem localExistenceDelta_pos (n : ℕ) {α β a : ℝ} (ha : 0 < a) :
    0 < localExistenceDelta n α β a := by dsimp only [localExistenceDelta]; positivity

/-- Upper bound `localExistenceDelta n α β a ≤ a / 2` for $a > 0$. -/
theorem localExistenceDelta_le_half (n : ℕ) {α β a : ℝ} (ha : 0 < a) :
    localExistenceDelta n α β a ≤ a / 2 := by
  dsimp only [localExistenceDelta]
  exact div_le_div_of_nonneg_left ha.le (by norm_num)
    (by linarith [abs_nonneg ((n : ℝ) * β / α - 1)])

/-- Positivity of `localExistenceRadius` for $1 \le k \le n$, $a > 0$, $\alpha \ne 0$. -/
theorem localExistenceRadius_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {α β a : ℝ}
    (ha : 0 < a) (hα : α ≠ 0) : 0 < localExistenceRadius n k α β a := by
  have hn : 1 ≤ n := hk.trans hkn
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk hkn
  have hδ_pos : 0 < localExistenceDelta n α β a := localExistenceDelta_pos n ha
  dsimp only [localExistenceRadius]
  refine lt_min zero_lt_one (lt_min (Real.sqrt_pos.mpr (div_pos hδ_pos (by positivity)))
    (Real.sqrt_pos.mpr (div_pos zero_lt_one (by positivity))))

private lemma localExistenceRadius_le_inv (n k : ℕ) (α β a : ℝ) :
    let δ := localExistenceDelta n α β a; let C_lip := |β / α| + |(1 : ℝ) / (n : ℝ) - β / α|
    let M_inv := (1 / 2) * (|α| * (C_lip * (a + δ)) / hessianRadialConst n k) ^ (1 / (k : ℝ))
    localExistenceRadius n k α β a ≤ Real.sqrt (δ / (M_inv + 1)) :=
  (min_le_right _ _).trans (min_le_left _ _)

private lemma localExistenceRadius_le_lip (n k : ℕ) (α β a : ℝ) :
    let C_lip := |β / α| + |(1 : ℝ) / (n : ℝ) - β / α|
    let A_low := |α| * a / (2 * (n : ℝ) * hessianRadialConst n k)
    let M_lip :=
      (C_lip / (2 * (k : ℝ))) * A_low ^ (1 / (k : ℝ) - 1) * (|α| / hessianRadialConst n k)
    localExistenceRadius n k α β a ≤ Real.sqrt ((1 / 2) / (M_lip + 1)) := by
  dsimp only [localExistenceRadius]; rw [div_div]
  exact (min_le_right _ _).trans (min_le_right _ _)

private def iccMap {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) : C(Set.Icc a b, ℝ) :=
  ⟨fun x ↦ f x.1, hf.comp_continuous continuous_subtype_val fun x ↦ x.2⟩

private lemma dist_iccMap_le {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Icc a b)) (hf₂ : ContinuousOn f₂ (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) : |f₁ t - f₂ t| ≤ dist (iccMap hf₁) (iccMap hf₂) := by
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := iccMap hf₁) (g := iccMap hf₂) ⟨t, ht⟩

private def extendIcc {R : ℝ} (hR : 0 ≤ R) (φ : C(Set.Icc (0 : ℝ) R, ℝ)) (t : ℝ) : ℝ :=
  φ ⟨max 0 (min t R), ⟨le_max_left 0 _, max_le hR (min_le_right t R)⟩⟩

private lemma continuous_extendIcc {R : ℝ} (hR : 0 ≤ R) (φ : C(Set.Icc (0 : ℝ) R, ℝ)) :
    Continuous (extendIcc hR φ) :=
  φ.continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)

private lemma extendIcc_eq_of_mem {R : ℝ} (hR : 0 ≤ R) (φ : C(Set.Icc (0 : ℝ) R, ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) R) : extendIcc hR φ t = φ ⟨t, ht⟩ := by
  simp [extendIcc, min_eq_left ht.2, max_eq_right ht.1]

private lemma mul_sq_le_of_le_sqrt_div_add_one {M r B : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hB : 0 ≤ B) (hle : r ≤ Real.sqrt (B / (M + 1))) :
    M * r ^ 2 ≤ B := by
  have hsq : r ^ 2 ≤ B / (M + 1) :=
    (sq_le_sq.mpr (by rw [abs_of_pos hr, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hle)).trans_eq
      (Real.sq_sqrt (by positivity))
  calc M * r ^ 2 ≤ M * (B / (M + 1)) := mul_le_mul_of_nonneg_left hsq hM
    _ ≤ (M + 1) * (B / (M + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = B := mul_div_cancel₀ B (by positivity)

private lemma mul_le_half_of_le_inv_two_add_one {L η : ℝ}
    (hL : 0 ≤ L) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (2 * (L + 1))) : L * η ≤ 1 / 2 := by
  have h1 : (L + 1) * η ≤ 1 / 2 := by
    linarith [(le_div_iff₀' (by linarith : 0 < 2 * (L + 1))).mp hη]
  nlinarith

private lemma pow_nat_sub_one_mul {n : ℕ} (hn : 1 ≤ n) (r : ℝ) : r ^ (n - 1) * r = r ^ n := by
  conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]

private lemma pow_nat_sub_k_mul {n k : ℕ} (hkn : k ≤ n) (r : ℝ) : r ^ (n - k) * r ^ k = r ^ n := by
  rw [← pow_add]; congr 1; omega

private lemma continuousMap_eq_of_half_dist {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (f₁ f₂ : C(α, ℝ)) (h : ∀ x, |f₁ x - f₂ x| ≤ (1 / 2) * dist f₁ f₂) : f₁ = f₂ := by
  have hd : dist f₁ f₂ ≤ (1 / 2) * dist f₁ f₂ :=
    (ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)).mpr fun x ↦ by
      rw [Real.dist_eq]; exact h x
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := f₁) (y := f₂)])

private lemma eq_of_volterraOp_eq_on_Icc {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α β a r : ℝ} (ha : 0 < a) (hα : α ≠ 0) (hr : 0 < r)
    (hr_tilde : r ≤ localExistenceRadius n k α β a) {w₁ w₂ : ℝ → ℝ}
    (hw₁_cont : ContinuousOn w₁ (Set.Icc 0 r)) (hw₂_cont : ContinuousOn w₂ (Set.Icc 0 r))
    (hw₁_bd : ∀ t ∈ Set.Icc 0 r, |w₁ t - a| ≤ localExistenceDelta n α β a)
    (hw₂_bd : ∀ t ∈ Set.Icc 0 r, |w₂ t - a| ≤ localExistenceDelta n α β a)
    (hw₁_fp : ∀ t ∈ Set.Icc 0 r, w₁ t = volterraOp n k α β a w₁ t)
    (hw₂_fp : ∀ t ∈ Set.Icc 0 r, w₂ t = volterraOp n k α β a w₂ t) :
    ∀ t ∈ Set.Icc 0 r, w₁ t = w₂ t := by
  have hn : 1 ≤ n := hk.trans hkn
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk hkn
  set C_lip : ℝ := |β / α| + |(1 : ℝ) / (n : ℝ) - β / α|
  set A_low : ℝ := |α| * a / (2 * (n : ℝ) * hessianRadialConst n k)
  set M_lip : ℝ :=
    (C_lip / (2 * (k : ℝ))) * A_low ^ (1 / (k : ℝ) - 1) * (|α| / hessianRadialConst n k)
  have hM_nn : 0 ≤ M_lip := by positivity
  have hr_sq : M_lip * r ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr_tilde 2) hM_nn).trans
      (mul_sq_le_of_le_sqrt_div_add_one hM_nn (localExistenceRadius_pos hk hkn ha hα)
        (by norm_num) (localExistenceRadius_le_lip n k α β a))
  have heq : iccMap hw₁_cont = iccMap hw₂_cont :=
    continuousMap_eq_of_half_dist (iccMap hw₁_cont) (iccMap hw₂_cont) fun x ↦ by
      simp only [iccMap, ContinuousMap.coe_mk]; rw [hw₁_fp x.1 x.2, hw₂_fp x.1 x.2]
      exact (volterraOp_contraction_bound hk hkn hα ha le_rfl dist_nonneg hw₁_cont hw₂_cont
        hw₁_bd hw₂_bd (fun t ht ↦ dist_iccMap_le hw₁_cont hw₂_cont ht) x.2).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ x.2.1 x.2.2 2) hM_nn) dist_nonneg).trans
          (mul_le_mul_of_nonneg_right hr_sq dist_nonneg))
  exact fun t ht ↦ congrArg (fun f ↦ f ⟨t, ht⟩) heq

private lemma contDiffOn_one_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ r ∈ Set.Ioo a b, HasDerivAt f (f' r) r) (hc : ContinuousOn f' (Set.Ioo a b)) :
    ContDiffOn ℝ 1 f (Set.Ioo a b) := by
  change ContDiffOn ℝ ((0 : ℕ∞) + 1) f (Set.Ioo a b)
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr (hc.congr fun r hr ↦ (hd r hr).deriv)⟩

private lemma hasDerivAt_radialFlux (n k : ℕ) {v : ℝ → ℝ} {r : ℝ} (hv : ContDiffAt ℝ 2 v r) :
    HasDerivAt (fun s ↦ s ^ (n - k) * (deriv v s) ^ k)
      (deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r) r := by
  have hdv : ContDiffAt ℝ 1 (deriv v) r :=
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact (((hasDerivAt_pow (n - k) r).mul ((hasDerivAt_pow k (deriv v r)).comp r
    (hdv.differentiableAt one_ne_zero).hasDerivAt)).differentiableAt).hasDerivAt

private lemma radialFlux_eq_of_deriv_eq_neg_volterraG {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β : ℝ} (hα : α ≠ 0) {v : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hdv : deriv v s = -volterraG n k α (volterraF n k α β v s)) :
    hessianRadialConst n k * (s ^ (n - k) * (deriv v s) ^ k) =
      -β * s ^ n * v s + ((n : ℝ) * β - α) * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * v τ := by
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk.pos hkn
  rw [hdv, hk.neg_pow, volterraG_def, oddRoot_pow hk, volterraF_of_pos n k α β v hs]
  calc hessianRadialConst n k * (s ^ (n - k) * -(α * (s ^ k * ((β / α) * v s +
        (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * v τ)) /
        hessianRadialConst n k))
      = -(s ^ (n - k) * s ^ k) * (α * ((β / α) * v s +
          (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * v τ)) := by
        field_simp [hc_pos.ne']
    _ = _ := by rw [pow_nat_sub_k_mul hkn]; field_simp [hα, pow_ne_zero n hs.ne']; ring

private lemma tendsto_integral_pow_mul_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {v : ℝ → ℝ} (hv : ContinuousOn v (Set.Ico 0 R)) :
    Tendsto (fun r ↦ (r ^ n)⁻¹ * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ)
      (𝓝[>] 0) (𝓝 (v 0 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_nhdsGT_zero_of_continuousOn hR hv) ((ε / 2) * (n : ℝ)) (mul_pos (half_pos hε) hn_pos)
  refine ⟨min (R / 2) δ₁, lt_min (half_pos hR) hδ₁_pos, fun {r} hr_mem hdist ↦ ?_⟩
  have hr_pos : 0 < r := hr_mem; rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hdist
  have hv_Icc : ContinuousOn v (Set.Icc 0 r) := hv.mono (Set.Icc_subset_Ico_right
    (lt_of_lt_of_le hdist ((min_le_left _ _).trans (half_lt_self hR).le)))
  have hsub : (r ^ n)⁻¹ * (∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ) - v 0 / (n : ℝ) =
      (r ^ n)⁻¹ * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * (v τ - v 0) := by
    rw [integral_pow_mul_sub_const hn (v 0) hr_pos.le le_rfl hv_Icc]
    field_simp [pow_ne_zero n hr_pos.ne', hn_pos.ne']
  have h_int_bd := intervalIntegral_abs_mul_pow_le hn ((ε / 2) * (n : ℝ))
    hr_pos.le le_rfl (hv_Icc.sub continuousOn_const) fun τ hτ ↦ by
      rcases hτ.1.eq_or_lt with rfl | hτ_pos
      · change |v 0 - v 0| ≤ _; rw [sub_self, abs_zero]; positivity
      · exact (hδ₁ hτ_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
                              exact hτ.2.trans_lt (lt_of_lt_of_le hdist (min_le_right _ _)))).le
  rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hr_pos n))]
  calc (r ^ n)⁻¹ * |∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * (v τ - v 0)|
      ≤ (r ^ n)⁻¹ * (((ε / 2) * (n : ℝ)) * (r ^ n / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left h_int_bd (inv_nonneg.mpr (pow_nonneg hr_pos.le n))
    _ = ε / 2 := by field_simp [pow_ne_zero n hr_pos.ne', hn_pos.ne']
    _ < ε := half_lt_self hε

/-- Existence and uniqueness of a continuous fixed point of `volterraOp` on $[0, \tilde{r}]$
via `ContractingWith.exists_fixedPoint'`. -/
theorem exists_unique_volterraOp_fixedPoint {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α β a : ℝ} (ha : 0 < a) (hα : α ≠ 0) :
    let r_tilde := localExistenceRadius n k α β a; let δ := localExistenceDelta n α β a
    ∃ v : ℝ → ℝ, Continuous v ∧
      (∀ r ∈ Set.Icc 0 r_tilde, |v r - a| ≤ δ) ∧
      (∀ r ∈ Set.Icc 0 r_tilde, v r = volterraOp n k α β a v r) ∧
      ∀ w : ℝ → ℝ, ContinuousOn w (Set.Icc 0 r_tilde) →
        (∀ r ∈ Set.Icc 0 r_tilde, |w r - a| ≤ δ) →
        (∀ r ∈ Set.Icc 0 r_tilde, w r = volterraOp n k α β a w r) →
        ∀ r ∈ Set.Icc 0 r_tilde, w r = v r := by
  intro r_tilde δ; have hn : 1 ≤ n := hk.trans hkn
  have hr_pos : 0 < r_tilde := localExistenceRadius_pos hk hkn ha hα
  have hδ_pos : 0 < δ := localExistenceDelta_pos n ha
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk hkn
  set C_lip : ℝ := |β / α| + |(1 : ℝ) / (n : ℝ) - β / α|
  set M_inv : ℝ := (1 / 2) * (|α| * (C_lip * (a + δ)) / hessianRadialConst n k) ^ (1 / (k : ℝ))
  set A_low : ℝ := |α| * a / (2 * (n : ℝ) * hessianRadialConst n k)
  set M_lip : ℝ :=
    (C_lip / (2 * (k : ℝ))) * A_low ^ (1 / (k : ℝ) - 1) * (|α| / hessianRadialConst n k)
  have hr_sq_inv : M_inv * r_tilde ^ 2 ≤ δ :=
    mul_sq_le_of_le_sqrt_div_add_one (by positivity) hr_pos hδ_pos.le
      (localExistenceRadius_le_inv n k α β a)
  have hr_sq_lip : M_lip * r_tilde ^ 2 ≤ 1 / 2 :=
    mul_sq_le_of_le_sqrt_div_add_one (by positivity) hr_pos (by norm_num)
      (localExistenceRadius_le_lip n k α β a)
  let c₀ : C(Set.Icc (0 : ℝ) r_tilde, ℝ) := ContinuousMap.const _ a
  let S : Set C(Set.Icc (0 : ℝ) r_tilde, ℝ) := Metric.closedBall c₀ δ
  let T : C(Set.Icc (0 : ℝ) r_tilde, ℝ) → C(Set.Icc (0 : ℝ) r_tilde, ℝ) := fun φ ↦
    iccMap (continuousOn_volterraOp hk hn α β a (continuous_extendIcc hr_pos.le φ).continuousOn)
  have hmem_iff : ∀ φ : C(Set.Icc (0 : ℝ) r_tilde, ℝ),
      φ ∈ S ↔ ∀ x : Set.Icc (0 : ℝ) r_tilde, |φ x - a| ≤ δ := by
    intro φ; rw [Metric.mem_closedBall, ContinuousMap.dist_le hδ_pos.le]; simp [c₀, Real.dist_eq]
  have hMaps : Set.MapsTo T S S := by
    intro φ hφ; rw [hmem_iff] at hφ ⊢; intro x
    have hbd : ∀ t ∈ Set.Icc 0 r_tilde, |extendIcc hr_pos.le φ t| ≤ a + δ := fun t ht ↦ by
      rw [extendIcc_eq_of_mem hr_pos.le φ ht]
      have h2 := abs_sub_abs_le_abs_sub (φ ⟨t, ht⟩) a
      rw [abs_of_pos ha] at h2; linarith [hφ ⟨t, ht⟩]
    exact (volterraOp_self_map_bound hk hkn (a := a) (α := α) (β := β) (by positivity : 0 ≤ a + δ)
      (continuous_extendIcc hr_pos.le φ).continuousOn hbd x.2).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x.2.1 x.2.2 2) (by positivity)).trans hr_sq_inv)
  have hContr : ContractingWith (1 / 2 : ℝ≥0) (hMaps.restrict T S S) := by
    refine ⟨by norm_num, ?_⟩; rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩; rw [hmem_iff] at hφ hψ
    change dist (T φ) (T ψ) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist φ ψ
    rw [ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]; intro x
    have hdiff : ∀ t ∈ Set.Icc 0 r_tilde,
        |extendIcc hr_pos.le φ t - extendIcc hr_pos.le ψ t| ≤ dist φ ψ := fun t ht ↦ by
      rw [extendIcc_eq_of_mem hr_pos.le φ ht, extendIcc_eq_of_mem hr_pos.le ψ ht, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist (⟨t, ht⟩ : Set.Icc (0 : ℝ) r_tilde)
    rw [Real.dist_eq]
    calc |T φ x - T ψ x| ≤ M_lip * x.1 ^ 2 * dist φ ψ :=
          volterraOp_contraction_bound hk hkn hα ha le_rfl dist_nonneg
            (continuous_extendIcc hr_pos.le φ).continuousOn
            (continuous_extendIcc hr_pos.le ψ).continuousOn
            (fun t ht ↦ by rw [extendIcc_eq_of_mem hr_pos.le φ ht]; exact hφ ⟨t, ht⟩)
            (fun t ht ↦ by rw [extendIcc_eq_of_mem hr_pos.le ψ ht]; exact hψ ⟨t, ht⟩) hdiff x.2
      _ ≤ M_lip * r_tilde ^ 2 * dist φ ψ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x.2.1 x.2.2 2) (by positivity)) dist_nonneg
      _ ≤ (1 / 2) * dist φ ψ := mul_le_mul_of_nonneg_right hr_sq_lip dist_nonneg
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist φ ψ := by norm_num
  obtain ⟨φStar, hφStar_mem, hφStar_fp, _⟩ :=
    hContr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hMaps
      (Metric.mem_closedBall_self hδ_pos.le) (edist_ne_top c₀ (T c₀))
  have hv_bd : ∀ r ∈ Set.Icc 0 r_tilde, |extendIcc hr_pos.le φStar r - a| ≤ δ := fun r hr ↦ by
    rw [extendIcc_eq_of_mem hr_pos.le φStar hr]; exact (hmem_iff φStar).mp hφStar_mem ⟨r, hr⟩
  have hv_fp : ∀ r ∈ Set.Icc 0 r_tilde,
      extendIcc hr_pos.le φStar r = volterraOp n k α β a (extendIcc hr_pos.le φStar) r :=
    fun r hr ↦ by
      rw [extendIcc_eq_of_mem hr_pos.le φStar hr]
      exact (congrArg (fun f ↦ f ⟨r, hr⟩) hφStar_fp).symm
  exact ⟨extendIcc hr_pos.le φStar, continuous_extendIcc hr_pos.le φStar, hv_bd, hv_fp,
    fun w hw_cont hw_bd hw_fp ↦ eq_of_volterraOp_eq_on_Icc hk hkn ha hα hr_pos le_rfl
      hw_cont (continuous_extendIcc hr_pos.le φStar).continuousOn hw_bd hv_bd hw_fp hv_fp⟩

private lemma tendsto_origin_limits_of_volterra_ode {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a R₀ : ℝ} (ha : a ≠ 0) (hα : α ≠ 0) (hR₀ : 0 < R₀) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Ico 0 R₀)) (hv_cd2 : ContDiffOn ℝ 2 v (Set.Ioo 0 R₀))
    (hv0 : v 0 = a)
    (hdv_eq : ∀ r ∈ Set.Ioo 0 R₀, deriv v r = -volterraG n k α (volterraF n k α β v r))
    (hv_ode : ∀ r ∈ Set.Ioo 0 R₀,
      hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
          deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r +
        α * v r + β * r * deriv v r = 0) :
    let L := oddRoot k (-α * a / ((n : ℝ) * hessianRadialConst n k))
    Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (deriv (deriv v)) (𝓝[>] 0) (𝓝 L) := by
  intro L; have hk1 : 1 ≤ k := hk.pos; have hn : 1 ≤ n := hk1.trans hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hv_lim0 : Tendsto v (𝓝[>] 0) (𝓝 a) := by
    simpa [hv0] using tendsto_nhdsGT_zero_of_continuousOn hR₀ hv_cont
  have havg_lim : Tendsto (fun r ↦ (r ^ n)⁻¹ * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ)
      (𝓝[>] 0) (𝓝 (a / (n : ℝ))) := by
    simpa [hv0] using tendsto_integral_pow_mul_nhdsGT_zero hn hR₀ hv_cont
  have hlim1 : Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 L) := by
    have hquot_lim : Tendsto (fun r ↦ -α * ((β / α) * v r +
        (1 - (n : ℝ) * β / α) * ((r ^ n)⁻¹ * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ)) /
        hessianRadialConst n k) (𝓝[>] 0) (𝓝 (-α * a / ((n : ℝ) * hessianRadialConst n k))) := by
      have h_lin := ((tendsto_const_nhds (x := β / α)).mul hv_lim0).add
        ((tendsto_const_nhds (x := 1 - (n : ℝ) * β / α)).mul havg_lim)
      rw [show (β / α) * a + (1 - (n : ℝ) * β / α) * (a / (n : ℝ)) = a / (n : ℝ) by
        field_simp [hn_pos.ne']; ring] at h_lin
      have h2 := (h_lin.const_mul (-α)).div_const (hessianRadialConst n k)
      rwa [show -α * (a / (n : ℝ)) / hessianRadialConst n k =
        -α * a / ((n : ℝ) * hessianRadialConst n k) by field_simp [hn_pos.ne', hc_pos.ne']] at h2
    refine ((continuous_oddRoot hk1).continuousAt.tendsto.comp hquot_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀)] with r hr1 hr2
    dsimp only [Function.comp_def]
    rw [oddRoot_eq_iff hk, div_pow, hdv_eq r ⟨hr1, hr2⟩, hk.neg_pow, volterraG_def,
      oddRoot_pow hk, volterraF_of_pos n k α β v hr1]
    field_simp [pow_ne_zero k hr1.ne', hc_pos.ne']
  have hlim2 : Tendsto (deriv (deriv v)) (𝓝[>] 0) (𝓝 L) := by
    have hL_ne : L ≠ 0 := (oddRoot_ne_zero_iff hk1 _).mpr
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα) ha) (mul_ne_zero hn_pos.ne' hc_pos.ne'))
    have hLk : L ^ k = -α * a / ((n : ℝ) * hessianRadialConst n k) := oddRoot_pow hk _
    have hdv_lim : Tendsto (fun r ↦ β * r * deriv v r) (𝓝[>] 0) (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := β)).mul
        ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)).mul hlim1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul] at h1
      refine h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
      change β * r ^ 2 * (deriv v r / r) = β * r * deriv v r; field_simp [hr.ne']
    have hnum_lim : Tendsto (fun r ↦ -(((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k +
          (α * v r + β * r * deriv v r) / hessianRadialConst n k))
        (𝓝[>] 0) (𝓝 (-(((n - k : ℕ) : ℝ) * L ^ k + (α * a + 0) / hessianRadialConst n k))) :=
      (((tendsto_const_nhds (x := ((n - k : ℕ) : ℝ))).mul (hlim1.pow k)).add
        ((((tendsto_const_nhds (x := α)).mul hv_lim0).add hdv_lim).div_const _)).neg
    have hden_lim : Tendsto (fun r ↦ (k : ℝ) * (deriv v r / r) ^ (k - 1))
        (𝓝[>] 0) (𝓝 ((k : ℝ) * L ^ (k - 1))) :=
      (tendsto_const_nhds (x := (k : ℝ))).mul (hlim1.pow (k - 1))
    have hden_ne : (k : ℝ) * L ^ (k - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hL_ne)
    have hratio := hnum_lim.div hden_lim hden_ne
    have hratio_val : -(((n - k : ℕ) : ℝ) * L ^ k + (α * a + 0) / hessianRadialConst n k) /
        ((k : ℝ) * L ^ (k - 1)) = L := by
      have h_nLk : (n : ℝ) * hessianRadialConst n k * L * L ^ (k - 1) = -α * a := by
        calc (n : ℝ) * hessianRadialConst n k * L * L ^ (k - 1)
            = (n : ℝ) * hessianRadialConst n k * (L ^ (k - 1) * L) := by ring
          _ = (n : ℝ) * hessianRadialConst n k * L ^ k := by rw [pow_nat_sub_one_mul hk1]
          _ = -α * a := by rw [hLk]; field_simp [hn_pos.ne', hc_pos.ne']
      have h_knLk : (n : ℝ) * (k : ℝ) * hessianRadialConst n k * L ^ (k - 1) * L =
          (k : ℝ) * (-α * a) := by linear_combination (k : ℝ) * h_nLk
      rw [add_zero, Nat.cast_sub hkn, hLk]
      field_simp [hn_pos.ne', hc_pos.ne', Nat.cast_ne_zero.mpr (by omega : k ≠ 0),
        pow_ne_zero (k - 1) hL_ne]; linarith
    rw [hratio_val] at hratio; refine hratio.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀),
      hlim1.eventually_ne hL_ne] with r hr1 hr2 hq_ne
    have hode_r := hv_ode r ⟨hr1, hr2⟩
    rw [radial_kHessian_expanded hk1 hkn hr1 (hv_cd2.contDiffAt (Ioo_mem_nhds hr1 hr2))] at hode_r
    have hden_r : (k : ℝ) * (deriv v r / r) ^ (k - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hq_ne)
    change -(((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k +
        (α * v r + β * r * deriv v r) / hessianRadialConst n k) /
      ((k : ℝ) * (deriv v r / r) ^ (k - 1)) = deriv (deriv v) r
    rw [div_eq_iff hden_r]
    have hmul : hessianRadialConst n k *
        ((α * v r + β * r * deriv v r) / hessianRadialConst n k) =
        α * v r + β * r * deriv v r := mul_div_cancel₀ _ hc_pos.ne'
    have h1 : hessianRadialConst n k * (((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k +
        (α * v r + β * r * deriv v r) / hessianRadialConst n k) =
        hessianRadialConst n k *
          (-((k : ℝ) * (deriv v r / r) ^ (k - 1) * deriv (deriv v) r)) := by
      linear_combination hode_r + hmul
    linarith [mul_left_cancel₀ hc_pos.ne' h1]
  exact ⟨hlim1, hlim2⟩

/-- Any continuous fixed point of `volterraOp` on $[0, \tilde{r}]$ inside the $\delta$-ball
solves `IsRadialProfileODESolution` with exact second-order origin limits. -/
theorem volterra_fixedPoint_isRadialProfileODESolution {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a : ℝ} (ha : 0 < a) (hα : α ≠ 0) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Icc 0 (localExistenceRadius n k α β a)))
    (hv_bd : ∀ r ∈ Set.Icc 0 (localExistenceRadius n k α β a),
      |v r - a| ≤ localExistenceDelta n α β a)
    (hv_fp : ∀ r ∈ Set.Icc 0 (localExistenceRadius n k α β a),
      v r = volterraOp n k α β a v r) :
    let r_tilde := localExistenceRadius n k α β a
    let L := oddRoot k (-α * a / ((n : ℝ) * hessianRadialConst n k))
    IsRadialProfileODESolution n k α β a r_tilde v ∧
      Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (deriv (deriv v)) (𝓝[>] 0) (𝓝 L) := by
  intro r_tilde L; have hk1 : 1 ≤ k := hk.pos; have hn : 1 ≤ n := hk1.trans hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hr_pos : 0 < r_tilde := localExistenceRadius_pos hk1 hkn ha hα
  have hδ_le : localExistenceDelta n α β a ≤ a / 2 := localExistenceDelta_le_half n ha
  have hv0 : v 0 = a := by rw [hv_fp 0 ⟨le_rfl, hr_pos.le⟩, volterraOp_zero]
  have hv_pos : ∀ r ∈ Set.Icc 0 r_tilde, 0 < v r := fun r hr ↦ by
    linarith [(abs_le.mp (hv_bd r hr)).1]
  have hGF_cont := continuousOn_volterraG_comp hk1 hn α β hv_cont
  have hv_hasDeriv : ∀ r ∈ Set.Ioo 0 r_tilde,
      HasDerivAt v (-volterraG n k α (volterraF n k α β v r)) r := fun r hr ↦
    ((hasDerivAt_integral_of_continuousOn r_tilde r hGF_cont hr).const_sub a).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ by
        change v s = a - ∫ τ in (0 : ℝ)..s, volterraG n k α (volterraF n k α β v τ)
        rw [hv_fp s ⟨hs.1.le, hs.2.le⟩, volterraOp_def])
  have hdv_eq : ∀ r ∈ Set.Ioo 0 r_tilde,
      deriv v r = -volterraG n k α (volterraF n k α β v r) := fun r hr ↦ (hv_hasDeriv r hr).deriv
  have hv_cd1 : ContDiffOn ℝ 1 v (Set.Ioo 0 r_tilde) :=
    contDiffOn_one_of_hasDerivAt hv_hasDeriv (hGF_cont.mono Set.Ioo_subset_Icc_self).neg
  have hv_cd2 : ContDiffOn ℝ 2 v (Set.Ioo 0 r_tilde) := by
    change ContDiffOn ℝ ((1 : ℕ∞) + 1) v (Set.Ioo 0 r_tilde)
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hv_cd1.differentiableOn one_ne_zero, by simp, ?_⟩
    have hcont_τ : ContinuousOn (fun τ ↦ τ ^ (n - 1) * v τ) (Set.Icc 0 r_tilde) :=
      (continuous_pow (n - 1)).continuousOn.mul hv_cont
    have hint_cd1 := contDiffOn_one_of_hasDerivAt
      (fun r hr ↦ hasDerivAt_integral_of_continuousOn r_tilde r hcont_τ hr)
      (hcont_τ.mono Set.Ioo_subset_Icc_self)
    have hF_cd1 : ContDiffOn ℝ 1 (volterraF n k α β v) (Set.Ioo 0 r_tilde) :=
      (((contDiff_id.pow k).contDiffOn).mul ((contDiffOn_const.mul hv_cd1).add
        ((contDiffOn_const.mul ((contDiff_id.pow n).contDiffOn.inv
          fun r hr ↦ pow_ne_zero n (Set.mem_Ioo.mp hr).1.ne')).mul
          hint_cd1))).congr fun r hr ↦ volterraF_of_pos n k α β v (Set.mem_Ioo.mp hr).1
    refine ContDiffOn.congr (fun r hr ↦ ?_) hdv_eq
    have hF_lo := (volterraF_coercive_and_upper hk1 hn le_rfl hv_cont hv_bd ⟨hr.1.le, hr.2.le⟩).1
    have hF_pos : 0 < volterraF n k α β v r :=
      lt_of_lt_of_le (mul_pos (div_pos ha (mul_pos two_pos hn_pos)) (pow_pos hr.1 k)) hF_lo
    simp only [volterraG_def]
    convert ((contDiffAt_oddRoot hk1
      (div_ne_zero (mul_ne_zero hα hF_pos.ne') hc_pos.ne')).comp r
      (((contDiffOn_const.mul hF_cd1).div_const _ r hr).contDiffAt
        (Ioo_mem_nhds hr.1 hr.2))).neg.contDiffWithinAt
    rfl
  have hv0_deriv : HasDerivWithinAt v 0 (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hδ0 : 0 ≤ localExistenceDelta n α β a := (localExistenceDelta_pos n ha).le
    set C_inv : ℝ := (|β / α| + |(1 : ℝ) / (n : ℝ) - β / α|) * (a + localExistenceDelta n α β a)
    set K_inv : ℝ := (1 / 2) * (|α| * C_inv / hessianRadialConst n k) ^ (1 / (k : ℝ))
    have hK_nn : 0 ≤ K_inv := by dsimp only [K_inv, C_inv]; positivity
    refine ⟨min r_tilde (ε / (K_inv + 1)),
      lt_min hr_pos (div_pos hε (add_pos_of_nonneg_of_pos hK_nn zero_lt_one)),
      fun {r} hr_mem hdist ↦ ?_⟩
    have hr_pos' : 0 < r := lt_of_le_of_ne hr_mem.1 (Ne.symm hr_mem.2)
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos'] at hdist
    have hr_Icc : r ∈ Set.Icc 0 r_tilde := ⟨hr_pos'.le, hdist.le.trans (min_le_left _ _)⟩
    have hbd_r : ∀ t ∈ Set.Icc 0 r_tilde, |v t| ≤ a + localExistenceDelta n α β a := fun t ht ↦ by
      rw [abs_of_pos (hv_pos t ht)]; linarith [(abs_le.mp (hv_bd t ht)).2]
    have hself := volterraOp_self_map_bound hk1 hkn (a := a) (α := α) (β := β)
      (by positivity : 0 ≤ a + localExistenceDelta n α β a) hv_cont hbd_r hr_Icc
    rw [← hv_fp r hr_Icc] at hself
    rw [slope_def_field, hv0, sub_zero, Real.dist_eq, sub_zero, abs_div, abs_of_pos hr_pos']
    have hdiv_le : |v r - a| / r ≤ K_inv * r := by
      calc |v r - a| / r ≤ (K_inv * r ^ 2) / r := div_le_div_of_nonneg_right hself hr_pos'.le
        _ = K_inv * r := by field_simp [hr_pos'.ne']
    calc |v r - a| / r ≤ K_inv * r := hdiv_le
      _ ≤ (K_inv + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos'.le
      _ < (K_inv + 1) * (ε / (K_inv + 1)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist (min_le_right _ _)) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hv_ode : ∀ r ∈ Set.Ioo 0 r_tilde,
      hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
          deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r +
        α * v r + β * r * deriv v r = 0 := by
    intro r hr
    set RHS : ℝ → ℝ := fun s ↦
      -β * s ^ n * v s + ((n : ℝ) * β - α) * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * v τ
    have heq_flux : (fun s ↦ hessianRadialConst n k * (s ^ (n - k) * (deriv v s) ^ k)) =ᶠ[𝓝 r]
        RHS := Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦
      radialFlux_eq_of_deriv_eq_neg_volterraG hk hkn hα hs.1 (hdv_eq s hs)
    have hv_at : ContDiffAt ℝ 2 v r := hv_cd2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)
    have hRHS_deriv : HasDerivAt RHS (-r ^ (n - 1) * (α * v r + β * r * deriv v r)) r := by
      have hd_pow : HasDerivAt (fun s : ℝ ↦ s ^ n) ((n : ℝ) * r ^ (n - 1)) r := by
        simpa using hasDerivAt_pow n r
      have h1 := ((hd_pow.const_mul (-β)).mul
        (hv_at.differentiableAt (by norm_num)).hasDerivAt).add
        ((hasDerivAt_integral_of_continuousOn r_tilde r
          ((continuous_pow (n - 1)).continuousOn.mul hv_cont) hr).const_mul ((n : ℝ) * β - α))
      exact h1.congr_deriv (by dsimp only [Pi.mul_apply]; rw [← pow_nat_sub_one_mul hn r]; ring)
    have h_eq0 := (((hasDerivAt_radialFlux n k hv_at).const_mul
      (hessianRadialConst n k)).congr_of_eventuallyEq heq_flux.symm).unique hRHS_deriv
    calc hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
          deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r + α * v r + β * r * deriv v r
        = (r ^ (n - 1))⁻¹ * (hessianRadialConst n k *
            deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r) + (α * v r + β * r * deriv v r) := by
          ring
      _ = 0 := by rw [h_eq0]; field_simp [pow_ne_zero (n - 1) hr.1.ne']; ring
  have hsol : IsRadialProfileODESolution n k α β a r_tilde v := by
    rw [isRadialProfileODESolution_iff]
    exact ⟨hr_pos, hv_cont.mono Set.Ico_subset_Icc_self, hv_cd2, hv0, hv0_deriv,
      fun r hr ↦ hv_pos r ⟨hr.1, hr.2.le⟩, hv_ode⟩
  exact ⟨hsol, tendsto_origin_limits_of_volterra_ode hk hkn ha.ne' hα hr_pos
    (hv_cont.mono Set.Ico_subset_Icc_self) hv_cd2 hv0 hdv_eq hv_ode⟩

/-- Local existence theorem (Appendix, `arXiv:2305.19364`). -/
theorem exists_local_radialProfileODESolution {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a : ℝ} (ha : 0 < a) (hα : α ≠ 0) :
    ∃ (r_tilde : ℝ) (v : ℝ → ℝ),
      0 < r_tilde ∧ IsRadialProfileODESolution n k α β a r_tilde v ∧
      Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0)
        (𝓝 (oddRoot k (-α * a / ((n : ℝ) * hessianRadialConst n k)))) ∧
      Tendsto (deriv (deriv v)) (𝓝[>] 0)
        (𝓝 (oddRoot k (-α * a / ((n : ℝ) * hessianRadialConst n k)))) := by
  obtain ⟨v, hv_cont, hv_bd, hv_fp, _⟩ :=
    exists_unique_volterraOp_fixedPoint hk.pos hkn ha hα (β := β)
  obtain ⟨hsol, hlim1, hlim2⟩ :=
    volterra_fixedPoint_isRadialProfileODESolution hk hkn ha hα hv_cont.continuousOn hv_bd hv_fp
  exact ⟨localExistenceRadius n k α β a, v, localExistenceRadius_pos hk.pos hkn ha hα,
    hsol, hlim1, hlim2⟩

/-! ### 5. Equivalence with Volterra Equation and ODE Uniqueness -/

/-- Any `IsRadialProfileODESolution n k α β a R₀ v` solves the Volterra equation on $[0, R_0)$ and
satisfies both second-order origin limits at $0^+$. -/
theorem IsRadialProfileODESolution.eq_volterraOp_and_origin_limits {n k : ℕ} (hk : Odd k)
    (hkn : k ≤ n) {α β a R₀ : ℝ} (ha : a ≠ 0) (hα : α ≠ 0) {v : ℝ → ℝ}
    (hv : IsRadialProfileODESolution n k α β a R₀ v) :
    (∀ r ∈ Set.Ico 0 R₀, v r = volterraOp n k α β a v r) ∧
      (∀ r ∈ Set.Ioo 0 R₀, deriv v r = -volterraG n k α (volterraF n k α β v r)) ∧
      Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0)
        (𝓝 (oddRoot k (-α * a / ((n : ℝ) * hessianRadialConst n k)))) ∧
      Tendsto (deriv (deriv v)) (𝓝[>] 0)
        (𝓝 (oddRoot k (-α * a / ((n : ℝ) * hessianRadialConst n k)))) := by
  have hk1 : 1 ≤ k := hk.pos; have hn : 1 ≤ n := hk1.trans hkn
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  obtain ⟨hR₀, hv_cont, hv_cd2, hv0, hv0_deriv, _, hv_ode⟩ :=
    (isRadialProfileODESolution_iff n k α β a R₀ v).mp hv
  set W : ℝ → ℝ := fun r ↦
    hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) +
      β * r ^ n * v r - ((n : ℝ) * β - α) * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ
  have hW_deriv_zero : ∀ r ∈ Set.Ioo 0 R₀, HasDerivAt W 0 r := by
    intro r hr; have hv_at : ContDiffAt ℝ 2 v r := hv_cd2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)
    have hW_hd := (((hasDerivAt_radialFlux n k hv_at).const_mul (hessianRadialConst n k)).add
      (((by simpa using hasDerivAt_pow n r : HasDerivAt (fun s : ℝ ↦ s ^ n)
        ((n : ℝ) * r ^ (n - 1)) r).const_mul β).mul
        (hv_at.differentiableAt (by norm_num)).hasDerivAt)).sub
      ((hasDerivAt_integral_of_continuousOn ((r + R₀) / 2) r
        ((continuous_pow (n - 1)).continuousOn.mul
          (hv_cont.mono (Set.Icc_subset_Ico_right (by linarith [hr.2]))))
        ⟨hr.1, by linarith [hr.2]⟩).const_mul ((n : ℝ) * β - α))
    have hode_r := hv_ode r hr
    have hinv : (r ^ (n - 1))⁻¹ * (hessianRadialConst n k *
        deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r) =
        -(α * v r + β * r * deriv v r) := by linarith
    rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero (n - 1) hr.1.ne')] at hinv
    exact hW_hd.congr_deriv
      (by dsimp only [Pi.mul_apply]; rw [hinv, ← pow_nat_sub_one_mul hn r]; ring)
  have hW_const : ∀ r₁ ∈ Set.Ioo 0 R₀, ∀ r₂ ∈ Set.Ioo 0 R₀, W r₁ = W r₂ := by
    have hsub {u w : ℝ} (hu : u ∈ Set.Ioo 0 R₀) (hw : w ∈ Set.Ioo 0 R₀) (huw : u ≤ w) :
        W w = W u := eq_const_of_hasDerivAt_zero huw
      (fun x hx ↦ (hW_deriv_zero x
        ⟨hu.1.trans_le hx.1, hx.2.trans_lt hw.2⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ hW_deriv_zero x ⟨hu.1.trans hx.1, hx.2.trans hw.2⟩)
    intro r₁ hr₁ r₂ hr₂; rcases le_total r₁ r₂ with h12 | h21
    · exact (hsub hr₁ hr₂ h12).symm
    · exact hsub hr₂ hr₁ h21
  have hW_zero : ∀ r ∈ Set.Ioo 0 R₀, W r = 0 := by
    intro r hr; set C_W : ℝ := W r; by_contra hCW
    have hlim_W : Tendsto (fun s ↦ hessianRadialConst n k * (s ^ (n - k) * (deriv v s) ^ k))
        (𝓝[>] 0) (𝓝 C_W) := by
      have h_pow_v : Tendsto (fun s ↦ β * s ^ n * v s) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow (by omega : n ≠ 0), hv0] using
          (((tendsto_const_nhds (x := β)).mul
            ((tendsto_id.mono_left nhdsWithin_le_nhds).pow n)).mul
            (tendsto_nhdsGT_zero_of_continuousOn hR₀ hv_cont))
      have h_int_0 : Tendsto (fun s ↦ ((n : ℝ) * β - α) * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * v τ)
          (𝓝[>] 0) (𝓝 0) := by
        have h1 := (((tendsto_id.mono_left nhdsWithin_le_nhds).pow n).mul
          (tendsto_integral_pow_mul_nhdsGT_zero hn hR₀ hv_cont)).const_mul ((n : ℝ) * β - α)
        simp only [zero_pow (by omega : n ≠ 0), zero_mul, mul_zero] at h1
        refine h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
        change ((n : ℝ) * β - α) * (s ^ n * ((s ^ n)⁻¹ * _)) = _
        rw [mul_inv_cancel_left₀ (pow_ne_zero n hs.ne')]
      have hsum := ((tendsto_const_nhds (x := C_W)).sub h_pow_v).add h_int_0
      simp only [sub_zero, add_zero] at hsum; refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀)] with s hs1 hs2
      have hWs : W s = C_W := hW_const s ⟨hs1, hs2⟩ r hr; dsimp only [W] at hWs; linarith
    have hslope0 : Tendsto (slope v 0) (𝓝[>] 0) (𝓝 0) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hv0_deriv).mono_left
        (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ⟨hx.le, hx.ne'⟩)
    obtain ⟨U, hU, hU_bd⟩ := Filter.eventually_iff_exists_mem.mp
      (hlim_W.eventually (Metric.ball_mem_nhds C_W (half_pos (abs_pos.mpr hCW))))
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    set r₂ : ℝ := min (min r₁ r) 1
    have hr₂_pos : 0 < r₂ := lt_min (lt_min hr₁_pos hr.1) zero_lt_one
    set c₀ : ℝ := oddRoot k (C_W / (2 * hessianRadialConst n k))
    have hslope_bound : ∀ s ∈ Set.Ioo 0 r₂,
        (0 < C_W → c₀ ≤ slope v 0 s) ∧ (C_W < 0 → slope v 0 s ≤ c₀) := by
      intro s hs
      have hs_R₀ : s < R₀ :=
        hs.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans hr.2.le))
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope v (deriv v) hs.1
        (hv_cont.mono (Set.Icc_subset_Ico_right hs_R₀))
        (fun z hz ↦ ((hv_cd2.contDiffAt (Ioo_mem_nhds hz.1 (hz.2.trans hs_R₀))).differentiableAt
          (by norm_num)).hasDerivAt)
      rw [slope_def_field, ← hξ_eq]
      have hball := hU_bd ξ (hr₁_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hξ.1]
        exact (hξ.2.trans hs.2).trans_le ((min_le_left _ _).trans (min_le_left _ _)), hξ.1⟩)
      rw [Real.dist_eq, abs_sub_comm] at hball
      have hpow_le1 : ξ ^ (n - k) ≤ 1 :=
        pow_le_one₀ hξ.1.le ((hξ.2.trans hs.2).trans_le (min_le_right _ _)).le
      have h2' : (C_W / (2 * hessianRadialConst n k)) *
          (hessianRadialConst n k * ξ ^ (n - k)) = C_W / 2 * ξ ^ (n - k) := by
        field_simp [hc_pos.ne']
      constructor
      · intro hpos; rw [abs_of_pos hpos] at hball
        have h1 : C_W / 2 < hessianRadialConst n k * (ξ ^ (n - k) * (deriv v ξ) ^ k) := by
          linarith [(abs_lt.mp hball).2]
        by_contra hlt; push Not at hlt
        have hpow_lt : (deriv v ξ) ^ k < c₀ ^ k := hk.strictMono_pow hlt
        rw [oddRoot_pow hk] at hpow_lt
        have h1' := mul_lt_mul_of_pos_right hpow_lt (mul_pos hc_pos (pow_pos hξ.1 (n - k)))
        nlinarith
      · intro hneg; rw [abs_of_neg hneg] at hball
        have h1 : hessianRadialConst n k * (ξ ^ (n - k) * (deriv v ξ) ^ k) < C_W / 2 := by
          linarith [(abs_lt.mp hball).1]
        by_contra hgt; push Not at hgt
        have hpow_gt : c₀ ^ k < (deriv v ξ) ^ k := hk.strictMono_pow hgt
        rw [oddRoot_pow hk] at hpow_gt
        have h1' := mul_lt_mul_of_pos_right hpow_gt (mul_pos hc_pos (pow_pos hξ.1 (n - k)))
        nlinarith
    rcases ne_iff_lt_or_gt.mp hCW with hneg | hpos
    · have hc₀_neg : c₀ < 0 :=
        (oddRoot_neg_iff hk1 _).mpr (div_neg_of_neg_of_pos hneg (by positivity))
      linarith [le_of_tendsto hslope0 (Filter.eventually_iff_exists_mem.mpr
        ⟨Set.Ioo 0 r₂, Ioo_mem_nhdsGT hr₂_pos, fun s hs ↦ (hslope_bound s hs).2 hneg⟩)]
    · have hc₀_pos : 0 < c₀ := (oddRoot_pos_iff hk1 _).mpr (div_pos hpos (by positivity))
      linarith [ge_of_tendsto hslope0 (Filter.eventually_iff_exists_mem.mpr
        ⟨Set.Ioo 0 r₂, Ioo_mem_nhdsGT hr₂_pos, fun s hs ↦ (hslope_bound s hs).1 hpos⟩)]
  have hdv_volterra : ∀ r ∈ Set.Ioo 0 R₀,
      deriv v r = -volterraG n k α (volterraF n k α β v r) := by
    intro r hr; have hWr := hW_zero r hr; dsimp only [W] at hWr
    have hr_nk0 : r ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hr.1.ne'
    symm; rw [volterraG_def, ← oddRoot_neg, oddRoot_eq_iff hk, volterraF_of_pos n k α β v hr.1]
    have h1 : hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) =
        -β * (r ^ (n - k) * r ^ k) * v r +
          ((n : ℝ) * β - α) * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ := by
      rw [pow_nat_sub_k_mul hkn]; linarith
    calc -(α * (r ^ k * ((β / α) * v r +
          (1 - (n : ℝ) * β / α) * (r ^ n)⁻¹ * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ)) /
          hessianRadialConst n k)
        = (-β * (r ^ (n - k) * r ^ k) * v r +
            ((n : ℝ) * β - α) * ∫ τ in (0 : ℝ)..r, τ ^ (n - 1) * v τ) /
            (hessianRadialConst n k * r ^ (n - k)) := by
          rw [← pow_nat_sub_k_mul hkn]
          field_simp [hc_pos.ne', hr_nk0, pow_ne_zero k hr.1.ne', hα]; ring
      _ = (hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k)) /
            (hessianRadialConst n k * r ^ (n - k)) := by rw [h1]
      _ = (deriv v r) ^ k := by field_simp [hc_pos.ne', hr_nk0]
  have hv_volterra : ∀ r ∈ Set.Ico 0 R₀, v r = volterraOp n k α β a v r := by
    intro r hr; rcases hr.1.eq_or_lt with rfl | hr_pos
    · rw [hv0, volterraOp_zero]
    · have hv_Icc : ContinuousOn v (Set.Icc 0 r) := hv_cont.mono (Set.Icc_subset_Ico_right hr.2)
      have h0 := eq_const_of_hasDerivAt_zero hr.1
        (hv_Icc.sub (continuousOn_volterraOp hk1 hn α β a hv_Icc))
        (fun s hs ↦ by
          have hd := (hasDerivAt_integral_of_continuousOn r s
            (continuousOn_volterraG_comp hk1 hn α β hv_Icc) hs).const_sub a
          rw [← hdv_volterra s ⟨hs.1, hs.2.trans hr.2⟩] at hd
          have hsub := (((hv_cd2.contDiffAt (Ioo_mem_nhds hs.1 (hs.2.trans hr.2))).differentiableAt
            (by norm_num)).hasDerivAt).sub hd
          have hfun_eq :
              (v - fun x ↦ a - ∫ τ in (0 : ℝ)..x, volterraG n k α (volterraF n k α β v τ)) =
                v - volterraOp n k α β a v := by
            funext x; simp only [Pi.sub_apply, volterraOp_def]
          rw [hfun_eq] at hsub
          exact hsub.congr_deriv (sub_self _))
      dsimp only [Pi.sub_apply] at h0; rw [hv0, volterraOp_zero, sub_self] at h0
      exact sub_eq_zero.mp h0
  exact ⟨hv_volterra, hdv_volterra, tendsto_origin_limits_of_volterra_ode hk hkn ha hα hR₀
    hv_cont hv_cd2 hv0 hdv_volterra hv_ode⟩

/-- Local uniqueness near the origin on $[0, r_1]$ for some $r_1 \in (0, R_0)$. -/
theorem IsRadialProfileODESolution.eq_of_near_zero {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a R₀ : ℝ} (ha : 0 < a) (hα : α ≠ 0) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsRadialProfileODESolution n k α β a R₀ v₁)
    (hv₂ : IsRadialProfileODESolution n k α β a R₀ v₂) :
    ∃ r₁ ∈ Set.Ioo 0 R₀, ∀ r ∈ Set.Icc 0 r₁, v₁ r = v₂ r := by
  have hk1 : 1 ≤ k := hk.pos
  obtain ⟨hR₀, hv₁_cont, _, hv₁_0, _, _, _⟩ :=
    (isRadialProfileODESolution_iff n k α β a R₀ v₁).mp hv₁
  obtain ⟨_, hv₂_cont, _, hv₂_0, _, _, _⟩ :=
    (isRadialProfileODESolution_iff n k α β a R₀ v₂).mp hv₂
  set δ : ℝ := localExistenceDelta n α β a
  obtain ⟨r_a, hr_a_pos, hr_a⟩ := Metric.continuousWithinAt_iff.mp
    (hv₁_cont 0 ⟨le_rfl, hR₀⟩) δ (localExistenceDelta_pos n ha)
  obtain ⟨r_b, hr_b_pos, hr_b⟩ := Metric.continuousWithinAt_iff.mp
    (hv₂_cont 0 ⟨le_rfl, hR₀⟩) δ (localExistenceDelta_pos n ha)
  set r₁ : ℝ := min (min (localExistenceRadius n k α β a) (R₀ / 2)) (min (r_a / 2) (r_b / 2))
  have hr₁_pos : 0 < r₁ := lt_min (lt_min (localExistenceRadius_pos hk1 hkn ha hα) (half_pos hR₀))
    (lt_min (half_pos hr_a_pos) (half_pos hr_b_pos))
  have hr₁_lt_R₀ : r₁ < R₀ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hR₀)
  have hnear_bd {v : ℝ → ℝ} (hv_0 : v 0 = a) {r_v : ℝ} (hr_v : 0 < r_v)
      (h_v : ∀ r ∈ Set.Ico 0 R₀, dist r 0 < r_v → dist (v r) (v 0) < δ)
      (hr₁_v : r₁ ≤ r_v / 2) {r : ℝ} (hr : r ∈ Set.Icc 0 r₁) : |v r - a| ≤ δ := by
    have h1 := h_v r ⟨hr.1, hr.2.trans_lt hr₁_lt_R₀⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2, half_lt_self hr_v])
    rw [hv_0, Real.dist_eq] at h1; exact h1.le
  exact ⟨r₁, ⟨hr₁_pos, hr₁_lt_R₀⟩, eq_of_volterraOp_eq_on_Icc hk1 hkn ha hα hr₁_pos
    ((min_le_left _ _).trans (min_le_left _ _))
    (hv₁_cont.mono (Set.Icc_subset_Ico_right hr₁_lt_R₀))
    (hv₂_cont.mono (Set.Icc_subset_Ico_right hr₁_lt_R₀))
    (fun _ hr ↦ hnear_bd hv₁_0 hr_a_pos hr_a
      ((min_le_right _ _).trans (min_le_left _ _)) hr)
    (fun _ hr ↦ hnear_bd hv₂_0 hr_b_pos hr_b
      ((min_le_right _ _).trans (min_le_right _ _)) hr)
    (fun r hr ↦ (hv₁.eq_volterraOp_and_origin_limits hk hkn ha.ne' hα).1 r
      ⟨hr.1, hr.2.trans_lt hr₁_lt_R₀⟩)
    (fun r hr ↦ (hv₂.eq_volterraOp_and_origin_limits hk hkn ha.ne' hα).1 r
      ⟨hr.1, hr.2.trans_lt hr₁_lt_R₀⟩)⟩

/-- Continuation uniqueness on $[r_1, r_2] \subset (0, R_0)$ whenever $v_1 = v_2$ on $[0, r_1]$
and $v_1'(r) \ne 0$ for all $r \in [r_1, r_2]$. -/
theorem IsRadialProfileODESolution.eq_on_Icc_of_deriv_ne_zero {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a R₀ r₁ r₂ : ℝ} (ha : a ≠ 0) (hα : α ≠ 0) (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < R₀)
    {v₁ v₂ : ℝ → ℝ} (hv₁ : IsRadialProfileODESolution n k α β a R₀ v₁)
    (hv₂ : IsRadialProfileODESolution n k α β a R₀ v₂) (hinit : ∀ r ∈ Set.Icc 0 r₁, v₁ r = v₂ r)
    (hderiv_ne : ∀ r ∈ Set.Icc r₁ r₂, deriv v₁ r ≠ 0) :
    ∀ r ∈ Set.Icc r₁ r₂, v₁ r = v₂ r := by
  have hk1 : 1 ≤ k := hk.pos; have hn : 1 ≤ n := hk1.trans hkn
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  obtain ⟨_, hv₁_cont, _, _, _, _, _⟩ := (isRadialProfileODESolution_iff n k α β a R₀ v₁).mp hv₁
  obtain ⟨_, hv₂_cont, _, _, _, _, _⟩ := (isRadialProfileODESolution_iff n k α β a R₀ v₂).mp hv₂
  have hvol₁ := hv₁.eq_volterraOp_and_origin_limits hk hkn ha hα
  have hvol₂ := hv₂.eq_volterraOp_and_origin_limits hk hkn ha hα
  let Q₁ : ℝ → ℝ := fun s ↦ α * volterraF n k α β v₁ s / hessianRadialConst n k
  let Q₂ : ℝ → ℝ := fun s ↦ α * volterraF n k α β v₂ s / hessianRadialConst n k
  have hQ_cont {v : ℝ → ℝ} (hv : ContinuousOn v (Set.Ico 0 R₀)) :
      ContinuousOn (fun s ↦ α * volterraF n k α β v s / hessianRadialConst n k) (Set.Icc 0 r₂) :=
    (continuousOn_const.mul
      (continuousOn_volterraF hk1 hn α β (hv.mono (Set.Icc_subset_Ico_right hr₂)))).div_const _
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    (ConditionallyCompleteLinearOrder.isCompact_Icc r₁ r₂).exists_isMinOn
      (Set.nonempty_Icc.mpr h12) ((hQ_cont hv₁_cont).norm.mono (Set.Icc_subset_Icc_left hr₁.le))
  set M₁ : ℝ := |Q₁ s_min| / 2
  have hM₁_pos : 0 < M₁ := half_pos (abs_pos.mpr fun h0 ↦
    hderiv_ne s_min hs_min_mem (by
      rw [hvol₁.2.1 s_min ⟨hr₁.trans_le hs_min_mem.1, hs_min_mem.2.trans_lt hr₂⟩, neg_eq_zero,
        volterraG_def, ← not_ne_iff, oddRoot_ne_zero_iff hk1, not_ne_iff]; exact h0))
  have hQ₁_mag : ∀ s ∈ Set.Icc r₁ r₂, 2 * M₁ ≤ |Q₁ s| := fun s hs ↦ by
    have hle : ‖Q₁ s_min‖ ≤ ‖Q₁ s‖ := hs_min hs
    simp only [Real.norm_eq_abs] at hle; dsimp only [M₁]; linarith
  set C_lip : ℝ := |β / α| + |(1 : ℝ) / (n : ℝ) - β / α|
  set L_G : ℝ := (1 / (k : ℝ)) * M₁ ^ (1 / (k : ℝ) - 1) * (|α| / hessianRadialConst n k)
  set L_F : ℝ := C_lip * r₂ ^ k
  have hLGLF_nn : 0 ≤ L_G * L_F := by
    have hLG : 0 ≤ L_G := mul_nonneg
      (mul_nonneg (by positivity) (Real.rpow_nonneg hM₁_pos.le _)) (by positivity)
    have hLF : 0 ≤ L_F := mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (pow_nonneg (hr₁.le.trans h12) _)
    exact mul_nonneg hLG hLF
  set S : Set ℝ := {r ∈ Set.Icc r₁ r₂ | ∀ t ∈ Set.Icc r₁ r, v₁ t = v₂ t}
  have hr₁_S : r₁ ∈ S := ⟨⟨le_rfl, h12⟩, fun t ht ↦ by
    rw [le_antisymm ht.2 ht.1]; exact hinit r₁ ⟨hr₁.le, le_rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨r₂, fun _ hr ↦ hr.1.2⟩; set r_star : ℝ := sSup S
  have hr_star_mem_Icc : r_star ∈ Set.Icc r₁ r₂ :=
    ⟨le_csSup hS_bdd hr₁_S, csSup_le ⟨r₁, hr₁_S⟩ fun _ hr ↦ hr.1.2⟩
  have hr_star_S : r_star ∈ S := by
    refine ⟨hr_star_mem_Icc, fun t ht ↦ ?_⟩; rcases ht.2.eq_or_lt with rfl | ht_lt
    · rcases hr_star_mem_Icc.1.eq_or_lt with h_eq1 | h_gt1
      · rw [← h_eq1]; exact hinit r₁ ⟨hr₁.le, le_rfl⟩
      · have hmem_star : r_star ∈ Set.Ico 0 R₀ :=
          ⟨hr₁.le.trans hr_star_mem_Icc.1, hr_star_mem_Icc.2.trans_lt hr₂⟩
        have hcont_diff : ContinuousWithinAt (fun r ↦ v₁ r - v₂ r) (Set.Icc r₁ r₂) r_star :=
          ((hv₁_cont r_star hmem_star).sub (hv₂_cont r_star hmem_star)).mono
            fun r hr ↦ ⟨hr₁.le.trans hr.1, hr.2.trans_lt hr₂⟩
        by_contra hne
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont_diff _
          (abs_pos.mpr (sub_ne_zero.mpr hne))
        obtain ⟨u, hu_S, hu_gt⟩ := exists_lt_of_lt_csSup ⟨r₁, hr₁_S⟩
          (max_lt h_gt1 (sub_lt_self r_star hδ_pos))
        have h1 := hδ hu_S.1 (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd hu_S))]
          linarith [lt_of_le_of_lt (le_max_right _ _) hu_gt])
        rw [Real.dist_eq, sub_eq_zero.mpr (hu_S.2 u ⟨hu_S.1.1, le_rfl⟩),
          zero_sub, abs_neg] at h1
        exact lt_irrefl _ h1
    · obtain ⟨u, hu_mem, hu_gt⟩ := exists_lt_of_lt_csSup ⟨r₁, hr₁_S⟩ ht_lt
      exact hu_mem.2 t ⟨ht.1, hu_gt.le⟩
  have heq_0_star : ∀ t ∈ Set.Icc 0 r_star, v₁ t = v₂ t := fun t ht ↦ by
    rcases le_total t r₁ with ht1 | ht1
    · exact hinit t ⟨ht.1, ht1⟩
    · exact hr_star_S.2 t ⟨ht1, ht.2⟩
  by_contra hnot_all
  have hr_star_lt : r_star < r₂ :=
    lt_of_le_of_ne hr_star_mem_Icc.2 fun heq ↦ hnot_all fun r hr ↦ by
      rw [heq] at hr_star_S; exact hr_star_S.2 r hr
  have hv_eq_star : v₁ r_star = v₂ r_star := hr_star_S.2 r_star ⟨hr_star_mem_Icc.1, le_rfl⟩
  have hQ_eq_star : Q₁ r_star = Q₂ r_star := by
    have hr_pos : 0 < r_star := hr₁.trans_le hr_star_mem_Icc.1; dsimp only [Q₁, Q₂]; congr 2
    rw [volterraF_of_pos n k α β v₁ hr_pos, volterraF_of_pos n k α β v₂ hr_pos, hv_eq_star]
    congr 3; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    simp only [Set.uIcc_of_le hr_pos.le] at hτ; rw [heq_0_star τ hτ]
  obtain ⟨δ_q, hδ_q_pos, hδ_q⟩ := Metric.continuousWithinAt_iff.mp
    (((hQ_cont hv₂_cont).sub (hQ_cont hv₁_cont)) r_star
      ⟨hr₁.le.trans hr_star_mem_Icc.1, hr_star_mem_Icc.2⟩) M₁ hM₁_pos
  set η : ℝ := min (r₂ - r_star) (min (δ_q / 2) (1 / (2 * (L_G * L_F + 1))))
  have hη_pos : 0 < η :=
    lt_min (sub_pos.mpr hr_star_lt) (lt_min (half_pos hδ_q_pos) (div_pos zero_lt_one (by linarith)))
  have hr_plus_le : r_star + η ≤ r₂ := by
    linarith [min_le_left (r₂ - r_star) (min (δ_q / 2) (1 / (2 * (L_G * L_F + 1))))]
  have hQ₂_good : ∀ s ∈ Set.Icc r_star (r_star + η), M₁ ≤ |Q₂ s| ∧ 0 ≤ Q₁ s * Q₂ s := by
    intro s hs
    have hs_r₁r₂ : s ∈ Set.Icc r₁ r₂ := ⟨hr_star_mem_Icc.1.trans hs.1, hs.2.trans hr_plus_le⟩
    have hq_sub := hδ_q ⟨hr₁.le.trans hs_r₁r₂.1, hs_r₁r₂.2⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have h2 : η ≤ δ_q / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hs.2])
    simp only [Pi.sub_apply, Real.dist_eq] at hq_sub
    change |Q₂ s - Q₁ s - (Q₂ r_star - Q₁ r_star)| < M₁ at hq_sub
    rw [hQ_eq_star, sub_self, sub_zero, abs_sub_comm] at hq_sub
    have hQ₁_s := hQ₁_mag s hs_r₁r₂; have hsub_abs := abs_sub_abs_le_abs_sub (Q₁ s) (Q₂ s)
    refine ⟨by linarith, ?_⟩
    rcases (abs_pos.mp (lt_of_lt_of_le (by positivity) hQ₁_s)).lt_or_gt with hneg | hpos
    · rw [abs_of_neg hneg] at hQ₁_s
      exact mul_nonneg_of_nonpos_of_nonpos hneg.le (by linarith [(abs_lt.mp hq_sub).1])
    · rw [abs_of_pos hpos] at hQ₁_s
      exact mul_nonneg hpos.le (by linarith [(abs_lt.mp hq_sub).2])
  have hv₁_sub : ContinuousOn v₁ (Set.Icc r_star (r_star + η)) := hv₁_cont.mono fun z hz ↦
    ⟨hr₁.le.trans (hr_star_mem_Icc.1.trans hz.1), (hz.2.trans hr_plus_le).trans_lt hr₂⟩
  have hv₂_sub : ContinuousOn v₂ (Set.Icc r_star (r_star + η)) := hv₂_cont.mono fun z hz ↦
    ⟨hr₁.le.trans (hr_star_mem_Icc.1.trans hz.1), (hz.2.trans hr_plus_le).trans_lt hr₂⟩
  set D : ℝ := dist (iccMap hv₁_sub) (iccMap hv₂_sub); have hD_nn : 0 ≤ D := dist_nonneg
  have hdiff_0_plus : ∀ t ∈ Set.Icc 0 (r_star + η), |v₁ t - v₂ t| ≤ D := fun t ht ↦ by
    rcases le_total t r_star with hle | hge
    · rw [heq_0_star t ⟨ht.1, hle⟩, sub_self, abs_zero]; exact hD_nn
    · exact dist_iccMap_le hv₁_sub hv₂_sub ⟨hge, ht.2⟩
  have hg_eq : iccMap hv₁_sub = iccMap hv₂_sub :=
    continuousMap_eq_of_half_dist (iccMap hv₁_sub) (iccMap hv₂_sub) fun x ↦ by
      have hr := x.2
      have hr_0R₀ : x.1 ∈ Set.Ico 0 R₀ :=
        ⟨hr₁.le.trans (hr_star_mem_Icc.1.trans hr.1), (hr.2.trans hr_plus_le).trans_lt hr₂⟩
      have hstar_0R₀ : r_star ∈ Set.Ico 0 R₀ :=
        ⟨hr₁.le.trans hr_star_mem_Icc.1, hr_star_lt.trans hr₂⟩
      have hv₁_Iccp : ContinuousOn v₁ (Set.Icc 0 (r_star + η)) :=
        hv₁_cont.mono (Set.Icc_subset_Ico_right (hr_plus_le.trans_lt hr₂))
      have hv₂_Iccp : ContinuousOn v₂ (Set.Icc 0 (r_star + η)) :=
        hv₂_cont.mono (Set.Icc_subset_Ico_right (hr_plus_le.trans_lt hr₂))
      have hGF₁_int := intervalIntegrable_volterraGF hk1 hn α β hv₁_Iccp hr_0R₀.1 hr.2
      have hGF₂_int := intervalIntegrable_volterraGF hk1 hn α β hv₂_Iccp hr_0R₀.1 hr.2
      have hu_left : Set.uIcc 0 r_star ⊆ Set.uIcc 0 x.1 := by
        rw [Set.uIcc_of_le hstar_0R₀.1, Set.uIcc_of_le hr_0R₀.1]
        exact Set.Icc_subset_Icc_right hr.1
      have hu_right : Set.uIcc r_star x.1 ⊆ Set.uIcc 0 x.1 := by
        rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le hr_0R₀.1]; exact Set.Icc_subset_Icc_left hstar_0R₀.1
      have hint₁_starr := hGF₁_int.mono_set hu_right
      have hint₂_starr := hGF₂_int.mono_set hu_right
      have hv_sub_star {v : ℝ → ℝ} (hv_eq : ∀ r ∈ Set.Ico 0 R₀, v r = volterraOp n k α β a v r)
          (hGF_int : IntervalIntegrable
            (fun s ↦ volterraG n k α (volterraF n k α β v s)) volume 0 x.1) :
          v x.1 = v r_star - ∫ s in r_star..x.1, volterraG n k α (volterraF n k α β v s) := by
        rw [hv_eq x.1 hr_0R₀, hv_eq r_star hstar_0R₀]; simp only [volterraOp_def]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hGF_int.mono_set hu_left) (hGF_int.mono_set hu_right)]; ring
      have hsub_int : v₁ x.1 - v₂ x.1 = ∫ s in r_star..x.1,
          (volterraG n k α (volterraF n k α β v₂ s) -
            volterraG n k α (volterraF n k α β v₁ s)) := by
        rw [hv_sub_star hvol₁.1 hGF₁_int, hv_sub_star hvol₂.1 hGF₂_int, hv_eq_star,
          sub_sub_sub_cancel_left, ← intervalIntegral.integral_sub hint₂_starr hint₁_starr]
      simp only [iccMap, ContinuousMap.coe_mk]; rw [hsub_int]
      refine (integral_abs_le_const_Icc (C := L_G * L_F * D)
        hr.1 (hint₂_starr.sub hint₁_starr) fun s hs ↦ ?_).trans
        ((mul_le_mul_of_nonneg_left (by linarith [hr.2] : x.1 - r_star ≤ η)
          (by positivity : 0 ≤ L_G * L_F * D)).trans
          (by rw [show L_G * L_F * D * η = (L_G * L_F * η) * D by ring]
              exact mul_le_mul_of_nonneg_right
                (mul_le_half_of_le_inv_two_add_one hLGLF_nn hη_pos.le
                  ((min_le_right _ _).trans (min_le_right _ _))) hD_nn))
      have hs_sub : s ∈ Set.Icc r_star (r_star + η) := ⟨hs.1, hs.2.trans hr.2⟩
      have hs_0plus : s ∈ Set.Icc 0 (r_star + η) :=
        ⟨(hr₁.le.trans hr_star_mem_Icc.1).trans hs.1, hs_sub.2⟩
      have hs_r₁r₂ : s ∈ Set.Icc r₁ r₂ := ⟨hr_star_mem_Icc.1.trans hs.1, hs_sub.2.trans hr_plus_le⟩
      have hQ₁_s := hQ₁_mag s hs_r₁r₂; obtain ⟨hQ₂_s, hsign⟩ := hQ₂_good s hs_sub
      have hG := abs_oddRoot_sub_le hk1 hM₁_pos (by linarith : M₁ ≤ |Q₁ s|) hQ₂_s hsign
      have hF := volterraF_sub_abs_le n k hn α β hD_nn hv₁_Iccp hv₂_Iccp hdiff_0_plus hs_0plus
      have hsk_le : s ^ k ≤ r₂ ^ k := pow_le_pow_left₀ hs_0plus.1 hs_r₁r₂.2 k
      have hdiff_Q : |Q₁ s - Q₂ s| =
          (|α| / hessianRadialConst n k) * |volterraF n k α β v₁ s - volterraF n k α β v₂ s| := by
        dsimp only [Q₁, Q₂]
        rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hc_pos, mul_div_right_comm]
      rw [abs_sub_comm, volterraG_def, volterraG_def]
      change |oddRoot k (Q₁ s) - oddRoot k (Q₂ s)| ≤ L_G * L_F * D
      calc |oddRoot k (Q₁ s) - oddRoot k (Q₂ s)|
          ≤ (1 / (k : ℝ)) * M₁ ^ (1 / (k : ℝ) - 1) * |Q₁ s - Q₂ s| := hG
        _ = L_G * |volterraF n k α β v₁ s - volterraF n k α β v₂ s| := by
            rw [hdiff_Q]; dsimp only [L_G]; ring
        _ ≤ L_G * (C_lip * D * s ^ k) := mul_le_mul_of_nonneg_left hF (by positivity)
        _ ≤ L_G * (C_lip * D * r₂ ^ k) := by gcongr
        _ = L_G * L_F * D := by dsimp only [L_F]; ring
  have hr_plus_S : r_star + η ∈ S := by
    refine ⟨⟨hr_star_mem_Icc.1.trans
      (le_add_of_nonneg_right hη_pos.le), hr_plus_le⟩, fun t ht ↦ ?_⟩
    rcases le_total t r_star with hle | hge
    · exact hr_star_S.2 t ⟨ht.1, hle⟩
    · exact congrArg (fun g ↦ g ⟨t, ⟨hge, ht.2⟩⟩) hg_eq
  linarith [le_csSup hS_bdd hr_plus_S]

/-- Uniqueness on $[0, R_0)$ whenever $v_1'(r) \ne 0$ for all $r \in (0, R_0)$. -/
theorem IsRadialProfileODESolution.eq_of_deriv_ne_zero {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a R₀ : ℝ} (ha : 0 < a) (hα : α ≠ 0) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsRadialProfileODESolution n k α β a R₀ v₁)
    (hv₂ : IsRadialProfileODESolution n k α β a R₀ v₂)
    (hderiv_ne : ∀ r ∈ Set.Ioo 0 R₀, deriv v₁ r ≠ 0) :
    ∀ r ∈ Set.Ico 0 R₀, v₁ r = v₂ r := by
  obtain ⟨r₁, hr₁, hnear⟩ := hv₁.eq_of_near_zero hk hkn ha hα hv₂
  intro r hr; rcases le_total r r₁ with hle | hge
  · exact hnear r ⟨hr.1, hle⟩
  · exact hv₁.eq_on_Icc_of_deriv_ne_zero hk hkn ha.ne' hα hr₁.1 hge hr.2 hv₂ hnear
      (fun s hs ↦ hderiv_ne s ⟨hr₁.1.trans_le hs.1, hs.2.trans_lt hr.2⟩) r ⟨hge, le_rfl⟩

/-- Global uniqueness on $[0, \infty)$ whenever $v_1'(r) \ne 0$ for all $r > 0$. -/
theorem IsGlobalRadialProfileSolution.eq_of_deriv_ne_zero {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a : ℝ} (ha : 0 < a) (hα : α ≠ 0) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsGlobalRadialProfileSolution n k α β a v₁)
    (hv₂ : IsGlobalRadialProfileSolution n k α β a v₂)
    (hderiv_ne : ∀ r ∈ Set.Ioi 0, deriv v₁ r ≠ 0) :
    ∀ r ∈ Set.Ici 0, v₁ r = v₂ r := fun r hr ↦
  (hv₁.restrict (by linarith [show 0 ≤ r from hr] : 0 < r + 1)).eq_of_deriv_ne_zero
    hk hkn ha hα (hv₂.restrict (by linarith [show 0 ≤ r from hr] : 0 < r + 1))
    (fun s hs ↦ hderiv_ne s hs.1) r ⟨hr, by linarith⟩

end Papers.arxiv_2305_19364
end
