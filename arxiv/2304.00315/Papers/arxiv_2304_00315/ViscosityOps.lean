module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00315.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Viscosity Operators and Weak-to-Viscosity Equivalence

Core analytical engine for viscosity solutions of the fractional $p$-Laplacian $L_{\sigma,p}$
and its $p \to \infty$ limit $L_{\sigma,\infty}$ on bounded open domains $\Omega \subset
\mathbb{R}^N$, supporting H. Bueno and A. H. S. Medeiros, *On the limiting problems for two
eigenvalue systems and variations* (`arXiv:2304.00315`).

## Main results

- `signedPow_neg`, `signedPow_nonneg_iff`, `signedPow_of_pos`, `abs_signedPow`, `signedPow_mono`,
  `signedPow_strictMono`, `continuous_signedPow`, `signedPow_sub_mul_max_zero_nonneg`: algebraic,
  order, and monotonicity properties of $J_p(a) = |a|^{p-2} a$.
- `integrable_fracPLapKernel`, `continuous_fracPLapPointwise`,
  `fracPLapPairing_eq_integral_pointwise`: integrability, continuity, and integration by parts for
  the pointwise fractional $p$-Laplacian when $p > 1/(1 - \sigma)$.
- `weak_supersol_imp_visc_supersol`, `weak_subsol_imp_visc_subsol`: weak supersolutions and
  subsolutions in $W_0^{\sigma,p}(\Omega)$ are viscosity supersolutions and subsolutions.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ} {Ω : Set (Rn N)}

/-! ### Signed Power Map Properties -/

/-- Odd symmetry $J_p(-a) = -J_p(a)$. -/
theorem signedPow_neg {p : ℝ} (a : ℝ) : signedPow p (-a) = -signedPow p a := by
  rw [signedPow_def, signedPow_def]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha, abs_neg, mul_neg]

/-- Sign preservation $J_p(a) \ge 0 \iff a \ge 0$. -/
theorem signedPow_nonneg_iff {p : ℝ} (a : ℝ) : 0 ≤ signedPow p a ↔ 0 ≤ a := by
  rw [signedPow_def]
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    exact mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos (abs_pos.mpr ha) _)

/-- On positive arguments, $J_p(a) = a^{p-1}$. -/
theorem signedPow_of_pos {p a : ℝ} (ha : 0 < a) : signedPow p a = a ^ (p - 1) := by
  rw [signedPow_def, ite_eq_right_iff.mpr (fun h ↦ (ha.ne' h).elim), abs_of_pos ha]
  calc a ^ (p - 2) * a = a ^ (p - 2) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = a ^ (p - 2 + 1) := (Real.rpow_add ha _ _).symm
    _ = a ^ (p - 1) := by ring_nf

/-- For $p > 1$, $|J_p(a)| = |a|^{p-1}$. -/
theorem abs_signedPow {p : ℝ} (a : ℝ) (hp : 1 < p) : |signedPow p a| = |a| ^ (p - 1) := by
  by_cases ha : a = 0
  · simp [ha, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · rw [signedPow_def, ite_eq_right_iff.mpr (fun h ↦ (ha h).elim), abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr ha) _)]
    calc |a| ^ (p - 2) * |a| = |a| ^ (p - 2) * |a| ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = |a| ^ (p - 2 + 1) := (Real.rpow_add (abs_pos.mpr ha) _ _).symm
      _ = |a| ^ (p - 1) := by ring_nf

private theorem signedPow_eq_pos_sub_neg {p : ℝ} (hp : 1 < p) (a : ℝ) :
    signedPow p a = (max a 0) ^ (p - 1) - (max (-a) 0) ^ (p - 1) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [max_eq_right ha.le, max_eq_left (by linarith), Real.zero_rpow hp1, zero_sub]
    have h := signedPow_of_pos (p := p) (neg_pos.mpr ha)
    rw [signedPow_neg] at h; linarith
  · simp [Real.zero_rpow hp1]
  · rw [max_eq_left ha.le, max_eq_right (by linarith), Real.zero_rpow hp1, sub_zero]
    exact signedPow_of_pos ha

/-- Strict monotonicity of $J_p$ for $p > 1$. -/
theorem signedPow_strictMono {p : ℝ} (hp : 1 < p) : StrictMono (signedPow p) := by
  intro a b hab
  have hp1 : 0 < p - 1 := by linarith
  rcases le_or_gt 0 a with ha | ha
  · have hb : 0 < b := lt_of_le_of_lt ha hab
    rw [signedPow_of_pos hb]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [signedPow_zero]; exact Real.rpow_pos_of_pos hb _
    · rw [signedPow_of_pos ha']; exact Real.rpow_lt_rpow ha'.le hab hp1
  · rcases le_or_gt 0 b with hb | hb
    · have ha' : signedPow p a < 0 := by
        rw [← neg_pos, ← signedPow_neg, signedPow_of_pos (neg_pos.mpr ha)]
        exact Real.rpow_pos_of_pos (neg_pos.mpr ha) _
      exact lt_of_lt_of_le ha' ((signedPow_nonneg_iff b).mpr hb)
    · have hlt : signedPow p (-b) < signedPow p (-a) := by
        rw [signedPow_of_pos (neg_pos.mpr hb), signedPow_of_pos (neg_pos.mpr ha)]
        exact Real.rpow_lt_rpow (neg_pos.mpr hb).le (neg_lt_neg hab) hp1
      rw [signedPow_neg, signedPow_neg] at hlt; linarith

/-- Monotonicity of $J_p$ for $p > 1$. -/
theorem signedPow_mono {p : ℝ} (hp : 1 < p) : Monotone (signedPow p) :=
  (signedPow_strictMono hp).monotone

/-- Continuity of $J_p$ for $p > 1$. -/
theorem continuous_signedPow {p : ℝ} (hp : 1 < p) : Continuous (signedPow p) := by
  have hfun : signedPow p = fun a ↦ (max a 0) ^ (p - 1) - (max (-a) 0) ^ (p - 1) :=
    funext (signedPow_eq_pos_sub_neg hp)
  rw [hfun]
  exact ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)).sub
    ((continuous_neg.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith))

/-- Monotonicity inequality $(J_p(a - b) - J_p(c - d)) ((a - c)_+ - (b - d)_+) \ge 0$ for
$p > 1$. -/
theorem signedPow_sub_mul_max_zero_nonneg {p : ℝ} (hp : 1 < p) (a b c d : ℝ) :
    0 ≤ (signedPow p (a - b) - signedPow p (c - d)) * (max (a - c) 0 - max (b - d) 0) := by
  rcases le_total (a - c) (b - d) with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (signedPow_mono hp (by linarith))) (sub_nonpos.mpr (max_le_max_right 0 h))
  · exact mul_nonneg
      (sub_nonneg.mpr (signedPow_mono hp (by linarith))) (sub_nonneg.mpr (max_le_max_right 0 h))

/-! ### Pointwise Fractional $p$-Laplacian Integrability, Continuity, and Integration by Parts -/

private theorem one_lt_of_inv_one_sub_lt {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 / (1 - σ) < p) : 1 < p :=
  ((one_lt_div (sub_pos.mpr hσ1)).mpr (by linarith)).trans hp

private theorem one_lt_one_sub_mul {σ p : ℝ} (hσ1 : σ < 1) (hp : 1 / (1 - σ) < p) :
    1 < (1 - σ) * p := by
  have := (div_lt_iff₀ (sub_pos.mpr hσ1)).mp hp; linarith

private theorem exists_unit_vec [NeZero N] : ∃ e : Rn N, ‖e‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ 1, by simp⟩

private theorem nonneg_of_lip [NeZero N] {φ : Rn N → ℝ} {L : ℝ}
    (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) : 0 ≤ L := by
  obtain ⟨e, he⟩ := exists_unit_vec (N := N)
  have h := hφL e 0; rw [sub_zero, he, mul_one] at h; exact (abs_nonneg _).trans h

private theorem nonneg_of_bound {φ : Rn N → ℝ} {M : ℝ} (hφM : ∀ x, |φ x| ≤ M) : 0 ≤ M :=
  (abs_nonneg (φ 0)).trans (hφM 0)

private noncomputable def kernelDom (N : ℕ) (σ p L M : ℝ) (h : Rn N) : ℝ :=
  L ^ (p - 1) * (ball (0 : Rn N) 2).indicator (fun z ↦ ‖z‖ ^ (p - 1 - (N : ℝ) - σ * p)) h +
    (2 * M) ^ (p - 1) * (closedBall (0 : Rn N) 1)ᶜ.indicator
      (fun z ↦ ‖z‖ ^ (-((N : ℝ) + σ * p))) h

private theorem integrable_kernelDom [NeZero N] {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 / (1 - σ) < p) (L M : ℝ) : Integrable (kernelDom N σ p L M) volume := by
  have hfin : (Module.finrank ℝ (Rn N) : ℝ) = (N : ℝ) := by
    exact_mod_cast finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)
  have h1 := one_lt_one_sub_mul hσ1 hp
  have hp1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hp
  have hi1 : IntegrableOn (fun z : Rn N ↦ ‖z‖ ^ (p - 1 - (N : ℝ) - σ * p))
      (ball (0 : Rn N) 2) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [hfin]; linarith)
  have hi2 : IntegrableOn (fun z : Rn N ↦ ‖z‖ ^ (-((N : ℝ) + σ * p)))
      (closedBall (0 : Rn N) 1)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) one_pos).mpr
      (by rw [hfin]; nlinarith)
  exact ((hi1.integrable_indicator measurableSet_ball).const_mul _).add
    ((hi2.integrable_indicator measurableSet_closedBall.compl).const_mul _)

private theorem norm_shiftedKernel_le [NeZero N] {σ p L M : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 / (1 - σ) < p) {φ : Rn N → ℝ}
    (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hφM : ∀ x, |φ x| ≤ M) (x h : Rn N) :
    ‖signedPow p (φ x - φ (x - h)) / ‖h‖ ^ ((N : ℝ) + σ * p)‖ ≤ kernelDom N σ p L M h := by
  have hp1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hp
  have hL := nonneg_of_lip hφL
  have hM := nonneg_of_bound hφM
  have ht1 : 0 ≤ L ^ (p - 1) * (ball (0 : Rn N) 2).indicator
      (fun z ↦ ‖z‖ ^ (p - 1 - (N : ℝ) - σ * p)) h :=
    mul_nonneg (Real.rpow_nonneg hL _)
      (Set.indicator_nonneg (fun z _ ↦ Real.rpow_nonneg (norm_nonneg z) _) h)
  have ht2 : 0 ≤ (2 * M) ^ (p - 1) * (closedBall (0 : Rn N) 1)ᶜ.indicator
      (fun z ↦ ‖z‖ ^ (-((N : ℝ) + σ * p))) h :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Set.indicator_nonneg (fun z _ ↦ Real.rpow_nonneg (norm_nonneg z) _) h)
  by_cases hh0 : h = 0
  · subst hh0; simp only [sub_zero, sub_self, signedPow_zero, zero_div, norm_zero]
    exact add_nonneg ht1 ht2
  · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    rw [Real.norm_eq_abs, abs_div, abs_signedPow _ hp1,
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    rcases le_or_gt ‖h‖ 1 with hhle | hhgt
    · have hmem : h ∈ ball (0 : Rn N) 2 := by rw [mem_ball_zero_iff]; linarith
      have hlip : |φ x - φ (x - h)| ≤ L * ‖h‖ := by simpa [sub_sub_cancel] using hφL x (x - h)
      refine (le_trans ?_ (le_add_of_nonneg_right ht2))
      rw [Set.indicator_of_mem hmem]
      calc |φ x - φ (x - h)| ^ (p - 1) / ‖h‖ ^ ((N : ℝ) + σ * p)
          ≤ (L * ‖h‖) ^ (p - 1) / ‖h‖ ^ ((N : ℝ) + σ * p) :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hlip (by linarith))
              (Real.rpow_nonneg hpos.le _)
        _ = L ^ (p - 1) * ‖h‖ ^ (p - 1 - (N : ℝ) - σ * p) := by
            rw [Real.mul_rpow hL hpos.le, mul_div_assoc, ← Real.rpow_sub hpos]; ring_nf
    · have hmem : h ∈ (closedBall (0 : Rn N) 1)ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith
      have hdiff : |φ x - φ (x - h)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hφM x, hφM (x - h)])
      refine (le_trans ?_ (le_add_of_nonneg_left ht1))
      rw [Set.indicator_of_mem hmem]
      calc |φ x - φ (x - h)| ^ (p - 1) / ‖h‖ ^ ((N : ℝ) + σ * p)
          ≤ (2 * M) ^ (p - 1) / ‖h‖ ^ ((N : ℝ) + σ * p) :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hdiff (by linarith))
              (Real.rpow_nonneg hpos.le _)
        _ = (2 * M) ^ (p - 1) * ‖h‖ ^ (-((N : ℝ) + σ * p)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]

private theorem measurable_shiftedKernel {σ p : ℝ} (hp1 : 1 < p) {φ : Rn N → ℝ}
    (hφc : Continuous φ) (x : Rn N) :
    Measurable (fun h : Rn N ↦ signedPow p (φ x - φ (x - h)) / ‖h‖ ^ ((N : ℝ) + σ * p)) :=
  ((continuous_signedPow hp1).comp
    (continuous_const.sub (hφc.comp (continuous_const.sub continuous_id)))).measurable.div
    (continuous_norm.measurable.pow_const _)

/-- Integrability of the pointwise fractional $p$-Laplacian kernel for bounded Lipschitz continuous
functions when $p > 1/(1 - \sigma)$. -/
theorem integrable_fracPLapKernel [NeZero N] {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 / (1 - σ) < p) {φ : Rn N → ℝ} {L M : ℝ} (hφc : Continuous φ)
    (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hφM : ∀ x, |φ x| ≤ M) (x : Rn N) :
    Integrable (fun y ↦ signedPow p (φ x - φ y) / ‖x - y‖ ^ ((N : ℝ) + σ * p)) volume := by
  have hp1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hp
  have hint_shift : Integrable
      (fun h : Rn N ↦ signedPow p (φ x - φ (x - h)) / ‖h‖ ^ ((N : ℝ) + σ * p)) volume :=
    (integrable_kernelDom hσ0 hσ1 hp L M).mono'
      (measurable_shiftedKernel hp1 hφc x).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_shiftedKernel_le hσ0 hσ1 hp hφL hφM x))
  simpa [sub_sub_cancel] using hint_shift.comp_sub_left x

/-- Continuity of the pointwise fractional $p$-Laplacian for bounded Lipschitz continuous
functions when $p > 1/(1 - \sigma)$. -/
theorem continuous_fracPLapPointwise [NeZero N] {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 / (1 - σ) < p) {φ : Rn N → ℝ} {L M : ℝ} (hφc : Continuous φ)
    (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hφM : ∀ x, |φ x| ≤ M) :
    Continuous (fracPLapPointwise σ p φ) := by
  have hp1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hp
  have heq : fracPLapPointwise σ p φ = fun x ↦
      2 * ∫ h : Rn N, signedPow p (φ x - φ (x - h)) / ‖h‖ ^ ((N : ℝ) + σ * p) := by
    ext x; rw [fracPLapPointwise_def]; congr 1
    simpa [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
      (fun h : Rn N ↦ signedPow p (φ x - φ (x - h)) / ‖h‖ ^ ((N : ℝ) + σ * p)) volume x
  rw [heq]
  refine continuous_const.mul (MeasureTheory.continuous_of_dominated
    (bound := kernelDom N σ p L M)
    (fun x ↦ (measurable_shiftedKernel hp1 hφc x).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall (norm_shiftedKernel_le hσ0 hσ1 hp hφL hφM x))
    (integrable_kernelDom hσ0 hσ1 hp L M) ?_)
  have hne : ∀ᵐ h : Rn N ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with h _
  exact ((continuous_signedPow hp1).comp
    (hφc.sub (hφc.comp (continuous_id.sub continuous_const)))).div_const _

private theorem hasCompactSupport_of_memC0 (hΩb : Bornology.IsBounded Ω) {ψ : Rn N → ℝ}
    (hψ : MemC0 Ω ψ) : HasCompactSupport ψ := by
  rw [memC0_iff] at hψ
  exact HasCompactSupport.of_support_subset_isCompact hΩb.isCompact_closure fun x hx ↦ by
    by_contra hnot; exact hx (hψ.2 x (fun hxΩ ↦ hnot (subset_closure hxΩ)))

private theorem integrable_prod_kernel_mul_left [NeZero N] (hΩb : Bornology.IsBounded Ω)
    {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hp : 1 / (1 - σ) < p)
    {φ ψ : Rn N → ℝ} {L M : ℝ} (hφc : Continuous φ)
    (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hφM : ∀ x, |φ x| ≤ M)
    (hψ : MemC0 Ω ψ) :
    Integrable
      (fun z : Rn N × Rn N ↦
        signedPow p (φ z.1 - φ z.2) * ψ z.1 / ‖z.1 - z.2‖ ^ ((N : ℝ) + σ * p))
      (volume.prod volume) := by
  have hp1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hp
  have hψc : Continuous ψ := ((memC0_iff Ω ψ).mp hψ).1
  have hmeas : AEStronglyMeasurable
      (fun z : Rn N × Rn N ↦
        signedPow p (φ z.1 - φ z.2) * ψ z.1 / ‖z.1 - z.2‖ ^ ((N : ℝ) + σ * p))
      (volume.prod volume) :=
    ((((continuous_signedPow hp1).comp
      ((hφc.comp continuous_fst).sub (hφc.comp continuous_snd))).mul
      (hψc.comp continuous_fst)).measurable.div
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)).aestronglyMeasurable
  rw [MeasureTheory.integrable_prod_iff hmeas]
  refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · convert (integrable_fracPLapKernel hσ0 hσ1 hp hφc hφL hφM x).mul_const (ψ x) using 1
    ext y; ring
  · have hψ_int : Integrable ψ volume :=
      hψc.integrable_of_hasCompactSupport (hasCompactSupport_of_memC0 hΩb hψ)
    refine (hψ_int.norm.const_mul (∫ h, kernelDom N σ p L M h)).mono'
      hmeas.norm.integral_prod_right' (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hshift : ∫ y : Rn N, ‖signedPow p (φ x - φ y) * ψ x /
          ‖x - y‖ ^ ((N : ℝ) + σ * p)‖ =
        (∫ h : Rn N, ‖signedPow p (φ x - φ (x - h)) / ‖h‖ ^ ((N : ℝ) + σ * p)‖) * |ψ x| := by
      have hs : ∫ y : Rn N, ‖signedPow p (φ x - φ y) * ψ x / ‖x - y‖ ^ ((N : ℝ) + σ * p)‖ =
          (∫ y : Rn N, ‖signedPow p (φ x - φ y) / ‖x - y‖ ^ ((N : ℝ) + σ * p)‖) * |ψ x| := by
        rw [← integral_mul_const]; congr 1; ext y
        simp only [Real.norm_eq_abs, abs_div, abs_mul]; ring
      rw [hs]; congr 1
      simpa [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
        (fun h : Rn N ↦ ‖signedPow p (φ x - φ (x - h)) / ‖h‖ ^ ((N : ℝ) + σ * p)‖) volume x
    rw [hshift]
    refine mul_le_mul_of_nonneg_right
      (integral_mono ?_ (integrable_kernelDom hσ0 hσ1 hp L M)
        (norm_shiftedKernel_le hσ0 hσ1 hp hφL hφM x)) (abs_nonneg _)
    exact ((integrable_kernelDom hσ0 hσ1 hp L M).mono'
      (measurable_shiftedKernel hp1 hφc x).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_shiftedKernel_le hσ0 hσ1 hp hφL hφM x))).norm

/-- Integration by parts: for bounded Lipschitz continuous $\varphi$ and $\psi \in
W_0^{\sigma,p}(\Omega)$ with $p > 1/(1 - \sigma)$, the weak pairing equals the $L^2$ pairing with
the pointwise operator $\mathcal{L}_{\sigma,p} \varphi$. -/
theorem fracPLapPairing_eq_integral_pointwise [NeZero N] (hΩb : Bornology.IsBounded Ω)
    {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hp : 1 / (1 - σ) < p)
    {φ ψ : Rn N → ℝ} {L M : ℝ} (hφc : Continuous φ)
    (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hφM : ∀ x, |φ x| ≤ M)
    (hψ : MemW0sp Ω σ p ψ) :
    fracPLapPairing σ p φ ψ = ∫ x : Rn N, fracPLapPointwise σ p φ x * ψ x := by
  let H : Rn N × Rn N → ℝ := fun z ↦
    signedPow p (φ z.1 - φ z.2) * ψ z.1 / ‖z.1 - z.2‖ ^ ((N : ℝ) + σ * p)
  have hH : Integrable H (volume.prod volume) :=
    integrable_prod_kernel_mul_left hΩb hσ0 hσ1 hp hφc hφL hφM ((memW0sp_iff Ω σ p ψ).mp hψ).1
  have hsplit : fracPLapPairing σ p φ ψ =
      ∫ z, (H z + (H ∘ Prod.swap) z) ∂(volume.prod volume) := by
    rw [fracPLapPairing_def]; congr 1; ext ⟨x, y⟩
    simp only [H, Function.comp_apply, Prod.swap_prod_mk, norm_sub_rev y x]
    have hneg : signedPow p (φ y - φ x) = -signedPow p (φ x - φ y) := by
      rw [← signedPow_neg]; ring_nf
    rw [hneg]; ring
  rw [hsplit, integral_add hH hH.swap,
    show ∫ z, (H ∘ Prod.swap) z ∂(volume.prod volume) = ∫ z, H z ∂(volume.prod volume) from
      MeasureTheory.integral_prod_swap H,
    ← two_mul, MeasureTheory.integral_prod _ hH, ← integral_const_mul]
  congr 1; ext x; rw [fracPLapPointwise_def]
  have hmul : ∫ y : Rn N, H (x, y) =
      (∫ y : Rn N, signedPow p (φ x - φ y) / ‖x - y‖ ^ ((N : ℝ) + σ * p)) * ψ x := by
    rw [← integral_mul_const]; congr 1; ext y; simp only [H]; ring
  rw [hmul]; ring

/-! ### Weak-to-Viscosity Core -/

/-- Every $C_0^1(\mathbb{R}^N)$ function is globally Lipschitz and bounded. -/
theorem isC01_exists_lip_bound {φ : Rn N → ℝ} (hφ : IsC01 φ) :
    ∃ L M : ℝ, (∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) ∧ (∀ x, |φ x| ≤ M) := by
  rw [isC01_iff] at hφ
  obtain ⟨M, hM⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  obtain ⟨L, hL⟩ := (hφ.2.fderiv ℝ).exists_bound_of_continuous (hφ.1.continuous_fderiv one_ne_zero)
  let K : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  have hlip : LipschitzWith K φ :=
    lipschitzWith_of_nnNorm_fderiv_le (hφ.1.differentiable one_ne_zero) fun x ↦
      (hL x).trans (le_max_left _ _)
  exact ⟨(K : ℝ), M,
    fun x y ↦ by simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul x y,
    fun x ↦ by simpa [Real.norm_eq_abs] using hM x⟩

private theorem barrier_lip (z₀ x y : Rn N) :
    |‖x - z₀‖ ^ 2 / (1 + ‖x - z₀‖ ^ 2) - ‖y - z₀‖ ^ 2 / (1 + ‖y - z₀‖ ^ 2)| ≤ ‖x - y‖ := by
  set a := ‖x - z₀‖; set b := ‖y - z₀‖
  have hd : 0 < (1 + a ^ 2) * (1 + b ^ 2) := by positivity
  rw [show a ^ 2 / (1 + a ^ 2) - b ^ 2 / (1 + b ^ 2) =
    (a - b) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2)) by field_simp; ring,
    abs_div, abs_mul, abs_of_pos hd, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_div_assoc]
  have h1 : a + b ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
    nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2), mul_nonneg (sq_nonneg a) (sq_nonneg b)]
  have h2 : |a - b| ≤ ‖x - y‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - z₀) (y - z₀)
  exact (mul_le_mul h2 ((div_le_one hd).mpr h1) (by positivity) (norm_nonneg _)).trans_eq
    (mul_one _)

private theorem lintegral_prod_indicator_shift_lt_top {A : Set (Rn N)} (hA : MeasurableSet A)
    (hAfin : volume A < ⊤) {g : Rn N → ℝ≥0∞} (hg : Measurable g)
    (hgfin : ∫⁻ h, g h ∂volume < ⊤) :
    ∫⁻ z : Rn N × Rn N, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 * g (z.1 - z.2)
      ∂(volume.prod volume) < ⊤ := by
  have hm : Measurable (fun z : Rn N × Rn N ↦
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 * g (z.1 - z.2)) :=
    ((measurable_const.indicator hA).comp measurable_fst).mul
      (hg.comp (measurable_fst.sub measurable_snd))
  rw [lintegral_prod _ hm.aemeasurable]
  have hrow : ∀ x : Rn N,
      ∫⁻ y : Rn N, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g (x - y) ∂volume =
        A.indicator (fun _ ↦ ∫⁻ h, g h ∂volume) x := fun x ↦ by
    rw [lintegral_const_mul' _ _ (by by_cases hx : x ∈ A <;> simp [hx]),
      lintegral_sub_left_eq_self g x]
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [hrow]
  rw [lintegral_indicator hA, setLIntegral_const]
  exact ENNReal.mul_lt_top hgfin hAfin

private theorem gagliardo_ne_top_of_compact_lip_add [NeZero N] {σ p : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hp : 1 / (1 - σ) < p) {z₀ : Rn N} {r L' M : ℝ} (hr : 0 < r)
    {u ψ : Rn N → ℝ} (hu : gagliardo σ p u ≠ ⊤)
    (hψsupp : ∀ x, x ∉ ball z₀ r → ψ x = 0) (hψM : ∀ x, |ψ x| ≤ M)
    (hψlip : ∀ x y, |ψ x - ψ y| ≤ L' * ‖x - y‖ + |u x - u y|) :
    gagliardo σ p ψ ≠ ⊤ := by
  have hp0 : 0 < p := by linarith [one_lt_of_inv_one_sub_lt hσ0 hσ1 hp]
  have hL' : 0 ≤ max L' 0 := le_max_right _ _
  have hM : 0 ≤ M := nonneg_of_bound hψM
  have hfin : (Module.finrank ℝ (Rn N) : ℝ) = (N : ℝ) := by
    exact_mod_cast finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)
  have hu_lt : ∫⁻ z : Rn N × Rn N,
      ‖MeasureTheory.gagliardoDiffQuotient N σ p u z‖ₑ ^ p ∂(volume.prod volume) < ⊤ := by
    rw [gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply, Measure.restrict_univ,
      eLpNorm'] at hu
    by_contra htop; rw [not_lt, top_le_iff] at htop
    exact hu (by rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)])
  let B := ball z₀ r; let B2 := ball z₀ (2 * r)
  let g1 : Rn N → ℝ≥0∞ := (ball (0 : Rn N) (4 * r)).indicator
    (fun h ↦ ENNReal.ofReal (‖h‖ ^ (p - (N : ℝ) - σ * p)))
  let g2 : Rn N → ℝ≥0∞ := (closedBall (0 : Rn N) (r / 2))ᶜ.indicator
    (fun h ↦ ENNReal.ofReal (‖h‖ ^ (-((N : ℝ) + σ * p))))
  have hg1_m : Measurable g1 :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).indicator
      measurableSet_ball
  have hg2_m : Measurable g2 :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).indicator
      measurableSet_closedBall.compl
  have hg1_fin : ∫⁻ h, g1 h ∂volume < ⊤ := by
    rw [lintegral_indicator measurableSet_ball]
    have hi : IntegrableOn (fun h : Rn N ↦ ‖h‖ ^ (p - (N : ℝ) - σ * p))
        (ball (0 : Rn N) (4 * r)) volume :=
      TauCeti.integrableOn_norm_rpow_ball (by rw [hfin]; linarith [one_lt_one_sub_mul hσ1 hp])
    exact lt_of_le_of_lt (lintegral_mono fun h ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg h) _)]) hi.2
  have hg2_fin : ∫⁻ h, g2 h ∂volume < ⊤ := by
    rw [lintegral_indicator measurableSet_closedBall.compl]
    have hi : IntegrableOn (fun h : Rn N ↦ ‖h‖ ^ (-((N : ℝ) + σ * p)))
        (closedBall (0 : Rn N) (r / 2))ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) (by positivity)).mpr
        (by rw [hfin]; nlinarith)
    exact lt_of_le_of_lt (lintegral_mono fun h ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg h) _)]) hi.2
  have hpt : ∀ z : Rn N × Rn N,
      ‖MeasureTheory.gagliardoDiffQuotient N σ p ψ z‖ₑ ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * (max L' 0) ^ p) *
            (B2.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 * g1 (z.1 - z.2)) +
          ENNReal.ofReal ((2 : ℝ) ^ p) *
            ‖MeasureTheory.gagliardoDiffQuotient N σ p u z‖ₑ ^ p +
          ENNReal.ofReal (M ^ p) * (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 * g2 (z.1 - z.2)) +
          ENNReal.ofReal (M ^ p) * (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.2 * g2 (z.2 - z.1)) := by
    intro ⟨x, y⟩
    by_cases hxy : x = y
    · subst hxy
      simp [MeasureTheory.gagliardoDiffQuotient_apply, ENNReal.zero_rpow_of_pos hp0]
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hq_eq : ∀ w : Rn N → ℝ, ‖MeasureTheory.gagliardoDiffQuotient N σ p w (x, y)‖ₑ ^ p =
          ENNReal.ofReal (|w x - w y| ^ p / ‖x - y‖ ^ ((N : ℝ) + σ * p)) := fun w ↦ by
        simp only [MeasureTheory.gagliardoDiffQuotient_apply, Real.eNorm_eq_ofReal_abs]
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hpos _),
          Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hpos.le _),
          ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ hp0.ne']
      rw [hq_eq ψ]
      have hsep : ∀ a b : Rn N, a ∈ B → b ∉ B2 → a - b ∈ (closedBall (0 : Rn N) (r / 2))ᶜ := by
        intro a b ha hb
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        have ha1 : ‖a - z₀‖ < r := by simpa [B, dist_eq_norm] using mem_ball.mp ha
        have hb1 : 2 * r ≤ ‖b - z₀‖ := by
          simpa [B2, dist_eq_norm] using not_lt.mp (mt mem_ball.mpr hb)
        have htri : ‖b - z₀‖ ≤ ‖a - b‖ + ‖a - z₀‖ := by
          simpa [norm_sub_rev b a, sub_add_sub_cancel] using norm_add_le (b - a) (a - z₀)
        linarith
      by_cases hxB2 : x ∈ B2
      · by_cases hyB2 : y ∈ B2
        · have hxy4 : x - y ∈ ball (0 : Rn N) (4 * r) := by
            rw [mem_ball_zero_iff]
            have hx1 : ‖x - z₀‖ < 2 * r := by simpa [B2, dist_eq_norm] using mem_ball.mp hxB2
            have hy1 : ‖y - z₀‖ < 2 * r := by simpa [B2, dist_eq_norm] using mem_ball.mp hyB2
            have htri : ‖x - y‖ ≤ ‖x - z₀‖ + ‖y - z₀‖ := by
              simpa [sub_sub_sub_cancel_right] using norm_sub_le (x - z₀) (y - z₀)
            linarith
          set a := max L' 0 * ‖x - y‖; set b := |u x - u y|
          have h1 : |ψ x - ψ y| ≤ a + b := by
            dsimp [a, b]
            linarith [hψlip x y, mul_le_mul_of_nonneg_right (le_max_left L' 0) hpos.le]
          have h2 : |ψ x - ψ y| ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
            have hm1 : |ψ x - ψ y| ^ p ≤ (2 : ℝ) ^ p * (max a b) ^ p := by
              rw [← Real.mul_rpow zero_le_two (le_max_of_le_right (abs_nonneg _))]
              exact Real.rpow_le_rpow (abs_nonneg _)
                (h1.trans (by linarith [le_max_left a b, le_max_right a b])) hp0.le
            refine hm1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _))
            rcases le_total a b with hm | hm
            · rw [max_eq_right hm]; linarith [Real.rpow_nonneg (mul_nonneg hL' hpos.le) p]
            · rw [max_eq_left hm]; linarith [Real.rpow_nonneg (abs_nonneg (u x - u y)) p]
          have h3 : |ψ x - ψ y| ^ p / ‖x - y‖ ^ ((N : ℝ) + σ * p) ≤
              ((2 : ℝ) ^ p * (max L' 0) ^ p) * ‖x - y‖ ^ (p - (N : ℝ) - σ * p) +
                (2 : ℝ) ^ p * (|u x - u y| ^ p / ‖x - y‖ ^ ((N : ℝ) + σ * p)) := by
            have hpow : a ^ p / ‖x - y‖ ^ ((N : ℝ) + σ * p) =
                (max L' 0) ^ p * ‖x - y‖ ^ (p - (N : ℝ) - σ * p) := by
              rw [Real.mul_rpow hL' hpos.le, mul_div_assoc, ← Real.rpow_sub hpos]; ring_nf
            exact (div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hpos.le _)).trans_eq
              (by rw [mul_add, add_div, mul_div_assoc, mul_div_assoc, hpow]; ring)
          refine (ENNReal.ofReal_le_ofReal h3).trans ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (p := (2 : ℝ) ^ p * (max L' 0) ^ p) (by positivity),
            ENNReal.ofReal_mul (p := (2 : ℝ) ^ p) (q := |u x - u y| ^ p / _) (by positivity),
            ← hq_eq u]
          simp only [Set.indicator_of_mem hxB2, one_mul, g1, Set.indicator_of_mem hxy4]
          exact le_add_of_le_left (le_add_of_le_left le_rfl)
        · have hyB : y ∉ B := fun h ↦ hyB2 (ball_subset_ball (by linarith) h)
          by_cases hxB : x ∈ B
          · have hbound : |ψ x - ψ y| ^ p / ‖x - y‖ ^ ((N : ℝ) + σ * p) ≤
                M ^ p * ‖x - y‖ ^ (-((N : ℝ) + σ * p)) := by
              rw [hψsupp y hyB, sub_zero, div_eq_mul_inv, ← Real.rpow_neg hpos.le]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (abs_nonneg _) (hψM x) hp0.le) (Real.rpow_nonneg hpos.le _)
            refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
            rw [ENNReal.ofReal_mul (by positivity)]
            simp only [Set.indicator_of_mem hxB, one_mul, g2,
              Set.indicator_of_mem (hsep x y hxB hyB2)]
            exact le_add_of_le_left (le_add_of_nonneg_left zero_le)
          · rw [hψsupp x hxB, hψsupp y hyB, sub_self, abs_zero, Real.zero_rpow hp0.ne',
              zero_div, ENNReal.ofReal_zero]; exact zero_le
      · have hxB : x ∉ B := fun h ↦ hxB2 (ball_subset_ball (by linarith) h)
        by_cases hyB : y ∈ B
        · have hbound : |ψ x - ψ y| ^ p / ‖x - y‖ ^ ((N : ℝ) + σ * p) ≤
              M ^ p * ‖y - x‖ ^ (-((N : ℝ) + σ * p)) := by
            rw [hψsupp x hxB, zero_sub, abs_neg, norm_sub_rev x y, div_eq_mul_inv,
              ← Real.rpow_neg (norm_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _) (hψM y) hp0.le) (Real.rpow_nonneg (norm_nonneg _) _)
          refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
          rw [ENNReal.ofReal_mul (by positivity)]
          simp only [Set.indicator_of_mem hyB, one_mul, g2,
            Set.indicator_of_mem (hsep y x hyB hxB2)]
          exact le_add_of_nonneg_left zero_le
        · rw [hψsupp x hxB, hψsupp y hyB, sub_self, abs_zero, Real.zero_rpow hp0.ne',
            zero_div, ENNReal.ofReal_zero]; exact zero_le
  have ht1 := lintegral_prod_indicator_shift_lt_top (A := B2) measurableSet_ball
    measure_ball_lt_top hg1_m hg1_fin
  have ht3 := lintegral_prod_indicator_shift_lt_top (A := B) measurableSet_ball
    measure_ball_lt_top hg2_m hg2_fin
  have ht4 : ∫⁻ z : Rn N × Rn N, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.2 * g2 (z.2 - z.1)
      ∂(volume.prod volume) < ⊤ := by
    have hm4 : Measurable (fun z : Rn N × Rn N ↦
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.2 * g2 (z.2 - z.1)) :=
      ((measurable_const.indicator measurableSet_ball).comp measurable_snd).mul
        (hg2_m.comp (measurable_snd.sub measurable_fst))
    rw [lintegral_prod_symm _ hm4.aemeasurable]
    have hrow4 : ∀ y : Rn N,
        ∫⁻ x : Rn N, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * g2 (y - x) ∂volume =
          B.indicator (fun _ ↦ ∫⁻ h, g2 h ∂volume) y := fun y ↦ by
      rw [lintegral_const_mul' _ _ (by by_cases hy : y ∈ B <;> simp [hy]),
        lintegral_sub_left_eq_self g2 y]
      by_cases hy : y ∈ B <;> simp [hy]
    simp_rw [hrow4]
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
    exact ENNReal.mul_lt_top hg2_fin measure_ball_lt_top
  have hlt_tot : ∫⁻ z : Rn N × Rn N,
      ‖MeasureTheory.gagliardoDiffQuotient N σ p ψ z‖ₑ ^ p ∂(volume.prod volume) < ⊤ := by
    have hm1 : Measurable (fun z : Rn N × Rn N ↦
        ENNReal.ofReal ((2 : ℝ) ^ p * (max L' 0) ^ p) *
          (B2.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 * g1 (z.1 - z.2))) :=
      measurable_const.mul (((measurable_const.indicator measurableSet_ball).comp
        measurable_fst).mul (hg1_m.comp (measurable_fst.sub measurable_snd)))
    have hm3 : Measurable (fun z : Rn N × Rn N ↦
        ENNReal.ofReal (M ^ p) * (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 * g2 (z.1 - z.2))) :=
      measurable_const.mul (((measurable_const.indicator measurableSet_ball).comp
        measurable_fst).mul (hg2_m.comp (measurable_fst.sub measurable_snd)))
    have hm4' : Measurable (fun z : Rn N × Rn N ↦
        ENNReal.ofReal (M ^ p) * (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.2 * g2 (z.2 - z.1))) :=
      measurable_const.mul (((measurable_const.indicator measurableSet_ball).comp
        measurable_snd).mul (hg2_m.comp (measurable_snd.sub measurable_fst)))
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_add_right _ hm4', lintegral_add_right _ hm3, lintegral_add_left hm1]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht1
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_lt
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht3
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht4
  rw [gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply, Measure.restrict_univ, eLpNorm']
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hlt_tot.ne

private theorem integrable_pairing_of_memW0sp {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 / (1 - σ) < p) {u ψ : Rn N → ℝ} (hu : MemW0sp Ω σ p u) (hψ : MemW0sp Ω σ p ψ) :
    Integrable
      (fun z : Rn N × Rn N ↦
        signedPow p (u z.1 - u z.2) * (ψ z.1 - ψ z.2) / ‖z.1 - z.2‖ ^ ((N : ℝ) + σ * p))
      (volume.prod volume) := by
  have hp1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hp
  have hp0 : 0 < p := by linarith
  have huc : Continuous u := ((memC0_iff Ω u).mp ((memW0sp_iff Ω σ p u).mp hu).1).1
  have hψc : Continuous ψ := ((memC0_iff Ω ψ).mp ((memW0sp_iff Ω σ p ψ).mp hψ).1).1
  have hmeas : AEStronglyMeasurable
      (fun z : Rn N × Rn N ↦
        signedPow p (u z.1 - u z.2) * (ψ z.1 - ψ z.2) / ‖z.1 - z.2‖ ^ ((N : ℝ) + σ * p))
      (volume.prod volume) :=
    ((((continuous_signedPow hp1).comp
      ((huc.comp continuous_fst).sub (huc.comp continuous_snd))).mul
      ((hψc.comp continuous_fst).sub (hψc.comp continuous_snd))).measurable.div
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)).aestronglyMeasurable
  have hint_g : ∀ w : Rn N → ℝ, MemW0sp Ω σ p w →
      Integrable (fun z : Rn N × Rn N ↦
        |MeasureTheory.gagliardoDiffQuotient N σ p w z| ^ p) (volume.prod volume) := by
    intro w hw
    have hwc : Continuous w := ((memC0_iff Ω w).mp ((memW0sp_iff Ω σ p w).mp hw).1).1
    have hne := ((memW0sp_iff Ω σ p w).mp hw).2
    rw [gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply, Measure.restrict_univ,
      eLpNorm'] at hne
    have hlt : ∫⁻ z : Rn N × Rn N,
        ‖MeasureTheory.gagliardoDiffQuotient N σ p w z‖ₑ ^ p ∂(volume.prod volume) < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      exact hne (by rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)])
    have hq : Measurable (MeasureTheory.gagliardoDiffQuotient N σ p w) := by
      rw [MeasureTheory.gagliardoDiffQuotient_def]
      exact ((hwc.comp continuous_fst).sub (hwc.comp continuous_snd)).measurable.div
        ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)
    refine ⟨((continuous_abs.measurable.comp hq).pow_const p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    exact lt_of_le_of_lt (lintegral_mono fun z ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
        Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]) hlt
  refine ((hint_g u hu).add (hint_g ψ hψ)).mono' hmeas (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
  by_cases hxy : x = y
  · subst hxy; simp [MeasureTheory.gagliardoDiffQuotient_apply, Real.zero_rpow hp0.ne']
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set a := |MeasureTheory.gagliardoDiffQuotient N σ p u (x, y)|
    set b := |MeasureTheory.gagliardoDiffQuotient N σ p ψ (x, y)|
    have hmul : ‖signedPow p (u x - u y) * (ψ x - ψ y) / ‖x - y‖ ^ ((N : ℝ) + σ * p)‖ =
        a ^ (p - 1) * b := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_signedPow _ hp1,
        abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      simp only [a, b, MeasureTheory.gagliardoDiffQuotient_apply, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hpos.le _),
        ← Real.rpow_mul hpos.le, div_mul_div_comm, ← Real.rpow_add hpos]
      congr 2; field_simp; ring
    rw [hmul]
    have hpow1 : ∀ t : ℝ, 0 ≤ t → t ^ (p - 1) * t = t ^ p := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht'
      · simp [Real.zero_rpow hp0.ne']
      · rw [← Real.rpow_add_one ht'.ne', sub_add_cancel]
    rcases le_total a b with hab | hba
    · exact ((mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) hab (by linarith)) (abs_nonneg _)).trans_eq
        (hpow1 b (abs_nonneg _))).trans (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p))
    · exact ((mul_le_mul_of_nonneg_left hba
        (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq
        (hpow1 a (abs_nonneg _))).trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) p))

/-- Weak supersolutions in $W_0^{\sigma,p}(\Omega)$ with $p > 1/(1 - \sigma)$ are viscosity
supersolutions of $L_{\sigma,p} u = -f$ in $U \subseteq \Omega$. -/
theorem weak_supersol_imp_visc_supersol [NeZero N] (_hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {U : Set (Rn N)} (hUo : IsOpen U) (hUΩ : U ⊆ Ω)
    {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hp : 1 / (1 - σ) < p)
    {u f : Rn N → ℝ} (hu : MemW0sp Ω σ p u) (hf : ContinuousOn f U)
    (hweak : ∀ ψ, MemW0sp Ω σ p ψ → (∀ x, 0 ≤ ψ x) → (∀ x, x ∉ U → ψ x = 0) →
      ∫ x in U, f x * ψ x ≤ fracPLapPairing σ p u ψ) :
    IsViscSupersol Ω U (LSp σ p) (fun x ↦ -f x) u := by
  have hp1 := one_lt_of_inv_one_sub_lt hσ0 hσ1 hp
  have hu0 : MemC0 Ω u := ((memW0sp_iff Ω σ p u).mp hu).1
  have huc : Continuous u := ((memC0_iff Ω u).mp hu0).1
  rw [isViscSupersol_def]
  refine ⟨hu0, fun z₀ hz₀ φ hφ hφz hφle ↦ ?_⟩
  rw [LSp_apply, neg_le_neg_iff]
  by_contra hlt; push Not at hlt
  obtain ⟨L, M, hφL, hφM⟩ := isC01_exists_lip_bound hφ
  have hφc : Continuous φ := ((isC01_iff φ).mp hφ).1.continuous
  let w : Rn N → ℝ := fun x ↦ ‖x - z₀‖ ^ 2 / (1 + ‖x - z₀‖ ^ 2)
  have hwc : Continuous w :=
    ((continuous_id.sub continuous_const).norm.pow 2).div
      (continuous_const.add ((continuous_id.sub continuous_const).norm.pow 2))
      (fun _ ↦ by positivity)
  let φε : ℝ → Rn N → ℝ := fun ε x ↦ φ x - ε * w x
  have hφε_c : ∀ ε, Continuous (φε ε) := fun ε ↦ hφc.sub (continuous_const.mul hwc)
  have hφε_L : ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ x y, |φε ε x - φε ε y| ≤ (L + 1) * ‖x - y‖ := by
    intro ε hε0 hε1 x y
    calc |φε ε x - φε ε y| = |(φ x - φ y) - ε * (w x - w y)| := by dsimp [φε]; ring_nf
      _ ≤ |φ x - φ y| + |ε * (w x - w y)| := abs_sub _ _
      _ = |φ x - φ y| + ε * |w x - w y| := by rw [abs_mul, abs_of_nonneg hε0]
      _ ≤ L * ‖x - y‖ + 1 * ‖x - y‖ :=
          add_le_add (hφL x y) ((mul_le_mul_of_nonneg_left (barrier_lip z₀ x y) hε0).trans
            (mul_le_mul_of_nonneg_right hε1 (norm_nonneg _)))
      _ = (L + 1) * ‖x - y‖ := by ring
  have hφε_M : ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ x, |φε ε x| ≤ M + 1 := by
    intro ε hε0 hε1 x
    have hw1 : w x ≤ 1 := by dsimp [w]; rw [div_le_one (by positivity)]; linarith
    calc |φε ε x| ≤ |φ x| + |ε * w x| := abs_sub _ _
      _ = |φ x| + ε * w x := by rw [abs_of_nonneg (mul_nonneg hε0 (by positivity : 0 ≤ w x))]
      _ ≤ M + 1 := by linarith [hφM x, mul_le_mul hε1 hw1 (by positivity : 0 ≤ w x) zero_le_one]
  -- Dominated convergence as `ε_n = 1/(n+1) → 0`
  have htend : Tendsto (fun n : ℕ ↦ fracPLapPointwise σ p (φε (1 / ((n : ℝ) + 1))) z₀)
      atTop (𝓝 (fracPLapPointwise σ p φ z₀)) := by
    have hshift : ∀ g : Rn N → ℝ, fracPLapPointwise σ p g z₀ =
        2 * ∫ h : Rn N, signedPow p (g z₀ - g (z₀ - h)) / ‖h‖ ^ ((N : ℝ) + σ * p) := fun g ↦ by
      rw [fracPLapPointwise_def]; congr 1
      simpa [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
        (fun h : Rn N ↦ signedPow p (g z₀ - g (z₀ - h)) / ‖h‖ ^ ((N : ℝ) + σ * p)) volume z₀
    simp_rw [hshift]
    refine tendsto_const_nhds.mul (MeasureTheory.tendsto_integral_of_dominated_convergence
      (kernelDom N σ p (L + 1) (M + 1))
      (fun n ↦ (measurable_shiftedKernel hp1 (hφε_c _) z₀).aestronglyMeasurable)
      (integrable_kernelDom hσ0 hσ1 hp (L + 1) (M + 1))
      (fun n ↦ Filter.Eventually.of_forall fun h ↦ norm_shiftedKernel_le hσ0 hσ1 hp
        (hφε_L _ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)))
        (hφε_M _ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))) z₀ h)
      (Filter.Eventually.of_forall fun h ↦ ?_))
    have hdiff : Tendsto (fun n : ℕ ↦ φε (1 / ((n : ℝ) + 1)) z₀ - φε (1 / ((n : ℝ) + 1)) (z₀ - h))
        atTop (𝓝 (φ z₀ - φ (z₀ - h))) := by
      have h1 : ∀ n : ℕ, φε (1 / ((n : ℝ) + 1)) z₀ - φε (1 / ((n : ℝ) + 1)) (z₀ - h) =
          φ z₀ - φ (z₀ - h) + (1 / ((n : ℝ) + 1)) * w (z₀ - h) := fun n ↦ by
        dsimp [φε, w]
        simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero, sub_zero]; ring
      simp_rw [h1]
      simpa using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (w (z₀ - h)))
    exact (((continuous_signedPow hp1).tendsto _).comp hdiff).div_const _
  obtain ⟨n₀, hn₀⟩ := (htend.eventually (gt_mem_nhds hlt)).exists
  set ε : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hε0 : 0 < ε := by positivity
  have hLε := hφε_L ε hε0.le (div_le_one_of_le₀ (by linarith) (by positivity))
  have hMε := hφε_M ε hε0.le (div_le_one_of_le₀ (by linarith) (by positivity))
  have hcont_diff : ContinuousAt (fun x ↦ f x - fracPLapPointwise σ p (φε ε) x) z₀ :=
    (hf.continuousAt (hUo.mem_nhds hz₀)).sub
      (continuous_fracPLapPointwise hσ0 hσ1 hp (hφε_c ε) hLε hMε).continuousAt
  have hpos_z₀ : 0 < f z₀ - fracPLapPointwise σ p (φε ε) z₀ := sub_pos.mpr hn₀
  obtain ⟨r1, hr1, hballU⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  obtain ⟨r2, hr2, hballPos⟩ :=
    Metric.eventually_nhds_iff.mp (hcont_diff.eventually (lt_mem_nhds hpos_z₀))
  set r : ℝ := min (r1 / 2) r2
  have hr : 0 < r := lt_min (by linarith) hr2
  have hcbU : closedBall z₀ r ⊆ U := fun x hx ↦
    hballU (lt_of_le_of_lt (mem_closedBall.mp hx) (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  have hlt_ball : ∀ x ∈ ball z₀ r, fracPLapPointwise σ p (φε ε) x < f x := fun x hx ↦
    sub_pos.mp (hballPos (lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _)))
  -- Test function `ψ(x) = max (φε ε x + δ - u x) 0`
  set δ : ℝ := (ε / 2) * (r ^ 2 / (1 + r ^ 2))
  have hδ : 0 < δ := by positivity
  let ψ : Rn N → ℝ := fun x ↦ max (φε ε x + δ - u x) 0
  have hψ0 : ∀ x, 0 ≤ ψ x := fun _ ↦ le_max_right _ _
  have hψc : Continuous ψ := (((hφε_c ε).add continuous_const).sub huc).max continuous_const
  have hψsupp_ball : ∀ x, x ∉ ball z₀ r → ψ x = 0 := by
    intro x hx; rw [mem_ball, dist_eq_norm, not_lt] at hx
    have hw_ge : r ^ 2 / (1 + r ^ 2) ≤ w x := by
      dsimp [w]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ hr.le hx 2]
    have hr2 : 0 ≤ r ^ 2 / (1 + r ^ 2) := by positivity
    exact max_eq_right (by dsimp [φε, δ]; nlinarith [hφle x, hw_ge, hε0, hr2])
  have hψsuppU : ∀ x, x ∉ U → ψ x = 0 := fun x hx ↦
    hψsupp_ball x (fun hb ↦ hx (hcbU (ball_subset_closedBall hb)))
  obtain ⟨Mu, hMu⟩ := (hasCompactSupport_of_memC0 hΩb hu0).exists_bound_of_continuous huc
  have hMψ : ∀ x, |ψ x| ≤ M + 1 + δ + Mu := fun x ↦ by
    rw [abs_of_nonneg (hψ0 x)]
    have hMu0 : 0 ≤ Mu := (abs_nonneg (u 0)).trans (by simpa [Real.norm_eq_abs] using hMu 0)
    refine max_le ?_ (by linarith [nonneg_of_bound hφM])
    have hu_b : |u x| ≤ Mu := by simpa [Real.norm_eq_abs] using hMu x
    linarith [abs_le.mp (hMε x), abs_le.mp hu_b]
  have hψ_mem : MemW0sp Ω σ p ψ := (memW0sp_iff Ω σ p ψ).mpr
    ⟨(memC0_iff Ω ψ).mpr ⟨hψc, fun x hx ↦ hψsuppU x (fun hxU ↦ hx (hUΩ hxU))⟩,
      gagliardo_ne_top_of_compact_lip_add hσ0 hσ1 hp hr ((memW0sp_iff Ω σ p u).mp hu).2
        hψsupp_ball hMψ fun x y ↦ by
          calc |ψ x - ψ y| ≤ |(φε ε x + δ - u x) - (φε ε y + δ - u y)| :=
                abs_max_sub_max_le_abs _ _ 0
            _ = |(φε ε x - φε ε y) - (u x - u y)| := by ring_nf
            _ ≤ |φε ε x - φε ε y| + |u x - u y| := abs_sub _ _
            _ ≤ (L + 1) * ‖x - y‖ + |u x - u y| := by gcongr; exact hLε x y⟩
  have hpair_le : fracPLapPairing σ p u ψ ≤ fracPLapPairing σ p (φε ε) ψ := by
    rw [fracPLapPairing_def, fracPLapPairing_def]
    have h1 := integrable_prod_kernel_mul_left hΩb hσ0 hσ1 hp (hφε_c ε) hLε hMε
      ((memW0sp_iff Ω σ p ψ).mp hψ_mem).1
    have hint_φ : Integrable (fun z : Rn N × Rn N ↦
        signedPow p (φε ε z.1 - φε ε z.2) * (ψ z.1 - ψ z.2) /
          ‖z.1 - z.2‖ ^ ((N : ℝ) + σ * p)) (volume.prod volume) := by
      convert h1.add h1.swap using 1; ext ⟨x, y⟩
      simp only [Pi.add_apply, Function.comp_apply, Prod.swap_prod_mk, norm_sub_rev y x]
      have hneg : signedPow p (φε ε y - φε ε x) = -signedPow p (φε ε x - φε ε y) := by
        rw [← signedPow_neg]; ring_nf
      rw [hneg]; ring
    refine integral_mono (integrable_pairing_of_memW0sp hσ0 hσ1 hp hu hψ_mem) hint_φ fun ⟨x, y⟩ ↦ ?_
    have hmono := signedPow_sub_mul_max_zero_nonneg hp1 (φε ε x + δ) (φε ε y + δ) (u x) (u y)
    rw [show (φε ε x + δ) - (φε ε y + δ) = φε ε x - φε ε y by ring] at hmono
    exact div_le_div_of_nonneg_right (by dsimp [ψ]; linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  have hweak_le : ∫ x in U, f x * ψ x ≤ ∫ x in U, fracPLapPointwise σ p (φε ε) x * ψ x := by
    have h1 := (hweak ψ hψ_mem hψ0 hψsuppU).trans
      (hpair_le.trans (fracPLapPairing_eq_integral_pointwise hΩb hσ0 hσ1 hp
        (hφε_c ε) hLε hMε hψ_mem).le)
    refine h1.trans_eq ?_
    rw [← integral_indicator hUo.measurableSet]; congr 1; ext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hψsuppU x hx, mul_zero]
  have hint_U : ∀ g : Rn N → ℝ, ContinuousOn g (closedBall z₀ r) →
      IntegrableOn (fun x ↦ g x * ψ x) U volume := by
    intro g hg
    have hcb : Integrable ((closedBall z₀ r).indicator (fun x ↦ g x * ψ x)) volume :=
      ((hg.mul hψc.continuousOn).integrableOn_compact
        (isCompact_closedBall z₀ r)).integrable_indicator measurableSet_closedBall
    rw [← integrable_indicator_iff hUo.measurableSet]
    refine hcb.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ closedBall z₀ r
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hcbU hx)]
    · have hnb : x ∉ ball z₀ r := fun hb ↦ hx (ball_subset_closedBall hb)
      rw [Set.indicator_of_notMem hx]
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU, hψsupp_ball x hnb, mul_zero]
      · rw [Set.indicator_of_notMem hxU]
  let D : Rn N → ℝ := fun x ↦ (f x - fracPLapPointwise σ p (φε ε) x) * ψ x
  have hD_int : IntegrableOn D U volume :=
    hint_U _ ((hf.mono hcbU).sub
      (continuous_fracPLapPointwise hσ0 hσ1 hp (hφε_c ε) hLε hMε).continuousOn)
  have hD_z₀ : 0 < D z₀ := by
    have hψ_z₀ : ψ z₀ = δ := by
      dsimp [ψ, φε, w]; rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero,
        sub_zero, hφz, add_sub_cancel_left, max_eq_left hδ.le]
    dsimp [D]; rw [hψ_z₀]; exact mul_pos hpos_z₀ hδ
  obtain ⟨ρ, hρ, hρ_pos⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_diff.mul hψc.continuousAt).eventually (lt_mem_nhds (half_lt_self hD_z₀)))
  set ρ' := min ρ r
  have hρ' : 0 < ρ' := lt_min hρ hr
  have hball_sub : ball z₀ ρ' ⊆ U :=
    (ball_subset_ball (min_le_right _ _)).trans (ball_subset_closedBall.trans hcbU)
  have hD_pos : 0 < ∫ x in U, D x := by
    have h1 : (D z₀ / 2) * volume.real (ball z₀ ρ') ≤ ∫ x in ball z₀ ρ', D x := by
      rw [show (D z₀ / 2) * volume.real (ball z₀ ρ') = ∫ _ in ball z₀ ρ', (D z₀ / 2) by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hD_int.mono_set hball_sub) measurableSet_ball fun x hx ↦
          (hρ_pos (lt_of_lt_of_le (mem_ball.mp hx) (min_le_left _ _))).le
    have h2 : ∫ x in ball z₀ ρ', D x ≤ ∫ x in U, D x :=
      setIntegral_mono_set hD_int ((ae_restrict_iff' hUo.measurableSet).mpr
        (Filter.Eventually.of_forall fun x _ ↦ by
          by_cases hx : x ∈ ball z₀ r
          · exact mul_nonneg (sub_nonneg.mpr (hlt_ball x hx).le) (hψ0 x)
          · simp [D, hψsupp_ball x hx])) (Filter.Eventually.of_forall hball_sub)
    have hvol : 0 < volume.real (ball z₀ ρ') :=
      ENNReal.toReal_pos (measure_ball_pos volume z₀ hρ').ne' measure_ball_lt_top.ne
    exact lt_of_lt_of_le (mul_pos (half_pos hD_z₀) hvol) (h1.trans h2)
  have hsub_int : ∫ x in U, D x =
      (∫ x in U, f x * ψ x) - ∫ x in U, fracPLapPointwise σ p (φε ε) x * ψ x := by
    rw [← integral_sub (hint_U f (hf.mono hcbU))
      (hint_U _ (continuous_fracPLapPointwise hσ0 hσ1 hp (hφε_c ε) hLε hMε).continuousOn)]
    congr 1; ext x; dsimp [D]; ring
  linarith

/-- Weak subsolutions in $W_0^{\sigma,p}(\Omega)$ with $p > 1/(1 - \sigma)$ are viscosity
subsolutions of $L_{\sigma,p} u = -f$ in $U \subseteq \Omega$. -/
theorem weak_subsol_imp_visc_subsol [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {U : Set (Rn N)} (hUo : IsOpen U) (hUΩ : U ⊆ Ω)
    {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hp : 1 / (1 - σ) < p)
    {u f : Rn N → ℝ} (hu : MemW0sp Ω σ p u) (hf : ContinuousOn f U)
    (hweak : ∀ ψ, MemW0sp Ω σ p ψ → (∀ x, 0 ≤ ψ x) → (∀ x, x ∉ U → ψ x = 0) →
      fracPLapPairing σ p u ψ ≤ ∫ x in U, f x * ψ x) :
    IsViscSubsol Ω U (LSp σ p) (fun x ↦ -f x) u := by
  have hu0 : MemC0 Ω u := ((memW0sp_iff Ω σ p u).mp hu).1
  have hneg_u : MemW0sp Ω σ p (-u) := (memW0sp_iff Ω σ p (-u)).mpr
    ⟨(memC0_iff Ω (-u)).mpr ⟨((memC0_iff Ω u).mp hu0).1.neg,
      fun x hx ↦ by simp [((memC0_iff Ω u).mp hu0).2 x hx]⟩,
      by rw [gagliardo_apply, MeasureTheory.gagliardoSeminorm_neg, ← gagliardo_apply]
         exact ((memW0sp_iff Ω σ p u).mp hu).2⟩
  have hweak_neg : ∀ ψ, MemW0sp Ω σ p ψ → (∀ x, 0 ≤ ψ x) → (∀ x, x ∉ U → ψ x = 0) →
      ∫ x in U, (-f x) * ψ x ≤ fracPLapPairing σ p (-u) ψ := fun ψ hψ hψ0 hψU ↦ by
    have hlhs : ∫ x in U, (-f x) * ψ x = -∫ x in U, f x * ψ x := by simp_rw [neg_mul, integral_neg]
    have hrhs : fracPLapPairing σ p (-u) ψ = -fracPLapPairing σ p u ψ := by
      rw [fracPLapPairing_def, fracPLapPairing_def, ← integral_neg]; congr 1; ext ⟨x, y⟩
      simp only [Pi.neg_apply]
      rw [show -u x - -u y = -(u x - u y) by ring, signedPow_neg]; ring
    rw [hlhs, hrhs, neg_le_neg_iff]; exact hweak ψ hψ hψ0 hψU
  have hsup := weak_supersol_imp_visc_supersol hΩo hΩb hUo hUΩ hσ0 hσ1 hp hneg_u hf.neg hweak_neg
  rw [isViscSupersol_def] at hsup; rw [isViscSubsol_def]
  refine ⟨hu0, fun z hz φ hφ hφz hφge ↦ ?_⟩
  have hneg_φ : IsC01 (-φ) := (isC01_iff (-φ)).mpr
    ⟨((isC01_iff φ).mp hφ).1.neg, ((isC01_iff φ).mp hφ).2.neg⟩
  have h := hsup.2 z hz (-φ) hneg_φ (by simp [hφz]) (fun x ↦ neg_le_neg (hφge x))
  have hLneg : LSp σ p (-φ) z = -LSp σ p φ z := by
    rw [LSp_apply, LSp_apply, fracPLapPointwise_def, fracPLapPointwise_def]
    simp only [Pi.neg_apply]
    have heq : ∫ y : Rn N, signedPow p (-φ z - -φ y) / ‖z - y‖ ^ ((N : ℝ) + σ * p) =
        -∫ y : Rn N, signedPow p (φ z - φ y) / ‖z - y‖ ^ ((N : ℝ) + σ * p) := by
      rw [← integral_neg]; congr 1; ext y
      rw [show -φ z - -φ y = -(φ z - φ y) by ring, signedPow_neg, neg_div]
    rw [heq]; ring
  simp only [Pi.neg_apply, neg_neg] at h; rw [hLneg] at h; linarith


end

end Papers.arxiv_2304_00315
