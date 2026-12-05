module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.LinearPushforward
public import Papers.arxiv_2311_14528.WeakKernelRep
public import Papers.arxiv_2311_14528.WeakPDE

import Papers.arxiv_2311_14528.LinearTransportUniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Uniqueness of Weak Solutions and Identification with the Lagrangian Flow (`arXiv:2311.14528`)

This module combines the Lipschitz regularity of weak-solution nonlocal convolutions
(`WeakKernelRep`), the linear transport pushforward (`LinearPushforward`), and the Friedrichs
commutator uniqueness theorem (`LinearTransportUniqueness`) to show that every distributional weak
solution `u` of `\eqref{e:nlc}` agrees almost everywhere with the global Lagrangian solution
`(uStar, wStar)`:

* `weakSolution_eq_of_lagrangian_rep`: any weak solution `u` agrees a.e. on `[0, ∞) × ℝ` (and
  for a.e. `t > 0` slicewise) with any global Lagrangian solution `(uStar, wStar)`, and its
  convolution `nonlocalConv ε η (u t)` equals `wStar t` everywhere for a.e. `t > 0`.
* `weakSolution_uniqueness`: uniqueness a.e. of weak solutions to `\eqref{e:nlc}` for fixed
  initial datum `u₀`.
* `exists_unique_weak_lagrangian_solution`: canonical global weak Lagrangian solution together
  with the identification theorem for arbitrary weak solutions.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

section WeakUniquenessHelpers

private lemma continuous_of_joint_lip {w : ℝ → ℝ → ℝ} {L_x L_t : ℝ}
    (hLx : 0 ≤ L_x) (hLt : 0 ≤ L_t)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_x * |x₁ - x₂| + L_t * |t₁ - t₂|) :
    Continuous (uncurry w) := by
  refine Metric.continuous_iff.mpr fun (t₀, x₀) δ hδ ↦ ?_
  let C : ℝ := L_x + L_t + 1
  have hC : 0 < C := by positivity
  refine ⟨δ / C, div_pos hδ hC, fun (t, x) hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  rw [Real.dist_eq]
  have h1 : |x - x₀| ≤ max |t - t₀| |x - x₀| := le_max_right _ _
  have h2 : |t - t₀| ≤ max |t - t₀| |x - x₀| := le_max_left _ _
  have hle_c : L_x + L_t ≤ C := by dsimp [C]; linarith
  have hmax_nn : 0 ≤ max |t - t₀| |x - x₀| := le_max_of_le_right (abs_nonneg _)
  calc |w t x - w t₀ x₀| ≤ L_x * |x - x₀| + L_t * |t - t₀| := hw_lip t t₀ x x₀
    _ ≤ L_x * max |t - t₀| |x - x₀| + L_t * max |t - t₀| |x - x₀| :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hLx) (mul_le_mul_of_nonneg_left h2 hLt)
    _ = (L_x + L_t) * max |t - t₀| |x - x₀| := by ring
    _ ≤ C * max |t - t₀| |x - x₀| := mul_le_mul_of_nonneg_right hle_c hmax_nn
    _ < C * (δ / C) := mul_lt_mul_of_pos_left (max_lt hdist.1 hdist.2) hC
    _ = δ := mul_div_cancel₀ δ hC.ne'

private lemma charLine_eq_of_eq_on_Icc {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {w₁ w₂ : ℝ → ℝ → ℝ} (hw₁_cont : Continuous (uncurry w₁)) (hw₂_cont : Continuous (uncurry w₂))
    {L₁ L₂ : ℝ}
    (hw₁_lip : ∀ τ x₁ x₂ : ℝ, |w₁ τ x₁ - w₁ τ x₂| ≤ L₁ * |x₁ - x₂|)
    (hw₂_lip : ∀ τ x₁ x₂ : ℝ, |w₂ τ x₁ - w₂ τ x₂| ≤ L₂ * |x₁ - x₂|)
    {a b : ℝ} (heq : ∀ τ ∈ Icc a b, ∀ x : ℝ, w₁ τ x = w₂ τ x)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (y : ℝ) :
    charLine V w₁ t y s = charLine V w₂ t y s := by
  let F₂ : ℝ → ℝ → ℝ := fun τ x ↦ V (w₂ τ x)
  have hF₂_cont : ContinuousOn (uncurry F₂) (Icc a b ×ˢ univ) :=
    (hV_lip.continuous.comp hw₂_cont).continuousOn
  have hF₂_lip : ∀ τ ∈ Icc a b, ∀ x₁ x₂ : ℝ,
      ‖F₂ τ x₁ - F₂ τ x₂‖ ≤ ((K_V : ℝ) * L₂) * ‖x₁ - x₂‖ := fun τ _ x₁ x₂ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hV := hV_lip.dist_le_mul (w₂ τ x₁) (w₂ τ x₂)
    rw [Real.dist_eq, Real.dist_eq] at hV
    exact (hV.trans (mul_le_mul_of_nonneg_left (hw₂_lip τ x₁ x₂) K_V.coe_nonneg)).trans_eq
      (by ring)
  let γ : ℝ → ℝ := fun τ ↦ charLine V w₁ τ y s
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    (continuous_iff_continuousAt.mpr fun τ ↦
      (charLine_hasDerivAt_of_lip hV_lip hw₁_cont hw₁_lip y s τ).continuousAt).continuousOn
  have hγ_deriv : ∀ τ ∈ Icc a b, HasDerivWithinAt γ (F₂ τ (γ τ)) (Icc a b) τ := fun τ hτ ↦ by
    have hd := charLine_hasDerivAt_of_lip hV_lip hw₁_cont hw₁_lip y s τ
    have heqτ : V (w₁ τ (γ τ)) = F₂ τ (γ τ) := by dsimp [F₂]; rw [heq τ hτ]
    exact (heqτ ▸ hd).hasDerivWithinAt
  have hflow := ODE.eq_nonautFlow_of_hasDerivWithinAt hs hF₂_cont hF₂_lip hγ_cont
    (charLine_self V w₁ s y) hγ_deriv ht
  have hgl := ODE.nonautFlowGlobal_eq_nonautFlow (F := F₂) hs ht hF₂_cont hF₂_lip y
  change γ t = charLine V w₂ t y s
  rw [hflow, ← hgl, charLine_apply]

private lemma eqOn_Icc_of_ae_eq_Ioo {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), f t = g t) :
    ∀ t ∈ Icc (0 : ℝ) T, f t = g t := by
  intro t ht
  have hlim : ∀ n : ℕ, ∃ s ∈ Ioo (0 : ℝ) T, |s - t| < 1 / ((n : ℝ) + 1) ∧ f s = g s := by
    intro n
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let J : Set ℝ := Ioo (max 0 (t - δ)) (min T (t + δ))
    have hlo_lt_hi : max 0 (t - δ) < min T (t + δ) := by
      simp only [lt_min_iff, max_lt_iff]
      refine ⟨⟨hT, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    have hJ_pos : 0 < volume J := by
      dsimp [J]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlo_lt_hi)
    have hJ_sub : J ⊆ Ioo 0 T := fun s hs ↦ ⟨(le_max_left _ _).trans_lt hs.1,
      hs.2.trans_le (min_le_left _ _)⟩
    have hae_J : ∀ᵐ s ∂(volume.restrict J), f s = g s :=
      ae_restrict_of_ae_restrict_of_subset hJ_sub hae
    have : (ae (volume.restrict J)).NeBot := ae_restrict_neBot.mpr hJ_pos.ne'
    have h_both : ∀ᵐ s ∂(volume.restrict J), s ∈ J ∧ f s = g s :=
      (ae_restrict_mem measurableSet_Ioo).and hae_J
    obtain ⟨s, hsJ, hfs⟩ := h_both.exists
    refine ⟨s, hJ_sub hsJ, ?_, hfs⟩
    rw [abs_lt]
    exact ⟨by linarith [(le_max_right (0 : ℝ) (t - δ)).trans_lt hsJ.1],
      by linarith [hsJ.2.trans_le (min_le_right T (t + δ))]⟩
  choose s hs_mem hs_dist hs_eq using hlim
  have hs_tend : Tendsto s atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    refine (hs_dist n).trans ?_
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hN
  have hs_within : Tendsto s atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hs_tend, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hs_mem n)⟩
  have h1 : Tendsto (fun n ↦ f (s n)) atTop (𝓝 (f t)) := (hf t ht).tendsto.comp hs_within
  have h2 : Tendsto (fun n ↦ g (s n)) atTop (𝓝 (g t)) := (hg t ht).tendsto.comp hs_within
  exact tendsto_nhds_unique (h1.congr fun n ↦ hs_eq n) h2

private lemma continuousOn_Icc_charKernel_integral {ε T : ℝ} (hε : 0 < ε) (_hT : 0 < T)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_x M_V : ℝ} (hLx : 0 ≤ L_x)
    (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_x * |x₁ - x₂|)
    (hw_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V) (x : ℝ) :
    ContinuousOn (fun t : ℝ ↦ ∫ y : ℝ, nonlocalKernel ε η (x - charLine V w t y 0) * u₀ y)
      (Icc 0 T) := by
  let c : ℝ := Real.exp (-((K_V : ℝ) * L_x) * T)
  have hc : 0 < c := Real.exp_pos _
  let K : ℝ := Real.exp (((K_V : ℝ) * L_x) * T)
  have hK : 0 < K := Real.exp_pos _
  have hMV : 0 ≤ M_V := (abs_nonneg _).trans (hw_bd 0 0)
  let C_η : ℝ := 4 * kernelBound η / (c * ε)
  have hC_η : 0 ≤ C_η := by
    have := kernelBound_nonneg η; positivity
  refine Metric.continuousOn_iff.mpr fun t₀ ht₀ δ hδ ↦ ?_
  let C : ℝ := C_η * M_V + 1
  have hC : 0 < C := by positivity
  refine ⟨δ / C, div_pos hδ hC, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hexp₀ := charLine_exp_bounds_of_lip hV_lip hw_cont hLx hw_lip t₀ 0
  have hexp_t := charLine_exp_bounds_of_lip hV_lip hw_cont hLx hw_lip t 0
  have hKL_nn : 0 ≤ (K_V : ℝ) * L_x := mul_nonneg K_V.coe_nonneg hLx
  have hKL_mul : (K_V : ℝ) * L_x * t₀ ≤ (K_V : ℝ) * L_x * T :=
    mul_le_mul_of_nonneg_left ht₀.2 hKL_nn
  have hc_le : c ≤ Real.exp (-((K_V : ℝ) * L_x) * |t₀ - 0|) := by
    refine Real.exp_le_exp.mpr ?_
    rw [sub_zero, abs_of_nonneg ht₀.1]
    linarith
  have hK_le : Real.exp (((K_V : ℝ) * L_x) * |t₀ - 0|) ≤ K := by
    refine Real.exp_le_exp.mpr ?_
    rw [sub_zero, abs_of_nonneg ht₀.1]
    linarith
  have hg₁_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
      c * (y₂ - y₁) ≤ charLine V w t₀ y₂ 0 - charLine V w t₀ y₁ 0 := fun y₁ y₂ h12 ↦
    le_trans (mul_le_mul_of_nonneg_right hc_le (sub_nonneg.mpr h12)) (hexp₀.2 y₁ y₂ h12).1
  have hg₁_lip : LipschitzWith ⟨K, hK.le⟩ (fun y ↦ charLine V w t₀ y 0) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total y₁ y₂ with h12 | h21
    · have h := (hexp₀.2 y₁ y₂ h12).2
      have hnn : 0 ≤ charLine V w t₀ y₂ 0 - charLine V w t₀ y₁ 0 :=
        sub_nonneg.mpr (hexp₀.1.monotone h12)
      rw [abs_sub_comm (charLine V w t₀ y₁ 0), abs_of_nonneg hnn, abs_sub_comm y₁,
        abs_of_nonneg (sub_nonneg.mpr h12)]
      exact h.trans (mul_le_mul_of_nonneg_right hK_le (sub_nonneg.mpr h12))
    · have h := (hexp₀.2 y₂ y₁ h21).2
      have hnn : 0 ≤ charLine V w t₀ y₁ 0 - charLine V w t₀ y₂ 0 :=
        sub_nonneg.mpr (hexp₀.1.monotone h21)
      rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact h.trans (mul_le_mul_of_nonneg_right hK_le (sub_nonneg.mpr h21))
  have hg₂_cont : Continuous (fun y ↦ charLine V w t y 0) :=
    (continuous_charLine_of_lip hV_lip hw_cont hw_lip hw_bd hLx).comp
      (continuous_const.prodMk continuous_id)
  have hdiff_y : ∀ y : ℝ, |charLine V w t y 0 - charLine V w t₀ y 0| ≤ M_V * |t - t₀| := fun y ↦ by
    have hcomp : charLine V w t y 0 = charLine V w t (charLine V w t₀ y 0) t₀ :=
      (charLine_comp_of_lip hV_lip hw_cont hw_lip 0 t₀ t y).symm
    rw [hcomp]
    exact charLine_time_diff_le hV_lip hw_cont hw_lip hw_bd t (charLine V w t₀ y 0) t₀
  have hst := (hη.nonlocalConv_comp_lipschitz_and_diff_le hε hu₀_meas hu₀_bd).2 hc hg₁_lip
    hg₁_exp hexp_t.1 hg₂_cont (mul_nonneg hMV (abs_nonneg (t - t₀))) hdiff_y x
  rw [abs_sub_comm] at hst
  calc |(∫ y : ℝ, nonlocalKernel ε η (x - charLine V w t y 0) * u₀ y) -
        (∫ y : ℝ, nonlocalKernel ε η (x - charLine V w t₀ y 0) * u₀ y)|
      ≤ C_η * (M_V * |t - t₀|) := hst
    _ = (C_η * M_V) * |t - t₀| := by ring
    _ ≤ C * |t - t₀| := by gcongr; dsimp [C]; linarith
    _ < C * (δ / C) := mul_lt_mul_of_pos_left hdist hC
    _ = δ := mul_div_cancel₀ δ hC.ne'

private lemma linearTransport_diff_weak_eq {T : ℝ} (_hT : 0 < T)
    {u₀ : ℝ → ℝ} {b : ℝ → ℝ → ℝ} (hb_cont : Continuous (uncurry b))
    {M_b : ℝ} (hMb_nn : 0 ≤ M_b) (hb_bd : ∀ t x : ℝ, |b t x| ≤ M_b)
    {u₁ u₂ F₁ F₂ : ℝ → ℝ → ℝ}
    (hu₁_meas : AEStronglyMeasurable (uncurry u₁) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    (hu₂_meas : AEStronglyMeasurable (uncurry u₂) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    {M₁ M₂ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hu₁_bd : ∀ᵐ p ∂(volume.restrict (Icc 0 T ×ˢ univ)), |u₁ p.1 p.2| ≤ M₁)
    (hu₂_bd : ∀ᵐ p ∂(volume.restrict (Icc 0 T ×ˢ univ)), |u₂ p.1 p.2| ≤ M₂)
    (hF₁_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x : ℝ, F₁ t x = b t x)
    (hF₂_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x : ℝ, F₂ t x = b t x)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hsub_T : tsupport φ ⊆ Iio T ×ˢ univ)
    (hw₁ : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u₁ t x *
      (deriv (fun s ↦ φ (s, x)) t + F₁ t x * deriv (fun y ↦ φ (t, y)) x)) +
      ∫ x : ℝ, u₀ x * φ (0, x) = 0)
    (hw₂ : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u₂ t x *
      (deriv (fun s ↦ φ (s, x)) t + F₂ t x * deriv (fun y ↦ φ (t, y)) x)) +
      ∫ x : ℝ, u₀ x * φ (0, x) = 0) :
    (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, (u₁ t x - u₂ t x) *
      (deriv (fun s ↦ φ (s, x)) t + b t x * deriv (fun y ↦ φ (t, y)) x)) = 0 := by
  have hφ_deriv0 : ∀ p : ℝ × ℝ, p ∉ tsupport φ →
      deriv (fun s ↦ φ (s, p.2)) p.1 = 0 ∧ deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
    intro p hp
    have hev : φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have hf0 : fderiv ℝ φ p = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hev]; exact fderiv_const_apply (0 : ℝ)
    refine ⟨?_, ?_⟩
    · have hd : HasDerivAt (fun s ↦ (s, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hcomp := ((hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hd).deriv
      change deriv (φ ∘ fun s ↦ (s, p.2)) p.1 = 0
      rw [hcomp, hf0]; simp
    · have hd : HasDerivAt (fun y ↦ (p.1, y)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have hcomp := ((hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hd).deriv
      change deriv (φ ∘ fun y ↦ (p.1, y)) p.2 = 0
      rw [hcomp, hf0]; simp
  have hcongr_sol : ∀ {u F : ℝ → ℝ → ℝ},
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x : ℝ, F t x = b t x) →
      (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (deriv (fun s ↦ φ (s, x)) t + F t x * deriv (fun y ↦ φ (t, y)) x)) =
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (deriv (fun s ↦ φ (s, x)) t + b t x * deriv (fun y ↦ φ (t, y)) x) := by
    intro u F hF_ae
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hF_vol : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → ∀ x : ℝ, F t x = b t x :=
      ae_imp_of_ae_restrict hF_ae
    filter_upwards [hF_vol] with t ht_oo ht_pos
    by_cases ht_lt : t < T
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [ht_oo ⟨ht_pos, ht_lt⟩ x]
    · have h0_aux : ∀ (g : ℝ → ℝ),
          (∫ x : ℝ, u t x * (deriv (fun s ↦ φ (s, x)) t +
            g x * deriv (fun y ↦ φ (t, y)) x)) = 0 := fun g ↦ by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
        have hnot : (t, x) ∉ tsupport φ := fun hm ↦ ht_lt (hsub_T hm).1
        obtain ⟨hdt, hdx⟩ := hφ_deriv0 (t, x) hnot
        dsimp only; rw [hdt, hdx, mul_zero, add_zero, mul_zero]; rfl
      rw [h0_aux (F t), h0_aux (b t)]
  obtain ⟨R, _, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Iio T ×ˢ Ioo (-R) R := by
    obtain ⟨C, hC⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨max C 0 + 1, by positivity, fun p hp ↦ ?_⟩
    have hm := hsub_T hp
    have hcb := hC hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs] at hcb
    exact ⟨hm.1, ⟨by linarith [(abs_le.mp hcb.2).1, le_max_left C 0],
      by linarith [(abs_le.mp hcb.2).2, le_max_left C 0]⟩⟩
  have hD_φ : ∃ D_φ : ℝ, 0 ≤ D_φ ∧ ∀ p : ℝ × ℝ,
      |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ D_φ ∧ |deriv (fun y ↦ φ (p.1, y)) p.2| ≤ D_φ := by
    have hdt_eq : ∀ p : ℝ × ℝ, deriv (fun s ↦ φ (s, p.2)) p.1 = fderiv ℝ φ p (1, 0) := fun p ↦ by
      have hd : HasDerivAt (fun s ↦ (s, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hd).deriv
    have hdx_eq : ∀ p : ℝ × ℝ, deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) := fun p ↦ by
      have hd : HasDerivAt (fun y ↦ (p.1, y)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact ((hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hd).deriv
    have h1 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h2 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h1s : HasCompactSupport (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) :=
      HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp ↦ by
        by_contra hnot
        have hdt := (hφ_deriv0 p hnot).1
        rw [hdt_eq p] at hdt
        exact hp hdt
    have h2s : HasCompactSupport (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1)) :=
      HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp ↦ by
        by_contra hnot
        have hdx := (hφ_deriv0 p hnot).2
        rw [hdx_eq p] at hdx
        exact hp hdx
    obtain ⟨C₁, hC₁⟩ := h1.bounded_above_of_compact_support h1s
    obtain ⟨C₂, hC₂⟩ := h2.bounded_above_of_compact_support h2s
    refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun p ↦ ?_⟩
    have a1 : |fderiv ℝ φ p (1, 0)| ≤ C₁ := by simpa [Real.norm_eq_abs] using hC₁ p
    have a2 : |fderiv ℝ φ p (0, 1)| ≤ C₂ := by simpa [Real.norm_eq_abs] using hC₂ p
    rw [hdt_eq p, hdx_eq p]
    exact ⟨a1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      a2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  obtain ⟨D_φ, _, hDφ_bd⟩ := hD_φ
  let ψ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1 +
    b p.1 p.2 * deriv (fun y ↦ φ (p.1, y)) p.2
  have hψ_out : ∀ p : ℝ × ℝ, p ∉ Iio T ×ˢ Ioo (-R) R → ψ p = 0 := fun p hp ↦ by
    obtain ⟨hdt, hdx⟩ := hφ_deriv0 p fun hm ↦ hp (hR_sub hm)
    dsimp [ψ]; rw [hdt, hdx, mul_zero, add_zero]
  have hψ_bd : ∀ p : ℝ × ℝ, |ψ p| ≤ (1 + M_b) * D_φ := fun p ↦ by
    dsimp [ψ]
    calc |deriv (fun s ↦ φ (s, p.2)) p.1 + b p.1 p.2 * deriv (fun y ↦ φ (p.1, y)) p.2|
        ≤ |deriv (fun s ↦ φ (s, p.2)) p.1| + |b p.1 p.2| * |deriv (fun y ↦ φ (p.1, y)) p.2| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ D_φ + M_b * D_φ := add_le_add (hDφ_bd p).1 (mul_le_mul (hb_bd p.1 p.2) (hDφ_bd p).2
          (abs_nonneg _) hMb_nn)
      _ = (1 + M_b) * D_φ := by ring
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μR : Measure ℝ := volume.restrict (Ioo (-R) R)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have : IsFiniteMeasure μR := ⟨by simp [μR]⟩
  have hψ_meas : Measurable ψ := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1 := by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
          fun p ↦ fderiv ℝ φ p (1, 0) := funext fun p ↦ by
        have hd : HasDerivAt (fun s ↦ (s, p.2)) (1, 0) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact ((hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hd).deriv
      rw [heq]; exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h2 : Continuous fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2 := by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) =
          fun p ↦ fderiv ℝ φ p (0, 1) := funext fun p ↦ by
        have hd : HasDerivAt (fun y ↦ (p.1, y)) (0, 1) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        exact ((hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hd).deriv
      rw [heq]; exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact h1.measurable.add ((hb_cont.measurable).mul h2.measurable)
  have hprod_int : ∀ {u : ℝ → ℝ → ℝ} {M : ℝ}, 0 ≤ M →
      AEStronglyMeasurable (uncurry u) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) →
      (∀ᵐ p ∂(volume.restrict (Icc 0 T ×ˢ univ)), |u p.1 p.2| ≤ M) →
      Integrable (fun p : ℝ × ℝ ↦ u p.1 p.2 * ψ p) (μT.prod μR) := by
    intro u M hM humeas hubd
    have hvol : (volume : Measure (ℝ × ℝ)).restrict (Ioo 0 T ×ˢ Ioo (-R) R) = μT.prod μR := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hsub : Ioo (0 : ℝ) T ×ˢ Ioo (-R) R ⊆ Icc 0 T ×ˢ univ :=
      prod_mono Ioo_subset_Icc_self (subset_univ _)
    have hsub_ici : Ioo (0 : ℝ) T ×ˢ Ioo (-R) R ⊆ Ici 0 ×ˢ univ :=
      prod_mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self) (subset_univ _)
    have hm_u : AEStronglyMeasurable (uncurry u) (μT.prod μR) :=
      hvol ▸ humeas.mono_measure (Measure.restrict_mono hsub_ici le_rfl)
    have hbd_u := hvol ▸ ae_restrict_of_ae_restrict_of_subset hsub hubd
    refine (integrable_const (M * ((1 + M_b) * D_φ))).mono'
      (hm_u.mul hψ_meas.aestronglyMeasurable) ?_
    filter_upwards [hbd_u] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hp (hψ_bd p) (abs_nonneg _) hM
  have hprod_int₁ := hprod_int hM₁_nn hu₁_meas hu₁_bd
  have hprod_int₂ := hprod_int hM₂_nn hu₂_meas hu₂_bd
  have hsplit_fn : ∀ (g : ℝ → ℝ → ℝ),
      (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, g t x * ψ (t, x)) =
        ∫ t in Ioo (0 : ℝ) T, ∫ x in Ioo (-R) R, g t x * ψ (t, x) := by
    intro g
    have h1 : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, g t x * ψ (t, x)) =
        ∫ t in Ioo (0 : ℝ) T, ∫ x : ℝ, g t x * ψ (t, x) := by
      have hcongr : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, g t x * ψ (t, x)) =
          ∫ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) T).indicator (fun t ↦ ∫ x : ℝ, g t x * ψ (t, x)) t := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        by_cases hlt : t < T
        · rw [Set.indicator_of_mem (⟨ht, hlt⟩ : t ∈ Ioo 0 T)]
        · rw [Set.indicator_of_notMem (fun hm : t ∈ Ioo 0 T ↦ hlt hm.2)]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
          have hnot : (t, x) ∉ Iio T ×ˢ Ioo (-R) R := fun hm ↦ hlt hm.1
          dsimp only; rw [hψ_out (t, x) hnot, mul_zero]; rfl
      rw [hcongr, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr Ioo_subset_Ioi_self]
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioo (-R) R
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hnot : (t, x) ∉ Iio T ×ˢ Ioo (-R) R := fun hm ↦ hx hm.2
      dsimp only; rw [hψ_out (t, x) hnot, mul_zero]
  have hint_1_T : Integrable (fun t : ℝ ↦ ∫ x in Ioo (-R) R, u₁ t x * ψ (t, x)) μT :=
    hprod_int₁.integral_prod_left
  have hint_2_T : Integrable (fun t : ℝ ↦ ∫ x in Ioo (-R) R, u₂ t x * ψ (t, x)) μT :=
    hprod_int₂.integral_prod_left
  have hsplit_1 := hsplit_fn u₁
  have hsplit_2 := hsplit_fn u₂
  have hsplit_diff := hsplit_fn (fun t x ↦ u₁ t x - u₂ t x)
  rw [hsplit_diff]
  have hslice_sub : ∀ᵐ t ∂μT,
      (∫ x in Ioo (-R) R, (u₁ t x - u₂ t x) * ψ (t, x)) =
        (∫ x in Ioo (-R) R, u₁ t x * ψ (t, x)) -
          (∫ x in Ioo (-R) R, u₂ t x * ψ (t, x)) := by
    have hu1_s : ∀ᵐ t ∂μT, Integrable (fun x ↦ u₁ t x * ψ (t, x)) μR :=
      hprod_int₁.prod_right_ae
    have hu2_s : ∀ᵐ t ∂μT, Integrable (fun x ↦ u₂ t x * ψ (t, x)) μR :=
      hprod_int₂.prod_right_ae
    filter_upwards [hu1_s, hu2_s] with t ht1 ht2
    have heq : (fun x ↦ (u₁ t x - u₂ t x) * ψ (t, x)) =
        fun x ↦ u₁ t x * ψ (t, x) - u₂ t x * ψ (t, x) := by
      ext x; ring
    rw [heq, integral_sub ht1 ht2]
  rw [integral_congr_ae hslice_sub, integral_sub hint_1_T hint_2_T, ← hsplit_1, ← hsplit_2]
  change (∫ t in Ioi 0, ∫ x, u₁ t x * ψ (t, x)) -
    (∫ t in Ioi 0, ∫ x, u₂ t x * ψ (t, x)) = 0
  rw [← hcongr_sol hF₁_ae, ← hcongr_sol hF₂_ae]
  linarith [hw₁, hw₂]

private lemma weakSolution_bounded_rep_and_char_eq {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1)
    {u : ℝ → ℝ → ℝ} (hu : IsWeakNonlocalLwrSolution ε V η u₀ u) :
    ∃ (M L_x L_t M_b : ℝ) (wClamp : ℝ → ℝ → ℝ),
      0 ≤ M ∧ 0 ≤ L_x ∧ 0 ≤ L_t ∧ 0 ≤ M_b ∧
      (∀ t x : ℝ, |wClamp t x| ≤ M) ∧
      (∀ t₁ t₂ x₁ x₂ : ℝ, |wClamp t₁ x₁ - wClamp t₂ x₂| ≤ L_x * |x₁ - x₂| + L_t * |t₁ - t₂|) ∧
      (∀ t x : ℝ, |V (wClamp t x)| ≤ M_b) ∧
      (∀ᵐ p ∂(volume.restrict (Icc 0 T ×ˢ univ)), |u p.1 p.2| ≤ M) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x : ℝ, wClamp t x = nonlocalConv ε η (u t) x) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
        wClamp t x = ∫ y : ℝ, nonlocalKernel ε η (x - charLine V wClamp t y 0) * u₀ y) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        ∃ u_b : ℝ → ℝ → ℝ, u t =ᵐ[volume] u_b t ∧
          (∀ x : ℝ, 0 ≤ u_b t x ∧ u_b t x ≤ Real.exp (((K_V : ℝ) * L_x) * T))) := by
  obtain ⟨M, wTilde, hM_nn, hu_bd_T, hw_lip, hw_ae⟩ :=
    exists_lipschitz_rep_of_weakSolution hε hV_lip hη hu₀_meas hu hT
  let L_x : ℝ := 2 * M * kernelBound η / ε
  let L_t : ℝ := (|V 0| + (K_V : ℝ) * M) * M * (2 * kernelBound η / ε)
  have hLx_nn : 0 ≤ L_x := by dsimp [L_x]; have := kernelBound_nonneg η; positivity
  have hLt_nn : 0 ≤ L_t := by dsimp [L_t]; have := kernelBound_nonneg η; positivity
  have hw_cont : Continuous (uncurry wTilde) := continuous_of_joint_lip hLx_nn hLt_nn hw_lip
  have hvol_T : (volume : Measure (ℝ × ℝ)).restrict (Icc 0 T ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hu_slice_bd : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂volume, |u t x| ≤ M := by
    have hsub : Ioo (0 : ℝ) T ⊆ Icc 0 T := Ioo_subset_Icc_self
    exact ae_restrict_of_ae_restrict_of_subset hsub (Measure.ae_ae_of_ae_prod (hvol_T ▸ hu_bd_T))
  have hu_slice_meas : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), AEStronglyMeasurable (u t) volume := by
    have hsub : Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ) ⊆ Ici 0 ×ˢ univ :=
      prod_mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self) Subset.rfl
    have hmeas_Ioo := hu.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hvol_oo : (volume : Measure (ℝ × ℝ)).restrict (Ioo 0 T ×ˢ univ) =
        ((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume : Measure ℝ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    let uMk := hmeas_Ioo.mk (uncurry u)
    have hmk : uncurry u =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] uMk := by
      have h0 : uncurry u =ᵐ[volume.restrict (Ioo 0 T ×ˢ univ)] uMk := hmeas_Ioo.ae_eq_mk
      rw (occs := [1]) [hvol_oo] at h0
      exact h0
    have hslice_eq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        (fun x ↦ u t x) =ᵐ[volume] fun x ↦ uMk (t, x) :=
      Measure.ae_ae_of_ae_prod hmk
    filter_upwards [hslice_eq] with t ht
    exact (hmeas_Ioo.stronglyMeasurable_mk.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ht.symm
  have hw_ae_bd : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x : ℝ, |wTilde t x| ≤ M := by
    obtain ⟨hkm_int, hkm_one, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
    filter_upwards [hw_ae, hu_slice_bd, hu_slice_meas] with t hwt hbd hm x
    rw [hwt x, nonlocalConv_apply]
    have hne : ∀ᵐ y ∂volume, y ≠ x := ae_iff.mpr (by simp)
    have hkm_sub_int : Integrable (fun y : ℝ ↦ kernelMeasRep ε η (x - y)) volume := by
      simpa [sub_eq_add_neg] using Integrable.comp_sub_left hkm_int x
    have hkm_sub_one : ∫ y : ℝ, kernelMeasRep ε η (x - y) = 1 := by
      simpa [sub_eq_add_neg] using
        (integral_sub_left_eq_self (kernelMeasRep ε η) volume x).trans hkm_one
    have hcongr : (fun y : ℝ ↦ nonlocalKernel ε η (x - y) * u t y) =ᵐ[volume]
        fun y ↦ kernelMeasRep ε η (x - y) * u t y := by
      filter_upwards [hne] with y hy
      rw [hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hy))]
    have hm_rep : AEStronglyMeasurable (fun y ↦ kernelMeasRep ε η (x - y) * u t y) volume :=
      (((hη.measurable_kernelMeasRep ε).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable).mul hm
    have hint_rep : Integrable (fun y ↦ kernelMeasRep ε η (x - y) * u t y) volume := by
      refine (hkm_sub_int.const_mul M).mono' hm_rep ?_
      filter_upwards [hbd] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkm_nn _), mul_comm M]
      exact mul_le_mul_of_nonneg_left hy (hkm_nn _)
    rw [integral_congr_ae hcongr, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ y : ℝ, ‖kernelMeasRep ε η (x - y) * u t y‖ ≤
        ∫ y : ℝ, M * kernelMeasRep ε η (x - y) := by
      refine integral_mono_ae hint_rep.norm (hkm_sub_int.const_mul M) ?_
      filter_upwards [hbd] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkm_nn _), mul_comm M]
      exact mul_le_mul_of_nonneg_left hy (hkm_nn _)
    exact hmono.trans_eq (by rw [integral_const_mul, hkm_sub_one, mul_one])
  have hw_Icc_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |wTilde t x| ≤ M := by
    intro t ht x
    have hcont_t : ContinuousOn (fun τ ↦ |wTilde τ x|) (Icc 0 T) :=
      (continuous_abs.comp (hw_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
    have hmax : ∀ τ ∈ Icc (0 : ℝ) T, |wTilde τ x| = min |wTilde τ x| M := by
      refine eqOn_Icc_of_ae_eq_Ioo hT hcont_t
        ((continuous_abs.comp (hw_cont.comp (continuous_id.prodMk continuous_const))).min
          continuous_const).continuousOn ?_
      filter_upwards [hw_ae_bd] with τ hτ
      exact (min_eq_left (hτ x)).symm
    have heq := hmax t ht
    rw [eq_comm, min_eq_left_iff] at heq
    exact heq
  let wClamp : ℝ → ℝ → ℝ := fun t x ↦ max (-M) (min M (wTilde (max 0 (min T t)) x))
  have hwClamp_bd : ∀ t x : ℝ, |wClamp t x| ≤ M := fun t x ↦ by
    dsimp [wClamp]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hwClamp_eq_Icc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, wClamp t x = wTilde t x := fun t ht x ↦ by
    dsimp [wClamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
    have hbd := abs_le.mp (hw_Icc_bd t ht x)
    rw [min_eq_right hbd.2, max_eq_right hbd.1]
  have hclamp_lip : ∀ a b : ℝ, |max (-M) (min M a) - max (-M) (min M b)| ≤ |a - b| := by
    intro a b
    simp only [min_def, max_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have htclamp_lip : ∀ t₁ t₂ : ℝ, |max 0 (min T t₁) - max 0 (min T t₂)| ≤ |t₁ - t₂| := by
    intro t₁ t₂
    simp only [min_def, max_def]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
  have hwClamp_lip : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |wClamp t₁ x₁ - wClamp t₂ x₂| ≤ L_x * |x₁ - x₂| + L_t * |t₁ - t₂| := by
    intro t₁ t₂ x₁ x₂
    calc |wClamp t₁ x₁ - wClamp t₂ x₂|
        ≤ |wTilde (max 0 (min T t₁)) x₁ - wTilde (max 0 (min T t₂)) x₂| := hclamp_lip _ _
      _ ≤ L_x * |x₁ - x₂| + L_t * |max 0 (min T t₁) - max 0 (min T t₂)| := hw_lip _ _ x₁ x₂
      _ ≤ L_x * |x₁ - x₂| + L_t * |t₁ - t₂| :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (htclamp_lip t₁ t₂) hLt_nn)
  have hwClamp_sp : ∀ t x₁ x₂ : ℝ, |wClamp t x₁ - wClamp t x₂| ≤ L_x * |x₁ - x₂| :=
    fun t x₁ x₂ ↦ by
      simpa only [sub_self, abs_zero, mul_zero, add_zero] using hwClamp_lip t t x₁ x₂
  have hwClamp_cont : Continuous (uncurry wClamp) :=
    continuous_of_joint_lip hLx_nn hLt_nn hwClamp_lip
  let M_b : ℝ := |V 0| + (K_V : ℝ) * M
  let L_b : ℝ := (K_V : ℝ) * L_x
  have hMb_nn : 0 ≤ M_b := by dsimp [M_b]; positivity
  have hLb_nn : 0 ≤ L_b := mul_nonneg K_V.coe_nonneg hLx_nn
  let b : ℝ → ℝ → ℝ := fun t x ↦ V (wClamp t x)
  have hb_cont : Continuous (uncurry b) := hV_lip.continuous.comp hwClamp_cont
  have hb_bd : ∀ t x : ℝ, |b t x| ≤ M_b := fun t x ↦ by
    dsimp [b]
    have hV := hV_lip.dist_le_mul (wClamp t x) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hV
    calc |V (wClamp t x)| = |(V (wClamp t x) - V 0) + V 0| := by ring_nf
      _ ≤ |V (wClamp t x) - V 0| + |V 0| := abs_add_le _ _
      _ ≤ (K_V : ℝ) * |wClamp t x| + |V 0| := by gcongr
      _ ≤ (K_V : ℝ) * M + |V 0| := by gcongr; exact hwClamp_bd t x
      _ = M_b := by dsimp [M_b]; ring
  have hb_lip : ∀ t x₁ x₂ : ℝ, |b t x₁ - b t x₂| ≤ L_b * |x₁ - x₂| := fun t x₁ x₂ ↦ by
    dsimp [b]
    have hV := hV_lip.dist_le_mul (wClamp t x₁) (wClamp t x₂)
    rw [Real.dist_eq, Real.dist_eq] at hV
    exact (hV.trans (mul_le_mul_of_nonneg_left (hwClamp_sp t x₁ x₂) K_V.coe_nonneg)).trans_eq
      (by ring)
  obtain ⟨u_b, hu_b_meas, _, hu_b_bd, hu_b_conv, hu_b_weak⟩ :=
    exists_linear_pushforward hT hε hb_cont hb_bd hLb_nn hb_lip hη hu₀_meas hu₀_bd
  let ρ : ℝ → ℝ → ℝ := fun t x ↦ u t x - u_b t x
  have hρ_meas : AEStronglyMeasurable (uncurry ρ) (volume.restrict (Ici 0 ×ˢ univ)) := by
    have heq : uncurry ρ = uncurry u - uncurry u_b := by ext ⟨t, x⟩; rfl
    rw [heq]
    exact hu.aestronglyMeasurable.sub hu_b_meas
  have hu_b_prod_bd : ∀ᵐ p ∂(volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))),
      |u_b p.1 p.2| ≤ Real.exp (L_b * T) := by
    have hm_ae : ∀ᵐ p ∂(volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))),
        p ∈ Icc 0 T ×ˢ (univ : Set ℝ) :=
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)
    filter_upwards [hm_ae] with p hp
    have hbd := hu_b_bd p.1 hp.1 p.2
    rw [abs_of_nonneg hbd.1]
    exact hbd.2
  have hρ_bd : ∀ᵐ p ∂(volume.restrict (Icc 0 T ×ˢ univ)), |ρ p.1 p.2| ≤ M + Real.exp (L_b * T) := by
    filter_upwards [hu_bd_T, hu_b_prod_bd] with p hp1 hp2
    dsimp [ρ]
    calc |u p.1 p.2 - u_b p.1 p.2| ≤ |u p.1 p.2| + |u_b p.1 p.2| := abs_sub _ _
      _ ≤ M + Real.exp (L_b * T) := add_le_add hp1 hp2
  have hw_ae_clamp : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ x : ℝ, wClamp t x = nonlocalConv ε η (u t) x := by
    filter_upwards [hw_ae, ae_restrict_mem measurableSet_Ioo] with t hwt ht_mem x
    rw [hwClamp_eq_Icc t (Ioo_subset_Icc_self ht_mem) x, hwt x]
  have hρ_weak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Iio T ×ˢ univ →
      (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, ρ t x *
        (deriv (fun s ↦ φ (s, x)) t + b t x * deriv (fun y ↦ φ (t, y)) x)) = 0 := by
    intro φ hφ hsupp hsub_T
    refine linearTransport_diff_weak_eq hT hb_cont hMb_nn hb_bd hu.aestronglyMeasurable hu_b_meas
      hM_nn (Real.exp_pos _).le hu_bd_T hu_b_prod_bd ?_ (Eventually.of_forall fun _ _ ↦ rfl)
      φ hφ hsupp hsub_T (hu.weak_eq hφ hsupp) (hu_b_weak φ hφ hsupp hsub_T)
    filter_upwards [hw_ae_clamp] with t hwt x
    dsimp [b]; rw [← hwt x]
  have hρ_zero := linearTransport_ae_eq_zero_slices hT hb_cont hb_bd hLb_nn hb_lip
    hρ_meas hρ_bd hρ_weak
  have hwClamp_ae_eq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x : ℝ,
      wClamp t x = ∫ y : ℝ, nonlocalKernel ε η (x - charLine id b t y 0) * u₀ y := by
    filter_upwards [hw_ae, hρ_zero, ae_restrict_mem measurableSet_Ioo] with t hwt hρt ht_mem x
    have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht_mem
    rw [hwClamp_eq_Icc t ht_icc x, hwt x]
    have hcongr_conv : nonlocalConv ε η (u t) x = nonlocalConv ε η (u_b t) x := by
      rw [nonlocalConv_apply, nonlocalConv_apply]
      refine integral_congr_ae ?_
      filter_upwards [hρt] with y hy
      have heq_y : u t y = u_b t y := sub_eq_zero.mp hy
      rw [heq_y]
    rw [hcongr_conv, hu_b_conv t ht_icc x]
  have hchar_id : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ,
      charLine id b t y 0 = charLine V wClamp t y 0 := fun _ _ _ ↦ by
    simp only [charLine_apply, id_eq]; rfl
  have hwClamp_eq_all : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      wClamp t x = ∫ y : ℝ, nonlocalKernel ε η (x - charLine V wClamp t y 0) * u₀ y := by
    intro t ht x
    have hcontL : ContinuousOn (fun τ ↦ wClamp τ x) (Icc 0 T) :=
      (hwClamp_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hcontR : ContinuousOn
        (fun τ ↦ ∫ y : ℝ, nonlocalKernel ε η (x - charLine V wClamp τ y 0) * u₀ y) (Icc 0 T) :=
      continuousOn_Icc_charKernel_integral hε hT hV_lip hη hu₀_meas hu₀_bd
        hwClamp_cont hLx_nn hwClamp_sp hb_bd x
    refine eqOn_Icc_of_ae_eq_Ioo hT hcontL hcontR ?_ t ht
    filter_upwards [hwClamp_ae_eq, ae_restrict_mem measurableSet_Ioo] with τ hτ hτ_mem
    rw [hτ x]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hchar_id τ (Ioo_subset_Icc_self hτ_mem) y]
  have hu_eq_ub : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∃ u_b : ℝ → ℝ → ℝ, u t =ᵐ[volume] u_b t ∧
        (∀ x : ℝ, 0 ≤ u_b t x ∧ u_b t x ≤ Real.exp (((K_V : ℝ) * L_x) * T)) := by
    filter_upwards [hρ_zero, ae_restrict_mem measurableSet_Ioo] with t hρt ht_mem
    refine ⟨u_b, ?_, fun x ↦ hu_b_bd t (Ioo_subset_Icc_self ht_mem) x⟩
    exact hρt.mono fun x hx ↦ sub_eq_zero.mp hx
  exact ⟨M, L_x, L_t, M_b, wClamp, hM_nn, hLx_nn, hLt_nn, hMb_nn, hwClamp_bd, hwClamp_lip,
    hb_bd, hu_bd_T, hw_ae_clamp, hwClamp_eq_all, hu_eq_ub⟩

private lemma char_kernel_fixed_point_unique {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1)
    {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁_cont : Continuous (uncurry w₁)) (hw₂_cont : Continuous (uncurry w₂))
    {L₁ L₂ M₁ M₂ M_b₁ M_b₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hw₁_sp : ∀ τ x₁ x₂ : ℝ, |w₁ τ x₁ - w₁ τ x₂| ≤ L₁ * |x₁ - x₂|)
    (hw₂_sp : ∀ τ x₁ x₂ : ℝ, |w₂ τ x₁ - w₂ τ x₂| ≤ L₂ * |x₁ - x₂|)
    (hw₁_bd : ∀ τ x : ℝ, |w₁ τ x| ≤ M₁) (hw₂_bd : ∀ τ x : ℝ, |w₂ τ x| ≤ M₂)
    (hb₁_bd : ∀ τ x : ℝ, |V (w₁ τ x)| ≤ M_b₁) (_hb₂_bd : ∀ τ x : ℝ, |V (w₂ τ x)| ≤ M_b₂)
    (hw₁_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      w₁ t x = ∫ y : ℝ, nonlocalKernel ε η (x - charLine V w₁ t y 0) * u₀ y)
    (hw₂_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      w₂ t x = ∫ y : ℝ, nonlocalKernel ε η (x - charLine V w₂ t y 0) * u₀ y) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, w₁ t x = w₂ t x := by
  let c : ℝ := Real.exp (-((K_V : ℝ) * L₂) * T)
  have hc : 0 < c := Real.exp_pos _
  let K : ℝ := Real.exp (((K_V : ℝ) * L₂) * T)
  have hK : 0 < K := Real.exp_pos _
  let C_η : ℝ := 4 * kernelBound η / (c * ε)
  have hC_η : 0 ≤ C_η := by have := kernelBound_nonneg η; positivity
  let α : ℝ := (K_V : ℝ) * L₂ + 2 * (K_V : ℝ) * C_η + 1
  have hα : 0 < α := by positivity
  let δ : ℝ := 1 / (2 * α)
  have hδ : 0 < δ := by positivity
  have hKL₂ : 0 ≤ (K_V : ℝ) * L₂ := mul_nonneg K_V.coe_nonneg hL₂
  have hCη_nn : 0 ≤ 2 * (K_V : ℝ) * C_η := by positivity
  have hδ_kl : δ * ((K_V : ℝ) * L₂) ≤ 1 / 2 := by
    dsimp [δ, α]
    have hle : (K_V : ℝ) * L₂ ≤ (K_V : ℝ) * L₂ + 2 * (K_V : ℝ) * C_η + 1 := by linarith
    calc (1 / (2 * ((K_V : ℝ) * L₂ + 2 * (K_V : ℝ) * C_η + 1))) * ((K_V : ℝ) * L₂)
        ≤ (1 / (2 * ((K_V : ℝ) * L₂ + 2 * (K_V : ℝ) * C_η + 1))) *
            ((K_V : ℝ) * L₂ + 2 * (K_V : ℝ) * C_η + 1) := by gcongr
      _ = 1 / 2 := by field_simp
  have hδ_c : 2 * δ * (K_V : ℝ) * C_η ≤ 1 / 2 := by
    dsimp [δ, α]
    have hle : 2 * (K_V : ℝ) * C_η ≤ (K_V : ℝ) * L₂ + 2 * (K_V : ℝ) * C_η + 1 := by linarith
    calc 2 * (1 / (2 * ((K_V : ℝ) * L₂ + 2 * (K_V : ℝ) * C_η + 1))) * (K_V : ℝ) * C_η
        = (1 / (2 * ((K_V : ℝ) * L₂ + 2 * (K_V : ℝ) * C_η + 1))) * (2 * (K_V : ℝ) * C_η) := by
          ring
      _ ≤ (1 / (2 * ((K_V : ℝ) * L₂ + 2 * (K_V : ℝ) * C_η + 1))) *
            ((K_V : ℝ) * L₂ + 2 * (K_V : ℝ) * C_η + 1) := by gcongr
      _ = 1 / 2 := by field_simp
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) (min T ((k : ℝ) * δ)), ∀ x : ℝ, w₁ t x = w₂ t x := by
    intro k
    induction k with
    | zero =>
      intro t ht x
      simp only [Nat.cast_zero, zero_mul, min_eq_right hT.le, mem_Icc] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      rw [hw₁_eq 0 (left_mem_Icc.mpr hT.le) x, hw₂_eq 0 (left_mem_Icc.mpr hT.le) x]
      simp only [charLine_self]
    | succ k ih =>
      let s : ℝ := min T ((k : ℝ) * δ)
      let tEnd : ℝ := min T (((k + 1 : ℕ) : ℝ) * δ)
      have hs_mem : s ∈ Icc (0 : ℝ) T :=
        ⟨le_min hT.le (mul_nonneg (Nat.cast_nonneg k) hδ.le), min_le_left _ _⟩
      have htEnd_mem : tEnd ∈ Icc (0 : ℝ) T :=
        ⟨le_min hT.le (mul_nonneg (Nat.cast_nonneg (k + 1)) hδ.le), min_le_left _ _⟩
      have hs_le_tEnd : s ≤ tEnd := by
        refine min_le_min le_rfl (mul_le_mul_of_nonneg_right ?_ hδ.le)
        exact_mod_cast Nat.le_succ k
      have htEnd_sub_s : tEnd - s ≤ δ := by
        rcases le_total T ((k : ℝ) * δ) with hTk | hTk
        · have hs_eq : s = T := min_eq_left hTk
          have ht_eq : tEnd = T := min_eq_left (hTk.trans (by
            refine mul_le_mul_of_nonneg_right ?_ hδ.le; exact_mod_cast Nat.le_succ k))
          rw [hs_eq, ht_eq, sub_self]; exact hδ.le
        · have hs_eq : s = (k : ℝ) * δ := min_eq_right hTk
          have hle : tEnd ≤ ((k + 1 : ℕ) : ℝ) * δ := min_le_right _ _
          have hsub : (((k + 1 : ℕ) : ℝ) * δ) - (k : ℝ) * δ = δ := by push_cast; ring
          linarith
      have hchar_s : ∀ y : ℝ, charLine V w₁ s y 0 = charLine V w₂ s y 0 := fun y ↦
        charLine_eq_of_eq_on_Icc hV_lip hw₁_cont hw₂_cont hw₁_sp hw₂_sp
          (fun τ hτ x ↦ ih τ hτ x) (right_mem_Icc.mpr hs_mem.1) (left_mem_Icc.mpr hs_mem.1) y
      let Sdiff : Set ℝ := { d : ℝ | ∃ τ ∈ Icc s tEnd, ∃ x : ℝ, |w₁ τ x - w₂ τ x| = d }
      have hS_ne : Sdiff.Nonempty := ⟨|w₁ s 0 - w₂ s 0|, s, left_mem_Icc.mpr hs_le_tEnd, 0, rfl⟩
      have hS_bdd : BddAbove Sdiff := ⟨M₁ + M₂, by
        rintro d ⟨τ, _, x, rfl⟩
        exact (abs_sub _ _).trans (add_le_add (hw₁_bd τ x) (hw₂_bd τ x))⟩
      let D : ℝ := sSup Sdiff
      have hD_bd : ∀ τ ∈ Icc s tEnd, ∀ x : ℝ, |w₁ τ x - w₂ τ x| ≤ D := fun τ hτ x ↦
        le_csSup hS_bdd ⟨τ, hτ, x, rfl⟩
      have hD_nn : 0 ≤ D := (abs_nonneg _).trans (hD_bd s (left_mem_Icc.mpr hs_le_tEnd) 0)
      have hchar_bd : ∀ τ ∈ Icc s tEnd, ∀ y : ℝ,
          |charLine V w₁ τ y 0 - charLine V w₂ τ y 0| ≤ 2 * δ * (K_V : ℝ) * D := by
        intro τ hτ y
        let z : ℝ := charLine V w₂ s y 0
        have hcomp₁ : charLine V w₁ τ y 0 = charLine V w₁ τ z s := by
          dsimp [z]; rw [← hchar_s y]
          exact (charLine_comp_of_lip hV_lip hw₁_cont hw₁_sp 0 s τ y).symm
        have hcomp₂ : charLine V w₂ τ y 0 = charLine V w₂ τ z s :=
          (charLine_comp_of_lip hV_lip hw₂_cont hw₂_sp 0 s τ y).symm
        rw [hcomp₁, hcomp₂]
        let γ₁ : ℝ → ℝ := fun r ↦ charLine V w₁ r z s
        let γ₂ : ℝ → ℝ := fun r ↦ charLine V w₂ r z s
        let err : ℝ → ℝ := fun r ↦ |γ₁ r - γ₂ r|
        have hγ₁_cont : Continuous γ₁ :=
          continuous_iff_continuousAt.mpr fun r ↦
            (charLine_hasDerivAt_of_lip hV_lip hw₁_cont hw₁_sp z s r).continuousAt
        have hγ₂_cont : Continuous γ₂ :=
          continuous_iff_continuousAt.mpr fun r ↦
            (charLine_hasDerivAt_of_lip hV_lip hw₂_cont hw₂_sp z s r).continuousAt
        have herr_cont : ContinuousOn err (Icc s τ) :=
          (continuous_abs.comp (hγ₁_cont.sub hγ₂_cont)).continuousOn
        obtain ⟨rMax, hrMax_mem, hrMax⟩ :=
          (isCompact_Icc (a := s) (b := τ)).exists_isMaxOn (nonempty_Icc.mpr hτ.1) herr_cont
        let E : ℝ := err rMax
        have hE_le : err τ ≤ E := hrMax (right_mem_Icc.mpr hτ.1)
        have hE_eq : E = |∫ r in s..rMax, (V (w₁ r (γ₁ r)) - V (w₂ r (γ₂ r)))| := by
          dsimp [E, err, γ₁, γ₂]
          rw [charLine_eq_integral_of_lip hV_lip hw₁_cont hw₁_sp rMax z s,
            charLine_eq_integral_of_lip hV_lip hw₂_cont hw₂_sp rMax z s]
          have hi₁ : IntervalIntegrable (fun r ↦ V (w₁ r (charLine V w₁ r z s))) volume s rMax :=
            ((hV_lip.continuous.comp
              (hw₁_cont.comp (continuous_id.prodMk hγ₁_cont))).continuousOn).intervalIntegrable
          have hi₂ : IntervalIntegrable (fun r ↦ V (w₂ r (charLine V w₂ r z s))) volume s rMax :=
            ((hV_lip.continuous.comp
              (hw₂_cont.comp (continuous_id.prodMk hγ₂_cont))).continuousOn).intervalIntegrable
          rw [show (z + ∫ r in s..rMax, V (w₁ r (charLine V w₁ r z s))) -
              (z + ∫ r in s..rMax, V (w₂ r (charLine V w₂ r z s))) =
              (∫ r in s..rMax, V (w₁ r (charLine V w₁ r z s))) -
              (∫ r in s..rMax, V (w₂ r (charLine V w₂ r z s))) by ring,
            ← intervalIntegral.integral_sub hi₁ hi₂]
        have hV_bd_on : ∀ r ∈ uIcc s rMax, ‖V (w₁ r (γ₁ r)) - V (w₂ r (γ₂ r))‖ ≤
            (K_V : ℝ) * (L₂ * E + D) := by
          intro r hr
          rw [uIcc_of_le hrMax_mem.1] at hr
          have hr_mem : r ∈ Icc s tEnd := ⟨hr.1, hr.2.trans (hrMax_mem.2.trans hτ.2)⟩
          rw [Real.norm_eq_abs]
          have hV := hV_lip.dist_le_mul (w₁ r (γ₁ r)) (w₂ r (γ₂ r))
          rw [Real.dist_eq, Real.dist_eq] at hV
          have hw_tri : |w₁ r (γ₁ r) - w₂ r (γ₂ r)| ≤ L₂ * E + D := by
            calc |w₁ r (γ₁ r) - w₂ r (γ₂ r)|
                ≤ |w₁ r (γ₁ r) - w₂ r (γ₁ r)| + |w₂ r (γ₁ r) - w₂ r (γ₂ r)| :=
                  abs_sub_le _ _ _
              _ ≤ D + L₂ * |γ₁ r - γ₂ r| :=
                  add_le_add (hD_bd r hr_mem (γ₁ r)) (hw₂_sp r (γ₁ r) (γ₂ r))
              _ ≤ D + L₂ * E := by
                  gcongr; exact hrMax ⟨hr.1, hr.2.trans hrMax_mem.2⟩
              _ = L₂ * E + D := by ring
          exact hV.trans (mul_le_mul_of_nonneg_left hw_tri K_V.coe_nonneg)
        have hE_int : E ≤ ((K_V : ℝ) * (L₂ * E + D)) * |rMax - s| := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
            (fun r hr ↦ hV_bd_on r (uIoc_subset_uIcc hr))
          rw [Real.norm_eq_abs] at hnorm
          exact hE_eq.trans_le hnorm
        have hrs_le : |rMax - s| ≤ δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hrMax_mem.1)]
          linarith [hrMax_mem.2, hτ.2, htEnd_sub_s]
        have hE_δ : E ≤ δ * ((K_V : ℝ) * L₂) * E + δ * (K_V : ℝ) * D := by
          have hnn : 0 ≤ (K_V : ℝ) * (L₂ * E + D) := by
            have hEnn : 0 ≤ E := abs_nonneg _
            positivity
          calc E ≤ ((K_V : ℝ) * (L₂ * E + D)) * |rMax - s| := hE_int
            _ ≤ ((K_V : ℝ) * (L₂ * E + D)) * δ := mul_le_mul_of_nonneg_left hrs_le hnn
            _ = δ * ((K_V : ℝ) * L₂) * E + δ * (K_V : ℝ) * D := by ring
        have hE_half : E ≤ (1 / 2 : ℝ) * E + δ * (K_V : ℝ) * D := by
          have hEnn : 0 ≤ E := abs_nonneg _
          calc E ≤ δ * ((K_V : ℝ) * L₂) * E + δ * (K_V : ℝ) * D := hE_δ
            _ ≤ (1 / 2 : ℝ) * E + δ * (K_V : ℝ) * D := by gcongr
        have hE_final : E ≤ 2 * δ * (K_V : ℝ) * D := by linarith
        exact hE_le.trans hE_final
      have hD_half : D ≤ (1 / 2 : ℝ) * D := by
        refine csSup_le hS_ne ?_
        rintro d ⟨τ, hτ, x, rfl⟩
        have hτ_Icc : τ ∈ Icc (0 : ℝ) T := ⟨hs_mem.1.trans hτ.1, hτ.2.trans htEnd_mem.2⟩
        rw [hw₁_eq τ hτ_Icc x, hw₂_eq τ hτ_Icc x]
        have hexp₂ := charLine_exp_bounds_of_lip hV_lip hw₂_cont hL₂ hw₂_sp τ 0
        have hexp₁ := charLine_exp_bounds_of_lip hV_lip hw₁_cont hL₁ hw₁_sp τ 0
        have hτ_mul : (K_V : ℝ) * L₂ * τ ≤ (K_V : ℝ) * L₂ * T :=
          mul_le_mul_of_nonneg_left hτ_Icc.2 hKL₂
        have hc_le : c ≤ Real.exp (-((K_V : ℝ) * L₂) * |τ - 0|) := by
          refine Real.exp_le_exp.mpr ?_; rw [sub_zero, abs_of_nonneg hτ_Icc.1]; linarith
        have hK_le : Real.exp (((K_V : ℝ) * L₂) * |τ - 0|) ≤ K := by
          refine Real.exp_le_exp.mpr ?_; rw [sub_zero, abs_of_nonneg hτ_Icc.1]; linarith
        have hg₂_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
            c * (y₂ - y₁) ≤ charLine V w₂ τ y₂ 0 - charLine V w₂ τ y₁ 0 := fun y₁ y₂ h12 ↦
          le_trans (mul_le_mul_of_nonneg_right hc_le (sub_nonneg.mpr h12)) (hexp₂.2 y₁ y₂ h12).1
        have hg₂_lip : LipschitzWith ⟨K, hK.le⟩ (fun y ↦ charLine V w₂ τ y 0) := by
          refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
          rw [Real.dist_eq, Real.dist_eq]
          rcases le_total y₁ y₂ with h12 | h21
          · have h := (hexp₂.2 y₁ y₂ h12).2
            have hnn : 0 ≤ charLine V w₂ τ y₂ 0 - charLine V w₂ τ y₁ 0 :=
              sub_nonneg.mpr (hexp₂.1.monotone h12)
            rw [abs_sub_comm (charLine V w₂ τ y₁ 0), abs_of_nonneg hnn, abs_sub_comm y₁,
              abs_of_nonneg (sub_nonneg.mpr h12)]
            exact h.trans (mul_le_mul_of_nonneg_right hK_le (sub_nonneg.mpr h12))
          · have h := (hexp₂.2 y₂ y₁ h21).2
            have hnn : 0 ≤ charLine V w₂ τ y₁ 0 - charLine V w₂ τ y₂ 0 :=
              sub_nonneg.mpr (hexp₂.1.monotone h21)
            rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr h21)]
            exact h.trans (mul_le_mul_of_nonneg_right hK_le (sub_nonneg.mpr h21))
        have hg₁_cont : Continuous (fun y ↦ charLine V w₁ τ y 0) :=
          (continuous_charLine_of_lip hV_lip hw₁_cont hw₁_sp hb₁_bd hL₁).comp
            (continuous_const.prodMk continuous_id)
        have hdiff_nn : 0 ≤ 2 * δ * (K_V : ℝ) * D := by positivity
        have hst := (hη.nonlocalConv_comp_lipschitz_and_diff_le hε hu₀_meas hu₀_bd).2 hc hg₂_lip
          hg₂_exp hexp₁.1 hg₁_cont hdiff_nn (hchar_bd τ hτ) x
        rw [abs_sub_comm] at hst
        calc |(∫ y : ℝ, nonlocalKernel ε η (x - charLine V w₁ τ y 0) * u₀ y) -
              (∫ y : ℝ, nonlocalKernel ε η (x - charLine V w₂ τ y 0) * u₀ y)|
            ≤ C_η * (2 * δ * (K_V : ℝ) * D) := hst
          _ = (2 * δ * (K_V : ℝ) * C_η) * D := by ring
          _ ≤ (1 / 2 : ℝ) * D := by gcongr
      have hD_zero : D = 0 := by linarith
      intro t ht x
      rcases le_or_gt t s with hle | hlt
      · exact ih t ⟨ht.1, hle⟩ x
      · have hle0 := hD_bd t ⟨hlt.le, ht.2⟩ x
        rw [hD_zero] at hle0
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))
  intro t ht x
  obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
  have hTk : T ≤ (k : ℝ) * δ := ((div_lt_iff₀ hδ).mp hk).le
  have ht_min : t ∈ Icc (0 : ℝ) (min T ((k : ℝ) * δ)) := by
    rw [min_eq_left hTk]; exact ht
  exact hstep k t ht_min x

end WeakUniquenessHelpers

section WeakUniquenessTheorems

/-- Any weak solution `u` of `\eqref{e:nlc}` agrees almost everywhere on `[0, ∞) × ℝ` (and on
a.e. positive time slice) with any global Lagrangian solution `(uStar, wStar)`, and its convolution
`nonlocalConv ε η (u t)` equals `wStar t` everywhere for a.e. `t > 0`. -/
theorem weakSolution_eq_of_lagrangian_rep {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V) (hV_anti : Antitone V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1)
    {uStar wStar : ℝ → ℝ → ℝ}
    (huStar_weak : IsWeakNonlocalLwrSolution ε V η u₀ uStar)
    (huStar_conv : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, nonlocalConv ε η (uStar t) x = wStar t x)
    (_hwStar_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ wStar t x ∧ wStar t x ≤ 1)
    {L_w M_V : ℝ} (_hLw : 0 ≤ L_w)
    (_hwStar_lip : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |wStar t₁ x₁ - wStar t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    {u : ℝ → ℝ → ℝ} (hu : IsWeakNonlocalLwrSolution ε V η u₀ u) :
    (∀ᵐ p ∂(volume.restrict (Ici (0 : ℝ) ×ˢ univ)), u p.1 p.2 = uStar p.1 p.2) ∧
    (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      u t =ᵐ[volume] uStar t ∧ ∀ x : ℝ, nonlocalConv ε η (u t) x = wStar t x) := by
  have _ := hV_anti
  have hslice_n : ∀ n : ℕ,
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) ((n : ℝ) + 1))),
        u t =ᵐ[volume] uStar t ∧ ∀ x : ℝ, nonlocalConv ε η (u t) x = wStar t x := by
    intro n
    let T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by positivity
    obtain ⟨M₁, L₁, Lt₁, _, w₁, hM₁, hL₁, hLt₁, _, hw₁_bd, hw₁_lip, hb₁_bd, hu₁_bd,
        hw₁_ae, hw₁_eq, _⟩ :=
      weakSolution_bounded_rep_and_char_eq hε hT hV_lip hη hu₀_meas hu₀_bd hu
    obtain ⟨M₂, L₂, Lt₂, M_b₂, w₂, hM₂, hL₂, hLt₂, hMb₂, hw₂_bd, hw₂_lip, hb₂_bd, hu₂_bd,
        hw₂_ae, hw₂_eq, _⟩ :=
      weakSolution_bounded_rep_and_char_eq hε hT hV_lip hη hu₀_meas hu₀_bd huStar_weak
    have hw₁_sp : ∀ τ x₁ x₂ : ℝ, |w₁ τ x₁ - w₁ τ x₂| ≤ L₁ * |x₁ - x₂| :=
      fun τ x₁ x₂ ↦ by simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw₁_lip τ τ x₁ x₂
    have hw₂_sp : ∀ τ x₁ x₂ : ℝ, |w₂ τ x₁ - w₂ τ x₂| ≤ L₂ * |x₁ - x₂| :=
      fun τ x₁ x₂ ↦ by simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw₂_lip τ τ x₁ x₂
    have hw₁_cont : Continuous (uncurry w₁) := continuous_of_joint_lip hL₁ hLt₁ hw₁_lip
    have hw₂_cont : Continuous (uncurry w₂) := continuous_of_joint_lip hL₂ hLt₂ hw₂_lip
    have hw₁_eq_w₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, w₁ t x = w₂ t x :=
      char_kernel_fixed_point_unique hε hT hV_lip hη hu₀_meas hu₀_bd
        hw₁_cont hw₂_cont hL₁ hL₂ hw₁_sp hw₂_sp hw₁_bd hw₂_bd hb₁_bd hb₂_bd hw₁_eq hw₂_eq
    let b₂ : ℝ → ℝ → ℝ := fun t x ↦ V (w₂ t x)
    have hb₂_cont : Continuous (uncurry b₂) := hV_lip.continuous.comp hw₂_cont
    let L_b₂ : ℝ := (K_V : ℝ) * L₂
    have hLb₂_nn : 0 ≤ L_b₂ := mul_nonneg K_V.coe_nonneg hL₂
    have hb₂_lip : ∀ t x₁ x₂ : ℝ, |b₂ t x₁ - b₂ t x₂| ≤ L_b₂ * |x₁ - x₂| := fun t x₁ x₂ ↦ by
      dsimp [b₂]
      have hV := hV_lip.dist_le_mul (w₂ t x₁) (w₂ t x₂)
      rw [Real.dist_eq, Real.dist_eq] at hV
      exact (hV.trans (mul_le_mul_of_nonneg_left (hw₂_sp t x₁ x₂) K_V.coe_nonneg)).trans_eq
        (by ring)
    have hb₁_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        ∀ x : ℝ, V (nonlocalConv ε η (u t) x) = b₂ t x := by
      filter_upwards [hw₁_ae, ae_restrict_mem measurableSet_Ioo] with t hwt ht x
      dsimp [b₂]
      rw [← hwt x, hw₁_eq_w₂ t (Ioo_subset_Icc_self ht) x]
    have hb₂_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        ∀ x : ℝ, V (nonlocalConv ε η (uStar t) x) = b₂ t x := by
      filter_upwards [hw₂_ae] with t hwt x
      dsimp [b₂]
      rw [← hwt x]
    let ρ : ℝ → ℝ → ℝ := fun t x ↦ u t x - uStar t x
    have hρ_meas : AEStronglyMeasurable (uncurry ρ) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) := by
      have heq : uncurry ρ = uncurry u - uncurry uStar := by ext ⟨t, x⟩; rfl
      rw [heq]
      exact hu.aestronglyMeasurable.sub huStar_weak.aestronglyMeasurable
    have hρ_bd : ∀ᵐ p ∂(volume.restrict (Icc 0 T ×ˢ univ)), |ρ p.1 p.2| ≤ M₁ + M₂ := by
      filter_upwards [hu₁_bd, hu₂_bd] with p hp1 hp2
      dsimp [ρ]
      exact (abs_sub _ _).trans (add_le_add hp1 hp2)
    have hρ_weak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Iio T ×ˢ univ →
        (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, ρ t x *
          (deriv (fun s ↦ φ (s, x)) t + b₂ t x * deriv (fun y ↦ φ (t, y)) x)) = 0 :=
      fun φ hφ hsupp hsub_T ↦
        linearTransport_diff_weak_eq hT hb₂_cont hMb₂ hb₂_bd
          hu.aestronglyMeasurable huStar_weak.aestronglyMeasurable hM₁ hM₂
          hu₁_bd hu₂_bd hb₁_ae hb₂_ae φ hφ hsupp hsub_T
          (hu.weak_eq hφ hsupp) (huStar_weak.weak_eq hφ hsupp)
    have hρ_zero := linearTransport_ae_eq_zero_slices hT hb₂_cont hb₂_bd hLb₂_nn hb₂_lip
      hρ_meas hρ_bd hρ_weak
    filter_upwards [hρ_zero, hw₁_ae, hw₂_ae, ae_restrict_mem measurableSet_Ioo] with
        t hρt hw1t hw2t ht
    refine ⟨hρt.mono fun x hx ↦ sub_eq_zero.mp hx, fun x ↦ ?_⟩
    have hcc := Ioo_subset_Icc_self ht
    rw [← hw1t x, hw₁_eq_w₂ t hcc x, hw2t x, huStar_conv t hcc.1 x]
  have hIoi : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      u t =ᵐ[volume] uStar t ∧ ∀ x : ℝ, nonlocalConv ε η (u t) x = wStar t x := by
    have hcov : (Ioi (0 : ℝ)) = ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) := by
      ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
      exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt t; ⟨n, ht, by linarith⟩, fun ⟨_, h⟩ ↦ h.1⟩
    rw [hcov, ae_restrict_iUnion_iff]
    exact hslice_n
  refine ⟨?_, hIoi⟩
  have hzero_slice : volume.restrict ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
    refine Measure.restrict_eq_zero.mpr ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hIci_sub : volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ≤
      volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    have heq : Ici (0 : ℝ) ×ˢ (univ : Set ℝ) = ({(0 : ℝ)} ×ˢ univ) ∪ (Ioi (0 : ℝ) ×ˢ univ) := by
      ext ⟨t, x⟩
      simp only [mem_prod, mem_Ici, mem_univ, and_true, mem_union, mem_singleton_iff, mem_Ioi]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    rw [heq]
    calc volume.restrict (({(0 : ℝ)} ×ˢ univ) ∪ (Ioi (0 : ℝ) ×ˢ univ))
        ≤ volume.restrict ({(0 : ℝ)} ×ˢ univ) + volume.restrict (Ioi (0 : ℝ) ×ˢ univ) :=
          Measure.restrict_union_le _ _
      _ = volume.restrict (Ioi (0 : ℝ) ×ˢ univ) := by rw [hzero_slice, zero_add]
  refine ae_mono hIci_sub ?_
  have hsub_ici : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ⊆ Ici (0 : ℝ) ×ˢ univ :=
    prod_mono Ioi_subset_Ici_self Subset.rfl
  have hdiff_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2 - uStar p.1 p.2)
      (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) := by
    have heq : (fun p : ℝ × ℝ ↦ u p.1 p.2 - uStar p.1 p.2) = uncurry u - uncurry uStar := rfl
    rw [heq]
    exact (hu.aestronglyMeasurable.sub huStar_weak.aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hsub_ici le_rfl)
  let dMk : ℝ × ℝ → ℝ := hdiff_meas.mk (fun p ↦ u p.1 p.2 - uStar p.1 p.2)
  have hd_eq :
      (fun p : ℝ × ℝ ↦ u p.1 p.2 - uStar p.1 p.2) =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)]
        dMk := hdiff_meas.ae_eq_mk
  have hvol_ioi : (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hd_eq_prod :
      (fun p : ℝ × ℝ ↦ u p.1 p.2 - uStar p.1 p.2) =ᵐ[(volume.restrict (Ioi (0 : ℝ))).prod volume]
        dMk := by
    have h0 := hd_eq
    rwa [hvol_ioi] at h0
  have hd_prod : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), dMk p = 0 := by
    have hset : MeasurableSet { p : ℝ × ℝ | dMk p = 0 } :=
      hdiff_meas.stronglyMeasurable_mk.measurable (measurableSet_singleton (0 : ℝ))
    rw [Measure.ae_prod_iff_ae_ae hset]
    have hslice_mk := Measure.ae_ae_of_ae_prod hd_eq_prod
    filter_upwards [hIoi, hslice_mk] with t ht hmk
    filter_upwards [ht.1, hmk] with x hux hmkx
    rw [← hmkx, hux, sub_self]
  have hd_prod_res : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ univ)), dMk p = 0 := by
    rwa [hvol_ioi]
  filter_upwards [hd_eq, hd_prod_res] with p hp1 hp2
  exact sub_eq_zero.mp (hp1.trans hp2)

/-- Uniqueness almost everywhere of weak solutions to `\eqref{e:nlc}` for fixed initial datum
`u₀`. -/
theorem weakSolution_uniqueness {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V) (hV_anti : Antitone V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1)
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsWeakNonlocalLwrSolution ε V η u₀ u₁)
    (hu₂ : IsWeakNonlocalLwrSolution ε V η u₀ u₂) :
    (∀ᵐ p ∂(volume.restrict (Ici (0 : ℝ) ×ˢ univ)), u₁ p.1 p.2 = u₂ p.1 p.2) ∧
    (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      u₁ t =ᵐ[volume] u₂ t ∧
        ∀ x : ℝ, nonlocalConv ε η (u₁ t) x = nonlocalConv ε η (u₂ t) x) := by
  obtain ⟨uStar, wStar, huStar_weak, _, huStar_conv, hwStar_bd, hwStar_lip, _⟩ :=
    exists_global_weak_lagrangian_solution hε hV_lip hV_anti hη hu₀_meas hu₀_bd
  have hLw : 0 ≤ 8 * kernelBound η / ε :=
    div_nonneg (mul_nonneg (by norm_num) (kernelBound_nonneg η)) hε.le
  obtain ⟨hprod₁, hslice₁⟩ := weakSolution_eq_of_lagrangian_rep hε hV_lip hV_anti hη hu₀_meas
    hu₀_bd huStar_weak huStar_conv hwStar_bd hLw hwStar_lip hu₁
  obtain ⟨hprod₂, hslice₂⟩ := weakSolution_eq_of_lagrangian_rep hε hV_lip hV_anti hη hu₀_meas
    hu₀_bd huStar_weak huStar_conv hwStar_bd hLw hwStar_lip hu₂
  refine ⟨?_, ?_⟩
  · filter_upwards [hprod₁, hprod₂] with p hp1 hp2
    exact hp1.trans hp2.symm
  · filter_upwards [hslice₁, hslice₂] with t ht1 ht2
    refine ⟨ht1.1.trans ht2.1.symm, fun x ↦ (ht1.2 x).trans (ht2.2 x).symm⟩

/-- Canonical global weak Lagrangian solution `(uStar, wStar)` of `\eqref{e:nlc}` together with its
maximum principle (`\eqref{e:mp2}`, `\eqref{e:mp}`), Lipschitz regularity, characteristic
representation, and uniqueness identification for arbitrary weak solutions. -/
theorem exists_unique_weak_lagrangian_solution {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} (hV : IsAdmissibleVelocity V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1) :
    ∃ uStar wStar : ℝ → ℝ → ℝ,
      IsWeakNonlocalLwrSolution ε V η u₀ uStar ∧
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂volume, 0 ≤ uStar t x ∧ uStar t x ≤ 1) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, nonlocalConv ε η (uStar t) x = wStar t x) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ wStar t x ∧ wStar t x ≤ 1) ∧
      (∀ x : ℝ, wStar 0 x = nonlocalConv ε η u₀ x) ∧
      (∃ L_w M_V : ℝ, 0 ≤ L_w ∧ 0 ≤ M_V ∧
        ∀ t₁ t₂ x₁ x₂ : ℝ, |wStar t₁ x₁ - wStar t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|)) ∧
      (∀ u : ℝ → ℝ → ℝ, IsWeakNonlocalLwrSolution ε V η u₀ u →
        (∀ᵐ p ∂(volume.restrict (Ici (0 : ℝ) ×ˢ univ)), u p.1 p.2 = uStar p.1 p.2) ∧
        (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          u t =ᵐ[volume] uStar t ∧ ∀ x : ℝ, nonlocalConv ε η (u t) x = wStar t x)) := by
  obtain ⟨K_V, hV_lip⟩ := hV.exists_lipschitzWith
  obtain ⟨uStar, wStar, huStar_meas, huStar_props, hwStar_bd, hwStar_lip, _, hw₀_eq, _,
      hX_time, _, _⟩ :=
    exists_global_lagrangian_solution hε hV_lip hV.antitone hη hu₀_meas hu₀_bd
  let L_w : ℝ := 8 * kernelBound η / ε
  let M_V : ℝ := picardVelBound V K_V
  have hLw : 0 ≤ L_w := div_nonneg (mul_nonneg (by norm_num) (kernelBound_nonneg η)) hε.le
  have hMV : 0 ≤ M_V := by dsimp [M_V]; rw [picardVelBound_def]; positivity
  have hV_bd : ∀ τ : ℝ, 0 ≤ τ → ∀ x : ℝ, |V (wStar τ x)| ≤ M_V := fun τ hτ x ↦ by
    have h01 := hwStar_bd τ hτ x
    have hV := hV_lip.dist_le_mul (wStar τ x) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg h01.1] at hV
    calc |V (wStar τ x)| = |(V (wStar τ x) - V 0) + V 0| := by ring_nf
      _ ≤ |V (wStar τ x) - V 0| + |V 0| := abs_add_le _ _
      _ ≤ (K_V : ℝ) * 1 + |V 0| := by
          gcongr; exact hV.trans (by nlinarith [K_V.coe_nonneg])
      _ ≤ M_V := by dsimp [M_V]; rw [picardVelBound_def]; linarith [K_V.coe_nonneg]
  have huStar_weak : IsWeakNonlocalLwrSolution ε V η u₀ uStar :=
    lagrangian_isWeakNonlocalLwrSolution hε hV_lip hη hu₀_meas hu₀_bd hLw
      huStar_meas huStar_props hV_bd hwStar_lip hX_time
  refine ⟨uStar, wStar, huStar_weak, fun t ht ↦ (huStar_props t ht).2.1,
    fun t ht ↦ (huStar_props t ht).2.2.1, hwStar_bd, hw₀_eq, ⟨L_w, M_V, hLw, hMV, hwStar_lip⟩, ?_⟩
  intro u hu
  exact weakSolution_eq_of_lagrangian_rep hε hV_lip hV.antitone hη hu₀_meas hu₀_bd
    huStar_weak (fun t ht ↦ (huStar_props t ht).2.2.1) hwStar_bd hLw hwStar_lip hu

end WeakUniquenessTheorems

end Papers.arxiv_2311_14528
