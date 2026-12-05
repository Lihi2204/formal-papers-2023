module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Papers.arxiv_2301_07106.Defs
public import Papers.arxiv_2301_07106.Approximation

import Papers.arxiv_2301_07106.RiemannLebesgue
import Papers.arxiv_2301_07106.Sequences
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pointwise Everywhere Fourier Inversion for Non-Oscillatory Functions of Very Moderate Decrease

This module formalizes the pointwise everywhere Fourier inversion theorem
for non-oscillatory `C³(ℝ)` functions of very moderate decrease with bounded derivatives through
order `3`, together with a reusable `L²`-convergence-plus-decay inversion helper
`inversion_of_ae_l2_of_decay`.

## Main declarations

* `continuous_bochnerFourierInv`: continuity of `MeasureTheory.bochnerFourierInv g` for
  integrable `g : ℝ → ℂ`.
* `integrable_of_ae_memLp_two_of_decay`: any function `h : ℝ → ℂ` that agrees a.e. with a
  function in `L²(ℝ; ℂ)` and satisfies `‖h k‖ ≤ G / |k|²` for `|k| > R` is integrable on `ℝ`.
* `memLp_two_ofReal_complex_of_memLp_two`: complexification preserves `L²` membership for
  continuous real functions.
* `approxSeq_memLp_two_ofReal_complex`, `norm_sq_approxSeq_sub_le`, `tendsto_approxSeq_toLp`:
  `L²(ℝ; ℂ)` membership, quantitative `O(1 / m)` error bound, and convergence of the `C³` compactly
  supported approximating sequence `approxSeq f`.
* `inversion_of_ae_l2_of_decay`: reusable Plancherel + decay bridge yielding integrability
  and pointwise everywhere inversion `(f x : ℂ) = MeasureTheory.bochnerFourierInv h x`.
* `inversion`: pointwise everywhere Fourier inversion, together with
  `Integrable h` and `(f x : ℂ) = MeasureTheory.bochnerFourierInv h x`.

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{inversion}`: `inversion`.

## Formalization Notes

None (uses `approx1` under `IsVeryModerateDecrease` from `Papers.arxiv_2301_07106.Approximation`).
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology FourierTransform InnerProductSpace

namespace Papers.arxiv_2301_07106

/-! ### Continuity of the inverse Bochner--Fourier transform and reusable `L²` bridge -/

/-- The inverse Bochner--Fourier transform `bochnerFourierInv g` of any integrable function
`g : ℝ → ℂ` is continuous on `ℝ`. -/
theorem continuous_bochnerFourierInv {g : ℝ → ℂ} (hg : Integrable g) :
    Continuous (MeasureTheory.bochnerFourierInv g) := by
  have hcont_four : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) hg
  have heq : MeasureTheory.bochnerFourierInv g =
      fun x : ℝ ↦ ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
        𝓕 g ((2 * Real.pi)⁻¹ • (-x)) := by
    ext x
    rw [MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg,
      MeasureTheory.bochnerFourier_eq_smul_fourier, Module.finrank_self]
    norm_num
  rw [heq]
  exact ((hcont_four.comp (continuous_neg.const_smul (2 * Real.pi)⁻¹)).const_smul
    ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ))

private lemma integrable_compl_Icc_of_bound_div_sq {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h volume) {R G : ℝ} (hR : 1 ≤ R) (hG : 0 ≤ G)
    (hbd : ∀ k : ℝ, R < |k| → ‖h k‖ ≤ G / |k| ^ 2) :
    IntegrableOn h (Set.Icc (-R) R)ᶜ volume := by
  have hdom : IntegrableOn (fun k : ℝ ↦ (2 * G) * (1 + k ^ 2)⁻¹) (Set.Icc (-R) R)ᶜ volume :=
    (integrable_inv_one_add_sq.const_mul (2 * G)).integrableOn
  refine hdom.mono' hm.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with k hk
  have hRk : R < |k| := by
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk | hk
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl hk)
  have h1k : 1 < |k| := lt_of_le_of_lt hR hRk
  have hk_sq_pos : 0 < k ^ 2 := sq_pos_iff.mpr (abs_pos.mp (zero_lt_one.trans h1k))
  have h1_lt_sq : 1 < k ^ 2 := by
    have : 1 < |k| ^ 2 := one_lt_pow₀ h1k (by norm_num)
    simpa [sq_abs] using this
  have hle : G / |k| ^ 2 ≤ (2 * G) * (1 + k ^ 2)⁻¹ := by
    rw [div_eq_mul_inv, mul_comm (2 : ℝ) G, mul_assoc, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ hG
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hk_sq_pos (by positivity)]
    linarith [h1_lt_sq]
  refine (hbd k hRk).trans ?_
  have hnn : 0 ≤ (2 * G) * (1 + k ^ 2)⁻¹ := by positivity
  simpa [Real.norm_of_nonneg hnn] using hle

/-- If `h : ℝ → ℂ` agrees a.e. with a function `h₀` in `L²(ℝ; ℂ)` and satisfies `‖h k‖ ≤ G / |k|²`
for `R < |k|`, then `h` is integrable on `ℝ`. -/
theorem integrable_of_ae_memLp_two_of_decay {h h₀ : ℝ → ℂ} (h₀_lp : MemLp h₀ 2)
    (hae : h =ᵐ[volume] h₀) (hm : AEStronglyMeasurable h volume)
    {R G : ℝ} (hR : 1 ≤ R) (hG : 0 ≤ G) (hbd : ∀ k : ℝ, R < |k| → ‖h k‖ ≤ G / |k| ^ 2) :
    Integrable h := by
  have hint_Icc : IntegrableOn h (Set.Icc (-R) R) volume := by
    have h0_mem : MemLp h₀ 1 (volume.restrict (Set.Icc (-R) R)) := by
      have : IsFiniteMeasure (volume.restrict (Set.Icc (-R) R)) :=
        ⟨by simp [Real.volume_Icc]⟩
      exact (h₀_lp.restrict (Set.Icc (-R) R)).mono_exponent one_le_two
    have h0_Icc : IntegrableOn h₀ (Set.Icc (-R) R) volume := memLp_one_iff_integrable.mp h0_mem
    exact IntegrableOn.congr_fun_ae h0_Icc (ae_restrict_of_ae hae.symm)
  have hint_compl := integrable_compl_Icc_of_bound_div_sq hm hR hG hbd
  have hunion : Set.Icc (-R) R ∪ (Set.Icc (-R) R)ᶜ = Set.univ := Set.union_compl_self _
  rw [← integrableOn_univ, ← hunion]
  exact hint_Icc.union hint_compl

/-- Complexifying a real `L²` continuous function preserves `L²` membership. -/
theorem memLp_two_ofReal_complex_of_memLp_two {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf₂ : MemLp f 2) : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 := by
  have hc : Continuous (fun x : ℝ ↦ (f x : ℂ)) := Complex.continuous_ofReal.comp hf_cont
  have hsq : Integrable (fun x : ℝ ↦ ‖(f x : ℂ)‖ ^ 2) := by
    have h1 := (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mp hf₂
    simpa [Complex.norm_real] using h1
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr hsq

/-- Reusable inversion bridge: if `f : ℝ → ℝ` is continuous and in `L²`, `h : ℝ → ℂ` agrees a.e.
with `bochnerPlancherelEquiv ℝ ℂ (toLp f)` and satisfies `‖h k‖ ≤ G / |k|²` for `R < |k|`, then
`h ∈ L¹(ℝ; ℂ)` and `(f x : ℂ) = bochnerFourierInv h x` for every `x : ℝ`. -/
theorem inversion_of_ae_l2_of_decay {f : ℝ → ℝ} (hf_cont : Continuous f) (hf₂ : MemLp f 2)
    {h : ℝ → ℂ} (hm : AEStronglyMeasurable h volume)
    (hae : h =ᵐ[volume]
      (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
        ((memLp_two_ofReal_complex_of_memLp_two hf_cont hf₂).toLp
          (fun x : ℝ ↦ (f x : ℂ)))))
    {R G : ℝ} (hR : 1 ≤ R) (hG : 0 ≤ G) (hbd : ∀ k : ℝ, R < |k| → ‖h k‖ ≤ G / |k| ^ 2) :
    Integrable h ∧ ∀ x : ℝ, (f x : ℂ) = MeasureTheory.bochnerFourierInv h x := by
  have hfC_cont : Continuous (fun x : ℝ ↦ (f x : ℂ)) := Complex.continuous_ofReal.comp hf_cont
  have hfC₂ : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 :=
    memLp_two_ofReal_complex_of_memLp_two hf_cont hf₂
  let Ff : Lp (α := ℝ) ℂ 2 volume :=
    MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ (hfC₂.toLp (fun x ↦ (f x : ℂ)))
  have hFf_lp : MemLp (⇑Ff : ℝ → ℂ) 2 := Lp.memLp Ff
  have hint_h : Integrable h := integrable_of_ae_memLp_two_of_decay hFf_lp hae hm hR hG hbd
  have h_mem₂ : MemLp h 2 := hFf_lp.ae_eq hae.symm
  have h_toLp : h_mem₂.toLp h = Ff :=
    Lp.ext_iff.mpr (h_mem₂.coeFn_toLp.trans hae)
  have hsymm_eq :
      (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm (h_mem₂.toLp h) =
        hfC₂.toLp (fun x : ℝ ↦ (f x : ℂ)) := by
    rw [h_toLp]
    exact (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm_apply_apply _
  have hae_inv1 :
      (⇑((MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm (h_mem₂.toLp h)) : ℝ → ℂ) =ᵐ[volume]
        MeasureTheory.bochnerFourierInv h :=
    hint_h.coeFn_bochnerPlancherelEquiv_symm_toLp h_mem₂
  have hae_inv2 :
      (⇑((MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm (h_mem₂.toLp h)) : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ ↦ (f x : ℂ) := by
    rw [hsymm_eq]
    exact hfC₂.coeFn_toLp
  have hae_fx : (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] MeasureTheory.bochnerFourierInv h :=
    hae_inv2.symm.trans hae_inv1
  have hfun_eq : (fun x : ℝ ↦ (f x : ℂ)) = MeasureTheory.bochnerFourierInv h :=
    Measure.eq_of_ae_eq hae_fx hfC_cont (continuous_bochnerFourierInv hint_h)
  exact ⟨hint_h, fun x ↦ congrFun hfun_eq x⟩

/-! ### Main inversion theorem -/

private lemma integral_Iic_inv_sq {R : ℝ} (hR : 0 < R) :
    ∫ x in Set.Iic (-R), x⁻¹ ^ 2 = R⁻¹ := by
  have hval : ∫ x in Set.Ioi R, x ^ (-2 : ℝ) = -R ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) :=
    integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hR
  have hneg : ∫ x in Set.Iic (-R), x⁻¹ ^ 2 = ∫ x in Set.Ici R, x⁻¹ ^ 2 := by
    have hmeas : ∫ x in Set.Iic (-R), x⁻¹ ^ 2 =
        ∫ x : ℝ, (Set.Iic (-R)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) x :=
      (integral_indicator measurableSet_Iic).symm
    have href : ∫ x : ℝ, (Set.Iic (-R)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) x =
        ∫ x : ℝ, (Set.Iic (-R)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) (-x) :=
      (integral_neg_eq_self _ _).symm
    rw [hmeas, href, (integral_indicator measurableSet_Ici).symm]
    congr 1
    ext x
    by_cases hx : R ≤ x
    · have hmem : -x ∈ Set.Iic (-R) := neg_le_neg hx
      simp [Set.indicator_of_mem (Set.mem_Ici.mpr hx), Set.indicator_of_mem hmem]
    · have hnmem : -x ∉ Set.Iic (-R) := fun h ↦ hx (neg_le_neg_iff.mp h)
      simp [Set.indicator_of_notMem (show x ∉ Set.Ici R from hx), Set.indicator_of_notMem hnmem]
  have hIci_eq : ∫ x in Set.Ici R, x⁻¹ ^ 2 = ∫ x in Set.Ioi R, x ^ (-2 : ℝ) := by
    rw [integral_Ici_eq_integral_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hR.trans (Set.mem_Ioi.mp hx)
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
    norm_num
  rw [hneg, hIci_eq, hval]
  have hrw : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [hrw, Real.rpow_neg_one]
  ring

private lemma integral_Ioi_inv_sq {R : ℝ} (hR : 0 < R) :
    ∫ x in Set.Ioi R, x⁻¹ ^ 2 = R⁻¹ := by
  have hval : ∫ x in Set.Ioi R, x ^ (-2 : ℝ) = -R ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) :=
    integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hR
  have heq : ∫ x in Set.Ioi R, x⁻¹ ^ 2 = ∫ x in Set.Ioi R, x ^ (-2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hR.trans (Set.mem_Ioi.mp hx)
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
    norm_num
  rw [heq, hval]
  have hrw : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [hrw, Real.rpow_neg_one]
  ring

/-- Each term `approxSeq f m` (`1 ≤ m`) of the approximating sequence belongs to `L²(ℝ; ℂ)`. -/
theorem approxSeq_memLp_two_ofReal_complex {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hf0 : ∃ B₀ : ℝ, ∀ x : ℝ, |f x| ≤ B₀)
    (hf1 : ∃ B₁ : ℝ, ∀ x : ℝ, |iteratedDeriv 1 f x| ≤ B₁)
    (hf2 : ∃ B₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ B₂)
    (hf3 : ∃ B₃ : ℝ, ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ B₃)
    {m : ℕ} (hm : 1 ≤ m) :
    MemLp (fun x : ℝ ↦ (approxSeq f m x : ℂ)) 2 := by
  have hseq := approxSeq_isApproxSeq hf hf0 hf1 hf2 hf3
  have hc : Continuous (fun x : ℝ ↦ (approxSeq f m x : ℂ)) :=
    Complex.continuous_ofReal.comp (hseq.continuous hm)
  have hint := hseq.integrable_ofReal_complex hm
  obtain ⟨C, hC, htail⟩ := hseq.2.2.1
  let R : ℝ := (m : ℝ) + 1 / (m : ℝ)
  have hR1 : 1 < R := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpos : 0 < 1 / (m : ℝ) := by positivity
    dsimp [R]; linarith
  have hbdd : ∃ M : ℝ, ∀ x : ℝ, |approxSeq f m x| ≤ M := by
    obtain ⟨M₀, hM₀⟩ :=
      isCompact_Icc.bddAbove_image (hseq.continuous hm).abs.continuousOn
    refine ⟨max M₀ C, fun x ↦ ?_⟩
    by_cases hx : R < |x|
    · have h1x : 1 < |x| := hR1.trans hx
      have hsq : 1 < |x| ^ 2 := one_lt_pow₀ h1x (by norm_num)
      refine (htail m hm x hx).trans ?_
      have hdiv : C / |x| ^ 2 ≤ C :=
        div_le_self hC.le hsq.le
      exact hdiv.trans (le_max_right M₀ C)
    · push Not at hx
      exact (hM₀ ⟨x, abs_le.mp hx, rfl⟩).trans (le_max_left M₀ C)
  obtain ⟨M, hM⟩ := hbdd
  have hsq : Integrable (fun x : ℝ ↦ ‖(approxSeq f m x : ℂ)‖ ^ 2) := by
    refine (hint.norm.const_mul M).mono'
      (hc.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr hsq

private lemma norm_sq_toLp_eq_integral {g : ℝ → ℂ} (hg₂ : MemLp g 2) :
    ‖hg₂.toLp g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖hg₂.toLp g‖ ^ 2 = RCLike.re ⟪hg₂.toLp g, hg₂.toLp g⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (hg₂.toLp g)).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  have hae : (fun x : ℝ ↦ RCLike.re ⟪(hg₂.toLp g) x, (hg₂.toLp g) x⟫_ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ‖g x‖ ^ 2 := by
    filter_upwards [hg₂.coeFn_toLp] with x hx
    rw [hx]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (g x)
  exact integral_congr_ae hae

/-- Quantitative `O(1 / n)` bound on the squared `L²(ℝ; ℂ)` approximation error
`‖approxSeq f n - f‖_{L²} ^ 2` for `n ≥ 1`. -/
theorem norm_sq_approxSeq_sub_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hf_vmd : IsVeryModerateDecrease f)
    (hf0 : ∃ B₀ : ℝ, ∀ x : ℝ, |f x| ≤ B₀)
    (hf1 : ∃ B₁ : ℝ, ∀ x : ℝ, |iteratedDeriv 1 f x| ≤ B₁)
    (hf2 : ∃ B₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ B₂)
    (hf3 : ∃ B₃ : ℝ, ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ B₃) :
    ∃ M_const > 0, ∀ n : ℕ, (hm : 1 ≤ n) →
      ‖(approxSeq_memLp_two_ofReal_complex hf hf0 hf1 hf2 hf3 hm).toLp
          (fun x : ℝ ↦ (approxSeq f n x : ℂ)) -
        hf_vmd.memLp_two_ofReal_complex.toLp (fun x : ℝ ↦ (f x : ℂ))‖ ^ 2 ≤
          M_const / (n : ℝ) := by
  have hseq := approxSeq_isApproxSeq hf hf0 hf1 hf2 hf3
  obtain ⟨Cf, _, hbound_f⟩ := hf_vmd.exists_bound
  obtain ⟨_, hagree, ⟨Cs, hCs, htail_s⟩, _⟩ := hseq
  obtain ⟨B₀, hB₀⟩ := hf0
  obtain ⟨B₁, hB₁⟩ := hf1
  obtain ⟨B₂, hB₂⟩ := hf2
  obtain ⟨B₃, hB₃⟩ := hf3
  let hfC₂ := hf_vmd.memLp_two_ofReal_complex
  let C_tail : ℝ := 2 * Cf ^ 2 + 2 * Cs ^ 2
  let M_sup : ℝ :=
    (35 * max 0 B₀ + 15 * max 0 B₁ + (5 / 2) * max 0 B₂ + (1 / 6) * max 0 B₃ + 1) + max 0 B₀
  let M_const : ℝ := 2 * C_tail + 2 * (2 * M_sup ^ 2) + 1
  refine ⟨M_const, by positivity, fun n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hg₂ := approxSeq_memLp_two_ofReal_complex hf ⟨B₀, hB₀⟩ ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ ⟨B₃, hB₃⟩ hn1
  let gC : ℝ → ℂ := fun x ↦ (approxSeq f n x : ℂ)
  let fC : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hdiff₂ : MemLp (gC - fC) 2 := hg₂.sub hfC₂
  have hdiff_sq_int : Integrable (fun x : ℝ ↦ ‖(gC - fC) x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hdiff₂.aestronglyMeasurable).mp hdiff₂
  have hnorm_sq : ‖hg₂.toLp gC - hfC₂.toLp fC‖ ^ 2 = ∫ x : ℝ, ‖(gC - fC) x‖ ^ 2 := by
    rw [← MemLp.toLp_sub hg₂ hfC₂]
    exact norm_sq_toLp_eq_integral hdiff₂
  let R : ℝ := (n : ℝ) + 1 / (n : ℝ)
  have hR_pos : 0 < R := by positivity
  have hn_le_R : (n : ℝ) ≤ R := by dsimp [R]; linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  have hsupp_zero : ∫ x in Set.Ioc (-(n : ℝ)) (n : ℝ), ‖(gC - fC) x‖ ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have heq : approxSeq f n x = f x := hagree n hn1 x (Set.Ioc_subset_Icc_self hx)
    simp [gC, fC, heq]
  have hsplit_full : ∫ x : ℝ, ‖(gC - fC) x‖ ^ 2 =
      ∫ x in (Set.Ioc (-(n : ℝ)) (n : ℝ))ᶜ, ‖(gC - fC) x‖ ^ 2 := by
    rw [← integral_add_compl (measurableSet_Ioc (a := -(n : ℝ)) (b := (n : ℝ))) hdiff_sq_int,
      hsupp_zero, zero_add]
  have hint_piece : ∀ s : Set ℝ, IntegrableOn (fun x : ℝ ↦ ‖(gC - fC) x‖ ^ 2) s volume := fun s ↦
    hdiff_sq_int.integrableOn
  have hcompl_eq : (Set.Ioc (-(n : ℝ)) (n : ℝ))ᶜ = Set.Iic (-(n : ℝ)) ∪ Set.Ioi (n : ℝ) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi,
      not_and_or, not_lt, not_le]
  have hIic_eq : Set.Iic (-(n : ℝ)) = Set.Iic (-R) ∪ Set.Ioc (-R) (-(n : ℝ)) := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]; constructor
    · intro hx; by_cases h : x ≤ -R
      · exact Or.inl h
      · exact Or.inr ⟨lt_of_not_ge h, hx⟩
    · rintro (hx | hx)
      · exact hx.trans (by linarith)
      · exact hx.2
  have hIoi_eq : Set.Ioi (n : ℝ) = Set.Ioc (n : ℝ) R ∪ Set.Ioi R := by
    ext x; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Ioc]; constructor
    · intro hx; by_cases h : x ≤ R
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (hx | hx)
      · exact hx.1
      · exact lt_of_le_of_lt hn_le_R hx
  have hsplit1 : ∫ x in (Set.Ioc (-(n : ℝ)) (n : ℝ))ᶜ, ‖(gC - fC) x‖ ^ 2 =
      (∫ x in Set.Iic (-(n : ℝ)), ‖(gC - fC) x‖ ^ 2) +
        ∫ x in Set.Ioi (n : ℝ), ‖(gC - fC) x‖ ^ 2 := by
    rw [hcompl_eq]
    exact setIntegral_union (Set.disjoint_iff_forall_ne.mpr fun a ha b hb hab ↦ by
      rw [hab] at ha; linarith [Set.mem_Iic.mp ha, Set.mem_Ioi.mp hb])
      measurableSet_Ioi (hint_piece _) (hint_piece _)
  have hsplit_left : ∫ x in Set.Iic (-(n : ℝ)), ‖(gC - fC) x‖ ^ 2 =
      (∫ x in Set.Iic (-R), ‖(gC - fC) x‖ ^ 2) +
        ∫ x in Set.Ioc (-R) (-(n : ℝ)), ‖(gC - fC) x‖ ^ 2 := by
    rw [hIic_eq]
    exact setIntegral_union (Set.disjoint_iff_forall_ne.mpr fun a ha b hb hab ↦ by
      rw [hab] at ha; exact absurd (Set.mem_Iic.mp ha) (not_le.mpr (Set.mem_Ioc.mp hb).1))
      measurableSet_Ioc (hint_piece _) (hint_piece _)
  have hsplit_right : ∫ x in Set.Ioi (n : ℝ), ‖(gC - fC) x‖ ^ 2 =
      (∫ x in Set.Ioc (n : ℝ) R, ‖(gC - fC) x‖ ^ 2) +
        ∫ x in Set.Ioi R, ‖(gC - fC) x‖ ^ 2 := by
    rw [hIoi_eq]
    exact setIntegral_union (Set.disjoint_iff_forall_ne.mpr fun a ha b hb hab ↦ by
      rw [hab] at ha; exact absurd (Set.mem_Ioc.mp ha).2 (not_le.mpr (Set.mem_Ioi.mp hb)))
      measurableSet_Ioi (hint_piece _) (hint_piece _)
  have hC_tail_nn : 0 ≤ C_tail := by positivity
  have hint_inv_Iic : IntegrableOn (fun x : ℝ ↦ C_tail * (x⁻¹ ^ 2)) (Set.Iic (-R)) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hR_pos
    have hm1 : IntegrableOn (fun x : ℝ ↦ x⁻¹ ^ 2) (Set.Ici R) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      have hx_pos : 0 < x := hR_pos.trans (Set.mem_Ioi.mp hx)
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
      norm_num
    have heq : (fun x : ℝ ↦ (Set.Iic (-R)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) (-x)) =
        (Set.Ici R).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) := by
      ext x
      by_cases hx : R ≤ x
      · have hnx : -x ∈ Set.Iic (-R) := Set.mem_Iic.mpr (neg_le_neg hx)
        simp [Set.indicator_of_mem (Set.mem_Ici.mpr hx), Set.indicator_of_mem hnx]
      · have hnx : -x ∉ Set.Iic (-R) := fun h ↦ hx (neg_le_neg_iff.mp (Set.mem_Iic.mp h))
        simp [Set.indicator_of_notMem (show x ∉ Set.Ici R from hx), Set.indicator_of_notMem hnx]
    have hint_pos : Integrable ((Set.Ici R).indicator (fun y : ℝ ↦ y⁻¹ ^ 2)) :=
      (integrable_indicator_iff measurableSet_Ici).mpr hm1
    rw [← heq] at hint_pos
    have hI : Integrable (fun x : ℝ ↦ (Set.Iic (-R)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) x) := by
      simpa using hint_pos.comp_neg
    exact ((integrable_indicator_iff measurableSet_Iic).mp hI).const_mul C_tail
  have hint_inv_Ioi : IntegrableOn (fun x : ℝ ↦ C_tail * (x⁻¹ ^ 2)) (Set.Ioi R) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hR_pos
    have h2 : IntegrableOn (fun x : ℝ ↦ x⁻¹ ^ 2) (Set.Ioi R) volume := by
      refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      have hx_pos : 0 < x := hR_pos.trans (Set.mem_Ioi.mp hx)
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
      norm_num
    exact h2.const_mul C_tail
  have htail_pt : ∀ x : ℝ, R < |x| → ‖(gC - fC) x‖ ^ 2 ≤ C_tail * (x⁻¹ ^ 2) := by
    intro x hx
    have h1x : 1 < |x| := by
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have : 1 < R := by dsimp [R]; linarith [show 0 < 1 / (n : ℝ) by positivity]
      exact this.trans hx
    have hsq_x : 1 < |x| ^ 2 := one_lt_pow₀ h1x (by norm_num)
    have hgx : |approxSeq f n x| ≤ Cs / |x| := by
      calc |approxSeq f n x| ≤ Cs / |x| ^ 2 := htail_s n hn1 x hx
        _ ≤ Cs / |x| := by
          refine div_le_div_of_nonneg_left hCs.le (zero_lt_one.trans h1x) ?_
          nlinarith
    have hfx : |f x| ≤ Cf / |x| := hbound_f x h1x
    have hnorm_eq : ‖(gC - fC) x‖ = |approxSeq f n x - f x| := by
      dsimp [gC, fC]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    calc |approxSeq f n x - f x| ^ 2 ≤ (|approxSeq f n x| + |f x|) ^ 2 := by
          gcongr; exact abs_sub _ _
      _ ≤ 2 * |approxSeq f n x| ^ 2 + 2 * |f x| ^ 2 := by
          nlinarith [sq_nonneg (|approxSeq f n x| - |f x|)]
      _ ≤ 2 * (Cs / |x|) ^ 2 + 2 * (Cf / |x|) ^ 2 := by gcongr
      _ = C_tail * (x⁻¹ ^ 2) := by
          dsimp [C_tail]
          rw [div_pow, div_pow, sq_abs, inv_pow]
          ring
  have hbd_Iic : ∫ x in Set.Iic (-R), ‖(gC - fC) x‖ ^ 2 ≤ C_tail / (n : ℝ) := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic]
    refine (setIntegral_mono_on (hint_piece (Set.Iio (-R)))
      (hint_inv_Iic.mono_set Set.Iio_subset_Iic_self) measurableSet_Iio fun x hx ↦ ?_).trans ?_
    · refine htail_pt x ?_
      have hx_neg : x < 0 := lt_of_lt_of_le (Set.mem_Iio.mp hx) (by linarith)
      rw [abs_of_neg hx_neg]
      linarith [Set.mem_Iio.mp hx]
    · rw [setIntegral_congr_set Iio_ae_eq_Iic, integral_const_mul, integral_Iic_inv_sq hR_pos,
        ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hC_tail_nn hn_pos hn_le_R
  have hbd_Ioi : ∫ x in Set.Ioi R, ‖(gC - fC) x‖ ^ 2 ≤ C_tail / (n : ℝ) := by
    refine (setIntegral_mono_on (hint_piece (Set.Ioi R)) hint_inv_Ioi measurableSet_Ioi
      fun x hx ↦ ?_).trans ?_
    · exact htail_pt x (lt_of_lt_of_le (Set.mem_Ioi.mp hx) (le_abs_self x))
    · rw [integral_const_mul, integral_Ioi_inv_sq hR_pos, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hC_tail_nn hn_pos hn_le_R
  have hpt_M_sup : ∀ x : ℝ, ‖(gC - fC) x‖ ^ 2 ≤ M_sup ^ 2 := fun x ↦ by
    have hg := approxSeq_abs_le hf hB₀ hB₁ hB₂ hB₃ hn1 x
    have hf_x : |f x| ≤ max 0 B₀ := (hB₀ x).trans (le_max_right _ _)
    have hnorm : ‖(gC - fC) x‖ = |approxSeq f n x - f x| := by
      dsimp [gC, fC]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hab : |approxSeq f n x - f x| ≤ M_sup := by
      have h1 : |approxSeq f n x - f x| ≤ |approxSeq f n x| + |f x| := abs_sub _ _
      dsimp [M_sup]
      linarith
    have hab_nn : 0 ≤ |approxSeq f n x - f x| := abs_nonneg _
    have hM_nn : 0 ≤ M_sup := le_trans hab_nn hab
    exact sq_le_sq' (by linarith) hab
  have hbd_stripR : ∫ x in Set.Ioc (n : ℝ) R, ‖(gC - fC) x‖ ^ 2 ≤ M_sup ^ 2 / (n : ℝ) := by
    have heq : ∫ x in Set.Ioc (n : ℝ) R, ‖(gC - fC) x‖ ^ 2 =
        ∫ x in (n : ℝ)..R, ‖(gC - fC) x‖ ^ 2 := (intervalIntegral.integral_of_le hn_le_R).symm
    rw [heq]
    have h1 := intervalIntegral.integral_mono_on hn_le_R
      (hdiff_sq_int.intervalIntegrable) (intervalIntegrable_const) fun x _ ↦ hpt_M_sup x
    rw [intervalIntegral.integral_const (M_sup ^ 2), smul_eq_mul] at h1
    refine h1.trans_eq ?_
    dsimp [R]
    ring
  have hbd_stripL : ∫ x in Set.Ioc (-R) (-(n : ℝ)), ‖(gC - fC) x‖ ^ 2 ≤ M_sup ^ 2 / (n : ℝ) := by
    have heq : ∫ x in Set.Ioc (-R) (-(n : ℝ)), ‖(gC - fC) x‖ ^ 2 =
        ∫ x in (-R)..(-(n : ℝ)), ‖(gC - fC) x‖ ^ 2 :=
      (intervalIntegral.integral_of_le (by linarith [hn_le_R])).symm
    rw [heq]
    calc ∫ x in (-R)..(-(n : ℝ)), ‖(gC - fC) x‖ ^ 2
        ≤ ∫ _ in (-R)..(-(n : ℝ)), M_sup ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith [hn_le_R])
            (hdiff_sq_int.intervalIntegrable) intervalIntegrable_const fun x _ ↦ hpt_M_sup x
      _ = (-(n : ℝ) - (-R)) * M_sup ^ 2 := by
          rw [intervalIntegral.integral_const (M_sup ^ 2), smul_eq_mul]
      _ = M_sup ^ 2 / (n : ℝ) := by dsimp [R]; ring
  calc ‖hg₂.toLp gC - hfC₂.toLp fC‖ ^ 2 =
        ((∫ x in Set.Iic (-R), ‖(gC - fC) x‖ ^ 2) +
          ∫ x in Set.Ioc (-R) (-(n : ℝ)), ‖(gC - fC) x‖ ^ 2) +
        ((∫ x in Set.Ioc (n : ℝ) R, ‖(gC - fC) x‖ ^ 2) +
          ∫ x in Set.Ioi R, ‖(gC - fC) x‖ ^ 2) := by
        rw [hnorm_sq, hsplit_full, hsplit1, hsplit_left, hsplit_right]
    _ ≤ (C_tail / (n : ℝ) + M_sup ^ 2 / (n : ℝ)) +
          (M_sup ^ 2 / (n : ℝ) + C_tail / (n : ℝ)) := by gcongr
    _ = (2 * C_tail + 2 * M_sup ^ 2) / (n : ℝ) := by ring
    _ ≤ M_const / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have : 0 ≤ M_sup ^ 2 := sq_nonneg _
        dsimp [M_const]
        linarith

/-- The approximating sequence `approxSeq f (m + 1)` converges to `f` in `L²(ℝ; ℂ)`. -/
theorem tendsto_approxSeq_toLp {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hf_vmd : IsVeryModerateDecrease f)
    (hf0 : ∃ B₀ : ℝ, ∀ x : ℝ, |f x| ≤ B₀)
    (hf1 : ∃ B₁ : ℝ, ∀ x : ℝ, |iteratedDeriv 1 f x| ≤ B₁)
    (hf2 : ∃ B₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ B₂)
    (hf3 : ∃ B₃ : ℝ, ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ B₃) :
    Tendsto
      (fun m : ℕ ↦ (approxSeq_memLp_two_ofReal_complex hf hf0 hf1 hf2 hf3
        (by omega : 1 ≤ m + 1)).toLp (fun x : ℝ ↦ (approxSeq f (m + 1) x : ℂ)))
      atTop
      (𝓝 (hf_vmd.memLp_two_ofReal_complex.toLp (fun x : ℝ ↦ (f x : ℂ)))) := by
  obtain ⟨M_const, _, hbd⟩ := norm_sq_approxSeq_sub_le hf hf_vmd hf0 hf1 hf2 hf3
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M_const / ε ^ 2)
  refine ⟨N₀, fun m hm ↦ ?_⟩
  let n : ℕ := m + 1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_gt : M_const / ε ^ 2 < (n : ℝ) := by
    have h1 : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : (m : ℝ) < (n : ℝ) := by dsimp [n]; push_cast; linarith
    exact hN₀.trans (h1.trans_lt h2)
  have hsq_lt : ‖(approxSeq_memLp_two_ofReal_complex hf hf0 hf1 hf2 hf3 hn1).toLp
      (fun x : ℝ ↦ (approxSeq f n x : ℂ)) -
      hf_vmd.memLp_two_ofReal_complex.toLp (fun x : ℝ ↦ (f x : ℂ))‖ ^ 2 < ε ^ 2 := by
    refine (hbd n hn1).trans_lt ?_
    rw [div_lt_iff₀ hn_pos]
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn_gt
    linarith
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

/-- **Lemma `inversion`** (`main.tex`):
if `f ∈ C³(ℝ)` is non-oscillatory of very moderate decrease, with `deriv f` non-oscillatory and of
very moderate decrease, and with `f, f', f'', f'''` bounded, then `improperFourier f` belongs to
`L¹(ℝ; ℂ)` (hence is integrable) and `(f x : ℂ) = bochnerFourierInv (improperFourier f) x`
holds for every `x : ℝ`. -/
theorem inversion {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 3 f)
    (hf_vmd : IsVeryModerateDecrease f) (hf'_vmd : IsVeryModerateDecrease (deriv f))
    (hf_no : IsNonOscillatory f) (hf'_no : IsNonOscillatory (deriv f))
    (hf0 : ∃ B₀ : ℝ, ∀ x : ℝ, |f x| ≤ B₀)
    (hf1 : ∃ B₁ : ℝ, ∀ x : ℝ, |iteratedDeriv 1 f x| ≤ B₁)
    (hf2 : ∃ B₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ B₂)
    (hf3 : ∃ B₃ : ℝ, ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ B₃) :
    Integrable (fun k : ℝ ↦ improperFourier (fun x : ℝ ↦ (f x : ℂ)) k) ∧
      ∀ x : ℝ, (f x : ℂ) =
        MeasureTheory.bochnerFourierInv
          (fun k : ℝ ↦ improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) x := by
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by norm_num)
  obtain ⟨_, _, ⟨G, hG, hdecay⟩⟩ := riemannlebesgue5 hf_diff hf_vmd hf'_vmd hf_no hf'_no
  have hseq : IsApproxSeq f (approxSeq f) := approxSeq_isApproxSeq hf_cd hf0 hf1 hf2 hf3
  have hcont_ne :
      ContinuousOn (fun k : ℝ ↦ improperFourier (fun x : ℝ ↦ (f x : ℂ)) k) {k : ℝ | k ≠ 0} :=
    continuousOn_improperFourier_ne_zero hf_vmd hf_no.isEventuallyMonotone
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ ↦ improperFourier (fun x : ℝ ↦ (f x : ℂ)) k) volume := by
    have hopen : IsOpen {k : ℝ | k ≠ 0} := isOpen_ne
    have hm_on : AEStronglyMeasurable
        (fun k : ℝ ↦ improperFourier (fun x : ℝ ↦ (f x : ℂ)) k)
        (volume.restrict {k : ℝ | k ≠ 0}) :=
      hcont_ne.aestronglyMeasurable hopen.measurableSet
    have hcompl : volume ({k : ℝ | k ≠ 0}ᶜ : Set ℝ) = 0 := by
      have : ({k : ℝ | k ≠ 0}ᶜ : Set ℝ) = {0} := by ext k; simp
      rw [this, Real.volume_singleton]
    have hae_mem : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ {k : ℝ | k ≠ 0} := by
      rw [ae_iff]
      exact hcompl
    have h_eq : (volume.restrict {k : ℝ | k ≠ 0}) = volume :=
      Measure.restrict_eq_self_of_ae_mem hae_mem
    rwa [h_eq] at hm_on
  let U := MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
  let fLp : Lp (α := ℝ) ℂ 2 volume :=
    (hf_vmd.memLp_two_ofReal_complex).toLp (fun x : ℝ ↦ (f x : ℂ))
  let gLp : ℕ → Lp (α := ℝ) ℂ 2 volume := fun m ↦
    (approxSeq_memLp_two_ofReal_complex hf_cd hf0 hf1 hf2 hf3
      (by omega : 1 ≤ m + 1)).toLp (fun x : ℝ ↦ (approxSeq f (m + 1) x : ℂ))
  have hg_tend : Tendsto gLp atTop (𝓝 fLp) :=
    tendsto_approxSeq_toLp hf_cd hf_vmd hf0 hf1 hf2 hf3
  have hUg_tend : Tendsto (fun m : ℕ ↦ U (gLp m)) atTop (𝓝 (U fLp)) :=
    (U.continuous.tendsto fLp).comp hg_tend
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hUg_tend).exists_seq_tendsto_ae
  have hae_Ug : ∀ m : ℕ,
      (⇑(U (gLp m)) : ℝ → ℂ) =ᵐ[volume]
        MeasureTheory.bochnerFourier (fun x : ℝ ↦ (approxSeq f (m + 1) x : ℂ)) := fun m ↦
    (hseq.integrable_ofReal_complex (by omega : 1 ≤ m + 1)).coeFn_bochnerPlancherelEquiv_toLp _
  have hae_all : ∀ᵐ k ∂(volume : Measure ℝ), ∀ m : ℕ,
      (⇑(U (gLp m)) : ℝ → ℂ) k =
        MeasureTheory.bochnerFourier (fun x : ℝ ↦ (approxSeq f (m + 1) x : ℂ)) k :=
    ae_all_iff.mpr hae_Ug
  have hae_ne : ∀ᵐ k ∂(volume : Measure ℝ), k ≠ 0 := by
    rw [ae_iff]
    have heq0 : {k : ℝ | ¬ k ≠ 0} = ({0} : Set ℝ) := by ext k; simp
    rw [heq0, Real.volume_singleton]
  have hae_lim : (fun k : ℝ ↦ improperFourier (fun x : ℝ ↦ (f x : ℂ)) k) =ᵐ[volume]
      (⇑(U fLp) : ℝ → ℂ) := by
    filter_upwards [hns_ae, hae_all, hae_ne] with k hk_tend hk_eq hk_ne
    have hpt := (sequences hf_vmd hf_no hseq).2.1 k hk_ne
    have hpt_sub : Tendsto
        (fun i : ℕ ↦ MeasureTheory.bochnerFourier
          (fun x : ℝ ↦ (approxSeq f (ns i + 1) x : ℂ)) k)
        atTop (𝓝 (improperFourier (fun x : ℝ ↦ (f x : ℂ)) k)) := by
      have hshift : Tendsto (fun i : ℕ ↦ ns i + 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N ↦ by
          obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hns.tendsto_atTop N
          exact ⟨M, fun i hi ↦ (hM i hi).trans (Nat.le_succ _)⟩
      exact hpt.comp hshift
    have hk_eq_sub : (fun i : ℕ ↦ (⇑(U (gLp (ns i))) : ℝ → ℂ) k) =
        fun i : ℕ ↦ MeasureTheory.bochnerFourier
          (fun x : ℝ ↦ (approxSeq f (ns i + 1) x : ℂ)) k := by
      ext i
      exact hk_eq (ns i)
    rw [hk_eq_sub] at hk_tend
    exact tendsto_nhds_unique hpt_sub hk_tend
  have hmem_eq :
      (memLp_two_ofReal_complex_of_memLp_two hf_cd.continuous hf_vmd.memLp_two).toLp
        (fun x : ℝ ↦ (f x : ℂ)) =
      hf_vmd.memLp_two_ofReal_complex.toLp (fun x : ℝ ↦ (f x : ℂ)) := rfl
  have hae_fin : (fun k : ℝ ↦ improperFourier (fun x : ℝ ↦ (f x : ℂ)) k) =ᵐ[volume]
      (⇑(MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
        ((memLp_two_ofReal_complex_of_memLp_two hf_cd.continuous hf_vmd.memLp_two).toLp
          (fun x : ℝ ↦ (f x : ℂ)))) : ℝ → ℂ) := by
    simpa [U, fLp, hmem_eq] using hae_lim
  exact inversion_of_ae_l2_of_decay hf_cd.continuous hf_vmd.memLp_two hmeas hae_fin
    (R := 1) (G := G) le_rfl hG.le fun k hk ↦ hdecay k (abs_pos.mp (zero_lt_one.trans hk))

end Papers.arxiv_2301_07106
