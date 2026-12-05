module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04144.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Interval Continuity, Trigonometric Linear Independence, and Compact $L^p$ Helpers

This module establishes continuity-based almost-everywhere vanishing criteria on intervals and
rectangles, linear independence of complex exponentials and real sine/cosine families on open and
closed intervals via Vandermonde determinants, two-dimensional trigonometric basis uniqueness, and
compact-interval $L^p$ membership helpers used in Section 3 (Proposition 2) and Section 4
(Examples 1–4) of Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.04144v1`) under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2305.04144».ae_eq_zero_of_continuousOn_Ioo`,
  `Papers.«arxiv-2305.04144».ae_eq_zero_of_continuousOn_Ioo_prod`,
  `Papers.«arxiv-2305.04144».ae_eq_zero_of_continuousOn_Icc`,
  `Papers.«arxiv-2305.04144».ae_eq_zero_of_continuousOn_Icc_prod`: upgrading Lebesgue-almost-
  everywhere vanishing to pointwise vanishing for continuous functions on intervals and products.
* `Papers.«arxiv-2305.04144».linearIndependent_cexp_on_Ioo`,
  `Papers.«arxiv-2305.04144».linearIndependent_cexp_I_mul_on_Ioo`,
  `Papers.«arxiv-2305.04144».linearIndependent_sin_cos_on_Ioo`: Vandermonde proofs of linear
  independence of exponential and trigonometric systems on nonempty open intervals `(α, β)`.
* `Papers.«arxiv-2305.04144».eq_zero_of_ae_sum_sin_cos_eq_zero_on_Icc`,
  `Papers.«arxiv-2305.04144».eq_zero_of_ae_sin_cos_eq_zero_on_Icc`,
  `Papers.«arxiv-2305.04144».eq_zero_of_ae_prod_sin_cos_eq_zero_on_Icc`,
  `Papers.«arxiv-2305.04144».eq_zero_of_ae_prod_sum_sin_cos_eq_zero_on_Icc`: 1D and 2D
  almost-everywhere trigonometric coefficient extraction on `[α, β]` and `[α₁, β₁] × [α₂, β₂]`.
* `Papers.«arxiv-2305.04144».memLp_of_continuousOn_Icc`,
  `Papers.«arxiv-2305.04144».memLp_indicator_of_continuousOn_Icc`,
  `Papers.«arxiv-2305.04144».memLp_indicator_mul_of_continuousOn_Icc`: $L^p$ membership for
  continuous functions and compact-interval indicators across $0 \le p \le \infty$.

## Source correspondence

* Section 3 (`\label{PropositionCommutatorZeroFourSequenceCond}`) and Section 4
  (`\label{SecRepreBothLIExample}`): interval continuity, trigonometric basis linear independence,
  and compact-interval $L^p$ membership tools.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2305_04144

section IntervalLinearIndependence

/-- A function continuous on `(α, β)` that vanishes Lebesgue-almost everywhere on `(α, β)`
vanishes identically on `(α, β)`. -/
theorem ae_eq_zero_of_continuousOn_Ioo {E : Type*} [NormedAddCommGroup E]
    {α β : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Set.Ioo α β))
    (hae : f =ᵐ[volume.restrict (Set.Ioo α β)] 0) :
    ∀ t ∈ Set.Ioo α β, f t = 0 := by
  have hopen : IsOpen (Set.Ioo α β ∩ f ⁻¹' ({0}ᶜ)) :=
    hf.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
  have hae' : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo α β → f x = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp hae
  have hzero : (volume : Measure ℝ) (Set.Ioo α β ∩ f ⁻¹' ({0}ᶜ)) = 0 := by
    have hset : (Set.Ioo α β ∩ f ⁻¹' ({0}ᶜ)) = {x | ¬ (x ∈ Set.Ioo α β → f x = 0)} := by
      ext x; simp [not_imp, and_assoc]
    rw [hset]
    exact ae_iff.mp hae'
  have hempty : Set.Ioo α β ∩ f ⁻¹' ({0}ᶜ) = ∅ :=
    (hopen.measure_eq_zero_iff (volume : Measure ℝ)).mp hzero
  intro t ht
  by_contra hft
  exact Set.eq_empty_iff_forall_notMem.mp hempty t ⟨ht, hft⟩

/-- Two-dimensional interval continuity: a function continuous on `(α₁, β₁) × (α₂, β₂)` that
vanishes a.e. in `s` for a.e. `t` vanishes everywhere on `(α₁, β₁) × (α₂, β₂)`. -/
theorem ae_eq_zero_of_continuousOn_Ioo_prod {E : Type*} [NormedAddCommGroup E]
    {α₁ β₁ α₂ β₂ : ℝ} {F : ℝ → ℝ → E}
    (hF : ContinuousOn (Function.uncurry F) (Set.Ioo α₁ β₁ ×ˢ Set.Ioo α₂ β₂))
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo α₁ β₁),
      ∀ᵐ s ∂volume.restrict (Set.Ioo α₂ β₂), F t s = 0) :
    ∀ t ∈ Set.Ioo α₁ β₁, ∀ s ∈ Set.Ioo α₂ β₂, F t s = 0 := by
  have h1 : ∀ᵐ t ∂volume.restrict (Set.Ioo α₁ β₁), ∀ s ∈ Set.Ioo α₂ β₂, F t s = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with t ht hts
    have hcont_s : ContinuousOn (F t) (Set.Ioo α₂ β₂) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨ht, hs⟩
    exact ae_eq_zero_of_continuousOn_Ioo hcont_s hts
  intro t ht s hs
  have hcont_t : ContinuousOn (fun x ↦ F x s) (Set.Ioo α₁ β₁) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, hs⟩
  exact ae_eq_zero_of_continuousOn_Ioo hcont_t (h1.mono fun x hx ↦ hx s hs) t ht

private theorem eq_zero_on_Icc_of_eq_zero_on_Ioo {E : Type*} [NormedAddCommGroup E]
    {α β : ℝ} (hαβ : α < β) {f : ℝ → E} (hf : ContinuousOn f (Set.Icc α β))
    (hIoo : ∀ x ∈ Set.Ioo α β, f x = 0) :
    ∀ t ∈ Set.Icc α β, f t = 0 := by
  have hclosed : IsClosed (Set.Icc α β ∩ f ⁻¹' {0}) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub : Set.Ioo α β ⊆ Set.Icc α β ∩ f ⁻¹' {0} :=
    fun x hx ↦ ⟨Set.Ioo_subset_Icc_self hx, hIoo x hx⟩
  intro t ht
  exact (hclosed.closure_subset_iff.mpr hsub (closure_Ioo hαβ.ne ▸ ht)).2

/-- A function continuous on a non-degenerate closed interval `[α, β]` (`α < β`) that vanishes
Lebesgue-almost everywhere on `[α, β]` vanishes identically on `[α, β]`. -/
theorem ae_eq_zero_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {α β : ℝ} (hαβ : α < β) {f : ℝ → E} (hf : ContinuousOn f (Set.Icc α β))
    (hae : f =ᵐ[volume.restrict (Set.Icc α β)] 0) :
    ∀ t ∈ Set.Icc α β, f t = 0 :=
  eq_zero_on_Icc_of_eq_zero_on_Ioo hαβ hf <|
    ae_eq_zero_of_continuousOn_Ioo (hf.mono Set.Ioo_subset_Icc_self)
      (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self hae)

/-- Two-dimensional closed-interval continuity: a function continuous on `[α₁, β₁] × [α₂, β₂]`
(`α₁ < β₁`, `α₂ < β₂`) that vanishes a.e. in `s` for a.e. `t` vanishes identically on
`[α₁, β₁] × [α₂, β₂]`. -/
theorem ae_eq_zero_of_continuousOn_Icc_prod {E : Type*} [NormedAddCommGroup E]
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ < β₁) (h2 : α₂ < β₂) {F : ℝ → ℝ → E}
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc α₁ β₁ ×ˢ Set.Icc α₂ β₂))
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc α₁ β₁),
      ∀ᵐ s ∂volume.restrict (Set.Icc α₂ β₂), F t s = 0) :
    ∀ t ∈ Set.Icc α₁ β₁, ∀ s ∈ Set.Icc α₂ β₂, F t s = 0 := by
  have hae' : ∀ᵐ t ∂volume.restrict (Set.Ioo α₁ β₁),
      ∀ᵐ s ∂volume.restrict (Set.Ioo α₂ β₂), F t s = 0 :=
    (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self hae).mono fun _ ht ↦
      ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self ht
  have hIoo := ae_eq_zero_of_continuousOn_Ioo_prod
    (hF.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)) hae'
  have hleft : ∀ t ∈ Set.Ioo α₁ β₁, ∀ s ∈ Set.Icc α₂ β₂, F t s = 0 := by
    intro t ht
    have hcont_s : ContinuousOn (F t) (Set.Icc α₂ β₂) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
        ⟨Set.Ioo_subset_Icc_self ht, hs⟩
    exact eq_zero_on_Icc_of_eq_zero_on_Ioo h2 hcont_s (hIoo t ht)
  intro t ht s hs
  have hcont_t : ContinuousOn (fun x ↦ F x s) (Set.Icc α₁ β₁) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, hs⟩
  exact eq_zero_on_Icc_of_eq_zero_on_Ioo h1 hcont_t (fun x hx ↦ hleft x hx s hs) t ht

/-- Complex exponential functions `t ↦ Complex.exp (ω i * t)` with distinct frequencies `ω i : ℂ`
are `ℂ`-linearly independent on any nonempty open interval `(α, β)`. -/
theorem linearIndependent_cexp_on_Ioo {ι : Type*} {α β : ℝ} (hαβ : α < β)
    {ω : ι → ℂ} (hω : Function.Injective ω) :
    LinearIndependent ℂ (fun i : ι ↦ fun t : Set.Ioo α β ↦ Complex.exp (ω i * ((t : ℝ) : ℂ))) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  set n : ℕ := s.card
  set e : Fin n ≃ s := (finCongr (Fintype.card_coe s)).symm.trans (Fintype.equivFin s).symm
  set M : ℝ := (∑ j : Fin n, ‖ω (e j).1‖) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  set h : ℝ := min ((β - α) / (n + 1)) (Real.pi / M)
  have h1_pos : 0 < (β - α) / (n + 1) := div_pos (sub_pos.mpr hαβ) (by positivity)
  have h2_pos : 0 < Real.pi / M := div_pos Real.pi_pos hM_pos
  have hh_pos : 0 < h := lt_min h1_pos h2_pos
  have hh_le1 : h ≤ (β - α) / (n + 1) := min_le_left _ _
  have hh_le2 : h ≤ Real.pi / M := min_le_right _ _
  let tval : Fin n → ℝ := fun k ↦ α + ((k : ℝ) + 1) * h
  have htmem : ∀ k : Fin n, tval k ∈ Set.Ioo α β := by
    intro k
    refine ⟨lt_add_of_pos_right α (mul_pos (by positivity) hh_pos), ?_⟩
    have hk_le : ((k : ℝ) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hmul1 : ((k : ℝ) + 1) * h ≤ (n : ℝ) * ((β - α) / (n + 1)) :=
      mul_le_mul hk_le hh_le1 hh_pos.le (Nat.cast_nonneg n)
    have hmul2 : (n : ℝ) * ((β - α) / (n + 1)) < ((n : ℝ) + 1) * ((β - α) / (n + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one (n : ℝ)) h1_pos
    have hmul3 : ((n : ℝ) + 1) * ((β - α) / (n + 1)) = β - α :=
      mul_div_cancel₀ (β - α) (by positivity)
    linarith
  let tpt : Fin n → Set.Ioo α β := fun k ↦ ⟨tval k, htmem k⟩
  let f : Fin n → ℂ := fun j ↦ Complex.exp (ω (e j).1 * (h : ℂ))
  let v : Fin n → ℂ := fun j ↦ g (e j).1 * Complex.exp (ω (e j).1 * ((α + h : ℝ) : ℂ))
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hfj
    by_contra hj12
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hfj
    have hdiff : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) =
        (ω (e j₁).1 - ω (e j₂).1) * (h : ℂ) := by
      linear_combination -hm
    have hnorm_lhs : ‖(2 : ℂ) * Real.pi * Complex.I * (m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
    have hnorm_rhs : ‖(ω (e j₁).1 - ω (e j₂).1) * (h : ℂ)‖ =
        ‖ω (e j₁).1 - ω (e j₂).1‖ * h := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos]
    have hsum2 : ‖ω (e j₁).1‖ + ‖ω (e j₂).1‖ ≤ ∑ j : Fin n, ‖ω (e j).1‖ := by
      rw [← Finset.sum_pair hj12 (f := fun j : Fin n ↦ ‖ω (e j).1‖)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ norm_nonneg _
    have hω_lt : ‖ω (e j₁).1 - ω (e j₂).1‖ < M :=
      (norm_sub_le _ _).trans_lt (hsum2.trans_lt (lt_add_one _))
    have hlt_pi : 2 * Real.pi * |(m : ℝ)| < Real.pi := by
      calc 2 * Real.pi * |(m : ℝ)|
          = ‖(2 : ℂ) * Real.pi * Complex.I * (m : ℂ)‖ := hnorm_lhs.symm
        _ = ‖(ω (e j₁).1 - ω (e j₂).1) * (h : ℂ)‖ := congrArg norm hdiff
        _ = ‖ω (e j₁).1 - ω (e j₂).1‖ * h := hnorm_rhs
        _ ≤ ‖ω (e j₁).1 - ω (e j₂).1‖ * (Real.pi / M) :=
            mul_le_mul_of_nonneg_left hh_le2 (norm_nonneg _)
        _ < M * (Real.pi / M) := mul_lt_mul_of_pos_right hω_lt h2_pos
        _ = Real.pi := mul_div_cancel₀ Real.pi hM_pos.ne'
    have hm_abs : |(m : ℝ)| < 1 / 2 := by nlinarith [Real.pi_pos]
    have hm0 : m = 0 := by
      by_contra hm_ne
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      linarith
    rw [hm0, Int.cast_zero, mul_zero, zero_eq_mul] at hdiff
    rcases hdiff with hω_eq | hh_zero
    · exact hj12 (e.injective (Subtype.ext (hω (sub_eq_zero.mp hω_eq))))
    · exact hh_pos.ne' (Complex.ofReal_eq_zero.mp hh_zero)
  have hv_sum : ∀ k : Fin n, (∑ j : Fin n, v j * f j ^ (k : ℕ)) = 0 := by
    intro k
    have htk := congrArg (fun φ : Set.Ioo α β → ℂ ↦ φ (tpt k)) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at htk
    rw [← Finset.sum_attach s (fun x ↦ g x * Complex.exp (ω x * ((tval k : ℝ) : ℂ))),
      ← Finset.univ_eq_attach (s := s)] at htk
    rw [← Fintype.sum_equiv e
      (fun j ↦ g (e j).1 * Complex.exp (ω (e j).1 * ((tval k : ℝ) : ℂ)))
      (fun x : s ↦ g x.1 * Complex.exp (ω x.1 * ((tval k : ℝ) : ℂ)))
      fun _ ↦ rfl] at htk
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) htk
    dsimp only [v, f]
    rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [tval, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_one]
    ring
  have hv0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hv_sum
  have hj0 := congrFun hv0 (e.symm ⟨i, hi⟩)
  dsimp only [v] at hj0
  rw [Equiv.apply_symm_apply] at hj0
  exact (mul_eq_zero.mp hj0).resolve_right (Complex.exp_ne_zero _)

/-- Purely imaginary complex exponentials `t ↦ Complex.exp (Complex.I * ω i * t)` with distinct
real frequencies `ω i : ℝ` are `ℂ`-linearly independent on `(α, β)`. -/
theorem linearIndependent_cexp_I_mul_on_Ioo {ι : Type*} {α β : ℝ} (hαβ : α < β)
    {ω : ι → ℝ} (hω : Function.Injective ω) :
    LinearIndependent ℂ
      (fun i : ι ↦ fun t : Set.Ioo α β ↦ Complex.exp (Complex.I * (ω i : ℂ) * ((t : ℝ) : ℂ))) := by
  refine linearIndependent_cexp_on_Ioo hαβ fun i j hij ↦ hω ?_
  exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hij)

private lemma sum_ite_cexp {ι : Type*} (F : Finset ℝ) (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, f i ∈ F) (g : ι → ℂ) (t : ℝ) :
    ∑ r ∈ F, ∑ i ∈ s, (if f i = r then g i else 0) *
        Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) =
      ∑ i ∈ s, g i * Complex.exp (Complex.I * (f i : ℂ) * (t : ℂ)) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hf i hi]

private lemma sum_ite_eq_of_abs_inj {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : Function.Injective fun x ↦ |f x|) (g : ι → ℂ) {x₀ : ι} (hx₀ : x₀ ∈ s) :
    (∑ x ∈ s, if f x = f x₀ then g x else 0) = g x₀ := by
  rw [Finset.sum_eq_single x₀]
  · simp
  · intro x _ hxx₀
    exact ite_eq_right_iff.mpr fun hEq ↦ False.elim (hxx₀ (hf (congrArg abs hEq)))
  · exact fun h ↦ False.elim (h hx₀)

private lemma sum_ite_neg_eq_of_abs_inj {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : Function.Injective fun x ↦ |f x|) (g : ι → ℂ) {x₀ : ι} (hx₀ : x₀ ∈ s) :
    (∑ x ∈ s, if -f x = -f x₀ then g x else 0) = g x₀ := by
  have h : (fun x ↦ if -f x = -f x₀ then g x else 0) =
      fun x ↦ if f x = f x₀ then g x else 0 :=
    funext fun x ↦ by simp only [neg_inj]
  rw [h]
  exact sum_ite_eq_of_abs_inj hf g hx₀

private lemma sum_ite_neg_eq_zero_of_abs_inj {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : Function.Injective fun x ↦ |f x|) (g : ι → ℂ) {x₀ : ι} (hx₀ : f x₀ ≠ 0) :
    (∑ x ∈ s, if -f x = f x₀ then g x else 0) = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hEq ↦ ?_
  have hxx₀ : x = x₀ := hf (by simpa only [abs_neg] using congrArg abs hEq)
  subst hxx₀
  exact False.elim (hx₀ (by linarith))

private lemma sum_ite_eq_neg_zero_of_abs_inj {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : Function.Injective fun x ↦ |f x|) (g : ι → ℂ) {x₀ : ι} (hx₀ : f x₀ ≠ 0) :
    (∑ x ∈ s, if f x = -f x₀ then g x else 0) = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hEq ↦ ?_
  have hxx₀ : x = x₀ := hf (by simpa only [abs_neg] using congrArg abs hEq)
  subst hxx₀
  exact False.elim (hx₀ (by linarith))

/-- Combined real linear independence of `{sin (μ i * t)}` (`μ i ≠ 0`, `|μ i|` injective) and
`{cos (ν j * t)}` (`|ν j|` injective) on any nonempty open interval `(α, β)`. -/
theorem linearIndependent_sin_cos_on_Ioo {ι₁ ι₂ : Type*} {α β : ℝ} (hαβ : α < β)
    {μ : ι₁ → ℝ} (hμ0 : ∀ i, μ i ≠ 0) (hμ : Function.Injective fun i ↦ |μ i|)
    {ν : ι₂ → ℝ} (hν : Function.Injective fun j ↦ |ν j|) :
    LinearIndependent ℝ
      (Sum.elim
        (fun i : ι₁ ↦ fun t : Set.Ioo α β ↦ Real.sin (μ i * t))
        (fun j : ι₂ ↦ fun t : Set.Ioo α β ↦ Real.cos (ν j * t))) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc x hx
  let s₁ : Finset ι₁ := s.preimage Sum.inl Sum.inl_injective.injOn
  let s₂ : Finset ι₂ := s.preimage Sum.inr Sum.inr_injective.injOn
  let u : ι₁ → ℝ := fun i ↦ c (Sum.inl i)
  let v : ι₂ → ℝ := fun j ↦ c (Sum.inr j)
  have hsum_real : ∀ t ∈ Set.Ioo α β,
      ∑ i ∈ s₁, u i * Real.sin (μ i * t) + ∑ j ∈ s₂, v j * Real.cos (ν j * t) = 0 := by
    intro t ht
    have hct := congrArg (fun φ : Set.Ioo α β → ℝ ↦ φ ⟨t, ht⟩) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hct
    have hdisj : Disjoint (s₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      rintro _ hz1 hz2
      rcases Finset.mem_map.mp hz1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hz2 with ⟨j, _, h⟩
      cases h
    have hsplit : s = (s₁.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext z
      rcases z with i | j <;> simp [s₁, s₂]
    conv_lhs at hct => rw [hsplit]
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map] at hct
    exact hct
  let F : Finset ℝ :=
    (s₁.image μ) ∪ (s₁.image fun i ↦ -μ i) ∪ (s₂.image ν) ∪ (s₂.image fun j ↦ -ν j)
  let C : ℝ → ℂ := fun r ↦
    (∑ i ∈ s₁, if μ i = r then (u i : ℂ) / (2 * Complex.I) else 0) -
    (∑ i ∈ s₁, if -μ i = r then (u i : ℂ) / (2 * Complex.I) else 0) +
    (∑ j ∈ s₂, if ν j = r then (v j : ℂ) / 2 else 0) +
    (∑ j ∈ s₂, if -ν j = r then (v j : ℂ) / 2 else 0)
  have hC_sum : (∑ r : F, C r.1 • fun t : Set.Ioo α β ↦
      Complex.exp (Complex.I * (r.1 : ℂ) * ((t : ℝ) : ℂ))) = 0 := by
    ext ⟨t, ht⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_coe_sort F (fun r ↦ C r * Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)))]
    simp only [C, add_mul, sub_mul, Finset.sum_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_ite_cexp F s₁ μ (fun i hi ↦ Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem μ hi)))) _ t,
      sum_ite_cexp F s₁ (fun i ↦ -μ i) (fun i hi ↦ Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun i ↦ -μ i) hi)))) _ t,
      sum_ite_cexp F s₂ ν (fun j hj ↦ Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem ν hj))) _ t,
      sum_ite_cexp F s₂ (fun j ↦ -ν j) (fun j hj ↦
        Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j ↦ -ν j) hj)) _ t,
      ← Finset.sum_sub_distrib, add_assoc _ (∑ j ∈ s₂, _) (∑ j ∈ s₂, _),
      ← Finset.sum_add_distrib]
    have hsin_eq : ∑ i ∈ s₁, (((u i : ℂ) / (2 * Complex.I)) *
          Complex.exp (Complex.I * (μ i : ℂ) * (t : ℂ)) -
        ((u i : ℂ) / (2 * Complex.I)) *
          Complex.exp (Complex.I * ((-μ i : ℝ) : ℂ) * (t : ℂ))) =
        ((∑ i ∈ s₁, u i * Real.sin (μ i * t) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.sin]
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have harg1 : Complex.I * (μ i : ℂ) * (t : ℂ) = (μ i : ℂ) * (t : ℂ) * Complex.I := by ring
      have harg2 : Complex.I * -(μ i : ℂ) * (t : ℂ) = -((μ i : ℂ) * (t : ℂ)) * Complex.I := by ring
      rw [harg1, harg2]
      field_simp
      rw [Complex.I_sq]
      ring
    have hcos_eq : ∑ j ∈ s₂, (((v j : ℂ) / 2) *
          Complex.exp (Complex.I * (ν j : ℂ) * (t : ℂ)) +
        ((v j : ℂ) / 2) *
          Complex.exp (Complex.I * ((-ν j : ℝ) : ℂ) * (t : ℂ))) =
        ((∑ j ∈ s₂, v j * Real.cos (ν j * t) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.cos]
      have harg1 : Complex.I * (ν j : ℂ) * (t : ℂ) = (ν j : ℂ) * (t : ℂ) * Complex.I := by ring
      have harg2 : Complex.I * -(ν j : ℂ) * (t : ℂ) = -((ν j : ℂ) * (t : ℂ)) * Complex.I := by ring
      rw [harg1, harg2]
      ring
    rw [hsin_eq, hcos_eq, ← Complex.ofReal_add, hsum_real t ht, Complex.ofReal_zero]
  have hli := linearIndependent_cexp_I_mul_on_Ioo hαβ (ω := fun r : F ↦ r.1) Subtype.val_injective
  have hC0 : ∀ r ∈ F, C r = 0 := fun r hr ↦
    Fintype.linearIndependent_iff.mp hli (fun r : F ↦ C r.1) hC_sum ⟨r, hr⟩
  have hu0 : ∀ i ∈ s₁, u i = 0 := by
    intro i₀ hi₀
    have hr1 : μ i₀ ∈ F := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem μ hi₀)))
    have hr2 : -μ i₀ ∈ F := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i ↦ -μ i) hi₀)))
    have hdiff : C (μ i₀) - C (-μ i₀) = 0 := by rw [hC0 _ hr1, hC0 _ hr2, sub_zero]
    have heven : (∑ j ∈ s₂, if ν j = μ i₀ then (v j : ℂ) / 2 else 0) +
          (∑ j ∈ s₂, if -ν j = μ i₀ then (v j : ℂ) / 2 else 0) =
        (∑ j ∈ s₂, if ν j = -μ i₀ then (v j : ℂ) / 2 else 0) +
          (∑ j ∈ s₂, if -ν j = -μ i₀ then (v j : ℂ) / 2 else 0) := by
      rw [add_comm (∑ j ∈ s₂, if ν j = -μ i₀ then (v j : ℂ) / 2 else 0)]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by simp only [neg_inj]
      · exact Finset.sum_congr rfl fun j _ ↦ by
          have hiff : (-ν j = μ i₀) ↔ (ν j = -μ i₀) := by constructor <;> intro h <;> linarith
          simp only [hiff]
    dsimp only [C] at hdiff
    rw [sum_ite_eq_of_abs_inj hμ (fun i ↦ (u i : ℂ) / (2 * Complex.I)) hi₀,
      sum_ite_neg_eq_zero_of_abs_inj hμ (fun i ↦ (u i : ℂ) / (2 * Complex.I)) (hμ0 i₀),
      sum_ite_eq_neg_zero_of_abs_inj hμ (fun i ↦ (u i : ℂ) / (2 * Complex.I)) (hμ0 i₀),
      sum_ite_neg_eq_of_abs_inj hμ (fun i ↦ (u i : ℂ) / (2 * Complex.I)) hi₀] at hdiff
    have hdiv : (u i₀ : ℂ) / Complex.I = 0 := by linear_combination hdiff - heven
    exact Complex.ofReal_eq_zero.mp (div_eq_zero_iff.mp hdiv |>.resolve_right Complex.I_ne_zero)
  have hv0 : ∀ j ∈ s₂, v j = 0 := by
    intro j₀ hj₀
    have hr : ν j₀ ∈ F := Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem ν hj₀))
    have hCr := hC0 (ν j₀) hr
    have hu_zero1 : ∑ i ∈ s₁, (if μ i = ν j₀ then (u i : ℂ) / (2 * Complex.I) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hu0 i hi]
    have hu_zero2 : ∑ i ∈ s₁, (if -μ i = ν j₀ then (u i : ℂ) / (2 * Complex.I) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hu0 i hi]
    dsimp only [C] at hCr
    rw [hu_zero1, hu_zero2, sub_self, zero_add,
      sum_ite_eq_of_abs_inj hν (fun j ↦ (v j : ℂ) / 2) hj₀] at hCr
    by_cases hnu0 : ν j₀ = 0
    · have hv_b : ∑ j ∈ s₂, (if -ν j = ν j₀ then (v j : ℂ) / 2 else 0) = (v j₀ : ℂ) / 2 := by
        rw [hnu0]
        simp_rw [neg_eq_zero]
        rw [← hnu0]
        exact sum_ite_eq_of_abs_inj hν (fun j ↦ (v j : ℂ) / 2) hj₀
      rw [hv_b] at hCr
      exact Complex.ofReal_eq_zero.mp (by linear_combination hCr)
    · rw [sum_ite_neg_eq_zero_of_abs_inj hν (fun j ↦ (v j : ℂ) / 2) hnu0, add_zero] at hCr
      exact Complex.ofReal_eq_zero.mp (by linear_combination 2 * hCr)
  rcases x with i | j
  · exact hu0 i (Finset.mem_preimage.mpr hx)
  · exact hv0 j (Finset.mem_preimage.mpr hx)

/-- If a finite real linear combination of `sin (μ i * t)` (`μ i ≠ 0`, `|μ i|` injective) and
`cos (ν j * t)` (`|ν j|` injective) vanishes Lebesgue-almost everywhere on `[α, β]` (`α < β`),
then every coefficient vanishes. -/
theorem eq_zero_of_ae_sum_sin_cos_eq_zero_on_Icc {ι₁ ι₂ : Type*} {α β : ℝ} (hαβ : α < β)
    {μ : ι₁ → ℝ} (hμ0 : ∀ i, μ i ≠ 0) (hμ : Function.Injective fun i ↦ |μ i|)
    {ν : ι₂ → ℝ} (hν : Function.Injective fun j ↦ |ν j|)
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (u : ι₁ → ℝ) (v : ι₂ → ℝ)
    (hae : (fun t ↦ ∑ i ∈ s₁, u i * Real.sin (μ i * t) +
        ∑ j ∈ s₂, v j * Real.cos (ν j * t))
      =ᵐ[volume.restrict (Set.Icc α β)] 0) :
    (∀ i ∈ s₁, u i = 0) ∧ (∀ j ∈ s₂, v j = 0) := by
  classical
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ∑ i ∈ s₁, u i * Real.sin (μ i * t) + ∑ j ∈ s₂, v j * Real.cos (ν j * t))
      (Set.Ioo α β) :=
    Continuous.continuousOn (by fun_prop)
  have hpt : ∀ t ∈ Set.Ioo α β,
      ∑ i ∈ s₁, u i * Real.sin (μ i * t) + ∑ j ∈ s₂, v j * Real.cos (ν j * t) = 0 :=
    ae_eq_zero_of_continuousOn_Ioo hcont
      (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self hae)
  let s : Finset (ι₁ ⊕ ι₂) :=
    (s₁.map ⟨Sum.inl, Sum.inl_injective⟩) ∪ (s₂.map ⟨Sum.inr, Sum.inr_injective⟩)
  let c : ι₁ ⊕ ι₂ → ℝ := Sum.elim u v
  let φ : ι₁ ⊕ ι₂ → Set.Ioo α β → ℝ := Sum.elim
    (fun i : ι₁ ↦ fun t : Set.Ioo α β ↦ Real.sin (μ i * t))
    (fun j : ι₂ ↦ fun t : Set.Ioo α β ↦ Real.cos (ν j * t))
  have hdisj : Disjoint (s₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    rintro _ hz1 hz2
    rcases Finset.mem_map.mp hz1 with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hz2 with ⟨j, _, h⟩
    cases h
  have hcomb : (∑ x : s, c x.1 • φ x.1) = 0 := by
    rw [Finset.sum_coe_sort s (fun x ↦ c x • φ x)]
    ext ⟨t, ht⟩
    simp only [s, φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    exact hpt t ht
  have hli := Fintype.linearIndependent_iff.mp
    ((linearIndependent_sin_cos_on_Ioo hαβ hμ0 hμ hν).comp
      (Subtype.val : s → ι₁ ⊕ ι₂) Subtype.val_injective)
    (fun x : s ↦ c x.1) hcomb
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · exact hli ⟨Sum.inl i,
      Finset.mem_union_left _ (Finset.mem_map_of_mem ⟨Sum.inl, Sum.inl_injective⟩ hi)⟩
  · exact hli ⟨Sum.inr j,
      Finset.mem_union_right _ (Finset.mem_map_of_mem ⟨Sum.inr, Sum.inr_injective⟩ hj)⟩

/-- Single-frequency specialization of `eq_zero_of_ae_sum_sin_cos_eq_zero_on_Icc`: if
`a * sin (ω * t) + b * cos (ω * t) = 0` for a.e. `t ∈ [α, β]` with `α < β` and `ω ≠ 0`, then
`a = 0` and `b = 0`. -/
theorem eq_zero_of_ae_sin_cos_eq_zero_on_Icc {α β ω : ℝ} (hαβ : α < β) (hω : ω ≠ 0)
    {a b : ℝ}
    (hae : (fun t ↦ a * Real.sin (ω * t) + b * Real.cos (ω * t))
      =ᵐ[volume.restrict (Set.Icc α β)] 0) :
    a = 0 ∧ b = 0 := by
  have h := eq_zero_of_ae_sum_sin_cos_eq_zero_on_Icc hαβ
    (μ := fun _ : Unit ↦ ω) (fun _ ↦ hω) (fun _ _ _ ↦ rfl)
    (ν := fun _ : Unit ↦ ω) (fun _ _ _ ↦ rfl)
    Finset.univ Finset.univ (fun _ ↦ a) (fun _ ↦ b) (by simpa using hae)
  exact ⟨h.1 () (Finset.mem_univ ()), h.2 () (Finset.mem_univ ())⟩

/-- Two-dimensional single-frequency uniqueness on `[α₁, β₁] × [α₂, β₂]` (`α₁ < β₁`, `α₂ < β₂`,
`ω₁ ≠ 0`, `ω₂ ≠ 0`) for the 4-term trigonometric basis
`{sin(ω₁ t)cos(ω₂ s), cos(ω₁ t)cos(ω₂ s), sin(ω₁ t)sin(ω₂ s), cos(ω₁ t)sin(ω₂ s)}`. -/
theorem eq_zero_of_ae_prod_sin_cos_eq_zero_on_Icc {α₁ β₁ α₂ β₂ ω₁ ω₂ : ℝ}
    (h1 : α₁ < β₁) (h2 : α₂ < β₂) (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    {c₁ c₂ c₃ c₄ : ℝ}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc α₁ β₁),
      ∀ᵐ s ∂volume.restrict (Set.Icc α₂ β₂),
        c₁ * Real.sin (ω₁ * t) * Real.cos (ω₂ * s) +
        c₂ * Real.cos (ω₁ * t) * Real.cos (ω₂ * s) +
        c₃ * Real.sin (ω₁ * t) * Real.sin (ω₂ * s) +
        c₄ * Real.cos (ω₁ * t) * Real.sin (ω₂ * s) = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  have hslice : ∀ᵐ t ∂volume.restrict (Set.Icc α₁ β₁),
      (c₃ * Real.sin (ω₁ * t) + c₄ * Real.cos (ω₁ * t) = 0) ∧
      (c₁ * Real.sin (ω₁ * t) + c₂ * Real.cos (ω₁ * t) = 0) := by
    filter_upwards [hae] with t ht
    refine eq_zero_of_ae_sin_cos_eq_zero_on_Icc h2 hω₂ ?_
    filter_upwards [ht] with s hs
    simp only [Pi.zero_apply]
    linear_combination hs
  have h12 := eq_zero_of_ae_sin_cos_eq_zero_on_Icc h1 hω₁ (hslice.mono fun _ ht ↦ ht.2)
  have h34 := eq_zero_of_ae_sin_cos_eq_zero_on_Icc h1 hω₁ (hslice.mono fun _ ht ↦ ht.1)
  exact ⟨h12.1, h12.2, h34.1, h34.2⟩

/-- Two-dimensional multi-frequency uniqueness on `[α₁, β₁] × [α₂, β₂]` (`α₁ < β₁`, `α₂ < β₂`)
for finite trigonometric product sums. -/
theorem eq_zero_of_ae_prod_sum_sin_cos_eq_zero_on_Icc {ι₁ ι₂ κ₁ κ₂ : Type*}
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ < β₁) (h2 : α₂ < β₂)
    {μ₁ : ι₁ → ℝ} (hμ₁0 : ∀ i, μ₁ i ≠ 0) (hμ₁ : Function.Injective fun i ↦ |μ₁ i|)
    {μ₂ : ι₂ → ℝ} (hμ₂ : Function.Injective fun i ↦ |μ₂ i|)
    {ν₁ : κ₁ → ℝ} (hν₁0 : ∀ j, ν₁ j ≠ 0) (hν₁ : Function.Injective fun j ↦ |ν₁ j|)
    {ν₂ : κ₂ → ℝ} (hν₂ : Function.Injective fun j ↦ |ν₂ j|)
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (t₁ : Finset κ₁) (t₂ : Finset κ₂)
    (A : ι₁ → κ₁ → ℝ) (B : ι₁ → κ₂ → ℝ) (C : ι₂ → κ₁ → ℝ) (D : ι₂ → κ₂ → ℝ)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc α₁ β₁),
      ∀ᵐ s ∂volume.restrict (Set.Icc α₂ β₂),
        (∑ i₁ ∈ s₁, ∑ j₁ ∈ t₁, A i₁ j₁ * Real.sin (μ₁ i₁ * t) * Real.sin (ν₁ j₁ * s)) +
        (∑ i₁ ∈ s₁, ∑ j₂ ∈ t₂, B i₁ j₂ * Real.sin (μ₁ i₁ * t) * Real.cos (ν₂ j₂ * s)) +
        (∑ i₂ ∈ s₂, ∑ j₁ ∈ t₁, C i₂ j₁ * Real.cos (μ₂ i₂ * t) * Real.sin (ν₁ j₁ * s)) +
        (∑ i₂ ∈ s₂, ∑ j₂ ∈ t₂, D i₂ j₂ * Real.cos (μ₂ i₂ * t) * Real.cos (ν₂ j₂ * s)) = 0) :
    (∀ i₁ ∈ s₁, ∀ j₁ ∈ t₁, A i₁ j₁ = 0) ∧
    (∀ i₁ ∈ s₁, ∀ j₂ ∈ t₂, B i₁ j₂ = 0) ∧
    (∀ i₂ ∈ s₂, ∀ j₁ ∈ t₁, C i₂ j₁ = 0) ∧
    (∀ i₂ ∈ s₂, ∀ j₂ ∈ t₂, D i₂ j₂ = 0) := by
  have hslice : ∀ᵐ t ∂volume.restrict (Set.Icc α₁ β₁),
      (∀ j₁ ∈ t₁, ∑ i₁ ∈ s₁, A i₁ j₁ * Real.sin (μ₁ i₁ * t) +
          ∑ i₂ ∈ s₂, C i₂ j₁ * Real.cos (μ₂ i₂ * t) = 0) ∧
      (∀ j₂ ∈ t₂, ∑ i₁ ∈ s₁, B i₁ j₂ * Real.sin (μ₁ i₁ * t) +
          ∑ i₂ ∈ s₂, D i₂ j₂ * Real.cos (μ₂ i₂ * t) = 0) := by
    filter_upwards [hae] with t ht
    refine eq_zero_of_ae_sum_sin_cos_eq_zero_on_Icc h2 hν₁0 hν₁ hν₂ t₁ t₂
      (fun j₁ ↦ ∑ i₁ ∈ s₁, A i₁ j₁ * Real.sin (μ₁ i₁ * t) +
        ∑ i₂ ∈ s₂, C i₂ j₁ * Real.cos (μ₂ i₂ * t))
      (fun j₂ ↦ ∑ i₁ ∈ s₁, B i₁ j₂ * Real.sin (μ₁ i₁ * t) +
        ∑ i₂ ∈ s₂, D i₂ j₂ * Real.cos (μ₂ i₂ * t)) ?_
    filter_upwards [ht] with s hs
    simp only [Pi.zero_apply]
    rw [← hs]
    simp_rw [add_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := s₁) (t := t₁), Finset.sum_comm (s := s₂) (t := t₁),
      Finset.sum_comm (s := s₁) (t := t₂), Finset.sum_comm (s := s₂) (t := t₂),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hAC : ∀ j₁ ∈ t₁, (∀ i₁ ∈ s₁, A i₁ j₁ = 0) ∧ (∀ i₂ ∈ s₂, C i₂ j₁ = 0) := fun j₁ hj₁ ↦
    eq_zero_of_ae_sum_sin_cos_eq_zero_on_Icc h1 hμ₁0 hμ₁ hμ₂ s₁ s₂
      (fun i₁ ↦ A i₁ j₁) (fun i₂ ↦ C i₂ j₁) (hslice.mono fun _ ht ↦ ht.1 j₁ hj₁)
  have hBD : ∀ j₂ ∈ t₂, (∀ i₁ ∈ s₁, B i₁ j₂ = 0) ∧ (∀ i₂ ∈ s₂, D i₂ j₂ = 0) := fun j₂ hj₂ ↦
    eq_zero_of_ae_sum_sin_cos_eq_zero_on_Icc h1 hμ₁0 hμ₁ hμ₂ s₁ s₂
      (fun i₁ ↦ B i₁ j₂) (fun i₂ ↦ D i₂ j₂) (hslice.mono fun _ ht ↦ ht.2 j₂ hj₂)
  exact ⟨fun i₁ hi₁ j₁ hj₁ ↦ (hAC j₁ hj₁).1 i₁ hi₁,
    fun i₁ hi₁ j₂ hj₂ ↦ (hBD j₂ hj₂).1 i₁ hi₁,
    fun i₂ hi₂ j₁ hj₁ ↦ (hAC j₁ hj₁).2 i₂ hi₂,
    fun i₂ hi₂ j₂ hj₂ ↦ (hBD j₂ hj₂).2 i₂ hi₂⟩

/-- Any function continuous on `[α, β]` belongs to `L^p(volume.restrict [α, β])` for all
`0 ≤ p ≤ ∞`. -/
theorem memLp_of_continuousOn_Icc {α β : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc α β)) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (Set.Icc α β)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Icc α β)) :=
    hf.aestronglyMeasurable measurableSet_Icc
  let _ : IsFiniteMeasure (volume.restrict (Set.Icc α β)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  exact MemLp.of_bound hmeas C ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hC))

/-- The indicator `(Set.Icc α β).indicator f` of any function continuous on `[α, β]` belongs to
`L^p(ℝ, volume)` for all `0 ≤ p ≤ ∞`. -/
theorem memLp_indicator_of_continuousOn_Icc {α β : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc α β)) (p : ℝ≥0∞) :
    MemLp ((Set.Icc α β).indicator f) p volume :=
  (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
    (memLp_of_continuousOn_Icc hf p)

/-- The product `(Set.Icc α β).indicator (fun _ ↦ 1) * f` of any function continuous on `[α, β]`
belongs to `L^p(ℝ, volume)` for all `0 ≤ p ≤ ∞`. -/
theorem memLp_indicator_mul_of_continuousOn_Icc {α β : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc α β)) (p : ℝ≥0∞) :
    MemLp (fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * f t) p volume := by
  refine (memLp_indicator_of_continuousOn_Icc hf p).ae_eq (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc α β <;> simp [ht]

end IntervalLinearIndependence

end Papers.arxiv_2305_04144
