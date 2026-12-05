module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08180.CalculusPrelim
public import Papers.arxiv_2306_08180.WeaklySingularInversion

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generalized Abel Kernels, Smooth Volterra Classes, and Reduced Kernel $L_\alpha$

This module defines the generalized Abel integral operator (`generalizedAbelOperator`), the
kernel-regularity classes `HasGeneralizedAbelKernel` (Condition (1) of Theorem 3.2) and
`HasSmoothVolterraDerivs` (Corollaries 3.4 and 3.5), the generalized Leibniz coefficients
`abelLeibnizCoeff`, the $k$-fold signed Volterra slice antiderivative
`iteratedVolterraAntideriv`, and the reduced kernel `generalizedAbelReducedKernel` ($L_\alpha$)
together with `hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel`.

## Main declarations

* Operator & continuity: `generalizedAbelOperator`, `memLp_generalizedAbelOperator`,
  `continuousOn_generalizedAbelOperator`.
* Kernel classes: `HasGeneralizedAbelKernel`, `generalizedAbelScaledDeriv`,
  `hasGeneralizedAbelKernel_zero_iff`, `HasSmoothVolterraDerivs`,
  `HasSmoothVolterraDerivs.toHasGeneralizedAbelKernel`, `.mul`, `.finset_prod`,
  `HasGeneralizedAbelKernel.mul_smooth`.
* Reduction machinery: `abelLeibnizCoeff`, `iteratedVolterraAntideriv`,
  `generalizedAbelReducedKernel`, `hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`):
  `\label{anti_volt}`, `\label{H_a}` (Theorem 3.2), `\label{corr1}`
  (Corollary 3.4), `\label{corr2}` (Corollary 3.5).

## Formalization Notes

* In the proof display of `Corollary 3.5`, the $q = 0$ term omits $[(-1)^j(p - \omega)]^{i - 1}$;
  including this factor makes the proof valid.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Generalized Abel operator and basic $L^2$ / continuity properties -/

/-- Pointwise generalized Abel integral operator
`p ↦ ∫ ω in volterraSlice j a b p, ((-1) ^ j * (p - ω)) ^ α * K (p, ω) * f ω`. -/
def generalizedAbelOperator (j : ℕ) (a b α : ℝ) (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ ω in volterraSlice j a b p, ((-1 : ℝ) ^ j * (p - ω)) ^ α * K (p, ω) * f ω

theorem generalizedAbelOperator_def (j : ℕ) (a b α : ℝ) (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ) :
    generalizedAbelOperator j a b α K f = fun p ↦
      ∫ ω in volterraSlice j a b p, ((-1 : ℝ) ^ j * (p - ω)) ^ α * K (p, ω) * f ω := by rfl

@[simp, grind =]
theorem generalizedAbelOperator_apply (j : ℕ) (a b α : ℝ) (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ)
    (p : ℝ) :
    generalizedAbelOperator j a b α K f p =
      ∫ ω in volterraSlice j a b p, ((-1 : ℝ) ^ j * (p - ω)) ^ α * K (p, ω) * f ω := by rfl

/-- At `α = -β`, `generalizedAbelOperator` agrees pointwise everywhere with
`weaklySingularVolterra j a b β K f`. -/
theorem generalizedAbelOperator_neg_eq_weaklySingularVolterra {j : ℕ} (hj : j = 0 ∨ j = 1)
    (a b β : ℝ) (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (p : ℝ) :
    generalizedAbelOperator j a b (-β) K f p = weaklySingularVolterra j a b β K f p := by
  simp only [generalizedAbelOperator_apply, weaklySingularVolterra_apply,
    weaklySingularKernel_apply]
  refine setIntegral_congr_fun (measurableSet_volterraSlice j a b p) fun ω hω ↦ ?_
  rw [Real.rpow_neg (nonneg_signed_sub_of_mem_volterraSlice hj hω), ← div_eq_inv_mul]

/-- Writing `α = m - β`, `generalizedAbelOperator j a b (m - β) K f` equals
`weaklySingularVolterra j a b β` with kernel `(p, ω) ↦ ((-1)^j * (p - ω)) ^ m * K (p, ω)`. -/
theorem generalizedAbelOperator_eq_weaklySingularVolterra {j : ℕ} (hj : j = 0 ∨ j = 1)
    (a b β : ℝ) {m : ℕ} (hβ : β < 1) (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (p : ℝ) :
    generalizedAbelOperator j a b ((m : ℝ) - β) K f p =
      weaklySingularVolterra j a b β
        (fun q : ℝ × ℝ ↦ ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ m * K q) f p := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · simpa using generalizedAbelOperator_neg_eq_weaklySingularVolterra hj a b β K f p
  · simp only [generalizedAbelOperator_apply, weaklySingularVolterra_apply,
      weaklySingularKernel_apply]
    refine setIntegral_congr_fun (measurableSet_volterraSlice j a b p) fun ω hω ↦ ?_
    rcases eq_or_lt_of_le (nonneg_signed_sub_of_mem_volterraSlice hj hω) with h0 | hpos
    · have hm_pos : (0 : ℝ) < (m : ℝ) - β := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      rw [← h0, Real.zero_rpow hm_pos.ne', zero_pow hm.ne', zero_mul, zero_mul, zero_div, zero_mul]
    · rw [Real.rpow_sub hpos, Real.rpow_natCast]; ring

/-- $L^2([a, b])$-boundedness and slicewise integrability of `generalizedAbelOperator` for any
`α > -1` and continuous kernel `K` on `volterraTriangle j a b`. -/
theorem memLp_generalizedAbelOperator {j : ℕ} (hj : j = 0 ∨ j = 1) {a b α : ℝ} (hab : a ≤ b)
    (hα : -1 < α) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    (∀ᵐ p ∂(volume.restrict (Icc a b)),
        IntegrableOn (fun ω ↦ ((-1 : ℝ) ^ j * (p - ω)) ^ α * K (p, ω) * f ω)
          (volterraSlice j a b p) volume) ∧
      MemLp (generalizedAbelOperator j a b α K f) 2 (volume.restrict (Icc a b)) := by
  obtain ⟨hint, hmem⟩ := memLp_weaklySingularVolterra hj hab (by linarith : -α < 1) hK hf
  have hfun : generalizedAbelOperator j a b α K f = weaklySingularVolterra j a b (-α) K f := by
    ext p; simpa only [neg_neg] using
      generalizedAbelOperator_neg_eq_weaklySingularVolterra hj a b (-α) K f p
  refine ⟨?_, by rwa [hfun]⟩
  filter_upwards [hint] with p hp
  refine hp.congr_fun (fun ω hω ↦ ?_) (measurableSet_volterraSlice j a b p)
  have hnonneg := nonneg_signed_sub_of_mem_volterraSlice hj hω
  simp only [weaklySingularKernel_apply, div_eq_mul_inv, ← Real.rpow_neg hnonneg, neg_neg]; ring

/-- Integrability on `Icc a b` of `generalizedAbelOperator j a b α K f` for `-1 < α`. -/
theorem generalizedAbelOperator_integrableOn_Icc {j : ℕ} (hj : j = 0 ∨ j = 1) {a b α : ℝ}
    (hab : a ≤ b) (hα : -1 < α) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    IntegrableOn (generalizedAbelOperator j a b α K f) (Icc a b) volume := by
  have : Fact ((volume.restrict (Icc a b)) univ < ⊤) := ⟨by simp⟩
  exact memLp_one_iff_integrable.mp
    ((memLp_generalizedAbelOperator hj hab hα hK hf).2.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- Congruence for `generalizedAbelOperator` under a.e. equality on `Icc a b`. -/
theorem generalizedAbelOperator_congr_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (α : ℝ)
    (K : ℝ × ℝ → ℝ) {f₁ f₂ : ℝ → ℝ} (hf : f₁ =ᵐ[volume.restrict (Icc a b)] f₂)
    {p : ℝ} (hp : p ∈ Icc a b) :
    generalizedAbelOperator j a b α K f₁ p = generalizedAbelOperator j a b α K f₂ p := by
  refine setIntegral_congr_ae (measurableSet_volterraSlice j a b p) ?_
  filter_upwards [ae_imp_of_ae_restrict hf] with ω hω hω_slice
  rw [hω (volterraSlice_subset_Icc hj hp hω_slice)]

/-- Scalar homogeneity of `generalizedAbelOperator` pointwise on `ℝ`. -/
theorem generalizedAbelOperator_smul {j : ℕ} (a b α c : ℝ) (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ)
    (p : ℝ) :
    generalizedAbelOperator j a b α K (fun ω ↦ c * f ω) p =
      c * generalizedAbelOperator j a b α K f p := by
  simp only [generalizedAbelOperator_apply, ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_volterraSlice j a b p) fun ω _ ↦ by ring

/-- Additivity of `generalizedAbelOperator` almost everywhere on `Icc a b`. -/
theorem generalizedAbelOperator_add_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b α : ℝ} (hab : a ≤ b)
    (hα : -1 < α) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b))) :
    generalizedAbelOperator j a b α K (f₁ + f₂) =ᵐ[volume.restrict (Icc a b)]
      generalizedAbelOperator j a b α K f₁ + generalizedAbelOperator j a b α K f₂ := by
  filter_upwards [(memLp_generalizedAbelOperator hj hab hα hK hf₁).1,
    (memLp_generalizedAbelOperator hj hab hα hK hf₂).1] with p hp1 hp2
  simp only [Pi.add_apply, generalizedAbelOperator_apply, ← integral_add hp1 hp2]
  exact setIntegral_congr_fun (measurableSet_volterraSlice j a b p) fun ω _ ↦ by ring

/-- Subtraction linearity of `generalizedAbelOperator` almost everywhere on `Icc a b`. -/
theorem generalizedAbelOperator_sub_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b α : ℝ} (hab : a ≤ b)
    (hα : -1 < α) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b))) :
    generalizedAbelOperator j a b α K (f₁ - f₂) =ᵐ[volume.restrict (Icc a b)]
      generalizedAbelOperator j a b α K f₁ - generalizedAbelOperator j a b α K f₂ := by
  filter_upwards [(memLp_generalizedAbelOperator hj hab hα hK hf₁).1,
    (memLp_generalizedAbelOperator hj hab hα hK hf₂).1] with p hp1 hp2
  simp only [Pi.sub_apply, generalizedAbelOperator_apply, ← integral_sub hp1 hp2]
  exact setIntegral_congr_fun (measurableSet_volterraSlice j a b p) fun ω _ ↦ by ring

/-- Continuity on `Icc a b` of the slicewise integral `p ↦ ∫ ω in B_j(p), H (p, ω) * f ω`
when `H` is continuous on `volterraTriangle j a b` and `f` is integrable on `Icc a b`. -/
theorem continuousOn_setIntegral_volterraSlice_kernel {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (volterraTriangle j a b)) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc a b) volume) :
    ContinuousOn (fun p ↦ ∫ ω in volterraSlice j a b p, H (p, ω) * f ω) (Icc a b) := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc a b)
  obtain ⟨M₀, hM₀⟩ := (isCompact_volterraTriangle j a b).exists_bound_of_continuousOn hH
  let M : ℝ := max M₀ 0
  let F : ℝ → ℝ → ℝ := fun p ↦ (volterraSlice j a b p).indicator (fun ω ↦ H (p, ω) * f ω)
  have hcont : ContinuousOn (fun p ↦ ∫ ω, F p ω ∂μ) (Icc a b) := by
    refine fun p₀ hp₀ ↦ tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ M * ‖f ω‖) ?_ ?_ (hf.norm.const_mul M) ?_
    · refine eventually_nhdsWithin_of_forall fun p hp ↦ ?_
      have hsub := volterraSlice_subset_Icc hj hp
      rw [aestronglyMeasurable_indicator_iff (measurableSet_volterraSlice j a b p),
        Measure.restrict_restrict_of_subset hsub]
      exact ((hH.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hω ↦
        mk_mem_volterraTriangle_iff.mpr ⟨hp, hω⟩).aestronglyMeasurable
          (measurableSet_volterraSlice j a b p)).mul
        (hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl))
    · refine eventually_nhdsWithin_of_forall fun p hp ↦
        (ae_restrict_mem measurableSet_Icc).mono fun ω _ ↦ ?_
      by_cases hω : ω ∈ volterraSlice j a b p
      · dsimp only [F]; rw [indicator_of_mem hω, norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((hM₀ (p, ω) (mk_mem_volterraTriangle_iff.mpr ⟨hp, hω⟩)).trans (le_max_left M₀ 0))
          (norm_nonneg _)
      · simp only [F, indicator_of_notMem hω, norm_zero]
        exact mul_nonneg (le_max_right M₀ 0) (norm_nonneg _)
    · have hae_ne : ∀ᵐ ω ∂μ, ω ≠ p₀ := by
        rw [ae_iff, show {ω : ℝ | ¬ω ≠ p₀} = {p₀} by ext; simp]
        exact nonpos_iff_eq_zero.mp
          ((Measure.restrict_apply_le _ {p₀}).trans_eq Real.volume_singleton)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with ω hω_Icc hω_ne
      by_cases hω : ω ∈ volterraSlice j a b p₀
      · have hev : ∀ᶠ p in 𝓝[Icc a b] p₀, ω ∈ volterraSlice j a b p :=
          eventually_nhdsWithin_of_eventually_nhds <| by
            rcases hj with rfl | rfl
            · rw [volterraSlice_zero, mem_Icc] at hω
              exact mem_of_superset (Ioi_mem_nhds (lt_of_le_of_ne hω.2 hω_ne))
                fun _ (hp : ω < _) ↦ by
                  simp only [mem_ofPred_eq, volterraSlice_zero]; exact ⟨hω.1, hp.le⟩
            · rw [volterraSlice_one, mem_Icc] at hω
              exact mem_of_superset (Iio_mem_nhds (lt_of_le_of_ne hω.1 hω_ne.symm))
                fun _ (hp : _ < ω) ↦ by
                  simp only [mem_ofPred_eq, volterraSlice_one]; exact ⟨hp.le, hω.2⟩
        have hmap : Tendsto (fun p ↦ (p, ω)) (𝓝[Icc a b] p₀)
            (𝓝[volterraTriangle j a b] (p₀, ω)) := tendsto_nhdsWithin_iff.mpr
          ⟨(continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt,
            (hev.and eventually_mem_nhdsWithin).mono fun _ ⟨h1, h2⟩ ↦
              mk_mem_volterraTriangle_iff.mpr ⟨h2, h1⟩⟩
        rw [show F p₀ ω = H (p₀, ω) * f ω from indicator_of_mem hω _]
        exact (((hH (p₀, ω) (mk_mem_volterraTriangle_iff.mpr ⟨hp₀, hω⟩)).tendsto.comp hmap).mul
          tendsto_const_nhds).congr' (hev.mono fun _ hp ↦ (indicator_of_mem hp _).symm)
      · have hev : ∀ᶠ p in 𝓝[Icc a b] p₀, ω ∉ volterraSlice j a b p :=
          eventually_nhdsWithin_of_eventually_nhds <| by
            rcases hj with rfl | rfl
            · exact mem_of_superset (Iio_mem_nhds (not_le.mp fun hle ↦
                hω (by rw [volterraSlice_zero]; exact ⟨hω_Icc.1, hle⟩))) fun _ (_ : _ < ω) hm ↦ by
                  rw [volterraSlice_zero, mem_Icc] at hm; linarith [hm.2]
            · exact mem_of_superset (Ioi_mem_nhds (not_le.mp fun hle ↦
                hω (by rw [volterraSlice_one]; exact ⟨hle, hω_Icc.2⟩))) fun _ (_ : ω < _) hm ↦ by
                  rw [volterraSlice_one, mem_Icc] at hm; linarith [hm.1]
        rw [show F p₀ ω = 0 from indicator_of_notMem hω _]
        exact tendsto_const_nhds.congr' (hev.mono fun _ hp ↦ (indicator_of_notMem hp _).symm)
  refine hcont.congr fun p hp ↦ ?_
  dsimp only [F]
  rw [integral_indicator (measurableSet_volterraSlice j a b p),
    Measure.restrict_restrict_of_subset (volterraSlice_subset_Icc hj hp)]

/-- Continuity on `Icc a b` of `generalizedAbelOperator j a b α K f` when `0 ≤ α`, `K` is
continuous on `volterraTriangle j a b`, and `f ∈ L^2([a, b])`. -/
theorem continuousOn_generalizedAbelOperator {j : ℕ} (hj : j = 0 ∨ j = 1) {a b α : ℝ}
    (hα : 0 ≤ α) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    ContinuousOn (generalizedAbelOperator j a b α K f) (Icc a b) := by
  have : Fact ((volume.restrict (Icc a b)) univ < ⊤) := ⟨by simp⟩
  have hf_L1 : IntegrableOn f (Icc a b) volume :=
    memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hrpow : ContinuousOn (fun q : ℝ × ℝ ↦ ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ α)
      (volterraTriangle j a b) := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [Real.rpow_zero]; exact continuousOn_const
    · exact ((continuous_const.mul (continuous_fst.sub continuous_snd)).rpow_const
        fun _ ↦ Or.inr hα_pos.le).continuousOn
  exact (continuousOn_setIntegral_volterraSlice_kernel hj (hrpow.mul hK) hf_L1).congr
    fun _ _ ↦ rfl

/-! ### 2. Generalized Abel and smooth Volterra kernel hypotheses -/

private lemma mem_volterraOpenPSlice_of_offDiag {j : ℕ} (hj : j = 0 ∨ j = 1) {a b p ω : ℝ}
    (hpω : (p, ω) ∈ volterraOffDiag j a b) :
    ω ∈ Icc a b ∧ p ∈ volterraOpenPSlice j a b ω :=
  have hω := (volterraTriangle_subset_Icc_prod hj a b (mem_volterraOffDiag.mp hpω).1).2
  ⟨hω, (mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω).mp hpω⟩

private lemma continuousOn_sum {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {s : Finset ι} {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi))).congr fun _ _ ↦ by simp [Finset.sum_insert ha]

private lemma sum_range_succ_eq_zero_add_Icc {β : Type*} [AddCommMonoid β] (k : ℕ) (f : ℕ → β) :
    ∑ i ∈ Finset.range (k + 1), f i = f 0 + ∑ i ∈ Finset.Icc 1 k, f i := by
  have hset : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

/-- Condition (1) of Theorem 3.2: `K` is continuous on
`volterraTriangle j a b`, `(m + 1)`-times differentiable in the first variable on every
off-diagonal slice `volterraOpenPSlice j a b ω` (`ω ∈ Icc a b`), and for `1 ≤ i ≤ m + 1`
the scaled derivatives `((-1)^j * (p - ω))^(i - 1) * K^{(i)}(p, ω)` extend continuously to
`volterraTriangle j a b`. -/
def HasGeneralizedAbelKernel (j : ℕ) (a b : ℝ) (m : ℕ) (K : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn K (volterraTriangle j a b) ∧
  (∀ ω ∈ Icc a b, IsTimesDifferentiableOn (m + 1) (fun p ↦ K (p, ω))
    (volterraOpenPSlice j a b ω)) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ m + 1 → ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (volterraTriangle j a b) ∧
    ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
      G (p, ω) = ((-1 : ℝ) ^ j * (p - ω)) ^ (i - 1) *
        iteratedDerivWithin i (fun r ↦ K (r, ω)) (volterraOpenPSlice j a b ω) p)

theorem hasGeneralizedAbelKernel_def (j : ℕ) (a b : ℝ) (m : ℕ) (K : ℝ × ℝ → ℝ) :
    HasGeneralizedAbelKernel j a b m K ↔
      ContinuousOn K (volterraTriangle j a b) ∧
      (∀ ω ∈ Icc a b, IsTimesDifferentiableOn (m + 1) (fun p ↦ K (p, ω))
        (volterraOpenPSlice j a b ω)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ m + 1 → ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (volterraTriangle j a b) ∧
        ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
          G (p, ω) = ((-1 : ℝ) ^ j * (p - ω)) ^ (i - 1) *
            iteratedDerivWithin i (fun r ↦ K (r, ω)) (volterraOpenPSlice j a b ω) p) := by rfl

@[simp, grind =]
theorem hasGeneralizedAbelKernel_iff {j : ℕ} {a b : ℝ} {m : ℕ} {K : ℝ × ℝ → ℝ} :
    HasGeneralizedAbelKernel j a b m K ↔
      ContinuousOn K (volterraTriangle j a b) ∧
      (∀ ω ∈ Icc a b, IsTimesDifferentiableOn (m + 1) (fun p ↦ K (p, ω))
        (volterraOpenPSlice j a b ω)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ m + 1 → ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (volterraTriangle j a b) ∧
        ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
          G (p, ω) = ((-1 : ℝ) ^ j * (p - ω)) ^ (i - 1) *
            iteratedDerivWithin i (fun r ↦ K (r, ω)) (volterraOpenPSlice j a b ω) p) := by rfl

theorem HasGeneralizedAbelKernel.continuousOn {j : ℕ} {a b : ℝ} {m : ℕ} {K : ℝ × ℝ → ℝ}
    (hK : HasGeneralizedAbelKernel j a b m K) : ContinuousOn K (volterraTriangle j a b) := hK.1

theorem HasGeneralizedAbelKernel.mono {j : ℕ} {a b : ℝ} {m n : ℕ} {K : ℝ × ℝ → ℝ}
    (hK : HasGeneralizedAbelKernel j a b m K) (hnm : n ≤ m) :
    HasGeneralizedAbelKernel j a b n K :=
  ⟨hK.1, fun ω hω ↦ (hK.2.1 ω hω).mono (Nat.add_le_add_right hnm 1),
    fun i hi1 hi2 ↦ hK.2.2 i hi1 (hi2.trans (Nat.add_le_add_right hnm 1))⟩

/-- Continuous scaled $i$-th partial derivative $G_i$ on `volterraTriangle j a b` extracted from
`HasGeneralizedAbelKernel j a b m K` (with $G_0 = K$). -/
def generalizedAbelScaledDeriv (j : ℕ) (a b : ℝ) (m : ℕ) (K : ℝ × ℝ → ℝ)
    (hK : HasGeneralizedAbelKernel j a b m K) (i : ℕ) : ℝ × ℝ → ℝ :=
  if hi : 1 ≤ i ∧ i ≤ m + 1 then (hK.2.2 i hi.1 hi.2).choose else K

@[simp, grind =]
theorem generalizedAbelScaledDeriv_zero (j : ℕ) (a b : ℝ) (m : ℕ) (K : ℝ × ℝ → ℝ)
    (hK : HasGeneralizedAbelKernel j a b m K) :
    generalizedAbelScaledDeriv j a b m K hK 0 = K := by simp [generalizedAbelScaledDeriv]

theorem generalizedAbelScaledDeriv_continuousOn {j : ℕ} {a b : ℝ} {m : ℕ} {K : ℝ × ℝ → ℝ}
    (hK : HasGeneralizedAbelKernel j a b m K) {i : ℕ} (hi : i ≤ m + 1) :
    ContinuousOn (generalizedAbelScaledDeriv j a b m K hK i) (volterraTriangle j a b) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simpa using hK.1
  · have hcond : 1 ≤ i ∧ i ≤ m + 1 := ⟨hi_pos, hi⟩
    simp only [generalizedAbelScaledDeriv, hcond]; exact (hK.2.2 i hcond.1 hcond.2).choose_spec.1

theorem generalizedAbelScaledDeriv_eq_offDiag {j : ℕ} {a b : ℝ} {m : ℕ} {K : ℝ × ℝ → ℝ}
    (hK : HasGeneralizedAbelKernel j a b m K) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ m + 1)
    {p ω : ℝ} (hpω : (p, ω) ∈ volterraOffDiag j a b) :
    generalizedAbelScaledDeriv j a b m K hK i (p, ω) =
      ((-1 : ℝ) ^ j * (p - ω)) ^ (i - 1) *
        iteratedDerivWithin i (fun r ↦ K (r, ω)) (volterraOpenPSlice j a b ω) p := by
  have hcond : 1 ≤ i ∧ i ≤ m + 1 := ⟨hi1, hi2⟩
  simp only [generalizedAbelScaledDeriv, hcond]
  exact (hK.2.2 i hcond.1 hcond.2).choose_spec.2 p ω hpω

/-- At `m = 0`, `HasGeneralizedAbelKernel j a b 0 K` is equivalent to
`HasContinuousFstDerivOnVolterra j a b K`. -/
theorem hasGeneralizedAbelKernel_zero_iff {j : ℕ} (hj : j = 0 ∨ j = 1) (a b : ℝ)
    (K : ℝ × ℝ → ℝ) :
    HasGeneralizedAbelKernel j a b 0 K ↔ HasContinuousFstDerivOnVolterra j a b K := by
  refine ⟨fun hK ↦ HasContinuousFstDerivOnVolterra.of_hasDerivWithinAt hK.1
      (generalizedAbelScaledDeriv_continuousOn hK le_rfl) fun p ω hpω ↦ ?_,
    fun hK ↦ ⟨hK.continuousOn, fun ω hω ↦ isTimesDifferentiableOn_iff.mpr fun i hi p hp ↦ ?_,
      fun i hi1 hi2 ↦ ?_⟩⟩
  · obtain ⟨hω, hp⟩ := mem_volterraOpenPSlice_of_offDiag hj hpω
    have hdiff := isTimesDifferentiableOn_iff.mp (hK.2.1 ω hω) 0 zero_lt_one p hp
    have heq := generalizedAbelScaledDeriv_eq_offDiag hK le_rfl le_rfl hpω
    simp only [iteratedDerivWithin_zero] at hdiff
    simp only [Nat.sub_self, pow_zero, one_mul, iteratedDerivWithin_one] at heq
    rw [heq]; exact hdiff.hasDerivWithinAt
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    simpa only [iteratedDerivWithin_zero] using (volterraFstDeriv_hasDerivWithinAt hK
      ((mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω).mpr hp)).differentiableWithinAt
  · obtain rfl : i = 1 := by omega
    refine ⟨volterraFstDeriv j a b K hK, volterraFstDeriv_continuousOn hK, fun p ω hpω ↦ ?_⟩
    obtain ⟨hω, hp⟩ := mem_volterraOpenPSlice_of_offDiag hj hpω
    simp only [Nat.sub_self, pow_zero, one_mul, iteratedDerivWithin_one]
    exact ((volterraFstDeriv_hasDerivWithinAt hK hpω).derivWithin
      (uniqueDiffOn_volterraOpenPSlice hj hω p hp)).symm

/-- Sufficient smoothness hypothesis for Corollaries 3.4 & 3.5: `K` is continuous on
`volterraTriangle j a b`, `(m + 1)`-times
differentiable in the first variable on every off-diagonal slice, and every derivative
`K^{(i)}` (`1 ≤ i ≤ m + 1`) extends continuously to `volterraTriangle j a b`. -/
def HasSmoothVolterraDerivs (j : ℕ) (a b : ℝ) (m : ℕ) (K : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn K (volterraTriangle j a b) ∧
  (∀ ω ∈ Icc a b, IsTimesDifferentiableOn (m + 1) (fun p ↦ K (p, ω))
    (volterraOpenPSlice j a b ω)) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ m + 1 → ∃ Ki : ℝ × ℝ → ℝ, ContinuousOn Ki (volterraTriangle j a b) ∧
    ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
      Ki (p, ω) = iteratedDerivWithin i (fun r ↦ K (r, ω)) (volterraOpenPSlice j a b ω) p)

theorem hasSmoothVolterraDerivs_def (j : ℕ) (a b : ℝ) (m : ℕ) (K : ℝ × ℝ → ℝ) :
    HasSmoothVolterraDerivs j a b m K ↔
      ContinuousOn K (volterraTriangle j a b) ∧
      (∀ ω ∈ Icc a b, IsTimesDifferentiableOn (m + 1) (fun p ↦ K (p, ω))
        (volterraOpenPSlice j a b ω)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ m + 1 → ∃ Ki : ℝ × ℝ → ℝ, ContinuousOn Ki (volterraTriangle j a b) ∧
        ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
          Ki (p, ω) = iteratedDerivWithin i (fun r ↦ K (r, ω)) (volterraOpenPSlice j a b ω) p) := by
  rfl

@[simp, grind =]
theorem hasSmoothVolterraDerivs_iff {j : ℕ} {a b : ℝ} {m : ℕ} {K : ℝ × ℝ → ℝ} :
    HasSmoothVolterraDerivs j a b m K ↔
      ContinuousOn K (volterraTriangle j a b) ∧
      (∀ ω ∈ Icc a b, IsTimesDifferentiableOn (m + 1) (fun p ↦ K (p, ω))
        (volterraOpenPSlice j a b ω)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ m + 1 → ∃ Ki : ℝ × ℝ → ℝ, ContinuousOn Ki (volterraTriangle j a b) ∧
        ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
          Ki (p, ω) = iteratedDerivWithin i (fun r ↦ K (r, ω)) (volterraOpenPSlice j a b ω) p) := by
  rfl

theorem HasSmoothVolterraDerivs.continuousOn {j : ℕ} {a b : ℝ} {m : ℕ} {K : ℝ × ℝ → ℝ}
    (hK : HasSmoothVolterraDerivs j a b m K) : ContinuousOn K (volterraTriangle j a b) := hK.1

theorem HasSmoothVolterraDerivs.mono {j : ℕ} {a b : ℝ} {m n : ℕ} {K : ℝ × ℝ → ℝ}
    (hK : HasSmoothVolterraDerivs j a b m K) (hnm : n ≤ m) :
    HasSmoothVolterraDerivs j a b n K :=
  ⟨hK.1, fun ω hω ↦ (hK.2.1 ω hω).mono (Nat.add_le_add_right hnm 1),
    fun i hi1 hi2 ↦ hK.2.2 i hi1 (hi2.trans (Nat.add_le_add_right hnm 1))⟩

private def smoothVolterraDeriv {j : ℕ} {a b : ℝ} {m : ℕ} {K : ℝ × ℝ → ℝ}
    (hK : HasSmoothVolterraDerivs j a b m K) (i : ℕ) : ℝ × ℝ → ℝ :=
  if hi : 1 ≤ i ∧ i ≤ m + 1 then (hK.2.2 i hi.1 hi.2).choose else K

private lemma smoothVolterraDeriv_continuousOn {j : ℕ} {a b : ℝ} {m : ℕ} {K : ℝ × ℝ → ℝ}
    (hK : HasSmoothVolterraDerivs j a b m K) {i : ℕ} (hi : i ≤ m + 1) :
    ContinuousOn (smoothVolterraDeriv hK i) (volterraTriangle j a b) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp [smoothVolterraDeriv, hK.1]
  · have hc : 1 ≤ i ∧ i ≤ m + 1 := ⟨hi_pos, hi⟩
    simp only [smoothVolterraDeriv, hc]; exact (hK.2.2 i hc.1 hc.2).choose_spec.1

private lemma smoothVolterraDeriv_eq_offDiag {j : ℕ} {a b : ℝ} {m : ℕ} {K : ℝ × ℝ → ℝ}
    (hK : HasSmoothVolterraDerivs j a b m K) {i : ℕ} (hi : i ≤ m + 1)
    {p ω : ℝ} (hpω : (p, ω) ∈ volterraOffDiag j a b) :
    smoothVolterraDeriv hK i (p, ω) =
      iteratedDerivWithin i (fun r ↦ K (r, ω)) (volterraOpenPSlice j a b ω) p := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp [smoothVolterraDeriv]
  · have hc : 1 ≤ i ∧ i ≤ m + 1 := ⟨hi_pos, hi⟩
    simp only [smoothVolterraDeriv, hc]; exact (hK.2.2 i hc.1 hc.2).choose_spec.2 p ω hpω

private lemma iteratedDerivWithin_const_of_ne_zero {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b ω c : ℝ} (hω : ω ∈ Icc a b) {i : ℕ} (hi : i ≠ 0) {p : ℝ}
    (hp : p ∈ volterraOpenPSlice j a b ω) :
    iteratedDerivWithin i (fun _ : ℝ ↦ c) (volterraOpenPSlice j a b ω) p = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨k, rfl⟩
  clear hi
  induction k generalizing p with
  | zero =>
    simpa only [iteratedDerivWithin_one] using
      (hasDerivWithinAt_const p _ c).derivWithin (uniqueDiffOn_volterraOpenPSlice hj hω p hp)
  | succ k ih =>
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun _ hr ↦ ih hr) (ih hp)]
    exact (hasDerivWithinAt_const p _ 0).derivWithin (uniqueDiffOn_volterraOpenPSlice hj hω p hp)

/-- Any constant kernel satisfies `HasSmoothVolterraDerivs`. -/
theorem HasSmoothVolterraDerivs.const {j : ℕ} (hj : j = 0 ∨ j = 1) (a b : ℝ) (m : ℕ) (c : ℝ) :
    HasSmoothVolterraDerivs j a b m (fun _ : ℝ × ℝ ↦ c) := by
  refine ⟨continuousOn_const, fun ω hω ↦ isTimesDifferentiableOn_iff.mpr fun i _ ↦ ?_,
      fun i hi1 _ ↦ ⟨fun _ ↦ 0, continuousOn_const, fun p _ hpω ↦ ?_⟩⟩
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · exact (differentiableOn_const (0 : ℝ)).congr fun _ hr ↦
        iteratedDerivWithin_const_of_ne_zero hj hω hi0 hr
  · obtain ⟨hω, hp⟩ := mem_volterraOpenPSlice_of_offDiag hj hpω
    exact (iteratedDerivWithin_const_of_ne_zero hj hω (by omega) hp).symm

/-- Construct `HasSmoothVolterraDerivs` from an explicit chain of continuous derivative
extensions `Ki : ℕ → ℝ × ℝ → ℝ` (`Ki 0 = K`) satisfying slicewise `HasDerivWithinAt` on
`volterraOffDiag j a b`. -/
theorem HasSmoothVolterraDerivs.of_hasDerivWithinAt_seq {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b : ℝ} {m : ℕ} {K : ℝ × ℝ → ℝ} (Ki : ℕ → ℝ × ℝ → ℝ) (hK0 : ∀ q, Ki 0 q = K q)
    (hcont : ∀ i ≤ m + 1, ContinuousOn (Ki i) (volterraTriangle j a b))
    (hd : ∀ i ≤ m, ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
      HasDerivWithinAt (fun r ↦ Ki i (r, ω)) (Ki (i + 1) (p, ω))
        (volterraOpenPSlice j a b ω) p) :
    HasSmoothVolterraDerivs j a b m K := by
  have heq : ∀ i ≤ m + 1, ∀ ω ∈ Icc a b,
      EqOn (iteratedDerivWithin i (fun r ↦ K (r, ω)) (volterraOpenPSlice j a b ω))
        (fun r ↦ Ki i (r, ω)) (volterraOpenPSlice j a b ω) := by
    intro i hi ω hω; induction i with
    | zero => intro r _; simp [hK0]
    | succ i ih =>
      intro r hr
      rw [iteratedDerivWithin_succ, derivWithin_congr (ih (Nat.le_of_succ_le hi))
        (ih (Nat.le_of_succ_le hi) hr)]
      exact (hd i (Nat.lt_succ_iff.mp hi) r ω
        ((mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω).mpr hr)).derivWithin
        (uniqueDiffOn_volterraOpenPSlice hj hω r hr)
  refine ⟨(hcont 0 (Nat.zero_le _)).congr fun q _ ↦ (hK0 q).symm,
      fun ω hω ↦ isTimesDifferentiableOn_iff.mpr fun i hi p hp ↦ ?_,
      fun i hi1 hi2 ↦ ⟨Ki i, hcont i hi2, fun p ω hpω ↦ ?_⟩⟩
  · exact (hd i (by omega) p ω ((mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω).mpr
      hp)).differentiableWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun _ hr ↦ heq i hi.le ω hω hr) (heq i hi.le ω hω hp)
  · obtain ⟨hω, hp⟩ := mem_volterraOpenPSlice_of_offDiag hj hpω; exact (heq i hi2 ω hω hp).symm

/-- Every kernel satisfying `HasSmoothVolterraDerivs j a b m K` satisfies
`HasGeneralizedAbelKernel j a b m K` (structural hypothesis of Corollary 3.4 `\label{corr1}`). -/
theorem HasSmoothVolterraDerivs.toHasGeneralizedAbelKernel {j : ℕ} {a b : ℝ} {m : ℕ}
    {K : ℝ × ℝ → ℝ} (hK : HasSmoothVolterraDerivs j a b m K) :
    HasGeneralizedAbelKernel j a b m K :=
  ⟨hK.1, hK.2.1, fun i _ hi2 ↦
    ⟨fun q ↦ ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ (i - 1) * smoothVolterraDeriv hK i q,
      (((continuous_const.mul (continuous_fst.sub continuous_snd)).pow (i - 1)).continuousOn).mul
        (smoothVolterraDeriv_continuousOn hK hi2), fun _ _ hpω ↦ by
          dsimp only; rw [smoothVolterraDeriv_eq_offDiag hK hi2 hpω]⟩⟩

/-- Closure of `HasSmoothVolterraDerivs` under pointwise multiplication. -/
theorem HasSmoothVolterraDerivs.mul {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} {m : ℕ}
    {K₁ K₂ : ℝ × ℝ → ℝ} (hK₁ : HasSmoothVolterraDerivs j a b m K₁)
    (hK₂ : HasSmoothVolterraDerivs j a b m K₂) :
    HasSmoothVolterraDerivs j a b m (fun q ↦ K₁ q * K₂ q) := by
  refine ⟨hK₁.1.mul hK₂.1, fun ω hω ↦ IsTimesDifferentiableOn.mul
      (uniqueDiffOn_volterraOpenPSlice hj hω) (hK₁.2.1 ω hω) (hK₂.2.1 ω hω),
      fun i _ hi2 ↦ ⟨fun q ↦ ∑ r ∈ Finset.range (i + 1),
        (i.choose r : ℝ) * smoothVolterraDeriv hK₁ (i - r) q * smoothVolterraDeriv hK₂ r q,
        continuousOn_sum fun r hr ↦ by
          have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          exact (continuousOn_const.mul (smoothVolterraDeriv_continuousOn hK₁ (by omega))).mul
            (smoothVolterraDeriv_continuousOn hK₂ (by omega)), fun p ω hpω ↦ ?_⟩⟩
  obtain ⟨hω, hp⟩ := mem_volterraOpenPSlice_of_offDiag hj hpω
  rw [iteratedDerivWithin_mul_of_isTimesDifferentiableOn (uniqueDiffOn_volterraOpenPSlice hj hω)
    ((hK₁.2.1 ω hω).mono hi2) ((hK₂.2.1 ω hω).mono hi2) hp]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [smoothVolterraDeriv_eq_offDiag hK₁ (by omega) hpω,
    smoothVolterraDeriv_eq_offDiag hK₂ (by omega) hpω]

/-- Closure of `HasSmoothVolterraDerivs` under finite products (`Finset.prod`). -/
theorem HasSmoothVolterraDerivs.finset_prod {ι : Type*} {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b : ℝ} {m : ℕ} {s : Finset ι} {Ks : ι → ℝ × ℝ → ℝ}
    (hKs : ∀ i ∈ s, HasSmoothVolterraDerivs j a b m (Ks i)) :
    HasSmoothVolterraDerivs j a b m (fun q ↦ ∏ i ∈ s, Ks i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasSmoothVolterraDerivs.const hj a b m 1
  | @insert k s hk ih =>
    simpa only [Finset.prod_insert hk] using (hKs k (Finset.mem_insert_self k s)).mul hj
      (ih fun i hi ↦ hKs i (Finset.mem_insert_of_mem hi))

/-- Product of a `HasGeneralizedAbelKernel` kernel with a `HasSmoothVolterraDerivs` kernel
satisfies `HasGeneralizedAbelKernel` (Corollary 3.5 `\label{corr2}`). -/
theorem HasGeneralizedAbelKernel.mul_smooth {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} {m : ℕ}
    {K₁ J : ℝ × ℝ → ℝ} (hK₁ : HasGeneralizedAbelKernel j a b m K₁)
    (hJ : HasSmoothVolterraDerivs j a b m J) :
    HasGeneralizedAbelKernel j a b m (fun q ↦ K₁ q * J q) := by
  refine ⟨hK₁.1.mul hJ.1, fun ω hω ↦ IsTimesDifferentiableOn.mul
      (uniqueDiffOn_volterraOpenPSlice hj hω) (hK₁.2.1 ω hω) (hJ.2.1 ω hω),
      fun i _ hi2 ↦ ?_⟩
  let G : ℝ × ℝ → ℝ := fun q ↦
    ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ (i - 1) * K₁ q * smoothVolterraDeriv hJ i q +
      ∑ r ∈ Finset.Icc 1 i, (i.choose r : ℝ) * ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ (i - r) *
        smoothVolterraDeriv hJ (i - r) q * generalizedAbelScaledDeriv j a b m K₁ hK₁ r q
  refine ⟨G, (((((continuous_const.mul (continuous_fst.sub continuous_snd)).pow
        (i - 1)).continuousOn).mul hK₁.1).mul (smoothVolterraDeriv_continuousOn hJ hi2)).add
      (continuousOn_sum fun r hr ↦ by
        have hri : r ≤ i := (Finset.mem_Icc.mp hr).2
        exact ((continuousOn_const.mul (((continuous_const.mul
          (continuous_fst.sub continuous_snd)).pow (i - r)).continuousOn)).mul
          (smoothVolterraDeriv_continuousOn hJ (by omega))).mul
          (generalizedAbelScaledDeriv_continuousOn hK₁ (by omega))), fun p ω hpω ↦ ?_⟩
  obtain ⟨hω, hp⟩ := mem_volterraOpenPSlice_of_offDiag hj hpω
  rw [show (fun r ↦ K₁ (r, ω) * J (r, ω)) = (fun r ↦ J (r, ω) * K₁ (r, ω)) from
      funext fun _ ↦ mul_comm _ _,
    iteratedDerivWithin_mul_of_isTimesDifferentiableOn (uniqueDiffOn_volterraOpenPSlice hj hω)
      ((hJ.2.1 ω hω).mono hi2) ((hK₁.2.1 ω hω).mono hi2) hp,
    Finset.mul_sum, sum_range_succ_eq_zero_add_Icc i]
  dsimp only [G]
  refine congr_arg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r hr ↦ ?_)
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      iteratedDerivWithin_zero]
    rw [smoothVolterraDeriv_eq_offDiag hJ hi2 hpω]; ring
  · obtain ⟨hr1, hri⟩ := Finset.mem_Icc.mp hr
    rw [smoothVolterraDeriv_eq_offDiag hJ (by omega) hpω,
      generalizedAbelScaledDeriv_eq_offDiag hK₁ hr1 (by omega) hpω,
      show ((-1 : ℝ) ^ j * (p - ω)) ^ (i - 1) =
        ((-1 : ℝ) ^ j * (p - ω)) ^ (i - r) * ((-1 : ℝ) ^ j * (p - ω)) ^ (r - 1) by
        rw [← pow_add]; congr 1; omega]
    ring

/-! ### 3. Leibniz coefficients, iterated antiderivatives, and reduced kernel $L_\alpha$ -/

/-- Generalized Leibniz coefficients $c_{i,k}$ from equation (3.12) of `arXiv:2306.08180v1`:
$c_{i,k} = (-1)^{j(k - i)} \binom{k}{i} \prod_{q=0}^{k - 1 - i} (\alpha - q)$. -/
def abelLeibnizCoeff (j : ℕ) (α : ℝ) (i k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (j * (k - i)) * (k.choose i : ℝ) * ∏ q ∈ Finset.range (k - i), (α - (q : ℝ))

theorem abelLeibnizCoeff_def (j : ℕ) (α : ℝ) (i k : ℕ) :
    abelLeibnizCoeff j α i k = (-1 : ℝ) ^ (j * (k - i)) * (k.choose i : ℝ) *
      ∏ q ∈ Finset.range (k - i), (α - (q : ℝ)) := by rfl

@[simp, grind =]
theorem abelLeibnizCoeff_apply (j : ℕ) (α : ℝ) (i k : ℕ) :
    abelLeibnizCoeff j α i k = (-1 : ℝ) ^ (j * (k - i)) * (k.choose i : ℝ) *
      ∏ q ∈ Finset.range (k - i), (α - (q : ℝ)) := by rfl

theorem abelLeibnizCoeff_self (j : ℕ) (α : ℝ) (k : ℕ) : abelLeibnizCoeff j α k k = 1 := by
  simp [abelLeibnizCoeff]

/-- For `α = m - β` with `β < 1`, the leading Leibniz coefficient `abelLeibnizCoeff j α 0 m` is
nonzero. -/
theorem abelLeibnizCoeff_zero_ne_zero (j : ℕ) {β : ℝ} (hβ1 : β < 1) (m : ℕ) :
    abelLeibnizCoeff j ((m : ℝ) - β) 0 m ≠ 0 := by
  simp only [abelLeibnizCoeff_apply, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    ne_eq, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or]
  rw [← ne_eq, Finset.prod_ne_zero_iff]
  intro q hq
  have hqm : (q : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hq
  linarith

/-- The `k`-fold signed Volterra slice antiderivative
`h ↦ (p ↦ (-1)^j * ∫ r in volterraSlice j a b p, ...)^k h p`. -/
def iteratedVolterraAntideriv (j : ℕ) (a b : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, h => h
  | k + 1, h => fun p ↦
      (-1 : ℝ) ^ j * ∫ r in volterraSlice j a b p, iteratedVolterraAntideriv j a b k h r

@[simp, grind =]
theorem iteratedVolterraAntideriv_zero (j : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    iteratedVolterraAntideriv j a b 0 h = h := by rfl

theorem iteratedVolterraAntideriv_succ (j : ℕ) (a b : ℝ) (k : ℕ) (h : ℝ → ℝ) :
    iteratedVolterraAntideriv j a b (k + 1) h = fun p ↦ (-1 : ℝ) ^ j *
      ∫ r in volterraSlice j a b p, iteratedVolterraAntideriv j a b k h r := by rfl

@[simp, grind =]
theorem iteratedVolterraAntideriv_succ_apply (j : ℕ) (a b : ℝ) (k : ℕ) (h : ℝ → ℝ) (p : ℝ) :
    iteratedVolterraAntideriv j a b (k + 1) h p = (-1 : ℝ) ^ j *
      ∫ r in volterraSlice j a b p, iteratedVolterraAntideriv j a b k h r := by rfl

/-- Each iterate `iteratedVolterraAntideriv j a b k h` is integrable on `Icc a b` whenever `h` is
integrable on `Icc a b`. -/
theorem iteratedVolterraAntideriv_integrableOn_Icc {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    (k : ℕ) {h : ℝ → ℝ} (hh : IntegrableOn h (Icc a b) volume) :
    IntegrableOn (iteratedVolterraAntideriv j a b k h) (Icc a b) volume := by
  induction k with
  | zero => simpa using hh
  | succ _ ih =>
    exact (continuousOn_const.mul (continuousOn_setIntegral_volterraSlice hj ih)).integrableOn_Icc

/-- Congruence of `iteratedVolterraAntideriv j a b k` under a.e. equality on `Icc a b`. -/
theorem iteratedVolterraAntideriv_congr_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (k : ℕ)
    {h₁ h₂ : ℝ → ℝ} (heq : h₁ =ᵐ[volume.restrict (Icc a b)] h₂) :
    iteratedVolterraAntideriv j a b k h₁ =ᵐ[volume.restrict (Icc a b)]
      iteratedVolterraAntideriv j a b k h₂ := by
  induction k with
  | zero => simpa using heq
  | succ k ih =>
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    simp only [iteratedVolterraAntideriv_succ_apply]
    exact congrArg _ <| setIntegral_congr_ae (measurableSet_volterraSlice j a b p)
      ((ae_restrict_iff' (measurableSet_volterraSlice j a b p)).mp
        (ih.filter_mono (ae_mono (Measure.restrict_mono (volterraSlice_subset_Icc hj hp) le_rfl))))

/-- Vanishing of `iteratedVolterraAntideriv j a b k h` a.e. on `Icc a b` implies `h = 0` a.e. -/
theorem iteratedVolterraAntideriv_eq_zero_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (k : ℕ)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Icc a b) volume)
    (hzero : iteratedVolterraAntideriv j a b k h =ᵐ[volume.restrict (Icc a b)] 0) :
    h =ᵐ[volume.restrict (Icc a b)] 0 := by
  induction k with
  | zero => simpa using hzero
  | succ k ih =>
    refine ih (ae_eq_zero_of_ae_setIntegral_volterraSlice_eq_zero hj
      (iteratedVolterraAntideriv_integrableOn_Icc hj k hh) ?_)
    filter_upwards [hzero] with p hp
    simp only [iteratedVolterraAntideriv_succ_apply, Pi.zero_apply] at hp ⊢
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero j (by norm_num))

/-- Injectivity of `iteratedVolterraAntideriv j a b k` up to a.e. equality on `Icc a b`. -/
theorem iteratedVolterraAntideriv_injective_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (k : ℕ)
    {h₁ h₂ : ℝ → ℝ} (hh₁ : IntegrableOn h₁ (Icc a b) volume)
    (hh₂ : IntegrableOn h₂ (Icc a b) volume)
    (heq : iteratedVolterraAntideriv j a b k h₁ =ᵐ[volume.restrict (Icc a b)]
      iteratedVolterraAntideriv j a b k h₂) :
    h₁ =ᵐ[volume.restrict (Icc a b)] h₂ := by
  have hsub_eq : iteratedVolterraAntideriv j a b k (h₁ - h₂) =ᵐ[volume.restrict (Icc a b)]
      iteratedVolterraAntideriv j a b k h₁ - iteratedVolterraAntideriv j a b k h₂ := by
    clear heq; induction k with
    | zero => rfl
    | succ k ih =>
      filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
      have hsub := volterraSlice_subset_Icc hj hp
      simp only [iteratedVolterraAntideriv_succ_apply, Pi.sub_apply]
      rw [setIntegral_congr_ae (measurableSet_volterraSlice j a b p)
        ((ae_restrict_iff' (measurableSet_volterraSlice j a b p)).mp
          (ih.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))))]
      simp only [Pi.sub_apply]
      rw [integral_sub ((iteratedVolterraAntideriv_integrableOn_Icc hj k hh₁).mono_set hsub)
          ((iteratedVolterraAntideriv_integrableOn_Icc hj k hh₂).mono_set hsub), mul_sub]
  exact (iteratedVolterraAntideriv_eq_zero_ae hj k (hh₁.sub hh₂) (by
    filter_upwards [hsub_eq, heq] with p h1 h2; simp [h1, h2])).mono fun _ ↦ sub_eq_zero.mp

/-- The reduced weakly singular Volterra kernel $L_\alpha$ from Theorem 3.2. -/
def generalizedAbelReducedKernel (j : ℕ) (a b : ℝ) (m : ℕ) (β : ℝ) (K : ℝ × ℝ → ℝ)
    (hK : HasGeneralizedAbelKernel j a b m K) (q : ℝ × ℝ) : ℝ :=
  abelLeibnizCoeff j ((m : ℝ) - β) 0 m * K q + ((-1 : ℝ) ^ j * (q.1 - q.2)) *
    ∑ i ∈ Finset.Icc 1 m,
      abelLeibnizCoeff j ((m : ℝ) - β) i m * generalizedAbelScaledDeriv j a b m K hK i q

theorem generalizedAbelReducedKernel_def (j : ℕ) (a b : ℝ) (m : ℕ) (β : ℝ) (K : ℝ × ℝ → ℝ)
    (hK : HasGeneralizedAbelKernel j a b m K) :
    generalizedAbelReducedKernel j a b m β K hK = fun q ↦
      abelLeibnizCoeff j ((m : ℝ) - β) 0 m * K q + ((-1 : ℝ) ^ j * (q.1 - q.2)) *
        ∑ i ∈ Finset.Icc 1 m, abelLeibnizCoeff j ((m : ℝ) - β) i m *
          generalizedAbelScaledDeriv j a b m K hK i q := by rfl

@[simp, grind =]
theorem generalizedAbelReducedKernel_apply (j : ℕ) (a b : ℝ) (m : ℕ) (β : ℝ) (K : ℝ × ℝ → ℝ)
    (hK : HasGeneralizedAbelKernel j a b m K) (q : ℝ × ℝ) :
    generalizedAbelReducedKernel j a b m β K hK q =
      abelLeibnizCoeff j ((m : ℝ) - β) 0 m * K q + ((-1 : ℝ) ^ j * (q.1 - q.2)) *
        ∑ i ∈ Finset.Icc 1 m, abelLeibnizCoeff j ((m : ℝ) - β) i m *
          generalizedAbelScaledDeriv j a b m K hK i q := by rfl

@[simp]
theorem generalizedAbelReducedKernel_zero_m (j : ℕ) (a b β : ℝ) (K : ℝ × ℝ → ℝ)
    (hK : HasGeneralizedAbelKernel j a b 0 K) :
    generalizedAbelReducedKernel j a b 0 β K hK = K := by
  ext q; simp [generalizedAbelReducedKernel]

theorem generalizedAbelReducedKernel_diag (j : ℕ) (a b : ℝ) (m : ℕ) (β : ℝ) (K : ℝ × ℝ → ℝ)
    (hK : HasGeneralizedAbelKernel j a b m K) (p : ℝ) :
    generalizedAbelReducedKernel j a b m β K hK (p, p) =
      abelLeibnizCoeff j ((m : ℝ) - β) 0 m * K (p, p) := by
  simp [generalizedAbelReducedKernel]

theorem generalizedAbelReducedKernel_diag_ne_zero (j : ℕ) (a b : ℝ) (m : ℕ) {β : ℝ}
    (hβ1 : β < 1) {K : ℝ × ℝ → ℝ} (hK : HasGeneralizedAbelKernel j a b m K) {p : ℝ}
    (hKp : K (p, p) ≠ 0) :
    generalizedAbelReducedKernel j a b m β K hK (p, p) ≠ 0 :=
  (generalizedAbelReducedKernel_diag j a b m β K hK p).symm ▸
    mul_ne_zero (abelLeibnizCoeff_zero_ne_zero j hβ1 m) hKp

theorem generalizedAbelReducedKernel_continuousOn {j : ℕ} {a b : ℝ} {m : ℕ} (β : ℝ)
    {K : ℝ × ℝ → ℝ} (hK : HasGeneralizedAbelKernel j a b m K) :
    ContinuousOn (generalizedAbelReducedKernel j a b m β K hK) (volterraTriangle j a b) := by
  refine (continuousOn_const.mul hK.1).add
    (((continuous_const.mul (continuous_fst.sub continuous_snd)).continuousOn).mul
      (continuousOn_sum fun i hi ↦ ?_))
  have him : i ≤ m := (Finset.mem_Icc.mp hi).2
  exact continuousOn_const.mul (generalizedAbelScaledDeriv_continuousOn hK (by omega))

/-- The reduced kernel `generalizedAbelReducedKernel j a b m β K hK` has a continuous
first-variable partial derivative on `volterraTriangle j a b`. -/
theorem hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel {j : ℕ}
    (hj : j = 0 ∨ j = 1) {a b : ℝ} {m : ℕ} (β : ℝ) {K : ℝ × ℝ → ℝ}
    (hK : HasGeneralizedAbelKernel j a b m K) :
    HasContinuousFstDerivOnVolterra j a b (generalizedAbelReducedKernel j a b m β K hK) := by
  let G := generalizedAbelScaledDeriv j a b m K hK
  let Lp : ℝ × ℝ → ℝ := fun q ↦ abelLeibnizCoeff j ((m : ℝ) - β) 0 m * G 1 q +
    ∑ i ∈ Finset.Icc 1 m, abelLeibnizCoeff j ((m : ℝ) - β) i m *
      ((-1 : ℝ) ^ j * (i : ℝ) * G i q + G (i + 1) q)
  refine HasContinuousFstDerivOnVolterra.of_hasDerivWithinAt (Kp := Lp)
    (generalizedAbelReducedKernel_continuousOn β hK)
    ((continuousOn_const.mul (generalizedAbelScaledDeriv_continuousOn hK (by omega))).add
      (continuousOn_sum fun i hi ↦ by
        have him : i ≤ m := (Finset.mem_Icc.mp hi).2
        exact continuousOn_const.mul ((continuousOn_const.mul
          (generalizedAbelScaledDeriv_continuousOn hK (by omega))).add
          (generalizedAbelScaledDeriv_continuousOn hK (by omega))))) fun p ω hpω ↦ ?_
  obtain ⟨hω, hp⟩ := mem_volterraOpenPSlice_of_offDiag hj hpω
  let s := volterraOpenPSlice j a b ω
  have hd0 : HasDerivWithinAt (fun r ↦ abelLeibnizCoeff j ((m : ℝ) - β) 0 m * K (r, ω))
      (abelLeibnizCoeff j ((m : ℝ) - β) 0 m * G 1 (p, ω)) s p := by
    have hdiff0 :=
      (isTimesDifferentiableOn_iff.mp (hK.2.1 ω hω) 0 (Nat.zero_lt_succ m) p hp).hasDerivWithinAt
    have hG1 := generalizedAbelScaledDeriv_eq_offDiag hK le_rfl (by omega) hpω
    simp only [iteratedDerivWithin_zero] at hdiff0
    simp only [Nat.sub_self, pow_zero, one_mul, iteratedDerivWithin_one] at hG1
    dsimp only [G]; rw [hG1]; exact hdiff0.const_mul _
  have hdi : ∀ i ∈ Finset.Icc 1 m, HasDerivWithinAt (fun r ↦ ((-1 : ℝ) ^ j * (r - ω)) *
        (abelLeibnizCoeff j ((m : ℝ) - β) i m * G i (r, ω)))
      (abelLeibnizCoeff j ((m : ℝ) - β) i m *
        ((-1 : ℝ) ^ j * (i : ℝ) * G i (p, ω) + G (i + 1) (p, ω))) s p := by
    intro i hi; obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
    have hp_pow : HasDerivWithinAt (fun r ↦ ((-1 : ℝ) ^ j * (r - ω)) ^ i)
        ((i : ℝ) * ((-1 : ℝ) ^ j * (p - ω)) ^ (i - 1) * (-1 : ℝ) ^ j) s p := by
      convert ((((hasDerivAt_id' p).sub_const ω).const_mul ((-1 : ℝ) ^ j)).pow i).hasDerivWithinAt
        using 1; ring
    have hK_i : HasDerivWithinAt (iteratedDerivWithin i (fun x ↦ K (x, ω)) s)
        (iteratedDerivWithin (i + 1) (fun x ↦ K (x, ω)) s p) s p := by
      rw [iteratedDerivWithin_succ]
      exact (isTimesDifferentiableOn_iff.mp (hK.2.1 ω hω) i (by omega) p hp).hasDerivWithinAt
    have heq_s : EqOn (fun r ↦ ((-1 : ℝ) ^ j * (r - ω)) *
          (abelLeibnizCoeff j ((m : ℝ) - β) i m * G i (r, ω)))
        (fun r ↦ abelLeibnizCoeff j ((m : ℝ) - β) i m *
          (((-1 : ℝ) ^ j * (r - ω)) ^ i * iteratedDerivWithin i (fun x ↦ K (x, ω)) s r)) s := by
      intro r hr; dsimp only [G]
      rw [generalizedAbelScaledDeriv_eq_offDiag hK hi1 (by omega)
        ((mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω).mpr hr),
        ← show ((-1 : ℝ) ^ j * (r - ω)) * ((-1 : ℝ) ^ j * (r - ω)) ^ (i - 1) =
          ((-1 : ℝ) ^ j * (r - ω)) ^ i by rw [← pow_succ', Nat.sub_add_cancel hi1]]
      ring
    refine (((hp_pow.mul hK_i).const_mul _).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall heq_s) (heq_s hp)).congr_deriv ?_
    have hGi := generalizedAbelScaledDeriv_eq_offDiag hK hi1 (by omega) hpω
    have hGi1 := generalizedAbelScaledDeriv_eq_offDiag (i := i + 1) hK (by omega) (by omega) hpω
    simp only [Nat.add_sub_cancel] at hGi1; dsimp only [G]; rw [hGi, hGi1]; ring
  rw [show (fun r ↦ generalizedAbelReducedKernel j a b m β K hK (r, ω)) = fun r ↦
      abelLeibnizCoeff j ((m : ℝ) - β) 0 m * K (r, ω) + ∑ i ∈ Finset.Icc 1 m,
        ((-1 : ℝ) ^ j * (r - ω)) * (abelLeibnizCoeff j ((m : ℝ) - β) i m * G i (r, ω)) from
    funext fun r ↦ by simp only [G, generalizedAbelReducedKernel_apply, Finset.mul_sum]]
  exact hd0.add (HasDerivWithinAt.fun_sum hdi)

end Papers.arxiv_2306_08180

end
end
