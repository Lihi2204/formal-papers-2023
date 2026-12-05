module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.ApproxExistence
public import Papers.arxiv_2303_12522.WeakCompactness

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Helper Lemmas for Weak-Limit Identification and Lifting (`arXiv:2303.12522`)

This module supplies the weak-test identification lemmas, primitive convergence under dominated
convergence, Galerkin fundamental theorem of calculus identities, and continuous multiplication
operator `mulContCLM` used to lift compactness limits to `IsWeakSolution1D`.

## Main declarations

* `Papers.«arxiv-2303.12522».ae_eq_of_forall_indicator_inner_eq`,
  `Papers.«arxiv-2303.12522».ae_eq_of_forall_indicator_inner_basis_eq`: weak-test identification in
  `L¹((0, T); H)`.
* `Papers.«arxiv-2303.12522».tendsto_setIntegral_primitive_inner`: dominated convergence for
  weak-$^*$ convergent Bochner primitives.
* `Papers.«arxiv-2303.12522».galerkin_vel_ftc`, `Papers.«arxiv-2303.12522».galerkin_disp_ftc`:
  fundamental theorem of calculus along Galerkin trajectories.
* `Papers.«arxiv-2303.12522».mulContCLM`: bounded multiplication operator by a continuous test
  function on `L²(a, b)`.

## Source correspondence

* `main.tex`:
  * Section 4.2, proof of Theorem 4.4 (`\label{weakex}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma isFiniteMeasure_Ioo_wl (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma intervalIntegral_eq_setIntegral_Ioo_wl {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- Real `L²(a, b)` inner product expressed as an interval integral on `a..b` (`a ≤ b`). -/
lemma inner_lp_eq_intervalIntegral_wl {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_wl hab]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- Indicator of a constant Hilbert element on a measurable set is integrable on `Ioo 0 T`. -/
lemma integrable_indicator_const_Ioo_wl {H : Type*} [NormedAddCommGroup H] {T : ℝ}
    (S : Set ℝ) (hS : MeasurableSet S) (w : H) :
    Integrable (S.indicator (fun _ ↦ w)) (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_Ioo_wl 0 T
  exact (memLp_indicator_const 2 hS.nullMeasurableSet w
    (Or.inr (measure_ne_top (volume.restrict (Ioo 0 T)) S))).integrable one_le_two

/-- Indicator of a constant Hilbert element on a measurable set belongs to `L²(Ioo 0 T)`. -/
lemma memLp_indicator_const_Ioo_wl {H : Type*} [NormedAddCommGroup H] {T : ℝ}
    (S : Set ℝ) (hS : MeasurableSet S) (w : H) :
    MemLp (S.indicator (fun _ ↦ w)) 2 (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_Ioo_wl 0 T
  exact memLp_indicator_const 2 hS.nullMeasurableSet w
    (Or.inr (measure_ne_top (volume.restrict (Ioo 0 T)) S))

private lemma integral_inner_indicator_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : Measure ℝ}
    {f : ℝ → H} (hf : Integrable f μ) {S : Set ℝ} (hS : MeasurableSet S) (z : H) :
    ⟪z, ∫ t in S, f t ∂μ⟫_ℝ = ∫ t, ⟪f t, S.indicator (fun _ ↦ z) t⟫_ℝ ∂μ := by
  rw [← innerSL_apply_apply (𝕜 := ℝ) z, ← (innerSL ℝ z).integral_comp_comm hf.integrableOn,
    ← MeasureTheory.integral_indicator hS]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ S
  · simp [ht, innerSL_apply_apply, real_inner_comm]
  · simp [ht]

/-- Identify two integrable `H`-valued trajectories on `(0, T)` from inner-product testing
against measurable step indicators `S.indicator (fun _ ↦ w)`. -/
lemma ae_eq_of_forall_indicator_inner_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} {f g : ℝ → H}
    (hf : Integrable f (volume.restrict (Ioo 0 T)))
    (hg : Integrable g (volume.restrict (Ioo 0 T)))
    (h_eq : ∀ (S : Set ℝ), MeasurableSet S → ∀ w : H,
      ∫ t in Ioo 0 T, ⟪f t, S.indicator (fun _ ↦ w) t⟫_ℝ =
        ∫ t in Ioo 0 T, ⟪g t, S.indicator (fun _ ↦ w) t⟫_ℝ) :
    f =ᵐ[volume.restrict (Ioo 0 T)] g := by
  have := isFiniteMeasure_Ioo_wl 0 T
  refine Integrable.ae_eq_of_forall_setIntegral_eq f g hf hg fun S hS _ ↦ ?_
  let μ := volume.restrict (Ioo 0 T)
  let z : H := (∫ t in S, f t ∂μ) - (∫ t in S, g t ∂μ)
  have h1 := integral_inner_indicator_const hf hS z
  have h2 := integral_inner_indicator_const hg hS z
  have h12 : ⟪z, ∫ t in S, f t ∂μ⟫_ℝ = ⟪z, ∫ t in S, g t ∂μ⟫_ℝ :=
    h1.trans ((h_eq S hS z).trans h2.symm)
  have hzz : ⟪z, z⟫_ℝ = 0 := by
    dsimp only [z]
    rw [inner_sub_right, h12, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzz)

/-- Identify two integrable `L²(a, b)`-valued trajectories on `(0, T)` from testing against
step indicators valued in the Dirichlet sine Hilbert basis `intervalSineHilbertBasis hab`. -/
lemma ae_eq_of_forall_indicator_inner_basis_eq {a b T : ℝ} (hab : a < b)
    {f g : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hf : Integrable f (volume.restrict (Ioo 0 T)))
    (hg : Integrable g (volume.restrict (Ioo 0 T)))
    (h_eq : ∀ (S : Set ℝ), MeasurableSet S → ∀ m : ℕ,
      ∫ t in Ioo 0 T, ⟪f t, S.indicator (fun _ ↦ intervalSineHilbertBasis hab m) t⟫_ℝ =
        ∫ t in Ioo 0 T, ⟪g t, S.indicator (fun _ ↦ intervalSineHilbertBasis hab m) t⟫_ℝ) :
    f =ᵐ[volume.restrict (Ioo 0 T)] g := by
  have := isFiniteMeasure_Ioo_wl 0 T
  refine Integrable.ae_eq_of_forall_setIntegral_eq f g hf hg fun S hS _ ↦ ?_
  apply (intervalSineHilbertBasis hab).repr.injective
  ext m
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    integral_inner_indicator_const hf hS _, integral_inner_indicator_const hg hS _]
  exact h_eq S hS m

/-- Convert an interval integral on `0..t` (`t ∈ (0, T)`) against a constant `z` into a set
integral on `Ioo 0 T` against `(Ioo 0 t).indicator (fun _ ↦ z)`. -/
lemma intervalIntegral_inner_eq_setIntegral_indicator {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T t : ℝ} (ht : t ∈ Ioo 0 T)
    (f : ℝ → H) (z : H) :
    ∫ s in (0 : ℝ)..t, ⟪f s, z⟫_ℝ =
      ∫ s in Ioo 0 T, ⟪f s, (Ioo 0 t).indicator (fun _ ↦ z) s⟫_ℝ := by
  have heq_fn : (fun s ↦ ⟪f s, (Ioo 0 t).indicator (fun _ ↦ z) s⟫_ℝ) =
      (Ioo 0 t).indicator (fun s ↦ ⟪f s, z⟫_ℝ) := by
    funext s; by_cases hs : s ∈ Ioo 0 t <;> simp [hs]
  rw [heq_fn, MeasureTheory.integral_indicator (μ := volume.restrict (Ioo 0 T)) measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo_right ht.2.le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]

/-- Dominated convergence for inner products of Bochner primitives against measurable step
indicators. -/
lemma tendsto_setIntegral_primitive_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T M : ℝ} (hT : 0 < T)
    {a₀_seq : ℕ → H} {a₀ : H} (ha₀ : Tendsto a₀_seq atTop (𝓝 a₀))
    {v_seq : ℕ → ℝ → H} {v : ℝ → H}
    (hv_int : ∀ k, Integrable (v_seq k) (volume.restrict (Ioo 0 T)))
    (hv0_int : Integrable v (volume.restrict (Ioo 0 T)))
    (hM : ∀ k, ∫ s in Ioo 0 T, ‖v_seq k s‖ ≤ M)
    (hws_t : ∀ t ∈ Ioo 0 T, ∀ w : H,
      Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t, ⟪v_seq k s, w⟫_ℝ) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, ⟪v s, w⟫_ℝ)))
    {S : Set ℝ} (hS : MeasurableSet S) (w : H) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 T,
      ⟪a₀_seq k + ∫ s in (0 : ℝ)..t, v_seq k s, S.indicator (fun _ ↦ w) t⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T, ⟪a₀ + ∫ s in (0 : ℝ)..t, v s, S.indicator (fun _ ↦ w) t⟫_ℝ)) := by
  have := isFiniteMeasure_Ioo_wl 0 T
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha₀ 1 zero_lt_one
  let B₀ : ℝ := max (‖a₀‖ + 1)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (by omega)⟩ fun k ↦ ‖a₀_seq k‖)
  have ha₀_bd : ∀ k, ‖a₀_seq k‖ ≤ B₀ := fun k ↦ by
    rcases le_or_gt N k with hk | hk
    · have hd : ‖a₀_seq k‖ - ‖a₀‖ ≤ dist (a₀_seq k) a₀ := by
        rw [dist_eq_norm]; exact norm_sub_norm_le _ _
      exact le_trans (by linarith [hN k hk]) (le_max_left _ _)
    · exact le_trans (Finset.le_sup' (fun j ↦ ‖a₀_seq j‖) (Finset.mem_range.2 (by omega)))
        (le_max_right _ _)
  let bound : ℝ → ℝ := fun _ ↦ (B₀ + max M 0) * ‖w‖
  have hbound_int : Integrable bound (volume.restrict (Ioo 0 T)) := integrableOn_const (by simp)
  have hF_meas : ∀ k, AEStronglyMeasurable
      (fun t ↦ ⟪a₀_seq k + ∫ s in (0 : ℝ)..t, v_seq k s, S.indicator (fun _ ↦ w) t⟫_ℝ)
      (volume.restrict (Ioo 0 T)) := fun k ↦ by
    have hcont : ContinuousOn (fun t ↦ a₀_seq k + ∫ s in (0 : ℝ)..t, v_seq k s) (Icc 0 T) :=
      continuousOn_const.add
        (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
          (hv_int k) ⟨le_rfl, hT.le⟩)
    exact ((hcont.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self).inner
      (integrable_indicator_const_Ioo_wl S hS w).aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence bound hF_meas hbound_int ?_ ?_
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hint_le : ‖∫ s in (0 : ℝ)..t, v_seq k s‖ ≤ max M 0 := by
      have h1 : ‖∫ s in (0 : ℝ)..t, v_seq k s‖ ≤ ∫ s in (0 : ℝ)..t, ‖v_seq k s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1.le
      have h2 : ∫ s in (0 : ℝ)..t, ‖v_seq k s‖ ≤ ∫ s in Ioo 0 T, ‖v_seq k s‖ := by
        rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_set (hv_int k).norm (.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo_right ht.2.le h)
      exact h1.trans (h2.trans ((hM k).trans (le_max_left M 0)))
    have hsum_le : ‖a₀_seq k + ∫ s in (0 : ℝ)..t, v_seq k s‖ ≤ B₀ + max M 0 :=
      (norm_add_le _ _).trans (add_le_add (ha₀_bd k) hint_le)
    have hind_le : ‖S.indicator (fun _ ↦ w) t‖ ≤ ‖w‖ := by
      by_cases hts : t ∈ S <;> simp [hts]
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hsum_le hind_le (norm_nonneg _)
        (add_nonneg ((norm_nonneg _).trans (ha₀_bd 0)) (le_max_right M 0)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases hts : t ∈ S
    · simp only [Set.indicator_of_mem hts, inner_add_left]
      have h1 : Tendsto (fun k ↦ ⟪a₀_seq k, w⟫_ℝ) atTop (𝓝 ⟪a₀, w⟫_ℝ) :=
        ((innerSLFlip ℝ w).continuous.continuousAt.tendsto.comp ha₀)
      have h2 : Tendsto (fun k ↦ ⟪∫ s in (0 : ℝ)..t, v_seq k s, w⟫_ℝ) atTop
          (𝓝 ⟪∫ s in (0 : ℝ)..t, v s, w⟫_ℝ) := by
        have hint_seq : ∀ k, IntervalIntegrable (v_seq k) volume 0 t := fun k ↦
          (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
            ((hv_int k).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl))
        have hint_v : IntervalIntegrable v volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
            (hv0_int.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl))
        have hcon : ∀ k, ⟪∫ s in (0 : ℝ)..t, v_seq k s, w⟫_ℝ =
            ∫ s in (0 : ℝ)..t, ⟪v_seq k s, w⟫_ℝ := fun k ↦ by
          rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ) w,
            ← (innerSL ℝ w).intervalIntegral_comp_comm (hint_seq k)]
          exact intervalIntegral.integral_congr fun s _ ↦ by
            rw [innerSL_apply_apply, real_inner_comm]
        have hcon0 : ⟪∫ s in (0 : ℝ)..t, v s, w⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪v s, w⟫_ℝ := by
          rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ) w,
            ← (innerSL ℝ w).intervalIntegral_comp_comm hint_v]
          exact intervalIntegral.integral_congr fun s _ ↦ by
            rw [innerSL_apply_apply, real_inner_comm]
        rw [hcon0]
        exact (hws_t t ht w).congr fun k ↦ (hcon k).symm
      exact h1.add h2
    · simp [hts]

/-- Fundamental theorem of calculus for Galerkin velocity `u_{n,t}` in `L²(a, b)`. -/
lemma galerkin_vel_ftc {a b : ℝ} (hab : a < b) {n : ℕ} {c : ℝ → Fin n → ℝ}
    (hc : ContDiff ℝ 2 c) (t : ℝ) :
    W1p0.valueL (intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun s ↦ c s j) t)) =
      W1p0.valueL (intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun s ↦ c s j) 0)) +
        ∫ s in (0 : ℝ)..t, W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun j ↦ iteratedDeriv 2 (fun r ↦ c r j) s)) := by
  have expand : ∀ d : Fin n → ℝ,
      W1p0.valueL (intervalSineGalerkinW1p0 hab d) =
        ∑ j : Fin n, d j • intervalSineHilbertBasis hab j.1 := fun d ↦ by
    rw [intervalSineGalerkinW1p0_def, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, valueL_intervalSineW1p0]
  rw [expand, expand]
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      IntervalIntegrable
        (fun s ↦ iteratedDeriv 2 (fun r ↦ c r j) s • intervalSineHilbertBasis hab j.1)
        volume 0 t := fun j _ ↦
    ((contDiff_pi.mp hc j).continuous_iteratedDeriv 2 (by norm_num)).smul continuous_const
      |>.intervalIntegrable 0 t
  have hsum_int :
      (∫ s in (0 : ℝ)..t, W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun j ↦ iteratedDeriv 2 (fun r ↦ c r j) s))) =
        ∑ j : Fin n, (∫ s in (0 : ℝ)..t, iteratedDeriv 2 (fun r ↦ c r j) s) •
          intervalSineHilbertBasis hab j.1 := by
    have hfun : (fun s ↦ W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun j ↦ iteratedDeriv 2 (fun r ↦ c r j) s))) =
        fun s ↦ ∑ j : Fin n, iteratedDeriv 2 (fun r ↦ c r j) s •
          intervalSineHilbertBasis hab j.1 := funext fun s ↦ expand _
    rw [hfun, intervalIntegral.integral_finsetSum hint_j]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_smul_const _ _
  rw [hsum_int, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul]
  congr 1
  have hint2 : IntervalIntegrable (fun s ↦ iteratedDeriv 2 (fun r ↦ c r j) s) volume 0 t :=
    ((contDiff_pi.mp hc j).continuous_iteratedDeriv 2 (by norm_num)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ coeff_hasDerivAt_second hc j s) hint2
  linarith

/-- Fundamental theorem of calculus for Galerkin displacement `u_n` in `H¹(a, b)`. -/
lemma galerkin_disp_ftc {a b : ℝ} (hab : a < b) {n : ℕ} {c : ℝ → Fin n → ℝ}
    (hc : ContDiff ℝ 2 c) (t : ℝ) :
    (intervalSineGalerkinW1p0 hab (c t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      (intervalSineGalerkinW1p0 hab (c 0) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) +
        ∫ s in (0 : ℝ)..t, (intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun r ↦ c r j) s) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
  have expand : ∀ d : Fin n → ℝ,
      (intervalSineGalerkinW1p0 hab d : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
        ∑ j : Fin n, d j • (intervalSineW1p0 hab j.1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
    fun d ↦ by rw [intervalSineGalerkinW1p0_def]; push_cast; rfl
  rw [expand, expand]
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      IntervalIntegrable
        (fun s ↦ deriv (fun r ↦ c r j) s •
          (intervalSineW1p0 hab j.1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
        volume 0 t := fun j _ ↦
    (coeff_contDiff_deriv hc j).continuous.smul continuous_const |>.intervalIntegrable 0 t
  have hsum_int :
      (∫ s in (0 : ℝ)..t, (intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun r ↦ c r j) s) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) =
        ∑ j : Fin n, (∫ s in (0 : ℝ)..t, deriv (fun r ↦ c r j) s) •
          (intervalSineW1p0 hab j.1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) := by
    have hfun : (fun s ↦ (intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun r ↦ c r j) s) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) =
        fun s ↦ ∑ j : Fin n, deriv (fun r ↦ c r j) s •
          (intervalSineW1p0 hab j.1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
      funext fun s ↦ expand _
    rw [hfun, intervalIntegral.integral_finsetSum hint_j]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_smul_const _ _
  rw [hsum_int, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul]
  congr 1
  have hint1 : IntervalIntegrable (fun s ↦ deriv (fun r ↦ c r j) s) volume 0 t :=
    (coeff_contDiff_deriv hc j).continuous.intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ coeff_hasDerivAt_first hc j s) hint1
  linarith

/-- Second-derivative Hilbert basis expansion of a Galerkin sine sum in `W^{2,2}(a, b)`. -/
lemma evalOneCLM_iteratedGradient_galerkin {a b : ℝ} (hab : a < b) {n : ℕ}
    (d : Fin n → ℝ) :
    evalOneCLM.compLp (Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab d)) =
      -∑ j : Fin n,
        (intervalSineEigenvalue a b j.1 * d j) • intervalSineHilbertBasis hab j.1 := by
  apply Lp.ext
  filter_upwards [evalOneCLM.coeFn_compLp'
      (Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab d)),
    iteratedGradient_intervalSineGalerkinWkpTwo_ae hab d,
    Lp.coeFn_neg (∑ j : Fin n,
      (intervalSineEigenvalue a b j.1 * d j) • intervalSineHilbertBasis hab j.1),
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin n ↦
      (intervalSineEigenvalue a b j.1 * d j) • intervalSineHilbertBasis hab j.1),
    (Filter.eventually_all_finset (Finset.univ : Finset (Fin n))).2 fun j _ ↦
      (Lp.coeFn_smul (intervalSineEigenvalue a b j.1 * d j)
        (intervalSineHilbertBasis hab j.1)).trans
        ((coeFn_intervalSineHilbertBasis hab j.1).const_smul _)] with x h1 h2 h3 h4 hj
  rw [h1, evalOneCLM_apply, h2, deriv_deriv_intervalSineGalerkinFun, h3, Pi.neg_apply, h4]
  congr 1
  exact Finset.sum_congr rfl fun j hjm ↦ by rw [hj j hjm]; rfl

/-- Extract the `m`-th coefficient from the `L²(a, b)` inner product of a Galerkin sine sum. -/
lemma inner_galerkin_mode_eq {a b : ℝ} (hab : a < b) {N : ℕ} (d : Fin N → ℝ)
    {m : ℕ} (hm : m < N) :
    ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab d), intervalSineHilbertBasis hab m⟫_ℝ =
      d ⟨m, hm⟩ := by
  have expand : W1p0.valueL (intervalSineGalerkinW1p0 hab d) =
      ∑ j : Fin N, d j • intervalSineHilbertBasis hab j.1 := by
    rw [intervalSineGalerkinW1p0_def, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, valueL_intervalSineW1p0]
  rw [expand, sum_inner]
  have horth : ∀ j : Fin N,
      ⟪intervalSineHilbertBasis hab j.1, intervalSineHilbertBasis hab m⟫_ℝ =
        if j = ⟨m, hm⟩ then 1 else 0 := fun j ↦ by
    rw [(orthonormal_iff_ite.1 (intervalSineHilbertBasis hab).orthonormal) j.1 m]
    by_cases hjm : j = ⟨m, hm⟩
    · subst hjm; simp
    · have hne : j.1 ≠ m := fun h ↦ hjm (Fin.ext h)
      simp [hjm, hne]
  calc ∑ j : Fin N, ⟪d j • intervalSineHilbertBasis hab j.1, intervalSineHilbertBasis hab m⟫_ℝ
      = ∑ j : Fin N, d j * (if j = ⟨m, hm⟩ then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, horth j]
    _ = ∑ j : Fin N, (if j = ⟨m, hm⟩ then d j else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    _ = d ⟨m, hm⟩ := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Uniform supremum bound for any continuous function on the compact interval `[a, b]`. -/
lemma mulContCLM_norm_bound {a b : ℝ} (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    ∃ M ≥ 0, ∀ x ∈ Icc a b, |ψ x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  exact ((Real.norm_eq_abs _).symm.trans_le (hM₀ x hx)).trans (le_max_left _ _)

private lemma memLp_mul_cont_wl {a b : ℝ} (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (φ : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    MemLp (fun x ↦ ψ x * (φ : ℝ → ℝ) x) 2 (volume.restrict (Ioo a b)) := by
  obtain ⟨M, -, hM⟩ := mulContCLM_norm_bound (a := a) (b := b) ψ hψ
  refine ((Lp.memLp φ).norm.const_mul M).mono'
    (hψ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM x (Ioo_subset_Icc_self hx)) (abs_nonneg _)

/-- Bounded multiplication operator `φ ↦ ψ * φ` on `L²(a, b)` for continuous `ψ : ℝ → ℝ`. -/
def mulContCLM {a b : ℝ} (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  let M := (mulContCLM_norm_bound (a := a) (b := b) ψ hψ).choose
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (memLp_mul_cont_wl (a := a) (b := b) ψ hψ φ).toLp _
      map_add' := fun φ₁ φ₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_cont_wl (a := a) (b := b) ψ hψ (φ₁ + φ₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_cont_wl (a := a) (b := b) ψ hψ φ₁).toLp _)
            ((memLp_mul_cont_wl (a := a) (b := b) ψ hψ φ₂).toLp _),
          (memLp_mul_cont_wl (a := a) (b := b) ψ hψ φ₁).coeFn_toLp,
          (memLp_mul_cont_wl (a := a) (b := b) ψ hψ φ₂).coeFn_toLp,
          Lp.coeFn_add φ₁ φ₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]; ring
      map_smul' := fun r φ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_cont_wl (a := a) (b := b) ψ hψ (r • φ)).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_mul_cont_wl (a := a) (b := b) ψ hψ φ).toLp _),
          (memLp_mul_cont_wl (a := a) (b := b) ψ hψ φ).coeFn_toLp,
          Lp.coeFn_smul r φ] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    M
    (fun φ ↦ by
      have hM_nn : 0 ≤ M := (mulContCLM_norm_bound (a := a) (b := b) ψ hψ).choose_spec.1
      have hM_bd := (mulContCLM_norm_bound (a := a) (b := b) ψ hψ).choose_spec.2
      have h1 : ‖(memLp_mul_cont_wl (a := a) (b := b) ψ hψ φ).toLp _‖ ≤ ‖M • φ‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [(memLp_mul_cont_wl (a := a) (b := b) ψ hψ φ).coeFn_toLp,
          Lp.coeFn_smul M φ, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
        rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_of_nonneg hM_nn]
        exact mul_le_mul_of_nonneg_right (hM_bd x (Ioo_subset_Icc_self hmem)) (abs_nonneg _)
      rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM_nn] at h1)

/-- Pointwise a.e. characterization of `mulContCLM`. -/
lemma coeFn_mulContCLM {a b : ℝ} (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (φ : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    (mulContCLM (a := a) (b := b) ψ hψ φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ ψ x * (φ : ℝ → ℝ) x :=
  (memLp_mul_cont_wl (a := a) (b := b) ψ hψ φ).coeFn_toLp

/-- Operator norm bound for `mulContCLM`. -/
lemma mulContCLM_opNorm_le {a b : ℝ} (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    ‖mulContCLM (a := a) (b := b) ψ hψ‖ ≤
      (mulContCLM_norm_bound (a := a) (b := b) ψ hψ).choose := by
  have hM_nn := (mulContCLM_norm_bound (a := a) (b := b) ψ hψ).choose_spec.1
  have hM_bd := (mulContCLM_norm_bound (a := a) (b := b) ψ hψ).choose_spec.2
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun φ ↦ ?_
  have h1 : ‖mulContCLM (a := a) (b := b) ψ hψ φ‖ ≤
      ‖(mulContCLM_norm_bound (a := a) (b := b) ψ hψ).choose • φ‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_mulContCLM (a := a) (b := b) ψ hψ φ,
      Lp.coeFn_smul (mulContCLM_norm_bound (a := a) (b := b) ψ hψ).choose φ,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
    rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_of_nonneg hM_nn]
    exact mul_le_mul_of_nonneg_right (hM_bd x (Ioo_subset_Icc_self hmem)) (abs_nonneg _)
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM_nn] at h1

/-- Continuous linear injection `x ↦ (x, 0)` from `H¹(a, b)` into `H2Hilb a b`. -/
@[expose] def h2InlL (a b : ℝ) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] H2Hilb a b :=
  (LinearIsometry.mk
    { toFun := fun x ↦ WithLp.toLp 2 (x, (0 : Lp ℝ 2 (volume.restrict (Ioo a b))))
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        simp [WithLp.ofLp_add, Prod.mk_add_mk]
      map_smul' := fun r x ↦ by
        apply WithLp.ofLp_injective 2
        simp [WithLp.ofLp_smul, Prod.smul_mk] }
    (fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      change ‖WithLp.toLp 2 (x, (0 : Lp ℝ 2 (volume.restrict (Ioo a b))))‖ ^ 2 = ‖x‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp)).toContinuousLinearMap

lemma h2InlL_apply (a b : ℝ) (x : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    h2InlL a b x = WithLp.toLp 2 (x, (0 : Lp ℝ 2 (volume.restrict (Ioo a b)))) :=
  rfl

/-- Continuous linear injection `y ↦ (0, y)` from `L²(a, b)` into `H2Hilb a b`. -/
@[expose] def h2InrL (a b : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] H2Hilb a b :=
  (LinearIsometry.mk
    { toFun := fun y ↦ WithLp.toLp 2 ((0 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), y)
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        simp [WithLp.ofLp_add, Prod.mk_add_mk]
      map_smul' := fun r y ↦ by
        apply WithLp.ofLp_injective 2
        simp [WithLp.ofLp_smul, Prod.smul_mk] }
    (fun y ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      change ‖WithLp.toLp 2 ((0 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), y)‖ ^ 2 = ‖y‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp)).toContinuousLinearMap

lemma h2InrL_apply (a b : ℝ) (y : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    h2InrL a b y = WithLp.toLp 2 ((0 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), y) :=
  rfl

/-- Continuous linear first-order projection `h2Range a b →L[ℝ] H¹(a, b)`. -/
@[expose] def h2FirstOrderL (a b : ℝ) :
    h2Range a b →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  (WithLp.fstL 2 ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (Lp ℝ 2 (volume.restrict (Ioo a b)))).comp (h2Range a b).subtypeL

/-- First-order `H¹(a, b)` projection of `(h2Equiv a b).symm z`. -/
lemma firstOrder_h2Equiv_symm_eq {a b : ℝ} (z : h2Range a b) :
    Wkp.firstOrder 1 ((h2Equiv a b).symm z) = h2FirstOrderL a b z := by
  have h1 := congrArg (WithLp.fstL 2 ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (Lp ℝ 2 (volume.restrict (Ioo a b)))) (toH2Hilb_h2Equiv_symm a b z)
  rw [toH2Hilb_apply, WithLp.fstL_apply] at h1
  change Wkp.firstOrder 1 ((h2Equiv a b).symm z) =
    WithLp.fstL 2 ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (Lp ℝ 2 (volume.restrict (Ioo a b))) (z : H2Hilb a b)
  simpa only [WithLp.fst, WithLp.ofLp_toLp] using h1

lemma h2FirstOrderL_coe_apply (a b : ℝ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    h2FirstOrderL a b (h2Equiv a b u) = Wkp.firstOrder 1 u := by
  rw [← firstOrder_h2Equiv_symm_eq, (h2Equiv a b).symm_apply_apply]

/-- Convergence to `0` of `∫_{Ioo 0 T} ‖f_k‖² dt` implies convergence to `0` in `L¹(0, T)`. -/
lemma tendsto_integral_norm_zero_of_sq {H : Type*} [NormedAddCommGroup H] {T : ℝ}
    (hT : 0 < T) {f : ℕ → ℝ → H}
    (hf_meas : ∀ k, AEStronglyMeasurable (f k) (volume.restrict (Ioo 0 T)))
    (hf_int : ∀ k, Integrable (fun t ↦ ‖f k t‖ ^ 2) (volume.restrict (Ioo 0 T)))
    (hlim : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖f k t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖f k t‖) atTop (𝓝 0) := by
  have := isFiniteMeasure_Ioo_wl 0 T
  have hnorm_int : ∀ k, Integrable (fun t ↦ ‖f k t‖) (volume.restrict (Ioo 0 T)) := fun k ↦ by
    refine (((hf_int k).const_mul (1 / 2 : ℝ)).add
      (integrableOn_const (C := (1 / 2 : ℝ)) (by simp))).mono'
      (hf_meas k).norm (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (‖f k t‖ - 1)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (T + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (δ * ε) (mul_pos hδ hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsq_lt : ∫ t in Ioo 0 T, ‖f k t‖ ^ 2 < δ * ε := by
    have hd := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hd
    exact hd
  have hi_le : ∫ t in Ioo 0 T, ‖f k t‖ ≤
      ∫ t in Ioo 0 T, ((2 * δ)⁻¹ * ‖f k t‖ ^ 2 + δ / 2) := by
    refine integral_mono (hnorm_int k)
      (((hf_int k).const_mul (2 * δ)⁻¹).add (integrableOn_const (C := δ / 2) (by simp)))
      fun t ↦ ?_
    have h2 : 2 * δ * ‖f k t‖ ≤ ‖f k t‖ ^ 2 + δ ^ 2 := by nlinarith [sq_nonneg (‖f k t‖ - δ)]
    have h2' : (2 * δ)⁻¹ * (2 * δ * ‖f k t‖) ≤ (2 * δ)⁻¹ * (‖f k t‖ ^ 2 + δ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hne : 2 * δ ≠ 0 := (mul_pos two_pos hδ).ne'
    calc ‖f k t‖ = (2 * δ)⁻¹ * (2 * δ * ‖f k t‖) := by field_simp
      _ ≤ (2 * δ)⁻¹ * (‖f k t‖ ^ 2 + δ ^ 2) := h2'
      _ = (2 * δ)⁻¹ * ‖f k t‖ ^ 2 + δ / 2 := by field_simp
  rw [integral_add ((hf_int k).const_mul (2 * δ)⁻¹) (integrableOn_const (C := δ / 2) (by simp)),
    MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le] at hi_le
  have h1 : (2 * δ)⁻¹ * ∫ t in Ioo 0 T, ‖f k t‖ ^ 2 < (2 * δ)⁻¹ * (δ * ε) :=
    mul_lt_mul_of_pos_left hsq_lt (by positivity)
  have h1' : (2 * δ)⁻¹ * (δ * ε) = ε / 2 := by have := hδ.ne'; field_simp
  have h2 : T * (δ / 2) < ε / 2 := by
    dsimp only [δ]
    rw [show T * (ε / (T + 1) / 2) = (ε / 2) * (T / (T + 1)) by ring]
    exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one (by linarith)).2 (by linarith))
  have hpos_i : 0 ≤ ∫ t in Ioo 0 T, ‖f k t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos_i]
  linarith

end Papers.arxiv_2303_12522
