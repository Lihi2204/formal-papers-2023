module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Allen, Edward Bryden, "Exploring a
   modification of dp convergence", arXiv:2311.13450 (v3), https://arxiv.org/abs/2311.13450, DOI:
   https://doi.org/10.1016/j.na.2024.113598. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13450.Defs

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Pointwise Liminf Estimate for the Modified `d_p` Distance (Theorem 3.1)

This module formalizes Theorem 3.1 (`LimInfEst`) and its intermediate gradient-energy convergence
identity (`WeakConvergenceConsequence`) from Brian Allen and Edward Bryden, *Exploring a
modification of `d_p` convergence* (`arXiv:2311.13450v3`,
`d_pFinal_v4.tex`, Section 3):

* `tendsto_energy_of_metric_bounds`: under `L^{n(p-1)/2}` convergence of `|g_j⁻¹ - g_0⁻¹|_{g_0}`
  to `0` and uniform `L^{n/2}` boundedness of `|g_j|_{g_0}`, the `g_j`-Dirichlet `p`-energy of
  every `C^1` function converges to its `g_0`-Dirichlet `p`-energy.
* `limInfEst_eventually` and `limInfEst`: for all `x₁, x₂ ∈ M`,
  `d^D_{p, g_0, g_0}(x₁, x₂) ≤ liminf_{j → ∞} d^D_{p, g_j, g_0}(x₁, x₂)`.
-/

public section

namespace Papers.arxiv_2311_13450

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

section ElementaryHelpers

private lemma rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 := Real.rpow_le_rpow (add_nonneg ha hb) hmax hp
  rw [Real.mul_rpow (by norm_num) (le_trans ha (le_max_left a b))] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) p))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
  · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]

private lemma prod_rpow_le_sum_rpow_mul_card {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, a i) ^ r ≤ ∑ i ∈ s, (a i) ^ (r * (s.card : ℝ)) := by
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image s a hs
  have hprod : ∏ i ∈ s, a i ≤ (a i₀) ^ s.card := by
    have haux : ∀ (t : Finset ι), (∀ i ∈ t, 0 ≤ a i) → (∀ i ∈ t, a i ≤ a i₀) →
        ∏ i ∈ t, a i ≤ (a i₀) ^ t.card := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => intros; simp
      | @insert j u hju ih =>
        intro hu_nn hu_le
        rw [Finset.prod_insert hju, Finset.card_insert_of_notMem hju, pow_succ']
        exact mul_le_mul (hu_le j (Finset.mem_insert_self j u))
          (ih (fun i hi ↦ hu_nn i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hu_le i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi ↦ hu_nn i (Finset.mem_insert_of_mem hi)) (ha i₀ hi₀)
    exact haux s ha hmax
  calc (∏ i ∈ s, a i) ^ r
      ≤ ((a i₀) ^ s.card) ^ r := Real.rpow_le_rpow (Finset.prod_nonneg ha) hprod hr
    _ = (a i₀) ^ (r * (s.card : ℝ)) := by
        rw [← Real.rpow_natCast (a i₀) s.card, ← Real.rpow_mul (ha i₀ hi₀), mul_comm]
    _ ≤ ∑ i ∈ s, (a i) ^ (r * (s.card : ℝ)) :=
        Finset.single_le_sum (fun i hi ↦ Real.rpow_nonneg (ha i hi) _) hi₀

private lemma tendsto_rpow_zero {u : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : Tendsto u atTop (𝓝 0)) : Tendsto (fun j ↦ (u j) ^ r) atTop (𝓝 0) := by
  have h := (continuous_id.rpow_const (p := r) (fun _ ↦ Or.inr hr.le)).tendsto 0
  simpa only [Function.comp_def, id_eq, Real.zero_rpow hr.ne'] using h.comp hu

end ElementaryHelpers

section MeasureHelpers

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma integrable_of_continuous {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma memLp_of_continuous {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (q : ℝ≥0∞) : MemLp f q μ := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x ↦ hB x (mem_univ x))

private lemma integral_mul_le_holder {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    {q r : ℝ} (hqr : q.HolderConjugate r) :
    ∫ x, f x * g x ∂μ ≤
      (∫ x, (f x) ^ q ∂μ) ^ (1 / q) * (∫ x, (g x) ^ r ∂μ) ^ (1 / r) :=
  MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hqr
    (Eventually.of_forall hf_nn) (Eventually.of_forall hg_nn)
    (memLp_of_continuous hf (ENNReal.ofReal q))
    (memLp_of_continuous hg (ENNReal.ofReal r))

private lemma integral_rpow_le_of_le {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    ∫ x, (f x) ^ s ∂μ ≤
      (∫ x, (f x) ^ r ∂μ) ^ (s / r) * (μ.real Set.univ) ^ (1 - s / r) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  rcases eq_or_lt_of_le hsr with rfl | hlt
  · simp [div_self hs.ne']
  · have hconj : (r / s).HolderConjugate (r / (r - s)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hs).mpr hlt, ?_⟩
      field_simp [hs.ne', hr.ne', (sub_pos.mpr hlt).ne']; ring
    have hmul := integral_mul_le_holder (μ := μ)
      (hf.rpow_const fun _ ↦ Or.inr hs.le) continuous_const
      (fun x ↦ Real.rpow_nonneg (hnn x) s) (fun _ ↦ zero_le_one) hconj
    have hpow : ∀ x, ((f x) ^ s) ^ (r / s) = (f x) ^ r := fun x ↦ by
      rw [← Real.rpow_mul (hnn x), mul_div_cancel₀ r hs.ne']
    have he2 : 1 / (r / (r - s)) = 1 - s / r := by rw [one_div_div]; field_simp [hr.ne']
    simpa only [mul_one, hpow, Real.one_rpow, integral_const, smul_eq_mul, one_div_div, he2]
      using hmul

private lemma tendsto_integral_rpow_zero_of_le {μ : Measure X} [IsFiniteMeasure μ]
    {fSeq : ℕ → X → ℝ} (hf : ∀ j, Continuous (fSeq j)) (hnn : ∀ j x, 0 ≤ fSeq j x)
    {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (htend : Tendsto (fun j ↦ ∫ x, (fSeq j x) ^ r ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, (fSeq j x) ^ s ∂μ) atTop (𝓝 0) := by
  have hsr_pos : 0 < s / r := div_pos hs (lt_of_lt_of_le hs hsr)
  refine squeeze_zero (fun j ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (hnn j x) s)
    (fun j ↦ integral_rpow_le_of_le (hf j) (hnn j) hs hsr) ?_
  simpa only [zero_mul] using
    (tendsto_rpow_zero hsr_pos htend).mul_const ((μ.real Set.univ) ^ (1 - s / r))

private lemma eLpNorm_eq_ofReal_integral_rpow {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ x, (f x) ^ p ∂μ) ^ (1 / p)) := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  have hint : Integrable (fun x ↦ (f x) ^ p) μ :=
    integrable_of_continuous (hf.rpow_const fun _ ↦ Or.inr hp.le)
  have hlin : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ x, (f x) ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hnn x) p)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal (hnn x), ENNReal.ofReal_rpow_of_nonneg (hnn x) hp.le]
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun x ↦ Real.rpow_nonneg (hnn x) p) (by positivity)]

private lemma abs_rpow_integral_sub_le {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) {p : ℝ} (hp : 1 ≤ p) :
    |(∫ x, (f x) ^ p ∂μ) ^ (1 / p) - (∫ x, (g x) ^ p ∂μ) ^ (1 / p)| ≤
      (∫ x, |f x - g x| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have htri : ∀ {u v : X → ℝ}, Continuous u → Continuous v →
      (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
      (∫ x, (u x) ^ p ∂μ) ^ (1 / p) ≤
        (∫ x, (v x) ^ p ∂μ) ^ (1 / p) + (∫ x, |u x - v x| ^ p ∂μ) ^ (1 / p) := by
    intro u v hu hv hu_nn hv_nn
    have huv : Continuous fun x ↦ |u x - v x| := (hu.sub hv).abs
    have hle : eLpNorm u (ENNReal.ofReal p) μ ≤
        eLpNorm v (ENNReal.ofReal p) μ + eLpNorm (fun x ↦ |u x - v x|) (ENNReal.ofReal p) μ := by
      refine (eLpNorm_mono_real hu.aestronglyMeasurable fun x ↦ ?_).trans
        (eLpNorm_add_le hp_ge1)
      rw [Real.norm_of_nonneg (hu_nn x), Pi.add_apply]
      linarith [le_abs_self (u x - v x)]
    have hv_nn' : 0 ≤ (∫ x, (v x) ^ p ∂μ) ^ (1 / p) :=
      Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hv_nn x) p) _
    have huv_nn' : 0 ≤ (∫ x, |u x - v x| ^ p ∂μ) ^ (1 / p) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    rw [eLpNorm_eq_ofReal_integral_rpow hu hu_nn hp0,
      eLpNorm_eq_ofReal_integral_rpow hv hv_nn hp0,
      eLpNorm_eq_ofReal_integral_rpow huv (fun _ ↦ abs_nonneg _) hp0,
      ← ENNReal.ofReal_add hv_nn' huv_nn',
      ENNReal.ofReal_le_ofReal_iff (add_nonneg hv_nn' huv_nn')] at hle
    exact hle
  rw [abs_sub_le_iff]
  refine ⟨by linarith [htri hf hg hf_nn hg_nn], ?_⟩
  have hcomm : (fun x ↦ |g x - f x| ^ p) = fun x ↦ |f x - g x| ^ p :=
    funext fun x ↦ by rw [abs_sub_comm]
  have h2 := htri hg hf hg_nn hf_nn
  rw [hcomm] at h2; linarith

end MeasureHelpers

section LimInfEstimate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private lemma cont_inv_eig_sub_one_abs
    (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (i : Fin (Module.finrank ℝ E)) :
    Continuous fun x ↦ |(g₀.relativeEigenvalues g x i)⁻¹ - 1| :=
  (((g₀.continuous_relativeEigenvalues g i).inv₀
    fun x ↦ (g₀.relativeEigenvalues_pos g x i).ne').sub continuous_const).abs

private lemma cont_weight_sub_one_rpow
    (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 0 ≤ p) (i : Fin (Module.finrank ℝ E)) :
    Continuous fun x ↦
      |(g₀.relativeEigenvalues g x i)⁻¹ * (g₀.volumeRatio g x) ^ (1 / p) - 1| ^ p :=
  ((((((g₀.continuous_relativeEigenvalues g i).inv₀
    fun x ↦ (g₀.relativeEigenvalues_pos g x i).ne').mul
    ((g₀.continuous_volumeRatio g).rpow_const fun _ ↦ Or.inr (by positivity))).sub
    continuous_const).abs).rpow_const fun _ ↦ Or.inr hp)

private lemma rpow_relativeEigenvalues_le_metricNorm_rpow
    (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (x : M) (i : Fin (Module.finrank ℝ E)) :
    (g₀.relativeEigenvalues g x i) ^ (Module.finrank ℝ E : ℝ) ≤
      (g₀.metricNorm g x) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  let n := Module.finrank ℝ E
  have hlam : 0 < g₀.relativeEigenvalues g x i := g₀.relativeEigenvalues_pos g x i
  have hsq : (g₀.relativeEigenvalues g x i) ^ 2 ≤ g₀.metricNorm g x := by
    rw [g₀.metricNorm_eq_sqrt_sum_rpow_four g x]
    calc (g₀.relativeEigenvalues g x i) ^ 2
        = Real.sqrt (((g₀.relativeEigenvalues g x i) ^ 2) ^ 2) :=
          (Real.sqrt_sq (sq_nonneg _)).symm
      _ = Real.sqrt ((g₀.relativeEigenvalues g x i) ^ 4) := by ring_nf
      _ ≤ Real.sqrt (∑ m, (g₀.relativeEigenvalues g x m) ^ 4) :=
        Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun m ↦ (g₀.relativeEigenvalues g x m) ^ 4)
          (fun _ _ ↦ by positivity) (Finset.mem_univ i))
  have hrpow := Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
  have hlhs : ((g₀.relativeEigenvalues g x i) ^ 2) ^ ((n : ℝ) / 2) =
      (g₀.relativeEigenvalues g x i) ^ (n : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le, Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]
  rwa [hlhs] at hrpow

private lemma abs_inv_relativeEigenvalues_sub_one_sq_le
    (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (x : M) (i : Fin (Module.finrank ℝ E)) :
    |(g₀.relativeEigenvalues g x i)⁻¹ - 1| ^ 2 ≤ g₀.invMetricDiffNorm g g₀ x := by
  let a := (g₀.relativeEigenvalues g x i)⁻¹
  have ha : 0 < a := inv_pos.mpr (g₀.relativeEigenvalues_pos g x i)
  have h1 : |a - 1| ^ 2 ≤ |a ^ 2 - 1| := by
    have hle : |a - 1| ≤ a + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hap : |a + 1| = a + 1 := abs_of_pos (by linarith)
    calc |a - 1| ^ 2 = |a - 1| * |a - 1| := sq _
      _ ≤ |a - 1| * (a + 1) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = |a - 1| * |a + 1| := by rw [hap]
      _ = |(a - 1) * (a + 1)| := (abs_mul _ _).symm
      _ = |a ^ 2 - 1| := by ring_nf
  have h2 : |a ^ 2 - 1| ≤ g₀.invMetricDiffNorm g g₀ x := by
    rw [g₀.invMetricDiffNorm_self_eq g x]
    calc |a ^ 2 - 1| = Real.sqrt ((a ^ 2 - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑ m, ((g₀.relativeEigenvalues g x m)⁻¹ ^ 2 - 1) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.single_le_sum
          (f := fun m ↦ ((g₀.relativeEigenvalues g x m)⁻¹ ^ 2 - 1) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  exact h1.trans h2

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

private lemma tendsto_integral_inv_eig_sub_one
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hinv : Tendsto (fun j ↦ ∫ x,
        (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
          ∂g₀.volume) atTop (𝓝 0))
    (i : Fin (Module.finrank ℝ E)) :
    Tendsto (fun j ↦ ∫ x,
        |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ ((Module.finrank ℝ E : ℝ) * (p - 1))
          ∂g₀.volume) atTop (𝓝 0) := by
  let n := Module.finrank ℝ E
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hexp_nn : 0 ≤ (n : ℝ) * (p - 1) / 2 := by positivity
  refine squeeze_zero
    (fun j ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun j ↦ ?_) hinv
  refine integral_mono
    (integrable_of_continuous ((cont_inv_eig_sub_one_abs g₀ (gSeq j) i).rpow_const
      (p := (n : ℝ) * (p - 1)) fun _ ↦ Or.inr (by positivity)))
    (integrable_of_continuous ((g₀.continuous_invMetricDiffNorm (gSeq j) g₀).rpow_const
      fun _ ↦ Or.inr hexp_nn))
    (fun x ↦ ?_)
  have hrpow := Real.rpow_le_rpow (sq_nonneg _)
    (abs_inv_relativeEigenvalues_sub_one_sq_le g₀ (gSeq j) x i) hexp_nn
  have hlhs : (|(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ 2) ^ ((n : ℝ) * (p - 1) / 2) =
      |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ ((n : ℝ) * (p - 1)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]
  rwa [hlhs] at hrpow

private lemma integral_eig_rpow_le
    (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) {C : ℝ}
    (hbd : ∫ x, (g₀.metricNorm g x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C)
    (i : Fin (Module.finrank ℝ E)) :
    ∫ x, (g₀.relativeEigenvalues g x i) ^ (Module.finrank ℝ E : ℝ) ∂g₀.volume ≤ C :=
  (integral_mono
    (integrable_of_continuous ((g₀.continuous_relativeEigenvalues g i).rpow_const
      fun _ ↦ Or.inr (Nat.cast_nonneg _)))
    (integrable_of_continuous ((g₀.continuous_metricNorm g).rpow_const
      fun _ ↦ Or.inr (by positivity)))
    (fun x ↦ rpow_relativeEigenvalues_le_metricNorm_rpow g₀ g x i)).trans hbd

private lemma tendsto_integral_eig_sub_one
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p C : ℝ} (hn2 : 2 ≤ Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hinv : Tendsto (fun j ↦ ∫ x,
        (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
          ∂g₀.volume) atTop (𝓝 0))
    (hbd : ∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C)
    (i : Fin (Module.finrank ℝ E)) :
    Tendsto (fun j ↦ ∫ x,
        |g₀.relativeEigenvalues (gSeq j) x i - 1| ^ ((Module.finrank ℝ E : ℝ) - 1)
          ∂g₀.volume) atTop (𝓝 0) := by
  let n := Module.finrank ℝ E
  have hn : 0 < n := by omega
  have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hconj : ((n : ℝ) / ((n : ℝ) - 1)).HolderConjugate (n : ℝ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hn1_pos).mpr (by linarith), ?_⟩
    field_simp [hn1_pos.ne', (by positivity : (n : ℝ) ≠ 0)]; ring
  have hinv_sub : Tendsto (fun j ↦ ∫ x,
      |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ ((n : ℝ) * ((n : ℝ) - 1))
        ∂g₀.volume) atTop (𝓝 0) :=
    tendsto_integral_rpow_zero_of_le (fun j ↦ cont_inv_eig_sub_one_abs g₀ (gSeq j) i)
      (fun _ _ ↦ abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
      (tendsto_integral_inv_eig_sub_one g₀ gSeq hn hp hinv i)
  have hlim : Tendsto (fun j ↦ (max C 0) ^ (((n : ℝ) - 1) / (n : ℝ)) *
      (∫ x, |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ ((n : ℝ) * ((n : ℝ) - 1))
        ∂g₀.volume) ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_zero (by positivity : (0 : ℝ) < 1 / (n : ℝ)) hinv_sub).const_mul
        ((max C 0) ^ (((n : ℝ) - 1) / (n : ℝ)))
  refine squeeze_zero
    (fun j ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun j ↦ ?_) hlim
  have hsplit : (fun x ↦ |g₀.relativeEigenvalues (gSeq j) x i - 1| ^ ((n : ℝ) - 1)) =
      fun x ↦ (g₀.relativeEigenvalues (gSeq j) x i) ^ ((n : ℝ) - 1) *
        |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ ((n : ℝ) - 1) := by
    ext x
    set lam := g₀.relativeEigenvalues (gSeq j) x i
    have hpos : 0 < lam := g₀.relativeEigenvalues_pos (gSeq j) x i
    rw [← Real.mul_rpow hpos.le (abs_nonneg _)]
    congr 1
    calc |lam - 1| = |1 - lam| := abs_sub_comm lam 1
      _ = |lam * (lam⁻¹ - 1)| := by rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one]
      _ = lam * |lam⁻¹ - 1| := by rw [abs_mul, abs_of_pos hpos]
  rw [hsplit]
  have hhold := integral_mul_le_holder (μ := g₀.volume)
    ((g₀.continuous_relativeEigenvalues (gSeq j) i).rpow_const fun _ ↦ Or.inr hn1_pos.le)
    ((cont_inv_eig_sub_one_abs g₀ (gSeq j) i).rpow_const fun _ ↦ Or.inr hn1_pos.le)
    (fun x ↦ Real.rpow_nonneg (g₀.relativeEigenvalues_pos (gSeq j) x i).le _)
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hconj
  have hp1 : ∀ x, ((g₀.relativeEigenvalues (gSeq j) x i) ^ ((n : ℝ) - 1)) ^
      ((n : ℝ) / ((n : ℝ) - 1)) = (g₀.relativeEigenvalues (gSeq j) x i) ^ (n : ℝ) := fun x ↦ by
    rw [← Real.rpow_mul (g₀.relativeEigenvalues_pos (gSeq j) x i).le,
      mul_div_cancel₀ _ hn1_pos.ne']
  have hp2 : ∀ x, (|(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ ((n : ℝ) - 1)) ^ (n : ℝ) =
      |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ ((n : ℝ) * ((n : ℝ) - 1)) := fun x ↦ by
    rw [← Real.rpow_mul (abs_nonneg _), mul_comm ((n : ℝ) - 1)]
  simp_rw [hp1, hp2, one_div_div] at hhold
  refine hhold.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))
  exact Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg
    (g₀.relativeEigenvalues_pos (gSeq j) x i).le _)
    ((integral_eig_rpow_le g₀ (gSeq j) (hbd j) i).trans (le_max_left C 0)) (by positivity)

private lemma tendsto_integral_prod_eig_sub_one
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p C : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hinv : Tendsto (fun j ↦ ∫ x,
        (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
          ∂g₀.volume) atTop (𝓝 0))
    (hbd : ∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C)
    (s : Finset (Fin (Module.finrank ℝ E))) (hs : s.card ≤ Module.finrank ℝ E - 1) :
    Tendsto (fun j ↦ ∫ x,
        |(∏ m ∈ s, g₀.relativeEigenvalues (gSeq j) x m) - 1| ∂g₀.volume) atTop (𝓝 0) := by
  let n := Module.finrank ℝ E
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r t hrt ih =>
    have hcard : t.card + 1 ≤ n - 1 := by rwa [Finset.card_insert_of_notMem hrt] at hs
    have hn2 : 2 ≤ n := by omega
    have hih := ih (by omega)
    have hcont_t : ∀ j, Continuous fun x ↦ ∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m :=
      fun j ↦ continuous_finsetProd t fun m _ ↦ g₀.continuous_relativeEigenvalues (gSeq j) m
    have hterm1 : Tendsto (fun j ↦ ∫ x,
        |g₀.relativeEigenvalues (gSeq j) x r - 1| *
          (∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) ∂g₀.volume) atTop (𝓝 0) := by
      rcases t.eq_empty_or_nonempty with rfl | ht_ne
      · simp only [Finset.prod_empty, mul_one]
        have h1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        have hcont_r : ∀ j, Continuous fun x ↦ |g₀.relativeEigenvalues (gSeq j) x r - 1| :=
          fun j ↦ ((g₀.continuous_relativeEigenvalues (gSeq j) r).sub continuous_const).abs
        simpa only [Real.rpow_one] using tendsto_integral_rpow_zero_of_le hcont_r
          (fun _ _ ↦ abs_nonneg _) zero_lt_one h1
          (tendsto_integral_eig_sub_one g₀ gSeq hn2 hp hinv hbd r)
      · have ht_pos : 0 < t.card := Finset.card_pos.mpr ht_ne
        have hn3 : 3 ≤ n := by omega
        have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
        have hn1_gt1 : (1 : ℝ) < (n : ℝ) - 1 := by linarith
        have hconj : ((n : ℝ) - 1).HolderConjugate (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
          rw [Real.holderConjugate_iff]
          refine ⟨hn1_gt1, ?_⟩
          field_simp [hn2_pos.ne', (zero_lt_one.trans hn1_gt1).ne']; ring
        set α : ℝ := (((n : ℝ) - 1) / ((n : ℝ) - 2)) * (t.card : ℝ)
        have hα_pos : 0 < α := by positivity
        have hα_le : α ≤ (n : ℝ) := by
          have ht_le : (t.card : ℝ) ≤ (n : ℝ) - 2 := by
            have h : t.card ≤ n - 2 := by omega
            have h' : (t.card : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h
            rwa [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at h'
          calc α ≤ (((n : ℝ) - 1) / ((n : ℝ) - 2)) * ((n : ℝ) - 2) :=
                mul_le_mul_of_nonneg_left ht_le (by positivity)
            _ = (n : ℝ) - 1 := div_mul_cancel₀ _ hn2_pos.ne'
            _ ≤ (n : ℝ) := by linarith
        set B : ℝ := (t.card : ℝ) *
          ((max C 0) ^ (α / (n : ℝ)) * (g₀.volume.real Set.univ) ^ (1 - α / (n : ℝ)))
        have hfactor1 := tendsto_rpow_zero (by positivity : (0 : ℝ) < 1 / ((n : ℝ) - 1))
          (tendsto_integral_eig_sub_one g₀ gSeq hn2 hp hinv hbd r)
        refine squeeze_zero
          (fun j ↦ integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
            (Finset.prod_nonneg fun m _ ↦ (g₀.relativeEigenvalues_pos (gSeq j) x m).le))
          (fun j ↦ ?_)
          (by simpa only [zero_mul] using
            hfactor1.mul_const (B ^ (1 / (((n : ℝ) - 1) / ((n : ℝ) - 2)))))
        have hr_sub : Continuous fun x ↦ |g₀.relativeEigenvalues (gSeq j) x r - 1| :=
          ((g₀.continuous_relativeEigenvalues (gSeq j) r).sub continuous_const).abs
        have hhold := integral_mul_le_holder (μ := g₀.volume) hr_sub (hcont_t j)
          (fun _ ↦ abs_nonneg _)
          (fun x ↦ Finset.prod_nonneg fun m _ ↦ (g₀.relativeEigenvalues_pos (gSeq j) x m).le) hconj
        refine hhold.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))
        refine Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg
          (Finset.prod_nonneg fun m _ ↦ (g₀.relativeEigenvalues_pos (gSeq j) x m).le) _) ?_
          (by positivity)
        have hpt : ∀ x, (∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) ^
            (((n : ℝ) - 1) / ((n : ℝ) - 2)) ≤
            ∑ m ∈ t, (g₀.relativeEigenvalues (gSeq j) x m) ^ α := fun x ↦
          prod_rpow_le_sum_rpow_mul_card ht_ne
            (fun m _ ↦ (g₀.relativeEigenvalues_pos (gSeq j) x m).le) (by positivity)
        calc ∫ x, (∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) ^
              (((n : ℝ) - 1) / ((n : ℝ) - 2)) ∂g₀.volume
            ≤ ∫ x, ∑ m ∈ t, (g₀.relativeEigenvalues (gSeq j) x m) ^ α ∂g₀.volume :=
              integral_mono
                (integrable_of_continuous ((hcont_t j).rpow_const fun _ ↦ Or.inr (by positivity)))
                (integrable_of_continuous (continuous_finsetSum t fun m _ ↦
                  (g₀.continuous_relativeEigenvalues (gSeq j) m).rpow_const
                    fun _ ↦ Or.inr hα_pos.le))
                hpt
          _ = ∑ m ∈ t, ∫ x, (g₀.relativeEigenvalues (gSeq j) x m) ^ α ∂g₀.volume :=
              integral_finsetSum t fun m _ ↦ integrable_of_continuous
                ((g₀.continuous_relativeEigenvalues (gSeq j) m).rpow_const
                  fun _ ↦ Or.inr hα_pos.le)
          _ ≤ ∑ _m ∈ t,
              ((max C 0) ^ (α / (n : ℝ)) * (g₀.volume.real Set.univ) ^ (1 - α / (n : ℝ))) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              have hle := integral_rpow_le_of_le (μ := g₀.volume)
                (g₀.continuous_relativeEigenvalues (gSeq j) m)
                (fun x ↦ (g₀.relativeEigenvalues_pos (gSeq j) x m).le) hα_pos hα_le
              refine hle.trans (mul_le_mul_of_nonneg_right ?_
                (Real.rpow_nonneg ENNReal.toReal_nonneg _))
              exact Real.rpow_le_rpow
                (integral_nonneg fun x ↦ Real.rpow_nonneg
                  (g₀.relativeEigenvalues_pos (gSeq j) x m).le _)
                ((integral_eig_rpow_le g₀ (gSeq j) (hbd j) m).trans (le_max_left C 0))
                (by positivity)
          _ = B := by rw [Finset.sum_const, nsmul_eq_mul]
    refine squeeze_zero (fun j ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
      (by simpa only [add_zero] using hterm1.add hih)
    have hpt : ∀ x, |(∏ m ∈ insert r t, g₀.relativeEigenvalues (gSeq j) x m) - 1| ≤
        |g₀.relativeEigenvalues (gSeq j) x r - 1| *
          (∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) +
        |(∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) - 1| := fun x ↦ by
      rw [Finset.prod_insert hrt]
      have hid : g₀.relativeEigenvalues (gSeq j) x r *
          (∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) - 1 =
        (g₀.relativeEigenvalues (gSeq j) x r - 1) *
          (∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) +
        ((∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) - 1) := by ring
      rw [hid]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg
        (Finset.prod_nonneg fun m _ ↦ (g₀.relativeEigenvalues_pos (gSeq j) x m).le)]
    have hi1 : Integrable (fun x ↦
        |g₀.relativeEigenvalues (gSeq j) x r - 1| *
          (∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m)) g₀.volume :=
      integrable_of_continuous
        ((((g₀.continuous_relativeEigenvalues (gSeq j) r).sub continuous_const).abs).mul
          (hcont_t j))
    have hi2 : Integrable (fun x ↦
        |(∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) - 1|) g₀.volume :=
      integrable_of_continuous ((hcont_t j).sub continuous_const).abs
    calc ∫ x, |(∏ m ∈ insert r t, g₀.relativeEigenvalues (gSeq j) x m) - 1| ∂g₀.volume
        ≤ ∫ x, (|g₀.relativeEigenvalues (gSeq j) x r - 1| *
            (∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) +
          |(∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) - 1|) ∂g₀.volume :=
          integral_mono (integrable_of_continuous
            (((continuous_finsetProd _ fun m _ ↦
              g₀.continuous_relativeEigenvalues (gSeq j) m).sub continuous_const).abs))
            (hi1.add hi2) hpt
      _ = (∫ x, |g₀.relativeEigenvalues (gSeq j) x r - 1| *
            (∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) ∂g₀.volume) +
          (∫ x, |(∏ m ∈ t, g₀.relativeEigenvalues (gSeq j) x m) - 1| ∂g₀.volume) :=
          integral_add hi1 hi2

private lemma tendsto_integral_weight_sub_one
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p C : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hinv : Tendsto (fun j ↦ ∫ x,
        (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
          ∂g₀.volume) atTop (𝓝 0))
    (hbd : ∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C)
    (i : Fin (Module.finrank ℝ E)) :
    Tendsto (fun j ↦ ∫ x,
        |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ *
            (g₀.volumeRatio (gSeq j) x) ^ (1 / p) - 1| ^ p
          ∂g₀.volume) atTop (𝓝 0) := by
  let n := Module.finrank ℝ E
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  let Q (j : ℕ) (x : M) : ℝ := ∏ m ∈ Finset.univ.erase i, g₀.relativeEigenvalues (gSeq j) x m
  have hQ_pos : ∀ j x, 0 < Q j x := fun j x ↦
    Finset.prod_pos fun m _ ↦ g₀.relativeEigenvalues_pos (gSeq j) x m
  have hQ_cont : ∀ j, Continuous (Q j) := fun j ↦
    continuous_finsetProd _ fun m _ ↦ g₀.continuous_relativeEigenvalues (gSeq j) m
  have htermB : Tendsto (fun j ↦ ∫ x, |Q j x - 1| ∂g₀.volume) atTop (𝓝 0) :=
    tendsto_integral_prod_eig_sub_one g₀ gSeq hn hp hinv hbd (Finset.univ.erase i)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin])
  have hinv_conv := tendsto_integral_inv_eig_sub_one g₀ gSeq hn hp hinv i
  have hterm2 : Tendsto (fun j ↦ ∫ x,
      |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1) ∂g₀.volume) atTop (𝓝 0) := by
    have hle : p - 1 ≤ (n : ℝ) * (p - 1) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact tendsto_integral_rpow_zero_of_le (fun j ↦ cont_inv_eig_sub_one_abs g₀ (gSeq j) i)
      (fun _ _ ↦ abs_nonneg _) hp1_pos hle hinv_conv
  have htermA : Tendsto (fun j ↦ ∫ x,
      |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1) * |Q j x - 1|
        ∂g₀.volume) atTop (𝓝 0) := by
    by_cases hn1 : n = 1
    · have herase : (Finset.univ.erase i : Finset (Fin n)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        exact (Finset.mem_erase.mp hm).1 (Fin.ext (by omega))
      have hzero : ∀ j x, Q j x - 1 = 0 := fun j x ↦ by simp [Q, herase]
      simp [hzero]
    · have hn2 : 2 ≤ n := by omega
      have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hconj : (n : ℝ).HolderConjugate ((n : ℝ) / ((n : ℝ) - 1)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨by linarith, ?_⟩
        field_simp [hn1_pos.ne', (by positivity : (n : ℝ) ≠ 0)]; ring
      set r : ℝ := (n : ℝ) / ((n : ℝ) - 1)
      set K : ℝ := 2 ^ r * (((n - 1 : ℕ) : ℝ) * max C 0 + g₀.volume.real Set.univ)
      have hinv_rpow := tendsto_rpow_zero (by positivity : (0 : ℝ) < 1 / (n : ℝ)) hinv_conv
      refine squeeze_zero
        (fun j ↦ integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (abs_nonneg _))
        (fun j ↦ ?_)
        (by simpa only [zero_mul] using hinv_rpow.mul_const (K ^ (1 / r)))
      have hQ_sub : Continuous fun x ↦ |Q j x - 1| := ((hQ_cont j).sub continuous_const).abs
      have hhold := integral_mul_le_holder (μ := g₀.volume)
        ((cont_inv_eig_sub_one_abs g₀ (gSeq j) i).rpow_const fun _ ↦ Or.inr hp1_pos.le)
        hQ_sub (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ ↦ abs_nonneg _) hconj
      have hpow1 : ∀ x, (|(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1)) ^ (n : ℝ) =
          |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ ((n : ℝ) * (p - 1)) := fun x ↦ by
        rw [← Real.rpow_mul (abs_nonneg _), mul_comm (p - 1)]
      simp_rw [hpow1] at hhold
      refine hhold.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))
      refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
        (by positivity)
      have hs_card : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      have hs_ne : (Finset.univ.erase i : Finset (Fin n)).Nonempty :=
        Finset.card_pos.mp (by omega)
      have hQr_pt : ∀ x, |Q j x - 1| ^ r ≤
          2 ^ r * ((∑ m ∈ Finset.univ.erase i,
            (g₀.relativeEigenvalues (gSeq j) x m) ^ (n : ℝ)) + 1) := fun x ↦ by
        have h1 : |Q j x - 1| ≤ Q j x + 1 := by
          have := abs_sub (Q j x) 1
          rwa [abs_of_pos (hQ_pos j x), abs_one] at this
        have h2 : |Q j x - 1| ^ r ≤ 2 ^ r * ((Q j x) ^ r + 1) := by
          have hr_nn : 0 ≤ r := by positivity
          have := (Real.rpow_le_rpow (abs_nonneg _) h1 hr_nn).trans
            (rpow_add_le_two_rpow_mul (hQ_pos j x).le zero_le_one hr_nn)
          simpa only [Real.one_rpow] using this
        refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
        have h3 := prod_rpow_le_sum_rpow_mul_card hs_ne
          (fun m _ ↦ (g₀.relativeEigenvalues_pos (gSeq j) x m).le) (by positivity : (0 : ℝ) ≤ r)
        have hexp : r * ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) = (n : ℝ) := by
          rw [hs_card, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          exact div_mul_cancel₀ (n : ℝ) hn1_pos.ne'
        simpa only [Q, hexp] using h3
      have hsum_int : Integrable (fun x ↦ ∑ m ∈ Finset.univ.erase i,
          (g₀.relativeEigenvalues (gSeq j) x m) ^ (n : ℝ)) g₀.volume :=
        integrable_of_continuous (continuous_finsetSum _ fun m _ ↦
          (g₀.continuous_relativeEigenvalues (gSeq j) m).rpow_const
            fun _ ↦ Or.inr (Nat.cast_nonneg n))
      calc ∫ x, |Q j x - 1| ^ r ∂g₀.volume
          ≤ ∫ x, 2 ^ r * ((∑ m ∈ Finset.univ.erase i,
              (g₀.relativeEigenvalues (gSeq j) x m) ^ (n : ℝ)) + 1) ∂g₀.volume :=
            integral_mono
              (integrable_of_continuous (((hQ_cont j).sub continuous_const).abs.rpow_const
                fun _ ↦ Or.inr (by positivity)))
              ((hsum_int.add (integrable_of_continuous continuous_const)).const_mul _) hQr_pt
        _ = 2 ^ r * ((∑ m ∈ Finset.univ.erase i,
              ∫ x, (g₀.relativeEigenvalues (gSeq j) x m) ^ (n : ℝ) ∂g₀.volume) +
              g₀.volume.real Set.univ) := by
            rw [integral_const_mul,
              integral_add hsum_int (integrable_of_continuous continuous_const),
              integral_finsetSum _ fun m _ ↦ integrable_of_continuous
                ((g₀.continuous_relativeEigenvalues (gSeq j) m).rpow_const
                  fun _ ↦ Or.inr (Nat.cast_nonneg n)),
              integral_const, smul_eq_mul, mul_one]
        _ ≤ K := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
            calc ∑ m ∈ Finset.univ.erase i,
                  ∫ x, (g₀.relativeEigenvalues (gSeq j) x m) ^ (n : ℝ) ∂g₀.volume
                ≤ ∑ _m ∈ Finset.univ.erase i, max C 0 :=
                  Finset.sum_le_sum fun m _ ↦
                    (integral_eig_rpow_le g₀ (gSeq j) (hbd j) m).trans (le_max_left C 0)
              _ = ((n - 1 : ℕ) : ℝ) * max C 0 := by
                  rw [Finset.sum_const, hs_card, nsmul_eq_mul]
  have hsum : Tendsto (fun j ↦
      2 ^ p * (2 ^ (p - 1) * ((∫ x, |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1) *
          |Q j x - 1| ∂g₀.volume) + (∫ x, |Q j x - 1| ∂g₀.volume)) +
        ∫ x, |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1) ∂g₀.volume)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (((htermA.add htermB).const_mul (2 ^ (p - 1))).add hterm2).const_mul (2 ^ p)
  refine squeeze_zero
    (fun j ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun j ↦ ?_) hsum
  have hpt : ∀ x,
      |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ * (g₀.volumeRatio (gSeq j) x) ^ (1 / p) - 1| ^ p ≤
        2 ^ p * (2 ^ (p - 1) * (|(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1) *
            |Q j x - 1| + |Q j x - 1|) +
          |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1)) := fun x ↦ by
    set lam := g₀.relativeEigenvalues (gSeq j) x i
    have hlam : 0 < lam := g₀.relativeEigenvalues_pos (gSeq j) x i
    have hP : g₀.volumeRatio (gSeq j) x = lam * Q j x := by
      rw [g₀.volumeRatio_eq_prod_relativeEigenvalues (gSeq j) x]
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    have hfactor : lam⁻¹ * (g₀.volumeRatio (gSeq j) x) ^ (1 / p) =
        (lam⁻¹) ^ ((p - 1) / p) * (Q j x) ^ (1 / p) := by
      rw [hP, Real.mul_rpow hlam.le (hQ_pos j x).le, ← mul_assoc]
      congr 1
      rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le, ← Real.rpow_neg_one lam,
        ← Real.rpow_add hlam]
      congr 1; field_simp [hp0.ne']; ring
    rw [hfactor]
    have hsplit : (lam⁻¹) ^ ((p - 1) / p) * (Q j x) ^ (1 / p) - 1 =
        (lam⁻¹) ^ ((p - 1) / p) * ((Q j x) ^ (1 / p) - 1) + ((lam⁻¹) ^ ((p - 1) / p) - 1) := by
      ring
    have htri : |(lam⁻¹) ^ ((p - 1) / p) * (Q j x) ^ (1 / p) - 1| ^ p ≤
        2 ^ p * (|(lam⁻¹) ^ ((p - 1) / p) * ((Q j x) ^ (1 / p) - 1)| ^ p +
          |(lam⁻¹) ^ ((p - 1) / p) - 1| ^ p) := by
      rw [hsplit]
      exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp0.le).trans
        (rpow_add_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hp0.le)
    refine htri.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hlam) _),
        Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hlam.le) _) (abs_nonneg _),
        ← Real.rpow_mul (inv_nonneg.mpr hlam.le), div_mul_cancel₀ _ hp0.ne']
      have hQp : |(Q j x) ^ (1 / p) - 1| ^ p ≤ |Q j x - 1| := by
        have hs := abs_rpow_sub_abs_rpow_le (a := Q j x) (b := 1) (t := 1 / p)
          (by positivity) (by rw [div_le_one hp0]; exact hp1.le)
        rw [abs_of_pos (hQ_pos j x), abs_one, Real.one_rpow] at hs
        calc |(Q j x) ^ (1 / p) - 1| ^ p
            ≤ (|Q j x - 1| ^ (1 / p)) ^ p := Real.rpow_le_rpow (abs_nonneg _) hs hp0.le
          _ = |Q j x - 1| := by
            rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hlam_inv : (lam⁻¹) ^ (p - 1) ≤ 2 ^ (p - 1) * (|lam⁻¹ - 1| ^ (p - 1) + 1) := by
        have hle : lam⁻¹ ≤ |lam⁻¹ - 1| + 1 := by linarith [le_abs_self (lam⁻¹ - 1)]
        have h1 := (Real.rpow_le_rpow (inv_nonneg.mpr hlam.le) hle hp1_pos.le).trans
          (rpow_add_le_two_rpow_mul (abs_nonneg _) zero_le_one hp1_pos.le)
        simpa only [Real.one_rpow] using h1
      calc (lam⁻¹) ^ (p - 1) * |(Q j x) ^ (1 / p) - 1| ^ p
          ≤ (2 ^ (p - 1) * (|lam⁻¹ - 1| ^ (p - 1) + 1)) * |Q j x - 1| :=
            mul_le_mul hlam_inv hQp (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
        _ = 2 ^ (p - 1) * (|lam⁻¹ - 1| ^ (p - 1) * |Q j x - 1| + |Q j x - 1|) := by ring
    · have hs := abs_rpow_sub_abs_rpow_le (a := lam⁻¹) (b := 1) (t := (p - 1) / p)
        (by positivity) (by rw [div_le_one hp0]; linarith)
      rw [abs_of_pos (inv_pos.mpr hlam), abs_one, Real.one_rpow] at hs
      calc |(lam⁻¹) ^ ((p - 1) / p) - 1| ^ p
          ≤ (|lam⁻¹ - 1| ^ ((p - 1) / p)) ^ p := Real.rpow_le_rpow (abs_nonneg _) hs hp0.le
        _ = |lam⁻¹ - 1| ^ (p - 1) := by
          rw [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hp0.ne']
  have hiA : Integrable (fun x ↦
      |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1) * |Q j x - 1|) g₀.volume :=
    integrable_of_continuous (((cont_inv_eig_sub_one_abs g₀ (gSeq j) i).rpow_const
      fun _ ↦ Or.inr hp1_pos.le).mul ((hQ_cont j).sub continuous_const).abs)
  have hiB : Integrable (fun x ↦ |Q j x - 1|) g₀.volume :=
    integrable_of_continuous ((hQ_cont j).sub continuous_const).abs
  have hi2 : Integrable (fun x ↦
      |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1)) g₀.volume :=
    integrable_of_continuous ((cont_inv_eig_sub_one_abs g₀ (gSeq j) i).rpow_const
      fun _ ↦ Or.inr hp1_pos.le)
  have hiAB : Integrable (fun x ↦ 2 ^ (p - 1) *
      (|(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1) * |Q j x - 1| + |Q j x - 1|))
      g₀.volume :=
    (hiA.add hiB).const_mul (2 ^ (p - 1))
  calc ∫ x, |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ *
          (g₀.volumeRatio (gSeq j) x) ^ (1 / p) - 1| ^ p ∂g₀.volume
      ≤ ∫ x, 2 ^ p * (2 ^ (p - 1) * (|(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1) *
          |Q j x - 1| + |Q j x - 1|) +
          |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1)) ∂g₀.volume :=
        integral_mono (integrable_of_continuous (cont_weight_sub_one_rpow g₀ (gSeq j) hp0.le i))
          ((hiAB.add hi2).const_mul _) hpt
    _ = 2 ^ p * (2 ^ (p - 1) * ((∫ x, |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1) *
          |Q j x - 1| ∂g₀.volume) + (∫ x, |Q j x - 1| ∂g₀.volume)) +
        ∫ x, |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ - 1| ^ (p - 1) ∂g₀.volume) := by
        rw [integral_const_mul, integral_add hiAB hi2, integral_const_mul, integral_add hiA hiB]

/-- **Gradient-energy convergence (`WeakConvergenceConsequence`)**: on a compact
manifold `M` with `0 < dim M < p`, if `|g_j⁻¹ - g_0⁻¹|_{g_0} → 0` in `L^{n(p-1)/2}(g_0)` and
`∫ |g_j|_{g_0}^{n/2} dV_{g_0} ≤ C`, then the `g_j`-Dirichlet `p`-energy of every `C^1` function
converges to its `g_0`-Dirichlet `p`-energy. -/
theorem tendsto_energy_of_metric_bounds
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p C : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hinv : Tendsto (fun j ↦ ∫ x,
        (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
          ∂g₀.volume) atTop (𝓝 0))
    (hbd : ∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    Tendsto (fun j ↦ ∫ x, ((gSeq j).cotangentNorm x (mvfderiv I φ x)) ^ p ∂(gSeq j).volume)
      atTop (𝓝 (∫ x, (g₀.cotangentNorm x (mvfderiv I φ x)) ^ p ∂g₀.volume)) := by
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let f₀ : M → ℝ := fun x ↦ g₀.cotangentNorm x (mvfderiv I φ x)
  let f : ℕ → M → ℝ := fun j x ↦
    (g₀.volumeRatio (gSeq j) x) ^ (1 / p) * (gSeq j).cotangentNorm x (mvfderiv I φ x)
  have hf₀_cont : Continuous f₀ := g₀.continuous_cotangentNorm_mvfderiv hφ
  have hf_cont : ∀ j, Continuous (f j) := fun j ↦
    ((g₀.continuous_volumeRatio (gSeq j)).rpow_const fun _ ↦ Or.inr (by positivity)).mul
      ((gSeq j).continuous_cotangentNorm_mvfderiv hφ)
  have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun x ↦ g₀.cotangentNorm_nonneg x _
  have hf_nn : ∀ j x, 0 ≤ f j x := fun j x ↦
    mul_nonneg (Real.rpow_nonneg (g₀.volumeRatio_nonneg (gSeq j) x) _)
      ((gSeq j).cotangentNorm_nonneg x _)
  have hvol_eq : ∀ j,
      (∫ x, ((gSeq j).cotangentNorm x (mvfderiv I φ x)) ^ p ∂(gSeq j).volume) =
        ∫ x, (f j x) ^ p ∂g₀.volume := fun j ↦ by
    rw [g₀.integral_volume_eq_integral_volumeRatio_smul (gSeq j)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f, smul_eq_mul]
    rw [Real.mul_rpow (Real.rpow_nonneg (g₀.volumeRatio_nonneg (gSeq j) x) _)
        ((gSeq j).cotangentNorm_nonneg x _),
      ← Real.rpow_mul (g₀.volumeRatio_nonneg (gSeq j) x),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  simp_rw [hvol_eq]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hf₀_cont.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
  set K : ℝ := max B 0
  have hK_bd : ∀ x, (f₀ x) ^ p ≤ K := fun x ↦ by
    have h1 := hB x (mem_univ x)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf₀_nn x) p)] at h1
    exact h1.trans (le_max_left B 0)
  have hdiff_zero : Tendsto (fun j ↦ ∫ x, |f j x - f₀ x| ^ p ∂g₀.volume) atTop (𝓝 0) := by
    have hsum : Tendsto (fun j ↦ K * ∑ i : Fin (Module.finrank ℝ E), ∫ x,
        |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ *
            (g₀.volumeRatio (gSeq j) x) ^ (1 / p) - 1| ^ p ∂g₀.volume) atTop (𝓝 0) := by
      have h := tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_integral_weight_sub_one g₀ gSeq hn hp hinv hbd i
      simpa only [Finset.sum_const_zero, mul_zero] using h.const_mul K
    refine squeeze_zero (fun j ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun j ↦ ?_) hsum
    have hpt : ∀ x, |f j x - f₀ x| ^ p ≤
        K * ∑ i, |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ *
            (g₀.volumeRatio (gSeq j) x) ^ (1 / p) - 1| ^ p := fun x ↦
      (g₀.abs_rpow_volumeRatio_mul_cotangentNorm_sub_le (gSeq j) x (mvfderiv I φ x) hp0).trans
        (mul_le_mul_of_nonneg_right (hK_bd x)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    calc ∫ x, |f j x - f₀ x| ^ p ∂g₀.volume
        ≤ ∫ x, K * ∑ i, |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ *
            (g₀.volumeRatio (gSeq j) x) ^ (1 / p) - 1| ^ p ∂g₀.volume :=
          integral_mono
            (integrable_of_continuous (((hf_cont j).sub hf₀_cont).abs.rpow_const
              fun _ ↦ Or.inr hp0.le))
            (integrable_of_continuous (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
              cont_weight_sub_one_rpow g₀ (gSeq j) hp0.le i)))
            hpt
      _ = K * ∑ i, ∫ x, |(g₀.relativeEigenvalues (gSeq j) x i)⁻¹ *
            (g₀.volumeRatio (gSeq j) x) ^ (1 / p) - 1| ^ p ∂g₀.volume := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
            integrable_of_continuous (cont_weight_sub_one_rpow g₀ (gSeq j) hp0.le i)]
  have hnorm_tendsto : Tendsto (fun j ↦ (∫ x, (f j x) ^ p ∂g₀.volume) ^ (1 / p))
      atTop (𝓝 ((∫ x, (f₀ x) ^ p ∂g₀.volume) ^ (1 / p))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (tendsto_rpow_zero (by positivity : (0 : ℝ) < 1 / p) hdiff_zero)
    simpa only [Real.norm_eq_abs] using
      abs_rpow_integral_sub_le (hf_cont j) hf₀_cont (hf_nn j) hf₀_nn hp1.le
  have hpow := ((continuous_id.rpow_const (p := p) (fun _ ↦ Or.inr hp0.le)).tendsto
    ((∫ x, (f₀ x) ^ p ∂g₀.volume) ^ (1 / p))).comp hnorm_tendsto
  have hcancel : ∀ {a : ℝ}, 0 ≤ a → (a ^ (1 / p)) ^ p = a := fun {a} ha ↦ by
    rw [← Real.rpow_mul ha, one_div_mul_cancel hp0.ne', Real.rpow_one]
  simpa only [Function.comp_def, id_eq,
    hcancel (integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn _ x) p),
    hcancel (integral_nonneg fun x ↦ Real.rpow_nonneg (hf₀_nn x) p)] using hpow

/-- **Pointwise `liminf` estimate (`LimInfEst`, eventual `ε`-form)**: on a compact, connected,
boundaryless `T₃` manifold with `0 < dim M < p` and `D > 0`, under `L^{n(p-1)/2}` convergence of
`|g_j⁻¹ - g_0⁻¹|_{g_0}` to `0` and uniform `L^{n/2}` boundedness of `|g_j|_{g_0}`, for all
`x₁, x₂ ∈ M` and `ε > 0`, eventually `d^D_{p, g_0, g_0}(x₁, x₂) - ε ≤ d^D_{p, g_j, g_0}(x₁, x₂)`.
-/
theorem limInfEst_eventually [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p D C : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 < D)
    (hinv : Tendsto (fun j ↦ ∫ x,
        (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
          ∂g₀.volume) atTop (𝓝 0))
    (hbd : ∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C)
    (x₁ x₂ : M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      modifiedDpDist g₀ g₀ p D x₁ x₂ - ε ≤ modifiedDpDist (gSeq j) g₀ p D x₁ x₂ := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  set S_c1 : Set ℝ := {r : ℝ | ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ ∧
    (∫ z, (g₀.cotangentNorm z (mvfderiv I φ z)) ^ p ∂g₀.volume) ≤ 1 ∧
    holderSeminorm g₀ p φ ≤ ENNReal.ofReal D ∧ r = |φ x₁ - φ x₂|}
  have h0_mem : (0 : ℝ) ∈ S_c1 := by
    refine ⟨fun _ ↦ 0, contMDiff_const, ?_, by simp, by simp⟩
    have hz : ∀ z : M, (g₀.cotangentNorm z (mvfderiv I (fun _ : M ↦ (0 : ℝ)) z)) ^ p = 0 :=
      fun z ↦ by
        have h0 : mvfderiv I (fun _ : M ↦ (0 : ℝ)) z = 0 := by
          ext v; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
        rw [h0, g₀.cotangentNorm_zero, Real.zero_rpow hp0.ne']
    simp_rw [hz, integral_zero]; exact zero_le_one
  have hlt : modifiedDpDist g₀ g₀ p D x₁ x₂ - ε / 2 < sSup S_c1 := by
    rw [← modifiedDpDist_eq_sSup_contMDiff_one g₀ g₀ hn hp hD x₁ x₂]; linarith
  obtain ⟨_, ⟨φ, hφ, hE₀, hH₀, rfl⟩, hφ_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hlt
  let E_j : ℕ → ℝ := fun j ↦ ∫ x, ((gSeq j).cotangentNorm x (mvfderiv I φ x)) ^ p ∂(gSeq j).volume
  let E₀ : ℝ := ∫ x, (g₀.cotangentNorm x (mvfderiv I φ x)) ^ p ∂g₀.volume
  have hE_tendsto : Tendsto E_j atTop (𝓝 E₀) :=
    tendsto_energy_of_metric_bounds g₀ gSeq hn hp hinv hbd hφ
  let c : ℕ → ℝ := fun j ↦ (max 1 ((E_j j) ^ (1 / p)))⁻¹
  have hc_pos : ∀ j, 0 < c j := fun j ↦
    inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  have hc_le1 : ∀ j, c j ≤ 1 := fun j ↦ inv_le_one_of_one_le₀ (le_max_left 1 _)
  have hE₀_nn : 0 ≤ E₀ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (g₀.cotangentNorm_nonneg x _) p
  have hE₀_rpow : E₀ ^ (1 / p) ≤ 1 :=
    (Real.rpow_le_rpow hE₀_nn hE₀ (by positivity)).trans_eq (Real.one_rpow _)
  have hc_tendsto : Tendsto c atTop (𝓝 1) := by
    have h1 : Tendsto (fun j ↦ max 1 ((E_j j) ^ (1 / p))) atTop (𝓝 (max 1 (E₀ ^ (1 / p)))) :=
      tendsto_const_nhds.max
        (((continuous_id.rpow_const (p := 1 / p) (fun _ ↦ Or.inr (by positivity))).tendsto E₀).comp
          hE_tendsto)
    rw [max_eq_left hE₀_rpow] at h1
    simpa only [inv_one] using h1.inv₀ one_ne_zero
  have hadm : ∀ j, IsAdmissibleModifiedDp (gSeq j) g₀ p D (c j • φ) := fun j ↦ by
    rw [isAdmissibleModifiedDp_iff]
    refine ⟨hasWeakGradEnergyLe_of_contMDiff_one (gSeq j) hp0 (contMDiff_const.mul hφ) ?_, ?_⟩
    · have hmv : ∀ z, mvfderiv I (c j • φ) z = c j • mvfderiv I φ z := fun z ↦
        ((hφ.mdifferentiable one_ne_zero z).hasMFDerivAt.const_smul (c j)).mfderiv
      simp_rw [hmv, (gSeq j).cotangentNorm_smul, abs_of_pos (hc_pos j),
        Real.mul_rpow (hc_pos j).le ((gSeq j).cotangentNorm_nonneg _ _), integral_const_mul]
      have hEj_nn : 0 ≤ E_j j :=
        integral_nonneg fun x ↦ Real.rpow_nonneg ((gSeq j).cotangentNorm_nonneg x _) p
      have hle : c j * (E_j j) ^ (1 / p) ≤ 1 := by
        dsimp only [c]
        rw [inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)), mul_one]
        exact le_max_right 1 _
      have hpow := (Real.rpow_le_rpow (mul_nonneg (hc_pos j).le (Real.rpow_nonneg hEj_nn _))
        hle hp0.le).trans_eq (Real.one_rpow p)
      rw [Real.mul_rpow (hc_pos j).le (Real.rpow_nonneg hEj_nn _), ← Real.rpow_mul hEj_nn,
        one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
      exact hpow
    · rw [holderSeminorm_smul, abs_of_pos (hc_pos j)]
      calc ENNReal.ofReal (c j) * holderSeminorm g₀ p φ
          ≤ 1 * ENNReal.ofReal D := by
            refine mul_le_mul' ?_ hH₀
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hc_le1 j)
        _ = ENNReal.ofReal D := one_mul _
  have hprod : Tendsto (fun j ↦ c j * |φ x₁ - φ x₂|) atTop (𝓝 |φ x₁ - φ x₂|) := by
    simpa only [one_mul] using hc_tendsto.mul_const |φ x₁ - φ x₂|
  have hev : ∀ᶠ j in atTop, modifiedDpDist g₀ g₀ p D x₁ x₂ - ε < c j * |φ x₁ - φ x₂| :=
    hprod.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev] with j hj
  have hlb : c j * |φ x₁ - φ x₂| ≤ modifiedDpDist (gSeq j) g₀ p D x₁ x₂ := by
    have h1 := abs_sub_le_modifiedDpDist (gSeq j) g₀ hn hp hD.le (hadm j) x₁ x₂
    simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos (hc_pos j)] using h1
  exact hj.le.trans hlb

/-- **Pointwise `liminf` estimate (`LimInfEst`)**: on a compact, connected, boundaryless `T₃`
manifold with `0 < dim M < p` and `D > 0`, if `∫ |g_j⁻¹ - g_0⁻¹|_{g_0}^{n(p-1)/2} dV_{g_0} → 0` and
`∫ |g_j|_{g_0}^{n/2} dV_{g_0} ≤ C`, then for all `x₁, x₂ ∈ M`,
`d^D_{p, g_0, g_0}(x₁, x₂) ≤ liminf_{j → ∞} d^D_{p, g_j, g_0}(x₁, x₂)`. -/
theorem limInfEst [T3Space M] [ConnectedSpace M] [I.Boundaryless]
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p D C : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    (hD : 0 < D)
    (hinv : Tendsto (fun j ↦ ∫ x,
        (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
          ∂g₀.volume) atTop (𝓝 0))
    (hbd : ∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C)
    (x₁ x₂ : M) :
    ENNReal.ofReal (modifiedDpDist g₀ g₀ p D x₁ x₂) ≤
      liminf (fun j ↦ ENNReal.ofReal (modifiedDpDist (gSeq j) g₀ p D x₁ x₂)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  have hb_top : b ≠ ⊤ := ne_top_of_lt hb
  have hb_lt : b.toReal < modifiedDpDist g₀ g₀ p D x₁ x₂ := by
    have h := (ENNReal.toReal_lt_toReal hb_top ENNReal.ofReal_ne_top).mpr hb
    rwa [ENNReal.toReal_ofReal (modifiedDpDist_nonneg g₀ g₀ p D x₁ x₂)] at h
  have hε : 0 < modifiedDpDist g₀ g₀ p D x₁ x₂ - b.toReal := sub_pos.mpr hb_lt
  have hev : ∀ᶠ j in atTop, b ≤ ENNReal.ofReal (modifiedDpDist (gSeq j) g₀ p D x₁ x₂) := by
    filter_upwards [limInfEst_eventually g₀ gSeq hn hp hD hinv hbd x₁ x₂ hε] with j hj
    rw [← ENNReal.ofReal_toReal hb_top]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact le_liminf_of_le (by isBoundedDefault) hev

end LimInfEstimate

end

end Papers.arxiv_2311_13450
