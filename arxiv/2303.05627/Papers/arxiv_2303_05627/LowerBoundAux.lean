module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05627.Estimators
public import Papers.arxiv_2303_05627.Hypotheses

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Auxiliary Kernel, Deviation, and Concentration Estimates for the Lower Bound

This module supplies the reusable analytical and probabilistic estimates for
`Papers.«arxiv-2303.05627».LowerBound`: uniform kernel bounds and `L¹`/`L²` scaling identities,
centered empirical deviation decompositions, explicit `BddAbove` bounds for the normalized
supremum of `|estDn|`, and a frequent Bernstein/Borel–Cantelli upper bound ensuring coboundedness
in `Filter.liminf`.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2303_05627

/-! ### 1. Kernel Bounds, Integrals, and Centered Deviation Identities -/

/-- Uniform bound on `|waveletKernelZ φ x y|` derived from `WaveletH1 φ B`. -/
theorem exists_waveletKernelZ_bound {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B) :
    ∃ M_K : ℝ, 0 < M_K ∧ ∀ x y : ℝ, |waveletKernelZ φ x y| ≤ M_K := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  rw [WaveletH2_iff] at h2
  obtain ⟨_, _, ⟨M, _, _, _, hΦM, _⟩, hdom, _⟩ := h2
  exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1),
    fun x y ↦ (hdom x y).trans ((hΦM (x - y)).trans (le_max_left M 1))⟩

/-- Uniform bound `|tensorKernelZ d φ x y| ≤ M_K ^ d` from a 1D kernel bound `M_K`. -/
theorem tensorKernelZ_abs_le {d : ℕ} {φ : ℝ → ℝ} {M_K : ℝ}
    (hbd : ∀ x y : ℝ, |waveletKernelZ φ x y| ≤ M_K) (x y : Fin d → ℝ) :
    |tensorKernelZ d φ x y| ≤ M_K ^ d := by
  rw [tensorKernelZ_apply, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ hbd (x m) (y m)).trans_eq
    (by simp)

/-- Continuity of `s ↦ tensorKernelZ d φ (2^j₀ * s) (2^j₀ * u)` under `WaveletH1`. -/
theorem continuous_rescaled_tensorKernelZ {d : ℕ} {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B)
    (j₀ : ℕ) (u : Fin d → ℝ) :
    Continuous (fun s : Fin d → ℝ ↦
      tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)) := by
  simp_rw [tensorKernelZ_apply]
  exact continuous_finsetProd _ fun m _ ↦
    (continuous_waveletKernelZ_fst h1.continuous h1.support _).comp
      (continuous_const.mul (continuous_apply m))

/-- Lebesgue integrability of `s ↦ |tensorKernelZ d φ (2^j₀ * s) (2^j₀ * u)|` on `ℝᵈ`. -/
theorem integrable_abs_rescaled_tensorKernelZ {d : ℕ} {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B)
    {M_K : ℝ} (hbd : ∀ x y : ℝ, |waveletKernelZ φ x y| ≤ M_K) (j₀ : ℕ) (u : Fin d → ℝ) :
    Integrable (fun s : Fin d → ℝ ↦
      |tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)|) := by
  let h : ℝ := (2 : ℝ) ^ (-(j₀ : ℤ))
  have hbh : 0 ≤ (B : ℝ) * h := by positivity
  let Box : Set (Fin d → ℝ) := Set.pi Set.univ fun m ↦
    Set.Icc (u m - (B : ℝ) * h) (u m + (B : ℝ) * h)
  let f : (Fin d → ℝ) → ℝ := fun s ↦
    |tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)|
  have hBox_lt : volume Box < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hzero_out : ∀ s ∉ Box, f s = 0 := by
    intro s hs
    simp only [Box, Set.mem_univ_pi, Set.mem_Icc, not_forall, not_and] at hs
    obtain ⟨m, hm⟩ := hs
    have hgt : (B : ℝ) * h < |s m - u m| := by
      rcases lt_or_ge (s m) (u m - (B : ℝ) * h) with hlt | hle
      · rw [abs_of_neg (by linarith)]; linarith
      · have hgt' : u m + (B : ℝ) * h < s m := lt_of_not_ge (hm hle)
        rw [abs_of_pos (by linarith)]; linarith
    have h2 : (B : ℝ) < |(2 : ℝ) ^ j₀ * s m - (2 : ℝ) ^ j₀ * u m| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      have hh : (2 : ℝ) ^ j₀ * h = 1 := by simp [h, zpow_neg, zpow_natCast]
      calc (B : ℝ) = (2 : ℝ) ^ j₀ * ((B : ℝ) * h) := by rw [mul_left_comm, hh, mul_one]
        _ < (2 : ℝ) ^ j₀ * |s m - u m| := mul_lt_mul_of_pos_left hgt (by positivity)
    dsimp only [f]
    rw [tensorKernelZ_apply, Finset.prod_eq_zero (Finset.mem_univ m)
      (waveletKernelZ_eq_zero_of_abs_sub_gt h1.support h2), abs_zero]
  have hf_on : IntegrableOn f Box :=
    (integrableOn_const (C := M_K ^ d) (hs := hBox_lt.ne)).mono'
      (continuous_rescaled_tensorKernelZ h1 j₀ u).abs.aestronglyMeasurable.restrict
      (Eventually.of_forall fun s ↦ by
        simpa [Real.norm_eq_abs, abs_abs, f] using tensorKernelZ_abs_le hbd _ _)
  have hind : Box.indicator f = f := by ext s; by_cases hs : s ∈ Box <;> simp [hs, hzero_out]
  change Integrable f
  rw [← hind]
  exact (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr hf_on

/-- `L¹(ℝᵈ)` bound `∫ |tensorKernelZ d φ (2^j₀ s) (2^j₀ u)| ds ≤ 2^{-d j₀} (2 B M_K)^d`. -/
theorem integral_abs_rescaled_tensorKernelZ_le {d : ℕ} {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B)
    {M_K : ℝ} (hbd : ∀ x y : ℝ, |waveletKernelZ φ x y| ≤ M_K) (j₀ : ℕ) (u : Fin d → ℝ) :
    ∫ s : Fin d → ℝ,
        |tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)| ≤
      (2 : ℝ) ^ (-(d * j₀ : ℤ)) * (2 * (B : ℝ) * M_K) ^ d := by
  have h1D (y : ℝ) : ∫ x : ℝ, |waveletKernelZ φ x y| ≤ 2 * (B : ℝ) * M_K := by
    let S : Set ℝ := Set.Icc (y - (B : ℝ)) (y + (B : ℝ))
    have hS_lt : volume S < ⊤ := isCompact_Icc.measure_lt_top
    have hS_vol : (volume S).toReal = 2 * (B : ℝ) := by
      dsimp [S]
      rw [Real.volume_Icc, show y + (B : ℝ) - (y - (B : ℝ)) = 2 * (B : ℝ) by ring,
        ENNReal.toReal_ofReal (mul_nonneg zero_le_two (Nat.cast_nonneg B))]
    have hzero : ∀ x ∉ S, |waveletKernelZ φ x y| = 0 := fun x hx ↦ by
      have hB_nn : (0 : ℝ) ≤ B := Nat.cast_nonneg B
      have hgt : (B : ℝ) < |x - y| := by
        simp only [S, Set.mem_Icc, not_and] at hx
        rcases lt_or_ge x (y - (B : ℝ)) with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · have hx' := lt_of_not_ge (hx h); rw [abs_of_pos (by linarith)]; linarith
      rw [waveletKernelZ_eq_zero_of_abs_sub_gt h1.support hgt, abs_zero]
    have hon : IntegrableOn (fun x : ℝ ↦ |waveletKernelZ φ x y|) S :=
      (integrableOn_const (C := M_K) (hs := hS_lt.ne)).mono'
        (continuous_waveletKernelZ_fst h1.continuous
          h1.support y).abs.aestronglyMeasurable.restrict
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs, abs_abs] using hbd x y)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact (setIntegral_mono_on hon (integrableOn_const (C := M_K) (hs := hS_lt.ne))
      measurableSet_Icc fun x _ ↦ hbd x y).trans_eq (by simp [Measure.real, hS_vol])
  have hprod :
      ∫ s : Fin d → ℝ,
          |tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)| =
        ∏ m : Fin d, ∫ t : ℝ, |waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m)| := by
    simp_rw [tensorKernelZ_apply, Finset.abs_prod]
    exact MeasureTheory.integral_fin_nat_prod_volume_eq_prod
      (fun m t ↦ |waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m)|)
  rw [hprod]
  have hterm (m : Fin d) :
      ∫ t : ℝ, |waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m)| ≤
        ((2 : ℝ) ^ j₀)⁻¹ * (2 * (B : ℝ) * M_K) := by
    rw [MeasureTheory.Measure.integral_comp_mul_left
        (fun x : ℝ ↦ |waveletKernelZ φ x ((2 : ℝ) ^ j₀ * u m)|) ((2 : ℝ) ^ j₀),
      smul_eq_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (h1D _) (by positivity)
  calc ∏ m : Fin d, ∫ t : ℝ, |waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m)|
      ≤ ∏ _m : Fin d, ((2 : ℝ) ^ j₀)⁻¹ * (2 * (B : ℝ) * M_K) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
          fun m _ ↦ hterm m
    _ = (2 : ℝ) ^ (-(d * j₀ : ℤ)) * (2 * (B : ℝ) * M_K) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow, ← pow_mul,
          mul_comm j₀ d, zpow_neg, ← Nat.cast_mul, zpow_natCast]

/-- Exact `L²(ℝᵈ)` rescaling identity:
`∫ (tensorKernelZ d φ (2^j₀ s) (2^j₀ u))² ds = 2^{-d j₀} kernelSqIntegral d φ j₀ u`. -/
theorem integral_sq_rescaled_tensorKernelZ {d : ℕ} (φ : ℝ → ℝ) (j₀ : ℕ) (u : Fin d → ℝ) :
    ∫ s : Fin d → ℝ,
        (tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)) ^ 2 =
      (2 : ℝ) ^ (-(d * j₀ : ℤ)) * kernelSqIntegral d φ j₀ u := by
  have hprod :
      ∫ s : Fin d → ℝ,
          (tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)) ^ 2 =
        ∏ m : Fin d,
          ∫ t : ℝ, (waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m)) ^ 2 := by
    simp_rw [tensorKernelZ_apply, ← Finset.prod_pow]
    exact MeasureTheory.integral_fin_nat_prod_volume_eq_prod
      (fun m t ↦ (waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m)) ^ 2)
  rw [hprod]
  have hterm (m : Fin d) :
      ∫ t : ℝ, (waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m)) ^ 2 =
        ((2 : ℝ) ^ j₀)⁻¹ * ∫ x : ℝ, (waveletKernelZ φ x ((2 : ℝ) ^ j₀ * u m)) ^ 2 := by
    rw [MeasureTheory.Measure.integral_comp_mul_left
        (fun x : ℝ ↦ (waveletKernelZ φ x ((2 : ℝ) ^ j₀ * u m)) ^ 2) ((2 : ℝ) ^ j₀),
      smul_eq_mul, abs_of_pos (by positivity)]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow, ← pow_mul, mul_comm j₀ d, ← kernelSqIntegral_eq_prod, zpow_neg, ← Nat.cast_mul,
    zpow_natCast]

/-- Exact centered empirical deviation identity rewriting `estDn` in terms of the unrescaled
tensor kernel evaluated at `U_i = (F_m(X_{i,m}))`. -/
theorem estDn_eq_scaled_sum_sub {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B)
    {C : ProbabilityTheory.MultivariateCopula d}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    (j₀ n : ℕ) (ω : Ω) (u : Fin d → ℝ) :
    let f : (Fin d → ℝ) → ℝ := fun s ↦
      tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)
    estDn μ d φ j₀ n F X ω u =
      ((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j₀)) *
        (∑ i : Fin n, f (fun m ↦ F m (X i ω m)) - (n : ℝ) * ∫ s, f s ∂C.measure) := by
  intro f
  obtain ⟨M_K, _, hbd⟩ := exists_waveletKernelZ_bound h1
  have hf_meas : Measurable f := (continuous_rescaled_tensorKernelZ h1 j₀ u).measurable
  have hU_meas (i : ℕ) : Measurable (fun ω' m ↦ F m (X i ω' m)) :=
    measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp ((measurable_pi_apply m).comp (hX_meas i))
  have hf_int (i : Fin n) : Integrable (fun ω' ↦ f (fun m ↦ F m (X i ω' m))) μ :=
    Integrable.of_bound (hf_meas.comp (hU_meas i)).aestronglyMeasurable (M_K ^ d)
      (Eventually.of_forall fun ω' ↦ by
        simpa [Real.norm_eq_abs, f] using tensorKernelZ_abs_le hbd _ _)
  have hint_eq (i : Fin n) : ∫ ω', f (fun m ↦ F m (X i ω' m)) ∂μ = ∫ s, f s ∂C.measure := by
    rw [← hU_law i, integral_map (hU_meas i).aemeasurable hf_meas.aestronglyMeasurable]
  have htilde (ω' : Ω) :
      tildeEstimatorZ d φ j₀ n F (fun i ↦ X i ω') u =
        ((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j₀)) * ∑ i : Fin n, f (fun m ↦ F m (X i ω' m)) := by
    rw [tildeEstimatorZ_apply]; simp_rw [tensorKernelZRescaled_eq]; rw [← Finset.mul_sum]
    change (n : ℝ)⁻¹ * ((2 : ℝ) ^ (d * j₀) * ∑ i : Fin n, f _) = _; ring
  rw [estDn_apply]; simp_rw [htilde]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hf_int i]
  simp_rw [hint_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Explicit upper bound proving `BddAbove` for the image of the normalized centered deviation
over `unitOpenCube d`. -/
theorem bddAbove_rateSeq_abs_estDn_div_sqrt {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ}
    (h1 : WaveletH1 φ B) (h3 : WaveletH3 φ) (j : ℕ → ℕ)
    {C : ProbabilityTheory.MultivariateCopula d}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    (n : ℕ) (ω : Ω) :
    BddAbove ((fun u ↦ rateSeq d j n *
      (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
        unitOpenCube d) := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨D₁, _, hD₁_pos, _, hK_bd⟩ := kernelSqIntegral_bounds (d := d) h2 h3
  obtain ⟨M_K, _, hbd⟩ := exists_waveletKernelZ_bound h1
  refine ⟨rateSeq d j n * ((2 * (2 : ℝ) ^ (d * j n) * M_K ^ d) / Real.sqrt D₁), ?_⟩
  rintro _ ⟨u, _, rfl⟩
  let f : (Fin d → ℝ) → ℝ := fun s ↦
    tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ (j n) * s m) (fun m ↦ (2 : ℝ) ^ (j n) * u m)
  have hf_int_C : Integrable f C.measure :=
    Integrable.of_bound
      (continuous_rescaled_tensorKernelZ h1 (j n) u).measurable.aestronglyMeasurable
      (M_K ^ d) (Eventually.of_forall fun s ↦ by
        simpa [Real.norm_eq_abs, f] using tensorKernelZ_abs_le hbd _ _)
  have hint_bd : |∫ s, f s ∂C.measure| ≤ M_K ^ d :=
    abs_integral_le_integral_abs.trans ((integral_mono hf_int_C.abs (integrable_const _) fun s ↦
      by simpa [f] using tensorKernelZ_abs_le hbd _ _).trans_eq (by simp))
  have hsum_bd : |∑ i : Fin n, f (fun m ↦ F m (X i ω m)) - (n : ℝ) * ∫ s, f s ∂C.measure| ≤
      2 * (n : ℝ) * M_K ^ d := by
    calc |∑ i : Fin n, f (fun m ↦ F m (X i ω m)) - (n : ℝ) * ∫ s, f s ∂C.measure|
        ≤ |∑ i : Fin n, f (fun m ↦ F m (X i ω m))| + |(n : ℝ) * ∫ s, f s ∂C.measure| :=
          abs_sub _ _
      _ ≤ (∑ i : Fin n, |f (fun m ↦ F m (X i ω m))|) + (n : ℝ) * |∫ s, f s ∂C.measure| := by
          gcongr; · exact Finset.abs_sum_le_sum_abs _ _
          · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ (∑ _i : Fin n, M_K ^ d) + (n : ℝ) * M_K ^ d := by
          gcongr with i _; simpa [f] using tensorKernelZ_abs_le hbd _ _
      _ = 2 * (n : ℝ) * M_K ^ d := by simp; ring
  have hest_bd : |estDn μ d φ (j n) n F X ω u| ≤ 2 * (2 : ℝ) ^ (d * j n) * M_K ^ d := by
    rw [estDn_eq_scaled_sum_sub h1 hX_meas hF_meas hU_law (j n) n ω u, abs_mul,
      abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans ?_
    by_cases hn : n = 0
    · subst hn; simp only [CharP.cast_eq_zero, inv_zero, zero_mul, mul_zero]; positivity
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact (le_of_eq (by
        calc ((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j n)) * (2 * (n : ℝ) * M_K ^ d)
            = 2 * ((n : ℝ)⁻¹ * (n : ℝ)) * (2 : ℝ) ^ (d * j n) * M_K ^ d := by ring
          _ = 2 * (2 : ℝ) ^ (d * j n) * M_K ^ d := by rw [inv_mul_cancel₀ hn_pos.ne', mul_one]))
  have hr_nn : 0 ≤ rateSeq d j n := by rw [rateSeq_apply]; exact Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hest_bd
    (Real.sqrt_pos.mpr hD₁_pos) (Real.sqrt_le_sqrt (hK_bd (j n) u).1)) hr_nn

/-! ### 2. Tensor-Block Decomposition, Subgaussian Tails, and Frequent Upper Bound -/

private def boxTranslate (d B j₀ : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(B : ℤ)) ((2 : ℤ) ^ j₀)

private def phiTensorBlock (d : ℕ) (φ : ℝ → ℝ) (j₀ : ℕ) (k : Fin d → ℤ)
    (s : Fin d → ℝ) : ℝ :=
  ∏ m : Fin d, φ ((2 : ℝ) ^ j₀ * s m - (k m : ℝ))

private theorem phiTensorBlock_measurable {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    (j₀ : ℕ) (k : Fin d → ℤ) : Measurable (phiTensorBlock d φ j₀ k) :=
  (continuous_finsetProd _ fun m _ ↦ h1.continuous.comp
    ((continuous_const.mul (continuous_apply m)).sub continuous_const)).measurable

private theorem phiTensorBlock_abs_le {d : ℕ} {φ : ℝ → ℝ} {M₀ : ℝ}
    (hM₀ : ∀ x, |φ x| ≤ M₀) (j₀ : ℕ) (k : Fin d → ℤ) (s : Fin d → ℝ) :
    |phiTensorBlock d φ j₀ k s| ≤ M₀ ^ d := by
  dsimp [phiTensorBlock]; rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ hM₀ _).trans_eq (by simp)

private theorem phiTensorBlock_integrable {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    {M₀ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀) {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (j₀ : ℕ) (k : Fin d → ℤ) : Integrable (phiTensorBlock d φ j₀ k) P :=
  Integrable.of_bound (phiTensorBlock_measurable h1 j₀ k).aestronglyMeasurable (M₀ ^ d)
    (Eventually.of_forall fun y ↦ by
      simpa [Real.norm_eq_abs] using phiTensorBlock_abs_le hM₀ j₀ k y)

private theorem card_boxTranslate_le (d B j₀ : ℕ) :
    ((boxTranslate d B j₀).card : ℝ) ≤ ((B : ℝ) + 2) ^ d * (2 : ℝ) ^ (d * j₀) := by
  dsimp [boxTranslate]
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, Int.card_Icc]
  have hnn : (0 : ℤ) ≤ (2 : ℤ) ^ j₀ + 1 - -(B : ℤ) := by
    have : (0 : ℤ) ≤ (2 : ℤ) ^ j₀ := by positivity
    linarith [show (0 : ℤ) ≤ B from Int.natCast_nonneg B]
  have hnat : ((2 : ℤ) ^ j₀ + 1 - -(B : ℤ)).toNat ≤ (B + 2) * 2 ^ j₀ := by
    rw [← Int.ofNat_le, Int.toNat_of_nonneg hnn]
    have h2 : (1 : ℤ) ≤ (2 : ℤ) ^ j₀ := one_le_pow₀ (by norm_num)
    push_cast
    nlinarith [show (0 : ℤ) ≤ B from Int.natCast_nonneg B]
  have h1d : (((((2 : ℤ) ^ j₀ + 1 - -(B : ℤ)).toNat : ℕ) : ℝ)) ≤
      ((B : ℝ) + 2) * (2 : ℝ) ^ j₀ := by exact_mod_cast hnat
  calc (((((2 : ℤ) ^ j₀ + 1 - -(B : ℤ)).toNat : ℕ) : ℝ)) ^ d
      ≤ (((B : ℝ) + 2) * (2 : ℝ) ^ j₀) ^ d := pow_le_pow_left₀ (by positivity) h1d d
    _ = ((B : ℝ) + 2) ^ d * (2 : ℝ) ^ (d * j₀) := by rw [mul_pow, ← pow_mul, mul_comm j₀ d]

private theorem sum_abs_phiTensorBlock_le {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    {M₀ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀) (j₀ : ℕ) (u : Fin d → ℝ) :
    ∑ k ∈ boxTranslate d B j₀, |phiTensorBlock d φ j₀ k u| ≤ (((B : ℝ) + 2) * M₀) ^ d := by
  have h_sum_eq :
      ∑ k ∈ boxTranslate d B j₀, |phiTensorBlock d φ j₀ k u| =
        ∏ m : Fin d, ∑ l ∈ Finset.Icc (-(B : ℤ)) ((2 : ℤ) ^ j₀),
          |φ ((2 : ℝ) ^ j₀ * u m - (l : ℝ))| := by
    have h1_eq : ∑ k ∈ boxTranslate d B j₀, |phiTensorBlock d φ j₀ k u| =
        ∑ k ∈ boxTranslate d B j₀, ∏ m : Fin d, |φ ((2 : ℝ) ^ j₀ * u m - (k m : ℝ))| :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp [phiTensorBlock]; rw [Finset.abs_prod]
    rw [h1_eq]
    exact (Finset.prod_univ_sum
      (fun _ : Fin d ↦ Finset.Icc (-(B : ℤ)) ((2 : ℤ) ^ j₀))
      (fun m l ↦ |φ ((2 : ℝ) ^ j₀ * u m - (l : ℝ))|)).symm
  rw [h_sum_eq]
  calc ∏ m : Fin d, ∑ l ∈ Finset.Icc (-(B : ℤ)) ((2 : ℤ) ^ j₀),
        |φ ((2 : ℝ) ^ j₀ * u m - (l : ℝ))|
      ≤ ∏ _m : Fin d, ((B : ℝ) + 2) * M₀ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun m _ ↦
          ((summable_abs_phi_sub h1.support _).sum_le_tsum _
            (fun _ _ ↦ abs_nonneg _)).trans (thetaPhi_bdd h1.support hM₀ _)
    _ = (((B : ℝ) + 2) * M₀) ^ d := by simp

private theorem integrable_phi_shift_sq {B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    {M₀ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀) (j₀ : ℕ) (km : ℤ) :
    Integrable (fun t : ℝ ↦ (φ ((2 : ℝ) ^ j₀ * t - (km : ℝ))) ^ 2) := by
  let S : Set ℝ := Set.Icc ((km : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)))
    (((km : ℝ) + (B : ℝ)) * (2 : ℝ) ^ (-(j₀ : ℤ)))
  have hzero : ∀ t ∉ S, (φ ((2 : ℝ) ^ j₀ * t - (km : ℝ))) ^ 2 = 0 := fun t ht ↦ by
    simp only [S, Set.mem_Icc, not_and] at ht
    have hpow2 : (0 : ℝ) < (2 : ℝ) ^ j₀ := by positivity
    have hh : (2 : ℝ) ^ j₀ * (2 : ℝ) ^ (-(j₀ : ℤ)) = 1 := by simp [zpow_neg, zpow_natCast]
    have hnot : (2 : ℝ) ^ j₀ * t - (km : ℝ) ∉ Set.Icc (0 : ℝ) (B : ℝ) := fun hm ↦ by
      rcases lt_or_ge t ((km : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ))) with hlt | hle
      · have h1' := mul_lt_mul_of_pos_left hlt hpow2
        rw [mul_left_comm, hh, mul_one] at h1'; linarith [hm.1]
      · have h1' := mul_lt_mul_of_pos_left (lt_of_not_ge (ht hle)) hpow2
        rw [mul_left_comm, hh, mul_one] at h1'; linarith [hm.2]
    rw [h1.support _ hnot, sq_eq_zero_iff]
  have hon : IntegrableOn (fun t : ℝ ↦ (φ ((2 : ℝ) ^ j₀ * t - (km : ℝ))) ^ 2) S :=
    (integrableOn_const (C := M₀ ^ 2) (hs := isCompact_Icc.measure_lt_top.ne)).mono'
      ((h1.continuous.comp ((continuous_const.mul continuous_id).sub
        continuous_const)).pow 2).aestronglyMeasurable.restrict
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ _) 2)
  have hind : S.indicator (fun t : ℝ ↦ (φ ((2 : ℝ) ^ j₀ * t - (km : ℝ))) ^ 2) =
      fun t : ℝ ↦ (φ ((2 : ℝ) ^ j₀ * t - (km : ℝ))) ^ 2 := by
    ext t; by_cases ht : t ∈ S <;> simp [ht, hzero]
  change Integrable (fun t : ℝ ↦ (φ ((2 : ℝ) ^ j₀ * t - (km : ℝ))) ^ 2)
  rw [← hind]; exact (integrable_indicator_iff measurableSet_Icc).mpr hon

private theorem integral_phi_shift_sq_le {B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    {M₀ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀) (j₀ : ℕ) (km : ℤ) :
    ∫ t : ℝ, (φ ((2 : ℝ) ^ j₀ * t - (km : ℝ))) ^ 2 ≤ ((2 : ℝ) ^ j₀)⁻¹ * ((B : ℝ) * M₀ ^ 2) := by
  rw [MeasureTheory.Measure.integral_comp_mul_left
    (fun x : ℝ ↦ (φ (x - (km : ℝ))) ^ 2) ((2 : ℝ) ^ j₀), smul_eq_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let S : Set ℝ := Set.Icc (km : ℝ) ((km : ℝ) + (B : ℝ))
  have hS_vol : (volume S).toReal = (B : ℝ) := by
    dsimp [S]
    rw [Real.volume_Icc, show (km : ℝ) + (B : ℝ) - (km : ℝ) = (B : ℝ) by ring,
      ENNReal.toReal_ofReal (Nat.cast_nonneg B)]
  have hzero : ∀ x ∉ S, (φ (x - (km : ℝ))) ^ 2 = 0 := fun x hx ↦ by
    simp only [S, Set.mem_Icc, not_and] at hx
    rw [h1.support _ fun hm ↦ hx (by linarith [hm.1]) (by linarith [hm.2]), sq_eq_zero_iff]
  have hon : IntegrableOn (fun x : ℝ ↦ (φ (x - (km : ℝ))) ^ 2) S :=
    (integrableOn_const (C := M₀ ^ 2) (hs := isCompact_Icc.measure_lt_top.ne)).mono'
      ((h1.continuous.comp
        (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable.restrict
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ _) 2)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact (setIntegral_mono_on hon (integrableOn_const (C := M₀ ^ 2)
    (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc fun x _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ _) 2).trans_eq
    (by simp [Measure.real, hS_vol])

private theorem integral_sq_centered_phiTensorBlock_le {d B : ℕ} [NeZero d] {φ : ℝ → ℝ}
    (h1 : WaveletH1 φ B) {M₀ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    (j₀ : ℕ) (k : Fin d → ℤ) :
    ∫ s, (phiTensorBlock d φ j₀ k s - ∫ y, phiTensorBlock d φ j₀ k y ∂C.measure) ^ 2 ∂C.measure ≤
      copulaSupNorm d c * ((B : ℝ) * M₀ ^ 2) ^ d * (2 : ℝ) ^ (-(d * j₀ : ℤ)) := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  have hc_pos : 0 < copulaSupNorm d c :=
    lt_of_lt_of_le zero_lt_one (one_le_copulaSupNorm hc_dens hc_bdd)
  have hψ_meas := phiTensorBlock_measurable h1 j₀ k
  have hψ_int : Integrable (phiTensorBlock d φ j₀ k) C.measure :=
    phiTensorBlock_integrable h1 hM₀ j₀ k
  have hψ_sq_int : Integrable (fun s ↦ (phiTensorBlock d φ j₀ k s) ^ 2) C.measure :=
    Integrable.of_bound (hψ_meas.pow_const 2).aestronglyMeasurable ((M₀ ^ d) ^ 2)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (phiTensorBlock_abs_le hM₀ j₀ k s) 2)
  have hW_le_ψ :
      ∫ s, (phiTensorBlock d φ j₀ k s - ∫ y, phiTensorBlock d φ j₀ k y ∂C.measure) ^ 2
          ∂C.measure ≤
        ∫ s, (phiTensorBlock d φ j₀ k s) ^ 2 ∂C.measure := by
    let m_k : ℝ := ∫ y, phiTensorBlock d φ j₀ k y ∂C.measure
    have hsub (s : Fin d → ℝ) : (phiTensorBlock d φ j₀ k s - m_k) ^ 2 =
        (phiTensorBlock d φ j₀ k s) ^ 2 - (2 * m_k * phiTensorBlock d φ j₀ k s - m_k ^ 2) := by
      ring
    have hlin : Integrable (fun s ↦ 2 * m_k * phiTensorBlock d φ j₀ k s) C.measure :=
      hψ_int.const_mul _
    have h1_int := integral_sub hψ_sq_int (hlin.sub (integrable_const (m_k ^ 2)))
    have h2_int := integral_sub hlin (integrable_const (m_k ^ 2))
    simp only [Pi.sub_apply] at h1_int h2_int
    change ∫ s, (phiTensorBlock d φ j₀ k s - m_k) ^ 2 ∂C.measure ≤ _
    simp_rw [hsub]
    rw [h1_int, h2_int, integral_const_mul]
    simp only [integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul, m_k]
    nlinarith [sq_nonneg (∫ y, phiTensorBlock d φ j₀ k y ∂C.measure)]
  have hψ_sq_vol :
      ∫ s : Fin d → ℝ, (phiTensorBlock d φ j₀ k s) ^ 2 ≤
        (2 : ℝ) ^ (-(d * j₀ : ℤ)) * ((B : ℝ) * M₀ ^ 2) ^ d := by
    have hprod :
        ∫ s : Fin d → ℝ, (phiTensorBlock d φ j₀ k s) ^ 2 =
          ∏ m : Fin d, ∫ t : ℝ, (φ ((2 : ℝ) ^ j₀ * t - (k m : ℝ))) ^ 2 := by
      simp_rw [phiTensorBlock, ← Finset.prod_pow]
      exact MeasureTheory.integral_fin_nat_prod_volume_eq_prod
        (fun m t ↦ (φ ((2 : ℝ) ^ j₀ * t - (k m : ℝ))) ^ 2)
    rw [hprod]
    calc ∏ m : Fin d, ∫ t : ℝ, (φ ((2 : ℝ) ^ j₀ * t - (k m : ℝ))) ^ 2
        ≤ ∏ _m : Fin d, ((2 : ℝ) ^ j₀)⁻¹ * ((B : ℝ) * M₀ ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            fun m _ ↦ integral_phi_shift_sq_le h1 hM₀ j₀ (k m)
      _ = (2 : ℝ) ^ (-(d * j₀ : ℤ)) * ((B : ℝ) * M₀ ^ 2) ^ d := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow, ← pow_mul,
            mul_comm j₀ d, zpow_neg, ← Nat.cast_mul, zpow_natCast]
  have h_int_vol : Integrable (fun s : Fin d → ℝ ↦ (phiTensorBlock d φ j₀ k s) ^ 2) := by
    simp_rw [phiTensorBlock, ← Finset.prod_pow]
    exact Integrable.fintype_prod fun m ↦ integrable_phi_shift_sq h1 hM₀ j₀ (k m)
  calc ∫ s, (phiTensorBlock d φ j₀ k s - ∫ y, phiTensorBlock d φ j₀ k y ∂C.measure) ^ 2 ∂C.measure
      ≤ ∫ s, (phiTensorBlock d φ j₀ k s) ^ 2 ∂C.measure := hW_le_ψ
    _ = ∫ s in unitOpenCube d, (phiTensorBlock d φ j₀ k s) ^ 2 * c s := hc_dens.integral_eq _
    _ ≤ ∫ s in unitOpenCube d, copulaSupNorm d c * (phiTensorBlock d φ j₀ k s) ^ 2 :=
        setIntegral_mono_on (hc_dens.integrable_mul hψ_sq_int)
          (h_int_vol.const_mul _).integrableOn (measurableSet_unitOpenCube d) fun s hs ↦ by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right
              ((abs_of_nonneg (hc_dens.nonneg s)).symm.trans_le (le_copulaSupNorm hc_bdd hs))
              (sq_nonneg _)
    _ ≤ ∫ s : Fin d → ℝ, copulaSupNorm d c * (phiTensorBlock d φ j₀ k s) ^ 2 :=
        setIntegral_le_integral (h_int_vol.const_mul _)
          (Eventually.of_forall fun _ ↦ mul_nonneg hc_pos.le (sq_nonneg _))
    _ = copulaSupNorm d c * ∫ s : Fin d → ℝ, (phiTensorBlock d φ j₀ k s) ^ 2 :=
        integral_const_mul _ _
    _ ≤ copulaSupNorm d c * ((B : ℝ) * M₀ ^ 2) ^ d * (2 : ℝ) ^ (-(d * j₀ : ℤ)) := by
        rw [mul_assoc, mul_comm (((B : ℝ) * M₀ ^ 2) ^ d) _]
        exact mul_le_mul_of_nonneg_left hψ_sq_vol hc_pos.le

private theorem estDn_eq_boxTranslate_sum {d B : ℕ} [NeZero d] {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    {M₀ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀) {C : ProbabilityTheory.MultivariateCopula d}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    (j₀ n : ℕ) (ω : Ω) {u : Fin d → ℝ} (hu : u ∈ unitOpenCube d) :
    estDn μ d φ j₀ n F X ω u =
      ((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j₀)) *
        ∑ k ∈ boxTranslate d B j₀,
          (∑ i : Fin n, (phiTensorBlock d φ j₀ k (fun m ↦ F m (X i ω m)) -
            ∫ y, phiTensorBlock d φ j₀ k y ∂C.measure)) * phiTensorBlock d φ j₀ k u := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  let U : ℕ → Ω → Fin d → ℝ := fun i ω' m ↦ F m (X i ω' m)
  have hU_meas (i : ℕ) : Measurable (U i) :=
    measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp ((measurable_pi_apply m).comp (hX_meas i))
  have hψ_meas (k : Fin d → ℤ) : Measurable (phiTensorBlock d φ j₀ k) :=
    phiTensorBlock_measurable h1 j₀ k
  have hψ_bd (k : Fin d → ℤ) (s : Fin d → ℝ) : |phiTensorBlock d φ j₀ k s| ≤ M₀ ^ d :=
    phiTensorBlock_abs_le hM₀ j₀ k s
  have htilde (ω' : Ω) :
      tildeEstimatorZ d φ j₀ n F (fun i ↦ X i ω') u =
        ((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j₀)) *
          ∑ k ∈ boxTranslate d B j₀, (∑ i : Fin n, phiTensorBlock d φ j₀ k (U i ω')) *
            phiTensorBlock d φ j₀ k u := by
    rw [tildeEstimatorZ_eq_sum_alpha h1.support j₀ n F (fun i ↦ X i ω')
      (unitOpenCube_subset_unitClosedCube d hu)]
    change ∑ k ∈ boxTranslate d B j₀,
      tildeAlpha d φ j₀ n F (fun i ↦ X i ω') k * phiTensorScaled d φ j₀ k u = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tildeAlpha_apply]
    have hphi_eq (y : Fin d → ℝ) : phiTensorScaled d φ j₀ k y =
        (Real.sqrt ((2 : ℝ) ^ j₀)) ^ d * phiTensorBlock d φ j₀ k y := by
      rw [phiTensorScaled_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]; rfl
    simp_rw [hphi_eq, ← Finset.mul_sum]
    have hsq2 : (Real.sqrt ((2 : ℝ) ^ j₀)) ^ d * (Real.sqrt ((2 : ℝ) ^ j₀)) ^ d =
        (2 : ℝ) ^ (d * j₀) := by
      rw [← mul_pow, Real.mul_self_sqrt (by positivity), ← pow_mul, mul_comm j₀ d]
    calc (n : ℝ)⁻¹ * ((Real.sqrt ((2 : ℝ) ^ j₀)) ^ d *
          ∑ i : Fin n, phiTensorBlock d φ j₀ k (U i ω')) *
          ((Real.sqrt ((2 : ℝ) ^ j₀)) ^ d * phiTensorBlock d φ j₀ k u)
        = (n : ℝ)⁻¹ * ((Real.sqrt ((2 : ℝ) ^ j₀)) ^ d * (Real.sqrt ((2 : ℝ) ^ j₀)) ^ d) *
            ((∑ i : Fin n, phiTensorBlock d φ j₀ k (U i ω')) * phiTensorBlock d φ j₀ k u) := by
          ring
      _ = (n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j₀) *
            ((∑ i : Fin n, phiTensorBlock d φ j₀ k (U i ω')) * phiTensorBlock d φ j₀ k u) := by
          rw [hsq2]
  have hterm_int (k : Fin d → ℤ) :
      Integrable (fun ω' ↦ (∑ i : Fin n, phiTensorBlock d φ j₀ k (U i ω')) *
        phiTensorBlock d φ j₀ k u) μ := by
    have hmeas : Measurable (fun ω' ↦ (∑ i : Fin n, phiTensorBlock d φ j₀ k (U i ω')) *
        phiTensorBlock d φ j₀ k u) :=
      (Finset.measurable_sum (Finset.univ : Finset (Fin n))
        fun i _ ↦ (hψ_meas k).comp (hU_meas i)).mul_const _
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((n : ℝ) * M₀ ^ d * M₀ ^ d)
      (Eventually.of_forall fun ω' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hsum_bd : ∑ i : Fin n, |phiTensorBlock d φ j₀ k (U i ω')| ≤ (n : ℝ) * M₀ ^ d := by
      calc ∑ i : Fin n, |phiTensorBlock d φ j₀ k (U i ω')|
          ≤ ∑ _i : Fin n, M₀ ^ d := Finset.sum_le_sum fun i _ ↦ hψ_bd k (U i ω')
        _ = (n : ℝ) * M₀ ^ d := by simp
    exact mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans hsum_bd) (hψ_bd k u) (abs_nonneg _)
      (by positivity)
  have hmean_k (k : Fin d → ℤ) :
      ∫ ω', (∑ i : Fin n, phiTensorBlock d φ j₀ k (U i ω')) * phiTensorBlock d φ j₀ k u ∂μ =
        ((n : ℝ) * ∫ y, phiTensorBlock d φ j₀ k y ∂C.measure) * phiTensorBlock d φ j₀ k u := by
    have hi_int (i : Fin n) : Integrable (fun ω' ↦ phiTensorBlock d φ j₀ k (U i ω')) μ :=
      Integrable.of_bound ((hψ_meas k).comp (hU_meas i)).aestronglyMeasurable (M₀ ^ d)
        (Eventually.of_forall fun ω' ↦ by simpa [Real.norm_eq_abs] using hψ_bd k _)
    have hi_eq (i : Fin n) : ∫ ω', phiTensorBlock d φ j₀ k (U i ω') ∂μ =
        ∫ y, phiTensorBlock d φ j₀ k y ∂C.measure := by
      rw [← hU_law i, integral_map (hU_meas i).aemeasurable (hψ_meas k).aestronglyMeasurable]
    rw [integral_mul_const, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
    simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [estDn_apply]; simp_rw [htilde]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun k _ ↦ hterm_int k]
  simp_rw [hmean_k, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  congr 1
  simp only [U, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private theorem mgf_sum_tail_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → Ω → Fin d → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U μ)
    {P : Measure (Fin d → ℝ)} (hU_law : ∀ i, μ.map (U i) = P)
    {W : (Fin d → ℝ) → ℝ} (hW_meas : Measurable W) (hW_int0 : ∫ s, W s ∂P = 0)
    {M_W v : ℝ} (hM_W : ∀ s, |W s| ≤ M_W) (hv_sq : ∫ s, (W s) ^ 2 ∂P ≤ v)
    (n : ℕ) {lam t_val : ℝ} (hlam0 : 0 ≤ lam) (hlam_bd : lam * M_W ≤ 1) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    μ.real {ω | t_val ≤ sgn * ∑ i : Fin n, W (U i ω)} ≤
      Real.exp (-lam * t_val + (n : ℝ) * lam ^ 2 * v) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ sgn * W (U i ω)
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hM_nn : 0 ≤ M_W := (abs_nonneg _).trans (hM_W 0)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ measurable_const.mul (hW_meas.comp (hU_meas i))
  have hY_bd : ∀ i ω, |Y i ω| ≤ M_W := fun i ω ↦ by
    dsimp [Y]; rw [abs_mul, hsgn_abs, one_mul]; exact hM_W _
  have hY_indep : iIndepFun Y μ :=
    (hU_indep.comp (fun _ s ↦ sgn * W s) fun _ ↦ measurable_const.mul hW_meas).precomp
      Fin.val_injective
  have hY_mgf (i : Fin n) : ProbabilityTheory.mgf (Y i) μ lam ≤ Real.exp (lam ^ 2 * v) := by
    have hY_int : Integrable (Y i) μ :=
      Integrable.of_bound (hY_meas i).aestronglyMeasurable M_W
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hY_bd i ω)
    have hY_sq_int : Integrable (fun ω ↦ (Y i ω) ^ 2) μ :=
      Integrable.of_bound ((hY_meas i).pow_const 2).aestronglyMeasurable (M_W ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd i ω) 2)
    have hY_exp_int : Integrable (fun ω ↦ Real.exp (lam * Y i ω)) μ :=
      Integrable.of_bound
        (continuous_exp.measurable.comp (measurable_const.mul (hY_meas i))).aestronglyMeasurable
        (Real.exp (lam * M_W)) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hY_bd i ω)) hlam0))
    have hY_mean0 : ∫ ω, Y i ω ∂μ = 0 := by
      calc ∫ ω, Y i ω ∂μ = sgn * ∫ ω, W (U i ω) ∂μ := integral_const_mul _ _
        _ = sgn * ∫ s, W s ∂(μ.map (U i)) := by
            rw [← integral_map (hU_meas i).aemeasurable hW_meas.aestronglyMeasurable]
        _ = 0 := by rw [hU_law i, hW_int0, mul_zero]
    have hY_sq_le : ∫ ω, (Y i ω) ^ 2 ∂μ ≤ v := by
      have heq : (fun ω ↦ (Y i ω) ^ 2) = fun ω ↦ (W (U i ω)) ^ 2 := by
        ext ω; dsimp [Y]; rw [mul_pow, hsgn_sq, one_mul]
      rw [heq, ← integral_map (hU_meas i).aemeasurable (hW_meas.pow_const 2).aestronglyMeasurable,
        hU_law i]
      exact hv_sq
    have h_pt (ω : Ω) : Real.exp (lam * Y i ω) ≤ 1 + lam * Y i ω + lam ^ 2 * (Y i ω) ^ 2 := by
      have hx : |lam * Y i ω| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hlam0]
        exact (mul_le_mul_of_nonneg_left (hY_bd i ω) hlam0).trans hlam_bd
      have hbd := Real.exp_bound hx (by norm_num : 0 < 2)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hbd
      have hsub : Real.exp (lam * Y i ω) - (1 + lam * Y i ω) ≤ (lam * Y i ω) ^ 2 := by
        refine (le_abs_self _).trans (hbd.trans ?_); rw [sq_abs]
        have h34 : ((Nat.succ 2 : ℕ) : ℝ) / ((Nat.factorial 2 : ℕ) * (2 : ℝ)) ≤ 1 := by norm_num
        nlinarith [sq_nonneg (lam * Y i ω)]
      nlinarith [show (lam * Y i ω) ^ 2 = lam ^ 2 * (Y i ω) ^ 2 by ring]
    have h_rhs_int : Integrable (fun ω ↦ 1 + lam * Y i ω + lam ^ 2 * (Y i ω) ^ 2) μ :=
      ((integrable_const _).add (hY_int.const_mul _)).add (hY_sq_int.const_mul _)
    have h_rhs_eq : ∫ ω, (1 + lam * Y i ω + lam ^ 2 * (Y i ω) ^ 2) ∂μ =
        1 + lam * (∫ ω, Y i ω ∂μ) + lam ^ 2 * ∫ ω, (Y i ω) ^ 2 ∂μ := by
      have hadd1 := integral_add (integrable_const (1 : ℝ)) (hY_int.const_mul lam)
      have hadd2 := integral_add ((integrable_const (1 : ℝ)).add (hY_int.const_mul lam))
        (hY_sq_int.const_mul (lam ^ 2))
      simp only [Pi.add_apply, integral_const, smul_eq_mul, MeasureTheory.probReal_univ,
        integral_const_mul] at hadd1 hadd2
      rw [hadd2, hadd1]; ring
    calc ProbabilityTheory.mgf (Y i) μ lam = ∫ ω, Real.exp (lam * Y i ω) ∂μ := rfl
      _ ≤ ∫ ω, (1 + lam * Y i ω + lam ^ 2 * (Y i ω) ^ 2) ∂μ :=
          integral_mono hY_exp_int h_rhs_int h_pt
      _ = 1 + lam * (∫ ω, Y i ω ∂μ) + lam ^ 2 * ∫ ω, (Y i ω) ^ 2 ∂μ := h_rhs_eq
      _ ≤ 1 + lam ^ 2 * v := by rw [hY_mean0, mul_zero, add_zero]; gcongr
      _ ≤ Real.exp (lam ^ 2 * v) := by simpa [add_comm] using Real.add_one_le_exp (lam ^ 2 * v)
  let Z : Ω → ℝ := ∑ i : Fin n, Y i
  have hZ_apply (ω : Ω) : Z ω = ∑ i : Fin n, Y i ω := Finset.sum_apply ω Finset.univ Y
  have hZ_meas : Measurable Z := by
    simpa [Z, Finset.sum_fn] using Finset.measurable_sum Finset.univ fun i _ ↦ hY_meas i
  have hZ_eq : (fun ω ↦ sgn * ∑ i : Fin n, W (U i ω)) = Z := by
    ext ω; rw [hZ_apply, Finset.mul_sum]
  have hZ_exp_int : Integrable (fun ω ↦ Real.exp (lam * Z ω)) μ :=
    Integrable.of_bound
      (continuous_exp.measurable.comp (measurable_const.mul hZ_meas)).aestronglyMeasurable
      (Real.exp (lam * (n : ℝ) * M_W)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        have hsum : Z ω ≤ (n : ℝ) * M_W := by
          rw [hZ_apply]
          exact (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hY_bd i ω)).trans_eq (by simp)
        nlinarith [mul_le_mul_of_nonneg_left hsum hlam0])
  have h_prod_le : ∏ i : Fin n, ProbabilityTheory.mgf (Y i) μ lam ≤
      ∏ _i : Fin n, Real.exp (lam ^ 2 * v) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ ProbabilityTheory.mgf_nonneg) fun i _ ↦ hY_mgf i
  calc μ.real {ω | t_val ≤ sgn * ∑ i : Fin n, W (U i ω)}
      = μ.real {ω | t_val ≤ Z ω} := congrArg (fun f : Ω → ℝ ↦ μ.real {ω | t_val ≤ f ω}) hZ_eq
    _ ≤ Real.exp (-lam * t_val) * ProbabilityTheory.mgf Z μ lam :=
        ProbabilityTheory.measure_ge_le_exp_mul_mgf t_val hlam0 hZ_exp_int
    _ = Real.exp (-lam * t_val) * ∏ i : Fin n, ProbabilityTheory.mgf (Y i) μ lam := by
        rw [hY_indep.mgf_sum hY_meas Finset.univ]
    _ ≤ Real.exp (-lam * t_val) * ∏ _i : Fin n, Real.exp (lam ^ 2 * v) :=
        mul_le_mul_of_nonneg_left h_prod_le (Real.exp_pos _).le
    _ = Real.exp (-lam * t_val + (n : ℝ) * lam ^ 2 * v) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nsmul,
          ← Real.exp_add, nsmul_eq_mul]; ring_nf

/-- Almost surely, the normalized supremum of `|estDn|` over `unitOpenCube d` is frequently
bounded above by a deterministic finite constant along `atTop`, supplying the coboundedness
hypothesis needed by `Filter.le_liminf_of_le`. -/
theorem ae_frequently_rateSeq_sup_estDn_div_sqrt_le
    {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B) (h3 : WaveletH3 φ)
    {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c)
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) :
    ∃ C_bd : ℝ, ∀ᵐ ω ∂μ, ∃ᶠ n in atTop,
      sSup ((fun u ↦ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
          unitOpenCube d) ≤ C_bd := by
  obtain ⟨M₀, _, hM₀⟩ := h1.bounded
  let M₀' : ℝ := max M₀ 1
  have hM₀'_pos : 0 < M₀' := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM₀' (x : ℝ) : |φ x| ≤ M₀' := (hM₀ x).trans (le_max_left M₀ 1)
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨D₁, _, hD₁_pos, _, hK_bd⟩ := kernelSqIntegral_bounds (d := d) h2 h3
  have hc_one : 1 ≤ copulaSupNorm d c := one_le_copulaSupNorm hc_dens hc_bdd
  have hc_pos : 0 < copulaSupNorm d c := lt_of_lt_of_le zero_lt_one hc_one
  have hj_lim : Tendsto j atTop atTop := (ResolutionH4_iff d j).mp hj |>.2.1
  have hr1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((j n : ℝ) * (2 : ℝ) ^ ((d + 1) * j n)))
      atTop atTop := (ResolutionH4_iff d j).mp hj |>.2.2.1
  let U : ℕ → Ω → Fin d → ℝ := fun i ω m ↦ F m (X i ω m)
  have hU_meas (i : ℕ) : Measurable (U i) :=
    measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp ((measurable_pi_apply m).comp (hX_meas i))
  have hU_indep : iIndepFun U μ :=
    hX_indep.comp (fun _ x m ↦ F m (x m)) fun _ ↦
      measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp (measurable_pi_apply m)
  let W (j₀ : ℕ) (k : Fin d → ℤ) (s : Fin d → ℝ) : ℝ :=
    phiTensorBlock d φ j₀ k s - ∫ y, phiTensorBlock d φ j₀ k y ∂C.measure
  have hW_meas (j₀ : ℕ) (k : Fin d → ℤ) : Measurable (W j₀ k) :=
    (phiTensorBlock_measurable h1 j₀ k).sub measurable_const
  let M_ψ : ℝ := M₀' ^ d
  have hM_ψ_pos : 0 < M_ψ := pow_pos hM₀'_pos d
  have hW_bd (j₀ : ℕ) (k : Fin d → ℤ) (s : Fin d → ℝ) : |W j₀ k s| ≤ 2 * M_ψ := by
    have hψ_int := phiTensorBlock_integrable h1 hM₀' (P := C.measure) j₀ k
    have hint_bd : |∫ y, phiTensorBlock d φ j₀ k y ∂C.measure| ≤ M_ψ :=
      abs_integral_le_integral_abs.trans ((integral_mono hψ_int.abs (integrable_const _) fun y ↦
        phiTensorBlock_abs_le hM₀' j₀ k y).trans_eq (by dsimp only [M_ψ]; simp))
    calc |W j₀ k s| ≤ |phiTensorBlock d φ j₀ k s| + |∫ y, phiTensorBlock d φ j₀ k y ∂C.measure| :=
          abs_sub _ _
      _ ≤ M_ψ + M_ψ := add_le_add (phiTensorBlock_abs_le hM₀' j₀ k s) hint_bd
      _ = 2 * M_ψ := by ring
  have hW_int0 (j₀ : ℕ) (k : Fin d → ℤ) : ∫ s, W j₀ k s ∂C.measure = 0 := by
    have hψ_int := phiTensorBlock_integrable h1 hM₀' (P := C.measure) j₀ k
    dsimp [W]; rw [integral_sub hψ_int (integrable_const _)]; simp
  let v₀ : ℝ := copulaSupNorm d c * ((B : ℝ) * M₀' ^ 2) ^ d
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr h1.pos_B
  have hv₀_pos : 0 < v₀ := mul_pos hc_pos (pow_pos (mul_pos hB_pos (sq_pos_of_pos hM₀'_pos)) d)
  let θ₀ : ℝ := ((B : ℝ) + 2) * M₀'
  let C₁ : ℝ := Real.sqrt (4 * v₀ * ((d : ℝ) + 1) * Real.log 2) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₁_sq : 4 * v₀ * ((d : ℝ) + 1) * Real.log 2 ≤ C₁ ^ 2 := by
    have h0 : 0 ≤ 4 * v₀ * ((d : ℝ) + 1) * Real.log 2 := by positivity
    calc 4 * v₀ * ((d : ℝ) + 1) * Real.log 2
        = (Real.sqrt (4 * v₀ * ((d : ℝ) + 1) * Real.log 2)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ C₁ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  let t (n : ℕ) : ℝ := C₁ * Real.sqrt ((n : ℝ) * (2 : ℝ) ^ (-(d * j n : ℤ)) * (j n : ℝ))
  let v (n : ℕ) : ℝ := v₀ * (2 : ℝ) ^ (-(d * j n : ℤ))
  let lam (n : ℕ) : ℝ := t n / (2 * (n : ℝ) * v n)
  let C_bd : ℝ := θ₀ ^ d * C₁ / (Real.sqrt (2 * (d : ℝ) * Real.log 2) * Real.sqrt D₁)
  refine ⟨C_bd, ?_⟩
  have h_small_lam : ∀ᶠ n in atTop, 1 ≤ n ∧ 1 ≤ j n ∧ lam n * (2 * M_ψ) ≤ 1 := by
    have hratio_lim :
        Tendsto (fun n : ℕ ↦ (j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp hr1) (Eventually.of_forall fun n ↦ by positivity) ?_
      filter_upwards [Filter.eventually_ge_atTop 1,
        hj_lim.eventually (Filter.eventually_ge_atTop 1)] with n hn hjn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hj_pos : (0 : ℝ) < j n := Nat.cast_pos.mpr hjn
      have hpow : (2 : ℝ) ^ (d * j n) ≤ (2 : ℝ) ^ ((d + 1) * j n) :=
        pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right (j n) (Nat.le_succ d))
      rw [Function.comp_apply, inv_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hj_pos.le) hn_pos.le
    have hsqrt_lim :
        Tendsto (fun n : ℕ ↦ Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)))
          atTop (𝓝 0) := by
      rw [← Real.sqrt_zero]
      exact continuous_sqrt.continuousAt.tendsto.comp hratio_lim
    have hlam_lim : Tendsto (fun n : ℕ ↦
        (C₁ * M_ψ / v₀) * Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C₁ * M_ψ / v₀)).mul hsqrt_lim
    filter_upwards [Filter.eventually_ge_atTop 1,
      hj_lim.eventually (Filter.eventually_ge_atTop 1),
      hlam_lim.eventually (ge_mem_nhds zero_lt_one)] with n hn hjn hle1
    refine ⟨hn, hjn, ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h2_eq : (2 : ℝ) ^ (-(d * j n : ℤ)) = ((2 : ℝ) ^ (d * j n))⁻¹ := by
      rw [zpow_neg, ← Nat.cast_mul, zpow_natCast]
    have hlam_eq : lam n * (2 * M_ψ) =
        (C₁ * M_ψ / v₀) * Real.sqrt ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) := by
      dsimp [lam, t, v]; rw [h2_eq]
      have h_in : (n : ℝ) * ((2 : ℝ) ^ (d * j n))⁻¹ * (j n : ℝ) =
          ((n : ℝ) * ((2 : ℝ) ^ (d * j n))⁻¹) ^ 2 *
            ((j n : ℝ) * (2 : ℝ) ^ (d * j n) / (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [h_in, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      field_simp [hn_pos.ne', hv₀_pos.ne']
    exact hlam_eq.symm ▸ hle1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_small_lam
  let Bad (n : ℕ) : Set Ω :=
    {ω | ∃ k ∈ boxTranslate d B (j n), t n < |∑ i : Fin n, W (j n) k (U i ω)|}
  have hBad_bd (n : ℕ) (hn : N₀ ≤ n) :
      μ.real (Bad n) ≤ 2 * ((B : ℝ) + 2) ^ d * ((2 : ℝ) ^ (j n))⁻¹ := by
    obtain ⟨hn1, hjn1, hlam_bd⟩ := hN₀ n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hj_pos : (0 : ℝ) < j n := Nat.cast_pos.mpr hjn1
    have hv_pos : 0 < v n := by dsimp [v]; positivity
    have hlam0 : 0 ≤ lam n := by dsimp [lam, t]; positivity
    have h_exp_k (k : Fin d → ℤ) :
        μ.real {ω | t n ≤ |∑ i : Fin n, W (j n) k (U i ω)|} ≤
          2 * ((2 : ℝ) ^ ((d + 1) * j n))⁻¹ := by
      have hsub : {ω | t n ≤ |∑ i : Fin n, W (j n) k (U i ω)|} ⊆
          {ω | t n ≤ (1 : ℝ) * ∑ i : Fin n, W (j n) k (U i ω)} ∪
          {ω | t n ≤ (-1 : ℝ) * ∑ i : Fin n, W (j n) k (U i ω)} := fun ω hω ↦ by
        rcases le_or_gt 0 (∑ i : Fin n, W (j n) k (U i ω)) with hs | hs
        · left; simpa [abs_of_nonneg hs] using hω
        · right; simpa [abs_of_neg hs] using hω
      have hv_sq_k := integral_sq_centered_phiTensorBlock_le h1 hM₀' hc_dens hc_bdd (j n) k
      have hpos_bd := mgf_sum_tail_bound hU_meas hU_indep hU_law (hW_meas (j n) k)
        (hW_int0 (j n) k) (hW_bd (j n) k) hv_sq_k n (t_val := t n) hlam0 hlam_bd 1
        (Or.inl rfl)
      have hneg_bd := mgf_sum_tail_bound hU_meas hU_indep hU_law (hW_meas (j n) k)
        (hW_int0 (j n) k) (hW_bd (j n) k) hv_sq_k n (t_val := t n) hlam0 hlam_bd (-1)
        (Or.inr rfl)
      have hexp_le : Real.exp (-lam n * t n + (n : ℝ) * (lam n) ^ 2 * v n) ≤
          ((2 : ℝ) ^ ((d + 1) * j n))⁻¹ := by
        have h_arg : -lam n * t n + (n : ℝ) * (lam n) ^ 2 * v n =
            -((t n) ^ 2 / (4 * (n : ℝ) * v n)) := by
          dsimp [lam]; field_simp [hn_pos.ne', hv_pos.ne']; ring
        have ht_sq : (t n) ^ 2 = C₁ ^ 2 * ((n : ℝ) * (2 : ℝ) ^ (-(d * j n : ℤ)) * (j n : ℝ)) := by
          dsimp [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h_ge : ((d : ℝ) + 1) * Real.log 2 * (j n : ℝ) ≤ (t n) ^ 2 / (4 * (n : ℝ) * v n) := by
          rw [ht_sq]; dsimp [v]
          have h2_ne : (2 : ℝ) ^ (-(d * j n : ℤ)) ≠ 0 := by positivity
          have h_simp :
              C₁ ^ 2 * ((n : ℝ) * (2 : ℝ) ^ (-(d * j n : ℤ)) * (j n : ℝ)) /
                  (4 * (n : ℝ) * (v₀ * (2 : ℝ) ^ (-(d * j n : ℤ)))) =
                (C₁ ^ 2 / (4 * v₀)) * (j n : ℝ) := by
            field_simp [hn_pos.ne', hv₀_pos.ne', h2_ne]
          rw [h_simp]
          exact mul_le_mul_of_nonneg_right
            ((le_div_iff₀ (by positivity)).mpr (by linarith)) hj_pos.le
        have hexp_eq : Real.exp (-(((d : ℝ) + 1) * Real.log 2 * (j n : ℝ))) =
            ((2 : ℝ) ^ ((d + 1) * j n))⁻¹ := by
          calc Real.exp (-(((d : ℝ) + 1) * Real.log 2 * (j n : ℝ)))
              = Real.exp (-(Real.log 2 * (((d + 1) * j n : ℕ) : ℝ))) := by
                congr 1; push_cast; ring
            _ = (Real.exp (Real.log 2 * (((d + 1) * j n : ℕ) : ℝ)))⁻¹ := Real.exp_neg _
            _ = ((2 : ℝ) ^ ((d + 1) * j n))⁻¹ := by
                rw [← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast]
        rw [h_arg, ← hexp_eq]; exact Real.exp_le_exp.mpr (neg_le_neg h_ge)
      calc μ.real {ω | t n ≤ |∑ i : Fin n, W (j n) k (U i ω)|}
          ≤ μ.real ({ω | t n ≤ (1 : ℝ) * ∑ i : Fin n, W (j n) k (U i ω)} ∪
              {ω | t n ≤ (-1 : ℝ) * ∑ i : Fin n, W (j n) k (U i ω)}) :=
            measureReal_mono hsub (measure_ne_top μ _)
        _ ≤ μ.real {ω | t n ≤ (1 : ℝ) * ∑ i : Fin n, W (j n) k (U i ω)} +
              μ.real {ω | t n ≤ (-1 : ℝ) * ∑ i : Fin n, W (j n) k (U i ω)} :=
            measureReal_union_le _ _
        _ ≤ 2 * ((2 : ℝ) ^ ((d + 1) * j n))⁻¹ := by linarith
    have hBad_sub : Bad n ⊆ ⋃ k ∈ boxTranslate d B (j n),
        {ω | t n ≤ |∑ i : Fin n, W (j n) k (U i ω)|} :=
      fun ω ⟨k, hk, hgt⟩ ↦ Set.mem_biUnion hk hgt.le
    calc μ.real (Bad n)
        ≤ μ.real (⋃ k ∈ boxTranslate d B (j n), {ω | t n ≤ |∑ i : Fin n, W (j n) k (U i ω)|}) :=
          measureReal_mono hBad_sub (measure_ne_top μ _)
      _ ≤ ∑ k ∈ boxTranslate d B (j n), μ.real {ω | t n ≤ |∑ i : Fin n, W (j n) k (U i ω)|} :=
          MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ boxTranslate d B (j n), 2 * ((2 : ℝ) ^ ((d + 1) * j n))⁻¹ :=
          Finset.sum_le_sum fun k _ ↦ h_exp_k k
      _ = ((boxTranslate d B (j n)).card : ℝ) * (2 * ((2 : ℝ) ^ ((d + 1) * j n))⁻¹) := by simp
      _ ≤ (((B : ℝ) + 2) ^ d * (2 : ℝ) ^ (d * j n)) * (2 * ((2 : ℝ) ^ ((d + 1) * j n))⁻¹) :=
          mul_le_mul_of_nonneg_right (card_boxTranslate_le d B (j n)) (by positivity)
      _ = 2 * ((B : ℝ) + 2) ^ d * ((2 : ℝ) ^ (j n))⁻¹ := by
          rw [show (d + 1) * j n = d * j n + j n by ring, pow_add, mul_inv]; field_simp
  have hex_subseq (m : ℕ) : ∃ n : ℕ, max N₀ m ≤ n ∧ m ≤ j n :=
    ((eventually_ge_atTop (max N₀ m)).and (hj_lim.eventually (eventually_ge_atTop m))).exists
  let subseq (m : ℕ) : ℕ := Classical.choose (hex_subseq m)
  have hsubseq_ge (m : ℕ) : max N₀ m ≤ subseq m := (Classical.choose_spec (hex_subseq m)).1
  have hsubseq_j (m : ℕ) : m ≤ j (subseq m) := (Classical.choose_spec (hex_subseq m)).2
  have hsum_bad : Summable (fun m : ℕ ↦ μ.real (Bad (subseq m))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
      (summable_geometric_two.mul_left (2 * ((B : ℝ) + 2) ^ d))
    refine (hBad_bd (subseq m) ((le_max_left N₀ m).trans (hsubseq_ge m))).trans ?_
    have hpow_le : ((2 : ℝ) ^ j (subseq m))⁻¹ ≤ (1 / 2 : ℝ) ^ m := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (hsubseq_j m))
    gcongr
  have hbc : ∀ᵐ ω ∂μ, ω ∉ limsup (fun m ↦ Bad (subseq m)) atTop := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      measure_limsup_eq_zero_of_summable_measureReal hsum_bad
  filter_upwards [hbc] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    not_forall, not_exists, not_and, exists_prop] at hω
  obtain ⟨M₀_idx, hM₀_idx⟩ := hω
  rw [Filter.frequently_atTop]
  intro N
  let m : ℕ := max M₀_idx N
  refine ⟨subseq m, (le_max_right M₀_idx N).trans ((le_max_right N₀ m).trans (hsubseq_ge m)), ?_⟩
  have hnot_bad : ω ∉ Bad (subseq m) := hM₀_idx m (le_max_left M₀_idx N)
  obtain ⟨hn1, hjn1, _⟩ := hN₀ (subseq m) ((le_max_left N₀ m).trans (hsubseq_ge m))
  have hn_pos : (0 : ℝ) < subseq m := Nat.cast_pos.mpr hn1
  have hj_pos : (0 : ℝ) < j (subseq m) := Nat.cast_pos.mpr hjn1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_all_k : ∀ k ∈ boxTranslate d B (j (subseq m)),
      |∑ i : Fin (subseq m), W (j (subseq m)) k (U i ω)| ≤ t (subseq m) := fun k hk ↦ by
    by_contra hgt; exact hnot_bad ⟨k, hk, lt_of_not_ge hgt⟩
  refine csSup_le ⟨_, ⟨fun _ ↦ (1 / 2 : ℝ), mem_unitOpenCube.mpr fun _ ↦ by norm_num, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hest_le : |estDn μ d φ (j (subseq m)) (subseq m) F X ω u| ≤
      ((subseq m : ℝ)⁻¹ * (2 : ℝ) ^ (d * j (subseq m))) * (θ₀ ^ d * t (subseq m)) := by
    rw [estDn_eq_boxTranslate_sum h1 hM₀' hX_meas hF_meas hU_law (j (subseq m)) (subseq m) ω hu,
      abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∑ k ∈ boxTranslate d B (j (subseq m)),
            (∑ i : Fin (subseq m), W (j (subseq m)) k (U i ω)) *
              phiTensorBlock d φ (j (subseq m)) k u|
        ≤ ∑ k ∈ boxTranslate d B (j (subseq m)),
            |(∑ i : Fin (subseq m), W (j (subseq m)) k (U i ω)) *
              phiTensorBlock d φ (j (subseq m)) k u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ boxTranslate d B (j (subseq m)),
            t (subseq m) * |phiTensorBlock d φ (j (subseq m)) k u| :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h_all_k k hk) (abs_nonneg _)
      _ = t (subseq m) * ∑ k ∈ boxTranslate d B (j (subseq m)),
            |phiTensorBlock d φ (j (subseq m)) k u| := (Finset.mul_sum _ _ _).symm
      _ ≤ t (subseq m) * θ₀ ^ d :=
          mul_le_mul_of_nonneg_left (sum_abs_phiTensorBlock_le h1 hM₀' _ u)
            (by dsimp [t]; positivity)
      _ = θ₀ ^ d * t (subseq m) := mul_comm _ _
  have hrate_cancel : rateSeq d j (subseq m) *
      (((subseq m : ℝ)⁻¹ * (2 : ℝ) ^ (d * j (subseq m))) * t (subseq m)) =
      C₁ / Real.sqrt (2 * (d : ℝ) * Real.log 2) := by
    rw [rateSeq_apply]; dsimp [t]
    have h_scale : (subseq m : ℝ)⁻¹ * (2 : ℝ) ^ (d * j (subseq m)) =
        Real.sqrt (((subseq m : ℝ)⁻¹ * (2 : ℝ) ^ (d * j (subseq m))) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    have h2_eq : (2 : ℝ) ^ (-(d * j (subseq m) : ℤ)) = ((2 : ℝ) ^ (d * j (subseq m)))⁻¹ := by
      rw [zpow_neg, ← Nat.cast_mul, zpow_natCast]
    have h_assoc : ∀ x y z : ℝ, x * (y * (C₁ * z)) = C₁ * (x * (y * z)) := fun _ _ _ ↦ by ring
    rw [h_assoc, h_scale, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      h2_eq, div_eq_mul_inv C₁, ← Real.sqrt_inv]
    congr 2
    field_simp [hn_pos.ne', hj_pos.ne', hd_pos.ne', hlog2_pos.ne']
  have hsqrt_le : Real.sqrt D₁ ≤ Real.sqrt (kernelSqIntegral d φ (j (subseq m)) u) :=
    Real.sqrt_le_sqrt (hK_bd (j (subseq m)) u).1
  have hr_nn : 0 ≤ rateSeq d j (subseq m) := by rw [rateSeq_apply]; exact Real.sqrt_nonneg _
  calc rateSeq d j (subseq m) * (|estDn μ d φ (j (subseq m)) (subseq m) F X ω u| /
        Real.sqrt (kernelSqIntegral d φ (j (subseq m)) u))
      ≤ rateSeq d j (subseq m) *
          ((((subseq m : ℝ)⁻¹ * (2 : ℝ) ^ (d * j (subseq m))) * (θ₀ ^ d * t (subseq m))) /
            Real.sqrt D₁) := by gcongr
    _ = θ₀ ^ d * (rateSeq d j (subseq m) *
          (((subseq m : ℝ)⁻¹ * (2 : ℝ) ^ (d * j (subseq m))) * t (subseq m))) / Real.sqrt D₁ := by
        ring
    _ = C_bd := by rw [hrate_cancel]; dsimp [C_bd]; ring

end Papers.arxiv_2303_05627
