module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vakhtang Tsagareishvili, Giorgi Tutberidze,
   Giorgi Cagareishvili, "Unconditional convergence of general Fourier series",
   arXiv:2310.02194v2, https://arxiv.org/abs/2310.02194v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02194.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Dyadic Haar Span Approximation and Hilbert-Kernel Matrix Bounds

This module develops auxiliary finite-dimensional Haar approximations in `L²([0, 1])` and the
Schur/Toeplitz quadratic-form bound for the discrete Hilbert kernel `((j - i + 1/2)⁻¹)` used in
the proof of Banach's divergence theorem (`BanachSingleBlock.lean` and `BanachDivergence.lean`),
as well as shared dyadic-step-function utilities used in `OptimalityCounterexample.lean`.

## Main declarations

* `Papers.«arxiv-2310.02194».haarRaw`, `Papers.«arxiv-2310.02194».haarLp`,
  `Papers.«arxiv-2310.02194».orthonormal_haarLp`: raw and `L²([0, 1])` orthonormal Haar system.
* `Papers.«arxiv-2310.02194».haarSpan`, `Papers.«arxiv-2310.02194».exists_haar_span_approx`:
  finite dyadic Haar subspaces and approximation of orthogonal complements.
* `Papers.«arxiv-2310.02194».hilbert_mat_op_bound`: `ℓ²` operator-norm bound `≤ 1/√2` for the
  `1/16`-scaled discrete Hilbert matrix `((j - i + 1/2)⁻¹)`.
* `Papers.«arxiv-2310.02194».dyadicUnion`, `Papers.«arxiv-2310.02194».unitMeasure_dyadicUnion`:
  dyadic bad-cell unions and their Lebesgue measure.
-/

public section

namespace Papers.arxiv_2310_02194

open MeasureTheory Set Filter
open scoped NNReal ENNReal

/-- Inclusion of `[a, b]` into `[0, 1]` expressed with `Set.uIcc`. -/
lemma uIcc_subset_unit {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    Set.uIcc a b ⊆ Set.uIcc 0 1 := by
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
  exact Set.Icc_subset_Icc ha0 hb1

/-- Integral over `unitMeasure` expressed as the interval integral over `[0, 1]`. -/
lemma integral_unitMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂unitMeasure = ∫ x in (0 : ℝ)..1, f x := by
  rw [unitMeasure_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Almost every point under `unitMeasure` belongs to `(0, 1]`. -/
lemma ae_mem_Ioc_unitMeasure : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [unitMeasure_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioc

/-- Almost every point under `unitMeasure` belongs to `(0, 1)`. -/
lemma ae_mem_Ioo_unitMeasure : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unitMeasure_eq_Ioc, ae_iff, Measure.restrict_apply' measurableSet_Ioc]
  have hdiff : {x : ℝ | x ∉ Set.Ioo 0 1} ∩ Set.Ioc 0 1 = {1} := by
    ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioc, mem_singleton_iff]
    exact ⟨fun ⟨hnot, hx0, hx1⟩ ↦ by by_contra hne; exact hnot ⟨hx0, lt_of_le_of_ne hx1 hne⟩,
      by rintro rfl; exact ⟨fun h ↦ lt_irrefl 1 h.2, zero_lt_one, le_rfl⟩⟩
  rw [hdiff, Real.volume_singleton]

/-- Interval integral of a function vanishing on `(u, v]`. -/
lemma integral_eq_zero_of_Ioc {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioc u v, f x = 0) : ∫ x in u..v, f x = 0 := by
  rw [intervalIntegral.integral_of_le huv]
  simpa using MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hf

/-- Inner products of an orthonormal family `v` in `L2Unit` equal Kronecker deltas. -/
lemma orthonormal_inner_eq_ite {ι : Type*} [DecidableEq ι] {v : ι → L2Unit}
    (hv : Orthonormal ℝ v) (i j : ι) :
    inner ℝ (v i) (v j) = if i = j then 1 else 0 := by
  rcases eq_or_ne i j with rfl | hne
  · simp [hv.1]
  · simp [hne, hv.2 hne]

private lemma nat_log_two_pow_add {p r : ℕ} (hr : r < 2 ^ p) : Nat.log 2 (2 ^ p + r) = p := by
  have hk0 : 2 ^ p + r ≠ 0 := by positivity
  refine le_antisymm ?_ (Nat.le_log_of_pow_le (by norm_num) (Nat.le_add_right _ _))
  by_contra hgt; push Not at hgt
  have h1 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : p + 1 ≤ Nat.log 2 (2 ^ p + r))
  have h2 := Nat.pow_log_le_self 2 hk0
  rw [pow_succ'] at h1; omega

/-- Left endpoint `r / 2^p` of the `r`-th dyadic subinterval at scale `p`. -/
noncomputable def dyadicLeft (p r : ℕ) : ℝ := (r : ℝ) / ((2 ^ p : ℕ) : ℝ)

/-- Right endpoint `(r + 1) / 2^p` of the `r`-th dyadic subinterval at scale `p`. -/
noncomputable def dyadicRight (p r : ℕ) : ℝ := ((r + 1 : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ)

/-- Definitional unfolding lemma for `dyadicLeft`. -/
theorem dyadicLeft_def (p r : ℕ) : dyadicLeft p r = (r : ℝ) / ((2 ^ p : ℕ) : ℝ) := by
  unfold dyadicLeft; rfl

/-- Definitional unfolding lemma for `dyadicRight`. -/
theorem dyadicRight_def (p r : ℕ) : dyadicRight p r = ((r + 1 : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ) := by
  unfold dyadicRight; rfl

/-- Comparison of dyadic endpoints under dyadic refinement. -/
lemma dyadic_le_of_mul {a b c d m : ℕ} (hm : 2 ^ d = 2 ^ b * m) (hac : a * m ≤ c) :
    dyadicLeft b a ≤ dyadicLeft d c := by
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    subst this; simp at hm
  dsimp [dyadicLeft]; rw [div_le_div_iff₀ (by positivity) (by positivity), hm]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hcast : (a : ℝ) * (m : ℝ) ≤ (c : ℝ) := by exact_mod_cast hac
  push_cast
  calc (a : ℝ) * ((2 ^ b : ℝ) * (m : ℝ)) = ((a : ℝ) * (m : ℝ)) * (2 ^ b : ℝ) := by ring
    _ ≤ (c : ℝ) * (2 ^ b : ℝ) := mul_le_mul_of_nonneg_right hcast h2.le

/-- Reverse comparison of dyadic endpoints under dyadic refinement. -/
lemma dyadic_ge_of_mul {a b c d m : ℕ} (hm : 2 ^ d = 2 ^ b * m) (hca : c ≤ a * m) :
    dyadicLeft d c ≤ dyadicLeft b a := by
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    subst this; simp at hm
  dsimp [dyadicLeft]; rw [div_le_div_iff₀ (by positivity) (by positivity), hm]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hcast : (c : ℝ) ≤ (a : ℝ) * (m : ℝ) := by exact_mod_cast hca
  push_cast
  calc (c : ℝ) * (2 ^ b : ℝ) ≤ ((a : ℝ) * (m : ℝ)) * (2 ^ b : ℝ) :=
        mul_le_mul_of_nonneg_right hcast h2.le
    _ = (a : ℝ) * ((2 ^ b : ℝ) * (m : ℝ)) := by ring

/-- Step function equal to `c` on `[a, b)` and `0` elsewhere. -/
noncomputable def stepIntervalFun (a b c : ℝ) (x : ℝ) : ℝ :=
  if a ≤ x ∧ x < b then c else 0

/-- Definitional unfolding lemma for `stepIntervalFun`. -/
theorem stepIntervalFun_def (a b c x : ℝ) :
    stepIntervalFun a b c x = if a ≤ x ∧ x < b then c else 0 := by
  unfold stepIntervalFun; rfl

/-- Indicator representation of `stepIntervalFun`. -/
lemma stepIntervalFun_eq_indicator (a b c : ℝ) :
    stepIntervalFun a b c = (Set.Ico a b).indicator (fun _ ↦ c) := by
  ext x; simp [stepIntervalFun, Set.indicator_apply]

/-- Measurability of `stepIntervalFun`. -/
lemma measurable_stepIntervalFun (a b c : ℝ) : Measurable (stepIntervalFun a b c) :=
  measurable_const.ite measurableSet_Ico measurable_const

/-- Square-integrability of `stepIntervalFun` under `unitMeasure`. -/
lemma memLp_stepIntervalFun (a b c : ℝ) : MemLp (stepIntervalFun a b c) 2 unitMeasure := by
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  refine MemLp.of_bound (measurable_stepIntervalFun a b c).aestronglyMeasurable |c|
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp [stepIntervalFun]; split_ifs <;> simp

/-- Interval integrability on `[0, 1]` of any `L²(unitMeasure)` function. -/
lemma intervalIntegrable_of_memLp_unit {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure) :
    IntervalIntegrable f MeasureTheory.volume 0 1 := by
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn, ← unitMeasure_eq_Ioc]
  exact hf.integrable one_le_two

/-- Integral of `stepIntervalFun a b c` over `[u, v]` containing `[a, b]`. -/
lemma integral_stepIntervalFun_Ioc {a b c u v : ℝ} (hu : u ≤ a) (hab : a ≤ b) (hv : b ≤ v) :
    ∫ x in u..v, stepIntervalFun a b c x = c * (b - a) := by
  rw [stepIntervalFun_eq_indicator, intervalIntegral.integral_of_le (hu.trans (hab.trans hv)),
    MeasureTheory.integral_indicator_const c measurableSet_Ico,
    Measure.real, Measure.restrict_apply measurableSet_Ico]
  have hsub1 : Set.Ioo a b ⊆ Set.Ico a b ∩ Set.Ioc u v :=
    fun x ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, hu.trans_lt h1, h2.le.trans hv⟩
  have hsub2 : Set.Ico a b ∩ Set.Ioc u v ⊆ Set.Icc a b :=
    fun x ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2.le⟩
  have hvol : MeasureTheory.volume (Set.Ico a b ∩ Set.Ioc u v) = ENNReal.ofReal (b - a) :=
    le_antisymm ((measure_mono hsub2).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))
  rw [hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]

/-- Integral of `stepIntervalFun a b c` over `[u, v]` lying to the left of `a`. -/
lemma integral_stepIntervalFun_zero_of_le {a b c u v : ℝ} (huv : u ≤ v) (hva : v ≤ a) :
    ∫ x in u..v, stepIntervalFun a b c x = 0 := by
  rw [intervalIntegral.integral_of_le huv,
    MeasureTheory.setIntegral_congr_ae measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) ?_,
    MeasureTheory.integral_zero]
  have hne : ∀ᵐ x ∂MeasureTheory.volume, x ∈ ({a} : Set ℝ)ᶜ :=
    compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton a)
  filter_upwards [hne] with x hxa hx
  simp [stepIntervalFun, not_le.mpr (lt_of_le_of_ne (hx.2.trans hva) hxa)]

private lemma setIntegral_Ioc_eq_Ioo {a b : ℝ} (f : ℝ → ℝ) :
    ∫ x in Set.Ioc a b, f x = ∫ x in Set.Ioo a b, f x := by
  have hae : Set.Ioc a b =ᵐ[MeasureTheory.volume] Set.Ioo a b := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (t := {b}) (fun x ⟨⟨_, h2⟩, h3⟩ ↦ ?_) Real.volume_singleton, ?_⟩
    · simp only [Set.mem_Ioo, not_and_or, not_lt] at h3
      rcases h3 with h3a | h3b
      · exact absurd h3a (not_le.mpr ‹_›)
      · simp [le_antisymm h2 h3b]
    · rw [Set.sdiff_eq_empty.mpr Set.Ioo_subset_Ioc_self, measure_empty]
  exact MeasureTheory.setIntegral_congr_set hae

/-- Integral of `stepIntervalFun a b c * h` over `[0, 1]` for continuous `h`. -/
lemma integral_stepIntervalFun_mul_continuous {a b c : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ x in (0 : ℝ)..1, stepIntervalFun a b c x * h x = c * ∫ x in a..b, h x := by
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.continuousOn
  have hmem : MemLp (fun x ↦ stepIntervalFun a b c x * h x) 2 unitMeasure := by
    refine MemLp.of_bound ((measurable_stepIntervalFun a b c).aestronglyMeasurable.mul
      hh.aestronglyMeasurable) (|c| * max M 0) ?_
    filter_upwards [ae_mem_Ioc_unitMeasure] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hhx : |h x| ≤ max M 0 :=
      (Real.norm_eq_abs (h x) ▸ hM x ⟨hx.1.le, hx.2⟩).trans (le_max_left _ _)
    dsimp [stepIntervalFun]; split_ifs
    · exact mul_le_mul_of_nonneg_left hhx (abs_nonneg _)
    · rw [abs_zero, zero_mul]; positivity
  have hint := intervalIntegrable_of_memLp_unit hmem
  have h0a := uIcc_subset_unit le_rfl ha0 (hab.trans hb1)
  have hab_sub := uIcc_subset_unit ha0 hab hb1
  have hb1_sub := uIcc_subset_unit (ha0.trans hab) hb1 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set h0a)
      ((hint.mono_set hab_sub).trans (hint.mono_set hb1_sub)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hab_sub)
      (hint.mono_set hb1_sub)]
  have iz1 : ∫ x in (0 : ℝ)..a, stepIntervalFun a b c x * h x = 0 := by
    rw [intervalIntegral.integral_of_le ha0, setIntegral_Ioc_eq_Ioo,
      MeasureTheory.setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) measurableSet_Ioo
        fun x hx ↦ by simp [stepIntervalFun, not_le.mpr hx.2],
      MeasureTheory.integral_zero]
  have iz2 : ∫ x in b..1, stepIntervalFun a b c x * h x = 0 :=
    integral_eq_zero_of_Ioc hb1 fun x hx ↦ by simp [stepIntervalFun, not_lt.mpr hx.1.le]
  have imid : ∫ x in a..b, stepIntervalFun a b c x * h x = c * ∫ x in a..b, h x := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab, setIntegral_Ioc_eq_Ioo, setIntegral_Ioc_eq_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      fun x hx ↦ by simp [stepIntervalFun, hx.1.le, hx.2]
  rw [iz1, imid, iz2, zero_add, add_zero]

/-- Raw pointwise Haar system function on `[0, 1]`. -/
noncomputable def haarRaw (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1
  else
    let p := Nat.log 2 k; let r := k - 2 ^ p
    let amp := (2 : ℝ) ^ ((p : ℝ) / 2)
    stepIntervalFun (dyadicLeft p r) (dyadicLeft (p + 1) (2 * r + 1)) amp x +
      stepIntervalFun (dyadicLeft (p + 1) (2 * r + 1)) (dyadicRight p r) (-amp) x

/-- Definitional unfolding lemma for `haarRaw`. -/
theorem haarRaw_def (k : ℕ) (x : ℝ) :
    haarRaw k x =
      if k = 0 then 1
      else
        let p := Nat.log 2 k; let r := k - 2 ^ p
        let amp := (2 : ℝ) ^ ((p : ℝ) / 2)
        stepIntervalFun (dyadicLeft p r) (dyadicLeft (p + 1) (2 * r + 1)) amp x +
          stepIntervalFun (dyadicLeft (p + 1) (2 * r + 1)) (dyadicRight p r) (-amp) x := by
  unfold haarRaw; rfl

private lemma haarRaw_bounds {k : ℕ} (hk : k ≠ 0) :
    let p := Nat.log 2 k; let r := k - 2 ^ p
    r < 2 ^ p ∧ 0 ≤ dyadicLeft p r ∧ dyadicLeft p r ≤ dyadicLeft (p + 1) (2 * r + 1) ∧
    dyadicLeft (p + 1) (2 * r + 1) ≤ dyadicRight p r ∧ dyadicRight p r ≤ 1 := by
  dsimp only [dyadicLeft, dyadicRight]; set p := Nat.log 2 k; set r := k - 2 ^ p
  have hlog1 : 2 ^ p ≤ k := Nat.pow_log_le_self 2 hk
  have hlog2 : k < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
  have h2p : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by ring
  have hr : r < 2 ^ p := by omega
  have hp_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < ((2 ^ (p + 1) : ℕ) : ℝ) := by positivity
  refine ⟨hr, div_nonneg (Nat.cast_nonneg _) hp_pos.le, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hp_pos hp1_pos]; push_cast; rw [pow_succ]
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ p by positivity]
  · rw [div_le_div_iff₀ hp1_pos hp_pos]; push_cast; rw [pow_succ]
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ p by positivity]
  · rw [div_le_one hp_pos]; exact Nat.cast_le.mpr (by omega)

private lemma haarRaw_zero_outside {k : ℕ} (hk : k ≠ 0) (x : ℝ)
    (hx : ¬(dyadicLeft (Nat.log 2 k) (k - 2 ^ Nat.log 2 k) ≤ x ∧
      x < dyadicRight (Nat.log 2 k) (k - 2 ^ Nat.log 2 k))) : haarRaw k x = 0 := by
  obtain ⟨_, _, ham, hmb, _⟩ := haarRaw_bounds hk
  simp only [haarRaw, hk, ↓reduceIte, stepIntervalFun]
  rcases not_and_or.mp hx with hlt | hge
  · push Not at hlt; split_ifs <;> linarith
  · push Not at hge; split_ifs <;> linarith

private lemma integral_haarRaw_eq_zero {k : ℕ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, haarRaw k x = 0 := by
  obtain ⟨_, ha0, ham, hmb, hb1⟩ := haarRaw_bounds hk
  set p := Nat.log 2 k; set r := k - 2 ^ p
  simp only [haarRaw, hk, ↓reduceIte]
  rw [intervalIntegral.integral_add
      (intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _))
      (intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _)),
    integral_stepIntervalFun_Ioc ha0 ham (hmb.trans hb1),
    integral_stepIntervalFun_Ioc (ha0.trans ham) hmb hb1]
  dsimp [dyadicLeft, dyadicRight]; push_cast
  have hp_ne : ((2 ^ p : ℕ) : ℝ) ≠ 0 := by positivity
  rw [pow_succ']; field_simp; ring

private lemma haarRaw_const_on_dyadic {j p' r : ℕ} (hj : j < 2 ^ p') :
    ∃ c : ℝ, ∀ x, dyadicLeft p' r ≤ x → x < dyadicRight p' r → haarRaw j x = c := by
  by_cases hj0 : j = 0
  · subst hj0; exact ⟨1, fun _ _ _ ↦ by simp [haarRaw]⟩
  · set pj := Nat.log 2 j; set rj := j - 2 ^ pj
    have hpj_lt : pj < p' := by
      have h1 := Nat.pow_log_le_self 2 hj0; by_contra hge; push Not at hge
      have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge; linarith
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (by omega : pj + 1 ≤ p')
    have hq2 : 2 ^ p' = 2 ^ pj * (2 * q) := by rw [hq, pow_succ, mul_assoc]
    have hright_eq : ∀ b a, dyadicRight b a = dyadicLeft b (a + 1) := fun _ _ ↦ rfl
    by_cases hleft : r + 1 ≤ 2 * rj * q
    · refine ⟨0, fun x _ hxb ↦ haarRaw_zero_outside hj0 x fun h ↦ ?_⟩
      have h1 := dyadic_ge_of_mul hq2 (by linarith [hleft] : r + 1 ≤ rj * (2 * q))
      rw [hright_eq] at hxb; linarith [h.1]
    · by_cases hmid : r + 1 ≤ (2 * rj + 1) * q
      · refine ⟨(2 : ℝ) ^ ((pj : ℝ) / 2), fun x hxa hxb ↦ ?_⟩
        have h1_aux : rj * (2 * q) ≤ r := by
          have : rj * (2 * q) = 2 * rj * q := by ring
          omega
        have h1 := dyadic_le_of_mul hq2 h1_aux
        have h2 := dyadic_ge_of_mul hq hmid
        rw [hright_eq] at hxb
        simp only [haarRaw, hj0, ↓reduceIte, stepIntervalFun]
        have hx1 : dyadicLeft pj rj ≤ x ∧ x < dyadicLeft (pj + 1) (2 * rj + 1) :=
          ⟨h1.trans hxa, hxb.trans_le h2⟩
        split_ifs with h_a h_b
        · exact absurd h_b.1 (not_le.mpr hx1.2)
        · ring
        · exact absurd hx1 h_a
        · exact absurd hx1 h_a
      · by_cases hright : r + 1 ≤ (2 * rj + 2) * q
        · refine ⟨-((2 : ℝ) ^ ((pj : ℝ) / 2)), fun x hxa hxb ↦ ?_⟩
          have h1 := dyadic_le_of_mul hq (by omega : (2 * rj + 1) * q ≤ r)
          have h2_aux : r + 1 ≤ (rj + 1) * (2 * q) := by
            have : (2 * rj + 2) * q = (rj + 1) * (2 * q) := by ring
            omega
          have h2 := dyadic_ge_of_mul hq2 h2_aux
          rw [hright_eq] at hxb
          simp only [haarRaw, hj0, ↓reduceIte, stepIntervalFun]
          have hx2 : dyadicLeft (pj + 1) (2 * rj + 1) ≤ x ∧ x < dyadicRight pj rj :=
            ⟨h1.trans hxa, hxb.trans_le h2⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.2.trans_le hx2.1) (lt_irrefl x),
            ite_eq_left_iff.mpr fun h ↦ absurd hx2 h, zero_add]
        · refine ⟨0, fun x hxa _ ↦ haarRaw_zero_outside hj0 x fun h ↦ ?_⟩
          have h1_aux : (rj + 1) * (2 * q) ≤ r := by
            have : (rj + 1) * (2 * q) = (2 * rj + 2) * q := by ring
            omega
          have h1 := dyadic_le_of_mul hq2 h1_aux
          dsimp only [pj, rj] at h1; rw [hright_eq] at h; linarith [h.2, h1, hxa]

private lemma memLp_haarRaw (k : ℕ) : MemLp (haarRaw k) 2 unitMeasure := by
  by_cases hk : k = 0
  · subst hk; have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
    have h0 : haarRaw 0 = fun _ ↦ (1 : ℝ) := by ext x; simp [haarRaw]
    rw [h0]; exact memLp_const (1 : ℝ)
  · unfold haarRaw; simp only [hk, ↓reduceIte]
    exact (memLp_stepIntervalFun _ _ _).add (memLp_stepIntervalFun _ _ _)

/-- Haar system element `haarLp k` inside `L2Unit`. -/
noncomputable def haarLp (k : ℕ) : L2Unit := (memLp_haarRaw k).toLp (haarRaw k)

/-- Almost-everywhere equality between `haarLp k` and `haarRaw k` under `unitMeasure`. -/
lemma haarLp_coe (k : ℕ) : (haarLp k : ℝ → ℝ) =ᵐ[unitMeasure] haarRaw k :=
  (memLp_haarRaw k).coeFn_toLp

/-- Orthonormality of `haarLp` in `L2Unit`. -/
lemma orthonormal_haarLp : Orthonormal ℝ haarLp := by
  have hinner_raw : ∀ j k, inner ℝ (haarLp j) (haarLp k) =
      ∫ x in (0 : ℝ)..1, haarRaw j x * haarRaw k x := fun j k ↦ by
    rw [MeasureTheory.L2.inner_def, ← integral_unitMeasure]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [haarLp_coe j, haarLp_coe k] with x hxj hxk
    rw [hxj, hxk, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm : ∀ k, ‖haarLp k‖ = 1 := fun k ↦ by
    have hsq : ‖haarLp k‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner_raw]
      by_cases hk : k = 0
      · subst hk; simp [haarRaw]
      · obtain ⟨_, ha0, ham, hmb, hb1⟩ := haarRaw_bounds hk
        set p := Nat.log 2 k; set r := k - 2 ^ p; set amp := (2 : ℝ) ^ ((p : ℝ) / 2)
        have hsq_fun : (fun x ↦ haarRaw k x * haarRaw k x) =
            fun x ↦
              stepIntervalFun (dyadicLeft p r) (dyadicLeft (p + 1) (2 * r + 1)) (amp ^ 2) x +
              stepIntervalFun (dyadicLeft (p + 1) (2 * r + 1)) (dyadicRight p r) (amp ^ 2) x := by
          ext x; simp only [haarRaw, hk, ↓reduceIte, stepIntervalFun]
          split_ifs with h1 h2
          · linarith
          · ring
          · ring
          · ring
        rw [hsq_fun, intervalIntegral.integral_add
            (intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _))
            (intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _)),
          integral_stepIntervalFun_Ioc ha0 ham (hmb.trans hb1),
          integral_stepIntervalFun_Ioc (ha0.trans ham) hmb hb1]
        have hamp2 : amp ^ 2 = ((2 ^ p : ℕ) : ℝ) := by
          dsimp [amp]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; norm_num
        rw [hamp2]; dsimp [dyadicLeft, dyadicRight]; push_cast
        have hp_ne : ((2 ^ p : ℕ) : ℝ) ≠ 0 := by positivity
        rw [pow_succ']; field_simp; ring
    nlinarith [norm_nonneg (haarLp k)]
  have horth_lt : ∀ {j k : ℕ}, j < k → inner ℝ (haarLp j) (haarLp k) = 0 := by
    intro j k hjk; rw [hinner_raw]; have hk0 : k ≠ 0 := by omega
    by_cases hj0 : j = 0
    · subst hj0; simpa [haarRaw] using integral_haarRaw_eq_zero hk0
    · set pj := Nat.log 2 j; set rj := j - 2 ^ pj
      set pk := Nat.log 2 k; set rk := k - 2 ^ pk
      rcases eq_or_lt_of_le (Nat.log_mono_right (b := 2) hjk.le) with hp_eq | hp_lt
      · have hr_lt : rj < rk := by
          have h1 := Nat.pow_log_le_self 2 hj0; have h2 := Nat.pow_log_le_self 2 hk0
          dsimp [rj, rk, pj, pk] at *; rw [hp_eq] at h1 ⊢; omega
        have hdisj : ∀ x, haarRaw j x * haarRaw k x = 0 := fun x ↦ by
          by_cases hxj : dyadicLeft pj rj ≤ x ∧ x < dyadicRight pj rj
          · have hsep : dyadicRight pj rj ≤ dyadicLeft pk rk := by
              dsimp only [dyadicRight, dyadicLeft, pj, pk]; rw [hp_eq]; gcongr; omega
            rw [haarRaw_zero_outside hk0 x (fun h ↦ by linarith [hxj.2, h.1]), mul_zero]
          · rw [haarRaw_zero_outside hj0 x hxj, zero_mul]
        simp [hdisj]
      · have hj_lt : j < 2 ^ pk :=
          (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) j).trans_le
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        obtain ⟨c, hc⟩ := haarRaw_const_on_dyadic (r := rk) hj_lt
        have hprod_eq : (fun x ↦ haarRaw j x * haarRaw k x) = fun x ↦ c * haarRaw k x := by
          ext x; by_cases hx : dyadicLeft pk rk ≤ x ∧ x < dyadicRight pk rk
          · rw [hc x hx.1 hx.2]
          · rw [haarRaw_zero_outside hk0 x hx, mul_zero, mul_zero]
        rw [hprod_eq, intervalIntegral.integral_const_mul, integral_haarRaw_eq_zero hk0, mul_zero]
  refine ⟨hnorm, fun {j k} hjk ↦ ?_⟩
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact horth_lt hlt
  · exact (hjk rfl).elim
  · rw [real_inner_comm]; exact horth_lt hgt

/-! ### Section 1: Banach's Divergence Theorem -/

/-- Linear span of the first `2^L` Haar functions inside `L2Unit`. -/
noncomputable def haarSpan (L : ℕ) : Submodule ℝ L2Unit :=
  Submodule.span ℝ (Set.image haarLp (Finset.range (2 ^ L)))

/-- Monotonicity of `haarSpan` in the dyadic scale parameter `L`. -/
lemma haarSpan_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : haarSpan L₁ ≤ haarSpan L₂ :=
  Submodule.span_mono (Set.image_mono (Finset.range_mono (Nat.pow_le_pow_right (by norm_num) h)))

/-- Membership of `haarLp k` in `haarSpan L` whenever `k < 2^L`. -/
lemma mem_haarSpan_of_lt {L k : ℕ} (hk : k < 2 ^ L) : haarLp k ∈ haarSpan L :=
  Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩

/-- Every Haar element with index `k ≥ 2^L` is orthogonal to `haarSpan L`. -/
lemma haarLp_orth_haarSpan {L k : ℕ} (hk : 2 ^ L ≤ k) {x : L2Unit} (hx : x ∈ haarSpan L) :
    inner ℝ (haarLp k) x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨j, hj, rfl⟩; rw [Finset.mem_coe, Finset.mem_range] at hj
    exact orthonormal_haarLp.2 (by omega)
  | zero => simp
  | add y z _ _ ihy ihz => rw [inner_add_right, ihy, ihz, add_zero]
  | smul c y _ ihy => rw [inner_smul_right, ihy, mul_zero]

/-- Elements orthogonal to all `haarLp k` (`k < 2^L`) are orthogonal to `haarSpan L`. -/
lemma inner_eq_zero_of_mem_haarSpan {L : ℕ} {u x : L2Unit}
    (hu : ∀ k < 2 ^ L, inner ℝ (haarLp k) u = 0) (hx : x ∈ haarSpan L) :
    inner ℝ x u = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨k, hk, rfl⟩; exact hu k (Finset.mem_range.mp hk)
  | zero => simp
  | add a b _ _ iha ihb => rw [inner_add_left, iha, ihb, add_zero]
  | smul c a _ ih => rw [inner_smul_left, ih, mul_zero]

private noncomputable def dyadicIndLp (L r : ℕ) : L2Unit :=
  (memLp_stepIntervalFun (dyadicLeft L r) (dyadicRight L r) 1).toLp _

private lemma dyadicIndLp_coe (L r : ℕ) :
    (dyadicIndLp L r : ℝ → ℝ) =ᵐ[unitMeasure]
      stepIntervalFun (dyadicLeft L r) (dyadicRight L r) 1 :=
  (memLp_stepIntervalFun _ _ _).coeFn_toLp

private lemma dyadicIndLp_mem_haarSpan : ∀ (L r : ℕ), r < 2 ^ L → dyadicIndLp L r ∈ haarSpan L
  | 0, r, hr => by
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    have heq : dyadicIndLp 0 0 = haarLp 0 := by
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [dyadicIndLp_coe 0 0, haarLp_coe 0, ae_mem_Ioo_unitMeasure] with x h1 h2 hx
      rw [h1, h2]; simp [stepIntervalFun, dyadicLeft, dyadicRight, haarRaw, hx.1.le, hx.2]
    rw [heq]; exact mem_haarSpan_of_lt (by simp)
  | L + 1, r, hr => by
    let q := r / 2
    have hq : q < 2 ^ L := by dsimp [q]; rw [pow_succ'] at hr; omega
    have h2L : ((2 ^ (L + 1) : ℕ) : ℝ) = 2 * ((2 ^ L : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
    have heq1 : dyadicLeft (L + 1) (2 * q) = dyadicLeft L q := by
      dsimp [dyadicLeft]; rw [h2L]; push_cast; ring
    have heq2 : dyadicRight (L + 1) (2 * q + 1) = dyadicRight L q := by
      dsimp [dyadicRight]; rw [h2L]; push_cast
      have hp_ne : ((2 ^ L : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have hmid_eq : dyadicRight (L + 1) (2 * q) = dyadicLeft (L + 1) (2 * q + 1) := rfl
    have hmid_le : dyadicLeft L q ≤ dyadicLeft (L + 1) (2 * q + 1) ∧
        dyadicLeft (L + 1) (2 * q + 1) ≤ dyadicRight L q := by
      dsimp [dyadicLeft, dyadicRight]; rw [h2L]; push_cast
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> nlinarith
    have hsum :
        dyadicIndLp L q = dyadicIndLp (L + 1) (2 * q) + dyadicIndLp (L + 1) (2 * q + 1) := by
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [dyadicIndLp_coe L q, dyadicIndLp_coe (L + 1) (2 * q),
        dyadicIndLp_coe (L + 1) (2 * q + 1),
        MeasureTheory.Lp.coeFn_add (dyadicIndLp (L + 1) (2 * q)) (dyadicIndLp (L + 1) (2 * q + 1))]
        with x h0 h1 h2 hp
      rw [h0, hp, Pi.add_apply, h1, h2]
      simp only [heq1, heq2, hmid_eq]; dsimp [stepIntervalFun]
      by_cases ha : dyadicLeft L q ≤ x
      · by_cases hm : x < dyadicLeft (L + 1) (2 * q + 1)
        · have hb : x < dyadicRight L q := hm.trans_le hmid_le.2
          simp [ha, hm, hb, not_le.mpr hm]
        · have hm' : dyadicLeft (L + 1) (2 * q + 1) ≤ x := not_lt.mp hm
          by_cases hb : x < dyadicRight L q
          · simp [ha, hm, hm', hb]
          · simp [ha, hm, hm', hb]
      · have hm' : ¬(dyadicLeft (L + 1) (2 * q + 1) ≤ x) := fun h ↦ ha (hmid_le.1.trans h)
        simp [ha, hm']
    have hdiff : (2 : ℝ) ^ (-((L : ℝ) / 2)) • haarLp (2 ^ L + q) =
        dyadicIndLp (L + 1) (2 * q) - dyadicIndLp (L + 1) (2 * q + 1) := by
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [MeasureTheory.Lp.coeFn_smul ((2 : ℝ) ^ (-((L : ℝ) / 2))) (haarLp (2 ^ L + q)),
        haarLp_coe (2 ^ L + q),
        MeasureTheory.Lp.coeFn_sub (dyadicIndLp (L + 1) (2 * q)) (dyadicIndLp (L + 1) (2 * q + 1)),
        dyadicIndLp_coe (L + 1) (2 * q), dyadicIndLp_coe (L + 1) (2 * q + 1)] with x hs hh hsb h1 h2
      rw [hs, Pi.smul_apply, smul_eq_mul, hh, hsb, Pi.sub_apply, h1, h2]
      have hk0 : 2 ^ L + q ≠ 0 := by positivity
      have hlog := nat_log_two_pow_add hq
      have hamp : (2 : ℝ) ^ (-((L : ℝ) / 2)) * (2 : ℝ) ^ ((L : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add zero_lt_two]; norm_num
      unfold haarRaw
      simp only [hk0, ↓reduceIte, hlog, Nat.add_sub_cancel_left, heq1, heq2, hmid_eq]
      dsimp [stepIntervalFun]
      by_cases ha : dyadicLeft L q ≤ x
      · by_cases hm : x < dyadicLeft (L + 1) (2 * q + 1)
        · have hb : x < dyadicRight L q := hm.trans_le hmid_le.2
          simp [ha, hm, hb, not_le.mpr hm, hamp]
        · have hm' : dyadicLeft (L + 1) (2 * q + 1) ≤ x := not_lt.mp hm
          by_cases hb : x < dyadicRight L q
          · simp [ha, hm, hm', hb]; linarith [hamp]
          · simp [ha, hm, hm', hb]
      · have hm' : ¬(dyadicLeft (L + 1) (2 * q + 1) ≤ x) := fun h ↦ ha (hmid_le.1.trans h)
        simp [ha, hm']
    have hmem_sum : dyadicIndLp L q + (2 : ℝ) ^ (-((L : ℝ) / 2)) • haarLp (2 ^ L + q) ∈
        haarSpan (L + 1) :=
      Submodule.add_mem _ (haarSpan_mono (Nat.le_succ L) (dyadicIndLp_mem_haarSpan L q hq))
        (Submodule.smul_mem _ _ (mem_haarSpan_of_lt (by rw [pow_succ']; omega)))
    have hmem_sub : dyadicIndLp L q - (2 : ℝ) ^ (-((L : ℝ) / 2)) • haarLp (2 ^ L + q) ∈
        haarSpan (L + 1) :=
      Submodule.sub_mem _ (haarSpan_mono (Nat.le_succ L) (dyadicIndLp_mem_haarSpan L q hq))
        (Submodule.smul_mem _ _ (mem_haarSpan_of_lt (by rw [pow_succ']; omega)))
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
    · have hq_eq : q = k := by dsimp [q]; omega
      have h1 : dyadicIndLp (L + 1) (2 * k) =
          (1 / 2 : ℝ) • (dyadicIndLp L k + (2 : ℝ) ^ (-((L : ℝ) / 2)) • haarLp (2 ^ L + k)) := by
        rw [← hq_eq, hsum, hdiff]; module
      rw [h1]; exact Submodule.smul_mem _ _ (hq_eq ▸ hmem_sum)
    · have hq_eq : q = k := by dsimp [q]; omega
      have h1 : dyadicIndLp (L + 1) (2 * k + 1) =
          (1 / 2 : ℝ) • (dyadicIndLp L k - (2 : ℝ) ^ (-((L : ℝ) / 2)) • haarLp (2 ^ L + k)) := by
        rw [← hq_eq, hsum, hdiff]; module
      rw [h1]; exact Submodule.smul_mem _ _ (hq_eq ▸ hmem_sub)

/-- Approximation of any nonzero `g ∈ L²([0, 1])` orthogonal to `haarSpan L₀` by a unit vector
in `haarSpan (L + 1)` that remains orthogonal to `haarSpan L₀`. -/
lemma exists_haar_span_approx {g : L2Unit} (hg : g ≠ 0) (L₀ : ℕ)
    (hg_orth : ∀ k < 2 ^ L₀, inner ℝ (haarLp k) g = 0) :
    ∃ L > L₀, ∃ û₀ : L2Unit, ‖û₀‖ = 1 ∧
      (∀ k < 2 ^ L₀, inner ℝ (haarLp k) û₀ = 0) ∧
      û₀ ∈ haarSpan (L + 1) ∧ (1 / 2 : ℝ) * ‖g‖ ≤ inner ℝ g û₀ := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  have hdense := BoundedContinuousFunction.toLp_denseRange ℝ unitMeasure ℝ
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  obtain ⟨_, ⟨h, rfl⟩, hh_dist⟩ := Metric.mem_closure_iff.mp (hdense.closure_eq ▸ Set.mem_univ g)
    (‖g‖ / 128) (by positivity)
  rw [dist_comm] at hh_dist
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.continuous.continuousOn)
    (‖g‖ / 128) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  let L := max (L₀ + 1) K
  have hL_gt : L₀ < L := Nat.lt_of_lt_of_le (Nat.lt_succ_self L₀) (le_max_left _ _)
  have h2L_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos L
  have hmesh_lt : 1 / ((2 ^ L : ℕ) : ℝ) < δ := by
    rw [div_lt_iff₀ h2L_pos]
    have hK_le : (K : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) :=
      (Nat.cast_le.mpr (le_max_right _ _)).trans (Nat.cast_le.mpr Nat.lt_two_pow_self.le)
    rw [div_lt_iff₀ hδ_pos] at hK; nlinarith
  let sLp : L2Unit := ∑ r : Fin (2 ^ L), h (dyadicLeft L r.val) • dyadicIndLp L r.val
  have hsLp_mem : sLp ∈ haarSpan L :=
    Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (dyadicIndLp_mem_haarSpan L r.val r.isLt)
  have hsLp_close : ‖BoundedContinuousFunction.toLp 2 unitMeasure ℝ h - sLp‖ ≤ ‖g‖ / 128 := by
    have hpt : ∀ᵐ x ∂unitMeasure,
        ‖((BoundedContinuousFunction.toLp 2 unitMeasure ℝ h - sLp : L2Unit) : ℝ → ℝ) x‖ ≤
          ‖g‖ / 128 := by
      have hae_sum : (sLp : ℝ → ℝ) =ᵐ[unitMeasure]
          fun x ↦ ∑ r : Fin (2 ^ L), h (dyadicLeft L r.val) *
            stepIntervalFun (dyadicLeft L r.val) (dyadicRight L r.val) 1 x := by
        dsimp [sLp]; induction (Finset.univ : Finset (Fin (2 ^ L))) using Finset.induction with
        | empty =>
          have hz : ((0 : L2Unit) : ℝ → ℝ) =ᵐ[unitMeasure] (0 : ℝ → ℝ) :=
            MeasureTheory.Lp.coeFn_zero ℝ 2 unitMeasure
          filter_upwards [hz] with x hx
          rw [Finset.sum_empty]; simp only [Finset.sum_empty]
          rw [hx, Pi.zero_apply]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [MeasureTheory.Lp.coeFn_add (h (dyadicLeft L a.val) • dyadicIndLp L a.val)
            (∑ r ∈ s, h (dyadicLeft L r.val) • dyadicIndLp L r.val),
            MeasureTheory.Lp.coeFn_smul (h (dyadicLeft L a.val)) (dyadicIndLp L a.val),
            dyadicIndLp_coe L a.val, ih] with x h1 h2 h3 h4
          rw [Finset.sum_insert ha, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
      filter_upwards [
        MeasureTheory.Lp.coeFn_sub (BoundedContinuousFunction.toLp 2 unitMeasure ℝ h) sLp,
        BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := unitMeasure) (𝕜 := ℝ) h,
        hae_sum, ae_mem_Ioo_unitMeasure] with x hsub hh_x hs_x hx_ioo
      rw [hsub, Pi.sub_apply, hh_x, hs_x, Real.norm_eq_abs]
      let r₀ : ℕ := ⌊x * ((2 ^ L : ℕ) : ℝ)⌋₊
      have hr₀_lt : r₀ < 2 ^ L := by
        rw [Nat.floor_lt (mul_nonneg hx_ioo.1.le h2L_pos.le)]
        calc x * ((2 ^ L : ℕ) : ℝ) < 1 * ((2 ^ L : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_right hx_ioo.2 h2L_pos
          _ = ((2 ^ L : ℕ) : ℝ) := one_mul _
      have hr₀_le : dyadicLeft L r₀ ≤ x := by
        dsimp [dyadicLeft]; rw [div_le_iff₀ h2L_pos]
        exact Nat.floor_le (mul_nonneg hx_ioo.1.le h2L_pos.le)
      have hx_lt_r₀ : x < dyadicRight L r₀ := by
        dsimp [dyadicRight]; rw [lt_div_iff₀ h2L_pos, Nat.cast_add_one]
        exact Nat.lt_floor_add_one (x * ((2 ^ L : ℕ) : ℝ))
      have hsum_val : (∑ r : Fin (2 ^ L), h (dyadicLeft L r.val) *
          stepIntervalFun (dyadicLeft L r.val) (dyadicRight L r.val) 1 x) =
          h (dyadicLeft L r₀) := by
        rw [Finset.sum_eq_single ⟨r₀, hr₀_lt⟩]
        · simp [stepIntervalFun, hr₀_le, hx_lt_r₀]
        · intro r _ hr_ne; simp only [stepIntervalFun]
          have hne_val : r.val ≠ r₀ := fun h ↦ hr_ne (Fin.ext h)
          split_ifs with hcond
          · exfalso; rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · have : dyadicRight L r.val ≤ dyadicLeft L r₀ := by
                dsimp [dyadicRight, dyadicLeft]; gcongr
                exact Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
              linarith [hcond.2]
            · have : dyadicRight L r₀ ≤ dyadicLeft L r.val := by
                dsimp [dyadicRight, dyadicLeft]; gcongr
                exact Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
              linarith [hcond.1]
          · ring
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_val]
      have hd_xy : dist x (dyadicLeft L r₀) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr₀_le)]
        have hstep : dyadicRight L r₀ - dyadicLeft L r₀ = 1 / ((2 ^ L : ℕ) : ℝ) := by
          dsimp [dyadicRight, dyadicLeft]; push_cast; ring
        linarith
      have hd_h := hδ x ⟨hx_ioo.1.le, hx_ioo.2.le⟩ _
        ⟨by dsimp [dyadicLeft]; positivity, hr₀_le.trans hx_ioo.2.le⟩ hd_xy
      rw [Real.dist_eq] at hd_h; exact hd_h.le
    have hnorm_le := MeasureTheory.Lp.norm_le_of_ae_bound (by positivity : 0 ≤ ‖g‖ / 128) hpt
    have hμ : (measureUnivNNReal unitMeasure : ℝ) = 1 := by
      simp only [measureUnivNNReal, unitMeasure_eq_Ioc, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toNNReal_one,
        NNReal.coe_one]
    rw [hμ, Real.one_rpow, one_mul] at hnorm_le; exact hnorm_le
  have hg_sLp : ‖g - sLp‖ ≤ ‖g‖ / 64 := by
    have hgh : ‖g - BoundedContinuousFunction.toLp 2 unitMeasure ℝ h‖ ≤ ‖g‖ / 128 := by
      rw [← dist_eq_norm, dist_comm]; exact hh_dist.le
    calc ‖g - sLp‖
        = ‖(g - BoundedContinuousFunction.toLp 2 unitMeasure ℝ h) +
            (BoundedContinuousFunction.toLp 2 unitMeasure ℝ h - sLp)‖ := by
          congr 1; abel
      _ ≤ ‖g - BoundedContinuousFunction.toLp 2 unitMeasure ℝ h‖ +
            ‖BoundedContinuousFunction.toLp 2 unitMeasure ℝ h - sLp‖ := norm_add_le _ _
      _ ≤ ‖g‖ / 128 + ‖g‖ / 128 := add_le_add hgh hsLp_close
      _ = ‖g‖ / 64 := by ring
  let p_high : L2Unit := ∑ k ∈ Finset.Ico (2 ^ L₀) (2 ^ L), inner ℝ (haarLp k) g • haarLp k
  have hp_orth_low : ∀ k < 2 ^ L₀, inner ℝ (haarLp k) p_high = 0 := fun k hk ↦ by
    dsimp [p_high]; rw [inner_sum]; exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Ico] at hj; rw [inner_smul_right, orthonormal_haarLp.2 (by omega), mul_zero]
  have hsLp_inner : inner ℝ g sLp = inner ℝ p_high sLp := by
    have hdiff_orth : inner ℝ (g - p_high) sLp = 0 := by
      rw [real_inner_comm]
      refine inner_eq_zero_of_mem_haarSpan (L := L) (fun k hk ↦ ?_) hsLp_mem
      rw [inner_sub_right]
      by_cases hk₀ : k < 2 ^ L₀
      · rw [hg_orth k hk₀, hp_orth_low k hk₀, sub_self]
      · push Not at hk₀
        have hk_ico : k ∈ Finset.Ico (2 ^ L₀) (2 ^ L) := Finset.mem_Ico.mpr ⟨hk₀, hk⟩
        dsimp [p_high]; simp only [inner_sum, inner_smul_right,
          orthonormal_inner_eq_ite orthonormal_haarLp, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, hk_ico, ↓reduceIte, sub_self]
    rw [inner_sub_left] at hdiff_orth; linarith
  have hsLp_norm_ge : (63 / 64 : ℝ) * ‖g‖ ≤ ‖sLp‖ := by linarith [norm_sub_norm_le g sLp]
  have hsLp_norm_le : ‖sLp‖ ≤ (65 / 64 : ℝ) * ‖g‖ := by
    have htri : ‖sLp‖ ≤ ‖g‖ + ‖sLp - g‖ := by simpa [sub_add_cancel] using norm_add_le g (sLp - g)
    rw [norm_sub_rev] at htri; linarith
  have hinner_ge : (63 / 64 : ℝ) * ‖g‖ ^ 2 ≤ inner ℝ g sLp := by
    have hsq := norm_sub_sq_real g sLp
    have hdiff_sq : ‖g - sLp‖ ^ 2 ≤ (‖g‖ / 64) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg_sLp 2
    have hsLp_sq : ((63 / 64 : ℝ) * ‖g‖) ^ 2 ≤ ‖sLp‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsLp_norm_ge 2
    nlinarith [sq_nonneg ‖g‖]
  have hp_norm_ge : (1 / 2 : ℝ) * ‖g‖ ≤ ‖p_high‖ := by
    have hcs : inner ℝ p_high sLp ≤ ‖p_high‖ * ‖sLp‖ := real_inner_le_norm p_high sLp
    rw [← hsLp_inner] at hcs; nlinarith [norm_nonneg p_high, norm_nonneg sLp]
  have hp_pos : 0 < ‖p_high‖ := by linarith
  have hp_span : p_high ∈ haarSpan (L + 1) :=
    haarSpan_mono (Nat.le_succ L) (Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (mem_haarSpan_of_lt (Finset.mem_Ico.mp hk).2))
  refine ⟨L, hL_gt, ‖p_high‖⁻¹ • p_high, ?_, ?_, Submodule.smul_mem _ _ hp_span, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']
  · intro k hk; rw [inner_smul_right, hp_orth_low k hk, mul_zero]
  · rw [inner_smul_right]
    have hgp : inner ℝ g p_high = ‖p_high‖ ^ 2 := by
      dsimp [p_high]; rw [← real_inner_self_eq_norm_sq, inner_sum, sum_inner]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sum]
      simp only [inner_smul_right, orthonormal_inner_eq_ite orthonormal_haarLp,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hk, ↓reduceIte]
      rw [real_inner_comm g]
    rw [hgp, sq, inv_mul_cancel_left₀ hp_pos.ne']; exact hp_norm_ge

private lemma sin_half_sum_bound (m : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ2pi : θ < 2 * Real.pi) :
    |∑ k ∈ Finset.range (m + 1), Real.sin (((k : ℝ) + 1 / 2) * θ)| ≤ 1 / Real.sin (θ / 2) := by
  have hs_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have htel : 2 * Real.sin (θ / 2) *
      (∑ k ∈ Finset.range (m + 1), Real.sin (((k : ℝ) + 1 / 2) * θ)) =
      1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k : ℕ, 2 * Real.sin (θ / 2) * Real.sin (((k : ℝ) + 1 / 2) * θ) =
        Real.cos ((k : ℝ) * θ) - Real.cos (((k + 1 : ℕ) : ℝ) * θ) := fun k ↦ by
      have hc1 := Real.cos_sub (θ / 2) (((k : ℝ) + 1 / 2) * θ)
      have hc2 := Real.cos_add (θ / 2) (((k : ℝ) + 1 / 2) * θ)
      have ha : θ / 2 - ((k : ℝ) + 1 / 2) * θ = -((k : ℝ) * θ) := by ring
      have hb : θ / 2 + ((k : ℝ) + 1 / 2) * θ = ((k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      rw [ha, Real.cos_neg] at hc1; rw [hb] at hc2; linarith
    simp only [hterm, Finset.sum_range_sub', Nat.cast_zero, zero_mul, Real.cos_zero]
  have habs : 2 * Real.sin (θ / 2) *
      |∑ k ∈ Finset.range (m + 1), Real.sin (((k : ℝ) + 1 / 2) * θ)| ≤ 2 := by
    rw [← abs_of_pos (by positivity : 0 < 2 * Real.sin (θ / 2)), ← abs_mul, htel, abs_le]
    exact ⟨by linarith [Real.cos_le_one (((m + 1 : ℕ) : ℝ) * θ)],
      by linarith [Real.neg_one_le_cos (((m + 1 : ℕ) : ℝ) * θ)]⟩
  rw [le_div_iff₀ hs_pos]; linarith

private lemma sin_over_half_sum_bound (N : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2pi : θ ≤ 2 * Real.pi) :
    |∑ k ∈ Finset.range N, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2)| ≤ 8 := by
  have hsym : ∀ φ : ℝ, |∑ k ∈ Finset.range N, Real.sin (((k : ℝ) + 1 / 2) * (2 * Real.pi - φ)) /
      ((k : ℝ) + 1 / 2)| =
      |∑ k ∈ Finset.range N, Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2)| := fun φ ↦ by
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : ((k : ℝ) + 1 / 2) * (2 * Real.pi - φ) =
        (Real.pi - ((k : ℝ) + 1 / 2) * φ) + (k : ℕ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
  suffices hpi : ∀ φ : ℝ, 0 ≤ φ → φ ≤ Real.pi →
      |∑ k ∈ Finset.range N, Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2)| ≤ 8 by
    rcases le_total θ Real.pi with hle | hge
    · exact hpi θ hθ0 hle
    · rw [← hsym θ]; exact hpi (2 * Real.pi - θ) (by linarith) (by linarith)
  intro φ hφ0 hφpi
  rcases eq_or_lt_of_le hφ0 with rfl | hφ_pos
  · simp
  let M : ℕ := min N ⌊Real.pi / φ⌋₊
  have hsplit : ∑ k ∈ Finset.range N, Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2) =
      (∑ k ∈ Finset.range M, Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2)) +
      (∑ k ∈ Finset.Ico M N, Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2)) :=
    (Finset.sum_range_add_sum_Ico _ (min_le_left _ _)).symm
  have hhead :
      |∑ k ∈ Finset.range M, Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2)| ≤ 4 := by
    have hterm : ∀ k ∈ Finset.range M,
        |Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2)| ≤ φ := fun k _ ↦ by
      have hp : 0 < (k : ℝ) + 1 / 2 := by positivity
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      calc |Real.sin (((k : ℝ) + 1 / 2) * φ)| ≤ |((k : ℝ) + 1 / 2) * φ| := Real.abs_sin_le_abs
        _ = φ * ((k : ℝ) + 1 / 2) := by rw [abs_of_pos (mul_pos hp hφ_pos)]; ring
    calc |∑ k ∈ Finset.range M, Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2)|
        ≤ ∑ k ∈ Finset.range M, |Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range M, φ := Finset.sum_le_sum hterm
      _ = (M : ℝ) * φ := by simp
      _ ≤ (Real.pi / φ) * φ := by
          gcongr
          exact (Nat.cast_le.mpr (min_le_right N ⌊Real.pi / φ⌋₊)).trans
            (Nat.floor_le (by positivity))
      _ = Real.pi := div_mul_cancel₀ _ hφ_pos.ne'
      _ ≤ 4 := Real.pi_le_four
  have htail :
      |∑ k ∈ Finset.Ico M N, Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2)| ≤ 4 := by
    by_cases hMN : N ≤ M
    · rw [Finset.Ico_eq_empty_of_le hMN]; simp
    · push Not at hMN
      have hM_floor : ⌊Real.pi / φ⌋₊ < N := by
        by_contra hge; push Not at hge; have := min_eq_left hge; omega
      have hM_eq : M = ⌊Real.pi / φ⌋₊ := min_eq_right hM_floor.le
      have hM_gt : Real.pi / φ < (M : ℝ) + 1 := by rw [hM_eq]; exact Nat.lt_floor_add_one _
      let S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), Real.sin (((k : ℝ) + 1 / 2) * φ)
      have hsin_ge : φ / Real.pi ≤ Real.sin (φ / 2) := by
        have h1 := Real.mul_le_sin (by linarith : 0 ≤ φ / 2) (by linarith : φ / 2 ≤ Real.pi / 2)
        linarith [show (2 / Real.pi) * (φ / 2) = φ / Real.pi by ring]
      have hS_bd2 : ∀ m : ℕ, |S m| ≤ Real.pi / φ := fun m ↦
        (sin_half_sum_bound m hφ_pos (by linarith [Real.pi_pos])).trans
          (by rw [div_le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hφ_pos,
                one_mul, mul_comm]; exact (div_le_iff₀ Real.pi_pos).mp hsin_ge)
      have habp : ∀ k ∈ Finset.Ico M N,
          Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2) =
          S k / ((k : ℝ) + 1 / 2) -
            (if k = 0 then 0 else S (k - 1) / ((k : ℝ) + 1 / 2)) := fun k _ ↦ by
        rcases k with _ | k
        · simp [S]
        · simp only [S, Finset.sum_range_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          ring
      rw [Finset.sum_congr rfl habp, Finset.sum_sub_distrib]
      have hshift : ∑ k ∈ Finset.Ico M N, (if k = 0 then 0 else S (k - 1) / ((k : ℝ) + 1 / 2)) =
          (if M = 0 then 0 else S (M - 1) / ((M : ℝ) + 1 / 2)) +
          ∑ k ∈ Finset.Ico M (N - 1), S k / (((k + 1 : ℕ) : ℝ) + 1 / 2) := by
        have hN1 : 1 ≤ N := by omega
        rcases M with _ | M'
        · have hbi : Finset.Ico 1 N = Finset.image (fun k ↦ k + 1) (Finset.Ico 0 (N - 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_image]
            refine ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
            rintro ⟨k, ⟨_, hk2⟩, rfl⟩; exact ⟨by omega, by omega⟩
          have hsplit0 : Finset.Ico 0 N = insert 0 (Finset.Ico 1 N) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsplit0, Finset.sum_insert (by simp), hbi,
            Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
          simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun k _ ↦ by simp
        · have hsplitM : Finset.Ico (M' + 1) N = insert (M' + 1) (Finset.Ico (M' + 2) N) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hbi : Finset.Ico (M' + 2) N =
              Finset.image (fun k ↦ k + 1) (Finset.Ico (M' + 1) (N - 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_image]
            refine ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
            rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩; exact ⟨by omega, by omega⟩
          rw [hsplitM, Finset.sum_insert (by simp), ite_eq_right_iff.mpr (fun h ↦ by omega), hbi,
            Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
          congr 1
      have hsplit_top : ∑ k ∈ Finset.Ico M N, S k / ((k : ℝ) + 1 / 2) =
          (∑ k ∈ Finset.Ico M (N - 1), S k / ((k : ℝ) + 1 / 2)) +
          S (N - 1) / (((N - 1 : ℕ) : ℝ) + 1 / 2) := by
        have h1 : Finset.Ico M N = insert (N - 1) (Finset.Ico M (N - 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), add_comm]
      rw [hshift, hsplit_top]
      let diffInv : ℕ → ℝ := fun k ↦
        1 / ((k : ℝ) + 1 / 2) - 1 / (((k + 1 : ℕ) : ℝ) + 1 / 2)
      have hdiff_sum : (∑ k ∈ Finset.Ico M (N - 1), S k / ((k : ℝ) + 1 / 2)) -
          (∑ k ∈ Finset.Ico M (N - 1), S k / (((k + 1 : ℕ) : ℝ) + 1 / 2)) =
          ∑ k ∈ Finset.Ico M (N - 1), S k * diffInv k := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [diffInv]; ring
      have hrearr : (∑ k ∈ Finset.Ico M (N - 1), S k / ((k : ℝ) + 1 / 2)) +
          S (N - 1) / (((N - 1 : ℕ) : ℝ) + 1 / 2) -
          ((if M = 0 then 0 else S (M - 1) / ((M : ℝ) + 1 / 2)) +
            ∑ k ∈ Finset.Ico M (N - 1), S k / (((k + 1 : ℕ) : ℝ) + 1 / 2)) =
          (∑ k ∈ Finset.Ico M (N - 1), S k * diffInv k) +
          S (N - 1) / (((N - 1 : ℕ) : ℝ) + 1 / 2) -
          (if M = 0 then 0 else S (M - 1) / ((M : ℝ) + 1 / 2)) := by linarith [hdiff_sum]
      rw [hrearr]
      have htel_ico : ∀ (a b : ℕ) (f : ℕ → ℝ), a ≤ b →
          ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
        intro a b f hab
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
      have hmid_le : |∑ k ∈ Finset.Ico M (N - 1), S k * diffInv k| ≤
          (Real.pi / φ) * (1 / ((M : ℝ) + 1 / 2) - 1 / (((N - 1 : ℕ) : ℝ) + 1 / 2)) := by
        calc |∑ k ∈ Finset.Ico M (N - 1), S k * diffInv k|
            ≤ ∑ k ∈ Finset.Ico M (N - 1), |S k * diffInv k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Ico M (N - 1), (Real.pi / φ) * diffInv k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hpos_d : 0 ≤ diffInv k := by
                dsimp [diffInv]; rw [sub_nonneg]; gcongr; exact Nat.cast_le.mpr (Nat.le_succ _)
              rw [abs_mul, abs_of_nonneg hpos_d]; exact mul_le_mul_of_nonneg_right (hS_bd2 k) hpos_d
          _ = (Real.pi / φ) * ∑ k ∈ Finset.Ico M (N - 1), diffInv k :=
              (Finset.mul_sum _ _ _).symm
          _ = (Real.pi / φ) * (1 / ((M : ℝ) + 1 / 2) - 1 / (((N - 1 : ℕ) : ℝ) + 1 / 2)) := by
              rw [htel_ico M (N - 1) (fun k ↦ 1 / ((k : ℝ) + 1 / 2)) (by omega)]
      have htop_le : |S (N - 1) / (((N - 1 : ℕ) : ℝ) + 1 / 2)| ≤
          (Real.pi / φ) * (1 / (((N - 1 : ℕ) : ℝ) + 1 / 2)) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < ((N - 1 : ℕ) : ℝ) + 1 / 2)]
        simp_rw [div_eq_mul_inv, one_mul]
        exact mul_le_mul_of_nonneg_right (hS_bd2 (N - 1)) (by positivity)
      have hbot_le : |(if M = 0 then 0 else S (M - 1) / ((M : ℝ) + 1 / 2))| ≤
          (Real.pi / φ) * (1 / ((M : ℝ) + 1 / 2)) := by
        split_ifs
        · simp only [abs_zero]; positivity
        · rw [abs_div, abs_of_pos (by positivity : 0 < (M : ℝ) + 1 / 2)]
          simp_rw [div_eq_mul_inv, one_mul]
          exact mul_le_mul_of_nonneg_right (hS_bd2 (M - 1)) (by positivity)
      have htri : |(∑ k ∈ Finset.Ico M (N - 1), S k * diffInv k +
          S (N - 1) / (((N - 1 : ℕ) : ℝ) + 1 / 2)) -
          (if M = 0 then 0 else S (M - 1) / ((M : ℝ) + 1 / 2))| ≤
          |∑ k ∈ Finset.Ico M (N - 1), S k * diffInv k +
          S (N - 1) / (((N - 1 : ℕ) : ℝ) + 1 / 2)| +
          |(if M = 0 then 0 else S (M - 1) / ((M : ℝ) + 1 / 2))| := by
        simpa [sub_eq_add_neg] using abs_add_le
          (∑ k ∈ Finset.Ico M (N - 1), S k * diffInv k +
            S (N - 1) / (((N - 1 : ℕ) : ℝ) + 1 / 2))
          (-(if M = 0 then 0 else S (M - 1) / ((M : ℝ) + 1 / 2)))
      have htri2 := abs_add_le
        (∑ k ∈ Finset.Ico M (N - 1), S k * diffInv k)
        (S (N - 1) / (((N - 1 : ℕ) : ℝ) + 1 / 2))
      have hM_half : Real.pi / φ ≤ 2 * ((M : ℝ) + 1 / 2) := by
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        linarith
      have hdiv_le : 2 * (Real.pi / φ) / ((M : ℝ) + 1 / 2) ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith [show (Real.pi / φ) * (1 / ((M : ℝ) + 1 / 2) - 1 / (((N - 1 : ℕ) : ℝ) + 1 / 2)) +
        (Real.pi / φ) * (1 / (((N - 1 : ℕ) : ℝ) + 1 / 2)) +
        (Real.pi / φ) * (1 / ((M : ℝ) + 1 / 2)) =
        2 * (Real.pi / φ) / ((M : ℝ) + 1 / 2) by ring]
  rw [hsplit]; linarith [abs_add_le
    (∑ k ∈ Finset.range M, Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2))
    (∑ k ∈ Finset.Ico M N, Real.sin (((k : ℝ) + 1 / 2) * φ) / ((k : ℝ) + 1 / 2))]

private lemma integral_cos_nat_mul_two_pi {n : ℕ} (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) = 0 := by
  have h := intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t)
    (a := 0) (b := 2 * Real.pi) (Nat.cast_ne_zero.mpr hn)
  simp only [mul_zero, smul_eq_mul] at h; rw [h]
  have hsin0 : ∫ t in (0 : ℝ)..((n : ℝ) * (2 * Real.pi)), Real.cos t = 0 := by
    rw [integral_cos, show (n : ℝ) * (2 * Real.pi) = 0 + (n : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_zero, sub_self]
  rw [hsin0, mul_zero]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add
        ((hf i (Finset.mem_insert_self i s)).intervalIntegrable a b)
        (intervalIntegrable_finset_sum s f a b fun j hj ↦
          (hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable a b),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **Discrete Hilbert matrix `ℓ²` operator-norm bound**: for any `N : ℕ` and `x : Fin N → ℝ`,
`∑_j (∑_i (1 / 16) / (j - i + 1/2) * x_i)² ≤ ∑_i x_i²`. -/
lemma hilbert_mat_op_bound (N : ℕ) (x : Fin N → ℝ) :
    ∑ j : Fin N, (∑ i : Fin N, ((1 / 16 : ℝ) / ((j.val : ℝ) - (i.val : ℝ) + 1 / 2)) * x i) ^ 2 ≤
      ∑ i : Fin N, (x i) ^ 2 := by
  let y : Fin N → ℝ :=
    fun j ↦ ∑ i : Fin N, ((1 / 16 : ℝ) / ((j.val : ℝ) - (i.val : ℝ) + 1 / 2)) * x i
  let K : ℝ → ℝ :=
    fun θ ↦ ∑ k ∈ Finset.range N, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2)
  have hcont_K : Continuous K := by dsimp [K]; fun_prop
  have hcos_diff_orth : ∀ (a b : ℕ),
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((a : ℝ) - (b : ℝ)) * θ) =
      if a = b then 2 * Real.pi else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hrew : (fun θ ↦ Real.cos (((a : ℝ) - (b : ℝ)) * θ)) =
            fun θ ↦ Real.cos (((b - a : ℕ) : ℝ) * θ) := by
          ext θ; rw [Nat.cast_sub hlt.le, ← Real.cos_neg]; congr 1; ring
        rw [hrew, integral_cos_nat_mul_two_pi (by omega)]
      · have hrew : (fun θ ↦ Real.cos (((a : ℝ) - (b : ℝ)) * θ)) =
            fun θ ↦ Real.cos (((a - b : ℕ) : ℝ) * θ) := by
          ext θ; rw [Nat.cast_sub hgt.le]
        rw [hrew, integral_cos_nat_mul_two_pi (by omega)]
  have hsin_orth : ∀ (k m : ℕ),
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sin (((k : ℝ) + 1 / 2) * θ) * Real.sin (((m : ℝ) + 1 / 2) * θ) =
      if k = m then Real.pi else 0 := fun k m ↦ by
    have hprod : (fun θ ↦ Real.sin (((k : ℝ) + 1 / 2) * θ) * Real.sin (((m : ℝ) + 1 / 2) * θ)) =
        fun θ ↦ (1 / 2 : ℝ) * Real.cos (((k : ℝ) - (m : ℝ)) * θ) -
          (1 / 2 : ℝ) * Real.cos (((k + m + 1 : ℕ) : ℝ) * θ) := by
      ext θ
      have hc1 := Real.cos_sub (((k : ℝ) + 1 / 2) * θ) (((m : ℝ) + 1 / 2) * θ)
      have hc2 := Real.cos_add (((k : ℝ) + 1 / 2) * θ) (((m : ℝ) + 1 / 2) * θ)
      have ha : ((k : ℝ) + 1 / 2) * θ - ((m : ℝ) + 1 / 2) * θ = ((k : ℝ) - (m : ℝ)) * θ := by ring
      have hb : ((k : ℝ) + 1 / 2) * θ + ((m : ℝ) + 1 / 2) * θ =
          ((k + m + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      rw [ha] at hc1; rw [hb] at hc2; linarith
    rw [hprod, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_diff_orth, integral_cos_nat_mul_two_pi (by omega)]
    split_ifs <;> ring
  have hrep : ∀ (i j : Fin N),
      1 / ((j.val : ℝ) - (i.val : ℝ) + 1 / 2) =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        K θ * Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ) := fun i j ↦ by
    dsimp [K]; simp only [Finset.sum_mul]
    rw [intervalIntegral_finset_sum _ _ _ _ (fun _ _ ↦ by fun_prop)]
    have hterm : ∀ k : ℕ,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2)) *
            Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ) =
        (1 / ((k : ℝ) + 1 / 2)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.sin (((k : ℝ) + 1 / 2) * θ) *
            Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ) := fun k ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    simp only [hterm]
    by_cases hij : i.val ≤ j.val
    · have hcast : ((j.val : ℝ) - (i.val : ℝ) + 1 / 2) =
          (((j.val - i.val : ℕ) : ℝ) + 1 / 2) := by
        rw [Nat.cast_sub hij]
      simp only [hcast, hsin_orth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
        show j.val - i.val < N by omega, ↓reduceIte]
      field_simp [Real.pi_pos.ne']
    · push Not at hij
      have hcast : ((j.val : ℝ) - (i.val : ℝ) + 1 / 2) =
          -((((i.val - j.val - 1 : ℕ) : ℝ) + 1 / 2)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hsin_neg : ∀ θ : ℝ, Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ) =
          -Real.sin ((((i.val - j.val - 1 : ℕ) : ℝ) + 1 / 2) * θ) := fun θ ↦ by
        rw [hcast, neg_mul, Real.sin_neg]
      simp only [hsin_neg, mul_neg, intervalIntegral.integral_neg, hsin_orth, mul_ite, mul_zero,
        neg_ite, neg_zero, Finset.sum_ite_eq', Finset.mem_range,
        show i.val - j.val - 1 < N by omega, ↓reduceIte]
      rw [hcast]; field_simp [Real.pi_pos.ne']
  let Xc : ℝ → ℝ := fun θ ↦ ∑ i : Fin N, x i * Real.cos ((i.val : ℝ) * θ)
  let Xs : ℝ → ℝ := fun θ ↦ ∑ i : Fin N, x i * Real.sin ((i.val : ℝ) * θ)
  let Ys : ℝ → ℝ := fun θ ↦ ∑ j : Fin N, y j * Real.sin (((j.val : ℝ) + 1 / 2) * θ)
  let Yc : ℝ → ℝ := fun θ ↦ ∑ j : Fin N, y j * Real.cos (((j.val : ℝ) + 1 / 2) * θ)
  have htrig_id : ∀ θ : ℝ,
      ∑ i : Fin N, ∑ j : Fin N, x i * y j * Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ) =
      Ys θ * Xc θ - Yc θ * Xs θ := fun θ ↦ by
    have h1 : ∀ (i j : Fin N),
        x i * y j * Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ) =
        (y j * Real.sin (((j.val : ℝ) + 1 / 2) * θ)) * (x i * Real.cos ((i.val : ℝ) * θ)) -
        (y j * Real.cos (((j.val : ℝ) + 1 / 2) * θ)) *
          (x i * Real.sin ((i.val : ℝ) * θ)) := fun i j ↦ by
      have hs := Real.sin_sub (((j.val : ℝ) + 1 / 2) * θ) ((i.val : ℝ) * θ)
      have harg : ((j.val : ℝ) + 1 / 2) * θ - (i.val : ℝ) * θ =
          ((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ := by ring
      rw [harg] at hs; rw [hs]; ring
    simp only [h1, Finset.sum_sub_distrib]
    have hA : ∑ i : Fin N, ∑ j : Fin N,
        (y j * Real.sin (((j.val : ℝ) + 1 / 2) * θ)) * (x i * Real.cos ((i.val : ℝ) * θ)) =
        Ys θ * Xc θ := by
      rw [Finset.sum_comm]; dsimp [Ys, Xc]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    have hB : ∑ i : Fin N, ∑ j : Fin N,
        (y j * Real.cos (((j.val : ℝ) + 1 / 2) * θ)) * (x i * Real.sin ((i.val : ℝ) * θ)) =
        Yc θ * Xs θ := by
      rw [Finset.sum_comm]; dsimp [Yc, Xs]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hA, hB]
  have hquad : ∑ j : Fin N, y j ^ 2 =
      (1 / (16 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), K θ * (Ys θ * Xc θ - Yc θ * Xs θ) := by
    have hsum_y : ∑ j : Fin N, y j ^ 2 =
        (1 / 16) * ∑ i : Fin N, ∑ j : Fin N,
          x i * y j * (1 / ((j.val : ℝ) - (i.val : ℝ) + 1 / 2)) := by
      have hy_expand : ∑ j : Fin N, y j ^ 2 =
          ∑ j : Fin N, y j *
            ∑ i : Fin N, ((1 / 16 : ℝ) / ((j.val : ℝ) - (i.val : ℝ) + 1 / 2)) * x i :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp [y]; ring
      rw [hy_expand, Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_y]; simp only [hrep]
    have hcongr : ∑ i : Fin N, ∑ j : Fin N,
        x i * y j * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          K θ * Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ)) =
        (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), K θ * (Ys θ * Xc θ - Yc θ * Xs θ) := by
      have h1 : ∀ (i j : Fin N),
          x i * y j * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            K θ * Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ)) =
          (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            x i * y j * (K θ * Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ)) := fun i j ↦ by
        rw [← mul_assoc, mul_comm (x i * y j) (1 / Real.pi), mul_assoc,
          ← intervalIntegral.integral_const_mul]
      simp only [h1, ← Finset.mul_sum]
      have hcont_term : ∀ i j : Fin N, Continuous fun θ : ℝ ↦
          x i * y j * (K θ * Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ)) :=
        fun i j ↦ continuous_const.mul
          (hcont_K.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      have hinner_sum : ∑ i : Fin N, ∑ j : Fin N,
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            x i * y j * (K θ * Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ)) =
          ∑ i : Fin N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ j : Fin N, x i * y j * (K θ * Real.sin (((j.val : ℝ) - (i.val : ℝ) + 1 / 2) * θ)) :=
        Finset.sum_congr rfl fun i _ ↦
          (intervalIntegral_finset_sum Finset.univ _ _ _ fun j _ ↦ hcont_term i j).symm
      rw [hinner_sum, ← intervalIntegral_finset_sum Finset.univ _ _ _ (fun _ _ ↦ by fun_prop)]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [← htrig_id θ, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcongr]; ring
  have horth_trig : ∀ (shift : ℝ) (w : Fin N → ℝ),
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((∑ i : Fin N, w i * Real.sin (((i.val : ℝ) + shift) * θ)) ^ 2 +
         (∑ i : Fin N, w i * Real.cos (((i.val : ℝ) + shift) * θ)) ^ 2) =
      2 * Real.pi * ∑ i : Fin N, w i ^ 2 := fun shift w ↦ by
    have hpt : ∀ θ : ℝ,
        (∑ i : Fin N, w i * Real.sin (((i.val : ℝ) + shift) * θ)) ^ 2 +
        (∑ i : Fin N, w i * Real.cos (((i.val : ℝ) + shift) * θ)) ^ 2 =
        ∑ i₁ : Fin N, ∑ i₂ : Fin N,
          w i₁ * w i₂ * Real.cos (((i₁.val : ℝ) - (i₂.val : ℝ)) * θ) := fun θ ↦ by
      simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
      have hc := Real.cos_sub (((i₁.val : ℝ) + shift) * θ) (((i₂.val : ℝ) + shift) * θ)
      have harg : ((i₁.val : ℝ) + shift) * θ - ((i₂.val : ℝ) + shift) * θ =
          ((i₁.val : ℝ) - (i₂.val : ℝ)) * θ := by ring
      rw [harg] at hc; rw [hc]; ring
    rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
      intervalIntegral_finset_sum _ _ _ _ (fun _ _ ↦ by fun_prop)]
    have hinner : ∀ i₁ : Fin N,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ i₂ : Fin N, w i₁ * w i₂ * Real.cos (((i₁.val : ℝ) - (i₂.val : ℝ)) * θ) =
        2 * Real.pi * w i₁ ^ 2 := fun i₁ ↦ by
      rw [intervalIntegral_finset_sum _ _ _ _ (fun _ _ ↦ by fun_prop)]
      simp only [intervalIntegral.integral_const_mul, hcos_diff_orth, Fin.val_inj,
        mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp only [hinner, Finset.mul_sum]
  have hX_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Xc θ ^ 2 + Xs θ ^ 2) =
      2 * Real.pi * ∑ i : Fin N, x i ^ 2 := by
    simpa [Xc, Xs, add_comm] using horth_trig 0 x
  have hY_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Ys θ ^ 2 + Yc θ ^ 2) =
      2 * Real.pi * ∑ j : Fin N, y j ^ 2 := by
    simpa [Ys, Yc] using horth_trig (1 / 2) y
  have hpt_bound : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      K θ * (Ys θ * Xc θ - Yc θ * Xs θ) ≤
      4 * (Ys θ ^ 2 + Yc θ ^ 2) + 4 * (Xc θ ^ 2 + Xs θ ^ 2) := by
    intro θ hθ
    have hK8 : |K θ| ≤ 8 := sin_over_half_sum_bound N hθ.1 hθ.2
    have hprod_le : |Ys θ * Xc θ - Yc θ * Xs θ| ≤
        (1 / 2 : ℝ) * (Ys θ ^ 2 + Yc θ ^ 2 + Xc θ ^ 2 + Xs θ ^ 2) := by
      have h1 : |Ys θ * Xc θ - Yc θ * Xs θ| ≤ |Ys θ| * |Xc θ| + |Yc θ| * |Xs θ| := by
        simpa [abs_mul] using abs_sub (Ys θ * Xc θ) (Yc θ * Xs θ)
      nlinarith [sq_nonneg (|Ys θ| - |Xc θ|), sq_nonneg (|Yc θ| - |Xs θ|),
        sq_abs (Ys θ), sq_abs (Xc θ), sq_abs (Yc θ), sq_abs (Xs θ)]
    have habs_tot : K θ * (Ys θ * Xc θ - Yc θ * Xs θ) ≤
        8 * ((1 / 2 : ℝ) * (Ys θ ^ 2 + Yc θ ^ 2 + Xc θ ^ 2 + Xs θ ^ 2)) := by
      calc K θ * (Ys θ * Xc θ - Yc θ * Xs θ)
          ≤ |K θ * (Ys θ * Xc θ - Yc θ * Xs θ)| := le_abs_self _
        _ = |K θ| * |Ys θ * Xc θ - Yc θ * Xs θ| := abs_mul _ _
        _ ≤ 8 * ((1 / 2 : ℝ) * (Ys θ ^ 2 + Yc θ ^ 2 + Xc θ ^ 2 + Xs θ ^ 2)) :=
            mul_le_mul hK8 hprod_le (abs_nonneg _) (by norm_num)
    linarith [habs_tot]
  have hint_le := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    ((by fun_prop : Continuous fun θ ↦ K θ * (Ys θ * Xc θ - Yc θ * Xs θ)).intervalIntegrable
      (μ := volume) 0 (2 * Real.pi))
    ((by fun_prop : Continuous fun θ ↦
      4 * (Ys θ ^ 2 + Yc θ ^ 2) + 4 * (Xc θ ^ 2 + Xs θ ^ 2)).intervalIntegrable
      (μ := volume) 0 (2 * Real.pi)) hpt_bound
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ ↦ 4 * (Ys θ ^ 2 + Yc θ ^ 2)).intervalIntegrable
        (μ := volume) 0 (2 * Real.pi))
      ((by fun_prop : Continuous fun θ ↦ 4 * (Xc θ ^ 2 + Xs θ ^ 2)).intervalIntegrable
        (μ := volume) 0 (2 * Real.pi)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hY_int, hX_int] at hint_le
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsum_y_le : ∑ j : Fin N, y j ^ 2 ≤
      (1 / 2 : ℝ) * (∑ j : Fin N, y j ^ 2) + (1 / 2 : ℝ) * (∑ i : Fin N, x i ^ 2) := by
    calc ∑ j : Fin N, y j ^ 2
        = (1 / (16 * Real.pi)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), K θ * (Ys θ * Xc θ - Yc θ * Xs θ) := hquad
      _ ≤ (1 / (16 * Real.pi)) * (4 * (2 * Real.pi * ∑ j : Fin N, y j ^ 2) +
            4 * (2 * Real.pi * ∑ i : Fin N, x i ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (1 / 2 : ℝ) * (∑ j : Fin N, y j ^ 2) + (1 / 2 : ℝ) * (∑ i : Fin N, x i ^ 2) := by
          field_simp [hpi_pos.ne']; ring
  calc ∑ j : Fin N, (∑ i : Fin N, ((1 / 16 : ℝ) / ((j.val : ℝ) - (i.val : ℝ) + 1 / 2)) * x i) ^ 2
      = 2 * (∑ j : Fin N, y j ^ 2) - ∑ j : Fin N, y j ^ 2 := by dsimp [y]; ring
    _ ≤ 2 * ((1 / 2 : ℝ) * (∑ j : Fin N, y j ^ 2) + (1 / 2 : ℝ) * (∑ i : Fin N, x i ^ 2)) -
          ∑ j : Fin N, y j ^ 2 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hsum_y_le zero_le_two) _
    _ = ∑ i : Fin N, x i ^ 2 := by ring

/-- Union of half-open dyadic subintervals `(r/2^lvl, (r+1)/2^lvl]` indexed by `S`. -/
noncomputable def dyadicUnion (lvl : ℕ) (S : Finset (Fin (2 ^ lvl))) : Set ℝ :=
  ⋃ r ∈ S, Set.Ioc (dyadicLeft lvl r.val) (dyadicRight lvl r.val)

/-- Definitional unfolding lemma for `dyadicUnion`. -/
theorem dyadicUnion_def (lvl : ℕ) (S : Finset (Fin (2 ^ lvl))) :
    dyadicUnion lvl S = ⋃ r ∈ S, Set.Ioc (dyadicLeft lvl r.val) (dyadicRight lvl r.val) := by
  unfold dyadicUnion; rfl

/-- Measurability of `dyadicUnion`. -/
lemma measurableSet_dyadicUnion (lvl : ℕ) (S : Finset (Fin (2 ^ lvl))) :
    MeasurableSet (dyadicUnion lvl S) :=
  Finset.measurableSet_biUnion S fun _ _ ↦ measurableSet_Ioc

/-- Every `dyadicUnion` lies inside `(0, 1]`. -/
lemma dyadicUnion_subset_Ioc (lvl : ℕ) (S : Finset (Fin (2 ^ lvl))) :
    dyadicUnion lvl S ⊆ Set.Ioc (0 : ℝ) 1 := by
  intro x hx; simp only [dyadicUnion, Set.mem_iUnion, exists_prop] at hx
  rcases hx with ⟨r, _, hxr⟩
  refine ⟨lt_of_le_of_lt (by dsimp [dyadicLeft]; positivity) hxr.1, hxr.2.trans ?_⟩
  dsimp [dyadicRight]; rw [div_le_one (by positivity)]; exact Nat.cast_le.mpr r.isLt

/-- Exact `unitMeasure` of `dyadicUnion lvl S` equals `S.card / 2^lvl`. -/
lemma unitMeasure_dyadicUnion (lvl : ℕ) (S : Finset (Fin (2 ^ lvl))) :
    unitMeasure (dyadicUnion lvl S) = ENNReal.ofReal ((S.card : ℝ) / ((2 ^ lvl : ℕ) : ℝ)) := by
  have hdisj : (S : Set (Fin (2 ^ lvl))).PairwiseDisjoint fun r ↦
      Set.Ioc (dyadicLeft lvl r.val) (dyadicRight lvl r.val) := by
    intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro x hx1 hx2
    have hne_val : r₁.val ≠ r₂.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have : dyadicRight lvl r₁.val ≤ dyadicLeft lvl r₂.val := by
        dsimp [dyadicRight, dyadicLeft]; gcongr; exact Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
      linarith [hx1.2, hx2.1]
    · have : dyadicRight lvl r₂.val ≤ dyadicLeft lvl r₁.val := by
        dsimp [dyadicRight, dyadicLeft]; gcongr; exact Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
      linarith [hx2.2, hx1.1]
  rw [dyadicUnion, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
  have hterm : ∀ r ∈ S,
      unitMeasure (Set.Ioc (dyadicLeft lvl r.val) (dyadicRight lvl r.val)) =
      ENNReal.ofReal (1 / ((2 ^ lvl : ℕ) : ℝ)) := fun r _ ↦ by
    have hb1 : dyadicRight lvl r.val ≤ 1 := by
      dsimp [dyadicRight]; rw [div_le_one (by positivity)]; exact Nat.cast_le.mpr r.isLt
    rw [unitMeasure_eq_Ioc, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (by dsimp [dyadicLeft]; positivity) hb1),
      Real.volume_Ioc]
    congr 1; dsimp [dyadicRight, dyadicLeft]; push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
end Papers.arxiv_2310_02194
