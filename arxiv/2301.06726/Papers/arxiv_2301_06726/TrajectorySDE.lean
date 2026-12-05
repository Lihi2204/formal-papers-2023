module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726v2 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2301_06726.Model

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Marked Hawkes Trajectory Equations and Volterra SDE

This module formalizes the Section 3 continuous-time marked Hawkes trajectory equations and
Volterra integral representation of Sakuraba, Kurebayashi, Hisakado, and Mori
(`arXiv:2301.06726v2`, `20230501.v2.2.tex`), using standard Lean axioms.

## Main declarations

- **Trajectory & Volterra SDE (`\eqref{SDE2}`, `\eqref{nu_t}`, `\eqref{noise2}`)**:
  `HawkesNBD.hawkesJumpVec`, `HawkesNBD.markedNoiseMeasure`, `HawkesNBD.markedExcessPath`,
  `HawkesNBD.markedIntensityPath`, `HawkesNBD.integral_Icc_markedNoiseMeasure`,
  `HawkesNBD.markedExcessPath_eq_zero_of_lt`, `HawkesNBD.markedExcessPath_eq_sum_range`,
  `HawkesNBD.markedExcessPath_eq_contExcessComponent`,
  `HawkesNBD.markedExcessPath_eq_integral_markedNoiseMeasure`,
  `HawkesNBD.markedExcessPath_interjump_eq`, `HawkesNBD.hasDerivAt_markedExcessPath_lt_first`,
  `HawkesNBD.hasDerivAt_markedExcessPath_Ioo`, `HawkesNBD.tendsto_markedExcessPath_nhdsLT_jump`,
  `HawkesNBD.continuousWithinAt_markedExcessPath_Ici`, `HawkesNBD.markedExcessPath_volterra_eq`,
  `HawkesNBD.markedIntensityPath_volterra_eq`.

## Source correspondence

- `20230501.v2.2.tex` (Section 3, lines 438--465):
  `\eqref{SDE2}`, `\eqref{nu_t}`, and `\eqref{noise2}`.
-/

@[expose] public section

namespace Papers.arxiv_2301_06726.HawkesNBD

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

/-! ### Marked Hawkes trajectory equations and SDE integral representation -/

section TrajectoryAndSDE

/-- Jump-size vector `h = (n₁ m / τ₁, ..., n_K m / τ_K)` induced by an event of mark size `m`. -/
def hawkesJumpVec {K : ℕ} (nVec τVec : Fin K → ℝ) (m : ℕ) : Fin K → ℝ :=
  fun k ↦ nVec k * (m : ℝ) / τVec k

/-- Definitional unfolding of `HawkesNBD.hawkesJumpVec`. -/
theorem hawkesJumpVec_def {K : ℕ} (nVec τVec : Fin K → ℝ) (m : ℕ) :
    hawkesJumpVec nVec τVec m = fun k ↦ nVec k * (m : ℝ) / τVec k := rfl

/-- Coordinate evaluation of `HawkesNBD.hawkesJumpVec`. -/
@[simp, grind =]
theorem hawkesJumpVec_apply {K : ℕ} (nVec τVec : Fin K → ℝ) (m : ℕ) (k : Fin K) :
    hawkesJumpVec nVec τVec m k = nVec k * (m : ℝ) / τVec k := rfl

/-- Nonnegativity of `hawkesJumpVec` for nonnegative weights and memory lengths. -/
theorem hawkesJumpVec_nonneg {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (m : ℕ) (k : Fin K) :
    0 ≤ hawkesJumpVec nVec τVec m k :=
  div_nonneg (mul_nonneg (hn k) (Nat.cast_nonneg m)) (hτ k)

/-- Atomic point-process jump measure `ξ(dt) = ∑' i, m_i * δ_{t_i}(dt)`. -/
def markedNoiseMeasure (t : ℕ → ℝ) (m : ℕ → ℕ) : Measure ℝ :=
  Measure.sum fun i : ℕ ↦ (m i : ℝ≥0∞) • Measure.dirac (t i)

/-- Definitional unfolding of `HawkesNBD.markedNoiseMeasure`. -/
theorem markedNoiseMeasure_def (t : ℕ → ℝ) (m : ℕ → ℕ) :
    markedNoiseMeasure t m = Measure.sum fun i : ℕ ↦ (m i : ℝ≥0∞) • Measure.dirac (t i) := rfl

private lemma exists_gt_of_tendsto {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop) (s : ℝ) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → s < t i :=
  eventually_atTop.mp (ht_top.eventually_gt_atTop s)

/-- Integration against `markedNoiseMeasure t m` on `[0, s]`. -/
theorem integral_Icc_markedNoiseMeasure {t : ℕ → ℝ} (ht0 : 0 ≤ t 0) (ht_mono : StrictMono t)
    (ht_top : Tendsto t atTop atTop) (m : ℕ → ℕ) (s : ℝ) (φ : ℝ → ℝ) :
    ∫ u in Set.Icc 0 s, φ u ∂markedNoiseMeasure t m =
      ∑' i : ℕ, if t i ≤ s then (m i : ℝ) * φ (t i) else 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_gt_of_tendsto ht_top s
  have ht_ge0 (i : ℕ) : 0 ≤ t i := ht0.trans (ht_mono.monotone (Nat.zero_le i))
  have hrest : (markedNoiseMeasure t m).restrict (Set.Icc 0 s) =
      Measure.sum fun i : ℕ ↦ (if t i ≤ s then (m i : ℝ≥0∞) else 0) • Measure.dirac (t i) := by
    rw [markedNoiseMeasure_def, Measure.restrict_sum_of_countable]
    refine congrArg Measure.sum (funext fun i ↦ ?_)
    rw [Measure.restrict_smul, restrict_dirac (a := t i) (s := Set.Icc 0 s)]
    by_cases his : t i ≤ s
    · rw [ite_eq_left ⟨ht_ge0 i, his⟩, ite_eq_left his]
    · rw [ite_eq_right fun h ↦ his h.2, ite_eq_right his, zero_smul, smul_zero]
  have hfin : Summable fun i : ℕ ↦ (if t i ≤ s then (m i : ℝ≥0∞) else 0).toReal * ‖φ (t i)‖ :=
    summable_of_ne_finset_zero (s := Finset.range N) fun i hi ↦ by
      simp [not_le.mpr (hN i (not_lt.mp (Finset.mem_range.not.mp hi)))]
  rw [hrest, integral_sum_dirac_eq_tsum (fun i ↦ by split_ifs <;> simp) hfin]
  exact tsum_congr fun i ↦ by by_cases his : t i ≤ s <;> simp [his]

/-- Finite-time marked Hawkes excess intensity path `ẑ_k(s)`. -/
def markedExcessPath {K : ℕ} (nVec τVec : Fin K → ℝ) (t : ℕ → ℝ) (m : ℕ → ℕ)
    (s : ℝ) (k : Fin K) : ℝ :=
  ∑' i : ℕ, if t i ≤ s then
    (nVec k / τVec k) * Real.exp (-(s - t i) / τVec k) * (m i : ℝ) else 0

/-- Definitional unfolding of `HawkesNBD.markedExcessPath`. -/
theorem markedExcessPath_def {K : ℕ} (nVec τVec : Fin K → ℝ) (t : ℕ → ℝ) (m : ℕ → ℕ)
    (s : ℝ) (k : Fin K) :
    markedExcessPath nVec τVec t m s k =
      ∑' i : ℕ, if t i ≤ s then
        (nVec k / τVec k) * Real.exp (-(s - t i) / τVec k) * (m i : ℝ) else 0 := rfl

/-- Nonnegativity of `markedExcessPath` when weights and memory lengths are nonnegative. -/
theorem markedExcessPath_nonneg {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (t : ℕ → ℝ) (m : ℕ → ℕ)
    (s : ℝ) (k : Fin K) : 0 ≤ markedExcessPath nVec τVec t m s k :=
  tsum_nonneg fun _ ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (div_nonneg (hn k) (hτ k)) (Real.exp_pos _).le)
        (Nat.cast_nonneg _)
    · exact le_rfl

/-- Before the first jump `t 0`, `markedExcessPath` vanishes identically. -/
theorem markedExcessPath_eq_zero_of_lt {K : ℕ} (nVec τVec : Fin K → ℝ) {t : ℕ → ℝ}
    (ht_mono : Monotone t) (m : ℕ → ℕ) {s : ℝ} (hs : s < t 0) (k : Fin K) :
    markedExcessPath nVec τVec t m s k = 0 := by
  rw [markedExcessPath_def, tsum_congr fun i ↦ ite_eq_right fun h ↦
    (h.trans_lt hs).not_ge (ht_mono (Nat.zero_le i)), tsum_zero]

/-- Between jump times `t i ≤ s < t (i + 1)`, `markedExcessPath` reduces to `Finset.range (i + 1)`.
-/
theorem markedExcessPath_eq_sum_range {K : ℕ} (nVec τVec : Fin K → ℝ) {t : ℕ → ℝ}
    (ht_mono : StrictMono t) (m : ℕ → ℕ) {i : ℕ} {s : ℝ} (hs_ge : t i ≤ s)
    (hs_lt : s < t (i + 1)) (k : Fin K) :
    markedExcessPath nVec τVec t m s k =
      ∑ j ∈ Finset.range (i + 1),
        (nVec k / τVec k) * Real.exp (-(s - t j) / τVec k) * (m j : ℝ) := by
  rw [markedExcessPath_def, tsum_eq_sum (s := Finset.range (i + 1))]
  · exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left
      ((ht_mono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hs_ge)
  · exact fun j hj ↦ ite_eq_right fun h ↦
      (h.trans_lt hs_lt).not_ge (ht_mono.monotone (not_lt.mp (Finset.mem_range.not.mp hj)))

/-- Agreement between `markedExcessPath` on `[t i, t (i + 1))` and `contExcessComponent`. -/
theorem markedExcessPath_eq_contExcessComponent {K : ℕ} (nVec τVec : Fin K → ℝ) {t : ℕ → ℝ}
    (ht_mono : StrictMono t) (m : ℕ → ℕ) {i : ℕ} {s : ℝ} (hs_ge : t i ≤ s)
    (hs_lt : s < t (i + 1)) (k : Fin K) :
    markedExcessPath nVec τVec t m s k =
      contExcessComponent nVec τVec (fun j : Fin (i + 1) ↦ t j)
        (fun j : Fin (i + 1) ↦ m j) s k := by
  rw [markedExcessPath_eq_sum_range nVec τVec ht_mono m hs_ge hs_lt k,
    contExcessComponent_def, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [contExpKernel_def]; ring

/-- Formal integral solution `ẑ_k(s) = (n_k / τ_k) * ∫ u in [0, s], exp (-(s - u) / τ_k) dξ(u)`.
-/
theorem markedExcessPath_eq_integral_markedNoiseMeasure {K : ℕ} (nVec τVec : Fin K → ℝ)
    {t : ℕ → ℝ} (ht0 : 0 ≤ t 0) (ht_mono : StrictMono t) (ht_top : Tendsto t atTop atTop)
    (m : ℕ → ℕ) (s : ℝ) (k : Fin K) :
    markedExcessPath nVec τVec t m s k =
      (nVec k / τVec k) *
        ∫ u in Set.Icc 0 s, Real.exp (-(s - u) / τVec k) ∂markedNoiseMeasure t m := by
  rw [integral_Icc_markedNoiseMeasure ht0 ht_mono ht_top m s, markedExcessPath_def, ← tsum_mul_left]
  exact tsum_congr fun i ↦ by split_ifs <;> ring

/-- Exponential relaxation `ẑ_k(s) = ẑ_k(t_i) * exp (-(s - t_i) / τ_k)` on `[t_i, t_{i+1})`. -/
theorem markedExcessPath_interjump_eq {K : ℕ} (nVec τVec : Fin K → ℝ) {t : ℕ → ℝ}
    (ht_mono : StrictMono t) (m : ℕ → ℕ) {i : ℕ} {s : ℝ} (hs_ge : t i ≤ s)
    (hs_lt : s < t (i + 1)) (k : Fin K) :
    markedExcessPath nVec τVec t m s k =
      markedExcessPath nVec τVec t m (t i) k * Real.exp (-(s - t i) / τVec k) := by
  rw [markedExcessPath_eq_sum_range nVec τVec ht_mono m hs_ge hs_lt k,
    markedExcessPath_eq_sum_range nVec τVec ht_mono m le_rfl (ht_mono (Nat.lt_succ_self i)) k,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : Real.exp (-(t i - t j) / τVec k) * Real.exp (-(s - t i) / τVec k) =
      Real.exp (-(s - t j) / τVec k) := by rw [← Real.exp_add]; congr 1; ring
  rw [← hexp]; ring

/-- Before `t 0`, `markedExcessPath` satisfies `ẑ_k'(s) = -ẑ_k(s) / τ_k = 0`. -/
theorem hasDerivAt_markedExcessPath_lt_first {K : ℕ} (nVec τVec : Fin K → ℝ) {t : ℕ → ℝ}
    (ht_mono : Monotone t) (m : ℕ → ℕ) {s : ℝ} (hs : s < t 0) (k : Fin K) :
    HasDerivAt (fun u ↦ markedExcessPath nVec τVec t m u k)
      (-markedExcessPath nVec τVec t m s k / τVec k) s := by
  rw [markedExcessPath_eq_zero_of_lt nVec τVec ht_mono m hs k, neg_zero, zero_div]
  exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Iio.mem_nhds hs) fun u hu ↦
      markedExcessPath_eq_zero_of_lt nVec τVec ht_mono m hu k)

/-- On `(t_i, t_{i+1})`, `markedExcessPath` satisfies `ẑ_k'(s) = -ẑ_k(s) / τ_k`. -/
theorem hasDerivAt_markedExcessPath_Ioo {K : ℕ} (nVec τVec : Fin K → ℝ) {t : ℕ → ℝ}
    (ht_mono : StrictMono t) (m : ℕ → ℕ) {i : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (t i) (t (i + 1)))
    {k : Fin K} (hτ : τVec k ≠ 0) :
    HasDerivAt (fun u ↦ markedExcessPath nVec τVec t m u k)
      (-markedExcessPath nVec τVec t m s k / τVec k) s := by
  have hev : (fun u ↦ markedExcessPath nVec τVec t m u k) =ᶠ[𝓝 s]
      fun u ↦ markedExcessPath nVec τVec t m (t i) k * Real.exp (-(u - t i) / τVec k) :=
    Eventually.mono (isOpen_Ioo.mem_nhds hs) fun u hu ↦
      markedExcessPath_interjump_eq nVec τVec ht_mono m hu.1.le hu.2 k
  have harg : HasDerivAt (fun u : ℝ ↦ -(u - t i) / τVec k) (-1 / τVec k) s :=
    (((hasDerivAt_id s).sub_const (t i)).neg.div_const (τVec k)).congr_deriv (by ring)
  refine ((harg.exp).const_mul (markedExcessPath nVec τVec t m (t i) k)).congr_of_eventuallyEq
    hev |>.congr_deriv ?_
  rw [markedExcessPath_interjump_eq nVec τVec ht_mono m hs.1.le hs.2 k]; field_simp [hτ]

/-- Left-hand limit and exact jump increment `n_k * m_i / τ_k` at every jump time `t_i`. -/
theorem tendsto_markedExcessPath_nhdsLT_jump {K : ℕ} (nVec τVec : Fin K → ℝ) {t : ℕ → ℝ}
    (ht_mono : StrictMono t) (m : ℕ → ℕ) (i : ℕ) (k : Fin K) :
    Tendsto (fun u ↦ markedExcessPath nVec τVec t m u k) (𝓝[<] t i)
      (𝓝 (markedExcessPath nVec τVec t m (t i) k - hawkesJumpVec nVec τVec (m i) k)) := by
  cases i with
  | zero =>
    rw [markedExcessPath_eq_sum_range nVec τVec ht_mono m le_rfl (ht_mono zero_lt_one) k,
      Finset.sum_range_one, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one,
      hawkesJumpVec_apply, show (nVec k / τVec k) * (m 0 : ℝ) - nVec k * (m 0 : ℝ) / τVec k = 0
        by ring]
    exact tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun u hu ↦
      (markedExcessPath_eq_zero_of_lt nVec τVec ht_mono.monotone m hu k).symm)
  | succ i =>
    let p := fun u : ℝ ↦ ∑ j ∈ Finset.range (i + 1),
      (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) * (m j : ℝ)
    have hp_eq : p (t (i + 1)) = markedExcessPath nVec τVec t m (t (i + 1)) k -
        hawkesJumpVec nVec τVec (m (i + 1)) k := by
      rw [markedExcessPath_eq_sum_range nVec τVec ht_mono m (i := i + 1) le_rfl
        (ht_mono (Nat.lt_succ_self (i + 1))) k, Finset.sum_range_succ, sub_self, neg_zero, zero_div,
        Real.exp_zero, mul_one, hawkesJumpVec_apply]
      dsimp only [p]; ring
    rw [← hp_eq]
    refine ((by fun_prop : Continuous p).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (ht_mono (Nat.lt_succ_self i))] with u hu
    exact (markedExcessPath_eq_sum_range nVec τVec ht_mono m hu.1.le hu.2 k).symm

private lemma exists_jump_interval {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop) (s : ℝ) :
    s < t 0 ∨ ∃ i : ℕ, t i ≤ s ∧ s < t (i + 1) := by
  by_cases hs0 : s < t 0
  · exact Or.inl hs0
  · right; push Not at hs0
    obtain ⟨N, hN⟩ := exists_gt_of_tendsto ht_top s
    have hfind : ∃ i : ℕ, s < t (i + 1) := ⟨N, hN (N + 1) (Nat.le_succ N)⟩
    classical
    refine ⟨Nat.find hfind, ?_, Nat.find_spec hfind⟩
    cases h_eq : Nat.find hfind with
    | zero => exact hs0
    | succ j' => exact not_lt.mp (Nat.find_min hfind (by rw [h_eq]; exact Nat.lt_succ_self j'))

/-- Right-continuity of `markedExcessPath` at every time `s : ℝ`. -/
theorem continuousWithinAt_markedExcessPath_Ici {K : ℕ} (nVec τVec : Fin K → ℝ) {t : ℕ → ℝ}
    (ht_mono : StrictMono t) (ht_top : Tendsto t atTop atTop) (m : ℕ → ℕ)
    (s : ℝ) (k : Fin K) :
    ContinuousWithinAt (fun u ↦ markedExcessPath nVec τVec t m u k) (Set.Ici s) s := by
  rcases exists_jump_interval ht_top s with hs0 | ⟨i, hsi, hs_lt⟩
  · exact continuousWithinAt_const.congr_of_eventuallyEq
      (Eventually.mono (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hs0)) fun u hu ↦
        markedExcessPath_eq_zero_of_lt nVec τVec ht_mono.monotone m hu k)
      (markedExcessPath_eq_zero_of_lt nVec τVec ht_mono.monotone m hs0 k)
  · let p := fun u : ℝ ↦ ∑ j ∈ Finset.range (i + 1),
      (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) * (m j : ℝ)
    refine (by fun_prop : Continuous p).continuousWithinAt.congr_of_eventuallyEq
      (Eventually.mono (inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hs_lt)))
        fun u hu ↦ markedExcessPath_eq_sum_range nVec τVec ht_mono m (hsi.trans hu.1) hu.2 k)
      (markedExcessPath_eq_sum_range nVec τVec ht_mono m hsi hs_lt k)

private lemma intervalIntegrable_markedExcessPath_term {K : ℕ} (nVec τVec : Fin K → ℝ)
    (t : ℕ → ℝ) (m : ℕ → ℕ) (k : Fin K) {a b : ℝ} (hab : a ≤ b) (j : ℕ) (htj : a ≤ t j) :
    IntervalIntegrable (fun u ↦ if t j ≤ u then
      (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) * (m j : ℝ) else 0) volume a b := by
  let g : ℝ → ℝ := fun u ↦ (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) * (m j : ℝ)
  have hzero_on {c d : ℝ} (hcd : c ≤ d) (hdt : d ≤ t j) :
      IntervalIntegrable (fun u ↦ if t j ≤ u then g u else 0) volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    refine Integrable.congr (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (t j))] with u hu hne
    exact (ite_eq_right fun h ↦ absurd h (not_le.mpr (lt_of_le_of_ne (hu.2.trans hdt) hne))).symm
  by_cases hbj : b ≤ t j
  · exact hzero_on hab hbj
  · push Not at hbj
    refine (hzero_on htj le_rfl).trans ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbj.le]
    exact Integrable.congr ((by fun_prop : Continuous g).intervalIntegrable (t j) b).1
      (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun u hu ↦ (ite_eq_left hu.1.le).symm)

private lemma integral_markedExcessPath_term {K : ℕ} (nVec τVec : Fin K → ℝ)
    (t : ℕ → ℝ) (m : ℕ → ℕ) {k : Fin K} (hτ : τVec k ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (j : ℕ) (htj0 : 0 ≤ t j) :
    -(1 / τVec k) * (∫ u in (0 : ℝ)..s, if t j ≤ u then
        (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) * (m j : ℝ) else 0) =
      (if t j ≤ s then (nVec k / τVec k) * Real.exp (-(s - t j) / τVec k) * (m j : ℝ) else 0) -
        (if t j ≤ s then hawkesJumpVec nVec τVec (m j) k else 0) := by
  let g : ℝ → ℝ := fun u ↦ (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) * (m j : ℝ)
  let G : ℝ → ℝ := fun u ↦ -nVec k * Real.exp (-(u - t j) / τVec k) * (m j : ℝ)
  have hG_deriv : ∀ u ∈ Set.uIcc (t j) s, HasDerivAt G (g u) u := fun u _ ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ -(x - t j) / τVec k) (-1 / τVec k) u :=
      (((hasDerivAt_id u).sub_const (t j)).neg.div_const (τVec k)).congr_deriv (by ring)
    refine ((harg.exp).const_mul (-nVec k * (m j : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only [G]; ring) |>.congr_deriv ?_
    dsimp only [g]; field_simp [hτ]
  by_cases hjs : t j ≤ s
  · have h0j : (∫ u in (0 : ℝ)..t j, if t j ≤ u then g u else 0) = 0 := by
      rw [intervalIntegral.integral_of_le htj0]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [(volume : Measure ℝ).ae_ne (t j)] with u hne hu
      exact ite_eq_right fun h ↦ absurd h (not_le.mpr (lt_of_le_of_ne hu.2 hne))
    have hjs_eq : (∫ u in t j..s, if t j ≤ u then g u else 0) = ∫ u in t j..s, g u := by
      rw [intervalIntegral.integral_of_le hjs, intervalIntegral.integral_of_le hjs]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ite_eq_left hu.1.le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_markedExcessPath_term nVec τVec t m k htj0 j htj0)
      (intervalIntegrable_markedExcessPath_term nVec τVec t m k hjs j le_rfl)
    rw [← hsplit, h0j, zero_add, hjs_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      ((by fun_prop : Continuous g).intervalIntegrable (t j) s)]
    simp only [G, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, hawkesJumpVec_apply]
    rw [ite_eq_left hjs, ite_eq_left hjs]; field_simp [hτ]; ring
  · have hzero : (∫ u in (0 : ℝ)..s, if t j ≤ u then g u else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hs]
      exact setIntegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun u hu ↦
        ite_eq_right fun h ↦ hjs (h.trans hu.2))
    rw [hzero, mul_zero, ite_eq_right hjs, ite_eq_right hjs, sub_zero]

/-- Exact Volterra integral equation `\eqref{SDE2}` satisfied by `markedExcessPath`. -/
theorem markedExcessPath_volterra_eq {K : ℕ} (nVec τVec : Fin K → ℝ) {t : ℕ → ℝ}
    (ht0 : 0 < t 0) (ht_mono : StrictMono t) (ht_top : Tendsto t atTop atTop)
    (m : ℕ → ℕ) {s : ℝ} (hs : 0 ≤ s) {k : Fin K} (hτ : τVec k ≠ 0) :
    IntervalIntegrable (fun u ↦ markedExcessPath nVec τVec t m u k) volume 0 s ∧
      markedExcessPath nVec τVec t m s k =
        -(1 / τVec k) * (∫ u in (0 : ℝ)..s, markedExcessPath nVec τVec t m u k) +
          ∑' i : ℕ, if t i ≤ s then hawkesJumpVec nVec τVec (m i) k else 0 := by
  obtain ⟨N, hN⟩ := exists_gt_of_tendsto ht_top s
  have ht_ge0 (j : ℕ) : 0 ≤ t j := ht0.le.trans (ht_mono.monotone (Nat.zero_le j))
  have hsum_eq : ∀ u ∈ Set.uIcc (0 : ℝ) s,
      markedExcessPath nVec τVec t m u k = ∑ j ∈ Finset.range N, if t j ≤ u then
        (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) * (m j : ℝ) else 0 := fun u hu ↦ by
    rw [Set.uIcc_of_le hs] at hu
    rw [markedExcessPath_def, tsum_eq_sum (s := Finset.range N)]
    exact fun j hj ↦ ite_eq_right fun h ↦
      absurd (h.trans hu.2) (not_le.mpr (hN j (not_lt.mp (Finset.mem_range.not.mp hj))))
  have hterm_int : ∀ j ∈ Finset.range N, IntervalIntegrable (fun u ↦ if t j ≤ u then
      (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) * (m j : ℝ) else 0) volume 0 s :=
    fun j _ ↦ intervalIntegrable_markedExcessPath_term nVec τVec t m k hs j (ht_ge0 j)
  refine ⟨((IntervalIntegrable.sum (Finset.range N) hterm_int).congr
      (fun u _ ↦ Finset.sum_apply u (Finset.range N) _)).congr fun u hu ↦ by
        rw [Set.uIoc_of_le hs] at hu
        exact (hsum_eq u ((Set.uIcc_of_le hs).symm ▸ ⟨hu.1.le, hu.2⟩)).symm, ?_⟩
  rw [intervalIntegral.integral_congr hsum_eq, intervalIntegral.integral_finsetSum hterm_int,
    tsum_eq_sum (s := Finset.range N) fun j hj ↦ ite_eq_right fun h ↦
      absurd h (not_le.mpr (hN j (not_lt.mp (Finset.mem_range.not.mp hj)))),
    Finset.mul_sum, hsum_eq s Set.right_mem_uIcc]
  have hterm_id : ∑ j ∈ Finset.range N, -(1 / τVec k) * (∫ u in (0 : ℝ)..s,
      if t j ≤ u then (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) * (m j : ℝ) else 0) =
      ∑ j ∈ Finset.range N,
        ((if t j ≤ s then (nVec k / τVec k) * Real.exp (-(s - t j) / τVec k) * (m j : ℝ) else 0) -
         (if t j ≤ s then hawkesJumpVec nVec τVec (m j) k else 0)) :=
    Finset.sum_congr rfl fun j _ ↦ integral_markedExcessPath_term nVec τVec t m hτ hs j (ht_ge0 j)
  rw [hterm_id, Finset.sum_sub_distrib]; ring

/-- Continuous-time total state-dependent intensity path `\eqref{nu_t}`:
`λ̂(s) = ν₀ + ∑ k, ẑ_k(s)`. -/
def markedIntensityPath {K : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ) (t : ℕ → ℝ) (m : ℕ → ℕ)
    (s : ℝ) : ℝ := ν₀ + ∑ k : Fin K, markedExcessPath nVec τVec t m s k

/-- Definitional unfolding of `HawkesNBD.markedIntensityPath`. -/
theorem markedIntensityPath_def {K : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ) (t : ℕ → ℝ)
    (m : ℕ → ℕ) (s : ℝ) :
    markedIntensityPath ν₀ nVec τVec t m s =
      ν₀ + ∑ k : Fin K, markedExcessPath nVec τVec t m s k := rfl

/-- Agreement between `markedIntensityPath` on `[t i, t (i + 1))` and `contIntensity`. -/
theorem markedIntensityPath_eq_contIntensity {K : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ)
    {t : ℕ → ℝ} (ht_mono : StrictMono t) (m : ℕ → ℕ) {i : ℕ} {s : ℝ} (hs_ge : t i ≤ s)
    (hs_lt : s < t (i + 1)) :
    markedIntensityPath ν₀ nVec τVec t m s =
      contIntensity ν₀ nVec τVec (fun j : Fin (i + 1) ↦ t j)
        (fun j : Fin (i + 1) ↦ m j) s := by
  rw [markedIntensityPath_def, contIntensity_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦
    markedExcessPath_eq_contExcessComponent nVec τVec ht_mono m hs_ge hs_lt k

/-- Volterra integral representation of the total intensity `\eqref{nu_t}`. -/
theorem markedIntensityPath_volterra_eq {K : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ)
    {t : ℕ → ℝ} (ht0 : 0 < t 0) (ht_mono : StrictMono t) (ht_top : Tendsto t atTop atTop)
    (m : ℕ → ℕ) {s : ℝ} (hs : 0 ≤ s) (hτ : ∀ k, τVec k ≠ 0) :
    markedIntensityPath ν₀ nVec τVec t m s =
      ν₀ - (∑ k : Fin K, (1 / τVec k) * ∫ u in (0 : ℝ)..s, markedExcessPath nVec τVec t m u k) +
        ∑ k : Fin K, ∑' i : ℕ, if t i ≤ s then hawkesJumpVec nVec τVec (m i) k else 0 := by
  rw [markedIntensityPath_def]
  have hsum : ∑ k : Fin K, markedExcessPath nVec τVec t m s k =
      ∑ k : Fin K, (-(1 / τVec k) * (∫ u in (0 : ℝ)..s, markedExcessPath nVec τVec t m u k) +
        ∑' i : ℕ, if t i ≤ s then hawkesJumpVec nVec τVec (m i) k else 0) :=
    Finset.sum_congr rfl fun k _ ↦
      (markedExcessPath_volterra_eq nVec τVec ht0 ht_mono ht_top m hs (hτ k)).2
  rw [hsum, Finset.sum_add_distrib]; simp_rw [neg_mul, Finset.sum_neg_distrib]; ring

end TrajectoryAndSDE

end

end Papers.arxiv_2301_06726.HawkesNBD
