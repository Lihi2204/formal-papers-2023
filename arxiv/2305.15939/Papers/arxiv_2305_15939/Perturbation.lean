module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ambre Chabert, "Weakly turbulent solution
   to Schr\"odinger equation on the two-dimensional torus with real potential decaying at
   infinity", arXiv:2305.15939 (v2), https://arxiv.org/abs/2305.15939 (DOI:
   https://doi.org/10.2140/apde.2025.18.2061). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15939.GrowthAsymptotics
public import Papers.arxiv_2305_15939.ResonantSolution

import PaperLib.Analysis.Sobolev.PeriodicBox.Schrodinger
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Perturbative Fourier System, Oscillatory Forcing, and Truncated Backward Volterra Solutions

This module formalizes Sections 4.1–4.2 and the Banach Volterra fixed-point construction of
Section 4.3 of `main.tex`:

1. Tame Peetre-type Sobolev weight estimates (`sobolevWeight_add_le_tame`) and the backward
   integral Grönwall inequality (`le_add_integral_exp_of_backward_gronwall`).
2. The non-resonant forcing `pertForcing` (`(\mathcal{FS}) - (\mathcal{RFS})` on `resA`) and
   weighted oscillatory forcing integral bounds
   (`exists_tsum_sobolevWeight_integral_pertForcing_le`).
3. Truncated backward perturbations `pertTrunc N` vanishing on `[stageTime N, ∞)` via strongly
   continuous Banach Volterra fixed points in weighted $\ell^1(\mathbb{Z}^2, \mathbb{C})$, together
   with backward integral and pointwise ODE characterizations (`exists_lp_sobolevWeight_pertTrunc`,
   `pertTrunc_eq_neg_integral`, `hasDerivAt_pertTrunc`).

## Main declarations

* Tame Sobolev weights & backward Grönwall:
  `Papers.arxiv_2305_15939.sobolevWeight_add_le_tame`,
  `Papers.arxiv_2305_15939.sobolevWeight_resL_le`,
  `Papers.arxiv_2305_15939.sobolevWeight_activeMode_shift_le`,
  `Papers.arxiv_2305_15939.le_add_integral_exp_of_backward_gronwall`.
* Non-resonant forcing & oscillatory bounds:
  `Papers.arxiv_2305_15939.continuous_potV`,
  `Papers.arxiv_2305_15939.potV_eq_zero_of_nonpos`,
  `Papers.arxiv_2305_15939.pertForcing`,
  `Papers.arxiv_2305_15939.pertForcing_eq_of_subset`,
  `Papers.arxiv_2305_15939.pertForcing_eq_zero_of_nonpos`,
  `Papers.arxiv_2305_15939.continuous_pertForcing`,
  `Papers.arxiv_2305_15939.hasDerivAt_resA_add_pertForcing`,
  `Papers.arxiv_2305_15939.exists_tsum_sobolevWeight_integral_pertForcing_le`.
* Truncated backward perturbations:
  `Papers.arxiv_2305_15939.exists_pertTruncLP`,
  `Papers.arxiv_2305_15939.pertTruncLP`,
  `Papers.arxiv_2305_15939.pertTrunc`,
  `Papers.arxiv_2305_15939.continuous_pertTruncLP`,
  `Papers.arxiv_2305_15939.continuous_pertTrunc`,
  `Papers.arxiv_2305_15939.pertTrunc_eq_zero_of_stageTime_le`,
  `Papers.arxiv_2305_15939.pertTrunc_stageTime`,
  `Papers.arxiv_2305_15939.pertTrunc_eq_of_nonpos`,
  `Papers.arxiv_2305_15939.exists_lp_sobolevWeight_pertTrunc`,
  `Papers.arxiv_2305_15939.pertTrunc_eq_neg_integral`,
  `Papers.arxiv_2305_15939.hasDerivAt_pertTrunc`,
  `Papers.arxiv_2305_15939.hasDerivAt_pertTrunc_of_stageTime_le`,
  `Papers.arxiv_2305_15939.differentiable_pertTrunc`.

## Source correspondence

* `main.tex`:
  * Sec. 4.1 perturbative ansatz $b_n = a_n + c_n$, equation `\label{eqpert}`, and backward
    truncation $c^N$ with $c^N(T_N) = 0$ (ll. 781–826).
  * Sec. 4.2 non-resonant forcing bounds via active-mode localization and oscillatory integrals
    (ll. 828–890).
  * Sec. 4.3 weighted $\ell^1_r$ Volterra existence and lifting of $c^N$ (ll. 892–918).

## Formalization Notes

* **Erratum 3a (`main.tex`, l. 839)**: $T_n$ stands for the truncation horizon $T_N$
  (`stageTime N`).
* **Erratum 3b (`main.tex`, l. 830)**: the active support of $a_m(\sigma) r_k(\sigma)$ is repaired
  via `activeModeFinset k` (`card ≤ 6`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_15939

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Tame Sobolev Weight Bounds and Backward Integral Grönwall -/

/-- Tame Peetre-type inequality for `PeriodicBox.sobolevWeight torusLen r` (`0 ≤ r`):
`sobolevWeight r (a + b) ≤ 2 ^ r * (sobolevWeight r a + sobolevWeight r b)`. -/
theorem sobolevWeight_add_le_tame {r : ℝ} (hr : 0 ≤ r) (a b : Fin 2 → ℤ) :
    PeriodicBox.sobolevWeight torusLen r (a + b) ≤
      (2 : ℝ) ^ r * (PeriodicBox.sobolevWeight torusLen r a +
        PeriodicBox.sobolevWeight torusLen r b) := by
  let A : ℝ := 1 + PeriodicBox.freqSq torusLen a
  let B : ℝ := 1 + PeriodicBox.freqSq torusLen b
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg torusLen a)
  have hsum : PeriodicBox.freqSq torusLen (a + b) ≤
      2 * PeriodicBox.freqSq torusLen a + 2 * PeriodicBox.freqSq torusLen b := by
    rw [PeriodicBox.freqSq_def, PeriodicBox.freqSq_def, PeriodicBox.freqSq_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [PeriodicBox.freq_add]
    nlinarith [sq_nonneg (PeriodicBox.freq torusLen a j - PeriodicBox.freq torusLen b j)]
  have hmax : 1 + PeriodicBox.freqSq torusLen (a + b) ≤ 4 * max A B := by
    have hAM : A ≤ max A B := le_max_left A B
    have hBM : B ≤ max A B := le_max_right A B
    dsimp only [A, B] at hAM hBM; linarith
  have h4 : (4 : ℝ) ^ (r / 2) = (2 : ℝ) ^ r := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]; ring_nf
  have hrpow : PeriodicBox.sobolevWeight torusLen r (a + b) ≤
      (2 : ℝ) ^ r * (max A B) ^ (r / 2) := by
    rw [PeriodicBox.sobolevWeight_def, ← h4,
      ← Real.mul_rpow (by positivity) (zero_le_one.trans (hA1.trans (le_max_left A B)))]
    exact Real.rpow_le_rpow
      (zero_le_one.trans (le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg torusLen (a + b))))
      hmax (by positivity)
  refine hrpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total A B with hab | hba
  · rw [max_eq_right hab, ← PeriodicBox.sobolevWeight_def]
    exact le_add_of_nonneg_left (PeriodicBox.sobolevWeight_nonneg torusLen r a)
  · rw [max_eq_left hba, ← PeriodicBox.sobolevWeight_def]
    exact le_add_of_nonneg_right (PeriodicBox.sobolevWeight_nonneg torusLen r b)

private lemma sobolevWeight_le_of_normZ_le {r B : ℝ} (hr : 0 ≤ r) (hB : 1 ≤ B)
    {u : Fin 2 → ℤ} (hu : normZ u ≤ B) :
    PeriodicBox.sobolevWeight torusLen r u ≤ (2 * B) ^ r := by
  have hsq : 1 + PeriodicBox.freqSq torusLen u ≤ (2 * B) ^ (2 : ℝ) := by
    rw [freqSq_torusLen, ← normZ_sq, Real.rpow_two]; nlinarith [normZ_nonneg u]
  calc PeriodicBox.sobolevWeight torusLen r u
      ≤ ((2 * B) ^ (2 : ℝ)) ^ (r / 2) := by
        rw [PeriodicBox.sobolevWeight_def]
        exact Real.rpow_le_rpow
          (zero_le_one.trans (le_add_of_nonneg_right (PeriodicBox.freqSq_nonneg torusLen u)))
          hsq (by positivity)
    _ = (2 * B) ^ r := by rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * B)]; ring_nf

/-- Polynomial bound on `PeriodicBox.sobolevWeight torusLen r` at `resL k` and `resL (k + 1)` in
terms of `(normZ (resL k)) ^ (2 * r)`. -/
theorem sobolevWeight_resL_le {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    PeriodicBox.sobolevWeight torusLen r (resL k) ≤
      (60 : ℝ) ^ r * (normZ (resL k)) ^ (2 * r) ∧
    PeriodicBox.sobolevWeight torusLen r (resL (k + 1)) ≤
      (60 : ℝ) ^ r * (normZ (resL k)) ^ (2 * r) := by
  let L := normZ (resL k)
  have hL20 : (20 : ℝ) ≤ L := normZ_resL_ge_twenty k
  have hB1 : 1 ≤ 30 * L ^ 2 := by nlinarith
  have hrhs : (2 * (30 * L ^ 2)) ^ r = (60 : ℝ) ^ r * L ^ (2 * r) := by
    rw [show 2 * (30 * L ^ 2) = 60 * L ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith : 0 ≤ L)]
  exact ⟨(sobolevWeight_le_of_normZ_le hr hB1 (by nlinarith : L ≤ 30 * L ^ 2)).trans_eq hrhs,
    (sobolevWeight_le_of_normZ_le hr hB1 (normZ_resL_succ_le_sq k)).trans_eq hrhs⟩

private lemma normZ_le_of_mem_activeModeFinset {k : ℕ} {m : Fin 2 → ℤ}
    (hm : m ∈ activeModeFinset k) : normZ m ≤ 60 * (normZ (resL k)) ^ 2 := by
  have hL20 : (20 : ℝ) ≤ normZ (resL k) := normZ_resL_ge_twenty k
  have hk0 := normZ_resM_le_normZ_resL k
  have hk1 := normZ_resM_succ_le_two_mul_normZ_resL k
  have hk2 : normZ (resM (k + 2)) ≤ 60 * (normZ (resL k)) ^ 2 := by
    linarith [normZ_resM_succ_le_two_mul_normZ_resL (k + 1), normZ_resL_succ_le_sq k]
  rcases mem_activeModeFinset_iff.mp hm with hE | ⟨hk_ne, rfl⟩
  · rcases mem_finsetE_iff.mp hE with rfl | rfl | rfl | rfl | rfl
    · nlinarith
    · rw [normZ_resM_sub_resL]; nlinarith
    · nlinarith
    · rw [normZ_resM_sub_resL]; exact hk2
    · exact hk2
  · rw [normZ_resM_sub_resL, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne)]; nlinarith

/-- Uniform Sobolev weight bound on shifted active modes `n ∈ {m + resL k, m - resL k}` for
`m ∈ activeModeFinset k`. -/
theorem sobolevWeight_activeMode_shift_le {r : ℝ} (hr : 0 ≤ r) {k : ℕ} {m n : Fin 2 → ℤ}
    (hm : m ∈ activeModeFinset k) (hn : n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ))) :
    PeriodicBox.sobolevWeight torusLen r n ≤
      2 * (240 : ℝ) ^ r * (normZ (resL k)) ^ (2 * r) := by
  let L := normZ (resL k)
  have hL20 : (20 : ℝ) ≤ L := normZ_resL_ge_twenty k
  have hB1 : 1 ≤ 60 * L ^ 2 := by nlinarith
  have hrhs : (2 * (60 * L ^ 2)) ^ r = (120 : ℝ) ^ r * L ^ (2 * r) := by
    rw [show 2 * (60 * L ^ 2) = 120 * L ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith : 0 ≤ L)]
  have hwm := (sobolevWeight_le_of_normZ_le hr hB1
    (normZ_le_of_mem_activeModeFinset hm)).trans_eq hrhs
  have hwl := (sobolevWeight_le_of_normZ_le hr hB1 (by nlinarith : L ≤ 60 * L ^ 2)).trans_eq hrhs
  have hcomb : (2 : ℝ) ^ r * ((120 : ℝ) ^ r * L ^ (2 * r) + (120 : ℝ) ^ r * L ^ (2 * r)) =
      2 * (240 : ℝ) ^ r * L ^ (2 * r) := by
    have h240 : (2 : ℝ) ^ r * (120 : ℝ) ^ r = (240 : ℝ) ^ r := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; norm_num
    linear_combination 2 * L ^ (2 * r) * h240
  have hstep := (mul_le_mul_of_nonneg_left (add_le_add hwm hwl) (by positivity)).trans_eq hcomb
  rcases Finset.mem_insert.mp hn with rfl | hn'
  · exact (sobolevWeight_add_le_tame hr m (resL k)).trans hstep
  · rw [Finset.mem_singleton.mp hn', sub_eq_add_neg]
    exact (sobolevWeight_add_le_tame hr m (-resL k)).trans
      (by rwa [PeriodicBox.sobolevWeight_neg_right])

/-- **Backward integral Grönwall inequality**: if `u, α, β` are continuous on `[a, T]`, `0 ≤ β` on
`[a, T]`, and `u t ≤ α t + ∫ s in t..T, u s * β s` for all `t ∈ [a, T]`, then
`u t ≤ α t + ∫ s in t..T, α s * β s * exp (∫ σ in t..s, β σ)`. -/
theorem le_add_integral_exp_of_backward_gronwall {a T : ℝ} {u α β : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a T)) (hα : ContinuousOn α (Icc a T))
    (hβ : ContinuousOn β (Icc a T)) (hβ_nn : ∀ t ∈ Icc a T, 0 ≤ β t)
    (hineq : ∀ t ∈ Icc a T, u t ≤ α t + ∫ s in t..T, u s * β s)
    {t : ℝ} (ht : t ∈ Icc a T) :
    u t ≤ α t + ∫ s in t..T, α s * β s * Real.exp (∫ σ in t..s, β σ) := by
  have hsub : Icc t T ⊆ Icc a T := Icc_subset_Icc_left ht.1
  have hprim_cont {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t T)) :
      ContinuousOn (fun s ↦ ∫ τ in t..s, g τ) (Icc t T) := by
    have hgu : ContinuousOn g (uIcc t T) := by rwa [uIcc_of_le ht.2]
    simpa only [uIcc_of_le ht.2] using
      intervalIntegral.continuousOn_primitive_interval (hgu.integrableOn_compact isCompact_uIcc)
  have hprim_deriv {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t T)) {s : ℝ} (hs : s ∈ Ioo t T) :
      HasDerivAt (fun r ↦ ∫ τ in t..r, g τ) (g s) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((hg.mono (by
        rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable)
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hg.continuousAt (Icc_mem_nhds hs.1 hs.2))
  let ub : ℝ → ℝ := fun τ ↦ u τ * β τ
  have hub : ContinuousOn ub (Icc t T) := (hu.mono hsub).mul (hβ.mono hsub)
  have hβ_t : ContinuousOn β (Icc t T) := hβ.mono hsub
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ σ in t..s, β σ)
  have hE_cont : ContinuousOn E (Icc t T) := Real.continuous_exp.comp_continuousOn (hprim_cont hβ_t)
  let J : ℝ → ℝ := fun s ↦ ∫ τ in s..T, ub τ
  have hJ_eq : ∀ s ∈ Icc t T, J s = (∫ τ in t..T, ub τ) - ∫ τ in t..s, ub τ := fun s hs ↦ by
    have hi1 : IntervalIntegrable ub volume t s :=
      (hub.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have hi2 : IntervalIntegrable ub volume s T :=
      (hub.mono (by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1)).intervalIntegrable
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hJ_cont : ContinuousOn J (Icc t T) :=
    (continuousOn_const.sub (hprim_cont hub)).congr hJ_eq
  let abe : ℝ → ℝ := fun τ ↦ α τ * β τ * E τ
  have habe : ContinuousOn abe (Icc t T) := ((hα.mono hsub).mul hβ_t).mul hE_cont
  let W : ℝ → ℝ := fun s ↦ E s * J s + ∫ τ in t..s, abe τ
  have hW_cont : ContinuousOn W (Icc t T) := (hE_cont.mul hJ_cont).add (hprim_cont habe)
  have hW_deriv : ∀ s ∈ interior (Icc t T),
      HasDerivAt W (E s * β s * (α s + J s - u s)) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hEd : HasDerivAt E (E s * β s) s := (hprim_deriv hβ_t hs).exp.congr_deriv rfl
    have hJd : HasDerivAt J (-ub s) s := by
      refine (((hasDerivAt_const s (∫ τ in t..T, ub τ)).sub (hprim_deriv hub hs)).congr_deriv
        (zero_sub _)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr using hJ_eq r hr
    exact ((hEd.mul hJd).add (hprim_deriv habe hs)).congr_deriv (by dsimp only [ub, abe]; ring)
  have hW_mono : MonotoneOn W (Icc t T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t T) hW_cont
      (fun s hs ↦ (hW_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hW_deriv s hs).deriv]; rw [interior_Icc] at hs
        have hsI : s ∈ Icc a T := hsub ⟨hs.1.le, hs.2.le⟩
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hβ_nn s hsI))
          (sub_nonneg.mpr (hineq s hsI)))
  have hle : W t ≤ W T := hW_mono ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  have hWt : W t = ∫ s in t..T, u s * β s := by simp [W, E, J, ub, abe]
  have hWT : W T = ∫ s in t..T, α s * β s * E s := by simp [W, J, abe]
  linarith [hineq t ht, hWt, hWT]

/-! ### 2. Non-Resonant Forcing `pertForcing` and Weighted Oscillatory Bounds -/

/-- Continuity of `potV d` on `ℝ` for every lattice mode `d : Fin 2 → ℤ`. -/
@[fun_prop]
theorem continuous_potV (d : Fin 2 → ℤ) : Continuous (potV d) := by
  by_cases h : ∃ k : ℕ, d = resL k ∨ d = -resL k
  · obtain ⟨k, rfl | rfl⟩ := h
    · rw [show potV (resL k) = potR k from funext (potV_resL k)]; exact continuous_potR k
    · rw [show potV (-resL k) = potR k from funext (potV_neg_resL k)]; exact continuous_potR k
  · have hall : ∀ k : ℕ, d ≠ resL k ∧ d ≠ -resL k :=
      fun k ↦ ⟨fun hk ↦ h ⟨k, Or.inl hk⟩, fun hk ↦ h ⟨k, Or.inr hk⟩⟩
    rw [show potV d = fun _ ↦ 0 from funext (potV_eq_zero_of_forall_ne hall)]
    exact continuous_const

private lemma potR_eq_zero_of_nonpos (k : ℕ) {t : ℝ} (ht : t ≤ 0) : potR k t = 0 := by
  cases k with
  | zero => exact potR_zero_of_notMem (Or.inl ht)
  | succ j =>
      exact potR_succ_of_notMem j
        (Or.inl (ht.trans ((stageTime_nonneg j).trans (stageTime_lt_midTime1 j).le)))

/-- Vanishing of `potV d t` for all `t ≤ 0`. -/
theorem potV_eq_zero_of_nonpos (d : Fin 2 → ℤ) {t : ℝ} (ht : t ≤ 0) : potV d t = 0 := by
  by_cases h : ∃ k : ℕ, d = resL k ∨ d = -resL k
  · obtain ⟨k, rfl | rfl⟩ := h
    · rw [potV_resL]; exact potR_eq_zero_of_nonpos k ht
    · rw [potV_neg_resL]; exact potR_eq_zero_of_nonpos k ht
  · exact potV_eq_zero_of_forall_ne
      (fun k ↦ ⟨fun hk ↦ h ⟨k, Or.inl hk⟩, fun hk ↦ h ⟨k, Or.inr hk⟩⟩) t

/-- Non-resonant forcing `pertForcing n t` obtained from the difference between the full Fourier
interaction sum and the resonant subsystem on `resA`. -/
def pertForcing (n : Fin 2 → ℤ) (t : ℝ) : ℂ :=
  (∑ m ∈ finsetE resM resL (stageIdx t) with m ∉ gammaResPlus n,
      resA m t * (potV (n - m) t : ℂ) *
        Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ))) -
    (∑ m ∈ finsetE resM resL (stageIdx t) with m ∉ gammaResMinus n,
      resA m t * (potV (n - m) t : ℂ) *
        Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)))

/-- Definitional expansion of `pertForcing`. -/
theorem pertForcing_def (n : Fin 2 → ℤ) (t : ℝ) :
    pertForcing n t =
      (∑ m ∈ finsetE resM resL (stageIdx t) with m ∉ gammaResPlus n,
          resA m t * (potV (n - m) t : ℂ) *
            Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ))) -
        (∑ m ∈ finsetE resM resL (stageIdx t) with m ∉ gammaResMinus n,
          resA m t * (potV (n - m) t : ℂ) *
            Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ))) := rfl

/-- `pertForcing n t` agrees with the sum over any finite superset
`F ⊇ finsetE resM resL (stageIdx t)`. -/
theorem pertForcing_eq_of_subset (n : Fin 2 → ℤ) (t : ℝ) {F : Finset (Fin 2 → ℤ)}
    (hEF : finsetE resM resL (stageIdx t) ⊆ F) :
    pertForcing n t =
      (∑ m ∈ F with m ∉ gammaResPlus n,
          resA m t * (potV (n - m) t : ℂ) *
            Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ))) -
        (∑ m ∈ F with m ∉ gammaResMinus n,
          resA m t * (potV (n - m) t : ℂ) *
            Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ))) := by
  have hsub (P : (Fin 2 → ℤ) → Prop) [DecidablePred P] (ω : (Fin 2 → ℤ) → ℤ) :
      (∑ m ∈ finsetE resM resL (stageIdx t) with P m,
          resA m t * (potV (n - m) t : ℂ) *
            Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℂ))) =
        ∑ m ∈ F with P m,
          resA m t * (potV (n - m) t : ℂ) *
            Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℂ)) :=
    Finset.sum_subset (Finset.filter_subset_filter _ hEF) fun m hmF hmE ↦ by
      rw [resA_eq_zero_of_notMem_finsetE fun hm ↦
        hmE (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hmF).2⟩), zero_mul, zero_mul]
  rw [pertForcing_def, hsub (· ∉ gammaResPlus n) (omegaPlus · n),
    hsub (· ∉ gammaResMinus n) (omegaMinus · n)]

/-- Vanishing of `pertForcing n t` for `t ≤ 0`. -/
theorem pertForcing_eq_zero_of_nonpos (n : Fin 2 → ℤ) {t : ℝ} (ht : t ≤ 0) :
    pertForcing n t = 0 := by
  rw [pertForcing_def,
    Finset.sum_eq_zero fun m _ ↦ by simp [potV_eq_zero_of_nonpos (n - m) ht],
    Finset.sum_eq_zero fun m _ ↦ by simp [potV_eq_zero_of_nonpos (n - m) ht], sub_self]

private lemma stageIdx_lt_of_lt_stageTime {t : ℝ} {M : ℕ} (ht : t < stageTime M) :
    stageIdx t < M + 1 := by
  by_cases ht0 : 0 ≤ t
  · exact Nat.lt_succ_of_lt
      (stageTime_strictMono.lt_iff_lt.mp ((stageTime_stageIdx_mem ht0).1.trans_lt ht))
  · simp [stageIdx_def, ht0]

/-- Continuity of `pertForcing n` on `ℝ`. -/
@[fun_prop]
theorem continuous_pertForcing (n : Fin 2 → ℤ) : Continuous (pertForcing n) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let M := stageIdx t₀ + 1
  let F : Finset (Fin 2 → ℤ) := (Finset.range (M + 1)).biUnion (finsetE resM resL)
  have hlt : t₀ < stageTime M := by
    by_cases ht0 : 0 ≤ t₀
    · exact (stageTime_stageIdx_mem ht0).2
    · linarith [stageTime_nonneg M]
  have hcont_F : Continuous fun t : ℝ ↦
      (∑ m ∈ F with m ∉ gammaResPlus n,
          resA m t * (potV (n - m) t : ℂ) *
            Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ))) -
        (∑ m ∈ F with m ∉ gammaResMinus n,
          resA m t * (potV (n - m) t : ℂ) *
            Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ))) := by
    refine (continuous_finsetSum _ fun m _ ↦ ?_).sub (continuous_finsetSum _ fun m _ ↦ ?_) <;>
      exact ((continuous_resA m).mul (Complex.continuous_ofReal.comp (continuous_potV (n - m)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine hcont_F.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hlt] with t ht
  exact pertForcing_eq_of_subset n t (Finset.subset_biUnion_of_mem (finsetE resM resL)
    (Finset.mem_range.mpr (stageIdx_lt_of_lt_stageTime ht)))

/-- Decomposition of the full Fourier interaction sum on `resA` into `deriv (resA n) t` and
`pertForcing n t`. -/
theorem hasDerivAt_resA_add_pertForcing (n : Fin 2 → ℤ) (t : ℝ) :
    HasDerivAt (resA n)
      ((∑ m ∈ finsetE resM resL (stageIdx t),
          resA m t * (potV (n - m) t : ℂ) *
            (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
              Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)))) -
        pertForcing n t) t ∧
    deriv (resA n) t + pertForcing n t =
      ∑ m ∈ finsetE resM resL (stageIdx t),
        resA m t * (potV (n - m) t : ℂ) *
          (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ))) := by
  set E := finsetE resM resL (stageIdx t)
  have hsplit (Γ : Set (Fin 2 → ℤ)) [DecidablePred (· ∈ Γ)] (ω : (Fin 2 → ℤ) → ℤ)
      (hω : ∀ m ∈ Γ, ω m = 0) :
      (∑ m ∈ E with m ∈ Γ, resA m t * (potV (n - m) t : ℂ)) +
        (∑ m ∈ E with m ∉ Γ, resA m t * (potV (n - m) t : ℂ) *
          Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℂ))) =
        ∑ m ∈ E, resA m t * (potV (n - m) t : ℂ) *
          Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℂ)) := by
    have hres : (∑ m ∈ E with m ∈ Γ, resA m t * (potV (n - m) t : ℂ)) =
        ∑ m ∈ E with m ∈ Γ, resA m t * (potV (n - m) t : ℂ) *
          Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℂ)) :=
      Finset.sum_congr rfl fun m hm ↦ by simp [hω m (Finset.mem_filter.mp hm).2]
    rw [hres, Finset.sum_filter_add_sum_filter_not]
  have hplus := hsplit (gammaResPlus n) (omegaPlus · n) fun m hm ↦ by
    simpa [gammaResPlus_def] using hm
  have hminus := hsplit (gammaResMinus n) (omegaMinus · n) fun m hm ↦ by
    simpa [gammaResMinus_def] using hm
  have heq : ((∑ m ∈ E with m ∈ gammaResPlus n, resA m t * (potV (n - m) t : ℂ)) -
      (∑ m ∈ E with m ∈ gammaResMinus n, resA m t * (potV (n - m) t : ℂ))) =
      (∑ m ∈ E, resA m t * (potV (n - m) t : ℂ) *
        (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
          Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)))) - pertForcing n t := by
    have hsub : (∑ m ∈ E, resA m t * (potV (n - m) t : ℂ) *
          (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)))) =
        (∑ m ∈ E, resA m t * (potV (n - m) t : ℂ) *
          Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ))) -
        (∑ m ∈ E, resA m t * (potV (n - m) t : ℂ) *
          Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, ← hplus, ← hminus, pertForcing_def]; ring
  have hd : HasDerivAt (resA n) _ t := heq ▸ hasDerivAt_resA n t
  exact ⟨hd, by rw [hd.deriv]; ring⟩

private def forcingSupportFinset (N : ℕ) : Finset (Fin 2 → ℤ) :=
  (Finset.range (N + 2)).biUnion fun k ↦
    (activeModeFinset k).biUnion fun m ↦ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ))

private lemma activePotIdx_lt_of_le_stageTime {N : ℕ} {s : ℝ} (hs : s ≤ stageTime N) :
    activePotIdx s < N + 2 := by
  have hlt : s < stageTime (N + 1) := hs.trans_lt (stageTime_strictMono (Nat.lt_succ_self N))
  have hidx : stageIdx s ≤ N := by
    by_cases h0 : 0 ≤ s
    · exact Nat.lt_succ_iff.mp
        (stageTime_strictMono.lt_iff_lt.mp ((stageTime_stageIdx_mem h0).1.trans_lt hlt))
    · simp [stageIdx_def, h0]
  have hle := (stageIdx_le_activePotIdx s).2
  omega

private lemma potV_eq_sum_range_of_le_stageTime {N : ℕ} {σ : ℝ} (hσ : σ ≤ stageTime N)
    (d : Fin 2 → ℤ) :
    potV d σ = ∑ k ∈ Finset.range (N + 2),
      if d ∈ ({resL k, -resL k} : Finset (Fin 2 → ℤ)) then potR k σ else 0 := by
  have hact := activePotIdx_lt_of_le_stageTime hσ
  by_cases hex : ∃ j : ℕ, d = resL j ∨ d = -resL j
  · obtain ⟨j, hj⟩ := hex
    have hnot {k : ℕ} (hkj : k ≠ j) : d ∉ ({resL k, -resL k} : Finset (Fin 2 → ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun hk ↦ hkj (eq_of_resL_or_neg_eq hk hj)
    have hval : potV d σ = potR j σ := by
      rcases hj with rfl | rfl <;> [exact potV_resL j σ; exact potV_neg_resL j σ]
    rw [hval]
    by_cases hjN : j < N + 2
    · rw [Finset.sum_eq_single j]
      · simp only [Finset.mem_insert, Finset.mem_singleton]; rw [ite_eq_left hj]
      · exact fun k _ hkj ↦ ite_eq_right (hnot hkj)
      · exact fun hm ↦ (hm (Finset.mem_range.mpr hjN)).elim
    · rw [potR_eq_zero_of_ne_activePotIdx σ (by omega), Finset.sum_eq_zero]
      exact fun k hk ↦ ite_eq_right (hnot (by have := Finset.mem_range.mp hk; omega))
  · have hall : ∀ j : ℕ, d ≠ resL j ∧ d ≠ -resL j :=
      fun j ↦ ⟨fun h ↦ hex ⟨j, Or.inl h⟩, fun h ↦ hex ⟨j, Or.inr h⟩⟩
    rw [potV_eq_zero_of_forall_ne hall σ, Finset.sum_eq_zero]
    refine fun k _ ↦ ite_eq_right ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact hall k

private lemma pertForcing_eq_sum_activeModeFinset {N : ℕ} {σ : ℝ} (hσ : σ ≤ stageTime N)
    (n : Fin 2 → ℤ) :
    pertForcing n σ =
      ∑ k ∈ Finset.range (N + 2), ∑ m ∈ activeModeFinset k,
        if n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) then
          (if m ∉ gammaResPlus n then
              resA m σ * (potR k σ : ℂ) *
                Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (σ : ℂ))
            else 0) -
          (if m ∉ gammaResMinus n then
              resA m σ * (potR k σ : ℂ) *
                Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (σ : ℂ))
            else 0)
        else 0 := by
  let G : Finset (Fin 2 → ℤ) :=
    (Finset.range (N + 2)).biUnion (finsetE resM resL) ∪
      (Finset.range (N + 2)).biUnion activeModeFinset
  have hlt : σ < stageTime (N + 1) := hσ.trans_lt (stageTime_strictMono (Nat.lt_succ_self N))
  have hEG : finsetE resM resL (stageIdx σ) ⊆ G :=
    (Finset.subset_biUnion_of_mem (finsetE resM resL)
      (Finset.mem_range.mpr (stageIdx_lt_of_lt_stageTime hlt))).trans Finset.subset_union_left
  have hpart (P : (Fin 2 → ℤ) → Prop) [DecidablePred P] (ω : (Fin 2 → ℤ) → ℤ) :
      (∑ m ∈ G with P m, resA m σ * (potV (n - m) σ : ℂ) *
          Complex.exp (-Complex.I * (ω m : ℂ) * (σ : ℂ))) =
        ∑ k ∈ Finset.range (N + 2), ∑ m ∈ activeModeFinset k,
          if n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) then
            if P m then
              resA m σ * (potR k σ : ℂ) * Complex.exp (-Complex.I * (ω m : ℂ) * (σ : ℂ))
            else 0
          else 0 := by
    rw [Finset.sum_filter]
    have hexpand : ∀ m ∈ G,
        (if P m then resA m σ * (potV (n - m) σ : ℂ) *
            Complex.exp (-Complex.I * (ω m : ℂ) * (σ : ℂ)) else 0) =
          ∑ k ∈ Finset.range (N + 2),
            if n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) then
              if P m then
                resA m σ * (potR k σ : ℂ) * Complex.exp (-Complex.I * (ω m : ℂ) * (σ : ℂ))
              else 0
            else 0 := fun m _ ↦ by
      rw [potV_eq_sum_range_of_le_stageTime hσ (n - m), Complex.ofReal_sum,
        Finset.mul_sum, Finset.sum_mul]
      by_cases hPm : P m
      · simp only [hPm, ↓reduceIte]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hiff := sub_mem_pair_neg_finset_iff n m (resL k)
        by_cases hnm : n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ))
        · rw [ite_eq_left hnm, ite_eq_left (hiff.mpr hnm)]
        · rw [ite_eq_right hnm, ite_eq_right (mt hiff.mp hnm)]; simp
      · simp [hPm]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ (Finset.sum_subset ?_ ?_).symm
    · exact (Finset.subset_biUnion_of_mem activeModeFinset hk).trans Finset.subset_union_right
    · intro m _ hmA
      rw [resA_mul_potR_eq_zero_of_notMem_activeModeFinset hmA σ, zero_mul]
      split_ifs <;> rfl
  rw [pertForcing_eq_of_subset n σ hEG, hpart (· ∉ gammaResPlus n) (omegaPlus · n),
    hpart (· ∉ gammaResMinus n) (omegaMinus · n), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> simp

private lemma pertForcing_eq_zero_of_notMem_forcingSupportFinset {N : ℕ} {σ : ℝ}
    (hσ : σ ≤ stageTime N) {n : Fin 2 → ℤ} (hn : n ∉ forcingSupportFinset N) :
    pertForcing n σ = 0 := by
  rw [pertForcing_eq_sum_activeModeFinset hσ n]
  refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun m hm ↦ ?_
  have hnot : n ∉ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) := fun hmem ↦
    hn (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩⟩)
  exact ite_eq_right hnot

private def fOscForcing (k : ℕ) (m : Fin 2 → ℤ) (ω : ℤ) (σ : ℝ) : ℂ :=
  resA m σ * (potR k σ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ))

private lemma continuous_fOscForcing (k : ℕ) (m : Fin 2 → ℤ) (ω : ℤ) :
    Continuous (fOscForcing k m ω) :=
  ((continuous_resA m).mul (Complex.continuous_ofReal.comp (continuous_potR k))).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private def oscIntForcing (N : ℕ) (t : ℝ) (k : ℕ) (m : Fin 2 → ℤ) (ω : ℤ) : ℂ :=
  ∫ σ in t..(stageTime N), fOscForcing k m ω σ

private def termBoundForcing (r : ℝ) (N : ℕ) (t : ℝ) (k : ℕ) (m n : Fin 2 → ℤ) : ℝ :=
  PeriodicBox.sobolevWeight torusLen r n *
    ((if m ∈ gammaResPlus n then 0 else ‖oscIntForcing N t k m (omegaPlus m n)‖) +
     (if m ∈ gammaResMinus n then 0 else ‖oscIntForcing N t k m (omegaMinus m n)‖))

private lemma sobolevWeight_integral_pertForcing_le_sum (r : ℝ) (N : ℕ) {t : ℝ}
    (htN : t ≤ stageTime N) (n : Fin 2 → ℤ) :
    PeriodicBox.sobolevWeight torusLen r n * ‖∫ σ in t..(stageTime N), pertForcing n σ‖ ≤
      ∑ k ∈ Finset.range (N + 2), ∑ m ∈ activeModeFinset k,
        if n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) then
          termBoundForcing r N t k m n
        else 0 := by
  let termFun (k : ℕ) (m : Fin 2 → ℤ) (σ : ℝ) : ℂ :=
    if n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) then
      (if m ∈ gammaResPlus n then 0 else fOscForcing k m (omegaPlus m n) σ) -
      (if m ∈ gammaResMinus n then 0 else fOscForcing k m (omegaMinus m n) σ)
    else 0
  have hc_term (k : ℕ) (m : Fin 2 → ℤ) : Continuous (termFun k m) := by
    dsimp only [termFun]
    by_cases hnm : n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ))
    · simp only [hnm, ↓reduceIte]
      refine Continuous.sub ?_ ?_
      · by_cases hp : m ∈ gammaResPlus n <;> simp [hp, continuous_fOscForcing, continuous_const]
      · by_cases hm : m ∈ gammaResMinus n <;> simp [hm, continuous_fOscForcing, continuous_const]
    · simp [hnm, continuous_const]
  have hcongr : EqOn (pertForcing n)
      (fun σ ↦ ∑ k ∈ Finset.range (N + 2), ∑ m ∈ activeModeFinset k, termFun k m σ)
      (uIcc t (stageTime N)) := by
    rw [uIcc_of_le htN]; intro σ hσ
    rw [pertForcing_eq_sum_activeModeFinset hσ.2 n]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [termFun, fOscForcing]; split_ifs <;> rfl
  have hint_eq : (∫ σ in t..(stageTime N), pertForcing n σ) =
      ∑ k ∈ Finset.range (N + 2), ∑ m ∈ activeModeFinset k,
        if n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) then
          (if m ∈ gammaResPlus n then 0 else oscIntForcing N t k m (omegaPlus m n)) -
          (if m ∈ gammaResMinus n then 0 else oscIntForcing N t k m (omegaMinus m n))
        else 0 := by
    have hi_osc (k : ℕ) (m : Fin 2 → ℤ) (ω : ℤ) :
        IntervalIntegrable (fOscForcing k m ω) volume t (stageTime N) :=
      (continuous_fOscForcing k m ω).intervalIntegrable t (stageTime N)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [termFun]
        by_cases hnm : n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ))
        · simp only [hnm, ↓reduceIte]
          have hip : IntervalIntegrable
              (fun σ ↦ if m ∈ gammaResPlus n then 0 else fOscForcing k m (omegaPlus m n) σ)
              volume t (stageTime N) := by
            by_cases hp : m ∈ gammaResPlus n <;> simp [hp, hi_osc]
          have him : IntervalIntegrable
              (fun σ ↦ if m ∈ gammaResMinus n then 0 else fOscForcing k m (omegaMinus m n) σ)
              volume t (stageTime N) := by
            by_cases hm : m ∈ gammaResMinus n <;> simp [hm, hi_osc]
          rw [intervalIntegral.integral_sub hip him]
          congr 1
          · by_cases hp : m ∈ gammaResPlus n <;> simp [hp, oscIntForcing]
          · by_cases hm : m ∈ gammaResMinus n <;> simp [hm, oscIntForcing]
        · simp [hnm]
      · exact fun m _ ↦ (hc_term k m).intervalIntegrable t (stageTime N)
    · exact fun k _ ↦ (continuous_finsetSum _ fun m _ ↦ hc_term k m).intervalIntegrable
        t (stageTime N)
  rw [hint_eq]
  have htri : ‖∑ k ∈ Finset.range (N + 2), ∑ m ∈ activeModeFinset k,
        if n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) then
          (if m ∈ gammaResPlus n then 0 else oscIntForcing N t k m (omegaPlus m n)) -
          (if m ∈ gammaResMinus n then 0 else oscIntForcing N t k m (omegaMinus m n))
        else 0‖ ≤
      ∑ k ∈ Finset.range (N + 2), ∑ m ∈ activeModeFinset k,
        if n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) then
          (if m ∈ gammaResPlus n then 0 else ‖oscIntForcing N t k m (omegaPlus m n)‖) +
          (if m ∈ gammaResMinus n then 0 else ‖oscIntForcing N t k m (omegaMinus m n)‖)
        else 0 :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦ by
        split_ifs <;> first | simp | exact norm_sub_le _ _
  calc PeriodicBox.sobolevWeight torusLen r n * ‖_‖
      ≤ PeriodicBox.sobolevWeight torusLen r n * _ :=
        mul_le_mul_of_nonneg_left htri (PeriodicBox.sobolevWeight_nonneg torusLen r n)
    _ = _ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hnm : n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) <;>
          simp [hnm, termBoundForcing]

private lemma stage_forcing_sum_le {r C_J : ℝ} (hr : 0 ≤ r) (hCJ_pos : 0 < C_J)
    (hCJ : ∀ (k N : ℕ) (m : Fin 2 → ℤ) (ω : ℤ), ω ≠ 0 → ∀ t : ℝ, 0 ≤ t → t ≤ stageTime N →
      ‖oscIntForcing N t k m ω‖ ≤ C_J * betaSeq k)
    {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ stageTime N) (k : ℕ) :
    (∑ m ∈ activeModeFinset k, ∑ n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)),
        termBoundForcing r N t k m n) ≤
      if stageIdx t ≤ k then
        48 * C_J * (240 : ℝ) ^ r * ((normZ (resL k)) ^ (2 * r) * betaSeq k)
      else 0 := by
  have hb_nn := betaSeq_nonneg k; have hL_nn := normZ_nonneg (resL k)
  split_ifs with htk
  · have hpair_le : ∀ m ∈ activeModeFinset k,
        (∑ n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)),
          termBoundForcing r N t k m n) ≤
          8 * C_J * (240 : ℝ) ^ r * ((normZ (resL k)) ^ (2 * r) * betaSeq k) := by
      intro m hm
      have hn_le : ∀ n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)),
          termBoundForcing r N t k m n ≤
            (2 * (240 : ℝ) ^ r * (normZ (resL k)) ^ (2 * r)) * (2 * (C_J * betaSeq k)) := by
        intro n hn
        have hw := sobolevWeight_activeMode_shift_le hr hm hn
        have hp : (if m ∈ gammaResPlus n then 0 else ‖oscIntForcing N t k m (omegaPlus m n)‖) ≤
            C_J * betaSeq k := by
          split_ifs with hmem
          · positivity
          · have hne : omegaPlus m n ≠ 0 := fun h0 ↦ by
              have := two_le_natAbs_omegaPlus_of_notMem hmem; simp [h0] at this
            exact hCJ k N m (omegaPlus m n) hne t ht0 htN
        have hm' :
            (if m ∈ gammaResMinus n then 0 else ‖oscIntForcing N t k m (omegaMinus m n)‖) ≤
              C_J * betaSeq k := by
          split_ifs with hmem
          · positivity
          · have hne : omegaMinus m n ≠ 0 := fun h0 ↦ by
              have := two_le_natAbs_omegaMinus_of_notMem hmem; simp [h0] at this
            exact hCJ k N m (omegaMinus m n) hne t ht0 htN
        refine mul_le_mul hw (by linarith) ?_ (by positivity)
        exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
      calc (∑ n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)),
            termBoundForcing r N t k m n)
          ≤ ∑ _n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)),
              (2 * (240 : ℝ) ^ r * (normZ (resL k)) ^ (2 * r)) * (2 * (C_J * betaSeq k)) :=
            Finset.sum_le_sum hn_le
        _ ≤ 2 * ((2 * (240 : ℝ) ^ r * (normZ (resL k)) ^ (2 * r)) * (2 * (C_J * betaSeq k))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hc : (({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)).card : ℝ) ≤ 2 := by
              exact_mod_cast Finset.card_le_two
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 8 * C_J * (240 : ℝ) ^ r * ((normZ (resL k)) ^ (2 * r) * betaSeq k) := by ring
    calc (∑ m ∈ activeModeFinset k, _)
        ≤ ∑ _m ∈ activeModeFinset k,
            8 * C_J * (240 : ℝ) ^ r * ((normZ (resL k)) ^ (2 * r) * betaSeq k) :=
          Finset.sum_le_sum hpair_le
      _ ≤ 6 * (8 * C_J * (240 : ℝ) ^ r * ((normZ (resL k)) ^ (2 * r) * betaSeq k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((activeModeFinset k).card : ℝ) ≤ 6 := by
            exact_mod_cast card_activeModeFinset_le k
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 48 * C_J * (240 : ℝ) ^ r * ((normZ (resL k)) ^ (2 * r) * betaSeq k) := by ring
  · refine Finset.sum_nonpos fun m _ ↦ Finset.sum_nonpos fun n _ ↦ ?_
    have hst : stageTime (k + 1) ≤ t :=
      (stageTime_strictMono.monotone (Nat.succ_le_of_lt (lt_of_not_ge htk))).trans
        (stageTime_stageIdx_mem ht0).1
    have h0p : oscIntForcing N t k m (omegaPlus m n) = 0 :=
      integral_resA_mul_potR_exp_eq_zero_of_stageTime_le hst htN m (omegaPlus m n)
    have h0m : oscIntForcing N t k m (omegaMinus m n) = 0 :=
      integral_resA_mul_potR_exp_eq_zero_of_stageTime_le hst htN m (omegaMinus m n)
    simp [termBoundForcing, h0p, h0m]

/-- Weighted $\ell^1_r$ oscillatory bound on the integrated non-resonant forcing: for every
`r ≥ 0`, there exists `C > 0` such that for all `N : ℕ` and `0 ≤ t ≤ stageTime N`, the weighted
integral norms are summable and bounded by
`C * (normZ (resL (stageIdx t))) ^ (2 * r) * betaSeq (stageIdx t)`. -/
theorem exists_tsum_sobolevWeight_integral_pertForcing_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t : ℝ), 0 ≤ t → t ≤ stageTime N →
      Summable (fun n : Fin 2 → ℤ ↦
        PeriodicBox.sobolevWeight torusLen r n *
          ‖∫ σ in t..(stageTime N), pertForcing n σ‖) ∧
      (∑' n : Fin 2 → ℤ,
        PeriodicBox.sobolevWeight torusLen r n *
          ‖∫ σ in t..(stageTime N), pertForcing n σ‖) ≤
        C * (normZ (resL (stageIdx t))) ^ (2 * r) * betaSeq (stageIdx t) := by
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := exists_norm_integral_resA_mul_potR_exp_le
  obtain ⟨hsum_tail, K_r, _, hKr⟩ := exists_tsum_rpow_mul_betaSeq_mul_exp_le (2 * r) 0
  refine ⟨48 * C_J * (240 : ℝ) ^ r * K_r, by positivity, fun N t ht0 htN ↦ ?_⟩
  let g : (Fin 2 → ℤ) → ℝ := fun n ↦
    PeriodicBox.sobolevWeight torusLen r n * ‖∫ σ in t..(stageTime N), pertForcing n σ‖
  have hg_zero : ∀ n ∉ forcingSupportFinset N, g n = 0 := fun n hn ↦ by
    have hint0 : (∫ σ in t..(stageTime N), pertForcing n σ) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun σ hσ ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le htN] at hσ
      exact pertForcing_eq_zero_of_notMem_forcingSupportFinset hσ.2 hn
    simp [g, hint0]
  refine ⟨summable_of_ne_finset_zero hg_zero, ?_⟩
  rw [tsum_eq_sum hg_zero]
  have hswap : (∑ n ∈ forcingSupportFinset N,
      ∑ k ∈ Finset.range (N + 2), ∑ m ∈ activeModeFinset k,
        if n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) then
          termBoundForcing r N t k m n
        else 0) =
      ∑ k ∈ Finset.range (N + 2), ∑ m ∈ activeModeFinset k,
        ∑ n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)),
          termBoundForcing r N t k m n := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsub : ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) ⊆ forcingSupportFinset N :=
      fun n hn ↦ Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr ⟨m, hm, hn⟩⟩
    rw [← Finset.sum_filter]
    have hfeq : (forcingSupportFinset N).filter
        (· ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ))) =
        ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) := by
      ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx ↦ hsub hx
    exact Finset.sum_congr hfeq fun _ _ ↦ rfl
  have htail_sum : (∑ k ∈ Finset.range (N + 2),
      if stageIdx t ≤ k then (normZ (resL k)) ^ (2 * r) * betaSeq k else 0) ≤
      K_r * (normZ (resL (stageIdx t))) ^ (2 * r) * betaSeq (stageIdx t) := by
    let idx := stageIdx t
    let f_tail : ℕ → ℝ := fun j ↦
      (normZ (resL (idx + j))) ^ (2 * r) * betaSeq (idx + j) * Real.exp (0 * ((idx + j : ℕ) : ℝ))
    have hf_nn : ∀ j : ℕ, 0 ≤ f_tail j := fun j ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (normZ_nonneg _) _) (betaSeq_nonneg _))
        (Real.exp_pos _).le
    have hf_sum : Summable f_tail :=
      hsum_tail.comp_injective (add_right_injective idx)
    have hfin_le : (∑ k ∈ Finset.range (N + 2),
        if idx ≤ k then (normZ (resL k)) ^ (2 * r) * betaSeq k else 0) ≤
        ∑ j ∈ Finset.range (N + 2), f_tail j := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦
          (normZ (resL k)) ^ (2 * r) * betaSeq k)
        (s := (Finset.range (N + 2)).filter (idx ≤ ·))
        (t := (Finset.range (N + 2)).image (idx + ·)) ?_
        fun k _ _ ↦ mul_nonneg (Real.rpow_nonneg (normZ_nonneg _) _) (betaSeq_nonneg _)).trans ?_
      · intro k hk; obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
        rw [Finset.mem_image]
        exact ⟨k - idx, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk1; omega),
          Nat.add_sub_of_le hk2⟩
      · rw [Finset.sum_image (add_right_injective idx).injOn]
        exact Finset.sum_le_sum fun j _ ↦ by simp [f_tail]
    calc _ ≤ ∑ j ∈ Finset.range (N + 2), f_tail j := hfin_le
      _ ≤ ∑' j : ℕ, f_tail j := hf_sum.sum_le_tsum _ fun j _ ↦ hf_nn j
      _ ≤ K_r * (normZ (resL idx)) ^ (max (2 * r) 0) * betaSeq idx * Real.exp (0 * (idx : ℝ)) :=
          hKr idx
      _ = K_r * (normZ (resL idx)) ^ (2 * r) * betaSeq idx := by
          rw [max_eq_left (by positivity : 0 ≤ 2 * r)]; simp
  calc ∑ n ∈ forcingSupportFinset N, g n
      ≤ ∑ n ∈ forcingSupportFinset N, _ :=
        Finset.sum_le_sum fun n _ ↦ sobolevWeight_integral_pertForcing_le_sum r N htN n
    _ = _ := hswap
    _ ≤ ∑ k ∈ Finset.range (N + 2),
          if stageIdx t ≤ k then
            48 * C_J * (240 : ℝ) ^ r * ((normZ (resL k)) ^ (2 * r) * betaSeq k)
          else 0 := Finset.sum_le_sum fun k _ ↦
            stage_forcing_sum_le hr hCJ_pos hCJ ht0 htN k
    _ = (48 * C_J * (240 : ℝ) ^ r) * ∑ k ∈ Finset.range (N + 2),
          if stageIdx t ≤ k then (normZ (resL k)) ^ (2 * r) * betaSeq k else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
    _ ≤ (48 * C_J * (240 : ℝ) ^ r) *
          (K_r * (normZ (resL (stageIdx t))) ^ (2 * r) * betaSeq (stageIdx t)) :=
        mul_le_mul_of_nonneg_left htail_sum (by positivity)
    _ = (48 * C_J * (240 : ℝ) ^ r * K_r) *
          (normZ (resL (stageIdx t))) ^ (2 * r) * betaSeq (stageIdx t) := by ring

/-! ### 3. Truncated Backward Perturbations `pertTrunc` -/

private abbrev L1Seq : Type := lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1

private def shiftPhase (m n : Fin 2 → ℤ) (s : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (s : ℂ)) -
    Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (s : ℂ))

private lemma continuous_shiftPhase (m n : Fin 2 → ℤ) : Continuous (shiftPhase m n) := by
  unfold shiftPhase; fun_prop

private lemma norm_shiftPhase_le (m n : Fin 2 → ℤ) (s : ℝ) : ‖shiftPhase m n s‖ ≤ 2 := by
  have hexp (ω : ℤ) : ‖Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))‖ = 1 := by
    rw [show -Complex.I * (ω : ℂ) * (s : ℂ) = ((-(ω : ℝ) * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  exact (norm_sub_le _ _).trans_eq (by rw [hexp, hexp]; norm_num)

private lemma coupling_sum_eq_potR_activePotIdx (c : (Fin 2 → ℤ) → ℂ) (n : Fin 2 → ℤ) (s : ℝ) :
    (∑ m ∈ ({n - resL (activePotIdx s), n + resL (activePotIdx s)} : Finset (Fin 2 → ℤ)),
        c m * (potV (n - m) s : ℂ) * shiftPhase m n s) =
      (potR (activePotIdx s) s : ℂ) *
        (c (n - resL (activePotIdx s)) * shiftPhase (n - resL (activePotIdx s)) n s +
          c (n + resL (activePotIdx s)) * shiftPhase (n + resL (activePotIdx s)) n s) := by
  set k := activePotIdx s
  have hne : n - resL k ≠ n + resL k := fun h ↦
    resL_neg_ne k k (add_left_cancel (a := n) (by simpa [sub_eq_add_neg] using h)).symm
  rw [Finset.sum_pair hne, sub_sub_cancel, show n - (n + resL k) = -resL k by abel,
    potV_resL, potV_neg_resL]
  ring

private lemma coupling_sum_eq_sum_range {M : ℕ} {s : ℝ} (hact : activePotIdx s < M)
    (c : (Fin 2 → ℤ) → ℂ) (n : Fin 2 → ℤ) :
    (∑ m ∈ ({n - resL (activePotIdx s), n + resL (activePotIdx s)} : Finset (Fin 2 → ℤ)),
        c m * (potV (n - m) s : ℂ) * shiftPhase m n s) =
      ∑ k ∈ Finset.range M, (potR k s : ℂ) *
        (c (n - resL k) * shiftPhase (n - resL k) n s +
          c (n + resL k) * shiftPhase (n + resL k) n s) := by
  rw [coupling_sum_eq_potR_activePotIdx, Finset.sum_eq_single (activePotIdx s)]
  · intro k _ hk; simp [potR_eq_zero_of_ne_activePotIdx s hk]
  · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hact)).elim

private lemma continuous_coupling_sum {g : (Fin 2 → ℤ) → ℝ → ℂ}
    (hg : ∀ m, Continuous (g m)) (n : Fin 2 → ℤ) :
    Continuous fun s : ℝ ↦
      ∑ m ∈ ({n - resL (activePotIdx s), n + resL (activePotIdx s)} : Finset (Fin 2 → ℤ)),
        g m s * (potV (n - m) s : ℂ) * shiftPhase m n s := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let M := stageIdx s₀ + 1
  have hlt : s₀ < stageTime M := by
    by_cases hs0 : 0 ≤ s₀
    · exact (stageTime_stageIdx_mem hs0).2
    · linarith [stageTime_nonneg M]
  have hfin : Continuous fun s : ℝ ↦ ∑ k ∈ Finset.range (M + 2), (potR k s : ℂ) *
      (g (n - resL k) s * shiftPhase (n - resL k) n s +
        g (n + resL k) s * shiftPhase (n + resL k) n s) :=
    continuous_finsetSum _ fun k _ ↦
      (Complex.continuous_ofReal.comp (continuous_potR k)).mul
        (((hg _).mul (continuous_shiftPhase _ n)).add ((hg _).mul (continuous_shiftPhase _ n)))
  refine hfin.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hlt] with s hs
  exact coupling_sum_eq_sum_range (activePotIdx_lt_of_le_stageTime hs.le) (g · s) n

private def weightRatio (r : ℝ) (m n : Fin 2 → ℤ) : ℝ :=
  PeriodicBox.sobolevWeight torusLen r n / PeriodicBox.sobolevWeight torusLen r m

private lemma weightRatio_nonneg (r : ℝ) (m n : Fin 2 → ℤ) : 0 ≤ weightRatio r m n :=
  div_nonneg (PeriodicBox.sobolevWeight_nonneg torusLen r n)
    (PeriodicBox.sobolevWeight_nonneg torusLen r m)

private lemma weightRatio_zero (m n : Fin 2 → ℤ) : weightRatio 0 m n = 1 := by
  simp [weightRatio, PeriodicBox.sobolevWeight_def]

private lemma weightRatio_sub_le {r : ℝ} (hr : 0 ≤ r) (d n : Fin 2 → ℤ) :
    weightRatio r (n - d) n ≤ (2 : ℝ) ^ r * (1 + PeriodicBox.sobolevWeight torusLen r d) := by
  have hpos : 0 < PeriodicBox.sobolevWeight torusLen r (n - d) :=
    PeriodicBox.sobolevWeight_pos torusLen r (n - d)
  have h1 : 1 ≤ PeriodicBox.sobolevWeight torusLen r (n - d) :=
    PeriodicBox.one_le_sobolevWeight torusLen hr (n - d)
  have htame : PeriodicBox.sobolevWeight torusLen r n ≤
      (2 : ℝ) ^ r * (PeriodicBox.sobolevWeight torusLen r (n - d) +
        PeriodicBox.sobolevWeight torusLen r d) := by
    simpa only [sub_add_cancel] using sobolevWeight_add_le_tame hr (n - d) d
  rw [weightRatio, div_le_iff₀ hpos]
  refine htame.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [mul_nonneg (PeriodicBox.sobolevWeight_nonneg torusLen r d) (sub_nonneg.mpr h1)]

private def shiftBound (r : ℝ) (d : Fin 2 → ℤ) : ℝ :=
  2 * (2 : ℝ) ^ r * (1 + PeriodicBox.sobolevWeight torusLen r d)

private lemma shiftBound_nonneg (r : ℝ) (d : Fin 2 → ℤ) : 0 ≤ shiftBound r d :=
  mul_nonneg (by positivity)
    (add_nonneg zero_le_one (PeriodicBox.sobolevWeight_nonneg torusLen r d))

private def shiftSeq (r : ℝ) (d : Fin 2 → ℤ) (s : ℝ) (w : L1Seq) (n : Fin 2 → ℤ) : ℂ :=
  (weightRatio r (n - d) n : ℂ) * w (n - d) * shiftPhase (n - d) n s

private lemma norm_shiftSeq_le {r : ℝ} (hr : 0 ≤ r) (d : Fin 2 → ℤ) (s : ℝ) (w : L1Seq)
    (n : Fin 2 → ℤ) :
    ‖shiftSeq r d s w n‖ ≤ shiftBound r d * ‖w (n - d)‖ := by
  rw [shiftSeq, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (weightRatio_nonneg r (n - d) n)]
  calc weightRatio r (n - d) n * ‖w (n - d)‖ * ‖shiftPhase (n - d) n s‖
      ≤ ((2 : ℝ) ^ r * (1 + PeriodicBox.sobolevWeight torusLen r d)) * ‖w (n - d)‖ * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (weightRatio_sub_le hr d n) (norm_nonneg _))
          (norm_shiftPhase_le _ _ s) (norm_nonneg _)
          (mul_nonneg ((weightRatio_nonneg r (n - d) n).trans (weightRatio_sub_le hr d n))
            (norm_nonneg _))
    _ = shiftBound r d * ‖w (n - d)‖ := by dsimp only [shiftBound]; ring

private lemma summable_shiftSeq {r : ℝ} (hr : 0 ≤ r) (d : Fin 2 → ℤ) (s : ℝ) (w : L1Seq) :
    Summable (fun n ↦ ‖shiftSeq r d s w n‖) ∧
      (∑' n, ‖shiftSeq r d s w n‖) ≤ shiftBound r d * ‖w‖ := by
  have hshift : HasSum (fun n : Fin 2 → ℤ ↦ ‖w (n - d)‖) ‖w‖ :=
    (Equiv.subRight d).hasSum_iff.mpr (lp.hasSum_norm_one w)
  have hdom : HasSum (fun n : Fin 2 → ℤ ↦ shiftBound r d * ‖w (n - d)‖) (shiftBound r d * ‖w‖) :=
    hshift.mul_left (shiftBound r d)
  have hsum : Summable (fun n ↦ ‖shiftSeq r d s w n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_shiftSeq_le hr d s w) hdom.summable
  exact ⟨hsum, (hsum.tsum_le_tsum (norm_shiftSeq_le hr d s w) hdom.summable).trans_eq hdom.tsum_eq⟩

private def shiftCLM {r : ℝ} (hr : 0 ≤ r) (d : Fin 2 → ℤ) (s : ℝ) : L1Seq →L[ℂ] L1Seq :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨shiftSeq r d s w,
        memℓp_gen (by simpa using (summable_shiftSeq hr d s w).1)⟩
      map_add' := fun w₁ w₂ ↦ by
        ext n; change shiftSeq r d s (w₁ + w₂) n = shiftSeq r d s w₁ n + shiftSeq r d s w₂ n
        simp [shiftSeq, mul_add, add_mul]
      map_smul' := fun c w ↦ by
        ext n; change shiftSeq r d s (c • w) n = c * shiftSeq r d s w n
        simp only [shiftSeq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
    (shiftBound r d)
    fun w ↦ (lp.norm_le_tsum_norm _ (summable_shiftSeq hr d s w).1).trans
      (summable_shiftSeq hr d s w).2

@[simp]
private lemma shiftCLM_apply {r : ℝ} (hr : 0 ≤ r) (d : Fin 2 → ℤ) (s : ℝ) (w : L1Seq)
    (n : Fin 2 → ℤ) :
    shiftCLM hr d s w n = (weightRatio r (n - d) n : ℂ) * w (n - d) * shiftPhase (n - d) n s :=
  rfl

private lemma norm_shiftCLM_le {r : ℝ} (hr : 0 ≤ r) (d : Fin 2 → ℤ) (s : ℝ) :
    ‖shiftCLM hr d s‖ ≤ shiftBound r d :=
  LinearMap.mkContinuous_norm_le _ (shiftBound_nonneg r d) _

private lemma shiftCLM_single {r : ℝ} (hr : 0 ≤ r) (d : Fin 2 → ℤ) (s : ℝ) (m : Fin 2 → ℤ)
    (z : ℂ) :
    shiftCLM hr d s (lp.single 1 m z) =
      lp.single 1 (m + d) ((weightRatio r m (m + d) : ℂ) * z * shiftPhase m (m + d) s) := by
  ext n
  rw [shiftCLM_apply, lp.coeFn_single, lp.coeFn_single]
  by_cases h : n = m + d
  · subst h; simp [add_sub_cancel_right]
  · have hsub : n - d ≠ m := fun heq ↦ h (by rw [← heq, sub_add_cancel])
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hsub]

private lemma continuous_shiftCLM_apply {r : ℝ} (hr : 0 ≤ r) (d : Fin 2 → ℤ) (w : L1Seq) :
    Continuous fun s : ℝ ↦ shiftCLM hr d s w := by
  rw [continuous_iff_continuousAt]
  intro s₀
  refine lp.tendsto_apply_of_tendsto_apply_single (by simp : (1 : ℝ≥0∞) ≠ ∞)
    (Eventually.of_forall fun s ↦ norm_shiftCLM_le hr d s) (fun m z ↦ ?_) w
  simp_rw [shiftCLM_single]
  exact ((lp.isometry_single (E := fun _ : Fin 2 → ℤ ↦ ℂ) (p := 1) (m + d)).continuous.comp
    (continuous_const.mul (continuous_shiftPhase m (m + d)))).continuousAt

private lemma continuous_shiftCLM_comp {r : ℝ} (hr : 0 ≤ r) (d : Fin 2 → ℤ) {g : ℝ → ℝ}
    (hg : Continuous g) {z : ℝ → L1Seq} (hz : Continuous z) :
    Continuous fun τ : ℝ ↦ shiftCLM hr d (g τ) (z τ) := by
  rw [Metric.continuous_iff]
  intro τ₀ ε hε
  have hM1 : 0 < shiftBound r d + 1 := by linarith [shiftBound_nonneg r d]
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp
    ((continuous_shiftCLM_apply hr d (z τ₀)).comp hg).continuousAt (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hz.continuousAt
    (ε / (2 * (shiftBound r d + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ ↦ ?_⟩
  rw [dist_eq_norm]
  have ha : ‖shiftCLM hr d (g τ) (z τ - z τ₀)‖ < ε / 2 := by
    have hz_lt : ‖z τ - z τ₀‖ < ε / (2 * (shiftBound r d + 1)) := by
      rw [← dist_eq_norm]; exact h2 (hτ.trans_le (min_le_right _ _))
    calc ‖shiftCLM hr d (g τ) (z τ - z τ₀)‖
        ≤ shiftBound r d * ‖z τ - z τ₀‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_shiftCLM_le hr d (g τ)) (norm_nonneg _))
      _ ≤ (shiftBound r d + 1) * ‖z τ - z τ₀‖ := by gcongr; linarith
      _ < (shiftBound r d + 1) * (ε / (2 * (shiftBound r d + 1))) := by gcongr
      _ = ε / 2 := by field_simp [hM1.ne']
  have hb : ‖shiftCLM hr d (g τ) (z τ₀) - shiftCLM hr d (g τ₀) (z τ₀)‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact h1 (hτ.trans_le (min_le_left _ _))
  calc ‖shiftCLM hr d (g τ) (z τ) - shiftCLM hr d (g τ₀) (z τ₀)‖
      = ‖shiftCLM hr d (g τ) (z τ - z τ₀) +
          (shiftCLM hr d (g τ) (z τ₀) - shiftCLM hr d (g τ₀) (z τ₀))‖ := by rw [map_sub]; abel_nf
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

private lemma norm_inv_sobolevWeight_mul_le {r : ℝ} (hr : 0 ≤ r) (n : Fin 2 → ℤ) (z : ℂ) :
    ‖(PeriodicBox.sobolevWeight torusLen r n : ℂ)⁻¹ * z‖ ≤ ‖z‖ := by
  have hw1 : 1 ≤ PeriodicBox.sobolevWeight torusLen r n :=
    PeriodicBox.one_le_sobolevWeight torusLen hr n
  have hinv : (PeriodicBox.sobolevWeight torusLen r n)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by linarith)]; exact hw1
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact (mul_le_mul_of_nonneg_right hinv (norm_nonneg z)).trans_eq (one_mul _)

private def deweightSeq (r : ℝ) (w : L1Seq) (n : Fin 2 → ℤ) : ℂ :=
  (PeriodicBox.sobolevWeight torusLen r n : ℂ)⁻¹ * w n

private lemma summable_deweightSeq {r : ℝ} (hr : 0 ≤ r) (w : L1Seq) :
    Summable (fun n ↦ ‖deweightSeq r w n‖) ∧ (∑' n, ‖deweightSeq r w n‖) ≤ 1 * ‖w‖ := by
  have hsum : Summable (fun n ↦ ‖deweightSeq r w n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_inv_sobolevWeight_mul_le hr n (w n)) (lp.hasSum_norm_one w).summable
  refine ⟨hsum, ?_⟩
  rw [one_mul]
  exact (hsum.tsum_le_tsum (fun n ↦ norm_inv_sobolevWeight_mul_le hr n (w n))
    (lp.hasSum_norm_one w).summable).trans_eq (lp.hasSum_norm_one w).tsum_eq

private def deweightCLM {r : ℝ} (hr : 0 ≤ r) : L1Seq →L[ℂ] L1Seq :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨deweightSeq r w,
        memℓp_gen (by simpa using (summable_deweightSeq hr w).1)⟩
      map_add' := fun w₁ w₂ ↦ by
        ext n; change deweightSeq r (w₁ + w₂) n = deweightSeq r w₁ n + deweightSeq r w₂ n
        simp [deweightSeq, mul_add]
      map_smul' := fun c w ↦ by
        ext n; change deweightSeq r (c • w) n = c * deweightSeq r w n
        simp only [deweightSeq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
    1
    fun w ↦ (lp.norm_le_tsum_norm _ (summable_deweightSeq hr w).1).trans
      (summable_deweightSeq hr w).2

@[simp]
private lemma deweightCLM_apply {r : ℝ} (hr : 0 ≤ r) (w : L1Seq) (n : Fin 2 → ℤ) :
    deweightCLM hr w n = (PeriodicBox.sobolevWeight torusLen r n : ℂ)⁻¹ * w n := rfl

private lemma deweightCLM_shiftCLM {r : ℝ} (hr : 0 ≤ r) (d : Fin 2 → ℤ) (s : ℝ) (w : L1Seq) :
    deweightCLM hr (shiftCLM hr d s w) =
      shiftCLM (le_rfl : (0 : ℝ) ≤ 0) d s (deweightCLM hr w) := by
  ext n
  have hwn : (PeriodicBox.sobolevWeight torusLen r n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (PeriodicBox.sobolevWeight_pos torusLen r n).ne'
  rw [deweightCLM_apply, shiftCLM_apply, shiftCLM_apply, deweightCLM_apply, weightRatio_zero,
    Complex.ofReal_one, one_mul, weightRatio, Complex.ofReal_div]
  field_simp [hwn]

private def forcingCurveLP (N : ℕ) (r : ℝ) (σ : ℝ) : L1Seq :=
  ∑ n ∈ forcingSupportFinset N,
    lp.single 1 n ((PeriodicBox.sobolevWeight torusLen r n : ℂ) * pertForcing n σ)

private lemma continuous_forcingCurveLP (N : ℕ) (r : ℝ) : Continuous (forcingCurveLP N r) :=
  continuous_finsetSum _ fun n _ ↦
    (lp.isometry_single (E := fun _ : Fin 2 → ℤ ↦ ℂ) (p := 1) n).continuous.comp
      (continuous_const.mul (continuous_pertForcing n))

private lemma forcingCurveLP_apply_of_le_stageTime {N : ℕ} (r : ℝ) {σ : ℝ}
    (hσ : σ ≤ stageTime N) (n : Fin 2 → ℤ) :
    forcingCurveLP N r σ n =
      (PeriodicBox.sobolevWeight torusLen r n : ℂ) * pertForcing n σ := by
  rw [forcingCurveLP, lp.coeFn_sum, Finset.sum_apply]
  by_cases hn : n ∈ forcingSupportFinset N
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [Pi.single_eq_of_ne (Ne.symm hmn)]
    · exact fun hnot ↦ (hnot hn).elim
  · rw [pertForcing_eq_zero_of_notMem_forcingSupportFinset hσ hn, mul_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hne : n ≠ m := fun h ↦ hn (h ▸ hm)
    simp [Pi.single_eq_of_ne hne]

private lemma deweightCLM_forcingCurveLP (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (σ : ℝ) :
    deweightCLM hr (forcingCurveLP N r σ) = forcingCurveLP N 0 σ := by
  ext n
  have hwn : (PeriodicBox.sobolevWeight torusLen r n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (PeriodicBox.sobolevWeight_pos torusLen r n).ne'
  rw [deweightCLM_apply, forcingCurveLP, forcingCurveLP, lp.coeFn_sum, lp.coeFn_sum,
    Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hnm : n = m
  · subst hnm
    rw [lp.coeFn_single, lp.coeFn_single, Pi.single_eq_same, Pi.single_eq_same,
      inv_mul_cancel_left₀ hwn]
    simp [PeriodicBox.sobolevWeight_def]
  · simp [Pi.single_eq_of_ne hnm]

private def volterraForcing (N : ℕ) (r : ℝ) (u : ℝ) : L1Seq :=
  - ∫ τ in (0 : ℝ)..u, forcingCurveLP N r (stageTime N - τ)

private lemma continuous_volterraForcing (N : ℕ) (r : ℝ) : Continuous (volterraForcing N r) :=
  (intervalIntegral.continuous_primitive (fun a b ↦
    ((continuous_forcingCurveLP N r).comp
      (continuous_const.sub continuous_id)).intervalIntegrable a b) 0).neg

private lemma deweightCLM_volterraForcing (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    deweightCLM hr (volterraForcing N r u) = volterraForcing N 0 u := by
  have hint : IntervalIntegrable (fun τ ↦ forcingCurveLP N r (stageTime N - τ)) volume 0 u :=
    ((continuous_forcingCurveLP N r).comp
      (continuous_const.sub continuous_id)).intervalIntegrable 0 u
  rw [volterraForcing, volterraForcing, map_neg,
    ← (deweightCLM hr).intervalIntegral_comp_comm hint]
  simp_rw [deweightCLM_forcingCurveLP N hr]

private def volterraOp (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (τ : ℝ) : L1Seq →L[ℂ] L1Seq :=
  - ∑ k ∈ Finset.range (N + 2),
      (potR k (stageTime N - τ) : ℂ) •
        (shiftCLM hr (resL k) (stageTime N - τ) + shiftCLM hr (-resL k) (stageTime N - τ))

private lemma volterraOp_apply (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (τ : ℝ) (w : L1Seq) :
    volterraOp N hr τ w =
      - ∑ k ∈ Finset.range (N + 2), (potR k (stageTime N - τ) : ℂ) •
        (shiftCLM hr (resL k) (stageTime N - τ) w +
          shiftCLM hr (-resL k) (stageTime N - τ) w) := by
  simp only [volterraOp, neg_apply, sum_apply, smul_apply, add_apply]

private def volterraBound (N : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 2), 8 * betaSeq k * (shiftBound r (resL k) + shiftBound r (-resL k))

private lemma volterraBound_nonneg (N : ℕ) (r : ℝ) : 0 ≤ volterraBound N r :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (by positivity) (betaSeq_nonneg k))
    (add_nonneg (shiftBound_nonneg r _) (shiftBound_nonneg r _))

private lemma continuous_volterraOp_apply (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (w : L1Seq) :
    Continuous fun τ : ℝ ↦ volterraOp N hr τ w := by
  simp_rw [volterraOp_apply]
  refine (continuous_finsetSum _ fun k _ ↦ ?_).neg
  exact (Complex.continuous_ofReal.comp ((continuous_potR k).comp
    (continuous_const.sub continuous_id))).smul
    (((continuous_shiftCLM_apply hr (resL k) w).comp (continuous_const.sub continuous_id)).add
      ((continuous_shiftCLM_apply hr (-resL k) w).comp (continuous_const.sub continuous_id)))

private lemma continuous_volterraOp_comp (N : ℕ) {r : ℝ} (hr : 0 ≤ r) {z : ℝ → L1Seq}
    (hz : Continuous z) :
    Continuous fun τ : ℝ ↦ volterraOp N hr τ (z (stageTime N - τ)) := by
  simp_rw [volterraOp_apply]
  have hsub : Continuous fun τ : ℝ ↦ stageTime N - τ := continuous_const.sub continuous_id
  refine (continuous_finsetSum _ fun k _ ↦ ?_).neg
  exact (Complex.continuous_ofReal.comp ((continuous_potR k).comp hsub)).smul
    ((continuous_shiftCLM_comp hr (resL k) hsub (hz.comp hsub)).add
      (continuous_shiftCLM_comp hr (-resL k) hsub (hz.comp hsub)))

private lemma norm_volterraOp_apply_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (τ : ℝ) (w : L1Seq) :
    ‖volterraOp N hr τ w‖ ≤ volterraBound N r * ‖w‖ := by
  have hop : ‖volterraOp N hr τ‖ ≤ volterraBound N r := by
    rw [volterraOp, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (potR_nonneg k _)]
    exact mul_le_mul (potR_le k _)
      ((norm_add_le _ _).trans (add_le_add (norm_shiftCLM_le hr _ _) (norm_shiftCLM_le hr _ _)))
      (norm_nonneg _) (mul_nonneg (by positivity) (betaSeq_nonneg k))
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg w))

private lemma deweightCLM_volterraOp (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (τ : ℝ) (w : L1Seq) :
    deweightCLM hr (volterraOp N hr τ w) =
      volterraOp N (le_rfl : (0 : ℝ) ≤ 0) τ (deweightCLM hr w) := by
  simp only [volterraOp_apply, map_neg, map_sum, map_smul, map_add, deweightCLM_shiftCLM]

private lemma exists_unique_volterraSol (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ v : ℝ → L1Seq,
      ContinuousOn v (Icc 0 (stageTime N)) ∧
      (∀ u ∈ Icc 0 (stageTime N),
        v u = volterraForcing N r u + ∫ τ in (0 : ℝ)..u, volterraOp N hr τ (v τ)) ∧
      (∀ w : ℝ → L1Seq, ContinuousOn w (Icc 0 (stageTime N)) →
        (∀ u ∈ Icc 0 (stageTime N),
          w u = volterraForcing N r u + ∫ τ in (0 : ℝ)..u, volterraOp N hr τ (w τ)) →
        ∀ u ∈ Icc 0 (stageTime N), w u = v u) := by
  obtain ⟨v, hv_cont, hv_eq, hv_uniq, _⟩ :=
    PeriodicBox.exists_unique_volterra_stronglyContinuous
      (X := L1Seq) (stageTime_nonneg N) (volterraBound_nonneg N r)
      (S := fun _ ↦ ContinuousLinearMap.id ℂ L1Seq) (B := volterraOp N hr)
      (fun _ ↦ continuous_const) (fun _ _ ↦ le_rfl)
      (fun w ↦ (continuous_volterraOp_apply N hr w).continuousOn)
      (fun τ _ w ↦ norm_volterraOp_apply_le N hr τ w)
      (continuous_volterraForcing N r).continuousOn
  exact ⟨v, hv_cont, hv_eq, hv_uniq⟩

/-- Existence of the `N`-th backward-truncated perturbation curve in `ℓ¹(ℤ², ℂ)` vanishing on
`[stageTime N, ∞)`, constant on `(-∞, 0]`, satisfying the backward integral identity on
`(-∞, stageTime N]`, and lifting continuously to every Sobolev-weighted `ℓ¹_r` space (`0 ≤ r`). -/
theorem exists_pertTruncLP (N : ℕ) :
    ∃ c : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1,
      Continuous c ∧
      (∀ {t : ℝ}, stageTime N ≤ t → c t = 0) ∧
      (∀ {t : ℝ}, t ≤ 0 → c t = c 0) ∧
      (∀ (n : Fin 2 → ℤ) {t : ℝ}, t ≤ stageTime N →
        (c t : (Fin 2 → ℤ) → ℂ) n =
          - ∫ s in t..(stageTime N),
            ((∑ m ∈ ({n - resL (activePotIdx s), n + resL (activePotIdx s)} :
                Finset (Fin 2 → ℤ)),
              (c s : (Fin 2 → ℤ) → ℂ) m * (potV (n - m) s : ℂ) *
                (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (s : ℂ)) -
                  Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (s : ℂ)))) +
              pertForcing n s)) ∧
      (∀ {r : ℝ}, 0 ≤ r →
        ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1,
          Continuous F ∧
          ∀ (t : ℝ) (n : Fin 2 → ℤ),
            (F t : (Fin 2 → ℤ) → ℂ) n =
              (PeriodicBox.sobolevWeight torusLen r n : ℂ) *
                (c t : (Fin 2 → ℤ) → ℂ) n) := by
  let T := stageTime N
  have hT : 0 ≤ T := stageTime_nonneg N
  obtain ⟨v₀, hv₀_cont, hv₀_eq, hv₀_uniq⟩ := exists_unique_volterraSol N (le_rfl : (0 : ℝ) ≤ 0)
  let c : ℝ → L1Seq := fun t ↦ v₀ (Set.projIcc 0 T hT (T - t))
  have hc_cont : Continuous c :=
    (continuousOn_iff_continuous_domRestrict.mp hv₀_cont).comp
      (continuous_projIcc.comp (continuous_const.sub continuous_id))
  have hv₀_zero : v₀ 0 = 0 := by simp [hv₀_eq 0 ⟨le_rfl, hT⟩, volterraForcing]
  have hc_ge : ∀ {t : ℝ}, T ≤ t → c t = 0 := fun {t} ht ↦ by
    change v₀ (Set.projIcc 0 T hT (T - t)) = 0
    rw [Set.projIcc_of_le_left hT (sub_nonpos.mpr ht)]; exact hv₀_zero
  have hc_le : ∀ {t : ℝ}, t ≤ 0 → c t = c 0 := fun {t} ht ↦ by
    change v₀ (Set.projIcc 0 T hT (T - t)) = v₀ (Set.projIcc 0 T hT (T - 0))
    rw [Set.projIcc_of_right_le hT (by linarith), Set.projIcc_of_right_le hT (by linarith)]
  have hc_mem : ∀ {t : ℝ}, t ∈ Icc 0 T → c t = v₀ (T - t) := fun {t} ht ↦ by
    change v₀ (Set.projIcc 0 T hT (T - t)) = v₀ (T - t)
    rw [Set.projIcc_of_mem hT ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩]
  have hB_cont : Continuous fun τ : ℝ ↦ volterraOp N (le_rfl : (0 : ℝ) ≤ 0) τ (c (T - τ)) :=
    continuous_volterraOp_comp N le_rfl hc_cont
  let coup (n : Fin 2 → ℤ) (s : ℝ) : ℂ :=
    ∑ m ∈ ({n - resL (activePotIdx s), n + resL (activePotIdx s)} : Finset (Fin 2 → ℤ)),
      (c s : (Fin 2 → ℤ) → ℂ) m * (potV (n - m) s : ℂ) * shiftPhase m n s
  have hcoup_cont (n : Fin 2 → ℤ) : Continuous (coup n) :=
    continuous_coupling_sum
      (fun m ↦ (lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 m).continuous.comp hc_cont) n
  have hint_nonneg (n : Fin 2 → ℤ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
      (c t : (Fin 2 → ℤ) → ℂ) n = - ∫ s in t..T, (coup n s + pertForcing n s) := by
    let u := T - t
    have hu : u ∈ Icc 0 T := ⟨sub_nonneg.mpr htT, sub_le_self T ht0⟩
    have hv_eq := hv₀_eq u hu
    have hcongr_B : EqOn (fun τ ↦ volterraOp N (le_rfl : (0 : ℝ) ≤ 0) τ (v₀ τ))
        (fun τ ↦ volterraOp N (le_rfl : (0 : ℝ) ≤ 0) τ (c (T - τ))) (uIcc 0 u) := by
      rw [uIcc_of_le hu.1]; intro τ hτ
      have hτT : T - τ ∈ Icc 0 T := ⟨by linarith [hτ.2, hu.2], by linarith [hτ.1]⟩
      dsimp only; rw [hc_mem hτT, sub_sub_cancel]
    have hint_B := hB_cont.intervalIntegrable (μ := volume) 0 u
    have hint_F : IntervalIntegrable (fun τ ↦ forcingCurveLP N 0 (T - τ)) volume 0 u :=
      ((continuous_forcingCurveLP N 0).comp
        (continuous_const.sub continuous_id)).intervalIntegrable 0 u
    have heval := congrArg (lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n) hv_eq
    rw [map_add, intervalIntegral.integral_congr hcongr_B,
      ← (lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n).intervalIntegral_comp_comm hint_B] at heval
    have hf_eval : lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n (volterraForcing N 0 u) =
        - ∫ s in t..T, pertForcing n s := by
      rw [volterraForcing, map_neg,
        ← (lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n).intervalIntegral_comp_comm hint_F]
      have h1 : (∫ τ in (0 : ℝ)..u,
          lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n (forcingCurveLP N 0 (T - τ))) =
          ∫ τ in (0 : ℝ)..u, pertForcing n (T - τ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hu.1] at hτ
        rw [lp.evalCLM_apply, forcingCurveLP_apply_of_le_stageTime 0 (by linarith [hτ.1]) n]
        simp [PeriodicBox.sobolevWeight_def]
      rw [h1, intervalIntegral.integral_comp_sub_left (pertForcing n) T]; simp [u, T]
    have hb_eval : (∫ τ in (0 : ℝ)..u,
        lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n
          (volterraOp N (le_rfl : (0 : ℝ) ≤ 0) τ (c (T - τ)))) =
        - ∫ s in t..T, coup n s := by
      have h1 : (∫ τ in (0 : ℝ)..u,
          lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n
            (volterraOp N (le_rfl : (0 : ℝ) ≤ 0) τ (c (T - τ)))) =
          ∫ τ in (0 : ℝ)..u, (-coup n (T - τ)) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hu.1] at hτ
        have hs_le : T - τ ≤ stageTime N := by dsimp only [T]; linarith [hτ.1]
        rw [lp.evalCLM_apply, volterraOp_apply]
        dsimp only [coup]
        rw [coupling_sum_eq_sum_range (activePotIdx_lt_of_le_stageTime hs_le)
          (fun m ↦ (c (T - τ) : (Fin 2 → ℤ) → ℂ) m) n]
        simp only [T, lp.coeFn_neg, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, lp.coeFn_add,
          Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, shiftCLM_apply,
          weightRatio_zero, Complex.ofReal_one, one_mul, sub_neg_eq_add]
      rw [h1, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left (coup n) T]; simp [u, T]
    rw [hc_mem ⟨ht0, htT⟩]
    change lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n (v₀ u) = _
    rw [heval, hf_eval, hb_eval,
      intervalIntegral.integral_add ((hcoup_cont n).intervalIntegrable t T)
        ((continuous_pertForcing n).intervalIntegrable t T)]; ring
  refine ⟨c, hc_cont, hc_ge, hc_le, fun n {t} htT ↦ ?_, fun {r} hr ↦ ?_⟩
  · change (c t : (Fin 2 → ℤ) → ℂ) n = - ∫ s in t..T, (coup n s + pertForcing n s)
    by_cases ht0 : 0 ≤ t
    · exact hint_nonneg n ht0 htT
    · push Not at ht0
      rw [hc_le ht0.le, hint_nonneg n le_rfl hT]
      have hzero : (∫ s in t..(0 : ℝ), (coup n s + pertForcing n s)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le ht0.le] at hs
        have hc0 : coup n s = 0 := Finset.sum_eq_zero fun m _ ↦ by
          simp [potV_eq_zero_of_nonpos (n - m) hs.2]
        simp [hc0, pertForcing_eq_zero_of_nonpos n hs.2]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (((hcoup_cont n).add (continuous_pertForcing n)).intervalIntegrable (μ := volume) t 0)
        (((hcoup_cont n).add (continuous_pertForcing n)).intervalIntegrable (μ := volume) 0 T)
      dsimp only [Pi.add_apply] at hsplit
      rw [← hsplit, hzero, zero_add]
  · obtain ⟨v_r, hvr_cont, hvr_eq, _⟩ := exists_unique_volterraSol N hr
    let F : ℝ → L1Seq := fun t ↦ v_r (Set.projIcc 0 T hT (T - t))
    have hF_cont : Continuous F :=
      (continuousOn_iff_continuous_domRestrict.mp hvr_cont).comp
        (continuous_projIcc.comp (continuous_const.sub continuous_id))
    have hBr_cont : Continuous fun τ : ℝ ↦ volterraOp N hr τ (F (T - τ)) :=
      continuous_volterraOp_comp N hr hF_cont
    have hdew : ∀ u ∈ Icc 0 T, deweightCLM hr (v_r u) = v₀ u := by
      refine hv₀_uniq (fun u ↦ deweightCLM hr (v_r u))
        ((deweightCLM hr).continuous.comp_continuousOn hvr_cont) fun u hu ↦ ?_
      have hcongr_r : EqOn (fun τ ↦ volterraOp N hr τ (v_r τ))
          (fun τ ↦ volterraOp N hr τ (F (T - τ))) (uIcc 0 u) := by
        rw [uIcc_of_le hu.1]; intro τ hτ
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hu.2⟩
        change volterraOp N hr τ (v_r τ) =
          volterraOp N hr τ (v_r (Set.projIcc 0 T hT (T - (T - τ))))
        rw [sub_sub_cancel, Set.projIcc_of_mem hT hτT]
      have hint_r := hBr_cont.intervalIntegrable (μ := volume) 0 u
      rw [hvr_eq u hu, map_add, deweightCLM_volterraForcing N hr u,
        intervalIntegral.integral_congr hcongr_r,
        ← (deweightCLM hr).intervalIntegral_comp_comm hint_r]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hu.1] at hτ
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hu.2⟩
      rw [deweightCLM_volterraOp N hr τ]
      change volterraOp N le_rfl τ (deweightCLM hr (v_r (Set.projIcc 0 T hT (T - (T - τ))))) = _
      rw [sub_sub_cancel, Set.projIcc_of_mem hT hτT]
    refine ⟨F, hF_cont, fun t n ↦ ?_⟩
    let u := (Set.projIcc 0 T hT (T - t) : ℝ)
    have hu : u ∈ Icc 0 T := (Set.projIcc 0 T hT (T - t)).2
    have hpt : (PeriodicBox.sobolevWeight torusLen r n : ℂ)⁻¹ * v_r u n = v₀ u n := by
      simpa only [deweightCLM_apply] using congrArg (fun x : L1Seq ↦ x n) (hdew u hu)
    have hwn : (PeriodicBox.sobolevWeight torusLen r n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (PeriodicBox.sobolevWeight_pos torusLen r n).ne'
    change v_r u n = (PeriodicBox.sobolevWeight torusLen r n : ℂ) * v₀ u n
    rw [← hpt, mul_inv_cancel_left₀ hwn]

/-- Bundled `ℓ¹(ℤ², ℂ)` curve of the `N`-th backward-truncated perturbation. -/
def pertTruncLP (N : ℕ) : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1 :=
  Classical.choose (exists_pertTruncLP N)

/-- Definitional expansion of `pertTruncLP`. -/
theorem pertTruncLP_def (N : ℕ) :
    pertTruncLP N = Classical.choose (exists_pertTruncLP N) := rfl

/-- Mode `n` at time `t` of the `N`-th backward-truncated perturbation. -/
def pertTrunc (N : ℕ) (n : Fin 2 → ℤ) (t : ℝ) : ℂ :=
  (pertTruncLP N t : (Fin 2 → ℤ) → ℂ) n

/-- Definitional expansion of `pertTrunc`. -/
theorem pertTrunc_def (N : ℕ) (n : Fin 2 → ℤ) (t : ℝ) :
    pertTrunc N n t = (pertTruncLP N t : (Fin 2 → ℤ) → ℂ) n := rfl

/-- Continuity of the bundled `ℓ¹(ℤ², ℂ)` perturbation curve `pertTruncLP N`. -/
@[fun_prop]
theorem continuous_pertTruncLP (N : ℕ) : Continuous (pertTruncLP N) :=
  (Classical.choose_spec (exists_pertTruncLP N)).1

/-- Continuity of `pertTrunc N n` on `ℝ` for every `N : ℕ` and lattice mode `n`. -/
@[fun_prop]
theorem continuous_pertTrunc (N : ℕ) (n : Fin 2 → ℤ) : Continuous (pertTrunc N n) :=
  (lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n).continuous.comp (continuous_pertTruncLP N)

/-- Vanishing of `pertTrunc N n t` for all `t ≥ stageTime N`. -/
theorem pertTrunc_eq_zero_of_stageTime_le {N : ℕ} {t : ℝ} (ht : stageTime N ≤ t)
    (n : Fin 2 → ℤ) : pertTrunc N n t = 0 := by
  have h : pertTruncLP N t = 0 := (Classical.choose_spec (exists_pertTruncLP N)).2.1 ht
  rw [pertTrunc_def, h]; rfl

/-- Terminal condition `pertTrunc N n (stageTime N) = 0`. -/
@[simp, grind =]
theorem pertTrunc_stageTime (N : ℕ) (n : Fin 2 → ℤ) : pertTrunc N n (stageTime N) = 0 :=
  pertTrunc_eq_zero_of_stageTime_le le_rfl n

/-- Constancy of `pertTrunc N n t` on `(-∞, 0]`. -/
theorem pertTrunc_eq_of_nonpos (N : ℕ) (n : Fin 2 → ℤ) {t : ℝ} (ht : t ≤ 0) :
    pertTrunc N n t = pertTrunc N n 0 := by
  have h : pertTruncLP N t = pertTruncLP N 0 :=
    (Classical.choose_spec (exists_pertTruncLP N)).2.2.1 ht
  rw [pertTrunc_def, pertTrunc_def, h]

/-- Continuous Sobolev-weighted `ℓ¹` lift of `pertTrunc N` for every regularity `r ≥ 0`. -/
theorem exists_lp_sobolevWeight_pertTrunc (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1,
      Continuous F ∧
      ∀ (t : ℝ) (n : Fin 2 → ℤ),
        (F t : (Fin 2 → ℤ) → ℂ) n =
          (PeriodicBox.sobolevWeight torusLen r n : ℂ) * pertTrunc N n t :=
  (Classical.choose_spec (exists_pertTruncLP N)).2.2.2.2 hr

/-- Backward integral equation satisfied by `pertTrunc N n` on `(-∞, stageTime N]`. -/
theorem pertTrunc_eq_neg_integral (N : ℕ) (n : Fin 2 → ℤ) {t : ℝ} (ht : t ≤ stageTime N) :
    pertTrunc N n t =
      - ∫ s in t..(stageTime N),
        ((∑ m ∈ ({n - resL (activePotIdx s), n + resL (activePotIdx s)} : Finset (Fin 2 → ℤ)),
            pertTrunc N m s * (potV (n - m) s : ℂ) *
              (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (s : ℂ)) -
                Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (s : ℂ)))) +
          pertForcing n s) :=
  (Classical.choose_spec (exists_pertTruncLP N)).2.2.2.1 n ht

private lemma potV_stageTime (N : ℕ) (d : Fin 2 → ℤ) : potV d (stageTime N) = 0 := by
  rw [potV_eq_sum_range_of_le_stageTime le_rfl d]
  exact Finset.sum_eq_zero fun k _ ↦ by simp

private lemma pertForcing_stageTime (N : ℕ) (n : Fin 2 → ℤ) : pertForcing n (stageTime N) = 0 := by
  rw [pertForcing_def, Finset.sum_eq_zero fun m _ ↦ by simp [potV_stageTime],
    Finset.sum_eq_zero fun m _ ↦ by simp [potV_stageTime], sub_self]

/-- Pointwise differential equation satisfied by `pertTrunc N n` for all `t ≤ stageTime N`. -/
theorem hasDerivAt_pertTrunc (N : ℕ) (n : Fin 2 → ℤ) {t : ℝ} (ht : t ≤ stageTime N) :
    HasDerivAt (pertTrunc N n)
      ((∑ m ∈ ({n - resL (activePotIdx t), n + resL (activePotIdx t)} : Finset (Fin 2 → ℤ)),
          pertTrunc N m t * (potV (n - m) t : ℂ) *
            (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
              Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)))) +
        pertForcing n t) t := by
  let R (s : ℝ) : ℂ :=
    (∑ m ∈ ({n - resL (activePotIdx s), n + resL (activePotIdx s)} : Finset (Fin 2 → ℤ)),
        pertTrunc N m s * (potV (n - m) s : ℂ) * shiftPhase m n s) +
      pertForcing n s
  have hR_cont : Continuous R :=
    (continuous_coupling_sum (continuous_pertTrunc N) n).add (continuous_pertForcing n)
  let G (x : ℝ) : ℂ := ∫ s in (stageTime N)..x, R s
  have hG_der (x : ℝ) : HasDerivAt G (R x) x :=
    intervalIntegral.integral_hasDerivAt_right (hR_cont.intervalIntegrable (stageTime N) x)
      (hR_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hR_cont.continuousAt
  have heq_Iic : EqOn (pertTrunc N n) G (Iic (stageTime N)) := fun x hx ↦ by
    rw [pertTrunc_eq_neg_integral N n hx, intervalIntegral.integral_symm (stageTime N) x, neg_neg]
    rfl
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact (hG_der t).congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds hlt] with x hx using heq_Iic hx.le)
  · have hRT : R (stageTime N) = 0 := by
      have hc0 : (∑ m ∈ ({n - resL (activePotIdx (stageTime N)),
            n + resL (activePotIdx (stageTime N))} : Finset (Fin 2 → ℤ)),
          pertTrunc N m (stageTime N) * (potV (n - m) (stageTime N) : ℂ) *
            shiftPhase m n (stageTime N)) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [potV_stageTime]
      exact add_eq_zero_iff_eq_neg.mpr (by rw [hc0, pertForcing_stageTime, neg_zero])
    have hleft : HasDerivWithinAt (pertTrunc N n) (R (stageTime N))
        (Iic (stageTime N)) (stageTime N) :=
      (hG_der (stageTime N)).hasDerivWithinAt.congr heq_Iic (heq_Iic le_rfl)
    have hright : HasDerivWithinAt (pertTrunc N n) (R (stageTime N))
        (Ici (stageTime N)) (stageTime N) := by
      rw [hRT]
      exact (hasDerivAt_const (stageTime N) (0 : ℂ)).hasDerivWithinAt.congr
        (fun x hx ↦ pertTrunc_eq_zero_of_stageTime_le hx n) (pertTrunc_stageTime N n)
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion

/-- Vanishing derivative of `pertTrunc N n` on `[stageTime N, ∞)`. -/
theorem hasDerivAt_pertTrunc_of_stageTime_le (N : ℕ) (n : Fin 2 → ℤ) {t : ℝ}
    (ht : stageTime N ≤ t) : HasDerivAt (pertTrunc N n) 0 t := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · refine (hasDerivAt_pertTrunc N n le_rfl).congr_deriv ?_
    rw [Finset.sum_eq_zero fun m _ ↦ by simp [potV_stageTime], pertForcing_stageTime, add_zero]
  · exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hgt] with x hx using pertTrunc_eq_zero_of_stageTime_le hx.le n)

/-- Global differentiability of `pertTrunc N n` on `ℝ`. -/
theorem differentiable_pertTrunc (N : ℕ) (n : Fin 2 → ℤ) : Differentiable ℝ (pertTrunc N n) :=
  fun t ↦ by
    rcases le_total t (stageTime N) with ht | ht
    · exact (hasDerivAt_pertTrunc N n ht).differentiableAt
    · exact (hasDerivAt_pertTrunc_of_stageTime_le N n ht).differentiableAt

end Papers.arxiv_2305_15939
