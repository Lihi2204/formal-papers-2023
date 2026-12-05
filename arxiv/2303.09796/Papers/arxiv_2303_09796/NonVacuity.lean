module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher, William Rundell,
   "Nonlinearity parameter imaging in the frequency domain", arXiv:2303.09796,
   https://arxiv.org/abs/2303.09796. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09796.FrozenNewton
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Non-Vacuity and Joint Hypothesis Satisfiability on Infinite-Dimensional Spaces

This module constructs concrete, non-degenerate infinite-dimensional realizations showing that
the hypotheses of the main theorems of Kaltenbacher & Rundell (`arXiv:2303.09796`,
`BB16.tex`) are jointly consistent:

1. `joint_nonvacuity_spectral_and_modes`: exhibits the unbounded-spectrum diagonal damping
   eigenvalues `μ_j = 1`, `λ_j = (j + 1)²`, `ρ_j = (j + 1)²` (`b = 1`) together with geometric
   mode amplitudes `ψ_m = (1 / 2)^(m + 1)` satisfying the root-disjointness condition
   (`diagonalDamping_satisfies_rootDisjointness`), non-resonance for all `(j, m) : ℕ × ℕ`,
   and strict nonvanishing `tildeBScalar .full ψ m ≠ 0` for all `m : ℕ`. (This unbounded
   elliptic scaling has `λ_j → ∞` and therefore does not satisfy the Weierstrass spectral
   summability hypothesis `hsumm_spec` used in the Lean proofs of Lemma 3.1 and Theorem 3.1.)
2. `joint_nonvacuity_spectral_and_modes_summable`: exhibits the compact-spectrum scaling
   `μ_j = 1`, `λ_j = (j + 1)⁻²`, `ρ_j = (j + 1)⁻²` (`b = 1`) with `ψ_m = (1 / 2)^(m + 1)`
   jointly satisfying all spectral nondegeneracy, non-resonance, `hsumm_spec` summability,
   root-disjointness, and mode-nonvanishing hypotheses of `linearized_hankel_coeff_eq_zero`
   and `linearizedForward_injective_at_zero`.
3. `joint_nonvacuity_frozen_newton_stopping_rule`: exhibits a geometric regularization schedule
   `α_n = (1 / 16) * (1 / 2)^n` and an explicit stopping rule `n_*(δ) = ⌊log(1 / δ)⌋`
   jointly satisfying all stopping-index hypotheses of Theorem 3.2
   (`frozenNewton_convergence_noisy`), confirming that `n_*(δ) → ∞` and the amended Eq. (28)
   condition hold simultaneously.
-/

open Filter Topology Metric
open scoped BigOperators ENNReal

namespace Papers.arxiv_2303_09796

public section

/-- Concrete geometric mode amplitudes `ψ_m = (1 / 2)^(m + 1)` with strictly positive
full multiharmonic coupling `tildeBScalar .full ψ m ≠ 0` for every harmonic `m : ℕ`. -/
noncomputable def geometricModeAmp (m : ℕ) : ℂ :=
  ((1 / 2 : ℂ)) ^ (m + 1)

private lemma half_cpow_re (k : ℕ) :
    (((1 / 2 : ℂ)) ^ k).re = ((1 / 2 : ℝ)) ^ k := by
  have hcast : ((1 / 2 : ℂ)) = (((1 / 2 : ℝ)) : ℂ) := by norm_num
  rw [hcast, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem geometricModeAmp_tildeBScalar_ne_zero (m : ℕ) :
    tildeBScalar .full geometricModeAmp m ≠ 0 := by
  rw [tildeBScalar_full]
  have hsum :
      Summable (fun r : ℕ ↦ star (geometricModeAmp r) * geometricModeAmp (r + m + 1)) := by
    have hgeom : Summable (fun r : ℕ ↦ ((1 / 4 : ℝ)) ^ r) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_norm_bounded (hgeom.mul_left ((1 / 2 : ℝ) ^ (m + 3))) fun r ↦ ?_
    simp only [geometricModeAmp, star_pow, Complex.star_def, map_div₀, map_one, map_ofNat,
      norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat]
    have hpow :
        ((1 / 2 : ℝ)) ^ (r + 1) * ((1 / 2 : ℝ)) ^ (r + m + 1 + 1) =
          ((1 / 2 : ℝ)) ^ (m + 3) * ((1 / 4 : ℝ)) ^ r := by
      have h4 : (1 / 4 : ℝ) = ((1 / 2 : ℝ)) ^ 2 := by norm_num
      rw [h4, ← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    exact le_of_eq hpow
  have h0 :
      star (geometricModeAmp 0) * geometricModeAmp (0 + m + 1) =
        ((1 / 2 : ℂ)) ^ (m + 3) := by
    simp only [geometricModeAmp, zero_add, star_pow, Complex.star_def, map_div₀, map_one,
      map_ofNat, ← pow_add]
    congr 1; ring
  have hre_pos :
      0 < (((1 / 4 : ℂ)) * ∑ l ∈ Finset.range m, geometricModeAmp l * geometricModeAmp (m - 1 - l) +
        (1 / 2 : ℂ) * ∑' r : ℕ, star (geometricModeAmp r) * geometricModeAmp (r + m + 1)).re := by
    rw [Complex.add_re, Complex.mul_re, Complex.mul_re]
    have hquarter : ((1 / 4 : ℂ)).re = 1 / 4 := by norm_num
    have hquarter_im : ((1 / 4 : ℂ)).im = 0 := by norm_num
    have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
    rw [hquarter, hquarter_im, hhalf, hhalf_im, zero_mul, zero_mul, sub_zero, sub_zero]
    have hfin_nn :
        0 ≤ (∑ l ∈ Finset.range m, geometricModeAmp l * geometricModeAmp (m - 1 - l)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun l _ ↦ ?_
      simp only [geometricModeAmp, ← pow_add]
      rw [half_cpow_re]
      positivity
    have hsum_re :
        Summable (fun r : ℕ ↦ (star (geometricModeAmp r) * geometricModeAmp (r + m + 1)).re) := by
      refine Summable.of_norm_bounded hsum.norm fun r ↦ ?_
      exact Complex.abs_re_le_norm _
    have hinf_re :
        (∑' r : ℕ, star (geometricModeAmp r) * geometricModeAmp (r + m + 1)).re =
          ∑' r : ℕ, (star (geometricModeAmp r) * geometricModeAmp (r + m + 1)).re :=
      Complex.reCLM.map_tsum hsum
    have hterm_nn :
        ∀ r : ℕ, 0 ≤ (star (geometricModeAmp r) * geometricModeAmp (r + m + 1)).re := by
      intro r
      simp only [geometricModeAmp, star_pow, Complex.star_def, map_div₀, map_one, map_ofNat,
        ← pow_add]
      rw [half_cpow_re]
      positivity
    have h0_re : 0 < (star (geometricModeAmp 0) * geometricModeAmp (0 + m + 1)).re := by
      rw [h0, half_cpow_re]
      positivity
    have hinf_pos :
        0 < (∑' r : ℕ, star (geometricModeAmp r) * geometricModeAmp (r + m + 1)).re := by
      rw [hinf_re]
      exact hsum_re.tsum_pos hterm_nn 0 h0_re
    linarith
  intro hzero
  rw [hzero, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- **Joint Spectral & Multiharmonic Non-Vacuity for Unbounded Diagonal Damping**:
for `ω = 1, c = 1`, `μ_j = 1`, `λ_j = (j + 1)²`, `ρ_j = (j + 1)²`, and `ψ_m = (1 / 2)^(m + 1)`,
the spectral nondegeneracy, non-resonance, root-disjointness, and mode-nonvanishing hypotheses
from `BB16.tex` Lemma 3.1 and Theorem 3.1 (`thm:linearizeduniqueness`) hold simultaneously.
Because `μ_j = 1` and `λ_j → ∞`, this unbounded-spectrum model does not satisfy the extra
Weierstrass spectral summability condition `hsumm_spec` required by
`linearized_hankel_coeff_eq_zero` and `linearizedForward_injective_at_zero` (see
`joint_nonvacuity_spectral_and_modes_summable` for a model that satisfies `hsumm_spec`). -/
theorem joint_nonvacuity_spectral_and_modes :
    let ω : ℝ := 1
    let c : ℝ := 1
    let μ : ℕ → ℝ := fun _ ↦ 1
    let lam : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ)) ^ 2
    let ρ : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ)) ^ 2
    (∀ j : ℕ, μ j ≠ 0) ∧
    (∀ j m : ℕ, charQuadPoly ω c (μ j) (lam j) (ρ j) (((m + 1 : ℂ))⁻¹) ≠ 0) ∧
    (∀ k : ℕ, ∃ t_k : ℂ,
      charQuadPoly ω c (μ k) (lam k) (ρ k) t_k = 0 ∧
        ∀ l : ℕ, l ≠ k → charQuadPoly ω c (μ l) (lam l) (ρ l) t_k ≠ 0) ∧
    (∀ m : ℕ, tildeBScalar .full geometricModeAmp m ≠ 0) := by
  refine ⟨fun _ ↦ one_ne_zero, ?_, ?_, geometricModeAmp_tildeBScalar_ne_zero⟩
  · intro j m hroot
    rw [charQuadPoly_def] at hroot
    have him := congrArg Complex.im hroot
    have hcast_m : ((m + 1 : ℂ)) = (((m + 1 : ℝ)) : ℂ) := by norm_cast
    have hinv_c : ((m + 1 : ℂ))⁻¹ = ((((m + 1 : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [hcast_m, Complex.ofReal_inv]
    have hsq_c : (((m + 1 : ℂ))⁻¹) ^ 2 = (((((m + 1 : ℝ))⁻¹) ^ 2 : ℝ) : ℂ) := by
      rw [hinv_c, Complex.ofReal_pow]
    rw [hsq_c, hinv_c] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.zero_im] at him
    norm_num at him
    rcases him with h | h <;>
      linarith [show (0 : ℝ) < j + 1 by positivity, show (0 : ℝ) < m + 1 by positivity]
  · have hlam_inj : Function.Injective (fun j : ℕ ↦ ((((j + 1 : ℝ)) ^ 2 : ℝ) : ℂ)) := by
      intro j l h
      have h' : ((j + 1 : ℝ)) ^ 2 = ((l + 1 : ℝ)) ^ 2 := Complex.ofReal_injective h
      have h'' : (j + 1 : ℝ) = (l + 1 : ℝ) := by
        nlinarith [show (0 : ℝ) < j + 1 by positivity, show (0 : ℝ) < l + 1 by positivity]
      exact Nat.cast_injective (add_right_cancel h'')
    have hlam_ne : ∀ j : ℕ, ((((j + 1 : ℝ)) ^ 2 : ℝ) : ℂ) ≠ 0 := fun j ↦ by
      rw [ne_eq, Complex.ofReal_eq_zero]
      positivity
    have hdisj := diagonalDamping_satisfies_rootDisjointness (ω := 1) (c := 1)
      one_ne_zero one_ne_zero (1 : ℂ) hlam_inj hlam_ne
    intro k
    obtain ⟨t_k, hk0, hkl⟩ := hdisj k
    refine ⟨t_k, ?_, fun l hlk ↦ ?_⟩
    · simpa [charQuadPoly_eq_charQuadPolyC] using hk0
    · simpa [charQuadPoly_eq_charQuadPolyC] using hkl l hlk

/-- **Joint Spectral & Multiharmonic Non-Vacuity Including `hsumm_spec` (Lemma 3.1 & Theorem 3.1)**:
for `ω = 1, c = 1`, `μ_j = 1`, `λ_j = (j + 1)⁻²`, `ρ_j = (j + 1)⁻²`, and `ψ_m = (1 / 2)^(m + 1)`,
all spectral nondegeneracy, non-resonance, `hsumm_spec` summability, root-disjointness, and
mode-nonvanishing hypotheses of `linearized_hankel_coeff_eq_zero` and
`linearizedForward_injective_at_zero` hold simultaneously. -/
theorem joint_nonvacuity_spectral_and_modes_summable :
    let ω : ℝ := 1
    let c : ℝ := 1
    let μ : ℕ → ℝ := fun _ ↦ 1
    let lam : ℕ → ℝ := fun j ↦ (((j + 1 : ℝ)) ^ 2)⁻¹
    let ρ : ℕ → ℝ := fun j ↦ (((j + 1 : ℝ)) ^ 2)⁻¹
    (∀ j : ℕ, μ j ≠ 0) ∧
    (∀ j m : ℕ, charQuadPoly ω c (μ j) (lam j) (ρ j) (((m + 1 : ℂ))⁻¹) ≠ 0) ∧
    Summable (fun j : ℕ ↦ ‖(ρ j : ℂ) / (μ j : ℂ)‖ + ‖(lam j : ℂ) / (μ j : ℂ)‖) ∧
    (∀ k : ℕ, ∃ t_k : ℂ,
      charQuadPoly ω c (μ k) (lam k) (ρ k) t_k = 0 ∧
        ∀ l : ℕ, l ≠ k → charQuadPoly ω c (μ l) (lam l) (ρ l) t_k ≠ 0) ∧
    (∀ m : ℕ, tildeBScalar .full geometricModeAmp m ≠ 0) := by
  dsimp only
  refine ⟨fun _ ↦ one_ne_zero, ?_, ?_, ?_, geometricModeAmp_tildeBScalar_ne_zero⟩
  · intro j m hroot
    have hcast_m : ((m + 1 : ℂ)) = (((m + 1 : ℝ)) : ℂ) := by norm_cast
    have hinv_c : ((m + 1 : ℂ))⁻¹ = ((((m + 1 : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [hcast_m, Complex.ofReal_inv]
    have hsq_c : (((m + 1 : ℂ))⁻¹) ^ 2 = (((((m + 1 : ℝ))⁻¹) ^ 2 : ℝ) : ℂ) := by
      rw [hinv_c, Complex.ofReal_pow]
    set r₁ : ℝ := -1 + (((j + 1 : ℝ)) ^ 2)⁻¹ * ((m + 1 : ℝ)⁻¹) ^ 2
    set r₂ : ℝ := (((j + 1 : ℝ)) ^ 2)⁻¹ * ((m + 1 : ℝ)⁻¹)
    have hsplit :
        charQuadPoly 1 1 1 ((((j + 1 : ℝ)) ^ 2)⁻¹) ((((j + 1 : ℝ)) ^ 2)⁻¹)
          (((m + 1 : ℂ))⁻¹) = (r₁ : ℂ) + Complex.I * (r₂ : ℂ) := by
      rw [charQuadPoly_def, hsq_c, hinv_c]
      dsimp only [r₁, r₂]
      push_cast
      ring
    have him := congrArg Complex.im (hsplit.symm.trans hroot)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at him
    have hr₂_pos : 0 < r₂ := by
      dsimp only [r₂]
      positivity
    linarith
  · refine (summable_harmonicWeight.add summable_harmonicWeight).congr fun j ↦ ?_
    have hw_nn : 0 ≤ (((j + 1 : ℝ)) ^ 2)⁻¹ := by positivity
    simp only [Complex.ofReal_one, div_one, Complex.norm_real, Real.norm_of_nonneg hw_nn,
      harmonicWeight_def]
  · have hlam_inj : Function.Injective (fun j : ℕ ↦ (((((j + 1 : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ)) := by
      intro j l h
      have h' : (((j + 1 : ℝ)) ^ 2)⁻¹ = (((l + 1 : ℝ)) ^ 2)⁻¹ := Complex.ofReal_injective h
      have h'' : ((j + 1 : ℝ)) ^ 2 = ((l + 1 : ℝ)) ^ 2 := by
        simpa only [inv_inv] using congrArg Inv.inv h'
      have h''' : (j + 1 : ℝ) = (l + 1 : ℝ) := by
        nlinarith [show (0 : ℝ) < j + 1 by positivity, show (0 : ℝ) < l + 1 by positivity]
      exact Nat.cast_injective (add_right_cancel h''')
    have hlam_ne : ∀ j : ℕ, (((((j + 1 : ℝ)) ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 := fun j ↦ by
      rw [ne_eq, Complex.ofReal_eq_zero]
      positivity
    have hdisj := diagonalDamping_satisfies_rootDisjointness (ω := 1) (c := 1)
      one_ne_zero one_ne_zero (1 : ℂ) hlam_inj hlam_ne
    intro k
    obtain ⟨t_k, hk0, hkl⟩ := hdisj k
    refine ⟨t_k, ?_, fun l hlk ↦ ?_⟩
    · simpa [charQuadPoly_eq_charQuadPolyC] using hk0
    · simpa [charQuadPoly_eq_charQuadPolyC] using hkl l hlk

/-- **Joint Non-Vacuity for Regularized Frozen Newton Convergence (Theorem 3.2, Eq. (28))**:
with `α_n = (1 / 16) * (1 / 2)^n` and explicit stopping index `n_*(δ) = ⌊log(1 / δ)⌋`,
`n_*(δ) → ∞` as `δ → 0⁺` and the amended Eq. (28) condition
`δ ∑_{j < n_*(δ)} q^j α_{n_*(δ) - 1 - j}^{-1/2} → 0` hold simultaneously. -/
theorem joint_nonvacuity_frozen_newton_stopping_rule
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    let α : ℕ → ℝ := fun n ↦ (1 / 16 : ℝ) * ((1 / 2 : ℝ)) ^ n
    let n_star : ℝ → ℕ := fun δ ↦ Nat.floor (Real.log (1 / δ))
    (∀ n, 0 < α n) ∧
    Tendsto α atTop (𝓝 0) ∧
    Tendsto n_star (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Tendsto (fun δ : ℝ ↦
      δ * ∑ j ∈ Finset.range (n_star δ), q ^ j * (α (n_star δ - 1 - j)) ^ (-(1 / 2 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  dsimp only
  refine ⟨fun n ↦ by positivity, ?_, ?_, ?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 16 : ℝ)
  · have hinv : Tendsto (fun δ : ℝ ↦ 1 / δ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hlog : Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Real.tendsto_log_atTop.comp hinv
    rw [Filter.tendsto_atTop] at hlog ⊢
    intro N
    filter_upwards [hlog (N : ℝ)] with δ hδN
    exact Nat.le_floor hδN
  · set s : ℝ := Real.sqrt 2
    have hs_pos : 0 < s := by positivity
    have hs_gt1 : 1 < s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hqs_lt1 : q / s < 1 := by
      rw [div_lt_one hs_pos]
      linarith
    set C : ℝ := 4 / (1 - q / s)
    have hC_pos : 0 < C := div_pos (by norm_num) (sub_pos.mpr hqs_lt1)
    have hbound_top :
        Tendsto (fun δ : ℝ ↦ C * (δ * s ^ (Nat.floor (Real.log (1 / δ)))))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hrpow_zero :
          Tendsto (fun δ : ℝ ↦ δ ^ (1 - Real.log 2 / 2)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have hexp : 0 < 1 - Real.log 2 / 2 := by
          have hlog2 : Real.log 2 < 1 := by
            rw [← Real.log_exp 1]
            have hexp1 : (2 : ℝ) < Real.exp 1 := by
              have hsum3 := Real.sum_le_exp_of_nonneg zero_le_one 3
              norm_num [Finset.sum_range_succ, Nat.factorial] at hsum3
              linarith
            exact Real.log_lt_log (by norm_num) hexp1
          linarith
        have hcont : ContinuousAt (fun δ : ℝ ↦ δ ^ (1 - Real.log 2 / 2)) 0 :=
          Real.continuousAt_rpow_const 0 (1 - Real.log 2 / 2) (Or.inr hexp.le)
        have h0val : (0 : ℝ) ^ (1 - Real.log 2 / 2) = 0 := Real.zero_rpow hexp.ne'
        have ht := hcont.tendsto
        rw [h0val] at ht
        exact tendsto_nhdsWithin_of_tendsto_nhds ht
      have hmul_zero :
          Tendsto (fun δ : ℝ ↦ C * δ ^ (1 - Real.log 2 / 2)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa using hrpow_zero.const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_zero ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        positivity
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
          δ (hδ : 0 < δ) (hδ1 : δ < 1)
        have h1δ : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
        have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg h1δ
        have hfl_le : (Nat.floor (Real.log (1 / δ)) : ℝ) ≤ Real.log (1 / δ) :=
          Nat.floor_le hlog_nn
        have hs_rpow :
            s ^ (Nat.floor (Real.log (1 / δ))) ≤ (1 / δ) ^ (Real.log 2 / 2) := by
          calc
            s ^ (Nat.floor (Real.log (1 / δ))) =
                s ^ ((Nat.floor (Real.log (1 / δ)) : ℝ)) := (Real.rpow_natCast _ _).symm
            _ ≤ s ^ Real.log (1 / δ) := Real.rpow_le_rpow_of_exponent_le hs_gt1.le hfl_le
            _ = Real.exp (Real.log s * Real.log (1 / δ)) := Real.rpow_def_of_pos hs_pos _
            _ = Real.exp (Real.log (1 / δ) * (Real.log 2 / 2)) := by
                congr 1
                have hlogs : Real.log s = Real.log 2 / 2 := by
                  dsimp [s]
                  rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
                  ring
                rw [hlogs]; ring
            _ = (1 / δ) ^ (Real.log 2 / 2) :=
                (Real.rpow_def_of_pos (one_div_pos.mpr hδ) _).symm
        have hmul :
            δ * s ^ (Nat.floor (Real.log (1 / δ))) ≤ δ ^ (1 - Real.log 2 / 2) := by
          calc
            δ * s ^ (Nat.floor (Real.log (1 / δ))) ≤
                δ * (1 / δ) ^ (Real.log 2 / 2) :=
              mul_le_mul_of_nonneg_left hs_rpow hδ.le
            _ = δ ^ (1 : ℝ) * (δ⁻¹) ^ (Real.log 2 / 2) := by simp [one_div]
            _ = δ ^ (1 : ℝ) * δ ^ (-(Real.log 2 / 2)) := by
                rw [Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
            _ = δ ^ (1 - Real.log 2 / 2) := by
                rw [← Real.rpow_add hδ]; ring_nf
        exact mul_le_mul_of_nonneg_left hmul hC_pos.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_top ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      refine mul_nonneg hδ.le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hq0 j) ?_)
      exact Real.rpow_nonneg (by positivity) _
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      set N := Nat.floor (Real.log (1 / δ))
      have hhalf_rpow : ((1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) = s := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ((1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)))]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hsum_le :
          (∑ j ∈ Finset.range N,
              q ^ j * ((1 / 16 : ℝ) * ((1 / 2 : ℝ)) ^ (N - 1 - j)) ^ (-(1 / 2 : ℝ))) ≤
            C * s ^ N := by
        have hterm : ∀ j ∈ Finset.range N,
            q ^ j * ((1 / 16 : ℝ) * ((1 / 2 : ℝ)) ^ (N - 1 - j)) ^ (-(1 / 2 : ℝ)) ≤
              4 * s ^ N * (q / s) ^ j := by
          intro j hj
          have hjN : j < N := Finset.mem_range.mp hj
          have hbase :
              ((1 / 16 : ℝ) * ((1 / 2 : ℝ)) ^ (N - 1 - j)) ^ (-(1 / 2 : ℝ)) =
                4 * s ^ (N - 1 - j) := by
            have h16 : (1 / 16 : ℝ) = (4 : ℝ) ^ (-(2 : ℝ)) := by norm_num
            rw [Real.mul_rpow (by norm_num) (by positivity)]
            have ha : ((1 / 16 : ℝ)) ^ (-(1 / 2 : ℝ)) = 4 := by
              rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
            have hb : (((1 / 2 : ℝ)) ^ (N - 1 - j)) ^ (-(1 / 2 : ℝ)) = s ^ (N - 1 - j) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
                Real.rpow_mul (by norm_num), hhalf_rpow, Real.rpow_natCast]
            rw [ha, hb]
          rw [hbase]
          have hpow_split : s ^ N = s ^ (N - 1 - j) * s ^ (j + 1) := by
            rw [← pow_add]; congr 1; omega
          have hs_le : s ^ (N - 1 - j) ≤ s ^ N / s ^ j := by
            rw [le_div_iff₀ (pow_pos hs_pos j), hpow_split, pow_succ]
            nlinarith [pow_nonneg hs_pos.le (N - 1 - j), pow_nonneg hs_pos.le j,
              mul_le_mul_of_nonneg_left hs_gt1.le
                (mul_nonneg (pow_nonneg hs_pos.le (N - 1 - j)) (pow_nonneg hs_pos.le j))]
          calc
            q ^ j * (4 * s ^ (N - 1 - j)) ≤ q ^ j * (4 * (s ^ N / s ^ j)) := by gcongr
            _ = 4 * s ^ N * (q / s) ^ j := by rw [div_pow]; ring
        calc
          (∑ j ∈ Finset.range N,
              q ^ j * ((1 / 16 : ℝ) * ((1 / 2 : ℝ)) ^ (N - 1 - j)) ^ (-(1 / 2 : ℝ))) ≤
              ∑ j ∈ Finset.range N, 4 * s ^ N * (q / s) ^ j := Finset.sum_le_sum hterm
          _ = 4 * s ^ N * ∑ j ∈ Finset.range N, (q / s) ^ j := (Finset.mul_sum _ _ _).symm
          _ ≤ 4 * s ^ N * (1 / (1 - q / s)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hgeom : (∑ j ∈ Finset.range N, (q / s) ^ j) * (1 - q / s) = 1 - (q / s) ^ N := by
                linear_combination -geom_sum_mul (q / s) N
              rw [le_div_iff₀ (sub_pos.mpr hqs_lt1)]
              have hqs_nn : 0 ≤ q / s := div_nonneg hq0 hs_pos.le
              linarith [pow_nonneg hqs_nn N]
          _ = C * s ^ N := by dsimp [C]; ring
      calc
        δ * ∑ j ∈ Finset.range N,
            q ^ j * ((1 / 16 : ℝ) * ((1 / 2 : ℝ)) ^ (N - 1 - j)) ^ (-(1 / 2 : ℝ)) ≤
          δ * (C * s ^ N) := mul_le_mul_of_nonneg_left hsum_le hδ.le
        _ = C * (δ * s ^ N) := by ring

end

end Papers.arxiv_2303_09796
