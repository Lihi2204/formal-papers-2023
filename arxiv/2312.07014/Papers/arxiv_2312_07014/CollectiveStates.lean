module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Kumar Sar, Kevin O'Keeffe, Dibakar
   Ghosh, "Swarmalators on a ring with uncorrelated pinning", arXiv:2312.07014 (v1),
   https://arxiv.org/abs/2312.07014v1, DOI: https://doi.org/10.1063/5.0177024. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07014.FiniteEnsemble

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Time Rescaling, Finite-Ensemble Collective States, Symmetries, and Mean Velocity

Formalization under standard Lean axioms of the finite-$N$ analytical results on time-rescaling,
perfect phase-space correlation, finite-$N$ collective-state witnesses, phase-reflection symmetry
and symmetry breaking, and non-stationarity for $|E| > |b|$ from
`revision-clean.tex` (`arXiv:2312.07014v1`).

## Main declarations

- **WLOG time rescaling ($b = 1$)**: `swarmalatorXVel_rescale`, `swarmalatorThetaVel_rescale`,
  `isSwarmalatorSolution_timeRescale`.
- **Exact $S_\pm = 1$ and $S_\pm < 1$ characterizations**: `orderParamPlus_eq_one_iff`,
  `orderParamMinus_eq_one_iff`, `orderParamPlus_lt_one_iff`, `orderParamMinus_lt_one_iff`.
- **Finite-$N$ collective-state witnesses ($E = 0$)**: `finite_antiPhaseWave_witness`,
  `finite_inPhaseWave_witness`, `finite_phaseWave_const_theta_counterexample`,
  `finite_mixed_state_witness`.
- **Phase-reflection symmetry and breaking**: `swarmalatorXVel_neg_theta`,
  `swarmalatorThetaVel_neg_theta`, `isSwarmalatorSolution_neg_theta`, `orderMeanPlus_neg_theta`,
  `orderMeanMinus_neg_theta`, `orderParamPlus_neg_theta`, `orderParamMinus_neg_theta`,
  `swarmalatorThetaVel_neg_theta_ne`, `reflection_symmetry_breaking_witness`.
- **Mean velocity $\langle V \rangle$ and non-stationarity**: `meanVelocity`, `meanVelocity_def`,
  `meanVelocity_apply`, `meanVelocity_nonneg`, `meanVelocity_eq_zero_iff`, `sum_swarmalatorXVel`,
  `sum_swarmalatorThetaVel`, `abs_sub_le_meanVelocity`, `meanVelocity_pos_of_abs_lt`,
  `not_stationary_of_abs_lt`.

## Source correspondence

Corresponds to `revision-clean.tex` (`arXiv:2312.07014v1`):
- Section 2 (`revision-clean.tex:145`): `swarmalatorXVel_rescale`, `swarmalatorThetaVel_rescale`,
  `isSwarmalatorSolution_timeRescale`.
- Section 2 (`revision-clean.tex:151`): `orderParamPlus_eq_one_iff`,
  `orderParamMinus_eq_one_iff`, `orderParamPlus_lt_one_iff`, `orderParamMinus_lt_one_iff`.
- Section 3 (`revision-clean.tex:180-186`): `finite_antiPhaseWave_witness`,
  `finite_inPhaseWave_witness`, `finite_phaseWave_const_theta_counterexample`,
  `finite_mixed_state_witness`.
- Sections 3.1 and 4 (`revision-clean.tex:192, 329`): `swarmalatorXVel_neg_theta`,
  `swarmalatorThetaVel_neg_theta`, `isSwarmalatorSolution_neg_theta`, `orderMeanPlus_neg_theta`,
  `orderMeanMinus_neg_theta`, `orderParamPlus_neg_theta`, `orderParamMinus_neg_theta`,
  `swarmalatorThetaVel_neg_theta_ne`, `reflection_symmetry_breaking_witness`.
- Section 4 (`revision-clean.tex:327`): `meanVelocity`, `meanVelocity_nonneg`,
  `meanVelocity_eq_zero_iff`, `sum_swarmalatorXVel`, `sum_swarmalatorThetaVel`,
  `abs_sub_le_meanVelocity`, `meanVelocity_pos_of_abs_lt`, `not_stationary_of_abs_lt`.

## Formalization Notes

None beyond the strict-inequality erratum at `revision-clean.tex:156` addressed in
`FiniteEnsemble.lean`. We state the exact modulo-$2\pi$ characterizations of $S_\pm = 1$ for
`revision-clean.tex:151` ($N > 0$) and clarify via `finite_phaseWave_const_theta_counterexample`
that $(S_+, S_-) = (1, 0)$ at `revision-clean.tex:182` requires non-constant phases rather than
$x_i = -\theta_i + C$ alone.
-/

public section

namespace Papers.arxiv_2312_07014

/-! ### 1. WLOG Time-Rescaling (`b = 1`) -/

/-- Rescaling pinning strength to $b = 1$ divides `swarmalatorXVel` by $b \neq 0$. -/
theorem swarmalatorXVel_rescale (N : ℕ) {b : ℝ} (hb : b ≠ 0) (E J : ℝ)
    (α x θ : Fin N → ℝ) (i : Fin N) :
    swarmalatorXVel N 1 (E / b) (J / b) α x θ i =
      swarmalatorXVel N b E J α x θ i / b := by
  rw [swarmalatorXVel_apply, swarmalatorXVel_apply]
  field_simp [hb]

/-- Rescaling pinning strength to $b = 1$ divides `swarmalatorThetaVel` by $b \neq 0$. -/
theorem swarmalatorThetaVel_rescale (N : ℕ) {b : ℝ} (hb : b ≠ 0) (E K : ℝ)
    (β x θ : Fin N → ℝ) (i : Fin N) :
    swarmalatorThetaVel N 1 (E / b) (K / b) β x θ i =
      swarmalatorThetaVel N b E K β x θ i / b := by
  rw [swarmalatorThetaVel_apply, swarmalatorThetaVel_apply]
  field_simp [hb]

/-- For positive pinning strength $b > 0$, rescaling time $s = b t$ reduces solutions of the
pinned swarmalator ODEs to the normalized case $b = 1$ with parameters $(E/b, J/b, K/b)$. -/
theorem isSwarmalatorSolution_timeRescale (N : ℕ) {b : ℝ} (hb : 0 < b) (E J K : ℝ)
    (α β : Fin N → ℝ) (x θ : ℝ → Fin N → ℝ) :
    IsSwarmalatorSolution N b E J K α β x θ ↔
      IsSwarmalatorSolution N 1 (E / b) (J / b) (K / b) α β
        (fun s ↦ x (s / b)) (fun s ↦ θ (s / b)) := by
  have hb0 : b ≠ 0 := hb.ne'
  rw [isSwarmalatorSolution_apply, isSwarmalatorSolution_apply]
  constructor
  · intro h s i
    obtain ⟨hx, hθ⟩ := h (s / b) i
    have hs : HasDerivAt (fun u : ℝ ↦ u / b) b⁻¹ s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const b⁻¹
    refine ⟨?_, ?_⟩
    · rw [swarmalatorXVel_rescale N hb0, div_eq_mul_inv]
      exact hx.comp s hs
    · rw [swarmalatorThetaVel_rescale N hb0, div_eq_mul_inv]
      exact hθ.comp s hs
  · intro h t i
    obtain ⟨hx, hθ⟩ := h (b * t) i
    have ht : HasDerivAt (fun u : ℝ ↦ b * u) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    have hcomp_x :
        HasDerivAt (fun u ↦ x ((b * u) / b) i)
          (swarmalatorXVel N 1 (E / b) (J / b) α (x (b * t / b)) (θ (b * t / b)) i * b) t :=
      hx.comp t ht
    have hcomp_θ :
        HasDerivAt (fun u ↦ θ ((b * u) / b) i)
          (swarmalatorThetaVel N 1 (E / b) (K / b) β (x (b * t / b)) (θ (b * t / b)) i * b) t :=
      hθ.comp t ht
    rw [mul_div_cancel_left₀ t hb0, swarmalatorXVel_rescale N hb0,
      div_mul_cancel₀ _ hb0] at hcomp_x
    rw [mul_div_cancel_left₀ t hb0, swarmalatorThetaVel_rescale N hb0,
      div_mul_cancel₀ _ hb0] at hcomp_θ
    exact ⟨by simpa only [mul_div_cancel_left₀ _ hb0] using hcomp_x,
      by simpa only [mul_div_cancel_left₀ _ hb0] using hcomp_θ⟩

/-! ### 2. Exact Characterization of `S_± = 1` and `S_± < 1` -/

private lemma kuramotoOrderParam_eq_one_iff {N : ℕ} (hN : 0 < N) (ϕ : Fin N → ℝ) :
    Dynamics.kuramotoOrderParam N ϕ = 1 ↔
      ∃ C : ℝ, ∀ i : Fin N, ∃ k : ℤ, ϕ i = C + 2 * Real.pi * (k : ℝ) := by
  constructor
  · intro hord
    let W : ℂ := Dynamics.kuramotoMeanField N ϕ
    have hnorm : ‖W‖ = 1 := by simpa [W, Dynamics.kuramotoOrderParam_def] using hord
    let Φ : ℝ := Complex.arg W
    have hW : W = Complex.exp (Complex.I * (Φ : ℂ)) := by
      have hpolar := (Complex.norm_mul_exp_arg_mul_I W).symm
      rwa [hnorm, Complex.ofReal_one, one_mul, mul_comm] at hpolar
    have hre_one : (W * Complex.exp (-Complex.I * (Φ : ℂ))).re = 1 := by
      rw [hW, ← Complex.exp_add, show Complex.I * (Φ : ℂ) + -Complex.I * (Φ : ℂ) = 0 by ring,
        Complex.exp_zero, Complex.one_re]
    have hre_avg :
        (W * Complex.exp (-Complex.I * (Φ : ℂ))).re =
          (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (ϕ j - Φ) := by
      rw [show W = Dynamics.kuramotoMeanField N ϕ from rfl, Dynamics.kuramotoMeanField_def,
        mul_assoc, Finset.sum_mul]
      have hsum :
          (∑ j : Fin N, Complex.exp (Complex.I * (ϕ j : ℂ)) *
              Complex.exp (-Complex.I * (Φ : ℂ))) =
            ∑ j : Fin N, Complex.exp (((ϕ j - Φ : ℝ) : ℂ) * Complex.I) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hsum, ← Complex.ofReal_inv (N : ℝ), Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      exact congrArg ((N : ℝ)⁻¹ * ·)
        (Finset.sum_congr rfl fun j _ ↦ Complex.exp_ofReal_mul_I_re (ϕ j - Φ))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsum_cos : ∑ j : Fin N, Real.cos (ϕ j - Φ) = (N : ℝ) := by
      have hinv : (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (ϕ j - Φ) = 1 := hre_avg.symm.trans hre_one
      calc
        ∑ j : Fin N, Real.cos (ϕ j - Φ)
            = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (ϕ j - Φ)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
        _ = (N : ℝ) := by rw [hinv, mul_one]
    have hsum_diff : ∑ j : Fin N, (1 - Real.cos (ϕ j - Φ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_cos, sub_self]
    have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sub_nonneg.mpr (Real.cos_le_one (ϕ j - Φ)))).mp hsum_diff
    refine ⟨Φ, fun j ↦ ?_⟩
    have hcos : Real.cos (ϕ j - Φ) = 1 :=
      (sub_eq_zero.mp (hzero_each j (Finset.mem_univ j))).symm
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos
    exact ⟨k, by linarith⟩
  · rintro ⟨C, hϕ⟩
    have hsum :
        (∑ j : Fin N, Complex.exp (Complex.I * (ϕ j : ℂ))) =
          ∑ _j : Fin N, Complex.exp (Complex.I * (C : ℂ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      obtain ⟨k, hk⟩ := hϕ j
      rw [hk, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_intCast, mul_add, Complex.exp_add,
        show Complex.I * (2 * ↑Real.pi * (k : ℂ)) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hmean : Dynamics.kuramotoMeanField N ϕ = Complex.exp (Complex.I * (C : ℂ)) := by
      rw [Dynamics.kuramotoMeanField_def, hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_natCast, ← mul_assoc,
        inv_mul_cancel₀ hN', one_mul]
    rw [Dynamics.kuramotoOrderParam_def, hmean]
    simp

/-- For a nonempty ensemble ($N > 0$), $S_+ = 1$ if and only if $x_i + \theta_i$ is constant
modulo $2\pi$. -/
theorem orderParamPlus_eq_one_iff {N : ℕ} (hN : 0 < N) (x θ : Fin N → ℝ) :
    orderParamPlus N x θ = 1 ↔
      ∃ C : ℝ, ∀ i : Fin N, ∃ k : ℤ, x i + θ i = C + 2 * Real.pi * (k : ℝ) := by
  rw [orderParamPlus_apply]
  exact kuramotoOrderParam_eq_one_iff hN (x + θ)

/-- For a nonempty ensemble ($N > 0$), $S_- = 1$ if and only if $x_i - \theta_i$ is constant
modulo $2\pi$. -/
theorem orderParamMinus_eq_one_iff {N : ℕ} (hN : 0 < N) (x θ : Fin N → ℝ) :
    orderParamMinus N x θ = 1 ↔
      ∃ C : ℝ, ∀ i : Fin N, ∃ k : ℤ, x i - θ i = C + 2 * Real.pi * (k : ℝ) := by
  rw [orderParamMinus_apply]
  exact kuramotoOrderParam_eq_one_iff hN (x - θ)

/-- For a nonempty ensemble ($N > 0$), $S_+ < 1$ if and only if no common constant $C$ matches
all sums $x_i + \theta_i$ modulo $2\pi$. -/
theorem orderParamPlus_lt_one_iff {N : ℕ} (hN : 0 < N) (x θ : Fin N → ℝ) :
    orderParamPlus N x θ < 1 ↔
      ∀ C : ℝ, ∃ i : Fin N, ∀ k : ℤ, x i + θ i ≠ C + 2 * Real.pi * (k : ℝ) := by
  rw [lt_iff_le_and_ne, and_iff_right (orderParamPlus_le_one N x θ), ne_eq,
    orderParamPlus_eq_one_iff hN]
  push Not
  rfl

/-- For a nonempty ensemble ($N > 0$), $S_- < 1$ if and only if no common constant $C$ matches
all differences $x_i - \theta_i$ modulo $2\pi$. -/
theorem orderParamMinus_lt_one_iff {N : ℕ} (hN : 0 < N) (x θ : Fin N → ℝ) :
    orderParamMinus N x θ < 1 ↔
      ∀ C : ℝ, ∃ i : Fin N, ∀ k : ℤ, x i - θ i ≠ C + 2 * Real.pi * (k : ℝ) := by
  rw [lt_iff_le_and_ne, and_iff_right (orderParamMinus_le_one N x θ), ne_eq,
    orderParamMinus_eq_one_iff hN]
  push Not
  rfl

/-! ### 3. Finite-$N$ Collective-State Witnesses (`E = 0`) -/

private lemma sum_exp_four_mul_pi :
    (∑ j : Fin 4, Complex.exp (Complex.I * ((Real.pi * (j : ℝ) : ℝ) : ℂ))) = 0 := by
  rw [Fin.sum_univ_four]
  have hc0 : ((0 : Fin 4) : ℝ) = 0 := by norm_num
  have hc1 : ((1 : Fin 4) : ℝ) = 1 := by norm_num
  have hc2 : ((2 : Fin 4) : ℝ) = 2 := by norm_num
  have hc3 : ((3 : Fin 4) : ℝ) = 3 := by norm_num
  simp only [hc0, hc1, hc2, hc3, mul_zero, mul_one, Complex.ofReal_zero, Complex.exp_zero]
  have h1 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have h2 : Complex.exp (Complex.I * ((Real.pi * 2 : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, Complex.exp_ofReal_mul_I, mul_comm, Real.cos_two_pi, Real.sin_two_pi]
    simp
  have h3 : Complex.exp (Complex.I * ((Real.pi * 3 : ℝ) : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_ofReal_mul_I, show Real.pi * 3 = Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi, Real.sin_pi]
    simp
  rw [h1, h2, h3]
  ring

/-- Explicit $N = 4$ anti-phase-wave configuration $\theta_j = \pi j / 2$, $x_j = -\theta_j + C$,
achieving $(S_+, S_-) = (1, 0)$. -/
theorem finite_antiPhaseWave_witness (C : ℝ) :
    let θ : Fin 4 → ℝ := fun j ↦ Real.pi * (j : ℝ) / 2
    let x : Fin 4 → ℝ := fun j ↦ -θ j + C
    orderParamPlus 4 x θ = 1 ∧ orderParamMinus 4 x θ = 0 := by
  intro θ x
  refine ⟨orderParamPlus_eq_one_of_neg_add_const (by norm_num) x θ C (fun _ ↦ rfl), ?_⟩
  have hsum :
      (∑ j : Fin 4, Complex.exp (Complex.I * (((x - θ) j : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (C : ℂ)) *
          ∑ j : Fin 4, Complex.exp (Complex.I * ((Real.pi * (j : ℝ) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha :
        Complex.I * (((x - θ) j : ℝ) : ℂ) =
          (Complex.I * (C : ℂ) + Complex.I * ((Real.pi * (j : ℝ) : ℝ) : ℂ)) +
            ((-j : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      simp only [Pi.sub_apply, x, θ]
      push_cast
      ring
    rw [ha, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-j), mul_one, Complex.exp_add]
  rw [orderParamMinus_apply, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def,
    hsum, sum_exp_four_mul_pi, mul_zero, mul_zero, norm_zero]

/-- Explicit $N = 4$ in-phase-wave configuration $\theta_j = \pi j / 2$, $x_j = \theta_j + C$,
achieving $(S_+, S_-) = (0, 1)$. -/
theorem finite_inPhaseWave_witness (C : ℝ) :
    let θ : Fin 4 → ℝ := fun j ↦ Real.pi * (j : ℝ) / 2
    let x : Fin 4 → ℝ := fun j ↦ θ j + C
    orderParamPlus 4 x θ = 0 ∧ orderParamMinus 4 x θ = 1 := by
  intro θ x
  refine ⟨?_, orderParamMinus_eq_one_of_add_const (by norm_num) x θ C (fun _ ↦ rfl)⟩
  have hdiff : x + θ = fun j : Fin 4 ↦ Real.pi * (j : ℝ) + C := by
    funext j
    simp only [Pi.add_apply, x, θ]
    ring
  rw [orderParamPlus_apply, hdiff, Dynamics.kuramotoOrderParam_add_const,
    Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def, sum_exp_four_mul_pi,
    mul_zero, norm_zero]

/-- For constant phases $\theta_j = 0$ and $x_j = -\theta_j + C$ ($N > 0$), both order
parameters equal $1$, showing that $(S_+, S_-) = (1, 0)$ requires non-constant phases. -/
theorem finite_phaseWave_const_theta_counterexample {N : ℕ} (hN : 0 < N) (C : ℝ) :
    let θ : Fin N → ℝ := fun _ ↦ 0
    let x : Fin N → ℝ := fun j ↦ -θ j + C
    orderParamPlus N x θ = 1 ∧ orderParamMinus N x θ = 1 := by
  intro θ x
  have hx : x = fun _ ↦ C := funext fun j ↦ by simp [x, θ]
  rw [hx]
  exact orderParam_eq_one_of_sync hN C 0

/-- Explicit $N = 4$ mixed-state configuration $\theta = [0, 0, 0, \pi/2]$ and $x = -\theta$,
achieving $(S_+, S_-) = (1, 1/2)$ with $S_+, S_- \neq 0$ and $S_+ \neq S_-$. -/
theorem finite_mixed_state_witness :
    let θ : Fin 4 → ℝ := ![0, 0, 0, Real.pi / 2]
    let x : Fin 4 → ℝ := -θ
    orderParamPlus 4 x θ = 1 ∧ orderParamMinus 4 x θ = 1 / 2 := by
  intro θ x
  refine ⟨orderParamPlus_eq_one_of_neg_add_const (by norm_num) x θ 0 (fun j ↦ by simp [x]), ?_⟩
  have hsum : (∑ j : Fin 4, Complex.exp (Complex.I * (((x - θ) j : ℝ) : ℂ))) = 2 := by
    rw [Fin.sum_univ_four]
    have h0 : Complex.exp (Complex.I * (((x - θ) 0 : ℝ) : ℂ)) = 1 := by simp [x, θ]
    have h1 : Complex.exp (Complex.I * (((x - θ) 1 : ℝ) : ℂ)) = 1 := by simp [x, θ]
    have h2 : Complex.exp (Complex.I * (((x - θ) 2 : ℝ) : ℂ)) = 1 := by simp [x, θ]
    have h3 : Complex.exp (Complex.I * (((x - θ) 3 : ℝ) : ℂ)) = -1 := by
      have ha : ((x - θ) 3 : ℝ) = -Real.pi := by simp [x, θ]; ring
      rw [ha, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      simp
    rw [h0, h1, h2, h3]
    norm_num
  rw [orderParamMinus_apply, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def,
    hsum]
  norm_num

/-- Explicit $N = 4$ unpinned async configuration with asymmetric pinning sites $\alpha \neq \beta$,
achieving $(S_+, S_-) = (0, 0)$ and $(R_x, R_\theta) = (0, 0)$ (Section 4 async state,
`revision-clean.tex:329-332`). -/
theorem finite_unpinned_async_witness :
    let α : Fin 4 → ℝ := ![0, Real.pi, 0, Real.pi]
    let β : Fin 4 → ℝ := ![0, 0, Real.pi, Real.pi]
    let x : Fin 4 → ℝ := ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2]
    let θ : Fin 4 → ℝ := ![0, Real.pi, 0, Real.pi]
    α ≠ β ∧ orderParamPlus 4 x θ = 0 ∧ orderParamMinus 4 x θ = 0 ∧
      pinOrderX 4 x α = 0 ∧ pinOrderTheta 4 θ β = 0 := by
  intro α β x θ
  have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have h3pi2 : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    have heq : 3 * Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi := by ring
    rw [mul_comm, Complex.exp_ofReal_mul_I, heq, Real.cos_add_two_pi, Real.sin_add_two_pi,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hnpi2 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hnpi : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Real.cos_pi, Real.sin_pi]
    simp
  have h5pi2 : Complex.exp (Complex.I * ((5 * Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    have heq : 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi := by ring
    rw [mul_comm, Complex.exp_ofReal_mul_I, heq, Real.cos_add_two_pi, Real.sin_add_two_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hne : α ≠ β := by
    intro h
    have h1 : α 1 = β 1 := congrFun h 1
    simp [α, β] at h1
  have hsp : orderParamPlus 4 x θ = 0 := by
    rw [orderParamPlus_apply, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def,
      Fin.sum_univ_four]
    have e0 : Complex.exp (Complex.I * (((x + θ) 0 : ℝ) : ℂ)) = 1 := by simp [x, θ]
    have e1 : Complex.exp (Complex.I * (((x + θ) 1 : ℝ) : ℂ)) = -Complex.I := by
      have ha : (x + θ) 1 = 3 * Real.pi / 2 := by simp [x, θ]; ring
      rw [ha, h3pi2]
    have e2 : Complex.exp (Complex.I * (((x + θ) 2 : ℝ) : ℂ)) = -1 := by
      have ha : (x + θ) 2 = Real.pi := by simp [x, θ]
      rw [ha, hpi]
    have e3 : Complex.exp (Complex.I * (((x + θ) 3 : ℝ) : ℂ)) = Complex.I := by
      have ha : (x + θ) 3 = 5 * Real.pi / 2 := by simp [x, θ]; ring
      rw [ha, h5pi2]
    rw [e0, e1, e2, e3]
    norm_num
  have hsm : orderParamMinus 4 x θ = 0 := by
    rw [orderParamMinus_apply, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def,
      Fin.sum_univ_four]
    have e0 : Complex.exp (Complex.I * (((x - θ) 0 : ℝ) : ℂ)) = 1 := by simp [x, θ]
    have e1 : Complex.exp (Complex.I * (((x - θ) 1 : ℝ) : ℂ)) = -Complex.I := by
      have ha : (x - θ) 1 = -(Real.pi / 2) := by simp [x, θ]; ring
      rw [ha, hnpi2]
    have e2 : Complex.exp (Complex.I * (((x - θ) 2 : ℝ) : ℂ)) = -1 := by
      have ha : (x - θ) 2 = Real.pi := by simp [x, θ]
      rw [ha, hpi]
    have e3 : Complex.exp (Complex.I * (((x - θ) 3 : ℝ) : ℂ)) = Complex.I := by
      have ha : (x - θ) 3 = Real.pi / 2 := by simp [x, θ]; ring
      rw [ha, hpi2]
    rw [e0, e1, e2, e3]
    norm_num
  have hrx : pinOrderX 4 x α = 0 := by
    rw [pinOrderX_apply, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def,
      Fin.sum_univ_four]
    have e0 : Complex.exp (Complex.I * (((x - α) 0 : ℝ) : ℂ)) = 1 := by simp [x, α]
    have e1 : Complex.exp (Complex.I * (((x - α) 1 : ℝ) : ℂ)) = -Complex.I := by
      have ha : (x - α) 1 = -(Real.pi / 2) := by simp [x, α]; ring
      rw [ha, hnpi2]
    have e2 : Complex.exp (Complex.I * (((x - α) 2 : ℝ) : ℂ)) = -1 := by
      have ha : (x - α) 2 = Real.pi := by simp [x, α]
      rw [ha, hpi]
    have e3 : Complex.exp (Complex.I * (((x - α) 3 : ℝ) : ℂ)) = Complex.I := by
      have ha : (x - α) 3 = Real.pi / 2 := by simp [x, α]; ring
      rw [ha, hpi2]
    rw [e0, e1, e2, e3]
    norm_num
  have hrθ : pinOrderTheta 4 θ β = 0 := by
    rw [pinOrderTheta_apply, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def,
      Fin.sum_univ_four]
    have e0 : Complex.exp (Complex.I * (((θ - β) 0 : ℝ) : ℂ)) = 1 := by simp [θ, β]
    have e1 : Complex.exp (Complex.I * (((θ - β) 1 : ℝ) : ℂ)) = -1 := by
      have ha : (θ - β) 1 = Real.pi := by simp [θ, β]
      rw [ha, hpi]
    have e2 : Complex.exp (Complex.I * (((θ - β) 2 : ℝ) : ℂ)) = -1 := by
      have ha : (θ - β) 2 = -Real.pi := by simp [θ, β]
      rw [ha, hnpi]
    have e3 : Complex.exp (Complex.I * (((θ - β) 3 : ℝ) : ℂ)) = 1 := by simp [θ, β]
    rw [e0, e1, e2, e3]
    norm_num
  exact ⟨hne, hsp, hsm, hrx, hrθ⟩

/-! ### 4. Symmetric-Coupling Reflection Symmetry & Breaking -/

/-- Negating the phase variables $\theta \mapsto -\theta$ leaves `swarmalatorXVel` invariant. -/
theorem swarmalatorXVel_neg_theta (N : ℕ) (b E J : ℝ) (α x θ : Fin N → ℝ) (i : Fin N) :
    swarmalatorXVel N b E J α x (-θ) i = swarmalatorXVel N b E J α x θ i := by
  rw [swarmalatorXVel_apply, swarmalatorXVel_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (-θ) j - (-θ) i = -(θ j - θ i) by simp [Pi.neg_apply]; ring, Real.cos_neg]

/-- At zero forcing ($E = 0$), negating $\theta \mapsto -\theta$ and $\beta \mapsto -\beta$
negates `swarmalatorThetaVel`. -/
theorem swarmalatorThetaVel_neg_theta (N : ℕ) (b K : ℝ) (β x θ : Fin N → ℝ) (i : Fin N) :
    swarmalatorThetaVel N b 0 K (-β) x (-θ) i = -swarmalatorThetaVel N b 0 K β x θ i := by
  rw [swarmalatorThetaVel_apply, swarmalatorThetaVel_apply, zero_add, zero_add]
  have hpin : Real.sin ((-β) i - (-θ) i) = -Real.sin (β i - θ i) := by
    rw [show (-β) i - (-θ) i = -(β i - θ i) by simp [Pi.neg_apply]; ring, Real.sin_neg]
  have hsum :
      (∑ j : Fin N, Real.sin ((-θ) j - (-θ) i) * Real.cos (x j - x i)) =
        -∑ j : Fin N, Real.sin (θ j - θ i) * Real.cos (x j - x i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (-θ) j - (-θ) i = -(θ j - θ i) by simp [Pi.neg_apply]; ring, Real.sin_neg, neg_mul]
  rw [hpin, hsum]
  ring

/-- At zero forcing ($E = 0$), $(x, \theta)$ is a solution with pinning sites $(\alpha, \beta)$
if and only if $(x, -\theta)$ is a solution with pinning sites $(\alpha, -\beta)$. -/
theorem isSwarmalatorSolution_neg_theta (N : ℕ) (b J K : ℝ) (α β : Fin N → ℝ)
    (x θ : ℝ → Fin N → ℝ) :
    IsSwarmalatorSolution N b 0 J K α β x θ ↔
      IsSwarmalatorSolution N b 0 J K α (-β) x (-θ) := by
  rw [isSwarmalatorSolution_apply, isSwarmalatorSolution_apply]
  refine forall₂_congr fun t i ↦ ?_
  change
    HasDerivAt (fun s ↦ x s i) (swarmalatorXVel N b 0 J α (x t) (θ t) i) t ∧
        HasDerivAt (fun s ↦ θ s i) (swarmalatorThetaVel N b 0 K β (x t) (θ t) i) t ↔
      HasDerivAt (fun s ↦ x s i) (swarmalatorXVel N b 0 J α (x t) (-(θ t)) i) t ∧
        HasDerivAt (fun s ↦ -(θ s i))
          (swarmalatorThetaVel N b 0 K (-β) (x t) (-(θ t)) i) t
  rw [swarmalatorXVel_neg_theta, swarmalatorThetaVel_neg_theta]
  refine and_congr Iff.rfl ⟨fun h ↦ h.neg, fun h ↦ ?_⟩
  have hfun : (-fun s : ℝ ↦ -(θ s i)) = fun s ↦ θ s i := funext fun s ↦ neg_neg (θ s i)
  have hneg := h.neg
  rw [hfun, neg_neg] at hneg
  exact hneg

/-- Negating phases $\theta \mapsto -\theta$ maps `orderMeanPlus` to `orderMeanMinus`. -/
theorem orderMeanPlus_neg_theta (N : ℕ) (x θ : Fin N → ℝ) :
    orderMeanPlus N x (-θ) = orderMeanMinus N x θ := by
  rw [orderMeanPlus_apply, orderMeanMinus_apply, sub_eq_add_neg]

/-- Negating phases $\theta \mapsto -\theta$ maps `orderMeanMinus` to `orderMeanPlus`. -/
theorem orderMeanMinus_neg_theta (N : ℕ) (x θ : Fin N → ℝ) :
    orderMeanMinus N x (-θ) = orderMeanPlus N x θ := by
  rw [orderMeanMinus_apply, orderMeanPlus_apply, sub_neg_eq_add]

/-- Negating phases $\theta \mapsto -\theta$ swaps `orderParamPlus` and `orderParamMinus`. -/
theorem orderParamPlus_neg_theta (N : ℕ) (x θ : Fin N → ℝ) :
    orderParamPlus N x (-θ) = orderParamMinus N x θ := by
  rw [orderParamPlus_eq_norm, orderParamMinus_eq_norm, orderMeanPlus_neg_theta]

/-- Negating phases $\theta \mapsto -\theta$ swaps `orderParamMinus` and `orderParamPlus`. -/
theorem orderParamMinus_neg_theta (N : ℕ) (x θ : Fin N → ℝ) :
    orderParamMinus N x (-θ) = orderParamPlus N x θ := by
  rw [orderParamMinus_eq_norm, orderParamPlus_eq_norm, orderMeanMinus_neg_theta]

/-- Nonzero external forcing ($E \neq 0$) breaks the phase-reflection velocity symmetry at every
configuration. -/
theorem swarmalatorThetaVel_neg_theta_ne (N : ℕ) (b : ℝ) {E : ℝ} (hE : E ≠ 0) (K : ℝ)
    (β x θ : Fin N → ℝ) (i : Fin N) :
    swarmalatorThetaVel N b E K (-β) x (-θ) i ≠ -swarmalatorThetaVel N b E K β x θ i := by
  have hsum :
      swarmalatorThetaVel N b E K (-β) x (-θ) i +
        swarmalatorThetaVel N b E K β x θ i = 2 * E := by
    have h0 := swarmalatorThetaVel_neg_theta N b K β x θ i
    simp only [swarmalatorThetaVel_apply] at h0 ⊢
    linarith
  intro heq
  rw [heq, neg_add_cancel] at hsum
  exact hE (by linarith)

/-- Concrete $N = 1$ witness ($E = 1/2 \neq 0$) breaking the $E = 0$ reflection symmetry:
$(x, \theta)$ solves the ODEs for $(\alpha, \beta) = (0, 0)$, whereas $(x, -\theta)$ does not
solve the $(\alpha, -\beta)$-reflected system. -/
theorem reflection_symmetry_breaking_witness :
    let α : Fin 1 → ℝ := 0
    let β : Fin 1 → ℝ := 0
    let x : ℝ → Fin 1 → ℝ := fun _ _ ↦ Real.pi / 6
    let θ : ℝ → Fin 1 → ℝ := fun _ _ ↦ Real.pi / 6
    IsSwarmalatorSolution 1 1 (1 / 2) 1 1 α β x θ ∧
      ¬ IsSwarmalatorSolution 1 1 (1 / 2) 1 1 α (-β) x (-θ) := by
  intro α β x θ
  refine ⟨?_, ?_⟩
  · rw [isSwarmalatorSolution_apply]
    intro t i
    have hvx : swarmalatorXVel 1 1 (1 / 2) 1 α (x t) (θ t) i = 0 := by
      simp [swarmalatorXVel_apply, α, x, θ, Real.sin_neg, Real.sin_pi_div_six]
    have hvθ : swarmalatorThetaVel 1 1 (1 / 2) 1 β (x t) (θ t) i = 0 := by
      simp [swarmalatorThetaVel_apply, β, x, θ, Real.sin_neg, Real.sin_pi_div_six]
    rw [hvx, hvθ]
    exact ⟨hasDerivAt_const t _, hasDerivAt_const t _⟩
  · intro hsol
    rw [isSwarmalatorSolution_apply] at hsol
    have hderiv : HasDerivAt (fun s : ℝ ↦ (-θ) s 0) 0 0 := by
      simpa [θ] using hasDerivAt_const (0 : ℝ) (-(Real.pi / 6))
    have heq := (hsol 0 0).2.unique hderiv
    have hval : swarmalatorThetaVel 1 1 (1 / 2) 1 (-β) (x 0) ((-θ) 0) 0 = 1 := by
      simp [swarmalatorThetaVel_apply, β, x, θ, Real.sin_pi_div_six]
      norm_num
    rw [hval] at heq
    norm_num at heq

/-! ### 5. Mean Velocity `⟨V⟩` and Non-Stationarity for `|E| > |b|` -/

/-- Ensemble mean speed
$\langle V \rangle = N^{-1} \sum_{i=1}^N \sqrt{\dot{x}_i^2 + \dot{\theta}_i^2}$. -/
noncomputable def meanVelocity (N : ℕ) (b E J K : ℝ) (α β x θ : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    Real.sqrt (swarmalatorXVel N b E J α x θ i ^ 2 +
      swarmalatorThetaVel N b E K β x θ i ^ 2)

/-- Definitional unfolding of `meanVelocity`. -/
theorem meanVelocity_def (N : ℕ) (b E J K : ℝ) (α β : Fin N → ℝ) :
    meanVelocity N b E J K α β = fun x θ ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        Real.sqrt (swarmalatorXVel N b E J α x θ i ^ 2 +
          swarmalatorThetaVel N b E K β x θ i ^ 2) := by
  unfold meanVelocity
  rfl

/-- Evaluation of `meanVelocity`. -/
@[simp]
theorem meanVelocity_apply (N : ℕ) (b E J K : ℝ) (α β x θ : Fin N → ℝ) :
    meanVelocity N b E J K α β x θ =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        Real.sqrt (swarmalatorXVel N b E J α x θ i ^ 2 +
          swarmalatorThetaVel N b E K β x θ i ^ 2) := by
  unfold meanVelocity
  rfl

/-- Nonnegativity of `meanVelocity`. -/
theorem meanVelocity_nonneg (N : ℕ) (b E J K : ℝ) (α β x θ : Fin N → ℝ) :
    0 ≤ meanVelocity N b E J K α β x θ := by
  rw [meanVelocity_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

/-- For $N > 0$, `meanVelocity` vanishes if and only if every spatial and phase velocity is
zero. -/
theorem meanVelocity_eq_zero_iff {N : ℕ} (hN : 0 < N) (b E J K : ℝ) (α β x θ : Fin N → ℝ) :
    meanVelocity N b E J K α β x θ = 0 ↔
      ∀ i : Fin N,
        swarmalatorXVel N b E J α x θ i = 0 ∧ swarmalatorThetaVel N b E K β x θ i = 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [meanVelocity_apply, mul_eq_zero, or_iff_right (inv_ne_zero hN_pos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)]
  constructor
  · intro h i
    have hsq :
        swarmalatorXVel N b E J α x θ i ^ 2 + swarmalatorThetaVel N b E K β x θ i ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp (h i (Finset.mem_univ i))
    have hboth := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq
    exact ⟨sq_eq_zero_iff.mp hboth.1, sq_eq_zero_iff.mp hboth.2⟩
  · intro h i _
    obtain ⟨hx, hθ⟩ := h i
    rw [hx, hθ]
    norm_num

private lemma sum_skew_sin_mul_cos_eq_zero (N : ℕ) (u v : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, Real.sin (u j - u i) * Real.cos (v j - v i) = 0 := by
  set S : ℝ := ∑ i : Fin N, ∑ j : Fin N, Real.sin (u j - u i) * Real.cos (v j - v i)
  have hneg : S = -S := by
    calc
      S = ∑ j : Fin N, ∑ i : Fin N, Real.sin (u j - u i) * Real.cos (v j - v i) :=
            Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, Real.sin (u i - u j) * Real.cos (v i - v j) := rfl
      _ = ∑ i : Fin N, ∑ j : Fin N, -(Real.sin (u j - u i) * Real.cos (v j - v i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show u i - u j = -(u j - u i) by ring, show v i - v j = -(v j - v i) by ring,
              Real.sin_neg, Real.cos_neg, neg_mul]
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  linarith

/-- Total spatial velocity across all swarmalators: pairwise interactions cancel identically by
skew-symmetry. -/
theorem sum_swarmalatorXVel (N : ℕ) (b E J : ℝ) (α x θ : Fin N → ℝ) :
    ∑ i : Fin N, swarmalatorXVel N b E J α x θ i =
      (N : ℝ) * E + b * ∑ i : Fin N, Real.sin (α i - x i) := by
  simp only [swarmalatorXVel_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [sum_skew_sin_mul_cos_eq_zero, mul_zero, add_zero]

/-- Total phase velocity across all swarmalators: pairwise interactions cancel identically by
skew-symmetry. -/
theorem sum_swarmalatorThetaVel (N : ℕ) (b E K : ℝ) (β x θ : Fin N → ℝ) :
    ∑ i : Fin N, swarmalatorThetaVel N b E K β x θ i =
      (N : ℝ) * E + b * ∑ i : Fin N, Real.sin (β i - θ i) := by
  simp only [swarmalatorThetaVel_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [sum_skew_sin_mul_cos_eq_zero, mul_zero, add_zero]

/-- For $N > 0$, the mean velocity is bounded below by $|E| - |b|$ independently of the coupling
strengths $J, K$. -/
theorem abs_sub_le_meanVelocity {N : ℕ} (hN : 0 < N) (b E J K : ℝ) (α β x θ : Fin N → ℝ) :
    |E| - |b| ≤ meanVelocity N b E J K α β x θ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum := sum_swarmalatorXVel N b E J α x θ
  have hNE : (N : ℝ) * E =
      (∑ i : Fin N, swarmalatorXVel N b E J α x θ i) -
        b * ∑ i : Fin N, Real.sin (α i - x i) := by
    linarith
  have hsin_bound : ∑ i : Fin N, |Real.sin (α i - x i)| ≤ (N : ℝ) := by
    calc
      ∑ i : Fin N, |Real.sin (α i - x i)| ≤ ∑ _i : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Real.abs_sin_le_one _
      _ = (N : ℝ) := by simp
  have hv_bound :
      ∑ i : Fin N, |swarmalatorXVel N b E J α x θ i| ≤
        ∑ i : Fin N, Real.sqrt (swarmalatorXVel N b E J α x θ i ^ 2 +
          swarmalatorThetaVel N b E K β x θ i ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hNE_le :
      (N : ℝ) * |E| ≤
        (∑ i : Fin N, Real.sqrt (swarmalatorXVel N b E J α x θ i ^ 2 +
          swarmalatorThetaVel N b E K β x θ i ^ 2)) + |b| * (N : ℝ) := by
    calc
      (N : ℝ) * |E| = |(N : ℝ) * E| := by rw [abs_mul, abs_of_nonneg hN_pos.le]
      _ = |(∑ i : Fin N, swarmalatorXVel N b E J α x θ i) -
            b * ∑ i : Fin N, Real.sin (α i - x i)| := by rw [hNE]
      _ ≤ |∑ i : Fin N, swarmalatorXVel N b E J α x θ i| +
            |b * ∑ i : Fin N, Real.sin (α i - x i)| := abs_sub _ _
      _ ≤ (∑ i : Fin N, |swarmalatorXVel N b E J α x θ i|) +
            |b| * ∑ i : Fin N, |Real.sin (α i - x i)| := by
          rw [abs_mul]
          exact add_le_add (Finset.abs_sum_le_sum_abs _ _)
            (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _))
      _ ≤ (∑ i : Fin N, Real.sqrt (swarmalatorXVel N b E J α x θ i ^ 2 +
            swarmalatorThetaVel N b E K β x θ i ^ 2)) + |b| * (N : ℝ) :=
          add_le_add hv_bound (mul_le_mul_of_nonneg_left hsin_bound (abs_nonneg _))
  have hscaled := mul_le_mul_of_nonneg_left hNE_le (inv_nonneg.mpr hN_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul, mul_add, ← meanVelocity_apply,
    mul_left_comm, inv_mul_cancel₀ hN_pos.ne', mul_one] at hscaled
  linarith

/-- For $N > 0$, arbitrary couplings $J, K$, and $|b| < |E|$, the mean velocity is strictly
positive (in particular $\langle V \rangle > 0$ for $|E| > 1$ at $b = 1$). -/
theorem meanVelocity_pos_of_abs_lt {N : ℕ} (hN : 0 < N) {b E : ℝ} (hEb : |b| < |E|)
    (J K : ℝ) (α β x θ : Fin N → ℝ) :
    0 < meanVelocity N b E J K α β x θ := by
  have hlb := abs_sub_le_meanVelocity hN b E J K α β x θ
  linarith

/-- For $N > 0$ and $|b| < |E|$, no configuration can be simultaneously stationary in all
positions and phases. -/
theorem not_stationary_of_abs_lt {N : ℕ} (hN : 0 < N) {b E : ℝ} (hEb : |b| < |E|)
    (J K : ℝ) (α β x θ : Fin N → ℝ) :
    ¬ ∀ i : Fin N,
      swarmalatorXVel N b E J α x θ i = 0 ∧ swarmalatorThetaVel N b E K β x θ i = 0 := by
  intro hstat
  have hpos := meanVelocity_pos_of_abs_lt hN hEb J K α β x θ
  have hzero := (meanVelocity_eq_zero_iff hN b E J K α β x θ).mpr hstat
  linarith

end Papers.arxiv_2312_07014
