module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v1 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2305_04251.OrmerodIntegrable

/-!
# Mellin Representation of the Fractional Laplacian (`\ref{Th1}`, `\eqref{eq:th1}`)

This module proves **Theorem `\ref{Th1}`** (`\eqref{eq:th1}`), its direct integral form on
`α < s.re < n`, its removable singularity at `s = α`, and the pole witness at `n = 2`, `α = 1`,
`s = 1` from Gianni Pagnini and Claudio Runfola, *Mellin definition of the fractional Laplacian*
(`arXiv:2305.04251`, `main.tex`, Sections 2 and 3.1).

## Main declarations

- `Papers.«arxiv-2305.04251».mellin_fractionalLaplacian_eq`: **Theorem `\ref{Th1}`**
  (`\eqref{eq:th1}`) expressing `\mathcal{M}(\mathcal{L}_\alpha f)(s)` on `0 < s.re < n`,
  `s ≠ α`.
- `Papers.«arxiv-2305.04251».mellin_fractionalLaplacian_eq_mellin_of_alpha_lt_re`: direct integral
  form on `α < s.re < n`.
- `Papers.«arxiv-2305.04251».tendsto_mellin_fractionalLaplacian_nhdsWithin_alpha`: removable
  singularity limit at `s = α` when `0 < α < min(2, n)`.
- `Papers.«arxiv-2305.04251».mellin_fractionalLaplacian_pole_at_alpha_witness`: refutation witness
  at `n = 2`, `α = 1`, `s = 1`, `f = gaussianPi 2` showing why `s ≠ α` is required.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2305_04251

/-! ### Theorem `\ref{Th1}` (`\eqref{eq:th1}`) and removable singularity at `s = α` -/

section MainTheorem

/-- **Theorem `\ref{Th1}` (`\eqref{eq:th1}`)**: for `0 < α < 2`, a radial Schwartz function
`f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)` (`0 < n`), and `s : ℂ` in the open strip `0 < s.re < n` with
`s ≠ α`,
`\mathcal{M}(\mathcal{L}_\alpha f)(s) =
  -2^\alpha \frac{\Gamma(s/2)\Gamma((n-(s-\alpha))/2)}{\Gamma((n-s)/2)\Gamma((s-\alpha)/2)}
  \mathcal{M} f(s-\alpha)`. -/
theorem mellin_fractionalLaplacian_eq {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hf : IsRadial (f : EuclideanSpace ℝ (Fin n) → ℂ))
    {s : ℂ} (hs₀ : 0 < s.re) (hsn : s.re < n) (hsα : s ≠ (α : ℂ)) :
    mellin (radialProfile hn (fractionalLaplacian α f)) s =
      -((2 : ℂ) ^ (α : ℂ)) *
        ((Complex.Gamma (s / 2) * Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2)) /
          (Complex.Gamma (((n : ℂ) - s) / 2) * Complex.Gamma ((s - (α : ℂ)) / 2))) *
        mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ)) := by
  -- Step 1 (`\eqref{eq:proof1}`): Apply Ormerod's functional equation to `fractionalLaplacian α f`.
  have horm1 := ormerod_mellin_fourierPrime_of_integrable hn
    (continuous_fractionalLaplacian hα0 f) hf.fractionalLaplacian
    (integrable_fractionalLaplacian hα0 hα2 f) (bounded_fractionalLaplacian hα0 f)
    (continuous_paperFourierPrime_fractionalLaplacian hα0 hα2 f)
    (integrable_paperFourierPrime_fractionalLaplacian hα0 hα2 f)
    (bounded_paperFourierPrime_fractionalLaplacian hα0 hα2 f) hs₀ hsn
  -- Step 2 (`\eqref{eq:proof2}`, first two equalities):
  -- `\mathcal{M}(\mathcal{F}'(\mathcal{L}_\alpha f))(n - s) =
  --   -(2\pi)^\alpha \mathcal{M}(\mathcal{F}' f)(n - (s - \alpha))`.
  have hmellin_fp :
      mellin (radialProfile hn (paperFourierPrime (fractionalLaplacian α f))) ((n : ℂ) - s) =
        -((2 * Real.pi : ℂ) ^ (α : ℂ)) *
          mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f))
            ((n : ℂ) - (s - (α : ℂ))) := by
    have hns_α_re : 0 < ((n : ℂ) - (s - (α : ℂ))).re := by
      simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
      linarith
    rw [mellinRadialMero_eq_mellin _ hns_α_re, mellin, mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnorm_smul : ‖r • radialUnitVec n hn‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
    simp only [radialProfile_apply, smul_eq_mul, coe_radialProfileCLM]
    rw [paperFourierPrime_fractionalLaplacian hα0 hα2 f (r • radialUnitVec n hn), hnorm_smul,
      paperFourierPrimeSchwartz_apply]
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h2pi_r_pow : (((2 * Real.pi * r) ^ α : ℝ) : ℂ) =
        ((2 * Real.pi : ℂ) ^ (α : ℂ)) * (r : ℂ) ^ (α : ℂ) := by
      rw [Real.mul_rpow h2pi_pos.le hr.le, Complex.ofReal_mul,
        Complex.ofReal_cpow h2pi_pos.le, Complex.ofReal_cpow hr.le,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [h2pi_r_pow]
    have hr_comb : (r : ℂ) ^ (((n : ℂ) - s) - 1) * (r : ℂ) ^ (α : ℂ) =
        (r : ℂ) ^ (((n : ℂ) - (s - (α : ℂ))) - 1) := by
      rw [← Complex.cpow_add _ _ hr0]
      congr 1
      ring
    calc (r : ℂ) ^ (((n : ℂ) - s) - 1) *
          (-(((2 * Real.pi : ℂ) ^ (α : ℂ)) * (r : ℂ) ^ (α : ℂ)) *
            paperFourierPrime f (r • radialUnitVec n hn))
        = -((2 * Real.pi : ℂ) ^ (α : ℂ)) *
            (((r : ℂ) ^ (((n : ℂ) - s) - 1) * (r : ℂ) ^ (α : ℂ)) *
              paperFourierPrime f (r • radialUnitVec n hn)) := by ring
      _ = -((2 * Real.pi : ℂ) ^ (α : ℂ)) *
            ((r : ℂ) ^ (((n : ℂ) - (s - (α : ℂ))) - 1) *
              paperFourierPrime f (r • radialUnitVec n hn)) := by rw [hr_comb]
  -- Step 3 (`\eqref{eq:proof2}`, third equality):
  -- Apply meromorphic Ormerod (`ormerod_mellin_fourierPrime_mero`) at `s - α`.
  have hs_left : ∀ k : ℕ, s - (α : ℂ) ≠ -(2 * k : ℂ) := by
    intro k hk
    rcases k with _ | k
    · simp only [Nat.cast_zero, mul_zero, neg_zero, sub_eq_zero] at hk
      exact hsα hk
    · have hre := congrArg Complex.re hk
      rw [Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, zero_mul, sub_zero,
        Nat.cast_succ] at hre
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
  have hs_right : ∀ k : ℕ, (n : ℂ) - (s - (α : ℂ)) ≠ -(2 * k : ℂ) := by
    intro k hk
    have hre := congrArg Complex.re hk
    rw [Complex.sub_re, Complex.sub_re, Complex.natCast_re, Complex.ofReal_re, Complex.neg_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re,
      zero_mul, sub_zero] at hre
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have horm2 := ormerod_mellin_fourierPrime_mero hn f hf hs_left hs_right
  have hG_num_ne : Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    have : (((n : ℂ) - (s - (α : ℂ))) / 2).re = ((n : ℝ) - s.re + α) / 2 := by
      simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
      ring
    linarith
  have hG_den_ne : Complex.Gamma ((s - (α : ℂ)) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    apply hs_left m
    have h2 := congrArg (· * (2 : ℂ)) hm
    simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0), neg_mul, mul_comm] using h2
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmellin_fp_solve :
      mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f))
        ((n : ℂ) - (s - (α : ℂ))) =
      (Real.pi : ℂ) ^ (-((n : ℂ) / 2 - (s - (α : ℂ)))) *
        (Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2) /
          Complex.Gamma ((s - (α : ℂ)) / 2)) *
        mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ)) := by
    have hinv_pi : (Real.pi : ℂ) ^ (-((n : ℂ) / 2 - (s - (α : ℂ)))) *
        (Real.pi : ℂ) ^ ((n : ℂ) / 2 - (s - (α : ℂ))) = 1 := by
      rw [← Complex.cpow_add _ _ hpi0, neg_add_cancel, Complex.cpow_zero]
    rw [horm2]
    calc mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f))
            ((n : ℂ) - (s - (α : ℂ)))
        = 1 * 1 *
            mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f))
              ((n : ℂ) - (s - (α : ℂ))) := by ring
      _ = ((Real.pi : ℂ) ^ (-((n : ℂ) / 2 - (s - (α : ℂ)))) *
            (Real.pi : ℂ) ^ ((n : ℂ) / 2 - (s - (α : ℂ)))) *
            ((Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2) /
              Complex.Gamma ((s - (α : ℂ)) / 2)) *
              (Complex.Gamma ((s - (α : ℂ)) / 2) /
                Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2))) *
            mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f))
              ((n : ℂ) - (s - (α : ℂ))) := by
          rw [hinv_pi]
          congr 2
          field_simp [hG_num_ne, hG_den_ne]
      _ = (Real.pi : ℂ) ^ (-((n : ℂ) / 2 - (s - (α : ℂ)))) *
            (Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2) /
              Complex.Gamma ((s - (α : ℂ)) / 2)) *
            ((Real.pi : ℂ) ^ ((n : ℂ) / 2 - (s - (α : ℂ))) *
              (Complex.Gamma ((s - (α : ℂ)) / 2) /
                Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2)) *
              mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f))
                ((n : ℂ) - (s - (α : ℂ)))) := by ring
  -- Step 4: Combine `\eqref{eq:proof1}` and `\eqref{eq:proof2}` to obtain `\eqref{eq:th1}`.
  rw [horm1, hmellin_fp, hmellin_fp_solve]
  have h2pi_split : ((2 * Real.pi : ℂ) ^ (α : ℂ)) =
      (2 : ℂ) ^ (α : ℂ) * (Real.pi : ℂ) ^ (α : ℂ) := by
    have h2pi_eq : (2 * Real.pi : ℂ) = ((2 : ℝ) : ℂ) * (Real.pi : ℂ) := by norm_num
    rw [h2pi_eq, Complex.mul_cpow_ofReal_nonneg zero_le_two Real.pi_pos.le]
    norm_num
  have hpi_cancel : (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
      ((Real.pi : ℂ) ^ (α : ℂ) * (Real.pi : ℂ) ^ (-((n : ℂ) / 2 - (s - (α : ℂ))))) = 1 := by
    rw [← Complex.cpow_add _ _ hpi0, ← Complex.cpow_add _ _ hpi0]
    have hexp : ((n : ℂ) / 2 - s) + ((α : ℂ) + -((n : ℂ) / 2 - (s - (α : ℂ)))) = 0 := by ring
    rw [hexp, Complex.cpow_zero]
  rw [h2pi_split]
  calc (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
        (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) *
        (-((2 : ℂ) ^ (α : ℂ) * (Real.pi : ℂ) ^ (α : ℂ)) *
          ((Real.pi : ℂ) ^ (-((n : ℂ) / 2 - (s - (α : ℂ)))) *
            (Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2) /
              Complex.Gamma ((s - (α : ℂ)) / 2)) *
            mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ))))
      = -((2 : ℂ) ^ (α : ℂ)) *
          ((Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
            ((Real.pi : ℂ) ^ (α : ℂ) * (Real.pi : ℂ) ^ (-((n : ℂ) / 2 - (s - (α : ℂ)))))) *
          ((Complex.Gamma (s / 2) * Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2)) /
            (Complex.Gamma (((n : ℂ) - s) / 2) * Complex.Gamma ((s - (α : ℂ)) / 2))) *
          mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ)) := by ring
    _ = -((2 : ℂ) ^ (α : ℂ)) *
          ((Complex.Gamma (s / 2) * Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2)) /
            (Complex.Gamma (((n : ℂ) - s) / 2) * Complex.Gamma ((s - (α : ℂ)) / 2))) *
          mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ)) := by
        rw [hpi_cancel, mul_one]

/-- **Direct integral form of Theorem `\ref{Th1}`** on the sub-strip `α < s.re < n`, where
`mellinRadialMero (radialProfileCLM hn f) (s - α)` coincides with the literal Mellin integral
`mellin (radialProfile hn f) (s - α)`. -/
theorem mellin_fractionalLaplacian_eq_mellin_of_alpha_lt_re {n : ℕ} (hn : 0 < n)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hf : IsRadial (f : EuclideanSpace ℝ (Fin n) → ℂ))
    {s : ℂ} (hsα : α < s.re) (hsn : s.re < n) :
    mellin (radialProfile hn (fractionalLaplacian α f)) s =
      -((2 : ℂ) ^ (α : ℂ)) *
        ((Complex.Gamma (s / 2) * Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2)) /
          (Complex.Gamma (((n : ℂ) - s) / 2) * Complex.Gamma ((s - (α : ℂ)) / 2))) *
        mellin (radialProfile hn (f : EuclideanSpace ℝ (Fin n) → ℂ)) (s - (α : ℂ)) := by
  have hs₀ : 0 < s.re := lt_trans hα0 hsα
  have hs_ne : s ≠ (α : ℂ) := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re] at this
    linarith
  have hsα_re : 0 < (s - (α : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  rw [mellin_fractionalLaplacian_eq hn hα0 hα2 f hf hs₀ hsn hs_ne,
    mellinRadialMero_eq_mellin _ hsα_re, coe_radialProfileCLM]

/-- **Removable singularity of `\eqref{eq:th1}` at `s = α`** (when `0 < α < min(2, n)`):
as `s → α` with `s ≠ α`, the simple zero of `1 / Γ((s - α)/2)` cancels the simple pole of
`\mathcal{M} f(s - α)` at `0` (with residue `f(0)`), yielding the finite value
`-\pi^{n/2-\alpha}(2\pi)^\alpha (\Gamma(\alpha/2) / \Gamma((n - \alpha)/2))`
`\mathcal{M}(\mathcal{F}' f)(n)`. -/
theorem tendsto_mellin_fractionalLaplacian_nhdsWithin_alpha {n : ℕ} (hn : 0 < n)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hαn : α < n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hf : IsRadial (f : EuclideanSpace ℝ (Fin n) → ℂ)) :
    Tendsto
      (fun s : ℂ ↦ -((2 : ℂ) ^ (α : ℂ)) *
        ((Complex.Gamma (s / 2) * Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2)) /
          (Complex.Gamma (((n : ℂ) - s) / 2) * Complex.Gamma ((s - (α : ℂ)) / 2))) *
        mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ)))
      (𝓝[≠] (α : ℂ))
      (𝓝 (-((Real.pi : ℂ) ^ ((n : ℂ) / 2 - (α : ℂ)) * ((2 * Real.pi : ℂ) ^ (α : ℂ))) *
        (Complex.Gamma ((α : ℂ) / 2) / Complex.Gamma (((n : ℂ) - (α : ℂ)) / 2)) *
        mellin (radialProfile hn (paperFourierPrimeSchwartz f :
          EuclideanSpace ℝ (Fin n) → ℂ)) (n : ℂ))) := by
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < (n : ℝ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hα_mem : (α : ℂ) ∈ U := ⟨by simp [hα0], by simp [hαn]⟩
  have hev : (fun s : ℂ ↦ -((2 : ℂ) ^ (α : ℂ)) *
      ((Complex.Gamma (s / 2) * Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2)) /
        (Complex.Gamma (((n : ℂ) - s) / 2) * Complex.Gamma ((s - (α : ℂ)) / 2))) *
      mellinRadialMero (radialProfileCLM hn f) (s - (α : ℂ))) =ᶠ[𝓝[≠] (α : ℂ)]
      fun s : ℂ ↦ mellin (radialProfile hn (fractionalLaplacian α f)) s := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hα_mem), self_mem_nhdsWithin] with
      s hsU hs_ne
    exact (mellin_fractionalLaplacian_eq hn hα0 hα2 f hf hsU.1 hsU.2 hs_ne).symm
  refine Tendsto.congr' hev.symm ?_
  have hrad_fl : IsRadial (fractionalLaplacian α f) := hf.fractionalLaplacian
  have hint_fl : Integrable (fractionalLaplacian α f) :=
    integrable_fractionalLaplacian hα0 hα2 f
  have hcont_fl : Continuous (fractionalLaplacian α f) :=
    continuous_fractionalLaplacian hα0 f
  have hfl_val : mellin (radialProfile hn (fractionalLaplacian α f)) (α : ℂ) =
      -((Real.pi : ℂ) ^ ((n : ℂ) / 2 - (α : ℂ)) * ((2 * Real.pi : ℂ) ^ (α : ℂ))) *
        (Complex.Gamma ((α : ℂ) / 2) / Complex.Gamma (((n : ℂ) - (α : ℂ)) / 2)) *
        mellin (radialProfile hn (paperFourierPrimeSchwartz f :
          EuclideanSpace ℝ (Fin n) → ℂ)) (n : ℂ) := by
    have horm := ormerod_mellin_fourierPrime_of_integrable hn
      hcont_fl hrad_fl hint_fl (bounded_fractionalLaplacian hα0 f)
      (continuous_paperFourierPrime_fractionalLaplacian hα0 hα2 f)
      (integrable_paperFourierPrime_fractionalLaplacian hα0 hα2 f)
      (bounded_paperFourierPrime_fractionalLaplacian hα0 hα2 f)
      (s := (α : ℂ)) (by simpa using hα0) (by simpa using hαn)
    have hmellin_fp0 :
        mellin (radialProfile hn (paperFourierPrime (fractionalLaplacian α f)))
          ((n : ℂ) - (α : ℂ)) =
          -((2 * Real.pi : ℂ) ^ (α : ℂ)) *
            mellin (radialProfile hn (paperFourierPrimeSchwartz f :
              EuclideanSpace ℝ (Fin n) → ℂ)) (n : ℂ) := by
      rw [mellin, mellin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hnorm_smul : ‖r • radialUnitVec n hn‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
      simp only [radialProfile_apply, smul_eq_mul]
      rw [paperFourierPrime_fractionalLaplacian hα0 hα2 f (r • radialUnitVec n hn), hnorm_smul,
        paperFourierPrimeSchwartz_apply]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h2pi_r_pow : (((2 * Real.pi * r) ^ α : ℝ) : ℂ) =
          ((2 * Real.pi : ℂ) ^ (α : ℂ)) * (r : ℂ) ^ (α : ℂ) := by
        rw [Real.mul_rpow h2pi_pos.le hr.le, Complex.ofReal_mul,
          Complex.ofReal_cpow h2pi_pos.le, Complex.ofReal_cpow hr.le,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [h2pi_r_pow]
      have hr_comb : (r : ℂ) ^ (((n : ℂ) - (α : ℂ)) - 1) * (r : ℂ) ^ (α : ℂ) =
          (r : ℂ) ^ ((n : ℂ) - 1) := by
        rw [← Complex.cpow_add _ _ hr0]
        congr 1
        ring
      calc (r : ℂ) ^ (((n : ℂ) - (α : ℂ)) - 1) *
            (-(((2 * Real.pi : ℂ) ^ (α : ℂ)) * (r : ℂ) ^ (α : ℂ)) *
              paperFourierPrime f (r • radialUnitVec n hn))
          = -((2 * Real.pi : ℂ) ^ (α : ℂ)) *
              (((r : ℂ) ^ (((n : ℂ) - (α : ℂ)) - 1) * (r : ℂ) ^ (α : ℂ)) *
                paperFourierPrime f (r • radialUnitVec n hn)) := by ring
        _ = -((2 * Real.pi : ℂ) ^ (α : ℂ)) *
              ((r : ℂ) ^ ((n : ℂ) - 1) *
                paperFourierPrime f (r • radialUnitVec n hn)) := by rw [hr_comb]
    rw [horm, hmellin_fp0]
    ring
  rw [← hfl_val]
  let G_U : ℂ → ℂ := fun s ↦
    (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
      (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) *
      (-((2 * Real.pi : ℂ) ^ (α : ℂ)) *
        mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f))
          ((n : ℂ) - (s - (α : ℂ))))
  have hev_U : mellin (radialProfile hn (fractionalLaplacian α f)) =ᶠ[𝓝 (α : ℂ)] G_U := by
    filter_upwards [hU_open.mem_nhds hα_mem] with s ⟨hs0, hsn⟩
    have horm := ormerod_mellin_fourierPrime_of_integrable hn
      hcont_fl hrad_fl hint_fl (bounded_fractionalLaplacian hα0 f)
      (continuous_paperFourierPrime_fractionalLaplacian hα0 hα2 f)
      (integrable_paperFourierPrime_fractionalLaplacian hα0 hα2 f)
      (bounded_paperFourierPrime_fractionalLaplacian hα0 hα2 f) hs0 hsn
    have hns_α_re : 0 < ((n : ℂ) - (s - (α : ℂ))).re := by
      simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
      linarith
    have hmellin_fp :
        mellin (radialProfile hn (paperFourierPrime (fractionalLaplacian α f))) ((n : ℂ) - s) =
          -((2 * Real.pi : ℂ) ^ (α : ℂ)) *
            mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f))
              ((n : ℂ) - (s - (α : ℂ))) := by
      rw [mellinRadialMero_eq_mellin _ hns_α_re, mellin, mellin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hnorm_smul : ‖r • radialUnitVec n hn‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
      simp only [radialProfile_apply, smul_eq_mul, coe_radialProfileCLM]
      rw [paperFourierPrime_fractionalLaplacian hα0 hα2 f (r • radialUnitVec n hn), hnorm_smul,
        paperFourierPrimeSchwartz_apply]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h2pi_r_pow : (((2 * Real.pi * r) ^ α : ℝ) : ℂ) =
          ((2 * Real.pi : ℂ) ^ (α : ℂ)) * (r : ℂ) ^ (α : ℂ) := by
        rw [Real.mul_rpow h2pi_pos.le hr.le, Complex.ofReal_mul,
          Complex.ofReal_cpow h2pi_pos.le, Complex.ofReal_cpow hr.le,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [h2pi_r_pow]
      have hr_comb : (r : ℂ) ^ (((n : ℂ) - s) - 1) * (r : ℂ) ^ (α : ℂ) =
          (r : ℂ) ^ (((n : ℂ) - (s - (α : ℂ))) - 1) := by
        rw [← Complex.cpow_add _ _ hr0]
        congr 1
        ring
      calc (r : ℂ) ^ (((n : ℂ) - s) - 1) *
            (-(((2 * Real.pi : ℂ) ^ (α : ℂ)) * (r : ℂ) ^ (α : ℂ)) *
              paperFourierPrime f (r • radialUnitVec n hn))
          = -((2 * Real.pi : ℂ) ^ (α : ℂ)) *
              (((r : ℂ) ^ (((n : ℂ) - s) - 1) * (r : ℂ) ^ (α : ℂ)) *
                paperFourierPrime f (r • radialUnitVec n hn)) := by ring
        _ = -((2 * Real.pi : ℂ) ^ (α : ℂ)) *
              ((r : ℂ) ^ (((n : ℂ) - (s - (α : ℂ))) - 1) *
                paperFourierPrime f (r • radialUnitVec n hn)) := by rw [hr_comb]
    dsimp only [G_U]
    rw [horm, hmellin_fp]
  have hG_an : AnalyticAt ℂ G_U (α : ℂ) := by
    have hrad_fp : IsRadial (paperFourierPrimeSchwartz f : EuclideanSpace ℝ (Fin n) → ℂ) := by
      rw [coe_paperFourierPrimeSchwartz]
      exact hf.paperFourierPrime
    have hm_fp_an := analyticOnNhd_mellinRadialMero_of_even (radialProfileCLM_even hn hrad_fp)
    have hpi_an : AnalyticAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ ((n : ℂ) / 2 - w)) (α : ℂ) := by
      have hdiff : Differentiable ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ ((n : ℂ) / 2 - w)) := fun w ↦
        (differentiableAt_const _ |>.sub differentiableAt_id).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ) _ (mem_univ _)
    have hG_num : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) (α : ℂ) := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) {w : ℂ | 0 < w.re} := by
        intro w hw
        have hne : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := by
          intro m hm
          have hre := congrArg Complex.re hm
          rw [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith [show (0 : ℝ) < w.re from hw]
        exact ((Complex.differentiableAt_Gamma _ hne).comp w
          (differentiableAt_id.div_const (2 : ℂ))).differentiableWithinAt
      exact (hdiff.analyticOnNhd hopen) _ (by simpa using hα0)
    have hG_den_ne : Complex.Gamma (((n : ℂ) - (α : ℂ)) / 2) ≠ 0 := by
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
      linarith
    have hG_den : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (((n : ℂ) - w) / 2)) (α : ℂ) := by
      have hopen : IsOpen {w : ℂ | w.re < (n : ℝ)} :=
        isOpen_lt Complex.continuous_re continuous_const
      have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.Gamma (((n : ℂ) - w) / 2))
          {w : ℂ | w.re < (n : ℝ)} := by
        intro w hw
        have hne : ∀ m : ℕ, ((n : ℂ) - w) / 2 ≠ -(m : ℂ) := by
          intro m hm
          have hre := congrArg Complex.re hm
          rw [Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re,
            Complex.neg_re, Complex.natCast_re] at hre
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith [show w.re < (n : ℝ) from hw]
        exact ((Complex.differentiableAt_Gamma _ hne).comp w
          ((differentiableAt_const _ |>.sub differentiableAt_id).div_const
            (2 : ℂ))).differentiableWithinAt
      exact (hdiff.analyticOnNhd hopen) _ (by simpa using hαn)
    have hm_comp : AnalyticAt ℂ
        (fun w : ℂ ↦ mellinRadialMero (radialProfileCLM hn (paperFourierPrimeSchwartz f))
          ((n : ℂ) - (w - (α : ℂ)))) (α : ℂ) := by
      have hsub : AnalyticAt ℂ (fun w : ℂ ↦ (n : ℂ) - (w - (α : ℂ))) (α : ℂ) :=
        analyticAt_const.sub (analyticAt_id.sub analyticAt_const)
      refine (hm_fp_an _ ?_).comp hsub
      intro k hk
      have hre := congrArg Complex.re hk
      rw [Complex.sub_re, Complex.sub_re, Complex.natCast_re, Complex.ofReal_re,
        Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, zero_mul, sub_zero] at hre
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact (hpi_an.mul (hG_num.div hG_den hG_den_ne)).mul (analyticAt_const.mul hm_comp)
  have hcont_at : ContinuousAt (mellin (radialProfile hn (fractionalLaplacian α f))) (α : ℂ) :=
    hG_an.continuousAt.congr hev_U.symm
  exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds

/-- **Pole witness at `s = α` for `\eqref{eq:th1}`**: when `n = 2`, `α = 1`, `s = 1`, and
`f = gaussianPi 2`, the true Mellin transform `mellin (radialProfile _ (fractionalLaplacian 1 f)) 1`
equals `-1` (by removable-singularity evaluation), whereas the literal RHS of `\eqref{eq:th1}`
contains `1 / Γ((s - α) / 2) = 1 / Γ(0) = 0` and evaluates to `0`, confirming that the side
condition `s ≠ α` is required. -/
theorem mellin_fractionalLaplacian_pole_at_alpha_witness :
    let hn : 0 < 2 := by decide
    let f := gaussianPi 2
    mellin (radialProfile hn (fractionalLaplacian 1 f)) 1 = -1 ∧
      (-((2 : ℂ) ^ ((1 : ℝ) : ℂ)) *
        ((Complex.Gamma ((1 : ℂ) / 2) * Complex.Gamma (((2 : ℂ) - (1 - 1)) / 2)) /
          (Complex.Gamma (((2 : ℂ) - 1) / 2) * Complex.Gamma (((1 : ℂ) - 1) / 2))) *
        mellinRadialMero (radialProfileCLM hn f) ((1 : ℂ) - 1) = 0) ∧
      mellin (radialProfile hn (fractionalLaplacian 1 f)) 1 ≠
        -((2 : ℂ) ^ ((1 : ℝ) : ℂ)) *
          ((Complex.Gamma ((1 : ℂ) / 2) * Complex.Gamma (((2 : ℂ) - (1 - 1)) / 2)) /
            (Complex.Gamma (((2 : ℂ) - 1) / 2) * Complex.Gamma (((1 : ℂ) - 1) / 2))) *
          mellinRadialMero (radialProfileCLM hn f) ((1 : ℂ) - 1) := by
  intro hn f
  have hrhs_zero : -((2 : ℂ) ^ ((1 : ℝ) : ℂ)) *
      ((Complex.Gamma ((1 : ℂ) / 2) * Complex.Gamma (((2 : ℂ) - (1 - 1)) / 2)) /
        (Complex.Gamma (((2 : ℂ) - 1) / 2) * Complex.Gamma (((1 : ℂ) - 1) / 2))) *
      mellinRadialMero (radialProfileCLM hn f) ((1 : ℂ) - 1) = 0 := by
    simp [Complex.Gamma_zero]
  have hlhs_val : mellin (radialProfile hn (fractionalLaplacian 1 f)) 1 = -1 := by
    have horm := ormerod_mellin_fourierPrime_of_integrable hn
      (continuous_fractionalLaplacian (by norm_num : (0 : ℝ) < 1) f)
      (isRadial_gaussianPi 2).fractionalLaplacian
      (integrable_fractionalLaplacian (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) f)
      (bounded_fractionalLaplacian (by norm_num : (0 : ℝ) < 1) f)
      (continuous_paperFourierPrime_fractionalLaplacian (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2) f)
      (integrable_paperFourierPrime_fractionalLaplacian (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2) f)
      (bounded_paperFourierPrime_fractionalLaplacian (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2) f)
      (by simp : (0 : ℝ) < (1 : ℂ).re) (by simp : (1 : ℂ).re < 2)
    have hm_fp2 :
        mellin (radialProfile hn (paperFourierPrime (fractionalLaplacian 1 f)))
          (((2 : ℕ) : ℂ) - 1) =
          -((2 * Real.pi : ℂ) ^ ((1 : ℝ) : ℂ)) *
            mellin (radialProfile hn (paperFourierPrimeSchwartz f :
              EuclideanSpace ℝ (Fin 2) → ℂ)) 2 := by
      rw [mellin, mellin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hnorm_smul : ‖r • radialUnitVec 2 hn‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
      simp only [radialProfile_apply, smul_eq_mul]
      rw [paperFourierPrime_fractionalLaplacian (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2) f (r • radialUnitVec 2 hn), hnorm_smul,
        paperFourierPrimeSchwartz_apply]
      have hrew_pow : (r : ℂ) ^ (((2 : ℕ) : ℂ) - 1 - 1) = (r : ℂ) ^ (0 : ℂ) := by congr 1; ring
      have hrew_pow2 : (r : ℂ) ^ ((2 : ℂ) - 1) = (r : ℂ) ^ (1 : ℂ) := by congr 1; ring
      rw [hrew_pow, hrew_pow2, Complex.cpow_zero, Complex.cpow_one]
      simp only [Real.rpow_one, Complex.ofReal_one, Complex.cpow_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring
    rw [horm, hm_fp2]
    have hfp_eq : (paperFourierPrimeSchwartz f : EuclideanSpace ℝ (Fin 2) → ℂ) =
        (f : EuclideanSpace ℝ (Fin 2) → ℂ) := by
      ext κ
      rw [paperFourierPrimeSchwartz_apply]
      exact paperFourierPrime_gaussianPi 2 κ
    rw [hfp_eq, mellin_radialProfile_gaussianPi hn (by simp : (0 : ℝ) < (2 : ℂ).re)]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hG_half_ne : Complex.Gamma ((1 : ℂ) / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp)
    have h2sub1 : (((2 : ℕ) : ℂ) - 1) / 2 = (1 : ℂ) / 2 := by norm_num
    have h2div2 : (2 : ℂ) / 2 = 1 := by norm_num
    have hneg2div2 : -(2 : ℂ) / 2 = -1 := by norm_num
    have hpi_exp : ((2 : ℕ) : ℂ) / 2 - 1 = 0 := by norm_num
    rw [h2sub1, h2div2, hneg2div2, hpi_exp, Complex.cpow_zero, Complex.Gamma_one,
      Complex.cpow_neg_one, Complex.ofReal_one, Complex.cpow_one]
    field_simp [hpi0, hG_half_ne]
  refine ⟨hlhs_val, hrhs_zero, ?_⟩
  rw [hlhs_val, hrhs_zero]
  norm_num

end MainTheorem

end Papers.arxiv_2305_04251
