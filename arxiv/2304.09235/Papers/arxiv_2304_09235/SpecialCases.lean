module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Giovanni Samaey, Karl
   Meerbergen, "Diagonalization-Based Preconditioners and Generalized Convergence Bounds for
   ParaOpt", arXiv:2304.09235, https://arxiv.org/abs/2304.09235, DOI:
   https://doi.org/10.1137/23m1571423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09235.Propagators
public import Papers.arxiv_2304_09235.TrackingConvergence
public import Papers.arxiv_2304_09235.TerminalConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Special Convergence Cases: Tracking Exact/IE1 and Terminal-Cost FOTD vs. FDTO (`arXiv:2304.09235`)

Formalizes Example 3.7 (`\label{ex:conv:conv:special}`, Equation (3.15)), its proof in Appendix A.4
(`src/apdx-po-prop/special.tex`, Equations (A.7)–(A.10)), and the unconditional convergence vs.
possible divergence contrast between one-step FOTD and FDTO implicit-Euler coarse propagators for
terminal-cost ParaOpt (`src/conv/interp.tex:81-83`, `src/num/conv-tc.tex:23`) in Bouillon, Samaey,
and Meerbergen (`arXiv:2304.09235`), under standard Lean axioms.

## Main declarations

- `trackingSpecialS`, `trackingSpecialA`, `trackingSpecialB`: auxiliary quantities `s`,
  `a = cosh s`, and `b = sinh s / s` from Appendix A.4.
- `hasSum_cosh_maclaurin`, `hasSum_sinh_div_maclaurin`: Maclaurin series expansions of
  `cosh s` and `sinh s / s` (Equation (A.7)).
- `one_lt_sinh_div_of_pos`, `sinh_div_lt_cosh_of_pos`: `1 < sinh s / s < cosh s` for `s > 0`.
- `cosh_mul_one_sub_sq_lt_one`, `hasDerivAt_trackingSpecialGap`, `trackingSpecial_ineq1`,
  `trackingSpecial_ineq2`: Appendix A.4 inequalities (Equations (A.8)–(A.10)).
- `trackingExactPhi_lt_trackingIEPhi_one`, `trackingModalBound_exact_ie1_lt_one`,
  `example3_7_tracking_exact_ie1_convergence`: Example 3.7 (`ρ < ρ* < 1` for all `ΔT, γ > 0`
  and `hK : K.PosDef`).
- `terminalModalBound_exact_fotd_ie1_lt_one`, `terminal_exact_fotd_ie1_convergence`:
  unconditional convergence `ρ ≤ ρ* < 1` for exact fine and 1-step FOTD implicit-Euler coarse
  terminal-cost ParaOpt on any `hK : K.PosDef` (`src/conv/interp.tex:83`, `src/num/conv-tc.tex:23`).
- `terminal_exact_fdto_ie1_divergent_example`: concrete counterexample (`ΔT = 4`, `σ = 1`,
  `γ = 1 / 100`, `M = 1`, `L̂ = 1`) showing 1-step FDTO implicit Euler can diverge (`1 < ρ(S)`).

## Source correspondence

- `src/conv/conv.tex` (`\label{ex:conv:conv:special}`, Eq. (3.15)).
- `src/apdx-po-prop/special.tex` (Appendix A.4, Eqs. (A.7)–(A.10)).
- `src/conv/interp.tex` (`lines 81–83`).
- `src/num/conv-tc.tex` (`line 23`).
-/

public section

namespace Papers.arxiv_2304_09235

open scoped Matrix ComplexOrder

/-! ### Appendix A.4: Auxiliary functions and Maclaurin series -/

section TrackingSpecialSeries

/-- Auxiliary parameter `s := √(σ̂² + γ̂²)` for exact tracking propagator bounds. -/
noncomputable def trackingSpecialS (σhat γhat : ℝ) : ℝ :=
  Real.sqrt (σhat ^ 2 + γhat ^ 2)

@[simp] theorem trackingSpecialS_apply (σhat γhat : ℝ) :
    trackingSpecialS σhat γhat = Real.sqrt (σhat ^ 2 + γhat ^ 2) := by rfl

/-- Auxiliary hyperbolic cosine `a := cosh s`. -/
noncomputable def trackingSpecialA (s : ℝ) : ℝ := Real.cosh s

@[simp] theorem trackingSpecialA_apply (s : ℝ) :
    trackingSpecialA s = Real.cosh s := by rfl

/-- Auxiliary hyperbolic sinc quotient `b := sinh s / s` (extended by `1` at `s = 0`). -/
noncomputable def trackingSpecialB (s : ℝ) : ℝ :=
  if s = 0 then 1 else Real.sinh s / s

@[simp] theorem trackingSpecialB_zero : trackingSpecialB 0 = 1 := by
  simp [trackingSpecialB]

@[simp] theorem trackingSpecialB_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    trackingSpecialB s = Real.sinh s / s := by
  simp [trackingSpecialB, hs]

theorem trackingSpecialB_of_pos {s : ℝ} (hs : 0 < s) :
    trackingSpecialB s = Real.sinh s / s :=
  trackingSpecialB_of_ne_zero hs.ne'

/-- Maclaurin series `∑' n, s ^ (2 * n) / (2 * n)! = cosh s`. -/
theorem hasSum_cosh_maclaurin (s : ℝ) :
    HasSum (fun n : ℕ ↦ s ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) (Real.cosh s) :=
  Real.hasSum_cosh s

/-- Maclaurin series `∑' n, s ^ (2 * n) / (2 * n + 1)! = sinh s / s` for `s ≠ 0`. -/
theorem hasSum_sinh_div_maclaurin {s : ℝ} (hs : s ≠ 0) :
    HasSum (fun n : ℕ ↦ s ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ)) (Real.sinh s / s) := by
  refine ((Real.hasSum_sinh s).div_const s).congr_fun fun n ↦ ?_
  rw [pow_succ, div_right_comm, mul_div_cancel_right₀ _ hs]

/-- Positivity excess `1 < sinh s / s` for every `s > 0`. -/
theorem one_lt_sinh_div_of_pos {s : ℝ} (hs : 0 < s) : 1 < Real.sinh s / s := by
  rw [one_lt_div hs]
  exact Real.self_lt_sinh_iff.mpr hs

/-- Strict termwise Maclaurin comparison `sinh s / s < cosh s` for all `s > 0`. -/
theorem sinh_div_lt_cosh_of_pos {s : ℝ} (hs : 0 < s) : Real.sinh s / s < Real.cosh s := by
  have hS := hasSum_sinh_div_maclaurin hs.ne'
  have hC := hasSum_cosh_maclaurin s
  rw [← hS.tsum_eq, ← hC.tsum_eq]
  refine Summable.tsum_lt_tsum_of_nonneg (i := 1)
    (fun n ↦ div_nonneg (pow_nonneg hs.le _) (Nat.cast_nonneg _))
    (fun n ↦ div_le_div_of_nonneg_left (pow_nonneg hs.le _)
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ _))) ?_ hC.summable
  norm_num [Nat.factorial]
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  linarith [sq_pos_of_pos hs]

theorem trackingSpecialB_gt_one {s : ℝ} (hs : 0 < s) : 1 < trackingSpecialB s := by
  rw [trackingSpecialB_of_pos hs]
  exact one_lt_sinh_div_of_pos hs

theorem trackingSpecialB_lt_trackingSpecialA {s : ℝ} (hs : 0 < s) :
    trackingSpecialB s < trackingSpecialA s := by
  rw [trackingSpecialB_of_pos hs, trackingSpecialA_apply]
  exact sinh_div_lt_cosh_of_pos hs

theorem trackingExactD_eq_special {ΔT σ γ : ℝ} :
    let σhat := hatSigma ΔT σ
    let γhat := trackingHatGamma ΔT γ
    let s := trackingSpecialS σhat γhat
    trackingExactD ΔT σ γ = trackingSpecialA s + σhat * trackingSpecialB s := by
  intro σhat γhat s
  have hsd : s = Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2) :=
    trackingSpecialS_apply _ _
  by_cases hs : s = 0
  · have hs0 : Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2) = 0 := hsd.symm.trans hs
    have hsq0 : hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp hs0
    have hσ0 : hatSigma ΔT σ = 0 := by
      nlinarith [sq_nonneg (hatSigma ΔT σ), sq_nonneg (trackingHatGamma ΔT γ)]
    rw [trackingExactD_apply, trackingSpecialA_apply, hs0, hs, Real.cosh_zero,
      trackingSpecialB_zero, hσ0, zero_mul, zero_div, add_zero,
      show σhat = 0 from hσ0, zero_mul, add_zero]
  · rw [trackingExactD_apply, trackingSpecialA_apply, trackingSpecialB_of_ne_zero hs, hsd]
    dsimp only [σhat]
    ring

theorem abs_trackingExactC_eq_special {ΔT σ γ : ℝ} (hΔT : 0 ≤ ΔT) (_hγ : 0 ≤ γ) :
    let σhat := hatSigma ΔT σ
    let γhat := trackingHatGamma ΔT γ
    let s := trackingSpecialS σhat γhat
    |trackingExactC ΔT σ γ| = γhat * trackingSpecialB s ∧
      -trackingExactC ΔT σ γ = γhat * trackingSpecialB s := by
  intro σhat γhat s
  have hsd : s = Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2) :=
    trackingSpecialS_apply _ _
  have hγhat_nn : 0 ≤ γhat := by
    dsimp only [γhat]; rw [trackingHatGamma_apply]; exact div_nonneg hΔT (Real.sqrt_nonneg γ)
  have hc_eq : -trackingExactC ΔT σ γ = γhat * trackingSpecialB s := by
    by_cases hs : s = 0
    · have hs0 : Real.sqrt (hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2) = 0 :=
        hsd.symm.trans hs
      have hsq0 : hatSigma ΔT σ ^ 2 + trackingHatGamma ΔT γ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by positivity)).mp hs0
      have hγ0 : trackingHatGamma ΔT γ = 0 := by
        nlinarith [sq_nonneg (hatSigma ΔT σ), sq_nonneg (trackingHatGamma ΔT γ)]
      rw [trackingExactC_apply, hγ0, neg_zero, zero_mul, zero_div, neg_zero,
        show γhat = 0 from hγ0, zero_mul]
    · rw [trackingExactC_apply, trackingSpecialB_of_ne_zero hs, hsd]
      dsimp only [γhat]
      ring
  have hc_nonneg : 0 ≤ -trackingExactC ΔT σ γ := by
    rw [hc_eq]
    refine mul_nonneg hγhat_nn ?_
    by_cases hs : s = 0
    · simp [hs]
    · have hs_pos : 0 < s := lt_of_le_of_ne (by rw [hsd]; exact Real.sqrt_nonneg _) (Ne.symm hs)
      rw [trackingSpecialB_of_pos hs_pos]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hs_pos.le) hs_pos.le
  exact ⟨by rw [← abs_neg, abs_of_nonneg hc_nonneg, hc_eq], hc_eq⟩

end TrackingSpecialSeries

/-! ### Appendix A.4 Key Inequalities and Example 3.7 -/

section TrackingSpecialBounds

/-- Strict inequality `cosh x * (1 - x ^ 2) < 1` for every `x ≠ 0`. -/
theorem cosh_mul_one_sub_sq_lt_one {x : ℝ} (hx : x ≠ 0) :
    Real.cosh x * (1 - x ^ 2) < 1 := by
  rw [← Real.cosh_abs, ← sq_abs]
  set y : ℝ := |x|
  have hy : 0 < y := abs_pos.mpr hx
  by_cases hy1 : 1 ≤ y
  · have hnonpos : Real.cosh y * (1 - y ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.cosh_pos y).le (by nlinarith)
    linarith
  · have hy_lt : y < 1 := not_le.mp hy1
    have hfactor : 0 < 1 - y ^ 2 := by nlinarith
    have hsum_y : HasSum (fun n : ℕ ↦ y ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))
        (Real.cosh y) := hasSum_cosh_maclaurin y
    have hsum01 : (∑ i ∈ Finset.range 2, y ^ (2 * i) / (Nat.factorial (2 * i) : ℝ)) =
        1 + y ^ 2 / 2 := by simp [Finset.sum_range_succ, Nat.factorial]
    have hsplit : Real.cosh y = 1 + y ^ 2 / 2 +
        ∑' k : ℕ, y ^ (2 * (k + 2)) / (Nat.factorial (2 * (k + 2)) : ℝ) := by
      rw [← hsum_y.tsum_eq, ← hsum01, ← hsum_y.summable.sum_add_tsum_nat_add 2]
    have htail_sum : Summable (fun k : ℕ ↦ y ^ (2 * (k + 2)) /
        (Nat.factorial (2 * (k + 2)) : ℝ)) :=
      (hasSum_cosh_maclaurin y).summable.comp_injective (fun a b h ↦ by omega)
    have htail_le :
        (∑' k : ℕ, y ^ (2 * (k + 2)) / (Nat.factorial (2 * (k + 2)) : ℝ)) ≤
          ∑' k : ℕ, (y ^ 4 / 24) * (y ^ 2 / 12) ^ k := by
      refine htail_sum.tsum_le_tsum (fun k ↦ ?_)
        ((hasSum_geometric_of_lt_one (by positivity) (by nlinarith)).summable.mul_left _)
      have hfac : (24 : ℝ) * 12 ^ k ≤ (Nat.factorial (2 * (k + 2)) : ℝ) := by
        exact_mod_cast (by
          induction k with
          | zero => norm_num [Nat.factorial]
          | succ m ih =>
            rw [show 2 * (m + 1 + 2) = 2 * (m + 2) + 2 by ring,
              Nat.factorial_succ, Nat.factorial_succ]
            calc 24 * 12 ^ (m + 1) = 12 * (24 * 12 ^ m) := by ring
              _ ≤ ((2 * (m + 2) + 2) * (2 * (m + 2) + 1)) * (2 * (m + 2)).factorial :=
                  Nat.mul_le_mul (by nlinarith) ih
              _ = _ := by ring)
      have hpow : y ^ (2 * (k + 2)) = y ^ 4 * (y ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [hpow, show (y ^ 4 / 24) * (y ^ 2 / 12) ^ k = (y ^ 4 * (y ^ 2) ^ k) / (24 * 12 ^ k)
        by rw [div_pow]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    have hgeom :
        (∑' k : ℕ, (y ^ 4 / 24) * (y ^ 2 / 12) ^ k) = (y ^ 4 / 24) * (1 - y ^ 2 / 12)⁻¹ := by
      rw [tsum_mul_left, (hasSum_geometric_of_lt_one (by positivity) (by nlinarith)).tsum_eq]
    have htail_bound :
        (∑' k : ℕ, y ^ (2 * (k + 2)) / (Nat.factorial (2 * (k + 2)) : ℝ)) ≤ y ^ 4 / 22 := by
      refine htail_le.trans (hgeom ▸ ?_)
      have hden : (11 / 12 : ℝ) < 1 - y ^ 2 / 12 := by nlinarith
      rw [inv_eq_one_div, ← mul_div_assoc, mul_one, div_div,
        div_le_div_iff₀ (by linarith) (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hcosh_le : Real.cosh y ≤ 1 + y ^ 2 / 2 + y ^ 4 / 22 := by linarith
    have hrem : (1 + y ^ 2 / 2 + y ^ 4 / 22) * (1 - y ^ 2) =
        1 - (y ^ 2 / 2 + 5 * y ^ 4 / 11 + y ^ 6 / 22) := by ring
    have hpos_rem : 0 < y ^ 2 / 2 + 5 * y ^ 4 / 11 + y ^ 6 / 22 := by positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcosh_le hfactor.le) (by linarith)

theorem cosh_mul_one_sub_sq_le_one (x : ℝ) : Real.cosh x * (1 - x ^ 2) ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (cosh_mul_one_sub_sq_lt_one hx).le

/-- Exact derivative of the gap `u ↦ 1 + u * sinh √(σ̂² + u) / √(σ̂² + u) -
cosh √(σ̂² + u) * (1 - σ̂²)` with respect to `u ≥ 0` when `σ̂ > 0`. -/
theorem hasDerivAt_trackingSpecialGap {σhat : ℝ} (hσ : 0 < σhat) {u : ℝ} (hu : 0 ≤ u) :
    let s := Real.sqrt (σhat ^ 2 + u)
    HasDerivAt
      (fun t : ℝ ↦ 1 + t * (Real.sinh (Real.sqrt (σhat ^ 2 + t)) / Real.sqrt (σhat ^ 2 + t)) -
        Real.cosh (Real.sqrt (σhat ^ 2 + t)) * (1 - σhat ^ 2))
      (((σhat ^ 2 + σhat ^ 2 * u + σhat ^ 4) / (2 * (σhat ^ 2 + u))) * (Real.sinh s / s) +
        (u / (2 * (σhat ^ 2 + u))) * Real.cosh s)
      u := by
  intro s
  have hsu_pos : 0 < σhat ^ 2 + u := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsu_pos
  have hssq : s ^ 2 = σhat ^ 2 + u := Real.sq_sqrt hsu_pos.le
  have hs_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (σhat ^ 2 + t)) (1 / (2 * s)) u := by
    simpa [s] using (((hasDerivAt_const u (σhat ^ 2)).add (hasDerivAt_id u)).sqrt hsu_pos.ne')
  have hcosh_deriv : HasDerivAt (fun t : ℝ ↦ Real.cosh (Real.sqrt (σhat ^ 2 + t)))
      ((Real.sinh s / s) / 2) u :=
    hs_deriv.cosh.congr_deriv (by ring)
  have hb_deriv : HasDerivAt
      (fun t : ℝ ↦ Real.sinh (Real.sqrt (σhat ^ 2 + t)) / Real.sqrt (σhat ^ 2 + t))
      ((Real.cosh s - Real.sinh s / s) / (2 * (σhat ^ 2 + u))) u := by
    refine (hs_deriv.sinh.div hs_deriv hs_pos.ne').congr_deriv ?_
    change (Real.cosh s * (1 / (2 * s)) * s - Real.sinh s * (1 / (2 * s))) / s ^ 2 =
      (Real.cosh s - Real.sinh s / s) / (2 * (σhat ^ 2 + u))
    field_simp [hs_pos.ne', hsu_pos.ne']
    rw [hssq]
    ring
  have hgap := ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).mul hb_deriv)).sub
    (hcosh_deriv.mul_const (1 - σhat ^ 2))
  refine hgap.congr_deriv ?_
  dsimp only [id_eq]
  change 0 + (1 * (Real.sinh s / s) +
      u * ((Real.cosh s - Real.sinh s / s) / (2 * (σhat ^ 2 + u)))) -
      (Real.sinh s / s) / 2 * (1 - σhat ^ 2) =
    (σhat ^ 2 + σhat ^ 2 * u + σhat ^ 4) / (2 * (σhat ^ 2 + u)) * (Real.sinh s / s) +
      u / (2 * (σhat ^ 2 + u)) * Real.cosh s
  field_simp [hsu_pos.ne']
  ring

/-- Hyperbolic comparison `cosh s * (1 - σ̂²) < 1 + γ̂² * (sinh s / s)` for `σ̂ > 0`. -/
theorem trackingSpecial_ineq1_raw {σhat : ℝ} (hσ : 0 < σhat) (γhat : ℝ) :
    let s := trackingSpecialS σhat γhat
    Real.cosh s * (1 - σhat ^ 2) < 1 + γhat ^ 2 * trackingSpecialB s := by
  intro s
  let f : ℝ → ℝ := fun t ↦
    1 + t * (Real.sinh (Real.sqrt (σhat ^ 2 + t)) / Real.sqrt (σhat ^ 2 + t)) -
      Real.cosh (Real.sqrt (σhat ^ 2 + t)) * (1 - σhat ^ 2)
  have hf_at0 : 0 < f 0 := by
    dsimp [f]
    rw [add_zero, Real.sqrt_sq hσ.le, zero_mul, add_zero, sub_pos]
    exact cosh_mul_one_sub_sq_lt_one hσ.ne'
  have hsd : s = Real.sqrt (σhat ^ 2 + γhat ^ 2) := trackingSpecialS_apply _ _
  have hs_pos : 0 < s := by rw [hsd]; exact Real.sqrt_pos.mpr (by positivity)
  rw [trackingSpecialB_of_pos hs_pos, hsd]
  suffices h : 0 < f (γhat ^ 2) by dsimp only [f] at h; linarith
  rcases eq_or_lt_of_le (sq_nonneg γhat) with h0 | hu_pos
  · rwa [← h0]
  · have hcont : ContinuousOn f (Set.Icc 0 (γhat ^ 2)) := by
      have hsq : ContinuousOn (fun t : ℝ ↦ Real.sqrt (σhat ^ 2 + t)) (Set.Icc 0 (γhat ^ 2)) :=
        (continuous_const.add continuous_id).sqrt.continuousOn
      have hdiv : ContinuousOn
          (fun t : ℝ ↦ Real.sinh (Real.sqrt (σhat ^ 2 + t)) / Real.sqrt (σhat ^ 2 + t))
          (Set.Icc 0 (γhat ^ 2)) :=
        (Real.continuous_sinh.comp_continuousOn hsq).div hsq fun t ht ↦
          (Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hσ, ht.1])).ne'
      exact ((continuousOn_const.add (continuousOn_id.mul hdiv)).sub
        ((Real.continuous_cosh.comp_continuousOn hsq).mul continuousOn_const))
    have hmono : StrictMonoOn f (Set.Icc 0 (γhat ^ 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (γhat ^ 2)) hcont fun u hu ↦ ?_
      rw [interior_Icc] at hu
      rw [(hasDerivAt_trackingSpecialGap hσ hu.1.le).deriv]
      set r := Real.sqrt (σhat ^ 2 + u)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hσ, hu.1])
      have hden_pos : 0 < 2 * (σhat ^ 2 + u) := by linarith [sq_pos_of_pos hσ, hu.1]
      have hnum_pos : 0 < σhat ^ 2 + σhat ^ 2 * u + σhat ^ 4 := by
        nlinarith [sq_pos_of_pos hσ, hu.1]
      have hterm1 : 0 < ((σhat ^ 2 + σhat ^ 2 * u + σhat ^ 4) / (2 * (σhat ^ 2 + u))) *
          (Real.sinh r / r) :=
        mul_pos (div_pos hnum_pos hden_pos) (div_pos (Real.sinh_pos_iff.mpr hr_pos) hr_pos)
      have hterm2 : 0 ≤ (u / (2 * (σhat ^ 2 + u))) * Real.cosh r :=
        mul_nonneg (div_nonneg hu.1.le hden_pos.le) (Real.cosh_pos r).le
      linarith
    exact hf_at0.trans (hmono (Set.left_mem_Icc.mpr (sq_nonneg γhat))
      (Set.right_mem_Icc.mpr (sq_nonneg γhat)) hu_pos)

private lemma trackingSpecial_pos {ΔT σ γ : ℝ} (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    0 < hatSigma ΔT σ ∧ 0 < trackingHatGamma ΔT γ ∧
      0 < trackingSpecialS (hatSigma ΔT σ) (trackingHatGamma ΔT γ) := by
  have hσhat : 0 < hatSigma ΔT σ := by rw [hatSigma_apply]; exact mul_pos hΔT hσ
  have hγhat : 0 < trackingHatGamma ΔT γ := by
    rw [trackingHatGamma_apply]; exact div_pos hΔT (Real.sqrt_pos.mpr hγ)
  have hs_pos : 0 < trackingSpecialS (hatSigma ΔT σ) (trackingHatGamma ΔT γ) := by
    rw [trackingSpecialS_apply]; exact Real.sqrt_pos.mpr (by positivity)
  exact ⟨hσhat, hγhat, hs_pos⟩

/-- First exact-tracking auxiliary inequality `d * (1 - σ̂) < 1 + γ̂ * |c|`. -/
theorem trackingSpecial_ineq1 {ΔT σ γ : ℝ} (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    trackingExactD ΔT σ γ * (1 - hatSigma ΔT σ) <
      1 + trackingHatGamma ΔT γ * |trackingExactC ΔT σ γ| := by
  rcases trackingSpecial_pos hΔT hσ hγ with ⟨hσhat, _, hs_pos⟩
  set σhat := hatSigma ΔT σ; set γhat := trackingHatGamma ΔT γ; set s := trackingSpecialS σhat γhat
  rw [trackingExactD_eq_special (ΔT := ΔT) (σ := σ) (γ := γ),
    (abs_trackingExactC_eq_special hΔT.le hγ.le (σ := σ)).1]
  change (trackingSpecialA s + σhat * trackingSpecialB s) * (1 - σhat) <
    1 + γhat * (γhat * trackingSpecialB s)
  rw [show 1 + γhat * (γhat * trackingSpecialB s) = 1 + γhat ^ 2 * trackingSpecialB s by ring]
  by_cases hle : σhat ≤ 1
  · have hba := trackingSpecialB_lt_trackingSpecialA hs_pos
    have hmul : (trackingSpecialA s + σhat * trackingSpecialB s) * (1 - σhat) ≤
        trackingSpecialA s * (1 - σhat ^ 2) := by
      have h1 : (trackingSpecialA s + σhat * trackingSpecialB s) * (1 - σhat) ≤
          (trackingSpecialA s + σhat * trackingSpecialA s) * (1 - σhat) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      linarith [show (trackingSpecialA s + σhat * trackingSpecialA s) * (1 - σhat) =
        trackingSpecialA s * (1 - σhat ^ 2) by ring]
    have hraw : trackingSpecialA s * (1 - σhat ^ 2) < 1 + γhat ^ 2 * trackingSpecialB s := by
      rw [trackingSpecialA_apply]; exact trackingSpecial_ineq1_raw hσhat γhat
    exact hmul.trans_lt hraw
  · have hb := trackingSpecialB_gt_one hs_pos
    have ha : 1 < trackingSpecialA s := by
      rw [trackingSpecialA_apply]; exact Real.one_lt_cosh.mpr hs_pos.ne'
    have hneg : (trackingSpecialA s + σhat * trackingSpecialB s) * (1 - σhat) < 0 :=
      mul_neg_of_pos_of_neg (by nlinarith) (by linarith)
    have hrhs_pos : 0 < 1 + γhat ^ 2 * trackingSpecialB s := by nlinarith [sq_nonneg γhat]
    linarith

/-- Second exact-tracking auxiliary inequality `(1 + σ̂) * (1 + |c|²) < d * (1 + γ̂ * |c|)`. -/
theorem trackingSpecial_ineq2 {ΔT σ γ : ℝ} (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    (1 + hatSigma ΔT σ) * (1 + |trackingExactC ΔT σ γ| ^ 2) <
      trackingExactD ΔT σ γ * (1 + trackingHatGamma ΔT γ * |trackingExactC ΔT σ γ|) := by
  rcases trackingSpecial_pos hΔT hσ hγ with ⟨hσhat, hγhat, hs_pos⟩
  set σhat := hatSigma ΔT σ; set γhat := trackingHatGamma ΔT γ; set s := trackingSpecialS σhat γhat
  have hb_gt := trackingSpecialB_gt_one hs_pos
  have hba := trackingSpecialB_lt_trackingSpecialA hs_pos
  rw [trackingExactD_eq_special (ΔT := ΔT) (σ := σ) (γ := γ),
    (abs_trackingExactC_eq_special hΔT.le hγ.le (σ := σ)).1]
  change (1 + σhat) * (1 + (γhat * trackingSpecialB s) ^ 2) <
    (trackingSpecialA s + σhat * trackingSpecialB s) * (1 + γhat * (γhat * trackingSpecialB s))
  have hfac_pos : 0 < 1 + γhat * (γhat * trackingSpecialB s) := by
    have h1 : 0 ≤ γhat * (γhat * trackingSpecialB s) :=
      mul_nonneg hγhat.le (mul_nonneg hγhat.le (by linarith))
    linarith
  have hmid : (1 + σhat) * (1 + (γhat * trackingSpecialB s) ^ 2) <
      (1 + σhat) * trackingSpecialB s * (1 + γhat * (γhat * trackingSpecialB s)) := by
    have hdiff : 0 < (1 + σhat) * (trackingSpecialB s - 1) := by nlinarith
    have hring : (1 + σhat) * trackingSpecialB s * (1 + γhat * (γhat * trackingSpecialB s)) -
        (1 + σhat) * (1 + (γhat * trackingSpecialB s) ^ 2) =
        (1 + σhat) * (trackingSpecialB s - 1) := by ring
    linarith
  exact hmid.trans (mul_lt_mul_of_pos_right (by linarith) hfac_pos)

/-- Exact tracking modal damping is strictly smaller than one-step implicit Euler damping:
`trackingExactPhi ΔT σ γ < trackingIEPhi 1 ΔT σ γ` for all `ΔT, σ, γ > 0`. -/
theorem trackingExactPhi_lt_trackingIEPhi_one {ΔT σ γ : ℝ}
    (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    trackingExactPhi ΔT σ γ < trackingIEPhi 1 ΔT σ γ := by
  rcases trackingSpecial_pos hΔT hσ hγ with ⟨hσhat, _, hs_pos⟩
  set σhat := hatSigma ΔT σ; set γhat := trackingHatGamma ΔT γ; set s := trackingSpecialS σhat γhat
  have ha_gt : 1 < trackingSpecialA s := by
    rw [trackingSpecialA_apply]; exact Real.one_lt_cosh.mpr hs_pos.ne'
  have hb_gt := trackingSpecialB_gt_one hs_pos
  have hd_gt : 1 + σhat < trackingExactD ΔT σ γ := by
    rw [trackingExactD_eq_special]
    change 1 + σhat < trackingSpecialA s + σhat * trackingSpecialB s
    nlinarith
  rw [trackingExactPhi_apply, trackingIEPhi_one]
  exact inv_strictAnti₀ (by positivity) hd_gt

/-- Modal tracking bound for exact fine and one-step implicit-Euler coarse propagators is strictly
less than `1` for all `ΔT, σ, γ > 0`. -/
theorem trackingModalBound_exact_ie1_lt_one {ΔT σ γ : ℝ}
    (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    trackingModalBound (trackingExactPhi ΔT σ γ) (trackingExactPsi ΔT σ γ)
      (trackingIEPhi 1 ΔT σ γ) (trackingIEPsi 1 ΔT σ γ) < 1 := by
  rcases trackingSpecial_pos hΔT hσ hγ with ⟨hσhat, hγhat, _⟩
  set φex := trackingExactPhi ΔT σ γ; set ψex := trackingExactPsi ΔT σ γ
  set φie := trackingIEPhi 1 ΔT σ γ; set ψie := trackingIEPsi 1 ΔT σ γ
  set σhat := hatSigma ΔT σ; set γhat := trackingHatGamma ΔT γ
  set d := trackingExactD ΔT σ γ; set c := trackingExactC ΔT σ γ
  have hd_gt : 1 < d := one_lt_trackingExactD hΔT hσ γ
  have hc_eq := abs_trackingExactC_eq_special hΔT.le hγ.le (σ := σ)
  have hc_abs : -c = |c| := hc_eq.2.trans hc_eq.1.symm
  have h1σ_pos : 0 < 1 + σhat := by linarith
  have hden_pos : 0 < (1 - φie) ^ 2 + ψie ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by
      rw [show φie = (1 + σhat)⁻¹ from trackingIEPhi_one ΔT σ γ]
      exact sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ (by linarith))))) (sq_nonneg _)
  have hineq1 := trackingSpecial_ineq1 hΔT hσ hγ
  have hineq2 := trackingSpecial_ineq2 hΔT hσ hγ
  have hcomb : 0 < 2 * d * (1 + γhat * |c|) - d ^ 2 * (1 - σhat) -
      (1 + σhat) * (1 + |c| ^ 2) := by
    have h1 : d ^ 2 * (1 - σhat) < d * (1 + γhat * |c|) := by
      rw [show d ^ 2 * (1 - σhat) = d * (d * (1 - σhat)) by ring]
      exact mul_lt_mul_of_pos_left hineq1 (by linarith)
    linarith
  have hφie_eq : φie = 1 / (1 + σhat) := by
    rw [show φie = (1 + σhat)⁻¹ from trackingIEPhi_one ΔT σ γ, one_div]
  have hψie_eq : ψie = γhat / (1 + σhat) := by
    rw [show ψie = γhat * (1 + σhat)⁻¹ from trackingIEPsi_one ΔT σ γ, div_eq_mul_inv]
  have hφex_eq : φex = 1 / d := by
    rw [show φex = d⁻¹ from trackingExactPhi_apply ΔT σ γ, one_div]
  have hψex_eq : ψex = |c| / d := by
    have h1 : ψex = -d⁻¹ * c := trackingExactPsi_apply ΔT σ γ
    rw [h1, neg_mul, ← mul_neg, hc_abs, div_eq_mul_inv, mul_comm]
  have halg : ((1 - φie) ^ 2 + ψie ^ 2) - ((φie - φex) ^ 2 + (ψie - ψex) ^ 2) =
      (2 * d * (1 + γhat * |c|) - d ^ 2 * (1 - σhat) - (1 + σhat) * (1 + |c| ^ 2)) /
        (d ^ 2 * (1 + σhat)) := by
    rw [hφie_eq, hψie_eq, hφex_eq, hψex_eq]
    field_simp [(by linarith : d ≠ 0), h1σ_pos.ne']
    ring
  have hdiff_pos : 0 < ((1 - φie) ^ 2 + ψie ^ 2) - ((φie - φex) ^ 2 + (ψie - ψex) ^ 2) := by
    rw [halg]; exact div_pos hcomb (mul_pos (sq_pos_of_pos (by linarith)) h1σ_pos)
  rw [trackingModalBound_def, Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hden_pos]
  linarith

private lemma mk_admissibleModalPair {φ ψ φtilde ψtilde : ℝ}
    (h1 : IsAdmissibleModalPropagator φ ψ) (h2 : IsAdmissibleModalPropagator φtilde ψtilde) :
    IsAdmissibleModalPair φ ψ φtilde ψtilde :=
  (isAdmissibleModalPair_iff ..).mpr
    ⟨(isAdmissibleModalPropagator_iff _ _).mp h1, (isAdmissibleModalPropagator_iff _ _).mp h2⟩

/-- For any positive-definite diffusive matrix `hK : K.PosDef` and any `0 < ΔT`, `0 < γ`, exact
fine tracking propagators and one-step implicit-Euler coarse tracking propagators satisfy the
simultaneous eigenbasis and admissibility assumptions, and `ρ < ρ* < 1`. -/
theorem example3_7_tracking_exact_ie1_convergence (Lhat : ℕ) [NeZero Lhat] {M : ℕ} [NeZero M]
    {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.PosDef) {ΔT γ : ℝ} (hΔT : 0 < ΔT) (hγ : 0 < γ) :
    let σ := hK.isHermitian.eigenvalues
    let φ := fun m ↦ trackingExactPhi ΔT (σ m) γ
    let ψ := fun m ↦ trackingExactPsi ΔT (σ m) γ
    let φtilde := fun m ↦ trackingIEPhi 1 ΔT (σ m) γ
    let ψtilde := fun m ↦ trackingIEPsi 1 ΔT (σ m) γ
    let Φ := spectralMapMatrix hK (fun s ↦ trackingExactPhi ΔT s γ)
    let Ψ := spectralMapMatrix hK (fun s ↦ trackingExactPsi ΔT s γ)
    let Φtilde := spectralMapMatrix hK (fun s ↦ trackingIEPhi 1 ΔT s γ)
    let Ψtilde := spectralMapMatrix hK (fun s ↦ trackingIEPsi 1 ΔT s γ)
    let S := paraOptIterMatrix (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde)
      (trackingSystemMatrix Lhat Φ Φ Ψ Ψ)
    IsSimultaneousEigenbasis (eigenbasisMatrix hK) K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde ∧
      (∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m)) ∧
      realSpectralRadius S < trackingRhoStar φ ψ φtilde ψtilde ∧
      trackingRhoStar φ ψ φtilde ψtilde < 1 := by
  intro σ φ ψ φtilde ψtilde Φ Ψ Φtilde Ψtilde S
  have hsim : IsSimultaneousEigenbasis (eigenbasisMatrix hK) K Φ Ψ Φtilde Ψtilde
      σ φ ψ φtilde ψtilde :=
    isSimultaneousEigenbasis_spectralMapMatrix hK _ _ _ _
  have hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m) := fun m ↦
    mk_admissibleModalPair (isAdmissibleModalPropagator_trackingExact hΔT (hK.eigenvalues_pos m) hγ)
      (isAdmissibleModalPropagator_trackingIE le_rfl hΔT (hK.eigenvalues_pos m) hγ)
  have hne : ∃ m : Fin M, (φtilde m, ψtilde m) ≠ (φ m, ψ m) := by
    refine ⟨0, fun heq ↦ ?_⟩
    exact (trackingExactPhi_lt_trackingIEPhi_one hΔT (hK.eigenvalues_pos 0) hγ).ne
      (Prod.mk.inj heq).1.symm
  refine ⟨hsim, hadm,
    realSpectralRadius_trackingIterMatrix_lt_trackingRhoStar Lhat hsim hadm hne, ?_⟩
  rw [trackingRhoStar_lt_iff]
  exact fun m ↦ trackingModalBound_exact_ie1_lt_one hΔT (hK.eigenvalues_pos m) hγ

end TrackingSpecialBounds

/-! ### Section 3.3 & Section 7.2: Terminal-cost FOTD vs. FDTO implicit Euler -/

section TerminalComparison

private lemma exp_sub_linear_bound {x : ℝ} (hx : 0 < x) :
    1 - x < (1 + x) * Real.exp (-x) := by
  by_cases hx1 : 1 ≤ x
  · have h1 : 1 - x ≤ 0 := by linarith
    have h2 : 0 < (1 + x) * Real.exp (-x) := mul_pos (by linarith) (Real.exp_pos _)
    linarith
  · have hx_lt : x < 1 := not_le.mp hx1
    let g : ℝ → ℝ := fun t ↦ (1 + t) - (1 - t) * Real.exp t
    have hg_cont : ContinuousOn g (Set.Icc 0 x) := by fun_prop
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 + t * Real.exp t) t := fun t ↦ by
      have hd := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).sub
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul (Real.hasDerivAt_exp t))
      refine hd.congr_deriv ?_
      dsimp only [Pi.sub_apply, id_eq]
      ring
    have hg_mono : StrictMonoOn g (Set.Icc 0 x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hg_cont fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hg_deriv t).deriv]
      linarith [mul_pos ht.1 (Real.exp_pos t)]
    have hg0 : g 0 = 0 := by simp [g]
    have hpos : 0 < g x := hg0 ▸ hg_mono (Set.left_mem_Icc.mpr hx.le)
      (Set.right_mem_Icc.mpr hx.le) hx
    dsimp [g] at hpos
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos x)]
    linarith

private lemma terminal_fotd_ie1_psi_eq {ΔT σ γ : ℝ} (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    terminalFOTDIEPsi 1 ΔT σ γ =
      hatSigma ΔT σ / (γ * σ * (1 + hatSigma ΔT σ)) := by
  have hζ_pos : 0 < 1 + σ * ΔT := by positivity
  have h2_pos : 0 < 2 + σ * ΔT := by positivity
  rw [terminalFOTDIEPsi_apply, terminalFOTDIEPhi_apply, hatSigmaStep_apply, hatSigma_apply,
    pow_one]
  field_simp [hζ_pos.ne', h2_pos.ne', hγ.ne', hσ.ne']
  ring

private lemma terminal_exact_psi_eq {ΔT σ γ : ℝ} (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    terminalExactPsi ΔT σ γ =
      (1 - Real.exp (-2 * hatSigma ΔT σ)) / (2 * γ * σ) := by
  have hΔT_ne := hΔT.ne'
  have hσ_ne := hσ.ne'
  have hγ_ne := hγ.ne'
  have hexp_ne : Real.exp (hatSigma ΔT σ) ≠ 0 := (Real.exp_pos _).ne'
  rw [terminalExactPsi_apply, terminalExactD_apply, terminalExactB_apply, Real.sinh_eq,
    Real.exp_neg, hatSigma_apply, terminalHatGamma_apply, inv_eq_one_div,
    show -2 * (ΔT * σ) = -(2 * (ΔT * σ)) by ring, Real.exp_neg,
    show 2 * (ΔT * σ) = (ΔT * σ) + (ΔT * σ) by ring, Real.exp_add]
  field_simp [hΔT_ne, hσ_ne, hγ_ne, hexp_ne]

/-- For one-step FOTD implicit Euler with an exact fine propagator, the terminal-cost modal
convergence bound is strictly less than `1` for all `ΔT, σ, γ > 0`. -/
theorem terminalModalBound_exact_fotd_ie1_lt_one {ΔT σ γ : ℝ}
    (hΔT : 0 < ΔT) (hσ : 0 < σ) (hγ : 0 < γ) :
    terminalModalBound (terminalExactPhi ΔT σ) (terminalExactPsi ΔT σ γ)
      (terminalFOTDIEPhi 1 ΔT σ) (terminalFOTDIEPsi 1 ΔT σ γ) < 1 := by
  have hσhat : 0 < hatSigma ΔT σ := by rw [hatSigma_apply]; exact mul_pos hΔT hσ
  set φex := terminalExactPhi ΔT σ
  set ψex := terminalExactPsi ΔT σ γ
  set φtilde := terminalFOTDIEPhi 1 ΔT σ
  set ψtilde := terminalFOTDIEPsi 1 ΔT σ γ
  set σhat := hatSigma ΔT σ
  rcases (isAdmissibleModalPropagator_iff _ _).mp
      (isAdmissibleModalPropagator_terminalExact hΔT hσ hγ) with ⟨hφex_pos, _, hψex_pos⟩
  rcases (isAdmissibleModalPropagator_iff _ _).mp
      (isAdmissibleModalPropagator_terminalFOTDIE (J := 1) le_rfl hΔT hσ hγ) with
      ⟨hφtilde_pos, hφtilde_lt, hψtilde_pos⟩
  have hφex_eq : φex = Real.exp (-σhat) := terminalExactPhi_eq_exp_neg ΔT σ
  have hφtilde_eq : φtilde = (1 + σhat)⁻¹ := by
    dsimp [φtilde, σhat]; rw [terminalFOTDIEPhi_apply, hatSigma_apply, pow_one, mul_comm]
  have hφ_lt : φex < φtilde := by
    rw [hφex_eq, hφtilde_eq, Real.exp_neg]
    exact inv_strictAnti₀ (by linarith) (by linarith [Real.add_one_lt_exp hσhat.ne'])
  have hbranch1 : |φex - φtilde| / (1 - φtilde) < 1 := by
    rw [abs_of_neg (sub_neg.mpr hφ_lt), div_lt_one (by linarith), hφex_eq, hφtilde_eq]
    have hexp := exp_sub_linear_bound hσhat
    have hmul : (1 - σhat) * (1 + σhat)⁻¹ < Real.exp (-σhat) := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]; linarith
    have h2 : 2 * (1 + σhat)⁻¹ - 1 = (1 - σhat) * (1 + σhat)⁻¹ := by
      field_simp [(by linarith : 1 + σhat ≠ 0)]; ring
    linarith
  have hψ_lt_two : ψex < 2 * ψtilde := by
    rw [show ψex = (1 - Real.exp (-2 * σhat)) / (2 * γ * σ) from
        terminal_exact_psi_eq hΔT hσ hγ,
      show ψtilde = σhat / (γ * σ * (1 + σhat)) from
        terminal_fotd_ie1_psi_eq hΔT hσ hγ, div_lt_iff₀ (by positivity)]
    have hmain : (1 - Real.exp (-2 * σhat)) * (1 + σhat) < 4 * σhat := by
      by_cases h1 : σhat ≤ 1
      · have hexp_lb : 1 - 2 * σhat < Real.exp (-2 * σhat) := by
          linarith [Real.add_one_lt_exp (show -2 * σhat ≠ 0 by linarith)]
        nlinarith
      · have hexp_pos : 0 < Real.exp (-2 * σhat) := Real.exp_pos _
        nlinarith
    have hdiv_eq : 2 * (σhat / (γ * σ * (1 + σhat))) * (2 * γ * σ) =
        (4 * σhat) / (1 + σhat) := by
      field_simp [hγ.ne', hσ.ne', (by linarith : 1 + σhat ≠ 0)]; ring
    rw [hdiv_eq, lt_div_iff₀ (by linarith)]
    exact hmain
  have hbranch2 : terminalLargestRootMag φex ψex φtilde ψtilde < 1 := by
    rcases exists_root_eq_terminalLargestRootMag hφtilde_pos.le hφtilde_lt hψtilde_pos with
      ⟨xStar, hxStar_root, hxStar_abs, _⟩
    rw [← hxStar_abs]
    have hx2_lt : |ψtilde - ψex| / ψtilde < 1 := by
      rw [div_lt_one hψtilde_pos, abs_lt]; constructor <;> linarith
    by_cases hψeq : ψex = ψtilde
    · rcases existsUnique_terminalInfF_eq_zero φex ψex φtilde ψtilde hφtilde_pos.le hφtilde_lt
        hψtilde_pos with ⟨_, _, hu_uniq⟩
      have h0 : terminalInfF φex ψex φtilde ψtilde 0 = 0 := by simp [terminalInfF_def, hψeq]
      rw [(hu_uniq xStar hxStar_root).trans (hu_uniq 0 h0).symm, abs_zero]; exact zero_lt_one
    · let x₁ := (ψtilde - ψex) / (ψtilde + 1)
      have hx₁_ne : x₁ ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hψeq)) (by linarith)
      have hroot₁ : terminalFiniteF 1 φex ψex φtilde ψtilde x₁ = 0 := by
        rw [terminalFiniteF_def, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero,
          div_one]
        simp [x₁]
      rcases existsUnique_terminalInfF_eq_zero φex ψex φtilde ψtilde hφtilde_pos.le hφtilde_lt
          hψtilde_pos with ⟨_, _, hu_uniq⟩
      rcases (exists_terminalInfF_root_of_terminalFiniteF_eq_zero 1 hφtilde_pos.le hφtilde_lt
          hψtilde_pos hx₁_ne hroot₁).2.2 with ⟨xR, _, hxR_root, _, _, hxR_le⟩
      have heqR : xStar = xR := (hu_uniq xStar hxStar_root).trans (hu_uniq xR hxR_root).symm
      rw [heqR]; rw [abs_div, abs_of_pos hψtilde_pos] at hxR_le
      exact hxR_le.trans_lt hx2_lt
  rw [terminalModalBound_def]; exact max_lt hbranch1 hbranch2

/-- For terminal-cost ParaOpt with an exact fine propagator and a one-step FOTD implicit-Euler
coarse propagator, `ρ ≤ ρ* < 1` holds unconditionally for all `ΔT, γ > 0` and `hK : K.PosDef`. -/
theorem terminal_exact_fotd_ie1_convergence (Lhat : ℕ) [NeZero Lhat] {M : ℕ} [NeZero M]
    {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.PosDef) {ΔT γ : ℝ} (hΔT : 0 < ΔT) (hγ : 0 < γ) :
    let σ := hK.isHermitian.eigenvalues
    let φ := fun m ↦ terminalExactPhi ΔT (σ m)
    let ψ := fun m ↦ terminalExactPsi ΔT (σ m) γ
    let φtilde := fun m ↦ terminalFOTDIEPhi 1 ΔT (σ m)
    let ψtilde := fun m ↦ terminalFOTDIEPsi 1 ΔT (σ m) γ
    let Φ := spectralMapMatrix hK (fun s ↦ terminalExactPhi ΔT s)
    let Ψ := spectralMapMatrix hK (fun s ↦ terminalExactPsi ΔT s γ)
    let Φtilde := spectralMapMatrix hK (fun s ↦ terminalFOTDIEPhi 1 ΔT s)
    let Ψtilde := spectralMapMatrix hK (fun s ↦ terminalFOTDIEPsi 1 ΔT s γ)
    let S := paraOptIterMatrix (terminalSystemMatrix Lhat Φtilde Φtilde Ψtilde 0)
      (terminalSystemMatrix Lhat Φ Φ Ψ 0)
    IsSimultaneousEigenbasis (eigenbasisMatrix hK) K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde ∧
      (∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m)) ∧
      realSpectralRadius S ≤ terminalRhoStar φ ψ φtilde ψtilde ∧
      terminalRhoStar φ ψ φtilde ψtilde < 1 ∧
      realSpectralRadius S < 1 := by
  intro σ φ ψ φtilde ψtilde Φ Ψ Φtilde Ψtilde S
  have hsim : IsSimultaneousEigenbasis (eigenbasisMatrix hK) K Φ Ψ Φtilde Ψtilde
      σ φ ψ φtilde ψtilde :=
    isSimultaneousEigenbasis_spectralMapMatrix hK _ _ _ _
  have hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m) := fun m ↦
    mk_admissibleModalPair (isAdmissibleModalPropagator_terminalExact hΔT (hK.eigenvalues_pos m) hγ)
      (isAdmissibleModalPropagator_terminalFOTDIE le_rfl hΔT (hK.eigenvalues_pos m) hγ)
  have hle := realSpectralRadius_terminalIterMatrix_le_terminalRhoStar Lhat hsim hadm
  have hrho_lt : terminalRhoStar φ ψ φtilde ψtilde < 1 := by
    rw [terminalRhoStar_def, Finset.sup'_lt_iff]
    exact fun m _ ↦ terminalModalBound_exact_fotd_ie1_lt_one hΔT (hK.eigenvalues_pos m) hγ
  exact ⟨hsim, hadm, hle, hrho_lt, hle.trans_lt hrho_lt⟩

/-- Concrete divergence contrast for one-step FDTO implicit Euler (`ΔT = 4`, `σ = 1`,
`γ = 1 / 100`, `M = 1`, `L̂ = 1`): admissibility and eigenbasis assumptions hold on `K = !![1]`,
yet `1 < realSpectralRadius S`. -/
theorem terminal_exact_fdto_ie1_divergent_example :
    let ΔT : ℝ := 4
    let γ : ℝ := 1 / 100
    let K : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let hK : K.PosDef := by
      have h1 : K = 1 := by ext i j; fin_cases i; fin_cases j; simp [K]
      rw [h1]
      exact Matrix.PosDef.one
    let Φ := spectralMapMatrix hK (fun s ↦ terminalExactPhi ΔT s)
    let Ψ := spectralMapMatrix hK (fun s ↦ terminalExactPsi ΔT s γ)
    let Φtilde := spectralMapMatrix hK (fun s ↦ terminalFDTOIEPhi 1 ΔT s)
    let Ψtilde := spectralMapMatrix hK (fun s ↦ terminalFDTOIEPsi 1 ΔT s γ)
    let S := paraOptIterMatrix (terminalSystemMatrix 1 Φtilde Φtilde Ψtilde 0)
      (terminalSystemMatrix 1 Φ Φ Ψ 0)
    IsSimultaneousEigenbasis (eigenbasisMatrix hK) K Φ Ψ Φtilde Ψtilde
      hK.isHermitian.eigenvalues
      (fun m ↦ terminalExactPhi ΔT (hK.isHermitian.eigenvalues m))
      (fun m ↦ terminalExactPsi ΔT (hK.isHermitian.eigenvalues m) γ)
      (fun m ↦ terminalFDTOIEPhi 1 ΔT (hK.isHermitian.eigenvalues m))
      (fun m ↦ terminalFDTOIEPsi 1 ΔT (hK.isHermitian.eigenvalues m) γ) ∧
      (∀ m : Fin 1, IsAdmissibleModalPair
        (terminalExactPhi ΔT (hK.isHermitian.eigenvalues m))
        (terminalExactPsi ΔT (hK.isHermitian.eigenvalues m) γ)
        (terminalFDTOIEPhi 1 ΔT (hK.isHermitian.eigenvalues m))
        (terminalFDTOIEPsi 1 ΔT (hK.isHermitian.eigenvalues m) γ)) ∧
      1 < realSpectralRadius S := by
  intro ΔT γ K hK Φ Ψ Φtilde Ψtilde S
  have hsim := isSimultaneousEigenbasis_spectralMapMatrix hK
    (fun s ↦ terminalExactPhi ΔT s) (fun s ↦ terminalExactPsi ΔT s γ)
    (fun s ↦ terminalFDTOIEPhi 1 ΔT s) (fun s ↦ terminalFDTOIEPsi 1 ΔT s γ)
  have hadm : ∀ m : Fin 1, IsAdmissibleModalPair
      (terminalExactPhi ΔT (hK.isHermitian.eigenvalues m))
      (terminalExactPsi ΔT (hK.isHermitian.eigenvalues m) γ)
      (terminalFDTOIEPhi 1 ΔT (hK.isHermitian.eigenvalues m))
      (terminalFDTOIEPsi 1 ΔT (hK.isHermitian.eigenvalues m) γ) := fun m ↦
    mk_admissibleModalPair
      (isAdmissibleModalPropagator_terminalExact (by norm_num) (hK.eigenvalues_pos m) (by norm_num))
      (isAdmissibleModalPropagator_terminalFDTOIE le_rfl (by norm_num) (hK.eigenvalues_pos m)
        (by norm_num))
  have heig0 : hK.isHermitian.eigenvalues 0 = 1 := by
    have heq := eigenbasisMatrix_conj_eq_diagonal hK
    have hK1 : K = 1 := by ext i j; fin_cases i; fin_cases j; simp [K]
    have hcon := congrArg (fun M ↦ (eigenbasisMatrix hK)⁻¹ * M * eigenbasisMatrix hK) hK1
    have heq1 : (eigenbasisMatrix hK)⁻¹ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * eigenbasisMatrix hK =
        Matrix.diagonal hK.isHermitian.eigenvalues := hcon.symm.trans heq
    rw [Matrix.mul_one, inv_eigenbasisMatrix, transpose_mul_eigenbasisMatrix] at heq1
    exact (congrFun (congrFun heq1 0) 0).symm
  let φ := terminalExactPhi ΔT 1; let ψ := terminalExactPsi ΔT 1 γ
  let φtilde := terminalFDTOIEPhi 1 ΔT 1; let ψtilde := terminalFDTOIEPsi 1 ΔT 1 γ
  have hψtilde_val : ψtilde = 16 := by
    norm_num [ψtilde, terminalFDTOIEPsi_apply, terminalFDTOIEPhi_apply, ΔT, γ]
  have hexp8_lt : Real.exp (-8) < 1 / 5 := by
    have h8 : (9 : ℝ) < Real.exp 8 := by
      linarith [Real.add_one_lt_exp (show (8 : ℝ) ≠ 0 by norm_num)]
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 8) (by norm_num)]; linarith
  have hψ_gt : 40 < ψ := by
    have h := terminal_exact_psi_eq (ΔT := ΔT) (σ := 1) (γ := γ)
      (by norm_num) one_pos (by norm_num)
    rw [hatSigma_apply] at h
    have hexp : Real.exp (-2 * (ΔT * 1)) = Real.exp (-8) := by congr 1; norm_num [ΔT]
    rw [hexp] at h
    have hval : ψ = (1 - Real.exp (-8)) / (2 * γ * 1) := h
    rw [hval]; norm_num [γ]; linarith
  let μ : ℝ := (ψtilde - ψ) / (1 + ψtilde)
  have hmod_eig : (μ : ℂ) ∈
      spectrum ℂ ((terminalModalIterMatrix 1 φtilde ψtilde φ ψ).map Complex.ofReal) := by
    let z : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
    have hz : z ≠ 0 := fun h0 ↦ by have := congrFun h0 (Sum.inl 0); simp [z] at this
    set Atilde := terminalModalMatrix 1 φtilde ψtilde
    set A := terminalModalMatrix 1 φ ψ
    have hdet : IsUnit Atilde.det := (Matrix.isUnit_iff_isUnit_det Atilde).mp
      (isUnit_terminalModalMatrix 1 φtilde (by linarith [hψtilde_val]))
    have hlast1 : lastTimeIdx 1 = (0 : Fin 1) := Fin.ext (by simp)
    have hpos : (1 + ψtilde : ℝ) ≠ 0 := by linarith [hψtilde_val]
    have hAz : A *ᵥ z = ((1 + ψ) / (1 + ψtilde)) • (Atilde *ᵥ z) := by
      dsimp [A, Atilde, z]
      rw [terminalModalMatrix_def, terminalModalMatrix_def, Matrix.fromBlocks_mulVec,
        Matrix.fromBlocks_mulVec]
      ext (i | i) <;> fin_cases i
      · simp [Matrix.mulVec, dotProduct, bidiagSub_apply]; field_simp [hpos]
      · simp [Matrix.mulVec, dotProduct, bidiagSub_apply, lastDiagUnit_apply, hlast1]
    have hSz : terminalModalIterMatrix 1 φtilde ψtilde φ ψ *ᵥ z = μ • z := by
      rw [terminalModalIterMatrix_def]
      change (1 - Atilde⁻¹ * A) *ᵥ z = μ • z
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hAz, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      ext s
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, μ]
      field_simp [hpos]
      ring
    have hzC_eq : ((terminalModalIterMatrix 1 φtilde ψtilde φ ψ).map Complex.ofReal) *ᵥ
        (fun s ↦ (z s : ℂ)) = (μ : ℂ) • (fun s ↦ (z s : ℂ)) := by
      ext s
      simpa [Matrix.mulVec, dotProduct] using
        congrArg (Complex.ofReal : ℝ → ℂ) (congrFun hSz s)
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun s ↦ (z s : ℂ),
      fun h0 ↦ hz (funext fun s ↦ Complex.ofReal_injective (congrFun h0 s)),
      by simp [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, hzC_eq]⟩
  have hS_mem : (μ : ℂ) ∈ spectrum ℂ (S.map Complex.ofReal) := by
    rw [spectrum_terminalIterMatrix_eq_iUnion 1 hsim
      (fun m ↦ ((isAdmissibleModalPair_iff ..).mp (hadm m)).2.2.2.le), Set.mem_iUnion]
    refine ⟨0, ?_⟩
    simpa [φ, ψ, φtilde, ψtilde, heig0] using hmod_eig
  have hnorm := norm_le_realSpectralRadius_of_mem_spectrum hS_mem
  have hμ_neg : μ < 0 :=
    div_neg_of_neg_of_pos (by linarith [hψtilde_val]) (by linarith [hψtilde_val])
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hμ_neg] at hnorm
  have hgt1 : 1 < -μ := by
    rw [show -μ = (ψ - ψtilde) / (1 + ψtilde) by dsimp [μ]; ring,
      lt_div_iff₀ (by linarith [hψtilde_val])]
    linarith [hψtilde_val, hψ_gt]
  exact ⟨hsim, hadm, hgt1.trans_le hnorm⟩

end TerminalComparison

end Papers.arxiv_2304_09235
