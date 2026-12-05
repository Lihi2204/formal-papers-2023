module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua
   Pan, Maged Elkashlan, Kai-Kit Wong, "FAS-assisted NOMA Short-Packet Communication Systems",
   arXiv:2310.14251 (v1), https://arxiv.org/abs/2310.14251. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14251.SystemModel

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear-Ramp BLER Approximation and Average BLER Integral Identities

This module formalizes under standard Lean axioms the piecewise-linear ramp approximation to
the Polyanskiy finite-blocklength block error rate (BLER), its exact tangent-derivative match at
the capacity threshold $\beta_{N, L}$, the exact Fubini integral representation of the linear-ramp
average BLER in terms of the SNR/SINR CDF, and the central-user (CU) total BLER expectation
identity and two-sided bounds from Section 3 of Zheng et al., "FAS-assisted NOMA Short-Packet
Communication Systems" (`arXiv:2310.14251v1`).

## Main declarations

- Linear ramp approximation: `blerBeta`, `blerDelta`, `blerLowerThresh`, `blerUpperThresh`,
  `polyanskiyBLERLinear`, plus continuity, antitonicity, and exact tangent-match proofs
  (`polyanskiyBLER_at_blerBeta`, `hasDerivAt_polyanskiyBLER_at_blerBeta`).
- Expectation formulas and CU BLER bounds: `integral_polyanskiyBLERLinear_eq`,
  `integral_polyanskiyBLERLinear_eq_of_nonneg`, `integral_polyanskiyBLERLinear_snrCC_eq`,
  `integral_polyanskiyBLERLinear_sinrCE_eq`, `integral_cuTotalBLER_eq`,
  `max_le_integral_cuTotalBLER`, and `integral_cuTotalBLER_le_add`.

## Source correspondence

`CL2023-FAS-URLLC-v2.tex` (Section 3):
- Eq. `\eqref{q19}`: `integral_cuTotalBLER_eq`.
- Eq. `\eqref{q21}`: `blerBeta`, `blerDelta`, `blerLowerThresh`, `blerUpperThresh`,
  `polyanskiyBLERLinear`, `polyanskiyBLER_at_blerBeta`, `hasDerivAt_polyanskiyBLER_at_blerBeta`.
- Eqs. `\eqref{q26}`, `\eqref{q34}`, `\eqref{q40}` (with `\sqrt{m}` in `\eqref{q34}` and
  `\eqref{q40}` read as `\sqrt{L}` per `\eqref{q21}` and `\eqref{q37}`):
  `integral_polyanskiyBLERLinear_eq`, `integral_polyanskiyBLERLinear_snrCC_eq`,
  `integral_polyanskiyBLERLinear_sinrCE_eq`.
- Eq. `\eqref{q38}`: `max_le_cuTotalBLER`, `max_le_integral_cuTotalBLER`,
  `integral_cuTotalBLER_le_add`.

## Formalization notes

None in the formulas formalized here. (Note: `\eqref{q34}` and `\eqref{q40}` print `\sqrt{m}` for
the blocklength factor `\sqrt{L}` defined in `\eqref{q21}` and used throughout `\eqref{q31}`,
`\eqref{q37}`, and `\eqref{q41}`; this formalization uses `\sqrt{L}` consistently.)
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2310_14251

/-! ### Linear Ramp Approximation and Tangent Matching -/

/-- Capacity-threshold SNR/SINR $\beta_{N, L} = 2^{N / L} - 1$. -/
def blerBeta (Nb L : ℕ) : ℝ :=
  (2 : ℝ) ^ ((Nb : ℝ) / L) - 1

/-- Defining formula for `blerBeta`. -/
theorem blerBeta_def (Nb L : ℕ) :
    blerBeta Nb L = (2 : ℝ) ^ ((Nb : ℝ) / L) - 1 := by
  rfl

/-- Normalized negative slope parameter
$\delta_{N, L} = (2\pi(2^{2N / L} - 1))^{-1/2}$. -/
def blerDelta (Nb L : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ (2 * (Nb : ℝ) / L) - 1)))⁻¹

/-- Defining formula for `blerDelta`. -/
theorem blerDelta_def (Nb L : ℕ) :
    blerDelta Nb L = (Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ (2 * (Nb : ℝ) / L) - 1)))⁻¹ := by
  rfl

/-- Lower ramp threshold $v_{N, L} = \beta_{N, L} - (2 \delta_{N, L} \sqrt{L})^{-1}$. -/
def blerLowerThresh (Nb L : ℕ) : ℝ :=
  blerBeta Nb L - (2 * blerDelta Nb L * Real.sqrt L)⁻¹

/-- Defining formula for `blerLowerThresh`. -/
theorem blerLowerThresh_def (Nb L : ℕ) :
    blerLowerThresh Nb L = blerBeta Nb L - (2 * blerDelta Nb L * Real.sqrt L)⁻¹ := by
  rfl

/-- Upper ramp threshold $u_{N, L} = \beta_{N, L} + (2 \delta_{N, L} \sqrt{L})^{-1}$. -/
def blerUpperThresh (Nb L : ℕ) : ℝ :=
  blerBeta Nb L + (2 * blerDelta Nb L * Real.sqrt L)⁻¹

/-- Defining formula for `blerUpperThresh`. -/
theorem blerUpperThresh_def (Nb L : ℕ) :
    blerUpperThresh Nb L = blerBeta Nb L + (2 * blerDelta Nb L * Real.sqrt L)⁻¹ := by
  rfl

/-- Piecewise-linear ramp approximation to the Polyanskiy BLER: `1` for $\gamma \le v_{N, L}$,
$\frac{1}{2} - \delta_{N, L} \sqrt{L} (\gamma - \beta_{N, L})$ for $v_{N, L} < \gamma < u_{N, L}$,
and `0` for $\gamma \ge u_{N, L}$. -/
def polyanskiyBLERLinear (γ : ℝ) (Nb L : ℕ) : ℝ :=
  if γ ≤ blerLowerThresh Nb L then 1
  else if γ < blerUpperThresh Nb L then
    1 / 2 - blerDelta Nb L * Real.sqrt L * (γ - blerBeta Nb L)
  else 0

/-- Defining formula for `polyanskiyBLERLinear`. -/
theorem polyanskiyBLERLinear_def (γ : ℝ) (Nb L : ℕ) :
    polyanskiyBLERLinear γ Nb L =
      if γ ≤ blerLowerThresh Nb L then 1
      else if γ < blerUpperThresh Nb L then
        1 / 2 - blerDelta Nb L * Real.sqrt L * (γ - blerBeta Nb L)
      else 0 := by
  rfl

/-- Nonnegativity of `blerBeta`. -/
theorem blerBeta_nonneg (Nb L : ℕ) : 0 ≤ blerBeta Nb L := by
  rw [blerBeta_def]
  have hexp : 0 ≤ (Nb : ℝ) / L := by positivity
  linarith [Real.one_le_rpow one_le_two hexp]

/-- Strict positivity of `blerBeta` for positive packet size `Nb` and blocklength `L`. -/
theorem blerBeta_pos {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) : 0 < blerBeta Nb L := by
  rw [blerBeta_def]
  have hNb_pos : (0 : ℝ) < Nb := Nat.cast_pos.mpr hNb
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hexp : 0 < (Nb : ℝ) / L := div_pos hNb_pos hL_pos
  linarith [Real.one_lt_rpow one_lt_two hexp]

/-- Nonnegativity of `blerDelta`. -/
theorem blerDelta_nonneg (Nb L : ℕ) : 0 ≤ blerDelta Nb L := by
  rw [blerDelta_def]
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- Strict positivity of `blerDelta` for positive packet size `Nb` and blocklength `L`. -/
theorem blerDelta_pos {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) : 0 < blerDelta Nb L := by
  rw [blerDelta_def]
  have hNb_pos : (0 : ℝ) < Nb := Nat.cast_pos.mpr hNb
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hexp : 0 < 2 * (Nb : ℝ) / L := div_pos (by linarith) hL_pos
  have hpow : 1 < (2 : ℝ) ^ (2 * (Nb : ℝ) / L) := Real.one_lt_rpow one_lt_two hexp
  have hrad : 0 < 2 * Real.pi * ((2 : ℝ) ^ (2 * (Nb : ℝ) / L) - 1) :=
    mul_pos (by positivity) (sub_pos.mpr hpow)
  exact inv_pos.mpr (Real.sqrt_pos.mpr hrad)

/-- `blerLowerThresh < blerBeta` for positive `Nb` and `L`. -/
theorem blerLowerThresh_lt_blerBeta {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    blerLowerThresh Nb L < blerBeta Nb L := by
  rw [blerLowerThresh_def]
  have hδ : 0 < blerDelta Nb L := blerDelta_pos hNb hL
  have hL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
  have hstep : 0 < (2 * blerDelta Nb L * Real.sqrt L)⁻¹ := by positivity
  linarith

/-- `blerBeta < blerUpperThresh` for positive `Nb` and `L`. -/
theorem blerBeta_lt_blerUpperThresh {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    blerBeta Nb L < blerUpperThresh Nb L := by
  rw [blerUpperThresh_def]
  have hδ : 0 < blerDelta Nb L := blerDelta_pos hNb hL
  have hL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
  have hstep : 0 < (2 * blerDelta Nb L * Real.sqrt L)⁻¹ := by positivity
  linarith

/-- `blerLowerThresh < blerUpperThresh` for positive `Nb` and `L`. -/
theorem blerLowerThresh_lt_blerUpperThresh {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    blerLowerThresh Nb L < blerUpperThresh Nb L :=
  (blerLowerThresh_lt_blerBeta hNb hL).trans (blerBeta_lt_blerUpperThresh hNb hL)

/-- `blerLowerThresh ≤ blerUpperThresh` for all `Nb` and `L`. -/
theorem blerLowerThresh_le_blerUpperThresh (Nb L : ℕ) :
    blerLowerThresh Nb L ≤ blerUpperThresh Nb L := by
  rw [blerLowerThresh_def, blerUpperThresh_def]
  have hδ : 0 ≤ blerDelta Nb L := blerDelta_nonneg Nb L
  have hL_nn : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hstep : 0 ≤ (2 * blerDelta Nb L * Real.sqrt L)⁻¹ := by positivity
  linarith

/-- Width of the linear-ramp transition interval:
$u_{N, L} - v_{N, L} = (\delta_{N, L} \sqrt{L})^{-1}$. -/
theorem blerUpperThresh_sub_blerLowerThresh (Nb L : ℕ) :
    blerUpperThresh Nb L - blerLowerThresh Nb L = (blerDelta Nb L * Real.sqrt L)⁻¹ := by
  rw [blerUpperThresh_def, blerLowerThresh_def]
  set x : ℝ := blerDelta Nb L * Real.sqrt L
  have h : 2 * blerDelta Nb L * Real.sqrt L = 2 * x := by ring
  rw [h]
  by_cases hx : x = 0
  · simp [hx]
  · field_simp [hx]
    ring

/-- Left-plateau evaluation of `polyanskiyBLERLinear`. -/
theorem polyanskiyBLERLinear_of_le {γ : ℝ} {Nb L : ℕ} (hγ : γ ≤ blerLowerThresh Nb L) :
    polyanskiyBLERLinear γ Nb L = 1 := by
  rw [polyanskiyBLERLinear_def, ite_eq_left hγ]

/-- Transition-region evaluation of `polyanskiyBLERLinear`. -/
theorem polyanskiyBLERLinear_of_mem_Ioo {γ : ℝ} {Nb L : ℕ} (hlo : blerLowerThresh Nb L < γ)
    (hhi : γ < blerUpperThresh Nb L) :
    polyanskiyBLERLinear γ Nb L =
      1 / 2 - blerDelta Nb L * Real.sqrt L * (γ - blerBeta Nb L) := by
  rw [polyanskiyBLERLinear_def, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

/-- Right-tail evaluation of `polyanskiyBLERLinear` for positive `Nb` and `L`. -/
theorem polyanskiyBLERLinear_of_ge {γ : ℝ} {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L)
    (hγ : blerUpperThresh Nb L ≤ γ) :
    polyanskiyBLERLinear γ Nb L = 0 := by
  have hlo : ¬ γ ≤ blerLowerThresh Nb L :=
    not_le.mpr ((blerLowerThresh_lt_blerUpperThresh hNb hL).trans_le hγ)
  rw [polyanskiyBLERLinear_def, ite_eq_right hlo, ite_eq_right (not_lt.mpr hγ)]

/-- Value of `polyanskiyBLERLinear` at the threshold `blerBeta Nb L`. -/
theorem polyanskiyBLERLinear_at_blerBeta {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    polyanskiyBLERLinear (blerBeta Nb L) Nb L = 1 / 2 := by
  rw [polyanskiyBLERLinear_of_mem_Ioo (blerLowerThresh_lt_blerBeta hNb hL)
    (blerBeta_lt_blerUpperThresh hNb hL)]
  ring

/-- Clamped-affine representation of `polyanskiyBLERLinear` for positive `Nb` and `L`. -/
theorem polyanskiyBLERLinear_eq_max_min (γ : ℝ) {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    polyanskiyBLERLinear γ Nb L =
      max 0 (min 1 (1 / 2 - blerDelta Nb L * Real.sqrt L * (γ - blerBeta Nb L))) := by
  have hδ : 0 < blerDelta Nb L := blerDelta_pos hNb hL
  have hL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
  set k : ℝ := blerDelta Nb L * Real.sqrt L
  have hk : 0 < k := mul_pos hδ hL_pos
  have hk2 : 2 * blerDelta Nb L * Real.sqrt L = 2 * k := by ring
  have hk_mul : k * (2 * k)⁻¹ = 1 / 2 := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul, one_div]
  rcases le_or_gt γ (blerLowerThresh Nb L) with h1 | h1
  · rw [polyanskiyBLERLinear_of_le h1]
    have hle : 1 ≤ 1 / 2 - k * (γ - blerBeta Nb L) := by
      rw [blerLowerThresh_def, hk2] at h1
      have hsub : γ - blerBeta Nb L ≤ -(2 * k)⁻¹ := by linarith
      nlinarith
    rw [min_eq_left hle, max_eq_right zero_le_one]
  · rcases lt_or_ge γ (blerUpperThresh Nb L) with h2 | h2
    · rw [polyanskiyBLERLinear_of_mem_Ioo h1 h2]
      rw [blerLowerThresh_def, hk2] at h1
      rw [blerUpperThresh_def, hk2] at h2
      have hge0 : 0 ≤ 1 / 2 - k * (γ - blerBeta Nb L) := by nlinarith
      have hle1 : 1 / 2 - k * (γ - blerBeta Nb L) ≤ 1 := by nlinarith
      rw [min_eq_right hle1, max_eq_right hge0]
    · rw [polyanskiyBLERLinear_of_ge hNb hL h2]
      rw [blerUpperThresh_def, hk2] at h2
      have hsub : (2 * k)⁻¹ ≤ γ - blerBeta Nb L := by linarith
      have hle0 : 1 / 2 - k * (γ - blerBeta Nb L) ≤ 0 := by nlinarith
      rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

/-- Tail-interval width representation of `polyanskiyBLERLinear` for positive `Nb` and `L`:
$\Psi_{\mathrm{lin}}(\gamma; N, L) =
  \delta_{N,L}\sqrt{L} \max(0, u_{N,L} - \max(v_{N,L}, \gamma))$. -/
theorem polyanskiyBLERLinear_eq_mul_sub (γ : ℝ) {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    polyanskiyBLERLinear γ Nb L =
      blerDelta Nb L * Real.sqrt L *
        max 0 (blerUpperThresh Nb L - max (blerLowerThresh Nb L) γ) := by
  set k : ℝ := blerDelta Nb L * Real.sqrt L
  have hk : 0 < k := mul_pos (blerDelta_pos hNb hL) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL))
  have hwid : k * (blerUpperThresh Nb L - blerLowerThresh Nb L) = 1 := by
    rw [blerUpperThresh_sub_blerLowerThresh]
    exact mul_inv_cancel₀ hk.ne'
  have hk2 : 2 * blerDelta Nb L * Real.sqrt L = 2 * k := by ring
  have hk_mul : k * (2 * k)⁻¹ = 1 / 2 := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul, one_div]
  rcases le_or_gt γ (blerLowerThresh Nb L) with h1 | h1
  · rw [polyanskiyBLERLinear_of_le h1, max_eq_left h1,
      max_eq_right (sub_nonneg.mpr (blerLowerThresh_le_blerUpperThresh Nb L)), hwid]
  · rcases lt_or_ge γ (blerUpperThresh Nb L) with h2 | h2
    · rw [polyanskiyBLERLinear_of_mem_Ioo h1 h2, max_eq_right h1.le,
        max_eq_right (sub_nonneg.mpr h2.le), blerUpperThresh_def, hk2]
      calc
        1 / 2 - k * (γ - blerBeta Nb L) =
            k * (2 * k)⁻¹ - k * (γ - blerBeta Nb L) := by rw [hk_mul]
        _ = k * (blerBeta Nb L + (2 * k)⁻¹ - γ) := by ring
    · rw [polyanskiyBLERLinear_of_ge hNb hL h2,
        max_eq_right ((blerLowerThresh_lt_blerUpperThresh hNb hL).le.trans h2),
        max_eq_left (sub_nonpos.mpr h2), mul_zero]

/-- Nonnegativity of `polyanskiyBLERLinear` for all parameters. -/
theorem polyanskiyBLERLinear_nonneg (γ : ℝ) (Nb L : ℕ) :
    0 ≤ polyanskiyBLERLinear γ Nb L := by
  rw [polyanskiyBLERLinear_def]
  split_ifs with h1 h2
  · exact zero_le_one
  · set k : ℝ := blerDelta Nb L * Real.sqrt L
    have hk_nn : 0 ≤ k := mul_nonneg (blerDelta_nonneg Nb L) (Real.sqrt_nonneg _)
    by_cases hzero : k = 0
    · change 0 ≤ 1 / 2 - k * (γ - blerBeta Nb L)
      simp [hzero]
    · have hk : 0 < k := lt_of_le_of_ne hk_nn (Ne.symm hzero)
      rw [blerUpperThresh_def, show 2 * blerDelta Nb L * Real.sqrt L = 2 * k by ring] at h2
      have hk_mul : k * (2 * k)⁻¹ = 1 / 2 := by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul, one_div]
      change 0 ≤ 1 / 2 - k * (γ - blerBeta Nb L)
      nlinarith
  · exact le_rfl

/-- Upper bound `polyanskiyBLERLinear γ Nb L ≤ 1` for all parameters. -/
theorem polyanskiyBLERLinear_le_one (γ : ℝ) (Nb L : ℕ) :
    polyanskiyBLERLinear γ Nb L ≤ 1 := by
  rw [polyanskiyBLERLinear_def]
  split_ifs with h1 h2
  · exact le_rfl
  · set k : ℝ := blerDelta Nb L * Real.sqrt L
    have hk_nn : 0 ≤ k := mul_nonneg (blerDelta_nonneg Nb L) (Real.sqrt_nonneg _)
    by_cases hzero : k = 0
    · change 1 / 2 - k * (γ - blerBeta Nb L) ≤ 1
      simp [hzero]
      norm_num
    · have hk : 0 < k := lt_of_le_of_ne hk_nn (Ne.symm hzero)
      rw [blerLowerThresh_def, show 2 * blerDelta Nb L * Real.sqrt L = 2 * k by ring] at h1
      have hlt : blerBeta Nb L - (2 * k)⁻¹ < γ := lt_of_not_ge h1
      have hk_mul : k * (2 * k)⁻¹ = 1 / 2 := by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul, one_div]
      change 1 / 2 - k * (γ - blerBeta Nb L) ≤ 1
      nlinarith
  · exact zero_le_one

/-- Antitonicity of `polyanskiyBLERLinear` in `γ` for all `Nb` and `L`. -/
theorem antitone_polyanskiyBLERLinear (Nb L : ℕ) :
    Antitone (fun γ ↦ polyanskiyBLERLinear γ Nb L) := by
  intro x y hxy
  dsimp only
  by_cases hpos : 0 < Nb ∧ 0 < L
  · rw [polyanskiyBLERLinear_eq_max_min x hpos.1 hpos.2,
      polyanskiyBLERLinear_eq_max_min y hpos.1 hpos.2]
    have hδ : 0 ≤ blerDelta Nb L := blerDelta_nonneg Nb L
    have hL_nn : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
    have haff : 1 / 2 - blerDelta Nb L * Real.sqrt L * (y - blerBeta Nb L) ≤
        1 / 2 - blerDelta Nb L * Real.sqrt L * (x - blerBeta Nb L) := by
      have : blerDelta Nb L * Real.sqrt L * (x - blerBeta Nb L) ≤
          blerDelta Nb L * Real.sqrt L * (y - blerBeta Nb L) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) (mul_nonneg hδ hL_nn)
      linarith
    exact max_le_max_left 0 (min_le_min_left 1 haff)
  · have hzero : blerDelta Nb L * Real.sqrt L = 0 := by
      rcases not_and_or.mp hpos with hNb0 | hL0
      · have hNb : Nb = 0 := Nat.eq_zero_of_not_pos hNb0
        simp [blerDelta_def, hNb]
      · have hL : L = 0 := Nat.eq_zero_of_not_pos hL0
        simp [hL]
    have hv : blerLowerThresh Nb L = blerBeta Nb L := by
      rw [blerLowerThresh_def,
        show 2 * blerDelta Nb L * Real.sqrt L = 2 * (blerDelta Nb L * Real.sqrt L) by ring,
        hzero, mul_zero, inv_zero, sub_zero]
    have hu : blerUpperThresh Nb L = blerBeta Nb L := by
      rw [blerUpperThresh_def,
        show 2 * blerDelta Nb L * Real.sqrt L = 2 * (blerDelta Nb L * Real.sqrt L) by ring,
        hzero, mul_zero, inv_zero, add_zero]
    rw [polyanskiyBLERLinear_def, polyanskiyBLERLinear_def, hv, hu]
    split_ifs with hx1 hx2 hy1 hy2
    all_goals try exact le_rfl
    all_goals try exact zero_le_one
    all_goals linarith

/-- Continuity of `polyanskiyBLERLinear` for positive packet size `Nb` and blocklength `L`. -/
@[fun_prop]
theorem continuous_polyanskiyBLERLinear {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    Continuous (fun γ ↦ polyanskiyBLERLinear γ Nb L) := by
  have h : (fun γ ↦ polyanskiyBLERLinear γ Nb L) =
      fun γ ↦ max 0 (min 1 (1 / 2 - blerDelta Nb L * Real.sqrt L * (γ - blerBeta Nb L))) :=
    funext fun γ ↦ polyanskiyBLERLinear_eq_max_min γ hNb hL
  rw [h]
  fun_prop

/-- Borel measurability of `polyanskiyBLERLinear`. -/
@[fun_prop]
theorem measurable_polyanskiyBLERLinear (Nb L : ℕ) :
    Measurable (fun γ ↦ polyanskiyBLERLinear γ Nb L) := by
  have h : (fun γ ↦ polyanskiyBLERLinear γ Nb L) = fun γ ↦
      if γ ≤ blerLowerThresh Nb L then 1
      else if γ < blerUpperThresh Nb L then
        1 / 2 - blerDelta Nb L * Real.sqrt L * (γ - blerBeta Nb L)
      else 0 :=
    funext fun γ ↦ polyanskiyBLERLinear_def γ Nb L
  rw [h]
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  exact Measurable.ite measurableSet_Iio
    (measurable_const.sub (measurable_const.mul (measurable_id.sub measurable_const)))
    measurable_const

/-- Exact midpoint evaluation: `polyanskiyBLER (blerBeta Nb L) Nb L = 1 / 2`. -/
theorem polyanskiyBLER_at_blerBeta (Nb L : ℕ) :
    polyanskiyBLER (blerBeta Nb L) Nb L = 1 / 2 := by
  rw [polyanskiyBLER_def, shannonCapacity_def, blerBeta_def]
  have hpow : 1 + ((2 : ℝ) ^ ((Nb : ℝ) / L) - 1) = (2 : ℝ) ^ ((Nb : ℝ) / L) := by ring
  rw [hpow, Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1), sub_self, zero_div,
    ProbabilityTheory.gaussianQ_zero]

private lemma logb_two_exp_one_eq_linear : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
  rw [Real.logb, Real.log_exp, one_div]

private lemma hasDerivAt_polyanskiyZ_at_blerBeta {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    HasDerivAt
      (fun t ↦ (shannonCapacity t - (Nb : ℝ) / L) / Real.sqrt (channelDispersion t / L))
      (Real.sqrt L *
        (((1 + blerBeta Nb L)⁻¹ * Real.sqrt (1 - (1 + blerBeta Nb L) ^ (-2 : ℤ)) -
            (Real.log (1 + blerBeta Nb L) - ((Nb : ℝ) / L) * Real.log 2) *
              ((1 + blerBeta Nb L) ^ (-3 : ℤ) /
                Real.sqrt (1 - (1 + blerBeta Nb L) ^ (-2 : ℤ)))) /
          (Real.sqrt (1 - (1 + blerBeta Nb L) ^ (-2 : ℤ))) ^ 2))
      (blerBeta Nb L) := by
  set β : ℝ := blerBeta Nb L
  have hβ : 0 < β := blerBeta_pos hNb hL
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 β := by
    simpa using (hasDerivAt_id' β).const_add 1
  have h1_pos : 0 < 1 + β := by linarith
  have hw : 0 < 1 - (1 + β) ^ (-2 : ℤ) := by
    have hsq : 1 < (1 + β) ^ (2 : ℕ) := one_lt_pow₀ (by linarith : 1 < 1 + β) (by norm_num)
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hsq)
  have hlog : HasDerivAt (fun t ↦ Real.log (1 + t) - ((Nb : ℝ) / L) * Real.log 2)
      ((1 + β)⁻¹) β := by
    have hl := (Real.hasDerivAt_log h1_pos.ne').comp β h1
    simpa using hl.sub_const (((Nb : ℝ) / L) * Real.log 2)
  have hzpow : HasDerivAt (fun t ↦ (1 + t) ^ (-2 : ℤ))
      ((-2 : ℤ) * (1 + β) ^ (-3 : ℤ)) β := by
    have hz := (hasDerivAt_zpow (-2 : ℤ) (1 + β) (Or.inl h1_pos.ne')).comp β h1
    simpa [Function.comp_def, show (-2 : ℤ) - 1 = -3 by norm_num] using hz
  have hsub : HasDerivAt (fun t ↦ 1 - (1 + t) ^ (-2 : ℤ)) (2 * (1 + β) ^ (-3 : ℤ)) β := by
    convert (hasDerivAt_const β (1 : ℝ)).sub hzpow using 1
    push_cast
    ring
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (1 - (1 + t) ^ (-2 : ℤ)))
      ((1 + β) ^ (-3 : ℤ) / Real.sqrt (1 - (1 + β) ^ (-2 : ℤ))) β := by
    convert hsub.sqrt hw.ne' using 1
    ring
  have hred := (hlog.div hsqrt (Real.sqrt_pos.mpr hw).ne').const_mul (Real.sqrt L)
  refine hred.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.eventually_mem hβ] with t ht
  rw [Set.mem_Ioi] at ht
  have h1t : 1 < 1 + t := by linarith
  have hwt : 0 < 1 - (1 + t) ^ (-2 : ℤ) := by
    have hsq : 1 < (1 + t) ^ (2 : ℕ) := one_lt_pow₀ h1t (by norm_num)
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hsq)
  have hdisp : Real.sqrt (channelDispersion t / L) =
      (Real.log 2)⁻¹ * Real.sqrt (1 - (1 + t) ^ (-2 : ℤ)) / Real.sqrt L := by
    rw [channelDispersion_def, logb_two_exp_one_eq_linear, mul_div_assoc,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hl2).le,
      Real.sqrt_div hwt.le L, mul_div_assoc]
  rw [shannonCapacity_def, Real.logb, hdisp]
  simp only [Pi.div_apply]
  field_simp [hl2.ne', (Real.sqrt_pos.mpr hL_pos).ne', (Real.sqrt_pos.mpr hwt).ne']

/-- Exact tangent-derivative match between the Polyanskiy BLER and its linear ramp approximation at
the capacity threshold $\beta_{N, L}$:
$\frac{d}{d\gamma}\Psi(\gamma; N, L)\big|_{\gamma = \beta_{N, L}} = -\delta_{N, L}\sqrt{L}$. -/
theorem hasDerivAt_polyanskiyBLER_at_blerBeta {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    HasDerivAt (fun γ ↦ polyanskiyBLER γ Nb L) (-(blerDelta Nb L * Real.sqrt L))
      (blerBeta Nb L) := by
  set β : ℝ := blerBeta Nb L
  have hβ_pos : 0 < β := blerBeta_pos hNb hL
  have h1β : 1 + β = (2 : ℝ) ^ ((Nb : ℝ) / L) := by
    dsimp [β]
    rw [blerBeta_def]
    ring
  have hz_d := hasDerivAt_polyanskiyZ_at_blerBeta hNb hL
  have hq_d := (ProbabilityTheory.hasDerivAt_gaussianQ
    ((shannonCapacity β - (Nb : ℝ) / L) / Real.sqrt (channelDispersion β / L))).comp β hz_d
  have harg0 : (shannonCapacity β - (Nb : ℝ) / L) / Real.sqrt (channelDispersion β / L) = 0 := by
    rw [shannonCapacity_def, h1β, Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1),
      sub_self, zero_div]
  have hlog0 : Real.log (1 + β) - ((Nb : ℝ) / L) * Real.log 2 = 0 := by
    rw [h1β, Real.log_rpow zero_lt_two, sub_self]
  have hw_pos : 0 < 1 - (1 + β) ^ (-2 : ℤ) := by
    have hsq : 1 < (1 + β) ^ (2 : ℕ) := one_lt_pow₀ (by linarith) (by norm_num)
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hsq)
  have hpow2 : (1 + β) ^ 2 = (2 : ℝ) ^ (2 * (Nb : ℝ) / L) := by
    rw [h1β, ← Real.rpow_natCast ((2 : ℝ) ^ ((Nb : ℝ) / L)) 2,
      ← Real.rpow_mul zero_le_two]
    congr 1
    push_cast
    ring
  have hprod : (1 + β) * Real.sqrt (1 - (1 + β) ^ (-2 : ℤ)) =
      Real.sqrt ((2 : ℝ) ^ (2 * (Nb : ℝ) / L) - 1) := by
    have h1β_pos : 0 < 1 + β := by linarith
    have hsq_pos : 0 < (1 + β) ^ 2 := sq_pos_of_pos h1β_pos
    calc
      (1 + β) * Real.sqrt (1 - (1 + β) ^ (-2 : ℤ)) =
        Real.sqrt ((1 + β) ^ 2) * Real.sqrt (1 - (1 + β) ^ (-2 : ℤ)) := by
          rw [Real.sqrt_sq h1β_pos.le]
      _ = Real.sqrt ((1 + β) ^ 2 * (1 - (1 + β) ^ (-2 : ℤ))) :=
          (Real.sqrt_mul hsq_pos.le _).symm
      _ = Real.sqrt ((2 : ℝ) ^ (2 * (Nb : ℝ) / L) - 1) := by
          congr 1
          rw [mul_sub, mul_one, ← zpow_natCast (1 + β) 2, ← zpow_add₀ h1β_pos.ne']
          norm_num
          exact hpow2
  have hsqrt_comb :
      Real.sqrt (2 * Real.pi) * Real.sqrt ((2 : ℝ) ^ (2 * (Nb : ℝ) / L) - 1) =
        Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ (2 * (Nb : ℝ) / L) - 1)) :=
    (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) _).symm
  have hderiv_eq : -ProbabilityTheory.gaussianPDFReal 0 1
        ((shannonCapacity β - (Nb : ℝ) / L) / Real.sqrt (channelDispersion β / L)) *
      (Real.sqrt L *
        (((1 + β)⁻¹ * Real.sqrt (1 - (1 + β) ^ (-2 : ℤ)) -
            (Real.log (1 + β) - ((Nb : ℝ) / L) * Real.log 2) *
              ((1 + β) ^ (-3 : ℤ) / Real.sqrt (1 - (1 + β) ^ (-2 : ℤ)))) /
          (Real.sqrt (1 - (1 + β) ^ (-2 : ℤ))) ^ 2)) =
      -(blerDelta Nb L * Real.sqrt L) := by
    rw [harg0, ProbabilityTheory.gaussianPDFReal_zero_one_zero, hlog0, zero_mul, sub_zero,
      sq, ← div_div, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hw_pos).ne',
      div_eq_mul_inv, ← mul_inv, hprod, blerDelta_def]
    calc
      -(Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt L * (Real.sqrt ((2 : ℝ) ^ (2 * (Nb : ℝ) / L) - 1))⁻¹) =
        -(Real.sqrt L *
          (Real.sqrt (2 * Real.pi) * Real.sqrt ((2 : ℝ) ^ (2 * (Nb : ℝ) / L) - 1))⁻¹) := by
          rw [mul_inv]
          ring
      _ = -(Real.sqrt L * (Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ (2 * (Nb : ℝ) / L) - 1)))⁻¹) := by
          rw [hsqrt_comb]
      _ = -((Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ (2 * (Nb : ℝ) / L) - 1)))⁻¹ * Real.sqrt L) := by
          ring
  refine (hq_d.congr_deriv hderiv_eq).congr_of_eventuallyEq ?_
  filter_upwards with γ
  exact polyanskiyBLER_def γ Nb L

/-- Derivative of `polyanskiyBLERLinear` on the open transition interval $(v_{N, L}, u_{N, L})$,
matching `hasDerivAt_polyanskiyBLER_at_blerBeta`. -/
theorem hasDerivAt_polyanskiyBLERLinear_of_mem_Ioo {γ : ℝ} {Nb L : ℕ}
    (hlo : blerLowerThresh Nb L < γ) (hhi : γ < blerUpperThresh Nb L) :
    HasDerivAt (fun t ↦ polyanskiyBLERLinear t Nb L) (-(blerDelta Nb L * Real.sqrt L)) γ := by
  have haff : HasDerivAt
      (fun t : ℝ ↦ 1 / 2 - blerDelta Nb L * Real.sqrt L * (t - blerBeta Nb L))
      (-(blerDelta Nb L * Real.sqrt L)) γ := by
    have hd := ((hasDerivAt_id' γ).sub_const (blerBeta Nb L)).const_mul
      (blerDelta Nb L * Real.sqrt L)
    convert (hasDerivAt_const γ (1 / 2 : ℝ)).sub hd using 1
    ring
  refine haff.congr_of_eventuallyEq ?_
  have hmem : Set.Ioo (blerLowerThresh Nb L) (blerUpperThresh Nb L) ∈ 𝓝 γ :=
    isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩
  filter_upwards [hmem] with t ht
  exact polyanskiyBLERLinear_of_mem_Ioo ht.1 ht.2

/-! ### Exact Expectation Integral Identities and CU BLER Bounds -/

/-- Exact Fubini integral identity for the linear-ramp average BLER: for any probability
measure `μ`, measurable real random variable `Γ`, and positive `Nb`, `L`,
$\mathbb{E}[\Psi_{\mathrm{lin}}(\Gamma; N, L)] =
  \delta_{N, L} \sqrt{L} \int_{v_{N, L}}^{u_{N, L}} \mathbb{P}(\Gamma < \tau)\,d\tau$. -/
theorem integral_polyanskiyBLERLinear_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Γ : Ω → ℝ} (hΓ : Measurable Γ) {Nb L : ℕ}
    (hNb : 0 < Nb) (hL : 0 < L) :
    ∫ ω, polyanskiyBLERLinear (Γ ω) Nb L ∂μ =
      blerDelta Nb L * Real.sqrt L *
        ∫ τ in (blerLowerThresh Nb L)..(blerUpperThresh Nb L), μ.real {ω | Γ ω < τ} := by
  set v : ℝ := blerLowerThresh Nb L
  set u : ℝ := blerUpperThresh Nb L
  let ν : Measure ℝ := volume.restrict (Set.Ioc v u)
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let S : Set (Ω × ℝ) := {p : Ω × ℝ | Γ p.1 < p.2}
  have hS : MeasurableSet S := by
    have hEq : S = (fun p : Ω × ℝ ↦ p.2 - Γ p.1) ⁻¹' Set.Ioi 0 := by
      ext p
      simp [S, sub_pos]
    rw [hEq]
    exact measurableSet_Ioi.preimage (measurable_snd.sub (hΓ.comp measurable_fst))
  let F : Ω × ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hF_meas : Measurable F := measurable_const.indicator hS
  have hF_int : Integrable F (μ.prod ν) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    dsimp only [F]
    by_cases hp : p ∈ S
    · simp [Set.indicator_of_mem hp]
    · simp [Set.indicator_of_notMem hp]
  have hinner_ω : ∀ ω : Ω,
      ∫ τ, F (ω, τ) ∂ν = max 0 (u - max v (Γ ω)) := by
    intro ω
    have hslice : (fun τ : ℝ ↦ F (ω, τ)) = (Set.Ioi (Γ ω)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext τ
      simp only [F, S, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi]
    have hinter : Set.Ioi (Γ ω) ∩ Set.Ioc v u = Set.Ioc (max v (Γ ω)) u := by
      ext τ
      simp [and_comm, and_assoc]
    have htoReal : (ENNReal.ofReal (u - max v (Γ ω))).toReal = max 0 (u - max v (Γ ω)) := by
      rcases le_or_gt 0 (u - max v (Γ ω)) with h | h
      · rw [ENNReal.toReal_ofReal h, max_eq_right h]
      · rw [ENNReal.ofReal_of_nonpos h.le, ENNReal.toReal_zero, max_eq_left h.le]
    rw [hslice, show ∫ τ, (Set.Ioi (Γ ω)).indicator (fun _ ↦ (1 : ℝ)) τ ∂ν =
        ∫ τ in Set.Ioc v u, (Set.Ioi (Γ ω)).indicator (fun _ ↦ (1 : ℝ)) τ from rfl,
      MeasureTheory.integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      hinter, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioc, htoReal]
  have hinner_τ : ∀ τ : ℝ,
      ∫ ω, F (ω, τ) ∂μ = μ.real {ω | Γ ω < τ} := by
    intro τ
    have hslice : (fun ω : Ω ↦ F (ω, τ)) = {ω | Γ ω < τ}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp only [F, S, Set.indicator_apply, Set.mem_ofPred_eq]
    have hset : MeasurableSet {ω | Γ ω < τ} := measurableSet_Iio.preimage hΓ
    rw [hslice, integral_indicator_const 1 hset, smul_eq_mul, mul_one, Measure.real]
  have hfub : ∫ ω, (∫ τ, F (ω, τ) ∂ν) ∂μ = ∫ τ, (∫ ω, F (ω, τ) ∂μ) ∂ν := by
    rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
  simp_rw [hinner_ω, hinner_τ] at hfub
  have hinterval : ∫ τ in v..u, μ.real {ω | Γ ω < τ} = ∫ τ, μ.real {ω | Γ ω < τ} ∂ν := by
    rw [intervalIntegral.integral_of_le (blerLowerThresh_le_blerUpperThresh Nb L)]
  rw [hinterval, ← hfub, ← integral_const_mul]
  congr 1 with ω
  exact polyanskiyBLERLinear_eq_mul_sub (Γ ω) hNb hL

/-- Exact Fubini integral identity for nonnegative random variables `Γ`, truncating the lower
integration endpoint at `max 0 (blerLowerThresh Nb L)`. -/
theorem integral_polyanskiyBLERLinear_eq_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Γ : Ω → ℝ} (hΓ : Measurable Γ)
    (hΓ_nn : ∀ᵐ ω ∂μ, 0 ≤ Γ ω) {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    ∫ ω, polyanskiyBLERLinear (Γ ω) Nb L ∂μ =
      blerDelta Nb L * Real.sqrt L *
        ∫ τ in (max 0 (blerLowerThresh Nb L))..(blerUpperThresh Nb L), μ.real {ω | Γ ω < τ} := by
  rw [integral_polyanskiyBLERLinear_eq hΓ hNb hL]
  congr 1
  set v : ℝ := blerLowerThresh Nb L
  set u : ℝ := blerUpperThresh Nb L
  rcases le_or_gt 0 v with hv | hv
  · rw [max_eq_right hv]
  · rw [max_eq_left hv.le]
    have hzero : ∀ τ ≤ (0 : ℝ), μ.real {ω | Γ ω < τ} = 0 := by
      intro τ hτ
      have hnull : μ {ω | Γ ω < τ} = 0 := by
        refine measure_mono_null (fun ω (hω : Γ ω < τ) ↦ ?_) (ae_iff.mp hΓ_nn)
        exact not_le.mpr (hω.trans_le hτ)
      simp [Measure.real, hnull]
    have hint1 : IntervalIntegrable (fun τ ↦ μ.real {ω | Γ ω < τ}) volume v 0 := by
      have hcon : Set.EqOn (fun τ ↦ μ.real {ω | Γ ω < τ}) (fun _ ↦ 0) (Set.uIcc v 0) := by
        intro τ hτ
        rw [Set.uIcc_of_le hv.le] at hτ
        exact hzero τ hτ.2
      exact (intervalIntegrable_const (c := (0 : ℝ))).congr (hcon.symm.mono Set.uIoc_subset_uIcc)
    have hint2 : IntervalIntegrable (fun τ ↦ μ.real {ω | Γ ω < τ}) volume 0 u := by
      have hmeas : Measurable (fun τ ↦ μ.real {ω | Γ ω < τ}) := by
        have hmon : Monotone (fun τ ↦ μ.real {ω | Γ ω < τ}) := fun a b hab ↦
          measureReal_mono fun ω (hω : Γ ω < a) ↦ hω.trans_le hab
        exact hmon.measurable
      refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
        hmeas.aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg zero_le_one]
      exact measureReal_le_one
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hv0 : ∫ τ in v..0, μ.real {ω | Γ ω < τ} = 0 := by
      have hcon : Set.EqOn (fun τ ↦ μ.real {ω | Γ ω < τ}) (fun _ ↦ 0) (Set.Ioc v 0) :=
        fun τ hτ ↦ hzero τ hτ.2
      rw [intervalIntegral.integral_of_le hv.le, setIntegral_congr_fun measurableSet_Ioc hcon]
      simp
    rw [← hsplit, hv0, zero_add]

/-- Average linear-ramp BLER at the central user for decoding $s_c$ in terms of the FAS channel
gain CDF. -/
theorem integral_polyanskiyBLERLinear_snrCC_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} [NeZero N] {g : Ω → Fin N → ℂ} (hg : Measurable g)
    {αc ρ d a : ℝ} (hαc : 0 < αc) (hρ : 0 < ρ) (hd : 0 < d) {Nb L : ℕ} (hNb : 0 < Nb)
    (hL : 0 < L) :
    ∫ ω, polyanskiyBLERLinear (snrCC αc ρ d a (g ω)) Nb L ∂μ =
      blerDelta Nb L * Real.sqrt L *
        ∫ τ in (max 0 (blerLowerThresh Nb L))..(blerUpperThresh Nb L),
          μ.real {ω | fasChannelGain (g ω) < Real.sqrt (d ^ a * τ / (αc * ρ))} := by
  have hΓ : Measurable (fun ω ↦ snrCC αc ρ d a (g ω)) :=
    (measurable_snrCC αc ρ d a).comp hg
  have hΓ_nn : ∀ᵐ ω ∂μ, 0 ≤ snrCC αc ρ d a (g ω) :=
    ae_of_all μ fun ω ↦ snrCC_nonneg hαc.le hρ.le hd.le (g ω)
  rw [integral_polyanskiyBLERLinear_eq_of_nonneg hΓ hΓ_nn hNb hL]
  congr 1
  have hlo : max 0 (blerLowerThresh Nb L) ≤ blerUpperThresh Nb L :=
    max_le (blerBeta_pos hNb hL |>.trans (blerBeta_lt_blerUpperThresh hNb hL)).le
      (blerLowerThresh_le_blerUpperThresh Nb L)
  rw [intervalIntegral.integral_of_le hlo, intervalIntegral.integral_of_le hlo]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := (le_max_left 0 (blerLowerThresh Nb L)).trans hτ.1.le
  congr 1
  ext ω
  exact snrCC_lt_iff hαc hρ hd hτ0 (g ω)

/-- Average linear-ramp BLER for decoding $s_e$ (at the CU or CEU) in terms of the truncated
CDF integral and the `sinrCE` threshold equivalence. -/
theorem integral_polyanskiyBLERLinear_sinrCE_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} [NeZero N] {g : Ω → Fin N → ℂ} (hg : Measurable g)
    {αc αe ρ d a : ℝ} (hαc : 0 < αc) (hαe : 0 < αe) (hρ : 0 < ρ) (hd : 0 < d)
    {Nb L : ℕ} (hNb : 0 < Nb) (hL : 0 < L) :
    ∫ ω, polyanskiyBLERLinear (sinrCE αc αe ρ d a (g ω)) Nb L ∂μ =
      blerDelta Nb L * Real.sqrt L *
        ∫ τ in (max 0 (blerLowerThresh Nb L))..(blerUpperThresh Nb L),
          if τ < αe / αc then
            μ.real {ω | fasChannelGain (g ω) < Real.sqrt (d ^ a * τ / ((αe - αc * τ) * ρ))}
          else 1 := by
  have hΓ : Measurable (fun ω ↦ sinrCE αc αe ρ d a (g ω)) :=
    (measurable_sinrCE αc αe ρ d a).comp hg
  have hΓ_nn : ∀ᵐ ω ∂μ, 0 ≤ sinrCE αc αe ρ d a (g ω) :=
    ae_of_all μ fun ω ↦ sinrCE_nonneg hαc.le hαe.le hρ.le hd.le (g ω)
  rw [integral_polyanskiyBLERLinear_eq_of_nonneg hΓ hΓ_nn hNb hL]
  congr 1
  have hlo : max 0 (blerLowerThresh Nb L) ≤ blerUpperThresh Nb L :=
    max_le (blerBeta_pos hNb hL |>.trans (blerBeta_lt_blerUpperThresh hNb hL)).le
      (blerLowerThresh_le_blerUpperThresh Nb L)
  rw [intervalIntegral.integral_of_le hlo, intervalIntegral.integral_of_le hlo]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := (le_max_left 0 (blerLowerThresh Nb L)).trans hτ.1.le
  by_cases hτ1 : τ < αe / αc
  · rw [ite_eq_left hτ1]
    congr 1
    ext ω
    exact sinrCE_lt_iff hαc hαe hρ hd hτ0 hτ1 (g ω)
  · rw [ite_eq_right hτ1]
    have hset : {ω | sinrCE αc αe ρ d a (g ω) < τ} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact sinrCE_lt_of_div_le hαc hαe hρ.le hd (not_lt.mp hτ1) (g ω)
    rw [hset]
    simp [Measure.real]

/-- Exact expectation identity for the central user's total BLER:
$\mathbb{E}[\epsilon_c] = \mathbb{E}[\epsilon_{cc}] + \mathbb{E}[\epsilon_{ce}] -
  \mathbb{E}[\epsilon_{cc} \epsilon_{ce}]$. -/
theorem integral_cuTotalBLER_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {εce εcc : Ω → ℝ} (hce : Integrable εce μ) (hcc : Integrable εcc μ)
    (hprod : Integrable (fun ω ↦ εcc ω * εce ω) μ) :
    ∫ ω, cuTotalBLER (εce ω) (εcc ω) ∂μ =
      ∫ ω, εcc ω ∂μ + ∫ ω, εce ω ∂μ - ∫ ω, εcc ω * εce ω ∂μ := by
  have hfun : (fun ω ↦ cuTotalBLER (εce ω) (εcc ω)) = fun ω ↦ εcc ω + εce ω - εcc ω * εce ω :=
    funext fun ω ↦ cuTotalBLER_eq_add_sub (εce ω) (εcc ω)
  rw [hfun]
  exact (integral_sub (hcc.add hce) hprod).trans (by
    dsimp only [Pi.add_apply]
    rw [integral_add hcc hce])

/-- Specialization of `integral_cuTotalBLER_eq` to measurable $[0, 1]$-valued BLERs on a
finite measure space. -/
theorem integral_cuTotalBLER_eq_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {εce εcc : Ω → ℝ} (hce : Measurable εce) (hcc : Measurable εcc)
    (hce_mem : ∀ᵐ ω ∂μ, εce ω ∈ Set.Icc 0 1) (hcc_mem : ∀ᵐ ω ∂μ, εcc ω ∈ Set.Icc 0 1) :
    ∫ ω, cuTotalBLER (εce ω) (εcc ω) ∂μ =
      ∫ ω, εcc ω ∂μ + ∫ ω, εce ω ∂μ - ∫ ω, εcc ω * εce ω ∂μ := by
  have hce_int : Integrable εce μ := by
    refine Integrable.of_bound hce.aestronglyMeasurable 1 (hce_mem.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2
  have hcc_int : Integrable εcc μ := by
    refine Integrable.of_bound hcc.aestronglyMeasurable 1 (hcc_mem.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2
  have hprod_int : Integrable (fun ω ↦ εcc ω * εce ω) μ := by
    refine Integrable.of_bound (hcc.mul hce).aestronglyMeasurable 1
      ((hcc_mem.and hce_mem).mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hω.1.1 hω.2.1)]
    exact (mul_le_mul_of_nonneg_right hω.1.2 hω.2.1).trans ((one_mul _).le.trans hω.2.2)
  exact integral_cuTotalBLER_eq hce_int hcc_int hprod_int

/-- Average CU BLER lower bound:
$\max(\mathbb{E}[\epsilon_{cc}], \mathbb{E}[\epsilon_{ce}]) \le \mathbb{E}[\epsilon_c]$. -/
theorem max_le_integral_cuTotalBLER {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {εce εcc : Ω → ℝ} (hce : Integrable εce μ) (hcc : Integrable εcc μ)
    (hce0 : ∀ᵐ ω ∂μ, 0 ≤ εce ω) (hce1 : ∀ᵐ ω ∂μ, εce ω ≤ 1)
    (hcc0 : ∀ᵐ ω ∂μ, 0 ≤ εcc ω) (hcc1 : ∀ᵐ ω ∂μ, εcc ω ≤ 1) :
    max (∫ ω, εcc ω ∂μ) (∫ ω, εce ω ∂μ) ≤ ∫ ω, cuTotalBLER (εce ω) (εcc ω) ∂μ := by
  have hint_sum : Integrable (fun ω ↦ εce ω + εcc ω) μ := hce.add hcc
  have hc_int : Integrable (fun ω ↦ cuTotalBLER (εce ω) (εcc ω)) μ := by
    have hae : ∀ᵐ ω ∂μ, ‖cuTotalBLER (εce ω) (εcc ω)‖ ≤ (εce + εcc) ω := by
      filter_upwards [hce0, hce1, hcc0] with ω h0 h1 hc0
      rw [Real.norm_of_nonneg (cuTotalBLER_nonneg h0 h1 hc0)]
      dsimp only [Pi.add_apply]
      rw [add_comm]
      exact cuTotalBLER_le_add h0 hc0
    have hfun_eq : (fun ω ↦ cuTotalBLER (εce ω) (εcc ω)) = fun ω ↦ εce ω + (1 - εce ω) * εcc ω :=
      funext fun ω ↦ cuTotalBLER_def (εce ω) (εcc ω)
    refine hint_sum.mono' ?_ hae
    rw [hfun_eq]
    exact hce.aestronglyMeasurable.add
      ((aestronglyMeasurable_const.sub hce.aestronglyMeasurable).mul hcc.aestronglyMeasurable)
  have hright : ∫ ω, εcc ω ∂μ ≤ ∫ ω, cuTotalBLER (εce ω) (εcc ω) ∂μ := by
    refine integral_mono_ae hcc hc_int ?_
    filter_upwards [hce0, hcc1] with ω h0 h1
    exact le_cuTotalBLER_right h0 h1
  have hleft : ∫ ω, εce ω ∂μ ≤ ∫ ω, cuTotalBLER (εce ω) (εcc ω) ∂μ := by
    refine integral_mono_ae hce hc_int ?_
    filter_upwards [hce1, hcc0] with ω h1 h0
    exact le_cuTotalBLER_left h1 h0
  exact max_le hright hleft

/-- Average CU BLER union upper bound:
$\mathbb{E}[\epsilon_c] \le \mathbb{E}[\epsilon_{cc}] + \mathbb{E}[\epsilon_{ce}]$. -/
theorem integral_cuTotalBLER_le_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {εce εcc : Ω → ℝ} (hce : Integrable εce μ) (hcc : Integrable εcc μ)
    (hprod : Integrable (fun ω ↦ εcc ω * εce ω) μ)
    (hce0 : ∀ᵐ ω ∂μ, 0 ≤ εce ω) (hcc0 : ∀ᵐ ω ∂μ, 0 ≤ εcc ω) :
    ∫ ω, cuTotalBLER (εce ω) (εcc ω) ∂μ ≤ ∫ ω, εcc ω ∂μ + ∫ ω, εce ω ∂μ := by
  rw [integral_cuTotalBLER_eq hce hcc hprod]
  have hprod_nn : 0 ≤ ∫ ω, εcc ω * εce ω ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hce0, hcc0] with ω h1 h2
    exact mul_nonneg h2 h1
  linarith

/-- Concrete FAS-NOMA average CU BLER two-sided bounds for the exact Polyanskiy BLERs. -/
theorem max_le_integral_cuTotalBLER_polyanskiyBLER {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Γce Γcc : Ω → ℝ} (hce : Measurable Γce)
    (hcc : Measurable Γcc) (Ne Nc L : ℕ) :
    max (∫ ω, polyanskiyBLER (Γcc ω) Nc L ∂μ) (∫ ω, polyanskiyBLER (Γce ω) Ne L ∂μ) ≤
        ∫ ω, cuTotalBLER (polyanskiyBLER (Γce ω) Ne L) (polyanskiyBLER (Γcc ω) Nc L) ∂μ ∧
      ∫ ω, cuTotalBLER (polyanskiyBLER (Γce ω) Ne L) (polyanskiyBLER (Γcc ω) Nc L) ∂μ ≤
        ∫ ω, polyanskiyBLER (Γcc ω) Nc L ∂μ + ∫ ω, polyanskiyBLER (Γce ω) Ne L ∂μ := by
  have hmce : Measurable (fun ω ↦ polyanskiyBLER (Γce ω) Ne L) :=
    (measurable_polyanskiyBLER Ne L).comp hce
  have hmcc : Measurable (fun ω ↦ polyanskiyBLER (Γcc ω) Nc L) :=
    (measurable_polyanskiyBLER Nc L).comp hcc
  have hce_int : Integrable (fun ω ↦ polyanskiyBLER (Γce ω) Ne L) μ := by
    refine Integrable.of_bound hmce.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (polyanskiyBLER_nonneg _ _ _)]
    exact polyanskiyBLER_le_one _ _ _
  have hcc_int : Integrable (fun ω ↦ polyanskiyBLER (Γcc ω) Nc L) μ := by
    refine Integrable.of_bound hmcc.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (polyanskiyBLER_nonneg _ _ _)]
    exact polyanskiyBLER_le_one _ _ _
  have hprod_int : Integrable
      (fun ω ↦ polyanskiyBLER (Γcc ω) Nc L * polyanskiyBLER (Γce ω) Ne L) μ := by
    refine Integrable.of_bound (hmcc.mul hmce).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg
      (mul_nonneg (polyanskiyBLER_nonneg _ _ _) (polyanskiyBLER_nonneg _ _ _))]
    exact (mul_le_mul_of_nonneg_right (polyanskiyBLER_le_one _ _ _)
      (polyanskiyBLER_nonneg _ _ _)).trans ((one_mul _).le.trans (polyanskiyBLER_le_one _ _ _))
  refine ⟨?_, ?_⟩
  · exact max_le_integral_cuTotalBLER hce_int hcc_int
      (ae_of_all _ fun ω ↦ polyanskiyBLER_nonneg _ _ _)
      (ae_of_all _ fun ω ↦ polyanskiyBLER_le_one _ _ _)
      (ae_of_all _ fun ω ↦ polyanskiyBLER_nonneg _ _ _)
      (ae_of_all _ fun ω ↦ polyanskiyBLER_le_one _ _ _)
  · exact integral_cuTotalBLER_le_add hce_int hcc_int hprod_int
      (ae_of_all _ fun ω ↦ polyanskiyBLER_nonneg _ _ _)
      (ae_of_all _ fun ω ↦ polyanskiyBLER_nonneg _ _ _)

/-- Concrete FAS-NOMA average CU BLER two-sided bounds for the linear ramp BLER approximations. -/
theorem max_le_integral_cuTotalBLER_polyanskiyBLERLinear {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Γce Γcc : Ω → ℝ} (hce : Measurable Γce)
    (hcc : Measurable Γcc) (Ne Nc L : ℕ) :
    max (∫ ω, polyanskiyBLERLinear (Γcc ω) Nc L ∂μ)
          (∫ ω, polyanskiyBLERLinear (Γce ω) Ne L ∂μ) ≤
        ∫ ω, cuTotalBLER (polyanskiyBLERLinear (Γce ω) Ne L)
          (polyanskiyBLERLinear (Γcc ω) Nc L) ∂μ ∧
      ∫ ω, cuTotalBLER (polyanskiyBLERLinear (Γce ω) Ne L)
          (polyanskiyBLERLinear (Γcc ω) Nc L) ∂μ ≤
        ∫ ω, polyanskiyBLERLinear (Γcc ω) Nc L ∂μ +
          ∫ ω, polyanskiyBLERLinear (Γce ω) Ne L ∂μ := by
  have hmce : Measurable (fun ω ↦ polyanskiyBLERLinear (Γce ω) Ne L) :=
    (measurable_polyanskiyBLERLinear Ne L).comp hce
  have hmcc : Measurable (fun ω ↦ polyanskiyBLERLinear (Γcc ω) Nc L) :=
    (measurable_polyanskiyBLERLinear Nc L).comp hcc
  have hce_int : Integrable (fun ω ↦ polyanskiyBLERLinear (Γce ω) Ne L) μ := by
    refine Integrable.of_bound hmce.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (polyanskiyBLERLinear_nonneg _ _ _)]
    exact polyanskiyBLERLinear_le_one _ _ _
  have hcc_int : Integrable (fun ω ↦ polyanskiyBLERLinear (Γcc ω) Nc L) μ := by
    refine Integrable.of_bound hmcc.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (polyanskiyBLERLinear_nonneg _ _ _)]
    exact polyanskiyBLERLinear_le_one _ _ _
  have hprod_int : Integrable
      (fun ω ↦ polyanskiyBLERLinear (Γcc ω) Nc L * polyanskiyBLERLinear (Γce ω) Ne L) μ := by
    refine Integrable.of_bound (hmcc.mul hmce).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg
      (mul_nonneg (polyanskiyBLERLinear_nonneg _ _ _) (polyanskiyBLERLinear_nonneg _ _ _))]
    exact (mul_le_mul_of_nonneg_right (polyanskiyBLERLinear_le_one _ _ _)
      (polyanskiyBLERLinear_nonneg _ _ _)).trans
      ((one_mul _).le.trans (polyanskiyBLERLinear_le_one _ _ _))
  refine ⟨?_, ?_⟩
  · exact max_le_integral_cuTotalBLER hce_int hcc_int
      (ae_of_all _ fun ω ↦ polyanskiyBLERLinear_nonneg _ _ _)
      (ae_of_all _ fun ω ↦ polyanskiyBLERLinear_le_one _ _ _)
      (ae_of_all _ fun ω ↦ polyanskiyBLERLinear_nonneg _ _ _)
      (ae_of_all _ fun ω ↦ polyanskiyBLERLinear_le_one _ _ _)
  · exact integral_cuTotalBLER_le_add hce_int hcc_int hprod_int
      (ae_of_all _ fun ω ↦ polyanskiyBLERLinear_nonneg _ _ _)
      (ae_of_all _ fun ω ↦ polyanskiyBLERLinear_nonneg _ _ _)

end Papers.arxiv_2310_14251

end
