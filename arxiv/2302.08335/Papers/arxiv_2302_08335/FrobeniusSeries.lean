module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. W. Collins, C. L. Hall, S. J. Hogan,
   "The rocking can: a reduced equation of motion and a matched asymptotic solution",
   arXiv:2302.08335v1, https://arxiv.org/abs/2302.08335v1, DOI: https://doi.org/10.1137/23m1551031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2302_08335.Frictionless

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Frobenius Series Reduction and Small-$\phi$ Expansions of the Rocking Can

Formalizes the Section 4.1 closed $(\Psi, \Theta)$ subsystem and Frobenius second-order ODE,
the Section 4.2 indicial equation and truncated small-$\phi$ Frobenius series expansions with
Appendix A coefficients, and counterexamples to printed Section 4.2 / Appendix A discrepancies on
`RockingCan.benchmarkCan` for `arXiv:2302.08335v1` (Collins, Hall, and Hogan).

## Main declarations

* `Papers.arxiv_2302_08335.isBigO_pow_nhdsGT`, `isBigO_pow_mul_log_one_nhdsGT`,
  `cot_sub_inv_add_third_isBigO`, `trig_div_pow_isBigO`.
* `Papers.arxiv_2302_08335.RockingCan.closedPsiRHS`, `closedThetaRHS`, `frobODE`, `frobODEℂ`,
  `closed_subsystem_iff_nondim`, `frobODE_of_closed_subsystem`, and
  `closed_subsystem_of_frobODE`.
* `Papers.arxiv_2302_08335.indicialPoly`, `indicialPoly_roots_iff`,
  `RockingCan.psi0Trunc`, `psiM2LogCoeff`, `psiM2Trunc`, `Psi00`, `PsiL0`, `PsiL1`, `Theta00`,
  `ThetaL0`, `ThetaL1`, `psiSeriesTrunc`, `thetaSeriesTrunc`, `frobODE_psi0Trunc_isBigO`,
  `frobODE_psiM2Trunc_isBigO`, and `closedPsiRHS_seriesTrunc_isBigO`.
* `Papers.arxiv_2302_08335.printed_theta00_ne_benchmark`, `printed_psiL0_ne_benchmark`,
  `thetaSeriesTrunc_add_psiSeriesTrunc_isBigO_log`, and
  `thetaSeriesTrunc_add_psiSeriesTrunc_not_isBigO_one_benchmark`.

## Source correspondence

* , , ,
  , , , ,
  ,
  (`main.tex`, lines 482–625).
* Appendix A
  (`appendix.tex`, lines 1–11).

## Formalization Notes

* `printed_theta00_ne_benchmark`: `main.tex` line 613 prints `4 c_p + 3` rather than `3 (c_p + 1)`
  (`appendix.tex` line 8), introducing a `B_{-2} / 6` discrepancy.
* `printed_psiL0_ne_benchmark`: `appendix.tex` lines 5–6 omit the overall minus sign on
  `\Psi_{l0}, \Psi_{l1}` (`main.tex` line 604).
* `thetaSeriesTrunc_add_psiSeriesTrunc_not_isBigO_one_benchmark`: `main.tex` line 622 claims
  `\Theta + \Psi = O(1)`, whereas `O(\log \phi)` cancels only when `B_{-2} (h^2 k - 1) = 0`.
-/

public section
noncomputable section

open scoped Asymptotics Topology

namespace Papers.arxiv_2302_08335

section LocalBounds

/-- Taylor bound $|\cos x - (1 - x^2/2)| \le x^4/24$. -/
theorem abs_cos_sub_one_add_sq_div_two_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  suffices h : ∀ y : ℝ, 0 ≤ y → |Real.cos y - (1 - y ^ 2 / 2)| ≤ y ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [Real.cos_neg, show (-x) ^ 4 = x ^ 4 by ring] using h (-x) (neg_nonneg.mpr hx)
  intro y hy; let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
    · intro t _
      have hd : HasDerivAt f (-t + t ^ 3 / 6 + Real.sin t) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).add
          ((hasDerivAt_pow 4 t).div_const (24 : ℝ))).sub (Real.hasDerivAt_cos t) using 1
        simp; ring
      exact hd.hasDerivWithinAt
    · intro t ht; linarith [Real.sin_ge_sub_cube (interior_subset ht : 0 ≤ t)]
  have := hf_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy; simp only [f] at this
  rw [abs_le]; constructor <;>
    linarith [Real.one_sub_sq_div_two_le_cos (x := y), Real.cos_zero, pow_nonneg hy 4]

/-- Taylor bound $|\sin x - (x - x^3/6)| \le |x|^5/120$. -/
theorem abs_sin_sub_id_add_cube_div_six_le (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120 := by
  suffices h : ∀ y : ℝ, 0 ≤ y → |Real.sin y - (y - y ^ 3 / 6)| ≤ y ^ 5 / 120 by
    rcases le_total 0 x with hx | hx
    · simpa [abs_of_nonneg hx] using h x hx
    · have hnx := h (-x) (neg_nonneg.mpr hx); rw [Real.sin_neg, abs_le] at hnx
      rw [abs_of_nonpos hx, abs_le]; constructor <;> linarith
  intro y hy; let g : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
    · intro t _
      have hsub : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        convert ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const (6 : ℝ))).add
          ((hasDerivAt_pow 5 t).div_const (120 : ℝ)) using 1; · ext u; simp
        · norm_num; ring
      exact (hsub.sub (Real.hasDerivAt_sin t)).hasDerivWithinAt
    · intro t ht; linarith [(abs_le.mp (abs_cos_sub_one_add_sq_div_two_le t)).2]
  have := hg_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy; simp only [g] at this
  rw [abs_le]; constructor <;> linarith [Real.sin_ge_sub_cube hy, Real.sin_zero, pow_nonneg hy 5]

/-- Power dominance $\phi^m = O(\phi^n)$ as $\phi \to 0^+$ when $n \le m$. -/
theorem isBigO_pow_nhdsGT {m n : ℕ} (hmn : n ≤ m) :
    (fun φ : ℝ ↦ φ ^ m) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ n) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
    fun φ hφ ↦ ?_)
  change |φ ^ m| ≤ 1 * |φ ^ n|
  rw [one_mul, abs_of_pos (pow_pos hφ.1 m), abs_of_pos (pow_pos hφ.1 n)]
  exact pow_le_pow_of_le_one hφ.1.le hφ.2.le hmn

/-- Degree-4 polynomial boundedness $O(1)$ as $\phi \to 0^+$. -/
theorem isBigO_poly4_one_nhdsGT (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    (fun φ : ℝ ↦ a₀ + a₁ * φ + a₂ * φ ^ 2 + a₃ * φ ^ 3 + a₄ * φ ^ 4) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) :=
  have h1 : ∀ k : ℕ, (fun φ : ℝ ↦ φ ^ k) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun k ↦ by
    simpa only [pow_zero] using isBigO_pow_nhdsGT (Nat.zero_le k)
  ((((Asymptotics.isBigO_const_one ℝ a₀ _).add
    (by simpa only [pow_one] using (h1 1).const_mul_left a₁)).add
    ((h1 2).const_mul_left a₂)).add ((h1 3).const_mul_left a₃)).add ((h1 4).const_mul_left a₄)

/-- Logarithmic power bound $\phi^n \log\phi = O(1)$ as $\phi \to 0^+$ for $n > 0$. -/
theorem isBigO_pow_mul_log_one_nhdsGT {n : ℕ} (hn : 0 < n) :
    (fun φ : ℝ ↦ φ ^ n * Real.log φ) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
  ((tendsto_log_mul_rpow_nhdsGT_zero (r := (n : ℝ)) (Nat.cast_pos.mpr hn)).congr'
    (Filter.mem_of_superset self_mem_nhdsWithin fun φ _ ↦ by
      change Real.log φ * φ ^ (n : ℝ) = φ ^ n * Real.log φ
      rw [Real.rpow_natCast, mul_comm])).isBigO_one ℝ

/-- Small-angle cotangent bound $\cot\phi - (\phi^{-1} - \phi/3) = O(\phi^3)$ as
$\phi \to 0^+$. -/
theorem cot_sub_inv_add_third_isBigO :
    (fun φ : ℝ ↦ Real.cot φ - (φ⁻¹ - φ / 3)) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (1 / 6) (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
    fun φ hφ ↦ ?_)
  have hs_ge : (5 / 6 : ℝ) * φ ≤ Real.sin φ := by
    have h2 : φ ^ 3 ≤ φ := by
      simpa using pow_le_pow_of_le_one hφ.1.le hφ.2.le (show 1 ≤ 3 by norm_num)
    linarith [Real.sin_ge_sub_cube hφ.1.le]
  have hs_pos : 0 < Real.sin φ := by nlinarith [hφ.1]
  have hs5 := abs_sin_sub_id_add_cube_div_six_le φ; rw [abs_of_pos hφ.1] at hs5
  have hc := abs_cos_sub_one_add_sq_div_two_le φ
  have h13 : |1 - φ ^ 2 / 3| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hφ.1, hφ.2]
  have hnum : |φ * Real.cos φ - (1 - φ ^ 2 / 3) * Real.sin φ| ≤ (19 / 180 : ℝ) * φ ^ 5 := by
    rw [show φ * Real.cos φ - (1 - φ ^ 2 / 3) * Real.sin φ =
      φ * (Real.cos φ - (1 - φ ^ 2 / 2)) - (1 - φ ^ 2 / 3) * (Real.sin φ - (φ - φ ^ 3 / 6)) -
        φ ^ 5 / 18 by ring]
    have ha : |φ * (Real.cos φ - (1 - φ ^ 2 / 2))| ≤ φ * (φ ^ 4 / 24) := by
      rw [abs_mul, abs_of_pos hφ.1]; exact mul_le_mul_of_nonneg_left hc hφ.1.le
    have hb : |(1 - φ ^ 2 / 3) * (Real.sin φ - (φ - φ ^ 3 / 6))| ≤ 1 * (φ ^ 5 / 120) := by
      rw [abs_mul]; exact mul_le_mul h13 hs5 (abs_nonneg _) zero_le_one
    have h3 : |φ ^ 5 / 18| ≤ φ ^ 5 / 18 := (abs_of_pos (div_pos (pow_pos hφ.1 5) (by norm_num))).le
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha hb)) h3)).trans
      (by linarith)
  change |Real.cot φ - (φ⁻¹ - φ / 3)| ≤ (1 / 6) * |φ ^ 3|
  rw [Real.cot_eq_cos_div_sin, show Real.cos φ / Real.sin φ - (φ⁻¹ - φ / 3) =
    (φ * Real.cos φ - (1 - φ ^ 2 / 3) * Real.sin φ) / (φ * Real.sin φ) by
      field_simp [hφ.1.ne', hs_pos.ne'],
    abs_div, abs_of_pos (mul_pos hφ.1 hs_pos), abs_of_pos (pow_pos hφ.1 3),
    div_le_iff₀ (mul_pos hφ.1 hs_pos)]
  exact hnum.trans (by nlinarith [hs_ge, pow_pos hφ.1 4])

/-- Quotient asymptotic $f(\phi) / \phi^k = O(\phi^m)$ when $|f(\phi)| \le c \phi^{m+k}$. -/
theorem trig_div_pow_isBigO {f : ℝ → ℝ} (c : ℝ) (d k m : ℕ) (hkm : m + k = d)
    (hf : ∀ φ ∈ Set.Ioo (0 : ℝ) 1, |f φ| ≤ φ ^ d * c) :
    (fun φ : ℝ ↦ f φ / φ ^ k) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ m) := by
  refine Asymptotics.IsBigO.of_bound c (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
    fun φ hφ ↦ ?_)
  change |f φ / φ ^ k| ≤ c * |φ ^ m|
  rw [abs_div, abs_of_pos (pow_pos hφ.1 k), abs_of_pos (pow_pos hφ.1 m),
    div_le_iff₀ (pow_pos hφ.1 k), mul_assoc, ← pow_add, hkm, mul_comm]
  exact hf φ hφ

private lemma hasDerivAt_inv_pow {n : ℕ} {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (u ^ n)⁻¹) (-(n : ℝ) * (t ^ (n + 1))⁻¹) t := by
  convert (hasDerivAt_pow n t).inv (pow_ne_zero n ht) using 1
  cases n with | zero => simp | succ m =>
    have hm1 : t ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) ht
    rw [Nat.add_sub_cancel]; field_simp [hm1, ht]; ring

end LocalBounds

/-! ### Closed Subsystem and Frobenius Second-Order ODE -/

namespace RockingCan

section ClosedSubsystemAndFrobenius

variable (can : RockingCan)
/-- Right-hand side of the $\phi$-parametrized $\Psi$-equation $\Psi'(\phi) \sin\phi$. -/
def closedPsiRHS (Ψ Θ φ : ℝ) : ℝ := can.k * can.cP * Θ +
  ((can.k * can.cP - 2) * Real.cos φ - can.h * can.k * Real.sin φ) * Ψ
theorem closedPsiRHS_def (Ψ Θ φ : ℝ) : can.closedPsiRHS Ψ Θ φ = can.k * can.cP * Θ +
    ((can.k * can.cP - 2) * Real.cos φ - can.h * can.k * Real.sin φ) * Ψ := by rfl
/-- Right-hand side of the $\phi$-parametrized $\Theta$-equation $\Theta'(\phi) \sin\phi$. -/
def closedThetaRHS (Ψ Θ φ : ℝ) : ℝ :=
  (-can.k * can.cP * Real.cos φ + can.h * can.k * Real.sin φ) * Θ +
    (-can.k * can.cP * Real.cos φ ^ 2 - can.k * can.aP * Real.sin φ ^ 2 +
      can.h * can.k * Real.sin (2 * φ) + 2) * Ψ
theorem closedThetaRHS_def (Ψ Θ φ : ℝ) : can.closedThetaRHS Ψ Θ φ =
    (-can.k * can.cP * Real.cos φ + can.h * can.k * Real.sin φ) * Θ +
      (-can.k * can.cP * Real.cos φ ^ 2 - can.k * can.aP * Real.sin φ ^ 2 +
        can.h * can.k * Real.sin (2 * φ) + 2) * Ψ := by rfl
/-- Frobenius differential operator
$\Psi'' + 3 \cot\phi\,\Psi' - (\gamma + \beta \cot\phi)\Psi$. -/
def frobODE (Ψ dΨ ddΨ φ : ℝ) : ℝ :=
  ddΨ + 3 * Real.cot φ * dΨ - (can.gamma + can.beta * Real.cot φ) * Ψ
theorem frobODE_def (Ψ dΨ ddΨ φ : ℝ) : can.frobODE Ψ dΨ ddΨ φ =
    ddΨ + 3 * Real.cot φ * dΨ - (can.gamma + can.beta * Real.cot φ) * Ψ := by rfl
/-- Complex-valued Frobenius differential operator evaluated at a real angle $\phi$. -/
def frobODEℂ (Ψ dΨ ddΨ : ℂ) (φ : ℝ) : ℂ :=
  ddΨ + 3 * (Real.cot φ : ℂ) * dΨ - ((can.gamma : ℂ) + (can.beta : ℂ) * (Real.cot φ : ℂ)) * Ψ
theorem frobODEℂ_def (Ψ dΨ ddΨ : ℂ) (φ : ℝ) : can.frobODEℂ Ψ dΨ ddΨ φ = ddΨ +
    3 * (Real.cot φ : ℂ) * dΨ - ((can.gamma : ℂ) + (can.beta : ℂ) * (Real.cot φ : ℂ)) * Ψ := by
  rfl
/-- Equivalence between the time-domain $(\Psi, \Theta)$ equations and the closed
$\phi$-parametrized subsystem when $\Phi \ne 0$. -/
theorem closed_subsystem_iff_nondim {Ψ Θ Φ dΨ_dφ dΘ_dφ φ : ℝ} (hΦ : Φ ≠ 0) :
    (dΨ_dφ * Real.sin φ = can.closedPsiRHS Ψ Θ φ ∧
        dΘ_dφ * Real.sin φ = can.closedThetaRHS Ψ Θ φ) ↔
      ((dΨ_dφ * Φ) * Real.sin φ = can.nondimPsiRHS Ψ Θ Φ φ ∧
        (dΘ_dφ * Φ) * Real.sin φ = can.nondimThetaRHS Ψ Θ Φ φ) := by
  rw [closedPsiRHS_def, closedThetaRHS_def, nondimPsiRHS_def, nondimThetaRHS_def]
  constructor
  · rintro ⟨h1, h2⟩; constructor
    · linear_combination Φ * h1
    · linear_combination Φ * h2
  · rintro ⟨h1, h2⟩; constructor <;> apply mul_left_cancel₀ hΦ
    · linear_combination h1
    · linear_combination h2
/-- Any twice-differentiable solution `(Ψ, Θ)` of the closed subsystem satisfies `frobODE = 0` away
from $\sin\phi = 0$. -/
theorem frobODE_of_closed_subsystem {Ψ Θ : ℝ → ℝ} {φ ddΨ : ℝ} (hsin : Real.sin φ ≠ 0)
    (hΨ : DifferentiableAt ℝ Ψ φ) (hΘ : DifferentiableAt ℝ Θ φ)
    (hddΨ : HasDerivAt (deriv Ψ) ddΨ φ)
    (h1_ev : ∀ᶠ u in 𝓝 φ, deriv Ψ u * Real.sin u = can.closedPsiRHS (Ψ u) (Θ u) u)
    (h2 : deriv Θ φ * Real.sin φ = can.closedThetaRHS (Ψ φ) (Θ φ) φ) :
    can.frobODE (Ψ φ) (deriv Ψ φ) ddΨ φ = 0 := by
  have h1 := h1_ev.self_of_nhds
  have hlhs := hddΨ.mul (Real.hasDerivAt_sin φ)
  have htrig : HasDerivAt (fun u ↦ (can.k * can.cP - 2) * Real.cos u -
      can.h * can.k * Real.sin u)
      (-(can.k * can.cP - 2) * Real.sin φ - can.h * can.k * Real.cos φ) φ := by
    convert ((Real.hasDerivAt_cos φ).const_mul (can.k * can.cP - 2)).sub
      ((Real.hasDerivAt_sin φ).const_mul (can.h * can.k)) using 1; ring
  have hrhs : HasDerivAt (fun u ↦ can.closedPsiRHS (Ψ u) (Θ u) u)
      (can.k * can.cP * deriv Θ φ +
        (-(can.k * can.cP - 2) * Real.sin φ - can.h * can.k * Real.cos φ) * Ψ φ +
        ((can.k * can.cP - 2) * Real.cos φ - can.h * can.k * Real.sin φ) * deriv Ψ φ) φ := by
    convert (hΘ.hasDerivAt.const_mul (can.k * can.cP)).add (htrig.mul hΨ.hasDerivAt) using 1
    · ext u; simp [closedPsiRHS_def]
    · ring
  have hder := (hlhs.congr_of_eventuallyEq (h1_ev.mono fun _ h ↦ h.symm)).unique hrhs
  have hk_kaP : can.k * can.aP * can.cP = can.cP - 1 + can.k * can.h ^ 2 := by
    have := can.k_mul_aP_mul_cP_sub_h_sq; rw [← can.cP_sub_one] at this; linear_combination this
  rw [closedPsiRHS_def] at h1; rw [closedThetaRHS_def, Real.sin_two_mul] at h2
  rw [frobODE_def, Real.cot_eq_cos_div_sin, gamma_def, beta_def]
  have hsc := Real.sin_sq_add_cos_sq φ
  have hgoal : ddΨ * Real.sin φ ^ 2 + 3 * Real.cos φ * Real.sin φ * deriv Ψ φ -
      ((2 + can.k) * Real.sin φ ^ 2 + can.k * can.h * Real.cos φ * Real.sin φ) * Ψ φ = 0 := by
    linear_combination Real.sin φ * hder + can.k * can.cP * h2 +
      (can.k * can.cP * Real.cos φ - can.h * can.k * Real.sin φ) * h1 -
      2 * can.k * can.cP * Ψ φ * hsc - can.k * Ψ φ * Real.sin φ ^ 2 * hk_kaP
  apply mul_right_cancel₀ (pow_ne_zero 2 hsin); rw [zero_mul]; field_simp [hsin]
  linear_combination hgoal
/-- Conversely, recovering $\Theta$ from (4.1a) turns any solution $\Psi$ of `frobODE = 0` into a
solution $(\Psi, \Theta)$ of the full closed subsystem (4.1a–b). -/
theorem closed_subsystem_of_frobODE {Ψ : ℝ → ℝ} {φ ddΨ : ℝ} (hsin : Real.sin φ ≠ 0)
    (hΨ_ev : ∀ᶠ u in 𝓝 φ, DifferentiableAt ℝ Ψ u)
    (hddΨ : HasDerivAt (deriv Ψ) ddΨ φ)
    (hfrob : can.frobODE (Ψ φ) (deriv Ψ φ) ddΨ φ = 0) :
    let Θ := fun u ↦ (deriv Ψ u * Real.sin u -
      ((can.k * can.cP - 2) * Real.cos u - can.h * can.k * Real.sin u) * Ψ u) / (can.k * can.cP)
    DifferentiableAt ℝ Θ φ ∧
      (∀ u, deriv Ψ u * Real.sin u = can.closedPsiRHS (Ψ u) (Θ u) u) ∧
      deriv Θ φ * Real.sin φ = can.closedThetaRHS (Ψ φ) (Θ φ) φ := by
  intro Θ; have hkcP := can.k_mul_cP_pos.ne'; have hΨ := hΨ_ev.self_of_nhds
  have htrig : HasDerivAt (fun u ↦ (can.k * can.cP - 2) * Real.cos u -
      can.h * can.k * Real.sin u)
      (-(can.k * can.cP - 2) * Real.sin φ - can.h * can.k * Real.cos φ) φ := by
    convert ((Real.hasDerivAt_cos φ).const_mul (can.k * can.cP - 2)).sub
      ((Real.hasDerivAt_sin φ).const_mul (can.h * can.k)) using 1; ring
  have hdΘ : HasDerivAt Θ ((ddΨ * Real.sin φ + deriv Ψ φ * Real.cos φ -
        ((-(can.k * can.cP - 2) * Real.sin φ - can.h * can.k * Real.cos φ) * Ψ φ +
          ((can.k * can.cP - 2) * Real.cos φ - can.h * can.k * Real.sin φ) * deriv Ψ φ)) /
        (can.k * can.cP)) φ :=
    ((hddΨ.mul (Real.hasDerivAt_sin φ)).sub (htrig.mul hΨ.hasDerivAt)).div_const (can.k * can.cP)
  refine ⟨hdΘ.differentiableAt, fun u ↦ ?_, ?_⟩
  · dsimp only [Θ]; rw [closedPsiRHS_def, mul_div_cancel₀ _ hkcP]; ring
  · rw [hdΘ.deriv, closedThetaRHS_def, Real.sin_two_mul]
    rw [frobODE_def, Real.cot_eq_cos_div_sin, gamma_def, beta_def] at hfrob
    have hsc := Real.sin_sq_add_cos_sq φ
    have hk_kaP : can.k * can.aP * can.cP = can.cP - 1 + can.k * can.h ^ 2 := by
      have := can.k_mul_aP_mul_cP_sub_h_sq; rw [← can.cP_sub_one] at this; linear_combination this
    have hfrob_s2 : ddΨ * Real.sin φ ^ 2 + 3 * Real.cos φ * Real.sin φ * deriv Ψ φ -
        ((2 + can.k) * Real.sin φ ^ 2 + can.k * can.h * Real.cos φ * Real.sin φ) * Ψ φ = 0 := by
      have := congr_arg (· * Real.sin φ ^ 2) hfrob; rw [zero_mul] at this
      field_simp [hsin] at this; linear_combination this
    apply mul_left_cancel₀ hkcP; dsimp only [Θ]
    have hk0 := can.k_pos.ne'; have hcP0 := can.cP_pos.ne'
    field_simp [hk0, hcP0]
    linear_combination hfrob_s2 + can.k * Ψ φ * Real.sin φ ^ 2 * hk_kaP +
      2 * can.k * can.cP * Ψ φ * hsc

end ClosedSubsystemAndFrobenius

end RockingCan

section FrobeniusSeriesSection

/-- Indicial polynomial $r (r + 2)$ of the regular singular Frobenius ODE at $\phi = 0$. -/
def indicialPoly (r : ℝ) : ℝ := r * (r + 2)
theorem indicialPoly_def (r : ℝ) : indicialPoly r = r * (r + 2) := by rfl
/-- The indicial equation $r (r + 2) = 0$ has roots $r = 0$ and $r = -2$. -/
theorem indicialPoly_roots_iff (r : ℝ) : indicialPoly r = 0 ↔ r = 0 ∨ r = -2 := by
  rw [indicialPoly_def, mul_eq_zero, add_eq_zero_iff_eq_neg]

namespace RockingCan

variable (can : RockingCan)
/-- Normalized Frobenius series truncation $\Psi_0(\phi)$ for $r = 0$ up to $\phi^3$. -/
def psi0Trunc (φ : ℝ) : ℝ :=
  1 + (can.beta / 3) * φ + ((can.beta ^ 2 + 3 * can.gamma) / 24) * φ ^ 2 +
    (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 360) * φ ^ 3
theorem psi0Trunc_def (φ : ℝ) : can.psi0Trunc φ =
    1 + (can.beta / 3) * φ + ((can.beta ^ 2 + 3 * can.gamma) / 24) * φ ^ 2 +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 360) * φ ^ 3 := by rfl
/-- Logarithmic multiplier $-(\beta^2 - \gamma + 2) / 2$ in $\Psi_{-2}$. -/
def psiM2LogCoeff : ℝ := -((can.beta ^ 2 - can.gamma + 2) / 2)
theorem psiM2LogCoeff_def : can.psiM2LogCoeff = -((can.beta ^ 2 - can.gamma + 2) / 2) := by rfl
/-- Frobenius logarithmic-branch truncation $\Psi_{-2}(\phi)$ for $r = -2$ with $q_2 = 0$. -/
def psiM2Trunc (φ : ℝ) : ℝ :=
  can.psiM2LogCoeff * can.psi0Trunc φ * Real.log φ +
    (φ ^ 2)⁻¹ - can.beta * φ⁻¹ -
    (can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9) * φ
theorem psiM2Trunc_def (φ : ℝ) : can.psiM2Trunc φ =
    can.psiM2LogCoeff * can.psi0Trunc φ * Real.log φ +
      (φ ^ 2)⁻¹ - can.beta * φ⁻¹ -
      (can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9) * φ := by rfl
/-- Appendix A constant term $\Psi_{00} = B_0$. -/
def Psi00 (B₀ : ℝ) : ℝ := B₀
theorem Psi00_def (B₀ : ℝ) : Psi00 B₀ = B₀ := by rfl
/-- Appendix A logarithmic constant term $\Psi_{l0} = -B_{-2} ((k h)^2 - k) / 2$ (sign from
(4.12)). -/
def PsiL0 (Bm₂ : ℝ) : ℝ := -Bm₂ * ((can.k * can.h) ^ 2 - can.k) / 2
theorem PsiL0_def (Bm₂ : ℝ) :
    can.PsiL0 Bm₂ = -Bm₂ * ((can.k * can.h) ^ 2 - can.k) / 2 := by rfl
/-- Appendix A logarithmic linear term $\Psi_{l1} = -B_{-2} k h ((k h)^2 - k) / 6$. -/
def PsiL1 (Bm₂ : ℝ) : ℝ := -Bm₂ * can.k * can.h * ((can.k * can.h) ^ 2 - can.k) / 6
theorem PsiL1_def (Bm₂ : ℝ) :
    can.PsiL1 Bm₂ = -Bm₂ * can.k * can.h * ((can.k * can.h) ^ 2 - can.k) / 6 := by rfl
/-- Appendix A constant term $\Theta_{00}$ (using $3(c_p + 1)$). -/
def Theta00 (B₀ Bm₂ : ℝ) : ℝ :=
  ((2 - can.k * can.cP) / (can.k * can.cP)) * B₀ +
    ((3 * can.k * (can.cP + 1) - 4 - 9 * can.h ^ 2 * can.k ^ 2) / (6 * can.k * can.cP)) * Bm₂
theorem Theta00_def (B₀ Bm₂ : ℝ) : can.Theta00 B₀ Bm₂ =
    ((2 - can.k * can.cP) / (can.k * can.cP)) * B₀ +
      ((3 * can.k * (can.cP + 1) - 4 - 9 * can.h ^ 2 * can.k ^ 2) /
        (6 * can.k * can.cP)) * Bm₂ := by rfl
/-- Appendix A logarithmic constant term $\Theta_{l0}$. -/
def ThetaL0 (Bm₂ : ℝ) : ℝ :=
  Bm₂ * (can.h ^ 2 * can.k - 1) / (2 * can.cP) * (can.cP * can.k - 2)
theorem ThetaL0_def (Bm₂ : ℝ) : can.ThetaL0 Bm₂ =
    Bm₂ * (can.h ^ 2 * can.k - 1) / (2 * can.cP) * (can.cP * can.k - 2) := by rfl
/-- Appendix A logarithmic linear term $\Theta_{l1}$. -/
def ThetaL1 (Bm₂ : ℝ) : ℝ :=
  Bm₂ * (can.h ^ 2 * can.k - 1) / (2 * can.cP) * (can.k * can.h * (can.cP * can.k - 6) / 3)
theorem ThetaL1_def (Bm₂ : ℝ) : can.ThetaL1 Bm₂ = Bm₂ * (can.h ^ 2 * can.k - 1) / (2 * can.cP) *
    (can.k * can.h * (can.cP * can.k - 6) / 3) := by rfl
/-- Truncated Frobenius expansion for $\Psi(\phi)$ in (4.14b). -/
def psiSeriesTrunc (B₀ Bm₂ φ : ℝ) : ℝ :=
  Bm₂ / φ ^ 2 - Bm₂ * can.k * can.h / φ + Psi00 B₀ +
    (can.PsiL0 Bm₂ + can.PsiL1 Bm₂ * φ) * Real.log φ
theorem psiSeriesTrunc_def (B₀ Bm₂ φ : ℝ) : can.psiSeriesTrunc B₀ Bm₂ φ =
    Bm₂ / φ ^ 2 - Bm₂ * can.k * can.h / φ + Psi00 B₀ +
      (can.PsiL0 Bm₂ + can.PsiL1 Bm₂ * φ) * Real.log φ := by rfl
/-- Truncated Frobenius expansion for $\Theta(\phi)$ in (4.14a). -/
def thetaSeriesTrunc (B₀ Bm₂ φ : ℝ) : ℝ :=
  -Bm₂ / φ ^ 2 + Bm₂ * can.k * can.h / φ + can.Theta00 B₀ Bm₂ +
    (can.ThetaL0 Bm₂ + can.ThetaL1 Bm₂ * φ) * Real.log φ
theorem thetaSeriesTrunc_def (B₀ Bm₂ φ : ℝ) : can.thetaSeriesTrunc B₀ Bm₂ φ =
    -Bm₂ / φ ^ 2 + Bm₂ * can.k * can.h / φ + can.Theta00 B₀ Bm₂ +
      (can.ThetaL0 Bm₂ + can.ThetaL1 Bm₂ * φ) * Real.log φ := by rfl

private lemma isBigO_psi0Trunc : can.psi0Trunc =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  have h : can.psi0Trunc = (fun φ ↦ 1 + (can.beta / 3) * φ +
      ((can.beta ^ 2 + 3 * can.gamma) / 24) * φ ^ 2 +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 360) * φ ^ 3 + 0 * φ ^ 4) := by
    ext φ; rw [can.psi0Trunc_def]; ring
  rw [h]; exact isBigO_poly4_one_nhdsGT _ _ _ _ _

/-- First and second derivatives of `psi0Trunc`. -/
theorem hasDerivAt_psi0Trunc (φ : ℝ) :
    let dp := can.beta / 3 + ((can.beta ^ 2 + 3 * can.gamma) / 12) * φ +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * φ ^ 2
    let ddp := (can.beta ^ 2 + 3 * can.gamma) / 12 +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 60) * φ
    HasDerivAt can.psi0Trunc dp φ ∧ HasDerivAt (deriv can.psi0Trunc) ddp φ := by
  have hd1 : ∀ t : ℝ, HasDerivAt can.psi0Trunc (can.beta / 3 +
      ((can.beta ^ 2 + 3 * can.gamma) / 12) * t +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * t ^ 2) t := fun t ↦ by
    convert ((((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (can.beta / 3))).add
        ((hasDerivAt_pow 2 t).const_mul ((can.beta ^ 2 + 3 * can.gamma) / 24))).add
        ((hasDerivAt_pow 3 t).const_mul (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 360)))
      using 1; · ext u; simp [psi0Trunc_def]
    · norm_num; ring
  have hd2 : HasDerivAt (deriv can.psi0Trunc) ((can.beta ^ 2 + 3 * can.gamma) / 12 +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 60) * φ) φ := by
    convert (((hasDerivAt_const φ (can.beta / 3)).add
        ((hasDerivAt_id φ).const_mul ((can.beta ^ 2 + 3 * can.gamma) / 12))).add
        ((hasDerivAt_pow 2 φ).const_mul (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120)))
      using 1; · ext u; exact (hd1 u).deriv
    · norm_num; ring
  exact ⟨hd1 φ, hd2⟩

/-- First and second derivatives of `psiM2Trunc` for $\phi \ne 0$. -/
theorem hasDerivAt_psiM2Trunc {φ : ℝ} (hφ : φ ≠ 0) :
    let dp0 := can.beta / 3 + ((can.beta ^ 2 + 3 * can.gamma) / 12) * φ +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * φ ^ 2
    let ddp0 := (can.beta ^ 2 + 3 * can.gamma) / 12 +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 60) * φ
    let dq := -2 * (φ ^ 3)⁻¹ + can.beta * (φ ^ 2)⁻¹ -
      can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9
    let ddq := 6 * (φ ^ 4)⁻¹ - 2 * can.beta * (φ ^ 3)⁻¹
    HasDerivAt can.psiM2Trunc
      (can.psiM2LogCoeff * (dp0 * Real.log φ + can.psi0Trunc φ * φ⁻¹) + dq) φ ∧
    HasDerivAt (deriv can.psiM2Trunc)
      (can.psiM2LogCoeff * (ddp0 * Real.log φ + 2 * dp0 * φ⁻¹ - can.psi0Trunc φ * (φ ^ 2)⁻¹) +
        ddq) φ := by
  have hd_term : ∀ t ≠ 0, HasDerivAt can.psiM2Trunc (can.psiM2LogCoeff *
      ((can.beta / 3 + ((can.beta ^ 2 + 3 * can.gamma) / 12) * t +
        (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * t ^ 2) * Real.log t +
        can.psi0Trunc t * t⁻¹) +
      (-2 * (t ^ 3)⁻¹ + can.beta * (t ^ 2)⁻¹ -
        can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9)) t := fun t ht ↦ by
    have hlog := (((can.hasDerivAt_psi0Trunc t).1.mul (Real.hasDerivAt_log ht)).const_mul
      can.psiM2LogCoeff)
    have hlin :=
      (hasDerivAt_id t).const_mul (can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9)
    convert ((hlog.add (hasDerivAt_inv_pow (n := 2) ht)).sub
      ((hasDerivAt_inv ht).const_mul can.beta)).sub hlin using 1
    · ext u; simp [psiM2Trunc_def, mul_assoc]
    · norm_num; ring
  refine ⟨hd_term φ hφ, ?_⟩
  have h1 := can.hasDerivAt_psi0Trunc φ
  have hdp_fn : HasDerivAt (fun t ↦ can.beta / 3 + ((can.beta ^ 2 + 3 * can.gamma) / 12) * t +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * t ^ 2)
      ((can.beta ^ 2 + 3 * can.gamma) / 12 +
        (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 60) * φ) φ := by
    convert (((hasDerivAt_const φ (can.beta / 3)).add
        ((hasDerivAt_id φ).const_mul ((can.beta ^ 2 + 3 * can.gamma) / 12))).add
        ((hasDerivAt_pow 2 φ).const_mul (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120)))
      using 1; · ext t; simp
    · norm_num; ring
  have hd_big := (((hdp_fn.mul (Real.hasDerivAt_log hφ)).add
      (h1.1.mul (hasDerivAt_inv hφ))).const_mul can.psiM2LogCoeff).add
    ((((hasDerivAt_inv_pow (n := 3) hφ).const_mul (-2 : ℝ)).add
      ((hasDerivAt_inv_pow (n := 2) hφ).const_mul can.beta)).sub
      (hasDerivAt_const φ (can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9)))
  have h_ev : ∀ᶠ t in 𝓝 φ, deriv can.psiM2Trunc t =
      can.psiM2LogCoeff * ((can.beta / 3 + ((can.beta ^ 2 + 3 * can.gamma) / 12) * t +
        (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * t ^ 2) * Real.log t +
        can.psi0Trunc t * t⁻¹) + (-2 * (t ^ 3)⁻¹ + can.beta * (t ^ 2)⁻¹ -
        can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9) :=
    (eventually_ne_nhds hφ).mono fun t ht ↦ (hd_term t ht).deriv
  convert hd_big.congr_of_eventuallyEq h_ev using 1; field_simp [hφ]; ring
/-- The $r = 0$ Frobenius polynomial `psi0Trunc` solves `frobODE = 0` up to $O(\phi^2)$ as
$\phi \to 0^+$. -/
theorem frobODE_psi0Trunc_isBigO :
    (fun φ ↦ can.frobODE (can.psi0Trunc φ) (deriv can.psi0Trunc φ)
      (deriv (deriv can.psi0Trunc) φ) φ) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 2) := by
  let dp (φ : ℝ) := can.beta / 3 + ((can.beta ^ 2 + 3 * can.gamma) / 12) * φ +
    (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * φ ^ 2
  have h_ev : (fun φ ↦ can.frobODE (can.psi0Trunc φ) (deriv can.psi0Trunc φ)
      (deriv (deriv can.psi0Trunc) φ) φ) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun φ ↦ (3 * dp φ - can.beta * can.psi0Trunc φ) * (Real.cot φ - (φ⁻¹ - φ / 3)) +
        ((-can.beta ^ 4 / 360 - 13 * can.beta ^ 2 * can.gamma / 180 + can.beta ^ 2 / 36 -
            can.gamma ^ 2 / 8 - can.gamma / 4) * φ ^ 2 +
          (-can.beta ^ 3 * can.gamma / 360 + can.beta ^ 3 / 180 -
            11 * can.beta * can.gamma ^ 2 / 360 - can.beta * can.gamma / 20) * φ ^ 3 +
          (can.beta ^ 4 / 1080 + 11 * can.beta ^ 2 * can.gamma / 1080) * φ ^ 4)) := by
    refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
    change can.frobODE (can.psi0Trunc φ) (deriv can.psi0Trunc φ)
        (deriv (deriv can.psi0Trunc) φ) φ = _
    have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ); have h1 := can.hasDerivAt_psi0Trunc φ
    dsimp only [dp]; rw [frobODE_def, h1.1.deriv, h1.2.deriv, psi0Trunc_def]
    field_simp [hφ0]; ring
  refine Asymptotics.IsBigO.congr' ?_ h_ev.symm (Filter.EventuallyEq.refl _ _)
  have hdp : dp =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    simpa only [dp, zero_mul, add_zero] using isBigO_poly4_one_nhdsGT (can.beta / 3)
      ((can.beta ^ 2 + 3 * can.gamma) / 12) (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) 0 0
  have htrig := (((hdp.const_mul_left 3).sub
    (can.isBigO_psi0Trunc.const_mul_left can.beta)).mul cot_sub_inv_add_third_isBigO).trans
    (by simpa only [one_mul] using isBigO_pow_nhdsGT (m := 3) (n := 2) (by norm_num))
  exact htrig.add ((((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 2) _).const_mul_left _).add
      ((isBigO_pow_nhdsGT (by norm_num)).const_mul_left _)).add
      ((isBigO_pow_nhdsGT (by norm_num)).const_mul_left _))
/-- The logarithmic Frobenius truncation `psiM2Trunc` satisfies `frobODE = O(1)` as $\phi \to 0^+$.
-/
theorem frobODE_psiM2Trunc_isBigO :
    (fun φ ↦ can.frobODE (can.psiM2Trunc φ) (deriv can.psiM2Trunc φ)
      (deriv (deriv can.psiM2Trunc) φ) φ) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  let R := can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9
  let P (φ : ℝ) : ℝ := -6 + 2 * can.beta * φ +
    (3 * can.psiM2LogCoeff * can.psi0Trunc φ + can.beta ^ 2) * φ ^ 2 +
    (-3 * R) * φ ^ 3 + (can.beta * R) * φ ^ 4
  let Q (φ : ℝ) : ℝ :=
    (-25 * can.beta ^ 4 / 72 + 11 * can.beta ^ 2 * can.gamma / 36 -
        3 * can.beta ^ 2 / 4 + 3 * can.gamma ^ 2 / 8 - 5 * can.gamma / 4 + 1) +
      (-can.beta ^ 5 / 90 - can.beta ^ 3 * can.gamma / 3 - 7 * can.beta ^ 3 / 90 +
        61 * can.beta * can.gamma ^ 2 / 90 - 47 * can.beta * can.gamma / 90 - can.beta / 3) * φ +
      (41 * can.beta ^ 4 / 432 - 31 * can.beta ^ 2 * can.gamma / 216 +
        19 * can.beta ^ 2 / 72 - can.gamma ^ 2 / 16 + can.gamma / 8) * φ ^ 2 +
      (can.beta ^ 5 / 720 + can.beta ^ 3 * can.gamma / 72 + can.beta ^ 3 / 360 -
        11 * can.beta * can.gamma ^ 2 / 720 + 11 * can.beta * can.gamma / 360) * φ ^ 3
  have h_ev : (fun φ ↦ can.frobODE (can.psiM2Trunc φ) (deriv can.psiM2Trunc φ)
      (deriv (deriv can.psiM2Trunc) φ) φ) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun φ ↦ can.psiM2LogCoeff * can.frobODE (can.psi0Trunc φ) (deriv can.psi0Trunc φ)
          (deriv (deriv can.psi0Trunc) φ) φ * Real.log φ +
        P φ * ((Real.cot φ - (φ⁻¹ - φ / 3)) / φ ^ 3) + Q φ) := by
    refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
    change can.frobODE (can.psiM2Trunc φ) (deriv can.psiM2Trunc φ)
        (deriv (deriv can.psiM2Trunc) φ) φ = _
    have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ)
    have h0 := can.hasDerivAt_psi0Trunc φ; have hm := can.hasDerivAt_psiM2Trunc hφ0
    dsimp only [P, Q, R]; rw [frobODE_def, frobODE_def, h0.1.deriv, h0.2.deriv, hm.1.deriv,
      hm.2.deriv, psiM2Trunc_def, psiM2LogCoeff_def, psi0Trunc_def]; field_simp [hφ0]; ring
  refine Asymptotics.IsBigO.congr' ?_ h_ev.symm (Filter.EventuallyEq.refl _ _)
  have hlog : (fun φ ↦ can.psiM2LogCoeff * can.frobODE (can.psi0Trunc φ) (deriv can.psi0Trunc φ)
      (deriv (deriv can.psi0Trunc) φ) φ * Real.log φ) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    have hmul := (can.frobODE_psi0Trunc_isBigO.mul (Asymptotics.isBigO_refl Real.log _)).trans
      (isBigO_pow_mul_log_one_nhdsGT (n := 2) (by norm_num))
    simpa only [mul_assoc] using hmul.const_mul_left can.psiM2LogCoeff
  have hP : P =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    have h1 : ∀ k : ℕ, (fun φ : ℝ ↦ φ ^ k) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := fun k ↦ by
      simpa only [pow_zero] using isBigO_pow_nhdsGT (Nat.zero_le k)
    have h2 : (fun φ ↦ (3 * can.psiM2LogCoeff * can.psi0Trunc φ + can.beta ^ 2) * φ ^ 2) =O[𝓝[>]
        (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
      simpa only [mul_one] using (((can.isBigO_psi0Trunc.const_mul_left _).add
        (Asymptotics.isBigO_const_one ℝ _ _)).mul (h1 2))
    exact ((((Asymptotics.isBigO_const_one ℝ (-6 : ℝ) _).add
      (by simpa only [pow_one] using (h1 1).const_mul_left _)).add
      h2).add ((h1 3).const_mul_left _)).add ((h1 4).const_mul_left _)
  have hcot_inv : (fun φ : ℝ ↦ (Real.cot φ - (φ⁻¹ - φ / 3)) / φ ^ 3) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) := by
    obtain ⟨c, hc⟩ := cot_sub_inv_add_third_isBigO.bound
    refine Asymptotics.IsBigO.of_bound c (Filter.mem_of_superset (Filter.inter_mem hc
      self_mem_nhdsWithin) fun φ hφ ↦ ?_)
    have h1 : |Real.cot φ - (φ⁻¹ - φ / 3)| ≤ c * |φ ^ 3| := by
      simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hφ.1
    change |(Real.cot φ - (φ⁻¹ - φ / 3)) / φ ^ 3| ≤ c * |(1 : ℝ)|
    rw [abs_div, abs_one, mul_one,
      div_le_iff₀ (abs_pos.mpr (pow_ne_zero 3 (ne_of_gt (Set.mem_Ioi.mp hφ.2))))]; exact h1
  have hQ : Q =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    simpa only [Q, zero_mul, add_zero] using isBigO_poly4_one_nhdsGT _ _ _ _ 0
  exact (hlog.add (by simpa only [one_mul] using hP.mul hcot_inv)).add hQ
/-- The truncated series pair `(psiSeriesTrunc, thetaSeriesTrunc)` solves (4.1a) up to $O(\phi)$
as $\phi \to 0^+$. -/
theorem closedPsiRHS_seriesTrunc_isBigO (B₀ Bm₂ : ℝ) :
    (fun φ ↦ deriv (can.psiSeriesTrunc B₀ Bm₂) φ * Real.sin φ -
      can.closedPsiRHS (can.psiSeriesTrunc B₀ Bm₂ φ) (can.thetaSeriesTrunc B₀ Bm₂ φ) φ)
      =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
  have hd_psi : ∀ φ ≠ 0, HasDerivAt (can.psiSeriesTrunc B₀ Bm₂)
      (-2 * Bm₂ * (φ ^ 3)⁻¹ + Bm₂ * can.k * can.h * (φ ^ 2)⁻¹ + can.PsiL1 Bm₂ * Real.log φ +
        (can.PsiL0 Bm₂ + can.PsiL1 Bm₂ * φ) * φ⁻¹) φ := fun φ hφ ↦ by
    have hlin : HasDerivAt (fun u ↦ can.PsiL0 Bm₂ + can.PsiL1 Bm₂ * u) (can.PsiL1 Bm₂) φ := by
      convert (hasDerivAt_const φ (can.PsiL0 Bm₂)).add
        ((hasDerivAt_id φ).const_mul (can.PsiL1 Bm₂)) using 1; · ext y; simp
      · simp
    convert ((((hasDerivAt_inv_pow (n := 2) hφ).const_mul Bm₂).sub
      ((hasDerivAt_inv hφ).const_mul (Bm₂ * can.k * can.h))).add
      (hasDerivAt_const φ (Psi00 B₀))).add (hlin.mul (Real.hasDerivAt_log hφ)) using 1
    · ext y; simp [psiSeriesTrunc_def, div_eq_mul_inv]
    · norm_num; ring
  let dΨ (φ : ℝ) : ℝ := -2 * Bm₂ * (φ ^ 3)⁻¹ + Bm₂ * can.k * can.h * (φ ^ 2)⁻¹ +
    can.PsiL1 Bm₂ * Real.log φ + (can.PsiL0 Bm₂ + can.PsiL1 Bm₂ * φ) * φ⁻¹
  let remAlg (φ : ℝ) : ℝ := dΨ φ * (φ - φ ^ 3 / 6) -
    (can.k * can.cP * can.thetaSeriesTrunc B₀ Bm₂ φ + ((can.k * can.cP - 2) * (1 - φ ^ 2 / 2) -
      can.h * can.k * (φ - φ ^ 3 / 6)) * can.psiSeriesTrunc B₀ Bm₂ φ)
  have h_ev : (fun φ ↦ deriv (can.psiSeriesTrunc B₀ Bm₂) φ * Real.sin φ -
      can.closedPsiRHS (can.psiSeriesTrunc B₀ Bm₂ φ) (can.thetaSeriesTrunc B₀ Bm₂ φ) φ)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun φ ↦ (dΨ φ * φ ^ 3) * ((Real.sin φ - (φ - φ ^ 3 / 6)) / φ ^ 3) -
        ((can.k * can.cP - 2) * (can.psiSeriesTrunc B₀ Bm₂ φ * φ ^ 2)) *
          ((Real.cos φ - (1 - φ ^ 2 / 2)) / φ ^ 2) +
        can.h * can.k * (can.psiSeriesTrunc B₀ Bm₂ φ * φ ^ 2) *
          ((Real.sin φ - (φ - φ ^ 3 / 6)) / φ ^ 2) + remAlg φ) := by
    refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
    change deriv (can.psiSeriesTrunc B₀ Bm₂) φ * Real.sin φ - _ = _
    have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ)
    rw [(hd_psi φ hφ0).deriv, closedPsiRHS_def]; dsimp only [remAlg, dΨ]; field_simp [hφ0]; ring
  refine Asymptotics.IsBigO.congr' ?_ h_ev.symm (Filter.EventuallyEq.refl _ _)
  have hdΨ3 : (fun φ ↦ dΨ φ * φ ^ 3) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    have hev : (fun φ ↦ dΨ φ * φ ^ 3) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun φ ↦ -2 * Bm₂ + Bm₂ * can.k * can.h * φ + can.PsiL0 Bm₂ * φ ^ 2 +
          can.PsiL1 Bm₂ * φ ^ 3 + 0 * φ ^ 4 + can.PsiL1 Bm₂ * (φ ^ 3 * Real.log φ)) := by
      refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
      change dΨ φ * φ ^ 3 = _
      have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ); dsimp only [dΨ]; field_simp [hφ0]; ring
    exact Asymptotics.IsBigO.congr' ((isBigO_poly4_one_nhdsGT _ _ _ _ 0).add
      ((isBigO_pow_mul_log_one_nhdsGT (n := 3) (by norm_num)).const_mul_left _))
      hev.symm (Filter.EventuallyEq.refl _ _)
  have hpsi2 : (fun φ ↦ can.psiSeriesTrunc B₀ Bm₂ φ * φ ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) := by
    have hev : (fun φ ↦ can.psiSeriesTrunc B₀ Bm₂ φ * φ ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun φ ↦ Bm₂ + (-Bm₂ * can.k * can.h) * φ + Psi00 B₀ * φ ^ 2 + 0 * φ ^ 3 + 0 * φ ^ 4 +
          can.PsiL0 Bm₂ * (φ ^ 2 * Real.log φ) + can.PsiL1 Bm₂ * (φ ^ 3 * Real.log φ)) := by
      refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
      change can.psiSeriesTrunc B₀ Bm₂ φ * φ ^ 2 = _
      have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ); rw [psiSeriesTrunc_def]; field_simp [hφ0]; ring
    exact Asymptotics.IsBigO.congr' (((isBigO_poly4_one_nhdsGT _ _ _ 0 0).add
      ((isBigO_pow_mul_log_one_nhdsGT (n := 2) (by norm_num)).const_mul_left _)).add
      ((isBigO_pow_mul_log_one_nhdsGT (n := 3) (by norm_num)).const_mul_left _))
      hev.symm (Filter.EventuallyEq.refl _ _)
  have hrem : remAlg =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
    let c₁ := B₀ * can.h * can.k - Bm₂ * can.cP * can.h * can.k ^ 2 / 2 -
      Bm₂ * can.h ^ 3 * can.k ^ 3 / 6 + Bm₂ * can.h * can.k ^ 2 / 6 + 2 * Bm₂ * can.h * can.k / 3
    let c₂ := B₀ * can.cP * can.k / 2 - B₀ + Bm₂ * can.h ^ 2 * can.k ^ 2 / 4 - Bm₂ * can.k / 12
    let c₃ := -B₀ * can.h * can.k / 6 + Bm₂ * can.h ^ 3 * can.k ^ 3 / 36 -
      Bm₂ * can.h * can.k ^ 2 / 36
    let l₁ := -Bm₂ * can.cP * can.h ^ 2 * can.k ^ 3 / 4 + Bm₂ * can.cP * can.k ^ 2 / 4 -
      Bm₂ * can.h ^ 4 * can.k ^ 4 / 6 + Bm₂ * can.h ^ 2 * can.k ^ 3 / 6 +
      Bm₂ * can.h ^ 2 * can.k ^ 2 / 2 - Bm₂ * can.k / 2
    let l₂ := -Bm₂ * can.cP * can.h ^ 3 * can.k ^ 4 / 12 + Bm₂ * can.cP * can.h * can.k ^ 3 / 12 +
      5 * Bm₂ * can.h ^ 3 * can.k ^ 3 / 18 - 5 * Bm₂ * can.h * can.k ^ 2 / 18
    let l₃ := Bm₂ * can.h ^ 4 * can.k ^ 4 / 36 - Bm₂ * can.h ^ 2 * can.k ^ 3 / 36
    have hev : remAlg =ᶠ[𝓝[>] (0 : ℝ)] (fun φ ↦ (c₁ * φ + c₂ * φ ^ 2 + c₃ * φ ^ 3) +
        (l₁ * (φ ^ 2 * Real.log φ) + l₂ * (φ ^ 3 * Real.log φ) +
          l₃ * (φ ^ 4 * Real.log φ))) := by
      refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
      change remAlg φ = _; have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ)
      have hkcP := can.k_mul_cP_pos.ne'; have hcP := can.cP_pos.ne'; have hk := can.k_pos.ne'
      dsimp only [remAlg, dΨ, c₁, c₂, c₃, l₁, l₂, l₃]
      rw [psiSeriesTrunc_def, thetaSeriesTrunc_def, Psi00_def, PsiL0_def, PsiL1_def,
        Theta00_def, ThetaL0_def, ThetaL1_def]
      field_simp [hφ0, hkcP, hcP, hk]; ring
    refine Asymptotics.IsBigO.congr' ?_ hev.symm (Filter.EventuallyEq.refl _ _)
    have h2 := (isBigO_pow_nhdsGT (m := 2) (n := 1) (by norm_num)).const_mul_left c₂
    have h3 := (isBigO_pow_nhdsGT (m := 3) (n := 1) (by norm_num)).const_mul_left c₃
    simp only [pow_one] at h2 h3
    have hml : ∀ {n : ℕ}, 0 < n →
        (fun φ : ℝ ↦ φ ^ (n + 1) * Real.log φ) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := fun {n} hn ↦ by
      have hm := (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ) (𝓝[>] (0 : ℝ))).mul
        (isBigO_pow_mul_log_one_nhdsGT hn)
      refine Asymptotics.IsBigO.congr' (by simpa only [mul_one] using hm)
        (Filter.Eventually.of_forall fun φ ↦ ?_) (Filter.EventuallyEq.refl _ _)
      change φ * (φ ^ n * Real.log φ) = φ ^ (n + 1) * Real.log φ; ring
    exact ((((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ) _).const_mul_left c₁).add h2).add h3).add
      ((((hml (by norm_num)).const_mul_left l₁).add
      ((hml (n := 2) (by norm_num)).const_mul_left l₂)).add
      ((hml (n := 3) (by norm_num)).const_mul_left l₃))
  have h21 : (fun φ : ℝ ↦ (1 : ℝ) * φ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
    simpa only [one_mul, pow_one] using isBigO_pow_nhdsGT (m := 2) (n := 1) (by norm_num)
  have h31 : (fun φ : ℝ ↦ (1 : ℝ) * φ ^ 3) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
    simpa only [one_mul, pow_one] using isBigO_pow_nhdsGT (m := 3) (n := 1) (by norm_num)
  have ht1 := (hdΨ3.mul (trig_div_pow_isBigO (1 / 120) 5 3 2 (by norm_num) fun φ hφ ↦ by
    simpa [abs_of_pos hφ.1, div_eq_mul_inv] using abs_sin_sub_id_add_cube_div_six_le φ)).trans h21
  have ht2 := ((hpsi2.const_mul_left (can.k * can.cP - 2)).mul
    (trig_div_pow_isBigO (1 / 24) 4 2 2 (by norm_num) fun φ _ ↦ by
      simpa [div_eq_mul_inv] using abs_cos_sub_one_add_sq_div_two_le φ)).trans h21
  have ht3 := ((hpsi2.const_mul_left (can.h * can.k)).mul
    (trig_div_pow_isBigO (1 / 120) 5 2 3 (by norm_num) fun φ hφ ↦ by
      simpa [abs_of_pos hφ.1, div_eq_mul_inv] using abs_sin_sub_id_add_cube_div_six_le φ)).trans h31
  exact ((ht1.sub ht2).add ht3).add hrem
/-- Exact algebraic identity $\Theta(\phi) + \Psi(\phi) = O(|\log \phi|)$ for the truncated
series (the $\phi^{-2}$ and $\phi^{-1}$ singularities cancel identically, leaving the
$\log\phi$ term proportional to $B_{-2}(h^2 k - 1)$). -/
theorem thetaSeriesTrunc_add_psiSeriesTrunc_isBigO_log (B₀ Bm₂ : ℝ) :
    (fun φ ↦ can.thetaSeriesTrunc B₀ Bm₂ φ + can.psiSeriesTrunc B₀ Bm₂ φ) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ |Real.log φ|) := by
  let c₀ := can.Theta00 B₀ Bm₂ + Psi00 B₀
  let l₀ := can.ThetaL0 Bm₂ + can.PsiL0 Bm₂; let l₁ := can.ThetaL1 Bm₂ + can.PsiL1 Bm₂
  have hev : (fun φ ↦ can.thetaSeriesTrunc B₀ Bm₂ φ + can.psiSeriesTrunc B₀ Bm₂ φ) =ᶠ[𝓝[>]
      (0 : ℝ)] (fun φ ↦ c₀ + l₀ * Real.log φ + l₁ * (φ * Real.log φ)) := by
    refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
    change can.thetaSeriesTrunc B₀ Bm₂ φ + can.psiSeriesTrunc B₀ Bm₂ φ = _
    have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ); dsimp only [c₀, l₀, l₁]
    rw [thetaSeriesTrunc_def, psiSeriesTrunc_def]; field_simp [hφ0]; ring
  refine Asymptotics.IsBigO.congr' ?_ hev.symm (Filter.EventuallyEq.refl _ _)
  have h1log : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ |Real.log φ|) := by
    refine Asymptotics.IsBigO.of_bound 1
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (Real.exp_pos (-1))) fun φ hφ ↦ ?_)
    have hl : Real.log φ ≤ -1 := (Real.log_le_log hφ.1 hφ.2.le).trans_eq (Real.log_exp (-1))
    change |(1 : ℝ)| ≤ 1 * |(|Real.log φ|)|
    rw [abs_one, one_mul, abs_abs, abs_of_neg (by linarith)]; linarith
  have hlog : (fun φ : ℝ ↦ Real.log φ) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ |Real.log φ|) :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun φ ↦ by simp)
  simpa only [pow_one, mul_one] using ((h1log.const_mul_left c₀).add (hlog.const_mul_left l₀)).add
    (((isBigO_pow_mul_log_one_nhdsGT (n := 1) (by norm_num)).trans h1log).const_mul_left l₁)
end RockingCan

/-! ### Section 4.2 / Appendix A Source Notes on `benchmarkCan` -/
/-- On `RockingCan.benchmarkCan` with $B_0 = 0, B_{-2} = 1$, the printed `main.tex` line 613
formula with $4 c_p + 3$ differs from `Theta00` (`appendix.tex` line 8, $3 (c_p + 1)$) by
$1 / 6$. -/
theorem printed_theta00_ne_benchmark :
    let can := RockingCan.benchmarkCan; let B₀ : ℝ := 0; let Bm₂ : ℝ := 1
    let printedTheta00 := (-9 * Bm₂ * can.h ^ 2 * can.k ^ 2 +
      ((4 * can.cP + 3) * Bm₂ - 6 * B₀ * can.cP) * can.k + 12 * B₀ - 4 * Bm₂) /
      (6 * can.k * can.cP)
    printedTheta00 - can.Theta00 B₀ Bm₂ = 1 / 6 ∧ printedTheta00 ≠ can.Theta00 B₀ Bm₂ := by
  intro can B₀ Bm₂ printedTheta00
  have hk := can.k_pos.ne'; have hcP := can.cP_pos.ne'
  have hdiff : printedTheta00 - can.Theta00 B₀ Bm₂ = 1 / 6 := by
    dsimp only [printedTheta00, B₀, Bm₂]; rw [RockingCan.Theta00_def]; field_simp [hk, hcP]; ring
  exact ⟨hdiff, fun h ↦ by linarith⟩
/-- On `RockingCan.benchmarkCan` with $B_{-2} = 1$, `appendix.tex` lines 5–6 (which omit the
overall minus sign) give the opposite nonzero sign from `PsiL0` (`main.tex` line 604). -/
theorem printed_psiL0_ne_benchmark :
    let can := RockingCan.benchmarkCan; let Bm₂ : ℝ := 1
    let printedPsiL0App := Bm₂ * ((can.k * can.h) ^ 2 - can.k) / 2
    printedPsiL0App = -can.PsiL0 Bm₂ ∧ printedPsiL0App ≠ can.PsiL0 Bm₂ := by
  intro can Bm₂ printedPsiL0App
  have heq : printedPsiL0App = -can.PsiL0 Bm₂ := by
    dsimp only [printedPsiL0App]; rw [RockingCan.PsiL0_def]; ring
  have hval : can.PsiL0 Bm₂ ≠ 0 := by
    dsimp only [can, Bm₂]
    rw [RockingCan.PsiL0_def, RockingCan.k_def, RockingCan.aP_def,
      RockingCan.a_def, RockingCan.c_def, RockingCan.h_def]
    simp; norm_num
  exact ⟨heq, fun h ↦ hval (by linarith)⟩
/-- On `RockingCan.benchmarkCan` with $B_0 = 0, B_{-2} = 1$, $\Theta_{\mathrm{trunc}} +
\Psi_{\mathrm{trunc}}$ is NOT $O(1)$ as $\phi \to 0^+$, refuting `main.tex` line 622 when
$B_{-2}(h^2 k - 1) \ne 0$. -/
theorem thetaSeriesTrunc_add_psiSeriesTrunc_not_isBigO_one_benchmark :
    let can := RockingCan.benchmarkCan
    ¬ ((fun φ ↦ can.thetaSeriesTrunc 0 1 φ + can.psiSeriesTrunc 0 1 φ) =O[𝓝[>] (0 : ℝ)]
        (fun _ ↦ (1 : ℝ))) := by
  intro can hO
  let c₀ := can.Theta00 0 1 + RockingCan.Psi00 0
  let l₀ := can.ThetaL0 1 + can.PsiL0 1; let l₁ := can.ThetaL1 1 + can.PsiL1 1
  have hl₀_ne : l₀ ≠ 0 := by
    dsimp only [l₀, can]
    rw [RockingCan.ThetaL0_def, RockingCan.PsiL0_def, RockingCan.k_def, RockingCan.aP_def,
      RockingCan.cP_def, RockingCan.a_def, RockingCan.c_def, RockingCan.h_def]
    simp; norm_num
  have hlog : Real.log =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    have hev : (fun φ : ℝ ↦ l₀ * Real.log φ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun φ ↦ (can.thetaSeriesTrunc 0 1 φ + can.psiSeriesTrunc 0 1 φ) -
          c₀ - l₁ * (φ * Real.log φ)) := by
      refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
      change l₀ * Real.log φ = _; have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ)
      dsimp only [c₀, l₀, l₁]; rw [can.thetaSeriesTrunc_def, can.psiSeriesTrunc_def]
      field_simp [hφ0]; ring
    have hbd := ((hO.sub (Asymptotics.isBigO_const_one ℝ c₀ _)).sub
      ((isBigO_pow_mul_log_one_nhdsGT (n := 1) (by norm_num)).const_mul_left l₁))
    have hbd' := Asymptotics.IsBigO.congr' (by simpa only [pow_one] using hbd) hev.symm
      (Filter.EventuallyEq.refl _ _)
    simpa only [inv_mul_cancel_left₀ hl₀_ne] using hbd'.const_mul_left l₀⁻¹
  obtain ⟨C, hC⟩ := hlog.bound
  obtain ⟨δ, hδ, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hC
  let t := min (Real.exp (-(|C| + 1))) (δ / 2)
  have ht_pos : 0 < t := lt_min (Real.exp_pos _) (half_pos hδ)
  have hle : |Real.log t| ≤ C := by
    have hmem' := hmem ⟨ht_pos, (min_le_right _ _).trans_lt (half_lt_self hδ)⟩
    simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, norm_one, mul_one] using hmem'
  have hlog_le : Real.log t ≤ -(|C| + 1) :=
    (Real.log_le_log ht_pos (min_le_left _ _)).trans_eq (Real.log_exp _)
  rw [abs_of_neg (by linarith [abs_nonneg C])] at hle; linarith [le_abs_self C]
end FrobeniusSeriesSection
end Papers.arxiv_2302_08335
