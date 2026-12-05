module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2309_01702.Polydisc

/-!
# Moment Functions, Kernel Pairs, and Two-Sided Gamma Bounds

This module formalizes Section 2.1 (Notation, Definitions 2.1–2.4, and Proposition 2.6) of
Remy–Suwińska (`arXiv:2309.01702`): open sectors $S_d(\alpha)$ and $S_d(\alpha, R)$, kernel
pairs $(e, E)$ of order $s < 2$, general-order moment functions $m(\lambda)$ of order $s > 0$,
and the analyticity, positivity, and two-sided Gamma growth bounds (`IneqMomentFunction`).

## Main declarations

* `openSectorDir`, `openSectorBounded`, `openSectorDir_zero_eq_openSector`: open sectors
  $S_d(\alpha)$ and $S_d(\alpha, R)$ in direction $d$ with opening $\alpha$.
* `KernelPairLtTwo`, `IsMomentFunction`, `KernelPairLtTwo.isMomentFunction`, `momentSeq`:
  kernel pairs of order $s < 2$, general-order moment functions $m$ of order $s > 0$, and moment
  sequences $(m(j))_{j \ge 0}$.
* `IsMomentFunction.differentiableOn_re_pos`, `IsMomentFunction.continuousOn_re_nonneg`,
  `IsMomentFunction.im_eq_zero_and_re_pos`, `IsMomentFunction.exists_gamma_bounds`: holomorphy on
  $\mathrm{Re}(\lambda) > 0$, continuity on $\mathrm{Re}(\lambda) \ge 0$, positivity on
  $[0, \infty)$, and two-sided Gamma bounds.

## Source correspondence

In `nonlinear_moment_PDE_V11.tex`:
* Notation (lines 147–151): `openSectorDir`, `openSectorBounded`.
* Section 2.1, Definition 2.1, Remark 2.2, Definition 2.3,
  Definition 2.4 (lines 162–209): `KernelPairLtTwo`, `momentSeq`, `IsMomentFunction`.
* Section 2.1, Proposition 2.6 (lines 220–228):
  `IsMomentFunction.differentiableOn_re_pos`, `IsMomentFunction.continuousOn_re_nonneg`,
  `IsMomentFunction.im_eq_zero_and_re_pos`, `IsMomentFunction.exists_gamma_bounds`.

## Formalization Notes

* Line 175 (`\label{defi:kernel-moment}`, item 2(b)) states that $t^{-1} E(t)$ is integrable
  "at zero" in $S_\pi(\pi(2 - s))$; the mathematically intended condition (cf. Balser, *Formal
  Power Series and Linear Systems of Meromorphic Ordinary Differential Equations*, Section 5.5)
  is integrability at infinity (`KernelPairLtTwo.E_integrable_infty`).
* Line 223 expands `\G{j}` as $\Gamma(1 + (s + 1)j)$ via the
  TeX macro `\G`, whereas the order of $m$ in Section 2.1 is $s$ and the sharp bound is
  `c a^j Γ(1 + s j) ≤ m(j) ≤ C A^j Γ(1 + s j)` (`IsMomentFunction.exists_gamma_bounds`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2309_01702

/-! ### Open Sectors in Direction `d` -/

section Sectors

/-- The open sector `S_d(α) = {r * exp(i θ) : r > 0, |θ - d| < α / 2}` in direction `d` with
opening `α`. -/
def openSectorDir (d α : ℝ) : Set ℂ :=
  {z : ℂ | ∃ r : ℝ, 0 < r ∧ ∃ θ : ℝ, |θ - d| < α / 2 ∧
    z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

/-- Definitional unfolding of `openSectorDir`. -/
theorem openSectorDir_def (d α : ℝ) :
    openSectorDir d α =
      {z : ℂ | ∃ r : ℝ, 0 < r ∧ ∃ θ : ℝ, |θ - d| < α / 2 ∧
        z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := by
  rw [openSectorDir]

/-- Membership characterization for `openSectorDir d α`. -/
@[simp, grind =]
theorem mem_openSectorDir_iff {d α : ℝ} {z : ℂ} :
    z ∈ openSectorDir d α ↔
      ∃ r : ℝ, 0 < r ∧ ∃ θ : ℝ, |θ - d| < α / 2 ∧
        z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [openSectorDir_def]
  rfl

/-- The bounded open sector `S_d(α, R) = {z ∈ S_d(α) | ‖z‖ < R}` of radius `R`. -/
def openSectorBounded (d α R : ℝ) : Set ℂ :=
  {z ∈ openSectorDir d α | ‖z‖ < R}

/-- Definitional unfolding of `openSectorBounded`. -/
theorem openSectorBounded_def (d α R : ℝ) :
    openSectorBounded d α R = {z ∈ openSectorDir d α | ‖z‖ < R} := by
  rw [openSectorBounded]

/-- Membership characterization for `openSectorBounded d α R`. -/
@[simp, grind =]
theorem mem_openSectorBounded_iff {d α R : ℝ} {z : ℂ} :
    z ∈ openSectorBounded d α R ↔ z ∈ openSectorDir d α ∧ ‖z‖ < R := by
  rw [openSectorBounded_def]
  rfl

/-- For `α ≤ 2 * π`, `openSectorDir 0 α` coincides with `Complex.openSector (α / 2)`. -/
theorem openSectorDir_zero_eq_openSector {α : ℝ} (hα : α ≤ 2 * Real.pi) :
    openSectorDir 0 α = Complex.openSector (α / 2) := by
  ext z
  simp only [mem_openSectorDir_iff, sub_zero, Complex.mem_openSector_iff]
  constructor
  · rintro ⟨r, hr, θ, hθ, rfl⟩
    have hθ_pi : |θ| < Real.pi := hθ.trans_le (by linarith)
    have hθ_ioo := abs_lt.mp hθ_pi
    have harg_exp : (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨hθ_ioo.1, hθ_ioo.2.le⟩
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _), ?_⟩
    rwa [Complex.arg_real_mul _ hr, harg_exp]
  · rintro ⟨hz0, harg⟩
    exact ⟨‖z‖, norm_pos_iff.mpr hz0, z.arg, harg, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

/-- Any nonzero `z : ℂ` with `|z.arg - d| < α / 2` belongs to `openSectorDir d α`. -/
theorem mem_openSectorDir_of_abs_arg_sub_lt {d α : ℝ} {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg - d| < α / 2) :
    z ∈ openSectorDir d α :=
  mem_openSectorDir_iff.mpr
    ⟨‖z‖, norm_pos_iff.mpr hz, z.arg, harg, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

/-- Every positive real `t > 0` lies in `openSectorDir 0 α` whenever `α > 0`. -/
theorem ofReal_mem_openSectorDir_zero {α t : ℝ} (ht : 0 < t) (hα : 0 < α) :
    (t : ℂ) ∈ openSectorDir 0 α := by
  refine mem_openSectorDir_iff.mpr ⟨t, ht, 0, ?_, ?_⟩
  · simpa using half_pos hα
  · simp

end Sectors

/-! ### Kernel Pairs of Order `< 2` and General-Order Moment Functions -/

section MomentFunctionDefs

/-- A pair `(e, E)` of kernel functions of order `s < 2` together with their associated moment
function `m` normalized by `m(0) = 1`. -/
structure KernelPairLtTwo (s : ℝ) (e E m : ℂ → ℂ) : Prop where
  /-- Positivity of the order `s`. -/
  s_pos : 0 < s
  /-- Upper bound `s < 2`. -/
  s_lt_two : s < 2
  /-- `e` is holomorphic on the open sector `S_0(π s)`. -/
  e_holomorphic : DifferentiableOn ℂ e (openSectorDir 0 (Real.pi * s))
  /-- `e(t) > 0` is strictly positive real for all `t > 0`. -/
  e_pos_real : ∀ t : ℝ, 0 < t → (e t).im = 0 ∧ 0 < (e t).re
  /-- `t⁻¹ * e(t)` is integrable near `0` on `(0, 1)`. -/
  e_integrable_zero : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (e t).re) (Set.Ioo 0 1)
  /-- `e` has `(1 / s)`-exponential decay at infinity on every proper subsector `S_0(π s - ε)`. -/
  e_exp_flat : ∀ ε > 0, ∃ A > 0, ∃ B > 0, ∀ x ∈ openSectorDir 0 (Real.pi * s - ε),
    ‖e x‖ ≤ A * Real.exp (-(‖x‖ / B) ^ (1 / s))
  /-- `E` is entire on `ℂ`. -/
  E_entire : Differentiable ℂ E
  /-- `E` has global exponential growth of order at most `1 / s`. -/
  E_exp_growth : ∃ C > 0, ∃ B > 0, ∀ z : ℂ, ‖E z‖ ≤ C * Real.exp ((‖z‖ / B) ^ (1 / s))
  /-- `z⁻¹ E(z)` is integrable at infinity along every ray in `S_π(π (2 - s))`. -/
  E_integrable_infty : ∀ θ : ℝ, |θ - Real.pi| < Real.pi * (2 - s) / 2 →
    IntegrableOn (fun r : ℝ ↦
      ‖((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
        E ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) (Set.Ioi 1)
  /-- Mellin transform representation `m(z) = ∫_0^∞ t^{z - 1} e(t) dt` for `Re(z) ≥ 0`. -/
  m_mellin : ∀ z : ℂ, 0 ≤ z.re → m z = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * e t
  /-- Normalization `m(0) = 1`. -/
  m_zero : m 0 = 1
  /-- Power series relation `E(z) = ∑_{j ≥ 0} z^j / m(j)`. -/
  E_hasSum : ∀ z : ℂ, HasSum (fun j : ℕ ↦ z ^ j / m j) (E z)

/-- A function `m : ℂ → ℂ` is a moment function of order `s > 0` if there exist `p ∈ ℕ` with
`0 < p` and `s / p < 2` and a kernel pair `(e₀, E₀, m₀)` of order `s / p` such that
`m(z) = m₀(p z)` is the Mellin transform of `e(t) = e₀(t^{1/p}) / p` and `E(z) = ∑ z^j / m(j)`
is entire. -/
def IsMomentFunction (s : ℝ) (m : ℂ → ℂ) : Prop :=
  0 < s ∧ ∃ (p : ℕ) (e₀ E₀ m₀ E : ℂ → ℂ),
    0 < p ∧ s / (p : ℝ) < 2 ∧ KernelPairLtTwo (s / (p : ℝ)) e₀ E₀ m₀ ∧
      Differentiable ℂ E ∧ (∀ z : ℂ, HasSum (fun j : ℕ ↦ z ^ j / m j) (E z)) ∧
      (∀ z : ℂ, 0 ≤ z.re →
        m z = ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (z - 1) * (e₀ ((t ^ (1 / (p : ℝ)) : ℝ) : ℂ) / (p : ℂ))) ∧
      (∀ z : ℂ, 0 ≤ z.re → m z = m₀ ((p : ℂ) * z))

/-- Definitional unfolding of `IsMomentFunction`. -/
theorem isMomentFunction_def (s : ℝ) (m : ℂ → ℂ) :
    IsMomentFunction s m ↔
      0 < s ∧ ∃ (p : ℕ) (e₀ E₀ m₀ E : ℂ → ℂ),
        0 < p ∧ s / (p : ℝ) < 2 ∧ KernelPairLtTwo (s / (p : ℝ)) e₀ E₀ m₀ ∧
          Differentiable ℂ E ∧ (∀ z : ℂ, HasSum (fun j : ℕ ↦ z ^ j / m j) (E z)) ∧
          (∀ z : ℂ, 0 ≤ z.re →
            m z = ∫ t in Set.Ioi (0 : ℝ),
              (t : ℂ) ^ (z - 1) * (e₀ ((t ^ (1 / (p : ℝ)) : ℝ) : ℂ) / (p : ℂ))) ∧
          (∀ z : ℂ, 0 ≤ z.re → m z = m₀ ((p : ℂ) * z)) := by
  rw [IsMomentFunction]

/-- Every moment function attached to a kernel pair of order `s < 2` is a moment function of
order `s` (taking `p = 1`). -/
theorem KernelPairLtTwo.isMomentFunction {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) : IsMomentFunction s m := by
  refine ⟨hk.s_pos, 1, e, E, m, E, Nat.one_pos, ?_, ?_, hk.E_entire, hk.E_hasSum, ?_, ?_⟩
  · simpa using hk.s_lt_two
  · simpa using hk
  · intro z hz
    simpa [Real.rpow_one] using hk.m_mellin z hz
  · intro z _
    simp

/-- The moment sequence `(m(j))_{j ≥ 0}` associated to a moment function `m`, viewed in `ℝ`. -/
def momentSeq (m : ℂ → ℂ) (j : ℕ) : ℝ :=
  (m j).re

/-- Definitional unfolding of `momentSeq`. -/
theorem momentSeq_def (m : ℂ → ℂ) (j : ℕ) : momentSeq m j = (m j).re := by
  rw [momentSeq]

/-- The order `s` of any moment function is strictly positive. -/
theorem IsMomentFunction.s_pos {s : ℝ} {m : ℂ → ℂ} (hm : IsMomentFunction s m) : 0 < s :=
  hm.1

end MomentFunctionDefs

/-! ### Proposition 2.6 (`IneqMomentFunction`): Analyticity, Positivity, and Gamma Bounds -/

section Proposition26

private lemma rpow_mul_exp_neg_rpow_integrableOn_Ioi {p q B : ℝ}
    (hp : 0 < p) (hq : -1 < q) (hB : 0 < B) :
    IntegrableOn (fun t : ℝ ↦ t ^ q * Real.exp (-(t / B) ^ p)) (Set.Ioi 0) := by
  have hBinv : 0 < B⁻¹ ^ p := Real.rpow_pos_of_pos (inv_pos.mpr hB) p
  have hpos : 0 < ∫ t in Set.Ioi (0 : ℝ), t ^ q * Real.exp (-B⁻¹ ^ p * t ^ p) := by
    rw [integral_rpow_mul_exp_neg_mul_rpow hp hq hBinv]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hBinv _) (one_div_pos.mpr hp))
      (Real.Gamma_pos_of_pos (div_pos (by linarith) hp))
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ q * Real.exp (-B⁻¹ ^ p * t ^ p)) (Set.Ioi 0) := by
    by_contra hnot
    rw [integral_undef hnot] at hpos
    exact lt_irrefl 0 hpos
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [div_eq_mul_inv, mul_comm t B⁻¹, Real.mul_rpow (inv_nonneg.mpr hB.le) ht0.le, ← neg_mul]

private lemma rpow_mul_exp_neg_rpow_integrableOn_Ici_one {p q B : ℝ}
    (hp : 0 < p) (hB : 0 < B) :
    IntegrableOn (fun t : ℝ ↦ t ^ q * Real.exp (-(t / B) ^ p)) (Set.Ici 1) := by
  let q' : ℝ := max q 0
  have hq' : -1 < q' := lt_of_lt_of_le (by norm_num) (le_max_right q 0)
  have hint := (rpow_mul_exp_neg_rpow_integrableOn_Ioi hp hq' hB).mono_set
    (Set.Ici_subset_Ioi.mpr zero_lt_one)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ q * Real.exp (-(t / B) ^ p))
      (volume.restrict (Set.Ici 1)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q * Real.exp (-(t / B) ^ p)) (Set.Ici 1) := by
      refine ContinuousOn.mul (fun t ht ↦ ?_) (Continuous.continuousOn (by fun_prop))
      have ht0 : t ≠ 0 := by linarith [mem_Ici.mp ht]
      exact (Real.continuousAt_rpow_const t q (Or.inl ht0)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ici
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht1 : 1 ≤ t := mem_Ici.mp ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left q 0))
    (Real.exp_pos _).le

private lemma KernelPairLtTwo.exists_real_exp_bound {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) :
    ∃ A > 0, ∃ B > 0, ∀ t : ℝ, 0 < t → ‖e t‖ ≤ A * Real.exp (-(t / B) ^ (1 / s)) := by
  have hs0 : 0 < s := hk.s_pos
  have hpi_s : 0 < Real.pi * s := mul_pos Real.pi_pos hs0
  obtain ⟨A, hA, B, hB, hbd⟩ := hk.e_exp_flat (Real.pi * s / 2) (half_pos hpi_s)
  refine ⟨A, hA, B, hB, fun t ht ↦ ?_⟩
  have hsub : Real.pi * s - Real.pi * s / 2 = Real.pi * s / 2 := by ring
  have hmem : (t : ℂ) ∈ openSectorDir 0 (Real.pi * s - Real.pi * s / 2) := by
    rw [hsub]
    exact ofReal_mem_openSectorDir_zero ht (half_pos hpi_s)
  have hnorm : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  simpa only [hnorm] using hbd t hmem

private lemma KernelPairLtTwo.continuousOn_e_Ioi {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) :
    ContinuousOn (fun t : ℝ ↦ e t) (Set.Ioi 0) := by
  have hcont_c : ContinuousOn e (openSectorDir 0 (Real.pi * s)) := hk.e_holomorphic.continuousOn
  have hpi_s : 0 < Real.pi * s := mul_pos Real.pi_pos hk.s_pos
  exact hcont_c.comp Complex.continuous_ofReal.continuousOn fun t ht ↦
    ofReal_mem_openSectorDir_zero (mem_Ioi.mp ht) hpi_s

private lemma KernelPairLtTwo.integrableOn_mellin_bound {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) {M : ℝ} (_hM : 0 ≤ M) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioi 0) ∧
      ∀ z : ℂ, 0 ≤ z.re → z.re ≤ M → ∀ t : ℝ, 0 < t →
        ‖(t : ℂ) ^ (z - 1) * e t‖ ≤ g t := by
  obtain ⟨A, hA, B, hB, he_exp⟩ := hk.exists_real_exp_bound
  have hs0 : 0 < s := hk.s_pos
  let g0 : ℝ → ℝ := Set.indicator (Set.Ioo 0 1) (fun t ↦ t⁻¹ * (e t).re)
  let g1 : ℝ → ℝ := Set.indicator (Set.Ici 1)
    (fun t ↦ A * (t ^ M * Real.exp (-(t / B) ^ (1 / s))))
  refine ⟨fun t ↦ g0 t + g1 t, ?_, ?_⟩
  · have hg0 : IntegrableOn g0 (Set.Ioi 0) :=
      (hk.e_integrable_zero.integrable_indicator measurableSet_Ioo).integrableOn
    have hg1 : IntegrableOn g1 (Set.Ioi 0) := by
      have hbase : IntegrableOn (fun t : ℝ ↦ t ^ M * Real.exp (-(t / B) ^ (1 / s))) (Set.Ici 1) :=
        rpow_mul_exp_neg_rpow_integrableOn_Ici_one (one_div_pos.mpr hs0) hB
      have hbase2 :
          IntegrableOn (fun t : ℝ ↦ A * (t ^ M * Real.exp (-(t / B) ^ (1 / s)))) (Set.Ici 1) :=
        hbase.const_mul A
      exact (hbase2.integrable_indicator measurableSet_Ici).integrableOn
    exact hg0.add hg1
  · intro z hz0 hzM t ht
    have hnorm_cpow : ‖(t : ℂ) ^ (z - 1)‖ = t ^ (z.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    rw [norm_mul, hnorm_cpow]
    rcases lt_or_ge t 1 with ht1 | ht1
    · have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht, ht1⟩
      have hnot : t ∉ Set.Ici (1 : ℝ) := not_le.mpr ht1
      simp only [g0, g1, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
      have he_eq : ‖e t‖ = (e t).re := by
        obtain ⟨him, hre⟩ := hk.e_pos_real t ht
        have he_ofReal : e t = ((e t).re : ℂ) := Complex.ext rfl him
        conv_lhs => rw [he_ofReal]
        rw [Complex.norm_real, Real.norm_of_nonneg hre.le]
      rw [he_eq]
      have hpow_le : t ^ (z.re - 1) ≤ t⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by linarith)
      exact mul_le_mul_of_nonneg_right hpow_le (hk.e_pos_real t ht).2.le
    · have hmem : t ∈ Set.Ici (1 : ℝ) := ht1
      have hnot : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ not_lt.mpr ht1 h.2
      simp only [g0, g1, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]
      have hpow_le : t ^ (z.re - 1) ≤ t ^ M :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      calc t ^ (z.re - 1) * ‖e t‖
          ≤ t ^ M * (A * Real.exp (-(t / B) ^ (1 / s))) :=
            mul_le_mul hpow_le (he_exp t ht) (norm_nonneg _) (Real.rpow_nonneg ht.le _)
        _ = A * (t ^ M * Real.exp (-(t / B) ^ (1 / s))) := by ring

private lemma KernelPairLtTwo.integrableOn_mellin {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * e t) (Set.Ioi 0) := by
  obtain ⟨g, hg_int, hg_bd⟩ := hk.integrableOn_mellin_bound hz
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * e t)
      (volume.restrict (Set.Ioi 0)) := by
    have hcont1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (Set.Ioi 0) := fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t (z - 1)
        (Or.inr (mem_Ioi.mp ht).ne')).continuousWithinAt
    exact (hcont1.mul hk.continuousOn_e_Ioi).aestronglyMeasurable measurableSet_Ioi
  refine hg_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hg_bd z hz le_rfl t (mem_Ioi.mp ht)

private lemma KernelPairLtTwo.im_eq_zero_and_re_pos {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) {x : ℝ} (hx : 0 ≤ x) :
    (m x).im = 0 ∧ 0 < (m x).re := by
  have hx_re : 0 ≤ ((x : ℂ)).re := by simpa using hx
  rw [hk.m_mellin x hx_re]
  let f : ℝ → ℝ := fun t ↦ t ^ (x - 1) * (e t).re
  have heq : EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((x : ℂ) - 1) * e t) (fun t : ℝ ↦ (f t : ℂ))
      (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    obtain ⟨him, _⟩ := hk.e_pos_real t ht0
    have he_c : e t = ((e t).re : ℂ) := Complex.ext rfl him
    have hpow : (t : ℂ) ^ ((x : ℂ) - 1) = ((t ^ (x - 1) : ℝ) : ℂ) := by
      have hcast : ((x : ℂ) - 1) = ((x - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_cpow ht0.le]
    dsimp only [f]
    rw [hpow]
    conv_lhs => rw [he_c]
    rw [← Complex.ofReal_mul]
  have hint_ofReal :
      (∫ t in Set.Ioi (0 : ℝ), (f t : ℂ)) = ((∫ t in Set.Ioi (0 : ℝ), f t : ℝ) : ℂ) := by
    simpa using (integral_ofReal (f := f) (μ := volume.restrict (Set.Ioi (0 : ℝ))) (𝕜 := ℂ))
  rw [setIntegral_congr_fun measurableSet_Ioi heq, hint_ofReal]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have hint_c := hk.integrableOn_mellin hx_re
  have hint_r : IntegrableOn f (Set.Ioi 0) := by
    have h1 := (hint_c.congr_fun heq measurableSet_Ioi).re
    simpa [f] using h1
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    exact mul_nonneg (Real.rpow_nonneg ht0.le _) (hk.e_pos_real t ht0).2.le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint_r]
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support f ∩ Set.Ioi 0 := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    refine ⟨?_, ht⟩
    simp only [Function.mem_support, ne_eq, f]
    exact mul_ne_zero (Real.rpow_pos_of_pos ht0 _).ne' (hk.e_pos_real t ht0).2.ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma KernelPairLtTwo.continuousOn_re_nonneg {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) :
    ContinuousOn m {z : ℂ | 0 ≤ z.re} := by
  intro z₀ hz₀
  let S : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ z₀.re + 1}
  have hz₀_mem : z₀ ∈ S := ⟨hz₀, by linarith⟩
  have hnhds : S ∈ 𝓝[{z : ℂ | 0 ≤ z.re}] z₀ := by
    rw [mem_nhdsWithin]
    refine ⟨{z : ℂ | z.re < z₀.re + 1}, isOpen_lt Complex.continuous_re continuous_const,
      by simp, fun z hz ↦ ⟨hz.2, hz.1.le⟩⟩
  obtain ⟨g, hg_int, hg_bd⟩ := hk.integrableOn_mellin_bound (M := z₀.re + 1)
    (by linarith [show 0 ≤ z₀.re from hz₀])
  have hcont_S : ContinuousOn (fun z : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * e t) S := by
    refine continuousOn_of_dominated
      (fun z hz ↦ (hk.integrableOn_mellin hz.1).aestronglyMeasurable)
      (fun z hz ↦ ?_) hg_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hg_bd z hz.1 hz.2 t (mem_Ioi.mp ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have h1 : Continuous (fun z : ℂ ↦ (t : ℂ) ^ (z - 1) * e t) :=
        continuous_iff_continuousAt.mpr fun z ↦
          let hc1 : ContinuousAt (fun y : ℂ ↦ (t : ℂ) ^ y) (z - 1) :=
            (Complex.hasStrictDerivAt_const_cpow (y := z - 1)
              (Or.inl (Complex.ofReal_ne_zero.mpr ht0.ne'))).hasDerivAt.continuousAt
          let hc2 : ContinuousAt (fun w : ℂ ↦ w - (1 : ℂ)) z :=
            continuousAt_id.sub continuousAt_const
          (hc1.comp (f := fun w : ℂ ↦ w - (1 : ℂ)) (x := z) hc2).mul_const _
      exact h1.continuousOn
  have hcont_at : ContinuousWithinAt (fun z : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * e t)
      {z : ℂ | 0 ≤ z.re} z₀ :=
    (hcont_S z₀ hz₀_mem).mono_of_mem_nhdsWithin hnhds
  refine hcont_at.congr (fun z hz ↦ hk.m_mellin z hz) (hk.m_mellin z₀ hz₀)

private lemma abs_log_mul_rpow_le_Ioc {t δ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hδ : 0 < δ) :
    |Real.log t| * t ^ (δ - 1) ≤ (2 / δ) * t ^ (δ / 2 - 1) := by
  have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  have habs : |Real.log t| = -(Real.log t) := abs_of_nonpos hlog_neg
  have h1 : -(Real.log t) ≤ (2 / δ) * t ^ (-(δ / 2)) := by
    have hpos : 0 < t ^ (-(δ / 2)) := Real.rpow_pos_of_pos ht0 _
    have hlog_pow : Real.log (t ^ (-(δ / 2))) = -(δ / 2) * Real.log t :=
      Real.log_rpow ht0 _
    have hadd : -(δ / 2) * Real.log t ≤ t ^ (-(δ / 2)) := by
      have hle := (le_add_of_nonneg_right zero_le_one (a := Real.log (t ^ (-(δ / 2))))).trans
        (Real.add_one_le_exp (Real.log (t ^ (-(δ / 2)))))
      rwa [Real.exp_log hpos, hlog_pow] at hle
    have hmul := mul_le_mul_of_nonneg_left hadd (by positivity : 0 ≤ 2 / δ)
    have hcancel : (2 / δ) * (-(δ / 2) * Real.log t) = -(Real.log t) := by
      field_simp [hδ.ne']
    linarith
  rw [habs]
  calc -(Real.log t) * t ^ (δ - 1)
      ≤ ((2 / δ) * t ^ (-(δ / 2))) * t ^ (δ - 1) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
    _ = (2 / δ) * (t ^ (-(δ / 2)) * t ^ (δ - 1)) := by ring
    _ = (2 / δ) * t ^ (δ / 2 - 1) := by
        rw [← Real.rpow_add ht0]
        congr 2
        ring

private lemma KernelPairLtTwo.differentiableOn_re_pos {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) :
    DifferentiableOn ℂ m {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.re := hz₀
  let δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := half_pos hz₀_pos
  obtain ⟨A, hA, B, hB, he_exp⟩ := hk.exists_real_exp_bound
  have hs0 : 0 < s := hk.s_pos
  let b0 : ℝ → ℝ := Set.indicator (Set.Ioc 0 1) (fun t ↦ (2 / δ) * A * t ^ (δ / 2 - 1))
  let b1 : ℝ → ℝ := Set.indicator (Set.Ioi 1)
    (fun t ↦ A * (t ^ (z₀.re + δ) * Real.exp (-(t / B) ^ (1 / s))))
  let bound : ℝ → ℝ := fun t ↦ b0 t + b1 t
  have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
    have hb0 : IntegrableOn b0 (Set.Ioi 0) := by
      have h0 : IntervalIntegrable (fun t : ℝ ↦ (2 / δ) * A * t ^ (δ / 2 - 1)) volume 0 1 :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0
      exact (h0.integrable_indicator measurableSet_Ioc).integrableOn
    have hb1 : IntegrableOn b1 (Set.Ioi 0) := by
      have hq : -1 < z₀.re + δ := by linarith
      have hbase : IntegrableOn
          (fun t : ℝ ↦ t ^ (z₀.re + δ) * Real.exp (-(t / B) ^ (1 / s))) (Set.Ioi 1) :=
        (rpow_mul_exp_neg_rpow_integrableOn_Ioi (one_div_pos.mpr hs0) hq hB).mono_set
          (Set.Ioi_subset_Ioi zero_le_one)
      have hbase2 : IntegrableOn
          (fun t : ℝ ↦ A * (t ^ (z₀.re + δ) * Real.exp (-(t / B) ^ (1 / s)))) (Set.Ioi 1) :=
        hbase.const_mul A
      exact (hbase2.integrable_indicator measurableSet_Ioi).integrableOn
    exact hb0.add hb1
  have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun z t ↦ (t : ℂ) ^ (z - 1) * e t)
    (F' := fun z t ↦ (t : ℂ) ^ (z - 1) * Complex.log (t : ℂ) * e t)
    (bound := bound) (Metric.ball_mem_nhds z₀ hδ)
    (Eventually.of_forall fun z ↦ by
      have hcont1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (Set.Ioi 0) := fun t ht ↦
        (Complex.continuousAt_ofReal_cpow_const t (z - 1)
          (Or.inr (mem_Ioi.mp ht).ne')).continuousWithinAt
      exact (hcont1.mul hk.continuousOn_e_Ioi).aestronglyMeasurable measurableSet_Ioi)
    (hk.integrableOn_mellin hz₀_pos.le)
    (by
      have hcont1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (z₀ - 1)) (Set.Ioi 0) := fun t ht ↦
        (Complex.continuousAt_ofReal_cpow_const t (z₀ - 1)
          (Or.inr (mem_Ioi.mp ht).ne')).continuousWithinAt
      have hcont2 : ContinuousOn (fun t : ℝ ↦ Complex.log (t : ℂ)) (Set.Ioi 0) := fun t ht ↦
        (Complex.continuous_ofReal.continuousAt.clog
          (Complex.ofReal_mem_slitPlane.mpr (mem_Ioi.mp ht))).continuousWithinAt
      exact ((hcont1.mul hcont2).mul hk.continuousOn_e_Ioi).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hre_sub : |z.re - z₀.re| < δ :=
        (Complex.abs_re_le_norm (z - z₀)).trans_lt hz
      obtain ⟨hre_lo, hre_hi⟩ := abs_lt.mp hre_sub
      have hnorm_cpow : ‖(t : ℂ) ^ (z - 1)‖ = t ^ (z.re - 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
      have hnorm_log : ‖Complex.log (t : ℂ)‖ = |Real.log t| := by
        rw [← Complex.ofReal_log ht0.le, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_mul, norm_mul, hnorm_cpow, hnorm_log]
      dsimp only [bound, b0, b1]
      rcases le_or_gt t 1 with ht1 | ht1
      · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
        have hnot : t ∉ Set.Ioi (1 : ℝ) := not_lt.mpr ht1
        simp only [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
        have hpow_le : t ^ (z.re - 1) ≤ t ^ (δ - 1) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by dsimp only [δ] at hre_lo ⊢; linarith)
        calc t ^ (z.re - 1) * |Real.log t| * ‖e t‖
            ≤ (|Real.log t| * t ^ (δ - 1)) * A := by
              have h1 : t ^ (z.re - 1) * |Real.log t| ≤ |Real.log t| * t ^ (δ - 1) := by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
              have h2 : ‖e t‖ ≤ A :=
                (he_exp t ht0).trans (mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.mpr
                  (neg_nonpos.mpr (Real.rpow_nonneg (div_nonneg ht0.le hB.le) _))))
              exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ ≤ ((2 / δ) * t ^ (δ / 2 - 1)) * A :=
              mul_le_mul_of_nonneg_right (abs_log_mul_rpow_le_Ioc ht0 ht1 hδ) hA.le
          _ = (2 / δ) * A * t ^ (δ / 2 - 1) := by ring
      · have hmem : t ∈ Set.Ioi (1 : ℝ) := ht1
        have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_le.mpr ht1 h.2
        simp only [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]
        have hlog_le : |Real.log t| ≤ t := by
          rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
          exact le_trans (Real.log_le_sub_one_of_pos ht0) (by linarith)
        have hpow_le : t ^ (z.re - 1) * t ≤ t ^ (z₀.re + δ) := by
          have h1 : t ^ (z.re - 1) * t = t ^ z.re := by
            conv_lhs => rhs; rw [← Real.rpow_one t]
            rw [← Real.rpow_add ht0, sub_add_cancel]
          rw [h1]
          exact Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
        calc t ^ (z.re - 1) * |Real.log t| * ‖e t‖
            ≤ (t ^ (z.re - 1) * t) * (A * Real.exp (-(t / B) ^ (1 / s))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg ht0.le _))
                (he_exp t ht0) (norm_nonneg _) (by positivity)
          _ ≤ t ^ (z₀.re + δ) * (A * Real.exp (-(t / B) ^ (1 / s))) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = A * (t ^ (z₀.re + δ) * Real.exp (-(t / B) ^ (1 / s))) := by ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have ht0 : 0 < t := mem_Ioi.mp ht
      have h1 := ((Complex.hasStrictDerivAt_const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr ht0.ne'))).hasDerivAt.comp z
        ((hasDerivAt_id z).sub_const 1)).mul_const (e t)
      refine h1.congr_deriv ?_
      simp only [id_eq, mul_one])
  have hagree : (fun z : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * e t) =ᶠ[𝓝 z₀] m := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hz₀] with z hz
    exact (hk.m_mellin z (le_of_lt hz)).symm
  exact (hdiff_int.2.congr_of_eventuallyEq hagree.symm).differentiableAt.differentiableWithinAt

private lemma KernelPairLtTwo.momentSeq_zero {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) : momentSeq m 0 = 1 := by
  rw [momentSeq_def, Nat.cast_zero, hk.m_zero, Complex.one_re]

private lemma KernelPairLtTwo.momentSeq_pos {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) (j : ℕ) : 0 < momentSeq m j := by
  rw [momentSeq_def]
  have h := (hk.im_eq_zero_and_re_pos (x := (j : ℝ)) (Nat.cast_nonneg j)).2
  simpa using h

private lemma KernelPairLtTwo.ofReal_momentSeq {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) (j : ℕ) : ((momentSeq m j : ℝ) : ℂ) = m j := by
  have him := (hk.im_eq_zero_and_re_pos (x := (j : ℝ)) (Nat.cast_nonneg j)).1
  exact Complex.ext rfl (by simpa using him.symm)

private lemma KernelPairLtTwo.upper_gamma_bound {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) :
    ∃ C > 0, ∃ A > 0, ∀ j : ℕ, momentSeq m j ≤ C * A ^ j * Real.Gamma (1 + s * (j : ℝ)) := by
  obtain ⟨A₀, hA₀, B₀, hB₀, he_exp⟩ := hk.exists_real_exp_bound
  have hs0 : 0 < s := hk.s_pos
  have h1s : 0 < 1 / s := one_div_pos.mpr hs0
  have hBinv : 0 < B₀⁻¹ ^ (1 / s) := Real.rpow_pos_of_pos (inv_pos.mpr hB₀) (1 / s)
  refine ⟨max 1 A₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max 1 B₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun j ↦ ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · rw [hk.momentSeq_zero]
    simp only [Nat.cast_zero, mul_zero, add_zero, Real.Gamma_one, pow_zero, mul_one]
    exact le_max_left 1 A₀
  · have hj_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hj_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
    have hq : -1 < (j : ℝ) - 1 := by linarith
    have hm_j : momentSeq m j ≤ ‖m j‖ := by
      rw [momentSeq_def]
      exact Complex.re_le_norm _
    have hm_int : ‖m j‖ ≤
        ∫ t in Set.Ioi (0 : ℝ),
          A₀ * (t ^ ((j : ℝ) - 1) * Real.exp (-(t / B₀) ^ (1 / s))) := by
      have hj_re : 0 ≤ ((j : ℕ) : ℂ).re := by simp
      rw [hk.m_mellin j hj_re]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on (hk.integrableOn_mellin hj_re).norm
        ((rpow_mul_exp_neg_rpow_integrableOn_Ioi h1s hq hB₀).const_mul A₀)
        measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hpow : ‖(t : ℂ) ^ (((j : ℕ) : ℂ) - 1)‖ = t ^ ((j : ℝ) - 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simp
      rw [norm_mul, hpow]
      calc t ^ ((j : ℝ) - 1) * ‖e t‖
          ≤ t ^ ((j : ℝ) - 1) * (A₀ * Real.exp (-(t / B₀) ^ (1 / s))) :=
            mul_le_mul_of_nonneg_left (he_exp t ht0) (Real.rpow_nonneg ht0.le _)
        _ = A₀ * (t ^ ((j : ℝ) - 1) * Real.exp (-(t / B₀) ^ (1 / s))) := by ring
    have heval :
        (∫ t in Set.Ioi (0 : ℝ),
          A₀ * (t ^ ((j : ℝ) - 1) * Real.exp (-(t / B₀) ^ (1 / s)))) =
          A₀ * B₀ ^ j * (s * Real.Gamma (s * (j : ℝ))) := by
      rw [integral_const_mul]
      have hcongr : (∫ t in Set.Ioi (0 : ℝ),
          t ^ ((j : ℝ) - 1) * Real.exp (-(t / B₀) ^ (1 / s))) =
          ∫ t in Set.Ioi (0 : ℝ),
            t ^ ((j : ℝ) - 1) * Real.exp (-B₀⁻¹ ^ (1 / s) * t ^ (1 / s)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [div_eq_mul_inv, mul_comm t B₀⁻¹,
          Real.mul_rpow (inv_nonneg.mpr hB₀.le) ht0.le, ← neg_mul]
      rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow h1s hq hBinv]
      have hexp1 : (B₀⁻¹ ^ (1 / s)) ^ (-(((j : ℝ) - 1) + 1) / (1 / s)) = B₀ ^ j := by
        have hnum : -(((j : ℝ) - 1) + 1) / (1 / s) = -((j : ℝ) * s) := by
          field_simp [hs0.ne']
          ring
        rw [hnum, ← Real.rpow_mul (inv_nonneg.mpr hB₀.le)]
        have hneg_eq : (1 / s) * -((j : ℝ) * s) = -(j : ℝ) := by
          field_simp [hs0.ne']
        rw [hneg_eq, Real.inv_rpow hB₀.le, ← Real.rpow_neg hB₀.le, neg_neg, Real.rpow_natCast]
      have h1div : 1 / (1 / s) = s := one_div_one_div s
      have hargG : (((j : ℝ) - 1) + 1) / (1 / s) = s * (j : ℝ) := by
        field_simp [hs0.ne']
        ring
      rw [hexp1, h1div, hargG]
      ring
    have hG_eq : s * Real.Gamma (s * (j : ℝ)) ≤ Real.Gamma (1 + s * (j : ℝ)) := by
      have hsj : s * (j : ℝ) ≠ 0 := by positivity
      have hrec := Real.Gamma_add_one hsj
      rw [add_comm] at hrec
      rw [hrec]
      have hGpos : 0 < Real.Gamma (s * (j : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
      have hmul_j : s * Real.Gamma (s * (j : ℝ)) ≤ (j : ℝ) * (s * Real.Gamma (s * (j : ℝ))) :=
        le_mul_of_one_le_left (by positivity) hj_r
      linarith
    have hB_pow : B₀ ^ j ≤ (max 1 B₀) ^ j :=
      pow_le_pow_left₀ hB₀.le (le_max_right 1 B₀) j
    have hA_le : A₀ ≤ max 1 A₀ := le_max_right 1 A₀
    have hG1_pos : 0 < Real.Gamma (1 + s * (j : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    calc momentSeq m j ≤ ‖m j‖ := hm_j
      _ ≤ A₀ * B₀ ^ j * (s * Real.Gamma (s * (j : ℝ))) := by linarith [hm_int, heval]
      _ ≤ (max 1 A₀) * (max 1 B₀) ^ j * Real.Gamma (1 + s * (j : ℝ)) :=
          mul_le_mul (mul_le_mul hA_le hB_pow (pow_nonneg hB₀.le j) (by positivity))
            hG_eq (by positivity) (by positivity)

private lemma KernelPairLtTwo.inv_momentSeq_le {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) {R : ℝ} (hR : 0 < R) (j : ℕ) :
    ‖(m j)⁻¹‖ ≤ (⨆ ζ ∈ sphere (0 : ℂ) R, ‖E ζ‖) * R⁻¹ ^ j := by
  let ρ : Fin 1 → ℝ := fun _ ↦ R + 1
  have hρ : ∀ d, 0 < ρ d := fun _ ↦ by linarith
  let f : HolomorphicPolydisc ρ :=
    HolomorphicOn.of (polydisc ρ) (fun z ↦ E (z 0)) fun z _ ↦
      (hk.E_entire.comp (differentiable_apply 0)).differentiableAt.differentiableWithinAt
  let c : (Fin 1 → ℕ) → ℂ := fun α ↦ (m (α 0))⁻¹
  have hc_eq : c = taylorCoeff f := by
    refine eq_taylorCoeff_of_hasSum hρ f fun z hz ↦ ?_
    have hfz : HolomorphicOn.extend f z = E (z 0) := HolomorphicOn.extend_of_mem _ _ hz
    rw [hfz]
    let eFin : (Fin 1 → ℕ) ≃ ℕ :=
      { toFun := fun α ↦ α 0
        invFun := fun k _ ↦ k
        left_inv := fun α ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    have h1 : HasSum (fun α : Fin 1 → ℕ ↦ z 0 ^ (α 0) / m (α 0)) (E (z 0)) :=
      (Equiv.hasSum_iff eFin).mpr (hk.E_hasSum (z 0))
    refine h1.congr_fun fun α ↦ ?_
    simp [c, div_eq_mul_inv]
  have htc : taylorCoeff f (fun _ ↦ j) = (m j)⁻¹ := by
    rw [← hc_eq]
  rw [← htc]
  have hRρ : ∀ d : Fin 1, (fun _ : Fin 1 ↦ R) d < ρ d := fun _ ↦ by dsimp [ρ]; linarith
  have hcompact : IsCompact (sphere (0 : ℂ) R) := isCompact_sphere 0 R
  have hcont_norm : ContinuousOn (fun ζ : ℂ ↦ ‖E ζ‖) (sphere (0 : ℂ) R) :=
    hk.E_entire.continuous.norm.continuousOn
  have hbdd : BddAbove ((fun ζ : ℂ ↦ ‖E ζ‖) '' sphere (0 : ℂ) R) :=
    (hcompact.image_of_continuousOn hcont_norm).bddAbove
  have hbd_sphere : ∀ ζ ∈ Set.univ.pi (fun _ : Fin 1 ↦ sphere (0 : ℂ) R),
      ‖HolomorphicOn.extend f ζ‖ ≤ ⨆ w ∈ sphere (0 : ℂ) R, ‖E w‖ := by
    intro ζ hζ
    have hζ_mem : ζ ∈ polydisc ρ := mem_polydisc_iff.mpr fun d ↦ by
      have hs := mem_sphere_zero_iff_norm.mp (hζ d trivial)
      change ‖ζ d‖ < R + 1
      linarith
    have hfζ : HolomorphicOn.extend f ζ = E (ζ 0) := HolomorphicOn.extend_of_mem _ _ hζ_mem
    rw [hfζ]
    have h0 : ζ 0 ∈ sphere (0 : ℂ) R := hζ 0 trivial
    exact le_ciSup_of_le (by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨max M 0, ?_⟩
      rintro _ ⟨w, rfl⟩
      dsimp only
      by_cases hw : w ∈ sphere (0 : ℂ) R
      · rw [ciSup_pos hw]
        exact (hM ⟨w, hw, rfl⟩).trans (le_max_left _ _)
      · rw [ciSup_neg hw, Real.sSup_empty]
        exact le_max_right _ _) (ζ 0) (by rw [ciSup_pos h0])
  simpa using norm_taylorCoeff_le (fun _ ↦ hR) hRρ f hbd_sphere (fun _ ↦ j)

private lemma KernelPairLtTwo.lower_gamma_bound {s : ℝ} {e E m : ℂ → ℂ}
    (hk : KernelPairLtTwo s e E m) :
    ∃ c > 0, ∃ a > 0, ∀ j : ℕ, c * a ^ j * Real.Gamma (1 + s * (j : ℝ)) ≤ momentSeq m j := by
  obtain ⟨C₁, hC₁, B₁, hB₁, hE_growth⟩ := hk.E_exp_growth
  have hs0 : 0 < s := hk.s_pos
  let K : ℝ := C₁ * Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * s))
  have hK : 0 < K := by positivity
  let a : ℝ := min 1 (B₁ / (1 + s))
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  refine ⟨min 1 K⁻¹, lt_min zero_lt_one (inv_pos.mpr hK), a, ha, fun j ↦ ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · rw [hk.momentSeq_zero]
    simp only [Nat.cast_zero, mul_zero, add_zero, Real.Gamma_one, pow_zero, mul_one]
    exact min_le_left 1 K⁻¹
  · have hj_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hj_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
    let x : ℝ := s * (j : ℝ)
    have hx : 0 < x := by positivity
    let R : ℝ := B₁ * x ^ s
    have hR : 0 < R := mul_pos hB₁ (Real.rpow_pos_of_pos hx s)
    have hinv := hk.inv_momentSeq_le hR j
    have hsup_le : (⨆ ζ ∈ sphere (0 : ℂ) R, ‖E ζ‖) ≤ C₁ * Real.exp x := by
      refine ciSup_le fun ζ ↦ ?_
      by_cases hζ : ζ ∈ sphere (0 : ℂ) R
      · rw [ciSup_pos hζ]
        have hζR : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
        refine (hE_growth ζ).trans ?_
        rw [hζR]
        have hdiv : R / B₁ = x ^ s := mul_div_cancel_left₀ _ hB₁.ne'
        rw [hdiv, ← Real.rpow_mul hx.le, mul_one_div_cancel hs0.ne', Real.rpow_one]
      · rw [ciSup_neg hζ, Real.sSup_empty]
        positivity
    have hmj_pos : 0 < momentSeq m j := hk.momentSeq_pos j
    have hnorm_mj : ‖(m j)⁻¹‖ = (momentSeq m j)⁻¹ := by
      rw [← hk.ofReal_momentSeq j, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hmj_pos.le)]
    rw [hnorm_mj] at hinv
    have hinv_le : (momentSeq m j)⁻¹ ≤ C₁ * Real.exp x * R⁻¹ ^ j :=
      hinv.trans (mul_le_mul_of_nonneg_right hsup_le (pow_nonneg (inv_nonneg.mpr hR.le) j))
    have hmj_ge : (C₁ * Real.exp x * R⁻¹ ^ j)⁻¹ ≤ momentSeq m j := by
      have h1 := inv_anti₀ (inv_pos.mpr hmj_pos) hinv_le
      rwa [inv_inv] at h1
    have hR_pow : (R⁻¹ ^ j)⁻¹ = B₁ ^ j * x ^ x := by
      rw [inv_pow, inv_inv]
      dsimp only [R]
      rw [mul_pow, ← Real.rpow_natCast (x ^ s) j, ← Real.rpow_mul hx.le]
    have hst := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp (t := x) hx
    have hrec := Real.Gamma_add_one hx.ne'
    rw [add_comm] at hrec
    have hx_rpow : x ^ (x + 1 / 2) = x ^ (1 / 2 : ℝ) * x ^ x := by
      rw [add_comm, Real.rpow_add hx]
    have hexp_12 : Real.exp (1 / (12 * x)) ≤ Real.exp (1 / (12 * s)) := by
      refine Real.exp_le_exp.mpr ?_
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have hG1_le : Real.Gamma (1 + x) ≤
        Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * s)) * x ^ (x + 1 / 2) * Real.exp (-x) := by
      rw [hrec]
      have h1 := mul_le_mul_of_nonneg_left hst.le hx.le
      have hx_rpow2 : x * x ^ (x - 1 / 2) = x ^ (x + 1 / 2) := by
        have hexp : x + 1 / 2 = 1 + (x - 1 / 2) := by ring
        rw [hexp, Real.rpow_add hx, Real.rpow_one]
      calc x * Real.Gamma x
          ≤ x * (Real.sqrt (2 * Real.pi) * x ^ (x - 1 / 2) * Real.exp (-x) *
              Real.exp (1 / (12 * x))) := h1
        _ ≤ x * (Real.sqrt (2 * Real.pi) * x ^ (x - 1 / 2) * Real.exp (-x) *
              Real.exp (1 / (12 * s))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_12 (by positivity)) hx.le
        _ = Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * s)) *
              (x * x ^ (x - 1 / 2)) * Real.exp (-x) := by ring
        _ = Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * s)) *
              x ^ (x + 1 / 2) * Real.exp (-x) := by rw [hx_rpow2]
    have hsqrt_le : x ^ (1 / 2 : ℝ) ≤ (1 + s) ^ j := by
      have h1 : x ^ (1 / 2 : ℝ) ≤ 1 + x := by
        have hsq : x ≤ (1 + x) ^ 2 := by nlinarith
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
      have hbern : 1 + (j : ℝ) * s ≤ (1 + s) ^ j :=
        one_add_mul_le_pow (by linarith) j
      have hxs : x = (j : ℝ) * s := mul_comm s (j : ℝ)
      linarith
    have ha_pow : a ^ j * x ^ (1 / 2 : ℝ) ≤ B₁ ^ j := by
      have ha1 : a * (1 + s) ≤ B₁ := by
        have hle : a ≤ B₁ / (1 + s) := min_le_right 1 (B₁ / (1 + s))
        exact (le_div_iff₀ (by positivity)).mp hle
      have hpow1 : a ^ j * (1 + s) ^ j ≤ B₁ ^ j := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) ha1 j
      calc a ^ j * x ^ (1 / 2 : ℝ)
          ≤ a ^ j * (1 + s) ^ j := mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg ha.le j)
        _ ≤ B₁ ^ j := hpow1
    have hlhs_le : (min 1 K⁻¹) * a ^ j * Real.Gamma (1 + x) ≤
        (C₁ * Real.exp x * R⁻¹ ^ j)⁻¹ := by
      have hinv_eq : (C₁ * Real.exp x * R⁻¹ ^ j)⁻¹ =
          C₁⁻¹ * Real.exp (-x) * B₁ ^ j * x ^ x := by
        rw [mul_inv, mul_inv, hR_pow, Real.exp_neg]
        ring
      rw [hinv_eq]
      have hK_inv : min 1 K⁻¹ ≤ K⁻¹ := min_le_right 1 K⁻¹
      have hK_eq : K⁻¹ * (Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * s))) = C₁⁻¹ := by
        dsimp only [K]
        have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
        have he_ne : Real.exp (1 / (12 * s)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hC₁.ne', hpi_ne, he_ne]
      calc (min 1 K⁻¹) * a ^ j * Real.Gamma (1 + x)
          ≤ K⁻¹ * a ^ j * (Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * s)) *
              (x ^ (1 / 2 : ℝ) * x ^ x) * Real.exp (-x)) := by
            rw [← hx_rpow]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hK_inv (pow_nonneg ha.le j))
              hG1_le (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
        _ = (K⁻¹ * (Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * s)))) *
              Real.exp (-x) * (a ^ j * x ^ (1 / 2 : ℝ)) * x ^ x := by ring
        _ ≤ C₁⁻¹ * Real.exp (-x) * B₁ ^ j * x ^ x := by
            rw [hK_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha_pow (by positivity))
              (Real.rpow_nonneg hx.le x)
    exact hlhs_le.trans hmj_ge

/-- **Proposition 2.6(1)**: Any moment function `m` of order `s > 0` is holomorphic on the open
right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem IsMomentFunction.differentiableOn_re_pos {s : ℝ} {m : ℂ → ℂ}
    (hm : IsMomentFunction s m) :
    DifferentiableOn ℂ m {z : ℂ | 0 < z.re} := by
  rcases hm with ⟨_, p, e₀, E₀, m₀, E, hp0, _, hk, _, _, _, hm_m₀⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  intro z hz
  have hz' : 0 < ((p : ℂ) * z).re := by
    have hre : ((p : ℂ) * z).re = (p : ℝ) * z.re := by simp
    rw [hre]
    exact mul_pos hp_pos hz
  have hm₀_at : DifferentiableAt ℂ m₀ ((p : ℂ) * z) :=
    (hk.differentiableOn_re_pos ((p : ℂ) * z) hz').differentiableAt (hopen.mem_nhds hz')
  have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ m₀ ((p : ℂ) * w)) z :=
    hm₀_at.comp z ((differentiable_const (p : ℂ)).mul differentiable_id).differentiableAt
  have hev : (fun w : ℂ ↦ m₀ ((p : ℂ) * w)) =ᶠ[𝓝 z] m := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact (hm_m₀ w (le_of_lt hw)).symm
  exact (hcomp.congr_of_eventuallyEq hev.symm).differentiableWithinAt

/-- **Proposition 2.6(2)**: Any moment function `m` of order `s > 0` is continuous up to the
imaginary axis `{z : ℂ | 0 ≤ z.re}`. -/
theorem IsMomentFunction.continuousOn_re_nonneg {s : ℝ} {m : ℂ → ℂ}
    (hm : IsMomentFunction s m) :
    ContinuousOn m {z : ℂ | 0 ≤ z.re} := by
  rcases hm with ⟨_, p, e₀, E₀, m₀, E, hp0, _, hk, _, _, _, hm_m₀⟩
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hmaps : MapsTo (fun z : ℂ ↦ (p : ℂ) * z) {z : ℂ | 0 ≤ z.re} {w : ℂ | 0 ≤ w.re} := by
    intro z hz
    have hre : ((p : ℂ) * z).re = (p : ℝ) * z.re := by simp
    change 0 ≤ ((p : ℂ) * z).re
    rw [hre]
    exact mul_nonneg hp_nonneg hz
  have hcont : ContinuousOn (fun z : ℂ ↦ m₀ ((p : ℂ) * z)) {z : ℂ | 0 ≤ z.re} :=
    hk.continuousOn_re_nonneg.comp
      ((continuous_const.mul continuous_id).continuousOn) hmaps
  exact hcont.congr fun z hz ↦ hm_m₀ z hz

/-- **Proposition 2.6(3)**: Every moment function `m` takes strictly positive real values on
`[0, ∞)`. -/
theorem IsMomentFunction.im_eq_zero_and_re_pos {s : ℝ} {m : ℂ → ℂ}
    (hm : IsMomentFunction s m) {x : ℝ} (hx : 0 ≤ x) :
    (m x).im = 0 ∧ 0 < (m x).re := by
  rcases hm with ⟨_, p, e₀, E₀, m₀, E, _, _, hk, _, _, _, hm_m₀⟩
  have hx_re : 0 ≤ ((x : ℂ)).re := by simpa using hx
  rw [hm_m₀ x hx_re]
  have hmul : (p : ℂ) * (x : ℂ) = (((p : ℝ) * x : ℝ) : ℂ) := by push_cast; rfl
  rw [hmul]
  exact hk.im_eq_zero_and_re_pos (mul_nonneg (Nat.cast_nonneg p) hx)

/-- Normalization `momentSeq m 0 = 1` for every moment function `m`. -/
theorem IsMomentFunction.momentSeq_zero {s : ℝ} {m : ℂ → ℂ}
    (hm : IsMomentFunction s m) : momentSeq m 0 = 1 := by
  rcases hm with ⟨_, p, e₀, E₀, m₀, E, _, _, hk, _, _, _, hm_m₀⟩
  rw [momentSeq_def, Nat.cast_zero, hm_m₀ 0 (by simp), mul_zero, hk.m_zero, Complex.one_re]

/-- Strict positivity `0 < momentSeq m j` for every `j : ℕ`. -/
theorem IsMomentFunction.momentSeq_pos {s : ℝ} {m : ℂ → ℂ}
    (hm : IsMomentFunction s m) (j : ℕ) : 0 < momentSeq m j := by
  rw [momentSeq_def]
  have h := (hm.im_eq_zero_and_re_pos (x := (j : ℝ)) (Nat.cast_nonneg j)).2
  simpa using h

/-- Nonvanishing `momentSeq m j ≠ 0` for every `j : ℕ`. -/
theorem IsMomentFunction.momentSeq_ne_zero {s : ℝ} {m : ℂ → ℂ}
    (hm : IsMomentFunction s m) (j : ℕ) : momentSeq m j ≠ 0 :=
  (hm.momentSeq_pos j).ne'

/-- Coercion identity `((momentSeq m j : ℝ) : ℂ) = m j` for every `j : ℕ`. -/
theorem IsMomentFunction.ofReal_momentSeq {s : ℝ} {m : ℂ → ℂ}
    (hm : IsMomentFunction s m) (j : ℕ) : ((momentSeq m j : ℝ) : ℂ) = m j := by
  have him := (hm.im_eq_zero_and_re_pos (x := (j : ℝ)) (Nat.cast_nonneg j)).1
  exact Complex.ext rfl (by simpa using him.symm)

/-- **Proposition 2.6**: For any moment function `m` of order
`s > 0`, there exist constants `c, C, a, A > 0` such that
`c * a ^ j * Γ(1 + s * j) ≤ momentSeq m j ≤ C * A ^ j * Γ(1 + s * j)` for all `j : ℕ`. -/
theorem IsMomentFunction.exists_gamma_bounds {s : ℝ} {m : ℂ → ℂ}
    (hm : IsMomentFunction s m) :
    ∃ c > 0, ∃ C > 0, ∃ a > 0, ∃ A > 0, ∀ j : ℕ,
      c * a ^ j * Real.Gamma (1 + s * (j : ℝ)) ≤ momentSeq m j ∧
        momentSeq m j ≤ C * A ^ j * Real.Gamma (1 + s * (j : ℝ)) := by
  rcases hm with ⟨_, p, e₀, E₀, m₀, E, hp0, _, hk, _, _, _, hm_m₀⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  obtain ⟨c₀, hc₀, a₀, ha₀, hlo⟩ := hk.lower_gamma_bound
  obtain ⟨C₀, hC₀, A₀, hA₀, hhi⟩ := hk.upper_gamma_bound
  refine ⟨c₀, hc₀, C₀, hC₀, a₀ ^ p, pow_pos ha₀ p, A₀ ^ p, pow_pos hA₀ p, fun j ↦ ?_⟩
  have hseq_eq : momentSeq m j = momentSeq m₀ (p * j) := by
    rw [momentSeq_def, momentSeq_def, hm_m₀ j (by simp)]
    have hmul : (p : ℂ) * (j : ℂ) = ((p * j : ℕ) : ℂ) := by push_cast; rfl
    rw [hmul]
  have harg_eq : 1 + (s / (p : ℝ)) * ((p * j : ℕ) : ℝ) = 1 + s * (j : ℝ) := by
    push_cast
    field_simp [hp_pos.ne']
  rw [hseq_eq, ← pow_mul, ← pow_mul, ← harg_eq]
  exact ⟨hlo (p * j), hhi (p * j)⟩

end Proposition26

end Papers.arxiv_2309_01702
