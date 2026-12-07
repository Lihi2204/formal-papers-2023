module

/- Source paper attribution (adapted work):
   Authors: Hari Mohan Srivastava, Pishtiwan Othman Sabir, Sevtap Sümer Eker,
   Abbas Kareem Wanas, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, and Dumitru Baleanu.
   Title: "Some m-Fold Symmetric Bi-Univalent Function Classes and Their Associated
   Taylor-Maclaurin Coefficient Bounds", arXiv:2304.11571 (v1, 2023-04-23),
   https://arxiv.org/abs/2304.11571v4.
   Copyright © 2023 Hari Mohan Srivastava, Pishtiwan Othman Sabir, Sevtap Sümer Eker,
   Abbas Kareem Wanas, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, and Dumitru Baleanu.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Disclaimer of warranties: provided "as-is" without warranties of any kind (CC BY 4.0 §5).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adaptation does not imply endorsement by the original authors. -/

public import PaperLib.Analysis.Complex.BiUnivalent.MFold
public import Papers.arxiv_2304_11571.Ruscheweyh

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Analytic.OfScalars

/-!
# The Argument-Sector $m$-Fold Symmetric Bi-Univalent Class $\mathcal{Q}_{\Sigma_m}$

This module formalizes Section 2 of Srivastava, Sabir, Eker, Wanas, Mohammed, Chorfi, and Baleanu,
*Some $m$-Fold Symmetric Bi-Univalent Function Classes and Their Associated Taylor-Maclaurin
Coefficient Bounds* (`arXiv:2304.11571v4`). Counterexamples, non-vacuity witnesses, and the
Section 4 specializations for the $\mathcal{Q}$-class live in
`Papers.arxiv_2304_11571.ArgumentCorollaries`.

1. **Open sector and Definition 1**: the nonzero sector `InOpenSector α`, power-sector mapping for
   $\mathrm{Re}(w) > 0$, Euclidean perturbation radius $\sin(\min(\alpha, 1)\pi / 2)$,
   `IsInQBiUnivalent` ($\mathcal{Q}_{\Sigma_m}(\tau, \lambda, \gamma, \delta; \alpha)$), and its
   punctured-disc quotient characterization `isInQBiUnivalent_iff_div_punctured`.
2. **Carathéodory power representation and coefficient relations**: representation of forward and
   inverse Ruscheweyh combinations as $[p(z)]^\alpha$ and $[q(w)]^\alpha$ with
   $p, q \in \mathcal{P}^{(m)}$, Taylor coefficients of $z \mapsto [p(z)]^\alpha$ at $m$ and $2m$,
   and the algebraic relations linking $a_{m+1}, a_{2m+1}$ to $p_m, p_{2m}, q_m, q_{2m}$.
3. **Theorem 1 coefficient bounds**: the $|a_{m+1}|$ bound under `qDenom ≠ 0`, its unconditional
   cleared-denominator form `norm_taylorCoeffZero_add_one_mul_sqrt_qDenom_le`, automatic
   non-vanishing when `0 ≤ τ.re ∨ τ.im ≠ 0 ∨ α = 1`, the unconditional $|a_{m+1}|$ companion
   bound, and the $|a_{2m+1}|$ bound.

## Main declarations

- `Papers.arxiv_2304_11571.InOpenSector`,
  `Papers.arxiv_2304_11571.inOpenSector_cpow_of_re_pos`,
  `Papers.arxiv_2304_11571.inOpenSector_of_norm_sub_one_lt`.
- `Papers.arxiv_2304_11571.IsInQBiUnivalent`,
  `Papers.arxiv_2304_11571.IsInQBiUnivalent.congr`,
  `Papers.arxiv_2304_11571.IsInQBiUnivalent.biUnivalentInv`,
  `Papers.arxiv_2304_11571.isInQBiUnivalent_iff_exists_inverse`,
  `Papers.arxiv_2304_11571.isInQBiUnivalent_iff_div_punctured`,
  `Papers.arxiv_2304_11571.isInQBiUnivalent_id`.
- `Papers.arxiv_2304_11571.exists_caratheodory_cpow_of_isInQBiUnivalent`,
  `Papers.arxiv_2304_11571.taylorCoeffZero_cpow_self_of_isMFoldSymmetricCaratheodory`,
  `Papers.arxiv_2304_11571.taylorCoeffZero_cpow_two_mul_of_isMFoldSymmetricCaratheodory`.
- `Papers.arxiv_2304_11571.qDenom`,
  `Papers.arxiv_2304_11571.norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent`,
  `Papers.arxiv_2304_11571.norm_taylorCoeffZero_add_one_mul_sqrt_qDenom_le`,
  `Papers.arxiv_2304_11571.qDenom_ne_zero_of_re_nonneg_or_im_ne_zero_or_eq_one`,
  `Papers.arxiv_2304_11571.norm_taylorCoeffZero_add_one_le_of_re_nonneg_or_im_ne_zero_or_eq_one`,
  `Papers.arxiv_2304_11571.norm_taylorCoeffZero_add_one_le_unconditional_of_isInQBiUnivalent`,
  `Papers.arxiv_2304_11571.norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent`.

## Source correspondence

In `main.tex` (`arXiv:2304.11571v4`):

- Sector power display (lines 257–261): `arg_cpow_of_re_pos`, `abs_arg_cpow_of_re_pos`,
  `inOpenSector_cpow_of_re_pos`.
- Definition 1, `\label{2.2}` (lines 263–278): `InOpenSector`, `inOpenSector_def`,
  `IsInQBiUnivalent`, `isInQBiUnivalent_def`, `isInQBiUnivalent_iff_exists_inverse`,
  `isInQBiUnivalent_iff_div_punctured`.
- `\label{2.5}`–`\label{2.10}` (lines 312–350): `exists_caratheodory_cpow_of_isInQBiUnivalent`,
  `taylorCoeffZero_cpow_self_of_isMFoldSymmetricCaratheodory`,
  `taylorCoeffZero_cpow_two_mul_of_isMFoldSymmetricCaratheodory`.
- `\label{2.13}`–`\label{2.22}` (lines 369–432): `psiOne_mul_taylorCoeffZero_add_one_of_cpow`,
  `phiOne_mul_taylorCoeffZero_two_mul_add_one_of_cpow`,
  `neg_psiOne_mul_taylorCoeffZero_add_one_of_cpow`,
  `phiOne_mul_inv_taylorCoeffZero_two_mul_add_one_of_cpow`,
  `taylorCoeffZero_eq_neg_of_cpow`, `phiTwo_mul_taylorCoeffZero_add_one_sq_of_cpow`,
  `phiOne_mul_taylorCoeffZero_add_one_sq_of_cpow`, `taylorCoeffZero_add_one_sq_eq_div_qDenom`,
  `phiOne_mul_sub_taylorCoeffZero_two_mul_add_one_of_cpow`,
  `taylorCoeffZero_two_mul_add_one_eq_of_cpow`.
- Theorem 1 (`\label{th1}`, lines 281–309): `qDenom`, `qDenom_def`,
  `norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent`,
  `norm_taylorCoeffZero_add_one_mul_sqrt_qDenom_le`,
  `norm_taylorCoeffZero_add_one_le_of_re_nonneg_or_im_ne_zero_or_eq_one`,
  `norm_taylorCoeffZero_add_one_le_unconditional_of_isInQBiUnivalent`,
  `norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent`.

## Formalization notes

1. **Missing non-vanishing denominator condition ($0$-denominator singularity) in `\label{2.3}`
   (line 285), `\label{2.20}` (line 410), and `\label{cor5}` (line 816)**: dividing `\label{2.19}`
   by `qDenom` requires `qDenom ≠ 0`, which can fail for negative real $\tau$ and $0 < \alpha < 1$
   (for instance at $m = 1$, $\tau = -1 / 2$, $\lambda = \gamma = 0$, $\delta = 0$,
   $\alpha = 1 / 2$). The quotient bound is therefore stated with `qDenom ≠ 0`, accompanied by the
   unconditional cleared-denominator inequality `norm_taylorCoeffZero_add_one_mul_sqrt_qDenom_le`,
   the automatic non-vanishing criterion `qDenom_ne_zero_of_re_nonneg_or_im_ne_zero_or_eq_one`, and
   the unconditional companion bound
   `norm_taylorCoeffZero_add_one_le_unconditional_of_isInQBiUnivalent`.
2. **Factor of $2$ in the first term of `\label{2.22}` (line 430), `\label{2.4}` (line 292), and
   `\label{cor5}` (line 822)**: dividing `\label{2.21}` (whose leading term has denominator $\tau$,
   not $2\tau$) by $\Phi_1(\lambda, \gamma, m)(\delta + 1)(\delta + 2) / \tau$ yields first term
   $\tau\alpha(p_{2m} - q_{2m}) / ((\delta + 1)(\delta + 2)\Phi_1)$ and bound numerator
   $4|\tau|\alpha$ rather than $2|\tau|\alpha$ (matching the $\delta = 0$ literature bounds in
   Remarks 2 and 8 since $(\delta + 1)(\delta + 2) = 2$). Explicit counterexamples and non-vacuity
   witnesses are proved in `Papers.arxiv_2304_11571.ArgumentCorollaries`.
-/

public section

namespace Papers.arxiv_2304_11571

open Complex PaperLib PaperLib.Complex Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### Open sector and the class $\mathcal{Q}_{\Sigma_m}(\tau, \lambda, \gamma, \delta; \alpha)$ -/

section SectorAndClass

/-- Membership of a nonzero complex number `w` in `{w ∈ ℂ \ {0} | |w.arg| < α * π / 2}`. -/
def InOpenSector (α : ℝ) (w : ℂ) : Prop :=
  w ≠ 0 ∧ |Complex.arg w| < α * Real.pi / 2
/-- Unfolded characterization of `InOpenSector`. -/
theorem inOpenSector_def (α : ℝ) (w : ℂ) :
    InOpenSector α w ↔ w ≠ 0 ∧ |Complex.arg w| < α * Real.pi / 2 := Iff.rfl
@[simp, grind =] theorem inOpenSector_iff {α : ℝ} {w : ℂ} :
    InOpenSector α w ↔ w ≠ 0 ∧ |Complex.arg w| < α * Real.pi / 2 := Iff.rfl
/-- Every element of `InOpenSector α` is nonzero. -/
theorem InOpenSector.ne_zero {α : ℝ} {w : ℂ} (hw : InOpenSector α w) : w ≠ 0 := hw.1
/-- Argument bound `|w.arg| < α * π / 2` for `w ∈ InOpenSector α`. -/
theorem InOpenSector.abs_arg_lt {α : ℝ} {w : ℂ} (hw : InOpenSector α w) :
    |Complex.arg w| < α * Real.pi / 2 := hw.2
/-- Nonemptiness of `InOpenSector α` forces `0 < α`. -/
theorem InOpenSector.pos {α : ℝ} {w : ℂ} (hw : InOpenSector α w) : 0 < α := by
  have hlt : 0 < α * Real.pi / 2 := (abs_nonneg w.arg).trans_lt hw.abs_arg_lt
  exact pos_of_mul_pos_left (by linarith) Real.pi_pos.le
/-- Monotonicity of `InOpenSector` in `α`. -/
theorem InOpenSector.mono {α₁ α₂ : ℝ} {w : ℂ} (hw : InOpenSector α₁ w) (hα : α₁ ≤ α₂) :
    InOpenSector α₂ w :=
  ⟨hw.ne_zero, hw.abs_arg_lt.trans_le
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα Real.pi_pos.le) zero_le_two)⟩
/-- At `α = 1`, `InOpenSector 1 w` is equivalent to `0 < w.re`. -/
theorem inOpenSector_one_iff {w : ℂ} : InOpenSector 1 w ↔ 0 < w.re := by
  rw [inOpenSector_iff, one_mul, Complex.abs_arg_lt_pi_div_two_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_right hne, fun hre ↦ ⟨by rintro rfl; simp at hre, Or.inl hre⟩⟩
/-- For `α ≤ 1`, every `w ∈ InOpenSector α` has strictly positive real part. -/
theorem InOpenSector.re_pos {α : ℝ} {w : ℂ} (hw : InOpenSector α w) (hα : α ≤ 1) : 0 < w.re :=
  inOpenSector_one_iff.mp (hw.mono hα)
/-- For `α ≤ 1`, every `w ∈ InOpenSector α` lies in `Complex.slitPlane`. -/
theorem InOpenSector.mem_slitPlane {α : ℝ} {w : ℂ} (hw : InOpenSector α w) (hα : α ≤ 1) :
    w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (hw.re_pos hα))
/-- For `0 < α`, `1` belongs to `InOpenSector α`. -/
theorem inOpenSector_one {α : ℝ} (hα : 0 < α) : InOpenSector α 1 :=
  ⟨one_ne_zero, by rw [Complex.arg_one, abs_zero]; exact div_pos (mul_pos hα Real.pi_pos) two_pos⟩

/-- Principal argument identity `(w ^ (α : ℂ)).arg = α * w.arg` for `0 < w.re` and `|α| ≤ 2`. -/
theorem arg_cpow_of_re_pos {α : ℝ} (hα : |α| ≤ 2) {w : ℂ} (hw : 0 < w.re) :
    Complex.arg (w ^ (α : ℂ)) = α * Complex.arg w := by
  have hw_ne : w ≠ 0 := by rintro rfl; simp at hw
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have him_eq : (Complex.log w * (α : ℂ)).im = α * w.arg := by simp [Complex.log_im, mul_comm]
  have him_abs : |(Complex.log w * (α : ℂ)).im| < Real.pi := by
    rw [him_eq, abs_mul]
    rcases eq_or_lt_of_le (abs_nonneg α) with h0 | hpos
    · rw [← h0, zero_mul]; exact Real.pi_pos
    · calc |α| * |w.arg| < |α| * (Real.pi / 2) := mul_lt_mul_of_pos_left harg hpos
        _ ≤ 2 * (Real.pi / 2) := mul_le_mul_of_nonneg_right hα (by positivity)
        _ = Real.pi := by ring
  obtain ⟨hlo, hhi⟩ := abs_lt.mp him_abs
  rw [Complex.cpow_def_of_ne_zero hw_ne, ← Complex.log_im, Complex.log_exp hlo hhi.le, him_eq]
/-- Absolute-argument identity `|(w ^ (α : ℂ)).arg| = α * |w.arg|` for `0 ≤ α ≤ 1`, `0 < w.re`. -/
theorem abs_arg_cpow_of_re_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {w : ℂ} (hw : 0 < w.re) :
    |Complex.arg (w ^ (α : ℂ))| = α * |Complex.arg w| := by
  rw [arg_cpow_of_re_pos (by rw [abs_of_nonneg hα0]; linarith) hw, abs_mul, abs_of_nonneg hα0]
/-- If `0 < w.re` and `0 < α ≤ 1`, then `w ^ (α : ℂ)` lies in `InOpenSector α`. -/
theorem inOpenSector_cpow_of_re_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {w : ℂ}
    (hw : 0 < w.re) : InOpenSector α (w ^ (α : ℂ)) := by
  have hw_ne : w ≠ 0 := by rintro rfl; simp at hw
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  refine ⟨by rw [Complex.cpow_def_of_ne_zero hw_ne]; exact Complex.exp_ne_zero _, ?_⟩
  rw [abs_arg_cpow_of_re_pos hα0.le hα1 hw]
  exact (mul_lt_mul_of_pos_left harg hα0).trans_eq (by ring)

/-- Euclidean perturbation criterion for `InOpenSector α`: for `0 < α`, every `w : ℂ`
within distance `Real.sin (min α 1 * Real.pi / 2)` of `1` belongs to `InOpenSector α`. -/
theorem inOpenSector_of_norm_sub_one_lt {α : ℝ} (hα : 0 < α) {w : ℂ}
    (hw : ‖w - 1‖ < Real.sin (min α 1 * Real.pi / 2)) : InOpenSector α w := by
  set θ : ℝ := min α 1 * Real.pi / 2
  have hθ_le : θ ≤ Real.pi / 2 := div_le_div_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_right (min_le_right α 1) Real.pi_pos.le) zero_le_two
  have hw_lt_one : ‖w - 1‖ < 1 := hw.trans_le (Real.sin_le_one θ)
  have hw_re : 0 < w.re := by
    have hre_le := Complex.abs_re_le_norm (w - 1)
    rw [Complex.sub_re, Complex.one_re] at hre_le; linarith [(abs_le.mp hre_le).1]
  have hw_ne : w ≠ 0 := by rintro rfl; simp at hw_re
  have harg_lt : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
  set c : ℝ := Real.cos w.arg; set s : ℝ := Real.sin w.arg
  have hnsq : ‖w - 1‖ ^ 2 = (‖w‖ - c) ^ 2 + s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, sub_zero, ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
    linear_combination (‖w‖ ^ 2 - 1) * Real.cos_sq_add_sin_sq w.arg
  have hs_le : |s| ≤ ‖w - 1‖ :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (‖w‖ - c)]) (norm_nonneg _))
  have hsin_abs : Real.sin |w.arg| = |s| := by
    dsimp only [s]; rcases le_total 0 w.arg with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos, (abs_lt.mp harg_lt).2])
    · have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
        (by linarith [Real.pi_pos, (abs_lt.mp harg_lt).1])
      rw [abs_of_nonpos h0, ← abs_neg (Real.sin w.arg), ← Real.sin_neg, abs_of_nonneg hnn]
  have hθ_nonneg : 0 ≤ θ :=
    div_nonneg (mul_nonneg (le_min hα.le zero_le_one) Real.pi_pos.le) zero_le_two
  have harg_lt_θ : |w.arg| < θ := (Real.strictMonoOn_sin.lt_iff_lt
    ⟨by linarith [abs_nonneg w.arg, Real.pi_pos], harg_lt.le⟩
    ⟨by linarith [Real.pi_pos], hθ_le⟩).mp (hsin_abs.trans_lt (hs_le.trans_lt hw))
  exact ⟨hw_ne, harg_lt_θ.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left α 1) Real.pi_pos.le) zero_le_two)⟩

/-- The $m$-fold symmetric bi-univalent function class
$\mathcal{Q}_{\Sigma_m}(\tau, \lambda, \gamma, \delta; \alpha)$ on `Metric.ball (0 : ℂ) 1`. -/
def IsInQBiUnivalent (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsMFoldBiUnivalent m f ∧
    (∀ z ∈ ball (0 : ℂ) 1, InOpenSector α (ruscheweyhLinearComb m τ lam gam δ f z)) ∧
    (∀ w ∈ ball (0 : ℂ) 1,
      InOpenSector α (ruscheweyhLinearComb m τ lam gam δ (biUnivalentInv f) w))
/-- Unfolded characterization of `IsInQBiUnivalent`. -/
theorem isInQBiUnivalent_def (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (α : ℝ) (f : ℂ → ℂ) :
    IsInQBiUnivalent m τ lam gam δ α f ↔
      IsMFoldBiUnivalent m f ∧
        (∀ z ∈ ball (0 : ℂ) 1, InOpenSector α (ruscheweyhLinearComb m τ lam gam δ f z)) ∧
        (∀ w ∈ ball (0 : ℂ) 1,
          InOpenSector α (ruscheweyhLinearComb m τ lam gam δ (biUnivalentInv f) w)) := Iff.rfl
@[simp, grind =] theorem isInQBiUnivalent_iff {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ}
    {f : ℂ → ℂ} :
    IsInQBiUnivalent m τ lam gam δ α f ↔
      IsMFoldBiUnivalent m f ∧
        (∀ z ∈ ball (0 : ℂ) 1, InOpenSector α (ruscheweyhLinearComb m τ lam gam δ f z)) ∧
        (∀ w ∈ ball (0 : ℂ) 1,
          InOpenSector α (ruscheweyhLinearComb m τ lam gam δ (biUnivalentInv f) w)) := Iff.rfl
/-- Projection from `IsInQBiUnivalent` to `Complex.IsMFoldBiUnivalent`. -/
theorem IsInQBiUnivalent.isMFoldBiUnivalent {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ}
    {f : ℂ → ℂ} (hf : IsInQBiUnivalent m τ lam gam δ α f) : IsMFoldBiUnivalent m f := hf.1
/-- Forward open-sector condition for `f ∈ IsInQBiUnivalent m τ lam gam δ α`. -/
theorem IsInQBiUnivalent.sector_forward {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ}
    {f : ℂ → ℂ} (hf : IsInQBiUnivalent m τ lam gam δ α f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    InOpenSector α (ruscheweyhLinearComb m τ lam gam δ f z) := hf.2.1 z hz
/-- Inverse open-sector condition for `f ∈ IsInQBiUnivalent m τ lam gam δ α`. -/
theorem IsInQBiUnivalent.sector_inv {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ}
    {f : ℂ → ℂ} (hf : IsInQBiUnivalent m τ lam gam δ α f) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    InOpenSector α (ruscheweyhLinearComb m τ lam gam δ (biUnivalentInv f) w) := hf.2.2 w hw
/-- Every `f ∈ IsInQBiUnivalent m τ lam gam δ α` satisfies `1 ≤ m`. -/
theorem IsInQBiUnivalent.one_le {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsInQBiUnivalent m τ lam gam δ α f) : 1 ≤ m := hf.isMFoldBiUnivalent.one_le
/-- Every `f ∈ IsInQBiUnivalent m τ lam gam δ α` satisfies `0 < α`. -/
theorem IsInQBiUnivalent.alpha_pos {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsInQBiUnivalent m τ lam gam δ α f) : 0 < α :=
  (hf.sector_forward (mem_ball_self one_pos)).pos

/-- Membership in `IsInQBiUnivalent` is preserved by agreement on `Metric.ball (0 : ℂ) 1`.
-/
theorem IsInQBiUnivalent.congr {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsInQBiUnivalent m τ lam gam δ α f₁) (heq : EqOn f₁ f₂ (ball 0 1)) :
    IsInQBiUnivalent m τ lam gam δ α f₂ := by
  have hm := hf.one_le
  have hg_eq := PaperLib.Complex.IsBiUnivalent.biUnivalentInv_congr
    hf.isMFoldBiUnivalent.isBiUnivalent heq
  refine ⟨hf.isMFoldBiUnivalent.congr heq, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [← ruscheweyhLinearComb_congr hm τ lam gam δ
      hf.isMFoldBiUnivalent.isNormalizedAnalytic.differentiableOn heq hz]
    exact hf.sector_forward hz
  · rw [← ruscheweyhLinearComb_congr hm τ lam gam δ
      hf.isMFoldBiUnivalent.biUnivalentInv.isNormalizedAnalytic.differentiableOn hg_eq hw]
    exact hf.sector_inv hw

/-- Inversion closure of `IsInQBiUnivalent`. -/
theorem IsInQBiUnivalent.biUnivalentInv {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ}
    {f : ℂ → ℂ} (hf : IsInQBiUnivalent m τ lam gam δ α f) :
    IsInQBiUnivalent m τ lam gam δ α (Complex.biUnivalentInv f) := by
  have hinv_inv := PaperLib.Complex.IsBiUnivalent.eqOn_biUnivalentInv_biUnivalentInv
    hf.isMFoldBiUnivalent.isBiUnivalent
  refine ⟨hf.isMFoldBiUnivalent.biUnivalentInv, fun _ hz ↦ hf.sector_inv hz, fun w hw ↦ ?_⟩
  rw [ruscheweyhLinearComb_congr hf.one_le τ lam gam δ
    hf.isMFoldBiUnivalent.biUnivalentInv.biUnivalentInv.isNormalizedAnalytic.differentiableOn
    hinv_inv hw]
  exact hf.sector_forward hw

/-- Characterization of `IsInQBiUnivalent` via an explicit bi-univalent inverse partner. -/
theorem isInQBiUnivalent_iff_exists_inverse {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ}
    {f : ℂ → ℂ} :
    IsInQBiUnivalent m τ lam gam δ α f ↔
      IsMFoldSymmetricAnalytic m f ∧
        (∀ z ∈ ball (0 : ℂ) 1, InOpenSector α (ruscheweyhLinearComb m τ lam gam δ f z)) ∧
        ∃ g : ℂ → ℂ, IsBiUnivalentInverse f g ∧
          ∀ w ∈ ball (0 : ℂ) 1, InOpenSector α (ruscheweyhLinearComb m τ lam gam δ g w) := by
  refine ⟨fun hf ↦ ⟨hf.isMFoldBiUnivalent.isMFoldSymmetricAnalytic, fun _ hz ↦ hf.sector_forward hz,
    biUnivalentInv f,
    PaperLib.Complex.IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv
      hf.isMFoldBiUnivalent.isBiUnivalent,
    fun _ hw ↦ hf.sector_inv hw⟩, fun ⟨hsymm, hsec_f, g, hinv, hsec_g⟩ ↦
      ⟨isMFoldBiUnivalent_iff.mpr ⟨hsymm, isBiUnivalent_iff_exists_isBiUnivalentInverse.mpr
        ⟨g, hinv⟩⟩, hsec_f, fun w hw ↦ ?_⟩⟩
  rw [← ruscheweyhLinearComb_congr hsymm.one_le τ lam gam δ hinv.isSchlicht_right.differentiableOn
    hinv.eqOn_biUnivalentInv hw]
  exact hsec_g w hw

/-- For `1 ≤ m` and `0 < α`, the identity map belongs to `IsInQBiUnivalent`. -/
theorem isInQBiUnivalent_id {m : ℕ} (hm : 1 ≤ m) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) {α : ℝ}
    (hα : 0 < α) : IsInQBiUnivalent m τ lam gam δ α id :=
  isInQBiUnivalent_iff_exists_inverse.mpr
    ⟨isMFoldSymmetricAnalytic_id hm,
      fun _ hz ↦ by rw [ruscheweyhLinearComb_id hm τ lam gam δ hz]; exact inOpenSector_one hα,
      id, isBiUnivalentInverse_id,
      fun _ hw ↦ by rw [ruscheweyhLinearComb_id hm τ lam gam δ hw]; exact inOpenSector_one hα⟩

/-- Punctured-disc characterization of `IsInQBiUnivalent` using the literal quotient
`mFoldRuscheweyhOp m δ f z / z` away from the origin when `0 < α`. -/
theorem isInQBiUnivalent_iff_div_punctured {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ} {α : ℝ}
    (hα : 0 < α) {f : ℂ → ℂ} :
    IsInQBiUnivalent m τ lam gam δ α f ↔
      IsMFoldBiUnivalent m f ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ {0},
          InOpenSector α (1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) *
            (mFoldRuscheweyhOp m δ f z / z) +
            (((lam * (gam + 1) + gam) : ℝ) : ℂ) * deriv (mFoldRuscheweyhOp m δ f) z +
            ((lam * gam : ℝ) : ℂ) *
              (z * deriv (deriv (mFoldRuscheweyhOp m δ f)) z - 2) - 1))) ∧
        (∀ w ∈ ball (0 : ℂ) 1 \ {0},
          InOpenSector α (1 + τ⁻¹ * ((((1 - lam) * (1 - gam) : ℝ) : ℂ) *
            (mFoldRuscheweyhOp m δ (biUnivalentInv f) w / w) +
            (((lam * (gam + 1) + gam) : ℝ) : ℂ) *
              deriv (mFoldRuscheweyhOp m δ (biUnivalentInv f)) w +
            ((lam * gam : ℝ) : ℂ) *
              (w * deriv (deriv (mFoldRuscheweyhOp m δ (biUnivalentInv f))) w - 2) - 1))) := by
  constructor
  · intro hf
    refine ⟨hf.isMFoldBiUnivalent, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
    · have h := hf.sector_forward hz.1
      rwa [ruscheweyhLinearComb_apply,
        dslope_mFoldRuscheweyhOp_eq_div hf.one_le δ hf.isMFoldBiUnivalent.isNormalizedAnalytic
          hz.2] at h
    · have h := hf.sector_inv hw.1
      rwa [ruscheweyhLinearComb_apply,
        dslope_mFoldRuscheweyhOp_eq_div hf.one_le δ
          hf.isMFoldBiUnivalent.biUnivalentInv.isNormalizedAnalytic hw.2] at h
  · rintro ⟨hbi, hf_sec, hg_sec⟩
    rw [isInQBiUnivalent_iff]
    refine ⟨hbi, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
    · by_cases hz0 : z = 0
      · subst hz0
        rw [ruscheweyhLinearComb_zero hbi.one_le τ lam gam δ hbi.isNormalizedAnalytic]
        exact inOpenSector_one hα
      · rw [ruscheweyhLinearComb_apply,
          dslope_mFoldRuscheweyhOp_eq_div hbi.one_le δ hbi.isNormalizedAnalytic hz0]
        exact hf_sec z ⟨hz, hz0⟩
    · by_cases hw0 : w = 0
      · subst hw0
        rw [ruscheweyhLinearComb_zero hbi.one_le τ lam gam δ
          hbi.biUnivalentInv.isNormalizedAnalytic]
        exact inOpenSector_one hα
      · rw [ruscheweyhLinearComb_apply,
          dslope_mFoldRuscheweyhOp_eq_div hbi.one_le δ hbi.biUnivalentInv.isNormalizedAnalytic hw0]
        exact hg_sec w ⟨hw, hw0⟩

end SectorAndClass

/-! ### Carathéodory power representation and exact Taylor coefficient relations -/

section CaratheodoryPowerAndIdentities

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))
private lemma pow_mem_ball_zero_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z ^ m ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢; simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz (by omega)
private lemma exists_pow_eq_of_mem_ball_one {m : ℕ} (hm : 1 ≤ m) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) : ∃ z ∈ ball (0 : ℂ) 1, z ^ m = u := by
  by_cases hu0 : u = 0
  · exact ⟨0, mem_ball_self one_pos, by rw [hu0, zero_pow (by omega)]⟩
  · let z : ℂ := Complex.exp (Complex.log u / (m : ℂ))
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzm : z ^ m = u := by
      rw [← Complex.exp_nat_mul, show (m : ℂ) * (Complex.log u / (m : ℂ)) = Complex.log u by
        field_simp [hm_ne], Complex.exp_log hu0]
    refine ⟨z, mem_ball_zero_iff.mpr (lt_of_pow_lt_pow_left₀ m zero_le_one ?_), hzm⟩
    rw [one_pow, ← norm_pow, hzm]; exact mem_ball_zero_iff.mp hu
private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 where
  r_le := ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ by
    have hmem : ((ρ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]; exact_mod_cast hρ
    have hlim : Tendsto (fun n : ℕ ↦ ‖a n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (hsum _ hmem).summable.tendsto_cofinite_zero.norm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
        mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  r_pos := zero_lt_one
  hasSum {y} hy := by
    rw [eball_zero_one_eq_ball] at hy; rw [zero_add]
    exact (hsum y hy).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma exists_caratheodory_cpow_aux {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 1)
    (hF_rot : ∀ ζ : ℂ, ζ ^ m = 1 → ∀ z ∈ ball (0 : ℂ) 1, F (ζ * z) = F z)
    (hF_sec : ∀ z ∈ ball (0 : ℂ) 1, InOpenSector α (F z)) :
    ∃ p : ℂ → ℂ, IsMFoldSymmetricCaratheodory m p ∧
      ∀ z ∈ ball (0 : ℂ) 1, F z = (p z) ^ (α : ℂ) := by
  let p : ℂ → ℂ := fun z ↦ (F z) ^ ((α⁻¹ : ℝ) : ℂ)
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) := fun z hz ↦
    (((hF_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).cpow_const
      ((hF_sec z hz).mem_slitPlane hα1)).differentiableAt.differentiableWithinAt
  have hp_re_and_pow : ∀ z ∈ ball (0 : ℂ) 1, 0 < (p z).re ∧ F z = (p z) ^ (α : ℂ) := fun z hz ↦ by
    have hw := hF_sec z hz
    let u : ℂ := Complex.log (F z) * ((α⁻¹ : ℝ) : ℂ)
    have hpu : p z = Complex.exp u := Complex.cpow_def_of_ne_zero hw.ne_zero _
    have hu_abs : |u.im| < Real.pi / 2 := by
      rw [show u.im = (F z).arg * α⁻¹ by simp [u, Complex.log_im], abs_mul,
        abs_of_pos (inv_pos.mpr hα0)]
      exact (mul_lt_mul_of_pos_right hw.abs_arg_lt (inv_pos.mpr hα0)).trans_eq
        (by field_simp [hα0.ne'])
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hu_abs
    have hre : 0 < (p z).re := by
      rw [hpu, Complex.exp_re]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩)
    have hlog_p : Complex.log (p z) = u := by
      rw [hpu]; exact Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine ⟨hre, ?_⟩
    rw [Complex.cpow_def_of_ne_zero (by rw [hpu]; exact Complex.exp_ne_zero u), hlog_p]
    have hmul : u * (α : ℂ) = Complex.log (F z) := by
      dsimp only [u]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα0.ne']
    rw [hmul, Complex.exp_log hw.ne_zero]
  have hp_car : IsNormalizedCaratheodory p := isNormalizedCaratheodory_iff_re_pos.mpr
    ⟨hp_diff, by simp [p, hF0], fun z hz ↦ (hp_re_and_pow z hz).1⟩
  exact ⟨p, (isMFoldSymmetricCaratheodory_iff_rotational hm).mpr
    ⟨hp_car, fun ζ hζ z hz ↦ by dsimp only [p]; rw [hF_rot ζ hζ z hz]⟩,
    fun z hz ↦ (hp_re_and_pow z hz).2⟩

/-- **Carathéodory power representation for $\mathcal{Q}_{\Sigma_m}$**: for `0 < α ≤ 1` and
`f ∈ IsInQBiUnivalent m τ lam gam δ α`, there exist `p, q ∈ IsMFoldSymmetricCaratheodory m`
representing the forward and inverse Ruscheweyh combinations as `(p z) ^ (α : ℂ)` and
`(q w) ^ (α : ℂ)` on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_caratheodory_cpow_of_isInQBiUnivalent {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInQBiUnivalent m τ lam gam δ α f) :
    ∃ p q : ℂ → ℂ, IsMFoldSymmetricCaratheodory m p ∧ IsMFoldSymmetricCaratheodory m q ∧
      (∀ z ∈ ball (0 : ℂ) 1, ruscheweyhLinearComb m τ lam gam δ f z = (p z) ^ (α : ℂ)) ∧
      (∀ w ∈ ball (0 : ℂ) 1,
        ruscheweyhLinearComb m τ lam gam δ (biUnivalentInv f) w = (q w) ^ (α : ℂ)) := by
  have hm := hf.one_le
  have hf_norm := hf.isMFoldBiUnivalent.isNormalizedAnalytic
  have hg_norm := hf.isMFoldBiUnivalent.biUnivalentInv.isNormalizedAnalytic
  obtain ⟨p, hp, hp_eq⟩ := exists_caratheodory_cpow_aux hm hα0 hα1
    (differentiableOn_ruscheweyhLinearComb hm τ lam gam δ hf_norm)
    (ruscheweyhLinearComb_zero hm τ lam gam δ hf_norm)
    (fun _ hζ _ hz ↦ ruscheweyhLinearComb_mul_of_pow_eq_one hm τ lam gam δ hf_norm hζ hz)
    fun _ hz ↦ hf.sector_forward hz
  obtain ⟨q, hq, hq_eq⟩ := exists_caratheodory_cpow_aux hm hα0 hα1
    (differentiableOn_ruscheweyhLinearComb hm τ lam gam δ hg_norm)
    (ruscheweyhLinearComb_zero hm τ lam gam δ hg_norm)
    (fun _ hζ _ hw ↦ ruscheweyhLinearComb_mul_of_pow_eq_one hm τ lam gam δ hg_norm hζ hw)
    fun _ hw ↦ hf.sector_inv hw
  exact ⟨p, q, hp, hq, hp_eq, hq_eq⟩

private noncomputable def reducedCaratheodory (m : ℕ) (p : ℂ → ℂ) (u : ℂ) : ℂ :=
  ∑' k : ℕ, taylorCoeffZero p (m * k) * u ^ k

private lemma reducedCaratheodory_spec {m : ℕ} {p : ℂ → ℂ} (hp : IsMFoldSymmetricCaratheodory m p) :
    DifferentiableOn ℂ (reducedCaratheodory m p) (ball 0 1) ∧ reducedCaratheodory m p 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) 1, reducedCaratheodory m p u ∈ Complex.slitPlane) ∧
      (∀ z ∈ ball (0 : ℂ) 1, reducedCaratheodory m p (z ^ m) = p z) ∧
      (∀ k : ℕ, taylorCoeffZero (reducedCaratheodory m p) k = taylorCoeffZero p (m * k)) := by
  have hm := hp.one_le
  obtain ⟨_, hp0, hp_re⟩ := isNormalizedCaratheodory_iff_re_pos.mp hp.isNormalizedCaratheodory
  have hsum_eq : ∀ u ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ taylorCoeffZero p (m * k) * u ^ k) (reducedCaratheodory m p u) ∧
        0 < (reducedCaratheodory m p u).re := fun u hu ↦ by
    obtain ⟨z, hz, rfl⟩ := exists_pow_eq_of_mem_ball_one hm hu
    have hs : HasSum (fun k : ℕ ↦ taylorCoeffZero p (m * k) * (z ^ m) ^ k) (p z) :=
      (hp.hasSum_ball hz).congr_fun fun _ ↦ by rw [← pow_mul]
    have hts : HasSum (fun k : ℕ ↦ taylorCoeffZero p (m * k) * (z ^ m) ^ k)
        (reducedCaratheodory m p (z ^ m)) := hs.summable.hasSum
    exact ⟨hts, (hts.unique hs).symm ▸ hp_re z hz⟩
  have hsum := fun u hu ↦ (hsum_eq u hu).1
  have hdiff : DifferentiableOn ℂ (reducedCaratheodory m p) (ball 0 1) := by
    rw [← eball_zero_one_eq_ball]
    exact (hasFPowerSeriesOnBall_ofScalars_of_hasSum hsum).analyticOnNhd.differentiableOn
  have hcoeff := fun k ↦ taylorCoeffZero_eq_of_hasSum_on_ball hsum k
  have h0_eq : reducedCaratheodory m p 0 = 1 := by
    rw [← taylorCoeffZero_zero (reducedCaratheodory m p), hcoeff 0, mul_zero,
      taylorCoeffZero_zero, hp0]
  refine ⟨hdiff, h0_eq, fun u hu ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hsum_eq u hu).2),
    fun z hz ↦ (hsum (z ^ m) (pow_mem_ball_zero_one hm hz)).unique
      ((hp.hasSum_ball hz).congr_fun fun _ ↦ by rw [← pow_mul]), hcoeff⟩

private lemma cpow_caratheodory_coeffs {m : ℕ} {p : ℂ → ℂ}
    (hp : IsMFoldSymmetricCaratheodory m p) (α : ℝ) :
    taylorCoeffZero (fun z ↦ (p z) ^ (α : ℂ)) m = (α : ℂ) * taylorCoeffZero p m ∧
      taylorCoeffZero (fun z ↦ (p z) ^ (α : ℂ)) (2 * m) =
        ((α : ℂ) * ((α : ℂ) - 1) / 2) * (taylorCoeffZero p m) ^ 2 +
          (α : ℂ) * taylorCoeffZero p (2 * m) := by
  have hm := hp.one_le
  obtain ⟨hP_diff, hP0, hP_slit, hP_eq, hP_coeff⟩ := reducedCaratheodory_spec hp
  set P := reducedCaratheodory m p
  let Q : ℂ → ℂ := fun u ↦ (P u) ^ (α : ℂ)
  have hQ_hd : ∀ u ∈ ball (0 : ℂ) 1,
      HasDerivAt Q ((α : ℂ) * (P u) ^ ((α : ℂ) - 1) * deriv P u) u := fun u hu ↦
    (((hP_diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt).cpow_const
      (hP_slit u hu)).congr_deriv (by ring)
  have hQ_diff : DifferentiableOn ℂ Q (ball 0 1) :=
    fun u hu ↦ (hQ_hd u hu).differentiableAt.differentiableWithinAt
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hP_d0 : deriv P 0 = taylorCoeffZero p m := by
    rw [← taylorCoeffZero_one P, hP_coeff 1, mul_one]
  have hP_dd0 : deriv (deriv P) 0 = 2 * taylorCoeffZero p (2 * m) := by
    have h2 := hP_coeff 2
    rw [mul_comm m 2, taylorCoeffZero_def, iteratedDeriv_succ', iteratedDeriv_one,
      Nat.factorial_two, Nat.cast_ofNat] at h2
    linear_combination 2 * h2
  have hQ_c1 : taylorCoeffZero Q 1 = (α : ℂ) * taylorCoeffZero p m := by
    rw [taylorCoeffZero_one, (hQ_hd 0 h0_mem).deriv, hP0, Complex.one_cpow, mul_one, hP_d0]
  have hQ_dd0 : deriv (deriv Q) 0 = (α : ℂ) * ((α : ℂ) - 1) * (taylorCoeffZero p m) ^ 2 +
      2 * (α : ℂ) * taylorCoeffZero p (2 * m) := by
    have hP_at0 := (hP_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hdP_at0 :=
      ((hP_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hprod :=
      ((hP_at0.cpow_const (c := (α : ℂ) - 1) (hP_slit 0 h0_mem)).mul hdP_at0).const_mul (α : ℂ)
    have hev : (fun y ↦ (α : ℂ) * (((fun u ↦ (P u) ^ ((α : ℂ) - 1)) * deriv P) y)) =ᶠ[𝓝 0]
        deriv Q := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with u hu
      rw [(hQ_hd u hu).deriv]; dsimp only [Pi.mul_apply]; ring
    rw [(hprod.congr_of_eventuallyEq hev.symm).deriv, hP0, Complex.one_cpow, Complex.one_cpow,
      hP_d0, hP_dd0]; ring
  have hQ_c2 : taylorCoeffZero Q 2 = ((α : ℂ) * ((α : ℂ) - 1) / 2) * (taylorCoeffZero p m) ^ 2 +
      (α : ℂ) * taylorCoeffZero p (2 * m) := by
    rw [taylorCoeffZero_def, iteratedDeriv_succ', iteratedDeriv_one, Nat.factorial_two,
      Nat.cast_ofNat, hQ_dd0]; ring
  let a : ℕ → ℂ := fun n ↦ if m ∣ n then taylorCoeffZero Q (n / m) else 0
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) := fun _ _ h ↦ Nat.mul_left_cancel hm h
  have hfull : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) ((p z) ^ (α : ℂ)) :=
    fun z hz ↦ by
      have hs_gap : HasSum (fun k : ℕ ↦ taylorCoeffZero Q k * z ^ (m * k)) ((p z) ^ (α : ℂ)) := by
        simpa only [Q, hP_eq z hz, ← pow_mul] using
          hasSum_taylorCoeffZero_mul_pow hQ_diff (pow_mem_ball_zero_one hm hz)
      refine (hinj.hasSum_iff ?_).mp (hs_gap.congr_fun fun _ ↦ ?_)
      · intro n hn; simp [a, show ¬ (m ∣ n) from fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩]
      · simp [a, Nat.mul_div_right _ (by omega : 0 < m)]
  have hcoeff := fun n ↦ taylorCoeffZero_eq_of_hasSum_on_ball hfull n
  refine ⟨by rw [hcoeff m]; simp [a, Nat.div_self (by omega : 0 < m), hQ_c1], ?_⟩
  rw [hcoeff (2 * m)]
  simp [a, show m ∣ 2 * m from ⟨2, by ring⟩,
    show 2 * m / m = 2 by rw [mul_comm]; exact Nat.mul_div_right 2 (by omega), hQ_c2]

/-- The $m$-th Taylor coefficient at `0` of `z ↦ (p z) ^ (α : ℂ)` for
`p ∈ Complex.IsMFoldSymmetricCaratheodory m`. -/
theorem taylorCoeffZero_cpow_self_of_isMFoldSymmetricCaratheodory {m : ℕ} {p : ℂ → ℂ}
    (hp : IsMFoldSymmetricCaratheodory m p) (α : ℝ) :
    taylorCoeffZero (fun z ↦ (p z) ^ (α : ℂ)) m = (α : ℂ) * taylorCoeffZero p m :=
  (cpow_caratheodory_coeffs hp α).1
/-- The `(2 * m)`-th Taylor coefficient at `0` of `z ↦ (p z) ^ (α : ℂ)` for
`p ∈ Complex.IsMFoldSymmetricCaratheodory m`. -/
theorem taylorCoeffZero_cpow_two_mul_of_isMFoldSymmetricCaratheodory {m : ℕ} {p : ℂ → ℂ}
    (hp : IsMFoldSymmetricCaratheodory m p) (α : ℝ) :
    taylorCoeffZero (fun z ↦ (p z) ^ (α : ℂ)) (2 * m) =
      ((α : ℂ) * ((α : ℂ) - 1) / 2) * (taylorCoeffZero p m) ^ 2 +
        (α : ℂ) * taylorCoeffZero p (2 * m) :=
  (cpow_caratheodory_coeffs hp α).2

private lemma taylorCoeffZero_eq_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : EqOn f₁ f₂ (ball 0 1))
    (n : ℕ) : taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def,
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq n]

/-- Forward $m$-th Taylor coefficient identity for `ruscheweyhLinearComb = (p ·) ^ α`. -/
theorem psiOne_mul_taylorCoeffZero_add_one_of_cpow {m : ℕ} {τ : ℂ}
    {lam gam : ℝ} {δ : ℕ} {α : ℝ} {f p : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f)
    (hp : IsMFoldSymmetricCaratheodory m p)
    (hp_eq : ∀ z ∈ ball (0 : ℂ) 1, ruscheweyhLinearComb m τ lam gam δ f z = (p z) ^ (α : ℂ)) :
    ((psiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) / τ) * taylorCoeffZero f (m + 1) =
      (α : ℂ) * taylorCoeffZero p m := by
  rw [← taylorCoeffZero_ruscheweyhLinearComb_self hf.one_le τ lam gam δ hf.isNormalizedAnalytic,
    taylorCoeffZero_eq_of_eqOn_ball hp_eq m,
    taylorCoeffZero_cpow_self_of_isMFoldSymmetricCaratheodory hp α]
/-- Forward `(2 * m)`-th Taylor coefficient identity for `ruscheweyhLinearComb = (p ·) ^ α`. -/
theorem phiOne_mul_taylorCoeffZero_two_mul_add_one_of_cpow {m : ℕ} {τ : ℂ}
    {lam gam : ℝ} {δ : ℕ} {α : ℝ} {f p : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f)
    (hp : IsMFoldSymmetricCaratheodory m p)
    (hp_eq : ∀ z ∈ ball (0 : ℂ) 1, ruscheweyhLinearComb m τ lam gam δ f z = (p z) ^ (α : ℂ)) :
    ((phiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) / (2 * τ)) *
        taylorCoeffZero f (2 * m + 1) =
      ((α : ℂ) * ((α : ℂ) - 1) / 2) * (taylorCoeffZero p m) ^ 2 +
        (α : ℂ) * taylorCoeffZero p (2 * m) := by
  rw [← taylorCoeffZero_ruscheweyhLinearComb_two_mul hf.one_le τ lam gam δ hf.isNormalizedAnalytic,
    taylorCoeffZero_eq_of_eqOn_ball hp_eq (2 * m),
    taylorCoeffZero_cpow_two_mul_of_isMFoldSymmetricCaratheodory hp α]
/-- Inverse $m$-th Taylor coefficient identity for
`ruscheweyhLinearComb (biUnivalentInv f) = (q ·) ^ α`. -/
theorem neg_psiOne_mul_taylorCoeffZero_add_one_of_cpow {m : ℕ} {τ : ℂ}
    {lam gam : ℝ} {δ : ℕ} {α : ℝ} {f q : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f)
    (hq : IsMFoldSymmetricCaratheodory m q)
    (hq_eq : ∀ w ∈ ball (0 : ℂ) 1,
      ruscheweyhLinearComb m τ lam gam δ (Complex.biUnivalentInv f) w = (q w) ^ (α : ℂ)) :
    -((psiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) / τ) * taylorCoeffZero f (m + 1) =
      (α : ℂ) * taylorCoeffZero q m := by
  have h := psiOne_mul_taylorCoeffZero_add_one_of_cpow hf.biUnivalentInv hq hq_eq
  rw [hf.taylorCoeffZero_biUnivalentInv_add_one] at h; linear_combination h
/-- Inverse `(2 * m)`-th Taylor coefficient identity for
`ruscheweyhLinearComb (biUnivalentInv f) = (q ·) ^ α`. -/
theorem phiOne_mul_inv_taylorCoeffZero_two_mul_add_one_of_cpow {m : ℕ} {τ : ℂ}
    {lam gam : ℝ} {δ : ℕ} {α : ℝ} {f q : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f)
    (hq : IsMFoldSymmetricCaratheodory m q)
    (hq_eq : ∀ w ∈ ball (0 : ℂ) 1,
      ruscheweyhLinearComb m τ lam gam δ (Complex.biUnivalentInv f) w = (q w) ^ (α : ℂ)) :
    ((phiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) / (2 * τ)) *
        (((m + 1 : ℕ) : ℂ) * (taylorCoeffZero f (m + 1)) ^ 2 - taylorCoeffZero f (2 * m + 1)) =
      ((α : ℂ) * ((α : ℂ) - 1) / 2) * (taylorCoeffZero q m) ^ 2 +
        (α : ℂ) * taylorCoeffZero q (2 * m) := by
  have h := phiOne_mul_taylorCoeffZero_two_mul_add_one_of_cpow hf.biUnivalentInv hq hq_eq
  rwa [hf.taylorCoeffZero_biUnivalentInv_two_mul_add_one] at h
/-- Antisymmetry `taylorCoeffZero p m = -taylorCoeffZero q m` when `α ≠ 0`. -/
theorem taylorCoeffZero_eq_neg_of_cpow {m : ℕ} {τ : ℂ} {lam gam : ℝ} {δ : ℕ}
    {α : ℝ} (hα : α ≠ 0) {f p q : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f)
    (hp : IsMFoldSymmetricCaratheodory m p) (hq : IsMFoldSymmetricCaratheodory m q)
    (hp_eq : ∀ z ∈ ball (0 : ℂ) 1, ruscheweyhLinearComb m τ lam gam δ f z = (p z) ^ (α : ℂ))
    (hq_eq : ∀ w ∈ ball (0 : ℂ) 1,
      ruscheweyhLinearComb m τ lam gam δ (Complex.biUnivalentInv f) w = (q w) ^ (α : ℂ)) :
    taylorCoeffZero p m = -taylorCoeffZero q m := by
  have hsum : (α : ℂ) * (taylorCoeffZero p m + taylorCoeffZero q m) = 0 := by
    linear_combination -(psiOne_mul_taylorCoeffZero_add_one_of_cpow hf hp hp_eq) -
      (neg_psiOne_mul_taylorCoeffZero_add_one_of_cpow hf hq hq_eq)
  linear_combination (mul_eq_zero.mp hsum).resolve_left (Complex.ofReal_ne_zero.mpr hα)
/-- Sum-of-squares relation between `taylorCoeffZero f (m + 1) ^ 2` and
`taylorCoeffZero p m ^ 2 + taylorCoeffZero q m ^ 2`. -/
theorem phiTwo_mul_taylorCoeffZero_add_one_sq_of_cpow {m : ℕ} {τ : ℂ}
    {lam gam : ℝ} {δ : ℕ} {α : ℝ} {f p q : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f)
    (hp : IsMFoldSymmetricCaratheodory m p) (hq : IsMFoldSymmetricCaratheodory m q)
    (hp_eq : ∀ z ∈ ball (0 : ℂ) 1, ruscheweyhLinearComb m τ lam gam δ f z = (p z) ^ (α : ℂ))
    (hq_eq : ∀ w ∈ ball (0 : ℂ) 1,
      ruscheweyhLinearComb m τ lam gam δ (Complex.biUnivalentInv f) w = (q w) ^ (α : ℂ)) :
    (2 * (phiTwo lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) ^ 2 / τ ^ 2) *
        (taylorCoeffZero f (m + 1)) ^ 2 =
      (α : ℂ) ^ 2 * ((taylorCoeffZero p m) ^ 2 + (taylorCoeffZero q m) ^ 2) := by
  have h13 := congrArg (fun z : ℂ ↦ z ^ 2) (psiOne_mul_taylorCoeffZero_add_one_of_cpow hf hp hp_eq)
  have h15 := congrArg (fun z : ℂ ↦ z ^ 2)
    (neg_psiOne_mul_taylorCoeffZero_add_one_of_cpow hf hq hq_eq)
  rw [phiTwo_apply, Complex.ofReal_pow]; rw [div_eq_mul_inv] at h13 h15 ⊢; rw [← inv_pow]
  linear_combination h13 + h15
/-- Combined second-order relation eliminating `taylorCoeffZero f (2 * m + 1)` when `α ≠ 0`. -/
theorem phiOne_mul_taylorCoeffZero_add_one_sq_of_cpow {m : ℕ} {τ : ℂ}
    {lam gam : ℝ} {δ : ℕ} {α : ℝ} (hα : α ≠ 0) {f p q : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f)
    (hp : IsMFoldSymmetricCaratheodory m p) (hq : IsMFoldSymmetricCaratheodory m q)
    (hp_eq : ∀ z ∈ ball (0 : ℂ) 1, ruscheweyhLinearComb m τ lam gam δ f z = (p z) ^ (α : ℂ))
    (hq_eq : ∀ w ∈ ball (0 : ℂ) 1,
      ruscheweyhLinearComb m τ lam gam δ (Complex.biUnivalentInv f) w = (q w) ^ (α : ℂ)) :
    (((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) /
        (2 * τ)) * (taylorCoeffZero f (m + 1)) ^ 2 =
      ((((α : ℂ) - 1) * ((δ + 1 : ℕ) : ℂ) ^ 2 * (phiTwo lam gam m : ℂ)) / (τ ^ 2 * (α : ℂ))) *
        (taylorCoeffZero f (m + 1)) ^ 2 +
      (α : ℂ) * (taylorCoeffZero p (2 * m) + taylorCoeffZero q (2 * m)) := by
  have h14 := phiOne_mul_taylorCoeffZero_two_mul_add_one_of_cpow hf hp hp_eq
  have h16 := phiOne_mul_inv_taylorCoeffZero_two_mul_add_one_of_cpow hf hq hq_eq
  have h18 := phiTwo_mul_taylorCoeffZero_add_one_sq_of_cpow hf hp hq hp_eq hq_eq
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  apply mul_left_cancel₀ hα_ne
  have hsub : (α : ℂ) * ((((α : ℂ) - 1) * ((δ + 1 : ℕ) : ℂ) ^ 2 * (phiTwo lam gam m : ℂ)) /
      (τ ^ 2 * (α : ℂ))) =
      (((α : ℂ) - 1) / 2) * (2 * (phiTwo lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) ^ 2 / τ ^ 2) := by
    rw [div_eq_mul_inv _ (τ ^ 2 * (α : ℂ)), mul_inv_rev, div_eq_mul_inv _ (τ ^ 2)]
    linear_combination (((α : ℂ) - 1) * ((δ + 1 : ℕ) : ℂ) ^ 2 * (phiTwo lam gam m : ℂ) *
      (τ ^ 2)⁻¹) * mul_inv_cancel₀ hα_ne
  linear_combination (α : ℂ) * (h14 + h16) - (((α : ℂ) - 1) / 2) * h18 -
    (taylorCoeffZero f (m + 1)) ^ 2 * hsub

/-- The denominator expression governing `taylorCoeffZero f (m + 1) ^ 2` in
$\mathcal{Q}_{\Sigma_m}$. -/
def qDenom (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (α : ℝ) : ℂ :=
  τ * (α : ℂ) * ((δ + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) +
    2 * ((1 - α : ℝ) : ℂ) * ((δ + 1 : ℕ) : ℂ) * (phiTwo lam gam m : ℂ)
/-- Definitional formula for `qDenom`. -/
theorem qDenom_def (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (α : ℝ) :
    qDenom m τ lam gam δ α =
      τ * (α : ℂ) * ((δ + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) +
        2 * ((1 - α : ℝ) : ℂ) * ((δ + 1 : ℕ) : ℂ) * (phiTwo lam gam m : ℂ) := by rfl
@[simp, grind =] theorem qDenom_apply (m : ℕ) (τ : ℂ) (lam gam : ℝ) (δ : ℕ) (α : ℝ) :
    qDenom m τ lam gam δ α =
      τ * (α : ℂ) * ((δ + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) +
        2 * ((1 - α : ℝ) : ℂ) * ((δ + 1 : ℕ) : ℂ) * (phiTwo lam gam m : ℂ) := by rfl

/-- Rational expression for `taylorCoeffZero f (m + 1) ^ 2` when `τ ≠ 0` and `qDenom ≠ 0`. -/
theorem taylorCoeffZero_add_one_sq_eq_div_qDenom {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} {δ : ℕ} {α : ℝ} (hDenom : qDenom m τ lam gam δ α ≠ 0) {f p q : ℂ → ℂ}
    (hf : IsMFoldBiUnivalent m f) (hp : IsMFoldSymmetricCaratheodory m p)
    (hq : IsMFoldSymmetricCaratheodory m q)
    (hp_eq : ∀ z ∈ ball (0 : ℂ) 1, ruscheweyhLinearComb m τ lam gam δ f z = (p z) ^ (α : ℂ))
    (hq_eq : ∀ w ∈ ball (0 : ℂ) 1,
      ruscheweyhLinearComb m τ lam gam δ (Complex.biUnivalentInv f) w = (q w) ^ (α : ℂ)) :
    (taylorCoeffZero f (m + 1)) ^ 2 =
      2 * τ ^ 2 * (α : ℂ) ^ 2 * (taylorCoeffZero p (2 * m) + taylorCoeffZero q (2 * m)) /
        (((δ + 1 : ℕ) : ℂ) * qDenom m τ lam gam δ α) := by
  have h14 := phiOne_mul_taylorCoeffZero_two_mul_add_one_of_cpow hf hp hp_eq
  have h16 := phiOne_mul_inv_taylorCoeffZero_two_mul_add_one_of_cpow hf hq hq_eq
  have h18 := phiTwo_mul_taylorCoeffZero_add_one_sq_of_cpow hf hp hq hp_eq hq_eq
  have hδ : ((δ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero δ)
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero hτ)] at h14 h16
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hτ)] at h18
  rw [eq_div_iff (mul_ne_zero hδ hDenom), qDenom_apply, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination τ * (α : ℂ) * (h14 + h16) + (1 - (α : ℂ)) * h18
/-- Difference identity between the forward and inverse $(2m)$-th coefficient equations. -/
theorem phiOne_mul_sub_taylorCoeffZero_two_mul_add_one_of_cpow {m : ℕ} {τ : ℂ}
    {lam gam : ℝ} {δ : ℕ} {α : ℝ} {f p q : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f)
    (hp : IsMFoldSymmetricCaratheodory m p) (hq : IsMFoldSymmetricCaratheodory m q)
    (hp_eq : ∀ z ∈ ball (0 : ℂ) 1, ruscheweyhLinearComb m τ lam gam δ f z = (p z) ^ (α : ℂ))
    (hq_eq : ∀ w ∈ ball (0 : ℂ) 1,
      ruscheweyhLinearComb m τ lam gam δ (Complex.biUnivalentInv f) w = (q w) ^ (α : ℂ)) :
    ((phiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) / τ) *
        taylorCoeffZero f (2 * m + 1) -
      ((phiOne lam gam m : ℂ) * ((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) /
          (2 * τ)) * (taylorCoeffZero f (m + 1)) ^ 2 =
      ((α : ℂ) * ((α : ℂ) - 1) / 2) * ((taylorCoeffZero p m) ^ 2 - (taylorCoeffZero q m) ^ 2) +
        (α : ℂ) * (taylorCoeffZero p (2 * m) - taylorCoeffZero q (2 * m)) := by
  have h14 := phiOne_mul_taylorCoeffZero_two_mul_add_one_of_cpow hf hp hp_eq
  have h16 := phiOne_mul_inv_taylorCoeffZero_two_mul_add_one_of_cpow hf hq hq_eq
  rw [div_eq_mul_inv _ (2 * τ), mul_inv_rev] at h14 h16 ⊢
  rw [div_eq_mul_inv _ τ]; linear_combination h14 - h16
/-- Exact representation of `taylorCoeffZero f (2 * m + 1)` for `τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`, and
`α ≠ 0`. -/
theorem taylorCoeffZero_two_mul_add_one_eq_of_cpow {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {α : ℝ} (hα : α ≠ 0)
    {f p q : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f) (hp : IsMFoldSymmetricCaratheodory m p)
    (hq : IsMFoldSymmetricCaratheodory m q)
    (hp_eq : ∀ z ∈ ball (0 : ℂ) 1, ruscheweyhLinearComb m τ lam gam δ f z = (p z) ^ (α : ℂ))
    (hq_eq : ∀ w ∈ ball (0 : ℂ) 1,
      ruscheweyhLinearComb m τ lam gam δ (Complex.biUnivalentInv f) w = (q w) ^ (α : ℂ)) :
    taylorCoeffZero f (2 * m + 1) =
      τ * (α : ℂ) * (taylorCoeffZero p (2 * m) - taylorCoeffZero q (2 * m)) /
          (((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) * (phiOne lam gam m : ℂ)) +
        τ ^ 2 * (α : ℂ) ^ 2 * ((m + 1 : ℕ) : ℂ) *
            ((taylorCoeffZero p m) ^ 2 + (taylorCoeffZero q m) ^ 2) /
          (4 * ((δ + 1 : ℕ) : ℂ) ^ 2 * (phiTwo lam gam m : ℂ)) := by
  have h17 := taylorCoeffZero_eq_neg_of_cpow hα hf hp hq hp_eq hq_eq
  have h18 := phiTwo_mul_taylorCoeffZero_add_one_sq_of_cpow hf hp hq hp_eq hq_eq
  have h21 := phiOne_mul_sub_taylorCoeffZero_two_mul_add_one_of_cpow hf hp hq hp_eq hq_eq
  rw [h17, neg_sq, sub_self, mul_zero, zero_add] at h21
  have hδ1 : ((δ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero δ)
  have hδ2 : ((δ + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hphi1 : (phiOne lam gam m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (phiOne_pos hlam hgam m).ne'
  have hphi2 : (phiTwo lam gam m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (phiTwo_pos hlam hgam m).ne'
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hτ)] at h18
  have ha_sq : (taylorCoeffZero f (m + 1)) ^ 2 =
      τ ^ 2 * (α : ℂ) ^ 2 * ((taylorCoeffZero p m) ^ 2 + (taylorCoeffZero q m) ^ 2) /
        (2 * ((δ + 1 : ℕ) : ℂ) ^ 2 * (phiTwo lam gam m : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hδ1)) hphi2)]
    linear_combination h18
  apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero (mul_ne_zero hδ1 hδ2) hphi1) hτ)
  have hmul21 : (((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) / τ) *
      taylorCoeffZero f (2 * m + 1) =
      (α : ℂ) * (taylorCoeffZero p (2 * m) - taylorCoeffZero q (2 * m)) +
        (((δ + 1 : ℕ) : ℂ) * ((δ + 2 : ℕ) : ℂ) * (phiOne lam gam m : ℂ) * ((m + 1 : ℕ) : ℂ) /
          (2 * τ)) * (taylorCoeffZero f (m + 1)) ^ 2 := by linear_combination h21
  rw [hmul21, ha_sq]; field_simp [hτ, hδ1, hδ2, hphi1, hphi2]; ring

end CaratheodoryPowerAndIdentities

/-! ### Main coefficient bounds and denominator non-vanishing -/

section MainBounds

/-- **Bound on `‖taylorCoeffZero f (m + 1)‖` for `f ∈ IsInQBiUnivalent`**: when `τ ≠ 0`,
`0 < α ≤ 1`, and `qDenom m τ lam gam δ α ≠ 0`,
`‖a_{m+1}‖ ≤ 2 * √2 * ‖τ‖ * α / √((δ + 1) * ‖qDenom m τ lam gam δ α‖)`. -/
theorem norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} {δ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hDenom : qDenom m τ lam gam δ α ≠ 0) {f : ℂ → ℂ}
    (hf : IsInQBiUnivalent m τ lam gam δ α f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤
      2 * Real.sqrt 2 * ‖τ‖ * α /
        Real.sqrt (((δ + 1 : ℕ) : ℝ) * ‖qDenom m τ lam gam δ α‖) := by
  have hm := hf.one_le
  obtain ⟨p, q, hp, hq, hp_eq, hq_eq⟩ := exists_caratheodory_cpow_of_isInQBiUnivalent hα0 hα1 hf
  have h20 := congrArg norm
    (taylorCoeffZero_add_one_sq_eq_div_qDenom hτ hDenom hf.isMFoldBiUnivalent hp hq hp_eq hq_eq)
  have hp2m := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hp.isNormalizedCaratheodory
    (by omega : 1 ≤ 2 * m)
  have hq2m := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hq.isNormalizedCaratheodory
    (by omega : 1 ≤ 2 * m)
  have hsum_le : ‖taylorCoeffZero p (2 * m) + taylorCoeffZero q (2 * m)‖ ≤ 4 :=
    (norm_add_le _ _).trans (by linarith)
  have hden_pos : 0 < ((δ + 1 : ℕ) : ℝ) * ‖qDenom m τ lam gam δ α‖ :=
    mul_pos (by positivity) (norm_pos_iff.mpr hDenom)
  rw [norm_pow, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hα0.le, norm_mul, Complex.norm_natCast] at h20
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h20, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hden_pos.le]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)) hden_pos.le

/-- Cleared-denominator form of the $(m + 1)$-th coefficient bound for `f ∈ IsInQBiUnivalent`,
valid unconditionally for all `τ ≠ 0` and `0 < α ≤ 1` (including when `qDenom = 0`). -/
theorem norm_taylorCoeffZero_add_one_mul_sqrt_qDenom_le {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} {δ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsInQBiUnivalent m τ lam gam δ α f) :
    ‖taylorCoeffZero f (m + 1)‖ *
        Real.sqrt (((δ + 1 : ℕ) : ℝ) * ‖qDenom m τ lam gam δ α‖) ≤
      2 * Real.sqrt 2 * ‖τ‖ * α := by
  by_cases hDenom : qDenom m τ lam gam δ α = 0
  · rw [hDenom, norm_zero, mul_zero, Real.sqrt_zero, mul_zero]
    positivity
  · have hpos : 0 < Real.sqrt (((δ + 1 : ℕ) : ℝ) * ‖qDenom m τ lam gam δ α‖) :=
      Real.sqrt_pos.mpr (mul_pos (by positivity) (norm_pos_iff.mpr hDenom))
    exact (le_div_iff₀ hpos).mp
      (norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent hτ hα0 hα1 hDenom hf)

/-- **Automatic non-vanishing of `qDenom`**: for `τ ≠ 0`, `0 ≤ lam`, `0 ≤ gam`, and `0 < α ≤ 1`,
if `0 ≤ τ.re ∨ τ.im ≠ 0 ∨ α = 1`, then `qDenom m τ lam gam δ α ≠ 0`. -/
theorem qDenom_ne_zero_of_re_nonneg_or_im_ne_zero_or_eq_one {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (h : 0 ≤ τ.re ∨ τ.im ≠ 0 ∨ α = 1) :
    qDenom m τ lam gam δ α ≠ 0 := by
  let A : ℝ := α * ((δ + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * phiOne lam gam m
  let B : ℝ := 2 * (1 - α) * ((δ + 1 : ℕ) : ℝ) * phiTwo lam gam m
  have hA_pos : 0 < A := mul_pos (mul_pos (mul_pos hα0 (by positivity)) (by positivity))
    (phiOne_pos hlam hgam m)
  have hB_nonneg : 0 ≤ B := mul_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hα1)) (by positivity))
    (phiTwo_pos hlam hgam m).le
  have hq_eq : qDenom m τ lam gam δ α = τ * (A : ℂ) + (B : ℂ) := by
    rw [qDenom_apply]; dsimp only [A, B]; push_cast; ring
  intro hzero; rw [hq_eq] at hzero
  have hre : τ.re * A + B = 0 := by
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hzero
  have him : τ.im * A = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hzero
  have him0 : τ.im = 0 := (mul_eq_zero.mp him).resolve_right hA_pos.ne'
  have hre_ne : τ.re ≠ 0 := fun hr0 ↦ hτ (Complex.ext hr0 him0)
  rcases h with hre_nonneg | him_ne | rfl
  · linarith [mul_pos (lt_of_le_of_ne hre_nonneg hre_ne.symm) hA_pos]
  · exact him_ne him0
  · have hB0 : B = 0 := by dsimp only [B]; ring
    rw [hB0, add_zero] at hre
    exact hre_ne ((mul_eq_zero.mp hre).resolve_right hA_pos.ne')

/-- Hypothesis-free specialization of `norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent` when
`0 ≤ τ.re ∨ τ.im ≠ 0 ∨ α = 1`. -/
theorem norm_taylorCoeffZero_add_one_le_of_re_nonneg_or_im_ne_zero_or_eq_one {m : ℕ} {τ : ℂ}
    (hτ : τ ≠ 0) {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (h : 0 ≤ τ.re ∨ τ.im ≠ 0 ∨ α = 1) {f : ℂ → ℂ}
    (hf : IsInQBiUnivalent m τ lam gam δ α f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤
      2 * Real.sqrt 2 * ‖τ‖ * α /
        Real.sqrt (((δ + 1 : ℕ) : ℝ) * ‖qDenom m τ lam gam δ α‖) :=
  norm_taylorCoeffZero_add_one_le_of_isInQBiUnivalent hτ hα0 hα1
    (qDenom_ne_zero_of_re_nonneg_or_im_ne_zero_or_eq_one hτ hlam hgam hα0 hα1 h) hf

/-- **Unconditional companion bound on `‖taylorCoeffZero f (m + 1)‖`**: valid for all `τ ≠ 0`,
`0 ≤ lam`, `0 ≤ gam`, and `0 < α ≤ 1`, including at resonant parameters where `qDenom = 0`. -/
theorem norm_taylorCoeffZero_add_one_le_unconditional_of_isInQBiUnivalent {m : ℕ} {τ : ℂ}
    (hτ : τ ≠ 0) {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInQBiUnivalent m τ lam gam δ α f) :
    ‖taylorCoeffZero f (m + 1)‖ ≤
      2 * ‖τ‖ * α / (((δ + 1 : ℕ) : ℝ) * Real.sqrt (phiTwo lam gam m)) := by
  obtain ⟨p, _, hp, _, hp_eq, _⟩ := exists_caratheodory_cpow_of_isInQBiUnivalent hα0 hα1 hf
  have h13 := congrArg norm
    (psiOne_mul_taylorCoeffZero_add_one_of_cpow hf.isMFoldBiUnivalent hp hp_eq)
  have hpsi_pos : 0 < psiOne lam gam m := psiOne_pos hlam hgam m
  have hpm :=
    norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hp.isNormalizedCaratheodory hf.one_le
  rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpsi_pos.le,
    Complex.norm_natCast, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le] at h13
  rw [sqrt_phiTwo hlam hgam m, le_div_iff₀ (mul_pos (by positivity) hpsi_pos)]
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  have hmul : ‖taylorCoeffZero f (m + 1)‖ * (((δ + 1 : ℕ) : ℝ) * psiOne lam gam m) =
      ‖τ‖ * (α * ‖taylorCoeffZero p m‖) := by
    calc ‖taylorCoeffZero f (m + 1)‖ * (((δ + 1 : ℕ) : ℝ) * psiOne lam gam m)
        = ‖τ‖ * (psiOne lam gam m * ((δ + 1 : ℕ) : ℝ) / ‖τ‖ *
            ‖taylorCoeffZero f (m + 1)‖) := by field_simp [hτ_pos.ne']
      _ = ‖τ‖ * (α * ‖taylorCoeffZero p m‖) := by rw [h13]
  rw [hmul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpm hα0.le) hτ_pos.le).trans_eq
    (by ring)

/-- **Bound on `‖taylorCoeffZero f (2 * m + 1)‖` for `f ∈ IsInQBiUnivalent`**: for all `τ ≠ 0`,
`0 ≤ lam`, `0 ≤ gam`, and `0 < α ≤ 1`,
`‖a_{2m+1}‖ ≤ 4 * ‖τ‖ * α / ((δ + 1)(δ + 2) Φ₁) + 2 * ‖τ‖^2 * α^2 * (m + 1) / ((δ + 1)^2 Φ₂)`. -/
theorem norm_taylorCoeffZero_two_mul_add_one_le_of_isInQBiUnivalent {m : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    {lam gam : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) {δ : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInQBiUnivalent m τ lam gam δ α f) :
    ‖taylorCoeffZero f (2 * m + 1)‖ ≤
      4 * ‖τ‖ * α / (((δ + 1 : ℕ) : ℝ) * ((δ + 2 : ℕ) : ℝ) * phiOne lam gam m) +
        2 * ‖τ‖ ^ 2 * α ^ 2 * ((m + 1 : ℕ) : ℝ) /
          (((δ + 1 : ℕ) : ℝ) ^ 2 * phiTwo lam gam m) := by
  have hm := hf.one_le
  obtain ⟨p, q, hp, hq, hp_eq, hq_eq⟩ := exists_caratheodory_cpow_of_isInQBiUnivalent hα0 hα1 hf
  have h22 := taylorCoeffZero_two_mul_add_one_eq_of_cpow hτ hlam hgam
    hα0.ne' hf.isMFoldBiUnivalent hp hq hp_eq hq_eq
  have hphi1_pos := phiOne_pos hlam hgam m; have hphi2_pos := phiTwo_pos hlam hgam m
  have hp_m :=
    norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hp.isNormalizedCaratheodory hm
  have hq_m :=
    norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hq.isNormalizedCaratheodory hm
  have hp_2m := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory
    hp.isNormalizedCaratheodory (by omega : 1 ≤ 2 * m)
  have hq_2m := norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory
    hq.isNormalizedCaratheodory (by omega : 1 ≤ 2 * m)
  have hdiff_le : ‖taylorCoeffZero p (2 * m) - taylorCoeffZero q (2 * m)‖ ≤ 4 :=
    (norm_sub_le _ _).trans (by linarith)
  have hsq_le : ‖(taylorCoeffZero p m) ^ 2 + (taylorCoeffZero q m) ^ 2‖ ≤ 8 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow]; nlinarith [norm_nonneg (taylorCoeffZero p m),
      norm_nonneg (taylorCoeffZero q m)]
  rw [h22]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le, norm_mul,
      norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hphi1_pos.le]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans_eq (by ring)) (by positivity)
  · rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hα0.le, Complex.norm_natCast, norm_mul, norm_mul, Complex.norm_ofNat,
      norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hphi2_pos.le,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ ‖τ‖ ^ 2 * α ^ 2 *
      ((m + 1 : ℕ) : ℝ) * (((δ + 1 : ℕ) : ℝ) ^ 2 * phiTwo lam gam m))
    linarith

end MainBounds
end Papers.arxiv_2304_11571
