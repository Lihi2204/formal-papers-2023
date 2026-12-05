module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Mohamed Maghenem,
and Emmanuel Witrant, "On the Intelligent Proportional Controller Applied to Linear Systems",
arXiv:2309.06992 (v1), https://arxiv.org/abs/2309.06992. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.NeutralDelay.QuasiPolynomial
public import PaperLib.Analysis.ODE.RetardedEquation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Closed-Loop Reduction of the Intelligent Proportional Controller on Linear Systems

Formalization of Sections II, III, and IV-A of Mohamed Camil Belhadjoudja, Mohamed Maghenem, and
Emmanuel Witrant, *On the Intelligent Proportional Controller Applied to Linear Systems*
(`arXiv:2309.06992v1`, `MFC.tex`): descending-order linear
differential operators and characteristic polynomials; the ultra-local model, intelligent
proportional (iP) controller, exact-compensation stability criterion $K > 0$, and delayed
estimator; neutral, advanced-type, and $(b + 1)$-order PD-controlled delay systems with Krall's
characteristic root chains; and the closed-loop PD reduction and three-regime trichotomy.

## Main declarations

* Operators & polynomials: `linearDiffOp`, `linearDiffOp_re_mul_exp`, `descendingPoly`,
  `aeval_descendingPoly`, `natDegree_descendingPoly`, `leadingCoeff_descendingPoly`,
  `descendingPoly_ne_zero`.
* Section II: `ultraLocalF`, `deriv_eq_add_ultraLocalF`,
  `ipControlLaw`, `ipControlLaw_ultraLocalF_iff`, `expStable_exact_ip_iff_pos`,
  `delayedEstF`, `ipControlLaw_delayedEstF_eq`, `IsIPClosedLoopSol`,
  `IsExpStableIPClosedLoop`, `IsStableIPClosedLoop`,
  `IsExpStableIPClosedLoop.isStableIPClosedLoop`.
* Section III: `IsNeutralDelayScalarSol`, `neutralCharFun`,
  `exists_neutral_char_root_chain`, `IsAdvancedDelayScalarSol`, `advancedCharFun`,
  `advanced_char_root_properties`, `exists_re_tendsto_atTop_advancedCharFun`,
  `IsNeutralPDSol`, `IsExpStableNeutralPD`, `IsExpStabilizableByPD`,
  `neutralPDClosedLoopCoeff`, `linearDiffOp_neutralPDClosedLoopCoeff`,
  `isNeutralDelayScalarSol_of_isNeutralPDSol`,
  `exists_isAdvancedDelayScalarSol_of_isNeutralPDSol`.
* Section IV-A: `ipEquivalentPDGains`,
  `descendingPoly_ipEquivalentPDGains`, `isNeutralPDSol_of_isIPClosedLoopSol`,
  `ipClosedLoop_trichotomy`.

## Source correspondence

* `MFC.tex` (`arXiv:2309.06992v1`):
  * Section II (`\label{problem_statement}`, `\eqref{eq.1}`, `\eqref{eq.9}`, `\eqref{eq.10}`):
    `ultraLocalF`, `ipControlLaw`, `ipControlLaw_ultraLocalF_iff`,
    `expStable_exact_ip_iff_pos`, `delayedEstF`, `IsIPClosedLoopSol`,
    `IsExpStableIPClosedLoop`, `IsStableIPClosedLoop`.
  * Section III (`\label{preliminaries}`, `\eqref{eq.2-}`, `\eqref{eq.5}`,
    `\eqref{eq.2--}`, `\eqref{eq.6}`, `\eqref{eq.2}`, `\eqref{eq.4}`,
    `\eqref{eqad}`): `IsNeutralDelayScalarSol`, `neutralCharFun`,
    `exists_neutral_char_root_chain`, `IsAdvancedDelayScalarSol`, `advancedCharFun`,
    `advanced_char_root_properties`, `IsNeutralPDSol`, `IsExpStabilizableByPD`,
    `isNeutralDelayScalarSol_of_isNeutralPDSol`,
    `exists_isAdvancedDelayScalarSol_of_isNeutralPDSol`.
  * Section IV-A (`\label{thm1}`, `\eqref{eq.11}`): `ipEquivalentPDGains`,
    `descendingPoly_ipEquivalentPDGains`, `isNeutralPDSol_of_isIPClosedLoopSol`,
    `ipClosedLoop_trichotomy`.

## Formalization Notes

* Standing positivity of $\tau \in \mathbb{R}_{>0}$ from Section I (Notation) is made explicit as
  `(hτ : 0 < τ)` where required.
* In item 2 of `\label{rem1}` ($a = b + 1$ and $\alpha_i = K_{di}$ for all $i$), unshifted terms
  cancel on $t \ge 0$, leaving `linearDiffOp α y (t - τ) = 0` for $t \ge 0$.
-/

@[expose] public section

open Filter Polynomial Set
open scoped Topology

namespace Papers.arxiv_2309_06992

section DescendingOperators

/-- Constant-coefficient scalar linear differential operator $\sum_{i=0}^n c_i y^{(n - i)}(t)$. -/
noncomputable def linearDiffOp {n : ℕ} (c : Fin (n + 1) → ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), c i * iteratedDeriv (n - (i : ℕ)) y t
theorem linearDiffOp_def {n : ℕ} (c : Fin (n + 1) → ℝ) (y : ℝ → ℝ) :
    linearDiffOp c y = fun t ↦ ∑ i : Fin (n + 1), c i * iteratedDeriv (n - (i : ℕ)) y t := rfl
@[simp, grind =] theorem linearDiffOp_apply {n : ℕ} (c : Fin (n + 1) → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    linearDiffOp c y t = ∑ i : Fin (n + 1), c i * iteratedDeriv (n - (i : ℕ)) y t := rfl
/-- `linearDiffOp` maps the zero function to `0`. -/
theorem linearDiffOp_zero_right {n : ℕ} (c : Fin (n + 1) → ℝ) (t : ℝ) :
    linearDiffOp c 0 t = 0 := by simp [linearDiffOp_apply]
/-- Pointwise additivity of `linearDiffOp` for functions that are $C^n$ at `t`. -/
theorem linearDiffOp_add {n : ℕ} (c : Fin (n + 1) → ℝ) {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hy₁ : ContDiffAt ℝ n y₁ t) (hy₂ : ContDiffAt ℝ n y₂ t) :
    linearDiffOp c (y₁ + y₂) t = linearDiffOp c y₁ t + linearDiffOp c y₂ t := by
  simp only [linearDiffOp_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ((n - (i : ℕ) : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
    exact_mod_cast Nat.sub_le n (i : ℕ)
  rw [iteratedDeriv_add (hy₁.of_le hi) (hy₂.of_le hi), mul_add]
/-- Pointwise real-scalar homogeneity of `linearDiffOp`. -/
theorem linearDiffOp_smul {n : ℕ} (c : Fin (n + 1) → ℝ) (r : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    linearDiffOp c (r • y) t = r * linearDiffOp c y t := by
  simp only [linearDiffOp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_const_smul_field, smul_eq_mul]; ring
/-- Pointwise subtractivity of `linearDiffOp` for functions that are $C^n$ at `t`. -/
theorem linearDiffOp_sub {n : ℕ} (c : Fin (n + 1) → ℝ) {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hy₁ : ContDiffAt ℝ n y₁ t) (hy₂ : ContDiffAt ℝ n y₂ t) :
    linearDiffOp c (y₁ - y₂) t = linearDiffOp c y₁ t - linearDiffOp c y₂ t := by
  have hy₂_neg : ContDiffAt ℝ n (-y₂) t := hy₂.neg
  have hneg : linearDiffOp c (-y₂) t = -linearDiffOp c y₂ t := by
    simpa only [neg_one_smul, neg_one_mul] using linearDiffOp_smul c (-1) y₂ t
  rw [sub_eq_add_neg, linearDiffOp_add c hy₁ hy₂_neg, hneg, sub_eq_add_neg]
/-- Time-shift equivariance of `linearDiffOp`. -/
theorem linearDiffOp_comp_sub_const {n : ℕ} (c : Fin (n + 1) → ℝ) (y : ℝ → ℝ) (τ t : ℝ) :
    linearDiffOp c (fun s ↦ y (s - τ)) t = linearDiffOp c y (t - τ) := by
  simp only [linearDiffOp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_comp_sub_const]
private lemma continuous_linearDiffOp {n : ℕ} (c : Fin (n + 1) → ℝ) {y : ℝ → ℝ}
    (hy : ContDiff ℝ n y) : Continuous (linearDiffOp c y) := by
  rw [linearDiffOp_def]
  have hcont : ∀ i : Fin (n + 1), Continuous (fun t ↦ iteratedDeriv (n - (i : ℕ)) y t) :=
    fun i ↦ hy.continuous_iteratedDeriv (n - (i : ℕ)) (by exact_mod_cast Nat.sub_le n (i : ℕ))
  fun_prop
/-- Zeroth-order evaluation of `linearDiffOp`: $c_0 y(t)$. -/
theorem linearDiffOp_fin_one (c : Fin 1 → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    linearDiffOp c y t = c 0 * y t := by simp [linearDiffOp_apply]
/-- First-order evaluation of `linearDiffOp`: $c_0 y'(t) + c_1 y(t)$. -/
theorem linearDiffOp_fin_two (c : Fin 2 → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    linearDiffOp c y t = c 0 * deriv y t + c 1 * y t := by
  rw [linearDiffOp_apply, Fin.sum_univ_two]; simp [iteratedDeriv_one]
/-- Second-order evaluation of `linearDiffOp`: $c_0 y''(t) + c_1 y'(t) + c_2 y(t)$. -/
theorem linearDiffOp_fin_three (c : Fin 3 → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    linearDiffOp c y t = c 0 * iteratedDeriv 2 y t + c 1 * deriv y t + c 2 * y t := by
  rw [linearDiffOp_apply, Fin.sum_univ_three]; simp [iteratedDeriv_one, add_assoc]

/-- Characteristic polynomial $\sum_{i=0}^n c_i X^{n - i} \in \mathbb{R}[X]$ of `c`. -/
noncomputable def descendingPoly {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (n + 1), Polynomial.monomial (n - (i : ℕ)) (c i)
theorem descendingPoly_def {n : ℕ} (c : Fin (n + 1) → ℝ) :
    descendingPoly c = ∑ i : Fin (n + 1), Polynomial.monomial (n - (i : ℕ)) (c i) := rfl
@[simp, grind =] theorem coeff_descendingPoly {n : ℕ} (c : Fin (n + 1) → ℝ) (k : ℕ) :
    (descendingPoly c).coeff k = if hk : k ≤ n then c ⟨n - k, by omega⟩ else 0 := by
  rw [descendingPoly_def, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨n - k, by omega⟩]
    · simp [Nat.sub_sub_self hk]
    · intro i _ hi
      have hi_val : (i : ℕ) ≠ n - k := Fin.val_ne_of_ne hi
      simp [show n - (i : ℕ) ≠ k by omega]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [show n - (i : ℕ) ≠ k by omega]
/-- Evaluation of `descendingPoly c` at $z \in \mathbb{C}$. -/
theorem aeval_descendingPoly {n : ℕ} (c : Fin (n + 1) → ℝ) (z : ℂ) :
    Polynomial.aeval z (descendingPoly c) = ∑ i : Fin (n + 1), (c i : ℂ) * z ^ (n - (i : ℕ)) := by
  rw [descendingPoly_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.aeval_monomial]
/-- When `c 0 ≠ 0`, `descendingPoly c` has exact degree `n`. -/
theorem natDegree_descendingPoly {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : c 0 ≠ 0) :
    (descendingPoly c).natDegree = n :=
  le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      simp [coeff_descendingPoly, Nat.not_le.mpr hk])
    (Polynomial.le_natDegree_of_ne_zero (by simpa [coeff_descendingPoly] using hc))
/-- When `c 0 ≠ 0`, the leading coefficient of `descendingPoly c` is `c 0`. -/
theorem leadingCoeff_descendingPoly {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : c 0 ≠ 0) :
    (descendingPoly c).leadingCoeff = c 0 := by
  rw [Polynomial.leadingCoeff, natDegree_descendingPoly hc]; simp [coeff_descendingPoly]
/-- When `c 0 ≠ 0`, `descendingPoly c` is nonzero. -/
theorem descendingPoly_ne_zero {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : c 0 ≠ 0) :
    descendingPoly c ≠ 0 := fun h ↦ hc (by simpa [h] using (coeff_descendingPoly c n).symm)
private lemma hasDerivAt_re_mul_exp (w z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (w * Complex.exp (z * (s : ℂ))).re)
      (w * z * Complex.exp (z * (t : ℂ))).re t := by
  have hd_lin : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) (z * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd_lin.cexp.const_mul w)).congr_deriv
    (by simp only [Complex.reCLM_apply]; congr 1; ring)
private lemma iteratedDeriv_re_mul_exp (k : ℕ) (w z : ℂ) :
    iteratedDeriv k (fun s : ℝ ↦ (w * Complex.exp (z * (s : ℂ))).re) =
      fun s : ℝ ↦ (w * z ^ k * Complex.exp (z * (s : ℂ))).re := by
  induction k with
  | zero => ext s; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext s
    rw [(hasDerivAt_re_mul_exp (w * z ^ k) z s).deriv]; simp [pow_succ, mul_assoc]
/-- Modal action of `linearDiffOp c` on exponential modes $s \mapsto \mathrm{Re}(w e^{zs})$. -/
theorem linearDiffOp_re_mul_exp {n : ℕ} (c : Fin (n + 1) → ℝ) (w z : ℂ) (t : ℝ) :
    linearDiffOp c (fun s ↦ (w * Complex.exp (z * (s : ℂ))).re) t =
      (w * Polynomial.aeval z (descendingPoly c) * Complex.exp (z * (t : ℂ))).re := by
  rw [linearDiffOp_apply, aeval_descendingPoly]
  have hsum : (w * (∑ i : Fin (n + 1), (c i : ℂ) * z ^ (n - (i : ℕ))) * Complex.exp (z * (t : ℂ))) =
      ∑ i : Fin (n + 1), (c i : ℂ) * (w * z ^ (n - (i : ℕ)) * Complex.exp (z * (t : ℂ))) := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_re_mul_exp, Complex.re_ofReal_mul]

end DescendingOperators

section ProblemStatement

/-- Lumped ultra-local term $F(t) = \dot{y}(t) - \alpha u(t)$. -/
noncomputable def ultraLocalF (αCtrl : ℝ) (y u : ℝ → ℝ) (t : ℝ) : ℝ := deriv y t - αCtrl * u t
theorem ultraLocalF_def (αCtrl : ℝ) (y u : ℝ → ℝ) :
    ultraLocalF αCtrl y u = fun t ↦ deriv y t - αCtrl * u t := rfl
@[simp, grind =] theorem ultraLocalF_apply (αCtrl : ℝ) (y u : ℝ → ℝ) (t : ℝ) :
    ultraLocalF αCtrl y u t = deriv y t - αCtrl * u t := rfl
/-- Ultra-local identity $\dot{y}(t) = \alpha u(t) + F(t)$ along arbitrary trajectories. -/
theorem deriv_eq_add_ultraLocalF (αCtrl : ℝ) (y u : ℝ → ℝ) (t : ℝ) :
    deriv y t = αCtrl * u t + ultraLocalF αCtrl y u t := by simp [ultraLocalF_apply]

/-- Intelligent proportional (iP) control law $u(t) = \alpha^{-1}(-K y(t) - \hat{F}(t))$. -/
noncomputable def ipControlLaw (αCtrl K : ℝ) (Fhat y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / αCtrl) * (-K * y t - Fhat t)
theorem ipControlLaw_def (αCtrl K : ℝ) (Fhat y : ℝ → ℝ) :
    ipControlLaw αCtrl K Fhat y = fun t ↦ (1 / αCtrl) * (-K * y t - Fhat t) := rfl
@[simp, grind =] theorem ipControlLaw_apply (αCtrl K : ℝ) (Fhat y : ℝ → ℝ) (t : ℝ) :
    ipControlLaw αCtrl K Fhat y t = (1 / αCtrl) * (-K * y t - Fhat t) := rfl
/-- Exact-compensation property: when `αCtrl ≠ 0` and $\hat{F} = F$, $u(t)$ satisfies the iP law
iff $\dot{y}(t) = -K y(t)$. -/
theorem ipControlLaw_ultraLocalF_iff {αCtrl K : ℝ} (hα : αCtrl ≠ 0) (y u : ℝ → ℝ) (t : ℝ) :
    u t = ipControlLaw αCtrl K (ultraLocalF αCtrl y u) y t ↔ deriv y t = -K * y t := by
  simp only [ipControlLaw_apply, ultraLocalF_apply]; constructor <;> intro h
  · have hmul := congrArg (αCtrl * ·) h; field_simp [hα] at hmul; linarith
  · rw [h]; field_simp [hα]; ring
private lemma eq_mul_exp_of_hasDerivAt_neg_mul {K : ℝ} {y : ℝ → ℝ}
    (hy : ∀ t : ℝ, HasDerivAt y (-K * y t) t) (t : ℝ) : y t = y 0 * Real.exp (-K * t) := by
  let g : ℝ → ℝ := fun s ↦ y s * Real.exp (K * s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (K * r)) (Real.exp (K * s) * K) s := by
      simpa using ((hasDerivAt_id s).const_mul K).exp
    convert (hy s).mul hd_exp using 1; ring
  have hmul := congrArg (· * Real.exp (-K * t)) (is_const_of_deriv_eq_zero
    (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv) t 0)
  dsimp [g] at hmul
  rw [mul_assoc, ← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero, mul_one,
    mul_zero, Real.exp_zero, mul_one] at hmul; exact hmul
/-- Exponential stability of the exact-compensation ODE $\dot{y} = -K y$ holds iff $K > 0$. -/
theorem expStable_exact_ip_iff_pos (K : ℝ) :
    (∃ κ > 0, ∃ σ > 0, ∀ y : ℝ → ℝ, (∀ t : ℝ, HasDerivAt y (-K * y t) t) →
      ∀ t : ℝ, 0 ≤ t → |y t| ≤ |y 0| * κ * Real.exp (-σ * t)) ↔ 0 < K := by
  constructor
  · rintro ⟨κ, hκ, σ, hσ, hbound⟩; by_contra! hK
    let y : ℝ → ℝ := fun s ↦ Real.exp (-K * s)
    have hy : ∀ s : ℝ, HasDerivAt y (-K * y s) s := fun s ↦ by
      simpa [y, mul_comm, mul_left_comm] using ((hasDerivAt_id s).const_mul (-K)).exp
    let t : ℝ := max 1 ((Real.log κ + 1) / σ)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hσt : Real.log κ + 1 ≤ t * σ := (div_le_iff₀ hσ).mp (le_max_right 1 _)
    have hle := hbound y hy t ht_pos.le
    have hyt_ge : 1 ≤ |y t| := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.one_le_exp (by nlinarith)
    have hrhs_lt : |y 0| * κ * Real.exp (-σ * t) < 1 := by
      rw [show |y 0| = 1 by simp [y], one_mul, ← Real.exp_log hκ, ← Real.exp_add]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  · exact fun hK ↦ ⟨1, zero_lt_one, K, hK, fun y hy t _ ↦ by
      rw [eq_mul_exp_of_hasDerivAt_neg_mul hy t, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]⟩

/-- Time-delayed ultra-local estimator $\hat{F}(t) = \dot{y}(t) - \alpha u(t - \tau)$. -/
noncomputable def delayedEstF (αCtrl τ : ℝ) (y u : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv y t - αCtrl * u (t - τ)
theorem delayedEstF_def (αCtrl τ : ℝ) (y u : ℝ → ℝ) :
    delayedEstF αCtrl τ y u = fun t ↦ deriv y t - αCtrl * u (t - τ) := rfl
@[simp, grind =] theorem delayedEstF_apply (αCtrl τ : ℝ) (y u : ℝ → ℝ) (t : ℝ) :
    delayedEstF αCtrl τ y u t = deriv y t - αCtrl * u (t - τ) := rfl
/-- Explicit recurrence form of the delayed iP control law when `αCtrl ≠ 0`. -/
theorem ipControlLaw_delayedEstF_eq {αCtrl : ℝ} (hα : αCtrl ≠ 0) (K τ : ℝ) (y u : ℝ → ℝ)
    (t : ℝ) : ipControlLaw αCtrl K (delayedEstF αCtrl τ y u) y t =
      u (t - τ) - (1 / αCtrl) * (K * y t + deriv y t) := by
  simp only [ipControlLaw_apply, delayedEstF_apply]; field_simp [hα]; ring

/-- Coupled closed-loop trajectory pair `(y, u)` for the linear plant driven by delayed iP control.
-/
def IsIPClosedLoopSol {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K τ : ℝ) (y u : ℝ → ℝ) : Prop :=
  ContDiff ℝ a y ∧ ContDiff ℝ b u ∧
    (∀ t : ℝ, -τ ≤ t → linearDiffOp α y t = linearDiffOp β u t) ∧
    (∀ t : ℝ, 0 ≤ t → u t = ipControlLaw αCtrl K (delayedEstF αCtrl τ y u) y t)
theorem isIPClosedLoopSol_def {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K τ : ℝ) (y u : ℝ → ℝ) : IsIPClosedLoopSol α β αCtrl K τ y u =
      (ContDiff ℝ a y ∧ ContDiff ℝ b u ∧
        (∀ t : ℝ, -τ ≤ t → linearDiffOp α y t = linearDiffOp β u t) ∧
        (∀ t : ℝ, 0 ≤ t → u t = ipControlLaw αCtrl K (delayedEstF αCtrl τ y u) y t)) := rfl
@[simp, grind =] theorem isIPClosedLoopSol_iff {a b : ℕ} (α : Fin (a + 1) → ℝ)
    (β : Fin (b + 1) → ℝ) (αCtrl K τ : ℝ) (y u : ℝ → ℝ) :
    IsIPClosedLoopSol α β αCtrl K τ y u ↔ ContDiff ℝ a y ∧ ContDiff ℝ b u ∧
      (∀ t : ℝ, -τ ≤ t → linearDiffOp α y t = linearDiffOp β u t) ∧
      (∀ t : ℝ, 0 ≤ t → u t = ipControlLaw αCtrl K (delayedEstF αCtrl τ y u) y t) := Iff.rfl
/-- The identically zero output-input pair `(0, 0)` solves the closed-loop iP system. -/
theorem isIPClosedLoopSol_zero {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K τ : ℝ) : IsIPClosedLoopSol α β αCtrl K τ 0 0 :=
  ⟨contDiff_const, contDiff_const,
    fun _ _ ↦ by rw [linearDiffOp_zero_right, linearDiffOp_zero_right], fun t _ ↦ by
      change (0 : ℝ) = ipControlLaw αCtrl K (delayedEstF αCtrl τ 0 0) 0 t
      simp [ipControlLaw_apply, delayedEstF_apply]⟩
/-- Real scalar homogeneity of closed-loop iP solutions. -/
theorem IsIPClosedLoopSol.smul {a b : ℕ} {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ}
    {αCtrl K τ : ℝ} {y u : ℝ → ℝ} (h : IsIPClosedLoopSol α β αCtrl K τ y u) (c : ℝ) :
    IsIPClosedLoopSol α β αCtrl K τ (c • y) (c • u) := by
  obtain ⟨hy, hu, hplant, hctrl⟩ := h
  refine ⟨hy.const_smul c, hu.const_smul c, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [linearDiffOp_smul, linearDiffOp_smul, hplant t ht]
  · simp only [Pi.smul_apply, smul_eq_mul, ipControlLaw_apply, delayedEstF_apply,
      deriv_const_smul_field]
    have hc := congrArg (c * ·) (hctrl t ht)
    simp only [ipControlLaw_apply, delayedEstF_apply] at hc; linarith

/-- Exponential stability of the closed-loop iP system in `ODE.historySupNorm τ`. -/
def IsExpStableIPClosedLoop {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K τ : ℝ) : Prop :=
  ∃ κ > 0, ∃ σ > 0, ∀ y u : ℝ → ℝ, IsIPClosedLoopSol α β αCtrl K τ y u →
    ∀ t : ℝ, 0 ≤ t → |y t| ≤ ODE.historySupNorm τ y * κ * Real.exp (-σ * t)
theorem isExpStableIPClosedLoop_def {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K τ : ℝ) : IsExpStableIPClosedLoop α β αCtrl K τ = (∃ κ > 0, ∃ σ > 0, ∀ y u : ℝ → ℝ,
      IsIPClosedLoopSol α β αCtrl K τ y u →
        ∀ t : ℝ, 0 ≤ t → |y t| ≤ ODE.historySupNorm τ y * κ * Real.exp (-σ * t)) := rfl
@[simp, grind =] theorem isExpStableIPClosedLoop_iff {a b : ℕ} (α : Fin (a + 1) → ℝ)
    (β : Fin (b + 1) → ℝ) (αCtrl K τ : ℝ) : IsExpStableIPClosedLoop α β αCtrl K τ ↔
      ∃ κ > 0, ∃ σ > 0, ∀ y u : ℝ → ℝ, IsIPClosedLoopSol α β αCtrl K τ y u →
        ∀ t : ℝ, 0 ≤ t → |y t| ≤ ODE.historySupNorm τ y * κ * Real.exp (-σ * t) := Iff.rfl
/-- Lyapunov stability of the origin for the closed-loop iP output in `ODE.historySupNorm τ`. -/
def IsStableIPClosedLoop {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K τ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y u : ℝ → ℝ, IsIPClosedLoopSol α β αCtrl K τ y u →
    ODE.historySupNorm τ y ≤ δ → ∀ t : ℝ, 0 ≤ t → |y t| ≤ ε
theorem isStableIPClosedLoop_def {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (αCtrl K τ : ℝ) : IsStableIPClosedLoop α β αCtrl K τ = (∀ ε > 0, ∃ δ > 0, ∀ y u : ℝ → ℝ,
      IsIPClosedLoopSol α β αCtrl K τ y u →
        ODE.historySupNorm τ y ≤ δ → ∀ t : ℝ, 0 ≤ t → |y t| ≤ ε) := rfl
@[simp, grind =] theorem isStableIPClosedLoop_iff {a b : ℕ} (α : Fin (a + 1) → ℝ)
    (β : Fin (b + 1) → ℝ) (αCtrl K τ : ℝ) : IsStableIPClosedLoop α β αCtrl K τ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y u : ℝ → ℝ, IsIPClosedLoopSol α β αCtrl K τ y u →
        ODE.historySupNorm τ y ≤ δ → ∀ t : ℝ, 0 ≤ t → |y t| ≤ ε := Iff.rfl
/-- Exponential stability of the closed-loop iP system implies Lyapunov stability of the origin. -/
theorem IsExpStableIPClosedLoop.isStableIPClosedLoop {a b : ℕ} {α : Fin (a + 1) → ℝ}
    {β : Fin (b + 1) → ℝ} {αCtrl K τ : ℝ} (h : IsExpStableIPClosedLoop α β αCtrl K τ) :
    IsStableIPClosedLoop α β αCtrl K τ := by
  obtain ⟨κ, hκ, σ, hσ, hbound⟩ := h
  refine fun ε hε ↦ ⟨ε / κ, div_pos hε hκ, fun y u hsol hnorm t ht ↦ ?_⟩
  have hexp_le : Real.exp (-σ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hnn : 0 ≤ ODE.historySupNorm τ y * κ := mul_nonneg (ODE.historySupNorm_nonneg τ y) hκ.le
  calc |y t| ≤ ODE.historySupNorm τ y * κ * Real.exp (-σ * t) := hbound y u hsol t ht
    _ ≤ ODE.historySupNorm τ y * κ * 1 := mul_le_mul_of_nonneg_left hexp_le hnn
    _ ≤ (ε / κ) * κ := by nlinarith
    _ = ε := div_mul_cancel₀ ε hκ.ne'

end ProblemStatement

section NeutralAndAdvancedPreliminaries

/-- Classical $C^a$ solution of the scalar neutral delay differential equation on $t \ge 0$. -/
def IsNeutralDelayScalarSol {a : ℕ} (α β : Fin (a + 1) → ℝ) (τ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ a y ∧ ∀ t : ℝ, 0 ≤ t → linearDiffOp α y t = linearDiffOp β (fun s ↦ y (s - τ)) t
theorem isNeutralDelayScalarSol_def {a : ℕ} (α β : Fin (a + 1) → ℝ) (τ : ℝ) (y : ℝ → ℝ) :
    IsNeutralDelayScalarSol α β τ y = (ContDiff ℝ a y ∧
      ∀ t : ℝ, 0 ≤ t → linearDiffOp α y t = linearDiffOp β (fun s ↦ y (s - τ)) t) := rfl
@[simp, grind =] theorem isNeutralDelayScalarSol_iff {a : ℕ} (α β : Fin (a + 1) → ℝ) (τ : ℝ)
    (y : ℝ → ℝ) : IsNeutralDelayScalarSol α β τ y ↔ ContDiff ℝ a y ∧
      ∀ t : ℝ, 0 ≤ t → linearDiffOp α y t = linearDiffOp β (fun s ↦ y (s - τ)) t := Iff.rfl
/-- Characteristic quasi-polynomial $P_\alpha(z) - e^{-\tau z} P_\beta(z)$ of the neutral system. -/
noncomputable def neutralCharFun {a : ℕ} (α β : Fin (a + 1) → ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  PaperLib.Polynomial.delayQuasiPoly (descendingPoly α) (descendingPoly β) τ z
theorem neutralCharFun_def {a : ℕ} (α β : Fin (a + 1) → ℝ) (τ : ℝ) (z : ℂ) :
    neutralCharFun α β τ z =
      PaperLib.Polynomial.delayQuasiPoly (descendingPoly α) (descendingPoly β) τ z := rfl
/-- Explicit descending-power expansion of `neutralCharFun`. -/
theorem neutralCharFun_eq_sum {a : ℕ} (α β : Fin (a + 1) → ℝ) (τ : ℝ) (z : ℂ) :
    neutralCharFun α β τ z = (∑ i : Fin (a + 1), (α i : ℂ) * z ^ (a - (i : ℕ))) -
      Complex.exp (-(τ : ℂ) * z) * (∑ i : Fin (a + 1), (β i : ℂ) * z ^ (a - (i : ℕ))) := by
  rw [neutralCharFun_def, PaperLib.Polynomial.delayQuasiPoly_def,
    aeval_descendingPoly, aeval_descendingPoly]
/-- **Neutral characteristic root chain**: when $\beta_1 \alpha_1 \neq 0$ and $\tau > 0$,
`neutralCharFun α β τ` admits an infinite root sequence $z_k = w_k + g_k$ with $g_k = o(1)$ as
$|k| \to \infty$ and finitely many roots outside $\{z_k : k \in \mathbb{Z}\}$. -/
theorem exists_neutral_char_root_chain {a : ℕ} {α β : Fin (a + 1) → ℝ} {τ : ℝ}
    (hβα : β 0 * α 0 ≠ 0) (hτ : 0 < τ) :
    ∃ z g : ℤ → ℂ,
      (∀ k : ℤ, z k = (1 / (τ : ℂ)) * ((Real.log |β 0 / α 0| : ℂ) +
        Complex.I * ((Complex.arg ((β 0 / α 0 : ℝ) : ℂ) : ℂ) +
          2 * (k : ℂ) * (Real.pi : ℂ))) + g k) ∧
      (∀ k : ℤ, neutralCharFun α β τ (z k) = 0) ∧ (Set.range z).Infinite ∧
      (∀ c : ℝ, 0 < c → ∃ k_c : ℝ, 0 < k_c ∧ ∀ k : ℤ, k_c ≤ |(k : ℝ)| → ‖g k‖ ≤ c) ∧
      {w : ℂ | neutralCharFun α β τ w = 0 ∧ w ∉ Set.range z}.Finite := by
  have hβ0 : β 0 ≠ 0 := left_ne_zero_of_mul hβα; have hα0 : α 0 ≠ 0 := right_ne_zero_of_mul hβα
  have hdeg : (descendingPoly α).natDegree = (descendingPoly β).natDegree := by
    rw [natDegree_descendingPoly hα0, natDegree_descendingPoly hβ0]
  obtain ⟨z, g, hgrid, hzero, hinf, ho, hfin⟩ :=
    PaperLib.Polynomial.exists_neutral_root_chain_delayQuasiPoly
      (descendingPoly_ne_zero hα0) (descendingPoly_ne_zero hβ0) hdeg hτ
  rw [leadingCoeff_descendingPoly hα0, leadingCoeff_descendingPoly hβ0] at hgrid
  exact ⟨z, g, fun k ↦ by rw [hgrid k, PaperLib.Polynomial.neutralRootGrid_def],
    hzero, hinf, ho, hfin⟩

/-- Classical $C^{\max(a, b)}$ solution of the scalar advanced-type delay equation on $t \ge 0$. -/
def IsAdvancedDelayScalarSol {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (τ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ (max a b : ℕ) y ∧
    ∀ t : ℝ, 0 ≤ t → linearDiffOp α y t = linearDiffOp β (fun s ↦ y (s - τ)) t
theorem isAdvancedDelayScalarSol_def {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (τ : ℝ) (y : ℝ → ℝ) : IsAdvancedDelayScalarSol α β τ y = (ContDiff ℝ (max a b : ℕ) y ∧
      ∀ t : ℝ, 0 ≤ t → linearDiffOp α y t = linearDiffOp β (fun s ↦ y (s - τ)) t) := rfl
@[simp, grind =] theorem isAdvancedDelayScalarSol_iff {a b : ℕ} (α : Fin (a + 1) → ℝ)
    (β : Fin (b + 1) → ℝ) (τ : ℝ) (y : ℝ → ℝ) : IsAdvancedDelayScalarSol α β τ y ↔
      ContDiff ℝ (max a b : ℕ) y ∧
        ∀ t : ℝ, 0 ≤ t → linearDiffOp α y t = linearDiffOp β (fun s ↦ y (s - τ)) t := Iff.rfl
/-- Characteristic quasi-polynomial $P_\alpha(z) - e^{-\tau z} P_\beta(z)$ (advanced case). -/
noncomputable def advancedCharFun {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (τ : ℝ) (z : ℂ) : ℂ :=
  PaperLib.Polynomial.delayQuasiPoly (descendingPoly α) (descendingPoly β) τ z
theorem advancedCharFun_def {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (τ : ℝ) (z : ℂ) : advancedCharFun α β τ z =
      PaperLib.Polynomial.delayQuasiPoly (descendingPoly α) (descendingPoly β) τ z := rfl
/-- Explicit descending-power expansion of `advancedCharFun`. -/
theorem advancedCharFun_eq_sum {a b : ℕ} (α : Fin (a + 1) → ℝ) (β : Fin (b + 1) → ℝ)
    (τ : ℝ) (z : ℂ) : advancedCharFun α β τ z =
      (∑ i : Fin (a + 1), (α i : ℂ) * z ^ (a - (i : ℕ))) -
        Complex.exp (-(τ : ℂ) * z) * (∑ j : Fin (b + 1), (β j : ℂ) * z ^ (b - (j : ℕ))) := by
  rw [advancedCharFun_def, PaperLib.Polynomial.delayQuasiPoly_def, aeval_descendingPoly,
    aeval_descendingPoly]
/-- Sequence of injective right half-plane characteristic roots of `advancedCharFun α β τ`
with real parts diverging to $+\infty$ when $a < b$, $\alpha_1 \beta_1 \neq 0$, and $\tau > 0$. -/
theorem exists_re_tendsto_atTop_advancedCharFun {a b : ℕ} {α : Fin (a + 1) → ℝ}
    {β : Fin (b + 1) → ℝ} {τ : ℝ} (hab : a < b) (hαβ : α 0 * β 0 ≠ 0) (hτ : 0 < τ) :
    ∃ z : ℕ → ℂ, Function.Injective z ∧ (∀ n : ℕ, advancedCharFun α β τ (z n) = 0) ∧
      (∀ n : ℕ, 0 ≤ (z n).re) ∧ Tendsto (fun n : ℕ ↦ (z n).re) atTop atTop := by
  have hα0 : α 0 ≠ 0 := left_ne_zero_of_mul hαβ; have hβ0 : β 0 ≠ 0 := right_ne_zero_of_mul hαβ
  have hdeg : (descendingPoly α).natDegree < (descendingPoly β).natDegree := by
    rw [natDegree_descendingPoly hα0, natDegree_descendingPoly hβ0]; exact hab
  exact PaperLib.Polynomial.exists_re_tendsto_atTop_roots_delayQuasiPoly_of_natDegree_lt
    (descendingPoly_ne_zero hα0) (descendingPoly_ne_zero hβ0) hdeg hτ
/-- **Unstable root chains for advanced-type characteristic equations**: when $a < b$,
$\alpha_1 \beta_1 \neq 0$, and $\tau > 0$, `advancedCharFun α β τ` has finitely many roots with
negative real part and infinitely many roots with arbitrarily large nonnegative real part. -/
theorem advanced_char_root_properties {a b : ℕ} {α : Fin (a + 1) → ℝ}
    {β : Fin (b + 1) → ℝ} {τ : ℝ} (hab : a < b) (hαβ : α 0 * β 0 ≠ 0) (hτ : 0 < τ) :
    {w : ℂ | advancedCharFun α β τ w = 0 ∧ w.re < 0}.Finite ∧
      (∀ M : ℝ, {w : ℂ | advancedCharFun α β τ w = 0 ∧ max 0 M ≤ w.re}.Infinite) ∧
      {w : ℂ | advancedCharFun α β τ w = 0 ∧ 0 ≤ w.re}.Infinite := by
  have hα0 : α 0 ≠ 0 := left_ne_zero_of_mul hαβ; have hβ0 : β 0 ≠ 0 := right_ne_zero_of_mul hαβ
  have hP := descendingPoly_ne_zero hα0; have hQ := descendingPoly_ne_zero hβ0
  have hdeg : (descendingPoly α).natDegree < (descendingPoly β).natDegree := by
    rw [natDegree_descendingPoly hα0, natDegree_descendingPoly hβ0]; exact hab
  exact ⟨PaperLib.Polynomial.finite_re_neg_roots_delayQuasiPoly_of_natDegree_lt hP hQ hdeg hτ,
    PaperLib.Polynomial.infinite_re_ge_max_roots_delayQuasiPoly_of_natDegree_lt hP hQ hdeg hτ,
    PaperLib.Polynomial.infinite_re_nonneg_roots_delayQuasiPoly_of_natDegree_lt hP hQ hdeg hτ⟩

end NeutralAndAdvancedPreliminaries

section NeutralPDSystems

/-- Classical $C^a$ closed-loop solution of the $a$-th order neutral delay control system under
$(b + 1)$-order PD feedback `Kd` on $t \ge 0$. -/
def IsNeutralPDSol {a b : ℕ} (α : Fin (a + 1) → ℝ) (Kd : Fin (b + 2) → ℝ)
    (τ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ a y ∧ ∀ t : ℝ, 0 ≤ t →
    linearDiffOp α y t - linearDiffOp α (fun s ↦ y (s - τ)) t = linearDiffOp Kd y t
theorem isNeutralPDSol_def {a b : ℕ} (α : Fin (a + 1) → ℝ) (Kd : Fin (b + 2) → ℝ)
    (τ : ℝ) (y : ℝ → ℝ) : IsNeutralPDSol α Kd τ y = (ContDiff ℝ a y ∧ ∀ t : ℝ, 0 ≤ t →
      linearDiffOp α y t - linearDiffOp α (fun s ↦ y (s - τ)) t = linearDiffOp Kd y t) := rfl
@[simp, grind =] theorem isNeutralPDSol_iff {a b : ℕ} (α : Fin (a + 1) → ℝ) (Kd : Fin (b + 2) → ℝ)
    (τ : ℝ) (y : ℝ → ℝ) : IsNeutralPDSol α Kd τ y ↔ ContDiff ℝ a y ∧ ∀ t : ℝ, 0 ≤ t →
      linearDiffOp α y t - linearDiffOp α (fun s ↦ y (s - τ)) t = linearDiffOp Kd y t := Iff.rfl
/-- Exponential stability of `IsNeutralPDSol α Kd τ` in `ODE.historySupNorm τ`. -/
def IsExpStableNeutralPD {a b : ℕ} (α : Fin (a + 1) → ℝ) (Kd : Fin (b + 2) → ℝ) (τ : ℝ) : Prop :=
  ∃ κ > 0, ∃ σ > 0, ∀ y : ℝ → ℝ, IsNeutralPDSol α Kd τ y →
    ∀ t : ℝ, 0 ≤ t → |y t| ≤ ODE.historySupNorm τ y * κ * Real.exp (-σ * t)
theorem isExpStableNeutralPD_def {a b : ℕ} (α : Fin (a + 1) → ℝ) (Kd : Fin (b + 2) → ℝ)
    (τ : ℝ) : IsExpStableNeutralPD α Kd τ = (∃ κ > 0, ∃ σ > 0, ∀ y : ℝ → ℝ,
      IsNeutralPDSol α Kd τ y →
        ∀ t : ℝ, 0 ≤ t → |y t| ≤ ODE.historySupNorm τ y * κ * Real.exp (-σ * t)) := rfl
@[simp, grind =] theorem isExpStableNeutralPD_iff {a b : ℕ} (α : Fin (a + 1) → ℝ)
    (Kd : Fin (b + 2) → ℝ) (τ : ℝ) : IsExpStableNeutralPD α Kd τ ↔
      ∃ κ > 0, ∃ σ > 0, ∀ y : ℝ → ℝ, IsNeutralPDSol α Kd τ y →
        ∀ t : ℝ, 0 ≤ t → |y t| ≤ ODE.historySupNorm τ y * κ * Real.exp (-σ * t) := Iff.rfl
/-- Exponential stabilizability of the neutral delay control system by PD feedback of exact order
$b + 1$ ($K_{d1} \neq 0$). -/
def IsExpStabilizableByPD {a : ℕ} (α : Fin (a + 1) → ℝ) (b : ℕ) (τ : ℝ) : Prop :=
  ∃ Kd : Fin (b + 2) → ℝ, Kd 0 ≠ 0 ∧ IsExpStableNeutralPD α Kd τ
theorem isExpStabilizableByPD_def {a : ℕ} (α : Fin (a + 1) → ℝ) (b : ℕ) (τ : ℝ) :
    IsExpStabilizableByPD α b τ =
      (∃ Kd : Fin (b + 2) → ℝ, Kd 0 ≠ 0 ∧ IsExpStableNeutralPD α Kd τ) := rfl
@[simp, grind =] theorem isExpStabilizableByPD_iff {a : ℕ} (α : Fin (a + 1) → ℝ) (b : ℕ) (τ : ℝ) :
    IsExpStabilizableByPD α b τ ↔
      ∃ Kd : Fin (b + 2) → ℝ, Kd 0 ≠ 0 ∧ IsExpStableNeutralPD α Kd τ := Iff.rfl

/-- Closed-loop unshifted coefficient vector subtracting `Kd` aligned by derivative order. -/
def neutralPDClosedLoopCoeff {a b : ℕ} (α : Fin (a + 1) → ℝ) (Kd : Fin (b + 2) → ℝ) :
    Fin (a + 1) → ℝ :=
  fun i ↦ α i - if h : a - (i : ℕ) ≤ b + 1 then Kd ⟨b + 1 - (a - (i : ℕ)), by omega⟩ else 0
theorem neutralPDClosedLoopCoeff_def {a b : ℕ} (α : Fin (a + 1) → ℝ) (Kd : Fin (b + 2) → ℝ) :
    neutralPDClosedLoopCoeff α Kd = fun i : Fin (a + 1) ↦
      α i - if h : a - (i : ℕ) ≤ b + 1 then Kd ⟨b + 1 - (a - (i : ℕ)), by omega⟩ else 0 := rfl
@[simp, grind =] theorem neutralPDClosedLoopCoeff_apply {a b : ℕ} (α : Fin (a + 1) → ℝ)
    (Kd : Fin (b + 2) → ℝ) (i : Fin (a + 1)) : neutralPDClosedLoopCoeff α Kd i =
      α i - if h : a - (i : ℕ) ≤ b + 1 then Kd ⟨b + 1 - (a - (i : ℕ)), by omega⟩ else 0 := rfl
/-- When $a = b + 1$, `neutralPDClosedLoopCoeff α Kd` subtracts `Kd` entrywise. -/
theorem neutralPDClosedLoopCoeff_of_eq {a b : ℕ} (heq : a = b + 1)
    (α : Fin (a + 1) → ℝ) (Kd : Fin (b + 2) → ℝ) (i : Fin (a + 1)) :
    neutralPDClosedLoopCoeff α Kd i = α i - Kd ⟨(i : ℕ), by omega⟩ := by
  simp only [neutralPDClosedLoopCoeff_apply, show a - (i : ℕ) ≤ b + 1 by omega, ↓reduceDIte]
  congr 2; apply Fin.ext; dsimp; omega

private lemma sum_fin_drop_prefix {N m d : ℕ} (hd : d + m = N) (f : Fin (N + 1) → ℝ)
    (hz : ∀ i : Fin (N + 1), (i : ℕ) < d → f i = 0) :
    ∑ i : Fin (N + 1), f i = ∑ j : Fin (m + 1), f ⟨d + (j : ℕ), by omega⟩ := by
  let emb : Fin (m + 1) ↪ Fin (N + 1) := ⟨fun j ↦ ⟨d + (j : ℕ), by omega⟩, fun j₁ j₂ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  change ∑ i : Fin (N + 1), f i = ∑ j : Fin (m + 1), f (emb j)
  rw [← Finset.sum_map Finset.univ emb]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hz i ?_).symm
  by_contra! hge
  exact hi <| Finset.mem_map.mpr ⟨⟨(i : ℕ) - d, by omega⟩, Finset.mem_univ _,
    Fin.ext (by change d + ((i : ℕ) - d) = (i : ℕ); omega)⟩

/-- For $b < a$, `linearDiffOp` on `neutralPDClosedLoopCoeff α Kd` equals
`linearDiffOp α y t - linearDiffOp Kd y t`. -/
theorem linearDiffOp_neutralPDClosedLoopCoeff {a b : ℕ} (hab : b < a)
    (α : Fin (a + 1) → ℝ) (Kd : Fin (b + 2) → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    linearDiffOp (neutralPDClosedLoopCoeff α Kd) y t =
      linearDiffOp α y t - linearDiffOp Kd y t := by
  simp only [linearDiffOp_apply, neutralPDClosedLoopCoeff_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [sum_fin_drop_prefix (m := b + 1) (d := a - (b + 1)) (by omega) _ fun i hi ↦ by
      simp [show ¬ a - (i : ℕ) ≤ b + 1 by omega]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_le : a - ((⟨a - (b + 1) + (j : ℕ), by omega⟩ : Fin (a + 1)) : ℕ) ≤ b + 1 := by
    dsimp; omega
  simp only [hj_le, ↓reduceDIte]
  rw [show (⟨b + 1 - (a - (a - (b + 1) + (j : ℕ))), by omega⟩ : Fin (b + 2)) = j from
      Fin.ext (by dsimp; omega),
    show a - ((⟨a - (b + 1) + (j : ℕ), by omega⟩ : Fin (a + 1)) : ℕ) = b + 1 - (j : ℕ) by
      dsimp; omega]

/-- **Neutral closed-loop classification under PD control**: for $b < a$ and $\alpha_1 \neq 0$,
whenever $b + 1 < a$ or $\alpha_1 \neq K_{d1}$, the PD closed-loop system is a nondegenerate
neutral delay scalar equation of order $a$. -/
theorem isNeutralDelayScalarSol_of_isNeutralPDSol {a b : ℕ} (hab : b < a)
    {α : Fin (a + 1) → ℝ} {Kd : Fin (b + 2) → ℝ} (hα : α 0 ≠ 0)
    (hcond : b + 1 < a ∨ α 0 ≠ Kd 0) (τ : ℝ) (y : ℝ → ℝ) :
    neutralPDClosedLoopCoeff α Kd 0 * α 0 ≠ 0 ∧
      (IsNeutralPDSol α Kd τ y ↔
        IsNeutralDelayScalarSol (neutralPDClosedLoopCoeff α Kd) α τ y) := by
  have hc0 : neutralPDClosedLoopCoeff α Kd 0 ≠ 0 := by
    by_cases hgt : b + 1 < a
    · simpa [neutralPDClosedLoopCoeff_apply, Nat.not_le.mpr hgt] using hα
    · rcases hcond with hgt' | hne
      · exact absurd hgt' hgt
      · rw [neutralPDClosedLoopCoeff_of_eq (by omega) α Kd 0]; exact sub_ne_zero.mpr hne
  refine ⟨mul_ne_zero hc0 hα, ?_⟩; simp only [isNeutralPDSol_iff, isNeutralDelayScalarSol_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  rw [linearDiffOp_neutralPDClosedLoopCoeff hab]; constructor <;> intro h <;> linarith

/-- **Advanced-type closed-loop classification under PD control**: when $a = b + 1$,
$\alpha_1 \neq 0$, $\alpha_1 = K_{d1}$, and $\alpha_i \neq K_{di}$ for some $i \ge 1$, the PD
closed-loop system reduces to a nondegenerate advanced-type equation of order $a' < a$. -/
theorem exists_isAdvancedDelayScalarSol_of_isNeutralPDSol {a b : ℕ} (hab : a = b + 1)
    {α : Fin (a + 1) → ℝ} {Kd : Fin (b + 2) → ℝ} (hα : α 0 ≠ 0) (h0 : α 0 = Kd 0)
    (hex : ∃ i : Fin (a + 1), 1 ≤ (i : ℕ) ∧ α i ≠ Kd ⟨(i : ℕ), by omega⟩) (τ : ℝ) :
    ∃ a' : ℕ, a' < a ∧ ∃ αRed : Fin (a' + 1) → ℝ, αRed 0 ≠ 0 ∧ αRed 0 * α 0 ≠ 0 ∧
      descendingPoly αRed = descendingPoly (neutralPDClosedLoopCoeff α Kd) ∧
      ∀ y : ℝ → ℝ, IsNeutralPDSol α Kd τ y ↔ IsAdvancedDelayScalarSol αRed α τ y := by
  classical
  set c : Fin (a + 1) → ℝ := neutralPDClosedLoopCoeff α Kd
  have hc_apply : ∀ i : Fin (a + 1), c i = α i - Kd ⟨(i : ℕ), by omega⟩ :=
    neutralPDClosedLoopCoeff_of_eq hab α Kd
  have hc0 : c 0 = 0 := by rw [hc_apply 0]; exact sub_eq_zero.mpr h0
  have hex_nat : ∃ m : ℕ, ∃ hm : m < a + 1, c ⟨m, hm⟩ ≠ 0 := by
    obtain ⟨i, _, hi⟩ := hex; exact ⟨(i : ℕ), i.isLt, by rw [hc_apply]; exact sub_ne_zero.mpr hi⟩
  let m₀ : ℕ := Nat.find hex_nat
  have hm₀_lt : m₀ < a + 1 := (Nat.find_spec hex_nat).1
  have hm₀_ne : c ⟨m₀, hm₀_lt⟩ ≠ 0 := (Nat.find_spec hex_nat).2
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra! hm₀_zero
    exact hm₀_ne ((Fin.ext (by dsimp; omega) : (⟨m₀, hm₀_lt⟩ : Fin (a + 1)) = 0).symm ▸ hc0)
  have hc_lt_zero : ∀ i : Fin (a + 1), (i : ℕ) < m₀ → c i = 0 := fun i hi ↦ by
    by_contra hne; exact Nat.find_min hex_nat hi ⟨i.isLt, hne⟩
  let a' : ℕ := a - m₀; have ha'_eq : m₀ + a' = a := Nat.add_sub_of_le (by omega)
  have ha'_lt : a' < a := by omega
  let αRed : Fin (a' + 1) → ℝ := fun j ↦ c ⟨m₀ + (j : ℕ), by omega⟩
  have hαRed0 : αRed 0 ≠ 0 := by dsimp [αRed]; convert hm₀_ne
  have hpoly : descendingPoly αRed = descendingPoly c := by
    ext k; simp only [coeff_descendingPoly, αRed]
    by_cases hka' : k ≤ a'
    · simp only [hka', show k ≤ a by omega, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
    · simp only [hka', ↓reduceDIte]
      by_cases hka : k ≤ a
      · simp only [hka, ↓reduceDIte]; exact (hc_lt_zero ⟨a - k, by omega⟩ (by dsimp; omega)).symm
      · simp [hka]
  have hop_eq : ∀ (y : ℝ → ℝ) (t : ℝ), linearDiffOp αRed y t = linearDiffOp c y t := fun y t ↦ by
    symm; simp only [linearDiffOp_apply, αRed]
    rw [sum_fin_drop_prefix (m := a') (d := m₀) ha'_eq _
      fun i hi ↦ by rw [hc_lt_zero i hi, zero_mul]]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show a - ((⟨m₀ + (j : ℕ), by omega⟩ : Fin (a + 1)) : ℕ) = a' - (j : ℕ) by dsimp; omega]
  refine ⟨a', ha'_lt, αRed, hαRed0, mul_ne_zero hαRed0 hα, hpoly, fun y ↦ ?_⟩
  simp only [isNeutralPDSol_iff, isAdvancedDelayScalarSol_iff, Nat.max_eq_right ha'_lt.le]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  rw [hop_eq, linearDiffOp_neutralPDClosedLoopCoeff (by omega : b < a)]
  constructor <;> intro h <;> linarith

private lemma isNeutralPDSol_iff_shifted_undelayed {a b : ℕ} (hab : a = b + 1)
    {α : Fin (a + 1) → ℝ} {Kd : Fin (b + 2) → ℝ}
    (heq : ∀ i : Fin (a + 1), α i = Kd ⟨(i : ℕ), by omega⟩) (τ : ℝ) (y : ℝ → ℝ) :
    IsNeutralPDSol α Kd τ y ↔
      ContDiff ℝ a y ∧ ∀ t : ℝ, 0 ≤ t → linearDiffOp α y (t - τ) = 0 := by
  have hc_zero : ∀ (z : ℝ → ℝ) (t : ℝ),
      linearDiffOp (neutralPDClosedLoopCoeff α Kd) z t = 0 := fun z t ↦ by
    rw [linearDiffOp_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [neutralPDClosedLoopCoeff_of_eq hab, sub_eq_zero.mpr (heq i), zero_mul]
  simp only [isNeutralPDSol_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  have hlin := linearDiffOp_neutralPDClosedLoopCoeff (by omega : b < a) α Kd y t
  rw [hc_zero y t] at hlin; rw [linearDiffOp_comp_sub_const]; constructor <;> intro h <;> linarith

end NeutralPDSystems

section IPEquivalenceAndTrichotomy

/-- Equivalent $(b + 1)$-order PD gain vector $K_d : \mathrm{Fin}(b + 2) \to \mathbb{R}$ induced
by plant input coefficients `β : Fin (b + 1) → ℝ` and iP controller parameters `(αCtrl, K)`. -/
noncomputable def ipEquivalentPDGains {b : ℕ} (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ) :
    Fin (b + 2) → ℝ :=
  fun j : Fin (b + 2) ↦
    if h0 : (j : ℕ) = 0 then -(1 / αCtrl) * β 0
    else if hb : (j : ℕ) = b + 1 then -(1 / αCtrl) * β (Fin.last b) * K
    else -(1 / αCtrl) * (β ⟨(j : ℕ) - 1, by omega⟩ * K + β ⟨(j : ℕ), by omega⟩)
theorem ipEquivalentPDGains_def {b : ℕ} (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ) :
    ipEquivalentPDGains β αCtrl K = fun j : Fin (b + 2) ↦
      if h0 : (j : ℕ) = 0 then -(1 / αCtrl) * β 0
      else if hb : (j : ℕ) = b + 1 then -(1 / αCtrl) * β (Fin.last b) * K
      else -(1 / αCtrl) * (β ⟨(j : ℕ) - 1, by omega⟩ * K + β ⟨(j : ℕ), by omega⟩) := rfl
@[simp, grind =] theorem ipEquivalentPDGains_zero {b : ℕ} (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ) :
    ipEquivalentPDGains β αCtrl K 0 = -(1 / αCtrl) * β 0 := by rw [ipEquivalentPDGains_def]; simp
@[simp, grind =] theorem ipEquivalentPDGains_last {b : ℕ} (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ) :
    ipEquivalentPDGains β αCtrl K (Fin.last (b + 1)) = -(1 / αCtrl) * β (Fin.last b) * K := by
  rw [ipEquivalentPDGains_def]; simp
/-- Interior gains $K_{d(j+1)} = -\alpha^{-1}(\beta_j K + \beta_{j+1})$ for $1 \le j \le b$. -/
theorem ipEquivalentPDGains_mid {b : ℕ} (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ)
    {j : Fin (b + 2)} (hj1 : 1 ≤ (j : ℕ)) (hjb : (j : ℕ) ≤ b) :
    ipEquivalentPDGains β αCtrl K j =
      -(1 / αCtrl) * (β ⟨(j : ℕ) - 1, by omega⟩ * K + β ⟨(j : ℕ), by omega⟩) := by
  rw [ipEquivalentPDGains_def]
  simp [show ¬ ((j : ℕ) = 0) by omega, show ¬ ((j : ℕ) = b + 1) by omega]
/-- Nonvanishing of $K_{d1} = -\alpha^{-1} \beta_1$ when `β 0 ≠ 0` and `αCtrl ≠ 0`. -/
theorem ipEquivalentPDGains_zero_ne_zero {b : ℕ} {β : Fin (b + 1) → ℝ} {αCtrl : ℝ}
    (hβ : β 0 ≠ 0) (hα : αCtrl ≠ 0) (K : ℝ) : ipEquivalentPDGains β αCtrl K 0 ≠ 0 := by
  rw [ipEquivalentPDGains_zero]; exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hα)) hβ

private noncomputable def pdGainPartA {b : ℕ} (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ)
    (j : Fin (b + 2)) : ℝ :=
  if h : (j : ℕ) = 0 then 0 else -(1 / αCtrl) * β ⟨(j : ℕ) - 1, by omega⟩ * K
private noncomputable def pdGainPartB {b : ℕ} (β : Fin (b + 1) → ℝ) (αCtrl : ℝ)
    (j : Fin (b + 2)) : ℝ :=
  if h : (j : ℕ) = b + 1 then 0 else -(1 / αCtrl) * β ⟨(j : ℕ), by omega⟩
private lemma pdGainPartB_castSucc {b : ℕ} (β : Fin (b + 1) → ℝ) (αCtrl : ℝ) (i : Fin (b + 1)) :
    pdGainPartB β αCtrl i.castSucc = -(1 / αCtrl) * β i := by
  dsimp only [pdGainPartB]
  simp only [Fin.val_castSucc, show ¬ ((i : ℕ) = b + 1) by omega, ↓reduceDIte]
private lemma pdGainPart_add_eq {b : ℕ} (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ) (j : Fin (b + 2)) :
    pdGainPartA β αCtrl K j + pdGainPartB β αCtrl j = ipEquivalentPDGains β αCtrl K j := by
  dsimp only [pdGainPartA, pdGainPartB]; rw [ipEquivalentPDGains_def]; dsimp only
  split_ifs with h0 hb
  · omega
  · rw [show (⟨(j : ℕ), by omega⟩ : Fin (b + 1)) = 0 from Fin.ext h0]; ring
  · rw [show (⟨(j : ℕ) - 1, by omega⟩ : Fin (b + 1)) = Fin.last b from Fin.ext (by dsimp; omega)]
    ring
  · ring
/-- Polynomial factorization $P_{K_d}(X) = -\alpha^{-1}(X + K) P_\beta(X)$ of
`ipEquivalentPDGains`. -/
theorem descendingPoly_ipEquivalentPDGains {b : ℕ} (β : Fin (b + 1) → ℝ) (αCtrl K : ℝ) :
    descendingPoly (ipEquivalentPDGains β αCtrl K) =
      -(Polynomial.C (1 / αCtrl) * (Polynomial.X + Polynomial.C K) * descendingPoly β) := by
  rw [descendingPoly_def, descendingPoly_def]
  have hsumA : ∑ j : Fin (b + 2), Polynomial.monomial (b + 1 - (j : ℕ)) (pdGainPartA β αCtrl K j) =
      -(Polynomial.C (1 / αCtrl) * Polynomial.C K *
        ∑ i : Fin (b + 1), Polynomial.monomial (b - (i : ℕ)) (β i)) := by
    rw [Fin.sum_univ_succ, show pdGainPartA β αCtrl K 0 = 0 by simp [pdGainPartA],
      Polynomial.monomial_zero_right, zero_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show pdGainPartA β αCtrl K i.succ = -(1 / αCtrl) * β i * K by simp [pdGainPartA],
      show b + 1 - (i.succ : ℕ) = b - (i : ℕ) by simp, ← Polynomial.C_mul,
      Polynomial.C_mul_monomial, ← Polynomial.monomial_neg]; congr 1; ring
  have hsumB : ∑ j : Fin (b + 2), Polynomial.monomial (b + 1 - (j : ℕ)) (pdGainPartB β αCtrl j) =
      -(Polynomial.C (1 / αCtrl) * Polynomial.X *
        ∑ i : Fin (b + 1), Polynomial.monomial (b - (i : ℕ)) (β i)) := by
    rw [Fin.sum_univ_castSucc,
      show pdGainPartB β αCtrl (Fin.last (b + 1)) = 0 by simp [pdGainPartB],
      Polynomial.monomial_zero_right, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pdGainPartB_castSucc, Fin.val_castSucc, mul_assoc, Polynomial.X_mul_monomial,
      Polynomial.C_mul_monomial, ← Polynomial.monomial_neg,
      show b - (i : ℕ) + 1 = b + 1 - (i : ℕ) by omega]; congr 1; ring
  have hlhs : ∑ j : Fin (b + 2),
      Polynomial.monomial (b + 1 - (j : ℕ)) (ipEquivalentPDGains β αCtrl K j) =
      (∑ j : Fin (b + 2), Polynomial.monomial (b + 1 - (j : ℕ)) (pdGainPartA β αCtrl K j)) +
        ∑ j : Fin (b + 2), Polynomial.monomial (b + 1 - (j : ℕ)) (pdGainPartB β αCtrl j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← pdGainPart_add_eq, map_add]
  rw [hlhs, hsumA, hsumB]; ring

private lemma linearDiffOp_neg_inv_mul_add_deriv {b : ℕ} (β : Fin (b + 1) → ℝ)
    (αCtrl K : ℝ) {y : ℝ → ℝ} (hy : ContDiff ℝ (b + 1 : ℕ) y) (t : ℝ) :
    linearDiffOp β (fun s ↦ -(1 / αCtrl) * (K * y s + deriv y s)) t =
      linearDiffOp (ipEquivalentPDGains β αCtrl K) y t := by
  have hy_b : ContDiff ℝ b y := hy.of_le (by norm_cast; omega)
  have hdy_b : ContDiff ℝ b (deriv y) := (contDiff_succ_iff_deriv.mp hy).2.2
  have hterm : ∀ i : Fin (b + 1),
      iteratedDeriv (b - (i : ℕ)) (fun s ↦ -(1 / αCtrl) * (K * y s + deriv y s)) t =
        -(1 / αCtrl) * (K * iteratedDeriv (b - (i : ℕ)) y t +
          iteratedDeriv (b + 1 - (i : ℕ)) y t) := fun i ↦ by
    have hm : ((b - (i : ℕ) : ℕ) : WithTop ℕ∞) ≤ (b : WithTop ℕ∞) := by
      exact_mod_cast Nat.sub_le b (i : ℕ)
    have hKy : ContDiffAt ℝ (b - (i : ℕ) : ℕ) (K • y) t :=
      (hy_b.const_smul K).contDiffAt.of_le hm
    rw [show (fun s ↦ -(1 / αCtrl) * (K * y s + deriv y s)) = (-(1 / αCtrl)) • (K • y + deriv y)
        from funext fun _ ↦ by simp [Pi.smul_apply, smul_eq_mul],
      iteratedDeriv_const_smul_field, smul_eq_mul,
      iteratedDeriv_add hKy (hdy_b.contDiffAt.of_le hm), iteratedDeriv_const_smul_field,
      smul_eq_mul, ← iteratedDeriv_succ', show b - (i : ℕ) + 1 = b + 1 - (i : ℕ) by omega]
  rw [linearDiffOp_apply]; simp_rw [hterm]
  have hsumA : ∑ j : Fin (b + 2), pdGainPartA β αCtrl K j * iteratedDeriv (b + 1 - (j : ℕ)) y t =
      ∑ i : Fin (b + 1), (-(1 / αCtrl) * β i * K) * iteratedDeriv (b - (i : ℕ)) y t := by
    rw [Fin.sum_univ_succ, show pdGainPartA β αCtrl K 0 = 0 by simp [pdGainPartA], zero_mul,
      zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [pdGainPartA]
  have hsumB : ∑ j : Fin (b + 2), pdGainPartB β αCtrl j * iteratedDeriv (b + 1 - (j : ℕ)) y t =
      ∑ i : Fin (b + 1), (-(1 / αCtrl) * β i) * iteratedDeriv (b + 1 - (i : ℕ)) y t := by
    rw [Fin.sum_univ_castSucc,
      show pdGainPartB β αCtrl (Fin.last (b + 1)) = 0 by simp [pdGainPartB], zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pdGainPartB_castSucc, Fin.val_castSucc]
  have hsplit : ∑ i : Fin (b + 1), β i * (-(1 / αCtrl) * (K * iteratedDeriv (b - (i : ℕ)) y t +
      iteratedDeriv (b + 1 - (i : ℕ)) y t)) =
      (∑ i : Fin (b + 1), (-(1 / αCtrl) * β i * K) * iteratedDeriv (b - (i : ℕ)) y t) +
        ∑ i : Fin (b + 1), (-(1 / αCtrl) * β i) * iteratedDeriv (b + 1 - (i : ℕ)) y t := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, ← hsumA, ← hsumB, ← Finset.sum_add_distrib, linearDiffOp_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul, pdGainPart_add_eq]

/-- **Equivalence of iP closed-loop trajectories with PD-controlled neutral delay trajectories**:
for any strictly causal linear system ($b < a$) with `αCtrl ≠ 0` and $\tau > 0$, every trajectory
pair `(y, u)` of `IsIPClosedLoopSol` satisfies `IsNeutralPDSol` with gains
`ipEquivalentPDGains β αCtrl K`. -/
theorem isNeutralPDSol_of_isIPClosedLoopSol {a b : ℕ} (hab : b < a)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} {αCtrl K τ : ℝ}
    (hαCtrl : αCtrl ≠ 0) (hτ : 0 < τ) {y u : ℝ → ℝ}
    (hsol : IsIPClosedLoopSol α β αCtrl K τ y u) :
    IsNeutralPDSol α (ipEquivalentPDGains β αCtrl K) τ y := by
  obtain ⟨hy, hu, hplant, hctrl⟩ := hsol
  have hy_b1 : ContDiff ℝ (b + 1 : ℕ) y := hy.of_le (by exact_mod_cast hab)
  refine ⟨hy, ?_⟩
  let lhs : ℝ → ℝ := fun t ↦ linearDiffOp α y t - linearDiffOp α (fun s ↦ y (s - τ)) t
  let rhs : ℝ → ℝ := linearDiffOp (ipEquivalentPDGains β αCtrl K) y
  have heq_Ioi : EqOn lhs rhs (Set.Ioi 0) := fun t (ht : 0 < t) ↦ by
    have hev : (u - fun s ↦ u (s - τ)) =ᶠ[𝓝 t]
        (fun s ↦ -(1 / αCtrl) * (K * y s + deriv y s)) := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
      have hc := hctrl s hs.le; rw [ipControlLaw_delayedEstF_eq hαCtrl] at hc
      change u s - u (s - τ) = -(1 / αCtrl) * (K * y s + deriv y s); linarith
    have hdiff_op : linearDiffOp β (u - fun s ↦ u (s - τ)) t =
        linearDiffOp β (fun s ↦ -(1 / αCtrl) * (K * y s + deriv y s)) t := by
      simp only [linearDiffOp_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hev.iteratedDeriv_eq (b - (i : ℕ))]
    have hu_shift : ContDiff ℝ b (fun s ↦ u (s - τ)) := hu.comp (contDiff_id.sub contDiff_const)
    dsimp only [lhs, rhs]
    rw [linearDiffOp_comp_sub_const, hplant t (by linarith), hplant (t - τ) (by linarith),
      ← linearDiffOp_comp_sub_const β u τ t,
      ← linearDiffOp_sub β hu.contDiffAt hu_shift.contDiffAt, hdiff_op,
      linearDiffOp_neg_inv_mul_add_deriv β αCtrl K hy_b1 t]
  have hcont_lhs : Continuous lhs := by
    rw [show lhs = fun t ↦ linearDiffOp α y t - linearDiffOp α y (t - τ) from
      funext fun t ↦ by dsimp only [lhs]; rw [linearDiffOp_comp_sub_const]]
    exact (continuous_linearDiffOp α hy).sub
      ((continuous_linearDiffOp α hy).comp (continuous_id.sub continuous_const))
  have heq_Ici : EqOn lhs rhs (Set.Ici 0) := by
    rw [← closure_Ioi (0 : ℝ)]
    exact heq_Ioi.closure hcont_lhs (continuous_linearDiffOp (ipEquivalentPDGains β αCtrl K) hy_b1)
  exact fun t ht ↦ heq_Ici ht

/-- **Three-regime closed-loop trichotomy for the intelligent proportional controller**:
for $b < a$, $\alpha_1 \beta_1 \neq 0$, `αCtrl ≠ 0`, and $\tau > 0$, with
`Kd := ipEquivalentPDGains β αCtrl K`, we have $K_{d1} \neq 0$ and the system falls into exactly
one of the mutually exclusive and jointly exhaustive advanced-type, shifted undelayed, or neutral
delayed regimes. -/
theorem ipClosedLoop_trichotomy {a b : ℕ} (hab : b < a)
    {α : Fin (a + 1) → ℝ} {β : Fin (b + 1) → ℝ} (hαβ : α 0 * β 0 ≠ 0)
    {αCtrl : ℝ} (hαCtrl : αCtrl ≠ 0) (K : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let Kd := ipEquivalentPDGains β αCtrl K
    let P_adv : Prop := ∃ h_eq : a = b + 1, α 0 = Kd 0 ∧
      ∃ i : Fin (a + 1), 1 ≤ (i : ℕ) ∧ α i ≠ Kd ⟨(i : ℕ), by omega⟩
    let P_undel : Prop := ∃ h_eq : a = b + 1, ∀ i : Fin (a + 1), α i = Kd ⟨(i : ℕ), by omega⟩
    let P_neut : Prop := b + 1 < a ∨ α 0 ≠ Kd 0
    Kd 0 ≠ 0 ∧ (P_adv ∨ P_undel ∨ P_neut) ∧
      ¬ (P_adv ∧ P_undel) ∧ ¬ (P_adv ∧ P_neut) ∧ ¬ (P_undel ∧ P_neut) ∧
      (P_adv → ∃ a' : ℕ, a' < a ∧ ∃ αRed : Fin (a' + 1) → ℝ,
        αRed 0 * α 0 ≠ 0 ∧ descendingPoly αRed = descendingPoly (neutralPDClosedLoopCoeff α Kd) ∧
        (∀ y : ℝ → ℝ, IsNeutralPDSol α Kd τ y ↔ IsAdvancedDelayScalarSol αRed α τ y) ∧
        (∀ y u : ℝ → ℝ, IsIPClosedLoopSol α β αCtrl K τ y u →
          IsAdvancedDelayScalarSol αRed α τ y)) ∧
      (P_undel →
        (∀ y : ℝ → ℝ, IsNeutralPDSol α Kd τ y ↔
          ContDiff ℝ a y ∧ ∀ t : ℝ, 0 ≤ t → linearDiffOp α y (t - τ) = 0) ∧
        (∀ y u : ℝ → ℝ, IsIPClosedLoopSol α β αCtrl K τ y u →
          ContDiff ℝ a y ∧ ∀ t : ℝ, 0 ≤ t → linearDiffOp α y (t - τ) = 0)) ∧
      (P_neut → neutralPDClosedLoopCoeff α Kd 0 * α 0 ≠ 0 ∧
        (∀ y : ℝ → ℝ, IsNeutralPDSol α Kd τ y ↔
          IsNeutralDelayScalarSol (neutralPDClosedLoopCoeff α Kd) α τ y) ∧
        (∀ y u : ℝ → ℝ, IsIPClosedLoopSol α β αCtrl K τ y u →
          IsNeutralDelayScalarSol (neutralPDClosedLoopCoeff α Kd) α τ y)) := by
  classical
  have hα0 : α 0 ≠ 0 := left_ne_zero_of_mul hαβ; have hβ0 : β 0 ≠ 0 := right_ne_zero_of_mul hαβ
  set Kd := ipEquivalentPDGains β αCtrl K
  have hpd : ∀ {y u}, IsIPClosedLoopSol α β αCtrl K τ y u → IsNeutralPDSol α Kd τ y :=
    isNeutralPDSol_of_isIPClosedLoopSol hab hαCtrl hτ
  refine ⟨ipEquivalentPDGains_zero_ne_zero hβ0 hαCtrl K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hgt : b + 1 < a
    · exact Or.inr (Or.inr (Or.inl hgt))
    · have h_eq : a = b + 1 := by omega
      by_cases h0 : α 0 = Kd 0
      · by_cases hall : ∀ i : Fin (a + 1), α i = Kd ⟨(i : ℕ), by omega⟩
        · exact Or.inr (Or.inl ⟨h_eq, hall⟩)
        · push Not at hall; obtain ⟨i, hi⟩ := hall
          have hi0 : i ≠ 0 := fun h ↦ hi (by simpa [h] using h0)
          exact Or.inl ⟨h_eq, h0, i, Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0), hi⟩
      · exact Or.inr (Or.inr (Or.inr h0))
  · rintro ⟨⟨_, _, i, _, hi⟩, ⟨_, hall⟩⟩; exact hi (hall i)
  · rintro ⟨⟨h_eq, h0, _⟩, hgt | hne⟩; · omega
    exact hne h0
  · rintro ⟨⟨h_eq, hall⟩, hgt | hne⟩; · omega
    exact hne (hall 0)
  · rintro ⟨h_eq, h0, hex⟩
    obtain ⟨a', ha', αRed, _, hprod, hpoly, hiff⟩ :=
      exists_isAdvancedDelayScalarSol_of_isNeutralPDSol h_eq hα0 h0 hex τ
    exact ⟨a', ha', αRed, hprod, hpoly, hiff, fun y _ hsol ↦ (hiff y).mp (hpd hsol)⟩
  · rintro ⟨h_eq, hall⟩
    have hiff := fun y ↦ isNeutralPDSol_iff_shifted_undelayed h_eq hall τ y
    exact ⟨hiff, fun y _ hsol ↦ (hiff y).mp (hpd hsol)⟩
  · intro hneut
    have hn := isNeutralDelayScalarSol_of_isNeutralPDSol hab hα0 hneut τ
    exact ⟨(hn 0).1, fun y ↦ (hn y).2, fun y _ hsol ↦ (hn y).2.mp (hpd hsol)⟩

end IPEquivalenceAndTrichotomy

end Papers.arxiv_2309_06992
