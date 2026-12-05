/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béla Nagy and Szilárd Gy. Révész, "On the weighted trigonometric Bojanov-Chebyshev extremal
problem", arXiv:2309.06083 (arXiv:2309.06083v1), https://arxiv.org/abs/2309.06083v1. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2309_06083/README.md. -/

public import PaperLib.Analysis.SumOfTranslates.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.SumOfTranslates.TorusContinuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.EReal.BigOperators
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Instances.EReal

/-!
# Counterexamples: Equioscillation, Majorization, and Minimax < Maximin

Formalization of Section 7 of Nagy and Révész (`arXiv:2309.06083v1`)
for $K(t) = \log |\sin(\pi t)|$ with $n = 2$ and unit weights $\nu_1 = \nu_2 = 1$:

1. **Discontinuous field (`ex:counterexample`, Section 7.1)**: for `exField` taking $0$ on
   $\{0\} \cup [1/2, 1)$ and $-\infty$ on $(0, 1/2)$, $M^*(\overline{L}) = -2\log 2 < -\log 2 =
   m^*(\overline{L})$, and every $\lambda \in [-2\log 2, -\log 2]$ is an equioscillation value.
2. **Continuous field (Section 7.2)**: for $\alpha > 4\pi$, `contExField α` preserves both extremal
   witnesses, giving $\widetilde{M}^*(\overline{L}) = -2\log 2 < -\log 2 \le
   \widetilde{m}^*(\overline{L})$.

## Main declarations

* `Papers.arxiv_2309_06083.exKernel`, `exKernel_eq_unitWeights`, `exField`, `exField_periodic`,
  `exField_le_zero`, `isPeriodicFieldFun_exField`, `sumTranslates_exField_eq_log_cos`,
  `exCounterexample_torusMaxInf_le`, `exCounterexample_maximin_witness`,
  `exCounterexample_torusMaximin`, `exCounterexample_torusMaxSup_ge`,
  `exCounterexample_minimax_witness`, `exCounterexample_torusMinimax`,
  `exCounterexample_equioscillating_family`.
* `Papers.arxiv_2309_06083.contExField`, `contExField_apply_Ico`, `contExField_periodic`,
  `continuous_contExField`, `exField_le_contExField`, `isPeriodicFieldFun_contExField`,
  `contExField_maximin_witness`, `contExField_minimax_witness`, `contExField_torusMinimax`,
  `contExField_minimax_lt_maximin`.

## Source correspondence & errata

* `main.tex` (`arXiv:2309.06083v1`): Section 7
  (`\label{sec:counterexample}`, `\eqref{eq:identity}`, Section 7.2).
* In `ex:counterexample` (L2130-2131) and Section 7.2 (L2425-2426), $M^*$ (minimax) and $m^*$
  (maximin) are swapped relative to L2372-2374 and L2433-2435; we prove the sharp corrected values.
* In Section 7.2 (L2408-2410), $f(\mathbf{y}_{\min}, t) = -2\log 2 + \log(1 + 2\sin(2\pi t))$ on
  $[0, 1/2]$ peaks at $t = 1/4$ rather than being monotone on $(-1/12, 1/2]$; we bypass this via
  $\log(1 + 2\sin(2\pi s)) \le 2\sin(2\pi s) \le 4\pi s \le \alpha s$ on $[0, 1/4]$ and symmetry.
-/

@[expose] public noncomputable section

open Filter Set SumOfTranslates
open scoped Topology

namespace Papers.arxiv_2309_06083

/-! ### Kernel, discontinuous field, and trigonometric identity (Section 7.1) -/

/-- The unit-weight two-node log-sine kernel `K₁ = K₂ = log |sin(π ·)|`. -/
def exKernel : Fin 2 → ℝ → EReal := fun _ ↦ SumOfTranslates.logSinKernel
theorem exKernel_def : exKernel = fun _ ↦ SumOfTranslates.logSinKernel := rfl

@[simp, grind =]
theorem exKernel_apply (j : Fin 2) (s : ℝ) : exKernel j s = SumOfTranslates.logSinKernel s := rfl

/-- Equality between `exKernel` and the unit-weight scaling of `SumOfTranslates.logSinKernel`. -/
theorem exKernel_eq_unitWeights :
    exKernel = fun j s ↦
      ((fun _ : Fin 2 ↦ (1 : ℝ)) j : EReal) * SumOfTranslates.logSinKernel s := by
  funext j s; simp [exKernel]

/-- Discontinuous $1$-periodic external field of Section 7.1 (`ex:counterexample`): $J(t) = 0$ on
$\{0\} \cup [1/2, 1)$ and $J(t) = -\infty$ on $(0, 1/2)$. -/
def exField (t : ℝ) : EReal := if Int.fract t = 0 ∨ 1 / 2 ≤ Int.fract t then 0 else ⊥
theorem exField_def (t : ℝ) :
    exField t = if Int.fract t = 0 ∨ 1 / 2 ≤ Int.fract t then 0 else ⊥ := rfl

/-- `exField` is $1$-periodic on $\mathbb{R}$. -/
theorem exField_periodic : Function.Periodic exField 1 := fun t ↦ by
  simp [exField_def, Int.fract_add_one]

/-- `exField` is bounded above by $0$ everywhere on $\mathbb{R}$. -/
theorem exField_le_zero (t : ℝ) : exField t ≤ 0 := by rw [exField_def]; split_ifs <;> simp

private lemma exField_eq_zero_of_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : t = 0 ∨ 1 / 2 ≤ t) :
    exField t = 0 := by rw [exField_def, Int.fract_eq_self.mpr ht]; split_ifs; rfl
private lemma exField_eq_zero_one : exField 1 = 0 := by
  rw [show (1 : ℝ) = 0 + 1 by norm_num, exField_periodic 0]
  exact exField_eq_zero_of_Ico (by norm_num) (Or.inl rfl)
private lemma exField_eq_bot_of_Ioo_one {t : ℝ} (ht1 : 1 < t) (ht2 : t < 3 / 2) :
    exField t = ⊥ := by
  rw [show t = (t - 1) + 1 by ring, exField_periodic (t - 1), exField_def,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, ite_eq_right (by rintro (h | h) <;> linarith)]

/-- `exField` is a $1$-periodic external $2$-field function. -/
theorem isPeriodicFieldFun_exField : SumOfTranslates.IsPeriodicFieldFun 2 exField := by
  rw [isPeriodicFieldFun_def]; refine ⟨exField_periodic, ⟨0, fun t ↦ by
    simpa using exField_le_zero t⟩, ⟨{0, 1 / 2, 3 / 4}, fun t ht ↦ ?_, by norm_num⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> exact ⟨by norm_num, by
    rw [exField_eq_zero_of_Ico (by norm_num) (by norm_num)]; exact EReal.zero_ne_bot⟩

/-- Exact trigonometric identity (`\eqref{eq:identity}`) for `pureSumTranslates exKernel`:
at nodes $y_1 = (x - z)/2$ and $y_2 = (x + z)/2$,
$$f(\mathbf{y}, t) = -\log 2 + \log \lvert \cos(\pi z) - \cos(\pi(2t - x)) \rvert.$$ -/
theorem sumTranslates_exField_eq_log_cos (x z t : ℝ) :
    SumOfTranslates.pureSumTranslates exKernel ![(x - z) / 2, (x + z) / 2] t =
      if Real.cos (Real.pi * z) - Real.cos (Real.pi * (2 * t - x)) = 0 then ⊥
      else ((-Real.log 2 +
        Real.log |Real.cos (Real.pi * z) - Real.cos (Real.pi * (2 * t - x))| : ℝ) : EReal) := by
  rw [pureSumTranslates_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, exKernel_apply]
  set s₁ := Real.sin (Real.pi * (t - (x - z) / 2)); set s₂ := Real.sin (Real.pi * (t - (x + z) / 2))
  set d := Real.cos (Real.pi * z) - Real.cos (Real.pi * (2 * t - x))
  have hd : s₁ * s₂ = d / 2 := by
    set a := Real.pi * (t - (x - z) / 2); set b := Real.pi * (t - (x + z) / 2)
    dsimp [s₁, s₂, d]; rw [show Real.pi * z = a - b by dsimp [a, b]; ring,
      show Real.pi * (2 * t - x) = a + b by dsimp [a, b]; ring, Real.cos_sub, Real.cos_add]; ring
  by_cases hs₁ : s₁ = 0
  · rw [logSinKernel_def, ite_eq_left hs₁, EReal.bot_add,
      ite_eq_left (show d = 0 by linarith [show d / 2 = 0 by rw [← hd, hs₁, zero_mul]])]
  · by_cases hs₂ : s₂ = 0
    · rw [logSinKernel_def, logSinKernel_def, ite_eq_right hs₁, ite_eq_left hs₂, EReal.add_bot,
        ite_eq_left (show d = 0 by linarith [show d / 2 = 0 by rw [← hd, hs₂, mul_zero]])]
    · have hd0 : d ≠ 0 := fun h ↦ mul_ne_zero hs₁ hs₂ (by rw [hd, h, zero_div])
      rw [logSinKernel_def, logSinKernel_def, ite_eq_right hs₁, ite_eq_right hs₂, ite_eq_right hd0,
        ← EReal.coe_add, EReal.coe_eq_coe_iff,
        ← Real.log_mul (abs_pos.mpr hs₁).ne' (abs_pos.mpr hs₂).ne', show |s₁| * |s₂| = |d| / 2 by
          rw [← abs_mul, hd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
        Real.log_div (abs_pos.mpr hd0).ne' two_ne_zero]; ring

/-! ### Private 2-node torus geometry and shared witness helpers -/

private lemma liftedArc_fin2_zero (x : Fin 2 → ℝ) : liftedArc x 0 = Icc (x 0) (x 1) := rfl
private lemma liftedArc_fin2_one (x : Fin 2 → ℝ) : liftedArc x 1 = Icc (x 1) (x 0 + 1) := rfl
private lemma openLifted_two_of_lt {y₁ y₂ : ℝ} (h12 : y₁ < y₂) (h21 : y₂ < y₁ + 1) :
    ![y₁, y₂] ∈ openLiftedCyclicSimplex 2 :=
  mem_openLiftedCyclicSimplex_iff.mpr ⟨fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h12,
    fun _ ↦ by simpa using h21⟩
private lemma openTorus_mem_closed {y : Fin 2 → UnitAddCircle} (hy : y ∈ openTorusSimplex 2) :
    y ∈ closedTorusSimplex 2 := by
  obtain ⟨x, hx, hxy⟩ := mem_openTorusSimplex_iff.mp hy
  exact mem_closedTorusSimplex_iff.mpr ⟨x, ⟨hx.1.monotone, fun hn ↦ (hx.2 hn).le⟩, hxy⟩
private lemma torusSumTranslates_exKernel_swap (J : ℝ → EReal) (y : Fin 2 → UnitAddCircle)
    (t : UnitAddCircle) :
    torusSumTranslates exKernel J (y ∘ Equiv.swap 0 1) t = torusSumTranslates exKernel J y t := by
  simp only [torusSumTranslates_apply, torusPureSumTranslates_apply, exKernel_def]
  congr 1; rw [Fin.sum_univ_two, Fin.sum_univ_two]; exact add_comm _ _
private lemma torusMaxInf_exKernel_swap (J : ℝ → EReal) (y : Fin 2 → UnitAddCircle) :
    torusMaxInf exKernel J (y ∘ Equiv.swap 0 1) = torusMaxInf exKernel J y := by
  by_cases hdiag : y ∈ torusDiag 2
  · rw [show y ∘ Equiv.swap 0 1 = y from funext fun i ↦ hdiag (Equiv.swap 0 1 i) i]
  · have hnd' : y ∘ Equiv.swap 0 1 ∉ torusDiag 2 := fun h ↦ hdiag fun i j ↦ by
      have h01 := h 1 0; fin_cases i <;> fin_cases j <;> first | rfl | exact h01 | exact h01.symm
    have harc : ∀ k : Fin 2, torusArcMax exKernel J (y ∘ Equiv.swap 0 1) k =
        torusArcMax exKernel J y (Equiv.swap 0 1 k) := fun k ↦ by
      rw [torusArcMax_def, torusArcMax_def, torusArc_of_not_mem_diag (by decide) hnd' k,
        torusArc_of_not_mem_diag (by decide) hdiag (Equiv.swap 0 1 k)]
      simp_rw [torusSumTranslates_exKernel_swap]; fin_cases k <;> rfl
    rw [torusMaxInf_def, torusMaxInf_def]; exact le_antisymm
      (le_iInf fun k ↦ (iInf_le _ (Equiv.swap 0 1 k)).trans_eq
        (by rw [harc, Equiv.swap_apply_self]))
      (le_iInf fun k ↦ (iInf_le _ (Equiv.swap 0 1 k)).trans_eq (harc k).symm)
private lemma torusMaxInf_eq_of_arcs {J : ℝ → EReal} {y : Fin 2 → UnitAddCircle} {v : EReal}
    (h0 : torusArcMax exKernel J y 0 = v) (h1 : torusArcMax exKernel J y 1 = v) :
    torusMaxInf exKernel J y = v :=
  (torusMaxInf_def exKernel J y).symm ▸ le_antisymm ((iInf_le _ 0).trans_eq h0)
    (le_iInf fun k ↦ by fin_cases k <;> [exact h0.ge; exact h1.ge])
private lemma torusMaxSup_eq_of_arcs {J : ℝ → EReal} {y : Fin 2 → UnitAddCircle}
    (hy : y ∈ closedTorusSimplex 2) {v : EReal}
    (h0 : torusArcMax exKernel J y 0 = v) (h1 : torusArcMax exKernel J y 1 = v) :
    torusMaxSup exKernel J y = v :=
  (torusMaxSup_eq_iSup_torusArcMax exKernel J hy).symm ▸ le_antisymm
    (iSup_le fun k ↦ by fin_cases k <;> [exact h0.le; exact h1.le]) (le_iSup_of_le 0 h0.ge)

private lemma ordered_rep_of_closedTorusSimplex_two {y : Fin 2 → UnitAddCircle}
    (hy : y ∈ closedTorusSimplex 2) :
    ∃ (y' : Fin 2 → UnitAddCircle) (y₁ y₂ : ℝ),
      (y' = y ∨ y' = y ∘ Equiv.swap 0 1) ∧ 0 ≤ y₁ ∧ y₁ ≤ y₂ ∧ y₂ < 1 ∧
        y' = fun i ↦ ((![y₁, y₂] : Fin 2 → ℝ) i : UnitAddCircle) := by
  obtain ⟨w, hw, hwy⟩ := mem_closedTorusSimplex_iff.mp hy
  rw [mem_liftedCyclicSimplex_iff] at hw; let m : ℤ := ⌊w 0⌋
  have hu₀_nn := Int.fract_nonneg (w 0); have hu₀_lt := Int.fract_lt_one (w 0)
  have hu₀₁ : w 0 - m ≤ w 1 - m := sub_le_sub_right (hw.1 (by decide : (0 : Fin 2) ≤ 1)) _
  have h10 : w 1 ≤ w 0 + 1 := by simpa using hw.2 (by decide)
  have hm0 : (((m : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
  have hu_c : ∀ j, ((w j - (m : ℝ) : ℝ) : UnitAddCircle) = y j := fun j ↦ by
    rw [QuotientAddGroup.mk_sub, hm0, sub_zero, hwy j]
  by_cases hu₁_lt : w 1 - m < 1
  · exact ⟨y, w 0 - m, w 1 - m, Or.inl rfl, hu₀_nn, hu₀₁, hu₁_lt,
      by ext i; fin_cases i <;> exact (hu_c _).symm⟩
  · push Not at hu₁_lt; refine ⟨y ∘ Equiv.swap 0 1, w 1 - m - 1, w 0 - m, Or.inr rfl,
      by linarith, by linarith, hu₀_lt, ?_⟩
    ext i; fin_cases i
    · change y 1 = ((w 1 - (m : ℝ) - 1 : ℝ) : UnitAddCircle)
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period (1 : ℝ), sub_zero, hu_c 1]
    · exact (hu_c 0).symm

private lemma torusMaxInf_diag_eq_bot (J : ℝ → EReal) (y₁ : ℝ) :
    torusMaxInf exKernel J (fun _ : Fin 2 ↦ (y₁ : UnitAddCircle)) = ⊥ := by
  let y : Fin 2 → UnitAddCircle := fun _ ↦ (y₁ : UnitAddCircle); by_contra hnbot
  have harc : ∀ k : Fin 2, torusArcMax exKernel J y k ≠ ⊥ := fun k hk ↦
    hnbot (by rw [torusMaxInf_def]; exact le_bot_iff.mp ((iInf_le _ k).trans_eq hk))
  have hy_cl : y ∈ closedTorusSimplex 2 := mem_closedTorusSimplex_iff.mpr ⟨fun _ ↦ y₁,
    mem_liftedCyclicSimplex_iff.mpr ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by linarith⟩, fun _ ↦ rfl⟩
  obtain ⟨x, hx, hxy⟩ := mem_openTorusSimplex_iff.mp
    (mem_openTorusSimplex_of_forall_torusArcMax_ne_bot
      (fun _ ↦ isSingularKernel_logSinKernel) hy_cl harc)
  rw [mem_openLiftedCyclicSimplex_iff] at hx
  have h01 := hx.1 (by decide : (0 : Fin 2) < 1)
  have h10 : x 1 < x 0 + 1 := by simpa using hx.2 (by decide)
  linarith [(AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by linarith, by linarith⟩).mp (by
    rw [QuotientAddGroup.mk_sub, hxy 1, hxy 0, sub_self] : ((x 1 - x 0 : ℝ) : UnitAddCircle) = 0)]

private lemma torusArcMax_fin2_eq_lifted {J : ℝ → EReal} (hJ : Function.Periodic J 1)
    {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁) (h12 : y₁ < y₂) (h2 : y₂ < 1) (k : Fin 2) :
    torusArcMax exKernel J (fun i ↦ ((![y₁, y₂] : Fin 2 → ℝ) i : UnitAddCircle)) k =
      liftedArcMax exKernel J ![y₁, y₂] k := by
  have hx := openLifted_two_of_lt h12 (by linarith)
  have hnd : (fun i ↦ ((![y₁, y₂] : Fin 2 → ℝ) i : UnitAddCircle)) ∉ torusDiag 2 := fun hd ↦ by
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (⟨by dsimp; exact h0, by dsimp; linarith⟩ : ![y₁, y₂] 0 ∈ Ico (0 : ℝ) (0 + 1))
      (⟨by dsimp; linarith, by dsimp; linarith⟩ : ![y₁, y₂] 1 ∈ Ico (0 : ℝ) (0 + 1))).mp (hd 0 1)
    dsimp at heq; linarith
  exact (liftedArcMax_eq_torusArcMax (fun _ ↦ periodic_logSinKernel) hJ
    ⟨hx.1.monotone, fun hn ↦ (hx.2 hn).le⟩ (Or.inr hnd) k).symm

private lemma torusArcMax_fin2_zero_eq {J : ℝ → EReal} (hJ_per : Function.Periodic J 1)
    {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁) (h12 : y₁ < y₂) (h2 : y₂ < 1) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc y₁ y₂)
    {v : EReal} (hle : ∀ t ∈ Icc y₁ y₂, sumTranslates exKernel J ![y₁, y₂] t ≤ v)
    (heq : sumTranslates exKernel J ![y₁, y₂] t₀ = v) :
    torusArcMax exKernel J (fun i ↦ ((![y₁, y₂] : Fin 2 → ℝ) i : UnitAddCircle)) 0 = v := by
  rw [torusArcMax_fin2_eq_lifted hJ_per h0 h12 h2 0, liftedArcMax_def, liftedArc_fin2_zero]
  exact le_antisymm (iSup₂_le fun t ht ↦ hle t (by simpa using ht))
    (le_iSup₂_of_le t₀ (by simpa using ht₀) heq.ge)
private lemma torusArcMax_fin2_one_eq {J : ℝ → EReal} (hJ_per : Function.Periodic J 1)
    {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁) (h12 : y₁ < y₂) (h2 : y₂ < 1) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc y₂ (y₁ + 1))
    {v : EReal} (hle : ∀ t ∈ Icc y₂ (y₁ + 1), sumTranslates exKernel J ![y₁, y₂] t ≤ v)
    (heq : sumTranslates exKernel J ![y₁, y₂] t₀ = v) :
    torusArcMax exKernel J (fun i ↦ ((![y₁, y₂] : Fin 2 → ℝ) i : UnitAddCircle)) 1 = v := by
  rw [torusArcMax_fin2_eq_lifted hJ_per h0 h12 h2 1, liftedArcMax_def, liftedArc_fin2_one]
  exact le_antisymm (iSup₂_le fun t ht ↦ hle t (by simpa using ht))
    (le_iSup₂_of_le t₀ (by simpa using ht₀) heq.ge)
private lemma sumTranslates_le_of_abs_cos_le {J : ℝ → EReal} (hJ : ∀ r, J r ≤ 0) {x z t : ℝ} (M : ℝ)
    (hcos : |Real.cos (Real.pi * z) - Real.cos (Real.pi * (2 * t - x))| ≤ M) :
    sumTranslates exKernel J ![(x - z) / 2, (x + z) / 2] t ≤
      ((-Real.log 2 + Real.log M : ℝ) : EReal) := by
  have hle : pureSumTranslates exKernel ![(x - z) / 2, (x + z) / 2] t ≤
      ((-Real.log 2 + Real.log M : ℝ) : EReal) := by
    rw [sumTranslates_exField_eq_log_cos]; split_ifs with h0
    · exact bot_le
    · rw [EReal.coe_le_coe_iff]; linarith [Real.log_le_log (abs_pos.mpr h0) hcos]
  rw [sumTranslates_apply]; exact (add_le_add (hJ t) hle).trans (by simp)
private lemma pureSum_eq_ereal_of_abs_cos_pos {x z t : ℝ} (M : ℝ) (hM : 0 < M)
    (hcos : |Real.cos (Real.pi * z) - Real.cos (Real.pi * (2 * t - x))| = M) :
    pureSumTranslates exKernel ![(x - z) / 2, (x + z) / 2] t =
      ((-Real.log 2 + Real.log M : ℝ) : EReal) := by
  rw [sumTranslates_exField_eq_log_cos,
    ite_eq_right (fun h0 ↦ by rw [h0, abs_zero] at hcos; linarith), hcos]
private lemma cos_pi_mul_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Real.cos (Real.pi * b) ≤ Real.cos (Real.pi * a) :=
  Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ha)
    (mul_le_of_le_one_right Real.pi_pos.le hb) (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)
private lemma abs_cos_sub_cos_le_one_sub_of_mem {x z t : ℝ} (hz1 : z ≤ 1)
    (ht1 : (x - z) / 2 ≤ t) (ht2 : t ≤ (x + z) / 2) :
    |Real.cos (Real.pi * z) - Real.cos (Real.pi * (2 * t - x))| ≤ 1 - Real.cos (Real.pi * z) := by
  have hcos_ge : Real.cos (Real.pi * z) ≤ Real.cos (Real.pi * (2 * t - x)) := by
    rw [← Real.cos_abs (Real.pi * (2 * t - x)), abs_mul, abs_of_pos Real.pi_pos]
    exact cos_pi_mul_le _ z (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) hz1
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcos_ge)]
  linarith [Real.cos_le_one (Real.pi * (2 * t - x))]
private lemma abs_cos_sub_cos_le_one_add_of_mem {x z t : ℝ} (hz0 : 0 ≤ z)
    (ht1 : (x + z) / 2 ≤ t) (ht2 : t ≤ (x - z) / 2 + 1) :
    |Real.cos (Real.pi * z) - Real.cos (Real.pi * (2 * t - x))| ≤ 1 + Real.cos (Real.pi * z) := by
  set u := 2 * t - x
  have hcos_le : Real.cos (Real.pi * u) ≤ Real.cos (Real.pi * z) := by
    by_cases hu : u ≤ 1
    · exact cos_pi_mul_le z u hz0 (by dsimp [u]; linarith) hu
    · push Not at hu; rw [show Real.cos (Real.pi * u) = Real.cos (Real.pi * (2 - u)) by
        rw [show Real.pi * (2 - u) = 2 * Real.pi - Real.pi * u by ring, Real.cos_two_pi_sub]]
      exact cos_pi_mul_le z (2 - u) hz0 (by dsimp [u]; linarith) (by dsimp [u]; linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hcos_le)]; linarith [Real.neg_one_le_cos (Real.pi * u)]
private lemma neg_two_mul_log_two_eq :
    ((-Real.log 2 + Real.log (1 / 2) : ℝ) : EReal) = (-2 * Real.log 2 : EReal) := by
  rw [one_div, Real.log_inv, show -Real.log 2 + -Real.log 2 = (-2 : ℝ) * Real.log 2 by ring]
  push_cast; rfl
private lemma neg_two_mul_log_two_coe :
    ((-2 * Real.log 2 : ℝ) : EReal) = (-2 * Real.log 2 : EReal) := by push_cast; rfl
private lemma pair_vec_add_sub_eq (y₁ y₂ : ℝ) :
    (![y₁, y₂] : Fin 2 → ℝ) = ![((y₁ + y₂) - (y₂ - y₁)) / 2, ((y₁ + y₂) + (y₂ - y₁)) / 2] := by
  ext i; fin_cases i <;> simp <;> ring

private lemma maximin_witness_of_field {J : ℝ → EReal} (hJ_per : Function.Periodic J 1)
    (hJ_le : ∀ t, J t ≤ 0) (hJ_half : J (1 / 2) = 0) (hJ_one : J 1 = 0) :
    let y : Fin 2 → UnitAddCircle :=
      fun i ↦ if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else ((3 / 4 : ℝ) : UnitAddCircle)
    y ∈ openTorusSimplex 2 ∧ IsTorusEquioscillating exKernel J y ∧
      torusArcMax exKernel J y 0 = (-Real.log 2 : EReal) ∧
      torusArcMax exKernel J y 1 = (-Real.log 2 : EReal) := by
  intro y; have hpair : (![1 / 4, 3 / 4] : Fin 2 → ℝ) = ![(1 - 1 / 2) / 2, (1 + 1 / 2) / 2] := by
    ext i; fin_cases i <;> norm_num
  have hle : ∀ t, sumTranslates exKernel J ![1 / 4, 3 / 4] t ≤ (-Real.log 2 : EReal) := fun t ↦ by
    rw [hpair]; refine (sumTranslates_le_of_abs_cos_le hJ_le 1 ?_).trans (by simp)
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, zero_sub, abs_neg]
    exact Real.abs_cos_le_one _
  have hval : ∀ t : ℝ, |Real.cos (Real.pi * (2 * t - 1))| = 1 → J t = 0 →
      sumTranslates exKernel J ![1 / 4, 3 / 4] t = (-Real.log 2 : EReal) := fun t ht hJt ↦ by
    rw [sumTranslates_apply, hJt, zero_add, hpair]
    have h := pureSum_eq_ereal_of_abs_cos_pos 1 zero_lt_one (x := 1) (z := 1 / 2) (t := t) (by
      rwa [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, zero_sub, abs_neg])
    simpa using h
  have hy_vec : y = fun i ↦ ((![1 / 4, 3 / 4] : Fin 2 → ℝ) i : UnitAddCircle) := by
    ext i; fin_cases i <;> rfl
  have hm0 : torusArcMax exKernel J y 0 = (-Real.log 2 : EReal) := hy_vec ▸ torusArcMax_fin2_zero_eq
    hJ_per (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (fun t _ ↦ hle t)
    (hval (1 / 2) (by norm_num) hJ_half)
  have hm1 : torusArcMax exKernel J y 1 = (-Real.log 2 : EReal) := hy_vec ▸ torusArcMax_fin2_one_eq
    hJ_per (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (fun t _ ↦ hle t)
    (hval 1 (by norm_num) hJ_one)
  exact ⟨mem_openTorusSimplex_iff.mpr
    ⟨![1 / 4, 3 / 4], openLifted_two_of_lt (by norm_num) (by norm_num), by simp [hy_vec]⟩,
    fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [hm0, hm1], hm0, hm1⟩

private lemma pureSum_minimax_non_Ioo_abs_le {t : ℝ} (ht1 : 7 / 12 ≤ t) (ht2 : t ≤ 19 / 12)
    (hmid : ¬(1 < t ∧ t < 3 / 2)) :
    |Real.cos (Real.pi * (1 / 3)) - Real.cos (Real.pi * (2 * t - 3 / 2))| ≤ 1 / 2 := by
  have hcos_nn : 0 ≤ Real.cos (Real.pi * (2 * t - 3 / 2)) := by
    rcases le_or_gt t 1 with ht_le | ht_gt
    · exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    · have ht32 : 3 / 2 ≤ t := not_lt.mp (not_and.mp hmid ht_gt)
      rw [show Real.cos (Real.pi * (2 * t - 3 / 2)) = Real.cos (Real.pi * (2 - (2 * t - 3 / 2))) by
        rw [show Real.pi * (2 - (2 * t - 3 / 2)) = 2 * Real.pi - Real.pi * (2 * t - 3 / 2) by ring,
          Real.cos_two_pi_sub]]
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  exact abs_le.mpr ⟨by linarith [Real.cos_le_one (Real.pi * (2 * t - 3 / 2))], by linarith⟩

private lemma minimax_witness_of_field {J : ℝ → EReal} (hJ_per : Function.Periodic J 1)
    (hJ_le : ∀ t, J t ≤ 0) (hJ_34 : J (3 / 4) = 0) (hJ_one : J 1 = 0)
    (hJ_Ioo : ∀ t, 1 < t → t < 3 / 2 →
      sumTranslates exKernel J ![7 / 12, 11 / 12] t ≤ (-2 * Real.log 2 : EReal)) :
    let y : Fin 2 → UnitAddCircle :=
      fun i ↦ if i = 0 then ((7 / 12 : ℝ) : UnitAddCircle) else ((11 / 12 : ℝ) : UnitAddCircle)
    y ∈ openTorusSimplex 2 ∧ IsTorusEquioscillating exKernel J y ∧
      torusArcMax exKernel J y 0 = (-2 * Real.log 2 : EReal) ∧
      torusArcMax exKernel J y 1 = (-2 * Real.log 2 : EReal) := by
  intro y; have hpair : (![7 / 12, 11 / 12] : Fin 2 → ℝ) =
      ![(3 / 2 - 1 / 3) / 2, (3 / 2 + 1 / 3) / 2] := by ext i; fin_cases i <;> norm_num
  have hy_vec : y = fun i ↦ ((![7 / 12, 11 / 12] : Fin 2 → ℝ) i : UnitAddCircle) := by
    ext i; fin_cases i <;> rfl
  have hm0 : torusArcMax exKernel J y 0 = (-2 * Real.log 2 : EReal) := by
    rw [hy_vec]; refine torusArcMax_fin2_zero_eq hJ_per (by norm_num) (by norm_num) (by norm_num)
      (t₀ := 3 / 4) ⟨by norm_num, by norm_num⟩ (fun t ht ↦ ?_) ?_
    · rw [hpair, ← neg_two_mul_log_two_eq]; exact sumTranslates_le_of_abs_cos_le hJ_le (1 / 2)
        (pureSum_minimax_non_Ioo_abs_le ht.1 (by linarith [ht.2]) (fun h ↦ by linarith [h.1, ht.2]))
    · rw [sumTranslates_apply, hJ_34, zero_add, hpair, ← neg_two_mul_log_two_eq]
      refine pureSum_eq_ereal_of_abs_cos_pos (1 / 2) (by norm_num) ?_
      rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num
  have hm1 : torusArcMax exKernel J y 1 = (-2 * Real.log 2 : EReal) := by
    rw [hy_vec]; refine torusArcMax_fin2_one_eq hJ_per (by norm_num) (by norm_num) (by norm_num)
      (t₀ := 1) ⟨by norm_num, by norm_num⟩ (fun t ht ↦ ?_) ?_
    · by_cases hmid : 1 < t ∧ t < 3 / 2
      · exact hJ_Ioo t hmid.1 hmid.2
      · rw [hpair, ← neg_two_mul_log_two_eq]; exact sumTranslates_le_of_abs_cos_le hJ_le (1 / 2)
          (pureSum_minimax_non_Ioo_abs_le (by linarith [ht.1]) (by linarith [ht.2]) hmid)
    · rw [sumTranslates_apply, hJ_one, zero_add, hpair, ← neg_two_mul_log_two_eq]
      refine pureSum_eq_ereal_of_abs_cos_pos (1 / 2) (by norm_num) ?_
      rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three,
        show Real.pi * (2 * (1 : ℝ) - 3 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num
  exact ⟨mem_openTorusSimplex_iff.mpr
    ⟨![7 / 12, 11 / 12], openLifted_two_of_lt (by norm_num) (by norm_num), by simp [hy_vec]⟩,
    fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [hm0, hm1], hm0, hm1⟩

/-! ### Section 7.1: Maximin, minimax, and continuum of equioscillation values -/

/-- Upper bound on the torus arc-maxima minimum for `exKernel` and `exField`:
for every $y \in \overline{L}$, $\underline{m}^*(y) \le -\log 2$. -/
theorem exCounterexample_torusMaxInf_le (y : Fin 2 → UnitAddCircle)
    (hy : y ∈ SumOfTranslates.closedTorusSimplex 2) :
    SumOfTranslates.torusMaxInf exKernel exField y ≤ (-Real.log 2 : EReal) := by
  obtain ⟨y', y₁, y₂, hswap, hy₁, hy₁₂, hy₂, hy'⟩ := ordered_rep_of_closedTorusSimplex_two hy
  rw [show torusMaxInf exKernel exField y = torusMaxInf exKernel exField y' from
    hswap.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ (torusMaxInf_exKernel_swap exField y).symm), hy']
  rcases eq_or_lt_of_le hy₁₂ with rfl | hlt
  · rw [show (fun i : Fin 2 ↦ ((![y₁, y₁] : Fin 2 → ℝ) i : UnitAddCircle)) =
        fun _ ↦ (y₁ : UnitAddCircle) from funext fun i ↦ by fin_cases i <;> rfl,
      torusMaxInf_diag_eq_bot]; exact bot_le
  · set x := y₁ + y₂; set z := y₂ - y₁; rw [torusMaxInf_def]
    by_cases hcos : 0 ≤ Real.cos (Real.pi * z)
    · refine (iInf_le _ 0).trans ?_
      rw [torusArcMax_fin2_eq_lifted exField_periodic hy₁ hlt hy₂ 0, liftedArcMax_def,
        liftedArc_fin2_zero]; refine iSup₂_le fun t ht ↦ ?_
      have ht' : y₁ ≤ t ∧ t ≤ y₂ := by simpa using ht
      rw [pair_vec_add_sub_eq]; exact (sumTranslates_le_of_abs_cos_le exField_le_zero 1
        ((abs_cos_sub_cos_le_one_sub_of_mem (x := x) (z := z) (t := t) (by dsimp [z]; linarith)
          (by dsimp [x, z]; linarith [ht'.1]) (by dsimp [x, z]; linarith [ht'.2])).trans
          (by linarith))).trans (by simp)
    · push Not at hcos; refine (iInf_le _ 1).trans ?_
      rw [torusArcMax_fin2_eq_lifted exField_periodic hy₁ hlt hy₂ 1, liftedArcMax_def,
        liftedArc_fin2_one]; refine iSup₂_le fun t ht ↦ ?_
      have ht' : y₂ ≤ t ∧ t ≤ y₁ + 1 := by simpa using ht
      rw [pair_vec_add_sub_eq]; exact (sumTranslates_le_of_abs_cos_le exField_le_zero 1
        ((abs_cos_sub_cos_le_one_add_of_mem (x := x) (z := z) (t := t) (by dsimp [z]; linarith)
          (by dsimp [x, z]; linarith [ht'.1]) (by dsimp [x, z]; linarith [ht'.2])).trans
          (by linarith))).trans (by simp)

/-- Maximin witness $(1/4, 3/4)$ for `exKernel` and `exField`: it lies in the open torus simplex,
is equioscillating, and both arc maxima equal $-\log 2$. -/
theorem exCounterexample_maximin_witness :
    let y : Fin 2 → UnitAddCircle :=
      fun i ↦ if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else ((3 / 4 : ℝ) : UnitAddCircle)
    y ∈ SumOfTranslates.openTorusSimplex 2 ∧
      SumOfTranslates.IsTorusEquioscillating exKernel exField y ∧
      SumOfTranslates.torusArcMax exKernel exField y 0 = (-Real.log 2 : EReal) ∧
      SumOfTranslates.torusArcMax exKernel exField y 1 = (-Real.log 2 : EReal) :=
  maximin_witness_of_field exField_periodic exField_le_zero
    (exField_eq_zero_of_Ico (by norm_num) (Or.inr le_rfl)) exField_eq_zero_one

/-- Exact maximin value $m^*(\overline{L}) = -\log 2$ for Section 7.1 (`ex:counterexample`). -/
theorem exCounterexample_torusMaximin :
    SumOfTranslates.torusMaximin exKernel exField = (-Real.log 2 : EReal) := by
  obtain ⟨hy_open, _, hm0, hm1⟩ := exCounterexample_maximin_witness
  set y : Fin 2 → UnitAddCircle :=
    fun i ↦ if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else ((3 / 4 : ℝ) : UnitAddCircle)
  rw [torusMaximin_def]; exact le_antisymm
    (iSup₂_le fun z hz ↦ exCounterexample_torusMaxInf_le z hz)
    (le_iSup₂_of_le y (openTorus_mem_closed hy_open) (torusMaxInf_eq_of_arcs hm0 hm1).ge)

/-- Lower bound on the torus global maximum for `exKernel` and `exField`:
for every $y \in \overline{L}$, $-2\log 2 \le \overline{m}^*(y)$. -/
theorem exCounterexample_torusMaxSup_ge (y : Fin 2 → UnitAddCircle)
    (hy : y ∈ SumOfTranslates.closedTorusSimplex 2) :
    (-2 * Real.log 2 : EReal) ≤ SumOfTranslates.torusMaxSup exKernel exField y := by
  obtain ⟨y', y₁, y₂, hswap, hy₁, hy₁₂, hy₂, hy'⟩ := ordered_rep_of_closedTorusSimplex_two hy
  rw [show torusMaxSup exKernel exField y = torusMaxSup exKernel exField y' from
    hswap.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ by simp only [torusMaxSup_def,
      torusSumTranslates_exKernel_swap]), hy']
  set x := y₁ + y₂; set z := y₂ - y₁
  suffices hpt : ∃ t : ℝ, exField t = 0 ∧
      1 / 2 ≤ |Real.cos (Real.pi * z) - Real.cos (Real.pi * (2 * t - x))| by
    obtain ⟨t, hJt, hcos⟩ := hpt
    refine (?_ : (-2 * Real.log 2 : EReal) ≤ sumTranslates exKernel exField ![y₁, y₂] t).trans ?_
    · rw [sumTranslates_apply, hJt, zero_add, pair_vec_add_sub_eq, sumTranslates_exField_eq_log_cos,
        ite_eq_right (abs_pos.mp (by linarith)), ← neg_two_mul_log_two_eq, EReal.coe_le_coe_iff]
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hcos]
    · have hper : ∀ j, Function.Periodic (exKernel j) 1 := fun _ ↦ periodic_logSinKernel
      rw [← torusSumTranslates_coe hper exField_periodic ![y₁, y₂] t, torusMaxSup_def]
      exact le_iSup _ (t : UnitAddCircle)
  by_cases hcos : |Real.cos (Real.pi * z)| ≤ 1 / 2
  · have hx_mem : x / 2 ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    by_cases hx_bad : 0 < x / 2 ∧ x / 2 < 1 / 2
    · refine ⟨x / 2 + 1 / 2, exField_eq_zero_of_Ico ⟨by linarith, by linarith⟩
        (Or.inr (by linarith)), ?_⟩
      rw [show 2 * (x / 2 + 1 / 2) - x = 1 by ring, mul_one, Real.cos_pi, sub_neg_eq_add]
      exact (by linarith [(abs_le.mp hcos).1] : 1 / 2 ≤ Real.cos (Real.pi * z) + 1).trans
        (le_abs_self _)
    · refine ⟨x / 2, exField_eq_zero_of_Ico hx_mem ((eq_or_lt_of_le hx_mem.1).elim
        (fun h0 ↦ Or.inl h0.symm) (fun hp ↦ Or.inr (not_lt.mp (not_and.mp hx_bad hp)))), ?_⟩
      rw [show 2 * (x / 2) - x = 0 by ring, mul_zero, Real.cos_zero, abs_sub_comm]
      exact (by linarith [(abs_le.mp hcos).2] : 1 / 2 ≤ 1 - Real.cos (Real.pi * z)).trans
        (le_abs_self _)
  · push Not at hcos; set a := Real.cos (Real.pi * z); set b := Real.cos (Real.pi * x)
    have h2a : |(a - b) + (a + b)| = 2 * |a| := by
      rw [show (a - b) + (a + b) = 2 * a by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : 2 * |a| ≤ |a - b| + |a + b| := h2a ▸ abs_add_le (a - b) (a + b)
    by_cases h0 : 1 / 2 ≤ |a - b|
    · exact ⟨0, exField_eq_zero_of_Ico (by norm_num) (Or.inl rfl), by
        simpa [a, b, mul_zero, zero_sub, mul_neg, Real.cos_neg] using h0⟩
    · refine ⟨1 / 2, exField_eq_zero_of_Ico (by norm_num) (Or.inr le_rfl), ?_⟩
      rw [show Real.cos (Real.pi * (2 * (1 / 2 : ℝ) - x)) = -b by
        rw [show Real.pi * (2 * (1 / 2 : ℝ) - x) = Real.pi - Real.pi * x by ring, Real.cos_pi_sub],
        sub_neg_eq_add]; linarith

/-- Minimax witness $(7/12, 11/12)$ for `exKernel` and `exField`: it lies in the open torus
simplex, is equioscillating, and both arc maxima equal $-2\log 2$. -/
theorem exCounterexample_minimax_witness :
    let y : Fin 2 → UnitAddCircle :=
      fun i ↦ if i = 0 then ((7 / 12 : ℝ) : UnitAddCircle) else ((11 / 12 : ℝ) : UnitAddCircle)
    y ∈ SumOfTranslates.openTorusSimplex 2 ∧
      SumOfTranslates.IsTorusEquioscillating exKernel exField y ∧
      SumOfTranslates.torusArcMax exKernel exField y 0 = (-2 * Real.log 2 : EReal) ∧
      SumOfTranslates.torusArcMax exKernel exField y 1 = (-2 * Real.log 2 : EReal) := by
  refine minimax_witness_of_field exField_periodic exField_le_zero
    (exField_eq_zero_of_Ico (by norm_num) (Or.inr (by norm_num))) exField_eq_zero_one
    fun t ht1 ht2 ↦ ?_
  rw [sumTranslates_apply, exField_eq_bot_of_Ioo_one ht1 ht2, EReal.bot_add]; exact bot_le

/-- Exact minimax value $M^*(\overline{L}) = -2\log 2$ for Section 7.1 (`ex:counterexample`). -/
theorem exCounterexample_torusMinimax :
    SumOfTranslates.torusMinimax exKernel exField = (-2 * Real.log 2 : EReal) := by
  obtain ⟨hy_open, _, hm0, hm1⟩ := exCounterexample_minimax_witness
  set y : Fin 2 → UnitAddCircle :=
    fun i ↦ if i = 0 then ((7 / 12 : ℝ) : UnitAddCircle) else ((11 / 12 : ℝ) : UnitAddCircle)
  have hy_closed := openTorus_mem_closed hy_open; rw [torusMinimax_def]
  exact le_antisymm (iInf₂_le_of_le y hy_closed (torusMaxSup_eq_of_arcs hy_closed hm0 hm1).le)
    (le_iInf₂ fun z hz ↦ exCounterexample_torusMaxSup_ge z hz)

/-- Continuum of equioscillating node systems (`ex:counterexample`, second part): for every
$\lambda \in [-2\log 2, -\log 2]$, there exists $y \in L$ that is equioscillating with common arc
maximum $\lambda$. -/
theorem exCounterexample_equioscillating_family (l : ℝ)
    (hl : l ∈ Set.Icc (-2 * Real.log 2) (-Real.log 2)) :
    ∃ y ∈ SumOfTranslates.openTorusSimplex 2,
      SumOfTranslates.IsTorusEquioscillating exKernel exField y ∧
      SumOfTranslates.torusArcMax exKernel exField y 0 = (l : EReal) ∧
      SumOfTranslates.torusArcMax exKernel exField y 1 = (l : EReal) := by
  set c : ℝ := 1 - Real.exp (l + 2 * Real.log 2)
  have hc_ge : -1 ≤ c := by
    have := (Real.exp_le_exp.mpr (show l + 2 * Real.log 2 ≤ Real.log 2 by
      linarith [hl.2])).trans_eq (Real.exp_log zero_lt_two); dsimp [c]; linarith
  have hc_le : c ≤ 0 := by
    have := Real.exp_zero ▸ Real.exp_le_exp.mpr (show 0 ≤ l + 2 * Real.log 2 by linarith [hl.1])
    dsimp [c]; linarith
  have hlog_eq : -Real.log 2 + Real.log ((1 - c) / 2) = l := by
    rw [show 1 - c = Real.exp (l + 2 * Real.log 2) by dsimp [c]; ring,
      Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]; ring
  set x : ℝ := 2 - Real.arccos c / Real.pi; set z : ℝ := Real.arccos ((1 + c) / 2) / Real.pi
  have hx_ge : 1 ≤ x := by
    have := (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi c); dsimp [x]; linarith
  have hx_le : x ≤ 3 / 2 := by
    have h := Real.antitone_arccos hc_le; rw [Real.arccos_zero] at h
    have := (le_div_iff₀ Real.pi_pos).mpr (by linarith : (1 / 2 : ℝ) * Real.pi ≤ Real.arccos c)
    dsimp [x]; linarith
  have hz_ge : 1 / 3 ≤ z := by
    have harc : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    have h := Real.antitone_arccos (by linarith : (1 + c) / 2 ≤ 1 / 2); rw [harc] at h
    exact (le_div_iff₀ Real.pi_pos).mpr (by linarith)
  have hz_le : z ≤ 1 / 2 := by
    have h := Real.antitone_arccos (by linarith : (0 : ℝ) ≤ (1 + c) / 2); rw [Real.arccos_zero] at h
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have hcos_x : Real.cos (Real.pi * x) = c := by
    dsimp [x]; rw [show Real.pi * (2 - Real.arccos c / Real.pi) = 2 * Real.pi - Real.arccos c by
      field_simp [Real.pi_ne_zero], Real.cos_two_pi_sub, Real.cos_arccos hc_ge (by linarith)]
  have hcos_z : Real.cos (Real.pi * z) = (1 + c) / 2 := by
    dsimp [z]; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (by linarith) (by linarith)]
  set y₁ : ℝ := (x - z) / 2; set y₂ : ℝ := (x + z) / 2
  have hy₁₂ : y₁ < y₂ := by dsimp [y₁, y₂]; linarith
  have hy₂_lt1 : y₂ < 1 := by
    by_contra h; have hy₂_eq : y₂ = 1 := le_antisymm (by dsimp [y₂]; linarith) (not_lt.mp h)
    have hx32 : x = 3 / 2 := by dsimp [y₂] at hy₂_eq; linarith
    have hz12 : z = 1 / 2 := by dsimp [y₂] at hy₂_eq; linarith
    have hc0 : c = 0 := by
      rw [← hcos_x, hx32, show Real.pi * (3 / 2) = 2 * Real.pi - Real.pi / 2 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_two]
    have h1c0 : (1 + c) / 2 = 0 := by
      rw [← hcos_z, hz12, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    linarith
  let y : Fin 2 → UnitAddCircle := fun i ↦ ((![y₁, y₂] : Fin 2 → ℝ) i : UnitAddCircle)
  have hvec : ![y₁, y₂] = ![(x - z) / 2, (x + z) / 2] := rfl
  have hm0 : torusArcMax exKernel exField y 0 = (l : EReal) := by
    refine torusArcMax_fin2_zero_eq exField_periodic (by dsimp [y₁]; linarith) hy₁₂ hy₂_lt1
      (t₀ := x / 2) ⟨by dsimp [y₁]; linarith, by dsimp [y₂]; linarith⟩ (fun t ht ↦ ?_) ?_
    · rw [hvec, ← hlog_eq]; refine sumTranslates_le_of_abs_cos_le exField_le_zero ((1 - c) / 2) ?_
      have h := abs_cos_sub_cos_le_one_sub_of_mem (x := x) (z := z) (t := t) (by linarith) ht.1 ht.2
      rw [hcos_z] at h ⊢; linarith
    · rw [sumTranslates_apply, exField_eq_zero_of_Ico (t := x / 2) ⟨by linarith, by linarith⟩
        (Or.inr (by linarith)), zero_add, hvec, ← hlog_eq]
      refine pureSum_eq_ereal_of_abs_cos_pos ((1 - c) / 2) (by linarith) ?_
      rw [show 2 * (x / 2) - x = 0 by ring, mul_zero, Real.cos_zero, hcos_z,
        abs_of_nonpos (by linarith)]; ring
  have hm1 : torusArcMax exKernel exField y 1 = (l : EReal) := by
    refine torusArcMax_fin2_one_eq exField_periodic (by dsimp [y₁]; linarith) hy₁₂ hy₂_lt1
      (t₀ := 1) ⟨hy₂_lt1.le, by dsimp [y₁]; linarith⟩ (fun t ht ↦ ?_) ?_
    · by_cases hbot : 1 < t ∧ t < 3 / 2
      · rw [sumTranslates_apply, exField_eq_bot_of_Ioo_one hbot.1 hbot.2, EReal.bot_add]
        exact bot_le
      · rw [hvec, ← hlog_eq]; refine sumTranslates_le_of_abs_cos_le exField_le_zero ((1 - c) / 2) ?_
        rcases le_or_gt t 1 with ht1 | ht1
        · have ht_ge : z ≤ 2 * t - x := by dsimp [y₂] at ht; linarith [ht.1]
          have hcos_le := cos_pi_mul_le z (2 * t - x) (by linarith) ht_ge (by linarith)
          have hcos_ge : c ≤ Real.cos (Real.pi * (2 * t - x)) := by
            rw [← hcos_x, show Real.cos (Real.pi * x) = Real.cos (Real.pi * (2 - x)) by
              rw [show Real.pi * (2 - x) = 2 * Real.pi - Real.pi * x by ring, Real.cos_two_pi_sub]]
            exact cos_pi_mul_le (2 * t - x) (2 - x) (by linarith) (by linarith) (by linarith)
          rw [abs_of_nonneg (sub_nonneg.mpr hcos_le), hcos_z]; linarith
        · have ht32 : 3 / 2 ≤ t := not_lt.mp (not_and.mp hbot ht1)
          set u := 2 - (2 * t - x)
          have hu_ge : z ≤ u := by dsimp [u, y₁] at ht ⊢; linarith [ht.2]
          rw [show Real.cos (Real.pi * (2 * t - x)) = Real.cos (Real.pi * u) by
            rw [show Real.pi * u = 2 * Real.pi - Real.pi * (2 * t - x) by dsimp [u]; ring,
              Real.cos_two_pi_sub]]
          have hcos_le := cos_pi_mul_le z u (by linarith) hu_ge (by dsimp [u]; linarith)
          have hcos_ge : -c ≤ Real.cos (Real.pi * u) := by
            rw [← hcos_x, show -Real.cos (Real.pi * x) = Real.cos (Real.pi * (x - 1)) by
              rw [show Real.pi * x = Real.pi * (x - 1) + Real.pi by ring, Real.cos_add_pi, neg_neg]]
            exact cos_pi_mul_le u (x - 1) (by linarith) (by dsimp [u]; linarith) (by linarith)
          rw [abs_of_nonneg (sub_nonneg.mpr hcos_le), hcos_z]; linarith
    · rw [sumTranslates_apply, exField_eq_zero_one, zero_add, hvec, ← hlog_eq]
      refine pureSum_eq_ereal_of_abs_cos_pos ((1 - c) / 2) (by linarith) ?_
      rw [show Real.cos (Real.pi * (2 * (1 : ℝ) - x)) = c by
        rw [show Real.pi * (2 * (1 : ℝ) - x) = 2 * Real.pi - Real.pi * x by ring,
          Real.cos_two_pi_sub, hcos_x], hcos_z, abs_of_nonneg (by linarith)]; ring
  exact ⟨y, mem_openTorusSimplex_iff.mpr
    ⟨![y₁, y₂], openLifted_two_of_lt hy₁₂ (by dsimp [y₁, y₂]; linarith), fun _ ↦ rfl⟩,
    fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [hm0, hm1], hm0, hm1⟩

/-! ### Section 7.2: Continuous external field function -/

/-- Continuous $1$-periodic piecewise-linear external field $\widetilde{J}_\alpha$ of Section 7.2:
$0$ on $[1/2, 1]$, $-\alpha t$ on $[0, 1/4)$, and $\alpha(t - 1/2)$ on $[1/4, 1/2)$, extended
$1$-periodically to $\mathbb{R}$. -/
def contExField (α t : ℝ) : EReal :=
  ((-(α * max 0 (1 / 4 - |Int.fract t - 1 / 4|)) : ℝ) : EReal)
theorem contExField_def (α t : ℝ) :
    contExField α t = ((-(α * max 0 (1 / 4 - |Int.fract t - 1 / 4|)) : ℝ) : EReal) := rfl

/-- Piecewise formulas for `contExField` on $[0, 1)$. -/
theorem contExField_apply_Ico (α : ℝ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    contExField α t = if t < 1 / 4 then ((-(α * t) : ℝ) : EReal)
      else if t < 1 / 2 then ((α * (t - 1 / 2) : ℝ) : EReal) else 0 := by
  rw [contExField_def, Int.fract_eq_self.mpr ht]; split_ifs with h1 h2
  · rw [abs_of_neg (by linarith)]; simp [max_eq_right ht.1]
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; congr 1; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), mul_zero, neg_zero, EReal.coe_zero]

/-- `contExField α` is $1$-periodic on $\mathbb{R}$. -/
theorem contExField_periodic (α : ℝ) : Function.Periodic (contExField α) 1 := fun t ↦ by
  simp [contExField_def, Int.fract_add_one]

/-- `contExField α` is continuous everywhere on $\mathbb{R}$. -/
theorem continuous_contExField (α : ℝ) : Continuous (contExField α) := by
  rw [continuous_iff_continuousAt]; intro t₀; let m : ℤ := ⌊t₀⌋
  let g : ℝ → EReal := fun t ↦ ((-(α * max 0 (1 / 4 - |(t - m) - 1 / 4|)) : ℝ) : EReal)
  refine ((EReal.continuous_coe_iff.mpr (by fun_prop) : Continuous g).continuousAt
    (x := t₀)).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith [Int.self_sub_floor t₀, Int.fract_nonneg t₀],
    by linarith [Int.self_sub_floor t₀, Int.fract_lt_one t₀]⟩ :
      t₀ ∈ Ioo ((m : ℝ) - 1 / 2) ((m : ℝ) + 1))] with t ht
  dsimp [g]; rw [show contExField α t = contExField α (t - m) by
    simpa [sub_eq_add_neg, zsmul_eq_mul, mul_one] using
      ((contExField_periodic α).int_mul (-m) t).symm, contExField_def]
  by_cases ht0 : t - m < 0
  · have hfr : Int.fract (t - m) = t - m + 1 := by
      rw [← Int.fract_add_one (t - m), Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith⟩]
    rw [show max 0 (1 / 4 - |Int.fract (t - m) - 1 / 4|) = 0 by
        rw [hfr, abs_of_nonneg (by linarith [ht.1])]; exact max_eq_left (by linarith [ht.1]),
      show max 0 (1 / 4 - |(t - m) - 1 / 4|) = 0 by
        rw [abs_of_neg (by linarith)]; exact max_eq_left (by linarith)]; push_cast; rfl
  · rw [Int.fract_eq_self.mpr ⟨not_lt.mp ht0, by linarith [ht.2]⟩]; push_cast; rfl

/-- `exField` is pointwise dominated by `contExField α` for all $\alpha, t \in \mathbb{R}$. -/
theorem exField_le_contExField (α t : ℝ) : exField t ≤ contExField α t := by
  rw [exField_def]; split_ifs with h
  · rw [show contExField α t = contExField α (Int.fract t) by
      simp only [contExField_def, Int.fract_fract],
      contExField_apply_Ico α ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩]
    rcases h with h0 | h12 <;> split_ifs; all_goals first | linarith | (rw [h0]; simp) | rfl
  · exact bot_le

private lemma contExField_le_zero {α : ℝ} (hα : 0 ≤ α) (t : ℝ) : contExField α t ≤ 0 := by
  rw [contExField_def, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  nlinarith [le_max_left (0 : ℝ) (1 / 4 - |Int.fract t - 1 / 4|)]

/-- `contExField α` is a $1$-periodic external $2$-field function for every $\alpha$. -/
theorem isPeriodicFieldFun_contExField (α : ℝ) :
    SumOfTranslates.IsPeriodicFieldFun 2 (contExField α) := by
  rw [isPeriodicFieldFun_def]; refine ⟨contExField_periodic α, ⟨|α| / 4, fun t ↦ ?_⟩,
    ⟨{0, 1 / 2, 3 / 4}, fun t ht ↦ ?_, by norm_num⟩⟩
  · rw [contExField_def, EReal.coe_le_coe_iff]
    have h1 := le_max_left (0 : ℝ) (1 / 4 - |Int.fract t - 1 / 4|)
    have h2 : max 0 (1 / 4 - |Int.fract t - 1 / 4|) ≤ 1 / 4 :=
      max_le (by norm_num) (by linarith [abs_nonneg (Int.fract t - 1 / 4)])
    have habs : -(α * max 0 (1 / 4 - |Int.fract t - 1 / 4|)) ≤
        |α| * max 0 (1 / 4 - |Int.fract t - 1 / 4|) :=
      (neg_le_abs _).trans (by rw [abs_mul, abs_of_nonneg h1])
    nlinarith [abs_nonneg α]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by rw [contExField_def]; exact EReal.coe_ne_bot _⟩

private lemma contExField_eq_zero_of_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (ht12 : 1 / 2 ≤ t)
    (α : ℝ) : contExField α t = 0 := by
  rw [contExField_apply_Ico α ht]; split_ifs <;> first | rfl | linarith
private lemma contExField_eq_zero_one (α : ℝ) : contExField α 1 = 0 := by
  rw [show (1 : ℝ) = 0 + 1 by norm_num, contExField_periodic α 0,
    contExField_apply_Ico α (by norm_num)]; norm_num

/-- For $\alpha > 4\pi$, $(1/4, 3/4)$ remains an equioscillating witness for `contExField α` with
both arc maxima equal to $-\log 2$, yielding $-\log 2 \le \widetilde{m}^*(\overline{L})$. -/
theorem contExField_maximin_witness {α : ℝ} (hα : 4 * Real.pi < α) :
    let y : Fin 2 → UnitAddCircle :=
      fun i ↦ if i = 0 then ((1 / 4 : ℝ) : UnitAddCircle) else ((3 / 4 : ℝ) : UnitAddCircle)
    y ∈ SumOfTranslates.openTorusSimplex 2 ∧
      SumOfTranslates.IsTorusEquioscillating exKernel (contExField α) y ∧
      SumOfTranslates.torusArcMax exKernel (contExField α) y 0 = (-Real.log 2 : EReal) ∧
      SumOfTranslates.torusArcMax exKernel (contExField α) y 1 = (-Real.log 2 : EReal) ∧
      (-Real.log 2 : EReal) ≤ SumOfTranslates.torusMaximin exKernel (contExField α) := by
  intro y; obtain ⟨hy_open, hequi, hm0, hm1⟩ := maximin_witness_of_field (contExField_periodic α)
    (contExField_le_zero (by linarith [Real.pi_pos]))
    (contExField_eq_zero_of_Ico (by norm_num) le_rfl α) (contExField_eq_zero_one α)
  refine ⟨hy_open, hequi, hm0, hm1, ?_⟩
  rw [torusMaximin_def]; exact le_iSup₂_of_le y (openTorus_mem_closed hy_open)
    (torusMaxInf_eq_of_arcs hm0 hm1).ge

private lemma contExField_minimax_Ioo_le {α : ℝ} (hα : 4 * Real.pi < α) {t : ℝ}
    (ht1 : 1 < t) (ht2 : t < 3 / 2) :
    sumTranslates exKernel (contExField α) ![7 / 12, 11 / 12] t ≤ (-2 * Real.log 2 : EReal) := by
  set s : ℝ := t - 1; set s' : ℝ := min s (1 / 2 - s)
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hs_half : s < 1 / 2 := by dsimp [s]; linarith
  have hs'_nn : 0 ≤ s' := le_min hs0.le (by linarith)
  have hcos_t : Real.cos (Real.pi * (1 / 3)) - Real.cos (Real.pi * (2 * t - 3 / 2)) =
      (1 + 2 * Real.sin (2 * Real.pi * s)) / 2 := by
    rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three,
      show Real.pi * (2 * t - 3 / 2) = 2 * Real.pi * s + Real.pi / 2 by dsimp [s]; ring,
      Real.cos_add_pi_div_two]; ring
  have hsin_nonneg := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity : 0 ≤ 2 * Real.pi * s) (by nlinarith [Real.pi_pos])
  have hpos_num : 0 < 1 + 2 * Real.sin (2 * Real.pi * s) := by linarith
  have hpure : pureSumTranslates exKernel ![7 / 12, 11 / 12] t =
      ((-2 * Real.log 2 + Real.log (1 + 2 * Real.sin (2 * Real.pi * s)) : ℝ) : EReal) := by
    rw [show (![7 / 12, 11 / 12] : Fin 2 → ℝ) = ![(3 / 2 - 1 / 3) / 2, (3 / 2 + 1 / 3) / 2] by
        ext i; fin_cases i <;> norm_num, sumTranslates_exField_eq_log_cos, hcos_t]
    have hpos_q : 0 < (1 + 2 * Real.sin (2 * Real.pi * s)) / 2 := by positivity
    rw [ite_eq_right hpos_q.ne', abs_of_pos hpos_q,
      Real.log_div hpos_num.ne' two_ne_zero, EReal.coe_eq_coe_iff]; ring
  have hJ : contExField α t = ((-(α * s') : ℝ) : EReal) := by
    rw [show t = s + 1 by dsimp [s]; ring, contExField_periodic α s,
      contExField_apply_Ico α ⟨hs0.le, by linarith⟩]
    split_ifs with hs14
    · rw [show s' = s from min_eq_left (by linarith)]
    · rw [show s' = 1 / 2 - s from min_eq_right (by linarith), EReal.coe_eq_coe_iff]; ring
  have hsin_sym : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') := by
    rcases le_total s (1 / 4) with h | h
    · rw [show s' = s from min_eq_left (by linarith)]
    · rw [show s' = 1 / 2 - s from min_eq_right (by linarith),
        show 2 * Real.pi * (1 / 2 - s) = Real.pi - 2 * Real.pi * s by ring, Real.sin_pi_sub]
  rw [sumTranslates_apply, hJ, hpure, ← EReal.coe_add, ← neg_two_mul_log_two_coe,
    EReal.coe_le_coe_iff, hsin_sym]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * Real.sin (2 * Real.pi * s') by
    rw [← hsin_sym]; exact hpos_num), Real.sin_le (by positivity : 0 ≤ 2 * Real.pi * s'),
    mul_le_mul_of_nonneg_right hα.le hs'_nn]

/-- For $\alpha > 4\pi$, $(7/12, 11/12)$ remains an equioscillating minimax witness for
`contExField α` with both arc maxima and global maximum equal to $-2\log 2$. -/
theorem contExField_minimax_witness {α : ℝ} (hα : 4 * Real.pi < α) :
    let y : Fin 2 → UnitAddCircle :=
      fun i ↦ if i = 0 then ((7 / 12 : ℝ) : UnitAddCircle) else ((11 / 12 : ℝ) : UnitAddCircle)
    y ∈ SumOfTranslates.openTorusSimplex 2 ∧
      SumOfTranslates.IsTorusEquioscillating exKernel (contExField α) y ∧
      SumOfTranslates.torusArcMax exKernel (contExField α) y 0 = (-2 * Real.log 2 : EReal) ∧
      SumOfTranslates.torusArcMax exKernel (contExField α) y 1 = (-2 * Real.log 2 : EReal) ∧
      SumOfTranslates.torusMaxSup exKernel (contExField α) y = (-2 * Real.log 2 : EReal) := by
  intro y; obtain ⟨hy_open, hequi, hm0, hm1⟩ := minimax_witness_of_field (contExField_periodic α)
    (contExField_le_zero (by linarith [Real.pi_pos]))
    (contExField_eq_zero_of_Ico (by norm_num) (by norm_num) α) (contExField_eq_zero_one α)
    (fun t ht1 ht2 ↦ contExField_minimax_Ioo_le hα ht1 ht2)
  exact ⟨hy_open, hequi, hm0, hm1, torusMaxSup_eq_of_arcs (openTorus_mem_closed hy_open) hm0 hm1⟩

/-- Exact minimax value $\widetilde{M}^*(\overline{L}) = -2\log 2$ for the continuous field
function `contExField α` ($\alpha > 4\pi$). -/
theorem contExField_torusMinimax {α : ℝ} (hα : 4 * Real.pi < α) :
    SumOfTranslates.torusMinimax exKernel (contExField α) = (-2 * Real.log 2 : EReal) := by
  obtain ⟨hy_open, _, _, _, hsup⟩ := contExField_minimax_witness hα
  set y : Fin 2 → UnitAddCircle :=
    fun i ↦ if i = 0 then ((7 / 12 : ℝ) : UnitAddCircle) else ((11 / 12 : ℝ) : UnitAddCircle)
  refine le_antisymm ?_ ?_
  · rw [torusMinimax_def]; exact iInf₂_le_of_le y (openTorus_mem_closed hy_open) hsup.le
  · rw [← exCounterexample_torusMinimax, torusMinimax_def, torusMinimax_def]
    refine iInf₂_mono fun z _ ↦ ?_; rw [torusMaxSup_def, torusMaxSup_def]
    refine iSup_mono fun t ↦ ?_
    rw [torusSumTranslates_apply, torusSumTranslates_apply, torusFun_def, torusFun_def]
    exact add_le_add (exField_le_contExField α _) le_rfl

/-- Strict reversal $\widetilde{M}^*(\overline{L}) < \widetilde{m}^*(\overline{L})$ for the
continuous external field `contExField α` ($\alpha > 4\pi$). -/
theorem contExField_minimax_lt_maximin {α : ℝ} (hα : 4 * Real.pi < α) :
    SumOfTranslates.torusMinimax exKernel (contExField α) <
      SumOfTranslates.torusMaximin exKernel (contExField α) := by
  rw [contExField_torusMinimax hα]; obtain ⟨_, _, _, _, hm⟩ := contExField_maximin_witness hα
  refine lt_of_lt_of_le ?_ hm
  rw [← neg_two_mul_log_two_coe, show (-Real.log 2 : EReal) = ((-Real.log 2 : ℝ) : EReal) by
    push_cast; rfl, EReal.coe_lt_coe_iff]
  linarith [Real.log_pos one_lt_two]

end Papers.arxiv_2309_06083
