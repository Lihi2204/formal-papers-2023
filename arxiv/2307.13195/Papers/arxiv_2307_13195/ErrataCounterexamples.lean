module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13195.ForwardCharContinuity
public import Papers.arxiv_2307_13195.TargetStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Source Discrepancies in `arXiv:2307.13195v1`

This module formalizes compiling, `sorry`-free counterexamples on canonical carriers for all
verified discrepancies in `JOURNAL-paper-ensemble-backstepping.tex`
(`arXiv:2307.13195v1`), backing the entries documented in `README.md#formalization-notes`
under standard Lean axioms.

## Main declarations

* `erratum_lemma2_strict_pos_fails`, `erratum_lemma3_strict_pos_fails`: counterexamples showing
  that strict positivity $T > 0$ fails in Lemmas 2 and 3 at the
  boundary $w_0 = z_0$.
* `erratum_ineqxhat_Mlam_fails`: counterexample to the $M_\lambda$ bound in eq. (140)
  (`\eqref{ineqxhat}`), arising from substituting $\lambda$ instead of $\mu$.
* `erratum_B_L2_op_diagonal_unbounded`: counterexample showing that continuity and uniform
  operator-norm bound $\|\boldsymbol{B}(x,\xi)\|_{\mathcal{L}(E)} \le 1$ do not control the
  pointwise-in-$y$ diagonal evaluation at line 1020 of Theorem 3.
* `erratum_wellposedness_not_C1`: counterexample showing that $C^0$ data in Theorem 3 produces a
  non-differentiable characteristic integral solution and
  admits no $C^1$ solution to the Goursat PDE system (eqs. (84)–(87), lines 713–723).
* `erratum_mkeq1_W_arg`, `erratum_kappa_eq_line449`: counterexamples to the $W(x, y)$ argument
  typo in eq. (29) (`\eqref{mkeq1}`, line 370) and the $\tilde{k}(x, \xi)$ kernel argument typo
  in the cascade Volterra equation eq. (38) (lines 448–450).
* `erratum_appendix_pq_bound`, `erratum_equivalent_norm_left_fails`,
  `erratum_equivalent_norm_right_fails`: counterexamples to the $p\|q\|_E^2 - 1$ boundary term
  bound (eqs. (168), (173), (175), lines 1272, 1301, 1306) and the swapped
  $m_\mu \leftrightarrow M_\mu$ constants in the Lyapunov equivalence inequalities (eqs.
  (179)–(180), lines 1334, 1339).

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 3 (eq. (29) `\eqref{mkeq1}`, line 370; eq. (38), lines 448–450).
  - Section 6 (`\label{well-posedness}` line 729; Lemmas `\label{5.1}`–`\label{5.2}` lines
    737–758; eq. (140) `\eqref{ineqxhat}` line 991; line 1020).
  - Appendix A.1 (eqs. (168), (173), (175), (179)–(180), lines 1272, 1301, 1306, 1334, 1339).
-/

public section

open Set MeasureTheory intervalIntegral
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2307_13195

/-! ### 1. Exact Closed-Form Characteristic Helpers for Constant Speeds -/

private lemma posExt_const {a : ℝ} (ha : 0 < a) (u : ℝ) : posExt (fun _ ↦ a) u = a := by
  simp [posExt_apply, ha]

private lemma antiderivPos_const {a : ℝ} (ha : 0 < a) (u : ℝ) :
    antiderivPos (fun _ ↦ a) u = u / a := by
  rw [antiderivPos_apply]
  simp_rw [posExt_const ha]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_eq_mul_inv]

private lemma invAntiderivPos_const {a : ℝ} (ha : 0 < a) (r : ℝ) :
    invAntiderivPos (fun _ ↦ a) r = a * r := by
  have h := invAntiderivPos_antiderivPos continuousOn_const (fun _ _ ↦ ha) (a * r)
  rw [antiderivPos_const ha, mul_div_cancel_left₀ r ha.ne'] at h
  exact h

private lemma fwdZ_one (x t : ℝ) : fwdZ (fun _ ↦ (1 : ℝ)) x t = x - t := by
  rw [fwdZ_apply, antiderivPos_const one_pos, div_one, invAntiderivPos_const one_pos, one_mul]

private lemma fwdW_const_fst {c : ℝ → ℝ} {y : ℝ} (hc : 0 < c y) (ξ t : ℝ) :
    fwdW (fun _ y' ↦ c y') y ξ t = ξ + c y * t := by
  rw [fwdW_apply, antiderivPos_const hc, invAntiderivPos_const hc, mul_add]
  rw [mul_div_cancel₀ ξ hc.ne']

private lemma charGap_const_one {c : ℝ → ℝ} {y : ℝ} (hc : 0 < c y) (x ξ t : ℝ) :
    charGap (fun _ y' ↦ c y') (fun _ ↦ (1 : ℝ)) y x ξ t = (1 + c y) * t + (ξ - x) := by
  rw [charGap_apply, fwdW_const_fst hc, fwdZ_one]
  ring

private lemma charTimef_const_one {c : ℝ → ℝ} {y : ℝ} (hc : 0 < c y) (x ξ : ℝ) :
    charTimef (fun _ y' ↦ c y') (fun _ ↦ (1 : ℝ)) y x ξ = (x - ξ) / (1 + c y) := by
  have hcont : ContinuousOn (fun u ↦ c y) unitIcc := continuousOn_const
  have hpos : ∀ u ∈ unitIcc, 0 < c y := fun _ _ ↦ hc
  have hbij := bijective_charGap (lam := fun _ y' ↦ c y') (mu := fun _ ↦ (1 : ℝ))
    hcont hpos continuousOn_const (fun _ _ ↦ one_pos) x ξ
  apply hbij.injective
  rw [charTimef_apply, Function.rightInverse_invFun hbij.surjective 0]
  rw [charGap_const_one hc]
  have hden : (1 + c y) ≠ 0 := by linarith
  field_simp [hden]
  ring

private lemma charCurveXHat_const_one {c : ℝ → ℝ} {y : ℝ} (hc : 0 < c y) (x ξ s : ℝ) :
    charCurveXHat (fun _ y' ↦ c y') (fun _ ↦ (1 : ℝ)) y x ξ s =
      x - ((x - ξ) / (1 + c y) - s) := by
  rw [charCurveXHat_apply, charTimef_const_one hc, fwdZ_one]

private lemma charCurveXiHat_const_one {c : ℝ → ℝ} {y : ℝ} (hc : 0 < c y) (x ξ s : ℝ) :
    charCurveXiHat (fun _ y' ↦ c y') (fun _ ↦ (1 : ℝ)) y x ξ s =
      ξ + c y * ((x - ξ) / (1 + c y) - s) := by
  rw [charCurveXiHat_apply, charTimef_const_one hc, fwdW_const_fst hc]

private lemma charTimeF_one (x ξ : ℝ) : charTimeF (fun _ ↦ (1 : ℝ)) x ξ = ξ := by
  rw [charTimeF_apply, antiderivPos_const one_pos, div_one]

private lemma charStartChi0_one (x ξ : ℝ) : charStartChi0 (fun _ ↦ (1 : ℝ)) x ξ = x - ξ := by
  rw [charStartChi0_apply, charCurveChi_apply, charTimeF_one, antiderivPos_const one_pos,
    div_one, add_zero, invAntiderivPos_const one_pos, one_mul]

/-! ### 2. Lemmas 2 & 3 Strict Positivity Counterexamples (Section 6.1) -/

/-- Counterexample to strict positivity $T > 0$ in Lemma 2 (`\label{5.1}`,
`JOURNAL-paper-ensemble-backstepping.tex`, lines 737–747) when $w_0 = z_0 = 0$. -/
theorem erratum_lemma2_strict_pos_fails :
    ∃ (w0 z0 : ℝ) (h w z : ℝ → ℝ),
      0 ≤ w0 ∧ w0 ≤ z0 ∧ z0 ≤ 1 ∧
      ContDiff ℝ 1 h ∧ ContDiffOn ℝ 1 h unitIcc ∧ (∀ x ∈ unitIcc, h x < 0) ∧
      w 0 = w0 ∧ z 0 = z0 ∧
      (∀ s : ℝ, HasDerivAt w (h (w s)) s) ∧
      (∀ s : ℝ, HasDerivAt z (h (z s)) s) ∧
      (∀ T > 0, w T ≠ 0) ∧
      (∀ T > 0, ∀ w' : ℝ → ℝ, w' 0 = w0 →
        (∀ s ∈ Set.Icc 0 T, HasDerivAt w' (h (w' s)) s) → w' T ≠ 0) := by
  refine ⟨0, 0, (fun _ ↦ -1), (fun s ↦ -s), (fun s ↦ -s),
    le_rfl, le_rfl, zero_le_one, contDiff_const, contDiffOn_const, fun _ _ ↦ by norm_num,
    by simp, by simp, fun s ↦ (hasDerivAt_id s).neg, fun s ↦ (hasDerivAt_id s).neg,
    fun T hT ↦ by linarith, ?_⟩
  intro T hT w' hw'0 hw'd
  have hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun τ ↦ w' τ + τ) 0 s := fun s hs ↦ by
    have h1 := (hw'd s hs).add (hasDerivAt_id s)
    change HasDerivAt (fun τ ↦ w' τ + τ) (-1 + 1) s at h1
    simpa [neg_add_cancel] using h1
  have hle := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
    (fun s hs ↦ (hd s hs).hasDerivWithinAt) (fun s _ ↦ by simp)
    (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T) (⟨hT.le, le_rfl⟩ : T ∈ Set.Icc 0 T)
  have hEq : w' T + T = w' 0 + 0 :=
    sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by simpa using hle) (norm_nonneg _)))
  linarith

/-- Counterexample to strict positivity $T > 0$ in Lemma 3 (`\label{5.2}`,
`JOURNAL-paper-ensemble-backstepping.tex`, lines 748–758) when $w_0 = z_0 \in [0, 1]$. -/
theorem erratum_lemma3_strict_pos_fails :
    ∃ (w0 z0 : ℝ) (h g w z : ℝ → ℝ),
      0 ≤ w0 ∧ w0 ≤ z0 ∧ z0 ≤ 1 ∧
      ContDiff ℝ 1 h ∧ ContDiffOn ℝ 1 h unitIcc ∧ (∀ x ∈ unitIcc, h x < 0) ∧
      ContDiff ℝ 1 g ∧ ContDiffOn ℝ 1 g unitIcc ∧ (∀ x ∈ unitIcc, 0 < g x) ∧
      w 0 = w0 ∧ z 0 = z0 ∧
      (∀ s : ℝ, HasDerivAt w (g (w s)) s) ∧
      (∀ s : ℝ, HasDerivAt z (h (z s)) s) ∧
      (∀ T > 0, w T ≠ z T) ∧
      (∀ T > 0, ∀ w' z' : ℝ → ℝ, w' 0 = w0 → z' 0 = z0 →
        (∀ s ∈ Set.Icc 0 T, HasDerivAt w' (g (w' s)) s ∧ HasDerivAt z' (h (z' s)) s) →
        w' T ≠ z' T) := by
  refine ⟨1 / 2, 1 / 2, (fun _ ↦ -1), (fun _ ↦ 1), (fun s ↦ 1 / 2 + s),
    (fun s ↦ 1 / 2 - s), by norm_num, le_rfl, by norm_num,
    contDiff_const, contDiffOn_const, fun _ _ ↦ by norm_num,
    contDiff_const, contDiffOn_const, fun _ _ ↦ by norm_num,
    by ring, by ring,
    fun s ↦ by simpa using (hasDerivAt_id s).const_add (1 / 2 : ℝ),
    fun s ↦ by simpa using (hasDerivAt_id s).const_sub (1 / 2 : ℝ),
    fun T hT ↦ by linarith, ?_⟩
  intro T hT w' z' hw'0 hz'0 hderiv
  have hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun τ ↦ w' τ - z' τ - 2 * τ) 0 s := fun s hs ↦ by
    have hd1 := ((hderiv s hs).1.sub (hderiv s hs).2).sub ((hasDerivAt_id s).const_mul (2 : ℝ))
    convert hd1 using 1
    · ext τ; simp
    · norm_num
  have hle := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
    (fun s hs ↦ (hd s hs).hasDerivWithinAt) (fun s _ ↦ by simp)
    (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T) (⟨hT.le, le_rfl⟩ : T ∈ Set.Icc 0 T)
  have hEq : w' T - z' T - 2 * T = w' 0 - z' 0 - 2 * 0 :=
    sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by simpa using hle) (norm_nonneg _)))
  linarith

/-! ### 3. Counterexample to Eq. (140) `\eqref{ineqxhat}` (`M_\lambda` Factor) -/

/-- Counterexample to the $M_\lambda$ power integral bound in eq. (140) (`\eqref{ineqxhat}`,
`JOURNAL-paper-ensemble-backstepping.tex`, lines 991, 995–1000, 1024). -/
theorem erratum_ineqxhat_Mlam_fails :
    ∃ (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (M_lam y x ξ : ℝ) (m : ℕ),
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
      ContDiffOn ℝ 1 mu unitIcc ∧
      (∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) ∧
      (∀ u ∈ unitIcc, 0 < mu u) ∧
      0 < M_lam ∧
      (∀ p ∈ unitIcc ×ˢ unitIcc, (lam p.1 p.2)⁻¹ ≤ M_lam) ∧
      y ∈ unitIcc ∧ (x, ξ) ∈ triDomain ∧
      M_lam * (x ^ (m + 1) / (m + 1)) <
        ∫ s in (0 : ℝ)..charTimef lam mu y x ξ, charCurveXHat lam mu y x ξ s ^ m := by
  refine ⟨fun _ _ ↦ 2, fun _ ↦ 1, 1 / 2, 0, 1, 0, 1,
    contDiffOn_const, contDiffOn_const, fun _ _ ↦ by norm_num, fun _ _ ↦ one_pos,
    by norm_num, fun _ _ ↦ by norm_num, zero_mem_unitIcc,
    ⟨le_rfl, zero_le_one, le_rfl⟩, ?_⟩
  have hsf : charTimef (fun _ _ ↦ (2 : ℝ)) (fun _ ↦ 1) 0 1 0 = 1 / 3 := by
    rw [charTimef_const_one (c := fun _ ↦ 2) (by norm_num)]
    norm_num
  have hcurve : ∀ s : ℝ,
      charCurveXHat (fun _ _ ↦ (2 : ℝ)) (fun _ ↦ 1) 0 1 0 s ^ 1 = 2 / 3 + s := fun s ↦ by
    rw [pow_one, charCurveXHat_const_one (c := fun _ ↦ 2) (by norm_num)]
    ring
  rw [hsf]
  simp_rw [hcurve]
  have hint : (∫ s in (0 : ℝ)..(1 / 3 : ℝ), (2 / 3 + s)) = 5 / 18 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (1 / 3),
        HasDerivAt (fun τ ↦ (2 / 3 + τ) ^ 2 / 2) (2 / 3 + s) s := fun s _ ↦ by
      have h1 := ((hasDerivAt_id s).const_add (2 / 3 : ℝ)).pow 2
      have h2 := h1.div_const (2 : ℝ)
      convert h2 using 1
      · ext τ; simp
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable _ _)]
    norm_num
  rw [hint]
  norm_num

/-! ### 4. Counterexample to Pointwise-in-$y$ `L(E)` Norm Bound in Theorem 3 -/

private noncomputable def diagCutoff (x : ℝ) : ℝ := max 0 (min 1 (8 * (7 / 8 - x)))

private noncomputable def diagSpike (x ξ y : ℝ) : ℝ :=
  24 * diagCutoff x * max 0 (1 - 9216 * |ξ - (1 + y) * (1 - x)|)

private lemma diagCutoff_nonneg (x : ℝ) : 0 ≤ diagCutoff x := le_max_left _ _

private lemma diagCutoff_le_one (x : ℝ) : diagCutoff x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma diagCutoff_eq_zero_of_ge {x : ℝ} (hx : 7 / 8 ≤ x) : diagCutoff x = 0 := by
  rw [diagCutoff, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

private lemma diagCutoff_eq_one_of_le {x : ℝ} (hx : x ≤ 3 / 4) : diagCutoff x = 1 := by
  have hge : 1 ≤ 8 * (7 / 8 - x) := by linarith
  rw [diagCutoff, min_eq_left hge, max_eq_right zero_le_one]

private lemma diagSpike_nonneg (x ξ y : ℝ) : 0 ≤ diagSpike x ξ y := by
  unfold diagSpike
  exact mul_nonneg (mul_nonneg (by norm_num) (diagCutoff_nonneg x)) (le_max_left _ _)

private lemma diagSpike_le_24 (x ξ y : ℝ) : diagSpike x ξ y ≤ 24 := by
  unfold diagSpike
  have hcut : 0 ≤ diagCutoff x ∧ diagCutoff x ≤ 1 := ⟨diagCutoff_nonneg x, diagCutoff_le_one x⟩
  have htent : 0 ≤ max 0 (1 - 9216 * |ξ - (1 + y) * (1 - x)|) ∧
      max 0 (1 - 9216 * |ξ - (1 + y) * (1 - x)|) ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (ξ - (1 + y) * (1 - x))])⟩
  nlinarith

private lemma continuous_diagSpike :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ diagSpike q.1.1 q.1.2 q.2) := by
  unfold diagSpike diagCutoff
  fun_prop

private lemma integral_diagSpike_sq_le_one {x ξ : ℝ} (_hp : (x, ξ) ∈ triDomain) :
    (∫ y in (0 : ℝ)..1, diagSpike x ξ y ^ 2) ≤ 1 := by
  by_cases hx : 7 / 8 ≤ x
  · have hzero : ∀ y : ℝ, diagSpike x ξ y ^ 2 = 0 := fun y ↦ by
      simp [diagSpike, diagCutoff_eq_zero_of_ge hx]
    simp [hzero]
  · push Not at hx
    have h1mx : 1 / 8 < 1 - x := by linarith
    set y0 : ℝ := ξ / (1 - x) - 1
    set a : ℝ := y0 - 8 / 9216
    set b : ℝ := y0 + 8 / 9216
    have hab : a ≤ b := by dsimp [a, b]; linarith
    let g : ℝ → ℝ := (Set.Icc a b).indicator (fun _ ↦ 576)
    have hle_g : ∀ y : ℝ, diagSpike x ξ y ^ 2 ≤ g y := fun y ↦ by
      by_cases hy : y ∈ Set.Icc a b
      · dsimp [g]
        rw [Set.indicator_of_mem hy]
        have h24 : diagSpike x ξ y ≤ 24 := diagSpike_le_24 x ξ y
        have h0 : 0 ≤ diagSpike x ξ y := diagSpike_nonneg x ξ y
        nlinarith
      · dsimp [g]
        rw [Set.indicator_of_notMem hy]
        have hdist : 8 / 9216 < |y - y0| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
          dsimp [a, b] at hy
          rcases hy with hlt | hlt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hlin : ξ - (1 + y) * (1 - x) = (y0 - y) * (1 - x) := by
          have hne : 1 - x ≠ 0 := by linarith
          dsimp [y0]
          field_simp [hne]
          ring
        have habs : |ξ - (1 + y) * (1 - x)| = |y - y0| * (1 - x) := by
          rw [hlin, abs_mul, abs_sub_comm y0 y]
          rw [abs_of_pos (by linarith : 0 < 1 - x)]
        have hge1 : 1 ≤ 9216 * |ξ - (1 + y) * (1 - x)| := by
          rw [habs]
          nlinarith
        have htent : max 0 (1 - 9216 * |ξ - (1 + y) * (1 - x)|) = 0 :=
          max_eq_left (by linarith)
        simp [diagSpike, htent]
    have hcont_f : Continuous (fun y ↦ diagSpike x ξ y ^ 2) :=
      (continuous_diagSpike.comp
        ((continuous_const (y := (x, ξ))).prodMk continuous_id)).pow 2
    have hint_f : IntegrableOn (fun y ↦ diagSpike x ξ y ^ 2) (Set.Ioc 0 1) volume :=
      hcont_f.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_g : Integrable g volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    rw [intervalIntegral.integral_of_le zero_le_one]
    have h1 : (∫ y in Set.Ioc 0 1, diagSpike x ξ y ^ 2) ≤ ∫ y in Set.Ioc 0 1, g y :=
      setIntegral_mono_on hint_f hint_g.integrableOn measurableSet_Ioc fun y _ ↦ hle_g y
    have h2 : (∫ y in Set.Ioc 0 1, g y) ≤ ∫ y, g y :=
      setIntegral_le_integral hint_g (Filter.Eventually.of_forall fun y ↦ by
        dsimp [g]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
    have h3 : (∫ y, g y) = 1 := by
      dsimp [g]
      rw [integral_indicator_const (576 : ℝ) measurableSet_Icc, smul_eq_mul]
      rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      dsimp [a, b]
      norm_num
    linarith

private noncomputable def rankOneEnsemble (u v : EnsembleL2) : EnsembleL2 →L[ℝ] EnsembleL2 :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟪u, a⟫_ℝ • v
      map_add' := fun a b ↦ by rw [inner_add_right, add_smul]
      map_smul' := fun r a ↦ by simp [inner_smul_right, smul_smul] }
    (‖u‖ * ‖v‖)
    fun a ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_smul, Real.norm_eq_abs, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u a) (norm_nonneg v)

private lemma rankOneEnsemble_apply (u v a : EnsembleL2) :
    rankOneEnsemble u v a = ⟪u, a⟫_ℝ • v := rfl

private lemma norm_rankOneEnsemble_le (u v : EnsembleL2) :
    ‖rankOneEnsemble u v‖ ≤ ‖u‖ * ‖v‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg u) (norm_nonneg v)) _

/-- Counterexample showing that continuity and uniform bound $\|\boldsymbol{B}\| \le 1$ on
$\mathcal{T}$ in Theorem 3 do not imply the pointwise-in-$y$ diagonal
estimate used at line 1020 of `JOURNAL-paper-ensemble-backstepping.tex`. -/
theorem erratum_B_L2_op_diagonal_unbounded :
    ∃ (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ) (M_mu : ℝ)
      (B_op : ℝ → ℝ → EnsembleL2 →L[ℝ] EnsembleL2)
      (B_rep : ℝ → ℝ → EnsembleL2 → ℝ → ℝ)
      (u0 : EnsembleL2) (x0 ξ0 : ℝ),
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
      ContDiffOn ℝ 1 mu unitIcc ∧
      (∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) ∧
      (∀ u ∈ unitIcc, 0 < mu u) ∧
      0 < M_mu ∧
      (∀ u ∈ unitIcc, (mu u)⁻¹ ≤ M_mu) ∧
      (x0, ξ0) ∈ triDomain ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ B_op p.1 p.2) triDomain ∧
      (∀ p ∈ triDomain, ‖B_op p.1 p.2‖ ≤ 1) ∧
      (∀ (p : ℝ × ℝ) (a : EnsembleL2), ContinuousOn (B_rep p.1 p.2 a) unitIcc) ∧
      (∀ p ∈ triDomain, ∀ (a : EnsembleL2) (h : ContinuousOn (B_rep p.1 p.2 a) unitIcc),
        embedContinuousUnitIcc (B_rep p.1 p.2 a) h = B_op p.1 p.2 a) ∧
      ‖u0‖ = 1 ∧
      ∃ hg : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..charTimef lam mu y x0 ξ0,
          B_rep (charCurveXHat lam mu y x0 ξ0 s)
            (charCurveXiHat lam mu y x0 ξ0 s) u0 y) unitIcc,
        M_mu * ‖u0‖ * x0 <
          ‖embedContinuousUnitIcc (fun y ↦ ∫ s in (0 : ℝ)..charTimef lam mu y x0 ξ0,
            B_rep (charCurveXHat lam mu y x0 ξ0 s)
              (charCurveXiHat lam mu y x0 ξ0 s) u0 y) hg‖ := by
  let u0 : EnsembleL2 := embedContinuousUnitIcc (fun _ ↦ 1) continuousOn_const
  have hu0_norm : ‖u0‖ = 1 := by
    have hsq : ‖u0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_embedContinuousUnitIcc]
      simp
    nlinarith [norm_nonneg u0]
  have hphi_cont : ∀ x ξ : ℝ, ContinuousOn (fun y ↦ diagSpike x ξ y) unitIcc := fun x ξ ↦
    (continuous_diagSpike.comp
      ((continuous_const (y := (x, ξ))).prodMk continuous_id)).continuousOn
  let B_op : ℝ → ℝ → EnsembleL2 →L[ℝ] EnsembleL2 := fun x ξ ↦
    rankOneEnsemble u0 (embedContinuousUnitIcc (fun y ↦ diagSpike x ξ y) (hphi_cont x ξ))
  let B_rep : ℝ → ℝ → EnsembleL2 → ℝ → ℝ := fun x ξ a y ↦ ⟪u0, a⟫_ℝ * diagSpike x ξ y
  let lam : ℝ → ℝ → ℝ := fun _ y ↦ 1 + y
  let mu : ℝ → ℝ := fun _ ↦ 1
  refine ⟨lam, mu, 1, B_op, B_rep, u0, 1, 0, ?_, contDiffOn_const, ?_, fun _ _ ↦ one_pos,
    one_pos, fun _ _ ↦ by norm_num, ⟨le_rfl, zero_le_one, le_rfl⟩, ?_, ?_, ?_, ?_,
    hu0_norm, ?_⟩
  · exact (contDiff_const.add contDiff_snd).contDiffOn
  · intro p hp
    have hy0 : 0 ≤ p.2 := hp.2.1
    dsimp [lam]
    linarith
  · rw [Metric.continuousOn_iff]
    intro p₀ hp₀ ε hε
    have hunif := (isCompact_triDomain.prod isCompact_unitIcc).uniformContinuousOn_of_continuous
      continuous_diagSpike.continuousOn
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have hhop : ‖B_op p.1 p.2 - B_op p₀.1 p₀.2‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun a ↦ ?_
      have hsub : (B_op p.1 p.2 - B_op p₀.1 p₀.2) a =
          ⟪u0, a⟫_ℝ • embedContinuousUnitIcc (fun y ↦ diagSpike p.1 p.2 y - diagSpike p₀.1 p₀.2 y)
            ((hphi_cont p.1 p.2).sub (hphi_cont p₀.1 p₀.2)) := by
        rw [sub_apply]
        dsimp [B_op]
        rw [rankOneEnsemble_apply, rankOneEnsemble_apply, ← smul_sub]
        congr 1
        ext1
        filter_upwards [Lp.coeFn_sub
            (embedContinuousUnitIcc (fun y ↦ diagSpike p.1 p.2 y) (hphi_cont p.1 p.2))
            (embedContinuousUnitIcc (fun y ↦ diagSpike p₀.1 p₀.2 y) (hphi_cont p₀.1 p₀.2)),
          coeFn_embedContinuousUnitIcc (fun y ↦ diagSpike p.1 p.2 y) (hphi_cont p.1 p.2),
          coeFn_embedContinuousUnitIcc (fun y ↦ diagSpike p₀.1 p₀.2 y) (hphi_cont p₀.1 p₀.2),
          coeFn_embedContinuousUnitIcc (fun y ↦ diagSpike p.1 p.2 y - diagSpike p₀.1 p₀.2 y)
            ((hphi_cont p.1 p.2).sub (hphi_cont p₀.1 p₀.2))] with y hsub1 h1 h2 h3
        rw [hsub1, Pi.sub_apply, h1, h2, h3]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hinner : |⟪u0, a⟫_ℝ| ≤ ‖a‖ := by
        simpa [hu0_norm] using abs_real_inner_le_norm u0 a
      have hemb : ‖embedContinuousUnitIcc (fun y ↦ diagSpike p.1 p.2 y - diagSpike p₀.1 p₀.2 y)
          ((hphi_cont p.1 p.2).sub (hphi_cont p₀.1 p₀.2))‖ ≤ ε / 2 := by
        refine norm_embedContinuousUnitIcc_le _ _ (half_pos hε).le fun y hy ↦ ?_
        have hpd : dist (p, y) (p₀, y) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hdist
        exact (Real.dist_eq _ _ ▸ hδ_unif (p, y) ⟨hp, hy⟩ (p₀, y) ⟨hp₀, hy⟩ hpd).le
      calc |⟪u0, a⟫_ℝ| *
          ‖embedContinuousUnitIcc (fun y ↦ diagSpike p.1 p.2 y - diagSpike p₀.1 p₀.2 y)
            ((hphi_cont p.1 p.2).sub (hphi_cont p₀.1 p₀.2))‖
          ≤ ‖a‖ * (ε / 2) := mul_le_mul hinner hemb (norm_nonneg _) (norm_nonneg _)
        _ = ε / 2 * ‖a‖ := mul_comm _ _
    linarith [half_lt_self hε]
  · intro p hp
    refine (norm_rankOneEnsemble_le _ _).trans ?_
    rw [hu0_norm, one_mul]
    have hsq : ‖embedContinuousUnitIcc (fun y ↦ diagSpike p.1 p.2 y) (hphi_cont p.1 p.2)‖ ^ 2 ≤
        1 := by
      rw [← real_inner_self_eq_norm_sq, inner_embedContinuousUnitIcc]
      have hsq_eq : (fun y ↦ diagSpike p.1 p.2 y * diagSpike p.1 p.2 y) =
          fun y ↦ diagSpike p.1 p.2 y ^ 2 := by ext y; ring
      rw [hsq_eq]
      exact integral_diagSpike_sq_le_one hp
    nlinarith [norm_nonneg (embedContinuousUnitIcc (fun y ↦ diagSpike p.1 p.2 y)
      (hphi_cont p.1 p.2))]
  · intro p a
    exact continuousOn_const.mul (hphi_cont p.1 p.2)
  · intro p _ a h
    dsimp [B_op, B_rep]
    rw [rankOneEnsemble_apply]
    ext1
    filter_upwards [coeFn_embedContinuousUnitIcc (B_rep p.1 p.2 a) h,
      Lp.coeFn_smul ⟪u0, a⟫_ℝ
        (embedContinuousUnitIcc (fun y ↦ diagSpike p.1 p.2 y) (hphi_cont p.1 p.2)),
      coeFn_embedContinuousUnitIcc (fun y ↦ diagSpike p.1 p.2 y) (hphi_cont p.1 p.2)]
      with y h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  · have hsf_eq : ∀ y ∈ unitIcc, charTimef lam mu y 1 0 = 1 / (2 + y) := fun y hy ↦ by
      have hc : (0 : ℝ) < 1 + y := by linarith [hy.1]
      rw [charTimef_const_one hc]
      ring
    have hx_eq : ∀ y ∈ unitIcc, ∀ s : ℝ,
        charCurveXHat lam mu y 1 0 s = (1 + y) / (2 + y) + s := fun y hy s ↦ by
      have hc : (0 : ℝ) < 1 + y := by linarith [hy.1]
      rw [charCurveXHat_const_one hc]
      have hden : (2 + y) ≠ 0 := by linarith [hy.1]
      field_simp [hden]
      ring
    have hxi_eq : ∀ y ∈ unitIcc, ∀ s : ℝ,
        charCurveXiHat lam mu y 1 0 s = (1 + y) * (1 / (2 + y) - s) := fun y hy s ↦ by
      have hc : (0 : ℝ) < 1 + y := by linarith [hy.1]
      rw [charCurveXiHat_const_one hc]
      have hden : (2 + y) ≠ 0 := by linarith [hy.1]
      field_simp [hden]
      ring
    have hu0_inner : ⟪u0, u0⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu0_norm, one_pow]
    have hg_eq : ∀ y ∈ unitIcc,
        (∫ s in (0 : ℝ)..charTimef lam mu y 1 0,
          B_rep (charCurveXHat lam mu y 1 0 s) (charCurveXiHat lam mu y 1 0 s) u0 y) =
          ∫ s in (0 : ℝ)..(1 / (2 + y)),
            diagSpike ((1 + y) / (2 + y) + s) ((1 + y) * (1 / (2 + y) - s)) y := by
      intro y hy
      rw [hsf_eq y hy]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [B_rep]
      rw [hu0_inner, one_mul, hx_eq y hy, hxi_eq y hy]
    have hg_cont : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..charTimef lam mu y 1 0,
        B_rep (charCurveXHat lam mu y 1 0 s) (charCurveXiHat lam mu y 1 0 s) u0 y) unitIcc := by
      let proj : ℝ → ℝ := fun y ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)
      have hproj_cont : Continuous proj := continuous_subtype_val.comp continuous_projIcc
      have h2proj_ne : ∀ y : ℝ, 2 + proj y ≠ 0 := fun y ↦ by
        have hp0 : 0 ≤ proj y := (Set.projIcc (0 : ℝ) 1 zero_le_one y).2.1
        linarith
      let G : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..(1 / (2 + proj y)),
        diagSpike ((1 + proj y) / (2 + proj y) + s) ((1 + proj y) * (1 / (2 + proj y) - s))
          (proj y)
      have hG_cont : Continuous G := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ ?_
        · have harg : Continuous (fun q : ℝ × ℝ ↦
              (((1 + proj q.1) / (2 + proj q.1) + q.2,
                (1 + proj q.1) * (1 / (2 + proj q.1) - q.2)), proj q.1)) := by
            fun_prop (disch := exact fun q ↦ h2proj_ne q.1)
          exact continuous_diagSpike.comp harg
        · exact continuous_const.div (continuous_const.add hproj_cont) h2proj_ne
      refine hG_cont.continuousOn.congr fun y hy ↦ ?_
      rw [hg_eq y hy]
      have hpy : proj y = y := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hy)
      simp [G, hpy]
    refine ⟨hg_cont, ?_⟩
    have hlow : ∀ y ∈ unitIcc,
        (2 : ℝ) ≤ ∫ s in (0 : ℝ)..charTimef lam mu y 1 0,
          B_rep (charCurveXHat lam mu y 1 0 s) (charCurveXiHat lam mu y 1 0 s) u0 y := by
      intro y hy
      rw [hg_eq y hy]
      have h12_le : (1 / 12 : ℝ) ≤ 1 / (2 + y) := by
        rw [one_div_le_one_div (by norm_num) (by linarith [hy.1])]
        linarith [hy.2]
      let f_y : ℝ → ℝ := fun s ↦
        diagSpike ((1 + y) / (2 + y) + s) ((1 + y) * (1 / (2 + y) - s)) y
      have hf_y_cont : Continuous f_y := by
        dsimp [f_y]
        have harg : Continuous (fun s : ℝ ↦
            (((1 + y) / (2 + y) + s, (1 + y) * (1 / (2 + y) - s)), y)) := by
          fun_prop
        exact continuous_diagSpike.comp harg
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hf_y_cont.intervalIntegrable (μ := volume) 0 (1 / 12))
        (hf_y_cont.intervalIntegrable (μ := volume) (1 / 12) (1 / (2 + y)))
      have htail : 0 ≤ ∫ s in (1 / 12 : ℝ)..(1 / (2 + y)), f_y s :=
        intervalIntegral.integral_nonneg h12_le fun s _ ↦ diagSpike_nonneg _ _ _
      have hhead : (∫ s in (0 : ℝ)..(1 / 12 : ℝ), f_y s) = 2 := by
        have hconst24 : (∫ s in (0 : ℝ)..(1 / 12 : ℝ), f_y s) =
            ∫ _ in (0 : ℝ)..(1 / 12 : ℝ), (24 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le (by norm_num)] at hs
          have hx_le : (1 + y) / (2 + y) + s ≤ 3 / 4 := by
            have hfrac : (1 + y) / (2 + y) ≤ 2 / 3 := by
              rw [div_le_div_iff₀ (by linarith [hy.1]) (by norm_num)]
              linarith [hy.2]
            linarith [hs.2]
          have hzero_xi : (1 + y) * (1 / (2 + y) - s) -
              (1 + y) * (1 - ((1 + y) / (2 + y) + s)) = 0 := by
            have hden : 2 + y ≠ 0 := by linarith [hy.1]
            field_simp [hden]
            ring
          dsimp [f_y, diagSpike]
          rw [diagCutoff_eq_one_of_le hx_le, hzero_xi, abs_zero, mul_zero, sub_zero,
            max_eq_right zero_le_one]
          norm_num
        rw [hconst24, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      change 2 ≤ ∫ s in (0 : ℝ)..(1 / (2 + y)), f_y s
      linarith
    have hnorm_sq : (4 : ℝ) ≤ ‖embedContinuousUnitIcc
        (fun y ↦ ∫ s in (0 : ℝ)..charTimef lam mu y 1 0,
          B_rep (charCurveXHat lam mu y 1 0 s)
            (charCurveXiHat lam mu y 1 0 s) u0 y) hg_cont‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_embedContinuousUnitIcc]
      have hcont_g2 : ContinuousOn (fun y ↦ (∫ s in (0 : ℝ)..charTimef lam mu y 1 0,
          B_rep (charCurveXHat lam mu y 1 0 s) (charCurveXiHat lam mu y 1 0 s) u0 y) *
          (∫ s in (0 : ℝ)..charTimef lam mu y 1 0,
            B_rep (charCurveXHat lam mu y 1 0 s) (charCurveXiHat lam mu y 1 0 s) u0 y)) unitIcc :=
        hg_cont.mul hg_cont
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_const (c := (4 : ℝ)) (μ := volume))
        (hcont_g2.intervalIntegrable_of_Icc zero_le_one) fun y hy ↦ by
          have hy2 := hlow y hy
          nlinarith
      simpa using hmono
    rw [hu0_norm, mul_one, mul_one]
    nlinarith [norm_nonneg (embedContinuousUnitIcc (fun y ↦ ∫ s in (0 : ℝ)..charTimef lam mu y 1 0,
      B_rep (charCurveXHat lam mu y 1 0 s) (charCurveXiHat lam mu y 1 0 s) u0 y) hg_cont)]

/-! ### 5. Counterexample to $C^1$ Solution Claim in Theorem 3 -/

/-- Counterexample to the Theorem 3 claim (`\label{well-posedness}`, line 729 vs lines 713–717)
that $C^0$ data produces a classical $C^1$ solution to the Goursat PDE system: the unique
characteristic integral solution $(F, G)$ for $f(x, y) = |x - 1/2|$ is $F(x, \xi, y) =
|(x + \xi)/2 - 1/2|$ and fails to be differentiable at $(3/4, 1/4) \in \mathcal{T}$, while
no $C^1$ PDE solution on any open neighborhood of $\mathcal{T}$ exists for these $C^0$ data. -/
theorem erratum_wellposedness_not_C1 :
    ∃ (lam : ℝ → ℝ → ℝ) (mu : ℝ → ℝ)
      (a e : ℝ → ℝ → EnsembleL2) (d : ℝ → ℝ → ℝ) (f g : ℝ → EnsembleL2)
      (B : ℝ → ℝ → EnsembleL2 →L[ℝ] EnsembleL2)
      (a_scal : ℝ → ℝ → ℝ → ℝ) (f_scal : ℝ → ℝ → ℝ)
      (F_scal : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → EnsembleL2) (G : ℝ → ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
      ContDiffOn ℝ 1 mu unitIcc ∧
      (∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) ∧
      (∀ u ∈ unitIcc, 0 < mu u) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ a p.1 p.2) triDomain ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ e p.1 p.2) triDomain ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ d p.1 p.2) triDomain ∧
      ContinuousOn f unitIcc ∧ ContinuousOn g unitIcc ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ B p.1 p.2) triDomain ∧
      ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F_scal q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) triDomain ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) triDomain ∧
      (∀ x ∈ unitIcc, ∀ h : ContinuousOn (f_scal x) unitIcc,
        embedContinuousUnitIcc (f_scal x) h = f x) ∧
      (∀ p ∈ triDomain, ∀ h : ContinuousOn (F_scal p.1 p.2) unitIcc,
        embedContinuousUnitIcc (F_scal p.1 p.2) h = F p.1 p.2) ∧
      (∀ x ∈ unitIcc, F x x = f x) ∧
      (∀ p ∈ triDomain, ∀ y ∈ unitIcc,
        F_scal p.1 p.2 y = f_scal (charStartXHat0 lam mu y p.1 p.2) y +
          ∫ s in (0 : ℝ)..charTimef lam mu y p.1 p.2,
            (a_scal (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y *
              G (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s))) ∧
      (∀ p ∈ triDomain,
        G p.1 p.2 = ⟪g (charStartChi0 mu p.1 p.2), F (charStartChi0 mu p.1 p.2) 0⟫_ℝ +
          ∫ s in (0 : ℝ)..charTimeF mu p.1 p.2,
            (d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
              G (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) +
              ⟪e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s),
                F (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s)⟫_ℝ)) ∧
      ((3 / 4 : ℝ), (1 / 4 : ℝ)) ∈ triDomain ∧
      ¬ DifferentiableAt ℝ (fun s ↦ F_scal s (1 / 4) 0) (3 / 4) ∧
      ¬ DifferentiableAt ℝ (fun s ↦ F s (1 / 4)) (3 / 4) ∧
      (∀ (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
        (U : Set (ℝ × ℝ)) (F' : ℝ → ℝ → EnsembleL2) (G' : ℝ → ℝ → ℝ),
        IsOpen U → triDomain ⊆ U →
        ContDiffOn ℝ 1 (Function.uncurry F') U →
        (∀ p ∈ triDomain, ∃ Fx Fxi,
          HasDerivAt (fun s ↦ F' s p.2) Fx p.1 ∧
          HasDerivAt (fun s ↦ F' p.1 s) Fxi p.2 ∧
          mu p.1 • Fx - ensembleMultOp lam hlam_cont p.2 Fxi =
            G' p.1 p.2 • a p.1 p.2 + B p.1 p.2 (F' p.1 p.2)) →
        (∀ x ∈ unitIcc, F' x x = f x) → False) := by
  let u0 : EnsembleL2 := embedContinuousUnitIcc (fun _ ↦ 1) continuousOn_const
  have hu0_norm : ‖u0‖ = 1 := by
    have hsq : ‖u0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_embedContinuousUnitIcc]
      simp
    nlinarith [norm_nonneg u0]
  have hu0_inner : ⟪u0, u0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu0_norm, one_pow]
  let f_scal : ℝ → ℝ → ℝ := fun x _ ↦ |x - 1 / 2|
  let f : ℝ → EnsembleL2 := fun x ↦ |x - 1 / 2| • u0
  let F_scal : ℝ → ℝ → ℝ → ℝ := fun x ξ _ ↦ |(x + ξ) / 2 - 1 / 2|
  let F : ℝ → ℝ → EnsembleL2 := fun x ξ ↦ |(x + ξ) / 2 - 1 / 2| • u0
  have hemb_smul : ∀ c : ℝ, ∀ h : ContinuousOn (fun _ : ℝ ↦ c) unitIcc,
      embedContinuousUnitIcc (fun _ ↦ c) h = c • u0 := fun c h ↦ by
    ext1
    filter_upwards [coeFn_embedContinuousUnitIcc (fun _ ↦ c) h,
      Lp.coeFn_smul c u0, coeFn_embedContinuousUnitIcc (fun _ : ℝ ↦ 1) continuousOn_const]
      with y h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, mul_one]
  refine ⟨fun _ _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, f, fun _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ _ ↦ 0, f_scal, F_scal, F, fun _ _ ↦ 0,
    continuousOn_const, contDiffOn_const, contDiffOn_const,
    fun _ _ ↦ one_pos, fun _ _ ↦ one_pos,
    continuousOn_const, continuousOn_const, continuousOn_const,
    ?_, continuousOn_const, continuousOn_const, ?_, ?_, continuousOn_const,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by dsimp [F_scal]; fun_prop)
  · exact Continuous.continuousOn (by dsimp [F]; fun_prop)
  · intro x _ h
    exact hemb_smul |x - 1 / 2| h
  · intro p _ h
    exact hemb_smul |(p.1 + p.2) / 2 - 1 / 2| h
  · intro x _
    dsimp [F, f]
    congr 1
    ring_nf
  · intro p _ y _
    have hx0 : charStartXHat0 (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) y p.1 p.2 = (p.1 + p.2) / 2 := by
      rw [charStartXHat0_apply, charTimef_const_one (c := fun _ ↦ 1) one_pos, fwdZ_one]
      ring
    simp [F_scal, f_scal, hx0]
  · intro p _
    simp
  · norm_num [mem_triDomain_iff]
  · intro hdiff
    have hdiff' : DifferentiableAt ℝ (fun s ↦ F_scal s (1 / 4) 0) ((2 : ℝ) * 0 + 3 / 4) := by
      norm_num; exact hdiff
    have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ (2 : ℝ) * t + 3 / 4) 0 :=
      (differentiableAt_id.const_mul 2).add (differentiableAt_const _)
    have hcomp : DifferentiableAt ℝ
        ((fun s ↦ F_scal s (1 / 4) 0) ∘ fun t : ℝ ↦ (2 : ℝ) * t + 3 / 4) 0 :=
      hdiff'.comp (0 : ℝ) hlin
    have heq : ((fun s ↦ F_scal s (1 / 4) 0) ∘ fun t : ℝ ↦ (2 : ℝ) * t + 3 / 4) = abs := by
      ext t
      dsimp [F_scal]
      ring_nf
    rw [heq] at hcomp
    exact not_differentiableAt_abs_zero hcomp
  · intro hdiff
    have hinner : DifferentiableAt ℝ (fun s ↦ ⟪u0, F s (1 / 4)⟫_ℝ) (3 / 4) :=
      ((innerSL ℝ u0).differentiableAt).comp (3 / 4) hdiff
    have heq : (fun s : ℝ ↦ ⟪u0, F s (1 / 4)⟫_ℝ) = fun s ↦ F_scal s (1 / 4) 0 := by
      ext s
      dsimp [F, F_scal]
      rw [inner_smul_right, hu0_inner, mul_one]
    rw [heq] at hinner
    have hinner' : DifferentiableAt ℝ (fun s ↦ F_scal s (1 / 4) 0) ((2 : ℝ) * 0 + 3 / 4) := by
      norm_num; exact hinner
    have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ (2 : ℝ) * t + 3 / 4) 0 :=
      (differentiableAt_id.const_mul 2).add (differentiableAt_const _)
    have hcomp : DifferentiableAt ℝ
        ((fun s ↦ F_scal s (1 / 4) 0) ∘ fun t : ℝ ↦ (2 : ℝ) * t + 3 / 4) 0 :=
      hinner'.comp (0 : ℝ) hlin
    have heq2 : ((fun s ↦ F_scal s (1 / 4) 0) ∘ fun t : ℝ ↦ (2 : ℝ) * t + 3 / 4) = abs := by
      ext t
      dsimp [F_scal]
      ring_nf
    rw [heq2] at hcomp
    exact not_differentiableAt_abs_zero hcomp
  · intro hlam_cont U F' G' hU hU_sub hC1 hpde hbc
    have hmult_id : ∀ ξ ∈ unitIcc, ∀ a : EnsembleL2,
        ensembleMultOp (fun _ _ ↦ (1 : ℝ)) hlam_cont ξ a = a := by
      intro ξ hξ a
      ext1
      filter_upwards [coeFn_ensembleMultOp (fun _ _ ↦ (1 : ℝ)) hlam_cont hξ a]
        with y hy
      rw [hy, one_mul]
    have hF'_eq : ∀ x ∈ Set.Icc (1 / 4 : ℝ) 1, F' x (1 / 4) = f ((x + 1 / 4) / 2) := by
      intro x hx
      set c : ℝ := (x + 1 / 4) / 2
      set T : ℝ := (x - 1 / 4) / 2
      have hT : 0 ≤ T := by dsimp [T]; linarith [hx.1]
      let γ : ℝ → EnsembleL2 := fun t ↦ F' (c + t) (c - t)
      have hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ 0 t := by
        intro t ht
        have hmem : (c + t, c - t) ∈ triDomain := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp [c, T] at *; linarith [ht.2, hx.1]
          · linarith [ht.1]
          · dsimp [c, T] at *; linarith [ht.2, hx.2]
        have hUmem : (c + t, c - t) ∈ U := hU_sub hmem
        have hFderiv :=
          ((hC1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hUmem)).hasFDerivAt
        have hline1 : HasDerivAt (fun s ↦ (s, c - t)) ((1 : ℝ), (0 : ℝ)) (c + t) :=
          (hasDerivAt_id (c + t)).prodMk (hasDerivAt_const (c + t) (c - t))
        have hline2 : HasDerivAt (fun s ↦ (c + t, s)) ((0 : ℝ), (1 : ℝ)) (c - t) :=
          (hasDerivAt_const (c - t) (c + t)).prodMk (hasDerivAt_id (c - t))
        have hline_diag : HasDerivAt (fun τ ↦ (c + τ, c - τ)) ((1 : ℝ), (-1 : ℝ)) t :=
          ((hasDerivAt_id t).const_add c).prodMk ((hasDerivAt_id t).const_sub c)
        have hfx := hFderiv.comp_hasDerivAt (c + t) hline1
        have hfxi := hFderiv.comp_hasDerivAt (c - t) hline2
        have hdiag := hFderiv.comp_hasDerivAt t hline_diag
        obtain ⟨Fx, Fxi, hFx, hFxi, hpde_t⟩ := hpde (c + t, c - t) hmem
        have hFx_eq : Fx = fderiv ℝ (Function.uncurry F') (c + t, c - t) (1, 0) :=
          hFx.unique (by simpa [Function.comp_def, Function.uncurry] using hfx)
        have hFxi_eq : Fxi = fderiv ℝ (Function.uncurry F') (c + t, c - t) (0, 1) :=
          hFxi.unique (by simpa [Function.comp_def, Function.uncurry] using hfxi)
        have hξ_mem : c - t ∈ unitIcc := ⟨hmem.1, hmem.2.1.trans hmem.2.2⟩
        rw [hmult_id _ hξ_mem Fxi] at hpde_t
        simp only [one_smul, zero_apply, add_zero, smul_zero] at hpde_t
        have hsub0 : fderiv ℝ (Function.uncurry F') (c + t, c - t) (1, -1) = 0 := by
          have hlin : ((1 : ℝ), (-1 : ℝ)) = (1, 0) - (0, 1) := by ext <;> norm_num
          rw [hlin, map_sub, ← hFx_eq, ← hFxi_eq, hpde_t]
        rw [← hFderiv.fderiv] at hdiag
        simpa [γ, Function.comp_def, Function.uncurry, hsub0] using hdiag
      have hle := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
        (fun t ht ↦ (hd t ht).hasDerivWithinAt) (fun t _ ↦ by simp)
        (⟨hT, le_rfl⟩ : T ∈ Set.Icc 0 T) (⟨le_rfl, hT⟩ : 0 ∈ Set.Icc 0 T)
      have hEq : γ 0 = γ T :=
        sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by simpa using hle) (norm_nonneg _)))
      have hcT1 : c + T = x := by dsimp [c, T]; ring
      have hcT2 : c - T = 1 / 4 := by dsimp [c, T]; ring
      have hc01 : c + 0 = c := by ring
      have hc02 : c - 0 = c := by ring
      dsimp [γ] at hEq
      rw [hcT1, hcT2, hc01, hc02] at hEq
      have hc_mem : c ∈ unitIcc := ⟨by dsimp [c]; linarith [hx.1], by dsimp [c]; linarith [hx.2]⟩
      rw [← hEq, hbc c hc_mem]
    have hmem34 : ((3 / 4 : ℝ), (1 / 4 : ℝ)) ∈ U := hU_sub (by norm_num [mem_triDomain_iff])
    have hdiff_F' : DifferentiableAt ℝ (fun s ↦ F' s (1 / 4)) (3 / 4) := by
      have hFd := (hC1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hmem34)
      have hline : DifferentiableAt ℝ (fun s : ℝ ↦ (s, (1 / 4 : ℝ))) (3 / 4) :=
        (differentiableAt_id).prodMk (differentiableAt_const (1 / 4 : ℝ))
      exact hFd.comp (3 / 4) hline
    have hnhds : Set.Icc (1 / 4 : ℝ) 1 ∈ nhds (3 / 4 : ℝ) :=
      Icc_mem_nhds (by norm_num) (by norm_num)
    have hdiff_f : DifferentiableAt ℝ (fun s ↦ f ((s + 1 / 4) / 2)) (3 / 4) :=
      hdiff_F'.congr_of_eventuallyEq (Filter.Eventually.mono hnhds fun s hs ↦ (hF'_eq s hs).symm)
    have hinner : DifferentiableAt ℝ (fun s ↦ ⟪u0, f ((s + 1 / 4) / 2)⟫_ℝ) (3 / 4) :=
      ((innerSL ℝ u0).differentiableAt).comp (3 / 4) hdiff_f
    have hinner' : DifferentiableAt ℝ (fun s ↦ ⟪u0, f ((s + 1 / 4) / 2)⟫_ℝ)
        ((2 : ℝ) * 0 + 3 / 4) := by
      norm_num; exact hinner
    have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ (2 : ℝ) * t + 3 / 4) 0 :=
      (differentiableAt_id.const_mul 2).add (differentiableAt_const _)
    have hcomp : DifferentiableAt ℝ
        ((fun s ↦ ⟪u0, f ((s + 1 / 4) / 2)⟫_ℝ) ∘ fun t : ℝ ↦ (2 : ℝ) * t + 3 / 4) 0 :=
      hinner'.comp (0 : ℝ) hlin
    have heq2 : ((fun s ↦ ⟪u0, f ((s + 1 / 4) / 2)⟫_ℝ) ∘ fun t : ℝ ↦ (2 : ℝ) * t + 3 / 4) =
        abs := by
      ext t
      dsimp [f]
      rw [inner_smul_right, hu0_inner, mul_one]
      ring_nf
    rw [heq2] at hcomp
    exact not_differentiableAt_abs_zero hcomp

/-! ### 6. Counterexamples for Eq. (29) (`\eqref{mkeq1}`) and Eq. (38) $\kappa$ Equation -/

/-- Counterexample to the $W(x, y)$ argument typo in eq. (29) (`\eqref{mkeq1}`, line 370 of
`JOURNAL-paper-ensemble-backstepping.tex`), where the true kernel PDE uses $W(\xi, y)$. -/
theorem erratum_mkeq1_W_arg :
    ∃ (lam lam_x W Xi : ℝ → ℝ → ℝ) (θ3 : ℝ → ℝ → ℝ → ℝ)
      (mu mu_deriv q : ℝ → ℝ) (k : ℝ → ℝ → ℝ → ℝ) (kTilde : ℝ → ℝ → ℝ),
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
      ContDiffOn ℝ 1 mu unitIcc ∧
      (∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) ∧
      (∀ u ∈ unitIcc, 0 < mu u) ∧
      (∀ p ∈ unitIcc ×ˢ unitIcc, HasDerivAt (fun s ↦ lam s p.2) (lam_x p.1 p.2) p.1) ∧
      (∀ u ∈ unitIcc, HasDerivAt mu (mu_deriv u) u) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ Xi p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ3 p.1 p.2.1 p.2.2)
        (unitIcc ×ˢ unitIcc ×ˢ unitIcc) ∧
      ContinuousOn q unitIcc ∧
      IsScalarKernelPDESolution lam lam_x W Xi θ3 mu mu_deriv q k kTilde ∧
      ∃ (x ξ kTx kTxi : ℝ),
        (x, ξ) ∈ triDomain ∧
        HasDerivAt (fun s ↦ kTilde s ξ) kTx x ∧
        HasDerivAt (fun s ↦ kTilde x s) kTxi ξ ∧
        mu x * kTx + mu ξ * kTxi ≠
          -mu_deriv ξ * kTilde x ξ + ∫ y in (0 : ℝ)..1, W x y * k x ξ y := by
  refine ⟨fun _ _ ↦ 1, fun _ _ ↦ 0, fun x _ ↦ x, fun _ _ ↦ -2, fun x _ _ ↦ x ^ 2,
    fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ ξ ↦ ξ ^ 2 / 2,
    contDiffOn_const, contDiffOn_const, fun _ _ ↦ one_pos, fun _ _ ↦ one_pos,
    fun _ _ ↦ hasDerivAt_const _ _, fun _ _ ↦ hasDerivAt_const _ _,
    continuous_fst.continuousOn, continuousOn_const,
    (continuous_fst.pow 2).continuousOn, continuousOn_const, ?_, ?_⟩
  · rw [isScalarKernelPDESolution_iff]
    refine ⟨fun p _ ↦ ?_, fun p _ _ _ ↦ ?_, fun _ _ _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · refine ⟨0, p.2, hasDerivAt_const p.1 _, ?_, ?_⟩
      · have hd := ((hasDerivAt_pow 2 p.2).div_const 2)
        convert hd using 1
        ring
      · simp
    · refine ⟨0, 0, hasDerivAt_const p.1 _, hasDerivAt_const p.2 _, ?_⟩
      simp
      ring
    · norm_num
    · simp
  · refine ⟨1, 0, 0, 0, ⟨le_rfl, zero_le_one, le_rfl⟩, hasDerivAt_const (1 : ℝ) _, ?_, ?_⟩
    · have hd := ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2)
      convert hd using 1
      norm_num
    · simp

/-- Counterexample to the kernel argument typo $\tilde{k}(x, \xi)$ in the Section 3 eq. (38)
(lines 448–450) Volterra cascade equation of `JOURNAL-paper-ensemble-backstepping.tex` (where the
true kernel equation integrates $\tilde{k}(s, \xi)\kappa(x, s, y)$). -/
theorem erratum_kappa_eq_line449 :
    ∃ (W : ℝ → ℝ → ℝ) (kTilde : ℝ → ℝ → ℝ) (kappa : ℝ → ℝ → ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (unitIcc ×ˢ unitIcc) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) triDomain ∧
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ kappa p.1.1 p.1.2 p.2) (triDomain ×ˢ unitIcc) ∧
      (∀ p ∈ triDomain, ∀ y ∈ unitIcc,
        kappa p.1 p.2 y = W p.1 y * kTilde p.1 p.2 +
          ∫ s in p.2..p.1, kTilde s p.2 * kappa p.1 s y) ∧
      ∃ (x ξ y : ℝ),
        (x, ξ) ∈ triDomain ∧ y ∈ unitIcc ∧
        kappa x ξ y <
          W x y * kTilde x ξ + ∫ s in ξ..x, kTilde x ξ * kappa x s y := by
  let W : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let kTilde : ℝ → ℝ → ℝ := fun x _ ↦ x
  let kappa : ℝ → ℝ → ℝ → ℝ := fun x ξ _ ↦ x * Real.exp ((x ^ 2 - ξ ^ 2) / 2)
  refine ⟨W, kTilde, kappa, continuousOn_const, continuous_fst.continuousOn, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        p.1.1 * Real.exp ((p.1.1 ^ 2 - p.1.2 ^ 2) / 2)) := by fun_prop
    exact hcont.continuousOn
  · intro p _ y _
    have hftc : (∫ s in p.2..p.1, s * (p.1 * Real.exp ((p.1 ^ 2 - s ^ 2) / 2))) =
        (-p.1 * Real.exp ((p.1 ^ 2 - p.1 ^ 2) / 2)) -
          (-p.1 * Real.exp ((p.1 ^ 2 - p.2 ^ 2) / 2)) := by
      have hd : ∀ s ∈ Set.uIcc p.2 p.1,
          HasDerivAt (fun τ ↦ -p.1 * Real.exp ((p.1 ^ 2 - τ ^ 2) / 2))
            (s * (p.1 * Real.exp ((p.1 ^ 2 - s ^ 2) / 2))) s := fun s _ ↦ by
        have harg : HasDerivAt (fun τ : ℝ ↦ (p.1 ^ 2 - τ ^ 2) / 2) (-s) s := by
          have hpow := ((hasDerivAt_pow 2 s).const_sub (p.1 ^ 2)).div_const (2 : ℝ)
          convert hpow using 1
          ring
        have hexp := (harg.exp).const_mul (-p.1)
        convert hexp using 1
        ring
      have hcont_int : Continuous (fun s : ℝ ↦ s * (p.1 * Real.exp ((p.1 ^ 2 - s ^ 2) / 2))) := by
        fun_prop
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_int.intervalIntegrable _ _)
    dsimp [W, kTilde, kappa]
    rw [one_mul, hftc, sub_self, zero_div, Real.exp_zero]
    ring
  · refine ⟨1, 0, 0, ⟨le_rfl, zero_le_one, le_rfl⟩, zero_mem_unitIcc, ?_⟩
    dsimp [W, kTilde, kappa]
    have h1 : (1 : ℝ) ≤ ∫ s in (0 : ℝ)..1, (1 * (1 * Real.exp ((1 ^ 2 - s ^ 2) / 2))) := by
      have hcont_int : Continuous (fun s : ℝ ↦ 1 * (1 * Real.exp ((1 ^ 2 - s ^ 2) / 2))) := by
        fun_prop
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_const (μ := volume)) (hcont_int.intervalIntegrable _ _)
        fun s hs ↦ by
          rw [one_mul, one_mul, Real.one_le_exp_iff]
          nlinarith [hs.1, hs.2]
      simpa using hmono
    have hexp_lt : Real.exp ((1 ^ 2 - 0 ^ 2) / 2) < 2 := by
      have hsq : Real.exp ((1 ^ 2 - 0 ^ 2) / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hlt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos ((1 ^ 2 - 0 ^ 2) / 2)]
    linarith

/-! ### 7. Counterexamples for Appendix A.1 Lyapunov Typos -/

/-- Counterexample to the $p\|q\|_E$ vs $p\|q\|_E^2$ boundary bound in Appendix A.1
(eqs. (168), (173), (175), lines 1272, 1301, 1306 of `JOURNAL-paper-ensemble-backstepping.tex`). -/
theorem erratum_appendix_pq_bound :
    ∃ (q : EnsembleL2) (p delta : ℝ),
      0 < delta ∧ 0 < p ∧ p < 1 ∧ p < Real.exp delta / ‖q‖ ∧
      p * Real.exp (-delta) * ‖q‖ - 1 < 0 ∧
      0 < p * ‖q‖ ^ 2 - 1 := by
  let q : EnsembleL2 := embedContinuousUnitIcc (fun _ ↦ 4) continuousOn_const
  have hq_norm : ‖q‖ = 4 := by
    have hsq : ‖q‖ ^ 2 = 16 := by
      rw [← real_inner_self_eq_norm_sq, inner_embedContinuousUnitIcc]
      norm_num
    nlinarith [norm_nonneg q]
  have hexp2 : 4 < Real.exp 2 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  refine ⟨q, 1 / 2, 2, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hq_norm, lt_div_iff₀ (by norm_num)]
    linarith
  · rw [hq_norm, Real.exp_neg]
    have hinv : (Real.exp 2)⁻¹ < 1 / 4 := by
      rw [inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    linarith
  · rw [hq_norm]
    norm_num

private lemma integral_sq_x_mul_one_sub :
    ∀ a b : ℝ,
      (∫ x in a..b, (x * (1 - x)) ^ 2) =
        (b ^ 3 / 3 - b ^ 4 / 2 + b ^ 5 / 5) - (a ^ 3 / 3 - a ^ 4 / 2 + a ^ 5 / 5) := by
  intro a b
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun τ : ℝ ↦ τ ^ 3 / 3 - τ ^ 4 / 2 + τ ^ 5 / 5) ((x * (1 - x)) ^ 2) x := by
    intro x _
    have h1 := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
    have h2 := (hasDerivAt_pow 4 x).div_const (2 : ℝ)
    have h3 := (hasDerivAt_pow 5 x).div_const (5 : ℝ)
    convert (h1.sub h2).add h3 using 1
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ (x * (1 - x)) ^ 2).intervalIntegrable _ _)

/-- Counterexample to the lower quadratic equivalence constant in Appendix A.1 eq. (179)
(`\eqref{equivalent_norm_left}`, line 1334 of `JOURNAL-paper-ensemble-backstepping.tex`), where
$m_\mu$ and $M_\mu$ are swapped, holding under all standing Appendix A.1 assumptions (self-adjoint
coercive inverse $\boldsymbol{L}_{\mathrm{inv}} = \boldsymbol{L}^{-1}$, exact extrema attainment,
$0 < p < 1$, $1 < \delta$, smooth nonconstant $\mu$, and homogeneous target BCs). -/
theorem erratum_equivalent_norm_left_fails :
    ∃ (L_op L_inv : ℝ → ℝ →L[ℝ] ℝ) (mu : ℝ → ℝ) (p delta c_Linv M_Linv m_mu M_mu : ℝ)
      (alpha beta : ℝ → ℝ → ℝ),
      0 < p ∧ p < 1 ∧ 1 < delta ∧ 0 < c_Linv ∧ 0 < M_Linv ∧ 0 < m_mu ∧ m_mu ≤ M_mu ∧
      ContinuousOn L_op unitIcc ∧ ContinuousOn L_inv unitIcc ∧
      (∀ x ∈ unitIcc, ∀ a b : ℝ, ⟪a, L_inv x b⟫_ℝ = ⟪L_inv x a, b⟫_ℝ) ∧
      (∀ x ∈ unitIcc, ∀ a : ℝ, L_inv x (L_op x a) = a) ∧
      (∀ x ∈ unitIcc, ∀ a : ℝ, L_op x (L_inv x a) = a) ∧
      (∀ x ∈ unitIcc, ‖L_inv x‖ ≤ M_Linv) ∧
      (∃ x ∈ unitIcc, ‖L_inv x‖ = M_Linv) ∧
      (∀ x ∈ unitIcc, ∀ a : ℝ, c_Linv * ‖a‖ ^ 2 ≤ ⟪a, L_inv x a⟫_ℝ) ∧
      ContDiffOn ℝ 1 mu unitIcc ∧
      (∀ x ∈ unitIcc, 0 < mu x ∧ m_mu ≤ mu x ∧ mu x ≤ M_mu) ∧
      (∃ x ∈ unitIcc, mu x = m_mu) ∧
      (∃ x ∈ unitIcc, mu x = M_mu) ∧
      ContDiffOn ℝ 1 (alpha 0) unitIcc ∧ ContDiffOn ℝ 1 (beta 0) unitIcc ∧
      alpha 0 0 = 0 ∧ beta 0 1 = 0 ∧
      0 < jointSpatialNorm (alpha 0) (beta 0) ∧
      targetLyapunov L_inv mu p delta alpha beta 0 <
        min (p * Real.exp (-delta) / M_Linv) (1 / m_mu) *
          jointSpatialNorm (alpha 0) (beta 0) ^ 2 := by
  let idCLM : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let mu : ℝ → ℝ := fun x ↦ 20 + 80 * x
  let alpha : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let beta : ℝ → ℝ → ℝ := fun _ x ↦ x * (1 - x)
  have hj_sq : jointSpatialNorm (alpha 0) (beta 0) ^ 2 = 1 / 30 := by
    rw [jointSpatialNorm_sq]
    simp only [alpha, beta, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    rw [integral_sq_x_mul_one_sub]
    norm_num
  have hj_pos : 0 < jointSpatialNorm (alpha 0) (beta 0) := by
    by_contra hle
    have hzero : jointSpatialNorm (alpha 0) (beta 0) = 0 :=
      le_antisymm (not_lt.1 hle) (jointSpatialNorm_nonneg _ _)
    rw [hzero] at hj_sq
    norm_num at hj_sq
  refine ⟨idCLM, idCLM, mu, 1 / 2, 2, 1, 1, 20, 100, alpha, beta, by norm_num, by norm_num,
    by norm_num, one_pos, one_pos, by norm_num, by norm_num, continuousOn_const, continuousOn_const,
    fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ ↦ ContinuousLinearMap.norm_id_le, ⟨0, zero_mem_unitIcc, ContinuousLinearMap.norm_id⟩,
    fun _ _ a ↦ by simp [idCLM], ?_, ?_,
    ⟨0, zero_mem_unitIcc, by simp [mu]⟩, ⟨1, one_mem_unitIcc, by simp [mu]; norm_num⟩,
    contDiffOn_const, ?_, by simp [alpha], by simp [beta], hj_pos, ?_⟩
  · exact (by fun_prop : ContDiff ℝ 1 mu).contDiffOn
  · intro x hx
    dsimp [mu]
    exact ⟨by linarith [hx.1], by linarith [hx.1], by linarith [hx.2]⟩
  · exact (by fun_prop : ContDiff ℝ 1 (beta 0)).contDiffOn
  · have hexp2 : Real.exp 2 < 9 := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hmin : min ((1 / 2 : ℝ) * Real.exp (-2) / 1) (1 / 20) = 1 / 20 := by
      rw [div_one, min_eq_right]
      rw [Real.exp_neg]
      have hlt : (1 / 20 : ℝ) < (1 / 2 : ℝ) * (Real.exp 2)⁻¹ := by
        rw [← one_div, mul_one_div, div_lt_div_iff₀ (by norm_num) (by positivity)]
        linarith
      exact hlt.le
    have hV : targetLyapunov idCLM mu (1 / 2) 2 alpha beta 0 =
        ∫ x in (0 : ℝ)..1, ((1 + x) / (20 + 80 * x)) * (x * (1 - x)) ^ 2 := by
      simp [targetLyapunov_apply, alpha, beta, mu]
    have hcont : ContinuousOn
        (fun x : ℝ ↦ ((1 + x) / (20 + 80 * x)) * (x * (1 - x)) ^ 2) unitIcc :=
      ((continuousOn_const.add continuousOn_id).div
        ((by fun_prop : Continuous fun x : ℝ ↦ 20 + 80 * x).continuousOn)
        fun x hx ↦ by linarith [hx.1]).mul
        ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).pow 2)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont.mono
        (Set.Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1))).intervalIntegrable_of_Icc
        (by norm_num))
      ((hcont.mono
        (Set.Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1 / 2))).intervalIntegrable_of_Icc
        (by norm_num))
    have h1 : (∫ x in (0 : ℝ)..(1 / 2 : ℝ),
        ((1 + x) / (20 + 80 * x)) * (x * (1 - x)) ^ 2) ≤ 1 / 1200 := by
      have hi2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 20 : ℝ) * (x * (1 - x)) ^ 2) volume 0
          (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
        ((hcont.mono
          (Set.Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1))).intervalIntegrable_of_Icc
          (by norm_num)) hi2 fun x hx ↦ by
        have hfrac : (1 + x) / (20 + 80 * x) ≤ 1 / 20 := by
          rw [div_le_div_iff₀ (by linarith [hx.1]) (by norm_num)]
          linarith [hx.1]
        exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul, integral_sq_x_mul_one_sub] at hmono
      linarith
    have h2 : (∫ x in (1 / 2 : ℝ)..1,
        ((1 + x) / (20 + 80 * x)) * (x * (1 - x)) ^ 2) ≤ 1 / 1800 := by
      have hi2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 30 : ℝ) * (x * (1 - x)) ^ 2) volume (1 / 2)
          1 := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
        ((hcont.mono
          (Set.Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1 / 2))).intervalIntegrable_of_Icc
          (by norm_num)) hi2 fun x hx ↦ by
        have hfrac : (1 + x) / (20 + 80 * x) ≤ 1 / 30 := by
          rw [div_le_div_iff₀ (by linarith [hx.1]) (by norm_num)]
          linarith [hx.1]
        exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul, integral_sq_x_mul_one_sub] at hmono
      linarith
    rw [hmin, hj_sq, hV]
    linarith

/-- Counterexample to the upper quadratic equivalence constant in Appendix A.1 eq. (180)
(`\eqref{equivalent_norm_right}`, line 1339 of `JOURNAL-paper-ensemble-backstepping.tex`), where
$m_\mu$ and $M_\mu$ are swapped, holding under all standing Appendix A.1 assumptions (self-adjoint
coercive inverse $\boldsymbol{L}_{\mathrm{inv}} = \boldsymbol{L}^{-1}$, exact extrema attainment,
$0 < p < 1$, $1 < \delta$, smooth nonconstant $\mu$, and homogeneous target BCs). -/
theorem erratum_equivalent_norm_right_fails :
    ∃ (L_op L_inv : ℝ → ℝ →L[ℝ] ℝ) (mu : ℝ → ℝ) (p delta c_Linv M_Linv m_mu M_mu : ℝ)
      (alpha beta : ℝ → ℝ → ℝ),
      0 < p ∧ p < 1 ∧ 1 < delta ∧ 0 < c_Linv ∧ 0 < M_Linv ∧ 0 < m_mu ∧ m_mu ≤ M_mu ∧
      ContinuousOn L_op unitIcc ∧ ContinuousOn L_inv unitIcc ∧
      (∀ x ∈ unitIcc, ∀ a b : ℝ, ⟪a, L_inv x b⟫_ℝ = ⟪L_inv x a, b⟫_ℝ) ∧
      (∀ x ∈ unitIcc, ∀ a : ℝ, L_inv x (L_op x a) = a) ∧
      (∀ x ∈ unitIcc, ∀ a : ℝ, L_op x (L_inv x a) = a) ∧
      (∀ x ∈ unitIcc, ‖L_inv x‖ ≤ M_Linv) ∧
      (∃ x ∈ unitIcc, ‖L_inv x‖ = M_Linv) ∧
      (∀ x ∈ unitIcc, ∀ a : ℝ, c_Linv * ‖a‖ ^ 2 ≤ ⟪a, L_inv x a⟫_ℝ) ∧
      ContDiffOn ℝ 1 mu unitIcc ∧
      (∀ x ∈ unitIcc, 0 < mu x ∧ m_mu ≤ mu x ∧ mu x ≤ M_mu) ∧
      (∃ x ∈ unitIcc, mu x = m_mu) ∧
      (∃ x ∈ unitIcc, mu x = M_mu) ∧
      ContDiffOn ℝ 1 (alpha 0) unitIcc ∧ ContDiffOn ℝ 1 (beta 0) unitIcc ∧
      alpha 0 0 = 0 ∧ beta 0 1 = 0 ∧
      0 < jointSpatialNorm (alpha 0) (beta 0) ∧
      (p * M_Linv + 2 / M_mu) * jointSpatialNorm (alpha 0) (beta 0) ^ 2 <
        targetLyapunov L_inv mu p delta alpha beta 0 := by
  let idCLM : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let mu : ℝ → ℝ := fun x ↦ 1 + 99 * (2 * x - 1) ^ 2
  let alpha : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let beta : ℝ → ℝ → ℝ := fun _ x ↦ x * (1 - x)
  have hj_sq : jointSpatialNorm (alpha 0) (beta 0) ^ 2 = 1 / 30 := by
    rw [jointSpatialNorm_sq]
    simp only [alpha, beta, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    rw [integral_sq_x_mul_one_sub]
    norm_num
  have hj_pos : 0 < jointSpatialNorm (alpha 0) (beta 0) := by
    by_contra hle
    have hzero : jointSpatialNorm (alpha 0) (beta 0) = 0 :=
      le_antisymm (not_lt.1 hle) (jointSpatialNorm_nonneg _ _)
    rw [hzero] at hj_sq
    norm_num at hj_sq
  refine ⟨idCLM, idCLM, mu, 1 / 100, 2, 1, 1, 1, 100, alpha, beta, by norm_num, by norm_num,
    by norm_num, one_pos, one_pos, one_pos, by norm_num, continuousOn_const, continuousOn_const,
    fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ ↦ ContinuousLinearMap.norm_id_le, ⟨0, zero_mem_unitIcc, ContinuousLinearMap.norm_id⟩,
    fun _ _ a ↦ by simp [idCLM], ?_, ?_,
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [mu]⟩,
    ⟨0, zero_mem_unitIcc, by simp [mu]; norm_num⟩,
    contDiffOn_const, ?_, by simp [alpha], by simp [beta], hj_pos, ?_⟩
  · exact (by fun_prop : ContDiff ℝ 1 mu).contDiffOn
  · intro x hx
    dsimp [mu]
    have hsq0 : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
    have hsq1 : (2 * x - 1) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    exact ⟨by linarith, by linarith, by linarith⟩
  · exact (by fun_prop : ContDiff ℝ 1 (beta 0)).contDiffOn
  · have hV : targetLyapunov idCLM mu (1 / 100) 2 alpha beta 0 =
        ∫ x in (0 : ℝ)..1, ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2 := by
      simp [targetLyapunov_apply, alpha, beta, mu]
    have hcont : ContinuousOn
        (fun x : ℝ ↦ ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2) unitIcc :=
      ((continuousOn_const.add continuousOn_id).div
        ((by fun_prop : Continuous _).continuousOn)
        fun x _ ↦ by positivity).mul
        ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).pow 2)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont.mono
        (Set.Icc_subset_Icc_right (by norm_num : (3 / 8 : ℝ) ≤ 1))).intervalIntegrable_of_Icc
        (by norm_num))
      ((hcont.mono (Set.Icc_subset_Icc (by norm_num : (0 : ℝ) ≤ 3 / 8)
        (by norm_num : (5 / 8 : ℝ) ≤ 1))).intervalIntegrable_of_Icc (by norm_num))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont.mono
        (Set.Icc_subset_Icc_right (by norm_num : (5 / 8 : ℝ) ≤ 1))).intervalIntegrable_of_Icc
        (by norm_num))
      ((hcont.mono
        (Set.Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 5 / 8))).intervalIntegrable_of_Icc
        (by norm_num))
    have hsplit12 : (∫ x in (0 : ℝ)..1,
        ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2) =
        (∫ x in (0 : ℝ)..(3 / 8 : ℝ),
          ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2) +
        (∫ x in (3 / 8 : ℝ)..(5 / 8 : ℝ),
          ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2) +
        (∫ x in (5 / 8 : ℝ)..1,
          ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2) := by
      have h05 : (∫ x in (0 : ℝ)..(5 / 8 : ℝ),
          ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2) +
          (∫ x in (5 / 8 : ℝ)..1,
            ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2) =
          ∫ x in (0 : ℝ)..1, ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2 := by
        exact hsplit2
      linarith
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..(3 / 8 : ℝ),
        ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
        mul_nonneg (div_nonneg (by linarith [hx.1]) (by positivity)) (sq_nonneg _)
    have h3 : 0 ≤ ∫ x in (5 / 8 : ℝ)..1,
        ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
        mul_nonneg (div_nonneg (by linarith [hx.1]) (by positivity)) (sq_nonneg _)
    have h2 : 1 / 480 ≤ ∫ x in (3 / 8 : ℝ)..(5 / 8 : ℝ),
        ((1 + x) / (1 + 99 * (2 * x - 1) ^ 2)) * (x * (1 - x)) ^ 2 := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (3 / 8 : ℝ) ≤ 5 / 8)
        (intervalIntegrable_const (c := (1 / 120 : ℝ)) (μ := volume))
        ((hcont.mono (Set.Icc_subset_Icc (by norm_num : (0 : ℝ) ≤ 3 / 8)
          (by norm_num : (5 / 8 : ℝ) ≤ 1))).intervalIntegrable_of_Icc (by norm_num))
        fun x hx ↦ by
          have hmu_le : 1 + 99 * (2 * x - 1) ^ 2 ≤ 8 := by nlinarith [hx.1, hx.2]
          have hfrac : 1 / 6 ≤ (1 + x) / (1 + 99 * (2 * x - 1) ^ 2) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith [hx.1]
          have hprod : 15 / 64 ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
          have hsq : (1 / 20 : ℝ) ≤ (x * (1 - x)) ^ 2 := by nlinarith [hprod]
          have hmul := mul_le_mul hfrac hsq (by norm_num) (div_nonneg (by linarith [hx.1])
            (by positivity))
          linarith
      norm_num at hmono
      linarith
    rw [hj_sq, hV, hsplit12]
    linarith

end Papers.arxiv_2307_13195
