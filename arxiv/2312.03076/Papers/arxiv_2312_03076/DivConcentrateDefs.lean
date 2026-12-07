module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.Smoothing
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divergence Cost Concentration for Smooth Protocols

This module formalizes Section 7.2 (`sim-analysis-2.tex:299-382`) of Iyer and Rao, *XOR Lemmas for
Communication via Marginal Information* (arXiv:2312.03076):

* `divCostA`, `divCostB`, `divCost` (`sim-analysis-2.tex:300-304`): per-party and total cumulative
  divergence costs along a transcript prefix.
* `divCostA_step_le`, `divCostB_step_le` (`eqn:smoothness`): for a $\beta$-smooth protocol
  ($\beta \le 1/4$), each step increases $d^A$ or $d^B$ by at most $12 \beta$.
* `IsFrontier`, `badFrontier`, `badFrontierA`, `badFrontierB` (`badfrontiers`).
* `lemma_divconcentrate` (`divconcentrate`, `sim-analysis-2.tex:338-341`): Hoeffding–Azuma
  martingale concentration of the log-likelihood ratio around the divergence cost along any
  frontier with $d_{r(xym)}(xym) \le \tau$.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section DivConcentrateDefs

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Per-step divergence term for Alice at odd round `i`:
$\mathbb{E}_{p(m_i \mid x m_{<i})}[\log_2(p(m_i \mid x m_{<i}) / p(m_i \mid m_{<i}))]$. -/
@[expose] noncomputable def divStepA {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (m : Transcript M) (i : Fin (C + 1)) : ℝ :=
  ∑ v : M i,
    let m' : Transcript M := Function.update m i v
    let u := condMsgGivenX p i x m'
    let w := condMsgGivenPrefix p i m'
    if u = 0 ∨ w = 0 then 0 else u * Real.logb 2 (u / w)

/-- Per-step divergence term for Bob at even round `i`:
$\mathbb{E}_{p(m_i \mid y m_{<i})}[\log_2(p(m_i \mid y m_{<i}) / p(m_i \mid m_{<i}))]$. -/
@[expose] noncomputable def divStepB {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (y : Y) (m : Transcript M) (i : Fin (C + 1)) : ℝ :=
  ∑ v : M i,
    let m' : Transcript M := Function.update m i v
    let u := condMsgGivenY p i y m'
    let w := condMsgGivenPrefix p i m'
    if u = 0 ∨ w = 0 then 0 else u * Real.logb 2 (u / w)

/-- Alice's cumulative divergence cost $d^A_j(x, m)$ (`sim-analysis-2.tex:301`). -/
@[expose] noncomputable def divCostA {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (m : Transcript M) (j : ℕ) : ℝ :=
  ∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ j ∧ i.val % 2 = 1 then divStepA p x m i else 0

/-- Bob's cumulative divergence cost $d^B_j(y, m)$ (`sim-analysis-2.tex:302`). -/
@[expose] noncomputable def divCostB {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (y : Y) (m : Transcript M) (j : ℕ) : ℝ :=
  ∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ j ∧ i.val % 2 = 0 then divStepB p y m i else 0

/-- Total cumulative divergence cost $d_j(x, y, m) = d^A_j(x, m) + d^B_j(y, m)$
(`sim-analysis-2.tex:303`). -/
@[expose] noncomputable def divCost {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (y : Y) (m : Transcript M) (j : ℕ) : ℝ :=
  divCostA p x m j + divCostB p y m j

/-- A frontier (`sim-analysis-2.tex:314`) is a stopping-time function `r : X × Y × Transcript M → ℕ`
such that for fixed `(x, y)`, `r(x, y, m) ∈ {1, ..., C}` depends only on the prefix of `m` up to
`r(x, y, m)`: if `m` and `m'` agree up to `min (r x y m) (r x y m')`, then `r x y m = r x y m'`. -/
@[expose] def IsFrontier {C : ℕ} {M : Fin (C + 1) → Type}
    (r : X → Y → Transcript M → ℕ) : Prop :=
  (∀ x y m, 1 ≤ r x y m ∧ r x y m ≤ C) ∧
  ∀ x y m m', (∀ j : Fin (C + 1), j.val ≤ min (r x y m) (r x y m') → m j = m' j) →
    r x y m = r x y m'

/-- Bad frontier event $F_{r, \alpha}$ (`badfrontiers`, `sim-analysis-2.tex:329`). -/
@[expose] def badFrontier {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (r : X → Y → Transcript M → ℕ) (α : ℝ) :
    Set (X × Y × Transcript M) :=
  { t | α ≤ |(∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 then
      Real.logb 2 (condMsgGivenXY p i t.1 t.2.1 t.2.2 / condMsgGivenPrefix p i t.2.2) else 0) -
      divCost p t.1 t.2.1 t.2.2 (r t.1 t.2.1 t.2.2)| }

/-- Bad frontier event $F^A_{r, \alpha}$ for Alice (`badfrontiers`, `sim-analysis-2.tex:330`). -/
@[expose] def badFrontierA {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (r : X → Y → Transcript M → ℕ) (α : ℝ) :
    Set (X × Y × Transcript M) :=
  { t | α ≤ |(∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ i.val % 2 = 1 then
      Real.logb 2 (condMsgGivenXY p i t.1 t.2.1 t.2.2 / condMsgGivenPrefix p i t.2.2) else 0) -
      divCostA p t.1 t.2.2 (r t.1 t.2.1 t.2.2)| }

/-- Bad frontier event $F^B_{r, \alpha}$ for Bob (`badfrontiers`, `sim-analysis-2.tex:331`). -/
@[expose] def badFrontierB {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (r : X → Y → Transcript M → ℕ) (α : ℝ) :
    Set (X × Y × Transcript M) :=
  { t | α ≤ |(∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ i.val % 2 = 0 then
      Real.logb 2 (condMsgGivenXY p i t.1 t.2.1 t.2.2 / condMsgGivenPrefix p i t.2.2) else 0) -
      divCostB p t.2.1 t.2.2 (r t.1 t.2.1 t.2.2)| }

/-- **Hoeffding's Lemma** for a centered bounded real random variable supported on a finite `PMF`:
if `∑ i, w i = 1`, `0 ≤ w i`, `∑ i, w i * t i = 0`, and `a ≤ t i ≤ b`, then for all `λ : ℝ`,
`∑ i, w i * exp (λ * t i) ≤ exp (λ^2 * (b - a)^2 / 8)`. -/
theorem hoeffding_lemma_finset {ι : Type*} {s : Finset ι}
    {w t : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hmean : ∑ i ∈ s, w i * t i = 0) {a b : ℝ} (hab : ∀ i ∈ s, a ≤ t i ∧ t i ≤ b)
    (lam : ℝ) :
    ∑ i ∈ s, w i * Real.exp (lam * t i) ≤ Real.exp (lam ^ 2 * (b - a) ^ 2 / 8) := by
  by_cases hba : b ≤ a
  · have h0 : ∀ i ∈ s, t i = 0 := by
      have ha_eq : ∀ i ∈ s, t i = a := fun i hi => le_antisymm ((hab i hi).2.trans hba) (hab i hi).1
      have ha0 : a = 0 := by
        calc
          a = (∑ i ∈ s, w i) * a := by rw [hsum, one_mul]
          _ = ∑ i ∈ s, w i * t i := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi => by rw [ha_eq i hi]
          _ = 0 := hmean
      intro i hi; rw [ha_eq i hi, ha0]
    calc
      ∑ i ∈ s, w i * Real.exp (lam * t i) = ∑ i ∈ s, w i * 1 :=
        Finset.sum_congr rfl fun i hi => by simp [h0 i hi]
      _ = 1 := by simp [hsum]
      _ ≤ Real.exp (lam ^ 2 * (b - a) ^ 2 / 8) := Real.one_le_exp (by positivity)
  · push Not at hba
    have hbne : b - a ≠ 0 := by linarith
    have hconv : ∀ i ∈ s, Real.exp (lam * t i) ≤
        ((b - t i) / (b - a)) * Real.exp (lam * a) +
          ((t i - a) / (b - a)) * Real.exp (lam * b) := by
      intro i hi
      have h1 : 0 ≤ (b - t i) / (b - a) := div_nonneg (by linarith [(hab i hi).2]) (by linarith)
      have h2 : 0 ≤ (t i - a) / (b - a) := div_nonneg (by linarith [(hab i hi).1]) (by linarith)
      have hsum1 : (b - t i) / (b - a) + (t i - a) / (b - a) = 1 := by
        rw [← add_div]; exact div_eq_one_iff_eq hbne |>.mpr (by ring)
      have hlin : ((b - t i) / (b - a)) * (lam * a) + ((t i - a) / (b - a)) * (lam * b) =
          lam * t i := by
        field_simp [hbne]; ring
      have hc := convexOn_exp.2 (Set.mem_univ (lam * a)) (Set.mem_univ (lam * b)) h1 h2 hsum1
      simp only [smul_eq_mul] at hc
      rwa [hlin] at hc
    have hsum_ub : ∑ i ∈ s, w i * Real.exp (lam * t i) ≤
        (b / (b - a)) * Real.exp (lam * a) + (-a / (b - a)) * Real.exp (lam * b) := by
      calc
        _ ≤ ∑ i ∈ s, w i * (((b - t i) / (b - a)) * Real.exp (lam * a) +
            ((t i - a) / (b - a)) * Real.exp (lam * b)) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hconv i hi) (hw i hi)
        _ = ((∑ i ∈ s, w i * (b - t i)) / (b - a)) * Real.exp (lam * a) +
            ((∑ i ∈ s, w i * (t i - a)) / (b - a)) * Real.exp (lam * b) := by
          simp_rw [div_eq_mul_inv, mul_add, Finset.sum_add_distrib]
          simp only [← Finset.sum_mul, ← mul_assoc]
        _ = (b / (b - a)) * Real.exp (lam * a) + (-a / (b - a)) * Real.exp (lam * b) := by
          have h1 : ∑ i ∈ s, w i * (b - t i) = b := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hmean,
              sub_zero]
          have h2 : ∑ i ∈ s, w i * (t i - a) = -a := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hmean,
              zero_sub]
          rw [h1, h2]
    refine hsum_ub.trans ?_
    set p : ℝ := -a / (b - a)
    set h : ℝ := lam * (b - a)
    have ha_le0 : a ≤ 0 := by
      calc
        a = (∑ i ∈ s, w i) * a := by rw [hsum, one_mul]
        _ = ∑ i ∈ s, w i * a := by rw [Finset.sum_mul]
        _ ≤ ∑ i ∈ s, w i * t i :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hab i hi).1 (hw i hi)
        _ = 0 := hmean
    have hb_ge0 : 0 ≤ b := by
      calc
        0 = ∑ i ∈ s, w i * t i := hmean.symm
        _ ≤ ∑ i ∈ s, w i * b :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hab i hi).2 (hw i hi)
        _ = (∑ i ∈ s, w i) * b := (Finset.sum_mul ..).symm
        _ = b := by rw [hsum, one_mul]
    have hp0 : 0 ≤ p := div_nonneg (neg_nonneg.mpr ha_le0) (by linarith)
    have h1mp : 1 - p = b / (b - a) := by
      dsimp [p]; rw [sub_div' hbne]; congr 1; ring
    have hp1 : p ≤ 1 := by rw [← sub_nonneg, h1mp]; exact div_nonneg hb_ge0 (by linarith)
    have hrew : (b / (b - a)) * Real.exp (lam * a) + (-a / (b - a)) * Real.exp (lam * b) =
        Real.exp (-p * h) * ((1 - p) + p * Real.exp h) := by
      have ha_eq : lam * a = -p * h := by
        have h1 : -p * h = (lam * a * (b - a)) / (b - a) := by dsimp [p, h]; ring
        rw [h1, mul_div_cancel_right₀ _ hbne]
      have hb_eq : lam * b = -p * h + h := by
        have hh_eq : h = lam * b - lam * a := by dsimp [h]; ring
        linarith [ha_eq, hh_eq]
      rw [← h1mp, ha_eq, hb_eq, Real.exp_add]; ring
    rw [hrew]
    have hpos_arg : ∀ x : ℝ, 0 < (1 - p) + p * Real.exp x := fun x => by
      by_cases hpz : p = 0
      · rw [hpz]; norm_num
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
        linarith [mul_pos hp_pos (Real.exp_pos x)]
    let φ : ℝ → ℝ := fun x => x ^ 2 / 8 + p * x - Real.log ((1 - p) + p * Real.exp x)
    let φ' : ℝ → ℝ := fun x => x / 4 + p - p * Real.exp x / ((1 - p) + p * Real.exp x)
    have hderiv_φ : ∀ x : ℝ, HasDerivAt φ (φ' x) x := fun x => by
      have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (x / 4) x := by
        convert (hasDerivAt_pow 2 x).div_const 8 using 1; ring
      have hd2 : HasDerivAt (fun x : ℝ => p * x) p x := by
        simpa using (hasDerivAt_id x).const_mul p
      have h1 : HasDerivAt (fun x => x ^ 2 / 8 + p * x) (x / 4 + p) x := hd1.add hd2
      have h2 : HasDerivAt (fun x => (1 - p) + p * Real.exp x) (p * Real.exp x) x :=
        ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
      exact h1.sub (h2.log (hpos_arg x).ne')
    have hderiv_φ' : ∀ x : ℝ, HasDerivAt φ'
        (1 / 4 - (p * Real.exp x / ((1 - p) + p * Real.exp x)) *
          (1 - p * Real.exp x / ((1 - p) + p * Real.exp x))) x := fun x => by
      have h1 : HasDerivAt (fun x : ℝ => x / 4 + p) (1 / 4) x := by
        simpa using ((hasDerivAt_id x).div_const 4).add_const p
      have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp x) x :=
        (Real.hasDerivAt_exp x).const_mul p
      have hden : HasDerivAt (fun x => (1 - p) + p * Real.exp x) (p * Real.exp x) x :=
        hnum.const_add (1 - p)
      have hq := hnum.div hden (hpos_arg x).ne'
      convert h1.sub hq using 1
      have hne := (hpos_arg x).ne'
      field_simp [hne]
    have hφ''_nn : ∀ x : ℝ, 0 ≤ 1 / 4 - (p * Real.exp x / ((1 - p) + p * Real.exp x)) *
        (1 - p * Real.exp x / ((1 - p) + p * Real.exp x)) := fun x => by
      set q := p * Real.exp x / ((1 - p) + p * Real.exp x)
      have : 1 / 4 - q * (1 - q) = (q - 1 / 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hφ'_0 : φ' 0 = 0 := by dsimp [φ']; simp
    have hφ_0 : φ 0 = 0 := by dsimp [φ]; simp
    have hφ_nn : 0 ≤ φ h := by
      rcases lt_trichotomy h 0 with hh | hh0 | hh
      · obtain ⟨c, hc, hslope1⟩ := exists_deriv_eq_slope φ hh
          (fun x _ => (hderiv_φ x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv_φ x).differentiableAt.differentiableWithinAt)
        rw [(hderiv_φ c).deriv, hφ_0, zero_sub, zero_sub, neg_div_neg_eq] at hslope1
        obtain ⟨d, _, hslope2⟩ := exists_deriv_eq_slope φ' hc.2
          (fun x _ => (hderiv_φ' x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv_φ' x).differentiableAt.differentiableWithinAt)
        rw [(hderiv_φ' d).deriv, hφ'_0, zero_sub, zero_sub, neg_div_neg_eq] at hslope2
        have hφ'c_le : φ' c ≤ 0 := by
          by_contra hpos; push Not at hpos
          have hneg : φ' c / c < 0 := div_neg_of_pos_of_neg hpos hc.2
          linarith [hφ''_nn d]
        have hmul := mul_nonneg_of_nonpos_of_nonpos hφ'c_le hh.le
        rw [hslope1, div_mul_cancel₀ _ hh.ne] at hmul
        exact hmul
      · rw [hh0, hφ_0]
      · obtain ⟨c, hc, hslope1⟩ := exists_deriv_eq_slope φ hh
          (fun x _ => (hderiv_φ x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv_φ x).differentiableAt.differentiableWithinAt)
        rw [(hderiv_φ c).deriv, hφ_0, sub_zero, sub_zero] at hslope1
        obtain ⟨d, _, hslope2⟩ := exists_deriv_eq_slope φ' hc.1
          (fun x _ => (hderiv_φ' x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv_φ' x).differentiableAt.differentiableWithinAt)
        rw [(hderiv_φ' d).deriv, hφ'_0, sub_zero, sub_zero] at hslope2
        have hφ'c_nn : 0 ≤ φ' c := by
          have hmul := mul_nonneg (hφ''_nn d) hc.1.le
          rwa [hslope2, div_mul_cancel₀ _ hc.1.ne'] at hmul
        have hmul := mul_nonneg hφ'c_nn hh.le
        rwa [hslope1, div_mul_cancel₀ _ hh.ne'] at hmul
    have hlog_le : Real.log ((1 - p) + p * Real.exp h) ≤ p * h + h ^ 2 / 8 := by
      dsimp [φ] at hφ_nn; linarith
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (hpos_arg h)] at hexp_le
    calc
      Real.exp (-p * h) * ((1 - p) + p * Real.exp h)
        ≤ Real.exp (-p * h) * Real.exp (p * h + h ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      _ = Real.exp (h ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (lam ^ 2 * (b - a) ^ 2 / 8) := by dsimp [h]; ring_nf

/-- Elementary smooth log-ratio bound (`sim-analysis-2.tex:351-360` repaired):
if `u, v ∈ [1/4, 1]` and `u, v` are probabilities of a binary distribution with KL divergence
`Δd = klDivBits`, then `|logb 2 (u / v)| ≤ 6 * √Δd` (no `1/2 - β - √Δd` denominator needed!). -/
theorem abs_logb_ratio_le_of_smooth {u v Δd : ℝ} (hu : 1 / 4 ≤ u) (hv : 1 / 4 ≤ v)
    (hdiff : |u - v| ≤ Real.sqrt Δd) :
    |Real.logb 2 (u / v)| ≤ 6 * Real.sqrt Δd := by
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (u / v) ≤ 4 * |u - v| := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
    have hsub : u / v - 1 = (u - v) / v := by field_simp [hv_pos.ne']
    rw [hsub] at hlog
    have h2 : (u - v) / v ≤ |u - v| / (1 / 4) :=
      div_le_div₀ (abs_nonneg _) (le_abs_self _) (by norm_num) hv
    linarith
  have h2 : Real.log (v / u) ≤ 4 * |u - v| := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have hsub : v / u - 1 = (v - u) / u := by field_simp [hu_pos.ne']
    rw [hsub] at hlog
    have h3 : (v - u) / u ≤ |u - v| / (1 / 4) := by
      rw [← abs_sub_comm]
      exact div_le_div₀ (abs_nonneg _) (le_abs_self _) (by norm_num) hu
    linarith
  have habs_ln : |Real.log (u / v)| ≤ 4 * |u - v| := by
    rw [abs_le]
    refine ⟨?_, h1⟩
    have hneg : -Real.log (u / v) = Real.log (v / u) := by
      rw [← Real.log_inv, inv_div]
    linarith
  rw [Real.logb, abs_div, abs_of_pos hln2_pos, div_le_iff₀ hln2_pos]
  -- Actually `4 / ln 2 < 4 / 0.693 < 5.78 < 6`! Use `Real.log_two_gt_d9` (`> 0.693147`)!
  have hln2_tight : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc
    |Real.log (u / v)| ≤ 4 * |u - v| := habs_ln
    _ ≤ 4 * Real.sqrt Δd := by linarith
    _ ≤ 6 * Real.sqrt Δd * Real.log 2 := by nlinarith [Real.sqrt_nonneg Δd]

private lemma logb_smooth_ratio_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) :
    Real.logb 2 ((1 / 2 + β) / (1 / 2 - β)) ≤ 12 * β := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_le_iff₀ hln2_pos]
  have hln2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : Real.log ((1 / 2 + β) / (1 / 2 - β)) ≤ (1 / 2 + β) / (1 / 2 - β) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have h2 : (1 / 2 + β) / (1 / 2 - β) - 1 = 2 * β / (1 / 2 - β) := by
    rw [div_sub_one (by linarith)]; congr 1; ring
  have h3 : 2 * β / (1 / 2 - β) ≤ 8 * β := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

private lemma prefixLE_update_ne_at {C : ℕ} {M : Fin (C + 1) → Type}
    {m u : Transcript M} {i : Fin (C + 1)} {v : M i} (hv : v ≠ u i) :
    prefixLE (Function.update m i v) i ≠ prefixLE u i := fun h' =>
  hv (by have := congrFun h' ⟨i, le_rfl⟩; simpa [prefixLE_apply] using this)

private lemma prefixLT_of_prefixLE_update {C : ℕ} {M : Fin (C + 1) → Type}
    {m u : Transcript M} {i : Fin (C + 1)} {v : M i}
    (h' : prefixLE (Function.update m i v) i = prefixLE u i) :
    prefixLT m i = prefixLT u i :=
  funext fun k => by
    have := congrFun h' ⟨k.1, le_of_lt k.2⟩
    simpa [prefixLE_apply, prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt k.2)] using this

omit [Fintype X] [Fintype Y] in
private lemma sum_condMsgGivenX_eq_one [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (m : Transcript M) (i : Fin (C + 1))
    (hpos : 0 < (margXPrefixLT p i (x, prefixLT m i)).toReal) :
    ∑ v : M i, condMsgGivenX p i x (Function.update m i v) = 1 := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y
  have hpre : ∀ v : M i, prefixLT (Function.update m i v) i = prefixLT m i := fun v => by
    funext k; simp [prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt k.2)]
  simp_rw [condMsgGivenX_eq_div, hpre]
  rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne', margXPrefixLT_eq_map, PMF.map_apply_toReal]
  simp_rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : (x, prefixLT m i) = (u.1, prefixLT u.2.2 i)
  · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 i)]
    · have heq : (x, prefixLE (Function.update m i (u.2.2 i)) i) = (u.1, prefixLE u.2.2 i) := by
        simp only [Prod.mk.injEq] at hu ⊢; refine ⟨hu.1, funext fun k => ?_⟩
        rcases k with ⟨k1, hk1⟩; dsimp only [prefixLE_apply]
        by_cases hk : k1 = i
        · subst hk; simp
        · have hlt : k1.val < i.val := by
            have : k1.val ≠ i.val := fun h => hk (Fin.ext h); omega
          have := congrFun hu.2 ⟨k1, hlt⟩
          simpa [prefixLT_apply, Function.update_of_ne hk] using this
      simp [heq]
    · intro v _ hv; split_ifs with h'
      · exact absurd (Prod.mk.inj h').2 (prefixLE_update_ne_at hv)
      · rfl
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · simp only [hu, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with h'
    · exact absurd (Prod.ext (Prod.mk.inj h').1 (prefixLT_of_prefixLE_update (Prod.mk.inj h').2)) hu
    · rfl

omit [Fintype X] [Fintype Y] in
private lemma sum_condMsgGivenY_le_one [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (y : Y) (m : Transcript M) (i : Fin (C + 1))
    (hpos : 0 < (margYPrefixLT p i (y, prefixLT m i)).toReal) :
    ∑ v : M i, condMsgGivenY p i y (Function.update m i v) ≤ 1 := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y
  have hpre : ∀ v : M i, prefixLT (Function.update m i v) i = prefixLT m i := fun v => by
    funext k; simp [prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt k.2)]
  simp_rw [condMsgGivenY_eq_div, hpre]
  rw [← Finset.sum_div, div_le_one hpos, margYPrefixLT_eq_map, PMF.map_apply_toReal]
  simp_rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hu : (y, prefixLT m i) = (u.2.1, prefixLT u.2.2 i)
  · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 i)]
    · split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    · intro v _ hv; split_ifs with h'
      · exact absurd (Prod.mk.inj h').2 (prefixLE_update_ne_at hv)
      · rfl
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · simp only [hu, ↓reduceIte]; refine le_of_eq (Finset.sum_eq_zero fun v _ => ?_)
    split_ifs with h'
    · exact absurd (Prod.ext (Prod.mk.inj h').1 (prefixLT_of_prefixLE_update (Prod.mk.inj h').2)) hu
    · rfl

omit [Fintype X] [Fintype Y] in
/-- `divStepA` and `divStepB` are nonnegative (KL divergence in bits), and for a `β`-smooth
(`0 < β ≤ 1/4`) protocol they are bounded by `12 * β` (`eqn:smoothness`). -/
theorem divStepA_nonneg [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (m : Transcript M) (i : Fin (C + 1)) :
    0 ≤ divStepA p x m i := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  unfold divStepA
  by_cases hden : (margXPrefixLT p i (x, prefixLT m i)).toReal = 0
  · refine le_of_eq (Finset.sum_eq_zero fun v _ => ?_).symm
    have hpre : prefixLT (Function.update m i v) i = prefixLT m i := by
      funext k; simp [prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt k.2)]
    have hu0 : condMsgGivenX p i x (Function.update m i v) = 0 := by
      simp_rw [condMsgGivenX_eq_div]; rw [hpre, hden, div_zero]
    simp [hu0]
  · have hpos : 0 < (margXPrefixLT p i (x, prefixLT m i)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden)
    have hpre : ∀ v : M i, prefixLT (Function.update m i v) i = prefixLT m i := fun v => by
      funext k; simp [prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt k.2)]
    have hsum_u1 : ∑ v : M i, condMsgGivenX p i x (Function.update m i v) = 1 :=
      sum_condMsgGivenX_eq_one p x m i hpos
    have hsum_w1 : ∑ v : M i, condMsgGivenPrefix p i (Function.update m i v) ≤ 1 := by
      simp_rw [condMsgGivenPrefix_eq_div]; simp_rw [hpre]
      by_cases hdw : (margPrefixLT p i (prefixLT m i)).toReal = 0
      · simp [hdw]
      · have hpw : 0 < (margPrefixLT p i (prefixLT m i)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hdw)
        rw [← Finset.sum_div, div_le_one hpw]
        rw [margPrefixLT_eq_map, PMF.map_apply_toReal]; simp_rw [margPrefixLE_eq_map,
          PMF.map_apply_toReal]
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : prefixLT m i = prefixLT u.2.2 i
        · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 i)]
          · split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
          · intro v _ hv; split_ifs with h'
            · exfalso; apply hv; have := congrFun h' ⟨i, le_rfl⟩; simpa [prefixLE_apply] using this
            · rfl
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · simp only [hu, ↓reduceIte]; refine le_of_eq (Finset.sum_eq_zero fun v _ => ?_)
          split_ifs with h'
          · exfalso; apply hu; exact funext fun k => by
              have := congrFun h' ⟨k.1, le_of_lt k.2⟩
              simpa [prefixLE_apply, prefixLT_apply,
                Function.update_of_ne (Fin.ne_of_lt k.2)] using this
          · rfl
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hterm_ge : ∀ v : M i,
        condMsgGivenX p i x (Function.update m i v) -
          condMsgGivenPrefix p i (Function.update m i v) ≤
        (if condMsgGivenX p i x (Function.update m i v) = 0 ∨
          condMsgGivenPrefix p i (Function.update m i v) = 0
         then 0 else condMsgGivenX p i x (Function.update m i v) *
           Real.log (condMsgGivenX p i x (Function.update m i v) /
             condMsgGivenPrefix p i (Function.update m i v))) := by
      intro v
      set u := condMsgGivenX p i x (Function.update m i v)
      set w := condMsgGivenPrefix p i (Function.update m i v)
      split_ifs with h0
      · rcases h0 with hu0 | hw0
        · have hw_nn : 0 ≤ w := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          linarith
        · have hu0 : u = 0 := by
            have hle : (margXPrefixLE p i (x, prefixLE (Function.update m i v) i)).toReal ≤
                (margPrefixLE p i (prefixLE (Function.update m i v) i)).toReal := by
              rw [margXPrefixLE_eq_map, margPrefixLE_eq_map, PMF.map_apply_toReal,
                PMF.map_apply_toReal]
              refine Finset.sum_le_sum fun a _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (Prod.mk.inj h1).2 h2
              · exact ENNReal.toReal_nonneg
              · exact le_rfl
            have hw_num0 : (margPrefixLE p i (prefixLE (Function.update m i v) i)).toReal = 0 := by
              have hdw : (margPrefixLT p i (prefixLT (Function.update m i v) i)).toReal ≠ 0 := by
                have hle2 : (margXPrefixLT p i (x, prefixLT (Function.update m i v) i)).toReal ≤
                    (margPrefixLT p i (prefixLT (Function.update m i v) i)).toReal := by
                  rw [margXPrefixLT_eq_map, margPrefixLT_eq_map, PMF.map_apply_toReal,
                    PMF.map_apply_toReal]
                  refine Finset.sum_le_sum fun a _ => ?_
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exact absurd (Prod.mk.inj h1).2 h2
                  · exact ENNReal.toReal_nonneg
                  · exact le_rfl
                rw [hpre] at hle2 ⊢; linarith
              exact (div_eq_zero_iff.mp hw0).resolve_right hdw
            have hu_num0 : (margXPrefixLE p i (x, prefixLE (Function.update m i v) i)).toReal = 0 :=
              le_antisymm (hle.trans hw_num0.le) ENNReal.toReal_nonneg
            dsimp [u, condMsgGivenX_eq_div]; rw [hu_num0, zero_div]
          rw [hu0, hw0, sub_zero]
      · push Not at h0
        have hu_pos : 0 < u :=
          lt_of_le_of_ne (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm h0.1)
        have hw_pos : 0 < w :=
          lt_of_le_of_ne (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm h0.2)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hw_pos hu_pos)
        have hneg : Real.log (u / w) = -Real.log (w / u) := by rw [← Real.log_inv, inv_div]
        rw [hneg]
        have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
        have hcancel : u * (w / u - 1) = w - u := by field_simp [hu_pos.ne']
        linarith
    have hsum_ln : 0 ≤ ∑ v : M i,
        (if condMsgGivenX p i x (Function.update m i v) = 0 ∨
          condMsgGivenPrefix p i (Function.update m i v) = 0
         then 0 else condMsgGivenX p i x (Function.update m i v) *
           Real.log (condMsgGivenX p i x (Function.update m i v) /
             condMsgGivenPrefix p i (Function.update m i v))) := by
      have := Finset.sum_le_sum (s := Finset.univ) fun v _ => hterm_ge v
      rw [Finset.sum_sub_distrib, hsum_u1] at this
      linarith
    have hrew : (∑ v : M i,
        if condMsgGivenX p i x (Function.update m i v) = 0 ∨
          condMsgGivenPrefix p i (Function.update m i v) = 0
        then 0 else condMsgGivenX p i x (Function.update m i v) *
          Real.logb 2 (condMsgGivenX p i x (Function.update m i v) /
            condMsgGivenPrefix p i (Function.update m i v))) =
        (∑ v : M i,
          if condMsgGivenX p i x (Function.update m i v) = 0 ∨
            condMsgGivenPrefix p i (Function.update m i v) = 0
          then 0 else condMsgGivenX p i x (Function.update m i v) *
            Real.log (condMsgGivenX p i x (Function.update m i v) /
              condMsgGivenPrefix p i (Function.update m i v))) /
          Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> [simp; rw [Real.logb, mul_div_assoc]]
    rw [hrew]; exact div_nonneg hsum_ln hln2.le

omit [Fintype X] [Fintype Y] in
theorem divStepB_nonneg [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (y : Y) (m : Transcript M) (i : Fin (C + 1)) :
    0 ≤ divStepB p y m i := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let ps : PMF (Y × X × Transcript M) := p.map fun t => (t.2.1, t.1, t.2.2)
  have heq : divStepB p y m i = divStepA ps y m i := by
    unfold divStepB divStepA
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only
    have h1 : condMsgGivenX ps i y (Function.update m i v) =
        condMsgGivenY p i y (Function.update m i v) := by
      simp_rw [condMsgGivenX_eq_div, condMsgGivenY_eq_div]
      simp [ps, margXPrefixLE_eq_map, margXPrefixLT_eq_map, margYPrefixLE_eq_map,
        margYPrefixLT_eq_map, PMF.map_comp,
        Function.comp_def]
    have h2 : condMsgGivenPrefix ps i (Function.update m i v) =
        condMsgGivenPrefix p i (Function.update m i v) := by
      simp_rw [condMsgGivenPrefix_eq_div]
      simp [ps, margPrefixLE_eq_map, margPrefixLT_eq_map, PMF.map_comp, Function.comp_def]
    rw [h1, h2]
  rw [heq]; exact divStepA_nonneg ps y m i

/-- Binary Pinsker inequality: for `u, v ∈ (0, 1)`,
`(u - v)^2 ≤ u * logb 2 (u / v) + (1 - u) * logb 2 ((1 - u) / (1 - v))`. -/
theorem binary_pinsker_sq_le {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) :
    (u - v) ^ 2 ≤ u * Real.logb 2 (u / v) + (1 - u) * Real.logb 2 ((1 - u) / (1 - v)) := by
  let a : PMF Bool := PMF.ofFintype
    (fun b => if b then ENNReal.ofReal u else ENNReal.ofReal (1 - u))
    (by rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add hu0.le (by linarith), add_sub_cancel, ENNReal.ofReal_one])
  let b : PMF Bool := PMF.ofFintype
    (fun x => if x then ENNReal.ofReal v else ENNReal.ofReal (1 - v))
    (by rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add hv0.le (by linarith), add_sub_cancel, ENNReal.ofReal_one])
  have hsub : a.support ⊆ b.support := fun x _ => by
    rw [PMF.mem_support_iff, PMF.ofFintype_apply]
    cases x <;> simp [ENNReal.ofReal_eq_zero] <;> linarith
  have hpinsker := pinsker_l1_bits hsub
  have hkl_nn := klDivBits_nonneg hsub
  have hl1 : l1Dist a b / 2 = |u - v| := by
    simp_rw [l1Dist_eq_sum]
    rw [Fintype.sum_bool]
    simp only [a, b, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true,
      ENNReal.toReal_ofReal hu0.le, ENNReal.toReal_ofReal hv0.le,
      ENNReal.toReal_ofReal (show 0 ≤ 1 - u by linarith),
      ENNReal.toReal_ofReal (show 0 ≤ 1 - v by linarith)]
    have hsub_eq : (1 - u) - (1 - v) = -(u - v) := by ring
    rw [hsub_eq, abs_neg]; ring
  have hkl : klDivBits a b =
      u * Real.logb 2 (u / v) + (1 - u) * Real.logb 2 ((1 - u) / (1 - v)) := by
    simp_rw [klDivBits_eq_sum]
    rw [Fintype.sum_bool]
    simp only [a, b, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true,
      ENNReal.toReal_ofReal hu0.le, ENNReal.toReal_ofReal hv0.le,
      ENNReal.toReal_ofReal (show 0 ≤ 1 - u by linarith),
      ENNReal.toReal_ofReal (show 0 ≤ 1 - v by linarith)]
  rw [hl1] at hpinsker
  have hsq : |u - v| ^ 2 ≤ (Real.sqrt (klDivBits a b)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hpinsker 2
  rw [sq_abs, Real.sq_sqrt hkl_nn, hkl] at hsq
  exact hsq

omit [Fintype X] [Fintype Y] in
/-- Smooth lower bound on the marginal conditional probability `condMsgGivenPrefix`. -/
theorem condMsgGivenPrefix_ge_of_smooth [Finite X] [Finite Y] {C : ℕ} {M : Fin (C + 1) → Type}
    [∀ j, Finite (M j)] {p : PMF (X × Y × Transcript M)}
    {β : ℝ} (_hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    {x : X} {y : Y} {m : Transcript M} (hmem : (x, y, m) ∈ p.support)
    {i : Fin (C + 1)} (hi : 1 < i.val) (v : M i) :
    1 / 2 - β ≤ condMsgGivenPrefix p i (Function.update m i v) := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := fun j => Fintype.ofFinite (M j)
  have hpre_eq : prefixLT (Function.update m i v) i = prefixLT m i := by
    funext k; simp [prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt k.2)]
  have hpre_pos : 0 < (margPrefixLT p i (prefixLT m i)).toReal := by
    rw [margPrefixLT_eq_map, PMF.map_apply_toReal]
    exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem)
      ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
        (Finset.mem_univ (x, y, m))).trans' (by simp))
  have hxy_ge : ∀ x' y', (1 / 2 - β) * (margXYPrefixLT p i (x', y', prefixLT m i)).toReal ≤
      (margXYPrefixLE p i (x', y', prefixLE (Function.update m i v) i)).toReal := by
    intro x' y'
    by_cases h0 : (margXYPrefixLT p i (x', y', prefixLT m i)).toReal = 0
    · rw [h0, mul_zero]; exact ENNReal.toReal_nonneg
    · have hpos' : 0 < (margXYPrefixLT p i (x', y', prefixLT m i)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have hex : ∃ m'', (x', y', m'') ∈ p.support ∧ prefixLT m'' i = prefixLT m i := by
        by_contra hall; push Not at hall
        have hz : (margXYPrefixLT p i (x', y', prefixLT m i)).toReal = 0 := by
          rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal]
          refine Finset.sum_eq_zero fun ⟨ux, uy, um⟩ _ => ?_
          split_ifs with h'
          · rw [(p.apply_eq_zero_iff _).mpr (by
              intro hsup; simp only [Prod.mk.injEq] at h'
              rw [← h'.1, ← h'.2.1] at hsup; exact hall um hsup h'.2.2.symm), ENNReal.toReal_zero]
          · rfl
        linarith
      obtain ⟨m'', hsup, hlt_m''⟩ := hex
      by_cases hmv : m'' i = v
      · have hle_eq : prefixLE m'' i = prefixLE (Function.update m i v) i := by
          funext k; rcases k with ⟨k1, hk1⟩; dsimp only [prefixLE_apply]
          by_cases hk : k1 = i
          · subst hk; simp [hmv]
          · have hlt : k1.val < i.val := by
              have : k1.val ≠ i.val := fun h => hk (Fin.ext h); omega
            simpa [prefixLT_apply, Function.update_of_ne hk] using congrFun hlt_m'' ⟨k1, hlt⟩
        have hsm' := hsm.2 x' y' m'' i hi hsup; rw [abs_le] at hsm'
        have h1 : 1 / 2 - β ≤ condMsgGivenXY p i x' y' m'' := by linarith
        simp_rw [condMsgGivenXY_eq_div] at h1; rw [hle_eq,
          hlt_m''] at h1; exact (le_div_iff₀ hpos').mp h1
      · have hsum2 : (margXYPrefixLE p i (x', y', prefixLE m'' i)).toReal +
            (margXYPrefixLE p i (x', y', prefixLE (Function.update m i v) i)).toReal =
            (margXYPrefixLT p i (x', y', prefixLT m i)).toReal := by
          have hbi : ∀ w : M i, w = m'' i ∨ w = v := by
            let eB : M i ≃ Bool := Equiv.cast (hsm.1 i hi)
            intro w
            have h3 : eB w = eB (m'' i) ∨ eB w = eB v ∨ eB (m'' i) = eB v := by
              cases eB w <;> cases eB (m'' i) <;> cases eB v <;> decide
            rcases h3 with h | h | h
            · exact Or.inl (eB.injective h)
            · exact Or.inr (eB.injective h)
            · exact absurd (eB.injective h) hmv
          simp_rw [margXYPrefixLE_eq_map, margXYPrefixLT_eq_map, PMF.map_apply_toReal]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : (x', y', prefixLT m i) = (u.1, u.2.1, prefixLT u.2.2 i)
          · simp only [hu, ↓reduceIte]
            rcases hbi (u.2.2 i) with hu1 | hu2
            · have h1 : (x', y', prefixLE m'' i) = (u.1, u.2.1, prefixLE u.2.2 i) := by
                simp only [Prod.mk.injEq] at hu ⊢; refine ⟨hu.1, hu.2.1, funext fun k => ?_⟩
                rcases k with ⟨k1, hk1⟩; dsimp only [prefixLE_apply]
                by_cases hk : k1 = i
                · subst hk; simp [hu1]
                · have hlt : k1.val < i.val := by
                    have : k1.val ≠ i.val := fun h => hk (Fin.ext h); omega
                  have ha := congrFun hlt_m'' ⟨k1, hlt⟩; have hb := congrFun hu.2.2 ⟨k1, hlt⟩
                  simpa [prefixLT_apply] using ha.trans hb
              have h2 : (x', y', prefixLE (Function.update m i v) i) ≠
                  (u.1, u.2.1, prefixLE u.2.2 i) := by
                intro hc; have := congrFun (congrArg (fun z => z.2.2) hc) ⟨i, le_rfl⟩
                exact hmv (by simpa [prefixLE_apply, hu1] using this.symm)
              simp [h1, h2]
            · have h2 : (x', y', prefixLE (Function.update m i v) i) =
                  (u.1, u.2.1, prefixLE u.2.2 i) := by
                simp only [Prod.mk.injEq] at hu ⊢; refine ⟨hu.1, hu.2.1, funext fun k => ?_⟩
                rcases k with ⟨k1, hk1⟩; dsimp only [prefixLE_apply]
                by_cases hk : k1 = i
                · subst hk; simp [hu2]
                · have hlt : k1.val < i.val := by
                    have : k1.val ≠ i.val := fun h => hk (Fin.ext h); omega
                  simpa [prefixLT_apply, Function.update_of_ne hk] using congrFun hu.2.2 ⟨k1, hlt⟩
              have h1 : (x', y', prefixLE m'' i) ≠ (u.1, u.2.1, prefixLE u.2.2 i) := by
                intro hc; have := congrFun (congrArg (fun z => z.2.2) hc) ⟨i, le_rfl⟩
                exact hmv (by simpa [prefixLE_apply, hu2] using this)
              simp [h1, h2]
          · have h1 : (x', y', prefixLE m'' i) ≠ (u.1, u.2.1, prefixLE u.2.2 i) := fun hc => hu (by
              simp only [Prod.mk.injEq] at hc ⊢; refine ⟨hc.1, hc.2.1, funext fun k => ?_⟩
              have ha := congrFun hlt_m'' k; have hb := congrFun hc.2.2 ⟨k.1, le_of_lt k.2⟩
              simpa [prefixLE_apply, prefixLT_apply] using ha.symm.trans hb)
            have h2 : (x', y', prefixLE (Function.update m i v) i) ≠
                (u.1, u.2.1, prefixLE u.2.2 i) := fun hc => hu (by
              simp only [Prod.mk.injEq] at hc ⊢
              exact ⟨hc.1, hc.2.1, funext fun k => by
                have := congrFun hc.2.2 ⟨k.1, le_of_lt k.2⟩
                simpa [prefixLE_apply, prefixLT_apply,
                  Function.update_of_ne (Fin.ne_of_lt k.2)] using this⟩)
            simp [hu, h1, h2]
        have hsm' := hsm.2 x' y' m'' i hi hsup; rw [abs_le] at hsm'
        have h1 : condMsgGivenXY p i x' y' m'' ≤ 1 / 2 + β := by linarith
        simp_rw [condMsgGivenXY_eq_div] at h1; rw [hlt_m''] at h1
        linarith [(div_le_iff₀ hpos').mp h1]
  have hsum_all : (1 / 2 - β) * (margPrefixLT p i (prefixLT m i)).toReal ≤
      (margPrefixLE p i (prefixLE (Function.update m i v) i)).toReal := by
    have hL : (margPrefixLT p i (prefixLT m i)).toReal =
        ∑ x' : X, ∑ y' : Y, (margXYPrefixLT p i (x', y', prefixLT m i)).toReal := by
      trans ∑ xy : X × Y, (margXYPrefixLT p i (xy.1, xy.2, prefixLT m i)).toReal
      · simp_rw [margPrefixLT_eq_map, margXYPrefixLT_eq_map, PMF.map_apply_toReal]
        symm; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (u.1, u.2.1)]
        · by_cases h : prefixLT m i = prefixLT u.2.2 i <;> simp [h]
        · intro xy _ hxy; split_ifs with h'
          · exfalso; apply hxy; simp only [Prod.mk.injEq] at h'
            exact Prod.ext h'.1 h'.2.1
          · rfl
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · exact Fintype.sum_prod_type fun xy : X × Y =>
          (margXYPrefixLT p i (xy.1, xy.2, prefixLT m i)).toReal
    have hR : (margPrefixLE p i (prefixLE (Function.update m i v) i)).toReal =
        ∑ x' : X, ∑ y' : Y, (margXYPrefixLE p i (x', y',
          prefixLE (Function.update m i v) i)).toReal := by
      trans ∑ xy : X × Y, (margXYPrefixLE p i (xy.1, xy.2,
          prefixLE (Function.update m i v) i)).toReal
      · simp_rw [margPrefixLE_eq_map, margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        symm; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (u.1, u.2.1)]
        · by_cases h : prefixLE (Function.update m i v) i = prefixLE u.2.2 i <;> simp [h]
        · intro xy _ hxy; split_ifs with h'
          · exfalso; apply hxy; simp only [Prod.mk.injEq] at h'
            exact Prod.ext h'.1 h'.2.1
          · rfl
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · exact Fintype.sum_prod_type fun xy : X × Y =>
          (margXYPrefixLE p i (xy.1, xy.2, prefixLE (Function.update m i v) i)).toReal
    rw [hL, hR, Finset.mul_sum]; refine Finset.sum_le_sum fun x' _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y' _ => hxy_ge x' y'
  simp_rw [condMsgGivenPrefix_eq_div]; rw [hpre_eq, le_div_iff₀ hpre_pos]; exact hsum_all

omit [Fintype X] [Fintype Y] in
/-- Step bound (`eqn:smoothness`): for a `β`-smooth (`0 < β ≤ 1/4`) protocol, every divergence
increment `divStepA` and `divStepB` at `i > 1` is at most `12 * β`. -/
theorem divStepA_le_of_smooth [Finite X] [Finite Y] {C : ℕ} {M : Fin (C + 1) → Type}
    [∀ j, Fintype (M j)] {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    {x : X} {y : Y} {m : Transcript M} (hmem : (x, y, m) ∈ p.support)
    {i : Fin (C + 1)} (hi : 1 < i.val) (hodd : i.val % 2 = 1) :
    divStepA p x m i ≤ 12 * β := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y
  have hlog_bound : Real.logb 2 ((1 / 2 + β) / (1 / 2 - β)) ≤ 12 * β :=
    logb_smooth_ratio_le hβ0 hβ1
  have hu_le : ∀ v : M i, condMsgGivenX p i x (Function.update m i v) ≤ 1 / 2 + β := by
    intro v
    by_cases h0 : condMsgGivenX p i x (Function.update m i v) = 0
    · rw [h0]; linarith
    · have hnum_pos : 0 < (margXPrefixLE p i (x, prefixLE (Function.update m i v) i)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (fun h => h0 (by
          simp_rw [condMsgGivenX_eq_div]; rw [← h, zero_div]))
      have hex : ∃ y' m'', (x, y', m'') ∈ p.support ∧
          prefixLE m'' i = prefixLE (Function.update m i v) i := by
        by_contra hall; push Not at hall
        have hzero : (margXPrefixLE p i (x, prefixLE (Function.update m i v) i)).toReal = 0 := by
          rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
          refine Finset.sum_eq_zero fun ⟨ux, uy, um⟩ _ => ?_
          split_ifs with h'
          · rw [(p.apply_eq_zero_iff _).mpr (by
              intro hsup; simp only [Prod.mk.injEq] at h'
              rw [← h'.1] at hsup; exact hall uy um hsup h'.2.symm), ENNReal.toReal_zero]
          · rfl
        linarith
      obtain ⟨y', m'', hsup, hpeq⟩ := hex
      have hsm' := hsm.2 x y' m'' i hi hsup
      rw [hp.condMsgGivenXY_eq (by omega) hsup] at hsm'
      simp only [hodd, ↓reduceIte] at hsm'
      have hce : condMsgGivenX p i x m'' = condMsgGivenX p i x (Function.update m i v) := by
        simp_rw [condMsgGivenX_eq_div]; rw [hpeq]
        have hlt : prefixLT m'' i = prefixLT (Function.update m i v) i :=
          funext fun k => congrFun hpeq ⟨k.1, le_of_lt k.2⟩
        rw [hlt]
      rw [hce, abs_le] at hsm'; linarith
  have hw_ge : ∀ v : M i, condMsgGivenX p i x (Function.update m i v) ≠ 0 →
      1 / 2 - β ≤ condMsgGivenPrefix p i (Function.update m i v) := fun v _ =>
    condMsgGivenPrefix_ge_of_smooth hβ1 hsm hmem hi v
  unfold divStepA
  have hsum_u : ∑ v : M i, condMsgGivenX p i x (Function.update m i v) ≤ 1 := by
    have hden_pos : 0 < (margXPrefixLT p i (x, prefixLT m i)).toReal := by
      rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
      exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem)
        ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp))
    exact (sum_condMsgGivenX_eq_one p x m i hden_pos).le
  calc
    _ ≤ ∑ v : M i, condMsgGivenX p i x (Function.update m i v) * Real.logb 2 ((1 / 2 +
          β) / (1 / 2 - β)) := by
      refine Finset.sum_le_sum fun v _ => ?_
      dsimp only
      split_ifs with h0
      · exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (Real.logb_nonneg (by norm_num) (by rw [one_le_div (by linarith)]; linarith))
      · push Not at h0
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        exact Real.logb_le_logb_of_le (by norm_num)
          (div_pos (lt_of_le_of_ne (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Ne.symm h0.1))
            (lt_of_le_of_ne (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Ne.symm h0.2)))
          (div_le_div₀ (by linarith) (hu_le v) (by linarith) (hw_ge v h0.1))
    _ = (∑ v : M i, condMsgGivenX p i x (Function.update m i v)) * Real.logb 2 ((1 / 2 +
          β) / (1 / 2 - β)) := by
        rw [← Finset.sum_mul]
    _ ≤ 1 * (12 * β) := mul_le_mul hsum_u hlog_bound
        (Real.logb_nonneg (by norm_num) (by rw [one_le_div (by linarith)]; linarith)) zero_le_one
    _ = 12 * β := one_mul _

omit [Fintype X] [Fintype Y] in
theorem divStepB_le_of_smooth [Finite X] [Finite Y] {C : ℕ} {M : Fin (C + 1) → Type}
    [∀ j, Fintype (M j)] {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    {x : X} {y : Y} {m : Transcript M} (hmem : (x, y, m) ∈ p.support)
    {i : Fin (C + 1)} (hi : 1 < i.val) (hev : i.val % 2 = 0) :
    divStepB p y m i ≤ 12 * β := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y
  have hlog_bound : Real.logb 2 ((1 / 2 + β) / (1 / 2 - β)) ≤ 12 * β :=
    logb_smooth_ratio_le hβ0 hβ1
  have hu_le : ∀ v : M i, condMsgGivenY p i y (Function.update m i v) ≤ 1 / 2 + β := by
    intro v
    by_cases h0 : condMsgGivenY p i y (Function.update m i v) = 0
    · rw [h0]; linarith
    · have hnum_pos : 0 < (margYPrefixLE p i (y, prefixLE (Function.update m i v) i)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (fun h => h0 (by
          simp_rw [condMsgGivenY_eq_div]; rw [← h, zero_div]))
      have hex : ∃ x' m'', (x', y, m'') ∈ p.support ∧
          prefixLE m'' i = prefixLE (Function.update m i v) i := by
        by_contra hall; push Not at hall
        have hzero : (margYPrefixLE p i (y, prefixLE (Function.update m i v) i)).toReal = 0 := by
          rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
          refine Finset.sum_eq_zero fun ⟨ux, uy, um⟩ _ => ?_
          split_ifs with h'
          · rw [(p.apply_eq_zero_iff _).mpr (by
              intro hsup; simp only [Prod.mk.injEq] at h'
              rw [← h'.1] at hsup; exact hall ux um hsup h'.2.symm), ENNReal.toReal_zero]
          · rfl
        linarith
      obtain ⟨x', m'', hsup, hpeq⟩ := hex
      have hsm' := hsm.2 x' y m'' i hi hsup
      rw [hp.condMsgGivenXY_eq (by omega) hsup] at hsm'
      have hodd_f : i.val % 2 ≠ 1 := by omega
      simp only [hodd_f, ↓reduceIte] at hsm'
      have hce : condMsgGivenY p i y m'' = condMsgGivenY p i y (Function.update m i v) := by
        simp_rw [condMsgGivenY_eq_div]; rw [hpeq]
        have hlt : prefixLT m'' i = prefixLT (Function.update m i v) i :=
          funext fun k => congrFun hpeq ⟨k.1, le_of_lt k.2⟩
        rw [hlt]
      rw [hce, abs_le] at hsm'; linarith
  have hw_ge : ∀ v : M i, condMsgGivenY p i y (Function.update m i v) ≠ 0 →
      1 / 2 - β ≤ condMsgGivenPrefix p i (Function.update m i v) := fun v _ =>
    condMsgGivenPrefix_ge_of_smooth hβ1 hsm hmem hi v
  unfold divStepB
  have hsum_u : ∑ v : M i, condMsgGivenY p i y (Function.update m i v) ≤ 1 := by
    have hden_pos : 0 < (margYPrefixLT p i (y, prefixLT m i)).toReal := by
      rw [margYPrefixLT_eq_map, PMF.map_apply_toReal]
      exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem)
        ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp))
    exact sum_condMsgGivenY_le_one p y m i hden_pos
  calc
    _ ≤ ∑ v : M i, condMsgGivenY p i y (Function.update m i v) * Real.logb 2 ((1 / 2 +
          β) / (1 / 2 - β)) := by
      refine Finset.sum_le_sum fun v _ => ?_
      dsimp only
      split_ifs with h0
      · exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (Real.logb_nonneg (by norm_num) (by rw [one_le_div (by linarith)]; linarith))
      · push Not at h0
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        exact Real.logb_le_logb_of_le (by norm_num)
          (div_pos (lt_of_le_of_ne (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Ne.symm h0.1))
            (lt_of_le_of_ne (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Ne.symm h0.2)))
          (div_le_div₀ (by linarith) (hu_le v) (by linarith) (hw_ge v h0.1))
    _ = (∑ v : M i, condMsgGivenY p i y (Function.update m i v)) * Real.logb 2 ((1 / 2 +
          β) / (1 / 2 - β)) := by
        rw [← Finset.sum_mul]
    _ ≤ 1 * (12 * β) := mul_le_mul hsum_u hlog_bound
        (Real.logb_nonneg (by norm_num) (by rw [one_le_div (by linarith)]; linarith)) zero_le_one
    _ = 12 * β := one_mul _

end DivConcentrateDefs

section DivConcentrateDefsAPI

theorem divStepA_eq {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (m : Transcript M) (i : Fin (C + 1)) :
    divStepA p x m i = ∑ v : M i,
      let m' : Transcript M := Function.update m i v
      let u := condMsgGivenX p i x m'
      let w := condMsgGivenPrefix p i m'
      if u = 0 ∨ w = 0 then 0 else u * Real.logb 2 (u / w) := rfl

theorem divStepB_eq {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (y : Y) (m : Transcript M) (i : Fin (C + 1)) :
    divStepB p y m i = ∑ v : M i,
      let m' : Transcript M := Function.update m i v
      let u := condMsgGivenY p i y m'
      let w := condMsgGivenPrefix p i m'
      if u = 0 ∨ w = 0 then 0 else u * Real.logb 2 (u / w) := rfl

theorem divCostA_eq {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (m : Transcript M) (j : ℕ) :
    divCostA p x m j =
      ∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ j ∧ i.val % 2 = 1 then divStepA p x m i else 0 :=
  rfl

theorem divCostB_eq {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (y : Y) (m : Transcript M) (j : ℕ) :
    divCostB p y m j =
      ∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ j ∧ i.val % 2 = 0 then divStepB p y m i else 0 :=
  rfl

theorem divCost_eq {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (y : Y) (m : Transcript M) (j : ℕ) :
    divCost p x y m j = divCostA p x m j + divCostB p y m j := rfl

theorem mem_badFrontier {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} {r : X → Y → Transcript M → ℕ} {α : ℝ}
    {t : X × Y × Transcript M} :
    t ∈ badFrontier p r α ↔
      α ≤ |(∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 then
          Real.logb 2 (condMsgGivenXY p i t.1 t.2.1 t.2.2 / condMsgGivenPrefix p i t.2.2) else 0) -
          divCost p t.1 t.2.1 t.2.2 (r t.1 t.2.1 t.2.2)| := Iff.rfl

theorem mem_badFrontierA {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} {r : X → Y → Transcript M → ℕ} {α : ℝ}
    {t : X × Y × Transcript M} :
    t ∈ badFrontierA p r α ↔
      α ≤ |(∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ i.val % 2 = 1 then
          Real.logb 2 (condMsgGivenXY p i t.1 t.2.1 t.2.2 / condMsgGivenPrefix p i t.2.2) else 0) -
          divCostA p t.1 t.2.2 (r t.1 t.2.1 t.2.2)| := Iff.rfl

theorem mem_badFrontierB {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} {r : X → Y → Transcript M → ℕ} {α : ℝ}
    {t : X × Y × Transcript M} :
    t ∈ badFrontierB p r α ↔
      α ≤ |(∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ i.val % 2 = 0 then
          Real.logb 2 (condMsgGivenXY p i t.1 t.2.1 t.2.2 / condMsgGivenPrefix p i t.2.2) else 0) -
          divCostB p t.2.1 t.2.2 (r t.1 t.2.1 t.2.2)| := Iff.rfl

end DivConcentrateDefsAPI

end Papers.arxiv_2312_03076
