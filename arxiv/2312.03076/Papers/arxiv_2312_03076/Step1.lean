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
public import Papers.arxiv_2312_03076.Trimming
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marginal Information of Efficient Protocols: Marginal Information of Efficient Protocols

This module formalizes Section 3 (`reduction-comm.tex`) and Theorem 1.6 (`main.tex:142-145`) of
Iyer and Rao, *XOR Lemmas for Communication via Marginal Information* (arXiv:2312.03076):

* `claim_info_rect_bounds` (`claim:info-rect-bounds`, `reduction-comm.tex:9-17`): bounds on
  density ratios and conditional advantage inside a trimmed maximizing subrectangle.
* `thm_construct_rect_dist` (`thm:construct-rect-dist`, `main.tex:142-145`): bounding the
  marginal information of a $C$-bit communication protocol.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Step 1: Marginal information of efficient protocols (`reduction-comm.tex`) -/

section Step1

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Claim (`claim:info-rect-bounds`, `reduction-comm.tex:9-17`)**:
Let $p(xym)$ be a protocol distribution with communication bound $C$, and let $R$ be a rectangular
set maximizing $p(R)^\delta \cdot \mathbb{E}_{p(m \mid R)}|\mathbb{E}_{p(xy \mid mR)}[(-1)^f]|$
with $p(R) > 0$ (where $\delta = 1/15$). Then there exists a rectangular set $T \subseteq R$ with
$p(T \mid R) \ge 1/4$ such that for all $(x, y, m) \in T \cap \mathrm{supp}(p)$,
1. $p(xym \mid T) / p(xym) \le 4 / p(R)$,
2. $p(x \mid ym T) / p(x \mid y) \le 96 \cdot 2^C / p(R)^2$ and
   $p(y \mid xm T) / p(y \mid x) \le 96 \cdot 2^C / p(R)^2$,
3. $\mathbb{E}_{p(m \mid T)}|\mathbb{E}_{p(xy \mid mT)}[(-1)^f]| \ge
   \frac{164 / 225}{p(R)^\delta} \cdot \mathbb{E}_{p(m)}|\mathbb{E}_{p(xy \mid m)}[(-1)^f]|$. -/
theorem claim_info_rect_bounds {r C : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p) (hC : ProtocolCommBound p C)
    (f : X → Y → Bool) {R : Set (X × Y × Transcript M)} (hR_rect : IsRectangularSet R)
    (hR_max : ∀ Q : Set (X × Y × Transcript M), IsRectangularSet Q →
      rectAdvObjective p f deltaConst Q ≤ rectAdvObjective p f deltaConst R)
    (hR_ne : ∃ t ∈ R, t ∈ p.support) :
    ∃ (T : Set (X × Y × Transcript M)) (hT_ne : ∃ t ∈ T, t ∈ p.support),
      IsRectangularSet T ∧ T ⊆ R ∧
      (1 / 4 : ℝ) ≤ (p.toOuterMeasure T).toReal / (p.toOuterMeasure R).toReal ∧
      (∀ x y m, (x, y, m) ∈ T → (x, y, m) ∈ p.support →
        ((p.filter T hT_ne (x, y, m)).toReal / (p (x, y, m)).toReal ≤
          4 / (p.toOuterMeasure R).toReal) ∧
        (condXGivenYM (p.filter T hT_ne) x y m / condXGivenY (margXY p) x y ≤
          96 * (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal ^ 2) ∧
        (condYGivenXM (p.filter T hT_ne) x y m / condYGivenX (margXY p) x y ≤
          96 * (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal ^ 2)) ∧
      ((164 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) * expectedCondAdv p f ≤
        expectedCondAdv (p.filter T hT_ne) f := by
  classical
  have hpR_pos : 0 < (p.toOuterMeasure R).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff p R).mpr hR_ne
  -- Helper: `∑_{m : margM p m ≠ 0} p(m₀) ≤ 2 ^ C` from `ProtocolCommBound p C`.
  have hsum_m0_supp : (∑ m : Transcript M,
      if (margM p m).toReal = 0 then 0 else (margM0 p (m 0)).toReal) ≤ (2 : ℝ) ^ C := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Transcript M => m 0)
      (fun _ _ => Finset.mem_univ _)]
    calc
      ∑ m0 : M 0, ∑ m ∈ Finset.univ.filter (fun m : Transcript M => m 0 = m0),
          (if (margM p m).toReal = 0 then 0 else (margM0 p (m 0)).toReal)
        = ∑ m0 : M 0,
            ((Finset.univ.filter fun m : Transcript M => m 0 = m0 ∧
              (margM p m).toReal ≠ 0).card : ℝ) *
              (margM0 p m0).toReal := by
          refine Finset.sum_congr rfl fun m0 _ => ?_
          have hfilt : (Finset.univ.filter fun m : Transcript M => m 0 = m0).filter
              (fun m => (margM p m).toReal ≠ 0) =
              Finset.univ.filter (fun m : Transcript M => m 0 = m0 ∧ (margM p m).toReal ≠ 0) := by
            ext m; simp
          have hcongr : ∑ m ∈ (Finset.univ.filter fun m : Transcript M => m 0 = m0),
              (if (margM p m).toReal = 0 then 0 else (margM0 p (m 0)).toReal) =
              ∑ m ∈ (Finset.univ.filter fun m : Transcript M => m 0 = m0 ∧ (margM p m).toReal ≠ 0),
                (margM0 p m0).toReal := by
            symm
            rw [← hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm0 := (Finset.mem_filter.mp hm).2
            by_cases h0 : (margM p m).toReal = 0 <;> simp [h0, hm0]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m0 : M 0, (2 : ℝ) ^ C * (margM0 p m0).toReal := by
          refine Finset.sum_le_sum fun m0 _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
          exact_mod_cast hC m0
      _ = (2 : ℝ) ^ C * ∑ m0 : M 0, (margM0 p m0).toReal := by rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ C := by rw [PMF.sum_toReal, mul_one]
  -- Define G = {xym ∈ R : p(m₀)/p(m|y) ≤ 4*2^C/p(R) and p(m₀)/p(m|x) ≤ 4*2^C/p(R)}
  let pR := p.filter R hR_ne
  -- Helper: p(m | y) = p(ym) / p(y), and p(m₀) * p(y) / p(ym) has expectation ≤ 2^C / p(R)
  have hexpY : ∑ y : Y, ∑ m : Transcript M,
      (if (margYM p (y, m)).toReal = 0 then 0 else
        (margYM pR (y, m)).toReal * ((margM0 p (m 0)).toReal * (margY p y).toReal /
          (margYM p (y, m)).toReal)) ≤ (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal := by
    have hterm_le : ∀ y m,
        (if (margYM p (y, m)).toReal = 0 then 0 else
          (margYM pR (y, m)).toReal * ((margM0 p (m 0)).toReal * (margY p y).toReal /
            (margYM p (y, m)).toReal)) ≤
        (1 / (p.toOuterMeasure R).toReal) *
          ((if (margM p m).toReal =
            0 then 0 else (margM0 p (m 0)).toReal) * (margY p y).toReal) := by
      intro y m
      by_cases h0 : (margYM p (y, m)).toReal = 0
      · simp only [h0, ↓reduceIte]
        split_ifs <;> positivity
      · by_cases hm0 : (margM p m).toReal = 0
        · exfalso
          have hle : (margYM p (y, m)).toReal ≤ (margM p m).toReal := by
            rw [margYM_apply_toReal, margM_apply_toReal]
            exact Finset.sum_le_sum fun x _ =>
              Finset.single_le_sum (f := fun b : Y => (p (x, b, m)).toReal)
                (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y)
          exact h0 (le_antisymm (hm0 ▸ hle) ENNReal.toReal_nonneg)
        · simp only [h0, hm0, ↓reduceIte]
          have hle : (margYM pR (y, m)).toReal ≤
              (margYM p (y, m)).toReal / (p.toOuterMeasure R).toReal := by
            rw [margYM_apply_toReal, margYM_apply_toReal, Finset.sum_div]
            refine Finset.sum_le_sum fun x _ => ?_
            rw [PMF.filter_apply_toReal p R hR_ne]
            split_ifs <;> [exact le_rfl; exact div_nonneg ENNReal.toReal_nonneg hpR_pos.le]
          have hpos : 0 < (margYM p (y, m)).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
          have hnn : 0 ≤ (margM0 p (m 0)).toReal * (margY p y).toReal / (margYM p (y, m)).toReal :=
            by positivity
          calc
            (margYM pR (y, m)).toReal * ((margM0 p (m 0)).toReal * (margY p y).toReal /
                (margYM p (y, m)).toReal)
              ≤ ((margYM p (y, m)).toReal / (p.toOuterMeasure R).toReal) *
                ((margM0 p (m 0)).toReal * (margY p y).toReal / (margYM p (y, m)).toReal) :=
                mul_le_mul_of_nonneg_right hle hnn
            _ = (1 / (p.toOuterMeasure R).toReal) * ((margM0 p (m 0)).toReal * (margY p y).toReal)
              := by
                field_simp [hpos.ne', hpR_pos.ne']
    calc
      ∑ y : Y, ∑ m : Transcript M,
          (if (margYM p (y, m)).toReal = 0 then 0 else
            (margYM pR (y, m)).toReal * ((margM0 p (m 0)).toReal * (margY p y).toReal /
              (margYM p (y, m)).toReal))
        ≤ ∑ y : Y, ∑ m : Transcript M,
            (1 / (p.toOuterMeasure R).toReal) *
              ((if (margM p m).toReal =
                0 then 0 else (margM0 p (m 0)).toReal) * (margY p y).toReal) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun m _ => hterm_le y m
      _ = (1 / (p.toOuterMeasure R).toReal) *
            ((∑ y : Y, (margY p y).toReal) *
              (∑ m : Transcript M, if (margM p m).toReal =
                0 then 0 else (margM0 p (m 0)).toReal)) := by
          simp_rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = (1 / (p.toOuterMeasure R).toReal) *
            (∑ m : Transcript M, if (margM p m).toReal =
              0 then 0 else (margM0 p (m 0)).toReal) := by
          rw [PMF.sum_toReal, one_mul]
      _ ≤ (1 / (p.toOuterMeasure R).toReal) * (2 : ℝ) ^ C :=
          mul_le_mul_of_nonneg_left hsum_m0_supp (by positivity)
      _ = (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal := by ring
  have hexpX : ∑ x : X, ∑ m : Transcript M,
      (if (margXM p (x, m)).toReal = 0 then 0 else
        (margXM pR (x, m)).toReal * ((margM0 p (m 0)).toReal * (margX p x).toReal /
          (margXM p (x, m)).toReal)) ≤ (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal := by
    have hterm_le : ∀ x m,
        (if (margXM p (x, m)).toReal = 0 then 0 else
          (margXM pR (x, m)).toReal * ((margM0 p (m 0)).toReal * (margX p x).toReal /
            (margXM p (x, m)).toReal)) ≤
        (1 / (p.toOuterMeasure R).toReal) *
          ((if (margM p m).toReal =
            0 then 0 else (margM0 p (m 0)).toReal) * (margX p x).toReal) := by
      intro x m
      by_cases h0 : (margXM p (x, m)).toReal = 0
      · simp only [h0, ↓reduceIte]
        split_ifs <;> positivity
      · by_cases hm0 : (margM p m).toReal = 0
        · exfalso
          have hle : (margXM p (x, m)).toReal ≤ (margM p m).toReal := by
            rw [margXM_apply_toReal, margM_apply_toReal]
            exact Finset.single_le_sum
              (f := fun a : X => ∑ y : Y, (p (a, y, m)).toReal)
              (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
              (Finset.mem_univ x)
          exact h0 (le_antisymm (hm0 ▸ hle) ENNReal.toReal_nonneg)
        · simp only [h0, hm0, ↓reduceIte]
          have hle : (margXM pR (x, m)).toReal ≤
              (margXM p (x, m)).toReal / (p.toOuterMeasure R).toReal := by
            rw [margXM_apply_toReal, margXM_apply_toReal, Finset.sum_div]
            refine Finset.sum_le_sum fun y _ => ?_
            rw [PMF.filter_apply_toReal p R hR_ne]
            split_ifs <;> [exact le_rfl; exact div_nonneg ENNReal.toReal_nonneg hpR_pos.le]
          have hpos : 0 < (margXM p (x, m)).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
          have hnn : 0 ≤ (margM0 p (m 0)).toReal * (margX p x).toReal / (margXM p (x, m)).toReal :=
            by positivity
          calc
            (margXM pR (x, m)).toReal * ((margM0 p (m 0)).toReal * (margX p x).toReal /
                (margXM p (x, m)).toReal)
              ≤ ((margXM p (x, m)).toReal / (p.toOuterMeasure R).toReal) *
                ((margM0 p (m 0)).toReal * (margX p x).toReal / (margXM p (x, m)).toReal) :=
                mul_le_mul_of_nonneg_right hle hnn
            _ = (1 / (p.toOuterMeasure R).toReal) * ((margM0 p (m 0)).toReal * (margX p x).toReal)
              := by
                field_simp [hpos.ne', hpR_pos.ne']
    calc
      ∑ x : X, ∑ m : Transcript M,
          (if (margXM p (x, m)).toReal = 0 then 0 else
            (margXM pR (x, m)).toReal * ((margM0 p (m 0)).toReal * (margX p x).toReal /
              (margXM p (x, m)).toReal))
        ≤ ∑ x : X, ∑ m : Transcript M,
            (1 / (p.toOuterMeasure R).toReal) *
              ((if (margM p m).toReal =
                0 then 0 else (margM0 p (m 0)).toReal) * (margX p x).toReal) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ => hterm_le x m
      _ = (1 / (p.toOuterMeasure R).toReal) *
            ((∑ x : X, (margX p x).toReal) *
              (∑ m : Transcript M, if (margM p m).toReal =
                0 then 0 else (margM0 p (m 0)).toReal)) := by
          simp_rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = (1 / (p.toOuterMeasure R).toReal) *
            (∑ m : Transcript M, if (margM p m).toReal =
              0 then 0 else (margM0 p (m 0)).toReal) := by
          rw [PMF.sum_toReal, one_mul]
      _ ≤ (1 / (p.toOuterMeasure R).toReal) * (2 : ℝ) ^ C :=
          mul_le_mul_of_nonneg_left hsum_m0_supp (by positivity)
      _ = (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal := by ring
  -- Define rectangular set G ⊆ R via the two Markov thresholds
  set thr : ℝ := 4 * (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal
  have hthr_pos : 0 < thr := by positivity
  let GA : Set (X × Transcript M) :=
    { xm | (margM0 p (xm.2 0)).toReal * (margX p xm.1).toReal ≤ thr * (margXM p xm).toReal }
  let GB : Set (Y × Transcript M) :=
    { ym | (margM0 p (ym.2 0)).toReal * (margY p ym.1).toReal ≤ thr * (margYM p ym).toReal }
  let G : Set (X × Y × Transcript M) := R ∩ { t | (t.1, t.2.2) ∈ GA ∧ (t.2.1, t.2.2) ∈ GB }
  have hG_rect : IsRectangularSet G :=
    isRectangularSet_inter hR_rect ⟨GA, GB, fun _ _ _ => Iff.rfl⟩
  have hGR : G ⊆ R := Set.inter_subset_left
  -- Markov gives pR(G) ≥ 1/2
  have hpR_G : (1 / 2 : ℝ) ≤ (pR.toOuterMeasure G).toReal := by
    have hbadA : (pR.toOuterMeasure { t | (t.1, t.2.2) ∉ GA }).toReal ≤ 1 / 4 := by
      have h1 : thr * (pR.toOuterMeasure { t | (t.1, t.2.2) ∉ GA }).toReal ≤
          (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal := by
        rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        calc
          _ = ∑ x : X, ∑ m : Transcript M,
                if (x, m) ∉ GA then thr * (margXM pR (x, m)).toReal else 0 := by
              simp only [Fintype.sum_prod_type, margXM_apply_toReal, Set.mem_ofPred_eq]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              by_cases h : (x, m) ∉ GA <;> simp [h, Finset.mul_sum]
          _ ≤ ∑ x : X, ∑ m : Transcript M,
                if (margXM p (x, m)).toReal = 0 then 0 else
                  (margXM pR (x, m)).toReal * ((margM0 p (m 0)).toReal * (margX p x).toReal /
                    (margXM p (x, m)).toReal) := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ => ?_
              by_cases h1 : (x, m) ∉ GA
              · rw [ite_eq_left h1]
                by_cases h2 : (margXM p (x, m)).toReal = 0
                · simp only [h2, ↓reduceIte]
                  have hxm0 : (margXM pR (x, m)).toReal = 0 := by
                    rw [margXM_apply_toReal]
                    refine Finset.sum_eq_zero fun y _ => ?_
                    have hle : (p (x, y, m)).toReal ≤ (margXM p (x, m)).toReal := by
                      rw [margXM_apply_toReal]
                      exact Finset.single_le_sum (f := fun b : Y => (p (x, b, m)).toReal)
                        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y)
                    have hp0 : (p (x, y, m)).toReal = 0 :=
                      le_antisymm (h2 ▸ hle) ENNReal.toReal_nonneg
                    rw [PMF.filter_apply_toReal p R hR_ne]
                    split_ifs <;> simp [hp0]
                  rw [hxm0, mul_zero]
                · simp only [h2, ↓reduceIte]
                  have h1' : thr * (margXM p (x, m)).toReal <
                      (margM0 p (m 0)).toReal * (margX p x).toReal := not_le.mp h1
                  have hpos : 0 < (margXM p (x, m)).toReal :=
                    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h2)
                  have hmul := mul_le_mul_of_nonneg_left h1'.le
                    (div_nonneg (ENNReal.toReal_nonneg (a := margXM pR (x, m))) hpos.le)
                  have heq1 : (margXM pR (x, m)).toReal / (margXM p (x, m)).toReal *
                      (thr * (margXM p (x, m)).toReal) = thr * (margXM pR (x, m)).toReal := by
                    field_simp [hpos.ne']
                  have heq2 : (margXM pR (x, m)).toReal / (margXM p (x, m)).toReal *
                      ((margM0 p (m 0)).toReal * (margX p x).toReal) =
                      (margXM pR (x, m)).toReal * ((margM0 p (m 0)).toReal * (margX p x).toReal /
                        (margXM p (x, m)).toReal) := by ring
                  linarith [heq1, heq2]
              · rw [ite_eq_right h1]
                split_ifs
                · exact le_rfl
                · exact mul_nonneg ENNReal.toReal_nonneg
                    (div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                      ENNReal.toReal_nonneg)
          _ ≤ (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal := hexpX
      have hdiv : (pR.toOuterMeasure { t | (t.1, t.2.2) ∉ GA }).toReal ≤
          ((2 : ℝ) ^ C / (p.toOuterMeasure R).toReal) / thr :=
        (le_div_iff₀' hthr_pos).mpr h1
      have hval : ((2 : ℝ) ^ C / (p.toOuterMeasure R).toReal) / thr = 1 / 4 := by
        simp only [thr]; field_simp [hpR_pos.ne']
      linarith
    have hbadB : (pR.toOuterMeasure { t | (t.2.1, t.2.2) ∉ GB }).toReal ≤ 1 / 4 := by
      have h1 : thr * (pR.toOuterMeasure { t | (t.2.1, t.2.2) ∉ GB }).toReal ≤
          (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal := by
        rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        calc
          _ = ∑ y : Y, ∑ m : Transcript M,
                if (y, m) ∉ GB then thr * (margYM pR (y, m)).toReal else 0 := by
              simp only [Fintype.sum_prod_type, margYM_apply_toReal, Set.mem_ofPred_eq]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              by_cases h : (y, m) ∉ GB <;> simp [h, Finset.mul_sum]
          _ ≤ ∑ y : Y, ∑ m : Transcript M,
                if (margYM p (y, m)).toReal = 0 then 0 else
                  (margYM pR (y, m)).toReal * ((margM0 p (m 0)).toReal * (margY p y).toReal /
                    (margYM p (y, m)).toReal) := by
              refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun m _ => ?_
              by_cases h1 : (y, m) ∉ GB
              · rw [ite_eq_left h1]
                by_cases h2 : (margYM p (y, m)).toReal = 0
                · simp only [h2, ↓reduceIte]
                  have hym0 : (margYM pR (y, m)).toReal = 0 := by
                    rw [margYM_apply_toReal]
                    refine Finset.sum_eq_zero fun x _ => ?_
                    have hle : (p (x, y, m)).toReal ≤ (margYM p (y, m)).toReal := by
                      rw [margYM_apply_toReal]
                      exact Finset.single_le_sum (f := fun a : X => (p (a, y, m)).toReal)
                        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ x)
                    have hp0 : (p (x, y, m)).toReal = 0 :=
                      le_antisymm (h2 ▸ hle) ENNReal.toReal_nonneg
                    rw [PMF.filter_apply_toReal p R hR_ne]
                    split_ifs <;> simp [hp0]
                  rw [hym0, mul_zero]
                · simp only [h2, ↓reduceIte]
                  have h1' : thr * (margYM p (y, m)).toReal <
                      (margM0 p (m 0)).toReal * (margY p y).toReal := not_le.mp h1
                  have hpos : 0 < (margYM p (y, m)).toReal :=
                    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h2)
                  have hmul := mul_le_mul_of_nonneg_left h1'.le
                    (div_nonneg (ENNReal.toReal_nonneg (a := margYM pR (y, m))) hpos.le)
                  have heq1 : (margYM pR (y, m)).toReal / (margYM p (y, m)).toReal *
                      (thr * (margYM p (y, m)).toReal) = thr * (margYM pR (y, m)).toReal := by
                    field_simp [hpos.ne']
                  have heq2 : (margYM pR (y, m)).toReal / (margYM p (y, m)).toReal *
                      ((margM0 p (m 0)).toReal * (margY p y).toReal) =
                      (margYM pR (y, m)).toReal * ((margM0 p (m 0)).toReal * (margY p y).toReal /
                        (margYM p (y, m)).toReal) := by ring
                  linarith [heq1, heq2]
              · rw [ite_eq_right h1]
                split_ifs
                · exact le_rfl
                · exact mul_nonneg ENNReal.toReal_nonneg
                    (div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                      ENNReal.toReal_nonneg)
          _ ≤ (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal := hexpY
      have hdiv : (pR.toOuterMeasure { t | (t.2.1, t.2.2) ∉ GB }).toReal ≤
          ((2 : ℝ) ^ C / (p.toOuterMeasure R).toReal) / thr :=
        (le_div_iff₀' hthr_pos).mpr h1
      have hval : ((2 : ℝ) ^ C / (p.toOuterMeasure R).toReal) / thr = 1 / 4 := by
        simp only [thr]; field_simp [hpR_pos.ne']
      linarith
    have hcompl : (pR.toOuterMeasure Gᶜ).toReal ≤
        (pR.toOuterMeasure { t | (t.1, t.2.2) ∉ GA }).toReal +
        (pR.toOuterMeasure { t | (t.2.1, t.2.2) ∉ GB }).toReal := by
      simp only [PMF.toOuterMeasure_apply_toReal]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      have htR : t ∉ R → (pR t).toReal = 0 := by
        intro hnot; rw [PMF.filter_apply_toReal p R hR_ne]; simp [hnot]
      by_cases hRmem : t ∈ R
      · by_cases hA : (t.1, t.2.2) ∈ GA <;> by_cases hB : (t.2.1, t.2.2) ∈ GB <;>
          simp [G, hRmem, hA, hB]
      · simp [htR hRmem]
    have hsum := PMF.toOuterMeasure_toReal_add_compl pR G
    linarith
  have hG_ne : ∃ t ∈ G, t ∈ p.support := by
    have hpRG_pos : 0 < (pR.toOuterMeasure G).toReal := by linarith
    obtain ⟨t, htG, htpR⟩ := (PMF.toOuterMeasure_toReal_pos_iff pR G).mp hpRG_pos
    rw [PMF.mem_support_iff] at htpR
    have htp : t ∈ p.support := by
      rw [PMF.mem_support_iff]
      intro hp0
      apply htpR
      have : (pR t).toReal = 0 := by
        rw [PMF.filter_apply_toReal p R hR_ne]
        split_ifs <;> simp [hp0]
      exact (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (PMF.apply_ne_top pR t)
    exact ⟨t, htG, htp⟩
  -- Apply trimming_lemma to a = p|G, b = p, κ = 1/6
  let pG := p.filter G hG_ne
  obtain ⟨T₀, hT₀_rect, hT₀_mass, hT₀_bounds⟩ := trimming_lemma pG p (κ :=
    1 / 6) (by norm_num) (by norm_num)
  let T := T₀ ∩ G
  have hT_rect : IsRectangularSet T := isRectangularSet_inter hT₀_rect hG_rect
  have hTG : T ⊆ G := Set.inter_subset_right
  have hTR : T ⊆ R := hTG.trans hGR
  -- Relate (pG.toOuterMeasure T₀) = (p.toOuterMeasure T) / (p.toOuterMeasure G)
  have hpG_pos : 0 < (p.toOuterMeasure G).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff p G).mpr hG_ne
  have hpG_eq : (p.toOuterMeasure G).toReal / (p.toOuterMeasure R).toReal =
      (pR.toOuterMeasure G).toReal := by
    conv_lhs => rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
    conv_rhs => rw [PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [PMF.filter_apply_toReal p R hR_ne]
    by_cases htG : t ∈ G
    · simp [htG, hGR htG]
    · simp [htG]
  have hpT_div_G : (p.toOuterMeasure T).toReal / (p.toOuterMeasure G).toReal =
      (pG.toOuterMeasure T₀).toReal := by
    conv_lhs => rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
    conv_rhs => rw [PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [PMF.filter_apply_toReal p G hG_ne]
    by_cases ht0 : t ∈ T₀ <;> by_cases htG : t ∈ G <;> simp [T, ht0, htG]
  have hpT_div_R : (1 / 4 : ℝ) ≤ (p.toOuterMeasure T).toReal / (p.toOuterMeasure R).toReal := by
    have h1 : (p.toOuterMeasure T).toReal / (p.toOuterMeasure R).toReal =
        ((p.toOuterMeasure T).toReal / (p.toOuterMeasure G).toReal) *
        ((p.toOuterMeasure G).toReal / (p.toOuterMeasure R).toReal) := by
      field_simp [hpG_pos.ne', hpR_pos.ne']
    rw [h1, hpT_div_G, hpG_eq]
    nlinarith [hT₀_mass, hpR_G]
  have hT_ne : ∃ t ∈ T, t ∈ p.support := by
    have hpT_pos : 0 < (p.toOuterMeasure T).toReal := by
      have := mul_pos (show (0 : ℝ) < 1 / 4 by norm_num) hpR_pos
      have : (1 / 4 : ℝ) * (p.toOuterMeasure R).toReal ≤ (p.toOuterMeasure T).toReal :=
        (le_div_iff₀ hpR_pos).mp hpT_div_R
      linarith
    exact (PMF.toOuterMeasure_toReal_pos_iff p T).mp hpT_pos
  have hpT_pos : 0 < (p.toOuterMeasure T).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff p T).mpr hT_ne
  -- Note pG.filter T₀ = p.filter T
  have hT₀_ne : ∃ t ∈ T₀, t ∈ pG.support := by
    obtain ⟨t, ⟨ht0, htG⟩, htp⟩ := hT_ne
    refine ⟨t, ht0, ?_⟩
    rw [PMF.mem_support_iff]
    intro h0
    have hr0 : (pG t).toReal = 0 := by simp [h0]
    rw [PMF.filter_apply_toReal p G hG_ne] at hr0
    simp only [htG, ↓reduceIte, div_eq_zero_iff, hpG_pos.ne', or_false] at hr0
    have hpt0 := (ENNReal.toReal_eq_zero_iff _).mp hr0 |>.resolve_right (PMF.apply_ne_top p t)
    exact (PMF.mem_support_iff p t).mp htp hpt0
  have hfilt_eq : pG.filter T₀ hT₀_ne = p.filter T hT_ne := by
    ext t
    have h1 := PMF.filter_apply_toReal pG T₀ hT₀_ne t
    have h2 := PMF.filter_apply_toReal p T hT_ne t
    rw [← hpT_div_G] at h1
    rw [PMF.filter_apply_toReal p G hG_ne] at h1
    have hEq : ((pG.filter T₀ hT₀_ne) t).toReal = ((p.filter T hT_ne) t).toReal := by
      rw [h1, h2]
      by_cases ht0 : t ∈ T₀ <;> by_cases htG : t ∈ G
      · simp only [T, Set.mem_inter_iff, ht0, htG, and_self, ↓reduceIte]
        field_simp [hpG_pos.ne', hpT_pos.ne']
      · simp [T, ht0, htG]
      · simp [T, ht0, htG]
      · simp [T, ht0, htG]
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hEq
  refine ⟨T, hT_ne, hT_rect, hTR, hpT_div_R, ?_, ?_⟩
  · -- Verify the three pointwise bounds for (x, y, m) ∈ T ∩ supp(p)
    intro x y m hmem hsupp
    have hpt_pos : 0 < (p (x, y, m)).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff p _).mp hsupp) (PMF.apply_ne_top p _)
    have h1 : (p.filter T hT_ne (x, y, m)).toReal / (p (x, y, m)).toReal ≤
        4 / (p.toOuterMeasure R).toReal := by
      rw [PMF.filter_apply_toReal p T hT_ne, ite_eq_left hmem, div_div_cancel_left₀ hpt_pos.ne']
      have h4 : (p.toOuterMeasure R).toReal ≤ 4 * (p.toOuterMeasure T).toReal := by
        have := (le_div_iff₀ hpR_pos).mp hpT_div_R
        linarith
      rw [← one_div, div_le_div_iff₀ hpT_pos hpR_pos]
      linarith
    -- Trim bounds on p|T
    have htrim := hT₀_bounds hT₀_ne x y m hmem.1
    rw [hfilt_eq] at htrim
    have hGA : (margM0 p (m 0)).toReal * (margX p x).toReal ≤
        thr * (margXM p (x, m)).toReal := hmem.2.2.1
    have hGB : (margM0 p (m 0)).toReal * (margY p y).toReal ≤
        thr * (margYM p (y, m)).toReal := hmem.2.2.2
    -- Wait: also need p(m | xy) ≤ p(m₀) from IsProtocolDist p!
    have hpm_le_m0 : (p (x, y, m)).toReal ≤ (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal := by
      rw [hp x y m]
      have hprod_le : (∏ i : {i : Fin (r + 1) // 0 < i.val},
          if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) ≤ 1 := by
        have hfac : ∀ i : {i : Fin (r + 1) // 0 < i.val},
            0 ≤ (if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) ∧
            (if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) ≤ 1 := by
          intro i
          refine ⟨by split_ifs <;> exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
          split_ifs
          · simp_rw [condMsgGivenX_eq_div]
            by_cases h0 : (margXPrefixLT p i.1 (x, prefixLT m i.1)).toReal = 0
            · simp [h0]
            · rw [div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0))]
              have hle : margXPrefixLE p i.1 (x, prefixLE m i.1) ≤
                  margXPrefixLT p i.1 (x, prefixLT m i.1) := by
                have hmap : margXPrefixLT p i.1 = (margXPrefixLE p i.1).map
                    fun z : X × PrefixLE M i.1 =>
                      (z.1, fun (j : {j : Fin (r + 1) // j.val < i.1.val}) =>
                        z.2 ⟨j.1, le_of_lt j.2⟩) := by
                  simp [margXPrefixLT_eq_map, margXPrefixLE_eq_map, PMF.map_comp]; rfl
                rw [hmap]
                exact PMF.le_map_apply (margXPrefixLE p i.1)
                  (fun z : X × PrefixLE M i.1 =>
                    (z.1, fun (j : {j : Fin (r + 1) // j.val < i.1.val}) =>
                      z.2 ⟨j.1, le_of_lt j.2⟩))
                  (x, prefixLE m i.1)
              exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
          · simp_rw [condMsgGivenY_eq_div]
            by_cases h0 : (margYPrefixLT p i.1 (y, prefixLT m i.1)).toReal = 0
            · simp [h0]
            · rw [div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0))]
              have hle : margYPrefixLE p i.1 (y, prefixLE m i.1) ≤
                  margYPrefixLT p i.1 (y, prefixLT m i.1) := by
                have hmap : margYPrefixLT p i.1 = (margYPrefixLE p i.1).map
                    fun z : Y × PrefixLE M i.1 =>
                      (z.1, fun (j : {j : Fin (r + 1) // j.val < i.1.val}) =>
                        z.2 ⟨j.1, le_of_lt j.2⟩) := by
                  simp [margYPrefixLT_eq_map, margYPrefixLE_eq_map, PMF.map_comp]; rfl
                rw [hmap]
                exact PMF.le_map_apply (margYPrefixLE p i.1)
                  (fun z : Y × PrefixLE M i.1 =>
                    (z.1, fun (j : {j : Fin (r + 1) // j.val < i.1.val}) =>
                      z.2 ⟨j.1, le_of_lt j.2⟩))
                  (y, prefixLE m i.1)
              exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
        let g : {i : Fin (r + 1) // 0 < i.val} → ℝ := fun i =>
          if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m
        suffices ∀ s : Finset {i : Fin (r + 1) // 0 < i.val}, (∏ i ∈ s, g i) ≤ 1 from this _
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hnn : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg fun i _ => (hfac i).1
          nlinarith [(hfac a).1, (hfac a).2, ih, hnn]
      have hnn : 0 ≤ (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal := by positivity
      calc
        (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal *
            (∏ i : {i : Fin (r + 1) // 0 < i.val},
              if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m)
          ≤ (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal * 1 :=
            mul_le_mul_of_nonneg_left hprod_le hnn
        _ = (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal := mul_one _
    -- Positivity of marginals
    have hpym_pos : 0 < (margYM p (y, m)).toReal := by
      rw [margYM_apply_toReal]
      exact lt_of_lt_of_le hpt_pos
        (Finset.single_le_sum (f := fun a : X => (p (a, y, m)).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ x))
    have hpxm_pos : 0 < (margXM p (x, m)).toReal := by
      rw [margXM_apply_toReal]
      exact lt_of_lt_of_le hpt_pos
        (Finset.single_le_sum (f := fun b : Y => (p (x, b, m)).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y))
    have hpxy_pos : 0 < (margXY p (x, y)).toReal := by
      rw [margXY_apply_toReal]
      exact lt_of_lt_of_le hpt_pos
        (Finset.single_le_sum (f := fun m' : Transcript M => (p (x, y, m')).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ m))
    have hpy_pos : 0 < (margY p y).toReal := by
      have hle : (margXY p (x, y)).toReal ≤ ((margXY p).map Prod.snd y).toReal :=
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.le_map_apply (margXY p) Prod.snd (x, y))
      have heq : (margXY p).map Prod.snd = margY p := by
        simp [margXY_eq_map, margY_eq_map, PMF.map_comp]; rfl
      rw [heq] at hle; linarith
    have hpx_pos : 0 < (margX p x).toReal := by
      have hle : (margXY p (x, y)).toReal ≤ ((margXY p).map Prod.fst x).toReal :=
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.le_map_apply (margXY p) Prod.fst (x, y))
      have heq : (margXY p).map Prod.fst = margX p := by
        simp [margXY_eq_map, margX_eq_map, PMF.map_comp]; rfl
      rw [heq] at hle; linarith
    have hpm0_pos : 0 < (margM0 p (m 0)).toReal := by
      by_contra h0
      have h0' : (margM0 p (m 0)).toReal = 0 := le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg
      rw [h0', mul_zero] at hpm_le_m0
      linarith
    have hTym_pos : 0 < (margYM (p.filter T hT_ne) (y, m)).toReal := by linarith [htrim.2.1]
    have hTxm_pos : 0 < (margXM (p.filter T hT_ne) (x, m)).toReal := by linarith [htrim.1]
    have h2 : condXGivenYM (p.filter T hT_ne) x y m / condXGivenY (margXY p) x y ≤
        96 * (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal ^ 2 := by
      have heqY : (margXY p).map Prod.snd = margY p := by
        simp [margXY_eq_map, margY_eq_map, PMF.map_comp]; rfl
      simp_rw [condXGivenYM_eq_div, condXGivenY_eq_div]
      rw [heqY]
      have hstepA : (p.filter T hT_ne (x, y, m)).toReal / (margYM (p.filter T hT_ne) (y,
        m)).toReal /
          ((margXY p (x, y)).toReal / (margY p y).toReal) =
          ((p.filter T hT_ne (x, y, m)).toReal / (p (x, y, m)).toReal) *
          ((margYM p (y, m)).toReal / (margYM (p.filter T hT_ne) (y, m)).toReal) *
          ((p (x, y, m)).toReal / ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal)) *
          ((margM0 p (m 0)).toReal * (margY p y).toReal / (margYM p (y, m)).toReal) := by
        field_simp [hTym_pos.ne', hpxy_pos.ne', hpy_pos.ne', hpt_pos.ne', hpym_pos.ne',
          hpm0_pos.ne']
      rw [hstepA]
      have hb1 : (p.filter T hT_ne (x, y, m)).toReal / (p (x, y, m)).toReal ≤
          4 / (p.toOuterMeasure R).toReal := h1
      have hb2 : (margYM p (y, m)).toReal / (margYM (p.filter T hT_ne) (y, m)).toReal ≤ 6 := by
        rw [div_le_iff₀ hTym_pos]; linarith [htrim.2.1]
      have hb3 : (p (x, y, m)).toReal / ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal) ≤
        1 := by
        rw [div_le_one (mul_pos hpxy_pos hpm0_pos)]; exact hpm_le_m0
      have hb4 : (margM0 p (m 0)).toReal * (margY p y).toReal / (margYM p (y, m)).toReal ≤ thr := by
        rw [div_le_iff₀ hpym_pos]; linarith [hGB]
      have h12 : ((p.filter T hT_ne (x, y, m)).toReal / (p (x, y, m)).toReal) *
          ((margYM p (y, m)).toReal / (margYM (p.filter T hT_ne) (y, m)).toReal) ≤
          (4 / (p.toOuterMeasure R).toReal) * 6 :=
        mul_le_mul hb1 hb2 (by positivity) (by positivity)
      have h123 : ((p.filter T hT_ne (x, y, m)).toReal / (p (x, y, m)).toReal) *
          ((margYM p (y, m)).toReal / (margYM (p.filter T hT_ne) (y, m)).toReal) *
          ((p (x, y, m)).toReal / ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal)) ≤
          (4 / (p.toOuterMeasure R).toReal) * 6 * 1 :=
        mul_le_mul h12 hb3 (by positivity) (by positivity)
      have h1234 := mul_le_mul h123 hb4 (by positivity) (by positivity)
      calc
        _ ≤ (4 / (p.toOuterMeasure R).toReal) * 6 * 1 * thr := h1234
        _ = 96 * (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal ^ 2 := by
          simp only [thr]; field_simp [hpR_pos.ne']; ring
    have h3 : condYGivenXM (p.filter T hT_ne) x y m / condYGivenX (margXY p) x y ≤
        96 * (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal ^ 2 := by
      have heqX : (margXY p).map Prod.fst = margX p := by
        simp [margXY_eq_map, margX_eq_map, PMF.map_comp]; rfl
      simp_rw [condYGivenXM_eq_div, condYGivenX_eq_div]
      rw [heqX]
      have hstepB : (p.filter T hT_ne (x, y, m)).toReal / (margXM (p.filter T hT_ne) (x,
        m)).toReal /
          ((margXY p (x, y)).toReal / (margX p x).toReal) =
          ((p.filter T hT_ne (x, y, m)).toReal / (p (x, y, m)).toReal) *
          ((margXM p (x, m)).toReal / (margXM (p.filter T hT_ne) (x, m)).toReal) *
          ((p (x, y, m)).toReal / ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal)) *
          ((margM0 p (m 0)).toReal * (margX p x).toReal / (margXM p (x, m)).toReal) := by
        field_simp [hTxm_pos.ne', hpxy_pos.ne', hpx_pos.ne', hpt_pos.ne', hpxm_pos.ne',
          hpm0_pos.ne']
      rw [hstepB]
      have hb1 : (p.filter T hT_ne (x, y, m)).toReal / (p (x, y, m)).toReal ≤
          4 / (p.toOuterMeasure R).toReal := h1
      have hb2 : (margXM p (x, m)).toReal / (margXM (p.filter T hT_ne) (x, m)).toReal ≤ 6 := by
        rw [div_le_iff₀ hTxm_pos]; linarith [htrim.1]
      have hb3 : (p (x, y, m)).toReal / ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal) ≤
        1 := by
        rw [div_le_one (mul_pos hpxy_pos hpm0_pos)]; exact hpm_le_m0
      have hb4 : (margM0 p (m 0)).toReal * (margX p x).toReal / (margXM p (x, m)).toReal ≤ thr := by
        rw [div_le_iff₀ hpxm_pos]; linarith [hGA]
      have h12 : ((p.filter T hT_ne (x, y, m)).toReal / (p (x, y, m)).toReal) *
          ((margXM p (x, m)).toReal / (margXM (p.filter T hT_ne) (x, m)).toReal) ≤
          (4 / (p.toOuterMeasure R).toReal) * 6 :=
        mul_le_mul hb1 hb2 (by positivity) (by positivity)
      have h123 : ((p.filter T hT_ne (x, y, m)).toReal / (p (x, y, m)).toReal) *
          ((margXM p (x, m)).toReal / (margXM (p.filter T hT_ne) (x, m)).toReal) *
          ((p (x, y, m)).toReal / ((margXY p (x, y)).toReal * (margM0 p (m 0)).toReal)) ≤
          (4 / (p.toOuterMeasure R).toReal) * 6 * 1 :=
        mul_le_mul h12 hb3 (by positivity) (by positivity)
      have h1234 := mul_le_mul h123 hb4 (by positivity) (by positivity)
      calc
        _ ≤ (4 / (p.toOuterMeasure R).toReal) * 6 * 1 * thr := h1234
        _ = 96 * (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal ^ 2 := by
          simp only [thr]; field_simp [hpR_pos.ne']; ring
    exact ⟨h1, h2, h3⟩
  · -- Advantage preservation via adv_preserving
    have hadv := adv_preserving p f (δ := deltaConst) (by norm_num [deltaConst_eq_val])
      (by norm_num [deltaConst_eq_val]) hR_rect hR_max hT_rect hTR hT_ne
    have hcoeff : (164 / 225 : ℝ) ≤
        1 - deltaConst ^ 2 - deltaConst /
          ((p.toOuterMeasure T).toReal / (p.toOuterMeasure R).toReal) := by
      have hdiv_le : deltaConst / ((p.toOuterMeasure T).toReal / (p.toOuterMeasure R).toReal) ≤
          4 * deltaConst := by
        rw [div_le_iff₀ (div_pos hpT_pos hpR_pos)]
        have : deltaConst ≤ deltaConst * (4 * ((p.toOuterMeasure T).toReal /
            (p.toOuterMeasure R).toReal)) := by
          nlinarith [hpT_div_R, show (0 : ℝ) < deltaConst by norm_num [deltaConst_eq_val]]
        linarith
      norm_num [deltaConst_eq_val] at hdiv_le ⊢
      linarith
    have hE_nonneg : 0 ≤ expectedCondAdv p f :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    have hmon := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcoeff (Real.rpow_nonneg hpR_pos.le deltaConst)) hE_nonneg
    exact hmon.trans hadv

/-- **Theorem (`thm:construct-rect-dist`, `main.tex:142-145`, `reduction-comm.tex`)**:
For every Boolean function $f(xy)$, every protocol distribution $p$ of communication complexity $C$,
and every $I \ge 1$ with positive expected advantage $A = \mathbb{E}_{p(m)}|\mathbb{E}_{p(xy \mid
m)}
[(-1)^f]| > 0$,
$$\mathsf{M}_I(p, f) \le 2 C - (1 + 12 / \delta) \cdot I \cdot \log_2 A + 560 I.$$ -/
theorem thm_construct_rect_dist {r C : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p) (hC : ProtocolCommBound p C)
    (f : X → Y → Bool) {I : ℝ} (hI : 1 ≤ I) (hA : 0 < expectedCondAdv p f) :
    marginalInfo I p f ≤
      ((2 * (C : ℝ) - (1 + 12 / deltaConst) * I * Real.logb 2 (expectedCondAdv p f) +
        560 * I : ℝ) : EReal) := by
  classical
  obtain ⟨R, hR_rect, hR_max⟩ := exists_max_rectAdvObjective p f deltaConst
  have hR_ne : ∃ t ∈ R, t ∈ p.support := by
    by_contra hnot
    have hR0 : rectAdvObjective p f deltaConst R = 0 := by
      simp_rw [rectAdvObjective_eq]; rw [dite_eq_right hnot]
    have hU_ne : ∃ t ∈ (Set.univ : Set (X × Y × Transcript M)), t ∈ p.support :=
      let ⟨t, ht⟩ := p.support_nonempty; ⟨t, Set.mem_univ t, ht⟩
    have hU := hR_max Set.univ isRectangularSet_univ
    rw [hR0] at hU
    simp only [rectAdvObjective_eq, hU_ne, ↓reduceDIte] at hU
    have hvU : (p.toOuterMeasure Set.univ).toReal = 1 := by
      rw [PMF.toOuterMeasure_apply_toReal]; simp [PMF.sum_toReal]
    have hfiltU : p.filter Set.univ hU_ne = p := by
      ext t
      have := PMF.filter_apply_toReal p Set.univ hU_ne t
      simp only [Set.mem_univ, ↓reduceIte, hvU, div_one] at this
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp this
    rw [hvU, Real.one_rpow, one_mul, hfiltU] at hU
    linarith
  obtain ⟨T, hT_ne, hT_rect, hTR, hpT_div_R, hT_bounds, hT_adv⟩ :=
    claim_info_rect_bounds hp hC f hR_rect hR_max hR_ne
  set pT := p.filter T hT_ne
  set AT := expectedCondAdv pT f
  have hpR_pos : 0 < (p.toOuterMeasure R).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff p R).mpr hR_ne
  have hpR_le_one : (p.toOuterMeasure R).toReal ≤ 1 := by
    have := PMF.toOuterMeasure_toReal_add_compl p R
    have : 0 ≤ (p.toOuterMeasure Rᶜ).toReal := ENNReal.toReal_nonneg
    linarith
  have hAT_pos : 0 < AT := by
    have h1 : 0 < ((164 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) *
        expectedCondAdv p f :=
      mul_pos (div_pos (by norm_num) (Real.rpow_pos_of_pos hpR_pos _)) hA
    linarith
  -- Define Q = {xym ∈ T : |condAdv pT f m| ≥ AT / 2}
  let MQ : Set (Transcript M) := { m | AT / 2 ≤ |condAdv pT f m| }
  let Q : Set (X × Y × Transcript M) := T ∩ { t | t.2.2 ∈ MQ }
  have hQ_rect : IsRectangularSet Q :=
    isRectangularSet_inter hT_rect ⟨{ xm | xm.2 ∈ MQ }, Set.univ, fun _ _ _ => by simp⟩
  have hQT : Q ⊆ T := Set.inter_subset_left
  -- Lower bound pT(Q) ≥ AT / 2
  have hpT_Q : AT / 2 ≤ (pT.toOuterMeasure Q).toReal := by
    have hsum_m : AT = ∑ m : Transcript M, (margM pT m).toReal * |condAdv pT f m| := rfl
    have hsplit : AT ≤ (pT.toOuterMeasure Q).toReal + AT / 2 := by
      have h1 : (pT.toOuterMeasure Q).toReal =
          ∑ m : Transcript M, if m ∈ MQ then (margM pT m).toReal else 0 := by
        rw [PMF.toOuterMeasure_apply_toReal]
        simp only [Fintype.sum_prod_type, margM_apply_toReal]
        have hswap : (∑ x : X, ∑ y : Y, ∑ m : Transcript M,
              @ite ℝ ((x, y, m) ∈ Q) (Classical.propDecidable _) (pT (x, y, m)).toReal 0) =
            ∑ m : Transcript M, ∑ x : X, ∑ y : Y,
              @ite ℝ ((x, y, m) ∈ Q) (Classical.propDecidable _) (pT (x, y, m)).toReal 0 := by
          calc
            _ = ∑ x : X, ∑ m : Transcript M, ∑ y : Y,
                  @ite ℝ ((x, y, m) ∈ Q) (Classical.propDecidable _) (pT (x, y, m)).toReal 0 :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m ∈ MQ
        · simp only [hm, ↓reduceIte]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases ht : (x, y, m) ∈ T
          · simp [Q, ht, hm]
          · have h0 : (pT (x, y, m)).toReal = 0 := by
              rw [PMF.filter_apply_toReal p T hT_ne]; simp [ht]
            simp [Q, ht, h0]
        · simp only [hm, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          simp [Q, hm]
      rw [hsum_m, h1]
      have hle_sum : ∑ m : Transcript M, (margM pT m).toReal * |condAdv pT f m| ≤
          (∑ m : Transcript M, if m ∈ MQ then (margM pT m).toReal else 0) +
          (∑ m : Transcript M, if m ∈ MQ then 0 else (margM pT m).toReal * (AT / 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ => ?_
        by_cases hm : m ∈ MQ
        · simp only [hm, ↓reduceIte, add_zero]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (abs_condAdv_le_one pT f m)
        · simp only [hm, ↓reduceIte, zero_add]
          have hlt : |condAdv pT f m| < AT / 2 := not_le.mp hm
          exact mul_le_mul_of_nonneg_left hlt.le ENNReal.toReal_nonneg
      have htail : (∑ m : Transcript M, if m ∈ MQ then 0 else (margM pT m).toReal * (AT / 2)) ≤
          AT / 2 := by
        calc
          _ ≤ ∑ m : Transcript M, (margM pT m).toReal * (AT / 2) := by
            refine Finset.sum_le_sum fun m _ => ?_
            split_ifs
            · exact mul_nonneg ENNReal.toReal_nonneg (by linarith)
            · exact le_rfl
          _ = (∑ m : Transcript M, (margM pT m).toReal) * (AT / 2) := (Finset.sum_mul _ _ _).symm
          _ = AT / 2 := by rw [PMF.sum_toReal, one_mul]
      linarith
    linarith
  have hpT_Q_pos : 0 < (pT.toOuterMeasure Q).toReal := by linarith
  have hQ_ne_pT : ∃ t ∈ Q, t ∈ pT.support := (PMF.toOuterMeasure_toReal_pos_iff pT Q).mp hpT_Q_pos
  have hQ_ne : ∃ t ∈ Q, t ∈ p.support := by
    obtain ⟨t, htQ, htpT⟩ := hQ_ne_pT
    refine ⟨t, htQ, ?_⟩
    rw [PMF.mem_support_iff] at htpT ⊢
    intro hp0; apply htpT
    have : (pT t).toReal = 0 := by
      rw [PMF.filter_apply_toReal p T hT_ne]; simp [hp0]
    exact (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (PMF.apply_ne_top pT t)
  -- Set q = p|Q = pT|Q; it is rectangular with respect to margXY p
  set q := p.filter Q hQ_ne
  have hq_rect : IsRectangularDist (margXY p) q :=
    isRectangularDist_filter hp.isRectangularDist hQ_rect hQ_ne
  have hpQ_pos : 0 < (p.toOuterMeasure Q).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff p Q).mpr hQ_ne
  have hpT_pos : 0 < (p.toOuterMeasure T).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff p T).mpr hT_ne
  have hpQ_eq : (p.toOuterMeasure Q).toReal =
      (p.toOuterMeasure T).toReal * (pT.toOuterMeasure Q).toReal := by
    conv_lhs => rw [PMF.toOuterMeasure_apply_toReal]
    conv_rhs => rw [PMF.toOuterMeasure_apply_toReal (p := pT), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [PMF.filter_apply_toReal p T hT_ne]
    by_cases htQ : t ∈ Q
    · simp only [htQ, hQT htQ, ↓reduceIte]
      field_simp [hpT_pos.ne']
    · simp [htQ]
  -- Check that conditioning on Q does not change pT(· | m), pT(x | ym), pT(y | xm) for m ∈ MQ
  have hq_eq_pT_cond : ∀ x y m, (x, y, m) ∈ Q →
      condXGivenYM q x y m = condXGivenYM pT x y m ∧
      condYGivenXM q x y m = condYGivenXM pT x y m ∧
      condAdv q f m = condAdv pT f m := by
    intro x y m hmem
    have hmQ : m ∈ MQ := hmem.2
    have hq_apply : ∀ a b, (q (a, b, m)).toReal =
        (pT (a, b, m)).toReal / (pT.toOuterMeasure Q).toReal := by
      intro a b
      rw [PMF.filter_apply_toReal p Q hQ_ne, PMF.filter_apply_toReal p T hT_ne, hpQ_eq]
      by_cases habT : (a, b, m) ∈ T
      · simp only [Q, Set.mem_inter_iff, habT, Set.mem_ofPred_eq, hmQ, and_self, ↓reduceIte]
        field_simp [hpT_pos.ne', hpT_Q_pos.ne']
      · simp [Q, habT]
    have hqYM : (margYM q (y, m)).toReal =
        (margYM pT (y, m)).toReal / (pT.toOuterMeasure Q).toReal := by
      rw [margYM_apply_toReal, margYM_apply_toReal, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => hq_apply a y
    have hqXM : (margXM q (x, m)).toReal =
        (margXM pT (x, m)).toReal / (pT.toOuterMeasure Q).toReal := by
      rw [margXM_apply_toReal, margXM_apply_toReal, Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => hq_apply x b
    have hqM : (margM q m).toReal =
        (margM pT m).toReal / (pT.toOuterMeasure Q).toReal := by
      rw [margM_apply_toReal, margM_apply_toReal]
      simp only [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hq_apply a b
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [condXGivenYM_eq_div]; rw [hq_apply x y, hqYM]; field_simp [hpT_Q_pos.ne']
    · simp_rw [condYGivenXM_eq_div]; rw [hq_apply x y, hqXM]; field_simp [hpT_Q_pos.ne']
    · simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hq_apply a b, hqM]; field_simp [hpT_Q_pos.ne']
  -- Now bound marginalInfoDist I q p f ≤ 2*C - (1 + 12/δ)*I*logb 2 A + 560*I
  refine (marginalInfo_le_marginalInfoDist hq_rect).trans ?_
  simp_rw [marginalInfoDist_eq_iSup]
  refine iSup₂_le fun ⟨x, y, m⟩ htq => ?_
  have hmemQ : (x, y, m) ∈ Q := by
    by_contra hnot
    have h0 : (q (x, y, m)).toReal = 0 := by
      rw [PMF.filter_apply_toReal p Q hQ_ne]; simp [hnot]
    have := (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top q _)
    exact (PMF.mem_support_iff q _).mp htq this
  have hmemT : (x, y, m) ∈ T := hQT hmemQ
  have hsupp : (x, y, m) ∈ p.support := by
    rw [PMF.mem_support_iff] at htq ⊢
    intro hp0; apply htq
    have : (q (x, y, m)).toReal = 0 := by
      rw [PMF.filter_apply_toReal p Q hQ_ne]; simp [hp0]
    exact (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (PMF.apply_ne_top q _)
  have hpt_pos : 0 < (p (x, y, m)).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff p _).mp hsupp) (PMF.apply_ne_top p _)
  obtain ⟨hcondX, hcondY, hcondA⟩ := hq_eq_pT_cond x y m hmemQ
  have hAdv_lb : AT / 2 ≤ |condAdv q f m| := by rw [hcondA]; exact hmemQ.2
  have hAdv_pos : 0 < |condAdv q f m| := by linarith
  have hAdv_ne : condAdv q f m ≠ 0 := abs_pos.mp hAdv_pos
  simp_rw [marginalInfoTerm_eq_ite]
  rw [ite_eq_right (not_or.mpr ⟨hpt_pos.ne', hAdv_ne⟩)]
  rw [EReal.coe_le_coe_iff]
  obtain ⟨hT1, hT2, hT3⟩ := hT_bounds x y m hmemT hsupp
  rw [hcondX, hcondY]
  -- Positivity of terms
  have hX_nonneg : 0 ≤ condXGivenYM pT x y m / condXGivenY (margXY p) x y :=
    div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hY_nonneg : 0 ≤ condYGivenXM pT x y m / condYGivenX (margXY p) x y :=
    div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hqp_eq : (q (x, y, m)).toReal / (p (x, y, m)).toReal =
      ((pT (x, y, m)).toReal / (p (x, y, m)).toReal) / (pT.toOuterMeasure Q).toReal := by
    rw [PMF.filter_apply_toReal p Q hQ_ne, PMF.filter_apply_toReal p T hT_ne, hpQ_eq]
    simp only [hmemQ, hmemT, ↓reduceIte]
    field_simp [hpT_pos.ne', hpT_Q_pos.ne', hpt_pos.ne']
  have hqp_pos : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := by
    have hq_pos : 0 < (q (x, y, m)).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff q _).mp htq) (PMF.apply_ne_top q _)
    exact div_pos hq_pos hpt_pos
  -- Bound the product inside logb 2
  have hprod_bound :
      (condXGivenYM pT x y m / condXGivenY (margXY p) x y) *
      (condYGivenXM pT x y m / condYGivenX (margXY p) x y) *
      ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
      |condAdv q f m| ^ (-12 * I / deltaConst) ≤
      (2 : ℝ) ^ (2 * (C : ℝ) - (1 + 12 / deltaConst) * I * Real.logb 2 (expectedCondAdv p f) +
        560 * I) := by
    have hA_lb_full : ((82 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) *
        expectedCondAdv p f ≤ |condAdv q f m| := by
      have : (82 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst * expectedCondAdv p f =
          (((164 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) *
            expectedCondAdv p f) / 2 := by
        ring
      linarith [hAdv_lb, hT_adv]
    have hqp_ub : (q (x, y, m)).toReal / (p (x, y, m)).toReal ≤
        (8 / (p.toOuterMeasure R).toReal) /
          (((164 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) * expectedCondAdv p f) := by
      rw [hqp_eq]
      have hnum : (pT (x, y, m)).toReal / (p (x, y, m)).toReal ≤ 4 / (p.toOuterMeasure R).toReal :=
        hT1
      have hden : ((164 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) *
          expectedCondAdv p f / 2 ≤ (pT.toOuterMeasure Q).toReal := by linarith [hpT_Q, hT_adv]
      have hden_pos : 0 < ((164 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) *
          expectedCondAdv p f / 2 := by positivity
      calc
        ((pT (x, y, m)).toReal / (p (x, y, m)).toReal) / (pT.toOuterMeasure Q).toReal
          ≤ (4 / (p.toOuterMeasure R).toReal) /
              (((164 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) *
                expectedCondAdv p f / 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
        _ = (8 / (p.toOuterMeasure R).toReal) /
              (((164 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) *
                expectedCondAdv p f) := by ring
    -- Simplify the two bounds into powers of p(R) and expectedCondAdv p f
    have hfactor12 :
        (condXGivenYM pT x y m / condXGivenY (margXY p) x y) *
        (condYGivenXM pT x y m / condYGivenX (margXY p) x y) ≤
        96 ^ 2 * (2 : ℝ) ^ (2 * (C : ℝ)) * (p.toOuterMeasure R).toReal ^ (-4 : ℝ) := by
      have hmul := mul_le_mul hT2 hT3 hY_nonneg (by positivity)
      calc
        _ ≤ (96 * (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal ^ 2) *
            (96 * (2 : ℝ) ^ C / (p.toOuterMeasure R).toReal ^ 2) := hmul
        _ = 96 ^ 2 * (2 : ℝ) ^ (2 * (C : ℝ)) * (p.toOuterMeasure R).toReal ^ (-4 : ℝ) := by
            have h4 : (p.toOuterMeasure R).toReal ^ (-4 : ℝ) =
                ((p.toOuterMeasure R).toReal ^ 4)⁻¹ := by
              rw [Real.rpow_neg hpR_pos.le]; norm_cast
            have h2C : (2 : ℝ) ^ (2 * (C : ℝ)) = (2 : ℝ) ^ C * (2 : ℝ) ^ C := by
              rw [two_mul, Real.rpow_add (by norm_num), Real.rpow_natCast]
            rw [h4, h2C]
            field_simp [hpR_pos.ne']
    have hfactor3 :
        ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I ≤
        (16 : ℝ) ^ I * (p.toOuterMeasure R).toReal ^ ((deltaConst - 1) * I) *
          (expectedCondAdv p f) ^ (-I) := by
      have hsimp : (8 / (p.toOuterMeasure R).toReal) /
          (((164 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) *
            expectedCondAdv p f) ≤
          16 * (p.toOuterMeasure R).toReal ^ (deltaConst - 1) * (expectedCondAdv p f)⁻¹ := by
        have hconst : (8 : ℝ) / (164 / 225) ≤ 16 := by norm_num
        have hrew : (8 / (p.toOuterMeasure R).toReal) /
            (((164 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) *
              expectedCondAdv p f) =
            (8 / (164 / 225)) * ((p.toOuterMeasure R).toReal ^ deltaConst /
              (p.toOuterMeasure R).toReal) * (expectedCondAdv p f)⁻¹ := by
          field_simp [hpR_pos.ne', hA.ne']
        have hpowR : (p.toOuterMeasure R).toReal ^ deltaConst / (p.toOuterMeasure R).toReal =
            (p.toOuterMeasure R).toReal ^ (deltaConst - 1) := by
          rw [Real.rpow_sub hpR_pos, Real.rpow_one]
        rw [hrew, hpowR]
        have hnn : 0 ≤ (p.toOuterMeasure R).toReal ^ (deltaConst - 1) * (expectedCondAdv p f)⁻¹ :=
          by positivity
        nlinarith [hconst, hnn]
      have hstep := Real.rpow_le_rpow hqp_pos.le (hqp_ub.trans hsimp) (by linarith : 0 ≤ I)
      refine hstep.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hpR_pos.le, ← Real.rpow_neg_one, ← Real.rpow_mul hA.le]
      ring_nf
    have hfactor4 :
        |condAdv q f m| ^ (-12 * I / deltaConst) ≤
        (8 : ℝ) ^ (12 * I / deltaConst) * (p.toOuterMeasure R).toReal ^ (12 * I) *
          (expectedCondAdv p f) ^ (-12 * I / deltaConst) := by
      have hconst : (1 : ℝ) / (82 / 225) ≤ 8 := by norm_num
      have hinv : |condAdv q f m|⁻¹ ≤
          8 * (p.toOuterMeasure R).toReal ^ deltaConst * (expectedCondAdv p f)⁻¹ := by
        have h1 : |condAdv q f m|⁻¹ ≤
            (((82 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) *
              expectedCondAdv p f)⁻¹ :=
          inv_anti₀ (by positivity) hA_lb_full
        refine h1.trans ?_
        have hrew : (((82 / 225 : ℝ) / (p.toOuterMeasure R).toReal ^ deltaConst) *
            expectedCondAdv p f)⁻¹ =
            (1 / (82 / 225)) * (p.toOuterMeasure R).toReal ^ deltaConst *
              (expectedCondAdv p f)⁻¹ := by
          field_simp [hpR_pos.ne', hA.ne']
        rw [hrew]
        have hnn : 0 ≤ (p.toOuterMeasure R).toReal ^ deltaConst * (expectedCondAdv p f)⁻¹ := by
          positivity
        nlinarith [hconst, hnn]
      have hexp_pos : 0 ≤ 12 * I / deltaConst := by
        have : (0 : ℝ) < deltaConst := by norm_num [deltaConst_eq_val]
        positivity
      have hstep : (|condAdv q f m|⁻¹) ^ (12 * I / deltaConst) ≤
          (8 * (p.toOuterMeasure R).toReal ^ deltaConst * (expectedCondAdv p f)⁻¹) ^
            (12 * I / deltaConst) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hAdv_pos.le) hinv hexp_pos
      have hlhs : |condAdv q f m| ^ (-12 * I / deltaConst) =
          (|condAdv q f m|⁻¹) ^ (12 * I / deltaConst) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul hAdv_pos.le]
        ring_nf
      rw [hlhs]
      refine hstep.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hpR_pos.le, ← Real.rpow_neg_one, ← Real.rpow_mul hA.le]
      have hδne : deltaConst ≠ 0 := by norm_num [deltaConst_eq_val]
      have hc1 : deltaConst * (12 * I / deltaConst) = 12 * I := by field_simp [hδne]
      rw [hc1]
      ring_nf
    -- Combine all four factors
    have hmul123 := mul_le_mul hfactor12 hfactor3 (by positivity) (by positivity)
    have hmul1234 := mul_le_mul hmul123 hfactor4 (by positivity) (by positivity)
    refine hmul1234.trans ?_
    -- Collect powers of p(R) (exponent = (11 + δ)*I - 4 ≥ 0, so ≤ 1), expectedCondAdv p f, and 2
    have hpR_pow_le : (p.toOuterMeasure R).toReal ^ ((deltaConst - 1) * I + 12 * I - 4) ≤ 1 := by
      refine Real.rpow_le_one hpR_pos.le hpR_le_one ?_
      norm_num [deltaConst_eq_val]
      linarith
    have hcombine :
        96 ^ 2 * (2 : ℝ) ^ (2 * (C : ℝ)) * (p.toOuterMeasure R).toReal ^ (-4 : ℝ) *
        ((16 : ℝ) ^ I * (p.toOuterMeasure R).toReal ^ ((deltaConst - 1) * I) *
          (expectedCondAdv p f) ^ (-I)) *
        ((8 : ℝ) ^ (12 * I / deltaConst) * (p.toOuterMeasure R).toReal ^ (12 * I) *
          (expectedCondAdv p f) ^ (-12 * I / deltaConst)) =
        (96 ^ 2 * (16 : ℝ) ^ I * (8 : ℝ) ^ (12 * I / deltaConst)) *
        (p.toOuterMeasure R).toReal ^ ((deltaConst - 1) * I + 12 * I - 4) *
        ((2 : ℝ) ^ (2 * (C : ℝ)) * (expectedCondAdv p f) ^ (-(1 + 12 / deltaConst) * I)) := by
      have hR1 : (p.toOuterMeasure R).toReal ^ (-4 : ℝ) *
          (p.toOuterMeasure R).toReal ^ ((deltaConst - 1) * I) *
          (p.toOuterMeasure R).toReal ^ (12 * I) =
          (p.toOuterMeasure R).toReal ^ ((deltaConst - 1) * I + 12 * I - 4) := by
        rw [← Real.rpow_add hpR_pos, ← Real.rpow_add hpR_pos]; ring_nf
      have hA1 : (expectedCondAdv p f) ^ (-I) *
          (expectedCondAdv p f) ^ (-12 * I / deltaConst) =
          (expectedCondAdv p f) ^ (-(1 + 12 / deltaConst) * I) := by
        rw [← Real.rpow_add hA]; ring_nf
      calc
        96 ^ 2 * (2 : ℝ) ^ (2 * (C : ℝ)) * (p.toOuterMeasure R).toReal ^ (-4 : ℝ) *
            ((16 : ℝ) ^ I * (p.toOuterMeasure R).toReal ^ ((deltaConst - 1) * I) *
              (expectedCondAdv p f) ^ (-I)) *
            ((8 : ℝ) ^ (12 * I / deltaConst) * (p.toOuterMeasure R).toReal ^ (12 * I) *
              (expectedCondAdv p f) ^ (-12 * I / deltaConst))
          = (96 ^ 2 * (16 : ℝ) ^ I * (8 : ℝ) ^ (12 * I / deltaConst)) *
            ((p.toOuterMeasure R).toReal ^ (-4 : ℝ) *
              (p.toOuterMeasure R).toReal ^ ((deltaConst - 1) * I) *
              (p.toOuterMeasure R).toReal ^ (12 * I)) *
            ((2 : ℝ) ^ (2 * (C : ℝ)) *
              ((expectedCondAdv p f) ^ (-I) *
                (expectedCondAdv p f) ^ (-12 * I / deltaConst))) := by ring
        _ = _ := by rw [hR1, hA1]
    rw [hcombine]
    have hconst_le : 96 ^ 2 * (16 : ℝ) ^ I * (8 : ℝ) ^ (12 * I / deltaConst) ≤
      (2 : ℝ) ^ (560 * I) := by
      have h96 : (96 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (14 : ℝ) := by norm_num
      have h96I : (96 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (14 * I) := by
        refine h96.trans ?_
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h16 : (16 : ℝ) ^ I = (2 : ℝ) ^ (4 * I) := by
        have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h8 : (8 : ℝ) ^ (12 * I / deltaConst) = (2 : ℝ) ^ (540 * I) := by
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        norm_num [deltaConst_eq_val]; ring
      rw [h16, h8]
      calc
        96 ^ 2 * (2 : ℝ) ^ (4 * I) * (2 : ℝ) ^ (540 * I)
          ≤ (2 : ℝ) ^ (14 * I) * (2 : ℝ) ^ (4 * I) * (2 : ℝ) ^ (540 * I) := by
            have h1 := mul_le_mul_of_nonneg_right h96I (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * I))
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ (558 * I) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            ring_nf
        _ ≤ (2 : ℝ) ^ (560 * I) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hA_pow : (expectedCondAdv p f) ^ (-(1 + 12 / deltaConst) * I) =
        (2 : ℝ) ^ (-(1 + 12 / deltaConst) * I * Real.logb 2 (expectedCondAdv p f)) := by
      have hA_eq : expectedCondAdv p f = (2 : ℝ) ^ (Real.logb 2 (expectedCondAdv p f)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hA).symm
      conv_lhs => rw [hA_eq]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    have hstepA : (96 ^ 2 * (16 : ℝ) ^ I * (8 : ℝ) ^ (12 * I / deltaConst)) *
        (p.toOuterMeasure R).toReal ^ ((deltaConst - 1) * I + 12 * I - 4) ≤
        (2 : ℝ) ^ (560 * I) := by
      calc
        _ ≤ (96 ^ 2 * (16 : ℝ) ^ I * (8 : ℝ) ^ (12 * I / deltaConst)) * 1 :=
          mul_le_mul_of_nonneg_left hpR_pow_le (by positivity)
        _ ≤ (2 : ℝ) ^ (560 * I) := by rw [mul_one]; exact hconst_le
    calc
      (96 ^ 2 * (16 : ℝ) ^ I * (8 : ℝ) ^ (12 * I / deltaConst)) *
          (p.toOuterMeasure R).toReal ^ ((deltaConst - 1) * I + 12 * I - 4) *
          ((2 : ℝ) ^ (2 * (C : ℝ)) * (expectedCondAdv p f) ^ (-(1 + 12 / deltaConst) * I))
        ≤ (2 : ℝ) ^ (560 * I) *
          ((2 : ℝ) ^ (2 * (C : ℝ)) * (expectedCondAdv p f) ^ (-(1 + 12 / deltaConst) * I)) :=
          mul_le_mul_of_nonneg_right hstepA (by positivity)
      _ = (2 : ℝ) ^ (2 * (C : ℝ) - (1 + 12 / deltaConst) * I * Real.logb 2 (expectedCondAdv p f) +
            560 * I) := by
          rw [hA_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring_nf
  -- Take logb 2 of both sides
  have hpT_pt_pos : 0 < (pT (x, y, m)).toReal := by
    rw [PMF.filter_apply_toReal p T hT_ne]; simp only [hmemT, ↓reduceIte]
    exact div_pos hpt_pos hpT_pos
  have hpT_ym_pos : 0 < (margYM pT (y, m)).toReal := by
    rw [margYM_apply_toReal]
    exact lt_of_lt_of_le hpT_pt_pos
      (Finset.single_le_sum (f := fun a : X => (pT (a, y, m)).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ x))
  have hpT_xm_pos : 0 < (margXM pT (x, m)).toReal := by
    rw [margXM_apply_toReal]
    exact lt_of_lt_of_le hpT_pt_pos
      (Finset.single_le_sum (f := fun b : Y => (pT (x, b, m)).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y))
  have hpxy_pos : 0 < (margXY p (x, y)).toReal := by
    rw [margXY_apply_toReal]
    exact lt_of_lt_of_le hpt_pos
      (Finset.single_le_sum (f := fun m' : Transcript M => (p (x, y, m')).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ m))
  have hpx_pos : 0 < ((margXY p).map Prod.fst x).toReal :=
    lt_of_lt_of_le hpxy_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply _ Prod.fst (x, y)))
  have hpy_pos : 0 < ((margXY p).map Prod.snd y).toReal :=
    lt_of_lt_of_le hpxy_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply _ Prod.snd (x, y)))
  have hX_pos : 0 < condXGivenYM pT x y m / condXGivenY (margXY p) x y :=
    div_pos (div_pos hpT_pt_pos hpT_ym_pos) (div_pos hpxy_pos hpy_pos)
  have hY_pos : 0 < condYGivenXM pT x y m / condYGivenX (margXY p) x y :=
    div_pos (div_pos hpT_pt_pos hpT_xm_pos) (div_pos hpxy_pos hpx_pos)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity) hprod_bound
  rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  exact hlog

end Step1

end Papers.arxiv_2312_03076

