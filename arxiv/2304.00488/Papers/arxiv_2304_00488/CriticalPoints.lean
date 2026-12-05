module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v1),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Setup
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Critical Points and Saddles of the Diagonal Linear Network Loss

This module formalizes Proposition 1 (`prop:function_F`, `Sections/setup.tex` and
`Appendix/appendix.tex` Section B) and the auxiliary subspace-uniqueness remark (`app:addit_lemma`):

- `dlnInverseReparam`, `betaOfWeight_dlnInverseReparam`, `continuousAt_dlnInverseReparam`:
  continuous inverse reparameterization `g⁻¹(β, α)` reducing local extrema of `F` to `L`.
- `criticalPoint_dlnLoss_saddle_and_constrained_min` (`prop:function_F`): non-global critical
  points of `F` are saddle points, satisfy `|β_c| ⊙ ∇L(β_c) = 0`, solve the constrained
  minimization over `supp(β_c)`, and produce at most `2^d` critical values.
- `unique_subspaceMin_of_linIndep_le`: repaired `app:addit_lemma` under linear independence of
  all subsets of size `≤ min n d`.
- `erratum_strict_lt_min_counterexample`: `2 × 2` counterexample showing strict `< min n d` does
  not suffice for full-support uniqueness.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Metric Set Topology Real
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2304_00488

/-- Inverse reparameterization `g⁻¹(β, α)` on the nonnegative-difference domain:
`u_i = √(α_i² + √(β_i² + α_i⁴))`, `v_i = sign(β_i) √(-α_i² + √(β_i² + α_i⁴))`. -/
def dlnInverseReparam {d : ℕ} (αvec β : EuclideanSpace ℝ (Fin d)) : WeightSpace d :=
  (WithLp.equiv 2 _).symm
    (WithLp.toLp 2 fun i ↦ √(αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)),
     WithLp.toLp 2 fun i ↦ Real.sign (β i) * √(-αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)))

private lemma abs_sqrt_add_sub_sqrt_add_le {a b c : ℝ} (hc : 0 ≤ c) :
    |√(a ^ 2 + c) - √(b ^ 2 + c)| ≤ |a - b| := by
  set A := √(a ^ 2 + c)
  set B := √(b ^ 2 + c)
  have hA : |a| ≤ A := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  have hB : |b| ≤ B := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  by_cases hAB : A + B = 0
  · have hA0 : A = 0 := by linarith [Real.sqrt_nonneg (a ^ 2 + c), Real.sqrt_nonneg (b ^ 2 + c)]
    have hB0 : B = 0 := by linarith [Real.sqrt_nonneg (a ^ 2 + c), Real.sqrt_nonneg (b ^ 2 + c)]
    simp [hA0, hB0]
  · have hAB_pos : 0 < A + B := lt_of_le_of_ne (by positivity) (Ne.symm hAB)
    have hsq : A ^ 2 - B ^ 2 = a ^ 2 - b ^ 2 := by
      simp only [A, B, Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + c),
        Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 + c)]
      ring
    have hmul : |A - B| * (A + B) = |a - b| * |a + b| := by
      rw [← abs_of_pos hAB_pos, ← abs_mul, ← abs_mul]
      congr 1
      calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
        _ = a ^ 2 - b ^ 2 := hsq
        _ = (a - b) * (a + b) := by ring
    have hsum_le : |a + b| ≤ A + B := (abs_add_le a b).trans (add_le_add hA hB)
    have hle : |A - B| * (A + B) ≤ |a - b| * (A + B) :=
      hmul ▸ mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    exact (mul_le_mul_iff_left₀ hAB_pos).1 hle

private lemma sq_sqrt_sub_sqrt_le_abs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (√x - √y) ^ 2 ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · have hsqrt : √x ≤ √y := Real.sqrt_le_sqrt hxy
    have h1 : 0 ≤ √y - √x := sub_nonneg.2 hsqrt
    have h2 : √y - √x ≤ √y + √x := by linarith [Real.sqrt_nonneg x]
    calc (√x - √y) ^ 2 = (√y - √x) * (√y - √x) := by ring
      _ ≤ (√y - √x) * (√y + √x) := mul_le_mul_of_nonneg_left h2 h1
      _ = (√y) ^ 2 - (√x) ^ 2 := by ring
      _ = y - x := by rw [Real.sq_sqrt hy, Real.sq_sqrt hx]
      _ = |x - y| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
  · have hsqrt : √y ≤ √x := Real.sqrt_le_sqrt hyx
    have h1 : 0 ≤ √x - √y := sub_nonneg.2 hsqrt
    have h2 : √x - √y ≤ √x + √y := by linarith [Real.sqrt_nonneg y]
    calc (√x - √y) ^ 2 = (√x - √y) * (√x - √y) := by ring
      _ ≤ (√x - √y) * (√x + √y) := mul_le_mul_of_nonneg_left h2 h1
      _ = (√x) ^ 2 - (√y) ^ 2 := by ring
      _ = x - y := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
      _ = |x - y| := (abs_of_nonneg (sub_nonneg.2 hyx)).symm

theorem betaOfWeight_dlnInverseReparam {d : ℕ} (αvec β : EuclideanSpace ℝ (Fin d)) :
    betaOfWeight (dlnInverseReparam αvec β) = β := by
  ext i
  simp only [betaOfWeight_apply, dlnInverseReparam, Equiv.apply_symm_apply]
  change √(αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) *
      (Real.sign (β i) * √(-αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4))) = β i
  have h1 : 0 ≤ αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4) := by positivity
  have hmul : √(αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) *
      √(-αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) = |β i| := by
    rw [← Real.sqrt_mul h1]
    have hexpr : (αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) *
        (-αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) = β i ^ 2 := by
      have hsq : (√(β i ^ 2 + αvec i ^ 4)) ^ 2 = β i ^ 2 + αvec i ^ 4 :=
        Real.sq_sqrt (by positivity)
      calc (αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) * (-αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4))
          = (√(β i ^ 2 + αvec i ^ 4)) ^ 2 - (αvec i ^ 2) ^ 2 := by ring
        _ = (β i ^ 2 + αvec i ^ 4) - αvec i ^ 4 := by rw [hsq]; ring
        _ = β i ^ 2 := by ring
    rw [hexpr, Real.sqrt_sq_eq_abs]
  rw [mul_left_comm, hmul]
  rcases lt_trichotomy (β i) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · rw [hzero, abs_zero, mul_zero]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

private lemma continuousAt_dlnInverseReparam {d : ℕ}
    (αvec β₀ : EuclideanSpace ℝ (Fin d)) :
    ContinuousAt (dlnInverseReparam αvec) β₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ₀ : ℝ :=
    if h : (Finset.univ.filter fun i : Fin d ↦ β₀ i ≠ 0).Nonempty then
      (Finset.univ.filter fun i : Fin d ↦ β₀ i ≠ 0).inf' h (fun i ↦ |β₀ i|)
    else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 fun i hi ↦ abs_pos.2 (Finset.mem_filter.1 hi).2
    · exact one_pos
  let δ : ℝ := min δ₀ (ε ^ 2 / (2 * ((d : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos (sq_pos_of_ne_zero hε.ne') (by positivity))
  refine ⟨δ, hδ_pos, fun {β} hβ ↦ ?_⟩
  have hcoord : ∀ i : Fin d,
      ((dlnInverseReparam αvec β).ofLp.1 i - (dlnInverseReparam αvec β₀).ofLp.1 i) ^ 2 +
      ((dlnInverseReparam αvec β).ofLp.2 i - (dlnInverseReparam αvec β₀).ofLp.2 i) ^ 2 ≤
        2 * |β i - β₀ i| := by
    intro i
    have hdiff_i : |β i - β₀ i| < δ := by
      rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
      exact (PiLp.norm_apply_le (β - β₀) i).trans_lt (by simpa [dist_eq_norm] using hβ)
    have hA_diff : |√(β i ^ 2 + αvec i ^ 4) - √(β₀ i ^ 2 + αvec i ^ 4)| ≤ |β i - β₀ i| :=
      abs_sqrt_add_sub_sqrt_add_le (by positivity)
    have h_nonneg : ∀ x : ℝ, 0 ≤ -αvec i ^ 2 + √(x ^ 2 + αvec i ^ 4) := fun x ↦ by
      have hsq : αvec i ^ 2 ≤ √(x ^ 2 + αvec i ^ 4) := by
        rw [← Real.sqrt_sq (sq_nonneg (αvec i))]
        exact Real.sqrt_le_sqrt
          (by linarith [sq_nonneg x, show αvec i ^ 4 = (αvec i ^ 2) ^ 2 by ring])
      linarith
    have hu_le : ((dlnInverseReparam αvec β).ofLp.1 i -
          (dlnInverseReparam αvec β₀).ofLp.1 i) ^ 2 ≤ |β i - β₀ i| := by
      simp only [dlnInverseReparam, WithLp.equiv_symm_apply]
      have h1 := sq_sqrt_sub_sqrt_le_abs
        (by positivity : 0 ≤ αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4))
        (by positivity : 0 ≤ αvec i ^ 2 + √(β₀ i ^ 2 + αvec i ^ 4))
      have heq : (αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) -
          (αvec i ^ 2 + √(β₀ i ^ 2 + αvec i ^ 4)) =
          √(β i ^ 2 + αvec i ^ 4) - √(β₀ i ^ 2 + αvec i ^ 4) := by ring
      exact h1.trans (heq ▸ hA_diff)
    have hv_le : ((dlnInverseReparam αvec β).ofLp.2 i -
          (dlnInverseReparam αvec β₀).ofLp.2 i) ^ 2 ≤ |β i - β₀ i| := by
      simp only [dlnInverseReparam, WithLp.equiv_symm_apply]
      by_cases h0 : β₀ i = 0
      · have hv0 : Real.sign (β₀ i) * √(-αvec i ^ 2 + √(β₀ i ^ 2 + αvec i ^ 4)) = 0 := by
          simp [h0]
        rw [hv0, sub_zero, mul_pow, Real.sq_sqrt (h_nonneg (β i))]
        have hsign2 : Real.sign (β i) ^ 2 ≤ 1 := by
          rcases Real.sign_apply_eq (β i) with h | h | h <;> simp [h]
        have hroot_le : √(β i ^ 2 + αvec i ^ 4) ≤ |β i| + αvec i ^ 2 := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ |β i| + αvec i ^ 2)]
          exact Real.sqrt_le_sqrt (by
            have hsq : |β i| ^ 2 = β i ^ 2 := sq_abs (β i)
            nlinarith [abs_nonneg (β i), sq_nonneg (αvec i),
              show αvec i ^ 4 = (αvec i ^ 2) ^ 2 by ring])
        have hnn : 0 ≤ -αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4) := h_nonneg (β i)
        calc Real.sign (β i) ^ 2 * (-αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4))
            ≤ 1 * (-αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) :=
              mul_le_mul_of_nonneg_right hsign2 hnn
          _ ≤ |β i| := by linarith
          _ = |β i - β₀ i| := by simp [h0]
      · have hflt : (Finset.univ.filter fun j : Fin d ↦ β₀ j ≠ 0).Nonempty :=
          ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
        have hδ₀_le : δ₀ ≤ |β₀ i| := by
          dsimp [δ₀]
          split_ifs with hne
          · exact Finset.inf'_le (f := fun j ↦ |β₀ j|) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
          · exact absurd hflt hne
        have hlt_abs : |β i - β₀ i| < |β₀ i| :=
          hdiff_i.trans_le ((min_le_left _ _).trans hδ₀_le)
        have hsame : Real.sign (β i) = Real.sign (β₀ i) := by
          rcases lt_or_gt_of_ne h0 with hneg | hpos
          · rw [abs_of_neg hneg] at hlt_abs
            have hbi : β i < 0 := by linarith [(abs_lt.1 hlt_abs).2]
            rw [Real.sign_of_neg hbi, Real.sign_of_neg hneg]
          · rw [abs_of_pos hpos] at hlt_abs
            have hbi : 0 < β i := by linarith [(abs_lt.1 hlt_abs).1]
            rw [Real.sign_of_pos hbi, Real.sign_of_pos hpos]
        rw [hsame, ← mul_sub, mul_pow]
        have hsign2 : Real.sign (β₀ i) ^ 2 ≤ 1 := by
          rcases Real.sign_apply_eq (β₀ i) with h | h | h <;> simp [h]
        have h1 := sq_sqrt_sub_sqrt_le_abs (h_nonneg (β i)) (h_nonneg (β₀ i))
        have heq : (-αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) -
            (-αvec i ^ 2 + √(β₀ i ^ 2 + αvec i ^ 4)) =
            √(β i ^ 2 + αvec i ^ 4) - √(β₀ i ^ 2 + αvec i ^ 4) := by ring
        calc Real.sign (β₀ i) ^ 2 *
              (√(-αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) -
                √(-αvec i ^ 2 + √(β₀ i ^ 2 + αvec i ^ 4))) ^ 2
            ≤ 1 * (√(-αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) -
                √(-αvec i ^ 2 + √(β₀ i ^ 2 + αvec i ^ 4))) ^ 2 :=
              mul_le_mul_of_nonneg_right hsign2 (sq_nonneg _)
          _ ≤ |β i - β₀ i| := by simpa [heq] using h1.trans (heq ▸ hA_diff)
    linarith
  have hdist_sq : dist (dlnInverseReparam αvec β) (dlnInverseReparam αvec β₀) ^ 2 ≤
      2 * (d : ℝ) * δ := by
    rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    change ∑ i : Fin d, ((dlnInverseReparam αvec β).ofLp.1 i -
          (dlnInverseReparam αvec β₀).ofLp.1 i) ^ 2 +
        ∑ i : Fin d, ((dlnInverseReparam αvec β).ofLp.2 i -
          (dlnInverseReparam αvec β₀).ofLp.2 i) ^ 2 ≤ 2 * (d : ℝ) * δ
    rw [← Finset.sum_add_distrib]
    have hsum_le : ∑ i : Fin d,
        (((dlnInverseReparam αvec β).ofLp.1 i - (dlnInverseReparam αvec β₀).ofLp.1 i) ^ 2 +
          ((dlnInverseReparam αvec β).ofLp.2 i - (dlnInverseReparam αvec β₀).ofLp.2 i) ^ 2) ≤
        ∑ _i : Fin d, 2 * δ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdiff_i : |β i - β₀ i| ≤ δ := by
        rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
        exact (PiLp.norm_apply_le (β - β₀) i).trans (by simpa [dist_eq_norm] using hβ.le)
      exact (hcoord i).trans (mul_le_mul_of_nonneg_left hdiff_i zero_le_two)
    refine hsum_le.trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hdist_sq_lt : dist (dlnInverseReparam αvec β) (dlnInverseReparam αvec β₀) ^ 2 < ε ^ 2 := by
    refine hdist_sq.trans_lt ?_
    have hδ_le : δ ≤ ε ^ 2 / (2 * ((d : ℝ) + 1)) := min_le_right _ _
    have h1 : 2 * (d : ℝ) * δ ≤ 2 * (d : ℝ) * (ε ^ 2 / (2 * ((d : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hδ_le (by positivity)
    have h2 : 2 * (d : ℝ) * (ε ^ 2 / (2 * ((d : ℝ) + 1))) < ε ^ 2 := by
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      calc 2 * (d : ℝ) * (ε ^ 2 / (2 * ((d : ℝ) + 1)))
          = ((d : ℝ) / ((d : ℝ) + 1)) * ε ^ 2 := by field_simp [hd1.ne']
        _ < 1 * ε ^ 2 := mul_lt_mul_of_pos_right ((div_lt_one hd1).2 (by linarith))
            (sq_pos_of_ne_zero hε.ne')
        _ = ε ^ 2 := one_mul _
    exact h1.trans_lt h2
  nlinarith [dist_nonneg (x := dlnInverseReparam αvec β) (y := dlnInverseReparam αvec β₀)]

private lemma weightSpace_ext {d : ℕ} {w₁ w₂ : WeightSpace d}
    (h1 : ∀ i, (WithLp.equiv 2 _ w₁).1 i = (WithLp.equiv 2 _ w₂).1 i)
    (h2 : ∀ i, (WithLp.equiv 2 _ w₁).2 i = (WithLp.equiv 2 _ w₂).2 i) : w₁ = w₂ :=
  (WithLp.equiv 2 _).injective (Prod.ext (PiLp.ext h1) (PiLp.ext h2))

@[simp] private lemma weight_add_fst {d : ℕ} (x y : WeightSpace d) (i : Fin d) :
    (WithLp.equiv 2 _ (x + y)).1 i = (WithLp.equiv 2 _ x).1 i + (WithLp.equiv 2 _ y).1 i := rfl

@[simp] private lemma weight_add_snd {d : ℕ} (x y : WeightSpace d) (i : Fin d) :
    (WithLp.equiv 2 _ (x + y)).2 i = (WithLp.equiv 2 _ x).2 i + (WithLp.equiv 2 _ y).2 i := rfl

@[simp] private lemma weight_smul_fst {d : ℕ} (c : ℝ) (x : WeightSpace d) (i : Fin d) :
    (WithLp.equiv 2 _ (c • x)).1 i = c * (WithLp.equiv 2 _ x).1 i := rfl

@[simp] private lemma weight_smul_snd {d : ℕ} (c : ℝ) (x : WeightSpace d) (i : Fin d) :
    (WithLp.equiv 2 _ (c • x)).2 i = c * (WithLp.equiv 2 _ x).2 i := rfl

private def sign1 (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma sign1_sq (x : ℝ) : sign1 x ^ 2 = 1 := by
  dsimp [sign1]
  split_ifs <;> norm_num

private def swapSign {d : ℕ} (w₀ : WeightSpace d) (i : Fin d) : ℝ :=
  if |(WithLp.equiv 2 _ w₀).1 i| ≥ |(WithLp.equiv 2 _ w₀).2 i|
  then sign1 ((WithLp.equiv 2 _ w₀).1 i)
  else sign1 ((WithLp.equiv 2 _ w₀).2 i)

private lemma swapSign_sq {d : ℕ} (w₀ : WeightSpace d) (i : Fin d) :
    swapSign w₀ i ^ 2 = 1 := by
  dsimp [swapSign]
  split_ifs <;> exact sign1_sq _

private def weightPermuteFun {d : ℕ} (w₀ w : WeightSpace d) : WeightSpace d :=
  (WithLp.equiv 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).symm
    (WithLp.toLp 2 fun i ↦ swapSign w₀ i *
      (if |(WithLp.equiv 2 _ w₀).1 i| ≥ |(WithLp.equiv 2 _ w₀).2 i|
       then (WithLp.equiv 2 _ w).1 i else (WithLp.equiv 2 _ w).2 i),
     WithLp.toLp 2 fun i ↦ swapSign w₀ i *
      (if |(WithLp.equiv 2 _ w₀).1 i| ≥ |(WithLp.equiv 2 _ w₀).2 i|
       then (WithLp.equiv 2 _ w).2 i else (WithLp.equiv 2 _ w).1 i))

private lemma weightPermuteFun_fst {d : ℕ} (w₀ w : WeightSpace d) (i : Fin d) :
    (WithLp.equiv 2 _ (weightPermuteFun w₀ w)).1 i =
      swapSign w₀ i * (if |(WithLp.equiv 2 _ w₀).1 i| ≥ |(WithLp.equiv 2 _ w₀).2 i|
        then (WithLp.equiv 2 _ w).1 i else (WithLp.equiv 2 _ w).2 i) := rfl

private lemma weightPermuteFun_snd {d : ℕ} (w₀ w : WeightSpace d) (i : Fin d) :
    (WithLp.equiv 2 _ (weightPermuteFun w₀ w)).2 i =
      swapSign w₀ i * (if |(WithLp.equiv 2 _ w₀).1 i| ≥ |(WithLp.equiv 2 _ w₀).2 i|
        then (WithLp.equiv 2 _ w).2 i else (WithLp.equiv 2 _ w).1 i) := rfl

private lemma weightPermuteFun_involutive {d : ℕ} (w₀ w : WeightSpace d) :
    weightPermuteFun w₀ (weightPermuteFun w₀ w) = w := by
  refine weightSpace_ext (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [weightPermuteFun_fst]
    by_cases h : |(WithLp.equiv 2 _ w₀).1 i| ≥ |(WithLp.equiv 2 _ w₀).2 i|
    · simp only [h, ↓reduceIte, weightPermuteFun_fst]
      rw [← mul_assoc, ← sq, swapSign_sq, one_mul]
    · simp only [h, ↓reduceIte, weightPermuteFun_snd]
      rw [← mul_assoc, ← sq, swapSign_sq, one_mul]
  · rw [weightPermuteFun_snd]
    by_cases h : |(WithLp.equiv 2 _ w₀).1 i| ≥ |(WithLp.equiv 2 _ w₀).2 i|
    · simp only [h, ↓reduceIte, weightPermuteFun_snd]
      rw [← mul_assoc, ← sq, swapSign_sq, one_mul]
    · simp only [h, ↓reduceIte, weightPermuteFun_fst]
      rw [← mul_assoc, ← sq, swapSign_sq, one_mul]

private lemma weightPermuteFun_norm_eq {d : ℕ} (w₀ w : WeightSpace d) :
    ‖weightPermuteFun w₀ w‖ = ‖w‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  refine congrArg Real.sqrt ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  change ∑ i : Fin d, (WithLp.equiv 2 _ (weightPermuteFun w₀ w)).1 i ^ 2 +
      ∑ i : Fin d, (WithLp.equiv 2 _ (weightPermuteFun w₀ w)).2 i ^ 2 =
    ∑ i : Fin d, (WithLp.equiv 2 _ w).1 i ^ 2 + ∑ i : Fin d, (WithLp.equiv 2 _ w).2 i ^ 2
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightPermuteFun_fst, weightPermuteFun_snd]
  by_cases h : |(WithLp.equiv 2 _ w₀).1 i| ≥ |(WithLp.equiv 2 _ w₀).2 i|
  · simp only [h, ↓reduceIte, mul_pow, swapSign_sq, one_mul]
  · simp only [h, ↓reduceIte, mul_pow, swapSign_sq, one_mul]
    ring

private def weightPermuteIso {d : ℕ} (w₀ : WeightSpace d) :
    WeightSpace d ≃ₗᵢ[ℝ] WeightSpace d :=
  let f : WeightSpace d →ₗ[ℝ] WeightSpace d :=
    { toFun := weightPermuteFun w₀
      map_add' x y := by
        refine weightSpace_ext (fun i ↦ ?_) (fun i ↦ ?_)
        · simp only [weightPermuteFun_fst, weight_add_fst, weight_add_snd]
          split_ifs <;> ring
        · simp only [weightPermuteFun_snd, weight_add_fst, weight_add_snd]
          split_ifs <;> ring
      map_smul' c x := by
        refine weightSpace_ext (fun i ↦ ?_) (fun i ↦ ?_)
        · simp only [weightPermuteFun_fst, RingHom.id_apply, weight_smul_fst, weight_smul_snd]
          split_ifs <;> ring
        · simp only [weightPermuteFun_snd, RingHom.id_apply, weight_smul_fst, weight_smul_snd]
          split_ifs <;> ring }
  let e : WeightSpace d ≃ₗ[ℝ] WeightSpace d :=
    { f with
      invFun := weightPermuteFun w₀
      left_inv := weightPermuteFun_involutive w₀
      right_inv := weightPermuteFun_involutive w₀ }
  LinearIsometryEquiv.ofBounds e
    (fun w ↦ (weightPermuteFun_norm_eq w₀ w).le)
    (fun w ↦ (weightPermuteFun_norm_eq w₀ w).le)

private lemma weightPermuteIso_apply {d : ℕ} (w₀ w : WeightSpace d) :
    weightPermuteIso w₀ w = weightPermuteFun w₀ w := rfl

private lemma betaOfWeight_weightPermuteIso {d : ℕ} (w₀ w : WeightSpace d) :
    betaOfWeight (weightPermuteIso w₀ w) = betaOfWeight w := by
  ext i
  rw [betaOfWeight_apply, betaOfWeight_apply, weightPermuteIso_apply,
    weightPermuteFun_fst, weightPermuteFun_snd]
  by_cases h : |(WithLp.equiv 2 _ w₀).1 i| ≥ |(WithLp.equiv 2 _ w₀).2 i|
  · simp only [h, ↓reduceIte]
    calc swapSign w₀ i * (WithLp.equiv 2 _ w).1 i * (swapSign w₀ i * (WithLp.equiv 2 _ w).2 i)
        = swapSign w₀ i ^ 2 * ((WithLp.equiv 2 _ w).1 i * (WithLp.equiv 2 _ w).2 i) := by ring
      _ = (WithLp.equiv 2 _ w).1 i * (WithLp.equiv 2 _ w).2 i := by rw [swapSign_sq, one_mul]
  · simp only [h, ↓reduceIte]
    calc swapSign w₀ i * (WithLp.equiv 2 _ w).2 i * (swapSign w₀ i * (WithLp.equiv 2 _ w).1 i)
        = swapSign w₀ i ^ 2 * ((WithLp.equiv 2 _ w).1 i * (WithLp.equiv 2 _ w).2 i) := by ring
      _ = (WithLp.equiv 2 _ w).1 i * (WithLp.equiv 2 _ w).2 i := by rw [swapSign_sq, one_mul]

private lemma exists_canonReparam_eq {d : ℕ} (w_c : WeightSpace d) :
    ∃ αvec : EuclideanSpace ℝ (Fin d),
      weightPermuteIso w_c (dlnInverseReparam αvec (betaOfWeight w_c)) = w_c := by
  let u_c : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 _ w_c).1
  let v_c : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 _ w_c).2
  let αvec : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ √(|u_c i ^ 2 - v_c i ^ 2| / 2)
  refine ⟨αvec, ?_⟩
  have hcanon : dlnInverseReparam αvec (betaOfWeight w_c) = weightPermuteFun w_c w_c := by
    have hinv_comp : ∀ i : Fin d,
        αvec i ^ 2 = |u_c i ^ 2 - v_c i ^ 2| / 2 := fun i ↦ by
      simp only [αvec]
      exact Real.sq_sqrt (by positivity)
    refine weightSpace_ext (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [weightPermuteFun_fst]
      have hswap : swapSign w_c i =
          if |u_c i| ≥ |v_c i| then sign1 (u_c i) else sign1 (v_c i) := rfl
      change √(αvec i ^ 2 + √(betaOfWeight w_c i ^ 2 + αvec i ^ 4)) =
        swapSign w_c i * (if |u_c i| ≥ |v_c i| then u_c i else v_c i)
      have hpow4 : αvec i ^ 4 = (|u_c i ^ 2 - v_c i ^ 2| / 2) ^ 2 := by
        rw [show αvec i ^ 4 = (αvec i ^ 2) ^ 2 by ring, hinv_comp i]
      rw [hinv_comp i, hpow4]
      by_cases h : |u_c i| ≥ |v_c i|
      · have hsq : v_c i ^ 2 ≤ u_c i ^ 2 := sq_le_sq.2 h
        have habs : |u_c i ^ 2 - v_c i ^ 2| = u_c i ^ 2 - v_c i ^ 2 :=
          abs_of_nonneg (sub_nonneg.2 hsq)
        have hrad : √(betaOfWeight w_c i ^ 2 + (|u_c i ^ 2 - v_c i ^ 2| / 2) ^ 2) =
            (u_c i ^ 2 + v_c i ^ 2) / 2 := by
          rw [habs, betaOfWeight_apply,
            ← Real.sqrt_sq (by positivity : 0 ≤ (u_c i ^ 2 + v_c i ^ 2) / 2)]
          congr 1
          change (u_c i * v_c i) ^ 2 + ((u_c i ^ 2 - v_c i ^ 2) / 2) ^ 2 =
            ((u_c i ^ 2 + v_c i ^ 2) / 2) ^ 2
          ring
        rw [hrad, habs]
        have hsum : (u_c i ^ 2 - v_c i ^ 2) / 2 + (u_c i ^ 2 + v_c i ^ 2) / 2 = u_c i ^ 2 := by
          ring
        rw [hsum, Real.sqrt_sq_eq_abs]
        simp only [hswap, h, ↓reduceIte, sign1]
        change |u_c i| = (if 0 ≤ u_c i then 1 else -1) * u_c i
        split_ifs with h0
        · rw [abs_of_nonneg h0, one_mul]
        · rw [abs_of_neg (not_le.1 h0)]; ring
      · have hlt : |u_c i| < |v_c i| := not_le.1 h
        have hsq : u_c i ^ 2 ≤ v_c i ^ 2 := sq_le_sq.2 hlt.le
        have habs : |u_c i ^ 2 - v_c i ^ 2| = v_c i ^ 2 - u_c i ^ 2 := by
          rw [abs_of_nonpos (sub_nonpos.2 hsq), neg_sub]
        have hrad : √(betaOfWeight w_c i ^ 2 + (|u_c i ^ 2 - v_c i ^ 2| / 2) ^ 2) =
            (v_c i ^ 2 + u_c i ^ 2) / 2 := by
          rw [habs, betaOfWeight_apply,
            ← Real.sqrt_sq (by positivity : 0 ≤ (v_c i ^ 2 + u_c i ^ 2) / 2)]
          congr 1
          change (u_c i * v_c i) ^ 2 + ((v_c i ^ 2 - u_c i ^ 2) / 2) ^ 2 =
            ((v_c i ^ 2 + u_c i ^ 2) / 2) ^ 2
          ring
        rw [hrad, habs]
        have hsum : (v_c i ^ 2 - u_c i ^ 2) / 2 + (v_c i ^ 2 + u_c i ^ 2) / 2 = v_c i ^ 2 := by
          ring
        rw [hsum, Real.sqrt_sq_eq_abs]
        simp only [hswap, h, ↓reduceIte, sign1]
        change |v_c i| = (if 0 ≤ v_c i then 1 else -1) * v_c i
        split_ifs with h0
        · rw [abs_of_nonneg h0, one_mul]
        · rw [abs_of_neg (not_le.1 h0)]; ring
    · rw [weightPermuteFun_snd]
      have hswap : swapSign w_c i =
          if |u_c i| ≥ |v_c i| then sign1 (u_c i) else sign1 (v_c i) := rfl
      change Real.sign (betaOfWeight w_c i) *
          √(-αvec i ^ 2 + √(betaOfWeight w_c i ^ 2 + αvec i ^ 4)) =
        swapSign w_c i * (if |u_c i| ≥ |v_c i| then v_c i else u_c i)
      have hpow4 : αvec i ^ 4 = (|u_c i ^ 2 - v_c i ^ 2| / 2) ^ 2 := by
        rw [show αvec i ^ 4 = (αvec i ^ 2) ^ 2 by ring, hinv_comp i]
      rw [hinv_comp i, hpow4]
      by_cases h : |u_c i| ≥ |v_c i|
      · have hsq : v_c i ^ 2 ≤ u_c i ^ 2 := sq_le_sq.2 h
        have habs : |u_c i ^ 2 - v_c i ^ 2| = u_c i ^ 2 - v_c i ^ 2 :=
          abs_of_nonneg (sub_nonneg.2 hsq)
        have hrad : √(betaOfWeight w_c i ^ 2 + (|u_c i ^ 2 - v_c i ^ 2| / 2) ^ 2) =
            (u_c i ^ 2 + v_c i ^ 2) / 2 := by
          rw [habs, betaOfWeight_apply,
            ← Real.sqrt_sq (by positivity : 0 ≤ (u_c i ^ 2 + v_c i ^ 2) / 2)]
          congr 1
          change (u_c i * v_c i) ^ 2 + ((u_c i ^ 2 - v_c i ^ 2) / 2) ^ 2 =
            ((u_c i ^ 2 + v_c i ^ 2) / 2) ^ 2
          ring
        rw [hrad, habs]
        have hsum : -((u_c i ^ 2 - v_c i ^ 2) / 2) + (u_c i ^ 2 + v_c i ^ 2) / 2 = v_c i ^ 2 := by
          ring
        rw [hsum, Real.sqrt_sq_eq_abs]
        simp only [hswap, h, ↓reduceIte, sign1]
        rcases eq_or_ne (v_c i) 0 with hv0 | hvne
        · simp [hv0]
        · have hune : u_c i ≠ 0 := fun hu0 ↦ by
            have : |v_c i| ≤ 0 := by
              have h' : |v_c i| ≤ |u_c i| := h
              simpa [hu0] using h'
            exact hvne (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
          have hsign_prod : Real.sign (betaOfWeight w_c i) =
              Real.sign (u_c i) * Real.sign (v_c i) := by
            rw [betaOfWeight_apply]
            change Real.sign (u_c i * v_c i) = Real.sign (u_c i) * Real.sign (v_c i)
            rcases lt_or_gt_of_ne hune with hu | hu <;>
              rcases lt_or_gt_of_ne hvne with hv | hv
            · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hu hv), Real.sign_of_neg hu,
                Real.sign_of_neg hv]; ring
            · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hu hv), Real.sign_of_neg hu,
                Real.sign_of_pos hv]; ring
            · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hu hv), Real.sign_of_pos hu,
                Real.sign_of_neg hv]; ring
            · rw [Real.sign_of_pos (mul_pos hu hv), Real.sign_of_pos hu,
                Real.sign_of_pos hv]; ring
          rw [hsign_prod, mul_assoc]
          have hsign_v : Real.sign (v_c i) * |v_c i| = v_c i := by
            rcases lt_or_gt_of_ne hvne with hv | hv
            · rw [Real.sign_of_neg hv, abs_of_neg hv]; ring
            · rw [Real.sign_of_pos hv, abs_of_pos hv, one_mul]
          rw [hsign_v]
          change Real.sign (u_c i) * v_c i = (if 0 ≤ u_c i then 1 else -1) * v_c i
          split_ifs with h0
          · rw [Real.sign_of_pos (lt_of_le_of_ne h0 hune.symm)]
          · rw [Real.sign_of_neg (lt_of_not_ge h0)]
      · have hlt : |u_c i| < |v_c i| := not_le.1 h
        have hsq : u_c i ^ 2 ≤ v_c i ^ 2 := sq_le_sq.2 hlt.le
        have habs : |u_c i ^ 2 - v_c i ^ 2| = v_c i ^ 2 - u_c i ^ 2 := by
          rw [abs_of_nonpos (sub_nonpos.2 hsq), neg_sub]
        have hrad : √(betaOfWeight w_c i ^ 2 + (|u_c i ^ 2 - v_c i ^ 2| / 2) ^ 2) =
            (v_c i ^ 2 + u_c i ^ 2) / 2 := by
          rw [habs, betaOfWeight_apply,
            ← Real.sqrt_sq (by positivity : 0 ≤ (v_c i ^ 2 + u_c i ^ 2) / 2)]
          congr 1
          change (u_c i * v_c i) ^ 2 + ((v_c i ^ 2 - u_c i ^ 2) / 2) ^ 2 =
            ((v_c i ^ 2 + u_c i ^ 2) / 2) ^ 2
          ring
        rw [hrad, habs]
        have hsum : -((v_c i ^ 2 - u_c i ^ 2) / 2) + (v_c i ^ 2 + u_c i ^ 2) / 2 = u_c i ^ 2 := by
          ring
        rw [hsum, Real.sqrt_sq_eq_abs]
        simp only [hswap, h, ↓reduceIte, sign1]
        rcases eq_or_ne (u_c i) 0 with hu0 | hune
        · simp [hu0]
        · have hvne : v_c i ≠ 0 := fun hv0 ↦ by
            have : |u_c i| < 0 := by
              change |u_c i| < |v_c i| at hlt
              simpa [hv0] using hlt
            exact (not_lt_of_ge (abs_nonneg _)) this
          have hsign_prod : Real.sign (betaOfWeight w_c i) =
              Real.sign (v_c i) * Real.sign (u_c i) := by
            rw [betaOfWeight_apply]
            change Real.sign (u_c i * v_c i) = Real.sign (v_c i) * Real.sign (u_c i)
            rcases lt_or_gt_of_ne hune with hu | hu <;>
              rcases lt_or_gt_of_ne hvne with hv | hv
            · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hu hv), Real.sign_of_neg hu,
                Real.sign_of_neg hv]; ring
            · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hu hv), Real.sign_of_neg hu,
                Real.sign_of_pos hv]; ring
            · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hu hv), Real.sign_of_pos hu,
                Real.sign_of_neg hv]; ring
            · rw [Real.sign_of_pos (mul_pos hu hv), Real.sign_of_pos hu,
                Real.sign_of_pos hv]; ring
          rw [hsign_prod, mul_assoc]
          have hsign_u : Real.sign (u_c i) * |u_c i| = u_c i := by
            rcases lt_or_gt_of_ne hune with hu | hu
            · rw [Real.sign_of_neg hu, abs_of_neg hu]; ring
            · rw [Real.sign_of_pos hu, abs_of_pos hu, one_mul]
          rw [hsign_u]
          change Real.sign (v_c i) * u_c i = (if 0 ≤ v_c i then 1 else -1) * u_c i
          split_ifs with h0
          · rw [Real.sign_of_pos (lt_of_le_of_ne h0 hvne.symm)]
          · rw [Real.sign_of_neg (lt_of_not_ge h0)]
  rw [weightPermuteIso_apply, hcanon, weightPermuteFun_involutive]

/-- **Proposition 1 (`prop:function_F`)**: Every critical point `w_c` of `F` that is not a global
minimum is a saddle point (neither a local minimum nor a local maximum of `F`), maps to
`β_c = u_c ⊙ v_c` satisfying `|β_c| ⊙ ∇L(β_c) = 0` and
`β_c ∈ argmin_{β_i = 0 for i ∉ supp(β_c)} L(β)`, and the set of critical values `{F(w_c)}` has
at most `2 ^ d` elements. -/
theorem criticalPoint_dlnLoss_saddle_and_constrained_min {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (∀ w_c : WeightSpace d, gradient (dlnLoss X y) w_c = 0 →
      (∃ w : WeightSpace d, dlnLoss X y w < dlnLoss X y w_c) →
      ¬ IsLocalMin (dlnLoss X y) w_c ∧ ¬ IsLocalMax (dlnLoss X y) w_c) ∧
    (∀ w_c : WeightSpace d, gradient (dlnLoss X y) w_c = 0 →
      (∀ i : Fin d, |betaOfWeight w_c i| * quadGrad X y (betaOfWeight w_c) i = 0) ∧
      IsMinOn (quadLoss X y) {β : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, betaOfWeight w_c i = 0 → β i = 0} (betaOfWeight w_c)) ∧
    ({v : ℝ | ∃ w_c : WeightSpace d, gradient (dlnLoss X y) w_c = 0 ∧ dlnLoss X y w_c = v}.Finite ∧
      {v : ℝ | ∃ w_c : WeightSpace d, gradient (dlnLoss X y) w_c = 0 ∧ dlnLoss X y w_c = v}.ncard ≤
        2 ^ d) := by
  have hcrit : ∀ w_c : WeightSpace d, gradient (dlnLoss X y) w_c = 0 →
      (∀ i : Fin d, |betaOfWeight w_c i| * quadGrad X y (betaOfWeight w_c) i = 0) ∧
      IsMinOn (quadLoss X y) {β : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, betaOfWeight w_c i = 0 → β i = 0} (betaOfWeight w_c) := by
    intro w_c hgrad
    rw [gradient_dlnLoss] at hgrad
    have hsnd :
        ∀ i : Fin d, quadGrad X y (betaOfWeight w_c) i * (WithLp.equiv 2 _ w_c).1 i = 0 := by
      intro i
      have h2 := congrArg (fun x : WeightSpace d ↦ (WithLp.equiv 2 _ x).2.ofLp i) hgrad
      change (quadGrad X y (betaOfWeight w_c)).ofLp i *
          ((WithLp.equiv 2 _ w_c).1).ofLp i = 0 at h2
      exact h2
    refine ⟨fun i ↦ ?_, fun β hβ ↦ ?_⟩
    · have hmul : betaOfWeight w_c i * quadGrad X y (betaOfWeight w_c) i = 0 := by
        calc betaOfWeight w_c i * quadGrad X y (betaOfWeight w_c) i
            = (quadGrad X y (betaOfWeight w_c) i * (WithLp.equiv 2 _ w_c).1 i) *
                (WithLp.equiv 2 _ w_c).2 i := by rw [betaOfWeight_apply]; ring
          _ = 0 := by rw [hsnd i, zero_mul]
      by_cases hq : quadGrad X y (betaOfWeight w_c) i = 0
      · simp only [hq, mul_zero]
      · have hbi : betaOfWeight w_c i = 0 := (mul_eq_zero.1 hmul).resolve_right hq
        simp only [hbi, abs_zero, zero_mul]
    · have hinner : ⟪quadGrad X y (betaOfWeight w_c), β - betaOfWeight w_c⟫_ℝ = 0 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
        by_cases hbi : betaOfWeight w_c i = 0
        · simp only [hbi, hβ i hbi, sub_self, zero_mul]
        · have hqi : quadGrad X y (betaOfWeight w_c) i = 0 := by
            have hmul : betaOfWeight w_c i * quadGrad X y (betaOfWeight w_c) i = 0 := by
              calc betaOfWeight w_c i * quadGrad X y (betaOfWeight w_c) i
                  = (quadGrad X y (betaOfWeight w_c) i * (WithLp.equiv 2 _ w_c).1 i) *
                      (WithLp.equiv 2 _ w_c).2 i := by rw [betaOfWeight_apply]; ring
                _ = 0 := by rw [hsnd i, zero_mul]
            exact (mul_eq_zero.1 hmul).resolve_left hbi
          simp only [hqi, mul_zero]
      have ht := quadLoss_taylor X y (betaOfWeight w_c) β
      have hquad_nn : 0 ≤ (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
          ⟪β - betaOfWeight w_c, matrixRow X i⟫_ℝ ^ 2 := by positivity
      change quadLoss X y (betaOfWeight w_c) ≤ quadLoss X y β
      linarith
  refine ⟨?_, hcrit, ?_⟩
  · intro w_c _ ⟨w_star, hw_star⟩
    let β_c := betaOfWeight w_c
    let β_s := betaOfWeight w_star
    have hL_lt : quadLoss X y β_s < quadLoss X y β_c := hw_star
    obtain ⟨αvec, hcanon⟩ := exists_canonReparam_eq w_c
    have hlocal_beta : ∀ (hmin : IsLocalMin (dlnLoss X y) w_c), IsLocalMin (quadLoss X y) β_c := by
      intro hmin
      have hcomp : ContinuousAt (fun β ↦ weightPermuteIso w_c (dlnInverseReparam αvec β)) β_c :=
        (weightPermuteIso w_c).continuous.continuousAt.comp
          (continuousAt_dlnInverseReparam αvec β_c)
      have htend : Tendsto (fun β ↦ weightPermuteIso w_c (dlnInverseReparam αvec β))
          (𝓝 β_c) (𝓝 w_c) := by
        convert hcomp.tendsto using 2
        exact hcanon.symm
      have hev := htend.eventually hmin
      refine hev.mono fun β hβ ↦ ?_
      change dlnLoss X y w_c ≤ dlnLoss X y (weightPermuteIso w_c (dlnInverseReparam αvec β)) at hβ
      rw [dlnLoss_def, dlnLoss_def, betaOfWeight_weightPermuteIso,
        betaOfWeight_dlnInverseReparam] at hβ
      exact hβ
    have hlocal_max_beta : ∀ (hmax : IsLocalMax (dlnLoss X y) w_c),
        IsLocalMax (quadLoss X y) β_c := by
      intro hmax
      have hcomp : ContinuousAt (fun β ↦ weightPermuteIso w_c (dlnInverseReparam αvec β)) β_c :=
        (weightPermuteIso w_c).continuous.continuousAt.comp
          (continuousAt_dlnInverseReparam αvec β_c)
      have htend : Tendsto (fun β ↦ weightPermuteIso w_c (dlnInverseReparam αvec β))
          (𝓝 β_c) (𝓝 w_c) := by
        convert hcomp.tendsto using 2
        exact hcanon.symm
      have hev := htend.eventually hmax
      refine hev.mono fun β hβ ↦ ?_
      change dlnLoss X y (weightPermuteIso w_c (dlnInverseReparam αvec β)) ≤ dlnLoss X y w_c at hβ
      rw [dlnLoss_def, dlnLoss_def, betaOfWeight_weightPermuteIso,
        betaOfWeight_dlnInverseReparam] at hβ
      exact hβ
    refine ⟨fun hmin ↦ ?_, fun hmax ↦ ?_⟩
    · have hminL := hlocal_beta hmin
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 hminL
      have hne : β_s - β_c ≠ 0 := by
        intro h0
        have heq : β_s = β_c := sub_eq_zero.1 h0
        linarith [heq ▸ hL_lt]
      let t := min (1 / 2 : ℝ) (r / (2 * ‖β_s - β_c‖))
      have ht_pos : 0 < t :=
        lt_min (by norm_num) (div_pos hr_pos (mul_pos zero_lt_two (norm_pos_iff.2 hne)))
      have hdist : dist ((1 - t) • β_c + t • β_s) β_c < r := by
        have hsub : (1 - t) • β_c + t • β_s - β_c = t • (β_s - β_c) := by module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖β_s - β_c‖ ≤ (r / (2 * ‖β_s - β_c‖)) * ‖β_s - β_c‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ = r / 2 := by field_simp [(norm_pos_iff.2 hne).ne']
          _ < r := half_lt_self hr_pos
      have ha_nn : 0 ≤ 1 - t := by
        linarith [min_le_left (1 / 2 : ℝ) (r / (2 * ‖β_s - β_c‖))]
      have hconv := (convexOn_quadLoss X y).2 (Set.mem_univ β_c) (Set.mem_univ β_s)
        ha_nn ht_pos.le (by ring)
      have hge := hr hdist
      have hlt : (1 - t) * quadLoss X y β_c + t * quadLoss X y β_s < quadLoss X y β_c := by
        nlinarith [ht_pos, hL_lt]
      simp only [smul_eq_mul] at hconv
      linarith
    · have hmaxL := hlocal_max_beta hmax
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 hmaxL
      have hne : β_s - β_c ≠ 0 := by
        intro h0
        have heq : β_s = β_c := sub_eq_zero.1 h0
        linarith [heq ▸ hL_lt]
      let t := min (1 / 2 : ℝ) (r / (2 * ‖β_s - β_c‖))
      have ht_pos : 0 < t :=
        lt_min (by norm_num) (div_pos hr_pos (mul_pos zero_lt_two (norm_pos_iff.2 hne)))
      have hdist_pos : dist (β_c + t • (β_s - β_c)) β_c < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖β_s - β_c‖ ≤ (r / (2 * ‖β_s - β_c‖)) * ‖β_s - β_c‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ = r / 2 := by field_simp [(norm_pos_iff.2 hne).ne']
          _ < r := half_lt_self hr_pos
      have hdist_neg : dist (β_c - t • (β_s - β_c)) β_c < r := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖β_s - β_c‖ ≤ (r / (2 * ‖β_s - β_c‖)) * ‖β_s - β_c‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ = r / 2 := by field_simp [(norm_pos_iff.2 hne).ne']
          _ < r := half_lt_self hr_pos
      have hp := hr hdist_pos
      have hm := hr hdist_neg
      have htp := quadLoss_taylor X y β_c (β_c + t • (β_s - β_c))
      have htm := quadLoss_taylor X y β_c (β_c - t • (β_s - β_c))
      have ht1 := quadLoss_taylor X y β_c β_s
      set Q := (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ⟪β_s - β_c, matrixRow X i⟫_ℝ ^ 2
      have hQ_nn : 0 ≤ Q := by positivity
      have htp' : quadLoss X y (β_c + t • (β_s - β_c)) =
          quadLoss X y β_c + t * ⟪quadGrad X y β_c, β_s - β_c⟫_ℝ + t ^ 2 * Q := by
        rw [htp, add_sub_cancel_left, inner_smul_right]
        have hs : ∑ i : Fin n, ⟪t • (β_s - β_c), matrixRow X i⟫_ℝ ^ 2 =
            t ^ 2 * ∑ i : Fin n, ⟪β_s - β_c, matrixRow X i⟫_ℝ ^ 2 := by
          simp_rw [inner_smul_left, starRingEnd_apply, star_trivial, mul_pow, ← Finset.mul_sum]
        rw [hs]; ring
      have htm' : quadLoss X y (β_c - t • (β_s - β_c)) =
          quadLoss X y β_c - t * ⟪quadGrad X y β_c, β_s - β_c⟫_ℝ + t ^ 2 * Q := by
        rw [htm, sub_sub_cancel_left, inner_neg_right, inner_smul_right]
        have hs : ∑ i : Fin n, ⟪-(t • (β_s - β_c)), matrixRow X i⟫_ℝ ^ 2 =
            t ^ 2 * ∑ i : Fin n, ⟪β_s - β_c, matrixRow X i⟫_ℝ ^ 2 := by
          simp_rw [inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial, neg_sq,
            mul_pow, ← Finset.mul_sum]
        rw [hs]; ring
      have hQ0 : Q = 0 := by nlinarith [ht_pos, hp, hm, htp', htm', hQ_nn]
      have hg_neg : ⟪quadGrad X y β_c, β_s - β_c⟫_ℝ < 0 := by
        have ht1' : quadLoss X y β_s = quadLoss X y β_c + ⟪quadGrad X y β_c, β_s - β_c⟫_ℝ + Q := ht1
        linarith
      nlinarith [ht_pos, hm, htm', hQ0, hg_neg]
  · classical
    let suppOf : WeightSpace d → Finset (Fin d) :=
      fun w ↦ Finset.univ.filter fun i : Fin d ↦ betaOfWeight w i ≠ 0
    let valOfSupp : Finset (Fin d) → ℝ := fun S ↦
      if h : ∃ w_c : WeightSpace d, gradient (dlnLoss X y) w_c = 0 ∧ suppOf w_c = S
      then dlnLoss X y h.choose else 0
    have hsub : {v : ℝ | ∃ w_c : WeightSpace d, gradient (dlnLoss X y) w_c = 0 ∧
        dlnLoss X y w_c = v} ⊆ (Finset.univ.image valOfSupp : Set ℝ) := by
      rintro v ⟨w_c, hgrad, rfl⟩
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨suppOf w_c, Finset.mem_univ _, ?_⟩)
      dsimp [valOfSupp]
      split_ifs with hex'
      · have h1 := (hcrit _ hex'.choose_spec.1).2
        have h2 := (hcrit _ hgrad).2
        have heq_supp : suppOf hex'.choose = suppOf w_c := hex'.choose_spec.2
        have hm1 : ∀ i : Fin d, betaOfWeight hex'.choose i = 0 → betaOfWeight w_c i = 0 := by
          intro i hi
          by_contra hne
          have : i ∈ suppOf w_c := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
          rw [← heq_supp, Finset.mem_filter] at this
          exact this.2 hi
        have hm2 : ∀ i : Fin d, betaOfWeight w_c i = 0 → betaOfWeight hex'.choose i = 0 := by
          intro i hi
          by_contra hne
          have : i ∈ suppOf hex'.choose := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
          rw [heq_supp, Finset.mem_filter] at this
          exact this.2 hi
        exact le_antisymm (h1 hm1) (h2 hm2)
      · exact absurd ⟨w_c, hgrad, rfl⟩ hex'
    have hfin : (Finset.univ.image valOfSupp : Set ℝ).Finite := Finset.finite_toSet _
    refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp [Fintype.card_finset])

/-! ### Auxiliary Uniqueness Remark (`app:addit_lemma`) -/

/-- Repaired version of `app:addit_lemma`: if every subset of columns of size `≤ min n d` is
linearly independent, then for every support `ξ : Finset (Fin d)` of size `≤ n`, the subspace
minimizer is unique. -/
theorem unique_subspaceMin_of_linIndep_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n))
    (hli : ∀ S : Finset (Fin d), S.card ≤ min n d →
      LinearIndependent ℝ (fun j : S ↦ matrixCol X j))
    {ξ : Finset (Fin d)} (hξ_le : ξ.card ≤ n)
    {β₁ β₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : IsMinOn (quadLoss X y) {β | ∀ i, i ∉ ξ → β i = 0} β₁)
    (h2 : IsMinOn (quadLoss X y) {β | ∀ i, i ∉ ξ → β i = 0} β₂)
    (hsupp1 : ∀ i, i ∉ ξ → β₁ i = 0) (hsupp2 : ∀ i, i ∉ ξ → β₂ i = 0) :
    β₁ = β₂ := by
  have hmid : (2 : ℝ)⁻¹ • (β₁ + β₂) ∈ {β : EuclideanSpace ℝ (Fin d) | ∀ i, i ∉ ξ → β i = 0} := by
    intro i hi
    simp [hsupp1 i hi, hsupp2 i hi]
  have hloss_eq : quadLoss X y β₁ = quadLoss X y β₂ := le_antisymm (h1 hsupp2) (h2 hsupp1)
  have hloss_mid_ge : quadLoss X y β₁ ≤ quadLoss X y ((2 : ℝ)⁻¹ • (β₁ + β₂)) := h1 hmid
  have hdiff : 0 = (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
      ⟪(2 : ℝ)⁻¹ • (β₁ - β₂), matrixRow X i⟫_ℝ ^ 2 := by
    have ht := quadLoss_taylor X y ((2 : ℝ)⁻¹ • (β₁ + β₂)) β₁
    have ht2 := quadLoss_taylor X y ((2 : ℝ)⁻¹ • (β₁ + β₂)) β₂
    have hsub1 : β₁ - (2 : ℝ)⁻¹ • (β₁ + β₂) = (2 : ℝ)⁻¹ • (β₁ - β₂) := by
      ext i; simp; ring
    have hsub2 : β₂ - (2 : ℝ)⁻¹ • (β₁ + β₂) = -((2 : ℝ)⁻¹ • (β₁ - β₂)) := by
      ext i; simp; ring
    rw [hsub1] at ht
    rw [hsub2] at ht2
    have hsum := congrArg₂ (· + ·) ht ht2
    have hneg_inner : ⟪quadGrad X y ((2 : ℝ)⁻¹ • (β₁ + β₂)), -((2 : ℝ)⁻¹ • (β₁ - β₂))⟫_ℝ =
        -⟪quadGrad X y ((2 : ℝ)⁻¹ • (β₁ + β₂)), (2 : ℝ)⁻¹ • (β₁ - β₂)⟫_ℝ := inner_neg_right _ _
    have hsq_neg : ∑ i : Fin n, ⟪-((2 : ℝ)⁻¹ • (β₁ - β₂)), matrixRow X i⟫_ℝ ^ 2 =
        ∑ i : Fin n, ⟪(2 : ℝ)⁻¹ • (β₁ - β₂), matrixRow X i⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_neg_left, neg_sq]
    rw [hneg_inner, hsq_neg] at hsum
    have hnn : 0 ≤ (2 * (n : ℝ))⁻¹ *
        ∑ i : Fin n, ⟪(2 : ℝ)⁻¹ • (β₁ - β₂), matrixRow X i⟫_ℝ ^ 2 := by positivity
    linarith
  have hξ_min : ξ.card ≤ min n d := le_min hξ_le (by simpa using Finset.card_le_univ ξ)
  have hlin_ind := hli ξ hξ_min
  by_cases hn0 : n = 0
  · subst hn0
    ext i
    have hi : i ∉ ξ := fun h ↦ by
      have hcard := Finset.card_pos.2 ⟨i, h⟩
      omega
    rw [hsupp1 i hi, hsupp2 i hi]
  · have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hsum0 : ∑ i : Fin n, ⟪(2 : ℝ)⁻¹ • (β₁ - β₂), matrixRow X i⟫_ℝ ^ 2 = 0 := by
      have := congrArg ((2 * (n : ℝ)) * ·) hdiff
      rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
      exact this.symm
    have heach0 : ∀ i : Fin n, ⟪β₁ - β₂, matrixRow X i⟫_ℝ = 0 := fun i ↦ by
      have hi2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).1 hsum0 i
        (Finset.mem_univ i)
      have hi1 := sq_eq_zero_iff.1 hi2
      rw [inner_smul_left] at hi1
      exact (mul_eq_zero.1 hi1).resolve_left (by norm_num)
    have hcomb : (∑ j : ξ, (β₁ j - β₂ j) • matrixCol X j) = 0 := by
      ext i
      have hsum_apply : ∀ (s : Finset ξ) (f : ξ → EuclideanSpace ℝ (Fin n)),
          (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum_apply, PiLp.zero_apply]
      have hrow := heach0 i
      rw [inner_matrixRow_eq] at hrow
      have hsplit : ∑ j : Fin d, X i j * (β₁ - β₂) j =
          ∑ j : ξ, (β₁ j - β₂ j) * X i j := by
        have hsum_univ : ∑ j : Fin d, X i j * (β₁ - β₂) j =
            ∑ j ∈ ξ, (β₁ j - β₂ j) * X i j := by
          rw [← Finset.sum_subset (Finset.subset_univ ξ)]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [PiLp.sub_apply]
            ring
          · intro j _ hj
            simp [PiLp.sub_apply, hsupp1 j hj, hsupp2 j hj]
        have hsum_coe : ∑ j : ξ, (β₁ j - β₂ j) * X i j = ∑ j ∈ ξ, (β₁ j - β₂ j) * X i j :=
          Finset.sum_coe_sort ξ (fun j ↦ (β₁ j - β₂ j) * X i j)
        exact hsum_univ.trans hsum_coe.symm
      have hsub : ∑ j : ξ, ((β₁ j - β₂ j) • matrixCol X j) i =
          ∑ j : ξ, (β₁ j - β₂ j) * X i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [matrixCol_apply]
      rw [hsub, ← hsplit, hrow]
    have hcoeff0 := (linearIndependent_iff'.1 hlin_ind) Finset.univ (fun j ↦ β₁ j - β₂ j) hcomb
    ext j
    by_cases hj : j ∈ ξ
    · exact sub_eq_zero.1 (hcoeff0 ⟨j, hj⟩ (Finset.mem_univ _))
    · rw [hsupp1 j hj, hsupp2 j hj]

private lemma exists_interp_of_subset_linIndep {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n))
    (hli : ∀ S : Finset (Fin d), S.card ≤ min n d →
      LinearIndependent ℝ (fun j : S ↦ matrixCol X j))
    {S : Finset (Fin d)} (hS : n ≤ S.card) :
    ∃ β : EuclideanSpace ℝ (Fin d),
      (∀ i, i ∉ S → β i = 0) ∧ quadLoss X y β = 0 ∧
        ∀ i : Fin n, ⟪β, matrixRow X i⟫_ℝ = y i := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, fun _ _ ↦ rfl, ?_, fun i ↦ Fin.elim0 i⟩
    simp [quadLoss_def]
  · have hSd : S.card ≤ d := by simpa using Finset.card_le_univ S
    have hnd : n ≤ d := hS.trans hSd
    obtain ⟨T, hT_mem⟩ := Finset.powersetCard_nonempty.2 hS
    obtain ⟨hTS, hT_card⟩ := Finset.mem_powersetCard.1 hT_mem
    have hT_min : T.card ≤ min n d := by
      rw [hT_card]
      exact le_min le_rfl hnd
    have hT_li : LinearIndependent ℝ (fun j : T ↦ matrixCol X j) := hli T hT_min
    have hcard_eq : Fintype.card T = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [Fintype.card_coe, hT_card, finrank_euclideanSpace_fin]
    have hspan : Submodule.span ℝ (Set.range fun j : T ↦ matrixCol X j) = ⊤ :=
      hT_li.span_eq_top_of_card_eq_finrank' hcard_eq
    have hy_mem : y ∈ Submodule.span ℝ (Set.range fun j : T ↦ matrixCol X j) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy_mem
    let β : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j : Fin d ↦ if hj : j ∈ T then c ⟨j, hj⟩ else 0
    have hβ_supp : ∀ j, j ∉ S → β j = 0 := fun j hj ↦ by
      dsimp [β]
      exact dite_eq_right fun hT ↦ hj (hTS hT)
    have hinner : ∀ i : Fin n, ⟪β, matrixRow X i⟫_ℝ = y i := fun i ↦ by
      rw [inner_matrixRow_eq]
      have hsum_T : ∑ j : Fin d, X i j * β j = ∑ j ∈ T, X i j * β j := by
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        intro j _ hjT
        simp [β, hjT]
      have hsum_apply : ∀ (s : Finset T) (f : T → EuclideanSpace ℝ (Fin n)),
          (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      calc ∑ j : Fin d, X i j * β j = ∑ j ∈ T, X i j * β j := hsum_T
        _ = ∑ j : T, X i j.1 * β j.1 :=
            (Finset.sum_coe_sort T (fun j ↦ X i j * β j)).symm
        _ = ∑ j : T, (c j • matrixCol X j.1) i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [β, dite_eq_left j.2,
              PiLp.smul_apply, smul_eq_mul, matrixCol_apply]
            ring
        _ = (∑ j : T, c j • matrixCol X j.1) i := (hsum_apply Finset.univ _).symm
        _ = y i := by rw [hc]
    have hloss : quadLoss X y β = 0 := by
      rw [quadLoss_def]
      have hsum0 : ∑ i : Fin n, (⟪β, matrixRow X i⟫_ℝ - y i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hinner i, sub_self, zero_pow two_ne_zero]
      rw [hsum0, mul_zero]
    exact ⟨β, hβ_supp, hloss, hinner⟩

/-- Overparameterized (`n ≤ d`) global-minimum property (`Appendix/appendix.tex` line 150): if
every column subset of size `≤ min n d` is linearly independent and `n ≤ d`, then any global
minimizer `βstar` of `L` interpolates the data (`X βstar = y`) and achieves zero loss. -/
theorem quadLoss_eq_zero_of_isMinOn_of_linIndep_le {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (hli : ∀ S : Finset (Fin d), S.card ≤ min n d →
      LinearIndependent ℝ (fun j : S ↦ matrixCol X j))
    (hnd : n ≤ d) {βstar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (quadLoss X y) univ βstar) :
    quadLoss X y βstar = 0 ∧ ∀ i : Fin n, ⟪βstar, matrixRow X i⟫_ℝ = y i := by
  obtain ⟨β₀, _, hβ₀_loss, _⟩ := exists_interp_of_subset_linIndep X y hli
    (S := Finset.univ) (by simpa using hnd)
  have hle : quadLoss X y βstar ≤ 0 := hβ₀_loss ▸ hmin (Set.mem_univ β₀)
  have h0 : quadLoss X y βstar = 0 := le_antisymm hle (quadLoss_nonneg X y βstar)
  refine ⟨h0, fun i ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    exact Fin.elim0 i
  · have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    rw [quadLoss_def] at h0
    have hsum0 : ∑ k : Fin n, (⟪βstar, matrixRow X k⟫_ℝ - y k) ^ 2 = 0 :=
      (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hn_pos.ne')
    have hi2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).1 hsum0 i
      (Finset.mem_univ i)
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hi2)

/-- Support bound `(1)` from `Appendix/appendix.tex` line 150: under repaired `app:addit_lemma`,
any constrained minimizer `β_c` over `{β | ∀ i, β_c i = 0 → β i = 0}` with positive loss
`0 < quadLoss X y β_c` has strictly fewer than `n` nonzero entries. -/
theorem support_card_lt_of_isMinOn_of_pos_loss {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (hli : ∀ S : Finset (Fin d), S.card ≤ min n d →
      LinearIndependent ℝ (fun j : S ↦ matrixCol X j))
    {β_c : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (quadLoss X y)
      {β : EuclideanSpace ℝ (Fin d) | ∀ i, β_c i = 0 → β i = 0} β_c)
    (hpos : 0 < quadLoss X y β_c) :
    (Finset.univ.filter fun i : Fin d ↦ β_c i ≠ 0).card < n := by
  by_contra hge
  have hle : n ≤ (Finset.univ.filter fun i : Fin d ↦ β_c i ≠ 0).card := not_lt.1 hge
  obtain ⟨β, hβ_supp, hβ_loss, _⟩ := exists_interp_of_subset_linIndep X y hli hle
  have hmem : β ∈ {β' : EuclideanSpace ℝ (Fin d) | ∀ i, β_c i = 0 → β' i = 0} := fun i hi ↦
    hβ_supp i (by simp [hi])
  have hmin_le : quadLoss X y β_c ≤ quadLoss X y β := hmin hmem
  linarith

/-- Unqualified uniqueness in `app:addit_lemma` (`Appendix/appendix.tex` lines 150–154): if every
column subset of size `≤ min n d` is linearly independent and `β_c` minimizes `L` over
`supp(β_c)` with `0 < L(β_c)`, then `β_c` is the unique minimizer on that subspace. -/
theorem unique_subspaceMin_of_pos_loss_of_linIndep_le {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (hli : ∀ S : Finset (Fin d), S.card ≤ min n d →
      LinearIndependent ℝ (fun j : S ↦ matrixCol X j))
    {β_c β : EuclideanSpace ℝ (Fin d)}
    (hmin_c : IsMinOn (quadLoss X y)
      {β' : EuclideanSpace ℝ (Fin d) | ∀ i, β_c i = 0 → β' i = 0} β_c)
    (hpos : 0 < quadLoss X y β_c)
    (hmin : IsMinOn (quadLoss X y)
      {β' : EuclideanSpace ℝ (Fin d) | ∀ i, β_c i = 0 → β' i = 0} β)
    (hsupp : ∀ i, β_c i = 0 → β i = 0) :
    β = β_c := by
  set ξ : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ β_c i ≠ 0
  have hξ_le : ξ.card ≤ n := (support_card_lt_of_isMinOn_of_pos_loss X y hli hmin_c hpos).le
  have hset_eq : {β' : EuclideanSpace ℝ (Fin d) | ∀ i, i ∉ ξ → β' i = 0} =
      {β' : EuclideanSpace ℝ (Fin d) | ∀ i, β_c i = 0 → β' i = 0} := by
    ext β'
    simp [ξ]
  rw [← hset_eq] at hmin_c hmin
  exact unique_subspaceMin_of_linIndep_le X y hli hξ_le hmin hmin_c
    (fun i hi ↦ hsupp i (by simpa [ξ] using hi)) (fun i hi ↦ by simpa [ξ] using hi)

/-- Underparameterized (`d ≤ n`) unqualified uniqueness from `app:addit_lemma`
(`Appendix/appendix.tex` line 148): when `d ≤ n` and every column subset of size `≤ min n d` is
linearly independent, the constrained minimizer over any subset `ξ` is unique. -/
theorem unique_subspaceMin_of_dim_le_of_linIndep_le {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (hli : ∀ S : Finset (Fin d), S.card ≤ min n d →
      LinearIndependent ℝ (fun j : S ↦ matrixCol X j))
    (hdn : d ≤ n) (ξ : Finset (Fin d))
    {β₁ β₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : IsMinOn (quadLoss X y) {β | ∀ i, i ∉ ξ → β i = 0} β₁)
    (h2 : IsMinOn (quadLoss X y) {β | ∀ i, i ∉ ξ → β i = 0} β₂)
    (hsupp1 : ∀ i, i ∉ ξ → β₁ i = 0) (hsupp2 : ∀ i, i ∉ ξ → β₂ i = 0) :
    β₁ = β₂ :=
  unique_subspaceMin_of_linIndep_le X y hli
    ((by simpa using Finset.card_le_univ ξ : ξ.card ≤ d).trans hdn) h1 h2 hsupp1 hsupp2

/-- Finiteness of positive-loss constrained minimizers (`Appendix/appendix.tex` lines 140,
150–154): under repaired `app:addit_lemma`, the set `S_pos` of vectors `β_c` minimizing `L` on
`supp(β_c)` with `0 < L(β_c)` is finite with `S_pos.ncard ≤ ∑ k ∈ range n, d.choose k` and
`S_pos.ncard ≤ 2 ^ d`. -/
theorem finite_pos_loss_subspaceMin_of_linIndep_le {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (hli : ∀ S : Finset (Fin d), S.card ≤ min n d →
      LinearIndependent ℝ (fun j : S ↦ matrixCol X j)) :
    let S_pos : Set (EuclideanSpace ℝ (Fin d)) :=
      {β_c | IsMinOn (quadLoss X y) {β | ∀ i, β_c i = 0 → β i = 0} β_c ∧
        0 < quadLoss X y β_c}
    S_pos.Finite ∧ S_pos.ncard ≤ ∑ k ∈ Finset.range n, d.choose k ∧ S_pos.ncard ≤ 2 ^ d := by
  classical
  intro S_pos
  let suppOf : EuclideanSpace ℝ (Fin d) → Finset (Fin d) :=
    fun β ↦ Finset.univ.filter fun i : Fin d ↦ β i ≠ 0
  let validSupps : Finset (Finset (Fin d)) :=
    Finset.univ.filter fun S : Finset (Fin d) ↦ S.card < n
  let choiceOfSupp : Finset (Fin d) → EuclideanSpace ℝ (Fin d) := fun S ↦
    if h : ∃ β_c ∈ S_pos, suppOf β_c = S then h.choose else 0
  have hsub : S_pos ⊆ (validSupps.image choiceOfSupp : Set (EuclideanSpace ℝ (Fin d))) := by
    intro β_c ⟨hmin_c, hpos_c⟩
    have hlt_n : (suppOf β_c).card < n :=
      support_card_lt_of_isMinOn_of_pos_loss X y hli hmin_c hpos_c
    have hmem_valid : suppOf β_c ∈ validSupps :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt_n⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨suppOf β_c, hmem_valid, ?_⟩)
    have hex : ∃ β' ∈ S_pos, suppOf β' = suppOf β_c := ⟨β_c, ⟨hmin_c, hpos_c⟩, rfl⟩
    dsimp [choiceOfSupp]
    rw [dite_eq_left hex]
    have hmin' := hex.choose_spec.1.1
    have heq_supp : suppOf hex.choose = suppOf β_c := hex.choose_spec.2
    have hsupp_eq : ∀ i : Fin d, hex.choose i = 0 ↔ β_c i = 0 := fun i ↦ by
      have hmem_iff : i ∈ suppOf hex.choose ↔ i ∈ suppOf β_c := by rw [heq_supp]
      simpa [suppOf] using hmem_iff.not
    have hset_eq : {β : EuclideanSpace ℝ (Fin d) | ∀ i, hex.choose i = 0 → β i = 0} =
        {β : EuclideanSpace ℝ (Fin d) | ∀ i, β_c i = 0 → β i = 0} := by
      ext β
      simp only [Set.mem_ofPred_eq, hsupp_eq]
    rw [hset_eq] at hmin'
    exact unique_subspaceMin_of_pos_loss_of_linIndep_le X y hli hmin_c hpos_c hmin'
      fun i hi ↦ (hsupp_eq i).2 hi
  have hfin : (validSupps.image choiceOfSupp : Set (EuclideanSpace ℝ (Fin d))).Finite :=
    Finset.finite_toSet _
  have hvalid_card : validSupps.card = ∑ k ∈ Finset.range n, d.choose k := by
    have hpart : validSupps = (Finset.range n).biUnion fun k ↦
        (Finset.univ : Finset (Fin d)).powersetCard k := by
      ext S
      simp only [validSupps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun hlt ↦ ⟨S.card, hlt, rfl⟩, fun ⟨k, hk, hcard⟩ ↦ hcard ▸ hk⟩
    rw [hpart, Finset.card_biUnion]
    · simp_rw [Finset.card_powersetCard, Finset.card_fin]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro S hSi hSj
      rw [Finset.mem_powersetCard] at hSi hSj
      exact hij (hSi.2.symm.trans hSj.2)
  have hle_sum : S_pos.ncard ≤ ∑ k ∈ Finset.range n, d.choose k := by
    refine (Set.ncard_le_ncard hsub hfin).trans ?_
    rw [Set.ncard_coe_finset, ← hvalid_card]
    exact Finset.card_image_le
  have hle_pow : S_pos.ncard ≤ 2 ^ d := by
    refine (Set.ncard_le_ncard hsub hfin).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    exact (Finset.card_filter_le _ _).trans (by simp [Fintype.card_finset])
  exact ⟨hfin.subset hsub, hle_sum, hle_pow⟩

/-- Finiteness of positive-loss critical predictors `β_c = u_c ⊙ v_c` of `F`
(`Appendix/appendix.tex` line 140): under repaired `app:addit_lemma`, Proposition 1 implies that
there are finitely many critical predictors `β_c = betaOfWeight w_c` with `0 < dlnLoss X y w_c`
(in particular, all non-global-minimum critical predictors), with cardinality at most
`∑ k ∈ range n, d.choose k` and at most `2 ^ d`. -/
theorem finite_pos_loss_critical_beta_of_linIndep_le {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (hli : ∀ S : Finset (Fin d), S.card ≤ min n d →
      LinearIndependent ℝ (fun j : S ↦ matrixCol X j)) :
    let S_crit : Set (EuclideanSpace ℝ (Fin d)) :=
      {β_c | ∃ w_c : WeightSpace d, gradient (dlnLoss X y) w_c = 0 ∧
        0 < dlnLoss X y w_c ∧ betaOfWeight w_c = β_c}
    S_crit.Finite ∧ S_crit.ncard ≤ ∑ k ∈ Finset.range n, d.choose k ∧ S_crit.ncard ≤ 2 ^ d := by
  intro S_crit
  obtain ⟨hfin, hsum, hpow⟩ := finite_pos_loss_subspaceMin_of_linIndep_le X y hli
  have hsub : S_crit ⊆ {β_c : EuclideanSpace ℝ (Fin d) |
      IsMinOn (quadLoss X y) {β | ∀ i, β_c i = 0 → β i = 0} β_c ∧
        0 < quadLoss X y β_c} := by
    rintro β_c ⟨w_c, hgrad, hpos, rfl⟩
    exact ⟨((criticalPoint_dlnLoss_saddle_and_constrained_min X y).2.1 w_c hgrad).2, hpos⟩
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hsum,
    (Set.ncard_le_ncard hsub hfin).trans hpow⟩

/-- Counterexample witnessing that Assumption 2 (`app:addit_lemma`) as literally printed in the
appendix ("smaller than `min n d`") does not suffice for full-support uniqueness when `n = d = 2`:
`X = Matrix.of [[1, 2], [0, 0]]` satisfies general position (`GeneralPosition X`) and linear
independence of all column subsets of size `< min 2 2 = 2`, yet `X` has distinct full-support
minimizers of `L` with positive loss. -/
theorem erratum_strict_lt_min_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 2
      | _, _ => 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    GeneralPosition X ∧
      (∀ S : Finset (Fin 2), S.card < min 2 2 →
        LinearIndependent ℝ (fun j : S ↦ matrixCol X j)) ∧
      ∃ β₁ β₂ : EuclideanSpace ℝ (Fin 2), β₁ ≠ β₂ ∧
        (∀ i : Fin 2, β₁ i ≠ 0 ∧ β₂ i ≠ 0) ∧
        0 < quadLoss X y β₁ ∧
        IsMinOn (quadLoss X y) univ β₁ ∧ IsMinOn (quadLoss X y) univ β₂ := by
  intro X y
  refine ⟨?_, ?_, ?_⟩
  · intro k hk idx σ hσ j₀ hj₀ σ₀ hσ₀ hz
    rw [mem_affineSpan_range_iff] at hz
    obtain ⟨c, hc1, hcz⟩ := hz
    rcases k with _ | _ | k'
    · simp at hc1
    · have hc0 : c 0 = 1 := by simpa using hc1
      have hvec : c 0 • (σ 0 • matrixCol X (idx 0)) = σ₀ • matrixCol X j₀ := by simpa using hcz
      rw [hc0, one_smul] at hvec
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hvec
      simp only [PiLp.smul_apply, smul_eq_mul, matrixCol_apply] at h0
      have hne : j₀ ≠ idx 0 := fun h ↦ hj₀ ⟨0, h.symm⟩
      rcases (by omega : idx 0 = 0 ∨ idx 0 = 1) with hidx | hidx <;>
        fin_cases j₀ <;> rw [hidx] at h0 hne
      · exact hne rfl
      · rcases hσ 0 with h1 | h1 <;> rcases hσ₀ with h2 | h2 <;>
          simp [X, h1, h2] at h0 <;> linarith
      · rcases hσ 0 with h1 | h1 <;> rcases hσ₀ with h2 | h2 <;>
          simp [X, h1, h2] at h0 <;> linarith
      · exact hne rfl
    · have hcard : k' + 2 ≤ 2 := hk.trans (by simp)
      have hk' : k' = 0 := by omega
      subst hk'
      have hbij : Function.Bijective idx :=
        (Fintype.bijective_iff_injective_and_card idx).2 ⟨idx.injective, by simp⟩
      obtain ⟨a, ha⟩ := hbij.2 j₀
      exact hj₀ ⟨a, ha⟩
  · intro S hS
    have hcard : S.card ≤ 1 := Nat.lt_succ_iff.1 (by simpa using hS)
    rw [linearIndependent_iff']
    intro t g hg i hi
    have hsingle : ∀ a ∈ t, a = i := fun a ha ↦ by
      by_contra hne
      have hge : 2 ≤ S.card :=
        Finset.one_lt_card.2 ⟨a.1, a.2, i.1, i.2, Subtype.coe_ne_coe.2 hne⟩
      omega
    rw [Finset.sum_eq_single i (fun a ha hne ↦ absurd (hsingle a ha) hne)
      (fun hni ↦ absurd hi hni)] at hg
    have hcol_ne : matrixCol X i.1 ≠ 0 := by
      intro h0
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      rw [matrixCol_apply] at h00
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi_val | hi_val <;>
        simp [X, hi_val] at h00
    exact (smul_eq_zero.1 hg).resolve_right hcol_ne
  · refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 4], WithLp.toLp 2 ![1 / 3, 1 / 3], ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      norm_num at this
    · intro i
      fin_cases i <;> norm_num
    · have hL1 : quadLoss X y (WithLp.toLp 2 ![1 / 2, 1 / 4]) = 1 / 4 := by
        rw [quadLoss_def]
        simp only [Fin.sum_univ_two, inner_matrixRow_eq, X, y]
        norm_num
      linarith
    · intro β _
      have hL1 : quadLoss X y (WithLp.toLp 2 ![1 / 2, 1 / 4]) = 1 / 4 := by
        rw [quadLoss_def]
        simp only [Fin.sum_univ_two, inner_matrixRow_eq, X, y]
        norm_num
      have hL_ge : 1 / 4 ≤ quadLoss X y β := by
        rw [quadLoss_def]
        simp only [Fin.sum_univ_two, inner_matrixRow_eq, X, y]
        norm_num
        nlinarith [sq_nonneg (β 0 + 2 * β 1 - 1)]
      exact hL1.symm ▸ hL_ge
    · intro β _
      have hL2 : quadLoss X y (WithLp.toLp 2 ![1 / 3, 1 / 3]) = 1 / 4 := by
        rw [quadLoss_def]
        simp only [Fin.sum_univ_two, inner_matrixRow_eq, X, y]
        norm_num
      have hL_ge : 1 / 4 ≤ quadLoss X y β := by
        rw [quadLoss_def]
        simp only [Fin.sum_univ_two, inner_matrixRow_eq, X, y]
        norm_num
        nlinarith [sq_nonneg (β 0 + 2 * β 1 - 1)]
      exact hL2.symm ▸ hL_ge

end Papers.arxiv_2304_00488
