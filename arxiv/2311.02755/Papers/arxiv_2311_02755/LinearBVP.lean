module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nourredine Houari and Faouzi Haddouchi,
   "Solvability of a sixth-order boundary value problem with multi-point and multi-term
   integral boundary conditions", arXiv:2311.02755 (v1), https://arxiv.org/abs/2311.02755.
   Original paper copyright (c) 2023 Nourredine Houari and Faouzi Haddouchi, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2311_02755.GreensFunction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Sixth-Order Boundary Value Problem and Green's Equivalence

Proves $C^6$ regularity lifting for the Volterra integral $\int_0^t (t - s)^5 h(s)\,\mathrm{d}s$
on `[0, 1]` and establishes Lemma 2.6: for $\mu \ne 0$ and continuous
$h : [0, 1] \to \mathbb{R}$, a function $u : \mathbb{R} \to \mathbb{R}$ solves the linear
sixth-order nonlocal boundary value problem `\eqref{eq003}`–`\eqref{eq002}` on `[0, 1]` if and
only if $u(t) = \int_0^1 H(t, s) h(s)\,\mathrm{d}s$ for all $t \in [0, 1]$.

## Main declarations

- `Papers.arxiv_2311_02755.NonlocalBVP6.isLinearBVP6Sol_iff_eq`: Lemma 2.6
  characterizing authentic $C^6([0, 1])$ solutions of `\eqref{eq003}`–`\eqref{eq002}` via
  `NonlocalBVP6.linearSol`.
- `Papers.arxiv_2311_02755.NonlocalBVP6.isLinearBVP6Sol_linearSol`: every `P.linearSol h` for
  continuous $h$ solves `\eqref{eq003}`–`\eqref{eq002}` on `[0, 1]`.

## Source correspondence

All labels refer to `main.tex` (`arXiv:2311.02755v1`):
- Section 2, Lemma 2.6 (`\label{lem1}`, `\eqref{eq003}`–`\eqref{eqsol}`):
  `Papers.arxiv_2311_02755.NonlocalBVP6.isLinearBVP6Sol_iff_eq`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.isLinearBVP6Sol_linearSol`.

## Formalization Notes

None for the statements formalized in this file.
-/

public section

namespace Papers.arxiv_2311_02755

open MeasureTheory Set Filter
open scoped BigOperators

private noncomputable def antiderivPowSub (m : ℕ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (t - s) ^ m * h s

private lemma intervalIntegrable_pow_sub_mul {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc 0 1))
    (m : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ (x - s) ^ m * h s) volume 0 t :=
  ((((continuousOn_const.sub continuousOn_id).pow m).mul hc).mono
    (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

private lemma intervalIntegrable_one_sub_pow_mul {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc 0 1))
    (n : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ (1 - s) ^ n * h s) volume a b :=
  ((((continuousOn_const.sub continuousOn_id).pow n).mul hc).mono
    (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab

private lemma antiderivPowSub_binomial (m : ℕ) {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    antiderivPowSub m h t = ∑ i ∈ Finset.range (m + 1),
      ((Nat.choose m i : ℝ) * (-1 : ℝ) ^ i * t ^ (m - i)) *
        ∫ s in (0 : ℝ)..t, s ^ i * h s := by
  have hint : ∀ i : ℕ, IntervalIntegrable (fun s ↦ s ^ i * h s) volume 0 t := fun i ↦
    (((continuousOn_pow i).mul hc).mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
      ht.1
  have hexp : ∀ s : ℝ, (t - s) ^ m * h s = ∑ i ∈ Finset.range (m + 1),
      ((Nat.choose m i : ℝ) * (-1 : ℝ) ^ i * t ^ (m - i)) * (s ^ i * h s) := fun s ↦ by
    rw [sub_eq_neg_add, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_eq_neg_one_mul s, mul_pow]
    ring
  rw [antiderivPowSub, intervalIntegral.integral_congr (fun s _ ↦ hexp s),
    intervalIntegral.integral_finsetSum fun i _ ↦ (hint i).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact intervalIntegral.integral_const_mul _ _

private lemma continuousOn_antiderivPowSub (m : ℕ) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (antiderivPowSub m h) (Set.Icc 0 1) := by
  refine ContinuousOn.congr (f := fun t ↦ ∑ i ∈ Finset.range (m + 1),
      ((Nat.choose m i : ℝ) * (-1 : ℝ) ^ i * t ^ (m - i)) * ∫ s in (0 : ℝ)..t, s ^ i * h s)
    ?_ (fun t ht ↦ antiderivPowSub_binomial m hc ht)
  refine continuousOn_finsetSum (Finset.range (m + 1)) fun i _ ↦
    (continuousOn_const.mul (continuousOn_pow (m - i))).mul ?_
  have hint01 : IntegrableOn (fun s ↦ s ^ i * h s) (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ((continuousOn_pow i).mul hc).integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint01
  rwa [Set.uIcc_of_le zero_le_one] at hprim

private lemma hasDerivWithinAt_antiderivPowSub (m : ℕ) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (antiderivPowSub m h)
      (if m = 0 then h t else (m : ℝ) * antiderivPowSub (m - 1) h t) (Set.Icc 0 1) t := by
  have : Fact (t ∈ Set.Icc (0 : ℝ) 1) := ⟨ht⟩
  cases m with
  | zero =>
    simp only [↓reduceIte]
    have h0 : HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, h s) (h t) (Set.Icc 0 1) t :=
      intervalIntegral.integral_hasDerivWithinAt_right
        ((hc.mono (Set.uIcc_of_le ht.1 ▸ Set.Icc_subset_Icc_right ht.2)).intervalIntegrable)
        (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
    refine h0.congr (fun x _ ↦ by simp [antiderivPowSub]) (by simp [antiderivPowSub])
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let F : ℕ → ℝ → ℝ := fun i x ↦ ∫ s in (0 : ℝ)..x, s ^ i * h s
    have hF : ∀ i : ℕ, HasDerivWithinAt (F i) (t ^ i * h t) (Set.Icc 0 1) t := fun i ↦ by
      have hci : ContinuousOn (fun s ↦ s ^ i * h s) (Set.Icc 0 1) := (continuousOn_pow i).mul hc
      exact intervalIntegral.integral_hasDerivWithinAt_right
        ((hci.mono (Set.uIcc_of_le ht.1 ▸ Set.Icc_subset_Icc_right ht.2)).intervalIntegrable)
        (hci.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hci t ht)
    have hterm : ∀ i ∈ Finset.range (k + 2),
        HasDerivWithinAt
          (fun x ↦ ((Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i * x ^ (k + 1 - i)) * F i x)
          (((Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i *
              (((k + 1 - i : ℕ) : ℝ) * t ^ (k + 1 - i - 1))) * F i t +
            ((Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i * t ^ (k + 1 - i)) * (t ^ i * h t))
          (Set.Icc 0 1) t := fun i _ ↦ by
      have hpow : HasDerivWithinAt
          (fun x : ℝ ↦ (Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i * x ^ (k + 1 - i))
          ((Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i *
            (((k + 1 - i : ℕ) : ℝ) * t ^ (k + 1 - i - 1))) (Set.Icc 0 1) t :=
        (hasDerivAt_pow (k + 1 - i) t).hasDerivWithinAt.const_mul _
      exact hpow.mul (hF i)
    have hsum := HasDerivWithinAt.fun_sum hterm
    have hS2 : ∑ i ∈ Finset.range (k + 2),
        ((Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i * t ^ (k + 1 - i)) * (t ^ i * h t) = 0 := by
      have heq : ∀ i ∈ Finset.range (k + 2),
          ((Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i * t ^ (k + 1 - i)) * (t ^ i * h t) =
            ((-1 : ℝ) ^ i * (1 : ℝ) ^ (k + 1 - i) * (Nat.choose (k + 1) i : ℝ)) *
              (t ^ (k + 1) * h t) := fun i hi ↦ by
        have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [one_pow, mul_one]
        calc ((Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i * t ^ (k + 1 - i)) * (t ^ i * h t)
            = ((Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i) *
                (t ^ (k + 1 - i) * t ^ i * h t) := by ring
          _ = ((-1 : ℝ) ^ i * (Nat.choose (k + 1) i : ℝ)) * (t ^ (k + 1) * h t) := by
              rw [← pow_add, Nat.sub_add_cancel hik]; ring
      rw [Finset.sum_congr rfl heq, ← Finset.sum_mul]
      have hbin : (∑ i ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ i * (1 : ℝ) ^ (k + 1 - i) * (Nat.choose (k + 1) i : ℝ)) =
          ((-1 : ℝ) + 1) ^ (k + 1) := by
        rw [add_pow]
      rw [hbin, neg_add_cancel, zero_pow (Nat.succ_ne_zero k), zero_mul]
    have hS1 : ∑ i ∈ Finset.range (k + 2),
        ((Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i *
          (((k + 1 - i : ℕ) : ℝ) * t ^ (k + 1 - i - 1))) * F i t =
        ((k + 1 : ℕ) : ℝ) * antiderivPowSub k h t := by
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zero_mul,
        add_zero, antiderivPowSub_binomial k hc ht, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub1 : k + 1 - i - 1 = k - i := by omega
      have hchoose_nat : Nat.choose (k + 1) i * (k + 1 - i) = (k + 1) * Nat.choose k i :=
        (Nat.choose_succ_right_eq (k + 1) i).symm.trans (Nat.add_one_mul_choose_eq k i).symm
      have hchoose : (Nat.choose (k + 1) i : ℝ) * ((k + 1 - i : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (Nat.choose k i : ℝ) := by
        exact_mod_cast hchoose_nat
      rw [hsub1]
      calc ((Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i *
              (((k + 1 - i : ℕ) : ℝ) * t ^ (k - i))) * F i t
          = ((Nat.choose (k + 1) i : ℝ) * ((k + 1 - i : ℕ) : ℝ)) *
              ((-1 : ℝ) ^ i * t ^ (k - i) * F i t) := by ring
        _ = ((k + 1 : ℕ) : ℝ) *
              (((Nat.choose k i : ℝ) * (-1 : ℝ) ^ i * t ^ (k - i)) * F i t) := by
            rw [hchoose]; ring
    rw [Finset.sum_add_distrib, hS2, add_zero, hS1] at hsum
    refine hsum.congr (fun x hx ↦ antiderivPowSub_binomial (k + 1) hc hx)
      (antiderivPowSub_binomial (k + 1) hc ht)

private lemma antiderivPowSub_contDiffOn (m : ℕ) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) (k : ℕ) (hk : k ≤ m + 1) :
    ContDiffOn ℝ k (antiderivPowSub m h) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin k (antiderivPowSub m h) (Set.Icc 0 1) t =
          if k ≤ m then (Nat.descFactorial m k : ℝ) * antiderivPowSub (m - k) h t
          else (Nat.factorial m : ℝ) * h t := by
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  induction k generalizing m with
  | zero =>
    refine ⟨contDiffOn_zero.mpr (continuousOn_antiderivPowSub m hc), fun t _ ↦ ?_⟩
    simp
  | succ j ih =>
    cases m with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (antiderivPowSub 0 h) (h t) (Set.Icc 0 1) t := fun t ht ↦ by
        simpa using hasDerivWithinAt_antiderivPowSub 0 hc ht
      have hcd1 : ContDiffOn ℝ ((0 : ℕ) + 1 : ℕ) (antiderivPowSub 0 h) (Set.Icc 0 1) := by
        rw [show ((0 + 1 : ℕ) : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from by norm_cast,
          contDiffOn_succ_iff_derivWithin hu]
        refine ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt, fun htop ↦ by simp at htop, ?_⟩
        exact (contDiffOn_zero.mpr hc).congr fun t ht ↦ (hderiv t ht).derivWithin (hu t ht)
      refine ⟨hcd1, fun t ht ↦ ?_⟩
      rw [Nat.zero_add, iteratedDerivWithin_one]
      simp only [show ¬ (1 : ℕ) ≤ 0 by norm_num, ↓reduceIte, Nat.factorial_zero, Nat.cast_one,
        one_mul]
      exact (hderiv t ht).derivWithin (hu t ht)
    | succ m' =>
      obtain ⟨ih_cd, ih_val⟩ := ih m' (by omega)
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (antiderivPowSub (m' + 1) h) ((m' + 1 : ℝ) * antiderivPowSub m' h t)
            (Set.Icc 0 1) t := fun t ht ↦ by
        simpa using hasDerivWithinAt_antiderivPowSub (m' + 1) hc ht
      have hderiv_eq : Set.EqOn (derivWithin (antiderivPowSub (m' + 1) h) (Set.Icc 0 1))
          (fun t ↦ (m' + 1 : ℝ) * antiderivPowSub m' h t) (Set.Icc 0 1) := fun t ht ↦
        (hderiv t ht).derivWithin (hu t ht)
      have hcd_succ : ContDiffOn ℝ (j + 1 : ℕ) (antiderivPowSub (m' + 1) h) (Set.Icc 0 1) := by
        rw [show ((j + 1 : ℕ) : WithTop ℕ∞) = (j : WithTop ℕ∞) + 1 from by norm_cast,
          contDiffOn_succ_iff_derivWithin hu]
        refine ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt, fun htop ↦ by simp at htop, ?_⟩
        exact (ih_cd.const_smul (m' + 1 : ℝ)).congr hderiv_eq
      refine ⟨hcd_succ, fun t ht ↦ ?_⟩
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv_eq ht,
        iteratedDerivWithin_const_mul ht hu (m' + 1 : ℝ) (ih_cd t ht), ih_val t ht]
      by_cases hjm : j ≤ m'
      · have hjm1 : j + 1 ≤ m' + 1 := Nat.succ_le_succ hjm
        simp only [hjm, ↓reduceIte, hjm1]
        have hsub : m' + 1 - (j + 1) = m' - j := Nat.succ_sub_succ_eq_sub m' j
        have hdesc : Nat.descFactorial (m' + 1) (j + 1) =
            (m' + 1) * Nat.descFactorial m' j := Nat.succ_descFactorial_succ m' j
        rw [hsub, hdesc, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
      · have hjm1 : ¬ j + 1 ≤ m' + 1 := fun h ↦ hjm (Nat.le_of_succ_le_succ h)
        simp only [hjm, ↓reduceIte, hjm1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, mul_assoc]

private lemma intervalIntegrable_greenKernel_mul {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) (τ : ℝ) :
    IntervalIntegrable (fun s ↦ greenKernel τ s * h s) volume 0 1 :=
  ((continuous_greenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
    hc).intervalIntegrable_of_Icc zero_le_one

private lemma intervalIntegrable_antiderivGreenKernel_mul {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) (τ : ℝ) :
    IntervalIntegrable (fun s ↦ antiderivGreenKernel τ s * h s) volume 0 1 :=
  ((continuous_antiderivGreenKernel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
    hc).intervalIntegrable_of_Icc zero_le_one

private lemma integral_greenKernel_mul_eq {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, greenKernel t s * h s =
      -(1 / 120 : ℝ) * antiderivPowSub 5 h t +
        ((∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * h s) / 120) * t ^ 5 := by
  have h0t : ∫ s in (0 : ℝ)..t, greenKernel t s * h s =
      (1 / 120 : ℝ) * (t ^ 5 * (∫ s in (0 : ℝ)..t, (1 - s) ^ 3 * h s) -
        antiderivPowSub 5 h t) := by
    have heq : Set.EqOn (fun s ↦ greenKernel t s * h s)
        (fun s ↦ (1 / 120 : ℝ) * (t ^ 5 * ((1 - s) ^ 3 * h s) - (t - s) ^ 5 * h s))
        (Set.uIcc 0 t) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      dsimp only
      rw [greenKernel_of_le hs.2]
      ring
    have h1s := intervalIntegrable_one_sub_pow_mul hc 3 ⟨le_rfl, zero_le_one⟩ ht ht.1
    have hts := intervalIntegrable_pow_sub_mul hc 5 t ht
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (h1s.const_mul _) hts, intervalIntegral.integral_const_mul,
      antiderivPowSub]
  have ht1 : ∫ s in t..1, greenKernel t s * h s =
      (1 / 120 : ℝ) * (t ^ 5 * ∫ s in t..1, (1 - s) ^ 3 * h s) := by
    have heq : Set.EqOn (fun s ↦ greenKernel t s * h s)
        (fun s ↦ (1 / 120 : ℝ) * (t ^ 5 * ((1 - s) ^ 3 * h s))) (Set.uIcc t 1) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.2] at hs
      dsimp only
      rw [greenKernel_of_ge hs.1]
      ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_greenKernel_mul hc t).mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2))
    ((intervalIntegrable_greenKernel_mul hc t).mono_set (by
      rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left ht.1))
  have h1s_all := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_one_sub_pow_mul hc 3 ⟨le_rfl, zero_le_one⟩ ht ht.1)
    (intervalIntegrable_one_sub_pow_mul hc 3 ht ⟨zero_le_one, le_rfl⟩ ht.2)
  calc ∫ s in (0 : ℝ)..1, greenKernel t s * h s
      = (∫ s in (0 : ℝ)..t, greenKernel t s * h s) + ∫ s in t..1, greenKernel t s * h s :=
        hadd.symm
    _ = (1 / 120 : ℝ) * (t ^ 5 * (∫ s in (0 : ℝ)..t, (1 - s) ^ 3 * h s) -
          antiderivPowSub 5 h t) +
          (1 / 120 : ℝ) * (t ^ 5 * ∫ s in t..1, (1 - s) ^ 3 * h s) := by
        rw [h0t, ht1]
    _ = -(1 / 120 : ℝ) * antiderivPowSub 5 h t +
          (((∫ s in (0 : ℝ)..t, (1 - s) ^ 3 * h s) +
            ∫ s in t..1, (1 - s) ^ 3 * h s) / 120) * t ^ 5 := by
        ring
    _ = -(1 / 120 : ℝ) * antiderivPowSub 5 h t +
          ((∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * h s) / 120) * t ^ 5 := by
        rw [h1s_all]

private lemma integral_antiderivGreenKernel_mul_eq {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, antiderivGreenKernel t s * h s =
      -(1 / 720 : ℝ) * antiderivPowSub 6 h t +
        ((∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * h s) / 720) * t ^ 6 := by
  have h0t : ∫ s in (0 : ℝ)..t, antiderivGreenKernel t s * h s =
      (1 / 720 : ℝ) * (t ^ 6 * (∫ s in (0 : ℝ)..t, (1 - s) ^ 3 * h s) -
        antiderivPowSub 6 h t) := by
    have heq : Set.EqOn (fun s ↦ antiderivGreenKernel t s * h s)
        (fun s ↦ (1 / 720 : ℝ) * (t ^ 6 * ((1 - s) ^ 3 * h s) - (t - s) ^ 6 * h s))
        (Set.uIcc 0 t) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      dsimp only
      rw [antiderivGreenKernel_of_le hs.2]
      ring
    have h1s := intervalIntegrable_one_sub_pow_mul hc 3 ⟨le_rfl, zero_le_one⟩ ht ht.1
    have hts := intervalIntegrable_pow_sub_mul hc 6 t ht
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (h1s.const_mul _) hts, intervalIntegral.integral_const_mul,
      antiderivPowSub]
  have ht1 : ∫ s in t..1, antiderivGreenKernel t s * h s =
      (1 / 720 : ℝ) * (t ^ 6 * ∫ s in t..1, (1 - s) ^ 3 * h s) := by
    have heq : Set.EqOn (fun s ↦ antiderivGreenKernel t s * h s)
        (fun s ↦ (1 / 720 : ℝ) * (t ^ 6 * ((1 - s) ^ 3 * h s))) (Set.uIcc t 1) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.2] at hs
      dsimp only
      rw [antiderivGreenKernel_of_ge hs.1]
      ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_antiderivGreenKernel_mul hc t).mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2))
    ((intervalIntegrable_antiderivGreenKernel_mul hc t).mono_set (by
      rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left ht.1))
  have h1s_all := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_one_sub_pow_mul hc 3 ⟨le_rfl, zero_le_one⟩ ht ht.1)
    (intervalIntegrable_one_sub_pow_mul hc 3 ht ⟨zero_le_one, le_rfl⟩ ht.2)
  calc ∫ s in (0 : ℝ)..1, antiderivGreenKernel t s * h s
      = (∫ s in (0 : ℝ)..t, antiderivGreenKernel t s * h s) +
          ∫ s in t..1, antiderivGreenKernel t s * h s := hadd.symm
    _ = (1 / 720 : ℝ) * (t ^ 6 * (∫ s in (0 : ℝ)..t, (1 - s) ^ 3 * h s) -
          antiderivPowSub 6 h t) +
          (1 / 720 : ℝ) * (t ^ 6 * ∫ s in t..1, (1 - s) ^ 3 * h s) := by
        rw [h0t, ht1]
    _ = -(1 / 720 : ℝ) * antiderivPowSub 6 h t +
          (((∫ s in (0 : ℝ)..t, (1 - s) ^ 3 * h s) +
            ∫ s in t..1, (1 - s) ^ 3 * h s) / 720) * t ^ 6 := by
        ring
    _ = -(1 / 720 : ℝ) * antiderivPowSub 6 h t +
          ((∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * h s) / 720) * t ^ 6 := by
        rw [h1s_all]

private lemma iteratedDerivWithin_pow_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (m k : ℕ) :
    iteratedDerivWithin k (· ^ m) (Set.Icc 0 1) t = m.descFactorial k * t ^ (m - k) :=
  iteratedDerivWithin_pow ht (uniqueDiffOn_Icc zero_lt_one) m k

private noncomputable def bvp6PolyAnsatz (h : ℝ → ℝ) (κ : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  -(1 / 120 : ℝ) * antiderivPowSub 5 h t + ∑ j : Fin 6, κ j * t ^ j.1

private lemma contDiffOn_bvp6PolyAnsatz {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc 0 1))
    (κ : Fin 6 → ℝ) : ContDiffOn ℝ 6 (bvp6PolyAnsatz h κ) (Set.Icc 0 1) := by
  obtain ⟨hI_cd, _⟩ := antiderivPowSub_contDiffOn 5 hc 6 (by norm_num)
  exact (contDiffOn_const.mul hI_cd).add (ContDiff.contDiffOn (by fun_prop))

private lemma iteratedDerivWithin_bvp6PolyAnsatz {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc 0 1))
    (κ : Fin 6 → ℝ) {k : ℕ} (hk : k ≤ 6) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (bvp6PolyAnsatz h κ) (Set.Icc 0 1) t =
      (if k ≤ 5 then
        -(1 / 120 : ℝ) * ((Nat.descFactorial 5 k : ℝ) * antiderivPowSub (5 - k) h t)
      else -h t) +
      ∑ j : Fin 6, κ j * ((Nat.descFactorial j.1 k : ℝ) * t ^ (j.1 - k)) := by
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨hIk_cd, hIk_val⟩ := antiderivPowSub_contDiffOn 5 hc k hk
  have hpoly_cd : ContDiffOn ℝ k (fun x : ℝ ↦ ∑ j : Fin 6, κ j * x ^ j.1) (Set.Icc 0 1) :=
    ContDiff.contDiffOn (by fun_prop)
  have hterm_cd : ∀ j : Fin 6, ContDiff ℝ k (fun x : ℝ ↦ κ j * x ^ j.1) := fun _ ↦ by fun_prop
  have hsplit : iteratedDerivWithin k (bvp6PolyAnsatz h κ) (Set.Icc 0 1) t =
      -(1 / 120 : ℝ) * iteratedDerivWithin k (antiderivPowSub 5 h) (Set.Icc 0 1) t +
      iteratedDerivWithin k (fun x : ℝ ↦ ∑ j : Fin 6, κ j * x ^ j.1) (Set.Icc 0 1) t := by
    change iteratedDerivWithin k
      ((fun x ↦ -(1 / 120 : ℝ) * antiderivPowSub 5 h x) +
        fun x : ℝ ↦ ∑ j : Fin 6, κ j * x ^ j.1) (Set.Icc 0 1) t = _
    rw [iteratedDerivWithin_add ht hu (contDiffWithinAt_const.mul (hIk_cd t ht)) (hpoly_cd t ht),
      iteratedDerivWithin_const_mul ht hu (-(1 / 120 : ℝ)) (hIk_cd t ht)]
  have hsum_deriv :
      iteratedDerivWithin k (fun x : ℝ ↦ ∑ j : Fin 6, κ j * x ^ j.1) (Set.Icc 0 1) t =
        ∑ j : Fin 6, κ j * ((Nat.descFactorial j.1 k : ℝ) * t ^ (j.1 - k)) := by
    rw [iteratedDerivWithin_fun_sum ht hu fun j _ ↦ (hterm_cd j).contDiffOn t ht]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDerivWithin_const_mul ht hu (κ j)
        ((ContDiff.contDiffOn (by fun_prop : ContDiff ℝ k (fun x : ℝ ↦ x ^ j.1))) t ht),
      iteratedDerivWithin_pow_Icc ht j.1 k]
  rw [hsplit, hIk_val t ht, hsum_deriv]
  split_ifs with hk5
  · rfl
  · norm_num; ring

private lemma isLinearBVP6Sol_iff_polynomial {h u : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) (hu : ContDiffOn ℝ 6 u (Set.Icc 0 1))
    (hode : ∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDerivWithin 6 u (Set.Icc 0 1) t + h t = 0) :
    ∃ κ : Fin 6 → ℝ, Set.EqOn u (bvp6PolyAnsatz h κ) (Set.Icc 0 1) := by
  have hu_uniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let v : ℝ → ℝ := fun t ↦ u t + (1 / 120 : ℝ) * antiderivPowSub 5 h t
  obtain ⟨hI_cd, hI_val⟩ := antiderivPowSub_contDiffOn 5 hc 6 (by norm_num)
  have hv_cd : ContDiffOn ℝ 6 v (Set.Icc 0 1) := hu.add (contDiffOn_const.mul hI_cd)
  have hv6 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDerivWithin 6 v (Set.Icc 0 1) t = 0 := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    change iteratedDerivWithin 6 (u + fun x ↦ (1 / 120 : ℝ) * antiderivPowSub 5 h x)
      (Set.Icc 0 1) t = 0
    rw [iteratedDerivWithin_add htI hu_uniq (hu t htI)
        (contDiffWithinAt_const.mul (hI_cd t htI)),
      iteratedDerivWithin_const_mul htI hu_uniq (1 / 120 : ℝ) (hI_cd t htI), hI_val t htI]
    simp only [show ¬ (6 : ℕ) ≤ 5 by norm_num, ↓reduceIte]
    have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num
    rw [hfac]
    have hode_t := hode t ht
    linarith
  have hv6_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin 6 v (Set.Icc 0 1) t = 0 := by
    have hcont6 : ContinuousOn (iteratedDerivWithin 6 v (Set.Icc 0 1)) (Set.Icc 0 1) :=
      (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu_uniq).mp hv_cd |>.1 6 le_rfl
    intro t ht
    have hclos : Set.Icc (0 : ℝ) 1 = closure (Set.Ioo (0 : ℝ) 1) :=
      (closure_Ioo (zero_ne_one' ℝ)).symm
    exact Set.EqOn.of_subset_closure (fun x hx ↦ hv6 x hx) hcont6 continuousOn_const
      Set.Ioo_subset_Icc_self (hclos ▸ subset_rfl) ht
  have hpoly : ∀ (n : ℕ), n ≤ 6 →
      ∀ (w : ℝ → ℝ), ContDiffOn ℝ n w (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin n w (Set.Icc 0 1) t = 0) →
      ∃ c : Fin n → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, w t = ∑ j : Fin n, c j * t ^ j.1 := by
    intro n
    induction n with
    | zero =>
      intro _ w _ hw
      refine ⟨fun j ↦ Fin.elim0 j, fun t ht ↦ ?_⟩
      simpa using hw t ht
    | succ k ih =>
      intro hk w hw_cd hw_deriv
      have hdk : DifferentiableOn ℝ (iteratedDerivWithin k w (Set.Icc 0 1)) (Set.Icc 0 1) :=
        ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu_uniq).mp hw_cd).2 k
          (Nat.lt_succ_self k)
      have hconst : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          iteratedDerivWithin k w (Set.Icc 0 1) t = iteratedDerivWithin k w (Set.Icc 0 1) 0 :=
        fun t ht ↦ (convex_Icc 0 1).is_const_of_fderivWithin_eq_zero hdk (fun x hx ↦ by
          refine ContinuousLinearMap.ext fun y ↦ ?_
          have hfderiv : fderivWithin ℝ (iteratedDerivWithin k w (Set.Icc 0 1)) (Set.Icc 0 1) x 1 =
              iteratedDerivWithin (k + 1) w (Set.Icc 0 1) x := by
            rw [iteratedDerivWithin_succ]
            rfl
          rw [show y = y • (1 : ℝ) by simp, map_smul, hfderiv, hw_deriv x hx, smul_zero]
          rfl) ht ⟨le_rfl, zero_le_one⟩
      let a : ℝ := iteratedDerivWithin k w (Set.Icc 0 1) 0 / (Nat.factorial k : ℝ)
      let w' : ℝ → ℝ := fun t ↦ w t - a * t ^ k
      have hw'_cd : ContDiffOn ℝ k w' (Set.Icc 0 1) :=
        (hw_cd.of_le (Nat.cast_le.mpr (Nat.le_succ k))).sub (ContDiff.contDiffOn (by fun_prop))
      have hw'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin k w' (Set.Icc 0 1) t = 0 := by
        intro t ht
        change iteratedDerivWithin k (w - fun x : ℝ ↦ a * x ^ k) (Set.Icc 0 1) t = 0
        rw [iteratedDerivWithin_sub ht hu_uniq
            (hw_cd.of_le (Nat.cast_le.mpr (Nat.le_succ k)) t ht)
            ((ContDiff.contDiffOn (by fun_prop : ContDiff ℝ k (fun x : ℝ ↦ a * x ^ k))) t ht),
          iteratedDerivWithin_const_mul ht hu_uniq a
            ((ContDiff.contDiffOn (by fun_prop : ContDiff ℝ k (fun x : ℝ ↦ x ^ k))) t ht),
          iteratedDerivWithin_pow_Icc ht k k, Nat.descFactorial_self, Nat.sub_self, pow_zero,
          mul_one, hconst t ht]
        dsimp only [a]
        have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hfac_ne]
        ring
      obtain ⟨c', hc'⟩ := ih (Nat.le_of_succ_le hk) w' hw'_cd hw'_deriv
      refine ⟨Fin.snoc c' a, fun t ht ↦ ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hcw := hc' t ht
      dsimp only [w'] at hcw
      have hsum_eq : ∑ j : Fin k, (Fin.snoc (α := fun _ ↦ ℝ) c' a j.castSucc) * t ^ j.castSucc.1 =
          ∑ j : Fin k, c' j * t ^ j.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.snoc_castSucc, Fin.val_castSucc]
      rw [hsum_eq, ← hcw, Fin.snoc_last, Fin.val_last]
      ring
  obtain ⟨c, hc_eq⟩ := hpoly 6 le_rfl v hv_cd hv6_Icc
  refine ⟨c, fun t ht ↦ ?_⟩
  have hvt := hc_eq t ht
  have huv : u t = -(1 / 120 : ℝ) * antiderivPowSub 5 h t + v t := by dsimp only [v]; ring
  rw [huv, hvt, bvp6PolyAnsatz]

private lemma linearSol_eq_antideriv_formula (P : NonlocalBVP6) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    P.linearSol h t =
      -(1 / 120 : ℝ) * antiderivPowSub 5 h t +
        ((∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * h s) / 120) * t ^ 5 +
        (1 / P.mu) *
          ((∑ i : Fin (P.m - 1), P.α i *
              (∫ s in (0 : ℝ)..1,
                (antiderivGreenKernel (P.η (P.rightIdx i)) s -
                  antiderivGreenKernel (P.η (P.leftIdx i)) s) * h s)) +
            ∑ j : Fin P.m, P.β j * (∫ s in (0 : ℝ)..1, greenKernel (P.η j) s * h s)) := by
  have hint_G := intervalIntegrable_greenKernel_mul hc
  have hint_K := intervalIntegrable_antiderivGreenKernel_mul hc
  rw [NonlocalBVP6.linearSol_def]
  have heq : Set.EqOn (fun s ↦ P.fullGreenKernel t s * h s)
      (fun s ↦ greenKernel t s * h s +
        (1 / P.mu) * ∑ i : Fin (P.m - 1), P.α i *
          ((antiderivGreenKernel (P.η (P.rightIdx i)) s -
            antiderivGreenKernel (P.η (P.leftIdx i)) s) * h s) +
        (1 / P.mu) * ∑ j : Fin P.m, P.β j * (greenKernel (P.η j) s * h s))
      (Set.uIcc 0 1) := fun s _ ↦ by
    dsimp only
    simp only [NonlocalBVP6.fullGreenKernel_def, add_mul, mul_assoc, Finset.sum_mul]
  have hint_term1 : ∀ i : Fin (P.m - 1), IntervalIntegrable
      (fun s ↦ P.α i *
        ((antiderivGreenKernel (P.η (P.rightIdx i)) s -
          antiderivGreenKernel (P.η (P.leftIdx i)) s) * h s)) volume 0 1 := fun i ↦
    ((continuousOn_const.mul
      ((((continuous_antiderivGreenKernel.comp (continuous_const.prodMk continuous_id)).sub
        (continuous_antiderivGreenKernel.comp
          (continuous_const.prodMk continuous_id))).continuousOn).mul
        hc))).intervalIntegrable_of_Icc zero_le_one
  have hint_term2 : ∀ j : Fin P.m, IntervalIntegrable
      (fun s ↦ P.β j * (greenKernel (P.η j) s * h s)) volume 0 1 := fun j ↦
    (hint_G (P.η j)).const_mul _
  have hint_sum1 : IntervalIntegrable
      (fun s ↦ ∑ i : Fin (P.m - 1), P.α i *
        ((antiderivGreenKernel (P.η (P.rightIdx i)) s -
          antiderivGreenKernel (P.η (P.leftIdx i)) s) * h s)) volume 0 1 := by
    have hfn : (fun s ↦ ∑ i : Fin (P.m - 1), P.α i *
        ((antiderivGreenKernel (P.η (P.rightIdx i)) s -
          antiderivGreenKernel (P.η (P.leftIdx i)) s) * h s)) =
        ∑ i : Fin (P.m - 1), fun s ↦ P.α i *
          ((antiderivGreenKernel (P.η (P.rightIdx i)) s -
            antiderivGreenKernel (P.η (P.leftIdx i)) s) * h s) := by
      ext s; simp
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_term1 i
  have hint_sum2 : IntervalIntegrable
      (fun s ↦ ∑ j : Fin P.m, P.β j * (greenKernel (P.η j) s * h s)) volume 0 1 := by
    have hfn : (fun s ↦ ∑ j : Fin P.m, P.β j * (greenKernel (P.η j) s * h s)) =
        ∑ j : Fin P.m, fun s ↦ P.β j * (greenKernel (P.η j) s * h s) := by
      ext s; simp
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_term2 j
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_add ((hint_G t).add (hint_sum1.const_mul _)) (hint_sum2.const_mul _),
    intervalIntegral.integral_add (hint_G t) (hint_sum1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ ↦ hint_term1 i),
    intervalIntegral.integral_finsetSum (fun j _ ↦ hint_term2 j),
    integral_greenKernel_mul_eq hc ht]
  simp only [intervalIntegral.integral_const_mul]
  ring

private lemma antideriv_five_integral (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) :
    ∫ t in a..b, (-(1 / 120 : ℝ) * antiderivPowSub 5 h t +
        ((∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * h s) / 120) * t ^ 5) =
      ∫ s in (0 : ℝ)..1, (antiderivGreenKernel b s - antiderivGreenKernel a s) * h s := by
  have hint_K := intervalIntegrable_antiderivGreenKernel_mul hc
  have heq_on : Set.EqOn
      (fun t ↦ -(1 / 120 : ℝ) * antiderivPowSub 5 h t +
        ((∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * h s) / 120) * t ^ 5)
      (fun t ↦ ∫ s in (0 : ℝ)..1, greenKernel t s * h s) (Set.uIcc a b) := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    exact (integral_greenKernel_mul_eq hc ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).symm
  rw [intervalIntegral.integral_congr heq_on]
  have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..1, antiderivGreenKernel x s * h s)
        (∫ s in (0 : ℝ)..1, greenKernel t s * h s) (Set.Icc 0 1) t := by
    intro t htI
    have hd1 := (hasDerivWithinAt_antiderivPowSub 6 hc htI).const_mul (-(1 / 720 : ℝ))
    have hd2 := ((hasDerivAt_pow 6 t).hasDerivWithinAt (s := Set.Icc 0 1)).const_mul
      ((∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * h s) / 720)
    refine ((hd1.add hd2).congr
      (fun τ hτ ↦ by simpa only [Pi.add_apply] using integral_antiderivGreenKernel_mul_eq hc hτ)
      (by simpa only [Pi.add_apply] using integral_antiderivGreenKernel_mul_eq hc htI)).congr_deriv
      ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_ofNat]
    rw [integral_greenKernel_mul_eq hc htI]
    ring
  have hcont_G : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..1, greenKernel t s * h s) (Set.Icc 0 1) :=
    ContinuousOn.congr
      ((continuousOn_const.mul (continuousOn_antiderivPowSub 5 hc)).add
        (continuousOn_const.mul (continuousOn_pow 5)))
      fun t ht ↦ integral_greenKernel_mul_eq hc ht
  have hcont_K : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..1, antiderivGreenKernel x s * h s)
      (Set.Icc a b) :=
    (ContinuousOn.congr
      ((continuousOn_const.mul (continuousOn_antiderivPowSub 6 hc)).add
        (continuousOn_const.mul (continuousOn_pow 6)))
      fun t ht ↦ integral_antiderivGreenKernel_mul_eq hc ht).mono (Set.Icc_subset_Icc ha.1 hb.2)
  have hsub_K := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont_K
    (fun t ht ↦ (hF_deriv t (Set.Icc_subset_Icc ha.1 hb.2 (Set.Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds (ha.1.trans_lt ht.1) (lt_of_lt_of_le ht.2 hb.2)))
    ((hcont_G.mono (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)
  rw [hsub_K, ← intervalIntegral.integral_sub (hint_K b) (hint_K a)]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

namespace NonlocalBVP6

/-- When $\mu \neq 0$ and $h$ is continuous on $[0, 1]$, a function $u$ solves the linear
sixth-order nonlocal boundary value problem $u^{(6)} + h = 0$ on $[0, 1]$ if and only if
$u(t) = \int_0^1 H(t, s) h(s)\,\mathrm{d}s$ for all $t \in [0, 1]$. -/
theorem isLinearBVP6Sol_iff_eq (P : NonlocalBVP6) (hμ : P.mu ≠ 0) {h u : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) :
    IsLinearBVP6Sol P h u ↔ Set.EqOn u (P.linearSol h) (Set.Icc 0 1) := by
  let c₁ : ℝ := (∫ s in (0 : ℝ)..1, (1 - s) ^ 3 * h s) / 120
  let C₀ : ℝ := (1 / P.mu) *
    ((∑ i : Fin (P.m - 1), P.α i *
        (∫ s in (0 : ℝ)..1,
          (antiderivGreenKernel (P.η (P.rightIdx i)) s -
            antiderivGreenKernel (P.η (P.leftIdx i)) s) * h s)) +
      ∑ j : Fin P.m, P.β j * (∫ s in (0 : ℝ)..1, greenKernel (P.η j) s * h s))
  let solκ : ℝ → Fin 6 → ℝ := fun C ↦ ![C, 0, 0, 0, 0, c₁]
  have hsolκ_eq : ∀ C t, bvp6PolyAnsatz h (solκ C) t =
      -(1 / 120 : ℝ) * antiderivPowSub 5 h t + c₁ * t ^ 5 + C := fun C t ↦ by
    simp only [bvp6PolyAnsatz, solκ, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
      Fin.val_succ, pow_zero, mul_one, zero_mul, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    ring
  have hlinear_eq : Set.EqOn (P.linearSol h) (bvp6PolyAnsatz h (solκ C₀)) (Set.Icc 0 1) :=
    fun t ht ↦ by rw [hsolκ_eq C₀ t]; exact linearSol_eq_antideriv_formula P hc ht
  have hbc_solForm : ∀ C : ℝ,
      (∑ i : Fin (P.m - 1), P.α i *
          (∫ s in P.η (P.leftIdx i)..P.η (P.rightIdx i), bvp6PolyAnsatz h (solκ C) s)) +
        ∑ j : Fin P.m, P.β j * bvp6PolyAnsatz h (solκ C) (P.η j) =
        P.mu * C₀ + (1 - P.mu) * C := by
    intro C
    have hsplit_int : ∀ i : Fin (P.m - 1),
        ∫ s in P.η (P.leftIdx i)..P.η (P.rightIdx i), bvp6PolyAnsatz h (solκ C) s =
          (∫ r in (0 : ℝ)..1,
            (antiderivGreenKernel (P.η (P.rightIdx i)) r -
              antiderivGreenKernel (P.η (P.leftIdx i)) r) * h r) +
            C * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) := fun i ↦ by
      have ha := P.η_mem_Icc (P.leftIdx i)
      have hb := P.η_mem_Icc (P.rightIdx i)
      have hab := (P.η_left_lt_right i).le
      have hcd_base : ContinuousOn
          (fun s ↦ -(1 / 120 : ℝ) * antiderivPowSub 5 h s + c₁ * s ^ 5) (Set.Icc 0 1) :=
        (continuousOn_const.mul (continuousOn_antiderivPowSub 5 hc)).add
          (continuousOn_const.mul (continuousOn_pow 5))
      have hint_base : IntervalIntegrable
          (fun s ↦ -(1 / 120 : ℝ) * antiderivPowSub 5 h s + c₁ * s ^ 5)
          volume (P.η (P.leftIdx i)) (P.η (P.rightIdx i)) :=
        (hcd_base.mono (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
      simp_rw [hsolκ_eq C]
      rw [intervalIntegral.integral_add hint_base intervalIntegrable_const,
        antideriv_five_integral _ _ ha hb hab hc, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hpt_G : ∀ j : Fin P.m,
        bvp6PolyAnsatz h (solκ C) (P.η j) =
          (∫ r in (0 : ℝ)..1, greenKernel (P.η j) r * h r) + C := fun j ↦ by
      rw [hsolκ_eq C]
      dsimp only [c₁]
      rw [← integral_greenKernel_mul_eq hc (P.η_mem_Icc j)]
    simp_rw [hsplit_int, hpt_G, mul_add, Finset.sum_add_distrib]
    have hC₀_eq : P.mu * C₀ =
        (∑ i : Fin (P.m - 1), P.α i * (∫ r in (0 : ℝ)..1,
          (antiderivGreenKernel (P.η (P.rightIdx i)) r -
            antiderivGreenKernel (P.η (P.leftIdx i)) r) * h r)) +
        ∑ j : Fin P.m, P.β j * (∫ r in (0 : ℝ)..1, greenKernel (P.η j) r * h r) := by
      dsimp only [C₀]
      field_simp [hμ]
    have hmu_eq : 1 - P.mu =
        ∑ i : Fin (P.m - 1), P.α i * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
          ∑ j : Fin P.m, P.β j := by
      rw [P.mu_def]; ring
    have hsum_α : ∑ i : Fin (P.m - 1), P.α i * (C * (P.η (P.rightIdx i) - P.η (P.leftIdx i))) =
        (∑ i : Fin (P.m - 1), P.α i * (P.η (P.rightIdx i) - P.η (P.leftIdx i))) * C := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_β : ∑ j : Fin P.m, P.β j * C = (∑ j : Fin P.m, P.β j) * C := by
      rw [Finset.sum_mul]
    rw [hsum_α, hsum_β]
    calc ((∑ i : Fin (P.m - 1), P.α i * (∫ r in (0 : ℝ)..1,
            (antiderivGreenKernel (P.η (P.rightIdx i)) r -
              antiderivGreenKernel (P.η (P.leftIdx i)) r) * h r)) +
          (∑ i : Fin (P.m - 1), P.α i * (P.η (P.rightIdx i) - P.η (P.leftIdx i))) * C) +
          ((∑ j : Fin P.m, P.β j * (∫ r in (0 : ℝ)..1, greenKernel (P.η j) r * h r)) +
            (∑ j : Fin P.m, P.β j) * C)
        = ((∑ i : Fin (P.m - 1), P.α i * (∫ r in (0 : ℝ)..1,
            (antiderivGreenKernel (P.η (P.rightIdx i)) r -
              antiderivGreenKernel (P.η (P.leftIdx i)) r) * h r)) +
            ∑ j : Fin P.m, P.β j * (∫ r in (0 : ℝ)..1, greenKernel (P.η j) r * h r)) +
          (∑ i : Fin (P.m - 1), P.α i * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
            ∑ j : Fin P.m, P.β j) * C := by ring
      _ = P.mu * C₀ + (1 - P.mu) * C := by rw [← hC₀_eq, ← hmu_eq]
  rw [isLinearBVP6Sol_iff]
  constructor
  · rintro ⟨hu_cd, hu_ode, hu_zero, hu_two, hu_bc⟩
    obtain ⟨κ, hκ⟩ := isLinearBVP6Sol_iff_polynomial hc hu_cd hu_ode
    have hzero_coeff : ∀ k : ℕ, ∀ hk : k ∈ Set.Icc 1 4,
        κ ⟨k, by have := hk.2; omega⟩ = 0 := fun k hk ↦ by
      have hderiv_k := hu_zero k hk
      rw [iteratedDerivWithin_congr hκ ⟨le_rfl, zero_le_one⟩,
        iteratedDerivWithin_bvp6PolyAnsatz hc κ (by have := hk.2; omega) ⟨le_rfl, zero_le_one⟩]
        at hderiv_k
      have hk5 : k ≤ 5 := by have := hk.2; omega
      have h0_ant : antiderivPowSub (5 - k) h 0 = 0 := by simp [antiderivPowSub]
      simp only [hk5, ↓reduceIte, h0_ant, mul_zero, zero_add] at hderiv_k
      have hsum_k : ∑ j : Fin 6, κ j * ((Nat.descFactorial j.1 k : ℝ) * (0 : ℝ) ^ (j.1 - k)) =
          κ ⟨k, by have := hk.2; omega⟩ * (Nat.factorial k : ℝ) := by
        rw [Finset.sum_eq_single ⟨k, by have := hk.2; omega⟩]
        · simp [Nat.descFactorial_self]
        · intro j _ hne
          by_cases hjk : j.1 < k
          · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hjk]
          · have hgt : 0 < j.1 - k := by
              have : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
              omega
            simp [zero_pow hgt.ne']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum_k] at hderiv_k
      have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      exact (mul_eq_zero.mp hderiv_k).resolve_right hfac_ne
    have hκ1 : κ 1 = 0 := hzero_coeff 1 ⟨le_rfl, by norm_num⟩
    have hκ2 : κ 2 = 0 := hzero_coeff 2 ⟨by norm_num, by norm_num⟩
    have hκ3 : κ 3 = 0 := hzero_coeff 3 ⟨by norm_num, by norm_num⟩
    have hκ4 : κ 4 = 0 := hzero_coeff 4 ⟨by norm_num, le_rfl⟩
    have hκ5 : κ 5 = c₁ := by
      have h2 := hu_two
      rw [iteratedDerivWithin_congr hκ ⟨zero_le_one, le_rfl⟩,
        iteratedDerivWithin_bvp6PolyAnsatz hc κ (by norm_num) ⟨zero_le_one, le_rfl⟩,
        Fin.sum_univ_six, hκ1, hκ2, hκ3, hκ4] at h2
      norm_num [antiderivPowSub] at h2
      dsimp only [c₁]
      linarith
    have hκ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = bvp6PolyAnsatz h (solκ (κ 0)) t := fun t ht ↦ by
      rw [hκ ht, bvp6PolyAnsatz, Fin.sum_univ_six, hκ1, hκ2, hκ3, hκ4, hκ5, hsolκ_eq]
      simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, pow_zero, mul_one]
      ring
    have hu0 : u 0 = κ 0 := by
      rw [hκ_eq 0 ⟨le_rfl, zero_le_one⟩, hsolκ_eq]
      simp [antiderivPowSub]
    have hbc_rw :
        (∑ i : Fin (P.m - 1), P.α i * (∫ s in P.η (P.leftIdx i)..P.η (P.rightIdx i), u s)) +
          ∑ j : Fin P.m, P.β j * u (P.η j) =
          (∑ i : Fin (P.m - 1), P.α i * (∫ s in P.η (P.leftIdx i)..P.η (P.rightIdx i),
            bvp6PolyAnsatz h (solκ (κ 0)) s)) +
          ∑ j : Fin P.m, P.β j * bvp6PolyAnsatz h (solκ (κ 0)) (P.η j) := by
      refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      · refine congr_arg _ (intervalIntegral.integral_congr fun s hs ↦ ?_)
        have ha := P.η_mem_Icc (P.leftIdx i)
        have hb := P.η_mem_Icc (P.rightIdx i)
        rw [Set.uIcc_of_le (P.η_left_lt_right i).le] at hs
        exact hκ_eq s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
      · exact congr_arg _ (hκ_eq _ (P.η_mem_Icc j))
    have hbc_id := hbc_solForm (κ 0)
    rw [← hbc_rw, ← hu_bc, hu0] at hbc_id
    have hκ0 : κ 0 = C₀ := by
      have hmul : P.mu * (κ 0 - C₀) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hμ)
    intro t ht
    rw [hκ_eq t ht, hκ0, hlinear_eq ht]
  · intro heq
    have hlinear_cd : ContDiffOn ℝ 6 (P.linearSol h) (Set.Icc 0 1) :=
      (contDiffOn_bvp6PolyAnsatz hc (solκ C₀)).congr hlinear_eq
    have heq_deriv : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin k u (Set.Icc 0 1) t =
          iteratedDerivWithin k (bvp6PolyAnsatz h (solκ C₀)) (Set.Icc 0 1) t := fun k t ht ↦
      iteratedDerivWithin_congr (heq.trans hlinear_eq) ht
    refine ⟨hlinear_cd.congr heq, fun t ht ↦ ?_, fun j hj ↦ ?_, ?_, ?_⟩
    · have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
      rw [heq_deriv 6 t htI, iteratedDerivWithin_bvp6PolyAnsatz hc (solκ C₀) le_rfl htI,
        Fin.sum_univ_six]
      simp [solκ]
    · have hj6 : j ≤ 6 := by have := hj.2; omega
      have hj5 : j ≤ 5 := by have := hj.2; omega
      have h0_ant : antiderivPowSub (5 - j) h 0 = 0 := by simp [antiderivPowSub]
      rw [heq_deriv j 0 ⟨le_rfl, zero_le_one⟩,
        iteratedDerivWithin_bvp6PolyAnsatz hc (solκ C₀) hj6 ⟨le_rfl, zero_le_one⟩]
      simp only [hj5, ↓reduceIte, h0_ant, mul_zero, zero_add, Fin.sum_univ_six]
      have hj_ne0 : 0 < j - 0 := by have := hj.1; omega
      have hj_lt5 : 0 < 5 - j := by have := hj.2; omega
      simp [solκ, Nat.descFactorial_eq_zero_iff_lt.mpr hj.1, zero_pow hj_lt5.ne']
    · rw [heq_deriv 2 1 ⟨zero_le_one, le_rfl⟩,
        iteratedDerivWithin_bvp6PolyAnsatz hc (solκ C₀) (by norm_num) ⟨zero_le_one, le_rfl⟩,
        Fin.sum_univ_six]
      norm_num [solκ, antiderivPowSub]
      dsimp only [c₁]
      ring
    · have hu0 : u 0 = C₀ := by
        rw [heq ⟨le_rfl, zero_le_one⟩, hlinear_eq ⟨le_rfl, zero_le_one⟩, hsolκ_eq]
        simp [antiderivPowSub]
      have hbc_rw :
          (∑ i : Fin (P.m - 1), P.α i * (∫ s in P.η (P.leftIdx i)..P.η (P.rightIdx i), u s)) +
            ∑ j : Fin P.m, P.β j * u (P.η j) =
            (∑ i : Fin (P.m - 1), P.α i * (∫ s in P.η (P.leftIdx i)..P.η (P.rightIdx i),
              bvp6PolyAnsatz h (solκ C₀) s)) +
            ∑ j : Fin P.m, P.β j * bvp6PolyAnsatz h (solκ C₀) (P.η j) := by
        refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          (Finset.sum_congr rfl fun j _ ↦ ?_)
        · refine congr_arg _ (intervalIntegral.integral_congr fun s hs ↦ ?_)
          have ha := P.η_mem_Icc (P.leftIdx i)
          have hb := P.η_mem_Icc (P.rightIdx i)
          rw [Set.uIcc_of_le (P.η_left_lt_right i).le] at hs
          exact (heq.trans hlinear_eq) ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
        · exact congr_arg _ ((heq.trans hlinear_eq) (P.η_mem_Icc j))
      rw [hbc_rw, hbc_solForm C₀, hu0]
      ring

/-- Every `P.linearSol h` for continuous `h` solves the linear boundary value problem on
`[0, 1]`. -/
theorem isLinearBVP6Sol_linearSol (P : NonlocalBVP6) (hμ : P.mu ≠ 0) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 1)) : IsLinearBVP6Sol P h (P.linearSol h) :=
  (P.isLinearBVP6Sol_iff_eq hμ hc).mpr (Set.eqOn_refl _ _)

end NonlocalBVP6

end Papers.arxiv_2311_02755
