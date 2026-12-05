module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Differential and linear integral operators representing polynomial
   covariance commutation relations in $C^\infty$", arXiv:2307.08028,
   https://arxiv.org/abs/2307.08028. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08028.SmoothIcc

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2307_08028.Preliminaries

/-!
# Differential-Integral Operator Representations

This module formalizes the commutation relation $A B = B F(A)$ on $C^\infty[\alpha, \beta]$
where $A = a(t)\frac{d}{dt}$ is a weighted differentiation operator and
$(Bx)(t) = \int_\alpha^\beta k(t, s) x(s)\,ds$ is a linear integral operator with smooth kernel
$k \in C^\infty([\alpha, \beta]^2)$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_08028.diffIteratedKernel`: the recursively defined kernels
  $k_0(t, s) = k(t, s)$ and $k_{m+1}(t, s) = \partial_s [a(s) k_m(t, s)]$.
* `Papers.arxiv_2307_08028.lem_diff_int_op_iter`: the iterated integration-by-parts formula
  for $(B A^n x)(t)$.
* `Papers.arxiv_2307_08028.lem_repre_AB_eq_BAn_repaired` and
  `Papers.arxiv_2307_08028.lem_repre_AB_eq_BAn_repaired_apply`: the repaired equivalence for
  $A B = B A^n$ (with the missing factor $a(t)$ restored on the left-hand side).
* `Papers.arxiv_2307_08028.lem_repre_AB_eq_BAn_nonzero_counterexample`,
  `Papers.arxiv_2307_08028.lem_repre_AB_eq_BAn_orig_counterexample`, and
  `Papers.arxiv_2307_08028.lem_repre_AB_eq_BAn_orig_false`: explicit counterexamples refuting the
  literal statement of `\label{lemRepreAB=BAnDiffIntOP}` without the factor $a(t)$.
* `Papers.arxiv_2307_08028.thm_rep_diff_int_op` and
  `Papers.arxiv_2307_08028.thm_rep_diff_int_op_monomial`: necessary and sufficient kernel PDE
  characterization of $A B = B F(A)$ when $a(\alpha) = a(\beta) = 0$ and $F(0) = 0$, together with
  non-vacuity witnesses `Papers.arxiv_2307_08028.thm_rep_diff_int_op_nontrivial_witness` and
  `Papers.arxiv_2307_08028.thm_rep_diff_int_op_nonzero_witness`.

## Source correspondence

* `diffIteratedKernel` and `lem_diff_int_op_iter` formalize `\label{lemDiffIntOpBAn}`
  (`main.tex` lines 935--1005) of `arXiv:2307.08028v1`.
* `lem_repre_AB_eq_BAn_repaired` formalizes the repaired version of
  `\label{lemRepreAB=BAnDiffIntOP}` (`main.tex` lines 1008--1042) of `arXiv:2307.08028v1`.
* `thm_rep_diff_int_op` formalizes `\label{ThmRepDiffIntOp}` and condition
  `\eqref{CondMainThmNessSufCondAB=BFADiffIntOP}` (`main.tex` lines 1044--1084) of
  `arXiv:2307.08028v1`.

## Formalization Notes

* In `\label{lemRepreAB=BAnDiffIntOP}` (`main.tex` lines 1024 and 1035) and equation
  `\eqref{ProofCondiThmReprAdiffOpB}` (`main.tex` line 1079) of `arXiv:2307.08028v1`, the factor
  $a(t)$ is omitted from $(A B x)(t) = a(t) \int_\alpha^\beta \partial_t k(t, s) x(s)\,ds$ on the
  left-hand side of the displayed integral equivalence (`lem_repre_AB_eq_BAn_nonzero_counterexample`
  and `lem_repre_AB_eq_BAn_orig_counterexample`). Restoring $a(t)$ yields
  `lem_repre_AB_eq_BAn_repaired`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Interval

namespace Papers.arxiv_2307_08028

section IteratedKernel

variable {α β : ℝ}

/-- Iterated kernels `k_m` associated with `a` and `k`, defined recursively by
`k_0(t, s) = k(t, s)` and `k_{m+1}(t, s) = ∂_s (a(s) * k_m(t, s))` on `[α, β] × [α, β]`. -/
noncomputable def diffIteratedKernel (hab : α < β) (a : SmoothIcc α β)
    (k : SmoothIccSq α β) : ℕ → SmoothIccSq α β
  | 0 => k
  | m + 1 => (SmoothIccSq.separable 1 a * diffIteratedKernel hab a k m).partialDerivSnd hab

@[simp]
theorem diffIteratedKernel_zero (hab : α < β) (a : SmoothIcc α β) (k : SmoothIccSq α β) :
    diffIteratedKernel hab a k 0 = k := rfl

theorem diffIteratedKernel_succ (hab : α < β) (a : SmoothIcc α β) (k : SmoothIccSq α β)
    (m : ℕ) :
    diffIteratedKernel hab a k (m + 1) =
      (SmoothIccSq.separable 1 a * diffIteratedKernel hab a k m).partialDerivSnd hab := rfl

private theorem separable_one_mul_extend (a : SmoothIcc α β) (k : SmoothIccSq α β)
    {t : ℝ} (ht : t ∈ Set.Icc α β) (u : ℝ) :
    (SmoothIccSq.separable 1 a * k).extend t u = a.extend u * k.extend t u := by
  rw [SmoothIccSq.extend_mul, Pi.mul_apply, Pi.mul_apply, SmoothIccSq.separable_extend,
    SmoothIcc.extend_one_of_mem ht, one_mul]

theorem hasDerivWithinAt_mul_diffIteratedKernel (hab : α < β) (a : SmoothIcc α β)
    (k : SmoothIccSq α β) (m : ℕ) {t s : ℝ} (ht : t ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    HasDerivWithinAt (fun u ↦ a.extend u * (diffIteratedKernel hab a k m).extend t u)
      ((diffIteratedKernel hab a k (m + 1)).extend t s) (Set.Icc α β) s := by
  have hfun :
      (fun u ↦ (SmoothIccSq.separable 1 a * diffIteratedKernel hab a k m).extend t u) =
        fun u ↦ a.extend u * (diffIteratedKernel hab a k m).extend t u := by
    ext u
    exact separable_one_mul_extend a (diffIteratedKernel hab a k m) ht u
  have hderiv :=
    (SmoothIccSq.separable 1 a * diffIteratedKernel hab a k m).hasDerivWithinAt_snd hab ht hs
  simpa only [hfun, ← diffIteratedKernel_succ] using hderiv

theorem diffIteratedKernel_succ_extend (hab : α < β) (a : SmoothIcc α β) (k : SmoothIccSq α β)
    (m : ℕ) {t s : ℝ} (ht : t ∈ Set.Icc α β) (hs : s ∈ Set.Icc α β) :
    (diffIteratedKernel hab a k (m + 1)).extend t s =
      derivWithin (fun u ↦ a.extend u * (diffIteratedKernel hab a k m).extend t u)
        (Set.Icc α β) s :=
  ((hasDerivWithinAt_mul_diffIteratedKernel hab a k m ht hs).derivWithin
    (uniqueDiffOn_Icc hab s hs)).symm

@[simp]
theorem diffIteratedKernel_zero_kernel (hab : α < β) (a : SmoothIcc α β) (m : ℕ) :
    diffIteratedKernel hab a 0 m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [diffIteratedKernel_succ, ih]

@[simp]
theorem diffIteratedKernel_zero_coeff (hab : α < β) (k : SmoothIccSq α β) (m : ℕ) :
    diffIteratedKernel hab 0 k (m + 1) = 0 := by
  have hsep : SmoothIccSq.separable (1 : SmoothIcc α β) 0 = 0 := by
    refine SmoothIccSq.ext_extend fun t _ s _ ↦ ?_
    simp
  rw [diffIteratedKernel_succ, hsep, zero_mul, SmoothIccSq.partialDerivSnd_zero]

@[simp]
theorem diffIteratedKernel_add (hab : α < β) (a : SmoothIcc α β)
    (k₁ k₂ : SmoothIccSq α β) (m : ℕ) :
    diffIteratedKernel hab a (k₁ + k₂) m =
      diffIteratedKernel hab a k₁ m + diffIteratedKernel hab a k₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [diffIteratedKernel_succ, ih, mul_add]

@[simp]
theorem diffIteratedKernel_smul (hab : α < β) (a : SmoothIcc α β) (c : ℝ)
    (k : SmoothIccSq α β) (m : ℕ) :
    diffIteratedKernel hab a (c • k) m = c • diffIteratedKernel hab a k m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [diffIteratedKernel_succ, ih]

theorem diffIteratedKernel_separable_succ (hab : α < β) (a b c : SmoothIcc α β) :
    diffIteratedKernel hab a (SmoothIccSq.separable b c) 1 =
      SmoothIccSq.separable b ((a * c).deriv hab) := by
  have hmul :
      SmoothIccSq.separable (1 : SmoothIcc α β) a * SmoothIccSq.separable b c =
        SmoothIccSq.separable b (a * c) := by
    refine SmoothIccSq.ext_extend fun t ht s hs ↦ ?_
    rw [SmoothIccSq.extend_mul, Pi.mul_apply, Pi.mul_apply, SmoothIccSq.separable_extend,
      SmoothIccSq.separable_extend, SmoothIccSq.separable_extend,
      SmoothIcc.extend_one_of_mem ht, one_mul, SmoothIcc.extend_mul, Pi.mul_apply]
    ring
  rw [diffIteratedKernel_succ, diffIteratedKernel_zero, hmul, SmoothIccSq.partialDerivSnd_separable]

theorem diffIteratedKernel_separable_iter (hab : α < β) (a b c : SmoothIcc α β) (m : ℕ) :
    diffIteratedKernel hab a (SmoothIccSq.separable b c) m =
      SmoothIccSq.separable b (((fun u : SmoothIcc α β ↦ (a * u).deriv hab)^[m]) c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmul :
        SmoothIccSq.separable (1 : SmoothIcc α β) a *
            SmoothIccSq.separable b (((fun u : SmoothIcc α β ↦ (a * u).deriv hab)^[m]) c) =
          SmoothIccSq.separable b (a * ((fun u : SmoothIcc α β ↦ (a * u).deriv hab)^[m]) c) := by
      refine SmoothIccSq.ext_extend fun t ht s hs ↦ ?_
      rw [SmoothIccSq.extend_mul, Pi.mul_apply, Pi.mul_apply, SmoothIccSq.separable_extend,
        SmoothIccSq.separable_extend, SmoothIccSq.separable_extend,
        SmoothIcc.extend_one_of_mem ht, one_mul, SmoothIcc.extend_mul, Pi.mul_apply]
      ring
    rw [diffIteratedKernel_succ, ih, hmul, SmoothIccSq.partialDerivSnd_separable,
      Function.iterate_succ_apply']

end IteratedKernel

section DifferentialIntegralCommutation

variable {α β : ℝ}

private theorem mulDiffOp_zero_eq (hab : α < β) :
    mulDiffOp hab (0 : SmoothIcc α β) = 0 := by
  ext x t
  simp [mulDiffOp_apply]

/-- Iterated integration-by-parts formula for `(B ∘ₗ A ^ n) x`, where `A = mulDiffOp hab a`
and `B = integralKernelOp hab k`. -/
theorem lem_diff_int_op_iter (hab : α < β) (a : SmoothIcc α β) (k : SmoothIccSq α β)
    (n : ℕ) (x : SmoothIcc α β) {t : ℝ} (ht : t ∈ Set.Icc α β) :
    ((integralKernelOp hab k ∘ₗ mulDiffOp hab a ^ n) x).extend t =
      (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i *
        ((diffIteratedKernel hab a k i).extend t β * a.extend β *
            ((mulDiffOp hab a ^ (n - 1 - i)) x).extend β -
          (diffIteratedKernel hab a k i).extend t α * a.extend α *
            ((mulDiffOp hab a ^ (n - 1 - i)) x).extend α)) +
        (-1 : ℝ) ^ n *
          ∫ s in α..β, (diffIteratedKernel hab a k n).extend t s * x.extend s := by
  induction n generalizing x with
  | zero =>
    simp
  | succ n ih =>
    have hcomp :
        (integralKernelOp hab k ∘ₗ mulDiffOp hab a ^ (n + 1)) x =
          (integralKernelOp hab k ∘ₗ mulDiffOp hab a ^ n) (mulDiffOp hab a x) := by
      rw [pow_succ]
      rfl
    rw [hcomp, ih (mulDiffOp hab a x)]
    have hsum :
        (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i *
          ((diffIteratedKernel hab a k i).extend t β * a.extend β *
              ((mulDiffOp hab a ^ (n - 1 - i)) (mulDiffOp hab a x)).extend β -
            (diffIteratedKernel hab a k i).extend t α * a.extend α *
              ((mulDiffOp hab a ^ (n - 1 - i)) (mulDiffOp hab a x)).extend α)) =
          ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i *
            ((diffIteratedKernel hab a k i).extend t β * a.extend β *
                ((mulDiffOp hab a ^ (n + 1 - 1 - i)) x).extend β -
              (diffIteratedKernel hab a k i).extend t α * a.extend α *
                ((mulDiffOp hab a ^ (n + 1 - 1 - i)) x).extend α) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hidx : n - 1 - i + 1 = n + 1 - 1 - i := by omega
      have hpow :
          (mulDiffOp hab a ^ (n - 1 - i)) (mulDiffOp hab a x) =
            (mulDiffOp hab a ^ (n + 1 - 1 - i)) x := by
        rw [← hidx, pow_succ]
        rfl
      rw [hpow]
    have hint_eq :
        (∫ s in α..β, (diffIteratedKernel hab a k n).extend t s * (mulDiffOp hab a x).extend s) =
          ∫ s in α..β,
            (a.extend s * (diffIteratedKernel hab a k n).extend t s) * (x.deriv hab).extend s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [mulDiffOp_apply_extend_eq]
      ring
    have hibp :
        (∫ s in α..β,
            (a.extend s * (diffIteratedKernel hab a k n).extend t s) * (x.deriv hab).extend s) =
          (a.extend β * (diffIteratedKernel hab a k n).extend t β) * x.extend β -
            (a.extend α * (diffIteratedKernel hab a k n).extend t α) * x.extend α -
              ∫ s in α..β, (diffIteratedKernel hab a k (n + 1)).extend t s * x.extend s := by
      refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        (u := fun s ↦ a.extend s * (diffIteratedKernel hab a k n).extend t s)
        (u' := fun s ↦ (diffIteratedKernel hab a k (n + 1)).extend t s)
        (v := x.extend) (v' := (x.deriv hab).extend) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Set.uIcc_of_le hab.le] at hs ⊢
        exact hasDerivWithinAt_mul_diffIteratedKernel hab a k n ht hs
      · intro s hs
        rw [Set.uIcc_of_le hab.le] at hs ⊢
        exact x.hasDerivWithinAt_extend hab hs
      · have hslice :=
          (diffIteratedKernel hab a k (n + 1)).continuousOn_snd_slice ht
        exact hslice.intervalIntegrable_of_Icc hab.le
      · exact (x.deriv hab).intervalIntegrable_extend hab.le
    have hpow_zero : (mulDiffOp hab a ^ (n + 1 - 1 - n)) x = x := by
      have h0 : n + 1 - 1 - n = 0 := by omega
      rw [h0, pow_zero]
      rfl
    rw [hsum, hint_eq, hibp, Finset.sum_range_succ, hpow_zero, pow_succ]
    ring

/-- Pointwise characterization of `(A ∘ₗ B) x = (B ∘ₗ A ^ n) x` for a single `x : SmoothIcc α β`,
with the missing factor `a(t)` restored on the left-hand side. -/
theorem lem_repre_AB_eq_BAn_repaired_apply (hab : α < β) (a : SmoothIcc α β)
    (k : SmoothIccSq α β) (n : ℕ) (x : SmoothIcc α β) :
    (mulDiffOp hab a ∘ₗ integralKernelOp hab k) x =
        (integralKernelOp hab k ∘ₗ mulDiffOp hab a ^ n) x ↔
      ∀ t ∈ Set.Icc α β,
        a.extend t * ∫ s in α..β, (k.partialDerivFst hab).extend t s * x.extend s =
          (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i *
            ((diffIteratedKernel hab a k i).extend t β * a.extend β *
                ((mulDiffOp hab a ^ (n - 1 - i)) x).extend β -
              (diffIteratedKernel hab a k i).extend t α * a.extend α *
                ((mulDiffOp hab a ^ (n - 1 - i)) x).extend α)) +
            (-1 : ℝ) ^ n *
              ∫ s in α..β, (diffIteratedKernel hab a k n).extend t s * x.extend s := by
  constructor
  · intro h t ht
    have hext :
        ((mulDiffOp hab a ∘ₗ integralKernelOp hab k) x).extend t =
          ((integralKernelOp hab k ∘ₗ mulDiffOp hab a ^ n) x).extend t := by
      rw [h]
    rwa [LinearMap.comp_apply, mulDiffOp_integralKernelOp_extend,
      lem_diff_int_op_iter hab a k n x ht] at hext
  · intro h
    refine SmoothIcc.ext_extend fun t ht ↦ ?_
    rw [LinearMap.comp_apply, mulDiffOp_integralKernelOp_extend,
      lem_diff_int_op_iter hab a k n x ht]
    exact h t ht

/-- Universal characterization of `∀ x, (A ∘ₗ B) x = (B ∘ₗ A ^ n) x`, with the factor `a(t)`
restored on the left-hand side. -/
theorem lem_repre_AB_eq_BAn_repaired (hab : α < β) (a : SmoothIcc α β)
    (k : SmoothIccSq α β) (n : ℕ) :
    (∀ x : SmoothIcc α β,
      (mulDiffOp hab a ∘ₗ integralKernelOp hab k) x =
        (integralKernelOp hab k ∘ₗ mulDiffOp hab a ^ n) x) ↔
      ∀ x : SmoothIcc α β, ∀ t ∈ Set.Icc α β,
        a.extend t * ∫ s in α..β, (k.partialDerivFst hab).extend t s * x.extend s =
          (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i *
            ((diffIteratedKernel hab a k i).extend t β * a.extend β *
                ((mulDiffOp hab a ^ (n - 1 - i)) x).extend β -
              (diffIteratedKernel hab a k i).extend t α * a.extend α *
                ((mulDiffOp hab a ^ (n - 1 - i)) x).extend α)) +
            (-1 : ℝ) ^ n *
              ∫ s in α..β, (diffIteratedKernel hab a k n).extend t s * x.extend s :=
  forall_congr' fun x ↦ lem_repre_AB_eq_BAn_repaired_apply hab a k n x

/-- Operator-equality form of the repaired characterization `A ∘ₗ B = B ∘ₗ A ^ n`. -/
theorem lem_repre_AB_eq_BAn_repaired_linearMap (hab : α < β) (a : SmoothIcc α β)
    (k : SmoothIccSq α β) (n : ℕ) :
    mulDiffOp hab a ∘ₗ integralKernelOp hab k = integralKernelOp hab k ∘ₗ mulDiffOp hab a ^ n ↔
      ∀ x : SmoothIcc α β, ∀ t ∈ Set.Icc α β,
        a.extend t * ∫ s in α..β, (k.partialDerivFst hab).extend t s * x.extend s =
          (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i *
            ((diffIteratedKernel hab a k i).extend t β * a.extend β *
                ((mulDiffOp hab a ^ (n - 1 - i)) x).extend β -
              (diffIteratedKernel hab a k i).extend t α * a.extend α *
                ((mulDiffOp hab a ^ (n - 1 - i)) x).extend α)) +
            (-1 : ℝ) ^ n *
              ∫ s in α..β, (diffIteratedKernel hab a k n).extend t s * x.extend s := by
  rw [LinearMap.ext_iff]
  exact lem_repre_AB_eq_BAn_repaired hab a k n

/-- Counterexample refuting the un-repaired integral equivalence (omitting the factor `a(t)` on
the left-hand side) on `[0, 1]` with `n = 1`, `a = 0`, `k(t, s) = t`, and `x = 1`: the operator
identity `(A ∘ₗ B) x = (B ∘ₗ A ^ 1) x` holds for all `x`, while at `x = 1` and `t ∈ [0, 1]` the
un-repaired left-hand side equals `1` and the right-hand side equals `0`. -/
theorem lem_repre_AB_eq_BAn_orig_counterexample :
    let k : SmoothIccSq 0 1 := SmoothIccSq.ofContDiff (k := fun t _ ↦ t) contDiff_fst
    (∀ x : SmoothIcc 0 1,
      (mulDiffOp zero_lt_one (0 : SmoothIcc 0 1) ∘ₗ integralKernelOp zero_lt_one k) x =
        (integralKernelOp zero_lt_one k ∘ₗ mulDiffOp zero_lt_one (0 : SmoothIcc 0 1) ^ 1) x) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∫ s in (0 : ℝ)..1,
            (k.partialDerivFst zero_lt_one).extend t s * (1 : SmoothIcc 0 1).extend s) = 1 ∧
          (∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i *
            ((diffIteratedKernel zero_lt_one (0 : SmoothIcc 0 1) k i).extend t 1 *
                (0 : SmoothIcc 0 1).extend 1 *
                ((mulDiffOp zero_lt_one (0 : SmoothIcc 0 1) ^ (1 - 1 - i)) 1).extend 1 -
              (diffIteratedKernel zero_lt_one (0 : SmoothIcc 0 1) k i).extend t 0 *
                (0 : SmoothIcc 0 1).extend 0 *
                ((mulDiffOp zero_lt_one (0 : SmoothIcc 0 1) ^ (1 - 1 - i)) 1).extend 0)) +
            (-1 : ℝ) ^ 1 * ∫ s in (0 : ℝ)..1,
              (diffIteratedKernel zero_lt_one (0 : SmoothIcc 0 1) k 1).extend t s *
                (1 : SmoothIcc 0 1).extend s = 0 := by
  dsimp only
  set k : SmoothIccSq 0 1 := SmoothIccSq.ofContDiff (k := fun t _ ↦ t) contDiff_fst
  refine ⟨fun x ↦ ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · simp [mulDiffOp_zero_eq zero_lt_one]
  · have hint :
        (∫ s in (0 : ℝ)..1,
            (k.partialDerivFst zero_lt_one).extend t s * (1 : SmoothIcc 0 1).extend s) =
          ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hderiv : HasDerivWithinAt (fun u ↦ k.extend u s) 1 (Set.Icc (0 : ℝ) 1) t := by
        refine (hasDerivAt_id t).hasDerivWithinAt.congr ?_ ?_
        · intro u hu
          exact SmoothIccSq.ofContDiff_extend_of_mem 0 1 contDiff_fst hu hs
        · exact SmoothIccSq.ofContDiff_extend_of_mem 0 1 contDiff_fst ht hs
      have hpart : (k.partialDerivFst zero_lt_one).extend t s = 1 := by
        rw [SmoothIccSq.partialDerivFst_extend zero_lt_one k ht hs,
          hderiv.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      rw [hpart, SmoothIcc.extend_one_of_mem hs, mul_one]
    rw [hint, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  · simp

/-- Direct negation of the un-repaired universal equivalence on `[0, 1]` for `1 ≤ n`. -/
theorem lem_repre_AB_eq_BAn_orig_false :
    ¬ ∀ (a : SmoothIcc 0 1) (k : SmoothIccSq 0 1) (n : ℕ), 1 ≤ n →
      ((∀ x : SmoothIcc 0 1,
        (mulDiffOp zero_lt_one a ∘ₗ integralKernelOp zero_lt_one k) x =
          (integralKernelOp zero_lt_one k ∘ₗ mulDiffOp zero_lt_one a ^ n) x) ↔
        ∀ x : SmoothIcc 0 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (∫ s in (0 : ℝ)..1, (k.partialDerivFst zero_lt_one).extend t s * x.extend s) =
            (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i *
              ((diffIteratedKernel zero_lt_one a k i).extend t 1 * a.extend 1 *
                  ((mulDiffOp zero_lt_one a ^ (n - 1 - i)) x).extend 1 -
                (diffIteratedKernel zero_lt_one a k i).extend t 0 * a.extend 0 *
                  ((mulDiffOp zero_lt_one a ^ (n - 1 - i)) x).extend 0)) +
              (-1 : ℝ) ^ n *
                ∫ s in (0 : ℝ)..1,
                  (diffIteratedKernel zero_lt_one a k n).extend t s * x.extend s) := by
  intro h
  have hce := lem_repre_AB_eq_BAn_orig_counterexample
  set k : SmoothIccSq 0 1 := SmoothIccSq.ofContDiff (k := fun t _ ↦ t) contDiff_fst
  have hiff := h 0 k 1 le_rfl
  have hrhs := hiff.mp hce.1 1 0 ⟨le_rfl, zero_le_one⟩
  have hvals := hce.2 0 ⟨le_rfl, zero_le_one⟩
  linarith [hvals.1, hvals.2]

private theorem integralKernelOp_aeval_mulDiffOp_extend (hab : α < β) (k : SmoothIccSq α β)
    (a : SmoothIcc α β) (ha₀ : a.extend α = 0) (ha₁ : a.extend β = 0)
    (F : Polynomial ℝ) (hF₀ : F.coeff 0 = 0) (x : SmoothIcc α β) {t : ℝ}
    (ht : t ∈ Set.Icc α β) :
    ((integralKernelOp hab k ∘ₗ Polynomial.aeval (mulDiffOp hab a) F) x).extend t =
      ∫ s in α..β, (∑ m ∈ Finset.Icc 1 F.natDegree,
        (-1 : ℝ) ^ m * F.coeff m * (diffIteratedKernel hab a k m).extend t s) * x.extend s := by
  rw [LinearMap.comp_apply, Polynomial.aeval_eq_sum_range, LinearMap.coe_sum, Finset.sum_apply,
    map_sum, SmoothIcc.extend_sum, Finset.sum_apply, Finset.sum_range_succ']
  have hzero :
      (integralKernelOp hab k ((F.coeff 0 • mulDiffOp hab a ^ 0) x)).extend t = 0 := by
    simp [hF₀]
  rw [hzero, add_zero]
  have hsum :
      ∑ j ∈ Finset.range F.natDegree,
          (integralKernelOp hab k ((F.coeff (j + 1) • mulDiffOp hab a ^ (j + 1)) x)).extend t =
        ∑ m ∈ Finset.Icc 1 F.natDegree,
          ∫ s in α..β, ((-1 : ℝ) ^ m * F.coeff m *
            (diffIteratedKernel hab a k m).extend t s) * x.extend s := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [LinearMap.smul_apply, map_smul, SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul]
      have hiter := lem_diff_int_op_iter hab a k (j + 1) x ht
      rw [LinearMap.comp_apply] at hiter
      have hbdry :
          (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i *
            ((diffIteratedKernel hab a k i).extend t β * a.extend β *
                ((mulDiffOp hab a ^ (j + 1 - 1 - i)) x).extend β -
              (diffIteratedKernel hab a k i).extend t α * a.extend α *
                ((mulDiffOp hab a ^ (j + 1 - 1 - i)) x).extend α)) = 0 := by
        simp [ha₀, ha₁]
      rw [hbdry, zero_add] at hiter
      rw [hiter, ← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
  rw [hsum, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Finset.sum_mul]
  · intro m _
    have hint :
        IntervalIntegrable (fun s ↦ (diffIteratedKernel hab a k m).extend t s * x.extend s)
          volume α β :=
      (((diffIteratedKernel hab a k m).continuousOn_snd_slice ht).mul
        x.continuousOn_extend).intervalIntegrable_of_Icc hab.le
    simpa only [mul_assoc] using hint.const_mul ((-1 : ℝ) ^ m * F.coeff m)

private theorem mulDiffOp_integralKernelOp_extend_eq_integral (hab : α < β) (a : SmoothIcc α β)
    (k : SmoothIccSq α β) (x : SmoothIcc α β) (t : ℝ) :
    ((mulDiffOp hab a ∘ₗ integralKernelOp hab k) x).extend t =
      ∫ s in α..β, (a.extend t * (k.partialDerivFst hab).extend t s) * x.extend s := by
  rw [LinearMap.comp_apply, mulDiffOp_integralKernelOp_extend,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

/-- Necessary and sufficient PDE characterization of the commutation relation `A ∘ₗ B = B ∘ₗ F(A)`
when `a` vanishes at both endpoints `α` and `β` and `F(0) = 0`. -/
theorem thm_rep_diff_int_op (hab : α < β) (k : SmoothIccSq α β) (a : SmoothIcc α β)
    (ha₀ : a.extend α = 0) (ha₁ : a.extend β = 0) (F : Polynomial ℝ) (hF₀ : F.coeff 0 = 0) :
    mulDiffOp hab a ∘ₗ integralKernelOp hab k =
        integralKernelOp hab k ∘ₗ Polynomial.aeval (mulDiffOp hab a) F ↔
      ∀ t ∈ Set.Icc α β, ∀ s ∈ Set.Icc α β,
        a.extend t * (k.partialDerivFst hab).extend t s =
          ∑ m ∈ Finset.Icc 1 F.natDegree,
            (-1 : ℝ) ^ m * F.coeff m * (diffIteratedKernel hab a k m).extend t s := by
  constructor
  · intro h t ht s hs
    let φ : ℝ → ℝ := fun u ↦ a.extend t * (k.partialDerivFst hab).extend t u
    let ψ : ℝ → ℝ := fun u ↦
      ∑ m ∈ Finset.Icc 1 F.natDegree,
        (-1 : ℝ) ^ m * F.coeff m * (diffIteratedKernel hab a k m).extend t u
    have hφ : ContinuousOn φ (Set.Icc α β) :=
      continuousOn_const.mul ((k.partialDerivFst hab).continuousOn_snd_slice ht)
    have hψ : ContinuousOn ψ (Set.Icc α β) := by
      classical
      have hsum_cont : ∀ s : Finset ℕ, ContinuousOn
          (fun u ↦ ∑ m ∈ s, (-1 : ℝ) ^ m * F.coeff m *
            (diffIteratedKernel hab a k m).extend t u) (Set.Icc α β) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [continuousOn_const]
        | insert m S hm ih =>
          have hterm : ContinuousOn (fun u ↦ (-1 : ℝ) ^ m * F.coeff m *
              (diffIteratedKernel hab a k m).extend t u) (Set.Icc α β) :=
            continuousOn_const.mul ((diffIteratedKernel hab a k m).continuousOn_snd_slice ht)
          exact (hterm.add ih).congr fun _ _ ↦ by rw [Pi.add_apply, Finset.sum_insert hm]
      exact hsum_cont (Finset.Icc 1 F.natDegree)
    refine eqOn_Icc_of_forall_contDiffOn_integral_mul_eq hab hφ hψ (fun y hy ↦ ?_) s hs
    let x : SmoothIcc α β := SmoothIcc.ofContDiffOn hy
    have hx_eq :
        ((mulDiffOp hab a ∘ₗ integralKernelOp hab k) x).extend t =
          ((integralKernelOp hab k ∘ₗ Polynomial.aeval (mulDiffOp hab a) F) x).extend t := by
      rw [h]
    rw [mulDiffOp_integralKernelOp_extend_eq_integral,
      integralKernelOp_aeval_mulDiffOp_extend hab k a ha₀ ha₁ F hF₀ x ht] at hx_eq
    have hlhs : (∫ u in α..β, φ u * y u) = ∫ u in α..β, φ u * x.extend u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hu
      rw [SmoothIcc.ofContDiffOn_extend_of_mem hy hu]
    have hrhs : (∫ u in α..β, ψ u * y u) = ∫ u in α..β, ψ u * x.extend u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hu
      rw [SmoothIcc.ofContDiffOn_extend_of_mem hy hu]
    rw [hlhs, hrhs]
    exact hx_eq
  · intro hpde
    refine LinearMap.ext fun x ↦ SmoothIcc.ext_extend fun t ht ↦ ?_
    rw [mulDiffOp_integralKernelOp_extend_eq_integral,
      integralKernelOp_aeval_mulDiffOp_extend hab k a ha₀ ha₁ F hF₀ x ht]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hs
    rw [hpde t ht s hs]

/-- Monomial special case `A ∘ₗ B = B ∘ₗ A ^ n` (`1 ≤ n`) when `a` vanishes at both endpoints. -/
theorem thm_rep_diff_int_op_monomial (hab : α < β) (k : SmoothIccSq α β) (a : SmoothIcc α β)
    (ha₀ : a.extend α = 0) (ha₁ : a.extend β = 0) {n : ℕ} (hn : 1 ≤ n) :
    mulDiffOp hab a ∘ₗ integralKernelOp hab k = integralKernelOp hab k ∘ₗ mulDiffOp hab a ^ n ↔
      ∀ t ∈ Set.Icc α β, ∀ s ∈ Set.Icc α β,
        a.extend t * (k.partialDerivFst hab).extend t s =
          (-1 : ℝ) ^ n * (diffIteratedKernel hab a k n).extend t s := by
  have hF₀ : (Polynomial.X ^ n : Polynomial ℝ).coeff 0 = 0 := by
    rw [Polynomial.coeff_X_pow]
    split_ifs with h0
    · omega
    · rfl
  have haeval :
      Polynomial.aeval (mulDiffOp hab a) ((Polynomial.X : Polynomial ℝ) ^ n) =
        mulDiffOp hab a ^ n := by
    simp
  have hsum :
      ∀ t s : ℝ,
        (∑ m ∈ Finset.Icc 1 (Polynomial.X ^ n : Polynomial ℝ).natDegree,
          (-1 : ℝ) ^ m * (Polynomial.X ^ n : Polynomial ℝ).coeff m *
            (diffIteratedKernel hab a k m).extend t s) =
          (-1 : ℝ) ^ n * (diffIteratedKernel hab a k n).extend t s := by
    intro t s
    rw [Polynomial.natDegree_X_pow]
    have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hm
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      simp
    · intro hnot
      exact absurd hmem hnot
  simpa only [haeval, hsum] using
    thm_rep_diff_int_op hab k a ha₀ ha₁ (Polynomial.X ^ n) hF₀

/-- Non-vacuity witness on `[0, 1]` with `a(t) = t * (1 - t)` (`a ≠ 0`), `k = 0`, and `F = X`,
showing joint satisfiability of the endpoint and PDE hypotheses. -/
theorem thm_rep_diff_int_op_nontrivial_witness :
    ∃ (a : SmoothIcc 0 1) (k : SmoothIccSq 0 1) (F : Polynomial ℝ),
      a ≠ 0 ∧ F ≠ 0 ∧ a.extend 0 = 0 ∧ a.extend 1 = 0 ∧ F.coeff 0 = 0 ∧
        mulDiffOp zero_lt_one a ∘ₗ integralKernelOp zero_lt_one k =
          integralKernelOp zero_lt_one k ∘ₗ Polynomial.aeval (mulDiffOp zero_lt_one a) F ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          a.extend t * (k.partialDerivFst zero_lt_one).extend t s =
            ∑ m ∈ Finset.Icc 1 F.natDegree,
              (-1 : ℝ) ^ m * F.coeff m * (diffIteratedKernel zero_lt_one a k m).extend t s := by
  let a : SmoothIcc 0 1 :=
    SmoothIcc.ofContDiff (f := fun t : ℝ ↦ t * (1 - t))
      (contDiff_id.mul (contDiff_const.sub contDiff_id))
  refine ⟨a, 0, Polynomial.X, ?_, Polynomial.X_ne_zero, ?_, ?_, Polynomial.coeff_X_zero, ?_, ?_⟩
  · intro ha
    have hhalf : a.extend (1 / 2) = 0 := by
      rw [ha, SmoothIcc.extend_zero, Pi.zero_apply]
    have hval : a.extend (1 / 2) = (1 / 4 : ℝ) := by
      rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 _ ⟨by norm_num, by norm_num⟩]
      norm_num
    linarith
  · rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 _ ⟨le_rfl, zero_le_one⟩]
    ring
  · rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 _ ⟨zero_le_one, le_rfl⟩]
    ring
  · simp
  · intro t _ s _
    simp

/-- Non-vacuity witness on `[0, 1]` with `a ≠ 0`, `k ≠ 0`, and `F = X`, constructed via disjoint
smooth bump functions supported in `(0, 1/2)` and `(1/2, 1)`. -/
theorem thm_rep_diff_int_op_nonzero_witness :
    ∃ (a : SmoothIcc 0 1) (k : SmoothIccSq 0 1) (F : Polynomial ℝ),
      a ≠ 0 ∧ k ≠ 0 ∧ F ≠ 0 ∧ a.extend 0 = 0 ∧ a.extend 1 = 0 ∧ F.coeff 0 = 0 ∧
        mulDiffOp zero_lt_one a ∘ₗ integralKernelOp zero_lt_one k =
          integralKernelOp zero_lt_one k ∘ₗ Polynomial.aeval (mulDiffOp zero_lt_one a) F ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          a.extend t * (k.partialDerivFst zero_lt_one).extend t s =
            ∑ m ∈ Finset.Icc 1 F.natDegree,
              (-1 : ℝ) ^ m * F.coeff m * (diffIteratedKernel zero_lt_one a k m).extend t s := by
  obtain ⟨fa, hfa_supp, -, hfa_smooth', -, hfa_val⟩ :=
    exists_contDiff_tsupport_subset (s := Set.Ioo (0 : ℝ) (1 / 2)) (x := (1 / 4 : ℝ))
      (n := (⊤ : ℕ∞)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨fc, hfc_supp, -, hfc_smooth', -, hfc_val⟩ :=
    exists_contDiff_tsupport_subset (s := Set.Ioo (1 / 2 : ℝ) 1) (x := (3 / 4 : ℝ))
      (n := (⊤ : ℕ∞)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hfa_smooth : ContDiff ℝ ∞ fa := hfa_smooth'.of_le (by simp)
  have hfc_smooth : ContDiff ℝ ∞ fc := hfc_smooth'.of_le (by simp)
  let a : SmoothIcc 0 1 := SmoothIcc.ofContDiff hfa_smooth
  let c : SmoothIcc 0 1 := SmoothIcc.ofContDiff hfc_smooth
  let k : SmoothIccSq 0 1 := SmoothIccSq.separable 1 c
  have ha0 : a.extend 0 = 0 := by
    rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 hfa_smooth ⟨le_rfl, zero_le_one⟩]
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ (hfa_supp hmem).1.ne rfl
  have ha1 : a.extend 1 = 0 := by
    rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 hfa_smooth ⟨zero_le_one, le_rfl⟩]
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ by linarith [(hfa_supp hmem).2]
  have hac : a * c = 0 := by
    refine SmoothIcc.ext_extend fun s hs ↦ ?_
    rw [SmoothIcc.extend_mul, Pi.mul_apply, SmoothIcc.extend_zero, Pi.zero_apply,
      SmoothIcc.ofContDiff_extend_of_mem 0 1 hfa_smooth hs,
      SmoothIcc.ofContDiff_extend_of_mem 0 1 hfc_smooth hs]
    by_cases hs_lt : s < (1 / 2 : ℝ)
    · have hc0 : fc s = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        linarith [(hfc_supp hmem).1]
      simp [hc0]
    · have ha0' : fa s = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hs_lt (hfa_supp hmem).2
      simp [ha0']
  have hk1 : diffIteratedKernel zero_lt_one a k 1 = 0 := by
    rw [diffIteratedKernel_separable_succ, hac, SmoothIcc.deriv_zero,
      show SmoothIccSq.separable (1 : SmoothIcc 0 1) 0 = 0 from by
        refine SmoothIccSq.ext_extend fun _ _ _ _ ↦ by simp]
  have hk_fst : k.partialDerivFst zero_lt_one = 0 := by
    rw [SmoothIccSq.partialDerivFst_separable, SmoothIcc.deriv_one]
    refine SmoothIccSq.ext_extend fun _ _ _ _ ↦ by simp
  have hpde :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        a.extend t * (k.partialDerivFst zero_lt_one).extend t s =
          ∑ m ∈ Finset.Icc 1 (Polynomial.X : Polynomial ℝ).natDegree,
            (-1 : ℝ) ^ m * (Polynomial.X : Polynomial ℝ).coeff m *
              (diffIteratedKernel zero_lt_one a k m).extend t s := by
    intro t _ s _
    simp [hk_fst, hk1]
  refine ⟨a, k, Polynomial.X, ?_, ?_, Polynomial.X_ne_zero, ha0, ha1, Polynomial.coeff_X_zero,
    ?_, hpde⟩
  · intro ha
    have hq : a.extend (1 / 4) = 0 := by
      rw [ha, SmoothIcc.extend_zero, Pi.zero_apply]
    rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 hfa_smooth ⟨by norm_num, by norm_num⟩,
      hfa_val] at hq
    exact one_ne_zero hq
  · intro hk
    have hq : k.extend (1 / 2) (3 / 4) = 0 := by
      rw [hk, SmoothIccSq.extend_zero]; rfl
    rw [SmoothIccSq.separable_extend, SmoothIcc.extend_one_of_mem ⟨by norm_num, by norm_num⟩,
      one_mul, SmoothIcc.ofContDiff_extend_of_mem 0 1 hfc_smooth ⟨by norm_num, by norm_num⟩,
      hfc_val] at hq
    exact one_ne_zero hq
  · exact (thm_rep_diff_int_op zero_lt_one k a ha0 ha1 Polynomial.X
      Polynomial.coeff_X_zero).mpr hpde

/-- Non-degenerate counterexample on `[0, 1]` with `a ≠ 0`, `k ≠ 0`, `A ≠ 0`, `B ≠ 0`, and
`a(0) = a(1) = 0` refuting the omission of `a(t)` on the left-hand side of the integral
equivalence for `AB = BA`: `AB = BA` holds on all of `SmoothIcc 0 1`, yet there exist
`x : SmoothIcc 0 1` and `t₀ ∈ [0, 1]` where `∫_0^1 ∂_t k(t₀, s) x(s) ds ≠ 0` while the right-hand
side vanishes. -/
theorem lem_repre_AB_eq_BAn_nonzero_counterexample :
    ∃ (a : SmoothIcc 0 1) (k : SmoothIccSq 0 1) (x : SmoothIcc 0 1) (t₀ : ℝ),
      a ≠ 0 ∧ k ≠ 0 ∧
      mulDiffOp zero_lt_one a ≠ 0 ∧ integralKernelOp zero_lt_one k ≠ 0 ∧
      a.extend 0 = 0 ∧ a.extend 1 = 0 ∧ t₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ y : SmoothIcc 0 1,
        (mulDiffOp zero_lt_one a ∘ₗ integralKernelOp zero_lt_one k) y =
          (integralKernelOp zero_lt_one k ∘ₗ mulDiffOp zero_lt_one a ^ 1) y) ∧
      (∫ s in (0 : ℝ)..1, (k.partialDerivFst zero_lt_one).extend t₀ s * x.extend s) ≠
        (∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i *
          ((diffIteratedKernel zero_lt_one a k i).extend t₀ 1 * a.extend 1 *
              ((mulDiffOp zero_lt_one a ^ (1 - 1 - i)) x).extend 1 -
            (diffIteratedKernel zero_lt_one a k i).extend t₀ 0 * a.extend 0 *
              ((mulDiffOp zero_lt_one a ^ (1 - 1 - i)) x).extend 0)) +
          (-1 : ℝ) ^ 1 *
            ∫ s in (0 : ℝ)..1,
              (diffIteratedKernel zero_lt_one a k 1).extend t₀ s * x.extend s := by
  obtain ⟨fa, hfa_supp, -, hfa_smooth', -, hfa_val⟩ :=
    exists_contDiff_tsupport_subset (s := Set.Ioo (0 : ℝ) (1 / 2)) (x := (1 / 4 : ℝ))
      (n := (⊤ : ℕ∞)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨fc, hfc_supp, -, hfc_smooth', -, hfc_val⟩ :=
    exists_contDiff_tsupport_subset (s := Set.Ioo (1 / 2 : ℝ) 1) (x := (3 / 4 : ℝ))
      (n := (⊤ : ℕ∞)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hfa_smooth : ContDiff ℝ ∞ fa := hfa_smooth'.of_le (by simp)
  have hfc_smooth : ContDiff ℝ ∞ fc := hfc_smooth'.of_le (by simp)
  let a : SmoothIcc 0 1 := SmoothIcc.ofContDiff hfa_smooth
  let c : SmoothIcc 0 1 := SmoothIcc.ofContDiff hfc_smooth
  let k : SmoothIccSq 0 1 := SmoothIccSq.separable c c
  have ha0 : a.extend 0 = 0 := by
    rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 hfa_smooth ⟨le_rfl, zero_le_one⟩]
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ (hfa_supp hmem).1.ne rfl
  have ha1 : a.extend 1 = 0 := by
    rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 hfa_smooth ⟨zero_le_one, le_rfl⟩]
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ by linarith [(hfa_supp hmem).2]
  have hac : a * c = 0 := by
    refine SmoothIcc.ext_extend fun s hs ↦ ?_
    rw [SmoothIcc.extend_mul, Pi.mul_apply, SmoothIcc.extend_zero, Pi.zero_apply,
      SmoothIcc.ofContDiff_extend_of_mem 0 1 hfa_smooth hs,
      SmoothIcc.ofContDiff_extend_of_mem 0 1 hfc_smooth hs]
    by_cases hs_lt : s < (1 / 2 : ℝ)
    · have hc0 : fc s = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        linarith [(hfc_supp hmem).1]
      simp [hc0]
    · have ha0' : fa s = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hs_lt (hfa_supp hmem).2
      simp [ha0']
  have hac' : ∀ t ∈ Set.Icc (0 : ℝ) 1, a.extend t * (c.deriv zero_lt_one).extend t = 0 := by
    intro t ht
    by_cases ht_lt : t < (1 / 2 : ℝ)
    · have hc_zero_nhds : c.extend =ᶠ[nhds t] (0 : ℝ → ℝ) := by
        filter_upwards [Iio_mem_nhds ht_lt] with u hu
        by_cases huI : u ∈ Set.Icc (0 : ℝ) 1
        · rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 hfc_smooth huI]
          exact image_eq_zero_of_notMem_tsupport fun hmem ↦ by
            linarith [(hfc_supp hmem).1, Set.mem_Iio.mp hu]
        · exact SmoothIcc.extend_apply_of_notMem c huI
      have hd0 : HasDerivWithinAt c.extend 0 (Set.Icc (0 : ℝ) 1) t :=
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hc_zero_nhds).hasDerivWithinAt
      rw [SmoothIcc.deriv_extend_eq zero_lt_one c ht,
        hd0.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), mul_zero]
    · have ha_zero : a.extend t = 0 := by
        rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 hfa_smooth ht]
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ ht_lt (hfa_supp hmem).2
      rw [ha_zero, zero_mul]
  have hk1 : diffIteratedKernel zero_lt_one a k 1 = 0 := by
    rw [diffIteratedKernel_separable_succ, hac, SmoothIcc.deriv_zero]
    refine SmoothIccSq.ext_extend fun _ _ _ _ ↦ by simp
  have hpde : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      a.extend t * (k.partialDerivFst zero_lt_one).extend t s =
        (-1 : ℝ) ^ 1 * (diffIteratedKernel zero_lt_one a k 1).extend t s := by
    intro t ht s _
    rw [SmoothIccSq.partialDerivFst_separable, SmoothIccSq.separable_extend, hk1,
      SmoothIccSq.extend_zero, Pi.zero_apply, Pi.zero_apply, mul_zero, ← mul_assoc,
      hac' t ht, zero_mul]
  have hcomm_op :
      mulDiffOp zero_lt_one a ∘ₗ integralKernelOp zero_lt_one k =
        integralKernelOp zero_lt_one k ∘ₗ mulDiffOp zero_lt_one a ^ 1 :=
    (thm_rep_diff_int_op_monomial zero_lt_one k a ha0 ha1 le_rfl).mpr hpde
  have hc'_ex : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, (c.deriv zero_lt_one).extend t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hint0 : ∫ u in (0 : ℝ)..(3 / 4), (c.deriv zero_lt_one).extend u = 0 := by
      have hcgr : ∫ u in (0 : ℝ)..(3 / 4), (c.deriv zero_lt_one).extend u =
          ∫ _ in (0 : ℝ)..(3 / 4), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hu
        exact hall u ⟨hu.1, hu.2.trans (by norm_num)⟩
      rw [hcgr, intervalIntegral.integral_zero]
    have hftc : ∫ u in (0 : ℝ)..(3 / 4), (c.deriv zero_lt_one).extend u =
        c.extend (3 / 4) - c.extend 0 := by
      have hibp :=
        intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
          (a := (0 : ℝ)) (b := (3 / 4 : ℝ))
          (u := fun _ ↦ (1 : ℝ)) (u' := fun _ ↦ (0 : ℝ))
          (v := c.extend) (v' := (c.deriv zero_lt_one).extend)
          (fun u _ ↦ hasDerivWithinAt_const u _ 1)
          (fun u hu ↦ by
            rw [Set.uIcc_of_le (by norm_num)] at hu ⊢
            exact (c.hasDerivWithinAt_extend zero_lt_one
              ⟨hu.1, hu.2.trans (by norm_num)⟩).mono
              (fun z hz ↦ ⟨hz.1, hz.2.trans (by norm_num)⟩))
          intervalIntegrable_const
          ((c.deriv zero_lt_one).continuousOn_extend.mono (fun u hu ↦ by
            rw [Set.uIcc_of_le (by norm_num)] at hu
            exact ⟨hu.1, hu.2.trans (by norm_num)⟩) |>.intervalIntegrable)
      simpa using hibp
    have hc34 : c.extend (3 / 4) = 1 := by
      rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 hfc_smooth ⟨by norm_num, by norm_num⟩, hfc_val]
    have hc0 : c.extend 0 = 0 := by
      rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 hfc_smooth ⟨le_rfl, zero_le_one⟩]
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ by linarith [(hfc_supp hmem).1]
    rw [hftc, hc34, hc0, sub_zero] at hint0
    exact one_ne_zero hint0
  rcases hc'_ex with ⟨t₀, ht₀, ht₀_ne⟩
  have hcsq_pos : 0 < ∫ s in (0 : ℝ)..1, c.extend s * c.extend s := by
    refine intervalIntegral.integral_pos zero_lt_one
      (c.continuousOn_extend.mul c.continuousOn_extend)
      (fun s _ ↦ mul_self_nonneg (c.extend s)) ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 hfc_smooth ⟨by norm_num, by norm_num⟩, hfc_val]
    norm_num
  refine ⟨a, k, c, t₀, ?_, ?_, ?_, ?_, ha0, ha1, ht₀, fun y ↦ by rw [hcomm_op], ?_⟩
  · intro ha
    have hq : a.extend (1 / 4) = 0 := by rw [ha, SmoothIcc.extend_zero, Pi.zero_apply]
    rw [SmoothIcc.ofContDiff_extend_of_mem 0 1 hfa_smooth ⟨by norm_num, by norm_num⟩,
      hfa_val] at hq
    exact one_ne_zero hq
  · intro hk
    have hq : k.extend (3 / 4) (3 / 4) = 0 := by rw [hk, SmoothIccSq.extend_zero]; rfl
    rw [SmoothIccSq.separable_extend,
      SmoothIcc.ofContDiff_extend_of_mem 0 1 hfc_smooth ⟨by norm_num, by norm_num⟩, hfc_val] at hq
    norm_num at hq
  · intro hA0
    let xid : SmoothIcc 0 1 := SmoothIcc.ofContDiff contDiff_id
    have hv : (mulDiffOp zero_lt_one a xid).extend (1 / 4) = 0 := by
      rw [hA0, LinearMap.zero_apply, SmoothIcc.extend_zero, Pi.zero_apply]
    have hxid' : (xid.deriv zero_lt_one).extend (1 / 4) = 1 := by
      have hd : HasDerivWithinAt xid.extend 1 (Set.Icc (0 : ℝ) 1) (1 / 4) :=
        (hasDerivAt_id (1 / 4 : ℝ)).hasDerivWithinAt.congr
          (fun u hu ↦ SmoothIcc.ofContDiff_extend_of_mem 0 1 contDiff_id hu)
          (SmoothIcc.ofContDiff_extend_of_mem 0 1 contDiff_id ⟨by norm_num, by norm_num⟩)
      rw [SmoothIcc.deriv_extend_eq zero_lt_one xid ⟨by norm_num, by norm_num⟩,
        hd.derivWithin (uniqueDiffOn_Icc zero_lt_one _ ⟨by norm_num, by norm_num⟩)]
    rw [mulDiffOp_apply_extend_eq,
      SmoothIcc.ofContDiff_extend_of_mem 0 1 hfa_smooth ⟨by norm_num, by norm_num⟩,
      hfa_val, hxid', mul_one] at hv
    exact one_ne_zero hv
  · intro hB0
    have hv : (integralKernelOp zero_lt_one k c).extend (3 / 4) = 0 := by
      rw [hB0, LinearMap.zero_apply, SmoothIcc.extend_zero, Pi.zero_apply]
    rw [integralKernelOp_apply_extend] at hv
    have hcgr : ∫ s in (0 : ℝ)..1, k.extend (3 / 4) s * c.extend s =
        ∫ s in (0 : ℝ)..1, c.extend s * c.extend s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [SmoothIccSq.separable_extend,
        SmoothIcc.ofContDiff_extend_of_mem 0 1 hfc_smooth ⟨by norm_num, by norm_num⟩,
        hfc_val, one_mul]
    rw [hcgr] at hv
    exact hcsq_pos.ne' hv
  · have hrhs :
        (∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i *
          ((diffIteratedKernel zero_lt_one a k i).extend t₀ 1 * a.extend 1 *
              ((mulDiffOp zero_lt_one a ^ (1 - 1 - i)) c).extend 1 -
            (diffIteratedKernel zero_lt_one a k i).extend t₀ 0 * a.extend 0 *
              ((mulDiffOp zero_lt_one a ^ (1 - 1 - i)) c).extend 0)) +
          (-1 : ℝ) ^ 1 *
            ∫ s in (0 : ℝ)..1,
              (diffIteratedKernel zero_lt_one a k 1).extend t₀ s * c.extend s = 0 := by
      rw [Finset.sum_range_one, ha0, ha1, hk1]
      simp
    rw [hrhs]
    have hlhs :
        ∫ s in (0 : ℝ)..1, (k.partialDerivFst zero_lt_one).extend t₀ s * c.extend s =
          (c.deriv zero_lt_one).extend t₀ * ∫ s in (0 : ℝ)..1, c.extend s * c.extend s := by
      rw [SmoothIccSq.partialDerivFst_separable, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [SmoothIccSq.separable_extend, mul_assoc]
    rw [hlhs]
    exact mul_ne_zero ht₀_ne hcsq_pos.ne'

end DifferentialIntegralCommutation

end Papers.arxiv_2307_08028
