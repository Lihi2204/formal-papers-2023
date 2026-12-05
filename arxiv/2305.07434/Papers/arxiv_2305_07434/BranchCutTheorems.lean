module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.BranchCutTheoremOne
public import Papers.arxiv_2305_07434.CentralComputation

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Theorem 2: Central Single-Degree-of-Freedom Branch-Cut Density and CDF (`Theo:Bingh`)

Formalizes Theorem 2 (`Theo:Bingh`) of `arXiv:2305.07434v1` (`Univariate_integral_reduced.tex:
633-657, 1697-1724`) by passing the contour thickness `ν → 0⁺` in Theorem 1 for the central
single-degree-of-freedom case (`n = fun _ ↦ 1`, `γ = 0`):

* `theorem_two_pdf_even`, `theorem_two_pdf_odd`, `theorem_two_pdf`: alternating sum of real
  branch-cut integrals (`branchCutIntegral` and `unboundedBranchCutIntegral`).
* `chiSquaredLinCombPDFReal_cons_two_eq_cons_one_one`: equality between prepending degree `2` at
  `θ₀` and repeating `θ₀` twice with degree `1`.
* `theorem_two_cdf_cons_two`, `theorem_two_cdf`: exact CDF identity (`L650`) in terms of the
  augmented all-unit-degree density `f_{\tilde\theta, 0, 1}`.

## Source correspondence

* `Univariate_integral_reduced.tex:633-657`, `1697-1724` (`Theo:Bingh`).

## Formalization notes

* `Univariate_integral_reduced.tex:653` prints `\chi^2_{n_i}(0)` in the prose description of the
  augmented variable `\tilde{X}` for Theorem 2, where every `n_i = 1` (the displayed formula
  `L650` writes `f_{\tilde{\theta}, 0, 1}` with all unit degrees and repeated `\theta_0`, proved
  in `theorem_two_cdf`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Interval NNReal Topology Pointwise

namespace Papers.arxiv_2305_07434

/-! ### 1. Unit-Multiplicity Contour Combinatorics -/

section UnitCombinatorics

private lemma oddIndices_ones (p : ℕ) :
    oddIndices (fun _ : Fin p ↦ 1) = List.finRange p := by
  rw [oddIndices_def]; exact List.filter_eq_self.mpr fun _ _ ↦ by decide

private lemma evenIndices_ones (p : ℕ) :
    evenIndices (fun _ : Fin p ↦ 1) = [] := by
  rw [evenIndices_def]; exact List.filter_eq_nil_iff.mpr fun _ _ ↦ by decide

private lemma typeOnePoleCycleSum_ones {p : ℕ} (θ : Fin p → ℝ) (r : ℝ) :
    typeOnePoleCycleSum θ (fun _ : Fin p ↦ 1) r = 0 := by
  simp [typeOnePoleCycleSum_def, typeOnePoleCycles_def, typeOnePoles_def, evenIndices_ones]

private lemma pairAdjacent_map {α β : Type*} (f : α → β) :
    ∀ L : List α, pairAdjacent (L.map f) = (pairAdjacent L).map (Prod.map f f)
  | [] => by simp
  | [_] => by simp
  | _ :: _ :: r => by simp [pairAdjacent_map f r]

private lemma oddTail_map_fin {α β : Type*} (f : α → β) :
    ∀ L : List α, oddTail (L.map f) = (oddTail L).map f
  | [] => by simp
  | [_] => by simp
  | _ :: _ :: r => by simp [oddTail_map_fin f r]

private lemma finRange_congr_map {a b : ℕ} (h : a = b) {α : Type*} (f : Fin a → α) :
    (List.finRange a).map f = (List.finRange b).map (f ∘ Fin.cast h.symm) := by
  subst h; rfl

private lemma pairAdjacent_finRange_eq :
    ∀ p : ℕ, pairAdjacent (List.finRange p) =
      (List.finRange (p / 2)).map fun k ↦
        (⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩)
  | 0 => by simp
  | 1 => by rw [List.finRange_succ]; simp
  | m + 2 => by
    rw [List.finRange_succ, List.finRange_succ, List.map_cons, List.map_map,
      pairAdjacent_cons_cons, pairAdjacent_map, pairAdjacent_finRange_eq m, List.map_map,
      finRange_congr_map (by omega : (m + 2) / 2 = m / 2 + 1), List.finRange_succ,
      List.map_cons, List.map_map]
    congr 1

private lemma oddTail_finRange_even_p :
    ∀ p : ℕ, Even p → oddTail (List.finRange p) = none
  | 0, _ => by simp
  | 1, h => by exfalso; exact Nat.not_even_one h
  | p + 2, hp => by
    have hp' : Even p := by rcases hp with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    rw [List.finRange_succ, List.finRange_succ, List.map_cons, oddTail_cons_cons,
      List.map_map, oddTail_map_fin, oddTail_finRange_even_p p hp']
    rfl

private lemma oddTail_finRange_odd_p :
    ∀ (p : ℕ) (hp : Odd p),
      oddTail (List.finRange p) = some ⟨p - 1, by obtain ⟨m, rfl⟩ := hp; omega⟩
  | 0, hp => by exfalso; exact Nat.not_odd_zero hp
  | 1, _ => by rw [List.finRange_succ]; simp
  | p + 2, hp => by
    have hp' : Odd p := by rcases hp with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    rw [List.finRange_succ, List.finRange_succ, List.map_cons, oddTail_cons_cons,
      List.map_map, oddTail_map_fin, oddTail_finRange_odd_p p hp']
    simp only [Option.map_some, Option.some.injEq, Function.comp_apply, Fin.ext_iff,
      Fin.val_succ]
    have := hp'.pos
    omega

private lemma unboundedBranchCutStart_ones_odd {m : ℕ} (θ : Fin (2 * m + 1) → ℝ) :
    unboundedBranchCutStart θ (fun _ ↦ 1) = some (θ (Fin.last (2 * m))) := by
  rw [unboundedBranchCutStart_def, oddIndices_ones, oddTail_finRange_odd_p _ ⟨m, rfl⟩]
  simp only [Option.map_some, Option.some.injEq, Fin.last]
  exact congrArg θ (Fin.ext (by simp))

private lemma sum_fin_eq_sum_finRange {α : Type*} [AddCommMonoid α] :
    ∀ (n : ℕ) (f : Fin n → α), ∑ k : Fin n, f k = ((List.finRange n).map f).sum
  | 0, _ => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    exact congrArg (f 0 + ·) (sum_fin_eq_sum_finRange n (fun i ↦ f i.succ))

private lemma sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k : Fin n, f k.val = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

private lemma finiteCutCycleSum_ones_integral {p : ℕ} (θ : Fin p → ℝ) (δ ν : ℝ)
    (f : ℂ → ℂ) :
    TauCeti.Contour.Cycle.integral f (finiteCutCycleSum θ (fun _ ↦ 1) δ ν) =
      ∑ k : Fin (p / 2),
        TauCeti.Contour.Cycle.integral f
          (rectCycle (((-θ ⟨2 * k.val + 1, by omega⟩ - δ : ℝ) : ℂ) +
              ((-ν : ℝ) : ℂ) * Complex.I)
            (((-θ ⟨2 * k.val, by omega⟩ + δ : ℝ) : ℂ) + (ν : ℂ) * Complex.I)) := by
  rw [finiteCutCycleSum_def, map_list_sum, finiteCutCycles_def, finiteBranchCutPairs_def,
    oddIndices_ones, pairAdjacent_finRange_eq, List.map_map, List.map_map, List.map_map,
    sum_fin_eq_sum_finRange]
  rfl

private lemma kappa_ones_zero {p : ℕ} {θ : Fin p → ℝ} :
    kappa θ (fun _ ↦ 1) 0 = ∏ i : Fin p, Real.sqrt (θ i) := by
  rw [kappa_def]
  simp only [Nat.cast_one, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, Finset.sum_const_zero, neg_zero, Real.exp_zero, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.sqrt_eq_rpow]

end UnitCombinatorics

/-! ### 2. Pointwise `ν → 0⁺` Branch-Cut Limits and Uniform Dominating Bounds -/

section BranchCutLimits

private lemma tendsto_finset_prod' {ι α β : Type*} [CommMonoid β] [TopologicalSpace β]
    [ContinuousMul β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {b : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {b : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_rpow' {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma integrableOn_finset_sum' {ι : Type*} {s : Set ℝ} (t : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_add_mul_I_cpow_neg_half {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun ν : ℝ ↦ ((a : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((if a < 0 then -Complex.I else (1 : ℂ)) *
        ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hslit : ((-a : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [ha_neg])
    have hu_cont : ContinuousAt (fun z : ℂ ↦ z ^ (-(1 / 2 : ℂ))) ((-a : ℝ) : ℂ) :=
      ((differentiableAt_id (𝕜 := ℂ)).cpow_const hslit).continuousAt
    have hu_lim : Tendsto
        (fun ν : ℝ ↦ (((-a : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (((-a : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)))) := by
      refine hu_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      have h0 : Tendsto (fun ν : ℝ ↦ ((-a : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I) (𝓝 0)
          (𝓝 (((-a : ℝ) : ℂ) + ((-0 : ℝ) : ℂ) * Complex.I)) :=
        (Continuous.continuousAt (by fun_prop)).tendsto
      simpa using h0
    have hrew : ∀ᶠ ν : ℝ in 𝓝[>] (0 : ℝ),
        ((a : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) =
          (((-a : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * (-Complex.I) := by
      filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
      let u : ℂ := ((-a : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I
      have hu_im : u.im < 0 := by simp [u, hν]
      have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_im
      have hw_eq : (a : ℂ) + (ν : ℂ) * Complex.I = -u := by
        dsimp [u]; push_cast; ring
      have hw_ne : (a : ℂ) + (ν : ℂ) * Complex.I ≠ 0 := hw_eq ▸ neg_ne_zero.mpr hu_ne
      have hlog : Complex.log ((a : ℂ) + (ν : ℂ) * Complex.I) =
          Complex.log u + (Real.pi : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [Complex.log_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_im, mul_one, sub_zero, add_zero,
            hw_eq, norm_neg]
        · rw [Complex.log_im, Complex.add_im, Complex.log_im, hw_eq,
            Complex.arg_neg_eq_arg_add_pi_of_im_neg hu_im]
          simp
      rw [Complex.cpow_def_of_ne_zero hw_ne, hlog, add_mul, Complex.exp_add,
        ← Complex.cpow_def_of_ne_zero hu_ne]
      congr 1
      rw [show (Real.pi : ℂ) * Complex.I * -(1 / 2 : ℂ) =
        (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp
    have hval : ((-a : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * (-Complex.I) =
        (if a < 0 then -Complex.I else (1 : ℂ)) * ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      simp only [ha_neg, ↓reduceIte, abs_of_neg ha_neg]
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (neg_pos.mpr ha_neg).le]
      ring
    exact hval ▸ ((hu_lim.mul_const (-Complex.I)).congr' (EventuallyEq.symm hrew))
  · have hslit : (a : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [ha_pos])
    have ha_cont : ContinuousAt (fun z : ℂ ↦ z ^ (-(1 / 2 : ℂ))) (a : ℂ) :=
      ((differentiableAt_id (𝕜 := ℂ)).cpow_const hslit).continuousAt
    have hlim : Tendsto (fun ν : ℝ ↦ ((a : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((a : ℂ) ^ (-(1 / 2 : ℂ)))) := by
      refine ha_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      have h0 : Tendsto (fun ν : ℝ ↦ (a : ℂ) + (ν : ℂ) * Complex.I) (𝓝 0)
          (𝓝 ((a : ℂ) + (0 : ℂ) * Complex.I)) :=
        (Continuous.continuousAt (by fun_prop)).tendsto
      simpa using h0
    have hval : (a : ℂ) ^ (-(1 / 2 : ℂ)) =
        (if a < 0 then -Complex.I else (1 : ℂ)) * ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      simp only [not_lt.mpr ha_pos.le, ↓reduceIte, one_mul, abs_of_pos ha_pos]
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ha_pos.le]
    exact hval ▸ hlim

private lemma card_filter_val_lt {p M : ℕ} (hM : M ≤ p) :
    (Finset.univ.filter fun i : Fin p ↦ i.val < M).card = M := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩,
    fun j ↦ ⟨⟨j.val, j.isLt.trans_le hM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩).trans (Fintype.card_fin M)

private lemma branchCutIntegrand_ones_eq_prod {p : ℕ} (θ : Fin p → ℝ) {x ν : ℝ} (hν : ν ≠ 0) :
    branchCutIntegrand θ (fun _ ↦ 1) 0 ((x : ℂ) + (ν : ℂ) * Complex.I) =
      ∏ i : Fin p, (((θ i + x : ℝ) : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) := by
  rw [branchCutIntegrand_eq_naiveIntegrand_of_im_ne_zero _ _ _ (by simpa using hν),
    naiveIntegrand_def]
  simp only [Pi.zero_apply, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, Finset.sum_const_zero, Complex.exp_zero, Nat.cast_one, one_div]
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Complex.cpow_neg]
  congr 1
  push_cast
  ring

private lemma neg_I_pow_even (r : ℕ) : (-Complex.I) ^ (2 * r) = ((-1 : ℝ) ^ r : ℂ) := by
  rw [pow_mul, (show (-Complex.I) ^ 2 = ((-1 : ℝ) : ℂ) by simp [sq, Complex.I_mul_I])]

private lemma neg_I_pow_odd (r : ℕ) :
    (-Complex.I) ^ (2 * r + 1) = (((-1 : ℝ) ^ r : ℝ) : ℂ) * (-Complex.I) := by
  rw [pow_succ, neg_I_pow_even]; push_cast; rfl

private lemma prod_abs_eq_neg_prod_of_odd_card {p : ℕ} (θ : Fin p → ℝ) (x : ℝ)
    (hcard : Odd (Finset.univ.filter fun i : Fin p ↦ θ i + x < 0).card) :
    ∏ i : Fin p, |θ i + x| = -∏ i : Fin p, (θ i + x) := by
  have hprod : (∏ i : Fin p, (θ i + x)) =
      (∏ i : Fin p, (if θ i + x < 0 then (-1 : ℝ) else 1)) * ∏ i : Fin p, |θ i + x| := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h), one_mul]
  have hsign : (∏ i : Fin p, (if θ i + x < 0 then (-1 : ℝ) else 1)) = -1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact hcard.neg_one_pow
  rw [hprod, hsign]; ring

private lemma tendsto_branchCutIntegrand_mul_cexp_nhdsGT {p : ℕ} (θ : Fin p → ℝ) (s x : ℝ)
    (hx : ∀ i : Fin p, θ i + x ≠ 0) :
    let k : ℕ := (Finset.univ.filter fun i : Fin p ↦ θ i + x < 0).card
    Tendsto
      (fun ν : ℝ ↦
        branchCutIntegrand θ (fun _ ↦ 1) 0 ((x : ℂ) + (ν : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * ((x : ℂ) + (ν : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((-Complex.I) ^ k *
        ((∏ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((Real.exp (s * x) : ℝ) : ℂ))) := by
  intro k
  have hprod_lim : Tendsto
      (fun ν : ℝ ↦ ∏ i : Fin p, (((θ i + x : ℝ) : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∏ i : Fin p, (if θ i + x < 0 then -Complex.I else (1 : ℂ)) *
        ((|θ i + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) :=
    tendsto_finset_prod' Finset.univ fun i _ ↦ tendsto_add_mul_I_cpow_neg_half (hx i)
  have hprod_eq : (∏ i : Fin p, (if θ i + x < 0 then -Complex.I else (1 : ℂ)) *
        ((|θ i + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
      (-Complex.I) ^ k * ((∏ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Complex.ofReal_prod]
  have hexp_lim : Tendsto
      (fun ν : ℝ ↦ Complex.exp ((s : ℂ) * ((x : ℂ) + (ν : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.exp (s * x) : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h0 : Tendsto (fun ν : ℝ ↦ Complex.exp ((s : ℂ) * ((x : ℂ) + (ν : ℂ) * Complex.I)))
        (𝓝 0) (𝓝 (Complex.exp ((s : ℂ) * ((x : ℂ) + (0 : ℂ) * Complex.I)))) :=
      (Continuous.continuousAt (by fun_prop)).tendsto
    simpa [Complex.ofReal_exp] using h0
  have hmul := (hprod_eq ▸ hprod_lim).mul hexp_lim
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  rw [branchCutIntegrand_ones_eq_prod θ hν.ne']

private lemma tendsto_branchCutIntegrand_sub_even {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (s x : ℝ) (hx : ∀ i : Fin p, θ i + x ≠ 0)
    (heven : Even (Finset.univ.filter fun i : Fin p ↦ θ i + x < 0).card) :
    let f : ℂ → ℂ :=
      fun t ↦ branchCutIntegrand θ (fun _ ↦ 1) 0 t * Complex.exp ((s : ℂ) * t)
    Tendsto
      (fun ν : ℝ ↦ f ((x : ℂ) - (ν : ℂ) * Complex.I) - f ((x : ℂ) + (ν : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro f
  obtain ⟨r, hr⟩ := heven
  have hlim := tendsto_branchCutIntegrand_mul_cexp_nhdsGT θ s x hx
  have him : Tendsto (fun ν : ℝ ↦ (f ((x : ℂ) + (ν : ℂ) * Complex.I)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have him' := Complex.continuous_im.continuousAt.tendsto.comp hlim
    have h0 : ((-Complex.I) ^ (Finset.univ.filter fun i : Fin p ↦ θ i + x < 0).card *
        ((∏ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((Real.exp (s * x) : ℝ) : ℂ)).im = 0 := by
      rw [hr, ← two_mul, neg_I_pow_even, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.ofReal_im]
    rw [h0] at him'
    exact him'
  have hlim2 : Tendsto
      (fun ν : ℝ ↦ -(2 * Complex.I * ((f ((x : ℂ) + (ν : ℂ) * Complex.I)).im : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp him).const_mul
      (2 * Complex.I) |>.neg
    simpa using hc
  refine hlim2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have hconj := branchCutIntegrand_mul_cexp_sub_conj hθ (fun _ ↦ 1) 0 s x ν hν.ne'
  calc -(2 * Complex.I * ((f ((x : ℂ) + (ν : ℂ) * Complex.I)).im : ℂ))
      = -(f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I)) := by
        rw [← hconj]
    _ = f ((x : ℂ) - (ν : ℂ) * Complex.I) - f ((x : ℂ) + (ν : ℂ) * Complex.I) := by ring

private lemma tendsto_branchCutIntegrand_sub_odd {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (s x : ℝ) (hx : ∀ i : Fin p, θ i + x ≠ 0) {r : ℕ}
    (hcard : (Finset.univ.filter fun i : Fin p ↦ θ i + x < 0).card = 2 * r + 1) :
    let f : ℂ → ℂ :=
      fun t ↦ branchCutIntegrand θ (fun _ ↦ 1) 0 t * Complex.exp ((s : ℂ) * t)
    Tendsto
      (fun ν : ℝ ↦ f ((x : ℂ) - (ν : ℂ) * Complex.I) - f ((x : ℂ) + (ν : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * Complex.I * ((-1 : ℝ) ^ r : ℂ)) *
        ((Real.exp (s * x) / Real.sqrt (-∏ i : Fin p, (θ i + x)) : ℝ) : ℂ))) := by
  intro f
  have hlim := tendsto_branchCutIntegrand_mul_cexp_nhdsGT θ s x hx
  have him_val : ((-Complex.I) ^ (Finset.univ.filter fun i : Fin p ↦ θ i + x < 0).card *
      ((∏ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((Real.exp (s * x) : ℝ) : ℂ)).im =
      -((-1 : ℝ) ^ r * (Real.exp (s * x) / Real.sqrt (-∏ i : Fin p, (θ i + x)))) := by
    rw [hcard, neg_I_pow_odd]
    have hsqrt : ∏ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (-∏ i : Fin p, (θ i + x)))⁻¹ := by
      have hpos : ∀ i : Fin p, 0 ≤ |θ i + x| := fun i ↦ abs_nonneg _
      rw [finset_prod_rpow' Finset.univ (fun i _ ↦ hpos i),
        prod_abs_eq_neg_prod_of_odd_card θ x ⟨r, hcard⟩,
        Real.rpow_neg (by
          rw [← prod_abs_eq_neg_prod_of_odd_card θ x ⟨r, hcard⟩]
          exact Finset.prod_nonneg fun i _ ↦ abs_nonneg _), Real.sqrt_eq_rpow]
    rw [hsqrt]
    have hmul : (((-1 : ℝ) ^ r : ℝ) : ℂ) * (-Complex.I) *
        (((Real.sqrt (-∏ i : Fin p, (θ i + x)))⁻¹ : ℝ) : ℂ) *
        ((Real.exp (s * x) : ℝ) : ℂ) =
        ((-((-1 : ℝ) ^ r * (Real.exp (s * x) /
          Real.sqrt (-∏ i : Fin p, (θ i + x)))) : ℝ) : ℂ) * Complex.I := by
      push_cast; rw [div_eq_mul_inv]; ring
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him := Complex.continuous_im.continuousAt.tendsto.comp hlim
  rw [him_val] at him
  have hlim2 : Tendsto
      (fun ν : ℝ ↦ -(2 * Complex.I * ((f ((x : ℂ) + (ν : ℂ) * Complex.I)).im : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * Complex.I * ((-1 : ℝ) ^ r : ℂ)) *
        ((Real.exp (s * x) / Real.sqrt (-∏ i : Fin p, (θ i + x)) : ℝ) : ℂ))) := by
    have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp him).const_mul
      (2 * Complex.I) |>.neg
    have heq : -(2 * Complex.I * ((-((-1 : ℝ) ^ r *
        (Real.exp (s * x) / Real.sqrt (-∏ i : Fin p, (θ i + x)))) : ℝ) : ℂ)) =
        (2 * Complex.I * ((-1 : ℝ) ^ r : ℂ)) *
          ((Real.exp (s * x) / Real.sqrt (-∏ i : Fin p, (θ i + x)) : ℝ) : ℂ) := by
      push_cast; ring
    exact heq ▸ hc
  refine hlim2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have hconj := branchCutIntegrand_mul_cexp_sub_conj hθ (fun _ ↦ 1) 0 s x ν hν.ne'
  calc -(2 * Complex.I * ((f ((x : ℂ) + (ν : ℂ) * Complex.I)).im : ℂ))
      = -(f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I)) := by
        rw [← hconj]
    _ = f ((x : ℂ) - (ν : ℂ) * Complex.I) - f ((x : ℂ) + (ν : ℂ) * Complex.I) := by ring

private def domBound {p : ℕ} (θ : Fin p → ℝ) (δ x : ℝ) : ℝ :=
  δ ^ (-((p : ℝ) / 2)) +
    δ ^ (-(((p : ℝ) - 1) / 2)) * ∑ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ))

private lemma norm_branchCutIntegrand_ones_le_dom {p : ℕ} (θ : Fin p → ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ i j : Fin p, i ≠ j → 2 * δ < |θ i - θ j|) {x y : ℝ} (hy : y ≠ 0)
    (hx : ∀ i : Fin p, θ i + x ≠ 0) :
    ‖branchCutIntegrand θ (fun _ ↦ 1) 0 ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      domBound θ δ x := by
  have hnorm := norm_branchCutIntegrand_of_im_ne_zero θ (fun _ ↦ 1) 0
    (by simpa using hy : ((x : ℂ) + (y : ℂ) * Complex.I).im ≠ 0)
  simp only [Pi.zero_apply, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, Complex.zero_re, Finset.sum_const_zero, Real.exp_zero, one_mul,
    Nat.cast_one] at hnorm
  rw [hnorm]
  have hfac : ∀ i : Fin p,
      ‖(θ i : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)) ≤
        |θ i + x| ^ (-(1 / 2 : ℝ)) := fun i ↦ by
    have hre : |θ i + x| ≤ ‖(θ i : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
      simpa using Complex.abs_re_le_norm ((θ i : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I))
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (hx i)) hre (by norm_num)
  have hle_prod :
      (∏ i : Fin p, ‖(θ i : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ))) ≤
        ∏ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun i _ ↦ hfac i
  refine hle_prod.trans ?_
  dsimp only [domBound]
  by_cases hsmall : ∃ i₀ : Fin p, |θ i₀ + x| ≤ δ
  · obtain ⟨i₀, hi₀⟩ := hsmall
    have hbig : ∀ i : Fin p, i ≠ i₀ → δ < |θ i + x| := fun i hii₀ ↦ by
      have hsep := hδ i i₀ hii₀
      have htri : |θ i - θ i₀| ≤ |θ i + x| + |θ i₀ + x| := by
        have hsub : θ i - θ i₀ = (θ i + x) - (θ i₀ + x) := by ring
        rw [hsub]; exact abs_sub _ _
      linarith
    have hprod_split : (∏ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ))) =
        |θ i₀ + x| ^ (-(1 / 2 : ℝ)) *
          ∏ i ∈ Finset.univ.erase i₀, |θ i + x| ^ (-(1 / 2 : ℝ)) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ |θ i + x| ^ (-(1 / 2 : ℝ)))
        (Finset.mem_univ i₀)).symm
    have herase_le : (∏ i ∈ Finset.univ.erase i₀, |θ i + x| ^ (-(1 / 2 : ℝ))) ≤
        δ ^ (-(((p : ℝ) - 1) / 2)) := by
      have hle_c : (∏ i ∈ Finset.univ.erase i₀, |θ i + x| ^ (-(1 / 2 : ℝ))) ≤
          ∏ _ ∈ Finset.univ.erase i₀, δ ^ (-(1 / 2 : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun i hi ↦
          Real.rpow_le_rpow_of_nonpos hδ0 (hbig i (Finset.mem_erase.mp hi).1).le (by norm_num)
      refine hle_c.trans_eq ?_
      have hp1 : 1 ≤ p := Nat.succ_le_of_lt (Fin.pos i₀)
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
        ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le, Nat.cast_sub hp1]
      congr 1; ring
    have hsum_le : |θ i₀ + x| ^ (-(1 / 2 : ℝ)) ≤ ∑ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ)) :=
      Finset.single_le_sum (f := fun i ↦ |θ i + x| ^ (-(1 / 2 : ℝ)))
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀)
    have h1 : (∏ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ))) ≤
        δ ^ (-(((p : ℝ) - 1) / 2)) * ∑ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ)) := by
      rw [hprod_split, mul_comm]
      exact mul_le_mul herase_le hsum_le (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg hδ0.le _)
    linarith [Real.rpow_nonneg hδ0.le (-((p : ℝ) / 2))]
  · push Not at hsmall
    have h1 : (∏ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ))) ≤ δ ^ (-((p : ℝ) / 2)) := by
      have hle_c : (∏ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ))) ≤
          ∏ _ : Fin p, δ ^ (-(1 / 2 : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun i _ ↦
          Real.rpow_le_rpow_of_nonpos hδ0 (hsmall i).le (by norm_num)
      refine hle_c.trans_eq ?_
      rw [Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
      congr 1; ring
    have h2 : 0 ≤ δ ^ (-(((p : ℝ) - 1) / 2)) * ∑ i : Fin p, |θ i + x| ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hδ0.le _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    linarith

private lemma integrableOn_abs_rpow_neg_half (c a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ |c + x| ^ (-(1 / 2 : ℝ))) (Icc a b) := by
  let M : ℝ := max |c + a| |c + b|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hint_rpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) ℙ 0 M :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_pos : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Icc 0 M) :=
    (hint_rpow.1).congr_set_ae Ioc_ae_eq_Icc.symm
  have hint_neg : IntegrableOn (fun u : ℝ ↦ (-u) ^ (-(1 / 2 : ℝ))) (Icc (-M) 0) := by
    have h := hint_pos.comp_neg
    have him : (-Icc 0 M : Set ℝ) = Icc (-M) 0 := by
      ext u; simp only [Set.mem_neg, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rwa [him] at h
  have hint_abs : IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (Icc (-M) M) := by
    have hunion : Icc (-M) M = Icc (-M) 0 ∪ Icc 0 M :=
      (Icc_union_Icc_eq_Icc (neg_nonpos.mpr hM) hM).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · refine hint_neg.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [abs_of_nonpos hu.2]
    · refine hint_pos.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [abs_of_nonneg hu.1]
  have hshift := (hint_abs.integrable_indicator measurableSet_Icc).comp_add_right c
  refine (hshift.integrableOn (s := Icc a b)).congr_fun (fun x hx ↦ ?_) measurableSet_Icc
  have h1 : x + c ≤ M := by
    rcases le_total 0 (x + c) with hxc | hxc
    · calc x + c ≤ b + c := by linarith [hx.2]
        _ ≤ |c + b| := by rw [add_comm b c]; exact le_abs_self _
        _ ≤ M := le_max_right _ _
    · exact hxc.trans hM
  have h2 : -M ≤ x + c := by
    rcases le_total (x + c) 0 with hxc | hxc
    · have : -(x + c) ≤ M := calc
        -(x + c) ≤ -(a + c) := by linarith [hx.1]
        _ ≤ |c + a| := by rw [add_comm a c]; exact neg_le_abs _
        _ ≤ M := le_max_left _ _
      linarith
    · exact (neg_nonpos.mpr hM).trans hxc
  dsimp only
  rw [Set.indicator_of_mem (show x + c ∈ Icc (-M) M from ⟨h2, h1⟩), add_comm x c]

private lemma integrableOn_domBound_Icc {p : ℕ} (θ : Fin p → ℝ) (δ a b : ℝ) :
    IntegrableOn (domBound θ δ) (Icc a b) :=
  (integrableOn_const (hs := by simp)).add
    ((integrableOn_finset_sum' Finset.univ fun i _ ↦
      integrableOn_abs_rpow_neg_half (θ i) a b).const_mul _)

private lemma ae_ne_neg_theta {p : ℕ} (θ : Fin p → ℝ) :
    ∀ᵐ x : ℝ ∂volume, ∀ i : Fin p, θ i + x ≠ 0 := by
  have h1 : ∀ i : Fin p, ∀ᵐ x : ℝ ∂volume, θ i + x ≠ 0 := fun i ↦ by
    rw [ae_iff]
    have hset : {x : ℝ | ¬(θ i + x ≠ 0)} = {-θ i} := by
      ext x; simp [add_eq_zero_iff_eq_neg']
    rw [hset, Real.volume_singleton]
  exact ae_all_iff.mpr h1

private lemma continuous_branchCutIntegrand_horiz {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (s ν : ℝ) (hν : ν ≠ 0) :
    Continuous (fun x : ℝ ↦
      branchCutIntegrand θ (fun _ ↦ 1) 0 ((x : ℂ) + (ν : ℂ) * Complex.I) *
        Complex.exp ((s : ℂ) * ((x : ℂ) + (ν : ℂ) * Complex.I))) := by
  have hdiff := (branchCutIntegrand_differentiableOn hθ (fun _ ↦ 1) 0).mul
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (s : ℂ))).differentiableOn)
  have hg : Continuous fun x : ℝ ↦ (x : ℂ) + (ν : ℂ) * Complex.I := by fun_prop
  exact continuousOn_univ.mp (hdiff.continuousOn.comp hg.continuousOn
    fun x _ ↦ notMem_integrandSingularSet_of_im_ne_zero (by simpa using hν))

end BranchCutLimits

/-! ### 3. Contour Limits as `ν → 0⁺` for Finite and Unbounded Branch Cuts -/

section ContourLimits

private lemma dist_add_pole_ge_delta {p : ℕ} {θ : Fin p → ℝ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ i j : Fin p, i ≠ j → 2 * δ < |θ i - θ j|) (j : Fin p) (σ : ℝ) (hσ : |σ| = 1) :
    ∀ i : Fin p, δ ≤ |θ i + (-θ j + σ * δ)| := fun i ↦ by
  by_cases hij : i = j
  · subst hij
    rw [show θ i + (-θ i + σ * δ) = σ * δ by ring, abs_mul, hσ, one_mul, abs_of_pos hδ0]
  · have hsep := hδ i j hij
    have htri : |θ i - θ j| ≤ |θ i + (-θ j + σ * δ)| + |σ * δ| := by
      have : θ i - θ j = (θ i + (-θ j + σ * δ)) - σ * δ := by ring
      rw [this]; exact abs_sub _ _
    rw [abs_mul, hσ, one_mul, abs_of_pos hδ0] at htri
    linarith

private lemma notMem_singular_rect_edges {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {δ ν : ℝ} (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → 2 * δ < |θ i - θ j|)
    (hν : 0 < ν) {k : ℕ} (hk : 2 * k + 1 < p) :
    frontier (Complex.Rectangle
        (((-θ ⟨2 * k + 1, hk⟩ - δ : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)
        (((-θ ⟨2 * k, by omega⟩ + δ : ℝ) : ℂ) + (ν : ℂ) * Complex.I)) ⊆
      (integrandSingularSet θ (fun _ ↦ 1))ᶜ := by
  let i₀ : Fin p := ⟨2 * k, by omega⟩
  let i₁ : Fin p := ⟨2 * k + 1, hk⟩
  have hmem_pair : ∀ q ∈ pairAdjacent (oddIndices (fun _ : Fin p ↦ 1)),
      ∃ j : Fin (p / 2), q.1 = ⟨2 * j.val, by omega⟩ ∧ q.2 = ⟨2 * j.val + 1, by omega⟩ := by
    intro q hq
    rw [oddIndices_ones, pairAdjacent_finRange_eq, List.mem_map] at hq
    rcases hq with ⟨j, _, rfl⟩
    exact ⟨j, rfl, rfl⟩
  intro t ht hts
  have him0 : t.im = 0 := by_contra fun h ↦ notMem_integrandSingularSet_of_im_ne_zero h hts
  rw [Complex.frontier_rectangle] at ht
  have hre : t.re = -θ i₁ - δ ∨ t.re = -θ i₀ + δ := by
    rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩
    · simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_add, mul_one, add_zero] at h2
      rcases h2 with h2' | h2' <;> linarith
    · simpa only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero] using h1
  have hdist : ∀ j : Fin p, δ ≤ |θ j + t.re| := fun j ↦ by
    rcases hre with h | h
    · simpa [h, show -θ i₁ - δ = -θ i₁ + (-1) * δ by ring] using
        dist_add_pole_ge_delta hδ0 hδ i₁ (-1) (by norm_num) j
    · simpa [h, show -θ i₀ + δ = -θ i₀ + 1 * δ by ring] using
        dist_add_pole_ge_delta hδ0 hδ i₀ 1 (by norm_num) j
  rw [integrandSingularSet_def, branchCutSegments_def] at hts
  rcases hts with (hfin | hunb) | ⟨j, rfl⟩
  · rcases mem_iUnion₂.mp hfin with ⟨ab, hab, x, hx, hxt⟩
    rw [finiteBranchCutPairs_def, List.mem_map] at hab
    rcases hab with ⟨q, hq, rfl⟩
    obtain ⟨j, hq1, hq2⟩ := hmem_pair q hq
    have hx_re : t.re = x := by rw [← hxt]; simp
    rcases lt_trichotomy j.val k with hjk | heq | hjk
    · have hsep := hδ q.2 i₀ (by simp [hq2, i₀, Fin.ext_iff]; omega)
      have hlt : θ q.2 < θ i₀ := hθ (by simp [hq2, i₀, Fin.lt_def]; omega)
      have hlt2 : θ i₀ < θ i₁ := hθ (by simp [i₀, i₁, Fin.lt_def])
      rw [abs_of_neg (sub_neg.mpr hlt)] at hsep
      rcases hre with h | h <;> linarith [hx.1, hx_re]
    · have hq1' : q.1 = i₀ := by rw [hq1]; exact Fin.ext (by simp [i₀, heq])
      have hq2' : q.2 = i₁ := by rw [hq2]; exact Fin.ext (by simp [i₁, heq])
      rw [hq1', hq2'] at hx
      rcases hre with h | h <;> linarith [hx.1, hx.2, hx_re]
    · have hsep := hδ i₁ q.1 (by simp [i₁, hq1, Fin.ext_iff]; omega)
      have hlt : θ i₁ < θ q.1 := hθ (by simp [i₁, hq1, Fin.lt_def]; omega)
      have hlt2 : θ i₀ < θ i₁ := hθ (by simp [i₀, i₁, Fin.lt_def])
      rw [abs_of_neg (sub_neg.mpr hlt)] at hsep
      rcases hre with h | h <;> linarith [hx.2, hx_re]
  · cases hc : unboundedBranchCutStart θ (fun _ ↦ 1) with
    | none => simp [hc] at hunb
    | some c =>
      rw [hc, Option.elim_some] at hunb
      rcases hunb with ⟨x, hx, hxt⟩
      have hx_re : t.re = x := by rw [← hxt]; simp
      rw [unboundedBranchCutStart_def, oddIndices_ones, Option.map_eq_some_iff] at hc
      rcases hc with ⟨m', hm', rfl⟩
      rcases Nat.even_or_odd p with heven | hodd
      · rw [oddTail_finRange_even_p p heven] at hm'
        cases hm'
      · have htail := oddTail_finRange_odd_p p hodd
        rw [htail, Option.some.injEq] at hm'
        subst hm'
        have hodd_val : 2 * k + 1 < p - 1 := by rcases hodd with ⟨m, rfl⟩; omega
        have hlt : i₁ < ⟨p - 1, by obtain ⟨m, rfl⟩ := hodd; omega⟩ := by
          simpa [i₁, Fin.lt_def] using hodd_val
        have hsep := hδ i₁ ⟨p - 1, by obtain ⟨m, rfl⟩ := hodd; omega⟩ hlt.ne
        rw [abs_of_neg (sub_neg.mpr (hθ hlt))] at hsep
        have hlt2 : θ i₀ < θ i₁ := hθ (by simp [i₀, i₁, Fin.lt_def])
        rcases hre with h | h <;> linarith [mem_Iic.mp hx, hx_re]
  · have hd := hdist j
    simp only [Complex.neg_re, Complex.ofReal_re, add_neg_cancel, abs_zero] at hd
    linarith

private lemma tendsto_vertical_edge_zero {p : ℕ} (θ : Fin p → ℝ) (s δ x₀ : ℝ) (hδ0 : 0 < δ)
    (hx₀ : ∀ i : Fin p, δ ≤ |θ i + x₀|) :
    let f : ℂ → ℂ :=
      fun t ↦ branchCutIntegrand θ (fun _ ↦ 1) 0 t * Complex.exp ((s : ℂ) * t)
    Tendsto (fun ν : ℝ ↦ Complex.I • ∫ y in (-ν)..ν, f ((x₀ : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro f
  let C : ℝ := δ ^ (-((p : ℝ) / 2)) * Real.exp (s * x₀)
  have hbound : ∀ ν : ℝ, 0 < ν →
      ‖Complex.I • ∫ y in (-ν)..ν, f ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (2 * ν) := by
    intro ν hν
    rw [norm_smul, Complex.norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := -ν) (b := ν)
      (C := C) (f := fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * Complex.I)) ?_
    · refine hle.trans_eq ?_
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos two_pos hν)]
    · have hae : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hae] with y hy _
      dsimp only [f]
      rw [norm_mul, Complex.norm_exp, show ((s : ℂ) * ((x₀ : ℂ) + (y : ℂ) * Complex.I)).re =
        s * x₀ by simp]
      have hnb := norm_branchCutIntegrand_le_of_norm_add_ge θ (fun _ ↦ 1) 0 hδ0
        (by simpa using hy : ((x₀ : ℂ) + (y : ℂ) * Complex.I).im ≠ 0) fun i ↦ by
        have hre : |θ i + x₀| ≤ ‖(θ i : ℂ) + ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ := by
          simpa using Complex.abs_re_le_norm ((θ i : ℂ) + ((x₀ : ℂ) + (y : ℂ) * Complex.I))
        exact (hx₀ i).trans hre
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, Finset.sum_const_zero, Real.exp_zero, one_mul, Nat.cast_one, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one] at hnb
      exact mul_le_mul_of_nonneg_right hnb (Real.exp_pos _).le
  have hlim0 : Tendsto (fun ν : ℝ ↦ C * (2 * ν)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h0 : Tendsto (fun ν : ℝ ↦ C * (2 * ν)) (𝓝 0) (𝓝 (C * (2 * 0))) :=
      (Continuous.continuousAt (by fun_prop)).tendsto
    simpa using h0
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun _ hν ↦ hbound _ hν) hlim0)

private lemma tendsto_finiteCut_rect_nu {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {s : ℝ} (hs : 0 < s) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : ∀ i j : Fin p, i ≠ j → 2 * δ < |θ i - θ j|) {k : ℕ} (hk : 2 * k + 1 < p) :
    let f : ℂ → ℂ :=
      fun t ↦ branchCutIntegrand θ (fun _ ↦ 1) 0 t * Complex.exp ((s : ℂ) * t)
    let a := θ ⟨2 * k, by omega⟩
    let b := θ ⟨2 * k + 1, hk⟩
    Tendsto
      (fun ν : ℝ ↦ TauCeti.Contour.Cycle.integral f
        (rectCycle (((-b - δ : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)
          (((-a + δ : ℝ) : ℂ) + (ν : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * Complex.I * ((-1 : ℝ) ^ k : ℂ)) * ((branchCutIntegral θ k s : ℝ) : ℂ))) := by
  intro f a b
  have hab : a < b := hθ (by simp [Fin.lt_def])
  have h_le : -b - δ ≤ -a + δ := by linarith
  let target : ℝ → ℂ := (Ioo (-b) (-a)).indicator fun x ↦
    (2 * Complex.I * ((-1 : ℝ) ^ k : ℂ)) *
      ((Real.exp (s * x) / Real.sqrt (-∏ i : Fin p, (θ i + x)) : ℝ) : ℂ)
  have hhoriz : Tendsto
      (fun ν : ℝ ↦ ∫ x in Ioc (-b - δ) (-a + δ),
        (f ((x : ℂ) - (ν : ℂ) * Complex.I) - f ((x : ℂ) + (ν : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Ioc (-b - δ) (-a + δ), target x)) := by
    let B : ℝ → ℝ := fun x ↦ 2 * Real.exp (s * (-a + δ)) * domBound θ δ x
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
      have hc1 := continuous_branchCutIntegrand_horiz hθ s (-ν) (neg_ne_zero.mpr hν.ne')
      have hc2 := continuous_branchCutIntegrand_horiz hθ s ν hν.ne'
      have hc1' : Continuous fun x : ℝ ↦ f ((x : ℂ) - (ν : ℂ) * Complex.I) := by
        refine hc1.congr fun x ↦ ?_; dsimp [f]; rw [Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
      exact (hc1'.sub hc2).aestronglyMeasurable.restrict
    · filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (ae_ne_neg_theta θ)] with x hx hne
      have hexp_le : Real.exp (s * x) ≤ Real.exp (s * (-a + δ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hs.le)
      have hnb1 : ‖f ((x : ℂ) - (ν : ℂ) * Complex.I)‖ ≤
          Real.exp (s * (-a + δ)) * domBound θ δ x := by
        dsimp only [f]
        rw [norm_mul, Complex.norm_exp, show ((s : ℂ) * ((x : ℂ) - (ν : ℂ) * Complex.I)).re =
          s * x by simp, sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, mul_comm]
        exact mul_le_mul hexp_le
          (norm_branchCutIntegrand_ones_le_dom θ hδ0 hδ (neg_ne_zero.mpr hν.ne') hne)
          (norm_nonneg _) (Real.exp_pos _).le
      have hnb2 : ‖f ((x : ℂ) + (ν : ℂ) * Complex.I)‖ ≤
          Real.exp (s * (-a + δ)) * domBound θ δ x := by
        dsimp only [f]
        rw [norm_mul, Complex.norm_exp, show ((s : ℂ) * ((x : ℂ) + (ν : ℂ) * Complex.I)).re =
          s * x by simp, mul_comm]
        exact mul_le_mul hexp_le
          (norm_branchCutIntegrand_ones_le_dom θ hδ0 hδ hν.ne' hne)
          (norm_nonneg _) (Real.exp_pos _).le
      dsimp only [B]
      exact (norm_sub_le _ _).trans (by linarith)
    · exact ((integrableOn_domBound_Icc θ δ (-b - δ) (-a + δ)).mono_set
        Ioc_subset_Icc_self).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (ae_ne_neg_theta θ)] with x hx hne
      have hbelow : ∀ i : Fin p, i.val < 2 * k → θ i + x < 0 := fun i hi ↦ by
        have hlt : i < ⟨2 * k, by omega⟩ := hi
        have hsep := hδ i ⟨2 * k, by omega⟩ hlt.ne
        rw [abs_of_neg (sub_neg.mpr (hθ hlt))] at hsep
        dsimp only [a] at hx
        linarith [hx.2, hsep]
      have habove : ∀ i : Fin p, 2 * k + 1 < i.val → 0 < θ i + x := fun i hi ↦ by
        have hlt : ⟨2 * k + 1, hk⟩ < i := hi
        have hsep := hδ ⟨2 * k + 1, hk⟩ i hlt.ne
        rw [abs_of_neg (sub_neg.mpr (hθ hlt))] at hsep
        dsimp only [b] at hx
        linarith [hx.1, hsep]
      by_cases hxI : x ∈ Ioo (-b) (-a)
      · have hfilt : (Finset.univ.filter fun i : Fin p ↦ θ i + x < 0) =
            Finset.univ.filter fun i : Fin p ↦ i.val < 2 * k + 1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Nat.lt_trichotomy i.val (2 * k + 1) with hlt | heq | hgt
          · have hle : i.val < 2 * k ∨ i.val = 2 * k := by omega
            rcases hle with hlt' | heq'
            · exact iff_of_true (hbelow i hlt') hlt
            · have hi0 : i = ⟨2 * k, by omega⟩ := Fin.ext heq'
              exact iff_of_true (by rw [hi0]; change a + x < 0; linarith [hxI.2]) hlt
          · have hi1 : i = ⟨2 * k + 1, hk⟩ := Fin.ext heq
            exact iff_of_false
              (not_lt.mpr (by rw [hi1]; change 0 ≤ b + x; linarith [hxI.1])) (by omega)
          · exact iff_of_false (not_lt.mpr (habove i hgt).le) (by omega)
        have hcard : (Finset.univ.filter fun i : Fin p ↦ θ i + x < 0).card = 2 * k + 1 := by
          rw [hfilt, card_filter_val_lt (by omega : 2 * k + 1 ≤ p)]
        simpa [target, hxI] using tendsto_branchCutIntegrand_sub_odd hθ s x hne hcard
      · have hor : x < -b ∨ -a < x := by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hxI
          rcases hxI with h | h
          · exact Or.inl (lt_of_le_of_ne h fun heq ↦
              hne ⟨2 * k + 1, hk⟩ (by change b + x = 0; linarith))
          · exact Or.inr (lt_of_le_of_ne h fun heq ↦
              hne ⟨2 * k, by omega⟩ (by change a + x = 0; linarith))
        have heven : Even (Finset.univ.filter fun i : Fin p ↦ θ i + x < 0).card := by
          rcases hor with hltb | hgta
          · have hfilt : (Finset.univ.filter fun i : Fin p ↦ θ i + x < 0) =
                Finset.univ.filter fun i : Fin p ↦ i.val < 2 * k + 2 := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases lt_or_ge i.val (2 * k + 2) with hlt | hge
              · have hcases : i.val < 2 * k ∨ i.val = 2 * k ∨ i.val = 2 * k + 1 := by omega
                rcases hcases with h1 | h2 | h3
                · exact iff_of_true (hbelow i h1) hlt
                · have hi0 : i = ⟨2 * k, by omega⟩ := Fin.ext h2
                  exact iff_of_true (by rw [hi0]; change a + x < 0; linarith) hlt
                · have hi1 : i = ⟨2 * k + 1, hk⟩ := Fin.ext h3
                  exact iff_of_true (by rw [hi1]; change b + x < 0; linarith) hlt
              · exact iff_of_false (not_lt.mpr (habove i (by omega)).le) (not_lt.mpr hge)
            rw [hfilt, card_filter_val_lt (by omega : 2 * k + 2 ≤ p)]
            exact ⟨k + 1, by ring⟩
          · have hfilt : (Finset.univ.filter fun i : Fin p ↦ θ i + x < 0) =
                Finset.univ.filter fun i : Fin p ↦ i.val < 2 * k := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases lt_or_ge i.val (2 * k) with hlt | hge
              · exact iff_of_true (hbelow i hlt) hlt
              · have hcases : i.val = 2 * k ∨ i.val = 2 * k + 1 ∨ 2 * k + 1 < i.val := by omega
                rcases hcases with h1 | h2 | h3
                · have hi0 : i = ⟨2 * k, by omega⟩ := Fin.ext h1
                  exact iff_of_false
                    (not_lt.mpr (by rw [hi0]; change 0 ≤ a + x; linarith)) (not_lt.mpr hge)
                · have hi1 : i = ⟨2 * k + 1, hk⟩ := Fin.ext h2
                  exact iff_of_false
                    (not_lt.mpr (by rw [hi1]; change 0 ≤ b + x; linarith)) (not_lt.mpr hge)
                · exact iff_of_false (not_lt.mpr (habove i h3).le) (not_lt.mpr hge)
            rw [hfilt, card_filter_val_lt (by omega : 2 * k ≤ p)]
            exact ⟨k, by ring⟩
        simpa [target, hxI] using tendsto_branchCutIntegrand_sub_even hθ s x hne heven
  have htarget_eq :
      (∫ x in Ioc (-b - δ) (-a + δ), target x) =
        (2 * Complex.I * ((-1 : ℝ) ^ k : ℂ)) * ((branchCutIntegral θ k s : ℝ) : ℂ) := by
    have hinter : Ioc (-b - δ) (-a + δ) ∩ Ioo (-b) (-a) = Ioo (-b) (-a) :=
      inter_eq_right.mpr fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    dsimp only [target]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, hinter,
      integral_const_mul, ← branchCutIntegralPlus_eq_branchCutIntegral hθ k s,
      branchCutIntegralPlus_of_lt θ hk s]
    have hcoe : (∫ x in Ioo (-b) (-a),
        ((Real.exp (s * x) / Real.sqrt (-∏ i : Fin p, (θ i + x)) : ℝ) : ℂ)) =
        ((∫ x in Ioo (-b) (-a),
          Real.exp (s * x) / Real.sqrt (-∏ i : Fin p, (θ i + x)) : ℝ) : ℂ) := by
      simpa using Complex.ofRealCLM.integral_comp_comm
        (integrableOn_branchCutIntegralPlus_Ioo hθ hk s)
    rw [hcoe]
  rw [htarget_eq] at hhoriz
  have hvert_r := tendsto_vertical_edge_zero θ s δ (-a + δ) hδ0
    fun i ↦ (dist_add_pole_ge_delta hδ0 hδ ⟨2 * k, by omega⟩ 1 (by norm_num) i).trans_eq
      (by dsimp [a]; ring_nf)
  have hvert_l := tendsto_vertical_edge_zero θ s δ (-b - δ) hδ0
    fun i ↦ (dist_add_pole_ge_delta hδ0 hδ ⟨2 * k + 1, hk⟩ (-1) (by norm_num) i).trans_eq
      (by dsimp [b]; ring_nf)
  have hcomb := (hhoriz.add hvert_r).sub hvert_l
  rw [add_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have hcont : ContinuousOn f (frontier (Complex.Rectangle
      (((-b - δ : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)
      (((-a + δ : ℝ) : ℂ) + (ν : ℂ) * Complex.I))) :=
    ((branchCutIntegrand_differentiableOn hθ (fun _ ↦ 1) 0).mul
      ((Complex.differentiable_exp.comp
        (differentiable_id.const_mul (s : ℂ))).differentiableOn)).continuousOn.mono
      (notMem_singular_rect_edges hθ hδ0 hδ hν hk)
  rw [integral_rectCycle hcont]
  have hc1 := continuous_branchCutIntegrand_horiz hθ s (-ν) (neg_ne_zero.mpr hν.ne')
  have hc2 := continuous_branchCutIntegrand_horiz hθ s ν hν.ne'
  have hc1' : Continuous fun x : ℝ ↦ f ((x : ℂ) - (ν : ℂ) * Complex.I) := by
    refine hc1.congr fun x ↦ ?_; dsimp [f]; rw [Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) - (ν : ℂ) * Complex.I))
      volume (-b - δ) (-a + δ) := hc1'.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I))
      volume (-b - δ) (-a + δ) := hc2.intervalIntegrable _ _
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    zero_add, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, neg_zero]
  have hsub : (∫ x in (-b - δ)..(-a + δ), f ((x : ℂ) - (ν : ℂ) * Complex.I)) -
      ∫ x in (-b - δ)..(-a + δ), f ((x : ℂ) + (ν : ℂ) * Complex.I) =
      ∫ x in Ioc (-b - δ) (-a + δ),
        (f ((x : ℂ) - (ν : ℂ) * Complex.I) - f ((x : ℂ) + (ν : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_of_le h_le, ← intervalIntegral.integral_sub hi1 hi2]
  have heq1 : (∫ x in (-b - δ)..(-a + δ), f ((x : ℂ) + (-(ν : ℂ)) * Complex.I)) =
      ∫ x in (-b - δ)..(-a + δ), f ((x : ℂ) - (ν : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [neg_mul, sub_eq_add_neg]
  rw [heq1, hsub]

private lemma tendsto_finiteCutCycleSum_nu {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {s : ℝ} (hs : 0 < s) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : ∀ i j : Fin p, i ≠ j → 2 * δ < |θ i - θ j|) :
    let f : ℂ → ℂ :=
      fun t ↦ branchCutIntegrand θ (fun _ ↦ 1) 0 t * Complex.exp ((s : ℂ) * t)
    Tendsto (fun ν : ℝ ↦ TauCeti.Contour.Cycle.integral f (finiteCutCycleSum θ (fun _ ↦ 1) δ ν))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * Complex.I : ℂ) *
        ((∑ k ∈ Finset.range (p / 2), (-1 : ℝ) ^ k * branchCutIntegral θ k s : ℝ) : ℂ))) := by
  intro f
  have hsum : Tendsto
      (fun ν : ℝ ↦ ∑ k : Fin (p / 2), TauCeti.Contour.Cycle.integral f
        (rectCycle (((-θ ⟨2 * k.val + 1, by omega⟩ - δ : ℝ) : ℂ) +
            ((-ν : ℝ) : ℂ) * Complex.I)
          (((-θ ⟨2 * k.val, by omega⟩ + δ : ℝ) : ℂ) + (ν : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ k : Fin (p / 2),
        (2 * Complex.I * ((-1 : ℝ) ^ k.val : ℂ)) *
          ((branchCutIntegral θ k.val s : ℝ) : ℂ))) :=
    tendsto_finset_sum' Finset.univ fun k _ ↦
      tendsto_finiteCut_rect_nu hθ hs δ hδ0 hδ (k := k.val) (by omega)
  have heq : (∑ k : Fin (p / 2),
        (2 * Complex.I * ((-1 : ℝ) ^ k.val : ℂ)) * ((branchCutIntegral θ k.val s : ℝ) : ℂ)) =
      (2 * Complex.I : ℂ) *
        ((∑ k ∈ Finset.range (p / 2), (-1 : ℝ) ^ k * branchCutIntegral θ k s : ℝ) : ℂ) := by
    rw [sum_fin_eq_sum_range (p / 2) fun k ↦
      (2 * Complex.I * ((-1 : ℝ) ^ k : ℂ)) * ((branchCutIntegral θ k s : ℝ) : ℂ),
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [heq] at hsum
  exact hsum.congr (fun ν ↦ (finiteCutCycleSum_ones_integral θ δ ν f).symm)

private lemma integrableOn_unbounded_neg_Iio {m : ℕ} {θ : Fin (2 * m + 1) → ℝ}
    (hθ : StrictMono θ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn
      (fun x : ℝ ↦ Real.exp (s * x) / Real.sqrt (-∏ i : Fin (2 * m + 1), (θ i + x)))
      (Iio (-θ (Fin.last (2 * m)))) := by
  let a := θ (Fin.last (2 * m))
  have him : (fun u : ℝ ↦ -u) '' Ioi a = Iio (-a) := by
    ext x; simp only [mem_image, mem_Ioi, mem_Iio]
    exact ⟨fun ⟨u, hu, he⟩ ↦ by linarith, fun hx ↦ ⟨-x, by linarith, neg_neg x⟩⟩
  rw [← him]
  refine (MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    (f := fun u : ℝ ↦ -u) (f' := fun _ ↦ -1) (s := Ioi a) measurableSet_Ioi
    (fun u _ ↦ (hasDerivAt_neg u).hasDerivWithinAt) (fun _ _ _ _ huv ↦ neg_le_neg huv)
    (g := fun x : ℝ ↦ Real.exp (s * x) /
      Real.sqrt (-∏ i : Fin (2 * m + 1), (θ i + x)))).2 ?_
  refine (integrableOn_unboundedBranchCutIntegral hθ hs).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  simp only [neg_neg, one_smul, mul_neg, neg_mul,
    show (∏ i : Fin (2 * m + 1), (θ i + -u)) = ∏ i : Fin (2 * m + 1), (θ i - u) from
      Finset.prod_congr rfl fun _ _ ↦ by ring]

private lemma tendsto_unbounded_jump_nu {m : ℕ} {θ : Fin (2 * m + 1) → ℝ} (hθ : StrictMono θ)
    {s : ℝ} (hs : 0 < s) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : ∀ i j : Fin (2 * m + 1), i ≠ j → 2 * δ < |θ i - θ j|) :
    let f : ℂ → ℂ :=
      fun t ↦ branchCutIntegrand θ (fun _ ↦ 1) 0 t * Complex.exp ((s : ℂ) * t)
    let x_split := -θ (Fin.last (2 * m)) + δ
    Tendsto
      (fun ν : ℝ ↦ ∫ x in Iic x_split,
        (f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(2 * Complex.I * ((-1 : ℝ) ^ m : ℂ)) *
        ((unboundedBranchCutIntegral θ s : ℝ) : ℂ))) := by
  intro f x_split
  let c := θ (Fin.last (2 * m))
  let A : ℝ := -c - 1
  have hAx : A ≤ x_split := by dsimp [A, x_split, c]; linarith
  let B : ℝ → ℝ := fun x ↦
    if x ≤ A then 2 * Real.exp (s * x) else 2 * Real.exp (s * x_split) * domBound θ δ x
  let target : ℝ → ℂ := (Iio (-c)).indicator fun x ↦
    -(2 * Complex.I * ((-1 : ℝ) ^ m : ℂ)) *
      ((Real.exp (s * x) / Real.sqrt (-∏ i : Fin (2 * m + 1), (θ i + x)) : ℝ) : ℂ)
  have hB_int : IntegrableOn B (Iic x_split) := by
    have hunion : Iic x_split = Iic A ∪ Ioc A x_split := (Iic_union_Ioc_eq_Iic hAx).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · have hexp_int : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp (s * x)) (Iic A) := by
        have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) (-A)).comp_neg
        have him : (-Ioi (-A) : Set ℝ) = Iio A := by ext x; simp
        rw [him] at hi
        refine ((hi.congr_set_ae (Iio_ae_eq_Iic.symm)).const_mul 2).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
        simp [mul_neg]
      refine hexp_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      simp [B, mem_Iic.mp hx]
    · have hdom_int : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp (s * x_split) * domBound θ δ x)
          (Ioc A x_split) :=
        ((integrableOn_domBound_Icc θ δ A x_split).mono_set Ioc_subset_Icc_self).const_mul _
      refine hdom_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp [B, not_le.mpr hx.1]
  have hlim : Tendsto
      (fun ν : ℝ ↦ ∫ x in Iic x_split,
        (f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Iic x_split, target x)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
      have hc1 := continuous_branchCutIntegrand_horiz hθ s ν hν.ne'
      have hc2 := continuous_branchCutIntegrand_horiz hθ s (-ν) (neg_ne_zero.mpr hν.ne')
      have hc2' : Continuous fun x : ℝ ↦ f ((x : ℂ) - (ν : ℂ) * Complex.I) := by
        refine hc2.congr fun x ↦ ?_; dsimp [f]; rw [Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
      exact (hc1.sub hc2').aestronglyMeasurable.restrict
    · filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
      filter_upwards [ae_restrict_mem measurableSet_Iic,
        ae_restrict_of_ae (ae_ne_neg_theta θ)] with x hx hne
      by_cases hxA : x ≤ A
      · have hx_le : ∀ i : Fin (2 * m + 1),
            ((x : ℂ) + (ν : ℂ) * Complex.I).re ≤ -(θ i) - 1 := fun i ↦ by
          have := hθ.monotone (Fin.le_last i)
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.I_im, Complex.ofReal_im, mul_one, sub_zero, add_zero]
          dsimp [A, c] at hxA; linarith
        have hx_le' : ∀ i : Fin (2 * m + 1),
            ((x : ℂ) - (ν : ℂ) * Complex.I).re ≤ -(θ i) - 1 := fun i ↦ by
          have := hθ.monotone (Fin.le_last i)
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.I_im, Complex.ofReal_im, mul_one, sub_zero]
          dsimp [A, c] at hxA; linarith
        have hnb1 := norm_branchCutIntegrand_le_of_re_le θ (fun _ ↦ 1) 0 hx_le
        have hnb2 := norm_branchCutIntegrand_le_of_re_le θ (fun _ ↦ 1) 0 hx_le'
        simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div, Finset.sum_const_zero, Real.exp_zero] at hnb1 hnb2
        have h1 : ‖f ((x : ℂ) + (ν : ℂ) * Complex.I)‖ ≤ Real.exp (s * x) := by
          dsimp only [f]
          rw [norm_mul, Complex.norm_exp, show ((s : ℂ) * ((x : ℂ) + (ν : ℂ) * Complex.I)).re =
            s * x by simp]
          exact mul_le_of_le_one_left (Real.exp_pos _).le hnb1
        have h2 : ‖f ((x : ℂ) - (ν : ℂ) * Complex.I)‖ ≤ Real.exp (s * x) := by
          dsimp only [f]
          rw [norm_mul, Complex.norm_exp, show ((s : ℂ) * ((x : ℂ) - (ν : ℂ) * Complex.I)).re =
            s * x by simp]
          exact mul_le_of_le_one_left (Real.exp_pos _).le hnb2
        simp only [B, hxA, ↓reduceIte]
        exact (norm_sub_le _ _).trans (by linarith)
      · have hexp_le : Real.exp (s * x) ≤ Real.exp (s * x_split) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_Iic.mp hx) hs.le)
        have h1 : ‖f ((x : ℂ) + (ν : ℂ) * Complex.I)‖ ≤
            Real.exp (s * x_split) * domBound θ δ x := by
          dsimp only [f]
          rw [norm_mul, Complex.norm_exp, show ((s : ℂ) * ((x : ℂ) + (ν : ℂ) * Complex.I)).re =
            s * x by simp, mul_comm]
          exact mul_le_mul hexp_le
            (norm_branchCutIntegrand_ones_le_dom θ hδ0 hδ hν.ne' hne)
            (norm_nonneg _) (Real.exp_pos _).le
        have h2 : ‖f ((x : ℂ) - (ν : ℂ) * Complex.I)‖ ≤
            Real.exp (s * x_split) * domBound θ δ x := by
          dsimp only [f]
          rw [norm_mul, Complex.norm_exp, show ((s : ℂ) * ((x : ℂ) - (ν : ℂ) * Complex.I)).re =
            s * x by simp, sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, mul_comm]
          exact mul_le_mul hexp_le
            (norm_branchCutIntegrand_ones_le_dom θ hδ0 hδ (neg_ne_zero.mpr hν.ne') hne)
            (norm_nonneg _) (Real.exp_pos _).le
        simp only [B, hxA, ↓reduceIte]
        exact (norm_sub_le _ _).trans (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Iic,
        ae_restrict_of_ae (ae_ne_neg_theta θ)] with x hx hne
      have hbelow : ∀ i : Fin (2 * m + 1), i.val < 2 * m → θ i + x < 0 := fun i hi ↦ by
        have hlt : i < Fin.last (2 * m) := hi
        have hsep := hδ i (Fin.last (2 * m)) hlt.ne
        rw [abs_of_neg (sub_neg.mpr (hθ hlt))] at hsep
        have hx' : x ≤ -c + δ := mem_Iic.mp hx
        dsimp only [c] at hx'
        linarith [hsep, hx']
      by_cases hxc : x < -c
      · have hfilt : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ θ i + x < 0) =
            Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rcases lt_or_eq_of_le (Fin.is_le i) with hlt | heq
          · exact hbelow i (by simpa using hlt)
          · rw [show i = Fin.last (2 * m) from Fin.ext heq]
            change c + x < 0; linarith
        have hcard : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ θ i + x < 0).card =
            2 * m + 1 := by
          rw [hfilt, Finset.card_fin]
        have hsub := (tendsto_branchCutIntegrand_sub_odd hθ s x hne hcard).neg
        have hrew : (fun ν : ℝ ↦ -(f ((x : ℂ) - (ν : ℂ) * Complex.I) -
            f ((x : ℂ) + (ν : ℂ) * Complex.I))) =
            fun ν : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I) -
              f ((x : ℂ) - (ν : ℂ) * Complex.I) := funext fun _ ↦ by ring
        rw [hrew] at hsub
        simpa [target, hxc, neg_mul] using hsub
      · have hcgtx : 0 < c + x := by
          have := not_lt.mp hxc
          exact lt_of_le_of_ne (by linarith)
            (fun h ↦ hne (Fin.last (2 * m)) (by simpa [c] using h.symm))
        have hfilt : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ θ i + x < 0) =
            Finset.univ.filter fun i : Fin (2 * m + 1) ↦ i.val < 2 * m := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases lt_or_eq_of_le (Fin.is_le i) with hlt | heq
          · exact iff_of_true (hbelow i (by simpa using hlt)) (by simpa using hlt)
          · rw [show i = Fin.last (2 * m) from Fin.ext heq]
            exact iff_of_false (not_lt.mpr (by change 0 ≤ c + x; linarith)) (by simp)
        have heven : Even (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ θ i + x < 0).card := by
          rw [hfilt, card_filter_val_lt (by omega : 2 * m ≤ 2 * m + 1)]
          exact ⟨m, by ring⟩
        have hsub := (tendsto_branchCutIntegrand_sub_even hθ s x hne heven).neg
        have hrew : (fun ν : ℝ ↦ -(f ((x : ℂ) - (ν : ℂ) * Complex.I) -
            f ((x : ℂ) + (ν : ℂ) * Complex.I))) =
            fun ν : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I) -
              f ((x : ℂ) - (ν : ℂ) * Complex.I) := funext fun _ ↦ by ring
        rw [hrew, neg_zero] at hsub
        simpa [target, hxc] using hsub
  have htarget_eq : (∫ x in Iic x_split, target x) =
      -(2 * Complex.I * ((-1 : ℝ) ^ m : ℂ)) * ((unboundedBranchCutIntegral θ s : ℝ) : ℂ) := by
    have hinter : Iic x_split ∩ Iio (-c) = Iio (-c) :=
      inter_eq_right.mpr fun x hx ↦ mem_Iic.mpr (by
        dsimp [x_split, c]; linarith [mem_Iio.mp hx])
    dsimp only [target]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Iio, hinter, integral_const_mul]
    have hcoe : (∫ x in Iio (-c),
        ((Real.exp (s * x) / Real.sqrt (-∏ i : Fin (2 * m + 1), (θ i + x)) : ℝ) : ℂ)) =
        ((∫ x in Iio (-c),
          Real.exp (s * x) / Real.sqrt (-∏ i : Fin (2 * m + 1), (θ i + x)) : ℝ) : ℂ) := by
      simpa using Complex.ofRealCLM.integral_comp_comm (integrableOn_unbounded_neg_Iio hθ hs)
    have hcomp : (∫ x in Iio (-c),
        Real.exp (s * x) / Real.sqrt (-∏ i : Fin (2 * m + 1), (θ i + x))) =
        unboundedBranchCutIntegral θ s := by
      rw [unboundedBranchCutIntegral_def]
      have him_pre : Neg.neg ⁻¹' Iio (-c) = Ioi c := by ext t; simp
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun x : ℝ ↦ Real.exp (s * x) / Real.sqrt (-∏ i : Fin (2 * m + 1), (θ i + x)))
        (Iio (-c))
      rw [him_pre] at hmp
      rw [← hmp]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [mul_neg, neg_mul]
      congr 3
    rw [hcoe, hcomp]
  exact htarget_eq ▸ hlim

end ContourLimits

/-! ### 4. Theorem 2 (`Theo:Bingh`): Central Single-Degree-of-Freedom PDF -/

section TheoremTwoPDF

/-- **Theorem 2 (PDF, even dimension `p = 2 * k`)** (`Univariate_integral_reduced.tex:638-645,
1697-1724`): alternating branch-cut integral representation of `chiSquaredLinCombPDFReal` for
`n = 1` and `γ = 0`. -/
theorem theorem_two_pdf_even {k : ℕ} {θ : Fin (2 * k) → ℝ} (hθ : StrictMono θ)
    (hpos : ∀ i, 0 < θ i) {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal θ (fun _ ↦ 1) 0 s =
      ((∏ i : Fin (2 * k), Real.sqrt (θ i)) / Real.pi) *
        ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * branchCutIntegral θ r s := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [chiSquaredLinCombPDFReal_def]
  · have hp : 0 < 2 * k := by omega
    obtain ⟨r, δ, hr0, hδ0, hr, hδ, _, _⟩ := exists_pole_cut_radii hθ hpos
    have hr' : ∀ i j : Fin (2 * k), i ≠ j → r < |θ i - θ j| := hr
    have hδ' : ∀ i j : Fin (2 * k), i ≠ j → δ < |θ i - θ j| := fun i j hij ↦ by
      linarith [hδ i j hij]
    have heven : Even (oddIndices (fun _ : Fin (2 * k) ↦ 1)).length := by
      rw [oddIndices_ones, List.length_finRange]; exact ⟨k, by ring⟩
    let f : ℂ → ℂ :=
      fun t ↦ branchCutIntegrand θ (fun _ ↦ 1) 0 t * Complex.exp ((s : ℂ) * t)
    have hconst : ∀ ν : ℝ, 0 < ν →
        ((chiSquaredLinCombPDFReal θ (fun _ ↦ 1) 0 s : ℝ) : ℂ) =
          ((kappa θ (fun _ ↦ 1) 0 : ℂ) / (2 * Real.pi * Complex.I)) *
            TauCeti.Contour.Cycle.integral f (finiteCutCycleSum θ (fun _ ↦ 1) δ ν) := by
      intro ν hν
      have h1 := theorem_one_pdf_even hp hθ hpos (fun _ ↦ Nat.one_pos) 0 hs heven
        hr0 hr' hδ0 hδ' hν
      simpa [f, typeOnePoleCycleSum_ones] using h1
    have hlim := (tendsto_finiteCutCycleSum_nu hθ hs δ hδ0 hδ).const_mul
      ((kappa θ (fun _ ↦ 1) 0 : ℂ) / (2 * Real.pi * Complex.I))
    have heq : ((chiSquaredLinCombPDFReal θ (fun _ ↦ 1) 0 s : ℝ) : ℂ) =
        ((kappa θ (fun _ ↦ 1) 0 : ℂ) / (2 * Real.pi * Complex.I)) *
          ((2 * Complex.I : ℂ) *
            ((∑ r ∈ Finset.range ((2 * k) / 2),
              (-1 : ℝ) ^ r * branchCutIntegral θ r s : ℝ) : ℂ)) :=
      tendsto_nhds_unique
        ((tendsto_const_nhds (x := ((chiSquaredLinCombPDFReal θ (fun _ ↦ 1) 0 s : ℝ) : ℂ))
          (f := 𝓝[>] (0 : ℝ))).congr'
          (eventually_nhdsWithin_of_forall fun _ hν ↦ hconst _ hν))
        hlim
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [kappa_ones_zero, show (2 * k) / 2 = k by omega] at heq
    have hsimp : ((∏ i : Fin (2 * k), Real.sqrt (θ i) : ℝ) : ℂ) / (2 * Real.pi * Complex.I) *
        ((2 * Complex.I : ℂ) *
          ((∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * branchCutIntegral θ r s : ℝ) : ℂ)) =
        ((((∏ i : Fin (2 * k), Real.sqrt (θ i)) / Real.pi) *
          ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * branchCutIntegral θ r s : ℝ) : ℂ) := by
      push_cast; field_simp [hpi, Complex.I_ne_zero, Real.pi_ne_zero]
    rw [hsimp] at heq
    exact Complex.ofReal_inj.mp heq

/-- **Theorem 2 (PDF, odd dimension `p = 2 * k + 1`)** (`Univariate_integral_reduced.tex:638-645,
1697-1724`): alternating branch-cut integral representation including the unbounded cut. -/
theorem theorem_two_pdf_odd {k : ℕ} {θ : Fin (2 * k + 1) → ℝ} (hθ : StrictMono θ)
    (hpos : ∀ i, 0 < θ i) {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal θ (fun _ ↦ 1) 0 s =
      ((∏ i : Fin (2 * k + 1), Real.sqrt (θ i)) / Real.pi) *
        ((∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * branchCutIntegral θ r s) +
          (-1 : ℝ) ^ k * unboundedBranchCutIntegral θ s) := by
  have hp : 0 < 2 * k + 1 := by omega
  obtain ⟨r, δ, hr0, hδ0, hr, hδ, _, _⟩ := exists_pole_cut_radii hθ hpos
  have hr' : ∀ i j : Fin (2 * k + 1), i ≠ j → r < |θ i - θ j| := hr
  have hδ' : ∀ i j : Fin (2 * k + 1), i ≠ j → δ < |θ i - θ j| := fun i j hij ↦ by
    linarith [hδ i j hij]
  let c := θ (Fin.last (2 * k))
  let x_split := -c + δ
  have hc : unboundedBranchCutStart θ (fun _ ↦ 1) = some c := unboundedBranchCutStart_ones_odd θ
  have hx_lo : -c < x_split := by dsimp [x_split]; linarith
  have hx_hi : ∀ i : Fin (2 * k + 1), θ i < c → x_split < -θ i := fun i hi ↦ by
    have hsep := hδ i (Fin.last (2 * k)) (fun h ↦ by simp [h, c] at hi)
    rw [abs_of_neg (sub_neg.mpr hi)] at hsep
    dsimp [x_split, c] at *; linarith
  let f : ℂ → ℂ :=
    fun t ↦ branchCutIntegrand θ (fun _ ↦ 1) 0 t * Complex.exp ((s : ℂ) * t)
  have hconst : ∀ ν : ℝ, 0 < ν →
      ((chiSquaredLinCombPDFReal θ (fun _ ↦ 1) 0 s : ℝ) : ℂ) =
        ((kappa θ (fun _ ↦ 1) 0 : ℂ) / (2 * Real.pi * Complex.I)) *
          (TauCeti.Contour.Cycle.integral f (finiteCutCycleSum θ (fun _ ↦ 1) δ ν) -
            (∫ x in Iic x_split,
              (f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I))) +
            Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I)) := by
    intro ν hν
    have h1 := theorem_one_pdf_odd hp hθ hpos (fun _ ↦ Nat.one_pos) 0 hs hc hx_lo hx_hi
      hr0 hr' hδ0 hδ' hν
    simpa [f, typeOnePoleCycleSum_ones] using h1
  have hfin_lim := tendsto_finiteCutCycleSum_nu hθ hs δ hδ0 hδ
  have hunb_lim := tendsto_unbounded_jump_nu hθ hs δ hδ0 hδ
  have hbr_lim := tendsto_vertical_edge_zero θ s δ x_split hδ0
    fun i ↦ (dist_add_pole_ge_delta hδ0 hδ (Fin.last (2 * k)) 1 (by norm_num) i).trans_eq
      (by dsimp [x_split, c]; ring_nf)
  have hlim := ((hfin_lim.sub hunb_lim).add hbr_lim).const_mul
    ((kappa θ (fun _ ↦ 1) 0 : ℂ) / (2 * Real.pi * Complex.I))
  rw [add_zero] at hlim
  have heq := tendsto_nhds_unique
    ((tendsto_const_nhds (x := ((chiSquaredLinCombPDFReal θ (fun _ ↦ 1) 0 s : ℝ) : ℂ))
      (f := 𝓝[>] (0 : ℝ))).congr'
      (eventually_nhdsWithin_of_forall fun _ hν ↦ hconst _ hν))
    hlim
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [kappa_ones_zero, show (2 * k + 1) / 2 = k by omega] at heq
  have hsimp : ((∏ i : Fin (2 * k + 1), Real.sqrt (θ i) : ℝ) : ℂ) / (2 * Real.pi * Complex.I) *
      ((2 * Complex.I : ℂ) *
          ((∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * branchCutIntegral θ r s : ℝ) : ℂ) -
        -(2 * Complex.I * ((-1 : ℝ) ^ k : ℂ)) *
          ((unboundedBranchCutIntegral θ s : ℝ) : ℂ)) =
      ((((∏ i : Fin (2 * k + 1), Real.sqrt (θ i)) / Real.pi) *
        ((∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * branchCutIntegral θ r s) +
          (-1 : ℝ) ^ k * unboundedBranchCutIntegral θ s) : ℝ) : ℂ) := by
    push_cast; field_simp [hpi, Complex.I_ne_zero, Real.pi_ne_zero]; ring
  rw [hsimp] at heq
  exact Complex.ofReal_inj.mp heq

/-- **Theorem 2 (unified PDF)** (`Univariate_integral_reduced.tex:638-645`): alternating
branch-cut integral representation of `chiSquaredLinCombPDFReal θ (fun _ ↦ 1) 0 s` for any
dimension `p`. -/
theorem theorem_two_pdf {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ) (hpos : ∀ i, 0 < θ i)
    {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal θ (fun _ ↦ 1) 0 s =
      ((∏ i : Fin p, Real.sqrt (θ i)) / Real.pi) *
        ((∑ r ∈ Finset.range (p / 2), (-1 : ℝ) ^ r * branchCutIntegral θ r s) +
          if hk : Odd p then
            (-1 : ℝ) ^ (p / 2) *
              unboundedBranchCutIntegral (k := p / 2)
                (θ ∘ Fin.cast (by
                  have := Nat.div_add_mod p 2; rw [Nat.odd_iff.mp hk] at this; omega)) s
          else 0) := by
  rcases Nat.even_or_odd p with heven | hodd
  · obtain ⟨k, hk⟩ := heven
    subst hk
    have hnot : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
    simp only [hnot, ↓reduceDIte, add_zero]
    let e : Fin (2 * k) ≃ Fin (k + k) := finCongr (by omega)
    have hθ' : StrictMono (θ ∘ e) := fun i j hij ↦ hθ hij
    have hpos' : ∀ i, 0 < (θ ∘ e) i := fun i ↦ hpos (e i)
    rw [← chiSquaredLinCombPDFReal_comp_equiv e hpos (fun _ ↦ Nat.one_pos) 0 s,
      show ((0 : Fin (k + k) → ℝ) ∘ e) = 0 from rfl,
      show ((fun _ : Fin (k + k) ↦ 1) ∘ e) = fun _ ↦ 1 from rfl,
      theorem_two_pdf_even hθ' hpos' hs, show (k + k) / 2 = k by omega]
    congr 1
    · congr 1
      exact Fintype.prod_equiv e _ (fun i ↦ Real.sqrt (θ i)) (fun _ ↦ rfl)
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : 2 * r + 1 < 2 * k := by have := Finset.mem_range.mp hr; omega
      have hrk' : 2 * r + 1 < k + k := by omega
      congr 1
      rw [branchCutIntegral_of_lt _ hrk s, branchCutIntegral_of_lt _ hrk' s]
      have hprod : ∀ t : ℝ,
          (∏ i : Fin (2 * k), ((θ ∘ e) i - t)) = ∏ i : Fin (k + k), (θ i - t) :=
        fun t ↦ Fintype.prod_equiv e _ (fun i ↦ θ i - t) (fun _ ↦ rfl)
      simp_rw [hprod]; rfl
  · obtain ⟨k, hk⟩ := hodd
    subst hk
    have hodd' : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hcast : ∀ {k₁ : ℕ} (h : 2 * k₁ + 1 = 2 * k + 1),
        unboundedBranchCutIntegral (θ ∘ Fin.cast h) s = unboundedBranchCutIntegral θ s :=
      fun {k₁} _ ↦ by cases (by omega : k₁ = k); congr 1
    simp only [hodd', ↓reduceDIte]
    rw [hcast, show (2 * k + 1) / 2 = k by omega, theorem_two_pdf_odd hθ hpos hs]

end TheoremTwoPDF

/-! ### 5. Theorem 2 (`Theo:Bingh`): Central Single-Degree-of-Freedom CDF -/

section TheoremTwoCDF

/-- Splitting a single degree-`2` central term at `θ₀` into two degree-`1` central terms at `θ₀`
preserves `chiSquaredLinCombPDFReal`. -/
theorem chiSquaredLinCombPDFReal_cons_two_eq_cons_one_one {p : ℕ} {θ : Fin p → ℝ}
    (hθ : ∀ i, 0 < θ i) {n : Fin p → ℕ} (hn : ∀ i, 0 < n i) (γ : Fin p → ℝ)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (s : ℝ) :
    chiSquaredLinCombPDFReal (Fin.cons (α := fun _ ↦ ℝ) θ₀ θ) (Fin.cons 2 n)
        (Fin.cons (α := fun _ ↦ ℝ) 0 γ) s =
      chiSquaredLinCombPDFReal (Fin.cons (α := fun _ ↦ ℝ) θ₀ (Fin.cons θ₀ θ))
        (Fin.cons 1 (Fin.cons 1 n))
        (Fin.cons (α := fun _ ↦ ℝ) 0 (Fin.cons (α := fun _ ↦ ℝ) 0 γ)) s := by
  by_cases hs : s ≤ 0
  · rw [chiSquaredLinCombPDFReal_of_nonpos _ _ _ hs, chiSquaredLinCombPDFReal_of_nonpos _ _ _ hs]
  · have hs0 : 0 < s := lt_of_not_ge hs
    let θ₁ : Fin (p + 1) → ℝ := Fin.cons θ₀ θ
    let n₁ : Fin (p + 1) → ℕ := Fin.cons 2 n
    let γ₁ : Fin (p + 1) → ℝ := Fin.cons 0 γ
    let θ₂ : Fin (p + 2) → ℝ := Fin.cons θ₀ (Fin.cons θ₀ θ)
    let n₂ : Fin (p + 2) → ℕ := Fin.cons 1 (Fin.cons 1 n)
    let γ₂ : Fin (p + 2) → ℝ := Fin.cons 0 (Fin.cons 0 γ)
    have hθ₁ : ∀ i : Fin (p + 1), 0 < θ₁ i := fun i ↦ by dsimp [θ₁]; exact Fin.cases hθ₀ hθ i
    have hn₁ : ∀ i : Fin (p + 1), 0 < n₁ i := fun i ↦ by
      dsimp [n₁]; exact Fin.cases (by norm_num) hn i
    have hθ₂ : ∀ i : Fin (p + 2), 0 < θ₂ i := fun i ↦ by
      dsimp [θ₂]; exact Fin.cases hθ₀ (Fin.cases hθ₀ hθ) i
    have hn₂ : ∀ i : Fin (p + 2), 0 < n₂ i := fun i ↦ by
      dsimp [n₂]; exact Fin.cases one_pos (Fin.cases one_pos hn) i
    have hint1 : IntegrableOn (chiSquaredLinCombPDFReal θ₁ n₁ γ₁) (Ioi 0) := by
      simpa using (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ₁ hn₁ γ₁ (t := 0)
        fun i ↦ neg_lt_zero.mpr (hθ₁ i)).integrableOn
    have hint2 : IntegrableOn (chiSquaredLinCombPDFReal θ₂ n₂ γ₂) (Ioi 0) := by
      simpa using (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ₂ hn₂ γ₂ (t := 0)
        fun i ↦ neg_lt_zero.mpr (hθ₂ i)).integrableOn
    have heq := eqOn_Ioi_zero_of_forall_integral_exp_neg_natCast_mul_eq_zero
      ((continuousOn_chiSquaredLinCombPDFReal_Ioi _ _ _).sub
        (continuousOn_chiSquaredLinCombPDFReal_Ioi _ _ _))
      (hint1.sub hint2) (fun m ↦ by
        have hm1 : ∀ i : Fin (p + 1), -(θ₁ i) < (m : ℝ) :=
          fun i ↦ lt_of_lt_of_le (neg_lt_zero.mpr (hθ₁ i)) (Nat.cast_nonneg m)
        have hm2 : ∀ i : Fin (p + 2), -(θ₂ i) < (m : ℝ) :=
          fun i ↦ lt_of_lt_of_le (neg_lt_zero.mpr (hθ₂ i)) (Nat.cast_nonneg m)
        have hi1 := (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ₁ hn₁ γ₁
          hm1).integrableOn (s := Ioi (0 : ℝ))
        have hi2 := (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ₂ hn₂ γ₂
          hm2).integrableOn (s := Ioi (0 : ℝ))
        have hrew : (fun x : ℝ ↦ Real.exp (-(m : ℝ) * x) *
            (chiSquaredLinCombPDFReal θ₁ n₁ γ₁ - chiSquaredLinCombPDFReal θ₂ n₂ γ₂) x) =
            fun x ↦ Real.exp (-(m : ℝ) * x) * chiSquaredLinCombPDFReal θ₁ n₁ γ₁ x -
              Real.exp (-(m : ℝ) * x) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ x :=
          funext fun x ↦ by dsimp only [Pi.sub_apply]; ring
        rw [hrew, integral_sub hi1 hi2,
          integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal hθ₁ hn₁ γ₁ hm1,
          integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal hθ₂ hn₂ γ₂ hm2,
          Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [θ₁, n₁, γ₁, θ₂, n₂, γ₂, Fin.cons_zero, Fin.cons_succ, Nat.cast_ofNat,
          Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          zero_mul, Real.exp_zero, mul_one]
        have hq : 0 < θ₀ / (θ₀ + (m : ℝ)) := by positivity
        rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
          ← mul_assoc ((θ₀ / (θ₀ + (m : ℝ))) ^ (1 / 2 : ℝ)), ← Real.rpow_add hq,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, sub_self]) s hs0
    exact sub_eq_zero.mp heq

private lemma prod_sqrt_div_eq {p : ℕ} {θ : Fin p → ℝ} (hpos : ∀ i, 0 < θ i) (θ₀ : ℝ) :
    (∏ i : Fin p, (θ i / (θ i + θ₀)) ^ (((1 : ℕ) : ℝ) / 2)) =
      (∏ i : Fin p, Real.sqrt (θ i)) / ∏ i : Fin p, Real.sqrt (θ i + θ₀) := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_div (hpos i).le]

/-- **Theorem 2 CDF (degree-2 augmented form)**: exact central single-degree-of-freedom CDF
expressed via `Fin.cons 2 (fun _ ↦ 1)` on `Fin (p + 1)`. -/
theorem theorem_two_cdf_cons_two {p : ℕ} {θ : Fin p → ℝ} (hpos : ∀ i, 0 < θ i)
    {θ₀ x : ℝ} (hθ₀ : 0 < θ₀) (hx : 0 < x) :
    let θAug : Fin (p + 1) → ℝ := Fin.cons θ₀ (fun i ↦ θ i + θ₀)
    (chiSquaredLinCombMeasure θ (fun _ ↦ (1 : ℝ)) 0 (Iic x)).toReal =
      chiSquaredLinCombPDFReal θAug (Fin.cons 2 (fun _ ↦ 1)) 0 x *
        (Real.exp (x * θ₀) * ∏ i : Fin p, Real.sqrt (θ i)) /
        (θ₀ * ∏ i : Fin p, Real.sqrt (θ i + θ₀)) ∧
      (chiSquaredLinCombMeasure θ (fun _ ↦ (1 : ℝ)) 0 (Iic x)).toReal =
        chiSquaredLinCombPDFReal (fun j ↦ x * θAug j) (Fin.cons 2 (fun _ ↦ 1)) 0 1 *
          (Real.exp (x * θ₀) * ∏ i : Fin p, Real.sqrt (θ i)) /
          (x * θ₀ * ∏ i : Fin p, Real.sqrt (θ i + θ₀)) := by
  intro θAug
  have h1 := theorem_one_cdf hpos (fun _ ↦ Nat.one_pos) 0 hθ₀ hx
  have hn : (fun _ : Fin p ↦ ((1 : ℕ) : ℝ)) = fun _ ↦ (1 : ℝ) := by ext; simp
  have hk : (fun i : Fin p ↦ (⟨(0 : Fin p → ℝ) i ^ 2 / (2 * θ i),
      div_nonneg (sq_nonneg _) (mul_pos two_pos (hpos i)).le⟩ : ℝ≥0)) = (0 : Fin p → ℝ≥0) := by
    ext i; simp
  have hγ : Fin.cons (α := fun _ ↦ ℝ) 0 (0 : Fin p → ℝ) = 0 := by
    ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  rw [hn, hk, hγ] at h1
  simp only [Nat.cast_one, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, zero_div, Finset.sum_const_zero, neg_zero, Real.exp_zero, mul_one] at h1
  have hγx : (fun _ : Fin (p + 1) ↦ Real.sqrt x * 0) = 0 := by ext; simp
  rw [hγx] at h1
  have hsqrt := prod_sqrt_div_eq hpos θ₀
  simp only [Nat.cast_one] at hsqrt
  refine ⟨?_, ?_⟩
  · rw [h1.1, hsqrt]; ring
  · rw [h1.2, hsqrt]; dsimp only [θAug]; ring

/-- **Theorem 2 CDF (`Theo:Bingh`, `Univariate_integral_reduced.tex:650`)**: exact CDF identity
`P(X ≤ x)` for `X = ∑ i, (2 * θ i)⁻¹ * χ²_1(0)` in terms of the all-unit-degree augmented
density `f_{\tilde\theta, 0, 1}` with repeated `θ₀` (`θTilde = (θ₀, θ₀, θ + θ₀)`). -/
theorem theorem_two_cdf {p : ℕ} {θ : Fin p → ℝ} (hpos : ∀ i, 0 < θ i)
    {θ₀ x : ℝ} (hθ₀ : 0 < θ₀) (hx : 0 < x) :
    let θTilde : Fin (p + 2) → ℝ :=
      Fin.cons (α := fun _ ↦ ℝ) θ₀ (Fin.cons θ₀ (fun i ↦ θ i + θ₀))
    (chiSquaredLinCombMeasure θ (fun _ ↦ (1 : ℝ)) 0 (Iic x)).toReal =
      chiSquaredLinCombPDFReal θTilde (fun _ ↦ 1) 0 x *
        (Real.exp (x * θ₀) * ∏ i : Fin p, Real.sqrt (θ i)) /
        (θ₀ * ∏ i : Fin p, Real.sqrt (θ i + θ₀)) ∧
      (chiSquaredLinCombMeasure θ (fun _ ↦ (1 : ℝ)) 0 (Iic x)).toReal =
        chiSquaredLinCombPDFReal (fun j ↦ x * θTilde j) (fun _ ↦ 1) 0 1 *
          (Real.exp (x * θ₀) * ∏ i : Fin p, Real.sqrt (θ i)) /
          (x * θ₀ * ∏ i : Fin p, Real.sqrt (θ i + θ₀)) := by
  intro θTilde
  have h2 := theorem_two_cdf_cons_two hpos hθ₀ hx
  dsimp only at h2
  have hθs : ∀ i : Fin p, 0 < θ i + θ₀ := fun i ↦ add_pos (hpos i) hθ₀
  have hcons_n : Fin.cons 1 (Fin.cons 1 (fun _ : Fin p ↦ 1)) = fun _ : Fin (p + 2) ↦ 1 := by
    ext j; exact Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) j
  have hcons_g : Fin.cons (α := fun _ ↦ ℝ) 0
      (Fin.cons (α := fun _ ↦ ℝ) 0 (0 : Fin p → ℝ)) = 0 := by
    ext j; exact Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) j
  have hcons_g1 : Fin.cons (α := fun _ ↦ ℝ) 0 (0 : Fin p → ℝ) = 0 := by
    ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  have hsplit1 := chiSquaredLinCombPDFReal_cons_two_eq_cons_one_one hθs (fun _ ↦ Nat.one_pos)
    0 hθ₀ x
  rw [hcons_n, hcons_g, hcons_g1] at hsplit1
  have hθxs : ∀ i : Fin p, 0 < x * (θ i + θ₀) := fun i ↦ mul_pos hx (hθs i)
  have hsplit2 := chiSquaredLinCombPDFReal_cons_two_eq_cons_one_one hθxs (fun _ ↦ Nat.one_pos)
    0 (mul_pos hx hθ₀) 1
  rw [hcons_n, hcons_g, hcons_g1] at hsplit2
  have hmul1 : (fun j : Fin (p + 1) ↦ x * Fin.cons (α := fun _ ↦ ℝ) θ₀ (fun i ↦ θ i + θ₀) j) =
      Fin.cons (x * θ₀) (fun i ↦ x * (θ i + θ₀)) := by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  have hmul2 : (fun j : Fin (p + 2) ↦ x * θTilde j) =
      Fin.cons (x * θ₀) (Fin.cons (x * θ₀) (fun i ↦ x * (θ i + θ₀))) := by
    ext j; exact Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) j
  refine ⟨?_, ?_⟩
  · rw [h2.1, hsplit1]
  · rw [h2.2, hmul1, hsplit2, ← hmul2]

end TheoremTwoCDF

end Papers.arxiv_2305_07434
