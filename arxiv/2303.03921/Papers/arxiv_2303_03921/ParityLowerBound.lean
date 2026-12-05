module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Nadezhda Voronova, "Approximate
   degree lower bounds for oracle identification problems", arXiv:2303.03921,
   https://arxiv.org/abs/2303.03921. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03921.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Lower Bound for Parity Under Randomness (`PUR[R]`)

This module formalizes Section 3.4 of Mark Bun and Nadezhda Voronova, "Approximate degree lower
bounds for oracle identification problems" (arXiv:2303.03921), under standard Lean axioms:

- **Claim `clm:gen-comb`** (`goodBase_xor_ne_allOnes_prob`): for every `n ≥ 2` and every good
  base `B` of size `m = n + B.m'`, with probability at least `2 / 3` over `r ← B.uniform`, no
  subset `T ⊆ Fin B.size` of size at most `d = ⌊n / (4 * log₂ m) - 1⌋₊` satisfies
  `∑ j ∈ T, B.vec r j = fun _ => true`.
- **Claim `clm:gen-lb-helper`** (`goodBase_uncorrelated_prob`): with probability at least `2 / 3`,
  every polynomial `p' ∈ lowDegree ℝ (Fin B.size) d` has zero correlation with `PUR[B]_r`
  (read as signs) over `D[B]_r`.
- **Theorem `thm:gen-lb`** (`goodBase_pur_inapprox_prob`): with probability at least `2 / 3`,
  for every `ε < 1 / 2` and every polynomial `p ∈ lowDegree ℝ (Fin B.size) d` (even unbounded
  outside `D[B]_r`), there exists `y ∈ D[B]_r` with `|p y - bitVal ℝ (B.pur r y)| > ε`.
-/

public section

namespace Papers.arxiv_2303_03921

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Coordinate-Factorized Representation of `GoodBase.Sample` -/

/-- The coordinate-`k` fiber of `GoodBase.Sample B`: assigns to each template index `ℓ` a bit
forced to `false` whenever `B.templates ℓ k = false`. -/
private abbrev CoordFiber {n : ℕ} (B : GoodBase n) (k : Fin n) : Type :=
  ∀ ℓ : Fin B.m', {b : Bool // B.templates ℓ k = false → b = false}

/-- `B.Sample` factors as the Cartesian product over bit positions `k : Fin n` of
`CoordFiber B k`. -/
private def sampleEquivCoord {n : ℕ} (B : GoodBase n) :
    B.Sample ≃ ∀ k : Fin n, CoordFiber B k where
  toFun r k ℓ := ⟨(r ℓ).1 k, fun h => (r ℓ).2 k h⟩
  invFun c ℓ := ⟨fun k => (c k ℓ).1, fun k h => (c k ℓ).2 h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinate-`k` XOR bit of `∑ j ∈ T, B.vec r j`, written directly on `c : CoordFiber B k`. -/
private def coordXor {n : ℕ} (B : GoodBase n) (T : Finset (Fin B.size)) (k : Fin n)
    (c : CoordFiber B k) : Bool :=
  ∑ j ∈ T, if h : j.1 < n then decide (k = ⟨j.1, h⟩)
    else (c ⟨j.1 - n, by have hj := j.2; have := B.size_eq; omega⟩).1

private lemma sum_vec_apply_eq_coordXor {n : ℕ} (B : GoodBase n) (T : Finset (Fin B.size))
    (r : B.Sample) (k : Fin n) :
    (∑ j ∈ T, B.vec r j) k = coordXor B T k (sampleEquivCoord B r k) := by
  rw [Finset.sum_apply, coordXor]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [GoodBase.vec_eq_dite, sampleEquivCoord, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Type I index: some template index `ℓ` with `n + ℓ ∈ T` has `B.templates ℓ k = true`.
In this case exactly half of `CoordFiber B k` yields `coordXor = true`. -/
private lemma two_mul_card_coordXor_typeI {n : ℕ} (B : GoodBase n) (T : Finset (Fin B.size))
    (k : Fin n) {ℓ₀ : Fin B.m'}
    (hℓ₀_mem : (⟨n + ℓ₀.1, by rw [B.size_eq]; omega⟩ : Fin B.size) ∈ T)
    (hℓ₀_tpl : B.templates ℓ₀ k = true) :
    2 * #(univ.filter fun c : CoordFiber B k => coordXor B T k c = true) =
      Fintype.card (CoordFiber B k) := by
  classical
  let flip (c : CoordFiber B k) : CoordFiber B k := fun ℓ =>
    if h : ℓ = ℓ₀ then
      ⟨!(c ℓ).1, fun hf => by rw [h, hℓ₀_tpl] at hf; exact absurd hf Bool.false_ne_true.symm⟩
    else c ℓ
  have hflip_invol (c : CoordFiber B k) : flip (flip c) = c := by
    funext ℓ
    by_cases h : ℓ = ℓ₀
    · subst h; ext; simp [flip]
    · simp [flip, h]
  have hflip_xor (c : CoordFiber B k) : coordXor B T k (flip c) = !coordXor B T k c := by
    let j₀ : Fin B.size := ⟨n + ℓ₀.1, by rw [B.size_eq]; omega⟩
    rw [coordXor, coordXor, ← Finset.add_sum_erase T _ hℓ₀_mem, ← Finset.add_sum_erase T _ hℓ₀_mem]
    have hrest :
        (∑ j ∈ T.erase j₀, if h : j.1 < n then decide (k = ⟨j.1, h⟩) else
            (flip c ⟨j.1 - n, by have hj := j.2; have := B.size_eq; omega⟩).1) =
        (∑ j ∈ T.erase j₀, if h : j.1 < n then decide (k = ⟨j.1, h⟩) else
            (c ⟨j.1 - n, by have hj := j.2; have := B.size_eq; omega⟩).1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      split_ifs with hlt
      · rfl
      · have hne : (⟨j.1 - n, by have hj := j.2; have := B.size_eq; omega⟩ :
            Fin B.m') ≠ ℓ₀ := by
          intro heq
          have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          apply hjne
          ext
          have := congrArg Fin.val heq
          dsimp [j₀] at this ⊢
          omega
        simp [flip, hne]
    rw [hrest]
    have hnotlt : ¬(n + ℓ₀.1 < n) := by omega
    have hj0_eq : (⟨n + ℓ₀.1 - n, by omega⟩ : Fin B.m') = ℓ₀ := by ext; dsimp only; omega
    dsimp only [j₀]
    simp only [hnotlt, ↓reduceDIte, hj0_eq, flip]
    cases (c ℓ₀).1 <;> cases (∑ j ∈ T.erase j₀, if h : j.1 < n then decide (k = ⟨j.1, h⟩) else
      (c ⟨j.1 - n, by have hj := j.2; have := B.size_eq; omega⟩).1) <;> rfl
  have hcard_eq :
      #(univ.filter fun c : CoordFiber B k => coordXor B T k c = true) =
      #(univ.filter fun c : CoordFiber B k => coordXor B T k c = false) := by
    refine Finset.card_bij (fun c _ => flip c) ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      rw [hflip_xor, hc]; rfl
    · intro c₁ _ c₂ _ h
      have := congrArg flip h
      rwa [hflip_invol, hflip_invol] at this
    · intro c hc
      refine ⟨flip c, ?_, hflip_invol c⟩
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      rw [hflip_xor, hc]; rfl
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (CoordFiber B k)))
    (fun c => coordXor B T k c = true)
  simp only [Bool.not_eq_true, card_univ] at htot
  omega

/-- Type III index: no template index `ℓ` with `n + ℓ ∈ T` has `B.templates ℓ k = true`, and
the `k`-th basis vector is not in `T`. Then `coordXor = false` identically. -/
private lemma coordXor_typeIII {n : ℕ} (B : GoodBase n) (T : Finset (Fin B.size)) (k : Fin n)
    (hnoI : ∀ ℓ : Fin B.m',
      (⟨n + ℓ.1, by rw [B.size_eq]; omega⟩ : Fin B.size) ∈ T →
        B.templates ℓ k = false)
    (hnoB : (⟨k.1, by rw [B.size_eq]; omega⟩ : Fin B.size) ∉ T) (c : CoordFiber B k) :
    coordXor B T k c = false := by
  rw [coordXor]
  have hzero : ∀ j ∈ T,
      (if h : j.1 < n then decide (k = ⟨j.1, h⟩) else
        (c ⟨j.1 - n, by have hj := j.2; have := B.size_eq; omega⟩).1) = false := by
    intro j hj
    split_ifs with hlt
    · simp only [decide_eq_false_iff_not]
      intro hkeq
      apply hnoB
      have : (⟨k.1, by rw [B.size_eq]; omega⟩ : Fin B.size) = j := by
        exact Fin.ext (congrArg (fun x : Fin n => x.1) hkeq)
      rwa [this]
    · let ℓ : Fin B.m' := ⟨j.1 - n, by have hj := j.2; have := B.size_eq; omega⟩
      have hj_eq : (⟨n + ℓ.1, by rw [B.size_eq]; omega⟩ : Fin B.size) = j := by
        ext; dsimp [ℓ]; omega
      exact (c ℓ).2 (hnoI ℓ (hj_eq.symm ▸ hj))
  rw [Finset.sum_eq_zero fun j hj => hzero j hj]
  rfl

/-- Per-subset probability bound: for any `T ⊆ Fin B.size`,
`Pr_{r ← B}[∑ j ∈ T, B.vec r j = 1^n] ≤ (1 / 2) ^ (n - #T)`. -/
private lemma prob_sum_vec_eq_allOnes_le {n : ℕ} (B : GoodBase n) (T : Finset (Fin B.size)) :
    (B.uniform.toOuterMeasure {r | ∑ j ∈ T, B.vec r j = fun _ => true}).toReal ≤
      (1 / 2 : ℝ) ^ (n - #T) := by
  classical
  have hcard_pos : 0 < Fintype.card B.Sample := Fintype.card_pos
  have hprob :
      (B.uniform.toOuterMeasure {r | ∑ j ∈ T, B.vec r j = fun _ => true}).toReal =
        (#(univ.filter fun r : B.Sample => ∑ j ∈ T, B.vec r j = fun _ => true) : ℝ) /
          Fintype.card B.Sample := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [GoodBase.uniform_apply, Set.mem_ofPred_eq, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero,
      add_zero, div_eq_mul_inv]
  rw [hprob]
  -- Transfer the counting along `sampleEquivCoord B`
  have hcard_sample : Fintype.card B.Sample = ∏ k : Fin n, Fintype.card (CoordFiber B k) := by
    rw [Fintype.card_congr (sampleEquivCoord B), Fintype.card_pi]
  have hcard_event :
      #(univ.filter fun r : B.Sample => ∑ j ∈ T, B.vec r j = fun _ => true) =
        ∏ k : Fin n, #(univ.filter fun c : CoordFiber B k => coordXor B T k c = true) := by
    have heq1 :
        #(univ.filter fun r : B.Sample => ∑ j ∈ T, B.vec r j = fun _ => true) =
        #(univ.filter fun c : ∀ k : Fin n, CoordFiber B k => ∀ k : Fin n, coordXor B T k (c k) =
          true) := by
      refine Finset.card_bij (fun r _ => sampleEquivCoord B r) ?_ ?_ ?_
      · intro r hr
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        intro k
        rw [← sum_vec_apply_eq_coordXor, hr]
      · intro r₁ _ r₂ _ h; exact (sampleEquivCoord B).injective h
      · intro c hc
        refine ⟨(sampleEquivCoord B).symm c, ?_, (sampleEquivCoord B).apply_symm_apply c⟩
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        funext k
        rw [sum_vec_apply_eq_coordXor, (sampleEquivCoord B).apply_symm_apply]
        exact hc k
    rw [heq1]
    have hpi :
        (univ.filter fun c : ∀ k : Fin n, CoordFiber B k => ∀ k : Fin n, coordXor B T k (c k) =
          true) =
        Fintype.piFinset fun k : Fin n => univ.filter fun ck : CoordFiber B k => coordXor B T k ck =
          true := by
      ext c
      simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
  rw [hcard_event, hcard_sample, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  -- Split indices into Type I, Type II, Type III
  let isTypeI (k : Fin n) : Prop :=
    ∃ ℓ : Fin B.m',
      (⟨n + ℓ.1, by rw [B.size_eq]; omega⟩ : Fin B.size) ∈ T ∧
        B.templates ℓ k = true
  by_cases hIII : ∃ k : Fin n,
      ¬isTypeI k ∧ (⟨k.1, by rw [B.size_eq]; omega⟩ : Fin B.size) ∉ T
  · obtain ⟨k₀, hk₀I, hk₀B⟩ := hIII
    have hnoI : ∀ ℓ : Fin B.m',
        (⟨n + ℓ.1, by rw [B.size_eq]; omega⟩ : Fin B.size) ∈ T →
          B.templates ℓ k₀ = false := by
      intro ℓ hℓ
      by_contra hne
      have ht : B.templates ℓ k₀ = true := Bool.eq_true_of_not_eq_false hne
      exact hk₀I ⟨ℓ, hℓ, ht⟩
    have h0 : #(univ.filter fun c : CoordFiber B k₀ => coordXor B T k₀ c = true) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _
      rw [coordXor_typeIII B T k₀ hnoI hk₀B c]
      exact Bool.false_ne_true
    have hprod0 :
        ∏ k : Fin n, ((#(univ.filter fun c : CoordFiber B k => coordXor B T k c = true) : ℝ) /
          Fintype.card (CoordFiber B k)) = 0 :=
      Finset.prod_eq_zero (mem_univ k₀) (by simp [h0])
    rw [hprod0]
    positivity
  · push Not at hIII
    -- Every index is either Type I (factor = 1/2) or Type II (factor ≤ 1, with basis index in T).
    let S₁ : Finset (Fin n) := univ.filter fun k => isTypeI k
    let S₂ : Finset (Fin n) := univ.filter fun k => ¬isTypeI k
    have hS₂_card : #S₂ ≤ #T := by
      have hinj : ∀ k ∈ S₂,
          (⟨k.1, by rw [B.size_eq]; omega⟩ : Fin B.size) ∈ T := fun k hk =>
        hIII k (mem_filter.mp hk).2
      have hcard : #(S₂.image fun k : Fin n =>
          (⟨k.1, by rw [B.size_eq]; omega⟩ : Fin B.size)) = #S₂ := by
        rw [Finset.card_image_of_injective]
        intro a b hab; exact Fin.ext (congrArg (fun x : Fin B.size => x.1) hab)
      rw [← hcard]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr hinj)
    have hS₁_card : n - #T ≤ #S₁ := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) isTypeI
      simp only [card_univ, Fintype.card_fin] at hsum
      change #S₁ + #S₂ = n at hsum
      omega
    have hfactor (k : Fin n) :
        (#(univ.filter fun c : CoordFiber B k => coordXor B T k c = true) : ℝ) /
          Fintype.card (CoordFiber B k) ≤ if isTypeI k then 1 / 2 else 1 := by
      have hden_pos : (0 : ℝ) < Fintype.card (CoordFiber B k) := by
        have : Nonempty (CoordFiber B k) := ⟨fun ℓ => ⟨false, fun _ => rfl⟩⟩
        exact Nat.cast_pos.mpr Fintype.card_pos
      split_ifs with hI
      · obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_tpl⟩ := hI
        have h2 := two_mul_card_coordXor_typeI B T k hℓ₀_mem hℓ₀_tpl
        have h2R : 2 * (#(univ.filter fun c : CoordFiber B k => coordXor B T k c = true) : ℝ) =
            Fintype.card (CoordFiber B k) := by exact_mod_cast h2
        rw [div_le_iff₀ hden_pos]
        linarith
      · rw [div_le_one hden_pos]
        exact_mod_cast Finset.card_filter_le _ _
    calc ∏ k : Fin n, ((#(univ.filter fun c : CoordFiber B k => coordXor B T k c = true) : ℝ) /
            Fintype.card (CoordFiber B k))
        ≤ ∏ k : Fin n, (if isTypeI k then (1 / 2 : ℝ) else 1) := by
          gcongr with k _; exact hfactor k
      _ = (1 / 2 : ℝ) ^ #S₁ := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      _ ≤ (1 / 2 : ℝ) ^ (n - #T) :=
          Bound.pow_le_pow_right_of_le_one_or_one_le
            (Or.inr ⟨by norm_num, by norm_num, hS₁_card⟩)

/-! ### Claim `clm:gen-comb`, Claim `clm:gen-lb-helper`, and Theorem `thm:gen-lb` -/

/-- **Claim `clm:gen-comb` (Section 3.4.1)**: for every `n ≥ 2` and every good base `B` of size
`m = B.size`, setting `d = ⌊n / (4 * log₂ m) - 1⌋₊`, with probability at least `2 / 3` over
`r ← B.uniform`, no subset `T ⊆ Fin B.size` of size at most `d` sums modulo `2` to the all-ones
string `1^n`. -/
theorem goodBase_xor_ne_allOnes_prob {n : ℕ} (hn : 2 ≤ n) (B : GoodBase n) :
    let d : ℕ := Nat.floor ((n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) - 1)
    (2 / 3 : ℝ) ≤ (B.uniform.toOuterMeasure
      {r | ∀ T : Finset (Fin B.size), #T ≤ d → ∑ j ∈ T, B.vec r j ≠ fun _ => true}).toReal := by
  classical
  intro d
  -- Complement bound: suffices to show the bad event has probability ≤ 1 / 3.
  have hcompl :
      (B.uniform.toOuterMeasure
        {r | ∀ T : Finset (Fin B.size), #T ≤ d → ∑ j ∈ T, B.vec r j ≠ fun _ => true}).toReal +
      (B.uniform.toOuterMeasure
        {r | ∃ T : Finset (Fin B.size), #T ≤ d ∧
          ∑ j ∈ T, B.vec r j = fun _ => true}).toReal = 1 := by
    have hcomp_eq :
        ({r : B.Sample | ∀ T : Finset (Fin B.size), #T ≤ d → ∑ j ∈ T, B.vec r j ≠ fun _ => true})ᶜ =
        {r : B.Sample | ∃ T : Finset (Fin B.size), #T ≤ d ∧
          ∑ j ∈ T, B.vec r j = fun _ => true} := by
      ext r; simp
    rw [← hcomp_eq]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl B.uniform _
  suffices hbad :
      (B.uniform.toOuterMeasure
        {r | ∃ T : Finset (Fin B.size), #T ≤ d ∧ ∑ j ∈ T, B.vec r j = fun _ => true}).toReal ≤
        1 / 3 by
    linarith
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · -- When `d = 0`, the only subset with `#T ≤ 0` is `∅`, whose XOR is `0^n ≠ 1^n` since `n ≥ 2`.
    have hempty :
        {r : B.Sample | ∃ T : Finset (Fin B.size), #T ≤ d ∧
          ∑ j ∈ T, B.vec r j = fun _ => true} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro T hT hsum
      have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hTe
      simp only [Finset.sum_empty] at hsum
      have := congrFun hsum ⟨0, by omega⟩
      exact Bool.false_ne_true this
    rw [hempty]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    norm_num
  · -- When `d ≥ 1`, we have `1 ≤ n / (4 * log₂ m) - 1`, so `n ≥ 8 * log₂ m ≥ 8` and `d ≤ n / 4`.
    have hm2 : 2 ≤ B.size := by rw [B.size_eq]; omega
    have hlogm_ge1 : (1 : ℝ) ≤ Real.logb 2 (B.size : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num; exact_mod_cast hm2
    have hlogm_pos : 0 < Real.logb 2 (B.size : ℝ) := by linarith
    have hd_real : (d : ℝ) ≤ (n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) - 1 := by
      refine Nat.floor_le ?_
      by_contra hneg
      have h0 : d = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
      omega
    have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
    have hn_ge8 : (8 : ℝ) ≤ n := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) := by linarith
      have h2 := (le_div_iff₀ (by positivity)).mp h1
      nlinarith
    have hd_le_n4 : (d : ℝ) ≤ (n : ℝ) / 4 := by
      have h1 : (n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) ≤ (n : ℝ) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hnd_ge : 3 * (n : ℝ) / 4 ≤ ((n - d : ℕ) : ℝ) := by
      have hdle : d ≤ n := by
        have : (d : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub hdle]
      linarith
    let F : Finset (Finset (Fin B.size)) := univ.filter fun T => #T ≤ d
    have hsub :
        {r : B.Sample | ∃ T : Finset (Fin B.size), #T ≤ d ∧ ∑ j ∈ T, B.vec r j = fun _ => true} ⊆
        ⋃ T ∈ F, {r : B.Sample | ∑ j ∈ T, B.vec r j = fun _ => true} := by
      intro r ⟨T, hT, hsum⟩
      exact Set.mem_biUnion (mem_filter.mpr ⟨mem_univ T, hT⟩) hsum
    have hFcard : (#F : ℝ) ≤ (B.size : ℝ) ^ (d + 1) := by
      have h1 : #F = ∑ k ∈ range (d + 1), Nat.choose B.size k := by
        rw [Finset.card_eq_sum_card_fiberwise (t := range (d + 1)) fun T hT =>
          mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 (mem_coe.1 hT)).2))]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hflt : F.filter (fun T => #T = k) = (univ : Finset (Fin B.size)).powersetCard k := by
          ext T
          simp only [F, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          exact ⟨And.right, fun h => ⟨h ▸ Nat.lt_succ_iff.mp (mem_range.mp hk), h⟩⟩
        rw [hflt, Finset.card_powersetCard, card_univ, Fintype.card_fin]
      have h2 : ∑ k ∈ range (d + 1), (Nat.choose B.size k : ℝ) ≤
          ∑ k ∈ range (d + 1), (B.size : ℝ) ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        exact (Nat.choose_le_pow_div k B.size).trans (div_le_self (by positivity) hfac)
      have h3 : ∑ k ∈ range (d + 1), (B.size : ℝ) ^ k ≤ (B.size : ℝ) ^ (d + 1) := by
        have hmR : (2 : ℝ) ≤ B.size := by exact_mod_cast hm2
        rw [geom_sum_eq (by linarith)]
        have hnum : (B.size : ℝ) ^ (d + 1) - 1 ≤ ((B.size : ℝ) - 1) * (B.size : ℝ) ^ (d + 1) := by
          have hpow : (1 : ℝ) ≤ (B.size : ℝ) ^ (d + 1) := one_le_pow₀ (by linarith)
          nlinarith
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      rw [h1, Nat.cast_sum]
      exact h2.trans h3
    have hmd1 : (B.size : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := by
      have hmpos : (0 : ℝ) < B.size := by positivity
      have hm_eq : (B.size : ℝ) = (2 : ℝ) ^ Real.logb 2 (B.size : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hmpos).symm
      have hexp : ((d + 1 : ℕ) : ℝ) * Real.logb 2 (B.size : ℝ) ≤ (n : ℝ) / 4 := by
        have h1 : ((d + 1 : ℕ) : ℝ) ≤ (n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one]; linarith
        calc ((d + 1 : ℕ) : ℝ) * Real.logb 2 (B.size : ℝ)
            ≤ (n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) * Real.logb 2 (B.size : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hlogm_pos.le
          _ = (n : ℝ) / 4 := by field_simp [hlogm_pos.ne']
      calc (B.size : ℝ) ^ (d + 1)
          = (B.size : ℝ) ^ ((d + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ = ((2 : ℝ) ^ Real.logb 2 (B.size : ℝ)) ^ ((d + 1 : ℕ) : ℝ) := by rw [← hm_eq]
        _ = (2 : ℝ) ^ (Real.logb 2 (B.size : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hhalf : (1 / 2 : ℝ) ^ (n - d) ≤ (2 : ℝ) ^ (-(3 * (n : ℝ) / 4)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (B.uniform.toOuterMeasure
            {r | ∃ T : Finset (Fin B.size), #T ≤ d ∧ ∑ j ∈ T, B.vec r j = fun _ => true}).toReal
        ≤ (B.uniform.toOuterMeasure
            (⋃ T ∈ F, {r : B.Sample | ∑ j ∈ T, B.vec r j = fun _ => true})).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono hsub)
      _ ≤ ∑ T ∈ F, (B.uniform.toOuterMeasure
            {r : B.Sample | ∑ j ∈ T, B.vec r j = fun _ => true}).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le B.uniform F _
      _ ≤ ∑ _T ∈ F, (1 / 2 : ℝ) ^ (n - d) := by
          refine Finset.sum_le_sum fun T hT => (prob_sum_vec_eq_allOnes_le B T).trans ?_
          exact Bound.pow_le_pow_right_of_le_one_or_one_le
            (Or.inr ⟨by norm_num, by norm_num, Nat.sub_le_sub_left (mem_filter.mp hT).2 n⟩)
      _ = (#F : ℝ) * (1 / 2 : ℝ) ^ (n - d) := by simp
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ (-(3 * (n : ℝ) / 4)) :=
          le_trans (mul_le_mul_of_nonneg_right hFcard (by positivity))
            (mul_le_mul hmd1 hhalf (by positivity) (by positivity))
      _ = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 1 / 3 := by norm_num

/-- Deterministic core of Claim `clm:gen-lb-helper`: if `r : B.Sample` satisfies the combinatorial
condition of `clm:gen-comb` up to degree `d`, then every `p' ∈ lowDegree ℝ (Fin B.size) d` has
zero inner product with `signVal ∘ PUR[B]_r` over `D[B]_r`. -/
theorem sum_signVal_pur_mul_eq_zero_of_xor_ne {n d : ℕ} (B : GoodBase n) (r : B.Sample)
    (hcomb : ∀ T : Finset (Fin B.size), #T ≤ d → ∑ j ∈ T, B.vec r j ≠ fun _ => true)
    {p' : BitString B.size → ℝ} (hp' : p' ∈ lowDegree ℝ (Fin B.size) d) :
    ∑ y ∈ (univ : Finset (BitString n)).image (B.oracle r),
      signVal (B.pur r y) * p' y = 0 := by
  classical
  rw [Finset.sum_image (fun x _ y _ h => B.oracle_injective r h)]
  simp_rw [GoodBase.pur_oracle]
  rw [lowDegree_eq_signSpan] at hp'
  induction hp' using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, hT, rfl⟩ := hg
    let v : BitString n := (fun _ => true) + ∑ j ∈ T, B.vec r j
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hcomb T hT
      funext k
      have hk := congrFun hv0 k
      simp only [v, Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor] at hk
      cases hval : (∑ j ∈ T, B.vec r j) k
      · rw [hval] at hk; exact absurd hk Bool.false_ne_true.symm
      · rfl
    have hterm (x : BitString n) :
        signVal (parity n x) * chi ℝ T (B.oracle r x) = signVal (innerProdMod2 v x) := by
      rw [chi_eq_neg_one_pow_parityOn, ← signVal_eq_neg_one_pow, ← signVal_xor]
      congr 1
      rw [parityOn_eq_sum]
      simp only [GoodBase.oracle_apply, ← innerProdMod2_sum_left, ← innerProdMod2_allOnes,
        v, innerProdMod2_add_left]
    simp_rw [hterm]
    obtain ⟨k, hk⟩ : ∃ k : Fin n, v k = true := by
      by_contra hall
      push Not at hall
      apply hv_ne
      funext k
      exact Bool.eq_false_iff.mpr (hall k)
    let flip (x : BitString n) : BitString n := Function.update x k (!x k)
    have hflip_invol (x : BitString n) : flip (flip x) = x := by
      funext j
      by_cases hjk : j = k
      · subst hjk; simp [flip]
      · simp [flip, hjk]
    have hflip_ip (x : BitString n) : innerProdMod2 v (flip x) = !innerProdMod2 v x := by
      rw [innerProdMod2_eq_sum, innerProdMod2_eq_sum, ← Finset.add_sum_erase univ _ (mem_univ k),
        ← Finset.add_sum_erase univ _ (mem_univ k)]
      have hrest :
          (∑ j ∈ univ.erase k, (v j && flip x j)) = ∑ j ∈ univ.erase k, (v j && x j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [flip, (mem_erase.mp hj).1]
      rw [hrest]
      simp only [flip, Function.update_self, hk, Bool.true_and]
      cases x k <;> cases (∑ j ∈ univ.erase k, (v j && x j)) <;> rfl
    have hneg : ∑ x : BitString n, signVal (innerProdMod2 v x) =
        -(∑ x : BitString n, signVal (innerProdMod2 v x)) := by
      calc ∑ x : BitString n, signVal (innerProdMod2 v x)
          = ∑ x : BitString n, signVal (innerProdMod2 v (flip x)) := by
              refine (Fintype.sum_equiv ⟨flip, flip, hflip_invol, hflip_invol⟩ _ _
                (fun _ => rfl)).symm
        _ = ∑ x : BitString n, -signVal (innerProdMod2 v x) := by
              refine Finset.sum_congr rfl fun x _ => by rw [hflip_ip, signVal_not]
        _ = -(∑ x : BitString n, signVal (innerProdMod2 v x)) := Finset.sum_neg_distrib _
    linarith
  | zero => simp
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih₁, ih₂, add_zero]
  | smul c g _ ih =>
    have hsmul : ∑ x : BitString n, signVal (parity n x) * (c * g (B.oracle r x)) =
        c * ∑ x : BitString n, signVal (parity n x) * g (B.oracle r x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    simpa [Pi.smul_apply, smul_eq_mul, hsmul] using mul_eq_zero_of_right c ih

/-- **Claim `clm:gen-lb-helper` (Section 3.4.2)**: with probability at least `2 / 3` over
`r ← B.uniform`, every polynomial `p' ∈ lowDegree ℝ (Fin B.size) d` (with
`d = ⌊n / (4 * log₂ B.size) - 1⌋₊`) satisfies `∑ y ∈ D[B]_r, signVal (B.pur r y) * p' y = 0`. -/
theorem goodBase_uncorrelated_prob {n : ℕ} (hn : 2 ≤ n) (B : GoodBase n) :
    let d : ℕ := Nat.floor ((n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) - 1)
    (2 / 3 : ℝ) ≤ (B.uniform.toOuterMeasure
      {r | ∀ p' ∈ lowDegree ℝ (Fin B.size) d,
        ∑ y ∈ (univ : Finset (BitString n)).image (B.oracle r),
          signVal (B.pur r y) * p' y = 0}).toReal := by
  intro d
  refine (goodBase_xor_ne_allOnes_prob hn B).trans ?_
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun r hr p' hp' => sum_signVal_pur_mul_eq_zero_of_xor_ne B r hr hp')

/-- Deterministic core of Theorem `thm:gen-lb`: whenever `r` satisfies the orthogonality property
up to degree `d`, no polynomial `p ∈ lowDegree ℝ (Fin B.size) d` approximates `PUR[B]_r` on
`D[B]_r` to any error `ε < 1 / 2`. -/
theorem pur_inapprox_of_uncorrelated {n d : ℕ} (B : GoodBase n) (r : B.Sample)
    (horth : ∀ p' ∈ lowDegree ℝ (Fin B.size) d,
      ∑ y ∈ (univ : Finset (BitString n)).image (B.oracle r),
        signVal (B.pur r y) * p' y = 0)
    {ε : ℝ} (hε : ε < 1 / 2) {p : BitString B.size → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin B.size) d) :
    ∃ y ∈ B.oracleDomain r, ε < |p y - bitVal ℝ (B.pur r y)| := by
  classical
  by_contra hall
  push Not at hall
  let p' : BitString B.size → ℝ := 1 - (2 : ℝ) • p
  have hp' : p' ∈ lowDegree ℝ (Fin B.size) d :=
    Submodule.sub_mem _ (one_mem_lowDegree d) (Submodule.smul_mem _ (2 : ℝ) hp)
  have hzero := horth p' hp'
  let D : Finset (BitString B.size) := (univ : Finset (BitString n)).image (B.oracle r)
  have hDcard : #D = 2 ^ n := by
    rw [Finset.card_image_of_injective _ (B.oracle_injective r), card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hdiff (y : BitString B.size) (hy : y ∈ D) :
      |signVal (B.pur r y) - p' y| ≤ 2 * ε := by
    have hy' : y ∈ B.oracleDomain r := by
      simp only [D, mem_image, mem_univ, true_and] at hy
      exact hy
    have hpy := hall y hy'
    have hrel : signVal (B.pur r y) - p' y = 2 * (p y - bitVal ℝ (B.pur r y)) := by
      simp only [p', Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
        signVal_eq_one_sub_two_mul_bitVal]
      ring
    rw [hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsum_sq :
      ∑ y ∈ D, signVal (B.pur r y) * (signVal (B.pur r y) - p' y) = (2 ^ n : ℝ) := by
    have hsplit :
        ∑ y ∈ D, signVal (B.pur r y) * (signVal (B.pur r y) - p' y) =
        (∑ y ∈ D, signVal (B.pur r y) * signVal (B.pur r y)) -
        (∑ y ∈ D, signVal (B.pur r y) * p' y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hsplit, hzero, sub_zero]
    simp only [signVal_mul_self, Finset.sum_const, nsmul_eq_mul, mul_one, hDcard, Nat.cast_pow,
      Nat.cast_ofNat]
  have hbound : (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) * (2 * ε) := by
    calc (2 ^ n : ℝ)
        = |∑ y ∈ D, signVal (B.pur r y) * (signVal (B.pur r y) - p' y)| := by
            rw [hsum_sq, abs_of_pos (by positivity)]
      _ ≤ ∑ y ∈ D, |signVal (B.pur r y) * (signVal (B.pur r y) - p' y)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ D, 2 * ε := by
            refine Finset.sum_le_sum fun y hy => ?_
            rw [abs_mul, abs_signVal, one_mul]
            exact hdiff y hy
      _ = (2 ^ n : ℝ) * (2 * ε) := by
            simp only [Finset.sum_const, nsmul_eq_mul, hDcard, Nat.cast_pow, Nat.cast_ofNat]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith

/-- **Theorem `thm:gen-lb` (Section 3.4.2)**: for every `n ≥ 2` and every good base `B` of size
`m = B.size`, with probability at least `2 / 3` over `r ← B.uniform`, no polynomial
`p ∈ lowDegree ℝ (Fin B.size) d` (where `d = ⌊n / (4 * log₂ m) - 1⌋₊`) approximates `PUR[B]_r`
on `D[B]_r` to any error `ε < 1 / 2` (even allowing `p` to be unbounded outside `D[B]_r`). -/
theorem goodBase_pur_inapprox_prob {n : ℕ} (hn : 2 ≤ n) (B : GoodBase n) :
    let d : ℕ := Nat.floor ((n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) - 1)
    (2 / 3 : ℝ) ≤ (B.uniform.toOuterMeasure
      {r | ∀ ε : ℝ, ε < 1 / 2 → ∀ p ∈ lowDegree ℝ (Fin B.size) d,
        ∃ y ∈ B.oracleDomain r, ε < |p y - bitVal ℝ (B.pur r y)|}).toReal := by
  intro d
  refine (goodBase_uncorrelated_prob hn B).trans ?_
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun r hr _ hε _ hp => pur_inapprox_of_uncorrelated B r hr hε hp)

end Papers.arxiv_2303_03921
