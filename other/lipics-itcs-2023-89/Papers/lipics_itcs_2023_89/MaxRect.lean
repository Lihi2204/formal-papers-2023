module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Adi
   Shraibman, "The Strength of Equality Oracles in Communication", lipics-itcs-2023-89, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.89. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_89.EqualityChar
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Chebyshev

/-!
# The Maximum-Rectangle Bound and Separation of `coRP^{cc}` from `NP^{EQcc}`

This module formalizes Section 4.2 of Pitassi–Shirley–Shraibman (ITCS 2023):
- **Definition 27**: the maximum-rectangle measure `maxRect A = α(A) / (√β(A) * ((|X| + |Y|) / 2))`,
- **Theorem 29**: `maxRect A ≤ C₁ᴮ(A)` via AM-GM over the disjoint rectangles of a blocky cover,
- **Theorem 28** (Chattopadhyay–Lovett–Vinyals, exponential scale): the 6-coordinate Integer Inner
  Product family `iip6Family` satisfies `coRpComplexity (iip6Family n) = O(log n)` (using prime
  modulus fingerprinting via Chebyshev's prime-counting lower bound) and
  `maxRect (iip6Family n) ≥ 2 ^ (n / 6) / 3 = 2 ^ Ω(n)` (via Cauchy–Schwarz for `α` and a linear
  subspace grid-counting bound for `β`), along with `maxRect_le_sqrt_card` documenting why
  `maxRect A ≤ √|X|` on every `|X| × |X|` matrix,
- **Theorem 5**: `iip6Family ∈ ClasscoRPcc`, `existsEqComplexity (iip6Family n) = Ω(n)`,
  `npEqComplexity (iip6Family n) = Ω(n / log n)`, and consequently
  `¬(ClasscoRPcc ⊆ ClassNPEQcc)`, `¬(ClassBPPcc ⊆ ClassNPEQcc)`, and `¬(ClassMAcc ⊆ ClassNPEQcc)`.
-/

public section

namespace Papers.lipics_itcs_2023_89

open Cslib Cslib.Communication Cslib.Probability

section MaxRectMeasure

/-- Number of 1-entries `α(A)` of a Boolean matrix `A : X → Y → Bool` (Definition 27). -/
@[expose] def onesCount {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) : ℕ :=
  (Finset.univ.filter fun p : X × Y => A p.1 p.2 = true).card

/-- Predicate that `S × T` is a 1-monochromatic combinatorial rectangle in `A`. -/
@[expose] def IsOneRect {X Y : Type*} (A : X → Y → Bool) (S : Finset X) (T : Finset Y) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, A x y = true

/-- Maximum area `β(A)` of a 1-monochromatic rectangle in `A : X → Y → Bool` (Definition 27). -/
noncomputable def maxOneRectSize {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Finset X × Finset Y => IsOneRect A p.1 p.2).sup
    fun p => p.1.card * p.2.card

/-- **Definition 27 (`max-rect`)**: the maximum-rectangle measure
`α(A) / (√β(A) * ((|X| + |Y|) / 2))`. -/
noncomputable def maxRect {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) : ℝ :=
  (onesCount A : ℝ) /
    (Real.sqrt (maxOneRectSize A : ℝ) * (((Fintype.card X : ℝ) + Fintype.card Y) / 2))

/-- Every 1-monochromatic rectangle has area at most `maxOneRectSize A`. -/
theorem card_mul_le_maxOneRectSize {X Y : Type*} [Fintype X] [Fintype Y]
    {A : X → Y → Bool} {S : Finset X} {T : Finset Y} (h : IsOneRect A S T) :
    S.card * T.card ≤ maxOneRectSize A := by
  classical
  unfold maxOneRectSize
  exact Finset.le_sup (f := fun p : Finset X × Finset Y => p.1.card * p.2.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (S, T), h⟩)

/-- Upper bound criterion for `maxOneRectSize A`. -/
theorem maxOneRectSize_le_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {A : X → Y → Bool} {M : ℕ} :
    maxOneRectSize A ≤ M ↔ ∀ (S : Finset X) (T : Finset Y), IsOneRect A S T →
      S.card * T.card ≤ M := by
  classical
  constructor
  · intro h S T hrect
    exact (card_mul_le_maxOneRectSize hrect).trans h
  · intro h
    unfold maxOneRectSize
    refine Finset.sup_le fun p hp => ?_
    exact h p.1 p.2 (Finset.mem_filter.mp hp).2

/-- `maxRect A` is always nonnegative. -/
theorem maxRect_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) :
    0 ≤ maxRect A := by
  unfold maxRect
  positivity

/-- Universal square upper bound `maxRect A ≤ √|X|` on any `|X| × |X|` Boolean matrix.
In particular, on `2^n × 2^n` matrices, `maxRect A ≤ 2^{n/2}`. -/
theorem maxRect_le_sqrt_card {X : Type*} [Fintype X] (A : X → X → Bool) :
    maxRect A ≤ Real.sqrt (Fintype.card X : ℝ) := by
  unfold maxRect
  by_cases hα : onesCount A = 0
  · simp only [hα, Nat.cast_zero, zero_div]
    exact Real.sqrt_nonneg _
  have hα_pos : 0 < onesCount A := Nat.pos_of_ne_zero hα
  have hX_pos : 0 < Fintype.card X := by
    obtain ⟨p, _⟩ := Finset.card_pos.mp hα_pos
    exact Fintype.card_pos_iff.mpr ⟨p.1⟩
  have hα_eq : onesCount A = ∑ x : X, (Finset.univ.filter fun y : X => A x y = true).card := by
    unfold onesCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hex_row : ∃ x₀ : X,
      onesCount A ≤ Fintype.card X * (Finset.univ.filter fun y : X => A x₀ y = true).card := by
    by_contra hn
    push Not at hn
    have hlt : ∑ x : X, (Finset.univ.filter fun y : X => A x y = true).card * Fintype.card X <
        ∑ _x : X, onesCount A := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp hX_pos)) fun x _ => ?_
      have hx := hn x
      rw [Nat.mul_comm]
      exact hx
    rw [← Finset.sum_mul, ← hα_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [Nat.mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨x₀, hx₀⟩ := hex_row
  let T₀ : Finset X := Finset.univ.filter fun y : X => A x₀ y = true
  have hrect : IsOneRect A {x₀} T₀ := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx]
    exact (Finset.mem_filter.mp hy).2
  have hβ_ge : T₀.card ≤ maxOneRectSize A := by
    have := card_mul_le_maxOneRectSize hrect
    simpa using this
  have hα_le_Xβ : (onesCount A : ℝ) ≤ (Fintype.card X : ℝ) * (maxOneRectSize A : ℝ) := by
    have hnat : onesCount A ≤ Fintype.card X * maxOneRectSize A :=
      hx₀.trans (Nat.mul_le_mul_left _ hβ_ge)
    exact_mod_cast hnat
  have hα_le_X2 : (onesCount A : ℝ) ≤ (Fintype.card X : ℝ) * (Fintype.card X : ℝ) := by
    have hnat : onesCount A ≤ Fintype.card (X × X) := Finset.card_le_univ _
    rw [Fintype.card_prod] at hnat
    exact_mod_cast hnat
  have hX_rpos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hX_pos
  have hα_rpos : (0 : ℝ) < (onesCount A : ℝ) := by exact_mod_cast hα_pos
  have hβ_rpos : (0 : ℝ) < (maxOneRectSize A : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : (maxOneRectSize A : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hα_le_Xβ
    linarith
  have hhalf : (((Fintype.card X : ℝ) + (Fintype.card X : ℝ)) / 2) = (Fintype.card X : ℝ) := by ring
  rw [hhalf, div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hβ_rpos) hX_rpos)]
  have hsq : ((onesCount A : ℝ)) ^ 2 ≤
      (Real.sqrt (Fintype.card X : ℝ) *
        (Real.sqrt (maxOneRectSize A : ℝ) * (Fintype.card X : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hX_rpos.le, Real.sq_sqrt hβ_rpos.le]
    nlinarith
  have hrhs_nn : 0 ≤ Real.sqrt (Fintype.card X : ℝ) *
      (Real.sqrt (maxOneRectSize A : ℝ) * (Fintype.card X : ℝ)) := by positivity
  nlinarith

/-- **Theorem 29**: for every Boolean matrix `A : X → Y → Bool` on finite domains,
`maxRect A ≤ C₁ᴮ(A)`. -/
theorem theorem29_maxRect_le_blockyCoverNum {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → Bool) :
    maxRect A ≤ ((blockyCoverNum A).toNat : ℝ) := by
  classical
  unfold maxRect
  by_cases hα : onesCount A = 0
  · simp only [hα, Nat.cast_zero, zero_div]
    exact Nat.cast_nonneg _
  have hα_pos : 0 < onesCount A := Nat.pos_of_ne_zero hα
  have hXY_pos : (0 : ℝ) < ((Fintype.card X : ℝ) + Fintype.card Y) / 2 := by
    obtain ⟨p, _⟩ := Finset.card_pos.mp hα_pos
    have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨p.1⟩
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Y)]
  have hβ_pos : 0 < maxOneRectSize A := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hα_pos
    have hA : A p.1 p.2 = true := (Finset.mem_filter.mp hp).2
    have hrect : IsOneRect A {p.1} {p.2} := by
      intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact hA
    have h1 := card_mul_le_maxOneRectSize hrect
    simp only [Finset.card_singleton, mul_one] at h1
    omega
  have hβ_rpos : (0 : ℝ) < (maxOneRectSize A : ℝ) := by exact_mod_cast hβ_pos
  obtain ⟨r, B, hcov, hr⟩ := exists_blockyCoverNum A
  have hr_nat : (blockyCoverNum A).toNat = r := by rw [← hr]; rfl
  rw [hr_nat]
  obtain ⟨K, S, T, hdec, hrl, hcl⟩ := exists_rectDecomp_fin_sum
    (fun i : Fin r => toNatMat (B i)) (r := 1) (c := 1)
    (fun i => exists_rectDecomp_le_one_of_isBlocky (hcov.1 i))
  simp only [Fintype.card_fin, mul_one] at hrl hcl
  have hrect_one (k : Fin K) : IsOneRect A (S k) (T k) := by
    intro x hx y hy
    have hpos : 1 ≤ ∑ i : Fin r, (B i x y).toNat := by
      have hle := Finset.single_le_sum
        (f := fun k' : Fin K => if x ∈ S k' ∧ y ∈ T k' then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hde := hdec x y
      simp only [toNatMat_apply] at hde
      rw [hde] at hle
      simpa [hx, hy] using hle
    by_contra hAf
    have hAf' : A x y = false := Bool.eq_false_iff.mpr hAf
    have hz : ∑ i : Fin r, (B i x y).toNat = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hBi : B i x y = false := Bool.eq_false_iff.mpr fun ht => by
        have := (hcov.2 x y).mpr ⟨i, ht⟩; simp [hAf'] at this
      simp [hBi]
    omega
  have harea_le (k : Fin K) : (S k).card * (T k).card ≤ maxOneRectSize A :=
    card_mul_le_maxOneRectSize (hrect_one k)
  have hcover_sum : onesCount A ≤ ∑ k : Fin K, (S k).card * (T k).card := by
    have h1 : onesCount A ≤ ∑ p : X × Y, ∑ i : Fin r, (B i p.1 p.2).toNat := by
      unfold onesCount
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hp : A p.1 p.2 = true
      · simp only [hp, ↓reduceIte]
        obtain ⟨i, hi⟩ := (hcov.2 p.1 p.2).mp hp
        have hle := Finset.single_le_sum (f := fun j : Fin r => (B j p.1 p.2).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simpa [hi] using hle
      · simp [hp]
    have h2 : (∑ p : X × Y, ∑ i : Fin r, (B i p.1 p.2).toNat) =
        ∑ k : Fin K, (S k).card * (T k).card := by
      have h3 : (∑ p : X × Y, ∑ i : Fin r, (B i p.1 p.2).toNat) =
          ∑ p : X × Y, ∑ k : Fin K, if p.1 ∈ S k ∧ p.2 ∈ T k then 1 else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hde := hdec p.1 p.2
        simp only [toNatMat_apply] at hde
        exact hde.symm
      rw [h3, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type]
      have hsplit : (∑ x : X, ∑ y : Y, if x ∈ S k ∧ y ∈ T k then 1 else 0) =
          (∑ x : X, if x ∈ S k then 1 else 0) * (∑ y : Y, if y ∈ T k then 1 else 0) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x ∈ S k <;> by_cases hy : y ∈ T k <;> simp [hx, hy]
      rw [hsplit, ← Finset.card_filter, ← Finset.card_filter]
      simp
    omega
  have hsum_rows : (∑ k : Fin K, (S k).card) ≤ Fintype.card X * r := by
    have hswap : (∑ k : Fin K, (S k).card) =
        ∑ x : X, (Finset.univ.filter fun k : Fin K => x ∈ S k).card := by
      have hL : (∑ k : Fin K, (S k).card) = ∑ k : Fin K, ∑ x : X, if x ∈ S k then 1 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.card_filter]; simp
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
    rw [hswap]
    calc ∑ x : X, (Finset.univ.filter fun k : Fin K => x ∈ S k).card
        ≤ ∑ _x : X, r := Finset.sum_le_sum fun x _ =>
          (Finset.le_sup (f := fun x' : X => (Finset.univ.filter fun k : Fin K => x' ∈ S k).card)
            (Finset.mem_univ x)).trans hrl
      _ = Fintype.card X * r := by simp
  have hsum_cols : (∑ k : Fin K, (T k).card) ≤ Fintype.card Y * r := by
    have hswap : (∑ k : Fin K, (T k).card) =
        ∑ y : Y, (Finset.univ.filter fun k : Fin K => y ∈ T k).card := by
      have hL : (∑ k : Fin K, (T k).card) = ∑ k : Fin K, ∑ y : Y, if y ∈ T k then 1 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.card_filter]; simp
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_filter]
    rw [hswap]
    calc ∑ y : Y, (Finset.univ.filter fun k : Fin K => y ∈ T k).card
        ≤ ∑ _y : Y, r := Finset.sum_le_sum fun y _ =>
          (Finset.le_sup (f := fun y' : Y => (Finset.univ.filter fun k : Fin K => y' ∈ T k).card)
            (Finset.mem_univ y)).trans hcl
      _ = Fintype.card Y * r := by simp
  have hamgm : 2 * ∑ k : Fin K, Real.sqrt (((S k).card * (T k).card : ℕ) : ℝ) ≤
      ((Fintype.card X : ℝ) + Fintype.card Y) * (r : ℝ) := by
    have hstep : ∀ k : Fin K,
        2 * Real.sqrt (((S k).card * (T k).card : ℕ) : ℝ) ≤ ((S k).card : ℝ) + (T k).card := by
      intro k
      have ha : (0 : ℝ) ≤ (S k).card := Nat.cast_nonneg _
      have hb : (0 : ℝ) ≤ (T k).card := Nat.cast_nonneg _
      have hsq := sq_nonneg (Real.sqrt ((S k).card : ℝ) - Real.sqrt ((T k).card : ℝ))
      rw [Nat.cast_mul, Real.sqrt_mul ha]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    calc 2 * ∑ k : Fin K, Real.sqrt (((S k).card * (T k).card : ℕ) : ℝ)
        = ∑ k : Fin K, 2 * Real.sqrt (((S k).card * (T k).card : ℕ) : ℝ) := Finset.mul_sum ..
      _ ≤ ∑ k : Fin K, (((S k).card : ℝ) + (T k).card) := Finset.sum_le_sum fun k _ => hstep k
      _ = (∑ k : Fin K, ((S k).card : ℝ)) + (∑ k : Fin K, ((T k).card : ℝ)) :=
          Finset.sum_add_distrib
      _ ≤ (Fintype.card X : ℝ) * r + (Fintype.card Y : ℝ) * r := by
          have h1 : (∑ k : Fin K, ((S k).card : ℝ)) ≤ (Fintype.card X : ℝ) * r := by
            exact_mod_cast hsum_rows
          have h2 : (∑ k : Fin K, ((T k).card : ℝ)) ≤ (Fintype.card Y : ℝ) * r := by
            exact_mod_cast hsum_cols
          linarith
      _ = ((Fintype.card X : ℝ) + Fintype.card Y) * (r : ℝ) := by ring
  have hsqrt_lb : (onesCount A : ℝ) ≤
      Real.sqrt (maxOneRectSize A : ℝ) *
        ∑ k : Fin K, Real.sqrt (((S k).card * (T k).card : ℕ) : ℝ) := by
    have hcov_r : (onesCount A : ℝ) ≤ ∑ k : Fin K, (((S k).card * (T k).card : ℕ) : ℝ) := by
      exact_mod_cast hcover_sum
    refine hcov_r.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk : (((S k).card * (T k).card : ℕ) : ℝ) ≤ (maxOneRectSize A : ℝ) := by
      exact_mod_cast harea_le k
    have hnn : (0 : ℝ) ≤ (((S k).card * (T k).card : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsle : Real.sqrt (((S k).card * (T k).card : ℕ) : ℝ) ≤
        Real.sqrt (maxOneRectSize A : ℝ) := Real.sqrt_le_sqrt hk
    calc (((S k).card * (T k).card : ℕ) : ℝ)
        = Real.sqrt (((S k).card * (T k).card : ℕ) : ℝ) *
            Real.sqrt (((S k).card * (T k).card : ℕ) : ℝ) := (Real.mul_self_sqrt hnn).symm
      _ ≤ Real.sqrt (maxOneRectSize A : ℝ) *
            Real.sqrt (((S k).card * (T k).card : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hsle (Real.sqrt_nonneg _)
  rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hβ_rpos) hXY_pos)]
  have hhalf_amgm : ∑ k : Fin K, Real.sqrt (((S k).card * (T k).card : ℕ) : ℝ) ≤
      (((Fintype.card X : ℝ) + Fintype.card Y) / 2) * (r : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf_amgm (Real.sqrt_nonneg (maxOneRectSize A : ℝ))
  linarith

end MaxRectMeasure

section LinearGridBound

/-- Linear subspace grid-counting bound: a subspace `W ⊆ ℚ^n` of dimension `d` contains at most
`M ^ d` lattice points from `{0, ..., M - 1}^n`. -/
private theorem card_grid_in_submodule_le {n M : ℕ} (W : Submodule ℚ (Fin n → ℚ))
    (U : Finset (Fin n → Fin M)) (hU : ∀ x ∈ U, (fun i => (x i : ℚ)) ∈ W) :
    U.card ≤ M ^ Module.finrank ℚ W := by
  classical
  induction n with
  | zero =>
      have hcard : U.card ≤ Fintype.card (Fin 0 → Fin M) := Finset.card_le_univ U
      simp only [Fintype.card_fun, Fintype.card_fin, pow_zero] at hcard
      by_cases hM : M = 0
      · have hdim : Module.finrank ℚ W = 0 := by
          have hle := Submodule.finrank_le W
          simp only [Module.finrank_fin_fun] at hle
          omega
        simpa [hdim] using hcard
      · exact hcard.trans (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hM))
  | succ n ih =>
      let proj : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
        { toFun := fun v i => v i.castSucc
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let f : W →ₗ[ℚ] (Fin n → ℚ) := proj.comp W.subtype
      have hrk : Module.finrank ℚ (LinearMap.range f) + Module.finrank ℚ (LinearMap.ker f) =
          Module.finrank ℚ W := LinearMap.finrank_range_add_finrank_ker f
      have hker_le : Module.finrank ℚ (LinearMap.ker f) ≤ 1 := by
        let lastEval : LinearMap.ker f →ₗ[ℚ] ℚ :=
          { toFun := fun w => w.1.1 (Fin.last n)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hinj : Function.Injective lastEval := by
          intro a b hab
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact hab
          · have ha : a.1.1 j.castSucc = 0 := congrFun a.2 j
            have hb : b.1.1 j.castSucc = 0 := congrFun b.2 j
            exact ha.trans hb.symm
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        simpa only [Module.finrank_self] using hle
      by_cases hker0 : Module.finrank ℚ (LinearMap.ker f) = 0
      · have hdim : Module.finrank ℚ (LinearMap.range f) = Module.finrank ℚ W := by omega
        have hinj_f : Function.Injective f := by
          rw [← LinearMap.ker_eq_bot]
          exact Submodule.finrank_eq_zero.mp hker0
        let π : (Fin (n + 1) → Fin M) → (Fin n → Fin M) := fun x i => x i.castSucc
        have hU_img : ∀ y ∈ U.image π, (fun i => (y i : ℚ)) ∈ LinearMap.range f := by
          intro y hy
          obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨⟨fun i => (x i : ℚ), hU x hxU⟩, rfl⟩
        have hinjOn : Set.InjOn π U := by
          intro x₁ hx₁ x₂ hx₂ heq
          have hf_eq : f ⟨fun i => (x₁ i : ℚ), hU x₁ hx₁⟩ =
              f ⟨fun i => (x₂ i : ℚ), hU x₂ hx₂⟩ := by
            ext j
            exact congrArg (fun z : Fin M => (z : ℚ)) (congrFun heq j)
          have hsub := hinj_f hf_eq
          ext i
          have hq : (x₁ i : ℚ) = (x₂ i : ℚ) := congrFun (congrArg Subtype.val hsub) i
          exact_mod_cast hq
        rw [← Finset.card_image_of_injOn hinjOn, ← hdim]
        exact ih (LinearMap.range f) (U.image π) hU_img
      · have hker1 : Module.finrank ℚ (LinearMap.ker f) = 1 := by omega
        have hdim : Module.finrank ℚ (LinearMap.range f) + 1 = Module.finrank ℚ W := by omega
        let π : (Fin (n + 1) → Fin M) → (Fin n → Fin M) := fun x i => x i.castSucc
        have hpart : U.card = ∑ c : Fin M, (U.filter fun x => x (Fin.last n) = c).card := by
          have hdisj : U = Finset.univ.biUnion fun c : Fin M =>
              U.filter fun x => x (Fin.last n) = c := by
            ext x; simp
          conv_lhs => rw [hdisj]
          rw [Finset.card_biUnion]
          intro c₁ _ c₂ _ hne
          change Disjoint (U.filter fun x => x (Fin.last n) = c₁)
            (U.filter fun x => x (Fin.last n) = c₂)
          rw [Finset.disjoint_left]
          intro x h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact hne (e1.symm.trans e2)
        rw [hpart, ← hdim, pow_succ]
        calc ∑ c : Fin M, (U.filter fun x => x (Fin.last n) = c).card
            ≤ ∑ _c : Fin M, M ^ Module.finrank ℚ (LinearMap.range f) := by
              refine Finset.sum_le_sum fun c _ => ?_
              set Uc := U.filter fun x => x (Fin.last n) = c
              have hinjOn : Set.InjOn π Uc := by
                intro x₁ h1 x₂ h2 heq
                ext i
                refine Fin.lastCases ?_ (fun j => congrArg Fin.val (congrFun heq j)) i
                exact congrArg Fin.val
                  ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
              rw [← Finset.card_image_of_injOn hinjOn]
              refine ih (LinearMap.range f) (Uc.image π) fun y hy => ?_
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
              exact ⟨⟨fun i => (x i : ℚ), hU x (Finset.mem_filter.mp hx).1⟩, rfl⟩
          _ = M ^ Module.finrank ℚ (LinearMap.range f) * M := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

end LinearGridBound

section IntegerInnerProduct

/-- 6-coordinate balanced Integer Inner Product on `{0, ..., 2^b - 1}^6`:
`true` iff `x₀ y₀ + x₁ y₁ + x₂ y₂ = x₃ y₃ + x₄ y₄ + x₅ y₅`. -/
@[expose] def iip6 (b : ℕ) (x y : Fin 6 → Fin (2 ^ b)) : Bool :=
  decide ((x 0).1 * (y 0).1 + (x 1).1 * (y 1).1 + (x 2).1 * (y 2).1 =
    (x 3).1 * (y 3).1 + (x 4).1 * (y 4).1 + (x 5).1 * (y 5).1)

/-- Canonical equivalence between `BitString (6 * b)` and `Fin 6 → Fin (2 ^ b)`. -/
noncomputable def bit6Equiv (b : ℕ) : BitString (6 * b) ≃ (Fin 6 → Fin (2 ^ b)) :=
  (Equiv.piCongrLeft' (fun _ => Bool) (finProdFinEquiv (m := 6) (n := b))).symm.trans
    ((Equiv.curry (Fin 6) (Fin b) Bool).trans
      (Equiv.piCongrRight fun _ => BitString.equivFin b))

/-- Bit-string version of `iip6` on `BitString (6 * b) × BitString (6 * b)`. -/
noncomputable def iip6Bits (b : ℕ) (x y : BitString (6 * b)) : Bool :=
  iip6 b (bit6Equiv b x) (bit6Equiv b y)

/-- Total `CommProblemFamily` `iip6Family`: on `n`-bit inputs, evaluates `iip6Bits (n / 6)` on the
first `6 * (n / 6)` bits (ignoring the remaining `n % 6` padding bits). -/
noncomputable def iip6Family : CommProblemFamily :=
  fun n x y =>
    iip6Bits (n / 6)
      (fun i => x ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n 6)⟩)
      (fun i => y ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n 6)⟩)

/-- Cauchy–Schwarz lower bound on the number of ones of `iip6 b`:
`onesCount (iip6 b) ≥ (2 ^ b) ^ 10 / 3` (actually `3 * M^2 * onesCount ≥ M^12`). -/
private theorem iip6_onesCount_lower (b : ℕ) :
    ((2 ^ b : ℕ) : ℝ) ^ 12 ≤ (3 * ((2 ^ b : ℕ) : ℝ) ^ 2) * (onesCount (iip6 b) : ℝ) := by
  classical
  set M := 2 ^ b
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  let Half := (Fin 3 → Fin M) × (Fin 3 → Fin M)
  let dot3 : Half → ℕ := fun p =>
    (p.1 0).1 * (p.2 0).1 + (p.1 1).1 * (p.2 1).1 + (p.1 2).1 * (p.2 2).1
  have hdot_lt (p : Half) : dot3 p < 3 * M ^ 2 := by
    have h0 : (p.1 0).1 < M := (p.1 0).isLt
    have h1 : (p.1 1).1 < M := (p.1 1).isLt
    have h2 : (p.1 2).1 < M := (p.1 2).isLt
    have g0 : (p.2 0).1 < M := (p.2 0).isLt
    have g1 : (p.2 1).1 < M := (p.2 1).isLt
    have g2 : (p.2 2).1 < M := (p.2 2).isLt
    have m0 : (p.1 0).1 * (p.2 0).1 < M * M := Nat.mul_lt_mul'' h0 g0
    have m1 : (p.1 1).1 * (p.2 1).1 < M * M := Nat.mul_lt_mul'' h1 g1
    have m2 : (p.1 2).1 * (p.2 2).1 < M * M := Nat.mul_lt_mul'' h2 g2
    have hsq : M ^ 2 = M * M := sq M
    have hsum : (p.1 0).1 * (p.2 0).1 + (p.1 1).1 * (p.2 1).1 + (p.1 2).1 * (p.2 2).1 <
        3 * M ^ 2 := by
      omega
    exact hsum
  let e : ((Fin 6 → Fin M) × (Fin 6 → Fin M)) ≃ Half × Half :=
    { toFun := fun q =>
        (((fun i : Fin 3 => q.1 ⟨i.1, by omega⟩), (fun i : Fin 3 => q.2 ⟨i.1, by omega⟩)),
         ((fun i : Fin 3 => q.1 ⟨i.1 + 3, by omega⟩), (fun i : Fin 3 => q.2 ⟨i.1 + 3, by omega⟩)))
      invFun := fun r =>
        (fun i : Fin 6 => if h : i.1 < 3 then r.1.1 ⟨i.1, h⟩ else r.2.1 ⟨i.1 - 3, by omega⟩,
         fun i : Fin 6 => if h : i.1 < 3 then r.1.2 ⟨i.1, h⟩ else r.2.2 ⟨i.1 - 3, by omega⟩)
      left_inv := fun ⟨x, y⟩ => by
        ext i
        · fin_cases i <;> rfl
        · fin_cases i <;> rfl
      right_inv := fun ⟨⟨u, w⟩, ⟨v, z⟩⟩ => by
        ext i <;> (fin_cases i <;> rfl) }
  let cnt : Fin (3 * M ^ 2) → ℕ := fun s =>
    (Finset.univ.filter fun p : Half => dot3 p = s.1).card
  have hones_eq : onesCount (iip6 b) = ∑ s : Fin (3 * M ^ 2), cnt s * cnt s := by
    unfold onesCount
    rw [Finset.card_filter]
    have h1 : (∑ q : (Fin 6 → Fin M) × (Fin 6 → Fin M), if iip6 b q.1 q.2 = true then 1 else 0) =
        ∑ r : Half × Half, if dot3 r.1 = dot3 r.2 then 1 else 0 := by
      refine Fintype.sum_equiv e _ _ fun ⟨x, y⟩ => ?_
      simp [e, iip6, dot3]
    rw [h1]
    have h2 : (∑ r : Half × Half, if dot3 r.1 = dot3 r.2 then 1 else 0) =
        ∑ s : Fin (3 * M ^ 2), ∑ r : Half × Half,
          if dot3 r.1 = s.1 ∧ dot3 r.2 = s.1 then 1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases heq : dot3 r.1 = dot3 r.2
      · rw [ite_eq_left_iff.mpr fun h => absurd heq h]
        symm
        rw [Finset.sum_eq_single ⟨dot3 r.1, hdot_lt r.1⟩]
        · simp [heq]
        · intro s _ hne
          have hv : dot3 r.1 ≠ s.1 := fun h => hne (Fin.ext h.symm)
          simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
        symm
        refine Finset.sum_eq_zero fun s _ => ?_
        have hno : ¬(dot3 r.1 = s.1 ∧ dot3 r.2 = s.1) := fun ⟨h1, h2⟩ => heq (h1.trans h2.symm)
        simp [hno]
    rw [h2]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    have hfac : (∑ p₁ : Half, ∑ p₂ : Half, if dot3 p₁ = s.1 ∧ dot3 p₂ = s.1 then 1 else 0) =
        (∑ p₁ : Half, if dot3 p₁ = s.1 then 1 else 0) *
          (∑ p₂ : Half, if dot3 p₂ = s.1 then 1 else 0) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      by_cases h1 : dot3 p₁ = s.1 <;> by_cases h2 : dot3 p₂ = s.1 <;> simp [h1, h2]
    rw [hfac, ← Finset.card_filter]
  have hsum_cnt : ∑ s : Fin (3 * M ^ 2), cnt s = M ^ 6 := by
    have hcard : Fintype.card Half = M ^ 6 := by
      simp [Half, Fintype.card_prod, Fintype.card_fin]
      ring
    rw [← hcard]
    have hpart : (∑ s : Fin (3 * M ^ 2), cnt s) =
        ∑ p : Half, ∑ s : Fin (3 * M ^ 2), if dot3 p = s.1 then 1 else 0 := by
      simp only [cnt, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hpart]
    have hone (p : Half) : (∑ s : Fin (3 * M ^ 2), if dot3 p = s.1 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨dot3 p, hdot_lt p⟩]
      · simp
      · intro s _ hne
        have hv : dot3 p ≠ s.1 := fun h => hne (Fin.ext h.symm)
        simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hone]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (3 * M ^ 2)))
    (fun _ => (1 : ℝ)) (fun s => (cnt s : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsum_r : (∑ s : Fin (3 * M ^ 2), (cnt s : ℝ)) = (M : ℝ) ^ 6 := by exact_mod_cast hsum_cnt
  have hsq_r : (∑ s : Fin (3 * M ^ 2), (cnt s : ℝ) ^ 2) = (onesCount (iip6 b) : ℝ) := by
    have hnat : (∑ s : Fin (3 * M ^ 2), cnt s ^ 2) = onesCount (iip6 b) := by
      rw [hones_eq]; exact Finset.sum_congr rfl fun s _ => sq (cnt s)
    exact_mod_cast hnat
  rw [hsum_r, hsq_r] at hcs
  push_cast at hcs
  have hpow : ((M : ℝ) ^ 6) ^ 2 = (M : ℝ) ^ 12 := by ring
  linarith

/-- Linear-algebraic upper bound on the largest 1-monochromatic rectangle of `iip6 b`:
`maxOneRectSize (iip6 b) ≤ (2 ^ b) ^ 6`. -/
private theorem iip6_maxOneRectSize_le (b : ℕ) :
    maxOneRectSize (iip6 b) ≤ (2 ^ b) ^ 6 := by
  classical
  rw [maxOneRectSize_le_iff]
  intro S T hrect
  let phi : (Fin 6 → Fin (2 ^ b)) → (Fin 6 → ℚ) := fun x i =>
    if i.1 < 3 then (x i : ℚ) else -((x i : ℚ))
  let psi : (Fin 6 → Fin (2 ^ b)) → (Fin 6 → ℚ) := fun y i => (y i : ℚ)
  let W₁ : Submodule ℚ (Fin 6 → ℚ) := Submodule.span ℚ (phi '' (S : Set (Fin 6 → Fin (2 ^ b))))
  let W₂ : Submodule ℚ (Fin 6 → ℚ) := Submodule.span ℚ (psi '' (T : Set (Fin 6 → Fin (2 ^ b))))
  have horth_gens : ∀ u ∈ phi '' (S : Set (Fin 6 → Fin (2 ^ b))),
      ∀ v ∈ psi '' (T : Set (Fin 6 → Fin (2 ^ b))), ∑ i : Fin 6, u i * v i = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy := hrect x hx y hy
    simp only [iip6, decide_eq_true_eq] at hxy
    have hq : ((x 0).1 : ℚ) * (y 0).1 + ((x 1).1 : ℚ) * (y 1).1 + ((x 2).1 : ℚ) * (y 2).1 =
        ((x 3).1 : ℚ) * (y 3).1 + ((x 4).1 : ℚ) * (y 4).1 + ((x 5).1 : ℚ) * (y 5).1 := by
      exact_mod_cast hxy
    simp only [Fin.sum_univ_six, phi, psi]
    norm_num
    linarith
  have horth : ∀ u ∈ W₁, ∀ v ∈ W₂, ∑ i : Fin 6, u i * v i = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro u hu v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · exact fun v hv => horth_gens u hu v hv
      · simp
      · intro v₁ v₂ _ _ h1 h2
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
      · intro c v _ hv
        have hlin : (∑ x : Fin 6, u x * (c • v) x) = c * ∑ x : Fin 6, u x * v x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hlin, hv, mul_zero]
    · intro v _; simp
    · intro u₁ u₂ _ _ h1 h2 v hv
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1 v hv, h2 v hv, add_zero]
    · intro c u _ hu v hv
      have hlin : (∑ x : Fin 6, (c • u) x * v x) = c * ∑ x : Fin 6, u x * v x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hlin, hu v hv, mul_zero]
  have hinf : W₁ ⊓ W₂ = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hv1, hv2⟩
    have hsum : ∑ i : Fin 6, v i * v i = 0 := horth v hv1 v hv2
    rw [Submodule.mem_bot]
    ext i
    have hsq_zero : v i * v i = 0 := by
      have hnonneg : ∀ j : Fin 6, (0 : ℚ) ≤ v j * v j := fun j => mul_self_nonneg (v j)
      have hle := Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
      exact le_antisymm (hle.trans_eq hsum) (hnonneg i)
    exact mul_self_eq_zero.mp hsq_zero
  have hdim_sum : Module.finrank ℚ W₁ + Module.finrank ℚ W₂ ≤ 6 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hinf, finrank_bot, add_zero] at hadd
    have hle : Module.finrank ℚ (W₁ ⊔ W₂ : Submodule ℚ (Fin 6 → ℚ)) ≤ 6 := by
      have := Submodule.finrank_le (W₁ ⊔ W₂)
      simpa only [Module.finrank_fin_fun] using this
    omega
  let flipSign : (Fin 6 → ℚ) ≃ₗ[ℚ] (Fin 6 → ℚ) :=
    { toFun := fun v i => if i.1 < 3 then v i else -(v i)
      invFun := fun v i => if i.1 < 3 then v i else -(v i)
      map_add' := fun u v => by ext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      left_inv := fun v => by ext i; dsimp only; split_ifs <;> ring
      right_inv := fun v => by ext i; dsimp only; split_ifs <;> ring }
  let W₁' : Submodule ℚ (Fin 6 → ℚ) := W₁.map flipSign.toLinearMap
  have hdim1 : Module.finrank ℚ W₁' = Module.finrank ℚ W₁ :=
    LinearEquiv.finrank_eq (flipSign.submoduleMap W₁).symm
  have hS_le : S.card ≤ (2 ^ b) ^ Module.finrank ℚ W₁ := by
    rw [← hdim1]
    refine card_grid_in_submodule_le W₁' S fun x hx => ?_
    refine ⟨phi x, Submodule.subset_span ⟨x, hx, rfl⟩, ?_⟩
    ext i
    simp only [flipSign, LinearMap.coe_mk, AddHom.coe_mk, phi]
    split_ifs <;> simp
  have hT_le : T.card ≤ (2 ^ b) ^ Module.finrank ℚ W₂ :=
    card_grid_in_submodule_le W₂ T fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩
  calc S.card * T.card
      ≤ (2 ^ b) ^ Module.finrank ℚ W₁ * (2 ^ b) ^ Module.finrank ℚ W₂ := Nat.mul_le_mul hS_le hT_le
    _ = (2 ^ b) ^ (Module.finrank ℚ W₁ + Module.finrank ℚ W₂) := (pow_add (2 ^ b) _ _).symm
    _ ≤ (2 ^ b) ^ 6 := Nat.pow_le_pow_right Nat.one_le_two_pow hdim_sum

/-- `maxRect (iip6 b) ≥ (2 ^ b : ℝ) / 3`. -/
private theorem iip6_maxRect_ge (b : ℕ) :
    ((2 ^ b : ℕ) : ℝ) / 3 ≤ maxRect (iip6 b) := by
  set M := 2 ^ b
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ M)
  have hα := iip6_onesCount_lower b
  have hβ_le : (maxOneRectSize (iip6 b) : ℝ) ≤ (M : ℝ) ^ 6 := by
    exact_mod_cast iip6_maxOneRectSize_le b
  have hβ_pos : 0 < maxOneRectSize (iip6 b) := by
    have hrect : IsOneRect (iip6 b) {fun _ => ⟨0, Nat.one_le_two_pow⟩}
        {fun _ => ⟨0, Nat.one_le_two_pow⟩} := by
      intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      simp [iip6]
    have h1 := card_mul_le_maxOneRectSize hrect
    simp only [Finset.card_singleton, mul_one] at h1
    omega
  have hβ_rpos : (0 : ℝ) < (maxOneRectSize (iip6 b) : ℝ) := by exact_mod_cast hβ_pos
  have hsqrt_le : Real.sqrt (maxOneRectSize (iip6 b) : ℝ) ≤ (M : ℝ) ^ 3 := by
    calc Real.sqrt (maxOneRectSize (iip6 b) : ℝ)
        ≤ Real.sqrt (((M : ℝ) ^ 3) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          linarith [show ((M : ℝ) ^ 3) ^ 2 = (M : ℝ) ^ 6 by ring]
      _ = (M : ℝ) ^ 3 := Real.sqrt_sq (by positivity)
  have hcard : (Fintype.card (Fin 6 → Fin M) : ℝ) = (M : ℝ) ^ 6 := by
    simp [Fintype.card_fin]
  unfold maxRect
  rw [hcard]
  have hhalf : ((M : ℝ) ^ 6 + (M : ℝ) ^ 6) / 2 = (M : ℝ) ^ 6 := by ring
  rw [hhalf, div_le_div_iff₀ (by norm_num) (mul_pos (Real.sqrt_pos.mpr hβ_rpos) (by positivity))]
  have hden : Real.sqrt (maxOneRectSize (iip6 b) : ℝ) * (M : ℝ) ^ 6 ≤ (M : ℝ) ^ 9 := by
    have h := mul_le_mul_of_nonneg_right hsqrt_le (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 6)
    linarith [show (M : ℝ) ^ 3 * (M : ℝ) ^ 6 = (M : ℝ) ^ 9 by ring]
  have hmul := mul_le_mul_of_nonneg_left hden hM_rpos.le
  have hα' : (M : ℝ) ^ 10 ≤ 3 * (onesCount (iip6 b) : ℝ) := by
    have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    nlinarith [show (M : ℝ) ^ 12 = (M : ℝ) ^ 2 * (M : ℝ) ^ 10 by ring]
  linarith [show (M : ℝ) * (M : ℝ) ^ 9 = (M : ℝ) ^ 10 by ring]

/-- `maxRect` is invariant under equivalence of row and column domains. -/
private theorem maxRect_congr {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Fintype Y₁]
    [Fintype X₂] [Fintype Y₂] (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (A : X₂ → Y₂ → Bool) :
    maxRect (fun x y => A (eX x) (eY y)) = maxRect A := by
  classical
  have hones : onesCount (fun x y => A (eX x) (eY y)) = onesCount A := by
    unfold onesCount
    rw [Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_equiv (eX.prodCongr eY) _ _ fun _ => rfl
  have hmax : maxOneRectSize (fun x y => A (eX x) (eY y)) = maxOneRectSize A := by
    refine le_antisymm ?_ ?_
    · rw [maxOneRectSize_le_iff]
      intro S T hrect
      have hrect' : IsOneRect A (S.map eX.toEmbedding) (T.map eY.toEmbedding) := by
        intro x hx y hy
        obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
        exact hrect x' hx' y' hy'
      simpa [Finset.card_map] using card_mul_le_maxOneRectSize hrect'
    · rw [maxOneRectSize_le_iff]
      intro S T hrect
      have hrect' : IsOneRect (fun x y => A (eX x) (eY y))
          (S.map eX.symm.toEmbedding) (T.map eY.symm.toEmbedding) := by
        intro x hx y hy
        obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
        simpa using hrect x' hx' y' hy'
      simpa [Finset.card_map] using card_mul_le_maxOneRectSize hrect'
  unfold maxRect
  rw [hones, hmax, Fintype.card_congr eX, Fintype.card_congr eY]

/-- `maxRect` is invariant under padding both domains by an arbitrary nonempty dummy factor `D`. -/
private theorem maxRect_pad_prod {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D] [Nonempty D]
    (A : X → Y → Bool) :
    maxRect (fun (p : X × D) (q : Y × D) => A p.1 q.1) = maxRect A := by
  classical
  set d := Fintype.card D
  have hd_pos : 0 < d := Fintype.card_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hones : onesCount (fun (p : X × D) (q : Y × D) => A p.1 q.1) = d * d * onesCount A := by
    unfold onesCount
    rw [Finset.card_filter, Finset.card_filter]
    have h1 : (∑ pq : (X × D) × (Y × D), if A pq.1.1 pq.2.1 = true then 1 else 0) =
        ∑ p : X × Y, ∑ _q : D × D, if A p.1 p.2 = true then 1 else 0 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv
        { toFun := fun pq => ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))
          invFun := fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun _ => rfl
    rw [h1]
    have hsum_in (p : X × Y) :
        (∑ _q : D × D, if A p.1 p.2 = true then 1 else 0) =
          d * d * (if A p.1 p.2 = true then 1 else 0) := by
      simp [Finset.sum_const, Fintype.card_prod, d]
    simp_rw [hsum_in, ← Finset.mul_sum]
  have hmax : maxOneRectSize (fun (p : X × D) (q : Y × D) => A p.1 q.1) =
      d * d * maxOneRectSize A := by
    refine le_antisymm ?_ ?_
    · rw [maxOneRectSize_le_iff]
      intro S T hrect
      let S₀ : Finset X := S.image Prod.fst
      let T₀ : Finset Y := T.image Prod.fst
      have hrect₀ : IsOneRect A S₀ T₀ := by
        intro x hx y hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
        exact hrect p hp q hq
      have hS_le : S.card ≤ S₀.card * d := by
        have hsub : S ⊆ S₀ ×ˢ (Finset.univ : Finset D) := fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
        exact (Finset.card_le_card hsub).trans_eq (by simp [Finset.card_product, d])
      have hT_le : T.card ≤ T₀.card * d := by
        have hsub : T ⊆ T₀ ×ˢ (Finset.univ : Finset D) := fun q hq =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_univ _⟩
        exact (Finset.card_le_card hsub).trans_eq (by simp [Finset.card_product, d])
      calc S.card * T.card
          ≤ (S₀.card * d) * (T₀.card * d) := Nat.mul_le_mul hS_le hT_le
        _ = d * d * (S₀.card * T₀.card) := by ring
        _ ≤ d * d * maxOneRectSize A := Nat.mul_le_mul_left _ (card_mul_le_maxOneRectSize hrect₀)
    · have hle : ∀ S₀ T₀, IsOneRect A S₀ T₀ →
          d * d * (S₀.card * T₀.card) ≤
            maxOneRectSize (fun (p : X × D) (q : Y × D) => A p.1 q.1) := by
        intro S₀ T₀ hrect₀
        have hrect : IsOneRect (fun (p : X × D) (q : Y × D) => A p.1 q.1)
            (S₀ ×ˢ (Finset.univ : Finset D)) (T₀ ×ˢ (Finset.univ : Finset D)) := by
          intro p hp q hq
          exact hrect₀ p.1 (Finset.mem_product.mp hp).1 q.1 (Finset.mem_product.mp hq).1
        have h := card_mul_le_maxOneRectSize hrect
        simp only [Finset.card_product, Finset.card_univ] at h
        simpa [d, mul_comm, mul_left_comm, mul_assoc] using h
      by_cases h0 : maxOneRectSize A = 0
      · simp [h0]
      · have hne : (Finset.univ.filter fun p : Finset X × Finset Y =>
            IsOneRect A p.1 p.2).Nonempty := by
          refine ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx => by simp at hx⟩⟩
        obtain ⟨⟨S₀, T₀⟩, hmem, hmax_eq⟩ := Finset.exists_mem_eq_sup _ hne
          (fun p : Finset X × Finset Y => p.1.card * p.2.card)
        have hmax_eq' : maxOneRectSize A = S₀.card * T₀.card := by
          unfold maxOneRectSize
          exact hmax_eq
        rw [hmax_eq']
        exact hle S₀ T₀ (Finset.mem_filter.mp hmem).2
  unfold maxRect
  rw [hones, hmax, Fintype.card_prod, Fintype.card_prod]
  push_cast
  have hsqrt : Real.sqrt ((d : ℝ) * (d : ℝ) * (maxOneRectSize A : ℝ)) =
      (d : ℝ) * Real.sqrt (maxOneRectSize A : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self hd_rpos.le]
  rw [hsqrt]
  have hd_ne : (d : ℝ) ≠ 0 := hd_rpos.ne'
  field_simp [hd_ne]
  ring

/-- Exponential `max-rect` lower bound for `iip6Family n` at every input length `n`. -/
theorem iip6Family_maxRect_ge (n : ℕ) :
    ((2 ^ (n / 6) : ℕ) : ℝ) / 3 ≤ maxRect (iip6Family n) := by
  let k := 6 * (n / 6)
  let r := n % 6
  have hkr : k + r = n := by
    have := Nat.div_add_mod n 6
    omega
  let splitEquiv : BitString n ≃ BitString k × BitString r :=
    { toFun := fun s =>
        (fun i => s ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n 6)⟩,
         fun j => s ⟨k + j.1, by omega⟩)
      invFun := fun p i =>
        if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
      left_inv := fun s => by
        ext i
        by_cases h : i.1 < k
        · simp [h]
        · simp [h, Nat.add_sub_of_le (not_lt.mp h)]
      right_inv := fun ⟨a, c⟩ => by
        ext i
        · simp [i.isLt]
        · have hn : ¬(k + i.1 < k) := by omega
          simp [hn] }
  have h1 : maxRect (iip6Family n) =
      maxRect (fun (p : BitString k × BitString r) (q : BitString k × BitString r) =>
        iip6Bits (n / 6) p.1 q.1) :=
    maxRect_congr splitEquiv splitEquiv (fun p q => iip6Bits (n / 6) p.1 q.1)
  have h2 : maxRect (fun (p : BitString k × BitString r) (q : BitString k × BitString r) =>
        iip6Bits (n / 6) p.1 q.1) = maxRect (iip6Bits (n / 6)) :=
    maxRect_pad_prod (iip6Bits (n / 6))
  have h3 : maxRect (iip6Bits (n / 6)) = maxRect (iip6 (n / 6)) :=
    maxRect_congr (bit6Equiv (n / 6)) (bit6Equiv (n / 6)) (iip6 (n / 6))
  rw [h1, h2, h3]
  exact iip6_maxRect_ge (n / 6)

/-- One-round deterministic protocol: Alice sends `k` bits `msg x` and Bob announces `dec (msg x) y`
using `k + 1` bits of communication total. -/
private def ofAliceBits {X Y : Type*} :
    {k : ℕ} → (X → BitString k) → (BitString k → Y → Bool) → Protocol X Y Bool
  | 0, _, dec => Protocol.bob (fun y => dec Fin.elim0 y) (.output false) (.output true)
  | _ + 1, msg, dec =>
      Protocol.alice (fun x => msg x 0)
        (ofAliceBits (fun x i => msg x i.succ) (fun s y => dec (Fin.cons false s) y))
        (ofAliceBits (fun x i => msg x i.succ) (fun s y => dec (Fin.cons true s) y))

private theorem depth_ofAliceBits {X Y : Type*} :
    ∀ {k : ℕ} (msg : X → BitString k) (dec : BitString k → Y → Bool),
      (ofAliceBits msg dec).depth = k + 1
  | 0, _, _ => rfl
  | _ + 1, msg, dec => by
      simp [ofAliceBits, depth_ofAliceBits]

private theorem run_ofAliceBits {X Y : Type*} :
    ∀ {k : ℕ} (msg : X → BitString k) (dec : BitString k → Y → Bool) (x : X) (y : Y),
      (ofAliceBits msg dec).run x y = dec (msg x) y
  | 0, msg, dec, x, y => by
      have h0 : msg x = Fin.elim0 := funext fun i => i.elim0
      rw [h0]
      simp only [ofAliceBits, Protocol.run_bob, Protocol.run_output]
      cases dec Fin.elim0 y <;> rfl
  | _ + 1, msg, dec, x, y => by
      simp only [ofAliceBits, Protocol.run_alice]
      cases h0 : msg x 0
      · simp only [Bool.cond_false, run_ofAliceBits]
        congr 1
        ext i
        refine Fin.cases ?_ (fun j => rfl) i
        exact h0.symm
      · simp only [Bool.cond_true, run_ofAliceBits]
        congr 1
        ext i
        refine Fin.cases ?_ (fun j => rfl) i
        exact h0.symm

/-- Number of distinct prime factors of a nonzero natural `m < 2^k` is at most `k`. -/
private theorem card_primeFactors_lt_of_lt_two_pow {m k : ℕ} (hm : 0 < m) (hlt : m < 2 ^ k) :
    m.primeFactors.card < k := by
  have hdvd : (∏ p ∈ m.primeFactors, p) ∣ m := Nat.prod_primeFactors_dvd m
  have hle : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd hm hdvd
  have h2pow : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := by
    calc 2 ^ m.primeFactors.card
        = ∏ _p ∈ m.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ m.primeFactors, p := Finset.prod_le_prod
          fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hlt2 : 2 ^ m.primeFactors.card < 2 ^ k := lt_of_le_of_lt (h2pow.trans hle) hlt
  exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt2

/-- Prime-counting bound: for `P = 256 * (b + 4)^2`, there are at least `2 * (2 * b + 2)` primes
`≤ P`. -/
private theorem card_primes_ge (b : ℕ) :
    2 * (2 * b + 2) ≤ ((Finset.range (256 * (b + 4) ^ 2 + 1)).filter Nat.Prime).card := by
  set P := 256 * (b + 4) ^ 2
  have hP4 : 4 ≤ P := by
    have hb4 : 4 ≤ b + 4 := by omega
    have hsq : 16 ≤ (b + 4) ^ 2 := by nlinarith
    dsimp only [P]
    omega
  have hpi := Chebyshev.pi_ge_of_four_le hP4
  have hpi_eq : Nat.primeCounting P = ((Finset.range (P + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hrt : (P : ℝ) = (16 * ((b : ℝ) + 4)) ^ 2 := by
    push_cast [P]; ring
  have h16_pos : (0 : ℝ) < 16 * ((b : ℝ) + 4) := by positivity
  have hlog_le : Real.log (P : ℝ) ≤ 32 * ((b : ℝ) + 4) := by
    rw [hrt, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos h16_pos
    push_cast
    linarith
  have hlog_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hbound : (2 * (2 * b + 2) : ℝ) ≤ (P : ℝ) * Real.log 2 / Real.log (P : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have h1 : (2 * (2 * b + 2) : ℝ) * Real.log (P : ℝ) ≤
        (4 * ((b : ℝ) + 4)) * (32 * ((b : ℝ) + 4)) := by
      have hle1 : (2 * (2 * b + 2) : ℝ) ≤ 4 * ((b : ℝ) + 4) := by linarith
      exact mul_le_mul hle1 hlog_le hlog_pos.le (by positivity)
    have h2 : (4 * ((b : ℝ) + 4)) * (32 * ((b : ℝ) + 4)) = (P : ℝ) * (1 / 2) := by
      push_cast [P]; ring
    have h3 : (P : ℝ) * (1 / 2) ≤ (P : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 hP_pos.le
    linarith
  have hreal : ((2 * (2 * b + 2) : ℕ) : ℝ) ≤ ((Nat.primeCounting P : ℕ) : ℝ) := by
    have hle := hbound.trans hpi
    calc ((2 * (2 * b + 2) : ℕ) : ℝ) = (2 * (2 * (b : ℝ) + 2) : ℝ) := by push_cast; ring
      _ ≤ ((Nat.primeCounting P : ℕ) : ℝ) := hle
  rw [← hpi_eq]
  exact_mod_cast hreal

/-- One-sided randomized (`coRP^{cc}`) upper bound for `iip6 b`:
`coRpComplexity (iip6 b) ≤ 6 * Nat.clog 2 (256 * (b + 4)^2 + 1) + 1`. -/
theorem iip6_coRpComplexity_le (b : ℕ) :
    coRpComplexity (iip6 b) ≤ ((6 * Nat.clog 2 (256 * (b + 4) ^ 2 + 1) + 1 : ℕ) : ℕ∞) := by
  classical
  set P := 256 * (b + 4) ^ 2
  set primes : Finset ℕ := (Finset.range (P + 1)).filter Nat.Prime
  have hprimes_ge : 2 * (2 * b + 2) ≤ primes.card := card_primes_ge b
  have hprimes_ne : primes.Nonempty := Finset.card_pos.mp (by omega)
  set w := Nat.clog 2 (P + 1)
  have hP_le_pow : P + 1 ≤ 2 ^ w := Nat.le_pow_clog one_lt_two (P + 1)
  let e6 : (Fin 6 → Fin (2 ^ w)) ≃ BitString (6 * w) := (bit6Equiv w).symm
  let encodeX : ℕ → (Fin 6 → Fin (2 ^ b)) → BitString (6 * w) := fun p x =>
    e6 fun i => ⟨if h : (x i).1 % p < 2 ^ w then (x i).1 % p else 0, by
      split_ifs with hlt
      · exact hlt
      · exact Nat.one_le_two_pow⟩
  let checkY : ℕ → BitString (6 * w) → (Fin 6 → Fin (2 ^ b)) → Bool := fun p s y =>
    let a := bit6Equiv w s
    decide ((((a 0).1 * (y 0).1 + (a 1).1 * (y 1).1 + (a 2).1 * (y 2).1 : ℤ) -
      ((a 3).1 * (y 3).1 + (a 4).1 * (y 4).1 + (a 5).1 * (y 5).1 : ℤ)) % (p : ℤ) = 0)
  let protOfPrime : ℕ → Protocol (Fin 6 → Fin (2 ^ b)) (Fin 6 → Fin (2 ^ b)) Bool := fun p =>
    ofAliceBits (encodeX p) (checkY p)
  have hrun_prime {p : ℕ} (hp : p ∈ primes) (x y : Fin 6 → Fin (2 ^ b)) :
      (protOfPrime p).run x y =
        decide ((((x 0).1 * (y 0).1 + (x 1).1 * (y 1).1 + (x 2).1 * (y 2).1 : ℤ) -
          ((x 3).1 * (y 3).1 + (x 4).1 * (y 4).1 + (x 5).1 * (y 5).1 : ℤ)) % (p : ℤ) = 0) := by
    have hp_lt : p < P + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hmod_lt (i : Fin 6) : (x i).1 % p < 2 ^ w :=
      lt_of_lt_of_le (Nat.mod_lt _ hp_pos) (hp_lt.le.trans hP_le_pow)
    rw [show protOfPrime p = ofAliceBits (encodeX p) (checkY p) from rfl, run_ofAliceBits]
    dsimp only [checkY, encodeX, e6]
    rw [Equiv.apply_symm_apply]
    have ha (i : Fin 6) :
        ((⟨if h : (x i).1 % p < 2 ^ w then (x i).1 % p else 0,
            by split_ifs with hlt <;> [exact hlt; exact Nat.one_le_two_pow]⟩ : Fin (2 ^ w)).1 : ℤ) =
          (((x i).1 % p : ℕ) : ℤ) := by
      simp [hmod_lt i]
    simp_rw [ha]
    have hcongr (i : Fin 6) : (((x i).1 % p : ℕ) : ℤ) ≡ ((x i).1 : ℤ) [ZMOD (p : ℤ)] := by
      rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
    have hL :
        ((((x 0).1 % p : ℕ) : ℤ) * (y 0).1 + (((x 1).1 % p : ℕ) : ℤ) * (y 1).1 +
          (((x 2).1 % p : ℕ) : ℤ) * (y 2).1) -
        ((((x 3).1 % p : ℕ) : ℤ) * (y 3).1 + (((x 4).1 % p : ℕ) : ℤ) * (y 4).1 +
          (((x 5).1 % p : ℕ) : ℤ) * (y 5).1) ≡
        (((x 0).1 : ℤ) * (y 0).1 + ((x 1).1 : ℤ) * (y 1).1 + ((x 2).1 : ℤ) * (y 2).1) -
        (((x 3).1 : ℤ) * (y 3).1 + ((x 4).1 : ℤ) * (y 4).1 + ((x 5).1 : ℤ) * (y 5).1)
          [ZMOD (p : ℤ)] := by
      refine Int.ModEq.sub ?_ ?_
      · exact ((hcongr 0).mul_right _).add ((hcongr 1).mul_right _) |>.add ((hcongr 2).mul_right _)
      · exact ((hcongr 3).mul_right _).add ((hcongr 4).mul_right _) |>.add ((hcongr 5).mul_right _)
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    rw [Int.ModEq] at hL
    rw [hL]
  let μ : PublicCoin (Fin 6 → Fin (2 ^ b)) (Fin 6 → Fin (2 ^ b)) Bool :=
    (PMF.uniformOfFinset primes hprimes_ne).map protOfPrime
  have hdepth : μ.depth ≤ ((6 * w + 1 : ℕ) : ℕ∞) := by
    rw [PublicCoin.depth_le_iff]
    intro q hq
    obtain ⟨p, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    exact_mod_cast (depth_ofAliceBits (encodeX p) (checkY p)).le
  have hspec : ∀ x y,
      (iip6 b x y = true → μ.errorProb (fun _ _ out => out = true) x y = 0) ∧
      (iip6 b x y = false → μ.errorProb (fun _ _ out => out = false) x y ≤ 1 / 2) := by
    intro x y
    let D : ℤ :=
      (((x 0).1 * (y 0).1 + (x 1).1 * (y 1).1 + (x 2).1 * (y 2).1 : ℕ) : ℤ) -
      (((x 3).1 * (y 3).1 + (x 4).1 * (y 4).1 + (x 5).1 * (y 5).1 : ℕ) : ℤ)
    have hD_eq (p : ℕ) (hp : p ∈ primes) :
        (protOfPrime p).run x y = decide (D % (p : ℤ) = 0) := by
      rw [hrun_prime hp x y]
      dsimp only [D]
      push_cast
      rfl
    constructor
    · intro hT
      have hD0 : D = 0 := by
        simp only [iip6, decide_eq_true_eq] at hT
        dsimp only [D]
        rw [hT, sub_self]
      change (μ.toOuterMeasure {q | q.run x y ≠ true}).toReal = 0
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : protOfPrime ⁻¹' {q | q.run x y ≠ true} ∩ (primes : Set ℕ) = ∅ := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hne hp
        rw [hD_eq p hp, hD0] at hne
        simp at hne
      have hzero : (PMF.uniformOfFinset primes hprimes_ne).toOuterMeasure
          (protOfPrime ⁻¹' {q | q.run x y ≠ true}) = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun p => ?_
        by_cases hp : p ∈ primes
        · have hnot : p ∉ protOfPrime ⁻¹' {q | q.run x y ≠ true} := fun hm => by
            have : p ∈ (∅ : Set ℕ) := hpre ▸ ⟨hm, hp⟩
            exact this
          rw [Set.indicator_of_notMem hnot]
        · rw [Set.indicator_apply_eq_zero]
          intro _
          simp only [PMF.uniformOfFinset_apply]
          split_ifs; rfl
      rw [hzero, ENNReal.toReal_zero]
    · intro hF
      have hDne : D ≠ 0 := by
        simp only [iip6, decide_eq_false_iff_not] at hF
        intro h0
        have heq : (((x 0).1 * (y 0).1 + (x 1).1 * (y 1).1 + (x 2).1 * (y 2).1 : ℕ) : ℤ) =
            (((x 3).1 * (y 3).1 + (x 4).1 * (y 4).1 + (x 5).1 * (y 5).1 : ℕ) : ℤ) :=
          sub_eq_zero.mp h0
        exact hF (by exact_mod_cast heq)
      have hDpos : 0 < D.natAbs := Int.natAbs_pos.mpr hDne
      have hDlt : D.natAbs < 2 ^ (2 * b + 2) := by
        have hM := fun i : Fin 6 => (x i).isLt
        have hN := fun i : Fin 6 => (y i).isLt
        have hm (i : Fin 6) : (x i).1 * (y i).1 < 2 ^ b * 2 ^ b := Nat.mul_lt_mul'' (hM i) (hN i)
        have hsum1 : (x 0).1 * (y 0).1 + (x 1).1 * (y 1).1 + (x 2).1 * (y 2).1 <
            3 * (2 ^ b * 2 ^ b) := by
          have := hm 0; have := hm 1; have := hm 2; omega
        have hsum2 : (x 3).1 * (y 3).1 + (x 4).1 * (y 4).1 + (x 5).1 * (y 5).1 <
            3 * (2 ^ b * 2 ^ b) := by
          have := hm 3; have := hm 4; have := hm 5; omega
        have hpow_eq : 2 ^ (2 * b + 2) = 4 * (2 ^ b * 2 ^ b) := by
          rw [pow_add, two_mul, pow_add]; ring
        have hbound : D.natAbs < 3 * (2 ^ b * 2 ^ b) := by
          dsimp only [D]
          omega
        omega
      have hpf_lt : D.natAbs.primeFactors.card < 2 * b + 2 :=
        card_primeFactors_lt_of_lt_two_pow hDpos hDlt
      change (μ.toOuterMeasure {q | q.run x y ≠ false}).toReal ≤ 1 / 2
      rw [PMF.toOuterMeasure_map_apply]
      have hsub : primes.filter (fun p => (protOfPrime p).run x y ≠ false) ⊆
          D.natAbs.primeFactors := by
        intro p hp
        obtain ⟨hp_mem, hne⟩ := Finset.mem_filter.mp hp
        rw [hD_eq p hp_mem] at hne
        have hmod0 : D % (p : ℤ) = 0 := by simpa using hne
        have hdvd_int : (p : ℤ) ∣ D := Int.dvd_of_emod_eq_zero hmod0
        have hdvd_nat : p ∣ D.natAbs := Int.natCast_dvd.mp hdvd_int
        exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp_mem).2, hdvd_nat, hDpos.ne'⟩
      have hcard_bad : (primes.filter fun p => (protOfPrime p).run x y ≠ false).card ≤
          2 * b + 2 := (Finset.card_le_card hsub).trans hpf_lt.le
      have hmeas : ((PMF.uniformOfFinset primes hprimes_ne).toOuterMeasure
          (protOfPrime ⁻¹' {q | q.run x y ≠ false})).toReal =
          ((primes.filter fun p => (protOfPrime p).run x y ≠ false).card : ℝ) /
            (primes.card : ℝ) := by
        rw [PMF.toOuterMeasure_apply]
        have htsum : (∑' p : ℕ, (protOfPrime ⁻¹' {q | q.run x y ≠ false}).indicator
            (PMF.uniformOfFinset primes hprimes_ne) p) =
            ∑ p ∈ primes.filter (fun p => (protOfPrime p).run x y ≠ false),
              (primes.card : ENNReal)⁻¹ := by
          rw [tsum_eq_sum (s := primes.filter fun p => (protOfPrime p).run x y ≠ false)]
          · refine Finset.sum_congr rfl fun p hp => ?_
            obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
            have hin : p ∈ protOfPrime ⁻¹' {q | q.run x y ≠ false} := hp2
            rw [Set.indicator_of_mem hin, PMF.uniformOfFinset_apply]
            split_ifs; rfl
          · intro p hp
            by_cases h1 : p ∈ primes
            · have h2 : ¬((protOfPrime p).run x y ≠ false) := fun h =>
                hp (Finset.mem_filter.mpr ⟨h1, h⟩)
              have hin : p ∉ protOfPrime ⁻¹' {q | q.run x y ≠ false} := h2
              rw [Set.indicator_of_notMem hin]
            · rw [Set.indicator_apply_eq_zero]
              intro _
              simp only [PMF.uniformOfFinset_apply]
              split_ifs; rfl
        rw [htsum, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
      rw [hmeas]
      have hpc_pos : (0 : ℝ) < (primes.card : ℝ) := by exact_mod_cast (by omega : 0 < primes.card)
      rw [div_le_iff₀ hpc_pos]
      have h1 : ((primes.filter fun p => (protOfPrime p).run x y ≠ false).card : ℝ) ≤
          (2 * b + 2 : ℕ) := by exact_mod_cast hcard_bad
      have h2 : (2 * (2 * b + 2) : ℕ) ≤ primes.card := hprimes_ge
      have h2r : (2 : ℝ) * ((2 * b + 2 : ℕ) : ℝ) ≤ (primes.card : ℝ) := by exact_mod_cast h2
      linarith
  exact (coRpComplexity_le_depth hspec).trans hdepth

/-- **Theorem 28** (Chattopadhyay–Lovett–Vinyals, exponential scale): `iip6Family` has
`coRP^{cc}` complexity `O(log n)` and `maxRect (iip6Family n) ≥ 2 ^ (n / 6) / 3 = 2 ^ Ω(n)`. -/
theorem theorem28_iip6Family_coRp_and_maxRect :
    iip6Family ∈ ClasscoRPcc ∧
      ∀ n : ℕ, ((2 ^ (n / 6) : ℕ) : ℝ) / 3 ≤ maxRect (iip6Family n) := by
  refine ⟨?_, iip6Family_maxRect_ge⟩
  refine ⟨100, 1, fun n => ?_⟩
  let a : BitString n → (Fin 6 → Fin (2 ^ (n / 6))) :=
    fun x => bit6Equiv (n / 6) fun i => x ⟨i.1, lt_of_lt_of_le i.2 (Nat.mul_div_le n 6)⟩
  have hiip : iip6Family n = fun x y => iip6 (n / 6) (a x) (a y) := rfl
  have hcomap : coRpComplexity (iip6Family n) ≤ coRpComplexity (iip6 (n / 6)) :=
    hiip ▸ coRpComplexity_comap_le (iip6 (n / 6)) a a
  clear a hiip
  refine hcomap.trans ((iip6_coRpComplexity_le (n / 6)).trans ?_)
  set c := Nat.clog 2 (n + 2)
  have hc1 : 1 ≤ c := Nat.clog_pos one_lt_two (by omega)
  have hn_le : n + 2 ≤ 2 ^ c := Nat.le_pow_clog one_lt_two (n + 2)
  have hP_le : 256 * (n / 6 + 4) ^ 2 + 1 ≤ 2 ^ (2 * c + 13) := by
    have h1 : n / 6 + 4 ≤ 4 * (n + 2) := by omega
    have h2 : (n / 6 + 4) ^ 2 ≤ (4 * (n + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (n + 2) ^ 2 ≤ (2 ^ c) ^ 2 := Nat.pow_le_pow_left hn_le 2
    have h4 : (2 ^ c) ^ 2 = 2 ^ (2 * c) := by rw [← pow_mul, mul_comm]
    have h5 : 2 ^ (2 * c + 13) = 8192 * 2 ^ (2 * c) := by
      rw [pow_add]; ring
    have h6 : 1 ≤ 2 ^ (2 * c) := Nat.one_le_two_pow
    calc 256 * (n / 6 + 4) ^ 2 + 1
        ≤ 256 * (4 * (n + 2)) ^ 2 + 1 := by omega
      _ = 4096 * (n + 2) ^ 2 + 1 := by ring
      _ ≤ 4096 * 2 ^ (2 * c) + 1 := by
        have : 4096 * (n + 2) ^ 2 ≤ 4096 * 2 ^ (2 * c) :=
          Nat.mul_le_mul_left 4096 (h3.trans_eq h4)
        omega
      _ ≤ 8192 * 2 ^ (2 * c) := by omega
      _ = 2 ^ (2 * c + 13) := h5.symm
  have hclog : Nat.clog 2 (256 * (n / 6 + 4) ^ 2 + 1) ≤ 2 * c + 13 :=
    Nat.clog_le_of_le_pow hP_le
  have hnat : 6 * Nat.clog 2 (256 * (n / 6 + 4) ^ 2 + 1) + 1 ≤ 100 * c ^ 1 := by
    simp only [pow_one]
    omega
  exact_mod_cast hnat

/-- Elementary asymptotic dominance: for every `C, k : ℕ`, there exists `n` with `n ≥ 12` such that
`4 * (C * (Nat.clog 2 (n + 2)) ^ k) * Nat.clog 2 (n + 2) + 2 < n / 6`. -/
private theorem exists_nat_polylog_lt_div_six (C k : ℕ) :
    ∃ n : ℕ, 12 ≤ n ∧ 4 * (C * (Nat.clog 2 (n + 2)) ^ k) * Nat.clog 2 (n + 2) + 2 < n / 6 := by
  have hpow : ∃ t : ℕ, 4 ≤ t ∧ (4 * C + 4) * (t + 2) ^ (k + 1) + 2 < 2 ^ t / 6 := by
    have hlim : Filter.Tendsto (fun t : ℕ => ((t + 2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ t)
        Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt (k + 1) (one_lt_two : (1 : ℝ) < 2)
      have h2 := h1.comp (Filter.tendsto_add_atTop_nat 2)
      have hscale : (fun t : ℕ => ((t + 2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ t) =
          fun t : ℕ => 4 * (((t + 2 : ℕ) : ℝ) ^ (k + 1) / (2 : ℝ) ^ (t + 2)) := by
        ext t
        push_cast
        rw [pow_add]
        ring
      rw [hscale]
      simpa using h2.const_mul 4
    have hpos : (0 : ℝ) < 1 / (12 * ((4 * C + 4 : ℕ) : ℝ) + 24) := by positivity
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim) _ hpos
    refine ⟨max T 8, le_trans (by omega) (le_max_right _ _), ?_⟩
    set t := max T 8
    have htT : T ≤ t := le_max_left _ _
    have ht8 : 8 ≤ t := le_max_right _ _
    have hdist := hT t htT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    rw [div_lt_iff₀ hden_pos] at hdist
    have hmul := mul_lt_mul_of_pos_left hdist
      (by positivity : (0 : ℝ) < 12 * ((4 * C + 4 : ℕ) : ℝ) + 24)
    have hcancel : (12 * ((4 * C + 4 : ℕ) : ℝ) + 24) *
        (1 / (12 * ((4 * C + 4 : ℕ) : ℝ) + 24) * (2 : ℝ) ^ t) = (2 : ℝ) ^ t := by
      field_simp
    rw [hcancel] at hmul
    have h2t_ge : (24 : ℝ) ≤ (2 : ℝ) ^ t := by
      have : 24 ≤ 2 ^ t := calc 24 ≤ 2 ^ 8 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht8
      exact_mod_cast this
    have hdiv : ((2 ^ t / 6 : ℕ) : ℝ) ≥ ((2 : ℝ) ^ t - 6) / 6 := by
      have hnat : 2 ^ t ≤ 6 * (2 ^ t / 6) + 6 := by omega
      have hr : ((2 ^ t : ℕ) : ℝ) ≤ 6 * ((2 ^ t / 6 : ℕ) : ℝ) + 6 := by exact_mod_cast hnat
      push_cast at hr
      linarith
    have h6 : (6 : ℝ) * (((4 * C + 4 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ) ^ (k + 1) + 2) <
        (2 : ℝ) ^ t - 6 := by
      have ht2 : (1 : ℝ) ≤ ((t + 2 : ℕ) : ℝ) ^ (k + 1) := by
        exact_mod_cast Nat.one_le_pow (k + 1) (t + 2) (by omega)
      have hexp : 12 * (((4 * C + 4 : ℕ) : ℝ) * (((t : ℝ) + 2) ^ (k + 1))) +
          24 * (((t : ℝ) + 2) ^ (k + 1)) =
          (12 * ((4 * C + 4 : ℕ) : ℝ) + 24) * (((t : ℝ) + 2) ^ (k + 1)) := by ring
      have hmul' : 12 * (((4 * C + 4 : ℕ) : ℝ) * (((t : ℝ) + 2) ^ (k + 1))) +
          24 * (((t : ℝ) + 2) ^ (k + 1)) < (2 : ℝ) ^ t := by
        rw [hexp]; exact hmul
      push_cast at ht2 hmul' ⊢
      have hX_ge : (24 : ℝ) ≤ 24 * (((t : ℝ) + 2) ^ (k + 1)) := by linarith
      linarith
    have hmain : ((4 * C + 4 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ) ^ (k + 1) + 2 <
        ((2 ^ t / 6 : ℕ) : ℝ) := by
      linarith
    exact_mod_cast hmain
  obtain ⟨t, ht4, hlt⟩ := hpow
  refine ⟨2 ^ t, ?_, ?_⟩
  · calc 12 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht4
  · have hclog_le : Nat.clog 2 (2 ^ t + 2) ≤ t + 1 := by
      refine Nat.clog_le_of_le_pow ?_
      rw [pow_succ]
      have : 2 ≤ 2 ^ t := calc 2 ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht4
      omega
    have h1 : 4 * (C * (Nat.clog 2 (2 ^ t + 2)) ^ k) * Nat.clog 2 (2 ^ t + 2) + 2 ≤
        (4 * C + 4) * (t + 2) ^ (k + 1) + 2 := by
      have hpow_le : (Nat.clog 2 (2 ^ t + 2)) ^ (k + 1) ≤ (t + 2) ^ (k + 1) :=
        Nat.pow_le_pow_left (hclog_le.trans (by omega)) (k + 1)
      have hrew : 4 * (C * (Nat.clog 2 (2 ^ t + 2)) ^ k) * Nat.clog 2 (2 ^ t + 2) =
          4 * C * (Nat.clog 2 (2 ^ t + 2)) ^ (k + 1) := by rw [pow_succ]; ring
      rw [hrew]
      have hmul : 4 * C * (Nat.clog 2 (2 ^ t + 2)) ^ (k + 1) ≤ 4 * C * (t + 2) ^ (k + 1) :=
        Nat.mul_le_mul_left _ hpow_le
      have hadd : 4 * C * (t + 2) ^ (k + 1) ≤ (4 * C + 4) * (t + 2) ^ (k + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    exact lt_of_le_of_lt h1 hlt

/-- Quantitative linear lower bound on `existsEqComplexity (iip6Family n)` and
`Ω(n / log n)` lower bound on `npEqComplexity (iip6Family n)` (Theorem 5 quantitative form). -/
theorem theorem5_iip6Family_lower_bounds (n : ℕ) :
    ((n / 6 - 1 : ℕ) : ℕ∞) ≤ existsEqComplexity (iip6Family n) ∧
      ∀ c : ℕ, npEqComplexity (iip6Family n) ≤ c →
        n / 6 ≤ 4 * c * Nat.clog 2 (n + 2) + 2 := by
  have hmr := iip6Family_maxRect_ge n
  have hcov := theorem29_maxRect_le_blockyCoverNum (iip6Family n)
  have hcov_ge : ((2 ^ (n / 6) : ℕ) : ℝ) / 3 ≤ ((blockyCoverNum (iip6Family n)).toNat : ℝ) :=
    hmr.trans hcov
  have hclog_ge : n / 6 - 2 ≤ Nat.clog 2 (blockyCoverNum (iip6Family n)).toNat := by
    by_cases hsmall : n / 6 ≤ 2
    · omega
    have hge3 : 3 ≤ n / 6 := by omega
    by_contra hlt
    push Not at hlt
    have hle_m : Nat.clog 2 (blockyCoverNum (iip6Family n)).toNat ≤ n / 6 - 3 := by omega
    have hpow := Nat.le_pow_clog one_lt_two (blockyCoverNum (iip6Family n)).toNat
    have hcov_le : (blockyCoverNum (iip6Family n)).toNat ≤ 2 ^ (n / 6 - 3) :=
      hpow.trans (Nat.pow_le_pow_right (by omega) hle_m)
    have hcov_r : ((blockyCoverNum (iip6Family n)).toNat : ℝ) ≤ (2 : ℝ) ^ (n / 6 - 3) := by
      exact_mod_cast hcov_le
    have hpow_split : (2 : ℝ) ^ (n / 6) = 8 * (2 : ℝ) ^ (n / 6 - 3) := by
      have heq : n / 6 = (n / 6 - 3) + 3 := by omega
      conv_lhs => rw [heq, pow_add]
      ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n / 6 - 3) := by positivity
    push_cast at hcov_ge
    linarith
  obtain ⟨_, heEq, hnp⟩ := theorem2_npEq_characterization (iip6Family n)
  constructor
  · rw [heEq]
    have hnat : n / 6 - 1 ≤ Nat.clog 2 (blockyCoverNum (iip6Family n)).toNat + 1 := by omega
    exact_mod_cast hnat
  · intro c hc
    have hbound := hnp c hc
    omega

/-- **Theorem 5**: `coRP^{cc} ⊄ NP^{EQcc}`, `BPP^{cc} ⊄ NP^{EQcc}`, and `MA^{cc} ⊄ NP^{EQcc}`. -/
theorem theorem5_separations :
    ¬(ClasscoRPcc ⊆ ClassNPEQcc) ∧
      ¬(ClassBPPcc ⊆ ClassNPEQcc) ∧
      ¬(ClassMAcc ⊆ ClassNPEQcc) := by
  have hnot_np : iip6Family ∉ ClassNPEQcc := by
    rintro ⟨C, k, hF⟩
    obtain ⟨n, _, hlt⟩ := exists_nat_polylog_lt_div_six C k
    have hlb := (theorem5_iip6Family_lower_bounds n).2 (C * (Nat.clog 2 (n + 2)) ^ k) (hF n)
    omega
  have hcorp : iip6Family ∈ ClasscoRPcc := theorem28_iip6Family_coRp_and_maxRect.1
  have hbpp : iip6Family ∈ ClassBPPcc := classcoRPcc_subset_classBPPcc hcorp
  have hma : iip6Family ∈ ClassMAcc := classBPPcc_subset_classMAcc hbpp
  exact ⟨fun h => hnot_np (h hcorp), fun h => hnot_np (h hbpp), fun h => hnot_np (h hma)⟩

end IntegerInnerProduct

end Papers.lipics_itcs_2023_89
