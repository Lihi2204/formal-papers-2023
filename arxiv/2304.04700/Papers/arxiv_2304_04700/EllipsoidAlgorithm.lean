module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, Jing Yuan, Twumasi
   Mensah-Boateng, "Achieving Long-term Fairness in Submodular Maximization through
   Randomization", arXiv:2304.04700v1, https://arxiv.org/abs/2304.04700. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04700.EllipsoidCore
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Binary Search, Rational Row Clearing, and Theorem 3

This module completes the formalization of Section 4 of *Achieving Long-term Fairness in
Submodular Maximization through Randomization* (`arXiv:2304.04700v1`, `main.tex:411-496`),
combining `EllipsoidCore` and `SubMaxOracle` to prove **Theorem 3** (`main.tex:413-416`)
unconditionally under standard Lean axioms without requiring non-overlapping groups.

## Main definitions

- `dualRowIntBound`, `dualVertexRadius`: dimension-only rational row-clearing and Cramer vertex
  bounds for **Poly-sized Dual of P.0** (independent of `|\mathcal{F}|`).
- `binarySearchLoop`, `binarySearchSteps`: dyadic binary search over `L` calling `ellipsoidTest`.
- `ellipsoidBinarySearchSupport`: explicit support-generating algorithm returning
  `F' ⊆ \mathcal{F}` from `binarySearchLoop` and `ellipsoidTest`.
- `subMaxStepCount`, `subMaxOracle`: Distorted Continuous Greedy step count `T` ensuring additive
  error `≤ ε / 2` and the resulting `SubMax` oracle built from `subMaxApprox`.

## Main results

- `polyDual_lb_of_bounded_empty`: transfers bounded dual emptiness `C_{R₀}^{F'}(L - η) = ∅` to
  an unbounded lower bound on **Poly-sized Dual of P.0** via Cramer's rule.
- `theorem_2_oracle`: **Theorem 3** parameterized by any `(1 - 1/e)`-approximate `SubMax` oracle
  with additive error `δ₀ ≥ 0`, proved directly for the output `F'` of
  `ellipsoidBinarySearchSupport`, for arbitrary (possibly overlapping) groups.
- `theorem_2`: unconditional **Theorem 3** (`main.tex:413-416`) instantiating
  `ellipsoidBinarySearchSupport` with `subMaxOracle` (`subMaxApprox` at `T = subMaxStepCount`)
  on rational data, proving that the resulting polynomial-sized subfamily `F' ⊆ \mathcal{F}`
  (`|F'| ≤ K`) yields a strictly feasible randomized solution `x` of **Poly-sized P.0** (hence
  **P.0**) with `p0Objective f b x ≥ (1 - 1/e) OPT - ε`.
- `theorem_2_poly_bound`: explicit complexity bounds showing `N_bs` and `K` (hence `|F'| ≤ K`)
  are polynomial in `m = |ι|` and input bit-length `L` (independent of `|\mathcal{F}|`), while
  `T = subMaxStepCount` is polynomial in `(|V|, b, maxSingletonGain f, 1/ε)` (bounded by
  `2 b^2 |V| · 2^(2L) + 2` in bit-length `L`).
- `section4_overlapping_nonvacuity_witness`: unconditional witness with overlapping groups where
  no deterministic feasible solution exists (`main.tex:93, 496`).
-/

public section

namespace Papers.arxiv_2304_04700

open scoped BigOperators Matrix
open Cslib.Algorithms.Lean.Submodular

section Theorem2Section

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Monotone submodular upper bound `f(S) ≤ |S| · maxSingletonGain f + f(∅)`. -/
theorem val_le_card_mul_maxSingletonGain_add_empty {f : Finset V → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (S : Finset V) :
    f S ≤ (S.card : ℝ) * maxSingletonGain f + f ∅ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hmarg : f (insert a s) - f s ≤ maxSingletonGain f := by
      have hm := hf.marginalGain_le_of_monotone hmono a (Finset.empty_subset s)
      have hins : insert a (∅ : Finset V) = {a} := rfl
      simp only [marginalGain, hins] at hm
      exact (hm.trans (le_max_right 0 _)).trans (le_maxSingletonGain f a)
    linarith

omit [Fintype ι] in
/-- Objective upper bound `p0Objective f b x ≤ b · maxSingletonGain f + f(∅)` for every
feasible `x` of **P.0**. -/
theorem p0Objective_le_bound {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {groups : ι → Finset V} {α β : ι → ℝ} {b : ℕ}
    {x : Finset V → ℝ} (hx : IsFeasibleP0 groups α β b x) :
    p0Objective f b x ≤ (b : ℝ) * maxSingletonGain f + f ∅ := by
  rw [p0Objective_eq_sum]
  set M := (b : ℝ) * maxSingletonGain f + f ∅
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg (Nat.cast_nonneg b) (maxSingletonGain_nonneg f)) hf0
  calc ∑ S ∈ feasibleSets V b, x S * f S
      ≤ ∑ S ∈ feasibleSets V b, x S * M := by
        refine Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left ?_ (hx.nonneg S hS)
        have hScard : (S.card : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (mem_feasibleSets.mp hS)
        have h1 := val_le_card_mul_maxSingletonGain_add_empty hf hmono S
        have h2 : (S.card : ℝ) * maxSingletonGain f ≤ (b : ℝ) * maxSingletonGain f :=
          mul_le_mul_of_nonneg_right hScard (maxSingletonGain_nonneg f)
        linarith
    _ = (∑ S ∈ feasibleSets V b, x S) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hx.sum_le_one hM0
    _ = M := one_mul M

private def clearDen (q : ℚ) (D : ℕ) : ℤ :=
  ((D / q.den : ℕ) : ℤ) * q.num

private theorem clearDen_cast {q : ℚ} {D : ℕ} (hdvd : q.den ∣ D) :
    ((clearDen q D : ℤ) : ℝ) = (D : ℝ) * (q : ℝ) := by
  unfold clearDen
  have hmul : (D / q.den) * q.den = D := Nat.div_mul_cancel hdvd
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [hq]
  push_cast
  have hmulR : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by exact_mod_cast hmul
  field_simp [hden_ne]
  calc ((D / q.den : ℕ) : ℝ) * (q.num : ℝ) * (q.den : ℝ)
      = (q.num : ℝ) * (((D / q.den : ℕ) : ℝ) * (q.den : ℝ)) := by ring
    _ = (q.num : ℝ) * (D : ℝ) := by rw [hmulR]

private theorem abs_clearDen_le (q : ℚ) (D : ℕ) :
    |clearDen q D| ≤ (D * q.num.natAbs : ℕ) := by
  unfold clearDen
  rw [abs_mul, Nat.abs_cast, Int.abs_eq_natAbs]
  exact_mod_cast Nat.mul_le_mul_right q.num.natAbs (Nat.div_le_self D q.den)

/-- Common denominator `∏_t den(α_t) · den(β_t)` of the group quota bounds. -/
def quotaDenom (αQ βQ : ι → ℚ) : ℕ :=
  ∏ t : ι, (αQ t).den * (βQ t).den

private theorem quotaDenom_pos (αQ βQ : ι → ℚ) : 0 < quotaDenom αQ βQ :=
  Finset.prod_pos fun t _ ↦ Nat.mul_pos (αQ t).pos (βQ t).pos

/-- Per-entry maximum denominator bound for `fQ` on `feasibleSets V b`. -/
def fMaxDen (fQ : Finset V → ℚ) (b : ℕ) : ℕ :=
  (feasibleSets V b).sup fun S ↦ (fQ S).den

/-- Per-entry maximum numerator magnitude for `fQ` on `feasibleSets V b`. -/
def fMaxNum (fQ : Finset V → ℚ) (b : ℕ) : ℕ :=
  (feasibleSets V b).sup fun S ↦ (fQ S).num.natAbs

/-- Per-entry maximum numerator magnitude for `αQ, βQ`. -/
def quotaMaxNum (αQ βQ : ι → ℚ) : ℕ :=
  max (Finset.univ.sup fun t ↦ (αQ t).num.natAbs) (Finset.univ.sup fun t ↦ (βQ t).num.natAbs)

/-- Uniform per-row integer coefficient bound `B` for clearing **Poly-sized Dual of P.0**
at any dyadic threshold `L = a / 2^k` (`k ≤ N_bs`, `|L| ≤ L_max`) minus `ηQ`. -/
def dualRowIntBound (fQ : Finset V → ℚ) (αQ βQ : ι → ℚ) (b N_bs L_max : ℕ) (ηQ : ℚ) : ℕ :=
  let D_αβ := quotaDenom αQ βQ
  let D_obj := D_αβ * 2 ^ N_bs * ηQ.den
  max (max (D_obj * max (quotaMaxNum αQ βQ) 1)
           (D_obj * L_max + D_αβ * 2 ^ N_bs * ηQ.num.natAbs))
      (max (fMaxDen fQ b * max b 1) (fMaxNum fQ b))

/-- Dimension-only Cramer vertex radius `R₀ = d! · (max B 1)^d` for **Poly-sized Dual of P.0**
(`d = 2m + 1`). Completely independent of `|F'|` and `|\mathcal{F}|`. -/
def dualVertexRadius (fQ : Finset V → ℚ) (αQ βQ : ι → ℚ) (b N_bs L_max : ℕ) (ηQ : ℚ) : ℕ :=
  let d := Fintype.card (DualIdx ι)
  let B := dualRowIntBound fQ αQ βQ b N_bs L_max ηQ
  Nat.factorial d * (max B 1) ^ d

/-- **Unbounded-to-bounded emptiness transfer via Cramer's rule**: if `F' ⊆ feasibleSets V b` and
`C_{R₀}^{F'}(a / 2^k - ηQ) = ∅` for a dyadic threshold `a / 2^k` (`k ≤ N_bs`, `|a / 2^k| ≤ L_max`),
then EVERY feasible solution `(z, u, w)` of **Poly-sized Dual of P.0** on `F'` satisfies
`a / 2^k - ηQ ≤ dualP0Objective α β z u w`. -/
theorem polyDual_lb_of_bounded_empty {fQ : Finset V → ℚ} {groups : ι → Finset V}
    {αQ βQ : ι → ℚ} {b N_bs L_max k : ℕ} {ηQ : ℚ} {a : ℤ}
    (hk : k ≤ N_bs) (ha_le : |a| ≤ (L_max : ℤ) * (2 ^ k : ℕ))
    {F' : Finset (Finset V)} (hF' : F' ⊆ feasibleSets V b)
    (hempty : dualPolytope (fun S ↦ (fQ S : ℝ)) groups (fun t ↦ (αQ t : ℝ)) (fun t ↦ (βQ t : ℝ))
      F' (dualVertexRadius fQ αQ βQ b N_bs L_max ηQ : ℝ)
      ((a : ℝ) / (2 ^ k : ℝ) - (ηQ : ℝ)) = ∅)
    {z u : ι → ℝ} {w : ℝ}
    (hd : IsFeasiblePolyDualP0 (fun S ↦ (fQ S : ℝ)) groups F' z u w) :
    (a : ℝ) / (2 ^ k : ℝ) - (ηQ : ℝ) ≤
      dualP0Objective (fun t ↦ (αQ t : ℝ)) (fun t ↦ (βQ t : ℝ)) z u w := by
  by_contra hlt
  push Not at hlt
  set f : Finset V → ℝ := fun S ↦ (fQ S : ℝ)
  set α : ι → ℝ := fun t ↦ (αQ t : ℝ)
  set β : ι → ℝ := fun t ↦ (βQ t : ℝ)
  set D_αβ := quotaDenom αQ βQ
  set D_obj := D_αβ * 2 ^ N_bs * ηQ.den
  set B := dualRowIntBound fQ αQ βQ b N_bs L_max ηQ
  have hD_αβ_pos : 0 < D_αβ := quotaDenom_pos αQ βQ
  have hD_obj_pos : 0 < D_obj := Nat.mul_pos (Nat.mul_pos hD_αβ_pos (by positivity)) ηQ.pos
  -- Build the integer matrix system `AZ *ᵥ y ≤ rZ` encoding `dualObj ≤ a/2^k - ηQ` and `F'`.
  let Row := Unit ⊕ F'
  let AZ : Matrix Row (DualIdx ι) ℤ := Matrix.of fun row col ↦ match row with
    | Sum.inl () => match col with
      | Sum.inl t => -clearDen (αQ t) D_obj
      | Sum.inr (Sum.inl t) => clearDen (βQ t) D_obj
      | Sum.inr (Sum.inr ()) => (D_obj : ℤ)
    | Sum.inr S => match col with
      | Sum.inl t => ((fQ S.1).den : ℤ) * ((S.1 ∩ groups t).card : ℤ)
      | Sum.inr (Sum.inl t) => -(((fQ S.1).den : ℤ) * ((S.1 ∩ groups t).card : ℤ))
      | Sum.inr (Sum.inr ()) => -((fQ S.1).den : ℤ)
  let rZ : Row → ℤ := fun row ↦ match row with
    | Sum.inl () =>
        (D_αβ : ℤ) * ((2 ^ (N_bs - k) : ℕ) : ℤ) * (ηQ.den : ℤ) * a -
          (D_αβ : ℤ) * ((2 ^ N_bs : ℕ) : ℤ) * ηQ.num
    | Sum.inr S => -(fQ S.1).num
  -- Verify entrywise bound `B` on `AZ` and `rZ`.
  have hAZ_le : ∀ row col, |AZ row col| ≤ (B : ℤ) := by
    rintro (⟨⟩ | S) (t | t | ⟨⟩)
    · simp only [AZ, Matrix.of_apply, abs_neg]
      have h1 := abs_clearDen_le (αQ t) D_obj
      have h2 : (αQ t).num.natAbs ≤ max (quotaMaxNum αQ βQ) 1 :=
        ((Finset.le_sup (f := fun t ↦ (αQ t).num.natAbs) (Finset.mem_univ t)).trans
          (le_max_left _ _)).trans (le_max_left _ _)
      have h3 : D_obj * (αQ t).num.natAbs ≤ B :=
        (Nat.mul_le_mul_left D_obj h2).trans ((le_max_left _ _).trans (le_max_left _ _))
      exact h1.trans (by exact_mod_cast h3)
    · simp only [AZ, Matrix.of_apply]
      have h1 := abs_clearDen_le (βQ t) D_obj
      have h2 : (βQ t).num.natAbs ≤ max (quotaMaxNum αQ βQ) 1 :=
        ((Finset.le_sup (f := fun t ↦ (βQ t).num.natAbs) (Finset.mem_univ t)).trans
          (le_max_right _ _)).trans (le_max_left _ _)
      have h3 : D_obj * (βQ t).num.natAbs ≤ B :=
        (Nat.mul_le_mul_left D_obj h2).trans ((le_max_left _ _).trans (le_max_left _ _))
      exact h1.trans (by exact_mod_cast h3)
    · simp only [AZ, Matrix.of_apply, Nat.abs_cast]
      have h1 : D_obj ≤ D_obj * max (quotaMaxNum αQ βQ) 1 :=
        Nat.le_mul_of_pos_right D_obj (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      have h2 : D_obj ≤ B := h1.trans ((le_max_left _ _).trans (le_max_left _ _))
      exact_mod_cast h2
    · simp only [AZ, Matrix.of_apply, abs_mul, Nat.abs_cast]
      have hSmem : S.1 ∈ feasibleSets V b := hF' S.2
      have hden : (fQ S.1).den ≤ fMaxDen fQ b :=
        Finset.le_sup (f := fun S ↦ (fQ S).den) hSmem
      have hcard : (S.1 ∩ groups t).card ≤ max b 1 :=
        ((Finset.card_le_card Finset.inter_subset_left).trans (mem_feasibleSets.mp hSmem)).trans
          (le_max_left _ _)
      have hmul : (fQ S.1).den * (S.1 ∩ groups t).card ≤ B :=
        (Nat.mul_le_mul hden hcard).trans ((le_max_left _ _).trans (le_max_right _ _))
      exact_mod_cast hmul
    · simp only [AZ, Matrix.of_apply, abs_neg, abs_mul, Nat.abs_cast]
      have hSmem : S.1 ∈ feasibleSets V b := hF' S.2
      have hden : (fQ S.1).den ≤ fMaxDen fQ b :=
        Finset.le_sup (f := fun S ↦ (fQ S).den) hSmem
      have hcard : (S.1 ∩ groups t).card ≤ max b 1 :=
        ((Finset.card_le_card Finset.inter_subset_left).trans (mem_feasibleSets.mp hSmem)).trans
          (le_max_left _ _)
      have hmul : (fQ S.1).den * (S.1 ∩ groups t).card ≤ B :=
        (Nat.mul_le_mul hden hcard).trans ((le_max_left _ _).trans (le_max_right _ _))
      exact_mod_cast hmul
    · simp only [AZ, Matrix.of_apply, abs_neg, Nat.abs_cast]
      have hSmem : S.1 ∈ feasibleSets V b := hF' S.2
      have hden : (fQ S.1).den ≤ fMaxDen fQ b :=
        Finset.le_sup (f := fun S ↦ (fQ S).den) hSmem
      have h1 : (fQ S.1).den ≤ fMaxDen fQ b * max b 1 :=
        hden.trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
      have h2 : (fQ S.1).den ≤ B := h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      exact_mod_cast h2
  have hrZ_le : ∀ row, |rZ row| ≤ (B : ℤ) := by
    rintro (⟨⟩ | S)
    · simp only [rZ]
      have htri := abs_sub
        ((D_αβ : ℤ) * ((2 ^ (N_bs - k) : ℕ) : ℤ) * (ηQ.den : ℤ) * a)
        ((D_αβ : ℤ) * ((2 ^ N_bs : ℕ) : ℤ) * ηQ.num)
      have hpow : (2 ^ (N_bs - k) : ℕ) * (2 ^ k : ℕ) = 2 ^ N_bs := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      have hterm1 : |(D_αβ : ℤ) * ((2 ^ (N_bs - k) : ℕ) : ℤ) * (ηQ.den : ℤ) * a| ≤
          ((D_obj * L_max : ℕ) : ℤ) := by
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, Nat.abs_cast]
        have hmul := mul_le_mul_of_nonneg_left ha_le (by positivity :
          (0 : ℤ) ≤ (D_αβ : ℤ) * ((2 ^ (N_bs - k) : ℕ) : ℤ) * (ηQ.den : ℤ))
        have hrhs : (D_αβ : ℤ) * ((2 ^ (N_bs - k) : ℕ) : ℤ) * (ηQ.den : ℤ) *
            ((L_max : ℤ) * (2 ^ k : ℕ)) = ((D_obj * L_max : ℕ) : ℤ) := by
          dsimp only [D_obj]
          push_cast
          have hpowZ : ((2 ^ (N_bs - k) : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) = ((2 ^ N_bs : ℕ) : ℤ) := by
            exact_mod_cast hpow
          calc (D_αβ : ℤ) * ((2 ^ (N_bs - k) : ℕ) : ℤ) * (ηQ.den : ℤ) *
                  ((L_max : ℤ) * ((2 ^ k : ℕ) : ℤ))
              = (D_αβ : ℤ) * (((2 ^ (N_bs - k) : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ)) *
                  (ηQ.den : ℤ) * (L_max : ℤ) := by ring
            _ = (D_αβ : ℤ) * ((2 ^ N_bs : ℕ) : ℤ) * (ηQ.den : ℤ) * (L_max : ℤ) := by rw [hpowZ]
            _ = _ := by push_cast; ring
        linarith
      have hterm2 : |(D_αβ : ℤ) * ((2 ^ N_bs : ℕ) : ℤ) * ηQ.num| =
          ((D_αβ * 2 ^ N_bs * ηQ.num.natAbs : ℕ) : ℤ) := by
        rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, Int.abs_eq_natAbs]
        push_cast
        rfl
      have hsum_le : D_obj * L_max + D_αβ * 2 ^ N_bs * ηQ.num.natAbs ≤ B :=
        (le_max_right _ _).trans (le_max_left _ _)
      have hsum_leZ : ((D_obj * L_max : ℕ) : ℤ) + ((D_αβ * 2 ^ N_bs * ηQ.num.natAbs : ℕ) : ℤ) ≤
          (B : ℤ) := by exact_mod_cast hsum_le
      linarith
    · simp only [rZ, abs_neg, Int.abs_eq_natAbs]
      have hnum : (fQ S.1).num.natAbs ≤ fMaxNum fQ b :=
        Finset.le_sup (f := fun S ↦ (fQ S).num.natAbs) (hF' S.2)
      exact_mod_cast hnum.trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Show equivalence between `AZ.map Int.cast *ᵥ y ≤ rZ` and the real dual inequalities.
  have hrow_iff : ∀ y : DualIdx ι → ℝ,
      (AZ.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ fun row ↦ (rZ row : ℝ)) ↔
        (dualP0Objective α β (dualZ y) (dualU y) (dualW y) ≤ (a : ℝ) / (2 ^ k : ℝ) - (ηQ : ℝ) ∧
          ∀ S ∈ F', subMaxObjective f groups (dualZ y) (dualU y) S ≤ dualW y) := by
    intro y
    have hobj_row : (AZ.map (Int.cast : ℤ → ℝ) *ᵥ y) (Sum.inl ()) =
        (D_obj : ℝ) * dualP0Objective α β (dualZ y) (dualU y) (dualW y) := by
      rw [dualP0Objective_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, Matrix.map_apply, AZ, Matrix.of_apply, Int.cast_neg,
        Int.cast_natCast, dualZ_apply, dualU_apply, dualW_eq]
      have hα_cast : ∀ t : ι, ((clearDen (αQ t) D_obj : ℤ) : ℝ) = (D_obj : ℝ) * α t := fun t ↦ by
        have hd1 : (αQ t).den ∣ D_αβ := (dvd_mul_right _ _).trans
          (Finset.dvd_prod_of_mem (fun s : ι ↦ (αQ s).den * (βQ s).den) (Finset.mem_univ t))
        exact clearDen_cast (hd1.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
      have hβ_cast : ∀ t : ι, ((clearDen (βQ t) D_obj : ℤ) : ℝ) = (D_obj : ℝ) * β t := fun t ↦ by
        have hd1 : (βQ t).den ∣ D_αβ := (dvd_mul_left _ _).trans
          (Finset.dvd_prod_of_mem (fun s : ι ↦ (αQ s).den * (βQ s).den) (Finset.mem_univ t))
        exact clearDen_cast (hd1.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
      simp_rw [hα_cast, hβ_cast]
      rw [mul_add, Finset.mul_sum]
      have hcomb : ∑ t : ι, -((D_obj : ℝ) * α t) * y (Sum.inl t) +
          ∑ t : ι, (D_obj : ℝ) * β t * y (Sum.inr (Sum.inl t)) =
          ∑ t : ι, (D_obj : ℝ) * (β t * y (Sum.inr (Sum.inl t)) - α t * y (Sum.inl t)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      have hdef : (default : Unit) = () := rfl
      rw [hdef]
      linarith
    have hrhs_obj : (rZ (Sum.inl ()) : ℝ) = (D_obj : ℝ) * ((a : ℝ) / (2 ^ k : ℝ) - (ηQ : ℝ)) := by
      simp only [rZ, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      have hpow : (2 : ℝ) ^ (N_bs - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ N_bs := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      have hη_eq : (ηQ : ℝ) = (ηQ.num : ℝ) / (ηQ.den : ℝ) := Rat.cast_def ηQ
      have hden_ne : (ηQ.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ηQ.den_nz
      have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
      dsimp only [D_obj]
      rw [hη_eq]
      push_cast
      field_simp [hden_ne, h2k_ne]
      calc ((2 : ℝ) ^ (N_bs - k) * (ηQ.den : ℝ) * (a : ℝ) -
              (2 : ℝ) ^ N_bs * (ηQ.num : ℝ)) * (2 : ℝ) ^ k
          = ((2 : ℝ) ^ (N_bs - k) * (2 : ℝ) ^ k) * (ηQ.den : ℝ) * (a : ℝ) -
              (2 : ℝ) ^ N_bs * (ηQ.num : ℝ) * (2 : ℝ) ^ k := by ring
        _ = (2 : ℝ) ^ N_bs * (ηQ.den : ℝ) * (a : ℝ) -
              (2 : ℝ) ^ N_bs * (ηQ.num : ℝ) * (2 : ℝ) ^ k := by rw [hpow]
        _ = _ := by ring
    have hS_row : ∀ S : F',
        (AZ.map (Int.cast : ℤ → ℝ) *ᵥ y) (Sum.inr S) ≤ (rZ (Sum.inr S) : ℝ) ↔
          subMaxObjective f groups (dualZ y) (dualU y) S.1 ≤ dualW y := by
      intro S
      have hden_pos : (0 : ℝ) < ((fQ S.1).den : ℝ) := Nat.cast_pos.mpr (fQ S.1).pos
      have hlhs : (AZ.map (Int.cast : ℤ → ℝ) *ᵥ y) (Sum.inr S) =
          ((fQ S.1).den : ℝ) *
            (∑ t : ι, ((S.1 ∩ groups t).card : ℝ) * (dualZ y t - dualU y t) - dualW y) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [Fintype.sum_unique, Matrix.map_apply, AZ, Matrix.of_apply, Int.cast_neg,
          Int.cast_mul, Int.cast_natCast, dualZ_apply, dualU_apply, dualW_eq]
        rw [mul_sub, Finset.mul_sum]
        have hcomb : ∑ t : ι, ((fQ S.1).den : ℝ) * ((S.1 ∩ groups t).card : ℝ) * y (Sum.inl t) +
            ∑ t : ι, -(((fQ S.1).den : ℝ) * ((S.1 ∩ groups t).card : ℝ)) *
              y (Sum.inr (Sum.inl t)) =
            ∑ t : ι, ((fQ S.1).den : ℝ) *
              (((S.1 ∩ groups t).card : ℝ) * (y (Sum.inl t) - y (Sum.inr (Sum.inl t)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
        have hdef : (default : Unit) = () := rfl
        rw [hdef]
        linarith
      have hrhs : (rZ (Sum.inr S) : ℝ) = -(((fQ S.1).den : ℝ) * f S.1) := by
        simp only [rZ, Int.cast_neg, f, Rat.cast_def]
        rw [mul_div_cancel₀ _ hden_pos.ne']
      rw [hlhs, hrhs, subMaxObjective_eq]
      constructor
      · intro h
        have h1 : ((fQ S.1).den : ℝ) *
            (f S.1 + ∑ t : ι, ((S.1 ∩ groups t).card : ℝ) * (dualZ y t - dualU y t)) ≤
            ((fQ S.1).den : ℝ) * dualW y := by linarith
        exact le_of_mul_le_mul_left h1 hden_pos
      · intro h
        have h1 := mul_le_mul_of_nonneg_left h hden_pos.le
        linarith
    constructor
    · intro h
      refine ⟨?_, fun S hS ↦ (hS_row ⟨S, hS⟩).mp (h (Sum.inr ⟨S, hS⟩))⟩
      have h0 := h (Sum.inl ())
      dsimp only at h0
      rw [hobj_row, hrhs_obj] at h0
      exact le_of_mul_le_mul_left h0 (Nat.cast_pos.mpr hD_obj_pos)
    · rintro ⟨h0, hS⟩ (⟨⟩ | S)
      · dsimp only
        rw [hobj_row, hrhs_obj]
        exact mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg D_obj)
      · exact (hS_row S).mpr (hS S.1 S.2)
  -- Package `(z, u, w)` as a real solution `y₀ ≥ 0` and apply Cramer's rule!
  let y₀ : DualIdx ι → ℝ := fun r ↦ match r with
    | Sum.inl t => z t
    | Sum.inr (Sum.inl t) => u t
    | Sum.inr (Sum.inr ()) => w
  have hy₀_nonneg : 0 ≤ y₀ := by
    rintro (t | t | ⟨⟩)
    · exact hd.z_nonneg t
    · exact hd.u_nonneg t
    · exact hd.w_nonneg
  have hy₀_z : dualZ y₀ = z := funext fun t ↦ dualZ_apply y₀ t
  have hy₀_u : dualU y₀ = u := funext fun t ↦ dualU_apply y₀ t
  have hy₀_w : dualW y₀ = w := dualW_eq y₀
  have hy₀_feas : AZ.map (Int.cast : ℤ → ℝ) *ᵥ y₀ ≤ fun row ↦ (rZ row : ℝ) :=
    (hrow_iff y₀).mpr (by rw [hy₀_z, hy₀_u, hy₀_w]; exact ⟨hlt.le, hd.dual_ineq⟩)
  obtain ⟨yB, hyB0, hAyB, hyB_le⟩ := exists_bounded_vertex_nonneg hAZ_le hrZ_le hy₀_nonneg hy₀_feas
  obtain ⟨hobjB, hfeasB⟩ := (hrow_iff yB).mp hAyB
  have hmem : yB ∈ dualPolytope f groups α β F'
      (dualVertexRadius fQ αQ βQ b N_bs L_max ηQ : ℝ) ((a : ℝ) / (2 ^ k : ℝ) - (ηQ : ℝ)) :=
    mem_dualPolytope_iff.mpr ⟨fun r ↦ ⟨hyB0 r, hyB_le r⟩, hobjB, hfeasB⟩
  rw [hempty] at hmem
  exact Set.notMem_empty yB hmem

/-- Dyadic binary search loop on `L ∈ [loNum / 2^k, hiNum / 2^k]` running `ellipsoidTest` at each
midpoint. Returns `(loNum, hiNum, F', c, A)` at depth `k + steps`. -/
noncomputable def binarySearchLoop (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ)
    (oracle : (ι → ℝ) → (ι → ℝ) → Finset V) (R : ℝ) (K : ℕ) :
    ℕ → ℕ → ℤ → ℤ → Finset (Finset V) → (DualIdx ι → ℝ) → Finset V →
      ℤ × ℤ × Finset (Finset V) × (DualIdx ι → ℝ) × Finset V
  | 0, _, loNum, hiNum, F', c, A => (loNum, hiNum, F', c, A)
  | steps + 1, k, loNum, hiNum, F', c, A =>
    let midNum : ℤ := loNum + hiNum
    let mid : ℝ := (midNum : ℝ) / (2 ^ (k + 1) : ℝ)
    match ellipsoidTest f groups α β oracle R mid K with
    | EllipsoidResult.feasible c' A' =>
        binarySearchLoop f groups α β oracle R K steps (k + 1) (2 * loNum) midNum F' c' A'
    | EllipsoidResult.infeasible F'' =>
        binarySearchLoop f groups α β oracle R K steps (k + 1) midNum (2 * hiNum) F'' c A

/-- Number of binary search iterations `N_bs = ⌈log₂((hi₀ - lo₀) / η)⌉`. -/
noncomputable def binarySearchSteps (lo₀ hi₀ : ℤ) (η : ℝ) : ℕ :=
  Nat.clog 2 ⌈((hi₀ - lo₀ : ℤ) : ℝ) / η⌉₊

omit [Fintype V] in
private theorem binarySearchLoop_support_eq (f : Finset V → ℝ) (groups : ι → Finset V)
    (α β : ι → ℝ) (oracle : (ι → ℝ) → (ι → ℝ) → Finset V) (R : ℝ) (K : ℕ) :
    ∀ (steps k : ℕ) (loN hiN : ℤ) (F' : Finset (Finset V))
      (c₁ c₂ : DualIdx ι → ℝ) (A₁ A₂ : Finset V),
      (binarySearchLoop f groups α β oracle R K steps k loN hiN F' c₁ A₁).2.2.1 =
        (binarySearchLoop f groups α β oracle R K steps k loN hiN F' c₂ A₂).2.2.1 := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ _; rfl
  | succ steps ih =>
    intro k loN hiN F' c₁ c₂ A₁ A₂
    simp only [binarySearchLoop]
    cases ellipsoidTest f groups α β oracle R
        (((loN + hiN : ℤ) : ℝ) / (2 ^ (k + 1) : ℝ)) K with
    | feasible c' A' => rfl
    | infeasible F'' => exact ih (k + 1) (loN + hiN) (2 * hiN) F'' c₁ c₂ A₁ A₂

/-- Explicit support `F' ⊆ \mathcal{F}` produced by running dyadic binary search
(`binarySearchLoop`) over `ellipsoidTest` using approximate `SubMax` oracle `oracle`, additive
error tolerance `δ₀`, and dyadic precision `ηQ`. -/
noncomputable def ellipsoidBinarySearchSupport (fQ : Finset V → ℚ) (groups : ι → Finset V)
    (αQ βQ : ι → ℚ) (b : ℕ) (oracle : (ι → ℝ) → (ι → ℝ) → Finset V)
    (δ₀ : ℝ) (ηQ : ℚ) : Finset (Finset V) :=
  let f : Finset V → ℝ := fun S ↦ (fQ S : ℝ)
  let α : ι → ℝ := fun t ↦ (αQ t : ℝ)
  let β : ι → ℝ := fun t ↦ (βQ t : ℝ)
  let η : ℝ := (ηQ : ℝ)
  let Mf : ℝ := (b : ℝ) * maxSingletonGain f + f ∅
  let lo₀ : ℤ := -(⌈δ₀⌉₊ : ℤ) - 1
  let hi₀ : ℤ := (⌈Mf + η⌉₊ : ℤ) + 1
  let N_bs : ℕ := binarySearchSteps lo₀ hi₀ η
  let L_max : ℕ := max lo₀.natAbs hi₀.natAbs
  let R₀ : ℝ := (dualVertexRadius fQ αQ βQ b N_bs L_max ηQ : ℝ)
  let ρ : ℝ := η / slackScale α β b
  let R : ℝ := R₀ + ((Fintype.card ι : ℝ) * (b : ℝ) + 1) * ρ + 1
  let K : ℕ := ellipsoidIterCount (Fintype.card (DualIdx ι)) R ρ
  let F₀ : Finset (Finset V) :=
    match ellipsoidTest f groups α β oracle R (lo₀ : ℝ) K with
    | EllipsoidResult.infeasible F₀ => F₀
    | EllipsoidResult.feasible _ _ => ∅
  (binarySearchLoop f groups α β oracle R K N_bs 0 lo₀ hi₀ F₀ 0 ∅).2.2.1

/-- **Theorem 3 (Oracle-Parameterized Form, `main.tex:413-495`)**:
given rational inputs `(fQ, αQ, βQ, ηQ)` with `0 < ηQ` and any approximate `SubMax` oracle
satisfying Eq. (8) up to additive error `δ₀ ≥ 0`, for **arbitrary (possibly overlapping)
groups** `V_1, ..., V_m`, the support
`F' := ellipsoidBinarySearchSupport fQ groups αQ βQ b oracle δ₀ ηQ`
returned by `binarySearchLoop` over `ellipsoidTest` satisfies `F' ⊆ \mathcal{F}`, `|F'| ≤ K`,
and admits a strictly feasible solution `x` of **Poly-sized P.0** (hence **P.0**) with
`p0Objective f b x ≥ (1 - 1/e) * p0Objective f b xStar - δ₀ - 2 ηQ`. -/
theorem theorem_2_oracle {fQ : Finset V → ℚ} {groups : ι → Finset V} {αQ βQ : ι → ℚ} {b : ℕ}
    (hf : IsSubmodular (fun S ↦ (fQ S : ℝ)))
    (hmono : Monotone (fun S ↦ (fQ S : ℝ)))
    (hf0 : 0 ≤ (fQ ∅ : ℝ))
    {xStar : Finset V → ℝ}
    (hx : IsOptimalP0 (fun S ↦ (fQ S : ℝ)) groups
      (fun t ↦ (αQ t : ℝ)) (fun t ↦ (βQ t : ℝ)) b xStar)
    (oracle : (ι → ℝ) → (ι → ℝ) → Finset V) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (horacle_mem : ∀ z u, oracle z u ∈ feasibleSets V b)
    (horacle_approx : ∀ z u, (∀ t, 0 ≤ z t) → (∀ t, 0 ≤ u t) → ∀ S ∈ feasibleSets V b,
      (1 - Real.exp (-1)) * (fQ S : ℝ) + ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t) - δ₀ ≤
        subMaxObjective (fun S ↦ (fQ S : ℝ)) groups z u (oracle z u))
    {ηQ : ℚ} (hηQ : 0 < ηQ) :
    let f : Finset V → ℝ := fun S ↦ (fQ S : ℝ)
    let α : ι → ℝ := fun t ↦ (αQ t : ℝ)
    let β : ι → ℝ := fun t ↦ (βQ t : ℝ)
    let η : ℝ := (ηQ : ℝ)
    let Mf : ℝ := (b : ℝ) * maxSingletonGain f + f ∅
    let lo₀ : ℤ := -(⌈δ₀⌉₊ : ℤ) - 1
    let hi₀ : ℤ := (⌈Mf + η⌉₊ : ℤ) + 1
    let N_bs : ℕ := binarySearchSteps lo₀ hi₀ η
    let L_max : ℕ := max lo₀.natAbs hi₀.natAbs
    let R₀ : ℝ := (dualVertexRadius fQ αQ βQ b N_bs L_max ηQ : ℝ)
    let ρ : ℝ := η / slackScale α β b
    let R : ℝ := R₀ + ((Fintype.card ι : ℝ) * (b : ℝ) + 1) * ρ + 1
    let K : ℕ := ellipsoidIterCount (Fintype.card (DualIdx ι)) R ρ
    let F' : Finset (Finset V) := ellipsoidBinarySearchSupport fQ groups αQ βQ b oracle δ₀ ηQ
    F' ⊆ feasibleSets V b ∧
      F'.card ≤ K ∧
      ∃ x : Finset V → ℝ,
        IsFeasiblePolyP0 groups α β F' x ∧
        IsFeasibleP0 groups α β b x ∧
        (1 - Real.exp (-1)) * p0Objective f b xStar - δ₀ - 2 * η ≤ p0Objective f b x := by
  intro f α β η Mf lo₀ hi₀ N_bs L_max R₀ ρ R K F'_alg
  have hη : 0 < η := Rat.cast_pos.mpr hηQ
  have hf_nonneg : ∀ S : Finset V, 0 ≤ f S := nonneg_of_empty_nonneg_of_monotone hf0 hmono
  have hR₀_nonneg : 0 ≤ R₀ := Nat.cast_nonneg _
  have hOPT_nonneg : 0 ≤ p0Objective f b xStar := by
    rw [p0Objective_eq_sum]
    exact Finset.sum_nonneg fun S hS ↦ mul_nonneg (hx.feasible.nonneg S hS) (hf_nonneg S)
  have hOPT_le_Mf : p0Objective f b xStar ≤ Mf := p0Objective_le_bound hf hmono hf0 hx.feasible
  have hμ_pos : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  -- Helper: any `.feasible` return at `L` implies `(1 - 1/e) OPT ≤ L + δ₀`.
  have hfeas_bound : ∀ L c A,
      ellipsoidTest f groups α β oracle R L K = EllipsoidResult.feasible c A →
      (1 - Real.exp (-1)) * p0Objective f b xStar ≤ L + δ₀ := by
    intro L c A hres
    have hspec := ellipsoidTest_spec f groups α β oracle horacle_mem hR₀_nonneg hη (L := L)
    dsimp only at hspec
    rw [hres] at hspec
    obtain ⟨hc, hobj, hAeq, hsep⟩ := hspec
    have hz : ∀ t, 0 ≤ dualZ c t := fun t ↦ (dualZ_apply c t).symm ▸ (hc (Sum.inl t)).1
    have hu : ∀ t, 0 ≤ dualU c t := fun t ↦ (dualU_apply c t).symm ▸ (hc (Sum.inr (Sum.inl t))).1
    have hw : 0 ≤ dualW c := (dualW_eq c).symm ▸ (hc (Sum.inr (Sum.inr ()))).1
    have horc := hAeq ▸ horacle_approx (dualZ c) (dualU c) hz hu
    exact (dual_scaling_of_subMax_oracle hz hu hw hδ₀ hobj hsep horc).2 xStar hx.feasible
  -- Helper: any `.infeasible F'` return at dyadic `a / 2^k` (`k ≤ N_bs`, `|a| ≤ L_max * 2^k`)
  -- implies Poly-sized P.0 on `F'` is feasible with value `≥ a / 2^k - η`.
  have hinfeas_primal : ∀ (k : ℕ) (a : ℤ) (F' : Finset (Finset V)),
      k ≤ N_bs → |a| ≤ (L_max : ℤ) * (2 ^ k : ℕ) →
      ellipsoidTest f groups α β oracle R ((a : ℝ) / (2 ^ k : ℝ)) K =
        EllipsoidResult.infeasible F' →
      F' ⊆ feasibleSets V b ∧ F'.card ≤ K ∧
        ∃ x : Finset V → ℝ, IsFeasiblePolyP0 groups α β F' x ∧
          (a : ℝ) / (2 ^ k : ℝ) - η ≤ ∑ S ∈ F', x S * f S := by
    intro k a F' hk ha_le hres
    have hspec := ellipsoidTest_spec f groups α β oracle horacle_mem hR₀_nonneg hη
      (L := (a : ℝ) / (2 ^ k : ℝ))
    dsimp only at hspec
    rw [hres] at hspec
    obtain ⟨hF'sub, hF'card, hempty⟩ := hspec
    refine ⟨hF'sub, hF'card, polyP0_feasible_and_ge_of_polyDual_lb hf_nonneg F' fun z u w hd ↦ ?_⟩
    exact polyDual_lb_of_bounded_empty hk ha_le hF'sub hempty hd
  -- Endpoint 1: `lo₀` MUST be infeasible.
  have hlo₀_lt : (lo₀ : ℝ) < -δ₀ := by
    dsimp only [lo₀]
    push_cast
    linarith [Nat.le_ceil δ₀]
  have hlo₀_infeas : ∃ F₀ : Finset (Finset V),
      ellipsoidTest f groups α β oracle R (lo₀ : ℝ) K = EllipsoidResult.infeasible F₀ := by
    cases h : ellipsoidTest f groups α β oracle R (lo₀ : ℝ) K with
    | infeasible F₀ => exact ⟨F₀, rfl⟩
    | feasible c A =>
      have h1 := hfeas_bound (lo₀ : ℝ) c A h
      have h2 : 0 ≤ (1 - Real.exp (-1)) * p0Objective f b xStar := mul_nonneg hμ_pos.le hOPT_nonneg
      linarith
  obtain ⟨F₀, hF₀⟩ := hlo₀_infeas
  -- Endpoint 2: `hi₀` MUST be feasible.
  have hhi₀_gt : Mf + η < (hi₀ : ℝ) := by
    dsimp only [hi₀]
    push_cast
    linarith [Nat.le_ceil (Mf + η)]
  have hhi₀_feas : ∃ (c₀ : DualIdx ι → ℝ) (A₀ : Finset V),
      ellipsoidTest f groups α β oracle R (hi₀ : ℝ) K = EllipsoidResult.feasible c₀ A₀ := by
    cases h : ellipsoidTest f groups α β oracle R (hi₀ : ℝ) K with
    | feasible c₀ A₀ => exact ⟨c₀, A₀, rfl⟩
    | infeasible F' =>
      have hdiv : (hi₀ : ℝ) = (hi₀ : ℝ) / (2 ^ 0 : ℝ) := by simp
      have ha_le : |hi₀| ≤ (L_max : ℤ) * (2 ^ 0 : ℕ) := by
        simp only [pow_zero, Nat.cast_one, mul_one, Int.abs_eq_natAbs]
        exact_mod_cast le_max_right lo₀.natAbs hi₀.natAbs
      obtain ⟨hsub, _, x, hxP, hxval⟩ := hinfeas_primal 0 hi₀ F' (Nat.zero_le _) ha_le (hdiv ▸ h)
      have hx0 := hxP.toFeasibleP0 hsub
      have hle_OPT : ∑ S ∈ F', x S * f S ≤ p0Objective f b xStar := by
        rw [← p0Objective_eq_sum_of_polyP0 hsub hxP]
        exact hx.ge_of_feasible x hx0
      linarith [hOPT_le_Mf]
  obtain ⟨c₀, A₀, hc₀⟩ := hhi₀_feas
  -- Induction on binary search loop preserving the dyadic bracket invariant.
  have hlo_lt_hi : lo₀ < hi₀ := by
    have hMf0 : 0 ≤ Mf :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg b) (maxSingletonGain_nonneg f)) hf0
    have hreal : (lo₀ : ℝ) < (hi₀ : ℝ) := by linarith
    exact_mod_cast hreal
  have hloop_inv : ∀ (steps k : ℕ) (loN hiN : ℤ) (F' : Finset (Finset V))
      (c : DualIdx ι → ℝ) (A : Finset V),
      steps + k = N_bs →
      lo₀ * (2 ^ k : ℕ) ≤ loN → hiN ≤ hi₀ * (2 ^ k : ℕ) → loN ≤ hiN →
      ellipsoidTest f groups α β oracle R ((loN : ℝ) / (2 ^ k : ℝ)) K =
        EllipsoidResult.infeasible F' →
      ellipsoidTest f groups α β oracle R ((hiN : ℝ) / (2 ^ k : ℝ)) K =
        EllipsoidResult.feasible c A →
      let res := binarySearchLoop f groups α β oracle R K steps k loN hiN F' c A
      lo₀ * (2 ^ N_bs : ℕ) ≤ res.1 ∧ res.2.1 ≤ hi₀ * (2 ^ N_bs : ℕ) ∧
      res.2.1 - res.1 = hiN - loN ∧
      ellipsoidTest f groups α β oracle R ((res.1 : ℝ) / (2 ^ N_bs : ℝ)) K =
        EllipsoidResult.infeasible res.2.2.1 ∧
      ellipsoidTest f groups α β oracle R ((res.2.1 : ℝ) / (2 ^ N_bs : ℝ)) K =
        EllipsoidResult.feasible res.2.2.2.1 res.2.2.2.2 := by
    intro steps
    induction steps with
    | zero =>
      intro k loN hiN F' c A hk hlo hhi _ hF hC
      have hkN : k = N_bs := by omega
      subst hkN
      exact ⟨hlo, hhi, rfl, hF, hC⟩
    | succ steps ih =>
      intro k loN hiN F' c A hk hlo hhi hle hF hC
      simp only [binarySearchLoop]
      have h2lo_eq : ((2 * loN : ℤ) : ℝ) / (2 ^ (k + 1) : ℝ) = (loN : ℝ) / (2 ^ k : ℝ) := by
        push_cast; rw [pow_succ]; ring
      have h2hi_eq : ((2 * hiN : ℤ) : ℝ) / (2 ^ (k + 1) : ℝ) = (hiN : ℝ) / (2 ^ k : ℝ) := by
        push_cast; rw [pow_succ]; ring
      have hlo_next : lo₀ * (2 ^ (k + 1) : ℕ) ≤ 2 * loN := by
        rw [pow_succ]; push_cast at hlo ⊢; linarith
      have hhi_next : 2 * hiN ≤ hi₀ * (2 ^ (k + 1) : ℕ) := by
        rw [pow_succ]; push_cast at hhi ⊢; linarith
      cases hmid : ellipsoidTest f groups α β oracle R
          (((loN + hiN : ℤ) : ℝ) / (2 ^ (k + 1) : ℝ)) K with
      | feasible c' A' =>
        have hmid_le : loN + hiN ≤ hi₀ * (2 ^ (k + 1) : ℕ) := by linarith
        have hrec := ih (k + 1) (2 * loN) (loN + hiN) F' c' A' (by omega)
          hlo_next hmid_le (by omega) (by rwa [h2lo_eq]) hmid
        refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.2.1, hrec.2.2.2.2⟩
        linarith [hrec.2.2.1]
      | infeasible F'' =>
        have hlo_mid : lo₀ * (2 ^ (k + 1) : ℕ) ≤ loN + hiN := by linarith
        have hrec := ih (k + 1) (loN + hiN) (2 * hiN) F'' c A (by omega)
          hlo_mid hhi_next (by omega) hmid (by rwa [h2hi_eq])
        refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.2.1, hrec.2.2.2.2⟩
        linarith [hrec.2.2.1]
  have hfin := hloop_inv N_bs 0 lo₀ hi₀ F₀ c₀ A₀ (by omega)
    (by simp) (by simp) hlo_lt_hi.le (by simpa using hF₀) (by simpa using hc₀)
  set res := binarySearchLoop f groups α β oracle R K N_bs 0 lo₀ hi₀ F₀ c₀ A₀
  set loF := res.1
  set hiF := res.2.1
  set F' := res.2.2.1
  set cF := res.2.2.2.1
  set AF := res.2.2.2.2
  have hloF_abs : |loF| ≤ (L_max : ℤ) * (2 ^ N_bs : ℕ) := by
    have hlo_ge : -(L_max : ℤ) ≤ lo₀ := by
      have h1 : lo₀.natAbs ≤ L_max := le_max_left _ _
      have h2 : |lo₀| ≤ (L_max : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      linarith [neg_abs_le lo₀]
    have hhi_le : hi₀ ≤ (L_max : ℤ) := by
      have h1 : hi₀.natAbs ≤ L_max := le_max_right _ _
      have h2 : |hi₀| ≤ (L_max : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      exact (le_abs_self hi₀).trans h2
    have hpow0 : (0 : ℤ) ≤ (2 ^ N_bs : ℕ) := Nat.cast_nonneg _
    have hlo_bound : -(L_max : ℤ) * (2 ^ N_bs : ℕ) ≤ loF := by
      calc -(L_max : ℤ) * (2 ^ N_bs : ℕ) ≤ lo₀ * (2 ^ N_bs : ℕ) :=
            mul_le_mul_of_nonneg_right hlo_ge hpow0
        _ ≤ loF := hfin.1
    have hhi_bound : loF ≤ (L_max : ℤ) * (2 ^ N_bs : ℕ) := by
      have hle_hiF : loF ≤ hiF := by linarith [hfin.2.2.1]
      calc loF ≤ hiF := hle_hiF
        _ ≤ hi₀ * (2 ^ N_bs : ℕ) := hfin.2.1
        _ ≤ (L_max : ℤ) * (2 ^ N_bs : ℕ) := mul_le_mul_of_nonneg_right hhi_le hpow0
    exact abs_le.mpr ⟨by linarith, hhi_bound⟩
  obtain ⟨hF'sub, hF'card, x, hxPoly, hxVal⟩ :=
    hinfeas_primal N_bs loF F' le_rfl hloF_abs hfin.2.2.2.1
  have hhi_bound := hfeas_bound ((hiF : ℝ) / (2 ^ N_bs : ℝ)) cF AF hfin.2.2.2.2
  have hgap : (hiF : ℝ) / (2 ^ N_bs : ℝ) - (loF : ℝ) / (2 ^ N_bs : ℝ) ≤ η := by
    have hdiff : (hiF : ℝ) / (2 ^ N_bs : ℝ) - (loF : ℝ) / (2 ^ N_bs : ℝ) =
        ((hi₀ - lo₀ : ℤ) : ℝ) / (2 ^ N_bs : ℝ) := by
      rw [← sub_div]
      congr 1
      have : ((hiF - loF : ℤ) : ℝ) = ((hi₀ - lo₀ : ℤ) : ℝ) := by exact_mod_cast hfin.2.2.1
      simpa using this
    rw [hdiff]
    have h2pos : (0 : ℝ) < (2 ^ N_bs : ℝ) := by positivity
    rw [div_le_iff₀ h2pos]
    have hclog : ⌈((hi₀ - lo₀ : ℤ) : ℝ) / η⌉₊ ≤ 2 ^ N_bs := Nat.le_pow_clog (by decide) _
    have h1 : ((hi₀ - lo₀ : ℤ) : ℝ) / η ≤ (2 ^ N_bs : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hclog)
    have h2 := mul_le_mul_of_nonneg_right h1 hη.le
    rw [div_mul_cancel₀ _ hη.ne'] at h2
    linarith
  have hF'_eq : F'_alg = F' := by
    dsimp only [F'_alg, ellipsoidBinarySearchSupport]
    rw [hF₀]
    exact binarySearchLoop_support_eq f groups α β oracle R K N_bs 0 lo₀ hi₀ F₀ 0 c₀
      ∅ A₀
  rw [hF'_eq]
  refine ⟨hF'sub, hF'card, x, hxPoly, hxPoly.toFeasibleP0 hF'sub, ?_⟩
  rw [p0Objective_eq_sum_of_polyP0 hF'sub hxPoly]
  linarith

/-- Step count `T` for `subMaxApprox` ensuring additive error `b^2 M / T ≤ ε / 2`.
Polynomial in `(|V|, b, maxSingletonGain f, 1/ε)` (`O(b^2 |V| · 2^{2L})` in bit-length `L`). -/
noncomputable def subMaxStepCount (f : Finset V → ℝ) (b : ℕ) (ε : ℝ) : ℕ :=
  ⌈2 * (b : ℝ) ^ 2 * maxSingletonGain f / ε⌉₊ + 1

/-- Explicit `(1 - 1/e)`-approximate `SubMax(z, u, b)` oracle instantiating `subMaxApprox` with
step count `T = subMaxStepCount f b ε` (`main.tex:403-407, 423`). -/
noncomputable def subMaxOracle (f : Finset V → ℝ) (groups : ι → Finset V) (b : ℕ)
    (ε : ℝ) : (ι → ℝ) → (ι → ℝ) → Finset V :=
  fun z u ↦ subMaxApprox f groups z u b (subMaxStepCount f b ε)

/-- **Theorem 3 (`main.tex:413-416`)**:
for any nonnegative monotone submodular utility `fQ : Finset V → ℚ`, arbitrary (possibly
overlapping) groups `groups : ι → Finset V`, rational fairness bounds `αQ, βQ : ι → ℚ`,
cardinality budget `b : ℕ`, and rational additive error `ε > 0`, instantiating
`ellipsoidBinarySearchSupport` (`binarySearchLoop` over `ellipsoidTest`) with `subMaxOracle`
(`subMaxApprox` at `T = subMaxStepCount f b ε`) produces a subfamily `F' ⊆ \mathcal{F}`
with `|F'| ≤ K` admitting a strictly feasible randomized solution `x` of **Poly-sized P.0**
(hence **P.0**) such that `p0Objective f b x ≥ (1 - 1/e) * p0Objective f b xStar - ε`. -/
theorem theorem_2 {fQ : Finset V → ℚ} {groups : ι → Finset V} {αQ βQ : ι → ℚ} {b : ℕ}
    (hf : IsSubmodular (fun S ↦ (fQ S : ℝ)))
    (hmono : Monotone (fun S ↦ (fQ S : ℝ)))
    (hf0 : 0 ≤ (fQ ∅ : ℝ))
    {xStar : Finset V → ℝ}
    (hx : IsOptimalP0 (fun S ↦ (fQ S : ℝ)) groups
      (fun t ↦ (αQ t : ℝ)) (fun t ↦ (βQ t : ℝ)) b xStar)
    {ε : ℚ} (hε : 0 < ε) :
    let f : Finset V → ℝ := fun S ↦ (fQ S : ℝ)
    let α : ι → ℝ := fun t ↦ (αQ t : ℝ)
    let β : ι → ℝ := fun t ↦ (βQ t : ℝ)
    let ηQ : ℚ := ε / 4
    let η : ℝ := (ηQ : ℝ)
    let δ₀ : ℝ := (ε : ℝ) / 2
    let Mf : ℝ := (b : ℝ) * maxSingletonGain f + f ∅
    let lo₀ : ℤ := -(⌈δ₀⌉₊ : ℤ) - 1
    let hi₀ : ℤ := (⌈Mf + η⌉₊ : ℤ) + 1
    let N_bs : ℕ := binarySearchSteps lo₀ hi₀ η
    let L_max : ℕ := max lo₀.natAbs hi₀.natAbs
    let R₀ : ℝ := (dualVertexRadius fQ αQ βQ b N_bs L_max ηQ : ℝ)
    let ρ : ℝ := η / slackScale α β b
    let R : ℝ := R₀ + ((Fintype.card ι : ℝ) * (b : ℝ) + 1) * ρ + 1
    let K : ℕ := ellipsoidIterCount (Fintype.card (DualIdx ι)) R ρ
    let F' : Finset (Finset V) :=
      ellipsoidBinarySearchSupport fQ groups αQ βQ b
        (subMaxOracle f groups b (ε : ℝ)) δ₀ ηQ
    F' ⊆ feasibleSets V b ∧
      F'.card ≤ K ∧
      ∃ x : Finset V → ℝ,
        IsFeasiblePolyP0 groups α β F' x ∧
        IsFeasibleP0 groups α β b x ∧
        (1 - Real.exp (-1)) * p0Objective f b xStar - (ε : ℝ) ≤ p0Objective f b x := by
  intro f α β ηQ η δ₀ Mf lo₀ hi₀ N_bs L_max R₀ ρ R K _F'
  have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
  have hηQ : (0 : ℚ) < ηQ := div_pos hε (by norm_num)
  have hδ₀ : 0 ≤ δ₀ := by positivity
  set T : ℕ := subMaxStepCount f b (ε : ℝ)
  have hT_pos : 0 < T := Nat.succ_pos _
  have herr_le : (b : ℝ) ^ 2 * maxSingletonGain f / (T : ℝ) ≤ δ₀ := by
    have hT_ge : 2 * (b : ℝ) ^ 2 * maxSingletonGain f / (ε : ℝ) ≤ (T : ℝ) := by
      have h1 := Nat.le_ceil (2 * (b : ℝ) ^ 2 * maxSingletonGain f / (ε : ℝ))
      dsimp only [T, subMaxStepCount]
      push_cast
      linarith
    have hT_Rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    rw [div_le_iff₀ hT_Rpos]
    have hmul := mul_le_mul_of_nonneg_left hT_ge (by positivity : (0 : ℝ) ≤ δ₀)
    have hsimp : δ₀ * (2 * (b : ℝ) ^ 2 * maxSingletonGain f / (ε : ℝ)) =
        (b : ℝ) ^ 2 * maxSingletonGain f := by
      dsimp only [δ₀]; field_simp [hεR.ne']
    linarith
  let oracle : (ι → ℝ) → (ι → ℝ) → Finset V := subMaxOracle f groups b (ε : ℝ)
  have horacle_mem : ∀ z u, oracle z u ∈ feasibleSets V b := fun z u ↦
    subMaxApprox_mem_feasibleSets hf groups z u hT_pos
  have horacle_approx : ∀ z u, (∀ t, 0 ≤ z t) → (∀ t, 0 ≤ u t) → ∀ S ∈ feasibleSets V b,
      (1 - Real.exp (-1)) * f S + ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t) - δ₀ ≤
        subMaxObjective f groups z u (oracle z u) := fun z u _ _ S hS ↦ by
    have h1 := subMaxApprox_guarantee hf hmono hf0 groups z u hT_pos hS
    change (1 - Real.exp (-1)) * f S + ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t) - δ₀ ≤
      subMaxObjective f groups z u (subMaxApprox f groups z u b T)
    linarith
  obtain ⟨hF'sub, hF'card, x, hxPoly, hxP0, hval⟩ :=
    theorem_2_oracle hf hmono hf0 hx oracle hδ₀ horacle_mem horacle_approx hηQ
  refine ⟨hF'sub, hF'card, x, hxPoly, hxP0, ?_⟩
  have hε_split : δ₀ + 2 * η = (ε : ℝ) := by
    dsimp only [δ₀, η, ηQ]
    push_cast
    ring
  linarith

private theorem factorial_le_two_pow_sq (n : ℕ) : Nat.factorial n ≤ 2 ^ (n * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self (n := k + 1)).le
    have hpow : 2 ^ (k + 1) * 2 ^ (k * k) ≤ 2 ^ ((k + 1) * (k + 1)) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    calc Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
      _ ≤ 2 ^ (k + 1) * 2 ^ (k * k) := Nat.mul_le_mul hk ih
      _ ≤ 2 ^ ((k + 1) * (k + 1)) := hpow

private theorem abs_ratCast_le_natAbs (q : ℚ) : |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
  rw [Rat.cast_def, abs_div]
  have hden : (1 : ℝ) ≤ |(q.den : ℝ)| := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast q.pos
  calc |(q.num : ℝ)| / |(q.den : ℝ)| ≤ |(q.num : ℝ)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden
    _ = (q.num.natAbs : ℝ) := by rw [div_one, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private theorem rat_inv_le_den {q : ℚ} (hq : 0 < q) : 1 / (q : ℝ) ≤ (q.den : ℝ) := by
  have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq
  have hnum_ge1 : (1 : ℝ) ≤ (q.num : ℝ) := by exact_mod_cast hnum_pos
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  rw [Rat.cast_def, one_div_div]
  exact div_le_self hden_pos.le hnum_ge1

omit [DecidableEq V] in
/-- **Complexity bounds for Theorem 3 (`main.tex:413-416`)**:
when the rational inputs `(fQ, αQ, βQ, ε)`, `b`, and `|V|` have bit-length at most `L`,
the binary-search depth `N_bs` is linear in `L` and the Ellipsoid iteration bound `K` (hence
the support size `F'.card ≤ K` in `theorem_2`) is explicitly polynomial in `m = |ι|` and `L`
(completely independent of `|\mathcal{F}|`), while the `SubMax` step count `T = subMaxStepCount`
is polynomial in `(|V|, b, maxSingletonGain f, 1/ε)` (bounded by `2 b^2 |V| · 2^(2L) + 2` in
bit-length `L`, i.e., pseudo-polynomial in `L`). -/
theorem theorem_2_poly_bound {fQ : Finset V → ℚ} {αQ βQ : ι → ℚ} {b L : ℕ}
    (hf0 : 0 ≤ (fQ ∅ : ℝ)) {ε : ℚ} (hε : 0 < ε)
    (hb : b ≤ 2 ^ L) (hn : Fintype.card V ≤ 2 ^ L)
    (hf_num : ∀ S : Finset V, (fQ S).num.natAbs ≤ 2 ^ L)
    (hf_den : ∀ S ∈ feasibleSets V b, (fQ S).den ≤ 2 ^ L)
    (hα_num : ∀ t, (αQ t).num.natAbs ≤ 2 ^ L) (hα_den : ∀ t, (αQ t).den ≤ 2 ^ L)
    (hβ_num : ∀ t, (βQ t).num.natAbs ≤ 2 ^ L) (hβ_den : ∀ t, (βQ t).den ≤ 2 ^ L)
    (hε_num : ε.num.natAbs ≤ 2 ^ L) (hε_den : ε.den ≤ 2 ^ L) :
    let f : Finset V → ℝ := fun S ↦ (fQ S : ℝ)
    let lo₀ : ℤ := -(⌈(ε : ℝ) / 2⌉₊ : ℤ) - 1
    let hi₀ : ℤ :=
      (⌈(b : ℝ) * maxSingletonGain f + f ∅ + ((ε / 4 : ℚ) : ℝ)⌉₊ : ℤ) + 1
    let N_bs : ℕ := binarySearchSteps lo₀ hi₀ ((ε / 4 : ℚ) : ℝ)
    let ρ : ℝ :=
      ((ε / 4 : ℚ) : ℝ) / slackScale (fun t ↦ (αQ t : ℝ)) (fun t ↦ (βQ t : ℝ)) b
    let R : ℝ :=
      (dualVertexRadius fQ αQ βQ b N_bs (max lo₀.natAbs hi₀.natAbs) (ε / 4) : ℝ) +
        ((Fintype.card ι : ℝ) * (b : ℝ) + 1) * ρ + 1
    let K : ℕ := ellipsoidIterCount (Fintype.card (DualIdx ι)) R ρ
    let T : ℕ := subMaxStepCount f b (ε : ℝ)
    let m : ℕ := Fintype.card ι
    let d : ℕ := 2 * m + 1
    let P : ℕ := d ^ 2 + d * (2 * m * L + 8 * L + 12) + m + 2 * L + 2
    let Q : ℕ := 2 * m + 2 * L + 4
    N_bs ≤ 4 * L + 6 ∧
      K ≤ 2 * (d + 1) * d * (P + Q + d + 2) + 2 ∧
      T ≤ 2 * b ^ 2 * Fintype.card V * 2 ^ (2 * L) + 2 := by
  intro f lo₀ hi₀ N_bs ρ R K T m d P Q
  set α : ι → ℝ := fun t ↦ (αQ t : ℝ)
  set β : ι → ℝ := fun t ↦ (βQ t : ℝ)
  set ηQ : ℚ := ε / 4
  set η : ℝ := (ηQ : ℝ)
  set δ₀ : ℝ := (ε : ℝ) / 2
  set Mf : ℝ := (b : ℝ) * maxSingletonGain f + f ∅
  set L_max : ℕ := max lo₀.natAbs hi₀.natAbs
  set R₀ : ℝ := (dualVertexRadius fQ αQ βQ b N_bs L_max ηQ : ℝ)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
  have hf_le_pow : ∀ S : Finset V, (f S : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := fun S ↦ by
    have h1 := (le_abs_self (f S)).trans (abs_ratCast_le_natAbs (fQ S))
    have h2 : ((fQ S).num.natAbs : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hf_num S
    exact h1.trans h2
  have hmaxGain_le : maxSingletonGain f ≤ (Fintype.card V : ℝ) * ((2 ^ L : ℕ) : ℝ) := by
    rw [maxSingletonGain_eq]
    calc ∑ i : V, max 0 (f {i} - f ∅)
        ≤ ∑ _i : V, ((2 ^ L : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ max_le (by positivity) ?_
          linarith [hf_le_pow {i}, hf0]
      _ = (Fintype.card V : ℝ) * ((2 ^ L : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmaxGain_pow : maxSingletonGain f ≤ ((2 ^ (2 * L) : ℕ) : ℝ) := by
    have hnR : (Fintype.card V : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hn
    have h1 : (Fintype.card V : ℝ) * ((2 ^ L : ℕ) : ℝ) ≤
        ((2 ^ L : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hnR (by positivity)
    have h2 : ((2 ^ L : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) = ((2 ^ (2 * L) : ℕ) : ℝ) := by
      push_cast; rw [← pow_add, two_mul]
    exact hmaxGain_le.trans (h1.trans_eq h2)
  have hMf_le : Mf ≤ ((2 ^ (3 * L + 1) : ℕ) : ℝ) := by
    have hbR : (b : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hb
    have hpow1 : ((2 ^ L : ℕ) : ℝ) * ((2 ^ (2 * L) : ℕ) : ℝ) =
        ((2 ^ (3 * L) : ℕ) : ℝ) := by
      push_cast; rw [← pow_add]; ring_nf
    have hpow2 : ((2 ^ L : ℕ) : ℝ) ≤ ((2 ^ (3 * L) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    have hpow3 : ((2 ^ (3 * L) : ℕ) : ℝ) + ((2 ^ (3 * L) : ℕ) : ℝ) =
        ((2 ^ (3 * L + 1) : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; ring
    calc Mf = (b : ℝ) * maxSingletonGain f + f ∅ := rfl
      _ ≤ ((2 ^ L : ℕ) : ℝ) * ((2 ^ (2 * L) : ℕ) : ℝ) + ((2 ^ L : ℕ) : ℝ) := by
          gcongr
          · exact maxSingletonGain_nonneg f
          · exact hf_le_pow ∅
      _ ≤ ((2 ^ (3 * L) : ℕ) : ℝ) + ((2 ^ (3 * L) : ℕ) : ℝ) := by linarith [hpow1, hpow2]
      _ = ((2 ^ (3 * L + 1) : ℕ) : ℝ) := hpow3
  have hε_le : (ε : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
    have h1 := (le_abs_self (ε : ℝ)).trans (abs_ratCast_le_natAbs ε)
    have h2 : (ε.num.natAbs : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hε_num
    exact h1.trans h2
  have hδ₀_le : δ₀ ≤ ((2 ^ L : ℕ) : ℝ) := by
    dsimp only [δ₀]; linarith
  have hη_le : η ≤ ((2 ^ L : ℕ) : ℝ) := by
    have hη_eq : η = (ε : ℝ) / 4 := by dsimp only [η, ηQ]; push_cast; ring
    rw [hη_eq]; linarith
  have hη_inv : 1 / η ≤ ((2 ^ (L + 2) : ℕ) : ℝ) := by
    have hη_eq : η = (ε : ℝ) / 4 := by dsimp only [η, ηQ]; push_cast; ring
    have h1 : 1 / η = 4 * (1 / (ε : ℝ)) := by rw [hη_eq]; ring
    have h2 : 1 / (ε : ℝ) ≤ (ε.den : ℝ) := rat_inv_le_den hε
    have h3 : (ε.den : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hε_den
    rw [h1]
    calc 4 * (1 / (ε : ℝ)) ≤ 4 * ((2 ^ L : ℕ) : ℝ) := by linarith
      _ = ((2 ^ (L + 2) : ℕ) : ℝ) := by push_cast; rw [pow_add]; ring
  have hceil_δ₀ : ⌈δ₀⌉₊ ≤ 2 ^ L := Nat.ceil_le.mpr hδ₀_le
  have hceil_Mf : ⌈Mf + η⌉₊ ≤ 2 ^ (3 * L + 2) := by
    apply Nat.ceil_le.mpr
    have hpowL : ((2 ^ L : ℕ) : ℝ) ≤ ((2 ^ (3 * L + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : ((2 ^ (3 * L + 1) : ℕ) : ℝ) + ((2 ^ (3 * L + 1) : ℕ) : ℝ) =
        ((2 ^ (3 * L + 2) : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; ring
    linarith [hMf_le, hη_le, hpowL, hpow2]
  have hNbs_le : N_bs ≤ 4 * L + 6 := by
    have hη_pos : 0 < η := Rat.cast_pos.mpr (div_pos hε (by norm_num))
    have hdiff_le : ((hi₀ - lo₀ : ℤ) : ℝ) ≤ ((2 ^ (3 * L + 4) : ℕ) : ℝ) := by
      have h1 : ((hi₀ - lo₀ : ℤ) : ℝ) =
          (⌈Mf + η⌉₊ : ℝ) + (⌈δ₀⌉₊ : ℝ) + 2 := by
        dsimp only [hi₀, lo₀, Mf, η, ηQ, δ₀]; push_cast; ring
      have h2 : (⌈Mf + η⌉₊ : ℕ) + ⌈δ₀⌉₊ + 2 ≤ 2 ^ (3 * L + 4) := by
        have h2a : 2 ^ L ≤ 2 ^ (3 * L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2b : 2 ≤ 2 ^ (3 * L + 2) := by
          have : 2 ≤ 2 ^ 2 := by decide
          exact this.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have h2c : 2 ^ (3 * L + 4) = 4 * 2 ^ (3 * L + 2) := by
          rw [show 3 * L + 4 = (3 * L + 2) + 2 by omega, pow_add]; ring
        omega
      rw [h1]
      exact_mod_cast h2
    have hdiv_le : ((hi₀ - lo₀ : ℤ) : ℝ) / η ≤ ((2 ^ (4 * L + 6) : ℕ) : ℝ) := by
      rw [div_eq_mul_inv, ← one_div]
      calc ((hi₀ - lo₀ : ℤ) : ℝ) * (1 / η)
          ≤ ((2 ^ (3 * L + 4) : ℕ) : ℝ) * ((2 ^ (L + 2) : ℕ) : ℝ) := by
            refine mul_le_mul hdiff_le hη_inv (by positivity) (by positivity)
        _ = ((2 ^ (4 * L + 6) : ℕ) : ℝ) := by
            push_cast; rw [← pow_add]; congr 1; omega
    have hceil_le : ⌈((hi₀ - lo₀ : ℤ) : ℝ) / η⌉₊ ≤ 2 ^ (4 * L + 6) :=
      Nat.ceil_le.mpr hdiv_le
    dsimp only [N_bs, binarySearchSteps, η, ηQ]
    exact (Nat.clog_mono_right 2 hceil_le).trans (by rw [Nat.clog_pow _ _ (by decide)])
  have hLmax_le : L_max ≤ 2 ^ (3 * L + 3) := by
    have hlo_abs : lo₀.natAbs ≤ 2 ^ (3 * L + 3) := by
      have h1 : lo₀.natAbs = ⌈δ₀⌉₊ + 1 := by
        dsimp only [lo₀, δ₀]
        have : (-(⌈(ε : ℝ) / 2⌉₊ : ℤ) - 1) =
            -((⌈(ε : ℝ) / 2⌉₊ + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_neg, Int.natAbs_natCast]
      have h2 : 2 ^ L ≤ 2 ^ (3 * L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 1 ≤ 2 ^ (3 * L + 2) := Nat.one_le_pow _ _ (by decide)
      have h4 : 2 ^ (3 * L + 3) = 2 * 2 ^ (3 * L + 2) := by rw [pow_succ]; ring
      omega
    have hhi_abs : hi₀.natAbs ≤ 2 ^ (3 * L + 3) := by
      have h1 : hi₀.natAbs = ⌈Mf + η⌉₊ + 1 := by
        dsimp only [hi₀, Mf, η, ηQ]
        have :
            ((⌈(b : ℝ) * maxSingletonGain f + f ∅ + ((ε / 4 : ℚ) : ℝ)⌉₊ : ℤ) + 1) =
              ((⌈(b : ℝ) * maxSingletonGain f + f ∅ + ((ε / 4 : ℚ) : ℝ)⌉₊ + 1 : ℕ) :
                ℤ) := by
          push_cast; ring
        rw [this, Int.natAbs_natCast]
      have h3 : 1 ≤ 2 ^ (3 * L + 2) := Nat.one_le_pow _ _ (by decide)
      have h4 : 2 ^ (3 * L + 3) = 2 * 2 ^ (3 * L + 2) := by rw [pow_succ]; ring
      omega
    exact max_le hlo_abs hhi_abs
  have hcross_nat : ηQ.num.natAbs * (4 * ε.den) = ε.num.natAbs * ηQ.den := by
    have hq_eq : (ηQ.num : ℚ) / (ηQ.den : ℚ) = (ε.num : ℚ) / (4 * (ε.den : ℚ)) := by
      rw [Rat.num_div_den ηQ]
      dsimp only [ηQ]
      conv_lhs => rw [← Rat.num_div_den ε]
      ring
    have hden1 : (ηQ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ηQ.den_nz
    have hden2 : (4 * (ε.den : ℚ)) ≠ 0 := by
      have : (ε.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ε.den_nz
      positivity
    have hq_mul : (ηQ.num : ℚ) * (4 * (ε.den : ℚ)) = (ε.num : ℚ) * (ηQ.den : ℚ) :=
      (div_eq_div_iff hden1 hden2).mp hq_eq
    have hz_q : ((ηQ.num * (4 * (ε.den : ℤ)) : ℤ) : ℚ) =
        ((ε.num * (ηQ.den : ℤ) : ℤ) : ℚ) := by
      push_cast; exact hq_mul
    have hz : ηQ.num * (4 * (ε.den : ℤ)) = ε.num * (ηQ.den : ℤ) := Int.cast_injective hz_q
    have hnat := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using hnat
  have hηQ_den : ηQ.den ≤ 2 ^ (L + 2) := by
    have hdvd : ηQ.den ∣ 4 * ε.den := by
      have h1 : ηQ.den ∣ ηQ.num.natAbs * (4 * ε.den) :=
        ⟨ε.num.natAbs, by linarith [hcross_nat]⟩
      exact ηQ.reduced.symm.dvd_of_dvd_mul_left h1
    calc ηQ.den ≤ 4 * ε.den := Nat.le_of_dvd (Nat.mul_pos (by decide) ε.pos) hdvd
      _ ≤ 4 * 2 ^ L := Nat.mul_le_mul_left 4 hε_den
      _ = 2 ^ (L + 2) := by rw [pow_add]; ring
  have hηQ_num : ηQ.num.natAbs ≤ 2 ^ L := by
    have hdvd : ηQ.num.natAbs ∣ ε.num.natAbs := by
      have h1 : ηQ.num.natAbs ∣ ε.num.natAbs * ηQ.den :=
        ⟨4 * ε.den, by linarith [hcross_nat]⟩
      exact ηQ.reduced.dvd_of_dvd_mul_right h1
    have hne : ε.num.natAbs ≠ 0 := by
      intro h0
      have : ε.num = 0 := Int.natAbs_eq_zero.mp h0
      have : (0 : ℤ) < ε.num := Rat.num_pos.mpr hε
      omega
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd).trans hε_num
  have hDαβ_le : quotaDenom αQ βQ ≤ 2 ^ (2 * m * L) := by
    unfold quotaDenom
    calc ∏ t : ι, (αQ t).den * (βQ t).den
        ≤ ∏ _t : ι, (2 ^ L * 2 ^ L) :=
          Finset.prod_le_prod fun t _ ↦ Nat.mul_le_mul (hα_den t) (hβ_den t)
      _ = (2 ^ L * 2 ^ L) ^ m := by rw [Finset.prod_const, Finset.card_univ]
      _ = 2 ^ (2 * m * L) := by
          rw [← pow_add, ← pow_mul]
          congr 1; ring
  have hDobj_le : quotaDenom αQ βQ * 2 ^ N_bs * ηQ.den ≤ 2 ^ (2 * m * L + 5 * L + 8) := by
    calc quotaDenom αQ βQ * 2 ^ N_bs * ηQ.den
        ≤ 2 ^ (2 * m * L) * 2 ^ (4 * L + 6) * 2 ^ (L + 2) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul hDαβ_le
            (Nat.pow_le_pow_right (by decide) hNbs_le)) hηQ_den
      _ = 2 ^ (2 * m * L + 5 * L + 8) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
  have hB_le :
      max (dualRowIntBound fQ αQ βQ b N_bs L_max ηQ) 1 ≤ 2 ^ (2 * m * L + 8 * L + 12) := by
    have hqMax : quotaMaxNum αQ βQ ≤ 2 ^ L := by
      unfold quotaMaxNum
      refine max_le (Finset.sup_le fun t _ ↦ hα_num t) (Finset.sup_le fun t _ ↦ hβ_num t)
    have hfDen : fMaxDen fQ b ≤ 2 ^ L := Finset.sup_le fun S hS ↦ hf_den S hS
    have hfNum : fMaxNum fQ b ≤ 2 ^ L := Finset.sup_le fun S _ ↦ hf_num S
    have hterm1 : quotaDenom αQ βQ * 2 ^ N_bs * ηQ.den * max (quotaMaxNum αQ βQ) 1 ≤
        2 ^ (2 * m * L + 8 * L + 12) := by
      have h1 : max (quotaMaxNum αQ βQ) 1 ≤ 2 ^ L :=
        max_le hqMax (Nat.one_le_pow _ _ (by decide))
      have h2 := Nat.mul_le_mul hDobj_le h1
      rw [← pow_add] at h2
      exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hterm2 : quotaDenom αQ βQ * 2 ^ N_bs * ηQ.den * L_max +
        quotaDenom αQ βQ * 2 ^ N_bs * ηQ.num.natAbs ≤ 2 ^ (2 * m * L + 8 * L + 12) := by
      have hA : quotaDenom αQ βQ * 2 ^ N_bs * ηQ.den * L_max ≤
          2 ^ (2 * m * L + 8 * L + 11) := by
        have h1 := Nat.mul_le_mul hDobj_le hLmax_le
        rw [← pow_add] at h1
        exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hB' :
          quotaDenom αQ βQ * 2 ^ N_bs * ηQ.num.natAbs ≤ 2 ^ (2 * m * L + 8 * L + 11) := by
        have h1 : quotaDenom αQ βQ * 2 ^ N_bs * ηQ.num.natAbs ≤
            2 ^ (2 * m * L) * 2 ^ (4 * L + 6) * 2 ^ L :=
          Nat.mul_le_mul (Nat.mul_le_mul hDαβ_le (Nat.pow_le_pow_right (by decide) hNbs_le))
            hηQ_num
        rw [← pow_add, ← pow_add] at h1
        exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow : 2 ^ (2 * m * L + 8 * L + 12) = 2 * 2 ^ (2 * m * L + 8 * L + 11) := by
        rw [pow_succ]; ring
      omega
    have hterm3 : fMaxDen fQ b * max b 1 ≤ 2 ^ (2 * m * L + 8 * L + 12) := by
      have h1 : max b 1 ≤ 2 ^ L := max_le hb (Nat.one_le_pow _ _ (by decide))
      have h2 := Nat.mul_le_mul hfDen h1
      rw [← pow_add] at h2
      exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hterm4 : fMaxNum fQ b ≤ 2 ^ (2 * m * L + 8 * L + 12) :=
      hfNum.trans (Nat.pow_le_pow_right (by decide) (by omega))
    refine max_le ?_ (Nat.one_le_pow _ _ (by decide))
    unfold dualRowIntBound
    exact max_le (max_le hterm1 hterm2) (max_le hterm3 hterm4)
  have hd_eq : Fintype.card (DualIdx ι) = d := card_dualIdx
  have hR₀_le : R₀ ≤ ((2 ^ (d ^ 2 + d * (2 * m * L + 8 * L + 12)) : ℕ) : ℝ) := by
    have hnat : dualVertexRadius fQ αQ βQ b N_bs L_max ηQ ≤
        2 ^ (d ^ 2 + d * (2 * m * L + 8 * L + 12)) := by
      unfold dualVertexRadius
      rw [hd_eq]
      have h1 : Nat.factorial d ≤ 2 ^ (d * d) := factorial_le_two_pow_sq d
      have h2 : (max (dualRowIntBound fQ αQ βQ b N_bs L_max ηQ) 1) ^ d ≤
          (2 ^ (2 * m * L + 8 * L + 12)) ^ d :=
        Nat.pow_le_pow_left hB_le d
      calc Nat.factorial d * (max (dualRowIntBound fQ αQ βQ b N_bs L_max ηQ) 1) ^ d
          ≤ 2 ^ (d * d) * (2 ^ (2 * m * L + 8 * L + 12)) ^ d := Nat.mul_le_mul h1 h2
        _ = 2 ^ (d ^ 2 + d * (2 * m * L + 8 * L + 12)) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
    dsimp only [R₀]
    exact_mod_cast hnat
  have hR_le : R ≤ (2 : ℝ) ^ P := by
    have hm1 : (m : ℝ) + 1 ≤ ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m))
    have hmb1 : (m : ℝ) * (b : ℝ) + 1 ≤ ((2 ^ (m + L) : ℕ) : ℝ) := by
      have hbR : (b : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hb
      have h1L : (1 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow L 2 (by decide)
      calc (m : ℝ) * (b : ℝ) + 1
          ≤ (m : ℝ) * ((2 ^ L : ℕ) : ℝ) + ((2 ^ L : ℕ) : ℝ) := by nlinarith
        _ = ((m : ℝ) + 1) * ((2 ^ L : ℕ) : ℝ) := by ring
        _ ≤ ((2 ^ m : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hm1 (by positivity)
        _ = ((2 ^ (m + L) : ℕ) : ℝ) := by push_cast; rw [← pow_add]
    have hρ_le : ρ ≤ ((2 ^ L : ℕ) : ℝ) := by
      have hs1 : 1 ≤ slackScale α β b := slackScale_ge_one α β b
      exact (div_le_self (Rat.cast_nonneg.mpr (div_pos hε (by norm_num)).le) hs1).trans hη_le
    have hmid : ((m : ℝ) * (b : ℝ) + 1) * ρ ≤ ((2 ^ (m + 2 * L) : ℕ) : ℝ) := by
      calc ((m : ℝ) * (b : ℝ) + 1) * ρ
          ≤ ((2 ^ (m + L) : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) :=
            mul_le_mul hmb1 hρ_le (div_nonneg (Rat.cast_pos.mpr (div_pos hε (by norm_num))).le
              (slackScale_pos α β b).le) (by positivity)
        _ = ((2 ^ (m + 2 * L) : ℕ) : ℝ) := by push_cast; rw [← pow_add]; congr 1; omega
    have hP1 : ((2 ^ (d ^ 2 + d * (2 * m * L + 8 * L + 12)) : ℕ) : ℝ) ≤
        ((2 ^ (P - 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by dsimp only [P]; omega)
    have hP2 : ((2 ^ (m + 2 * L) : ℕ) : ℝ) ≤ ((2 ^ (P - 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by dsimp only [P]; omega)
    have hP3 : (1 : ℝ) ≤ ((2 ^ (P - 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow (P - 2) 2 (by decide)
    have hPsum : ((2 ^ (P - 2) : ℕ) : ℝ) + ((2 ^ (P - 2) : ℕ) : ℝ) +
        ((2 ^ (P - 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ P := by
      have hPge : 2 ≤ P := by dsimp only [P]; omega
      have hpow : (2 : ℝ) ^ P = 4 * ((2 ^ (P - 2) : ℕ) : ℝ) := by
        conv_lhs => rw [show P = (P - 2) + 2 by omega, pow_add]
        push_cast; ring
      linarith [hP3]
    dsimp only [R]
    change R₀ + ((m : ℝ) * (b : ℝ) + 1) * ρ + 1 ≤ (2 : ℝ) ^ P
    linarith
  have hρ_inv_le : 1 / ρ ≤ (2 : ℝ) ^ Q := by
    have hη_pos : 0 < η := Rat.cast_pos.mpr (div_pos hε (by norm_num))
    have hslack_le : slackScale α β b ≤ ((2 ^ (2 * m + L + 2) : ℕ) : ℝ) := by
      have hβ_le : ∑ t : ι, max (β t) 0 ≤ (m : ℝ) * ((2 ^ L : ℕ) : ℝ) := by
        calc ∑ t : ι, max (β t) 0
            ≤ ∑ _t : ι, ((2 ^ L : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun t _ ↦ max_le ?_ (by positivity)
              have h1 := (le_abs_self (β t)).trans (abs_ratCast_le_natAbs (βQ t))
              have h2 : ((βQ t).num.natAbs : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
                exact_mod_cast hβ_num t
              exact h1.trans h2
          _ = (m : ℝ) * ((2 ^ L : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hα_le : ∑ t : ι, max (-α t) 0 ≤ (m : ℝ) * ((2 ^ L : ℕ) : ℝ) := by
        calc ∑ t : ι, max (-α t) 0
            ≤ ∑ _t : ι, ((2 ^ L : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun t _ ↦ max_le ?_ (by positivity)
              have h1 := (neg_le_abs (α t)).trans (abs_ratCast_le_natAbs (αQ t))
              have h2 : ((αQ t).num.natAbs : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
                exact_mod_cast hα_num t
              exact h1.trans h2
          _ = (m : ℝ) * ((2 ^ L : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hbR : (b : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hb
      have h1L : (1 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow L 2 (by decide)
      have hm4 : (3 * m + 1 : ℕ) ≤ 2 ^ (2 * m + 2) := by
        have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
        have h2 : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by rw [pow_add]; ring
        omega
      have hmb_le : (m : ℝ) * (b : ℝ) ≤ (m : ℝ) * ((2 ^ L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hbR (Nat.cast_nonneg _)
      calc slackScale α β b
          = 1 + (m : ℝ) * (b : ℝ) + (∑ t : ι, max (β t) 0) +
              (∑ t : ι, max (-α t) 0) := slackScale_eq α β b
        _ ≤ ((2 ^ L : ℕ) : ℝ) + 3 * (m : ℝ) * ((2 ^ L : ℕ) : ℝ) := by linarith
        _ = ((3 * m + 1 : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((2 ^ (2 * m + 2) : ℕ) : ℝ) * ((2 ^ L : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hm4) (by positivity)
        _ = ((2 ^ (2 * m + L + 2) : ℕ) : ℝ) := by push_cast; rw [← pow_add]; congr 1; omega
    have h1ρ : 1 / ρ = slackScale α β b * (1 / η) := by
      dsimp only [ρ]; rw [one_div_div, div_eq_mul_inv, one_div]
    rw [h1ρ]
    calc slackScale α β b * (1 / η)
        ≤ ((2 ^ (2 * m + L + 2) : ℕ) : ℝ) * ((2 ^ (L + 2) : ℕ) : ℝ) :=
          mul_le_mul hslack_le hη_inv (by positivity) (by positivity)
      _ = (2 : ℝ) ^ Q := by push_cast; rw [← pow_add]; congr 1; dsimp only [Q]; omega
  have hK_le : K ≤ 2 * (d + 1) * d * (P + Q + d + 2) + 2 := by
    have hd1 : 1 ≤ d := by dsimp only [d]; omega
    have hR_pos : 0 < R := by
      have h1 : 0 ≤ R₀ := Nat.cast_nonneg _
      have h2 : 0 ≤ ((m : ℝ) * (b : ℝ) + 1) * ρ :=
        mul_nonneg (by positivity) (div_pos (Rat.cast_pos.mpr (div_pos hε (by norm_num)))
          (slackScale_pos α β b)).le
      dsimp only [R]; linarith
    have hρ_pos : 0 < ρ :=
      div_pos (Rat.cast_pos.mpr (div_pos hε (by norm_num))) (slackScale_pos α β b)
    dsimp only [K]
    rw [hd_eq]
    exact ellipsoidIterCount_poly_bound hd1 hR_pos hρ_pos hR_le hρ_inv_le
  have hT_le : T ≤ 2 * b ^ 2 * Fintype.card V * 2 ^ (2 * L) + 2 := by
    have hε_inv : 1 / (ε : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) :=
      (rat_inv_le_den hε).trans (by exact_mod_cast hε_den)
    have harg : 2 * (b : ℝ) ^ 2 * maxSingletonGain f / (ε : ℝ) ≤
        ((2 * b ^ 2 * Fintype.card V * 2 ^ (2 * L) : ℕ) : ℝ) := by
      rw [div_eq_mul_inv, ← one_div]
      calc 2 * (b : ℝ) ^ 2 * maxSingletonGain f * (1 / (ε : ℝ))
          ≤ 2 * (b : ℝ) ^ 2 * ((Fintype.card V : ℝ) * ((2 ^ L : ℕ) : ℝ)) *
              ((2 ^ L : ℕ) : ℝ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hmaxGain_le (by positivity))
              hε_inv (by positivity) (by positivity)
        _ = ((2 * b ^ 2 * Fintype.card V * 2 ^ (2 * L) : ℕ) : ℝ) := by
            rw [two_mul L, pow_add]; push_cast; ring
    have hceil : ⌈2 * (b : ℝ) ^ 2 * maxSingletonGain f / (ε : ℝ)⌉₊ ≤
        2 * b ^ 2 * Fintype.card V * 2 ^ (2 * L) := Nat.ceil_le.mpr harg
    dsimp only [T, subMaxStepCount]
    omega
  exact ⟨hNbs_le, hK_le, hT_le⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 3** on `V = Fin 3` with
**overlapping** groups `V_0 = {0, 1}` and `V_1 = {1, 2}` (so `1 ∈ V_0 ∩ V_1`), budget `b = 1`,
fractional fairness bounds `α = (1/2, 1/2)`, `β = (1/2, 1/2)`, and a non-linear rational monotone
submodular coverage utility. Also proves that no deterministic set of size `≤ 1` can strictly
satisfy **P.0**, whereas the randomized distribution `(1/2) {0} + (1/2) {2}` is strictly feasible
(`main.tex:93, 496`). -/
theorem section4_overlapping_nonvacuity_witness :
    let V0 : Finset (Fin 3) := {0, 1}
    let V1 : Finset (Fin 3) := {1, 2}
    let groups : Fin 2 → Finset (Fin 3) := ![V0, V1]
    let αQ : Fin 2 → ℚ := ![1 / 2, 1 / 2]
    let βQ : Fin 2 → ℚ := ![1 / 2, 1 / 2]
    let cover : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1}, {1, 2}]
    let fQ : Finset (Fin 3) → ℚ := fun S ↦ ((S.biUnion cover).card : ℚ)
    let f : Finset (Fin 3) → ℝ := fun S ↦ (fQ S : ℝ)
    let α : Fin 2 → ℝ := fun t ↦ (αQ t : ℝ)
    let β : Fin 2 → ℝ := fun t ↦ (βQ t : ℝ)
    (groups 0 ∩ groups 1).Nonempty ∧
      IsSubmodular f ∧ Monotone f ∧ 0 ≤ f ∅ ∧
      (∀ S : Finset (Fin 3), ¬ IsFeasibleP0 groups α β 1 (diracDist S)) ∧
      ∃ xStar, IsOptimalP0 f groups α β 1 xStar ∧ 0 < p0Objective f 1 xStar := by
  intro V0 V1 groups αQ βQ cover fQ f α β
  have hoverlap : (groups 0 ∩ groups 1).Nonempty := ⟨1, by decide⟩
  have hf_eq : f = weightedCoverage cover (fun _ ↦ (1 : ℝ)) := by
    ext S
    simp [f, fQ, weightedCoverage]
  have hsub : IsSubmodular f := hf_eq ▸ isSubmodular_weightedCoverage cover fun _ ↦ zero_le_one
  have hmono : Monotone f := hf_eq ▸ monotone_weightedCoverage cover fun _ ↦ zero_le_one
  have hf0 : 0 ≤ f ∅ := by simp [f, fQ]
  have hno_det : ∀ S : Finset (Fin 3), ¬ IsFeasibleP0 groups α β 1 (diracDist S) := by
    intro S hS
    by_cases hcard : S.card ≤ 1
    · have h0 := hS.group_lower 0
      have h1 := hS.group_upper 0
      rw [expectedGroupCount_diracDist hcard] at h0 h1
      have hα0 : α 0 = 1 / 2 := by simp [α, αQ]
      have hβ0 : β 0 = 1 / 2 := by simp [β, βQ]
      rw [hα0] at h0
      rw [hβ0] at h1
      have hEq : ((S ∩ groups 0).card : ℝ) = 1 / 2 := le_antisymm h1 h0
      have hmul : (2 * (S ∩ groups 0).card : ℕ) = 1 := by
        have : ((2 * (S ∩ groups 0).card : ℕ) : ℝ) = (1 : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · have hnot : S ∉ feasibleSets (Fin 3) 1 := fun hmem ↦ hcard (mem_feasibleSets.mp hmem)
      have hzero := hS.support_subset S hnot
      have hone : diracDist S S = 1 := by simp [diracDist_self]
      linarith
  -- Construct feasible randomized distribution `x = (1/2) δ_{0} + (1/2) δ_{2}`.
  let x0 : Finset (Fin 3) → ℝ := fun S ↦
    if S = ({0} : Finset (Fin 3)) then 1 / 2 else if S = ({2} : Finset (Fin 3)) then 1 / 2 else 0
  have hmem0 : ({0} : Finset (Fin 3)) ∈ feasibleSets (Fin 3) 1 := mem_feasibleSets.mpr (by decide)
  have hmem2 : ({2} : Finset (Fin 3)) ∈ feasibleSets (Fin 3) 1 := mem_feasibleSets.mpr (by decide)
  have hne02 : ({0} : Finset (Fin 3)) ≠ {2} := by decide
  have hx0_sum : ∀ g : Finset (Fin 3) → ℝ,
      ∑ S ∈ feasibleSets (Fin 3) 1, x0 S * g S = (1 / 2) * g {0} + (1 / 2) * g {2} := by
    intro g
    have hsub2 : ({({0} : Finset (Fin 3)), {2}} : Finset (Finset (Fin 3))) ⊆
        feasibleSets (Fin 3) 1 := by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub2]
    · rw [Finset.sum_pair hne02]
      simp [x0, hne02.symm]
    · intro S _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [x0, hnot.1, hnot.2]
  have hx0_feas : IsFeasibleP0 groups α β 1 x0 := by
    refine ⟨fun S _ ↦ by dsimp only [x0]; split_ifs <;> norm_num,
      fun S _ ↦ by dsimp only [x0]; split_ifs <;> norm_num,
      fun S hS ↦ by
        have h1 : S ≠ {0} := fun h ↦ hS (h ▸ hmem0)
        have h2 : S ≠ {2} := fun h ↦ hS (h ▸ hmem2)
        simp [x0, h1, h2],
      ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · have h1 := hx0_sum (fun _ ↦ 1)
      simp only [mul_one] at h1
      linarith
    · rw [expectedGroupCount_eq_sum, hx0_sum]
      fin_cases t <;> simp [groups, V0, V1, α, αQ]
    · rw [expectedGroupCount_eq_sum, hx0_sum]
      fin_cases t <;> simp [groups, V0, V1, β, βQ]
  obtain ⟨xStar, hxStar⟩ := exists_optimal_p0 f groups α β 1 ⟨x0, hx0_feas⟩
  have hpos : 0 < p0Objective f 1 xStar := by
    have h1 := hxStar.ge_of_feasible x0 hx0_feas
    rw [p0Objective_eq_sum, hx0_sum] at h1
    have hf0_val : f {0} = 2 := by
      have hc : (cover 0).card = 2 := by decide
      simp [f, fQ, hc]
    have hf2_val : f {2} = 2 := by
      have hc : (cover 2).card = 2 := by decide
      simp [f, fQ, hc]
    linarith
  exact ⟨hoverlap, hsub, hmono, hf0, hno_det, xStar, hxStar, hpos⟩

end Theorem2Section

end Papers.arxiv_2304_04700
