module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azer Akhmedov, "Big Tiles in Hyperbolic
   Groups", arXiv:2309.02607, https://arxiv.org/abs/2309.02607. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_02607/README.md.
-/

public import PaperLib.Combinatorics.IntegerTiling.Defs
public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2309_02607.Permanence

import PaperLib.Combinatorics.IntegerTiling.Basic
import PaperLib.Combinatorics.IntegerTiling.StandardSet
import PaperLib.Combinatorics.IntegerTiling.Tijdeman
import PaperLib.NumberTheory.Cyclotomic.Evaluation
import Mathlib.Analysis.Complex.Norm
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Abelian Tiles, Cyclotomic Conditions, and Coven–Meyerowitz Theory on `ℤ`

This module formalizes Examples 2 and 3 and the Coven–Meyerowitz theory for translational tilings
of $\mathbb{Z}$ from Azer Akhmedov, *"Big tiles in hyperbolic groups"* (`arXiv:2309.02607`),
under standard Lean axioms inside `Papers.arxiv_2309_02607`:

- **Example 2 (Elementary $\mathbb{Z}$-tiles)**: `{0, 1}` tiles $\mathbb{Z}$ (`isAddTile_zero_one`),
  `{0, 1, 3}` does not tile $\mathbb{Z}$ (`not_isAddTile_zero_one_three`), `{0, 1, x}` tiles
  $\mathbb{Z}$ if and only if $x \equiv 2 \pmod{3}$ for $x \notin \{0, 1\}$
  (`isAddTile_zero_one_pair_iff`, `isAddTile_insert_zero_one_iff`), and every finite arithmetic
  progression of length at least `2` and nonzero step tiles $\mathbb{Z}$
  (`isAddTile_arithProg`).
- **Newman's periodicity lemma and $\mathbb{Z}$-to-$\mathbb{Z}/M\mathbb{Z}$ reduction**: every
  additive tiling of $\mathbb{Z}$ by a nonempty finite subset `A : Finset ℤ` has an $M$-periodic
  tiling center set with period $M > \max A - \min A$, reducing `IsAddTile (A : Set ℤ)` to
  cyclic tilings `ZMod.IsTiling` (`exists_periodic_zmod_isTiling_of_isAddTile`).
- **Example 3 and Coven–Meyerowitz theory on $\mathbb{Z}$**: the shifted mask polynomial
  `intTilePoly A`, cyclotomic divisor sets `cyclotomicDivisors A` ($R_A$) and
  `primePowCyclotomicSet A` ($S_A$), conditions `IntSatisfiesT1` and `IntSatisfiesT2`, necessity
  of `(T1)` (`intSatisfiesT1_of_isAddTile`), sufficiency of `(T1) ∧ (T2)`
  (`isAddTile_of_intSatisfiesT1_of_intSatisfiesT2`), prime-cardinality characterizations
  (`isAddTile_prime_card_iff`, `isAddTile_prime_card_iff_exists`), prime-power characterization
  (`isAddTile_primePow_card_iff`), two-prime-factor characterization
  (`isAddTile_of_card_primeFactors_le_two_iff`), full equivalence conditional on
  `ZMod.CovenMeyerowitzConjecture` (`isAddTile_iff_of_covenMeyerowitzConjecture`), and explicit
  counterexamples showing that `(T2)` fails if the pairwise-coprime hypothesis is omitted
  (`counterexample_intTile_four_not_unrestricted_t2`,
  `counterexample_intTile_pair_not_unrestricted_t2`).

Higher-rank boxes and Lee / Cayley balls in $\mathbb{Z}^d$ (Example 4) are formalized in
`Papers.arxiv_2309_02607.HigherRankTiles`.

## Main declarations

- `Papers.arxiv_2309_02607.isAddTile_zero_one`,
  `Papers.arxiv_2309_02607.not_isAddTile_zero_one_three`,
  `Papers.arxiv_2309_02607.isAddTile_zero_one_pair_iff`,
  `Papers.arxiv_2309_02607.isAddTile_insert_zero_one_iff`,
  `Papers.arxiv_2309_02607.isAddTile_arithProg`
- `Papers.arxiv_2309_02607.intTilePoly`, `Papers.arxiv_2309_02607.cyclotomicDivisors`,
  `Papers.arxiv_2309_02607.primePowCyclotomicSet`,
  `Papers.arxiv_2309_02607.IntSatisfiesT1`, `Papers.arxiv_2309_02607.IntSatisfiesT2`
- `Papers.arxiv_2309_02607.exists_periodic_zmod_isTiling_of_isAddTile`,
  `Papers.arxiv_2309_02607.intSatisfiesT1_of_isAddTile`,
  `Papers.arxiv_2309_02607.isAddTile_of_intSatisfiesT1_of_intSatisfiesT2`,
  `Papers.arxiv_2309_02607.isAddTile_prime_card_iff`,
  `Papers.arxiv_2309_02607.isAddTile_prime_card_iff_exists`,
  `Papers.arxiv_2309_02607.isAddTile_primePow_card_iff`,
  `Papers.arxiv_2309_02607.isAddTile_of_card_primeFactors_le_two_iff`,
  `Papers.arxiv_2309_02607.isAddTile_iff_of_covenMeyerowitzConjecture`,
  `Papers.arxiv_2309_02607.counterexample_intTile_four_not_unrestricted_t2`,
  `Papers.arxiv_2309_02607.counterexample_intTile_pair_not_unrestricted_t2`

## Source correspondence

In `Tnew.tex`:
- Lines 89–90 (Example 2): `isAddTile_zero_one`, `not_isAddTile_zero_one_three`,
  `isAddTile_zero_one_pair_iff`, `isAddTile_insert_zero_one_iff`, `isAddTile_arithProg`.
- Lines 94–98 (Example 3 and Newman's prime-power theorem): `intTilePoly`,
  `isAddTile_prime_card_iff`, `isAddTile_prime_card_iff_exists`, `isAddTile_primePow_card_iff`.
- Lines 105–116 (Coven–Meyerowitz conjecture and partial theorems): `cyclotomicDivisors`,
  `primePowCyclotomicSet`, `IntSatisfiesT1`, `IntSatisfiesT2`, `intSatisfiesT1_of_isAddTile`,
  `isAddTile_of_intSatisfiesT1_of_intSatisfiesT2`, `isAddTile_of_card_primeFactors_le_two_iff`,
  `isAddTile_iff_of_covenMeyerowitzConjecture`.

## Formalization Notes

In `Tnew.tex`:
- Line 111 (`(T2)` condition): the source omits the pairwise-coprime condition on
  `x_1, ..., x_n \in S_A` (requiring instead any tuple of elements of `S_A` to multiply into
  `R_A`, or with implicit distinctness). For `A = {0, 1, 2, 3}`, `2` and `4` are distinct elements
  of `S_A` while `2 * 4 = 8 \notin R_A` (`counterexample_intTile_four_not_unrestricted_t2`; also
  `counterexample_intTile_pair_not_unrestricted_t2` for `2 * 2 = 4` on `A = {0, 1}`).
-/

@[expose] public section

open Finset Function Polynomial Set
open scoped Pointwise

namespace Papers.arxiv_2309_02607

/-! ### 1. Mask Polynomial, Cyclotomic Spectrum, and Conditions `(T1)` and `(T2)` on `ℤ` -/

section IntTilePolyAndConditions

/-- The shifted mask polynomial $A(X) = \sum_{a \in A} X^{a - \min A} \in \mathbb{Z}[X]$ of a
finite subset $A \subset \mathbb{Z}$ (with `intTilePoly ∅ = 0`). -/
noncomputable def intTilePoly (A : Finset ℤ) : Polynomial ℤ :=
  if h : A.Nonempty then ∑ a ∈ A, Polynomial.X ^ (a - A.min' h).toNat else 0

theorem intTilePoly_def (A : Finset ℤ) :
    intTilePoly A = if h : A.Nonempty then ∑ a ∈ A, Polynomial.X ^ (a - A.min' h).toNat else 0 :=
  rfl

@[simp, grind =]
theorem intTilePoly_empty : intTilePoly ∅ = 0 := by
  simp [intTilePoly_def]

theorem intTilePoly_eq_sum_of_nonempty {A : Finset ℤ} (hA : A.Nonempty) :
    intTilePoly A = ∑ a ∈ A, Polynomial.X ^ (a - A.min' hA).toNat := by
  rw [intTilePoly_def]
  split_ifs
  rfl

@[simp, grind =]
theorem eval_one_intTilePoly (A : Finset ℤ) : (intTilePoly A).eval 1 = (A.card : ℤ) := by
  by_cases hA : A.Nonempty
  · rw [intTilePoly_eq_sum_of_nonempty hA, Polynomial.eval_finsetSum]
    simp
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hA
    simp

theorem intTilePoly_ne_zero_of_nonempty {A : Finset ℤ} (hA : A.Nonempty) : intTilePoly A ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval 1) h0
  rw [eval_one_intTilePoly, Polynomial.eval_zero] at hev
  have hpos : 0 < A.card := hA.card_pos
  omega

@[simp, grind =]
theorem intTilePoly_vadd (x : ℤ) (A : Finset ℤ) : intTilePoly (x +ᵥ A) = intTilePoly A := by
  by_cases hA : A.Nonempty
  · have hxA : (x +ᵥ A).Nonempty := hA.vadd_finset
    have hmin : (x +ᵥ A).min' hxA = x + A.min' hA := by
      refine le_antisymm ?_ ?_
      · exact Finset.min'_le _ _ (Finset.vadd_mem_vadd_finset (Finset.min'_mem A hA))
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        rcases Finset.mem_vadd_finset.mp hy with ⟨a, ha, rfl⟩
        exact Int.add_le_add_left (Finset.min'_le A a ha) x
    rw [intTilePoly_eq_sum_of_nonempty hxA, intTilePoly_eq_sum_of_nonempty hA, hmin]
    refine Finset.sum_bij (fun y _ ↦ y - x) ?_ ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_vadd_finset.mp hy with ⟨a, ha, rfl⟩
      simpa [vadd_eq_add] using ha
    · intro y₁ _ y₂ _ h
      omega
    · intro a ha
      exact ⟨x + a, Finset.vadd_mem_vadd_finset ha, by simp⟩
    · intro y _
      congr 2
      omega
  · have hxA : ¬ (x +ᵥ A).Nonempty := fun h ↦ hA (by
      obtain ⟨y, hy⟩ := h
      rcases Finset.mem_vadd_finset.mp hy with ⟨a, ha, _⟩
      exact ⟨a, ha⟩)
    rw [intTilePoly_def, dite_eq_right_iff.mpr fun h ↦ absurd h hxA,
      intTilePoly_def, dite_eq_right_iff.mpr fun h ↦ absurd h hA]

/-- The set $R_A = \{d \in \mathbb{N} \mid d > 0 \wedge \Phi_d \mid A(X)\}$ of positive cyclotomic
divisors of `intTilePoly A`. -/
def cyclotomicDivisors (A : Finset ℤ) : Set ℕ :=
  {d : ℕ | 0 < d ∧ Polynomial.cyclotomic d ℤ ∣ intTilePoly A}

theorem cyclotomicDivisors_def (A : Finset ℤ) :
    cyclotomicDivisors A = {d : ℕ | 0 < d ∧ Polynomial.cyclotomic d ℤ ∣ intTilePoly A} :=
  rfl

@[simp, grind =]
theorem mem_cyclotomicDivisors_iff {A : Finset ℤ} {d : ℕ} :
    d ∈ cyclotomicDivisors A ↔ 0 < d ∧ Polynomial.cyclotomic d ℤ ∣ intTilePoly A :=
  Iff.rfl

@[simp, grind =]
theorem cyclotomicDivisors_vadd (x : ℤ) (A : Finset ℤ) :
    cyclotomicDivisors (x +ᵥ A) = cyclotomicDivisors A := by
  simp [cyclotomicDivisors_def]

private lemma cyclotomic_not_dvd_of_natDegree_gt {A : Finset ℤ} (hA : A.Nonempty)
    {d : ℕ} (hgt : (A.max' hA - A.min' hA).toNat < d.totient) :
    ¬ Polynomial.cyclotomic d ℤ ∣ intTilePoly A := by
  intro hdvd
  have hdeg_le : (intTilePoly A).natDegree ≤ (A.max' hA - A.min' hA).toNat := by
    rw [intTilePoly_eq_sum_of_nonempty hA]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun a ha ↦ ?_)
    refine (Polynomial.natDegree_X_pow_le _).trans ?_
    have hle : a ≤ A.max' hA := Finset.le_max' A a ha
    omega
  have hdvd_deg := Polynomial.natDegree_le_of_dvd hdvd (intTilePoly_ne_zero_of_nonempty hA)
  rw [Polynomial.natDegree_cyclotomic] at hdvd_deg
  omega

private lemma cyclotomic_dvd_bound {A : Finset ℤ} (hA : A.Nonempty) {d : ℕ}
    (hd : Polynomial.cyclotomic d ℤ ∣ intTilePoly A) :
    d ≤ 2 * ((A.max' hA - A.min' hA).toNat + 1) ^ 2 + 1 := by
  by_contra! hbig
  set N := (A.max' hA - A.min' hA).toNat
  have hnot_deg : ¬ N < d.totient := fun hlt ↦ cyclotomic_not_dvd_of_natDegree_gt hA hlt hd
  have hle_tot : d.totient ≤ N := not_lt.mp hnot_deg
  have hsq : d ≤ 2 * d.totient ^ 2 := Nat.le_two_mul_totient_sq d
  have h1 : d.totient ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hle_tot 2
  nlinarith

/-- The finite set $S_A = \{s \in \mathbb{N} \mid \mathrm{IsPrimePow}\ s \wedge \Phi_s \mid A(X)\}$
of prime-power cyclotomic divisors of `intTilePoly A` (empty when `A = ∅`). -/
noncomputable def primePowCyclotomicSet (A : Finset ℤ) : Finset ℕ :=
  if h : A.Nonempty then
    @Finset.filter ℕ (fun s ↦ IsPrimePow s ∧ Polynomial.cyclotomic s ℤ ∣ intTilePoly A)
      (Classical.decPred _) (Finset.range (2 * ((A.max' h - A.min' h).toNat + 1) ^ 2 + 2))
  else ∅

theorem primePowCyclotomicSet_def (A : Finset ℤ) :
    primePowCyclotomicSet A =
      if h : A.Nonempty then
        @Finset.filter ℕ (fun s ↦ IsPrimePow s ∧ Polynomial.cyclotomic s ℤ ∣ intTilePoly A)
          (Classical.decPred _) (Finset.range (2 * ((A.max' h - A.min' h).toNat + 1) ^ 2 + 2))
      else ∅ :=
  rfl

@[simp, grind =]
theorem primePowCyclotomicSet_empty : primePowCyclotomicSet ∅ = ∅ := by
  simp [primePowCyclotomicSet_def]

@[simp, grind =]
theorem mem_primePowCyclotomicSet_iff {A : Finset ℤ} (hA : A.Nonempty) {s : ℕ} :
    s ∈ primePowCyclotomicSet A ↔ IsPrimePow s ∧ Polynomial.cyclotomic s ℤ ∣ intTilePoly A := by
  rw [primePowCyclotomicSet_def]
  split_ifs
  rw [@Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨_, hsP, hdvd⟩ ↦ ⟨hsP, hdvd⟩, fun ⟨hsP, hdvd⟩ ↦ ?_⟩
  have hbd := cyclotomic_dvd_bound hA hdvd
  exact ⟨by omega, hsP, hdvd⟩

@[simp, grind =]
theorem primePowCyclotomicSet_vadd (x : ℤ) (A : Finset ℤ) :
    primePowCyclotomicSet (x +ᵥ A) = primePowCyclotomicSet A := by
  by_cases hA : A.Nonempty
  · have hxA : (x +ᵥ A).Nonempty := hA.vadd_finset
    ext s
    simp [mem_primePowCyclotomicSet_iff hxA, mem_primePowCyclotomicSet_iff hA]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hA
    simp

/-- The Coven–Meyerowitz counting condition `(T1)` on $\mathbb{Z}$:
$A(1) = \prod_{s \in S_A} \mathrm{minFac}(s)$. -/
def IntSatisfiesT1 (A : Finset ℤ) : Prop :=
  (intTilePoly A).eval 1 = ∏ s ∈ primePowCyclotomicSet A, (s.minFac : ℤ)

theorem intSatisfiesT1_def (A : Finset ℤ) :
    IntSatisfiesT1 A =
      ((intTilePoly A).eval 1 = ∏ s ∈ primePowCyclotomicSet A, (s.minFac : ℤ)) :=
  rfl

@[grind =]
theorem intSatisfiesT1_iff {A : Finset ℤ} :
    IntSatisfiesT1 A ↔
      (intTilePoly A).eval 1 = ∏ s ∈ primePowCyclotomicSet A, (s.minFac : ℤ) :=
  Iff.rfl

theorem intSatisfiesT1_iff_card (A : Finset ℤ) :
    IntSatisfiesT1 A ↔ A.card = ∏ s ∈ primePowCyclotomicSet A, s.minFac := by
  rw [intSatisfiesT1_iff, eval_one_intTilePoly, ← Nat.cast_prod]
  exact Nat.cast_inj

@[simp, grind =]
theorem intSatisfiesT1_vadd_iff (x : ℤ) (A : Finset ℤ) :
    IntSatisfiesT1 (x +ᵥ A) ↔ IntSatisfiesT1 A := by
  simp [intSatisfiesT1_iff]

/-- The Coven–Meyerowitz prime-power combination condition `(T2)` on $\mathbb{Z}$: for every
nonempty pairwise-coprime subset $S \subseteq S_A$, $\prod_{s \in S} s \in R_A$. -/
def IntSatisfiesT2 (A : Finset ℤ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ primePowCyclotomicSet A → (S : Set ℕ).Pairwise Nat.Coprime →
    S.Nonempty → (∏ s ∈ S, s) ∈ cyclotomicDivisors A

theorem intSatisfiesT2_def (A : Finset ℤ) :
    IntSatisfiesT2 A =
      (∀ S : Finset ℕ, S ⊆ primePowCyclotomicSet A → (S : Set ℕ).Pairwise Nat.Coprime →
        S.Nonempty → (∏ s ∈ S, s) ∈ cyclotomicDivisors A) :=
  rfl

@[grind =]
theorem intSatisfiesT2_iff {A : Finset ℤ} :
    IntSatisfiesT2 A ↔
      ∀ S : Finset ℕ, S ⊆ primePowCyclotomicSet A → (S : Set ℕ).Pairwise Nat.Coprime →
        S.Nonempty → (∏ s ∈ S, s) ∈ cyclotomicDivisors A :=
  Iff.rfl

@[simp, grind =]
theorem intSatisfiesT2_vadd_iff (x : ℤ) (A : Finset ℤ) :
    IntSatisfiesT2 (x +ᵥ A) ↔ IntSatisfiesT2 A := by
  simp [intSatisfiesT2_iff]

end IntTilePolyAndConditions

/-! ### 2. Newman's Periodicity Lemma and Cyclic Reduction -/

section PeriodicityAndCyclicReduction

private lemma exists_unique_shift_of_centerSet {A : Finset ℤ} {C : Set ℤ}
    (hC : IsAddTilingCenterSet (A : Set ℤ) C) (m : ℤ) :
    ∃! a : ℤ, a ∈ A ∧ m - a ∈ C := by
  obtain ⟨hex, huniq⟩ := isAddTilingCenterSet_iff.mp hC
  obtain ⟨c, hc, a, ha, hca⟩ := hex m
  refine ⟨a, ⟨Finset.mem_coe.mp ha, ?_⟩, fun a' ⟨ha', hma'⟩ ↦ ?_⟩
  · have hcm : m - a = c := by omega
    rwa [hcm]
  · exact (huniq hma' (Finset.mem_coe.mpr ha') hc (Finset.mem_coe.mp ha)
      (by omega : (m - a') + a' = c + a)).2

private lemma exists_window_step_forward {A : Finset ℤ} (hA0 : (0 : ℤ) ∈ A)
    {D : ℕ} (hA_sub : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (D : ℤ))
    {C₁ C₂ : Set ℤ} (hC₁ : IsAddTilingCenterSet (A : Set ℤ) C₁)
    (hC₂ : IsAddTilingCenterSet (A : Set ℤ) C₂) {n : ℤ}
    (hwin : ∀ k : ℕ, k < D → (n + (k : ℤ) ∈ C₁ ↔ n + (k : ℤ) ∈ C₂)) :
    n + (D : ℤ) ∈ C₁ ↔ n + (D : ℤ) ∈ C₂ := by
  have hsub : ∀ {S₁ S₂ : Set ℤ}, IsAddTilingCenterSet (A : Set ℤ) S₁ →
      IsAddTilingCenterSet (A : Set ℤ) S₂ →
      (∀ k : ℕ, k < D → (n + (k : ℤ) ∈ S₁ ↔ n + (k : ℤ) ∈ S₂)) →
      n + (D : ℤ) ∈ S₁ → n + (D : ℤ) ∈ S₂ := by
    intro S₁ S₂ hS₁ hS₂ hw hm₁
    obtain ⟨a, ⟨haA, hma⟩, -⟩ := exists_unique_shift_of_centerSet hS₂ (n + (D : ℤ))
    by_cases ha0 : a = 0
    · subst ha0; simpa using hma
    · exfalso
      have hbounds := hA_sub a haA
      set k : ℕ := ((D : ℤ) - a).toNat
      have hk_lt : k < D := by omega
      have hkd : n + (D : ℤ) - a = n + (k : ℤ) := by omega
      have hmem₁ : n + (D : ℤ) - a ∈ S₁ := by
        rw [hkd]
        exact (hw k hk_lt).mpr (hkd ▸ hma)
      have heq := (exists_unique_shift_of_centerSet hS₁ (n + (D : ℤ))).unique
        ⟨haA, hmem₁⟩ ⟨hA0, by simpa using hm₁⟩
      exact ha0 heq
  exact ⟨hsub hC₁ hC₂ hwin, hsub hC₂ hC₁ fun k hk ↦ (hwin k hk).symm⟩

private lemma exists_window_step_backward {A : Finset ℤ}
    {D : ℕ} (hD_mem : (D : ℤ) ∈ A)
    (hA_sub : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (D : ℤ))
    {C₁ C₂ : Set ℤ} (hC₁ : IsAddTilingCenterSet (A : Set ℤ) C₁)
    (hC₂ : IsAddTilingCenterSet (A : Set ℤ) C₂) {n : ℤ}
    (hwin : ∀ k : ℕ, k < D → (n + (k : ℤ) ∈ C₁ ↔ n + (k : ℤ) ∈ C₂)) :
    n - 1 ∈ C₁ ↔ n - 1 ∈ C₂ := by
  have hsub : ∀ {S₁ S₂ : Set ℤ}, IsAddTilingCenterSet (A : Set ℤ) S₁ →
      IsAddTilingCenterSet (A : Set ℤ) S₂ →
      (∀ k : ℕ, k < D → (n + (k : ℤ) ∈ S₁ ↔ n + (k : ℤ) ∈ S₂)) →
      n - 1 ∈ S₁ → n - 1 ∈ S₂ := by
    intro S₁ S₂ hS₁ hS₂ hw hm₁
    have hm' : (n + (D : ℤ) - 1) - (D : ℤ) ∈ S₁ := by ring_nf at hm₁ ⊢; exact hm₁
    obtain ⟨a, ⟨haA, hma⟩, -⟩ := exists_unique_shift_of_centerSet hS₂ (n + (D : ℤ) - 1)
    by_cases haD : a = (D : ℤ)
    · subst haD; ring_nf at hma ⊢; exact hma
    · exfalso
      have hbounds := hA_sub a haA
      set k : ℕ := ((D : ℤ) - 1 - a).toNat
      have hk_lt : k < D := by omega
      have hkd : n + (D : ℤ) - 1 - a = n + (k : ℤ) := by omega
      have hmem₁ : n + (D : ℤ) - 1 - a ∈ S₁ := by
        rw [hkd]
        exact (hw k hk_lt).mpr (hkd ▸ hma)
      have heq := (exists_unique_shift_of_centerSet hS₁ (n + (D : ℤ) - 1)).unique
        ⟨haA, hmem₁⟩ ⟨hD_mem, hm'⟩
      exact haD heq
  exact ⟨hsub hC₁ hC₂ hwin, hsub hC₂ hC₁ fun k hk ↦ (hwin k hk).symm⟩

private lemma window_eq_forall_int {A : Finset ℤ} (hA0 : (0 : ℤ) ∈ A)
    {D : ℕ} (hD_pos : 0 < D) (hD_mem : (D : ℤ) ∈ A)
    (hA_sub : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (D : ℤ))
    {C₁ C₂ : Set ℤ} (hC₁ : IsAddTilingCenterSet (A : Set ℤ) C₁)
    (hC₂ : IsAddTilingCenterSet (A : Set ℤ) C₂) {n₀ : ℤ}
    (hwin : ∀ k : ℕ, k < D → (n₀ + (k : ℤ) ∈ C₁ ↔ n₀ + (k : ℤ) ∈ C₂)) :
    C₁ = C₂ := by
  have hfwd : ∀ t : ℕ, ∀ k : ℕ, k < D →
      (n₀ + (t : ℤ) + (k : ℤ) ∈ C₁ ↔ n₀ + (t : ℤ) + (k : ℤ) ∈ C₂) := by
    intro t
    induction t with
    | zero => simpa using hwin
    | succ t ih =>
      intro k hk
      by_cases hlast : k + 1 < D
      · have h1 := ih (k + 1) hlast
        have heq : n₀ + ((t + 1 : ℕ) : ℤ) + (k : ℤ) = n₀ + (t : ℤ) + ((k + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rwa [heq]
      · have hstep := exists_window_step_forward hA0 hA_sub hC₁ hC₂ ih
        have heq : n₀ + ((t + 1 : ℕ) : ℤ) + (k : ℤ) = n₀ + (t : ℤ) + (D : ℤ) := by
          push_cast; omega
        rwa [heq]
  have hbwd : ∀ t : ℕ, ∀ k : ℕ, k < D →
      (n₀ - (t : ℤ) + (k : ℤ) ∈ C₁ ↔ n₀ - (t : ℤ) + (k : ℤ) ∈ C₂) := by
    intro t
    induction t with
    | zero => simpa using hwin
    | succ t ih =>
      intro k hk
      cases k with
      | zero =>
        have hstep := exists_window_step_backward hD_mem hA_sub hC₁ hC₂ ih
        have heq : n₀ - ((t + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = n₀ - (t : ℤ) - 1 := by
          push_cast; omega
        rwa [heq]
      | succ k' =>
        have h1 := ih k' (by omega)
        have heq : n₀ - ((t + 1 : ℕ) : ℤ) + ((k' + 1 : ℕ) : ℤ) = n₀ - (t : ℤ) + (k' : ℤ) := by
          push_cast; omega
        rwa [heq]
  ext z
  rcases le_or_gt n₀ z with hge | hlt
  · set t : ℕ := (z - n₀).toNat
    have hz : z = n₀ + (t : ℤ) + ((0 : ℕ) : ℤ) := by omega
    rw [hz]
    exact hfwd t 0 hD_pos
  · set t : ℕ := (n₀ - z).toNat
    have hz : z = n₀ - (t : ℤ) + ((0 : ℕ) : ℤ) := by omega
    rw [hz]
    exact hbwd t 0 hD_pos

private lemma exists_same_window_of_fin {D : ℕ} (W : ℕ → Fin D → Bool) :
    ∃ m₁ m₂ : ℕ, m₁ < m₂ ∧ W m₁ = W m₂ := by
  have hnot : ¬ Function.Injective (fun m : Fin (2 ^ D + 1) ↦ W m.1) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hle
    omega
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnot
  have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · exact ⟨i.1, j.1, hlt, hij⟩
  · exact ⟨j.1, i.1, hgt, hij.symm⟩

private lemma centerSet_periodic_of_normalized {A : Finset ℤ} (hA0 : (0 : ℤ) ∈ A)
    {D : ℕ} (hD_pos : 0 < D) (hD_mem : (D : ℤ) ∈ A)
    (hA_sub : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (D : ℤ))
    {C : Set ℤ} (hC : IsAddTilingCenterSet (A : Set ℤ) C) :
    ∃ M : ℕ, D < M ∧ ∀ c : ℤ, c + (M : ℤ) ∈ C ↔ c ∈ C := by
  classical
  let W : ℕ → Fin D → Bool := fun m i ↦ decide ((m : ℤ) + (i.1 : ℤ) ∈ C)
  obtain ⟨m₁, m₂, hlt, hWm⟩ := exists_same_window_of_fin W
  set P : ℕ := m₂ - m₁
  have hP_pos : 0 < P := by omega
  have hC_shift : IsAddTilingCenterSet (A : Set ℤ) ((-((P : ℤ))) +ᵥ C) :=
    hC.vadd_center (-(P : ℤ))
  have hwin : ∀ k : ℕ, k < D →
      ((m₁ : ℤ) + (k : ℤ) ∈ C ↔ (m₁ : ℤ) + (k : ℤ) ∈ (-((P : ℤ))) +ᵥ C) := by
    intro k hk
    have hbool : W m₁ ⟨k, hk⟩ = W m₂ ⟨k, hk⟩ := congrFun hWm ⟨k, hk⟩
    simp only [W, decide_eq_decide] at hbool
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_comm (P : ℤ),
      show (m₁ : ℤ) + (k : ℤ) + (P : ℤ) = (m₂ : ℤ) + (k : ℤ) by omega]
    exact hbool
  have hC_eq : C = (-((P : ℤ))) +ᵥ C :=
    window_eq_forall_int hA0 hD_pos hD_mem hA_sub hC hC_shift hwin
  have hperP : ∀ c : ℤ, c + (P : ℤ) ∈ C ↔ c ∈ C := by
    intro c
    conv_rhs => rw [hC_eq]
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_comm]
  set M : ℕ := (D + 1) * P
  have hM_gt : D < M := by
    calc D < D + 1 := Nat.lt_succ_self D
      _ ≤ (D + 1) * P := Nat.le_mul_of_pos_right _ hP_pos
  refine ⟨M, hM_gt, fun c ↦ ?_⟩
  have hiter : ∀ k : ℕ, ∀ z : ℤ, z + (k : ℤ) * (P : ℤ) ∈ C ↔ z ∈ C := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro z
      have hsplit : z + ((k + 1 : ℕ) : ℤ) * (P : ℤ) = (z + (k : ℤ) * (P : ℤ)) + (P : ℤ) := by
        push_cast; ring
      rw [hsplit, hperP, ih]
  have hM_eq : (M : ℤ) = ((D + 1 : ℕ) : ℤ) * (P : ℤ) := by
    simp [M]
  rw [hM_eq]
  exact hiter (D + 1) c

private lemma injOn_intCast_of_bounds {A : Finset ℤ} {M : ℕ}
    (hbounds : ∀ a ∈ A, 0 ≤ a ∧ a < (M : ℤ)) :
    Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A := by
  intro a₁ ha₁ a₂ ha₂ heq
  have h1 := hbounds a₁ ha₁
  have h2 := hbounds a₂ ha₂
  have h1_eq : (a₁ : ZMod M) = (a₁.toNat : ZMod M) := by
    rw [← Int.cast_natCast, show (a₁.toNat : ℤ) = a₁ by omega]
  have h2_eq : (a₂ : ZMod M) = (a₂.toNat : ZMod M) := by
    rw [← Int.cast_natCast, show (a₂.toNat : ℤ) = a₂ by omega]
  have hv : (a₁.toNat : ZMod M) = (a₂.toNat : ZMod M) := by
    dsimp only at heq
    rw [← h1_eq, ← h2_eq]
    exact heq
  have hv' := congrArg ZMod.val hv
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv'
  omega

private lemma setMaskPoly_image_eq_intTilePoly {A : Finset ℤ} (hA : A.Nonempty)
    (hmin0 : A.min' hA = 0) {M : ℕ} (hM : (A.max' hA).toNat < M) :
    ZMod.setMaskPoly (A.image fun a : ℤ ↦ (a : ZMod M)) = intTilePoly A := by
  have hbounds : ∀ a ∈ A, 0 ≤ a ∧ a < (M : ℤ) := fun a ha ↦ by
    have hmin := hmin0 ▸ Finset.min'_le A a ha
    have hmax := Finset.le_max' A a ha
    exact ⟨hmin, by omega⟩
  rw [ZMod.setMaskPoly_def, Finset.sum_image (injOn_intCast_of_bounds hbounds),
    intTilePoly_eq_sum_of_nonempty hA]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hab := hbounds a ha
  have hval : (a : ZMod M).val = a.toNat := by
    have ha_eq : (a : ZMod M) = (a.toNat : ZMod M) := by
      rw [← Int.cast_natCast, show (a.toNat : ℤ) = a by omega]
    rw [ha_eq, ZMod.val_natCast_of_lt (by omega)]
  rw [hval, hmin0, sub_zero]

private lemma primePowCyclotomicSet_eq_primePowCyclotomicDivisors_of_isTiling
    {A : Finset ℤ} (hA : A.Nonempty) (hmin0 : A.min' hA = 0) {M : ℕ} [NeZero M]
    (hM : (A.max' hA).toNat < M) {B_M : Finset (ZMod M)}
    (htil : ZMod.IsTiling (A.image fun a : ℤ ↦ (a : ZMod M)) B_M) :
    primePowCyclotomicSet A =
      ZMod.primePowCyclotomicDivisors (A.image fun a : ℤ ↦ (a : ZMod M)) := by
  have hpoly := setMaskPoly_image_eq_intTilePoly hA hmin0 hM
  ext s
  rw [mem_primePowCyclotomicSet_iff hA, ZMod.mem_primePowCyclotomicDivisors_iff, hpoly]
  exact ⟨fun ⟨hsP, hdvd⟩ ↦ ⟨htil.dvd_of_isPrimePow_of_cyclotomic_dvd_left hsP
      (hpoly ▸ hdvd), hsP, hdvd⟩,
    fun ⟨_, hsP, hdvd⟩ ↦ ⟨hsP, hdvd⟩⟩

private lemma min'_vadd_neg_min' {A : Finset ℤ} (hA : A.Nonempty) :
    ((-A.min' hA) +ᵥ A).min' hA.vadd_finset = 0 := by
  refine le_antisymm ?_ ?_
  · have hmem : (0 : ℤ) ∈ (-A.min' hA) +ᵥ A := by
      rw [Finset.mem_vadd_finset]
      exact ⟨A.min' hA, Finset.min'_mem A hA, by simp⟩
    exact Finset.min'_le _ 0 hmem
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    rw [Finset.mem_vadd_finset] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    have hmin := Finset.min'_le A a ha
    change 0 ≤ -A.min' hA + a
    omega

/-- **Newman's Periodicity Lemma**: if a finite set `A : Finset ℤ` with `2 ≤ A.card` tiles `ℤ`,
then after shifting `A` to `A₀ := (-A.min' hA) +ᵥ A` (so `min A₀ = 0`), there exist a period
`M > (A₀.max' _).toNat` (`NeZero M`) and a finite complement `B : Finset (ZMod M)` such that
`A₀` embeds injectively into `ZMod M` and `(A₀.image Int.cast) ⊕ B = ZMod M`. -/
theorem exists_periodic_zmod_isTiling_of_isAddTile {A : Finset ℤ} (hcard : 2 ≤ A.card)
    (hTile : IsAddTile (A : Set ℤ)) :
    ∃ (M : ℕ) (_ : NeZero M) (B : Finset (ZMod M)),
      let hA : A.Nonempty := Finset.card_pos.mp (by omega)
      let A₀ : Finset ℤ := (-A.min' hA) +ᵥ A
      (A₀.max' hA.vadd_finset).toNat < M ∧
        Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A₀ ∧
        ZMod.IsTiling (A₀.image fun a : ℤ ↦ (a : ZMod M)) B ∧
        ZMod.setMaskPoly (A₀.image fun a : ℤ ↦ (a : ZMod M)) = intTilePoly A := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let A₀ : Finset ℤ := (-A.min' hA) +ᵥ A
  have hA₀ : A₀.Nonempty := hA.vadd_finset
  have hTile₀ : IsAddTile (A₀ : Set ℤ) := by
    simpa [A₀, Finset.coe_vadd_finset] using hTile.vadd (-A.min' hA)
  have hmin0 : A₀.min' hA₀ = 0 := min'_vadd_neg_min' hA
  have h0A₀ : (0 : ℤ) ∈ A₀ := hmin0 ▸ Finset.min'_mem A₀ hA₀
  have hcard₀ : 2 ≤ A₀.card := by simpa [A₀] using hcard
  have hmax_pos : 0 < A₀.max' hA₀ := by
    by_contra! hle
    have hsub : A₀ ⊆ {0} := fun x hx ↦ by
      have h1 := hmin0 ▸ Finset.min'_le A₀ x hx
      have h2 := Finset.le_max' A₀ x hx
      rw [Finset.mem_singleton]
      omega
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  set D : ℕ := (A₀.max' hA₀).toNat
  have hD_pos : 0 < D := by omega
  have hD_cast : (D : ℤ) = A₀.max' hA₀ := by omega
  have hD_mem : (D : ℤ) ∈ A₀ := hD_cast ▸ Finset.max'_mem A₀ hA₀
  have hA₀_sub : ∀ a ∈ A₀, 0 ≤ a ∧ a ≤ (D : ℤ) := fun a ha ↦
    ⟨hmin0 ▸ Finset.min'_le A₀ a ha, hD_cast ▸ Finset.le_max' A₀ a ha⟩
  obtain ⟨-, -, C, hC⟩ := (isAddTile_def (A₀ : Set ℤ)).mp hTile₀
  obtain ⟨M, hDM, hper⟩ := centerSet_periodic_of_normalized h0A₀ hD_pos hD_mem hA₀_sub hC
  have : NeZero M := ⟨by omega⟩
  have hcomp : AddSubgroup.IsComplement (A₀ : Set ℤ) C :=
    isAddTilingCenterSet_iff_isComplement.mp hC
  obtain ⟨hinj, B, -, htil⟩ := ZMod.exists_isTiling_of_isComplement_periodic hper hcomp
  refine ⟨M, inferInstance, B, hDM, hinj, htil, ?_⟩
  rw [setMaskPoly_image_eq_intTilePoly hA₀ hmin0 hDM, intTilePoly_vadd]

end PeriodicityAndCyclicReduction

/-! ### 3. Coven–Meyerowitz Theorems and Example 3 on `ℤ` -/

section CovenMeyerowitzAndExample3

private lemma two_le_card_of_isAddTile {A : Finset ℤ} (hTile : IsAddTile (A : Set ℤ)) :
    2 ≤ A.card := by
  have h2 := hTile.2.1
  rwa [Set.ncard_coe_finset] at h2

private lemma bounds_of_normalized_shift {A : Finset ℤ} (hA : A.Nonempty)
    {M : ℕ} (hM_gt : (((-A.min' hA) +ᵥ A).max' hA.vadd_finset).toNat < M) :
    ∀ a ∈ (-A.min' hA) +ᵥ A, 0 ≤ a ∧ a < (M : ℤ) := by
  let A₀ : Finset ℤ := (-A.min' hA) +ᵥ A
  have hmin0 : A₀.min' hA.vadd_finset = 0 := min'_vadd_neg_min' hA
  intro a ha
  have h1 := hmin0 ▸ Finset.min'_le A₀ a ha
  have h2 := Finset.le_max' A₀ a ha
  have hmax_nn : 0 ≤ A₀.max' hA.vadd_finset := h1.trans h2
  have hmax_lt : A₀.max' hA.vadd_finset < (M : ℤ) := by
    dsimp [A₀]; omega
  exact ⟨h1, h2.trans_lt hmax_lt⟩

private lemma card_image_normalized_shift {A : Finset ℤ} (hA : A.Nonempty) {M : ℕ}
    (hM_gt : (((-A.min' hA) +ᵥ A).max' hA.vadd_finset).toNat < M) :
    (((-A.min' hA) +ᵥ A).image fun a : ℤ ↦ (a : ZMod M)).card = A.card := by
  rw [Finset.card_image_of_injOn (injOn_intCast_of_bounds (bounds_of_normalized_shift hA hM_gt))]
  simp

private lemma intSatisfiesT2_of_zmod_satisfiesT2 {A : Finset ℤ} (hA : A.Nonempty)
    {M : ℕ} [NeZero M] (hM_gt : (((-A.min' hA) +ᵥ A).max' hA.vadd_finset).toNat < M)
    {B : Finset (ZMod M)}
    (htil : ZMod.IsTiling (((-A.min' hA) +ᵥ A).image fun a : ℤ ↦ (a : ZMod M)) B)
    (hpoly : ZMod.setMaskPoly (((-A.min' hA) +ᵥ A).image fun a : ℤ ↦ (a : ZMod M)) =
      intTilePoly A)
    (hT2_M : ZMod.SatisfiesT2 (((-A.min' hA) +ᵥ A).image fun a : ℤ ↦ (a : ZMod M))) :
    IntSatisfiesT2 A := by
  have hspec := primePowCyclotomicSet_eq_primePowCyclotomicDivisors_of_isTiling
    hA.vadd_finset (min'_vadd_neg_min' hA) hM_gt htil
  rw [intSatisfiesT2_iff]
  intro S hS hcop hne
  have hS' : S ⊆ ZMod.primePowCyclotomicDivisors
      (((-A.min' hA) +ᵥ A).image fun a : ℤ ↦ (a : ZMod M)) := by
    rw [← hspec, primePowCyclotomicSet_vadd]
    exact hS
  have hdvd := ZMod.satisfiesT2_iff.mp hT2_M S hS' hcop hne
  rw [hpoly] at hdvd
  have hprod_pos : 0 < ∏ s ∈ S, s := Finset.prod_pos fun s hs ↦
    (mem_primePowCyclotomicSet_iff hA).mp (hS hs) |>.1.pos
  exact ⟨hprod_pos, hdvd⟩

private lemma isAddTile_iff_isTiling_at_period {A : Finset ℤ} (hcard : 2 ≤ A.card)
    {M : ℕ} [NeZero M] (hA_gt : (((-A.min' (Finset.card_pos.mp (by omega))) +ᵥ A).max'
      (Finset.card_pos.mp (by omega)).vadd_finset).toNat < M)
    {B : Finset (ZMod M)} :
    ZMod.IsTiling (((-A.min' (Finset.card_pos.mp (by omega))) +ᵥ A).image
      fun a : ℤ ↦ (a : ZMod M)) B → IsAddTile (A : Set ℤ) := by
  intro htil
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let A₀ : Finset ℤ := (-A.min' hA) +ᵥ A
  let A_M : Finset (ZMod M) := A₀.image fun a : ℤ ↦ (a : ZMod M)
  have hbounds := bounds_of_normalized_shift hA hA_gt
  have hlift : ZMod.liftToInt A_M = A₀ := by
    ext z
    rw [ZMod.mem_liftToInt_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have hab := hbounds a ha
      have hval : (a : ZMod M).val = a.toNat := by
        have ha_eq : (a : ZMod M) = (a.toNat : ZMod M) := by
          rw [← Int.cast_natCast, show (a.toNat : ℤ) = a by omega]
        rw [ha_eq, ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      simpa [show (a.toNat : ℤ) = a by omega] using ha
    · intro hz
      have hzb := hbounds z hz
      refine ⟨(z : ZMod M), Finset.mem_image_of_mem _ hz, ?_⟩
      have hval : (z : ZMod M).val = z.toNat := by
        have hz_eq : (z : ZMod M) = (z.toNat : ZMod M) := by
          rw [← Int.cast_natCast, show (z.toNat : ℤ) = z by omega]
        rw [hz_eq, ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      omega
  have hcomp : AddSubgroup.IsComplement (A₀ : Set ℤ) (ZMod.periodicComplement M B) := by
    rw [← hlift]
    exact htil.isComplement_liftToInt_periodicComplement
  have hTile₀ : IsAddTile (A₀ : Set ℤ) :=
    ⟨A₀.finite_toSet, by rw [Set.ncard_coe_finset]; simpa [A₀] using hcard,
      ZMod.periodicComplement M B, isAddTilingCenterSet_iff_isComplement.mpr hcomp⟩
  have hshift : (A₀ : Set ℤ) = (-A.min' hA) +ᵥ (A : Set ℤ) := by
    simp [A₀, Finset.coe_vadd_finset]
  rw [hshift, isAddTile_vadd_iff] at hTile₀
  exact hTile₀

/-- **Coven–Meyerowitz `(T1)` necessity on `ℤ`**: every finite additive tile `A : Finset ℤ`
satisfies `(T1)` (`IntSatisfiesT1 A`). -/
theorem intSatisfiesT1_of_isAddTile {A : Finset ℤ} (hTile : IsAddTile (A : Set ℤ)) :
    IntSatisfiesT1 A := by
  have hcard : 2 ≤ A.card := two_le_card_of_isAddTile hTile
  obtain ⟨M, hNe, B, hM_gt, _, htil, _⟩ := exists_periodic_zmod_isTiling_of_isAddTile hcard hTile
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let A_M : Finset (ZMod M) := ((-A.min' hA) +ᵥ A).image fun a : ℤ ↦ (a : ZMod M)
  have hcard_eq : A_M.card = A.card := card_image_normalized_shift hA hM_gt
  have hspec := primePowCyclotomicSet_eq_primePowCyclotomicDivisors_of_isTiling
    hA.vadd_finset (min'_vadd_neg_min' hA) hM_gt htil
  have hT1_M : ZMod.SatisfiesT1 A_M := htil.satisfiesT1_left
  rw [ZMod.satisfiesT1_iff_nat] at hT1_M
  rw [intSatisfiesT1_iff_card, ← hcard_eq, hT1_M, ← primePowCyclotomicSet_vadd (-A.min' hA) A]
  exact Finset.prod_congr (by simpa [A_M] using hspec.symm) fun _ _ ↦ rfl

/-- **Coven–Meyerowitz `(T1) ∧ (T2)` sufficiency on `ℤ`**: if `2 ≤ A.card`, `IntSatisfiesT1 A`,
and `IntSatisfiesT2 A`, then `A` is an additive tile of `ℤ`. -/
theorem isAddTile_of_intSatisfiesT1_of_intSatisfiesT2 {A : Finset ℤ} (hcard : 2 ≤ A.card)
    (hT1 : IntSatisfiesT1 A) (hT2 : IntSatisfiesT2 A) :
    IsAddTile (A : Set ℤ) := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let A₀ : Finset ℤ := (-A.min' hA) +ᵥ A
  set D : ℕ := (A₀.max' hA.vadd_finset).toNat
  set S_A : Finset ℕ := primePowCyclotomicSet A
  have hS_pos : ∀ s ∈ S_A, 0 < s := fun s hs ↦
    (mem_primePowCyclotomicSet_iff hA).mp hs |>.1.pos
  have hP_pos : 0 < ∏ s ∈ S_A, s := Finset.prod_pos hS_pos
  let M : ℕ := (D + 1) * ∏ s ∈ S_A, s
  have hM_pos : 0 < M := Nat.mul_pos (Nat.succ_pos D) hP_pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hDM : D < M := by
    calc D < D + 1 := Nat.lt_succ_self D
      _ ≤ (D + 1) * ∏ s ∈ S_A, s := Nat.le_mul_of_pos_right _ hP_pos
  have hS_dvd_M : ∀ s ∈ S_A, s ∣ M := fun s hs ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hs) (D + 1)
  let A_M : Finset (ZMod M) := A₀.image fun a : ℤ ↦ (a : ZMod M)
  have hpoly : ZMod.setMaskPoly A_M = intTilePoly A := by
    rw [setMaskPoly_image_eq_intTilePoly hA.vadd_finset (min'_vadd_neg_min' hA) hDM,
      intTilePoly_vadd]
  have hcard_eq : A_M.card = A.card := card_image_normalized_shift hA hDM
  have hdiv_eq : ZMod.primePowCyclotomicDivisors A_M = S_A := by
    ext s
    rw [ZMod.mem_primePowCyclotomicDivisors_iff, mem_primePowCyclotomicSet_iff hA, hpoly]
    exact ⟨fun ⟨_, hsP, hdvd⟩ ↦ ⟨hsP, hdvd⟩,
      fun ⟨hsP, hdvd⟩ ↦ ⟨hS_dvd_M s ((mem_primePowCyclotomicSet_iff hA).mpr ⟨hsP, hdvd⟩),
        hsP, hdvd⟩⟩
  have hT1_M : ZMod.SatisfiesT1 A_M := by
    rw [ZMod.satisfiesT1_iff_nat, hcard_eq, hdiv_eq]
    exact (intSatisfiesT1_iff_card A).mp hT1
  have hT2_M : ZMod.SatisfiesT2 A_M := by
    rw [ZMod.satisfiesT2_iff]
    intro S hS hcop hne
    rw [hdiv_eq] at hS
    rw [hpoly]
    exact ((intSatisfiesT2_iff.mp hT2) S hS hcop hne).2
  exact isAddTile_iff_isTiling_at_period hcard hDM
    (ZMod.isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 hT1_M hT2_M)

/-- When `A.card` is a prime power (`IsPrimePow A.card`), `IntSatisfiesT1 A` automatically implies
`IntSatisfiesT2 A`. -/
theorem intSatisfiesT2_of_isPrimePow_card_of_intSatisfiesT1 {A : Finset ℤ}
    (hp : IsPrimePow A.card) (hT1 : IntSatisfiesT1 A) : IntSatisfiesT2 A := by
  have hA : A.Nonempty := Finset.card_pos.mp hp.pos
  obtain ⟨p, k, hp_prime, _, hpk⟩ := (isPrimePow_nat_iff A.card).mp hp
  rw [intSatisfiesT1_iff_card] at hT1
  rw [intSatisfiesT2_iff]
  intro S hS hcop hne
  have hmin_eq : ∀ s ∈ S, s.minFac = p := fun s hs ↦ by
    have hsP := (mem_primePowCyclotomicSet_iff hA).mp (hS hs) |>.1
    have hs_prime : s.minFac.Prime := Nat.minFac_prime hsP.ne_one
    have hs_dvd : s.minFac ∣ p ^ k := by
      rw [hpk, hT1]
      exact Finset.dvd_prod_of_mem _ (hS hs)
    exact ((hp_prime.dvd_iff_eq hs_prime.ne_one).mp (hs_prime.dvd_of_dvd_pow hs_dvd)).symm
  have hsub : (S : Set ℕ).Subsingleton := by
    intro s₁ hs₁ s₂ hs₂
    by_contra hne_s
    have h1 : p ∣ s₁ := hmin_eq s₁ hs₁ ▸ Nat.minFac_dvd s₁
    have h2 : p ∣ s₂ := hmin_eq s₂ hs₂ ▸ Nat.minFac_dvd s₂
    exact hp_prime.not_dvd_one ((hcop hs₁ hs₂ hne_s) ▸ Nat.dvd_gcd h1 h2)
  obtain ⟨s₀, hs₀⟩ := hne
  have hS_eq : S = {s₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hs₀, fun s hs ↦ hsub hs hs₀⟩
  rw [hS_eq, Finset.prod_singleton]
  have hs₀_mem := (mem_primePowCyclotomicSet_iff hA).mp (hS hs₀)
  exact ⟨hs₀_mem.1.pos, hs₀_mem.2⟩

/-- **Newman's prime-power theorem on `ℤ`**: if `A : Finset ℤ` has prime-power cardinality
`IsPrimePow A.card`, then `A` tiles `ℤ` if and only if `IntSatisfiesT1 A`. -/
theorem isAddTile_primePow_card_iff {A : Finset ℤ} (hp : IsPrimePow A.card) :
    IsAddTile (A : Set ℤ) ↔ IntSatisfiesT1 A :=
  ⟨intSatisfiesT1_of_isAddTile, fun hT1 ↦
    isAddTile_of_intSatisfiesT1_of_intSatisfiesT2 hp.two_le hT1
      (intSatisfiesT2_of_isPrimePow_card_of_intSatisfiesT1 hp hT1)⟩

/-- **Example 3 (Prime-cardinality $\mathbb{Z}$-tiles, Newman)**: if `A : Finset ℤ` has prime
cardinality `p = A.card`, then `A` is an additive tile of `ℤ` if and only if there exists
`k ≥ 1` such that `Polynomial.cyclotomic (A.card ^ k) ℤ ∣ intTilePoly A`. -/
theorem isAddTile_prime_card_iff {A : Finset ℤ} (hp : A.card.Prime) :
    IsAddTile (A : Set ℤ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ Polynomial.cyclotomic (A.card ^ k) ℤ ∣ intTilePoly A := by
  have hA : A.Nonempty := Finset.card_pos.mp hp.pos
  rw [isAddTile_primePow_card_iff hp.isPrimePow, intSatisfiesT1_iff_card]
  constructor
  · intro hprod
    have hne : (primePowCyclotomicSet A).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.prod_empty] at hprod
      exact hp.ne_one hprod
    obtain ⟨s, hs⟩ := hne
    have hsP := (mem_primePowCyclotomicSet_iff hA).mp hs |>.1
    have hs_dvd : s.minFac ∣ A.card := by
      rw [hprod]
      exact Finset.dvd_prod_of_mem _ hs
    have hmin_eq : s.minFac = A.card :=
      ((hp.dvd_iff_eq (Nat.minFac_prime hsP.ne_one).ne_one).mp hs_dvd).symm
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hsP
    rw [hq.pow_minFac hk.ne'] at hmin_eq
    subst hmin_eq
    exact ⟨k, hk, (mem_primePowCyclotomicSet_iff hA).mp hs |>.2⟩
  · rintro ⟨k, hk, hdvd⟩
    have hpowP : IsPrimePow (A.card ^ k) := hp.isPrimePow.pow (by omega)
    have hmem : A.card ^ k ∈ primePowCyclotomicSet A :=
      (mem_primePowCyclotomicSet_iff hA).mpr ⟨hpowP, hdvd⟩
    have hsub : primePowCyclotomicSet A = {A.card ^ k} := by
      by_contra hne
      have hne_sub : ((primePowCyclotomicSet A).erase (A.card ^ k)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsub' : primePowCyclotomicSet A ⊆ {A.card ^ k} := fun x hx ↦ by
          by_contra hx_ne
          have hx_in : x ∈ (primePowCyclotomicSet A).erase (A.card ^ k) :=
            Finset.mem_erase.mpr ⟨by simpa using hx_ne, hx⟩
          rw [hemp] at hx_in
          simp at hx_in
        exact hne (hsub'.antisymm (Finset.singleton_subset_iff.mpr hmem))
      obtain ⟨t, ht⟩ := hne_sub
      have ht_mem : t ∈ primePowCyclotomicSet A := Finset.mem_of_mem_erase ht
      have ht_ne : t ≠ A.card ^ k := (Finset.mem_erase.mp ht).1
      have htP := (mem_primePowCyclotomicSet_iff hA).mp ht_mem |>.1
      let Q : Polynomial ℤ :=
        Polynomial.cyclotomic (A.card ^ k) ℤ * Polynomial.cyclotomic t ℤ
      have hprim : Q.IsPrimitive :=
        ((Polynomial.cyclotomic.monic (A.card ^ k) ℤ).mul
          (Polynomial.cyclotomic.monic t ℤ)).isPrimitive
      have hcop : IsCoprime (Polynomial.cyclotomic (A.card ^ k) ℚ) (Polynomial.cyclotomic t ℚ) :=
        Polynomial.cyclotomic.isCoprime_rat ht_ne.symm
      have hdvdQ : Q ∣ intTilePoly A := by
        refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim).mpr ?_
        rw [Polynomial.map_mul, Polynomial.map_cyclotomic, Polynomial.map_cyclotomic]
        have hd1 : Polynomial.cyclotomic (A.card ^ k) ℚ ∣
            Polynomial.map (Int.castRingHom ℚ) (intTilePoly A) := by
          simpa [Polynomial.map_cyclotomic] using Polynomial.map_dvd (Int.castRingHom ℚ) hdvd
        have hd2 : Polynomial.cyclotomic t ℚ ∣
            Polynomial.map (Int.castRingHom ℚ) (intTilePoly A) := by
          simpa [Polynomial.map_cyclotomic] using
            Polynomial.map_dvd (Int.castRingHom ℚ) ((mem_primePowCyclotomicSet_iff hA).mp ht_mem).2
        exact hcop.mul_dvd hd1 hd2
      obtain ⟨R, hR⟩ := hdvdQ
      have hev := congrArg (Polynomial.eval 1) hR
      rw [eval_one_intTilePoly, Polynomial.eval_mul, Polynomial.eval_mul] at hev
      have hev1 : (Polynomial.cyclotomic (A.card ^ k) ℤ).eval 1 = (A.card : ℤ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have : Fact A.card.Prime := ⟨hp⟩
        exact Polynomial.eval_one_cyclotomic_prime_pow (R := ℤ) (p := A.card) m
      have hev2 : 2 ≤ (Polynomial.cyclotomic t ℤ).eval 1 := by
        obtain ⟨q, m, hq, hm, rfl⟩ := (isPrimePow_nat_iff t).mp htP
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        have : Fact q.Prime := ⟨hq⟩
        rw [Polynomial.eval_one_cyclotomic_prime_pow]
        exact_mod_cast hq.two_le
      have hdiv_card : (A.card : ℤ) * (Polynomial.cyclotomic t ℤ).eval 1 ∣ (A.card : ℤ) :=
        ⟨R.eval 1, by rw [hev1] at hev; exact hev⟩
      have hle := Int.le_of_dvd (Nat.cast_pos.mpr hp.pos) hdiv_card
      have hA_pos : (0 : ℤ) < (A.card : ℤ) := Nat.cast_pos.mpr hp.pos
      nlinarith
    rw [hsub, Finset.prod_singleton, hp.pow_minFac (by omega)]

/-- Unconditional-exponent characterization of prime-cardinality $\mathbb{Z}$-tiles: if
`A : Finset ℤ` has prime cardinality, then `A` is an additive tile of `ℤ` if and only if there
exists `k : ℕ` such that `Polynomial.cyclotomic (A.card ^ k) ℤ ∣ intTilePoly A`. -/
theorem isAddTile_prime_card_iff_exists {A : Finset ℤ} (hp : A.card.Prime) :
    IsAddTile (A : Set ℤ) ↔
      ∃ k : ℕ, Polynomial.cyclotomic (A.card ^ k) ℤ ∣ intTilePoly A := by
  refine ⟨fun h ↦ let ⟨k, _, hk⟩ := (isAddTile_prime_card_iff hp).mp h; ⟨k, hk⟩, ?_⟩
  rintro ⟨k, hdvd⟩
  refine (isAddTile_prime_card_iff hp).mpr ⟨k, ?_, hdvd⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exfalso
    obtain ⟨q, hq⟩ := hdvd
    have hev := congrArg (Polynomial.eval 1) hq
    rw [eval_one_intTilePoly, pow_zero, Polynomial.cyclotomic_one, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul] at hev
    exact hp.ne_zero (Int.ofNat.inj hev)
  · omega

/-- **Two-prime-factor Coven–Meyerowitz theorem on `ℤ`**: if `A : Finset ℤ` tiles `ℤ` and
`A.card` has at most two distinct prime factors, then `A` satisfies both `(T1)` and `(T2)`. -/
theorem intSatisfiesT1_and_intSatisfiesT2_of_isAddTile_of_card_primeFactors_le_two
    {A : Finset ℤ} (hTile : IsAddTile (A : Set ℤ)) (hpf : A.card.primeFactors.card ≤ 2) :
    IntSatisfiesT1 A ∧ IntSatisfiesT2 A := by
  have hT1 := intSatisfiesT1_of_isAddTile hTile
  have hcard : 2 ≤ A.card := two_le_card_of_isAddTile hTile
  obtain ⟨M, _, B, hM_gt, _, htil, hpoly⟩ := exists_periodic_zmod_isTiling_of_isAddTile hcard hTile
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hpf' : (((-A.min' hA) +ᵥ A).image fun a : ℤ ↦ (a : ZMod M)).card.primeFactors.card ≤ 2 := by
    rw [card_image_normalized_shift hA hM_gt]
    exact hpf
  exact ⟨hT1, intSatisfiesT2_of_zmod_satisfiesT2 hA hM_gt htil hpoly
    (htil.satisfiesT2_of_card_primeFactors_le_two hpf')⟩

/-- Unconditional two-prime-factor equivalence on `ℤ`: when `2 ≤ A.card` and
`A.card.primeFactors.card ≤ 2`, `A` tiles `ℤ` if and only if `IntSatisfiesT1 A ∧ IntSatisfiesT2 A`.
-/
theorem isAddTile_of_card_primeFactors_le_two_iff {A : Finset ℤ} (hcard : 2 ≤ A.card)
    (hpf : A.card.primeFactors.card ≤ 2) :
    IsAddTile (A : Set ℤ) ↔ IntSatisfiesT1 A ∧ IntSatisfiesT2 A :=
  ⟨fun h ↦ intSatisfiesT1_and_intSatisfiesT2_of_isAddTile_of_card_primeFactors_le_two h hpf,
    fun ⟨hT1, hT2⟩ ↦ isAddTile_of_intSatisfiesT1_of_intSatisfiesT2 hcard hT1 hT2⟩

/-- Conditional full Coven–Meyerowitz characterization on `ℤ`: assuming
`ZMod.CovenMeyerowitzConjecture`, a finite set `A : Finset ℤ` with `2 ≤ A.card` is an additive
tile of `ℤ` if and only if `IntSatisfiesT1 A ∧ IntSatisfiesT2 A`. -/
theorem isAddTile_iff_of_covenMeyerowitzConjecture (hCM : ZMod.CovenMeyerowitzConjecture)
    {A : Finset ℤ} (hcard : 2 ≤ A.card) :
    IsAddTile (A : Set ℤ) ↔ IntSatisfiesT1 A ∧ IntSatisfiesT2 A := by
  refine ⟨fun hTile ↦ ?_,
    fun ⟨hT1, hT2⟩ ↦ isAddTile_of_intSatisfiesT1_of_intSatisfiesT2 hcard hT1 hT2⟩
  refine ⟨intSatisfiesT1_of_isAddTile hTile, ?_⟩
  obtain ⟨M, _, B, hM_gt, _, htil, hpoly⟩ := exists_periodic_zmod_isTiling_of_isAddTile hcard hTile
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  exact intSatisfiesT2_of_zmod_satisfiesT2 hA hM_gt htil hpoly (hCM M _ B htil)

end CovenMeyerowitzAndExample3

/-! ### 4. Example 2: Elementary `ℤ`-Tiles, `{0, 1, x}`, and Finite Arithmetic Progressions -/

section Example2

/-- **Example 2 (base tile)**: `{0, 1}` is an additive tile of `ℤ` (tiled by `2ℤ`). -/
theorem isAddTile_zero_one : IsAddTile ({0, 1} : Set ℤ) := by
  refine ⟨(Set.finite_singleton 1).insert 0, ?_, {c | ∃ k : ℤ, c = 2 * k}, ?_⟩
  · rw [Set.ncard_pair (by decide : (0 : ℤ) ≠ 1)]
  · rw [isAddTilingCenterSet_iff]
    refine ⟨fun a ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
    · obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd a
      · exact ⟨2 * k, ⟨k, rfl⟩, 0, .inl rfl, by omega⟩
      · exact ⟨2 * k, ⟨k, rfl⟩, 1, .inr rfl, by omega⟩
    · obtain ⟨k₁, rfl⟩ := hc₁
      obtain ⟨k₂, rfl⟩ := hc₂
      rcases hf₁ with rfl | rfl <;> rcases hf₂ with rfl | rfl
      · exact ⟨by omega, rfl⟩
      · omega
      · omega
      · exact ⟨by omega, rfl⟩

/-- Every finite arithmetic progression `{a₀ + i • d | 0 ≤ i < n}` in `ℤ` with `2 ≤ n` and
step `d ≠ 0` is an additive tile of `ℤ`. -/
theorem isAddTile_arithProg {n : ℕ} (hn : 2 ≤ n) (a₀ d : ℤ) (hd : d ≠ 0) :
    IsAddTile ((Finset.image (fun i : ℕ ↦ a₀ + (i : ℤ) * d) (Finset.range n) : Finset ℤ) :
      Set ℤ) := by
  let S_int : Finset ℤ := Finset.image (fun i : ℕ ↦ (i : ℤ)) (Finset.range n)
  have hS_inj : Set.InjOn (fun i : ℕ ↦ (i : ℤ)) (Finset.range n) := fun i _ j _ h ↦ by
    exact Int.ofNat.inj h
  have hS_card : S_int.card = n := by
    rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
  have htile_S : IsAddTile (S_int : Set ℤ) := by
    have : NeZero n := ⟨by omega⟩
    let A_n : Finset (ZMod n) := (Finset.range n).image Nat.cast
    have hA_eq : A_n = Finset.univ := by
      ext x
      simp only [A_n, Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
      exact ⟨x.val, x.val_lt, ZMod.natCast_zmod_val x⟩
    have htil_n : ZMod.IsTiling A_n {0} := by
      rw [hA_eq, ZMod.isTiling_iff_existsUnique]
      intro x
      exact ⟨(x, 0), ⟨Finset.mem_product.mpr ⟨Finset.mem_univ x, Finset.mem_singleton_self 0⟩,
        add_zero x⟩, fun ⟨a, b⟩ ⟨hab, hsum⟩ ↦ by
        rcases Finset.mem_product.mp hab with ⟨_, hb⟩
        rw [Finset.mem_singleton] at hb; subst hb; simp only [add_zero] at hsum; subst hsum; rfl⟩
    have hlift_S : ZMod.liftToInt A_n = S_int := by
      ext z
      rw [ZMod.mem_liftToInt_iff]
      simp only [A_n, S_int, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, by rw [ZMod.val_natCast_of_lt hi]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(i : ZMod n), ⟨i, hi, rfl⟩, by rw [ZMod.val_natCast_of_lt hi]⟩
    have hcomp : AddSubgroup.IsComplement (S_int : Set ℤ) (ZMod.periodicComplement n {0}) := by
      rw [← hlift_S]
      exact htil_n.isComplement_liftToInt_periodicComplement
    exact ⟨S_int.finite_toSet, by rw [Set.ncard_coe_finset, hS_card]; exact hn,
      ZMod.periodicComplement n {0}, isAddTilingCenterSet_iff_isComplement.mpr hcomp⟩
  have himg_eq : (Finset.image (fun i : ℕ ↦ a₀ + (i : ℤ) * d) (Finset.range n) : Set ℤ) =
      a₀ +ᵥ ((S_int.image fun k : ℤ ↦ k * d) : Set ℤ) := by
    ext z
    rw [Finset.mem_coe, Finset.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem,
      Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      refine ⟨(i : ℤ), Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩, ?_⟩
      rw [vadd_eq_add]
      ring
    · rintro ⟨k, hk, hkz⟩
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      rw [vadd_eq_add] at hkz
      exact ⟨i, Finset.mem_range.mpr hi, by linarith⟩
  rw [himg_eq, isAddTile_vadd_iff]
  obtain ⟨-, hS2, C, hC⟩ := htile_S
  rw [isAddTilingCenterSet_iff] at hC
  refine ⟨(S_int.image fun k : ℤ ↦ k * d).finite_toSet, ?_,
    {z : ℤ | ∃ c ∈ C, ∃ r : ℤ, 0 ≤ r ∧ r < |d| ∧ z = c * d + r}, ?_⟩
  · rw [Set.ncard_coe_finset, Finset.card_image_of_injOn]
    · rwa [Set.ncard_coe_finset] at hS2
    · intro k₁ _ k₂ _ hk; exact mul_right_cancel₀ hd hk
  · rw [isAddTilingCenterSet_iff]
    refine ⟨fun a ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
    · set q₀ : ℤ := a / |d|
      set r : ℤ := a % |d|
      have hdiv : |d| * q₀ + r = a := Int.mul_ediv_add_emod a |d|
      have hr0 : 0 ≤ r := Int.emod_nonneg a (abs_ne_zero.mpr hd)
      have hr_lt : r < |d| := Int.emod_lt_of_pos a (abs_pos.mpr hd)
      set q : ℤ := if 0 ≤ d then q₀ else -q₀
      have hqd : q * d + r = a := by
        by_cases hdp : 0 ≤ d
        · have habs : |d| = d := abs_of_nonneg hdp
          simp only [q, hdp, ↓reduceIte]; linarith [habs ▸ hdiv]
        · have habs : |d| = -d := abs_of_neg (lt_of_not_ge hdp)
          simp only [q, hdp, ↓reduceIte]; linarith [habs ▸ hdiv]
      obtain ⟨c, hc, k, hk, hck⟩ := hC.1 q
      refine ⟨c * d + r, ⟨c, hc, r, hr0, hr_lt, rfl⟩, k * d,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hk)), ?_⟩
      calc (c * d + r) + k * d = (c + k) * d + r := by ring
        _ = q * d + r := by rw [hck]
        _ = a := hqd
    · rcases hc₁ with ⟨c₁', hc₁', r₁, hr₁0, hr₁_lt, rfl⟩
      rcases hc₂ with ⟨c₂', hc₂', r₂, hr₂0, hr₂_lt, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hf₁) with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hf₂) with ⟨k₂, hk₂, rfl⟩
      have hr_diff : r₁ - r₂ = ((c₂' + k₂) - (c₁' + k₁)) * d := by linarith
      have hr_zero : r₁ = r₂ := by
        by_contra hne
        have h1 : |r₁ - r₂| < |d| := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
        have h2 : |d| ≤ |((c₂' + k₂) - (c₁' + k₁)) * d| := by
          rw [abs_mul]
          have hnz : (c₂' + k₂) - (c₁' + k₁) ≠ 0 :=
            fun hz ↦ hne (by rw [hz, zero_mul] at hr_diff; linarith)
          have h1le : (1 : ℤ) ≤ |(c₂' + k₂) - (c₁' + k₁)| := Int.one_le_abs hnz
          nlinarith [abs_pos.mpr hd]
        rw [← hr_diff] at h2
        omega
      subst hr_zero
      have hsum_ck : c₁' + k₁ = c₂' + k₂ := mul_right_cancel₀ hd (by linarith)
      obtain ⟨rfl, rfl⟩ := hC.2 hc₁' (Finset.mem_coe.mpr hk₁) hc₂' (Finset.mem_coe.mpr hk₂) hsum_ck
      exact ⟨rfl, rfl⟩

private lemma three_pow_eq_three_of_one_add_zeta {ζ : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hprim : IsPrimitiveRoot ζ (3 ^ k)) (h1z : ‖1 + ζ‖ = 1) : k = 1 := by
  have hconj : (1 + ζ) * (1 + starRingEnd ℂ ζ) = 1 := by
    have hnsq := Complex.normSq_eq_norm_sq (1 + ζ)
    rw [h1z, one_pow] at hnsq
    have hmul : ((Complex.normSq (1 + ζ) : ℝ) : ℂ) = 1 := by exact_mod_cast hnsq
    rw [Complex.normSq_eq_conj_mul_self, map_add, map_one, mul_comm] at hmul
    exact hmul
  have hzeta_inv : ζ * starRingEnd ℂ ζ = 1 := by
    have hn : ‖ζ‖ = 1 := hprim.norm'_eq_one (pow_pos (by decide) k).ne'
    have hnsq := Complex.normSq_eq_norm_sq ζ
    rw [hn, one_pow] at hnsq
    have hmul : ((Complex.normSq ζ : ℝ) : ℂ) = 1 := by exact_mod_cast hnsq
    rw [Complex.normSq_eq_conj_mul_self, mul_comm] at hmul
    exact hmul
  have hcub : ζ ^ 3 = 1 := by
    have hquad : ζ ^ 2 + ζ + 1 = 0 := by
      have hmul := congrArg (· * ζ) hconj
      have hmul' : (1 + ζ) * (ζ + (starRingEnd ℂ ζ) * ζ) = ζ := by linear_combination hmul
      have hmul'' : ζ * starRingEnd ℂ ζ = (starRingEnd ℂ ζ) * ζ := mul_comm _ _
      rw [← hmul'', hzeta_inv] at hmul'
      linear_combination hmul'
    have hsub : ζ ^ 3 - 1 = (ζ - 1) * (ζ ^ 2 + ζ + 1) := by ring
    rw [hquad, mul_zero, sub_eq_zero] at hsub
    exact hsub
  have hdvd : 3 ^ k ∣ 3 := hprim.dvd_of_pow_eq_one 3 hcub
  have hle : 3 ^ k ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  have hk_le : k ≤ 1 := by
    by_contra! hgt
    have h9 : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hgt
    omega
  omega

private lemma intTilePoly_zero_one_neg {x : ℤ} (hx : x < 0) :
    intTilePoly ({0, 1, x} : Finset ℤ) =
      1 + Polynomial.X ^ (-x).toNat + Polynomial.X ^ ((-x).toNat + 1) := by
  let A : Finset ℤ := {0, 1, x}
  have hA : A.Nonempty := ⟨0, by simp [A]⟩
  have hmin : A.min' hA = x := by
    refine le_antisymm (Finset.min'_le _ _ (by simp [A])) ?_
    refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> omega
  have h0_not : (0 : ℤ) ∉ ({1, x} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h1_not : (1 : ℤ) ∉ ({x} : Finset ℤ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [intTilePoly_eq_sum_of_nonempty hA, hmin]
  change ∑ a ∈ insert (0 : ℤ) (insert (1 : ℤ) {x}), Polynomial.X ^ (a - x).toNat = _
  rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_singleton]
  have h0 : (0 - x).toNat = (-x).toNat := by omega
  have h1 : (1 - x).toNat = (-x).toNat + 1 := by omega
  have hx0 : (x - x).toNat = 0 := by omega
  rw [h0, h1, hx0, pow_zero]
  ring

private lemma intTilePoly_zero_one_pos {x : ℤ} (hx : 2 ≤ x) :
    intTilePoly ({0, 1, x} : Finset ℤ) = 1 + Polynomial.X + Polynomial.X ^ x.toNat := by
  let A : Finset ℤ := {0, 1, x}
  have hA : A.Nonempty := ⟨0, by simp [A]⟩
  have hmin : A.min' hA = 0 := by
    refine le_antisymm (Finset.min'_le _ _ (by simp [A])) ?_
    refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> omega
  have h0_not : (0 : ℤ) ∉ ({1, x} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h1_not : (1 : ℤ) ∉ ({x} : Finset ℤ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [intTilePoly_eq_sum_of_nonempty hA, hmin]
  change ∑ a ∈ insert (0 : ℤ) (insert (1 : ℤ) {x}), Polynomial.X ^ (a - 0).toNat = _
  rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_singleton]
  simp only [sub_zero, Int.reduceToNat, pow_zero, pow_one]
  ring

/-- **Example 2 (complete classification of `{0, 1, x}`)**: for `x : ℤ` with `x ≠ 0` and
`x ≠ 1`, the 3-element set `{0, 1, x}` is an additive tile of `ℤ` if and only if
`x ≡ 2 [ZMOD 3]`. -/
theorem isAddTile_zero_one_pair_iff {x : ℤ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    IsAddTile ({0, 1, x} : Set ℤ) ↔ x ≡ 2 [ZMOD 3] := by
  let A : Finset ℤ := {0, 1, x}
  have hA_coe : (A : Set ℤ) = {0, 1, x} := by simp [A]
  have hcard : A.card = 3 := by
    have h0_not : (0 : ℤ) ∉ ({1, x} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_pair hx1.symm]
  rw [← hA_coe]
  constructor
  · intro hTile
    obtain ⟨k, hk, hdvd⟩ := (isAddTile_prime_card_iff (by rw [hcard]; decide)).mp hTile
    rw [hcard] at hdvd
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((3 ^ k : ℕ) : ℂ))
    have hprim : IsPrimitiveRoot ζ (3 ^ k) :=
      Complex.isPrimitiveRoot_exp (3 ^ k) (pow_pos (by decide) k).ne'
    have hroot_cyc : Polynomial.IsRoot (Polynomial.cyclotomic (3 ^ k) ℂ) ζ :=
      Polynomial.isRoot_cyclotomic_iff.mpr hprim
    have hdiv_C : Polynomial.cyclotomic (3 ^ k) ℂ ∣
        Polynomial.map (Int.castRingHom ℂ) (intTilePoly A) := by
      simpa [Polynomial.map_cyclotomic] using Polynomial.map_dvd (Int.castRingHom ℂ) hdvd
    have heval0 : (Polynomial.map (Int.castRingHom ℂ) (intTilePoly A)).eval ζ = 0 :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdiv_C hroot_cyc
    have hk1 : k = 1 := by
      rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
      · rw [intTilePoly_zero_one_neg hx_neg] at heval0
        simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_X] at heval0
        have hfac : ζ ^ (-x).toNat * (1 + ζ) = -1 := by
          have : 1 + ζ ^ (-x).toNat + ζ ^ ((-x).toNat + 1) =
              1 + ζ ^ (-x).toNat * (1 + ζ) := by rw [pow_succ]; ring
          linear_combination heval0 - this
        have hnorm : ‖1 + ζ‖ = 1 := by
          have hn1 := congrArg (‖·‖) hfac
          rw [norm_mul, norm_pow, hprim.norm'_eq_one (pow_pos (by decide) k).ne', one_pow,
            one_mul, norm_neg, norm_one] at hn1
          exact hn1
        exact three_pow_eq_three_of_one_add_zeta hk hprim hnorm
      · have hx2 : 2 ≤ x := by omega
        rw [intTilePoly_zero_one_pos hx2] at heval0
        simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_X] at heval0
        have hfac : 1 + ζ = -(ζ ^ x.toNat) := by linear_combination heval0
        have hnorm : ‖1 + ζ‖ = 1 := by
          rw [hfac, norm_neg, norm_pow, hprim.norm'_eq_one (pow_pos (by decide) k).ne', one_pow]
        exact three_pow_eq_three_of_one_add_zeta hk hprim hnorm
    subst hk1
    rw [pow_one] at hdvd
    have hdiv3 : Polynomial.cyclotomic 3 ℂ ∣
        Polynomial.map (Int.castRingHom ℂ) (intTilePoly A) := by
      simpa [Polynomial.map_cyclotomic] using Polynomial.map_dvd (Int.castRingHom ℂ) hdvd
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hω_root : (Polynomial.cyclotomic 3 ℂ).IsRoot ω := Polynomial.isRoot_cyclotomic_iff.mpr hω
    have hev3 : (Polynomial.map (Int.castRingHom ℂ) (intTilePoly A)).eval ω = 0 :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdiv3 hω_root
    have hω2 : 1 + ω + ω ^ 2 = 0 := by
      have hc3 : Polynomial.cyclotomic 3 ℂ = 1 + Polynomial.X + Polynomial.X ^ 2 := by
        rw [Polynomial.cyclotomic_three]; ring
      simpa [Polynomial.IsRoot, hc3] using hω_root
    have hω3 : ω ^ (3 : ℕ) = 1 := hω.pow_eq_one
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · rw [intTilePoly_zero_one_neg hx_neg] at hev3
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] at hev3
      set y : ℕ := (-x).toNat
      have hy_mod : ω ^ y = ω ^ (y % 3) := by
        conv_lhs => rw [← Nat.div_add_mod y 3, pow_add, pow_mul, hω3, one_pow, one_mul]
      have hy1_mod : ω ^ (y + 1) = ω ^ (y % 3 + 1) := by
        rw [pow_succ, hy_mod, ← pow_succ]
      rw [hy_mod, hy1_mod] at hev3
      have hmod_lt : y % 3 < 3 := Nat.mod_lt y (by decide)
      interval_cases hrm : y % 3
      · exfalso
        have : (1 : ℂ) + 1 + ω = 0 := by simpa using hev3
        have hω_eq : ω = -2 := by linear_combination this
        have hn := congrArg (‖·‖) hω_eq
        rw [hω.norm'_eq_one (by decide), show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
          Complex.norm_real] at hn
        norm_num at hn
      · rw [Int.ModEq]
        have hx_eq : x = -(y : ℤ) := by omega
        omega
      · exfalso
        have hsum : (1 : ℂ) + ω ^ 2 + 1 = 0 := by
          simpa [show (2 + 1 : ℕ) = 3 by rfl, hω3] using hev3
        have hω_eq : ω = 1 := by linear_combination -(hsum - hω2)
        have hsq : (1 : ℂ) + 1 + 1 = 0 := by simpa [hω_eq] using hω2
        norm_num at hsq
    · have hx2 : 2 ≤ x := by omega
      rw [intTilePoly_zero_one_pos hx2] at hev3
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] at hev3
      have hx_mod : ω ^ x.toNat = ω ^ (x.toNat % 3) := by
        conv_lhs => rw [← Nat.div_add_mod x.toNat 3, pow_add, pow_mul, hω3, one_pow, one_mul]
      rw [hx_mod] at hev3
      have hmod_lt : x.toNat % 3 < 3 := Nat.mod_lt x.toNat (by decide)
      interval_cases hrm : x.toNat % 3
      · exfalso
        have : (1 : ℂ) + ω + 1 = 0 := by simpa using hev3
        have hω_eq : ω = -2 := by linear_combination this
        have hn := congrArg (‖·‖) hω_eq
        rw [hω.norm'_eq_one (by decide), show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
          Complex.norm_real] at hn
        norm_num at hn
      · exfalso
        have : (1 : ℂ) + ω + ω = 0 := by simpa using hev3
        have hω_eq : ω = -1 / 2 := by linear_combination this / 2
        have hn := congrArg (‖·‖) hω_eq
        rw [hω.norm'_eq_one (by decide), show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
          Complex.norm_real] at hn
        norm_num at hn
      · rw [Int.ModEq]
        have hx_eq : x = (x.toNat : ℤ) := by omega
        omega
  · intro hxmod
    rw [isAddTile_prime_card_iff (by rw [hcard]; decide), hcard]
    refine ⟨1, le_rfl, ?_⟩
    rw [pow_one, Polynomial.cyclotomic_three]
    have hcyc_dvd_sub : ∀ n : ℕ, (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∣
        Polynomial.X ^ (n + 3) - Polynomial.X ^ n := fun n ↦ by
      refine ⟨Polynomial.X ^ n * (Polynomial.X - 1), ?_⟩
      calc (Polynomial.X : Polynomial ℤ) ^ (n + 3) - Polynomial.X ^ n
          = Polynomial.X ^ n * Polynomial.X ^ 3 - Polynomial.X ^ n := by rw [pow_add]
        _ = (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ n * (Polynomial.X - 1)) := by
          ring
    have hcyc_dvd_pow_mod_aux : ∀ a b : ℕ, b ≤ a → a % 3 = b % 3 →
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∣
          Polynomial.X ^ a - Polynomial.X ^ b := by
      intro a b hle hab
      obtain ⟨q, hq⟩ : ∃ q : ℕ, a = b + 3 * q := ⟨(a - b) / 3, by omega⟩
      subst hq
      induction q with
      | zero => simp
      | succ q ih =>
        have hsplit : (Polynomial.X : Polynomial ℤ) ^ (b + 3 * (q + 1)) - Polynomial.X ^ b =
            (Polynomial.X ^ ((b + 3 * q) + 3) - Polynomial.X ^ (b + 3 * q)) +
              (Polynomial.X ^ (b + 3 * q) - Polynomial.X ^ b) := by
          have : b + 3 * (q + 1) = (b + 3 * q) + 3 := by omega
          rw [this]
          ring
        rw [hsplit]
        exact dvd_add (hcyc_dvd_sub (b + 3 * q)) (ih (by omega) (by omega))
    have hcyc_dvd_pow_mod : ∀ a b : ℕ, a % 3 = b % 3 →
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∣
          Polynomial.X ^ a - Polynomial.X ^ b := by
      intro a b hab
      rcases le_total b a with hle | hle
      · exact hcyc_dvd_pow_mod_aux a b hle hab
      · rw [← neg_sub (Polynomial.X ^ b) (Polynomial.X ^ a)]
        exact dvd_neg.mpr (hcyc_dvd_pow_mod_aux b a hle hab.symm)
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · rw [intTilePoly_zero_one_neg hx_neg]
      set y : ℕ := (-x).toNat
      have hy_mod : y % 3 = 1 := by
        rw [Int.ModEq] at hxmod
        have hy_eq : (y : ℤ) = -x := by omega
        omega
      have h1 := hcyc_dvd_pow_mod y 1 (by omega)
      have h2 := hcyc_dvd_pow_mod (y + 1) 2 (by omega)
      have hsum : (1 : Polynomial ℤ) + Polynomial.X ^ y + Polynomial.X ^ (y + 1) =
          (Polynomial.X ^ 2 + Polynomial.X + 1) +
            (Polynomial.X ^ y - Polynomial.X ^ 1) +
              (Polynomial.X ^ (y + 1) - Polynomial.X ^ 2) := by
        ring
      rw [hsum]
      exact dvd_add (dvd_add dvd_rfl h1) h2
    · have hx2 : 2 ≤ x := by omega
      rw [intTilePoly_zero_one_pos hx2]
      have hx_mod : x.toNat % 3 = 2 := by
        rw [Int.ModEq] at hxmod
        have hx_eq : x = (x.toNat : ℤ) := by omega
        omega
      have h2 := hcyc_dvd_pow_mod x.toNat 2 (by omega)
      have hsum : (1 : Polynomial ℤ) + Polynomial.X + Polynomial.X ^ x.toNat =
          (Polynomial.X ^ 2 + Polynomial.X + 1) + (Polynomial.X ^ x.toNat - Polynomial.X ^ 2) := by
        ring
      rw [hsum]
      exact dvd_add dvd_rfl h2

/-- Unconditional version of `isAddTile_zero_one_pair_iff` for all `x : ℤ`:
`{0, 1, x}` is an additive tile of `ℤ` if and only if `x = 0 ∨ x = 1 ∨ x ≡ 2 [ZMOD 3]`. -/
theorem isAddTile_insert_zero_one_iff (x : ℤ) :
    IsAddTile ({0, 1, x} : Set ℤ) ↔ x = 0 ∨ x = 1 ∨ x ≡ 2 [ZMOD 3] := by
  by_cases hx0 : x = 0
  · subst hx0
    have hset : ({0, 1, 0} : Set ℤ) = {0, 1} := by ext z; simp [or_comm]
    rw [hset]
    simp [isAddTile_zero_one]
  · by_cases hx1 : x = 1
    · subst hx1
      have hset : ({0, 1, 1} : Set ℤ) = {0, 1} := by ext z; simp
      rw [hset]
      simp [isAddTile_zero_one]
    · simp only [hx0, hx1, false_or]
      exact isAddTile_zero_one_pair_iff hx0 hx1

/-- **Example 2 (counterexample)**: `{0, 1, 3}` is not an additive tile of `ℤ`. -/
theorem not_isAddTile_zero_one_three : ¬ IsAddTile ({0, 1, 3} : Set ℤ) := by
  rw [isAddTile_zero_one_pair_iff (by decide) (by decide)]
  decide

end Example2

/-! ### 5. Source-Erratum Counterexamples for Unrestricted `(T2)` -/

section CovenMeyerowitzCounterexamples

/-- Source-erratum counterexample (missing pairwise-coprime condition in `(T2)`, distinct elements):
the interval `A = {0, 1, 2, 3}` tiles `ℤ`, yet `2` and `4` are distinct elements of
`primePowCyclotomicSet A` whose product `2 * 4 = 8` does not belong to `cyclotomicDivisors A`. -/
theorem counterexample_intTile_four_not_unrestricted_t2 :
    let A : Finset ℤ := {0, 1, 2, 3}
    IsAddTile (A : Set ℤ) ∧ 2 ∈ primePowCyclotomicSet A ∧ 4 ∈ primePowCyclotomicSet A ∧
      (2 : ℕ) ≠ 4 ∧ 2 * 4 ∉ cyclotomicDivisors A := by
  let A : Finset ℤ := {0, 1, 2, 3}
  have hA_tile : IsAddTile (A : Set ℤ) := by
    have hA_ap : A = Finset.image (fun i : ℕ ↦ (0 : ℤ) + (i : ℤ) * 1) (Finset.range 4) := by
      decide
    rw [hA_ap]
    exact isAddTile_arithProg (by decide) 0 1 (by decide)
  have hA : A.Nonempty := ⟨0, by simp [A]⟩
  have hmin0 : A.min' hA = 0 := by
    refine le_antisymm (Finset.min'_le _ _ (by simp [A])) ?_
    refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> omega
  have hpoly : intTilePoly A = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    rw [intTilePoly_eq_sum_of_nonempty hA, hmin0]
    simp only [sub_zero, A]
    have hdisj1 : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ) := by decide
    have hdisj2 : (1 : ℤ) ∉ ({2, 3} : Finset ℤ) := by decide
    have hdisj3 : (2 : ℤ) ∉ ({3} : Finset ℤ) := by decide
    rw [Finset.sum_insert hdisj1, Finset.sum_insert hdisj2, Finset.sum_insert hdisj3,
      Finset.sum_singleton]
    norm_num
    ring
  have hdvd2 : Polynomial.cyclotomic 2 ℤ ∣ intTilePoly A := by
    rw [hpoly, Polynomial.cyclotomic_two]
    exact ⟨1 + Polynomial.X ^ 2, by ring⟩
  have hdvd4 : Polynomial.cyclotomic 4 ℤ ∣ intTilePoly A := by
    rw [hpoly, show (4 : ℕ) = 2 ^ 2 from rfl,
      Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    exact ⟨1 + Polynomial.X, by simp [Finset.sum_range_succ]; ring⟩
  have h4P : IsPrimePow 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl]
    exact Nat.prime_two.isPrimePow.pow (by decide)
  refine ⟨hA_tile, (mem_primePowCyclotomicSet_iff hA).mpr ⟨Nat.prime_two.isPrimePow, hdvd2⟩,
    (mem_primePowCyclotomicSet_iff hA).mpr ⟨h4P, hdvd4⟩, by decide, ?_⟩
  rintro ⟨-, hdvd8⟩
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd8 (intTilePoly_ne_zero_of_nonempty hA)
  have hpoly_deg : (intTilePoly A).natDegree = 3 := by rw [hpoly]; compute_degree!
  have h8_deg : (Polynomial.cyclotomic 8 ℤ).natDegree = 4 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  rw [hpoly_deg, show 2 * 4 = 8 by decide, h8_deg] at hdeg
  omega

/-- Source-erratum counterexample (missing pairwise-coprime condition in `(T2)` with repeated
factor): `A = {0, 1}` tiles `ℤ` and `2 ∈ primePowCyclotomicSet A`, yet
`2 * 2 ∉ cyclotomicDivisors A`. -/
theorem counterexample_intTile_pair_not_unrestricted_t2 :
    let A : Finset ℤ := {0, 1}
    IsAddTile (A : Set ℤ) ∧ 2 ∈ primePowCyclotomicSet A ∧ 2 * 2 ∉ cyclotomicDivisors A := by
  let A : Finset ℤ := {0, 1}
  have hA_tile : IsAddTile (A : Set ℤ) := by simpa [A] using isAddTile_zero_one
  have hA : A.Nonempty := ⟨0, by simp [A]⟩
  have hmin0 : A.min' hA = 0 := by
    refine le_antisymm (Finset.min'_le _ _ (by simp [A])) ?_
    refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> omega
  have hpoly : intTilePoly A = 1 + Polynomial.X := by
    rw [intTilePoly_eq_sum_of_nonempty hA, hmin0]
    simp only [sub_zero, A]
    rw [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
    simp only [Int.reduceToNat, pow_zero, pow_one]
  have hdvd2 : Polynomial.cyclotomic 2 ℤ ∣ intTilePoly A := by
    rw [hpoly, Polynomial.cyclotomic_two]; exact ⟨1, by ring⟩
  refine ⟨hA_tile, (mem_primePowCyclotomicSet_iff hA).mpr ⟨Nat.prime_two.isPrimePow, hdvd2⟩, ?_⟩
  rintro ⟨-, hdvd4⟩
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd4 (intTilePoly_ne_zero_of_nonempty hA)
  have hpoly_deg : (intTilePoly A).natDegree = 1 := by rw [hpoly]; compute_degree!
  have h4_deg : (Polynomial.cyclotomic 4 ℤ).natDegree = 2 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  rw [hpoly_deg, show 2 * 2 = 4 by decide, h4_deg] at hdeg
  omega

end CovenMeyerowitzCounterexamples

end Papers.arxiv_2309_02607

end
