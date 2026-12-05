module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Davi Castro-Silva, "On the
   Threshold for Szemerédi's Theorem with Random Differences", arXiv:2304.03234 (v2),
   https://arxiv.org/abs/2304.03234v2, DOI: https://doi.org/10.37236/12415. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundational Definitions and Combinatorial Estimates for Random Intersective Sets

Foundational definitions and counting estimates for the threshold of Szemerédi's theorem with
random differences (Briët–Castro-Silva, `arXiv:2304.03234v2`):

1. **Arithmetic progressions and intersectivity**: fixed-difference progression predicates
   (`HasArithProgOfDiff`, `HasNontrivialArithProgOfDiff`), finite-group `(t, ε)`-intersectivity
   (`IsIntersective`, `IsNontrivialIntersective`), and integer interval intersectivity
   (`IsIntIntersective`).
2. **Uniform subset probability and critical size**: uniform `m`-subset probabilities
   (`subsetProbOn`, `subsetProb`), monotonicity on monotone families
   (`subsetProbOn_mono_of_monotone`), the permutation-action sequence-to-subset probability bound
   (`prob_le_subsetProbOn_of_perm_action`, `seqProb_le_subsetProb`), and critical threshold sizes
   (`criticalSize`, `criticalSizeNontrivial`, `criticalSizeInt`).
3. **Normalized progression counts**: sequence and group progression densities
   (`LambdaD`, `LambdaG`) with bounds and the expectation identity `expectation_LambdaD_eq_LambdaG`.
4. **Binomial shift bounds and coprime dilation**: pure-`ℕ` binomial ratio bounds
   (`choose_sub_mul_pow_le`, `choose_mul_pow_le_choose_sub`), `⌊N^{1 - 2/k}⌋` estimates
   (`floor_rpow_one_sub_bounds`), and coprime integer multiplication bijectivity
   (`mul_bijective_of_coprime`).

## Main declarations

* `HasArithProgOfDiff`, `hasArithProgOfDiff_def`, `HasArithProgOfDiff.mono`,
  `HasNontrivialArithProgOfDiff`, `hasNontrivialArithProgOfDiff_def`,
  `HasNontrivialArithProgOfDiff.mono`, `HasNontrivialArithProgOfDiff.to_hasArithProgOfDiff`
* `IsIntersective`, `isIntersective_def`, `IsIntersective.mono`, `isIntersective_univ`,
  `IsNontrivialIntersective`, `isNontrivialIntersective_def`, `IsNontrivialIntersective.mono`,
  `IsNontrivialIntersective.to_isIntersective`,
  `IsIntIntersective`, `isIntIntersective_def`, `IsIntIntersective.mono`
* `subsetProbOn`, `subsetProbOn_def`, `subsetProb`, `subsetProb_def`,
  `subsetProbOn_nonneg`, `subsetProbOn_le_one`, `subsetProbOn_eq_zero_of_lt`,
  `subsetProbOn_eq_one_of_forall`, `subsetProbOn_eq_one_of_univ`, `subsetProb_eq_one_of_univ`,
  `subsetProbOn_mono_of_monotone`, `subsetProb_mono_of_monotone`,
  `prob_le_subsetProbOn_of_perm_action`, `seqProb_le_subsetProb`
* `criticalSize`, `criticalSize_def`, `criticalSize_le_of_subsetProb_ge`,
  `criticalSize_le_card`, `criticalSize_spec`, `subsetProb_lt_half_of_lt_criticalSize`,
  `criticalSizeNontrivial`, `criticalSizeNontrivial_def`,
  `criticalSizeNontrivial_le_of_subsetProb_ge`, `subsetProb_lt_half_of_lt_criticalSizeNontrivial`,
  `criticalSizeInt`, `criticalSizeInt_def`, `criticalSizeInt_le_of_subsetProbOn_ge`,
  `criticalSizeInt_le`, `criticalSizeInt_spec`, `criticalSizeInt_le_of_pos`,
  `subsetProbOn_lt_half_of_lt_criticalSizeInt`
* `LambdaD`, `LambdaD_def`, `LambdaD_nonneg`, `LambdaD_le_one`, `LambdaD_eq_zero_iff`,
  `LambdaG`, `LambdaG_def`, `LambdaG_nonneg`, `LambdaG_le_one`, `expectation_LambdaD_eq_LambdaG`
* `choose_sub_mul_pow_le`, `choose_sub_two_mul_le`, `choose_sub_two_mul_mul_pow_le`,
  `choose_mul_pow_le_choose_sub`, `floor_rpow_one_sub_bounds`, `mul_bijective_of_coprime`

## Source correspondence

* Jop Briët and Davi Castro-Silva, *On the Threshold for Szemerédi's Theorem with Random
  Differences*, `arXiv:2304.03234v2` (`random_szemeredi.tex`): Section 1 (pp. 1–3, lines 209,
  216–228, 266–268) and Section 3 (pp. 8–13, lines 509–523, 683–686, 721, 795, 975).

## Formalization Notes

None in this foundational definitions module; statement discrepancies for small groups and external
concentration inequalities are isolated in companion modules.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2304_03234

/-! ### Arithmetic Progressions and Intersectivity -/

/-- A subset `A` of an additive commutative group `G` contains a `k`-term arithmetic progression
with common difference `d : G` if there exists `x : G` such that `x + ℓ • d ∈ A` for all
`ℓ : Fin k`. -/
def HasArithProgOfDiff {G : Type*} [AddCommGroup G] (k : ℕ) (A : Finset G) (d : G) : Prop :=
  ∃ x : G, ∀ ℓ : Fin k, x + (ℓ : ℕ) • d ∈ A

/-- Definitional unfolding of `HasArithProgOfDiff`. -/
theorem hasArithProgOfDiff_def {G : Type*} [AddCommGroup G] (k : ℕ) (A : Finset G) (d : G) :
    HasArithProgOfDiff k A d ↔ ∃ x : G, ∀ ℓ : Fin k, x + (ℓ : ℕ) • d ∈ A :=
  Iff.rfl

/-- Monotonicity of `HasArithProgOfDiff` in the subset `A`. -/
theorem HasArithProgOfDiff.mono {G : Type*} [AddCommGroup G] {k : ℕ} {A B : Finset G} {d : G}
    (hAB : A ⊆ B) (hA : HasArithProgOfDiff k A d) : HasArithProgOfDiff k B d := by
  rcases hA with ⟨x, hx⟩
  exact ⟨x, fun ℓ ↦ hAB (hx ℓ)⟩

/-- A subset `A` of `G` contains a nontrivial `k`-term arithmetic progression with common
difference `d` if `d ≠ 0` and `HasArithProgOfDiff k A d`. -/
def HasNontrivialArithProgOfDiff {G : Type*} [AddCommGroup G] (k : ℕ) (A : Finset G)
    (d : G) : Prop :=
  d ≠ 0 ∧ HasArithProgOfDiff k A d

/-- Definitional unfolding of `HasNontrivialArithProgOfDiff`. -/
theorem hasNontrivialArithProgOfDiff_def {G : Type*} [AddCommGroup G] (k : ℕ) (A : Finset G)
    (d : G) :
    HasNontrivialArithProgOfDiff k A d ↔ d ≠ 0 ∧ HasArithProgOfDiff k A d :=
  Iff.rfl

/-- Monotonicity of `HasNontrivialArithProgOfDiff` in the subset `A`. -/
theorem HasNontrivialArithProgOfDiff.mono {G : Type*} [AddCommGroup G] {k : ℕ} {A B : Finset G}
    {d : G} (hAB : A ⊆ B) (hA : HasNontrivialArithProgOfDiff k A d) :
    HasNontrivialArithProgOfDiff k B d :=
  ⟨hA.1, hA.2.mono hAB⟩

/-- A nontrivial progression with difference `d` is in particular a progression with difference
`d`. -/
theorem HasNontrivialArithProgOfDiff.to_hasArithProgOfDiff {G : Type*} [AddCommGroup G] {k : ℕ}
    {A : Finset G} {d : G} (h : HasNontrivialArithProgOfDiff k A d) :
    HasArithProgOfDiff k A d :=
  h.2

/-- A subset `S ⊆ G` is `(t, ε)`-intersective if every `A ⊆ G` with `|A| ≥ ε |G|` contains a
`(t + 1)`-term arithmetic progression with common difference in `S` (allowing `d = 0`). -/
def IsIntersective (G : Type*) [AddCommGroup G] [Fintype G] (t : ℕ) (ε : ℝ)
    (S : Finset G) : Prop :=
  ∀ A : Finset G, ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) →
    ∃ d ∈ S, HasArithProgOfDiff (t + 1) A d

/-- Definitional unfolding of `IsIntersective`. -/
theorem isIntersective_def (G : Type*) [AddCommGroup G] [Fintype G] (t : ℕ) (ε : ℝ)
    (S : Finset G) :
    IsIntersective G t ε S ↔
      ∀ A : Finset G, ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) →
        ∃ d ∈ S, HasArithProgOfDiff (t + 1) A d :=
  Iff.rfl

/-- `IsIntersective` is monotone in the difference set `S`. -/
theorem IsIntersective.mono {G : Type*} [AddCommGroup G] [Fintype G] {t : ℕ} {ε : ℝ}
    {S T : Finset G} (hST : S ⊆ T) (hS : IsIntersective G t ε S) : IsIntersective G t ε T := by
  intro A hA
  rcases hS A hA with ⟨d, hd, hAP⟩
  exact ⟨d, hST hd, hAP⟩

/-- For `ε > 0`, `Finset.univ` is `(t, ε)`-intersective in `G` via `d = 0`. -/
theorem isIntersective_univ (G : Type*) [AddCommGroup G] [Fintype G] (t : ℕ) {ε : ℝ}
    (hε : 0 < ε) : IsIntersective G t ε Finset.univ := by
  intro A hA
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hApos : 0 < #A := by
    have hlt : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (mul_pos hε hcard) hA
    exact_mod_cast hlt
  rcases Finset.card_pos.mp hApos with ⟨x, hx⟩
  refine ⟨0, Finset.mem_univ 0, x, fun ℓ ↦ ?_⟩
  simpa using hx

/-- A subset `S ⊆ G` is nontrivially `(t, ε)`-intersective if every `A ⊆ G` with `|A| ≥ ε |G|`
contains a `(t + 1)`-term arithmetic progression with nonzero common difference in `S`. -/
def IsNontrivialIntersective (G : Type*) [AddCommGroup G] [Fintype G] (t : ℕ) (ε : ℝ)
    (S : Finset G) : Prop :=
  ∀ A : Finset G, ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) →
    ∃ d ∈ S, HasNontrivialArithProgOfDiff (t + 1) A d

/-- Definitional unfolding of `IsNontrivialIntersective`. -/
theorem isNontrivialIntersective_def (G : Type*) [AddCommGroup G] [Fintype G] (t : ℕ) (ε : ℝ)
    (S : Finset G) :
    IsNontrivialIntersective G t ε S ↔
      ∀ A : Finset G, ε * (Fintype.card G : ℝ) ≤ (#A : ℝ) →
        ∃ d ∈ S, HasNontrivialArithProgOfDiff (t + 1) A d :=
  Iff.rfl

/-- `IsNontrivialIntersective` is monotone in the difference set `S`. -/
theorem IsNontrivialIntersective.mono {G : Type*} [AddCommGroup G] [Fintype G] {t : ℕ} {ε : ℝ}
    {S T : Finset G} (hST : S ⊆ T) (hS : IsNontrivialIntersective G t ε S) :
    IsNontrivialIntersective G t ε T := by
  intro A hA
  rcases hS A hA with ⟨d, hd, hAP⟩
  exact ⟨d, hST hd, hAP⟩

/-- Nontrivial `(t, ε)`-intersectivity implies `(t, ε)`-intersectivity. -/
theorem IsNontrivialIntersective.to_isIntersective {G : Type*} [AddCommGroup G] [Fintype G]
    {t : ℕ} {ε : ℝ} {S : Finset G} (hS : IsNontrivialIntersective G t ε S) :
    IsIntersective G t ε S := by
  intro A hA
  rcases hS A hA with ⟨d, hd, hAP⟩
  exact ⟨d, hd, hAP.2⟩

/-- A subset `D ⊆ {1, ..., N}` is `(t, ε)`-intersective in `[N]` if every `A ⊆ {1, ..., N}` with
`|A| ≥ ε N` contains a `(t + 1)`-term arithmetic progression with common difference in `D`. -/
def IsIntIntersective (N t : ℕ) (ε : ℝ) (D : Finset ℕ) : Prop :=
  D ⊆ Finset.Icc 1 N ∧
    ∀ A ⊆ Finset.Icc 1 N, ε * (N : ℝ) ≤ (#A : ℝ) →
      ∃ d ∈ D, ∃ x : ℕ, ∀ ℓ : Fin (t + 1), x + (ℓ : ℕ) * d ∈ A

/-- Definitional unfolding of `IsIntIntersective`. -/
theorem isIntIntersective_def (N t : ℕ) (ε : ℝ) (D : Finset ℕ) :
    IsIntIntersective N t ε D ↔
      D ⊆ Finset.Icc 1 N ∧
        ∀ A ⊆ Finset.Icc 1 N, ε * (N : ℝ) ≤ (#A : ℝ) →
          ∃ d ∈ D, ∃ x : ℕ, ∀ ℓ : Fin (t + 1), x + (ℓ : ℕ) * d ∈ A :=
  Iff.rfl

/-- `IsIntIntersective` is monotone among subsets of `Finset.Icc 1 N`. -/
theorem IsIntIntersective.mono {N t : ℕ} {ε : ℝ} {D T : Finset ℕ} (hDT : D ⊆ T)
    (hTN : T ⊆ Finset.Icc 1 N) (hD : IsIntIntersective N t ε D) : IsIntIntersective N t ε T := by
  refine ⟨hTN, fun A hAN hA ↦ ?_⟩
  rcases hD.2 A hAN hA with ⟨d, hd, hAP⟩
  exact ⟨d, hDT hd, hAP⟩

/-! ### Uniform Subset Probability and Critical Sizes -/

/-- The probability that a uniformly random `m`-element subset of `U : Finset α` satisfies `P`. -/
noncomputable def subsetProbOn {α : Type*} (U : Finset α)
    (P : Finset α → Prop) (m : ℕ) : ℝ :=
  ((Nat.choose #U m : ℝ)⁻¹) *
    (#(@Finset.filter (Finset α) P (Classical.decPred _) (U.powersetCard m)) : ℝ)

/-- Definitional unfolding of `subsetProbOn`. -/
theorem subsetProbOn_def {α : Type*} (U : Finset α)
    (P : Finset α → Prop) (m : ℕ) :
    subsetProbOn U P m =
      ((Nat.choose #U m : ℝ)⁻¹) *
        (#(@Finset.filter (Finset α) P (Classical.decPred _) (U.powersetCard m)) : ℝ) :=
  rfl

/-- The probability that a uniformly random `m`-element subset of `α` satisfies `P`. -/
noncomputable def subsetProb {α : Type*} [Fintype α]
    (P : Finset α → Prop) (m : ℕ) : ℝ :=
  subsetProbOn (Finset.univ : Finset α) P m

/-- Definitional unfolding of `subsetProb`. -/
theorem subsetProb_def {α : Type*} [Fintype α]
    (P : Finset α → Prop) (m : ℕ) :
    subsetProb P m = subsetProbOn (Finset.univ : Finset α) P m :=
  rfl

/-- `subsetProbOn` is always nonnegative. -/
theorem subsetProbOn_nonneg {α : Type*} (U : Finset α)
    (P : Finset α → Prop) (m : ℕ) : 0 ≤ subsetProbOn U P m := by
  rw [subsetProbOn_def]
  positivity

/-- `subsetProbOn` is at most `1`. -/
theorem subsetProbOn_le_one {α : Type*} (U : Finset α)
    (P : Finset α → Prop) (m : ℕ) : subsetProbOn U P m ≤ 1 := by
  rw [subsetProbOn_def]
  by_cases hm : m ≤ #U
  · have hpos : (0 : ℝ) < (Nat.choose #U m : ℝ) := by
      exact_mod_cast Nat.choose_pos hm
    have hfilt :
        (#(@Finset.filter (Finset α) P (Classical.decPred _) (U.powersetCard m)) : ℝ) ≤
          (Nat.choose #U m : ℝ) := by
      have hle := @Finset.card_filter_le (Finset α) (U.powersetCard m) P (Classical.decPred _)
      rw [Finset.card_powersetCard] at hle
      exact_mod_cast hle
    calc
      ((Nat.choose #U m : ℝ)⁻¹) *
          (#(@Finset.filter (Finset α) P (Classical.decPred _) (U.powersetCard m)) : ℝ)
        ≤ ((Nat.choose #U m : ℝ)⁻¹) * (Nat.choose #U m : ℝ) := by
          gcongr
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · have hlt : #U < m := Nat.lt_of_not_le hm
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- If `#U < m`, then `subsetProbOn U P m = 0`. -/
theorem subsetProbOn_eq_zero_of_lt {α : Type*} {U : Finset α}
    (P : Finset α → Prop) {m : ℕ} (hm : #U < m) : subsetProbOn U P m = 0 := by
  rw [subsetProbOn_def, Nat.choose_eq_zero_of_lt hm]
  simp

/-- If `m ≤ #U` and every `m`-element subset of `U` satisfies `P`, then `subsetProbOn U P m = 1`. -/
theorem subsetProbOn_eq_one_of_forall {α : Type*} {U : Finset α}
    {P : Finset α → Prop} {m : ℕ} (hm : m ≤ #U) (hP : ∀ S ∈ U.powersetCard m, P S) :
    subsetProbOn U P m = 1 := by
  classical
  rw [subsetProbOn_def]
  have hfilt :
      @Finset.filter (Finset α) P (Classical.decPred _) (U.powersetCard m) = U.powersetCard m := by
    rw [Finset.filter_congr_decidable, Finset.filter_eq_self]
    exact hP
  rw [hfilt, Finset.card_powersetCard]
  have hpos : (0 : ℝ) < (Nat.choose #U m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  exact inv_mul_cancel₀ hpos.ne'

/-- If `P U` holds, then `subsetProbOn U P #U = 1`. -/
theorem subsetProbOn_eq_one_of_univ {α : Type*} {U : Finset α}
    {P : Finset α → Prop} (hPU : P U) : subsetProbOn U P #U = 1 := by
  apply subsetProbOn_eq_one_of_forall le_rfl
  intro S hS
  rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hcard⟩
  have hEq : S = U := Finset.eq_of_subset_of_card_le hSU hcard.ge
  rwa [hEq]

/-- If `P Finset.univ` holds, then `subsetProb P (Fintype.card α) = 1`. -/
theorem subsetProb_eq_one_of_univ {α : Type*} [Fintype α]
    {P : Finset α → Prop} (hP : P Finset.univ) : subsetProb P (Fintype.card α) = 1 := by
  rw [subsetProb_def, ← Finset.card_univ]
  exact subsetProbOn_eq_one_of_univ hP

private lemma choose_mul_choose_sub {n m r : ℕ} (hrm : r ≤ m) (hmn : m ≤ n) :
    n.choose r * (n - r).choose (m - r) = n.choose m * m.choose r := by
  have hfac_pos : 0 < r.factorial * (m - r).factorial * (n - m).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hfac_pos
  have hrn : r ≤ n := le_trans hrm hmn
  have hsub : n - r - (m - r) = n - m := by omega
  calc
    n.choose r * (n - r).choose (m - r) * (r.factorial * (m - r).factorial * (n - m).factorial)
      = (n.choose r * r.factorial) *
          ((n - r).choose (m - r) * (m - r).factorial * (n - m).factorial) := by ring
    _ = (n.choose r * r.factorial) * (n - r).factorial := by
          rw [← hsub, Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = n.choose r * r.factorial * (n - r).factorial := by ring
    _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hrn
    _ = n.choose m * m.factorial * (n - m).factorial :=
          (Nat.choose_mul_factorial_mul_factorial hmn).symm
    _ = (n.choose m * (n - m).factorial) * (m.choose r * r.factorial * (m - r).factorial) := by
          rw [Nat.choose_mul_factorial_mul_factorial hrm]; ring
    _ = n.choose m * m.choose r * (r.factorial * (m - r).factorial * (n - m).factorial) := by ring

private lemma card_superset_powersetCard {α : Type*} [DecidableEq α] {U S : Finset α}
    {m r : ℕ} (hSU : S ⊆ U) (hSr : #S = r) (hrm : r ≤ m) :
    #((U.powersetCard m).filter (fun T ↦ S ⊆ T)) = (#U - r).choose (m - r) := by
  have hbij :
      #((U.powersetCard m).filter (fun T ↦ S ⊆ T)) = #((U \ S).powersetCard (m - r)) := by
    symm
    refine Finset.card_bij (fun B _ ↦ S ∪ B) ?_ ?_ ?_
    · intro B hB
      rcases Finset.mem_powersetCard.mp hB with ⟨hBUS, hBcard⟩
      have hdisj : Disjoint S B :=
        Finset.disjoint_left.mpr fun x hxS hxB ↦ (Finset.mem_sdiff.mp (hBUS hxB)).2 hxS
      have hBU : B ⊆ U := Subset.trans hBUS Finset.sdiff_subset
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset hSU hBU, ?_⟩,
        Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hSr, hBcard]
      omega
    · intro B₁ hB₁ B₂ hB₂ hEq
      have hB₁' : B₁ ⊆ U \ S := (Finset.mem_powersetCard.mp hB₁).1
      have hB₂' : B₂ ⊆ U \ S := (Finset.mem_powersetCard.mp hB₂).1
      have hd₁ : Disjoint S B₁ :=
        Finset.disjoint_left.mpr fun x hxS hxB ↦ (Finset.mem_sdiff.mp (hB₁' hxB)).2 hxS
      have hd₂ : Disjoint S B₂ :=
        Finset.disjoint_left.mpr fun x hxS hxB ↦ (Finset.mem_sdiff.mp (hB₂' hxB)).2 hxS
      have h1 : (S ∪ B₁) \ S = B₁ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hnx⟩
          · exact False.elim (hnx hx)
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, fun hxS ↦ Finset.disjoint_left.mp hd₁ hxS hx⟩
      have h2 : (S ∪ B₂) \ S = B₂ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hnx⟩
          · exact False.elim (hnx hx)
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, fun hxS ↦ Finset.disjoint_left.mp hd₂ hxS hx⟩
      calc
        B₁ = (S ∪ B₁) \ S := h1.symm
        _ = (S ∪ B₂) \ S := by rw [hEq]
        _ = B₂ := h2
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTm, hST⟩
      rcases Finset.mem_powersetCard.mp hTm with ⟨hTU, hTcard⟩
      refine ⟨T \ S, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hTU le_rfl, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hST, hTcard, hSr]
      · exact Finset.union_sdiff_of_subset hST
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hSU, hSr]

/-- Monotonicity of `subsetProbOn` in `m` for properties monotone on subsets of `U`. -/
theorem subsetProbOn_mono_of_monotone {α : Type*} {U : Finset α}
    {P : Finset α → Prop} (hP : ∀ ⦃S T : Finset α⦄, S ⊆ T → T ⊆ U → P S → P T)
    {r m : ℕ} (hrm : r ≤ m) (hmU : m ≤ #U) :
    subsetProbOn U P r ≤ subsetProbOn U P m := by
  classical
  rw [subsetProbOn_def, subsetProbOn_def]
  let Fr : Finset (Finset α) :=
    @Finset.filter (Finset α) P (Classical.decPred _) (U.powersetCard r)
  let Fm : Finset (Finset α) :=
    @Finset.filter (Finset α) P (Classical.decPred _) (U.powersetCard m)
  have hFr_eq : Fr = (U.powersetCard r).filter P :=
    Finset.filter_congr_decidable (s := U.powersetCard r) (p := P) (h := Classical.decPred _)
  have hFm_eq : Fm = (U.powersetCard m).filter P :=
    Finset.filter_congr_decidable (s := U.powersetCard m) (p := P) (h := Classical.decPred _)
  have hcount : #Fr * (#U - r).choose (m - r) ≤ #Fm * m.choose r := by
    have hsum_eq :
        ∑ S ∈ Fr, ∑ T ∈ Fm, (if S ⊆ T then 1 else 0) = #Fr * (#U - r).choose (m - r) := by
      have hterm : ∀ S ∈ Fr,
          ∑ T ∈ Fm, (if S ⊆ T then 1 else 0) = (#U - r).choose (m - r) := by
        intro S hS
        have hS' : S ∈ (U.powersetCard r).filter P := hFr_eq ▸ hS
        rcases Finset.mem_filter.mp hS' with ⟨hSr, hPS⟩
        rcases Finset.mem_powersetCard.mp hSr with ⟨hSU, hScard⟩
        have hfilt_eq :
            Fm.filter (fun T ↦ S ⊆ T) = (U.powersetCard m).filter (fun T ↦ S ⊆ T) := by
          ext T
          simp only [Finset.mem_filter, hFm_eq]
          constructor
          · rintro ⟨⟨hT, _⟩, hST⟩
            exact ⟨hT, hST⟩
          · rintro ⟨hT, hST⟩
            have hTU : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
            exact ⟨⟨hT, hP hST hTU hPS⟩, hST⟩
        rw [← Finset.card_filter, hfilt_eq]
        exact card_superset_powersetCard hSU hScard hrm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hsum_le :
        ∑ T ∈ Fm, ∑ S ∈ Fr, (if S ⊆ T then 1 else 0) ≤ #Fm * m.choose r := by
      calc
        (∑ T ∈ Fm, ∑ S ∈ Fr, (if S ⊆ T then 1 else 0))
          ≤ ∑ T ∈ Fm, m.choose r := by
            refine Finset.sum_le_sum fun T hT ↦ ?_
            have hT' : T ∈ (U.powersetCard m).filter P := hFm_eq ▸ hT
            have hTcard : #T = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT').1).2
            rw [← Finset.card_filter, ← hTcard, ← Finset.card_powersetCard (n := r) (s := T)]
            refine Finset.card_le_card fun S hS ↦ ?_
            rcases Finset.mem_filter.mp hS with ⟨hSr, hST⟩
            have hSr' : S ∈ U.powersetCard r := (Finset.mem_filter.mp (hFr_eq ▸ hSr)).1
            exact Finset.mem_powersetCard.mpr ⟨hST, (Finset.mem_powersetCard.mp hSr').2⟩
        _ = #Fm * m.choose r := by rw [Finset.sum_const, smul_eq_mul]
    rw [← hsum_eq, Finset.sum_comm]
    exact hsum_le
  have hmul_choose : #Fr * (#U).choose m ≤ #Fm * (#U).choose r := by
    have hcm_pos : 0 < m.choose r := Nat.choose_pos hrm
    apply Nat.le_of_mul_le_mul_right _ hcm_pos
    calc
      #Fr * (#U).choose m * m.choose r
        = #Fr * ((#U).choose m * m.choose r) := by ring
      _ = #Fr * ((#U).choose r * (#U - r).choose (m - r)) := by
            rw [choose_mul_choose_sub hrm hmU]
      _ = (#Fr * (#U - r).choose (m - r)) * (#U).choose r := by ring
      _ ≤ (#Fm * m.choose r) * (#U).choose r := Nat.mul_le_mul_right _ hcount
      _ = #Fm * (#U).choose r * m.choose r := by ring
  have hrU : r ≤ #U := le_trans hrm hmU
  have hcr_pos : (0 : ℝ) < ((#U).choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrU
  have hcm_pos : (0 : ℝ) < ((#U).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmU
  have hmul_real : (#Fr : ℝ) * ((#U).choose m : ℝ) ≤ (#Fm : ℝ) * ((#U).choose r : ℝ) := by
    exact_mod_cast hmul_choose
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hcr_pos hcm_pos]
  exact hmul_real

/-- Monotonicity of `subsetProb` in `m` for monotone subset properties. -/
theorem subsetProb_mono_of_monotone {α : Type*} [Fintype α]
    {P : Finset α → Prop} (hP : Monotone P) {r m : ℕ} (hrm : r ≤ m) (hm : m ≤ Fintype.card α) :
    subsetProb P r ≤ subsetProb P m := by
  rw [subsetProb_def, subsetProb_def]
  exact subsetProbOn_mono_of_monotone (fun _ _ hST _ hS ↦ hP hST hS) hrm
    (by simpa only [Finset.card_univ] using hm)

private noncomputable def permImg {α : Type*} {U : Finset α}
    (π : Equiv.Perm {a : α // a ∈ U}) (R : Finset α) (hR : R ⊆ U) : Finset α :=
  R.attach.map
    ⟨fun (x : {a : α // a ∈ R}) ↦ (π ⟨x.1, hR x.2⟩ : α),
      fun x₁ x₂ h ↦ by
        have h' : (⟨x₁.1, hR x₁.2⟩ : {a : α // a ∈ U}) = ⟨x₂.1, hR x₂.2⟩ :=
          π.injective (Subtype.ext h)
        exact Subtype.ext (congrArg (Subtype.val : {a : α // a ∈ U} → α) h')⟩

private lemma mem_permImg {α : Type*} {U : Finset α}
    (π : Equiv.Perm {a : α // a ∈ U}) (R : Finset α) (hR : R ⊆ U) (x : α) :
    x ∈ permImg π R hR ↔ ∃ y ∈ R, ∃ hy : y ∈ U, (π ⟨y, hy⟩ : α) = x := by
  simp only [permImg, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨y, hyR, rfl⟩
    exact ⟨y, hyR, hR hyR, rfl⟩
  · rintro ⟨y, hyR, _, rfl⟩
    exact ⟨y, hyR, rfl⟩

private lemma permImg_mem_powersetCard {α : Type*} {U : Finset α}
    (π : Equiv.Perm {a : α // a ∈ U}) (R : Finset α) (hR : R ⊆ U) :
    permImg π R hR ∈ U.powersetCard #R := by
  refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
  · intro x hx
    rcases (mem_permImg π R hR x).mp hx with ⟨y, _, hy, rfl⟩
    exact (π ⟨y, hy⟩).2
  · simp [permImg]

private lemma card_subtype_filter_attach {α : Type*} [DecidableEq α] {U B : Finset α}
    (hBU : B ⊆ U) :
    #(U.attach.filter (fun x : {a : α // a ∈ U} ↦ (x : α) ∈ B)) = #B := by
  refine Finset.card_bij (fun x _ ↦ (x : α)) ?_ ?_ ?_
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x₁ _ x₂ _ hEq
    exact Subtype.ext hEq
  · intro y hy
    exact ⟨⟨y, hBU hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hy⟩, rfl⟩

private lemma perm_avg_eq_subsetProbOn {α : Type*} [DecidableEq α] (U : Finset α)
    (P : Finset α → Prop) (R : Finset α) (hR : R ⊆ U) :
    ((Fintype.card (Equiv.Perm {a : α // a ∈ U}) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm {a : α // a ∈ U},
        (@ite ℝ (P (permImg π R hR)) (Classical.propDecidable _) 1 0)) =
      subsetProbOn U P #R := by
  classical
  let r := #R
  let c : Finset α → ℕ :=
    fun B ↦ (Finset.univ.filter (fun π : Equiv.Perm {a : α // a ∈ U} ↦ permImg π R hR = B)).card
  have hc_const : ∀ B₁ ∈ U.powersetCard r, ∀ B₂ ∈ U.powersetCard r, c B₁ = c B₂ := by
    intro B₁ hB₁ B₂ hB₂
    have hB₁U : B₁ ⊆ U := (Finset.mem_powersetCard.mp hB₁).1
    have hB₂U : B₂ ⊆ U := (Finset.mem_powersetCard.mp hB₂).1
    have hB₁c : #B₁ = r := (Finset.mem_powersetCard.mp hB₁).2
    have hB₂c : #B₂ = r := (Finset.mem_powersetCard.mp hB₂).2
    let B₁' : Finset {a : α // a ∈ U} := U.attach.filter (fun x ↦ (x : α) ∈ B₁)
    let B₂' : Finset {a : α // a ∈ U} := U.attach.filter (fun x ↦ (x : α) ∈ B₂)
    have hcard_eq : #B₁' = #B₂' := by
      rw [card_subtype_filter_attach hB₁U, card_subtype_filter_attach hB₂U, hB₁c, hB₂c]
    have hcard_in :
        Fintype.card {x : {a : α // a ∈ U} // x ∈ B₁'} =
          Fintype.card {x : {a : α // a ∈ U} // x ∈ B₂'} := by
      simpa only [Fintype.card_coe] using hcard_eq
    have hcard_out :
        Fintype.card {x : {a : α // a ∈ U} // x ∉ B₁'} =
          Fintype.card {x : {a : α // a ∈ U} // x ∉ B₂'} := by
      rw [Fintype.card_subtype_compl (p := (· ∈ B₁')),
        Fintype.card_subtype_compl (p := (· ∈ B₂'))]
      simp only [Fintype.card_coe, hcard_eq]
    let e₁ : {x : {a : α // a ∈ U} // x ∈ B₁'} ≃ {x : {a : α // a ∈ U} // x ∈ B₂'} :=
      Fintype.equivOfCardEq hcard_in
    let e₂ : {x : {a : α // a ∈ U} // x ∉ B₁'} ≃ {x : {a : α // a ∈ U} // x ∉ B₂'} :=
      Fintype.equivOfCardEq hcard_out
    let τ : Equiv.Perm {a : α // a ∈ U} :=
      (Equiv.sumCompl (· ∈ B₁')).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ B₂')))
    have hτ_mem : ∀ x : {a : α // a ∈ U}, τ x ∈ B₂' ↔ x ∈ B₁' := by
      intro x
      by_cases hx : x ∈ B₁'
      · have hτx : τ x = (e₁ ⟨x, hx⟩).1 := by
          simp [τ, Equiv.sumCompl_symm_apply_of_pos, hx]
        rw [hτx]
        exact ⟨fun _ ↦ hx, fun _ ↦ (e₁ ⟨x, hx⟩).2⟩
      · have hτx : τ x = (e₂ ⟨x, hx⟩).1 := by
          simp [τ, Equiv.sumCompl_symm_apply_of_neg, hx]
        rw [hτx]
        have hnot : (e₂ ⟨x, hx⟩).1 ∉ B₂' := (e₂ ⟨x, hx⟩).2
        exact ⟨fun h ↦ False.elim (hnot h), fun h ↦ False.elim (hx h)⟩
    have hB₁_iff : ∀ x : {a : α // a ∈ U}, x ∈ B₁' ↔ (x : α) ∈ B₁ := by
      intro x
      simp [B₁']
    have hB₂_iff : ∀ x : {a : α // a ∈ U}, x ∈ B₂' ↔ (x : α) ∈ B₂ := by
      intro x
      simp [B₂']
    refine Finset.card_bij (fun π _ ↦ τ * π) ?_ ?_ ?_
    · intro π hπ
      have hπeq : permImg π R hR = B₁ := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext z
      rw [mem_permImg]
      constructor
      · rintro ⟨y, hyR, hyU, rfl⟩
        have hy1 : (π ⟨y, hyU⟩ : α) ∈ B₁ := by
          rw [← hπeq, mem_permImg]
          exact ⟨y, hyR, hyU, rfl⟩
        have hy2' : (τ * π) ⟨y, hyU⟩ ∈ B₂' :=
          (hτ_mem (π ⟨y, hyU⟩)).mpr ((hB₁_iff (π ⟨y, hyU⟩)).mpr hy1)
        exact (hB₂_iff _).mp hy2'
      · intro hzB₂
        have hzU : z ∈ U := hB₂U hzB₂
        have hz2' : (⟨z, hzU⟩ : {a : α // a ∈ U}) ∈ B₂' := (hB₂_iff ⟨z, hzU⟩).mpr hzB₂
        have hz1' : τ⁻¹ ⟨z, hzU⟩ ∈ B₁' := by
          rw [← hτ_mem (τ⁻¹ ⟨z, hzU⟩)]
          change (τ * τ⁻¹) ⟨z, hzU⟩ ∈ B₂'
          simpa using hz2'
        have hz1 : (τ⁻¹ ⟨z, hzU⟩ : α) ∈ permImg π R hR := by
          rw [hπeq]
          exact (hB₁_iff _).mp hz1'
        rcases (mem_permImg π R hR _).mp hz1 with ⟨y, hyR, hyU, hyEq⟩
        refine ⟨y, hyR, hyU, ?_⟩
        have hsub : π ⟨y, hyU⟩ = τ⁻¹ ⟨z, hzU⟩ := Subtype.ext hyEq
        have hmul : (τ * π) ⟨y, hyU⟩ = ⟨z, hzU⟩ := by
          change τ (π ⟨y, hyU⟩) = ⟨z, hzU⟩
          rw [hsub]
          change (τ * τ⁻¹) ⟨z, hzU⟩ = ⟨z, hzU⟩
          simp
        exact congrArg Subtype.val hmul
    · intro π₁ _ π₂ _ hEq
      exact mul_left_cancel hEq
    · intro π' hπ'
      have hπ'eq : permImg π' R hR = B₂ := (Finset.mem_filter.mp hπ').2
      refine ⟨τ⁻¹ * π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      ext z
      rw [mem_permImg]
      constructor
      · rintro ⟨y, hyR, hyU, rfl⟩
        have hy2 : (π' ⟨y, hyU⟩ : α) ∈ B₂ := by
          rw [← hπ'eq, mem_permImg]
          exact ⟨y, hyR, hyU, rfl⟩
        have hy1' : (τ⁻¹ * π') ⟨y, hyU⟩ ∈ B₁' := by
          rw [← hτ_mem ((τ⁻¹ * π') ⟨y, hyU⟩)]
          change (τ * (τ⁻¹ * π')) ⟨y, hyU⟩ ∈ B₂'
          rw [← mul_assoc, mul_inv_cancel, one_mul]
          exact (hB₂_iff _).mpr hy2
        exact (hB₁_iff _).mp hy1'
      · intro hzB₁
        have hzU : z ∈ U := hB₁U hzB₁
        have hz2' : τ ⟨z, hzU⟩ ∈ B₂' :=
          (hτ_mem ⟨z, hzU⟩).mpr ((hB₁_iff ⟨z, hzU⟩).mpr hzB₁)
        have hz2 : (τ ⟨z, hzU⟩ : α) ∈ permImg π' R hR := by
          rw [hπ'eq]
          exact (hB₂_iff _).mp hz2'
        rcases (mem_permImg π' R hR _).mp hz2 with ⟨y, hyR, hyU, hyEq⟩
        refine ⟨y, hyR, hyU, ?_⟩
        have hsub : π' ⟨y, hyU⟩ = τ ⟨z, hzU⟩ := Subtype.ext hyEq
        have hmul : (τ⁻¹ * π') ⟨y, hyU⟩ = ⟨z, hzU⟩ := by
          change τ⁻¹ (π' ⟨y, hyU⟩) = ⟨z, hzU⟩
          rw [hsub]
          change (τ⁻¹ * τ) ⟨z, hzU⟩ = ⟨z, hzU⟩
          simp
        exact congrArg Subtype.val hmul
  let c₀ := c R
  have hRU : R ∈ U.powersetCard r := Finset.mem_powersetCard.mpr ⟨hR, rfl⟩
  have hsum_part : ∀ S : Finset (Finset α), S ⊆ U.powersetCard r →
      (∑ π : Equiv.Perm {a : α // a ∈ U}, (if permImg π R hR ∈ S then 1 else 0)) = #S * c₀ := by
    intro S hSU
    have hsplit :
        (∑ π : Equiv.Perm {a : α // a ∈ U}, (if permImg π R hR ∈ S then 1 else 0)) =
          ∑ B ∈ S, c B := by
      calc
        (∑ π : Equiv.Perm {a : α // a ∈ U}, (if permImg π R hR ∈ S then 1 else 0))
          = ∑ π : Equiv.Perm {a : α // a ∈ U},
              ∑ B ∈ S, (if permImg π R hR = B then 1 else 0) := by
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            simp
        _ = ∑ B ∈ S, ∑ π : Equiv.Perm {a : α // a ∈ U},
              (if permImg π R hR = B then 1 else 0) :=
            Finset.sum_comm
        _ = ∑ B ∈ S, c B := by
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            dsimp only [c]
            rw [Finset.card_filter]
    rw [hsplit]
    have hconstS : ∀ B ∈ S, c B = c₀ := fun B hB ↦ hc_const B (hSU hB) R hRU
    rw [Finset.sum_congr rfl hconstS, Finset.sum_const, smul_eq_mul]
  have htot : Fintype.card (Equiv.Perm {a : α // a ∈ U}) = Nat.choose #U r * c₀ := by
    have h1 : Fintype.card (Equiv.Perm {a : α // a ∈ U}) =
        ∑ π : Equiv.Perm {a : α // a ∈ U},
          (if permImg π R hR ∈ U.powersetCard r then 1 else 0) := by
      have hmem : ∀ π : Equiv.Perm {a : α // a ∈ U}, permImg π R hR ∈ U.powersetCard r :=
        fun π ↦ permImg_mem_powersetCard π R hR
      simp [hmem]
    rw [h1, hsum_part (U.powersetCard r) le_rfl, Finset.card_powersetCard]
  have hnum_nat :
      (∑ π : Equiv.Perm {a : α // a ∈ U}, (if P (permImg π R hR) then 1 else 0)) =
        #((U.powersetCard r).filter P) * c₀ := by
    have hrewrite :
        (∑ π : Equiv.Perm {a : α // a ∈ U}, (if P (permImg π R hR) then 1 else 0)) =
          ∑ π : Equiv.Perm {a : α // a ∈ U},
            (if permImg π R hR ∈ (U.powersetCard r).filter P then 1 else 0) := by
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      have hmem : permImg π R hR ∈ U.powersetCard r := permImg_mem_powersetCard π R hR
      have hiff : P (permImg π R hR) ↔ permImg π R hR ∈ (U.powersetCard r).filter P :=
        ⟨fun h ↦ Finset.mem_filter.mpr ⟨hmem, h⟩, fun h ↦ (Finset.mem_filter.mp h).2⟩
      rw [if_congr hiff rfl rfl]
    rw [hrewrite, hsum_part _ (Finset.filter_subset _ _)]
  have hperm_pos : 0 < Fintype.card (Equiv.Perm {a : α // a ∈ U}) := Fintype.card_pos
  have hc₀_pos : 0 < c₀ := by
    rw [htot] at hperm_pos
    exact Nat.pos_of_mul_pos_left hperm_pos
  have hnum_real :
      (∑ π : Equiv.Perm {a : α // a ∈ U},
        (@ite ℝ (P (permImg π R hR)) (Classical.propDecidable _) 1 0)) =
        (#(@Finset.filter (Finset α) P (Classical.decPred _) (U.powersetCard r)) : ℝ) *
          (c₀ : ℝ) := by
    have h1 :
        (∑ π : Equiv.Perm {a : α // a ∈ U},
          (@ite ℝ (P (permImg π R hR)) (Classical.propDecidable _) 1 0)) =
          ((∑ π : Equiv.Perm {a : α // a ∈ U}, (if P (permImg π R hR) then 1 else 0) : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      split_ifs <;> rfl
    rw [h1, hnum_nat,
      Finset.filter_congr_decidable (s := U.powersetCard r) (p := P) (h := Classical.decPred _)]
    push_cast
    rfl
  rw [subsetProbOn_def, hnum_real, htot]
  have hc₀_ne : (c₀ : ℝ) ≠ 0 := by exact_mod_cast hc₀_pos.ne'
  dsimp only [r]
  have hch_ne : ((#U).choose #R : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Finset.card_le_card hR)).ne'
  push_cast
  field_simp [hc₀_ne, hch_ne]

/-- Permutation-action uniform probability bound: if `Φ : ι → Finset α` takes values in subsets of
`U` of size at most `m` and every permutation of `U` lifts to a permutation of `ι` equivariant with
respect to `Φ`, then the uniform probability of `P (Φ i)` is at most `subsetProbOn U P m`. -/
theorem prob_le_subsetProbOn_of_perm_action {α ι : Type*} [Fintype ι]
    (U : Finset α) (P : Finset α → Prop)
    (hP : ∀ ⦃S T : Finset α⦄, S ⊆ T → T ⊆ U → P S → P T)
    {m : ℕ} (hmU : m ≤ #U) (Φ : ι → Finset α) (hΦ : ∀ i : ι, Φ i ⊆ U ∧ #(Φ i) ≤ m)
    (hact : ∀ π : Equiv.Perm {a : α // a ∈ U}, ∃ ψ : Equiv.Perm ι,
      ∀ i : ι, ∀ x : α, x ∈ Φ (ψ i) ↔ ∃ y ∈ Φ i, ∃ hy : y ∈ U, (π ⟨y, hy⟩ : α) = x) :
    ((Fintype.card ι : ℝ)⁻¹ *
      (#(@Finset.filter ι (fun i ↦ P (Φ i)) (Classical.decPred _) Finset.univ) : ℝ)) ≤
      subsetProbOn U P m := by
  classical
  by_cases hι : Fintype.card ι = 0
  · simp [hι, subsetProbOn_nonneg]
  · have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hι
    have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm {a : α // a ∈ U}) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm {a : α // a ∈ U})
    have hfilt_real :
        (#(@Finset.filter ι (fun i ↦ P (Φ i)) (Classical.decPred _) Finset.univ) : ℝ) =
          ∑ i : ι, (@ite ℝ (P (Φ i)) (Classical.propDecidable _) 1 0) := by
      rw [Finset.filter_congr_decidable (s := Finset.univ) (p := fun i ↦ P (Φ i))
        (h := Classical.decPred _), Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> rfl
    have hper_perm : ∀ π : Equiv.Perm {a : α // a ∈ U},
        ∑ i : ι, (@ite ℝ (P (Φ i)) (Classical.propDecidable _) 1 0) =
          ∑ i : ι, (@ite ℝ (P (permImg π (Φ i) (hΦ i).1)) (Classical.propDecidable _) 1 0) := by
      intro π
      rcases hact π with ⟨ψ, hψ⟩
      calc
        ∑ i : ι, (@ite ℝ (P (Φ i)) (Classical.propDecidable _) 1 0)
          = ∑ i : ι, (@ite ℝ (P (Φ (ψ i))) (Classical.propDecidable _) 1 0) := by
            symm
            exact Equiv.sum_comp ψ (fun i ↦ (@ite ℝ (P (Φ i)) (Classical.propDecidable _) 1 0))
        _ = ∑ i : ι, (@ite ℝ (P (permImg π (Φ i) (hΦ i).1)) (Classical.propDecidable _) 1 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hEq : Φ (ψ i) = permImg π (Φ i) (hΦ i).1 := by
              ext x
              rw [hψ i x, mem_permImg]
            simp only [hEq]
    have havg :
        ((Fintype.card ι : ℝ)⁻¹ *
          (#(@Finset.filter ι (fun i ↦ P (Φ i)) (Classical.decPred _) Finset.univ) : ℝ)) =
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, subsetProbOn U P #(Φ i) := by
      rw [hfilt_real]
      have hsum_perm :
          (Fintype.card (Equiv.Perm {a : α // a ∈ U}) : ℝ) *
            ∑ i : ι, (@ite ℝ (P (Φ i)) (Classical.propDecidable _) 1 0) =
            ∑ π : Equiv.Perm {a : α // a ∈ U},
              ∑ i : ι, (@ite ℝ (P (permImg π (Φ i) (hΦ i).1)) (Classical.propDecidable _) 1 0) := by
        calc
          (Fintype.card (Equiv.Perm {a : α // a ∈ U}) : ℝ) *
              ∑ i : ι, (@ite ℝ (P (Φ i)) (Classical.propDecidable _) 1 0)
            = ∑ _π : Equiv.Perm {a : α // a ∈ U},
                ∑ i : ι, (@ite ℝ (P (Φ i)) (Classical.propDecidable _) 1 0) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ∑ π : Equiv.Perm {a : α // a ∈ U},
                ∑ i : ι,
                  (@ite ℝ (P (permImg π (Φ i) (hΦ i).1)) (Classical.propDecidable _) 1 0) :=
              Finset.sum_congr rfl fun π _ ↦ hper_perm π
      have hswap :
          ∑ π : Equiv.Perm {a : α // a ∈ U},
              ∑ i : ι, (@ite ℝ (P (permImg π (Φ i) (hΦ i).1)) (Classical.propDecidable _) 1 0) =
            (Fintype.card (Equiv.Perm {a : α // a ∈ U}) : ℝ) *
              ∑ i : ι, subsetProbOn U P #(Φ i) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpa := perm_avg_eq_subsetProbOn U P (Φ i) (hΦ i).1
        rw [← hpa, ← mul_assoc, mul_inv_cancel₀ hperm_pos.ne', one_mul]
      have hsum_i :
          ∑ i : ι, (@ite ℝ (P (Φ i)) (Classical.propDecidable _) 1 0) =
            ∑ i : ι, subsetProbOn U P #(Φ i) :=
        mul_left_cancel₀ hperm_pos.ne' (hsum_perm.trans hswap)
      rw [hsum_i]
    rw [havg]
    calc
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, subsetProbOn U P #(Φ i)
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, subsetProbOn U P m := by
          gcongr with i
          exact subsetProbOn_mono_of_monotone hP (hΦ i).2 hmU
      _ = (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * subsetProbOn U P m) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = subsetProbOn U P m := by
          rw [← mul_assoc, inv_mul_cancel₀ hι_pos.ne', one_mul]

/-- Sequence-to-subset probability bound: for any monotone property `P : Finset G → Prop` and
`m ≤ Fintype.card G`, the fraction of sequences `D : Fin m → G` whose image satisfies `P` is at
most `subsetProb P m`. -/
theorem seqProb_le_subsetProb {G : Type*} [Fintype G] [DecidableEq G]
    (P : Finset G → Prop) (hP : Monotone P) {m : ℕ} (hm : m ≤ Fintype.card G) :
    ((Fintype.card (Fin m → G) : ℝ)⁻¹ *
      (#(@Finset.filter (Fin m → G) (fun D ↦ P (Finset.image D Finset.univ))
        (Classical.decPred _) Finset.univ) : ℝ)) ≤
      subsetProb P m := by
  rw [subsetProb_def]
  refine prob_le_subsetProbOn_of_perm_action Finset.univ P (fun _ _ hST _ hS ↦ hP hST hS)
    (by simpa only [Finset.card_univ] using hm) (fun D ↦ Finset.image D Finset.univ) ?_ ?_
  · intro D
    refine ⟨Finset.subset_univ _, ?_⟩
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_image_le (s := Finset.univ) (f := D)
  · intro π
    refine ⟨Equiv.piCongrRight (fun _ ↦
      ⟨fun x ↦ (π ⟨x, Finset.mem_univ x⟩ : G),
        fun x ↦ (π⁻¹ ⟨x, Finset.mem_univ x⟩ : G),
        fun x ↦ by simp, fun x ↦ by simp⟩), fun D x ↦ ?_⟩
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.coe_fn_mk, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨D j, ⟨j, rfl⟩, trivial, rfl⟩
    · rintro ⟨y, ⟨j, rfl⟩, _, rfl⟩
      exact ⟨j, rfl⟩

/-- The critical size `m^*_{t, ε}(G)` for `(t, ε)`-intersectivity in `G`. -/
noncomputable def criticalSize (G : Type*) [AddCommGroup G] [Fintype G]
    (t : ℕ) (ε : ℝ) : ℕ :=
  sInf {m : ℕ | (1 / 2 : ℝ) ≤ subsetProb (IsIntersective G t ε) m}

/-- Definitional unfolding of `criticalSize`. -/
theorem criticalSize_def (G : Type*) [AddCommGroup G] [Fintype G]
    (t : ℕ) (ε : ℝ) :
    criticalSize G t ε = sInf {m : ℕ | (1 / 2 : ℝ) ≤ subsetProb (IsIntersective G t ε) m} :=
  rfl

/-- Upper bound on `criticalSize` from a subset probability at least `1 / 2`. -/
theorem criticalSize_le_of_subsetProb_ge {G : Type*} [AddCommGroup G] [Fintype G]
    {t : ℕ} {ε : ℝ} {m : ℕ} (hm : (1 / 2 : ℝ) ≤ subsetProb (IsIntersective G t ε) m) :
    criticalSize G t ε ≤ m :=
  Nat.sInf_le hm

/-- For `ε > 0`, `criticalSize G t ε` is at most `Fintype.card G`. -/
theorem criticalSize_le_card (G : Type*) [AddCommGroup G] [Fintype G]
    (t : ℕ) {ε : ℝ} (hε : 0 < ε) : criticalSize G t ε ≤ Fintype.card G := by
  apply criticalSize_le_of_subsetProb_ge
  rw [subsetProb_eq_one_of_univ (isIntersective_univ G t hε)]
  norm_num

/-- For `ε > 0`, `subsetProb (IsIntersective G t ε) (criticalSize G t ε) ≥ 1 / 2`. -/
theorem criticalSize_spec (G : Type*) [AddCommGroup G] [Fintype G]
    (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 : ℝ) ≤ subsetProb (IsIntersective G t ε) (criticalSize G t ε) := by
  rw [criticalSize_def]
  apply Nat.sInf_mem (s := {m : ℕ | (1 / 2 : ℝ) ≤ subsetProb (IsIntersective G t ε) m})
  refine ⟨Fintype.card G, ?_⟩
  rw [Set.mem_ofPred_eq, subsetProb_eq_one_of_univ (isIntersective_univ G t hε)]
  norm_num

/-- Any `m < criticalSize G t ε` has subset probability strictly less than `1 / 2`. -/
theorem subsetProb_lt_half_of_lt_criticalSize {G : Type*} [AddCommGroup G] [Fintype G]
    {t : ℕ} {ε : ℝ} {m : ℕ} (hm : m < criticalSize G t ε) :
    subsetProb (IsIntersective G t ε) m < 1 / 2 :=
  lt_of_not_ge fun hge ↦ not_le_of_gt hm (criticalSize_le_of_subsetProb_ge hge)

/-- The critical size for nontrivial `(t, ε)`-intersectivity in `G`. -/
noncomputable def criticalSizeNontrivial (G : Type*) [AddCommGroup G] [Fintype G]
    (t : ℕ) (ε : ℝ) : ℕ :=
  sInf {m : ℕ | (1 / 2 : ℝ) ≤ subsetProb (IsNontrivialIntersective G t ε) m}

/-- Definitional unfolding of `criticalSizeNontrivial`. -/
theorem criticalSizeNontrivial_def (G : Type*) [AddCommGroup G] [Fintype G]
    (t : ℕ) (ε : ℝ) :
    criticalSizeNontrivial G t ε =
      sInf {m : ℕ | (1 / 2 : ℝ) ≤ subsetProb (IsNontrivialIntersective G t ε) m} :=
  rfl

/-- Upper bound on `criticalSizeNontrivial` from a subset probability at least `1 / 2`. -/
theorem criticalSizeNontrivial_le_of_subsetProb_ge {G : Type*} [AddCommGroup G] [Fintype G]
    {t : ℕ} {ε : ℝ} {m : ℕ}
    (hm : (1 / 2 : ℝ) ≤ subsetProb (IsNontrivialIntersective G t ε) m) :
    criticalSizeNontrivial G t ε ≤ m :=
  Nat.sInf_le hm

/-- Any `m < criticalSizeNontrivial G t ε` has subset probability strictly less than `1 / 2`. -/
theorem subsetProb_lt_half_of_lt_criticalSizeNontrivial {G : Type*} [AddCommGroup G] [Fintype G]
    {t : ℕ} {ε : ℝ} {m : ℕ} (hm : m < criticalSizeNontrivial G t ε) :
    subsetProb (IsNontrivialIntersective G t ε) m < 1 / 2 :=
  lt_of_not_ge fun hge ↦ not_le_of_gt hm (criticalSizeNontrivial_le_of_subsetProb_ge hge)

/-- The critical size `m^*_{t, ε}(N)` for `(t, ε)`-intersectivity in `{1, ..., N}`. -/
noncomputable def criticalSizeInt (N t : ℕ) (ε : ℝ) : ℕ :=
  sInf {m : ℕ | (1 / 2 : ℝ) ≤ subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) m}

/-- Definitional unfolding of `criticalSizeInt`. -/
theorem criticalSizeInt_def (N t : ℕ) (ε : ℝ) :
    criticalSizeInt N t ε =
      sInf {m : ℕ | (1 / 2 : ℝ) ≤ subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) m} :=
  rfl

/-- Upper bound on `criticalSizeInt` from a subset probability on `Finset.Icc 1 N` at least
`1 / 2`. -/
theorem criticalSizeInt_le_of_subsetProbOn_ge {N t : ℕ} {ε : ℝ} {m : ℕ}
    (hm : (1 / 2 : ℝ) ≤ subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) m) :
    criticalSizeInt N t ε ≤ m :=
  Nat.sInf_le hm

/-- When `{1, ..., N}` is `(t, ε)`-intersective, `criticalSizeInt N t ε ≤ N`. -/
theorem criticalSizeInt_le {N t : ℕ} {ε : ℝ}
    (hfull : IsIntIntersective N t ε (Finset.Icc 1 N)) : criticalSizeInt N t ε ≤ N := by
  have hm : (1 / 2 : ℝ) ≤ subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε)
      #(Finset.Icc 1 N) := by
    rw [subsetProbOn_eq_one_of_univ hfull]
    norm_num
  exact (criticalSizeInt_le_of_subsetProbOn_ge hm).trans (by rw [Nat.card_Icc]; omega)

/-- When `{1, ..., N}` is `(t, ε)`-intersective, `criticalSizeInt N t ε` achieves subset
probability at least `1 / 2` on `Finset.Icc 1 N`. -/
theorem criticalSizeInt_spec {N t : ℕ} {ε : ℝ}
    (hfull : IsIntIntersective N t ε (Finset.Icc 1 N)) :
    (1 / 2 : ℝ) ≤ subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε)
      (criticalSizeInt N t ε) := by
  rw [criticalSizeInt_def]
  apply Nat.sInf_mem
    (s := {m : ℕ | (1 / 2 : ℝ) ≤ subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) m})
  refine ⟨#(Finset.Icc 1 N), ?_⟩
  rw [Set.mem_ofPred_eq, subsetProbOn_eq_one_of_univ hfull]
  norm_num

/-- Whenever `0 < criticalSizeInt N t ε`, the threshold set is nonempty and
`criticalSizeInt N t ε ≤ N`. -/
theorem criticalSizeInt_le_of_pos {N t : ℕ} {ε : ℝ} (hpos : 0 < criticalSizeInt N t ε) :
    criticalSizeInt N t ε ≤ N := by
  rw [criticalSizeInt_def] at hpos ⊢
  let S : Set ℕ :=
    {m : ℕ | (1 / 2 : ℝ) ≤ subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) m}
  change 0 < sInf S at hpos
  change sInf S ≤ N
  have hS : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Nat.sInf_empty] at hpos
    exact lt_irrefl 0 hpos
  have hmem : sInf S ∈ S := Nat.sInf_mem hS
  by_contra hgt
  have hlt : #(Finset.Icc 1 N) < sInf S := by
    rw [Nat.card_Icc]
    omega
  have h0 : subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) (sInf S) = 0 :=
    subsetProbOn_eq_zero_of_lt _ hlt
  have hge : (1 / 2 : ℝ) ≤ 0 := h0 ▸ hmem
  linarith

/-- Any `m < criticalSizeInt N t ε` has subset probability on `Finset.Icc 1 N` strictly less than
`1 / 2`. -/
theorem subsetProbOn_lt_half_of_lt_criticalSizeInt {N t : ℕ} {ε : ℝ} {m : ℕ}
    (hm : m < criticalSizeInt N t ε) :
    subsetProbOn (Finset.Icc 1 N) (IsIntIntersective N t ε) m < 1 / 2 :=
  lt_of_not_ge fun hge ↦ not_le_of_gt hm (criticalSizeInt_le_of_subsetProbOn_ge hge)

/-! ### Normalized Arithmetic Progression Counts -/

/-- Normalized count `Λ_D(A)` of `k`-term arithmetic progressions in `A` with common difference in
a sequence `D : Fin m → G`. -/
noncomputable def LambdaD {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (k : ℕ) (D : Fin m → G) (A : Finset G) : ℝ :=
  ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
    ∑ i : Fin m, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0

/-- Definitional unfolding of `LambdaD`. -/
theorem LambdaD_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (k : ℕ) (D : Fin m → G) (A : Finset G) :
    LambdaD k D A =
      ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
        ∑ i : Fin m, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0 :=
  rfl

private lemma prod_ind_nonneg {G : Type*} [AddCommGroup G] [DecidableEq G]
    (k : ℕ) (A : Finset G) (x d : G) :
    0 ≤ ∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0 :=
  Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma prod_ind_le_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    (k : ℕ) (A : Finset G) (x d : G) :
    (∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
    (fun _ _ ↦ by split_ifs <;> norm_num)

/-- `LambdaD k D A` is always nonnegative. -/
theorem LambdaD_nonneg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (k : ℕ) (D : Fin m → G) (A : Finset G) : 0 ≤ LambdaD k D A := by
  rw [LambdaD_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ prod_ind_nonneg k A _ _)

/-- `LambdaD k D A` is at most `1`. -/
theorem LambdaD_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (k : ℕ) (D : Fin m → G) (A : Finset G) : LambdaD k D A ≤ 1 := by
  rw [LambdaD_def]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hpos : (0 : ℝ) < (m : ℝ) * (Fintype.card G : ℝ) := by
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hg_pos : 0 < Fintype.card G := Fintype.card_pos
      positivity
    have hsum :
        (∑ i : Fin m, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0) ≤
          (m : ℝ) * (Fintype.card G : ℝ) := by
      calc
        (∑ i : Fin m, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin m, ∑ _x : G, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
            exact prod_ind_le_one k A x (D i)
        _ = (m : ℝ) * (Fintype.card G : ℝ) := by
            simp
    calc
      ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
          (∑ i : Fin m, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0)
        ≤ ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ * ((m : ℝ) * (Fintype.card G : ℝ)) := by
          gcongr
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- `LambdaD k D A = 0` if and only if no `D i` is the common difference of a `k`-term
arithmetic progression inside `A`. -/
theorem LambdaD_eq_zero_iff {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (k : ℕ) (D : Fin m → G) (A : Finset G) :
    LambdaD k D A = 0 ↔ ∀ i : Fin m, ¬ HasArithProgOfDiff k A (D i) := by
  rw [LambdaD_def]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hpos : (0 : ℝ) < (m : ℝ) * (Fintype.card G : ℝ) := by
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hg_pos : 0 < Fintype.card G := Fintype.card_pos
      positivity
    rw [mul_eq_zero, inv_eq_zero, or_iff_right hpos.ne']
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun x _ ↦ prod_ind_nonneg k A x (D i)]
    refine forall_congr' fun i ↦ ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ prod_ind_nonneg k A x (D i)]
    simp [Finset.prod_eq_zero_iff, hasArithProgOfDiff_def]

/-- Normalized count `Λ_G(A)` of all `k`-term arithmetic progressions in `A ⊆ G`. -/
noncomputable def LambdaG {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (A : Finset G) : ℝ :=
  ((Fintype.card G : ℝ) ^ 2)⁻¹ *
    ∑ d : G, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0

/-- Definitional unfolding of `LambdaG`. -/
theorem LambdaG_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (A : Finset G) :
    LambdaG k A =
      ((Fintype.card G : ℝ) ^ 2)⁻¹ *
        ∑ d : G, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0 :=
  rfl

/-- `LambdaG k A` is always nonnegative. -/
theorem LambdaG_nonneg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (A : Finset G) : 0 ≤ LambdaG k A := by
  rw [LambdaG_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ prod_ind_nonneg k A _ _)

/-- `LambdaG k A` is at most `1`. -/
theorem LambdaG_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (A : Finset G) : LambdaG k A ≤ 1 := by
  rw [LambdaG_def]
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 := by
    have hg_pos : 0 < Fintype.card G := Fintype.card_pos
    positivity
  have hsum :
      (∑ d : G, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0) ≤
        (Fintype.card G : ℝ) ^ 2 := by
    calc
      (∑ d : G, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0)
        ≤ ∑ _d : G, ∑ _x : G, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
          exact prod_ind_le_one k A x d
      _ = (Fintype.card G : ℝ) ^ 2 := by
          simp [sq]
  calc
    ((Fintype.card G : ℝ) ^ 2)⁻¹ *
        (∑ d : G, ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0)
      ≤ ((Fintype.card G : ℝ) ^ 2)⁻¹ * ((Fintype.card G : ℝ) ^ 2) := by
        gcongr
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Expectation identity: for `1 ≤ m`, the average of `LambdaD k D A` over all `D : Fin m → G`
equals `LambdaG k A`. -/
theorem expectation_LambdaD_eq_LambdaG {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (A : Finset G) :
    ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ D : Fin m → G, LambdaD k D A = LambdaG k A := by
  let f : G → ℝ :=
    fun d ↦ ∑ x : G, ∏ ℓ : Fin k, if x + (ℓ : ℕ) • d ∈ A then (1 : ℝ) else 0
  have hcoord : ∀ i : Fin m, (∑ D : Fin m → G, f (D i)) =
      (Fintype.card G : ℝ) ^ (m - 1) * ∑ d : G, f d := by
    intro i
    let e : (Fin m → G) ≃ G × ({j : Fin m // j ≠ i} → G) :=
      { toFun := fun D ↦ (D i, fun j ↦ D j.1)
        invFun := fun p j ↦ if h : j = i then p.1 else p.2 ⟨j, h⟩
        left_inv := fun D ↦ by
          ext j
          dsimp only
          split_ifs with hj
          · rw [hj]
          · rfl
        right_inv := fun p ↦ by
          ext x
          · simp
          · simp [x.2] }
    have hcomp : (∑ D : Fin m → G, f (D i)) =
        ∑ p : G × ({j : Fin m // j ≠ i} → G), f p.1 := by
      refine Fintype.sum_equiv e _ (fun p ↦ f p.1) fun D ↦ rfl
    rw [hcomp, Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
    have hcard_ne : Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have hcard_eq : Fintype.card {j : Fin m // j = i} = 1 := by
        simp [Fintype.card_unique]
      rw [hcard_eq]
    rw [hcard_ne]
    push_cast
    rfl
  have hsum_D : ∑ D : Fin m → G, LambdaD k D A =
      ((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
        ((m : ℝ) * ((Fintype.card G : ℝ) ^ (m - 1) * ∑ d : G, f d)) := by
    simp_rw [LambdaD_def]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcongr : (∑ i : Fin m, ∑ D : Fin m → G, f (D i)) =
        ∑ _i : Fin m, (Fintype.card G : ℝ) ^ (m - 1) * ∑ d : G, f d :=
      Finset.sum_congr rfl fun i _ ↦ hcoord i
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_D, LambdaG_def]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hg_ne : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hpow : (Fintype.card G : ℝ) ^ m =
      (Fintype.card G : ℝ) ^ (m - 1) * (Fintype.card G : ℝ) := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [hm1, pow_succ]
  rw [hpow]
  dsimp only [f]
  field_simp [hm_ne, hg_ne]

/-! ### Pure-`ℕ` Binomial Shift Bounds and Power Floor Estimates -/

private lemma mul_choose_sub_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n * (n - 1).choose (k - 1) = k * n.choose k := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa [Nat.succ_eq_add_one, mul_comm] using Nat.add_one_mul_choose_eq n' k'

private lemma choose_add_one_mul {m k : ℕ} (hkm : k ≤ m) :
    (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
  have hk1 : k ≤ m + 1 := Nat.le_succ_of_le hkm
  have h1 : 1 ≤ m + 1 - k := by omega
  have hstep := mul_choose_sub_one (n := m + 1) (k := m + 1 - k) h1 (by omega)
  have hidx : m + 1 - k - 1 = m - k := by omega
  rw [Nat.add_sub_cancel, hidx, Nat.choose_symm hkm, Nat.choose_symm hk1] at hstep
  exact hstep.symm

/-- Lower binomial shift bound: for `u ≤ s ≤ N`,
`(N - u).choose (s - u) * N ^ u ≤ N.choose s * s ^ u`. -/
theorem choose_sub_mul_pow_le {N s u : ℕ} (hus : u ≤ s) (hsN : s ≤ N) :
    (N - u).choose (s - u) * N ^ u ≤ N.choose s * s ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hu_le_s : u ≤ s := Nat.le_of_succ_le hus
    have hstep_base := mul_choose_sub_one (n := N - u) (k := s - u) (by omega) (by omega)
    have hNu_pos : 0 < N - u := by omega
    have h1 : (N - (u + 1)).choose (s - (u + 1)) * N ≤ (N - u).choose (s - u) * s := by
      apply Nat.le_of_mul_le_mul_left _ hNu_pos
      calc
        (N - u) * ((N - (u + 1)).choose (s - (u + 1)) * N)
          = ((N - u) * (N - u - 1).choose (s - u - 1)) * N := by
            have hN1 : N - (u + 1) = N - u - 1 := by omega
            have hs1 : s - (u + 1) = s - u - 1 := by omega
            rw [hN1, hs1]
            ring
        _ = ((s - u) * (N - u).choose (s - u)) * N := by rw [hstep_base]
        _ = (N - u).choose (s - u) * ((s - u) * N) := by ring
        _ ≤ (N - u).choose (s - u) * (s * (N - u)) := by
            refine Nat.mul_le_mul_left _ ?_
            have hsuN : u * s ≤ u * N := Nat.mul_le_mul_left u hsN
            zify [hu_le_s, Nat.le_trans hu_le_s hsN]
            linarith
        _ = (N - u) * ((N - u).choose (s - u) * s) := by ring
    calc
      (N - (u + 1)).choose (s - (u + 1)) * N ^ (u + 1)
        = ((N - (u + 1)).choose (s - (u + 1)) * N) * N ^ u := by rw [pow_succ']; ring
      _ ≤ ((N - u).choose (s - u) * s) * N ^ u := Nat.mul_le_mul_right _ h1
      _ = ((N - u).choose (s - u) * N ^ u) * s := by ring
      _ ≤ (N.choose s * s ^ u) * s := Nat.mul_le_mul_right _ (ih hu_le_s)
      _ = N.choose s * s ^ (u + 1) := by rw [pow_succ']; ring

/-- Monotonicity of `(N - 2 * u).choose (s - u) ≤ (N - u).choose (s - u)`. -/
theorem choose_sub_two_mul_le (N s u : ℕ) :
    (N - 2 * u).choose (s - u) ≤ (N - u).choose (s - u) :=
  Nat.choose_le_choose _ (by omega)

/-- Combined lower binomial shift bound with `2 * u` removed from `N`. -/
theorem choose_sub_two_mul_mul_pow_le {N s u : ℕ} (hus : u ≤ s) (hsN : s ≤ N) :
    (N - 2 * u).choose (s - u) * N ^ u ≤ N.choose s * s ^ u :=
  le_trans (Nat.mul_le_mul_right _ (choose_sub_two_mul_le N s u))
    (choose_sub_mul_pow_le hus hsN)

private lemma choose_mul_pow_le_choose_sub_one {N s u : ℕ} (hu : 2 * u ≤ s) (hsN : s ≤ N) :
    N.choose s * s ^ u ≤ 2 ^ u * N ^ u * (N - u).choose (s - u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hu' : 2 * u ≤ s := by omega
    have hstep_base := mul_choose_sub_one (n := N - u) (k := s - u) (by omega) (by omega)
    have h1 : (N - u).choose (s - u) * s ≤ 2 * N * (N - (u + 1)).choose (s - (u + 1)) := by
      have h2s : s ≤ 2 * (s - u) := by omega
      have hN1 : N - (u + 1) = N - u - 1 := by omega
      have hs1 : s - (u + 1) = s - u - 1 := by omega
      calc
        (N - u).choose (s - u) * s
          ≤ (N - u).choose (s - u) * (2 * (s - u)) := Nat.mul_le_mul_left _ h2s
        _ = 2 * ((s - u) * (N - u).choose (s - u)) := by ring
        _ = 2 * ((N - u) * (N - u - 1).choose (s - u - 1)) := by rw [← hstep_base]
        _ ≤ 2 * (N * (N - (u + 1)).choose (s - (u + 1))) := by
            rw [← hN1, ← hs1]
            exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
        _ = 2 * N * (N - (u + 1)).choose (s - (u + 1)) := by ring
    calc
      N.choose s * s ^ (u + 1)
        = (N.choose s * s ^ u) * s := by rw [pow_succ']; ring
      _ ≤ (2 ^ u * N ^ u * (N - u).choose (s - u)) * s := Nat.mul_le_mul_right _ (ih hu')
      _ = 2 ^ u * N ^ u * ((N - u).choose (s - u) * s) := by ring
      _ ≤ 2 ^ u * N ^ u * (2 * N * (N - (u + 1)).choose (s - (u + 1))) :=
            Nat.mul_le_mul_left _ h1
      _ = 2 ^ (u + 1) * N ^ (u + 1) * (N - (u + 1)).choose (s - (u + 1)) := by
            rw [pow_succ', pow_succ']; ring

private lemma choose_shift_four_pow {N s u : ℕ} (hus : u ≤ s) (hsN : 2 * s ≤ N)
    (huN : 4 * u ≤ N) :
    (N - u).choose (s - u) ≤ 4 ^ u * (N - 2 * u).choose (s - u) := by
  have hstep : ∀ i : ℕ, i ≤ u →
      (N - 2 * u + i).choose (s - u) ≤ 4 ^ i * (N - 2 * u).choose (s - u) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i ≤ u := Nat.le_of_succ_le hi
      have hm_ge : s - u ≤ N - 2 * u + i := by omega
      have hmul := choose_add_one_mul (m := N - 2 * u + i) (k := s - u) hm_ge
      have hden_pos : 0 < N - 2 * u + i + 1 - (s - u) := by omega
      have hbound : N - 2 * u + i + 1 ≤ 4 * (N - 2 * u + i + 1 - (s - u)) := by omega
      have h1 : (N - 2 * u + (i + 1)).choose (s - u) ≤
          4 * (N - 2 * u + i).choose (s - u) := by
        apply Nat.le_of_mul_le_mul_left _ hden_pos
        have hadd : N - 2 * u + (i + 1) = N - 2 * u + i + 1 := by omega
        rw [hadd, hmul]
        calc
          (N - 2 * u + i + 1) * (N - 2 * u + i).choose (s - u)
            ≤ 4 * (N - 2 * u + i + 1 - (s - u)) * (N - 2 * u + i).choose (s - u) :=
              Nat.mul_le_mul_right _ hbound
          _ = (N - 2 * u + i + 1 - (s - u)) * (4 * (N - 2 * u + i).choose (s - u)) := by ring
      calc
        (N - 2 * u + (i + 1)).choose (s - u)
          ≤ 4 * (N - 2 * u + i).choose (s - u) := h1
        _ ≤ 4 * (4 ^ i * (N - 2 * u).choose (s - u)) := Nat.mul_le_mul_left 4 (ih hi')
        _ = 4 ^ (i + 1) * (N - 2 * u).choose (s - u) := by rw [pow_succ']; ring
  have hNu : N - u = N - 2 * u + u := by omega
  rw [hNu]
  exact hstep u le_rfl

/-- Upper binomial shift bound: under `2 * u ≤ s`, `2 * s ≤ N`, and `4 * u ≤ N`,
`N.choose s * s ^ u ≤ 8 ^ u * N ^ u * (N - 2 * u).choose (s - u)`. -/
theorem choose_mul_pow_le_choose_sub {N s u : ℕ} (hu : 2 * u ≤ s) (hsN : 2 * s ≤ N)
    (huN : 4 * u ≤ N) :
    N.choose s * s ^ u ≤ 8 ^ u * N ^ u * (N - 2 * u).choose (s - u) := by
  have hus : u ≤ s := by omega
  have hsN' : s ≤ N := by omega
  have h1 := choose_mul_pow_le_choose_sub_one hu hsN'
  have h2 := choose_shift_four_pow hus hsN huN
  calc
    N.choose s * s ^ u
      ≤ 2 ^ u * N ^ u * (N - u).choose (s - u) := h1
    _ ≤ 2 ^ u * N ^ u * (4 ^ u * (N - 2 * u).choose (s - u)) := Nat.mul_le_mul_left _ h2
    _ = 8 ^ u * N ^ u * (N - 2 * u).choose (s - u) := by
        have h8 : (8 : ℕ) ^ u = 2 ^ u * 4 ^ u := by
          rw [← mul_pow]
          norm_num
        rw [h8]
        ring

/-- Basic integer floor bounds for `s = ⌊N ^ (1 - 2 / k)⌋` when `3 ≤ k`, `8 ≤ N`, and
`3 ^ k ≤ N ^ 2`. -/
theorem floor_rpow_one_sub_bounds {N k : ℕ} (hk : 3 ≤ k) (hN : 8 ≤ N) (hN3 : 3 ^ k ≤ N ^ 2) :
    let s := Nat.floor ((N : ℝ) ^ (1 - 2 / (k : ℝ)))
    2 ≤ s ∧ (s : ℝ) ≤ (N : ℝ) ^ (1 - 2 / (k : ℝ)) ∧
      (1 / 2 : ℝ) * (N : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ (s : ℝ) ∧ 3 * s ≤ N := by
  intro s
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hN_real : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hexp_ge : (1 / 3 : ℝ) ≤ 1 - 2 / (k : ℝ) := by
    have hdiv : 2 / (k : ℝ) ≤ 2 / 3 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk_real
    linarith
  have hrpow_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 - 2 / (k : ℝ)) := by
    have h8 : ((8 : ℝ) ^ (1 / 3 : ℝ)) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hN_real (by norm_num)
    have h2 : ((8 : ℝ) ^ (1 / 3 : ℝ)) = 2 := by
      have h23 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h23, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hexp_mono : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 - 2 / (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_ge
    linarith
  have hs_ge2 : 2 ≤ s := (Nat.le_floor_iff (by linarith)).mpr hrpow_ge2
  have hs_le : (s : ℝ) ≤ (N : ℝ) ^ (1 - 2 / (k : ℝ)) :=
    Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  have hs_half : (1 / 2 : ℝ) * (N : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ (s : ℝ) := by
    have hlt : (N : ℝ) ^ (1 - 2 / (k : ℝ)) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    have hs_ge2_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
    linarith
  have h3s : 3 * s ≤ N := by
    have hN3_real : (3 : ℝ) ^ (k : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
      have hcast : ((3 : ℕ) : ℝ) ^ k ≤ ((N : ℕ) : ℝ) ^ 2 := by exact_mod_cast hN3
      simpa using hcast
    have hpow_inv : ((3 : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) ≤ ((N : ℝ) ^ (2 : ℝ)) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hN3_real (by positivity)
    have h3_le : (3 : ℝ) ≤ (N : ℝ) ^ (2 / (k : ℝ)) := by
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hN_pos.le] at hpow_inv
      have hkk : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_pos.ne'
      have h2k : (2 : ℝ) * (1 / (k : ℝ)) = 2 / (k : ℝ) := by ring
      rw [hkk, h2k, Real.rpow_one] at hpow_inv
      exact hpow_inv
    have hmul_rpow :
        (3 : ℝ) * (N : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ (N : ℝ) := by
      calc
        (3 : ℝ) * (N : ℝ) ^ (1 - 2 / (k : ℝ))
          ≤ (N : ℝ) ^ (2 / (k : ℝ)) * (N : ℝ) ^ (1 - 2 / (k : ℝ)) := by
            gcongr
        _ = (N : ℝ) ^ (2 / (k : ℝ) + (1 - 2 / (k : ℝ))) :=
            (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ (1 : ℝ) := by ring_nf
        _ = (N : ℝ) := Real.rpow_one (N : ℝ)
    have h3s_real : ((3 * s : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h3s_real
  exact ⟨hs_ge2, hs_le, hs_half, h3s⟩

/-! ### Coprime Integer Multiplication Bijection -/

/-- If `Fintype.card G` is coprime to `t!` and `0 < |ℓ| ≤ t`, then integer multiplication
`d ↦ ℓ • d` is a bijection on `G`. -/
theorem mul_bijective_of_coprime {G : Type*} [AddCommGroup G] [Fintype G] {t : ℕ}
    (hcop : Nat.Coprime (Fintype.card G) t.factorial) {ℓ : ℤ} (hℓ0 : ℓ ≠ 0)
    (hℓt : ℓ.natAbs ≤ t) : Function.Bijective (fun d : G ↦ ℓ • d) := by
  have hdvd : ℓ.natAbs ∣ t.factorial :=
    Nat.dvd_factorial (Int.natAbs_pos.mpr hℓ0) hℓt
  have hcop_abs : Nat.Coprime (Fintype.card G) ℓ.natAbs :=
    hcop.coprime_dvd_right hdvd
  have hgcd : Int.gcd (Fintype.card G : ℤ) ℓ = 1 := by
    simpa [Int.gcd] using hcop_abs
  have hisCop : IsCoprime (Fintype.card G : ℤ) ℓ :=
    Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  rcases hisCop with ⟨u, v, huv⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun d ↦ v • d, ?_, ?_⟩
  · intro d
    have hcard0 : (Fintype.card G : ℤ) • d = 0 := by
      rw [natCast_zsmul, card_nsmul_eq_zero]
    calc
      v • (ℓ • d) = (v * ℓ) • d := (mul_smul v ℓ d).symm
      _ = (1 - u * (Fintype.card G : ℤ)) • d := by
          have hvl : v * ℓ = 1 - u * (Fintype.card G : ℤ) := by linarith
          rw [hvl]
      _ = (1 : ℤ) • d - (u * (Fintype.card G : ℤ)) • d := sub_smul _ _ _
      _ = d - u • ((Fintype.card G : ℤ) • d) := by rw [one_smul, mul_smul]
      _ = d := by rw [hcard0, smul_zero, sub_zero]
  · intro d
    have hcard0 : (Fintype.card G : ℤ) • d = 0 := by
      rw [natCast_zsmul, card_nsmul_eq_zero]
    calc
      ℓ • (v • d) = (v * ℓ) • d := by rw [← mul_smul, mul_comm]
      _ = (1 - u * (Fintype.card G : ℤ)) • d := by
          have hvl : v * ℓ = 1 - u * (Fintype.card G : ℤ) := by linarith
          rw [hvl]
      _ = (1 : ℤ) • d - (u * (Fintype.card G : ℤ)) • d := sub_smul _ _ _
      _ = d - u • ((Fintype.card G : ℤ) • d) := by rw [one_smul, mul_smul]
      _ = d := by rw [hcard0, smul_zero, sub_zero]

end Papers.arxiv_2304_03234
