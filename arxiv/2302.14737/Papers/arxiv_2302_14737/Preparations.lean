module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Dmitrii Zakharov, "On the
   Erd\H{o}s--Ginzburg--Ziv Problem in large dimension", arXiv:2302.14737,
   https://arxiv.org/abs/2302.14737. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PolynomialMethod.MulticolorSumFree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Sum Subsets with Bounded Multiplicity and Rainbow Set Partitions

This module formalizes the foundational notation and preparatory combinatorial and slice-rank
results of Sauermann and Zakharov (*On the Erdős–Ginzburg–Ziv Problem in large dimension*,
`arXiv:2302.14737v1`) under standard Lean axioms:

1. **Zero-Sum `p`-Element Subsets and Set Cover Numbers**:
   - `ContainsZeroSumSubset A p` expresses the existence of `p` distinct elements of `A` summing to
     `0`, with equivalence to `p`-element zero-sum subsets
     (`containsZeroSumSubset_iff_exists_finset`) and monotonicity (`ContainsZeroSumSubset.mono`).
   - `HasSetCoverLe S F m` and `setCoverNumber S F` formalize set covers of a finite family `F`
     inside a finite ground set `S`, together with negation via disjointness
     (`not_hasSetCoverLe_iff`) and the threshold characterization `setCoverNumber_le_iff`.
2. **Multicoloured Sum-Free Bound and Bounded-Multiplicity Zero-Sum Tuples**:
   - `thm_multicolor_sum_free` connects the `k`-coloured sum-free constant `multicolorSumFreeConst`
     to lists of `k`-tuples in `Fin n → ZMod p` whose diagonal sums are the unique zero sums, and
     `exists_nonconstant_zeroSum_of_four_pow_le` deduces the existence of a nonconstant zero-sum
     `p`-tuple whenever `(4 : ℝ) ^ n ≤ (#A : ℝ)`.
   - `claim_set_A_prime` extracts an integer `ℓ ∈ [1, p]` and a subset `A' ⊆ A` attaining more than
     `C ^ n` pairwise support-disjoint zero-sum `p`-tuples of support size `ℓ` while forbidding
     zero-sum `p`-tuples in `A'` of larger support size.
   - `prop_repetitions_solutions_const` and `prop_repetitions_solutions` prove that every subset
     `A ⊆ Fin n → ZMod p` with `(p : ℝ) ^ 2 * (multicolorRepetitionConst lam) ^ n < (#A : ℝ)`
     contains a zero-sum `p`-tuple in which every vector occurs at most `lam * p` times.
3. **Partitioning into Rainbow Subsets**:
   - `lem_rainbow_sets` partitions any coloured `k`-element finite set `S` whose colour classes have
     size at most `k / ℓ` into `k / ℓ` rainbow parts of size `ℓ` and one rainbow remainder part of
     size `k - (k / ℓ) * ℓ`.

## Main declarations

* `Papers.arxiv_2302_14737.ContainsZeroSumSubset`,
  `Papers.arxiv_2302_14737.containsZeroSumSubset_def`,
  `Papers.arxiv_2302_14737.containsZeroSumSubset_iff_exists_finset`,
  `Papers.arxiv_2302_14737.ContainsZeroSumSubset.mono`:
  zero-sum `p`-tuples of distinct elements and `p`-element zero-sum subsets.
* `Papers.arxiv_2302_14737.HasSetCoverLe`,
  `Papers.arxiv_2302_14737.hasSetCoverLe_def`,
  `Papers.arxiv_2302_14737.not_hasSetCoverLe_iff`,
  `Papers.arxiv_2302_14737.HasSetCoverLe.mono_right`,
  `Papers.arxiv_2302_14737.setCoverNumber`,
  `Papers.arxiv_2302_14737.setCoverNumber_def`,
  `Papers.arxiv_2302_14737.setCoverNumber_le_iff`:
  bounded set covers and the set cover number of a finite set family.
* `Papers.arxiv_2302_14737.thm_multicolor_sum_free`,
  `Papers.arxiv_2302_14737.exists_nonconstant_zeroSum_of_four_pow_le`:
  `k`-coloured sum-free bound in `Fin n → ZMod p` and the `4 ^ n` nonconstant zero-sum consequence.
* `Papers.arxiv_2302_14737.claim_set_A_prime`,
  `Papers.arxiv_2302_14737.prop_repetitions_solutions_const`,
  `Papers.arxiv_2302_14737.prop_repetitions_solutions`:
  iterative support-pruning claim and bounded-multiplicity zero-sum `p`-tuples.
* `Papers.arxiv_2302_14737.lem_rainbow_sets`:
  equitable rainbow set partition under bounded colour multiplicity.

## Source correspondence

Corresponds to the Section 1 notation paragraph and Section 3 of
`main.tex` (`arXiv:2302.14737v1`):
* Section 1, Notation: `ContainsZeroSumSubset`, `HasSetCoverLe`, `setCoverNumber`.
* Subsection 3.1:
  * `\label{thm-mulitcolor-sum-free}` -> `thm_multicolor_sum_free`, together with the immediate
    `4 ^ n` consequence -> `exists_nonconstant_zeroSum_of_four_pow_le`.
  * `\label{claim-set-A-prime}` -> `claim_set_A_prime`.
  * `\label{prop-repetitions-solutions}` -> `prop_repetitions_solutions_const` and
    `prop_repetitions_solutions`.
* Subsection 3.2:
  * `\label{lem-rainbow-sets}` -> `lem_rainbow_sets`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2302_14737

/-! ### 1. Zero-Sum Subsets and Set Cover Numbers -/

/-- A finite subset `A` of an additive commutative monoid `G` contains `p` distinct elements summing
to zero: there is an injective tuple `x : Fin p → G` with values in `A` and `∑ i, x i = 0`. -/
def ContainsZeroSumSubset {G : Type*} [AddCommMonoid G] (A : Finset G) (p : ℕ) : Prop :=
  ∃ x : Fin p → G, Function.Injective x ∧ (∀ i, x i ∈ A) ∧ ∑ i, x i = 0

/-- Definitional unfolding of `ContainsZeroSumSubset`. -/
theorem containsZeroSumSubset_def {G : Type*} [AddCommMonoid G] (A : Finset G) (p : ℕ) :
    ContainsZeroSumSubset A p ↔
      ∃ x : Fin p → G, Function.Injective x ∧ (∀ i, x i ∈ A) ∧ ∑ i, x i = 0 := by
  rfl

/-- `ContainsZeroSumSubset A p` is equivalent to the existence of a `p`-element subset `B ⊆ A`
whose elements sum to `0`. -/
@[simp, grind =]
theorem containsZeroSumSubset_iff_exists_finset {G : Type*} [AddCommMonoid G]
    {A : Finset G} {p : ℕ} :
    ContainsZeroSumSubset A p ↔ ∃ B ⊆ A, #B = p ∧ ∑ v ∈ B, v = 0 := by
  classical
  constructor
  · rintro ⟨x, hinj, hxA, hsum⟩
    refine ⟨Finset.univ.image x, Finset.image_subset_iff.mpr fun i _ ↦ hxA i, ?_, ?_⟩
    · simpa using Finset.card_image_of_injective Finset.univ hinj
    · rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h, hsum]
  · rintro ⟨B, hBA, hcard, hsum⟩
    let e : Fin p ≃ B := (B.equivFin.trans (finCongr hcard)).symm
    refine ⟨fun i ↦ (e i : G), Subtype.val_injective.comp e.injective, fun i ↦ hBA (e i).2, ?_⟩
    have hcomp : (∑ i : Fin p, (e i : G)) = ∑ b : B, (b : G) :=
      Equiv.sum_comp e fun b : B ↦ (b : G)
    rw [hcomp, Finset.sum_coe_sort B fun x ↦ x, hsum]

/-- Monotonicity of `ContainsZeroSumSubset` with respect to subset inclusion. -/
theorem ContainsZeroSumSubset.mono {G : Type*} [AddCommMonoid G] {A' A : Finset G} {p : ℕ}
    (h : A' ⊆ A) : ContainsZeroSumSubset A' p → ContainsZeroSumSubset A p := by
  rintro ⟨x, hinj, hxA', hsum⟩
  exact ⟨x, hinj, fun i ↦ h (hxA' i), hsum⟩

/-- A finite family `F` of subsets has a set cover inside `S` of cardinality at most `m` if some
subset `Z ⊆ S` with `#Z ≤ m` meets every `X ∈ F`. -/
def HasSetCoverLe {α : Type*} [DecidableEq α] (S : Finset α) (F : Finset (Finset α)) (m : ℕ) :
    Prop :=
  ∃ Z ⊆ S, #Z ≤ m ∧ ∀ X ∈ F, (X ∩ Z).Nonempty

/-- Definitional unfolding of `HasSetCoverLe`. -/
theorem hasSetCoverLe_def {α : Type*} [DecidableEq α] (S : Finset α) (F : Finset (Finset α))
    (m : ℕ) :
    HasSetCoverLe S F m ↔ ∃ Z ⊆ S, #Z ≤ m ∧ ∀ X ∈ F, (X ∩ Z).Nonempty := by
  rfl

/-- `F` has no cover in `S` of size at most `m` if and only if every subset `Z ⊆ S` of size at most
`m` is disjoint from at least one member `X ∈ F`. -/
@[simp]
theorem not_hasSetCoverLe_iff {α : Type*} [DecidableEq α] {S : Finset α} {F : Finset (Finset α)}
    {m : ℕ} :
    ¬ HasSetCoverLe S F m ↔ ∀ Z ⊆ S, #Z ≤ m → ∃ X ∈ F, Disjoint X Z := by
  simp only [HasSetCoverLe, Finset.disjoint_iff_inter_eq_empty,
    ← Finset.not_nonempty_iff_eq_empty]
  push Not
  rfl

/-- Monotonicity of `HasSetCoverLe` in the size bound `m`. -/
theorem HasSetCoverLe.mono_right {α : Type*} [DecidableEq α] {S : Finset α}
    {F : Finset (Finset α)} {m m' : ℕ} (h : m ≤ m') :
    HasSetCoverLe S F m → HasSetCoverLe S F m' := by
  rintro ⟨Z, hZS, hcard, hhit⟩
  exact ⟨Z, hZS, hcard.trans h, hhit⟩

/-- The set cover number of a finite set family `F` inside a ground set `S`, defined as the smallest
`m : ℕ` for which `HasSetCoverLe S F m` holds. -/
noncomputable def setCoverNumber {α : Type*} [DecidableEq α] (S : Finset α)
    (F : Finset (Finset α)) : ℕ :=
  sInf {m : ℕ | HasSetCoverLe S F m}

/-- Definitional unfolding of `setCoverNumber`. -/
theorem setCoverNumber_def {α : Type*} [DecidableEq α] (S : Finset α) (F : Finset (Finset α)) :
    setCoverNumber S F = sInf {m : ℕ | HasSetCoverLe S F m} := by
  rfl

/-- When every `X ∈ F` intersects the ground set `S`, `setCoverNumber S F ≤ m` holds if and only if
`HasSetCoverLe S F m`. -/
@[simp]
theorem setCoverNumber_le_iff {α : Type*} [DecidableEq α] {S : Finset α} {F : Finset (Finset α)}
    (hF : ∀ X ∈ F, (X ∩ S).Nonempty) {m : ℕ} :
    setCoverNumber S F ≤ m ↔ HasSetCoverLe S F m := by
  constructor
  · intro hle
    have hne : {k : ℕ | HasSetCoverLe S F k}.Nonempty :=
      ⟨#S, S, Finset.Subset.rfl, le_rfl, hF⟩
    exact (Nat.sInf_mem hne).mono_right hle
  · exact fun hm ↦ Nat.sInf_le hm

/-! ### 2. `k`-Coloured Sum-Free Bound and Nonconstant Zero-Sum Tuples -/

private lemma zmod_nsmul_pi_eq_zero {p n : ℕ} (v : Fin n → ZMod p) : p • v = 0 := by
  ext r
  simp [nsmul_eq_mul, CharP.cast_eq_zero]

/-- For `3 ≤ k`, a prime `p`, and `1 ≤ n`, any list of `L` `k`-tuples in `Fin n → ZMod p` whose
zero-sum combinations occur exclusively along the diagonal satisfies
`(L : ℝ) ≤ (multicolorSumFreeConst p k) ^ n` with `multicolorSumFreeConst p k < p`. -/
theorem thm_multicolor_sum_free {k p n L : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (hn : 1 ≤ n)
    (x : Fin L → Fin k → (Fin n → ZMod p))
    (hdiag : ∀ j : Fin k → Fin L, (∑ s : Fin k, x (j s) s = 0) ↔ ∀ a b : Fin k, j a = j b) :
    (L : ℝ) ≤ (multicolorSumFreeConst p k) ^ n ∧ multicolorSumFreeConst p k < (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨?_, multicolorSumFreeConst_lt_prime hp hk⟩
  simpa using ZMod.card_le_multicolorSumFreeConst_pow_of_diag_zeroSum
    (p := p) (k := k) (n := m + 1) (by omega) x hdiag

private lemma multicolorSumFreeConst_self_lt_four {p : ℕ} (hp : 1 ≤ p) :
    multicolorSumFreeConst p p < 4 := by
  have hγ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine (multicolorSumFreeConst_le_of_mem_Ioo p p hγ).trans_lt ?_
  have hgs := geom_sum_mul_neg (1 / 2 : ℝ) p
  have hp_pow : 0 < (1 / 2 : ℝ) ^ p := by positivity
  have hnum_lt : ∑ i ∈ Finset.range p, (1 / 2 : ℝ) ^ i < 2 := by linarith
  have hexp_le : ((p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ 1 := by
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    rw [div_le_one hp_pos]
    exact_mod_cast Nat.sub_le p 1
  have hden_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
  have hden_pos : 0 < (1 / 2 : ℝ) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by linarith
  rw [div_lt_iff₀ hden_pos]
  linarith

/-- For every prime `p` and `1 ≤ n`, every subset `A ⊆ Fin n → ZMod p` of size at least `4 ^ n`
contains a nonconstant `p`-tuple summing to zero. -/
theorem exists_nonconstant_zeroSum_of_four_pow_le {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod p)} (hA : (4 : ℝ) ^ n ≤ (#A : ℝ)) :
    ∃ y : Fin p → (Fin n → ZMod p), (∀ i, y i ∈ A) ∧ ∑ i, y i = 0 ∧ ¬ ∀ a b, y a = y b := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · exfalso
    have hcard_nat : #A ≤ 2 ^ n := by
      simpa using A.card_le_univ
    have hcard_real : (#A : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hcard_nat
    have hpow_lt : (2 : ℝ) ^ n < (4 : ℝ) ^ n :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    linarith
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    by_contra hnone
    push Not at hnone
    let e : Fin #A ≃ A := A.equivFin.symm
    let x : Fin #A → Fin p → (Fin n → ZMod p) := fun u _ ↦ (e u : Fin n → ZMod p)
    have hdiag : ∀ j : Fin p → Fin #A,
        (∑ s : Fin p, x (j s) s = 0) ↔ ∀ a b : Fin p, j a = j b := by
      intro j
      constructor
      · intro hsum a b
        have heq := hnone (fun s ↦ (e (j s) : Fin n → ZMod p)) (fun s ↦ (e (j s)).2) hsum a b
        exact e.injective (Subtype.ext heq)
      · intro hall
        let i₀ : Fin p := ⟨0, by omega⟩
        have hj : ∀ s : Fin p, x (j s) s = (e (j i₀) : Fin n → ZMod p) := fun s ↦
          congrArg (fun u ↦ (e u : Fin n → ZMod p)) (hall s i₀)
        simp_rw [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        exact zmod_nsmul_pi_eq_zero _
    have hbound := (thm_multicolor_sum_free hp3 hp hn x hdiag).1
    have hlt4 : multicolorSumFreeConst p p < 4 :=
      multicolorSumFreeConst_self_lt_four (by omega)
    have hpow_lt : (multicolorSumFreeConst p p) ^ n < (4 : ℝ) ^ n :=
      pow_lt_pow_left₀ hlt4 (multicolorSumFreeConst_nonneg p p) (by omega)
    linarith

/-! ### 3. Iterative Support Pruning and Bounded-Multiplicity Zero-Sum Tuples -/

private lemma claim_set_A_prime_aux {p n : ℕ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 ≤ C) :
    ∀ (j : ℕ) (B : Finset (Fin n → ZMod p)),
      (j : ℝ) * (p : ℝ) * C ^ n < (#B : ℝ) →
      (∀ y : Fin p → (Fin n → ZMod p),
        (∀ i, y i ∈ B) → ∑ i, y i = 0 → #(Finset.univ.image y) ≤ j) →
      ∃ ℓ ∈ Finset.Icc 1 j, ∃ A' ⊆ B,
        (∃ C_sol : Finset (Fin p → (Fin n → ZMod p)),
          C ^ n < (#C_sol : ℝ) ∧
          (∀ y ∈ C_sol, (∀ i, y i ∈ A') ∧ ∑ i, y i = 0 ∧ #(Finset.univ.image y) = ℓ) ∧
          (C_sol : Set (Fin p → (Fin n → ZMod p))).Pairwise
            (fun y y' ↦ Disjoint (Finset.univ.image y) (Finset.univ.image y'))) ∧
        (∀ y : Fin p → (Fin n → ZMod p),
          (∀ i, y i ∈ A') → ∑ i, y i = 0 → #(Finset.univ.image y) ≤ ℓ)
  | 0, B, hB_card, hB_ub => by
    exfalso
    have hB_pos : 0 < #B := by
      have : (0 : ℝ) < (#B : ℝ) := by simpa using hB_card
      exact_mod_cast this
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hB_pos
    let y : Fin p → (Fin n → ZMod p) := fun _ ↦ v
    have hy_sum : ∑ i : Fin p, y i = 0 := by
      simpa [y] using zmod_nsmul_pi_eq_zero v
    have hy_ub := hB_ub y (fun _ ↦ hv) hy_sum
    have hy_ne : (Finset.univ.image y).Nonempty :=
      ⟨v, Finset.mem_image.mpr ⟨⟨0, hp⟩, Finset.mem_univ _, rfl⟩⟩
    have hy_pos : 0 < #(Finset.univ.image y) := Finset.card_pos.mpr hy_ne
    omega
  | j + 1, B, hB_card, hB_ub => by
    classical
    let S_all : Finset (Fin p → (Fin n → ZMod p)) :=
      (Fintype.piFinset fun _ : Fin p ↦ B).filter fun y ↦
        ∑ i, y i = 0 ∧ #(Finset.univ.image y) = j + 1
    let fam : Finset (Finset (Fin p → (Fin n → ZMod p))) :=
      S_all.powerset.filter fun M ↦
        (M : Set (Fin p → (Fin n → ZMod p))).Pairwise
          (fun y y' ↦ Disjoint (Finset.univ.image y) (Finset.univ.image y'))
    have hfam_ne : fam.Nonempty := ⟨∅, by simp [fam]⟩
    obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image fam Finset.card hfam_ne
    have hM_sub : M ⊆ S_all := Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1
    have hM_disj : (M : Set (Fin p → (Fin n → ZMod p))).Pairwise
        (fun y y' ↦ Disjoint (Finset.univ.image y) (Finset.univ.image y')) :=
      (Finset.mem_filter.mp hM_mem).2
    have hCn : 0 ≤ C ^ n := pow_nonneg hC n
    by_cases hM_gt : ⌊C ^ n⌋₊ < #M
    · have hM_real : C ^ n < (#M : ℝ) := (Nat.floor_lt hCn).mp hM_gt
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, B, Finset.Subset.rfl,
        ⟨M, hM_real, ?_, hM_disj⟩, hB_ub⟩
      intro y hyM
      have hyS := Finset.mem_filter.mp (hM_sub hyM)
      exact ⟨Fintype.mem_piFinset.mp hyS.1, hyS.2.1, hyS.2.2⟩
    · push Not at hM_gt
      let U : Finset (Fin n → ZMod p) := M.biUnion fun y ↦ Finset.univ.image y
      let B' : Finset (Fin n → ZMod p) := B \ U
      have hU_card : #U ≤ p * #M := by
        calc #U ≤ ∑ y ∈ M, #(Finset.univ.image y) := Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ M, p := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              exact Finset.card_image_le.trans (by simp)
          _ = #M * p := by simp
          _ = p * #M := Nat.mul_comm _ _
      have hB_le : #B ≤ #B' + #U := by
        have hsub : B ⊆ B' ∪ U := by
          intro x hx
          by_cases hxU : x ∈ U
          · exact Finset.mem_union_right _ hxU
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hU_real : (#U : ℝ) ≤ (p : ℝ) * C ^ n := by
        have h1 : (#U : ℝ) ≤ (p : ℝ) * (#M : ℝ) := by exact_mod_cast hU_card
        have h2 : (#M : ℝ) ≤ C ^ n :=
          (Nat.cast_le.mpr hM_gt).trans (Nat.floor_le hCn)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg p))
      have hB'_card : (j : ℝ) * (p : ℝ) * C ^ n < (#B' : ℝ) := by
        have hB_real : (#B : ℝ) ≤ (#B' : ℝ) + (#U : ℝ) := by exact_mod_cast hB_le
        have hcast : ((j + 1 : ℕ) : ℝ) * (p : ℝ) * C ^ n =
            (j : ℝ) * (p : ℝ) * C ^ n + (p : ℝ) * C ^ n := by push_cast; ring
        linarith
      have hB'_ub : ∀ y : Fin p → (Fin n → ZMod p),
          (∀ i, y i ∈ B') → ∑ i, y i = 0 → #(Finset.univ.image y) ≤ j := by
        intro y hyB' hysum
        have hyB : ∀ i, y i ∈ B := fun i ↦ (Finset.mem_sdiff.mp (hyB' i)).1
        have hle := hB_ub y hyB hysum
        by_contra hgt
        have heq : #(Finset.univ.image y) = j + 1 := by omega
        have hyS : y ∈ S_all :=
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hyB, hysum, heq⟩
        have hy_disj : ∀ y' ∈ M, Disjoint (Finset.univ.image y) (Finset.univ.image y') := by
          intro y' hy'
          refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw1
          have hwU : y i ∈ U := Finset.mem_biUnion.mpr ⟨y', hy', hw2⟩
          exact (Finset.mem_sdiff.mp (hyB' i)).2 hwU
        have hy_not_mem : y ∉ M := by
          intro hyM
          have hself := hy_disj y hyM
          rw [Finset.disjoint_self_iff_empty] at hself
          simp [hself] at heq
        have hins_mem : insert y M ∈ fam := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
          · exact Finset.insert_subset_iff.mpr ⟨hyS, hM_sub⟩
          · rw [Finset.coe_insert]
            exact hM_disj.insert fun y' hy' _ ↦ ⟨hy_disj y' hy', (hy_disj y' hy').symm⟩
        have hcard_le := hM_max (insert y M) hins_mem
        rw [Finset.card_insert_of_notMem hy_not_mem] at hcard_le
        omega
      obtain ⟨ℓ, hℓ, A', hA'B', hsol, hub⟩ := claim_set_A_prime_aux hp hC j B' hB'_card hB'_ub
      exact ⟨ℓ, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, by
        have := (Finset.mem_Icc.mp hℓ).2; omega⟩,
        A', hA'B'.trans Finset.sdiff_subset, hsol, hub⟩

/-- Given `1 ≤ p`, `0 ≤ C`, and `A ⊆ Fin n → ZMod p` with `p ^ 2 * C ^ n < #A`, there exist
`ℓ ∈ [1, p]` and `A' ⊆ A` admitting more than `C ^ n` pairwise support-disjoint zero-sum `p`-tuples
of support size `ℓ` while containing no zero-sum `p`-tuples of support size greater than `ℓ`. -/
theorem claim_set_A_prime {p n : ℕ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    {A : Finset (Fin n → ZMod p)} (hA : (p : ℝ) ^ 2 * C ^ n < (#A : ℝ)) :
    ∃ ℓ ∈ Finset.Icc 1 p, ∃ A' ⊆ A,
      (∃ C_sol : Finset (Fin p → (Fin n → ZMod p)),
        C ^ n < (#C_sol : ℝ) ∧
        (∀ y ∈ C_sol, (∀ i, y i ∈ A') ∧ ∑ i, y i = 0 ∧ #(Finset.univ.image y) = ℓ) ∧
        (C_sol : Set (Fin p → (Fin n → ZMod p))).Pairwise
          (fun y y' ↦ Disjoint (Finset.univ.image y) (Finset.univ.image y'))) ∧
      (∀ y : Fin p → (Fin n → ZMod p),
        (∀ i, y i ∈ A') → ∑ i, y i = 0 → #(Finset.univ.image y) ≤ ℓ) := by
  refine claim_set_A_prime_aux hp hC p A ?_ ?_
  · linarith [show (p : ℝ) * (p : ℝ) * C ^ n = (p : ℝ) ^ 2 * C ^ n by ring]
  · intro y _ _
    exact Finset.card_image_le.trans (by simp)

private lemma exists_perm_prefix_const {α : Type*} [DecidableEq α] {p r : ℕ} (hrp : r ≤ p)
    (y : Fin p → α) (v : α) (hr : r ≤ #{i : Fin p | y i = v}) :
    ∃ σ : Fin p ≃ Fin p, ∀ i : Fin p, i.1 < r → y (σ i) = v := by
  obtain ⟨S, hSv, hScard⟩ := Finset.exists_subset_card_eq hr
  let T : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ i.1 < r
  have hT_eq : T = Finset.univ.map ⟨Fin.castLE hrp, Fin.castLE_injective hrp⟩ := by
    ext i
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
  have hTcard : #T = r := by simp [hT_eq]
  have hTS : #T = #S := hTcard.trans hScard.symm
  have hTS_compl : #(Tᶜ) = #(Sᶜ) := by
    simp [Finset.card_compl, hTS]
  let e₁ : T ≃ S := (T.equivFin.trans (finCongr hTS)).trans S.equivFin.symm
  let e₂ : {i : Fin p // i ∉ T} ≃ {i : Fin p // i ∉ S} :=
    ((Equiv.subtypeEquivRight fun i ↦ Finset.mem_compl.symm).trans
      ((Tᶜ.equivFin.trans (finCongr hTS_compl)).trans Sᶜ.equivFin.symm)).trans
      (Equiv.subtypeEquivRight fun i ↦ Finset.mem_compl)
  let σ : Fin p ≃ Fin p :=
    (Equiv.sumCompl (· ∈ T)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨σ, fun i hi ↦ ?_⟩
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hsymm : (Equiv.sumCompl (· ∈ T)).symm i = Sum.inl ⟨i, hiT⟩ :=
    (Equiv.symm_apply_eq _).mpr rfl
  have hσi : σ i = (e₁ ⟨i, hiT⟩ : Fin p) := by
    simp [σ, hsymm]
  rw [hσi]
  have hmem := hSv (e₁ ⟨i, hiT⟩).2
  simpa using hmem

/-- Explicit-constant form of the bounded-multiplicity zero-sum proposition: for `0 < lam ≤ 1`,
every prime `p` with `1 / lam < p`, and `1 ≤ n`, any subset `A ⊆ Fin n → ZMod p` with
`p ^ 2 * (multicolorRepetitionConst lam) ^ n < #A` contains a zero-sum `p`-tuple in which each
vector occurs at most `lam * p` times. -/
theorem prop_repetitions_solutions_const {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {p n : ℕ} (hp : p.Prime) (hplam : 1 / lam < (p : ℝ)) (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod p)}
    (hA : (p : ℝ) ^ 2 * (multicolorRepetitionConst lam) ^ n < (#A : ℝ)) :
    ∃ y : Fin p → (Fin n → ZMod p),
      (∀ i, y i ∈ A) ∧ ∑ i, y i = 0 ∧
        ∀ v : Fin n → ZMod p, (#{i : Fin p | y i = v} : ℝ) ≤ lam * (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let C' : ℝ := multicolorRepetitionConst lam
  have hC4 : 4 ≤ C' := four_le_multicolorRepetitionConst hlam0 hlam1
  have hC0 : 0 ≤ C' := by linarith
  rcases eq_or_ne p 2 with rfl | hp2
  · exfalso
    have hcard_nat : #A ≤ 2 ^ n := by simpa using A.card_le_univ
    have hcard_real : (#A : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hcard_nat
    have hpow_le : (2 : ℝ) ^ n ≤ C' ^ n :=
      pow_le_pow_left₀ (by norm_num) (by linarith) n
    have hC_pos : 0 < C' ^ n := by positivity
    have hA' : (2 : ℝ) ^ 2 * C' ^ n < (#A : ℝ) := hA
    linarith
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  let i₀ : Fin p := ⟨0, by omega⟩
  by_contra hbad
  push Not at hbad
  let r : ℕ := ⌊lam * (p : ℝ)⌋₊ + 1
  have h1_lt_lamp : 1 < lam * (p : ℝ) := by
    have h1 := (div_lt_iff₀ hlam0).mp hplam
    linarith
  have hr2 : 2 ≤ r := by
    have hfl : 1 ≤ ⌊lam * (p : ℝ)⌋₊ :=
      (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
    omega
  have hr_freq : ∀ y : Fin p → (Fin n → ZMod p),
      (∀ i, y i ∈ A) → ∑ i, y i = 0 → ∃ v : Fin n → ZMod p, r ≤ #{i : Fin p | y i = v} := by
    intro y hyA hysum
    obtain ⟨v, hv⟩ := hbad y hyA hysum
    exact ⟨v, (Nat.floor_lt (by positivity)).mpr hv⟩
  obtain ⟨ℓ, hℓ, A', hA'A, ⟨C_sol, hC_card, hC_mem, hC_disj⟩, hA'_ub⟩ :=
    claim_set_A_prime (by omega) hC0 hA
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  let L : ℕ := #C_sol
  let eC : Fin L ≃ C_sol := C_sol.equivFin.symm
  let yu : Fin L → Fin p → (Fin n → ZMod p) := fun u ↦ (eC u : Fin p → (Fin n → ZMod p))
  have hyu_ne : ∀ {u u' : Fin L}, u ≠ u' → ∀ a b : Fin p, yu u a ≠ yu u' b := by
    intro u u' huu' a b heq
    have hne_val : (eC u : Fin p → (Fin n → ZMod p)) ≠ (eC u' : Fin p → (Fin n → ZMod p)) :=
      fun h ↦ huu' (eC.injective (Subtype.ext h))
    have hdisj := hC_disj (eC u).2 (eC u').2 hne_val
    have h1 : yu u a ∈ Finset.univ.image (yu u) := Finset.mem_image_of_mem _ (Finset.mem_univ a)
    have h2 : yu u a ∈ Finset.univ.image (yu u') := by
      rw [heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
    exact Finset.disjoint_left.mp hdisj h1 h2
  by_cases hpr : p ≤ r
  · have hall_const : ∀ y : Fin p → (Fin n → ZMod p),
        (∀ i, y i ∈ A) → ∑ i, y i = 0 → ∀ a b : Fin p, y a = y b := by
      intro y hyA hysum a b
      obtain ⟨v, hv⟩ := hr_freq y hyA hysum
      have hle : #{i : Fin p | y i = v} ≤ p := by
        simpa using Finset.card_le_univ {i : Fin p | y i = v}
      have huniv : ({i : Fin p | y i = v} : Finset (Fin p)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
      have ha : y a = v := by
        simpa using Finset.ext_iff.mp huniv a
      have hb : y b = v := by
        simpa using Finset.ext_iff.mp huniv b
      exact ha.trans hb.symm
    have hdiag : ∀ j : Fin p → Fin L,
        (∑ s : Fin p, yu (j s) s = 0) ↔ ∀ a b : Fin p, j a = j b := by
      intro j
      constructor
      · intro hsum a b
        have hyA : ∀ s : Fin p, yu (j s) s ∈ A := fun s ↦
          hA'A ((hC_mem _ (eC (j s)).2).1 s)
        have heq := hall_const (fun s ↦ yu (j s) s) hyA hsum a b
        by_contra hne
        exact hyu_ne hne a b heq
      · intro hall
        have hj : ∀ s : Fin p, yu (j s) s = yu (j i₀) s := fun s ↦
          congrArg (fun u ↦ yu u s) (hall s i₀)
        simp_rw [hj]
        exact (hC_mem _ (eC (j i₀)).2).2.1
    have hbound := (thm_multicolor_sum_free hp3 hp hn yu hdiag).1
    have hexp : ((p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ 1 / lam := by
      have h1 : ((p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ 1 := by
        have hp_pos : (0 : ℝ) < p := by positivity
        rw [div_le_one hp_pos]
        exact_mod_cast Nat.sub_le p 1
      exact h1.trans ((one_le_div hlam0).mpr hlam1)
    have hC_le : multicolorSumFreeConst p p ≤ C' :=
      multicolorSumFreeConst_le_inv_one_sub_mul_rpow hexp
    have hpow_le : (multicolorSumFreeConst p p) ^ n ≤ C' ^ n :=
      pow_le_pow_left₀ (multicolorSumFreeConst_nonneg p p) hC_le n
    linarith
  · have hrp : r ≤ p - 1 := by omega
    have hrp_le : r ≤ p := by omega
    have hi₀_lt : i₀.1 < r := by
      change 0 < r
      omega
    have hreord : ∀ u : Fin L, ∃ y' : Fin p → (Fin n → ZMod p),
        (∀ i, y' i ∈ A') ∧ ∑ i, y' i = 0 ∧
        Finset.univ.image y' = Finset.univ.image (yu u) ∧
        ∀ i : Fin p, i.1 < r → y' i = y' i₀ := by
      intro u
      have hu := hC_mem _ (eC u).2
      obtain ⟨v, hv⟩ := hr_freq (yu u) (fun i ↦ hA'A (hu.1 i)) hu.2.1
      obtain ⟨σ, hσ⟩ := exists_perm_prefix_const hrp_le (yu u) v hv
      refine ⟨fun i ↦ yu u (σ i), fun i ↦ hu.1 (σ i), ?_, ?_, ?_⟩
      · rw [Equiv.sum_comp σ (yu u), hu.2.1]
      · ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
      · intro i hi
        have h0 : yu u (σ i₀) = v := hσ i₀ hi₀_lt
        exact (hσ i hi).trans h0.symm
    choose y' hy'_mem hy'_sum hy'_img hy'_pref using hreord
    let v₀ : Fin L → (Fin n → ZMod p) := fun u ↦ y' u i₀
    have hy'_ne : ∀ {u u' : Fin L}, u ≠ u' → ∀ a b : Fin p, y' u a ≠ y' u' b := by
      intro u u' huu' a b heq
      have hw1 : y' u a ∈ Finset.univ.image (yu u) := by
        rw [← hy'_img u]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      have hw2 : y' u a ∈ Finset.univ.image (yu u') := by
        rw [heq, ← hy'_img u']
        exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw1
      obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hw2
      exact hyu_ne huu' i i' (hi.trans hi'.symm)
    let T_head : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ i.1 < r
    let T_tail : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ ¬ i.1 < r
    have hT_head_eq :
        T_head = Finset.univ.map ⟨Fin.castLE hrp_le, Fin.castLE_injective hrp_le⟩ := by
      ext i
      simp only [T_head, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
    have hT_head_card : #T_head = r := by simp [hT_head_eq]
    let V₀ : Finset (Fin n → ZMod p) := Finset.univ.image v₀
    have htail_card : ∀ u : Fin L, ℓ - 1 ≤ #((T_tail.image (y' u)) \ V₀) := by
      intro u
      have hsub : Finset.univ.image (y' u) \ {v₀ u} ⊆ (T_tail.image (y' u)) \ V₀ := by
        intro w hw
        obtain ⟨hw_img, hw_ne⟩ := Finset.mem_sdiff.mp hw
        have hw_ne' : w ≠ v₀ u := Finset.notMem_singleton.mp hw_ne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw_img
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
          intro hi
          exact hw_ne' (hy'_pref u i hi)
        · intro hwV
          obtain ⟨u', _, hu'⟩ := Finset.mem_image.mp hwV
          rcases eq_or_ne u u' with rfl | huu'
          · exact hw_ne' hu'.symm
          · exact hy'_ne huu' i i₀ hu'.symm
      have hv0_mem : v₀ u ∈ Finset.univ.image (y' u) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
      have himg_card : #(Finset.univ.image (y' u)) = ℓ := by
        rw [hy'_img u]
        exact (hC_mem _ (eC u).2).2.2
      have hsdiff_card : #(Finset.univ.image (y' u) \ {v₀ u}) = ℓ - 1 := by
        rw [← Finset.erase_eq, Finset.card_erase_of_mem hv0_mem, himg_card]
      exact hsdiff_card ▸ Finset.card_le_card hsub
    let x : Fin L → Fin (r + 1) → (Fin n → ZMod p) := fun u s ↦
      if s = Fin.last r then ∑ i ∈ T_tail, y' u i else v₀ u
    have hx_last : ∀ u : Fin L, x u (Fin.last r) = -(r • v₀ u) := by
      intro u
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
        (fun i : Fin p ↦ i.1 < r) (y' u)
      change (∑ i ∈ T_head, y' u i) + (∑ i ∈ T_tail, y' u i) = ∑ i : Fin p, y' u i at hsplit
      have hhead_sum : ∑ i ∈ T_head, y' u i = r • v₀ u := by
        have hconst : ∀ i ∈ T_head, y' u i = v₀ u := fun i hi ↦
          hy'_pref u i (Finset.mem_filter.mp hi).2
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hT_head_card]
      rw [hy'_sum u, hhead_sum] at hsplit
      simp only [x, ↓reduceIte]
      exact eq_neg_of_add_eq_zero_right hsplit
    have hx_diag_sum : ∀ u : Fin L, ∑ s : Fin (r + 1), x u s = 0 := by
      intro u
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ t : Fin r, x u t.castSucc = v₀ u := fun t ↦ by
        simp [x, Fin.castSucc_ne_last]
      simp_rw [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hx_last u,
        add_neg_cancel]
    have hexp : ((p - 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ 1 / lam := by
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hr1_pos hlam0, one_mul]
      have hp1_le : ((p - 1 : ℕ) : ℝ) * lam ≤ lam * (p : ℝ) := by
        have hsub : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
        nlinarith
      have hlt_r : lam * (p : ℝ) < (r : ℝ) := by
        simpa [r] using Nat.lt_floor_add_one (lam * (p : ℝ))
      have hr_lt : (r : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self r
      linarith
    have hC_le : multicolorSumFreeConst p (r + 1) ≤ C' :=
      multicolorSumFreeConst_le_inv_one_sub_mul_rpow hexp
    have hpow_le : (multicolorSumFreeConst p (r + 1)) ^ n ≤ C' ^ n :=
      pow_le_pow_left₀ (multicolorSumFreeConst_nonneg p (r + 1)) hC_le n
    have hnot_diag : ¬ ∀ j : Fin (r + 1) → Fin L,
        (∑ s : Fin (r + 1), x (j s) s = 0) ↔ ∀ a b : Fin (r + 1), j a = j b := by
      intro hdiag
      have hbound := (thm_multicolor_sum_free (by omega) hp hn x hdiag).1
      linarith
    have hex_j : ∃ j : Fin (r + 1) → Fin L,
        ∑ s : Fin (r + 1), x (j s) s = 0 ∧ ¬ ∀ a b : Fin (r + 1), j a = j b := by
      by_contra hno
      push Not at hno
      apply hnot_diag
      intro j
      refine ⟨fun hsum ↦ hno j hsum, fun hall ↦ ?_⟩
      have hj : ∀ s : Fin (r + 1), x (j s) s = x (j (Fin.last r)) s := fun s ↦
        congrArg (fun u ↦ x u s) (hall s (Fin.last r))
      simp_rw [hj]
      exact hx_diag_sum _
    obtain ⟨j, hjsum, hjne⟩ := hex_j
    let j_head : Fin r → Fin L := fun t ↦ j t.castSucc
    let u_last : Fin L := j (Fin.last r)
    have hjsum_split : (∑ t : Fin r, v₀ (j_head t)) + ∑ i ∈ T_tail, y' u_last i = 0 := by
      rw [Fin.sum_univ_castSucc] at hjsum
      have hcast : ∀ t : Fin r, x (j t.castSucc) t.castSucc = v₀ (j_head t) := fun t ↦ by
        simp [x, j_head, Fin.castSucc_ne_last]
      have hlast : x (j (Fin.last r)) (Fin.last r) = ∑ i ∈ T_tail, y' u_last i := by
        simp [x, u_last]
      simpa only [hcast, hlast] using hjsum
    let r0 : Fin r := ⟨0, by omega⟩
    by_cases hhead_const : ∀ a b : Fin r, j_head a = j_head b
    · let u₀ : Fin L := j_head r0
      have hu_ne : u₀ ≠ u_last := by
        intro heq
        apply hjne
        intro a b
        refine Fin.lastCases ?_ (fun ta ↦ ?_) a
        · refine Fin.lastCases rfl (fun tb ↦ ?_) b
          exact heq.symm.trans (hhead_const r0 tb)
        · refine Fin.lastCases ?_ (fun tb ↦ hhead_const ta tb) b
          exact (hhead_const ta r0).trans heq
      have hhead_eq : ∑ t : Fin r, v₀ (j_head t) = r • v₀ u₀ := by
        have hconst : ∀ t : Fin r, v₀ (j_head t) = v₀ u₀ := fun t ↦
          congrArg v₀ (hhead_const t r0)
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have htail_eq : ∑ i ∈ T_tail, y' u_last i = -(r • v₀ u_last) := by
        simpa [x] using hx_last u_last
      rw [hhead_eq, htail_eq, ← sub_eq_add_neg, ← smul_sub] at hjsum_split
      have hr_nz : (r : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hv_eq : v₀ u₀ = v₀ u_last := by
        ext coord
        have hcoord := congrFun hjsum_split coord
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, nsmul_eq_mul,
          mul_eq_zero] at hcoord
        rcases hcoord with hr0 | hsub0
        · exact False.elim (hr_nz hr0)
        · exact sub_eq_zero.mp hsub0
      exact hy'_ne hu_ne i₀ i₀ hv_eq
    · push Not at hhead_const
      obtain ⟨t₁, t₂, ht12⟩ := hhead_const
      let z : Fin p → (Fin n → ZMod p) := fun i ↦
        if hi : i.1 < r then v₀ (j_head ⟨i.1, hi⟩) else y' u_last i
      have hz_mem : ∀ i : Fin p, z i ∈ A' := by
        intro i
        dsimp only [z]
        split_ifs with hi
        · exact hy'_mem (j_head ⟨i.1, hi⟩) i₀
        · exact hy'_mem u_last i
      have hz_sum : ∑ i : Fin p, z i = 0 := by
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
          (fun i : Fin p ↦ i.1 < r) z
        change (∑ i ∈ T_head, z i) + (∑ i ∈ T_tail, z i) = ∑ i : Fin p, z i at hsplit
        have hz_head : ∑ i ∈ T_head, z i = ∑ t : Fin r, v₀ (j_head t) := by
          rw [hT_head_eq, Finset.sum_map]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          change z (Fin.castLE hrp_le t) = v₀ (j_head t)
          simp [z, t.2]
        have hz_tail : ∑ i ∈ T_tail, z i = ∑ i ∈ T_tail, y' u_last i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hni : ¬ i.1 < r := (Finset.mem_filter.mp hi).2
          simp [z, hni]
        rw [← hsplit, hz_head, hz_tail]
        exact hjsum_split
      let Z₁ : Finset (Fin n → ZMod p) := {v₀ (j_head t₁), v₀ (j_head t₂)}
      let Z₂ : Finset (Fin n → ZMod p) := (T_tail.image (y' u_last)) \ V₀
      have hv12_ne : v₀ (j_head t₁) ≠ v₀ (j_head t₂) :=
        hy'_ne ht12 i₀ i₀
      have hZ₁_card : #Z₁ = 2 := Finset.card_pair hv12_ne
      have hZ₁_sub : Z₁ ⊆ Finset.univ.image z := by
        intro w hw
        simp only [Z₁, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · refine Finset.mem_image.mpr ⟨Fin.castLE hrp_le t₁, Finset.mem_univ _, ?_⟩
          simp [z, t₁.2]
        · refine Finset.mem_image.mpr ⟨Fin.castLE hrp_le t₂, Finset.mem_univ _, ?_⟩
          simp [z, t₂.2]
      have hZ₂_sub : Z₂ ⊆ Finset.univ.image z := by
        intro w hw
        obtain ⟨hw_img, _⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hw_img
        have hni : ¬ i.1 < r := (Finset.mem_filter.mp hiT).2
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        simp [z, hni]
      have hZ_disj : Disjoint Z₁ Z₂ := by
        refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
        have hwV : w ∈ V₀ := by
          simp only [Z₁, Finset.mem_insert, Finset.mem_singleton] at hw1
          rcases hw1 with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact (Finset.mem_sdiff.mp hw2).2 hwV
      have hz_card_ge : ℓ + 1 ≤ #(Finset.univ.image z) := by
        have hunion_sub : Z₁ ∪ Z₂ ⊆ Finset.univ.image z := Finset.union_subset hZ₁_sub hZ₂_sub
        have hunion_card : #(Z₁ ∪ Z₂) = #Z₁ + #Z₂ := Finset.card_union_of_disjoint hZ_disj
        have hZ₂_card : ℓ - 1 ≤ #Z₂ := htail_card u_last
        have hle : #(Z₁ ∪ Z₂) ≤ #(Finset.univ.image z) := Finset.card_le_card hunion_sub
        omega
      have hz_card_le := hA'_ub z hz_mem hz_sum
      omega

/-- For every `0 < lam ≤ 1`, there exists a constant `C' ≥ 1` such that for every prime `p` with
`1 / lam < p` and every `1 ≤ n`, any subset `A ⊆ Fin n → ZMod p` with `p ^ 2 * C' ^ n < #A`
contains a zero-sum `p`-tuple in which every vector appears at most `lam * p` times. -/
theorem prop_repetitions_solutions {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ {p n : ℕ}, p.Prime → 1 / lam < (p : ℝ) → 1 ≤ n →
      ∀ A : Finset (Fin n → ZMod p), (p : ℝ) ^ 2 * C' ^ n < (#A : ℝ) →
        ∃ y : Fin p → (Fin n → ZMod p),
          (∀ i, y i ∈ A) ∧ ∑ i, y i = 0 ∧
            ∀ v : Fin n → ZMod p, (#{i : Fin p | y i = v} : ℝ) ≤ lam * (p : ℝ) := by
  refine ⟨multicolorRepetitionConst lam, ?_, fun hp hplam hn A hA ↦
    prop_repetitions_solutions_const hlam0 hlam1 hp hplam hn hA⟩
  linarith [four_le_multicolorRepetitionConst hlam0 hlam1]

/-! ### 4. Partitioning Coloured Sets into Rainbow Subsets -/

private lemma exists_contiguous_color_equiv {α β : Type*} {k : ℕ}
    {S : Finset α} (hS : #S = k) (col : α → β) :
    ∃ e : Fin k ≃ S, ∀ x y z : Fin k,
      x ≤ z → z ≤ y → col (e x) = col (e y) → col (e z) = col (e x) := by
  classical
  let B : Finset β := S.image col
  let eB : B ≃ Fin #B := B.equivFin
  let eS : S ≃ Fin k := S.equivFin.trans (finCongr hS)
  let cIdx : S → ℕ := fun s ↦ (eB ⟨col s, Finset.mem_image_of_mem col s.2⟩).1
  let key : S → ℕ := fun s ↦ cIdx s * (k + 1) + (eS s).1
  have hkey_cIdx : ∀ s₁ s₂ : S, key s₁ ≤ key s₂ → cIdx s₁ ≤ cIdx s₂ := by
    intro s₁ s₂ hle
    have hd₂ : (eS s₂).1 < k + 1 := Nat.lt_succ_of_lt (eS s₂).2
    by_contra hlt
    have hc : cIdx s₂ + 1 ≤ cIdx s₁ := by omega
    have hmul : (cIdx s₂ + 1) * (k + 1) ≤ cIdx s₁ * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) hc
    dsimp only [key] at hle
    nlinarith
  let f : Fin k → ℕ := fun i ↦ key (eS.symm i)
  let σ : Fin k ≃ Fin k := Tuple.sort f
  let e : Fin k ≃ S := σ.trans eS.symm
  refine ⟨e, fun x y z hxz hzy hxy ↦ ?_⟩
  have hmono := Tuple.monotone_sort f
  have hkx_kz : key (e x) ≤ key (e z) := hmono hxz
  have hkz_ky : key (e z) ≤ key (e y) := hmono hzy
  have hcx_cz : cIdx (e x) ≤ cIdx (e z) := hkey_cIdx _ _ hkx_kz
  have hcz_cy : cIdx (e z) ≤ cIdx (e y) := hkey_cIdx _ _ hkz_ky
  have hcx_cy : cIdx (e x) = cIdx (e y) := by
    have hsub_eq :
        (⟨col (e x), Finset.mem_image_of_mem col (e x).2⟩ : B) =
          ⟨col (e y), Finset.mem_image_of_mem col (e y).2⟩ :=
      Subtype.ext hxy
    exact congrArg (fun b ↦ (eB b).1) hsub_eq
  have hcz_eq : cIdx (e z) = cIdx (e x) := by omega
  have hval_eq : eB ⟨col (e z), Finset.mem_image_of_mem col (e z).2⟩ =
      eB ⟨col (e x), Finset.mem_image_of_mem col (e x).2⟩ := Fin.ext hcz_eq
  exact congrArg Subtype.val (eB.injective hval_eq)

/-- Every `k`-element finite set `S` equipped with a colouring `col : α → β` in which each colour
appears at most `k / ℓ` times (`1 ≤ ℓ ≤ k`) admits a partition into `k / ℓ` rainbow subsets of
cardinality `ℓ` and one rainbow subset of cardinality `k - (k / ℓ) * ℓ`. -/
theorem lem_rainbow_sets {α β : Type*} [DecidableEq α] [DecidableEq β] {ℓ k : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) {S : Finset α} (hS : #S = k) (col : α → β)
    (hcol : ∀ b : β, (#(S.filter fun x ↦ col x = b) : ℝ) ≤ (k : ℝ) / (ℓ : ℝ)) :
    ∃ P : Fin (k / ℓ + 1) → Finset α,
      (Set.univ : Set (Fin (k / ℓ + 1))).PairwiseDisjoint P ∧
      Finset.univ.biUnion P = S ∧
      (∀ j : Fin (k / ℓ), #(P j.castSucc) = ℓ) ∧
      #(P (Fin.last (k / ℓ))) = k - (k / ℓ) * ℓ ∧
      ∀ j : Fin (k / ℓ + 1), Set.InjOn col (P j) := by
  let m : ℕ := k / ℓ
  let r : ℕ := k - m * ℓ
  have hm_pos : 1 ≤ m := Nat.div_pos hℓk hℓ
  have hml_le : m * ℓ ≤ k := Nat.div_mul_le_self k ℓ
  have hk_eq : k = m * ℓ + r := by omega
  have hr_lt : r < ℓ := by
    have hdiv : k % ℓ + ℓ * m = k := Nat.mod_add_div k ℓ
    have hmul : ℓ * m = m * ℓ := Nat.mul_comm ℓ m
    have hmod : r = k % ℓ := by omega
    rw [hmod]
    exact Nat.mod_lt k (by omega)
  have hcol_nat : ∀ b : β, #(S.filter fun x ↦ col x = b) ≤ m := by
    intro b
    have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    have hmul_real : (#(S.filter fun x ↦ col x = b) : ℝ) * (ℓ : ℝ) ≤ (k : ℝ) :=
      (le_div_iff₀ hℓ_pos).mp (hcol b)
    have hmul_nat : #(S.filter fun x ↦ col x = b) * ℓ ≤ k := by exact_mod_cast hmul_real
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul_nat
  obtain ⟨e, he_contig⟩ := exists_contiguous_color_equiv hS col
  have hdist_ne : ∀ x y : Fin k, x.1 + m ≤ y.1 → col (e x) ≠ col (e y) := by
    intro x y hxy heq
    let emb : Fin k ↪ α := ⟨fun z ↦ (e z : α), Subtype.val_injective.comp e.injective⟩
    have hsub : (Finset.Icc x y).map emb ⊆ S.filter fun a ↦ col a = col (e x) := by
      intro a ha
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨hxz, hzy⟩ := Finset.mem_Icc.mp hz
      exact Finset.mem_filter.mpr ⟨(e z).2, he_contig x y z hxz hzy heq⟩
    have hcard_le := (Finset.card_le_card hsub).trans (hcol_nat (col (e x)))
    rw [Finset.card_map, Fin.card_Icc] at hcard_le
    omega
  let φ : Fin r ↪ Fin k :=
    ⟨fun t ↦ ⟨t.1 + m * (t.1 + 1), by
      have ht : t.1 + 1 ≤ r := t.2
      have hr1 : r + 1 ≤ ℓ := hr_lt
      nlinarith⟩,
     fun t₁ t₂ h ↦ by
      have hv : t₁.1 + m * (t₁.1 + 1) = t₂.1 + m * (t₂.1 + 1) := congrArg Fin.val h
      exact Fin.ext (by nlinarith)⟩
  let I_last : Finset (Fin k) := Finset.univ.map φ
  let B : Fin m → Finset (Fin k) := fun j ↦
    Finset.univ.filter fun x : Fin k ↦ x.1 % m = j.1
  let I : Fin (m + 1) → Finset (Fin k) := Fin.lastCases I_last fun j ↦ B j \ I_last
  have hB_sdiff_card : ∀ j : Fin m, #(B j \ I_last) = ℓ := by
    intro j
    let B_main : Finset (Fin k) := (B j).filter fun x : Fin k ↦ x.1 < m * ℓ
    let B_tail : Finset (Fin k) := (B j).filter fun x : Fin k ↦ ¬ x.1 < m * ℓ
    have hB_split : #(B j) = #B_main + #B_tail :=
      (Finset.card_filter_add_card_filter_not (s := B j) fun x : Fin k ↦ x.1 < m * ℓ).symm
    let μ : Fin ℓ → Fin k := fun q ↦ ⟨j.1 + m * q.1, by
      have hj : j.1 < m := j.2; have hq : q.1 + 1 ≤ ℓ := q.2; nlinarith⟩
    have hμ_inj : Function.Injective μ := fun q₁ q₂ h ↦ by
      have hv : j.1 + m * q₁.1 = j.1 + m * q₂.1 := congrArg Fin.val h
      exact Fin.ext (by nlinarith)
    have hB_main_eq : B_main = Finset.univ.image μ := by
      ext x
      simp only [B_main, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, μ]
      refine ⟨fun ⟨hmod, hlt⟩ ↦ ?_, ?_⟩
      · have hq_lt : x.1 / m < ℓ := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
        exact ⟨⟨x.1 / m, hq_lt⟩, Fin.ext (by dsimp only; rw [← hmod, Nat.mod_add_div])⟩
      · rintro ⟨q, rfl⟩
        exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2],
          by have hj : j.1 < m := j.2; have hq : q.1 + 1 ≤ ℓ := q.2; nlinarith⟩
    have hB_main_card : #B_main = ℓ := by
      rw [hB_main_eq, Finset.card_image_of_injective _ hμ_inj]; simp
    let R_j : Finset (Fin r) := Finset.univ.filter fun t : Fin r ↦ t.1 % m = j.1
    let ψ : Fin r → Fin k := fun t ↦ ⟨t.1 + m * ℓ, by omega⟩
    have hψ_inj : Function.Injective ψ := fun t₁ t₂ h ↦ by
      have hv : t₁.1 + m * ℓ = t₂.1 + m * ℓ := congrArg Fin.val h
      exact Fin.ext (by omega)
    have hB_tail_eq : B_tail = R_j.image ψ := by
      ext x
      simp only [B_tail, B, R_j, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ψ]
      refine ⟨fun ⟨hmod, hnlt⟩ ↦ ?_, ?_⟩
      · refine ⟨⟨x.1 - m * ℓ, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        have hadd : (x.1 - m * ℓ) + m * ℓ = x.1 := by omega
        have hmod' : ((x.1 - m * ℓ) + m * ℓ) % m = j.1 := hadd.symm ▸ hmod
        rwa [Nat.add_mul_mod_self_left] at hmod'
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by dsimp only; rwa [Nat.add_mul_mod_self_left], by dsimp only; omega⟩
    have hB_inter_eq : B j ∩ I_last = R_j.map φ := by
      ext x
      simp only [B, I_last, R_j, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map]
      constructor
      · rintro ⟨hmod, ⟨t, rfl⟩⟩
        refine ⟨t, ?_, rfl⟩
        change (t.1 + m * (t.1 + 1)) % m = j.1 at hmod; rwa [Nat.add_mul_mod_self_left] at hmod
      · rintro ⟨t, ht, rfl⟩
        refine ⟨?_, ⟨t, rfl⟩⟩
        change (t.1 + m * (t.1 + 1)) % m = j.1; rwa [Nat.add_mul_mod_self_left]
    have htail_eq_inter : #B_tail = #(B j ∩ I_last) := by
      rw [hB_tail_eq, hB_inter_eq, Finset.card_image_of_injective _ hψ_inj, Finset.card_map]
    have hsdiff_inter := Finset.card_sdiff_add_card_inter (B j) I_last
    omega
  have hI_disj : (Set.univ : Set (Fin (m + 1))).PairwiseDisjoint I := by
    intro a _ b _ hab
    change Disjoint (I a) (I b)
    revert hab
    refine Fin.lastCases ?_ (fun ja ↦ ?_) a
    · refine Fin.lastCases (fun hab ↦ False.elim (hab rfl)) (fun jb _ ↦ ?_) b
      simp only [I, Fin.lastCases_last, Fin.lastCases_castSucc]
      exact Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (Finset.mem_sdiff.mp hx2).2 hx1
    · refine Fin.lastCases (fun _ ↦ ?_) (fun jb hab ↦ ?_) b
      · simp only [I, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (Finset.mem_sdiff.mp hx1).2 hx2
      · simp only [I, Fin.lastCases_castSucc]
        refine Finset.disjoint_left.mpr fun x hxa hxb ↦ hab ?_
        have h1 : x.1 % m = ja.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxa).1).2
        have h2 : x.1 % m = jb.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxb).1).2
        exact congrArg Fin.castSucc (Fin.ext (h1.symm.trans h2))
  have hI_union : Finset.univ.biUnion I = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hx : x ∈ I_last
    · exact ⟨Fin.last m, by simpa [I] using hx⟩
    · let j : Fin m := ⟨x.1 % m, Nat.mod_lt x.1 (by omega)⟩
      refine ⟨j.castSucc, ?_⟩
      simp only [I, Fin.lastCases_castSucc]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩, hx⟩
  have hI_gap : ∀ idx : Fin (m + 1), ∀ x ∈ I idx, ∀ y ∈ I idx, x < y → x.1 + m ≤ y.1 := by
    intro idx
    refine Fin.lastCases ?_ (fun j ↦ ?_) idx
    · simp only [I, Fin.lastCases_last]
      intro x hx y hy hxy
      obtain ⟨t₁, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨t₂, _, rfl⟩ := Finset.mem_map.mp hy
      change t₁.1 + m * (t₁.1 + 1) < t₂.1 + m * (t₂.1 + 1) at hxy
      change (t₁.1 + m * (t₁.1 + 1)) + m ≤ t₂.1 + m * (t₂.1 + 1)
      have ht_lt : t₁.1 + 1 ≤ t₂.1 := by nlinarith
      nlinarith
    · simp only [I, Fin.lastCases_castSucc]
      intro x hx y hy hxy
      have hx_mod : x.1 % m = j.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      have hy_mod : y.1 % m = j.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
      have hx_div := (Nat.mod_add_div x.1 m).symm
      have hy_div := (Nat.mod_add_div y.1 m).symm
      have hxy_val : x.1 < y.1 := Fin.lt_def.mp hxy
      have hq_lt : x.1 / m + 1 ≤ y.1 / m := by
        by_contra hle
        have hq : y.1 / m ≤ x.1 / m := by omega
        have hmul : m * (y.1 / m) ≤ m * (x.1 / m) := Nat.mul_le_mul_left m hq
        omega
      have hmul : m * (x.1 / m + 1) ≤ m * (y.1 / m) := Nat.mul_le_mul_left m hq_lt
      linarith
  let emb : Fin k ↪ α := ⟨fun x ↦ (e x : α), Subtype.val_injective.comp e.injective⟩
  let P : Fin (m + 1) → Finset α := fun idx ↦ (I idx).map emb
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun z hza hzb ↦ ?_
    obtain ⟨x, hxa, rfl⟩ := Finset.mem_map.mp hza
    obtain ⟨y, hxb, hy⟩ := Finset.mem_map.mp hzb
    cases emb.injective hy
    exact Finset.disjoint_left.mp (hI_disj ha hb hab) hxa hxb
  · ext a
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, x, _, rfl⟩
      exact (e x).2
    · intro ha
      let x : Fin k := e.symm ⟨a, ha⟩
      have hx_union : x ∈ Finset.univ.biUnion I := by simp [hI_union]
      obtain ⟨idx, _, hxi⟩ := Finset.mem_biUnion.mp hx_union
      exact ⟨idx, x, hxi, by simp [x]⟩
  · intro j
    simp [P, I, hB_sdiff_card j]
  · simp [P, I, I_last, r, m]
  · intro idx a₁ ha₁ a₂ ha₂ hcol_eq
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha₁)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha₂)
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · exact False.elim (hdist_ne x₁ x₂ (hI_gap idx x₁ hx₁ x₂ hx₂ hlt) hcol_eq)
    · rfl
    · exact False.elim (hdist_ne x₂ x₁ (hI_gap idx x₂ hx₂ x₁ hx₁ hgt) hcol_eq.symm)

end Papers.arxiv_2302_14737
