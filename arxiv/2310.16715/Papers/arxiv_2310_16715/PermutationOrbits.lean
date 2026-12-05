module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.GroupTheory.Perm.FirstReturn.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2310_16715.RandomMatrixMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Permutation Orbits, Fixed-Point Bounds, and Stabilizer Probabilities

Fixed-point counts and cycle-orbit decompositions for product permutations on `Fin n × Fin n`,
derangement-based uniform fixed-point probability bounds, and stabilizer probabilities
`P(permuteRowsCols M σ τ = M)` under `bernoulliMatrixMeasure n p`, following Atamanchuk, Devroye,
and Vicenzo (*"An Algorithm to Recover Shredded Random Matrices"*, `arXiv:2310.16715`).

## Main declarations

* `Papers.arxiv_2310_16715.fixedPointCount_prodCongr`,
  `Papers.arxiv_2310_16715.card_permOrbit_eq_minimalPeriod`,
  `Papers.arxiv_2310_16715.card_permOrbit_prodCongr`,
  `Papers.arxiv_2310_16715.card_filter_orbitsFinset_card_eq_one`,
  `Papers.arxiv_2310_16715.sum_card_orbitsFinset_ge_two`,
  `Papers.arxiv_2310_16715.card_permOrbit_of_subset_product`,
  `Papers.arxiv_2310_16715.card_orbitsFinset_prodCongr_subset_product`: cycle-orbit and
  fixed-point structure of product permutations `Equiv.prodCongr σ τ` via
  `Equiv.Perm.orbitsFinset` and `Equiv.Perm.fixedPointCount`.
* `Papers.arxiv_2310_16715.card_perm_fixedPointCount_mul_factorial_le`,
  `Papers.arxiv_2310_16715.card_perm_fixedPointCount_le_div_factorial`,
  `Papers.arxiv_2310_16715.uniformOn_univ_fixedPointCount_le_inv_factorial`,
  `Papers.arxiv_2310_16715.uniformOn_ne_one_fixedPointCount_le_two_div_factorial`: rencontre
  and factorial upper bounds for fixed-point counts under uniform permutations.
* `Papers.arxiv_2310_16715.prob_permuteRowsCols_eq_prod_orbits`,
  `Papers.arxiv_2310_16715.prob_permuteRowsCols_eq_cycle_prod`,
  `Papers.arxiv_2310_16715.prob_permuteRowsCols_le_exp`,
  `Papers.arxiv_2310_16715.thresh_line656_exponent_counterexample`: orbit-product,
  cycle-product, and exponential upper bound for `P(permuteRowsCols M σ τ = M)`, plus an
  explicit counterexample to the intermediate exponent line in Section 5.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`):
  * Proof of Theorem `\label{thresh}` (Section 5, lines 645–658, Equation `\label{containment}`):
    `prob_permuteRowsCols_eq_prod_orbits`, `prob_permuteRowsCols_eq_cycle_prod`,
    `prob_permuteRowsCols_le_exp`, `thresh_line656_exponent_counterexample`.
  * Proof of Lemma `\label{final}` (Section 6, lines 798–800):
    `card_perm_fixedPointCount_mul_factorial_le`, `card_perm_fixedPointCount_le_div_factorial`,
    `uniformOn_univ_fixedPointCount_le_inv_factorial`,
    `uniformOn_ne_one_fixedPointCount_le_two_div_factorial`.

## Formalization Notes

* Section 5 (Theorem `\label{thresh}` proof, line 656) omits the multiplicity factor
  `\gcd(|a_i|, |b_j|)` inside `\exp\{\sum_{(i,j) \in S} (p / (1 - p))^2\}` when bounding
  `\prod_{(i,j) \in S} (1 + (p / (1 - p))^{\lcm(|a_i|, |b_j|)})^{\gcd(|a_i|, |b_j|)}`. On
  `n = 2`, `p = 1 / 2`, `σ = τ = Equiv.swap 0 1`, the line-655 cycle product equals `4` while
  the line-656 expression evaluates to `Real.exp 1 < 4`
  (`thresh_line656_exponent_counterexample`).
  The subsequent line-657 bound (`prob_permuteRowsCols_le_exp`) holds directly via
  `prob_permuteRowsCols_eq_prod_orbits` and `sum_card_orbitsFinset_ge_two`.
-/

public section

namespace Papers.arxiv_2310_16715

open MeasureTheory ProbabilityTheory
open scoped Nat

/-! ### Fixed-point counts and cycle orbits of product permutations -/

section FixedPointsAndOrbits

private lemma iterate_prodCongr {α β : Type*} (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (k : ℕ) (a : α) (b : β) :
    (⇑(Equiv.prodCongr σ τ : Equiv.Perm (α × β)))^[k] (a, b) = ((⇑σ)^[k] a, (⇑τ)^[k] b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    rfl

private lemma sameCycle_prodCongr_mp {α β : Type*} [Finite α] [Finite β]
    {σ : Equiv.Perm α} {τ : Equiv.Perm β} {a a' : α} {b b' : β}
    (h : Equiv.Perm.SameCycle (Equiv.prodCongr σ τ : Equiv.Perm (α × β)) (a, b) (a', b')) :
    σ.SameCycle a a' ∧ τ.SameCycle b b' := by
  rcases h.exists_nat_pow_eq with ⟨k, hk⟩
  have h1 : (σ ^ k) a = a' := by
    simpa [Equiv.Perm.coe_pow, iterate_prodCongr] using congrArg Prod.fst hk
  have h2 : (τ ^ k) b = b' := by
    simpa [Equiv.Perm.coe_pow, iterate_prodCongr] using congrArg Prod.snd hk
  exact ⟨⟨(k : ℤ), by simpa using h1⟩, ⟨(k : ℤ), by simpa using h2⟩⟩

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The fixed-point count of `Equiv.prodCongr σ τ` equals the product
`σ.fixedPointCount * τ.fixedPointCount`. -/
theorem fixedPointCount_prodCongr (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    Equiv.Perm.fixedPointCount (Equiv.prodCongr σ τ : Equiv.Perm (α × β)) =
      σ.fixedPointCount * τ.fixedPointCount := by
  rw [Equiv.Perm.fixedPointCount_eq_card_filter, Equiv.Perm.fixedPointCount_eq_card_filter,
    Equiv.Perm.fixedPointCount_eq_card_filter, ← Finset.card_product]
  congr 1
  ext ⟨a, b⟩
  simp [Equiv.prodCongr_apply, Prod.ext_iff]

/-- The cardinality of `π.permOrbit x` equals the minimal period
`Function.minimalPeriod (⇑π) x`. -/
theorem card_permOrbit_eq_minimalPeriod (π : Equiv.Perm α) (x : α) :
    (π.permOrbit x).card = Function.minimalPeriod (⇑π) x := by
  classical
  rw [← Fintype.card_coe, ← Equiv.Perm.card_orbitSet_eq_minimalPeriod π x]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦
    Set.ext_iff.mp (Equiv.Perm.coe_permOrbit_eq_orbitSet π x) y)

/-- Under `Equiv.prodCongr σ τ`, the orbit of `(a, b)` has cardinality
`Nat.lcm (σ.permOrbit a).card (τ.permOrbit b).card`. -/
theorem card_permOrbit_prodCongr (σ : Equiv.Perm α) (τ : Equiv.Perm β) (a : α) (b : β) :
    (Equiv.Perm.permOrbit (Equiv.prodCongr σ τ : Equiv.Perm (α × β)) (a, b)).card =
      Nat.lcm (σ.permOrbit a).card (τ.permOrbit b).card := by
  simp_rw [card_permOrbit_eq_minimalPeriod]
  have hper : ∀ k,
      Function.IsPeriodicPt (⇑(Equiv.prodCongr σ τ : Equiv.Perm (α × β))) k (a, b) ↔
        Function.IsPeriodicPt (⇑σ) k a ∧ Function.IsPeriodicPt (⇑τ) k b := fun k ↦ by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, iterate_prodCongr, Prod.mk.injEq]
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd ?_ ?_)
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, hper,
      Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.isPeriodicPt_iff_minimalPeriod_dvd]
    exact ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    exact ((hper _).mp (Function.isPeriodicPt_minimalPeriod _ _)).1
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    exact ((hper _).mp (Function.isPeriodicPt_minimalPeriod _ _)).2

private lemma permOrbit_card_pos_of_mem {π : Equiv.Perm α} {O : Finset α}
    (hO : O ∈ π.orbitsFinset) : 0 < O.card := by
  rcases Equiv.Perm.mem_orbitsFinset.mp hO with ⟨x, rfl⟩
  exact Equiv.Perm.card_permOrbit_pos π x

private lemma permOrbit_card_eq_one_iff (π : Equiv.Perm α) (x : α) :
    (π.permOrbit x).card = 1 ↔ π x = x := by
  rw [card_permOrbit_eq_minimalPeriod, Function.minimalPeriod_eq_one_iff_isFixedPt,
    Function.IsFixedPt]

/-- The number of singleton orbits in `π.orbitsFinset` equals `π.fixedPointCount`. -/
theorem card_filter_orbitsFinset_card_eq_one (π : Equiv.Perm α) :
    (π.orbitsFinset.filter fun O ↦ O.card = 1).card = π.fixedPointCount := by
  rw [Equiv.Perm.fixedPointCount_eq_card_filter]
  refine (Finset.card_bij (fun x _ ↦ π.permOrbit x) ?_ ?_ ?_).symm
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Equiv.Perm.permOrbit_mem_orbitsFinset π x,
      (permOrbit_card_eq_one_iff π x).mpr (Finset.mem_filter.mp hx).2⟩
  · intro x hx y _ heq
    have hfix : π x = x := (Finset.mem_filter.mp hx).2
    have hpow : ∀ k : ℕ, (π ^ k) x = x := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    have hcy : π.SameCycle x y :=
      Equiv.Perm.mem_permOrbit.mp (heq ▸ Equiv.Perm.self_mem_permOrbit π y)
    rcases hcy.exists_nat_pow_eq with ⟨k, hk⟩
    exact (hpow k).symm.trans hk
  · intro O hO
    rcases Finset.mem_filter.mp hO with ⟨hOmem, hcard⟩
    rcases Equiv.Perm.mem_orbitsFinset.mp hOmem with ⟨x, rfl⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x,
      (permOrbit_card_eq_one_iff π x).mp hcard⟩, rfl⟩

/-- The sum of cardinalities of all non-singleton orbits of `π` equals
`Fintype.card α - π.fixedPointCount`. -/
theorem sum_card_orbitsFinset_ge_two (π : Equiv.Perm α) :
    ∑ O ∈ π.orbitsFinset.filter (fun O ↦ 2 ≤ O.card), O.card =
      Fintype.card α - π.fixedPointCount := by
  have htot : ∑ O ∈ π.orbitsFinset, O.card = Fintype.card α := by
    have h := Finset.card_biUnion (Equiv.Perm.pairwiseDisjoint_orbitsFinset π)
    rw [Equiv.Perm.biUnion_orbitsFinset, Finset.card_univ] at h
    simpa only [id_eq] using h.symm
  have hsplit := Finset.sum_filter_add_sum_filter_not π.orbitsFinset
    (fun O ↦ 2 ≤ O.card) Finset.card
  have hlt2 : π.orbitsFinset.filter (fun O ↦ ¬ 2 ≤ O.card) =
      π.orbitsFinset.filter (fun O ↦ O.card = 1) := by
    ext O
    simp only [Finset.mem_filter, not_le]
    exact ⟨fun ⟨hO, hlt⟩ ↦ ⟨hO, by have := permOrbit_card_pos_of_mem hO; omega⟩,
      fun ⟨hO, heq⟩ ↦ ⟨hO, by omega⟩⟩
  have hsum1 : ∑ O ∈ π.orbitsFinset.filter (fun O ↦ O.card = 1), O.card = π.fixedPointCount := by
    rw [Finset.sum_congr rfl fun O hO ↦ (Finset.mem_filter.mp hO).2]
    simp [card_filter_orbitsFinset_card_eq_one]
  rw [hlt2, hsum1, htot] at hsplit
  omega

/-- Every orbit of `Equiv.prodCongr σ τ` contained in `A ×ˢ B` has cardinality
`Nat.lcm A.card B.card`. -/
theorem card_permOrbit_of_subset_product {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    {A : Finset α} {B : Finset β} {O : Finset (α × β)}
    (hA : A ∈ σ.orbitsFinset) (hB : B ∈ τ.orbitsFinset)
    (hO : O ∈ Equiv.Perm.orbitsFinset (Equiv.prodCongr σ τ : Equiv.Perm (α × β)))
    (hsub : O ⊆ A ×ˢ B) :
    O.card = Nat.lcm A.card B.card := by
  rcases Equiv.Perm.mem_orbitsFinset.mp hA with ⟨a₀, rfl⟩
  rcases Equiv.Perm.mem_orbitsFinset.mp hB with ⟨b₀, rfl⟩
  rcases Equiv.Perm.mem_orbitsFinset.mp hO with ⟨⟨a, b⟩, rfl⟩
  have hab :=
    hsub (Equiv.Perm.self_mem_permOrbit (Equiv.prodCongr σ τ : Equiv.Perm (α × β)) (a, b))
  have ha : σ.permOrbit a = σ.permOrbit a₀ := Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr
    (Equiv.Perm.mem_permOrbit.mp (Finset.mem_product.mp hab).1).symm
  have hb : τ.permOrbit b = τ.permOrbit b₀ := Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr
    (Equiv.Perm.mem_permOrbit.mp (Finset.mem_product.mp hab).2).symm
  rw [card_permOrbit_prodCongr, ha, hb]

/-- Inside `A ×ˢ B` for a `σ`-orbit `A` and a `τ`-orbit `B`, there are `Nat.gcd A.card B.card`
orbits of `Equiv.prodCongr σ τ`. -/
theorem card_orbitsFinset_prodCongr_subset_product (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    {A : Finset α} {B : Finset β} (hA : A ∈ σ.orbitsFinset) (hB : B ∈ τ.orbitsFinset) :
    ((Equiv.Perm.orbitsFinset (Equiv.prodCongr σ τ : Equiv.Perm (α × β))).filter
        fun O ↦ O ⊆ A ×ˢ B).card =
      Nat.gcd A.card B.card := by
  let π : Equiv.Perm (α × β) := Equiv.prodCongr σ τ
  let S := π.orbitsFinset.filter fun O ↦ O ⊆ A ×ˢ B
  have hbi : S.biUnion id = A ×ˢ B := by
    rcases Equiv.Perm.mem_orbitsFinset.mp hA with ⟨a₀, rfl⟩
    rcases Equiv.Perm.mem_orbitsFinset.mp hB with ⟨b₀, rfl⟩
    ext ⟨a, b⟩
    simp only [Finset.mem_biUnion, id_eq, S, Finset.mem_filter]
    refine ⟨fun ⟨_, ⟨_, hsub⟩, hm⟩ ↦ hsub hm, fun hab ↦
      ⟨π.permOrbit (a, b),
        ⟨Equiv.Perm.permOrbit_mem_orbitsFinset π (a, b), ?_⟩,
        Equiv.Perm.self_mem_permOrbit π (a, b)⟩⟩
    intro ⟨a', b'⟩ hmem
    have ⟨h1, h2⟩ := sameCycle_prodCongr_mp (Equiv.Perm.mem_permOrbit.mp hmem)
    exact Finset.mem_product.mpr
      ⟨Equiv.Perm.mem_permOrbit.mpr
        ((Equiv.Perm.mem_permOrbit.mp (Finset.mem_product.mp hab).1).trans h1),
       Equiv.Perm.mem_permOrbit.mpr
        ((Equiv.Perm.mem_permOrbit.mp (Finset.mem_product.mp hab).2).trans h2)⟩
  have hdisj : (S : Set (Finset (α × β))).PairwiseDisjoint id :=
    (Equiv.Perm.pairwiseDisjoint_orbitsFinset π).subset fun _ hO ↦ (Finset.mem_filter.mp hO).1
  have hmul : S.card * Nat.lcm A.card B.card = A.card * B.card := by
    calc S.card * Nat.lcm A.card B.card
        = ∑ O ∈ S, O.card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun O hO ↦
            (card_permOrbit_of_subset_product hA hB (Finset.mem_filter.mp hO).1
              (Finset.mem_filter.mp hO).2).symm
      _ = A.card * B.card := by
          rw [← Finset.card_product, ← hbi, Finset.card_biUnion hdisj]
          rfl
  have hlcm_pos : 0 < Nat.lcm A.card B.card := Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (permOrbit_card_pos_of_mem hA).ne' (permOrbit_card_pos_of_mem hB).ne')
  exact Nat.eq_of_mul_eq_mul_right hlcm_pos (hmul.trans (Nat.gcd_mul_lcm A.card B.card).symm)

end FixedPointsAndOrbits

/-! ### Rencontre and uniform permutation fixed-point probability bounds -/

section FixedPointBounds

/-- Elementary factorial upper bound `#{σ | σ.fixedPointCount = x} * x! ≤ n!`. -/
theorem card_perm_fixedPointCount_mul_factorial_le (n x : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x).card * x ! ≤ n ! := by
  have hder : ∀ m : ℕ, numDerangements m ≤ m ! := fun m ↦ by
    calc numDerangements m = Fintype.card (derangements (Fin m)) := by
          simpa [Fintype.card_fin] using (card_derangements_eq_numDerangements (Fin m)).symm
      _ ≤ Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_subtype_le _
      _ = m ! := by rw [Fintype.card_perm, Fintype.card_fin]
  rw [← Equiv.Perm.rencontres_def, Equiv.Perm.card_rencontres_eq_choose_mul_numDerangements,
    Fintype.card_fin]
  by_cases hxn : x ≤ n
  · calc n.choose x * numDerangements (n - x) * x !
        ≤ n.choose x * (n - x)! * x ! := by gcongr; exact hder (n - x)
      _ = n.choose x * x ! * (n - x)! := by ring
      _ = n ! := Nat.choose_mul_factorial_mul_factorial hxn
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hxn)]
    simp

/-- Real-valued upper bound `#{σ | σ.fixedPointCount = x} ≤ n! / x!`. -/
theorem card_perm_fixedPointCount_le_div_factorial (n x : ℕ) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x).card : ℝ) ≤
      (n ! : ℝ) / (x ! : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos x))]
  exact_mod_cast card_perm_fixedPointCount_mul_factorial_le n x

/-- Under the uniform distribution on `Equiv.Perm (Fin n)`, the probability of having exactly `x`
fixed points is at most `1 / x!`. -/
theorem uniformOn_univ_fixedPointCount_le_inv_factorial (n x : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real
        {σ : Equiv.Perm (Fin n) | σ.fixedPointCount = x} ≤
      1 / (x ! : ℝ) := by
  let t : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦ σ.fixedPointCount = x
  have ht : (t : Set (Equiv.Perm (Fin n))) = {σ | σ.fixedPointCount = x} := by
    ext σ
    simp [t]
  rw [← ht, ← Finset.coe_univ, measureReal_def, uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Nat.cast_pos.mpr (Nat.factorial_pos x)), one_mul]
  exact_mod_cast card_perm_fixedPointCount_mul_factorial_le n x

/-- Under the uniform distribution on non-identity permutations of `Fin n` (`n ≥ 2`), the
probability of having exactly `x` fixed points is at most `2 / x!`. -/
theorem uniformOn_ne_one_fixedPointCount_le_two_div_factorial {n : ℕ} (hn : 2 ≤ n) (x : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n)))).real
        {σ : Equiv.Perm (Fin n) | σ.fixedPointCount = x} ≤
      2 / (x ! : ℝ) := by
  let s : Finset (Equiv.Perm (Fin n)) := Finset.univ.erase 1
  let t : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦ σ.fixedPointCount = x
  have hs : (s : Set (Equiv.Perm (Fin n))) = {1}ᶜ := by
    ext σ
    simp [s]
  have ht : (t : Set (Equiv.Perm (Fin n))) = {σ | σ.fixedPointCount = x} := by
    ext σ
    simp [t]
  have hscard : s.card = (n !) - 1 := by
    simp [s, Finset.card_erase_of_mem, Fintype.card_perm, Fintype.card_fin]
  have hfact : 2 ≤ n ! := by simpa [Nat.factorial_two] using Nat.factorial_le hn
  rw [← hs, ← ht, measureReal_def, uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.factorial_pos x))]
  have h1 : ((s ∩ t).card : ℝ) * (x ! : ℝ) ≤ (n ! : ℝ) := by
    calc ((s ∩ t).card : ℝ) * (x ! : ℝ) ≤ (t.card : ℝ) * (x ! : ℝ) := by
          gcongr
          exact Finset.inter_subset_right
      _ ≤ (n ! : ℝ) := by exact_mod_cast card_perm_fixedPointCount_mul_factorial_le n x
  exact h1.trans (by rw [hscard]; exact_mod_cast (show n ! ≤ 2 * ((n !) - 1) by omega))

end FixedPointBounds

/-! ### Permutation-graph stabilizer probabilities -/

section PermutationGraph

private lemma permuteRowsCols_eq_iff_sameCycle {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2))
    (σ τ : Equiv.Perm (Fin n)) :
    permuteRowsCols M σ τ = M ↔
      ∀ x y : Fin n × Fin n,
        Equiv.Perm.SameCycle (Equiv.prodCongr σ τ : Equiv.Perm (Fin n × Fin n)) x y →
          M x.1 x.2 = M y.1 y.2 := by
  let π : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongr σ τ
  constructor
  · intro h x y hcy
    rcases hcy.exists_nat_pow_eq with ⟨k, rfl⟩
    clear hcy
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : M ((π ^ (k + 1)) x).1 ((π ^ (k + 1)) x).2 = M ((π ^ k) x).1 ((π ^ k) x).2 := by
        rw [pow_succ', Equiv.Perm.mul_apply]
        simpa [π, Equiv.prodCongr_apply, permuteRowsCols_apply] using
          congrFun (congrFun h ((π ^ k) x).1) ((π ^ k) x).2
      exact ih.trans hstep.symm
  · intro h
    refine Matrix.ext fun i j ↦ ?_
    have hcy : π.SameCycle (i, j) (σ i, τ j) := ⟨1, by simp [π, Equiv.prodCongr_apply]⟩
    simpa [permuteRowsCols_apply] using (h (i, j) (σ i, τ j) hcy).symm

/-- Exact orbit-product formula for the stabilizer probability `P(permuteRowsCols M σ τ = M)`
under `bernoulliMatrixMeasure n p`. -/
theorem prob_permuteRowsCols_eq_prod_orbits (n : ℕ) (p : unitInterval)
    (σ τ : Equiv.Perm (Fin n)) :
    (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | permuteRowsCols M σ τ = M} =
      ∏ O ∈ Equiv.Perm.orbitsFinset (Equiv.prodCongr σ τ : Equiv.Perm (Fin n × Fin n)),
        ((p : ℝ) ^ O.card + (1 - (p : ℝ)) ^ O.card) := by
  classical
  let π : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongr σ τ
  let orb := π.orbitsFinset
  let mkOrb (x : Fin n × Fin n) : ↥orb :=
    ⟨π.permOrbit x, Equiv.Perm.permOrbit_mem_orbitsFinset π x⟩
  let toMat (c : ↥orb → Fin 2) : Matrix (Fin n) (Fin n) (Fin 2) :=
    Matrix.of fun i j ↦ c (mkOrb (i, j))
  have hstab : ∀ c, permuteRowsCols (toMat c) σ τ = toMat c := fun c ↦
    Matrix.ext fun i j ↦ by
      have hcy : π.SameCycle (σ i, τ j) (i, j) :=
        Equiv.Perm.SameCycle.symm ⟨1, by simp [π, Equiv.prodCongr_apply]⟩
      have heq : mkOrb (σ i, τ j) = mkOrb (i, j) :=
        Subtype.ext (Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr hcy)
      simp [toMat, permuteRowsCols_apply, heq]
  have hinj : Function.Injective toMat := fun c₁ c₂ h ↦ funext fun ⟨O, hO⟩ ↦ by
    rcases Equiv.Perm.mem_orbitsFinset.mp hO with ⟨⟨i, j⟩, hOeq⟩
    simpa [toMat, show mkOrb (i, j) = ⟨O, hO⟩ from Subtype.ext hOeq] using
      congrFun (congrFun h i) j
  have hsurj : ∀ M, permuteRowsCols M σ τ = M → ∃ c, toMat c = M := fun M hM ↦ by
    let rep : ↥orb → Fin n × Fin n := fun ⟨_, hO⟩ ↦ (Equiv.Perm.mem_orbitsFinset.mp hO).choose
    refine ⟨fun O ↦ M (rep O).1 (rep O).2, Matrix.ext fun i j ↦
      (permuteRowsCols_eq_iff_sameCycle M σ τ).mp hM _ _
        (Equiv.Perm.permOrbit_eq_permOrbit_iff.mp
          (Equiv.Perm.mem_orbitsFinset.mp (mkOrb (i, j)).2).choose_spec)⟩
  have hwt : ∀ c : ↥orb → Fin 2, (bernoulliMatrixMeasure n p).real {toMat c} =
      ∏ O : ↥orb, (if c O = 1 then (p : ℝ) ^ O.1.card else (1 - (p : ℝ)) ^ O.1.card) := fun c ↦ by
    rw [bernoulliMatrixMeasure_real_singleton_eq_prod]
    have hprod_xy : (∏ i : Fin n, ∏ j : Fin n,
          if toMat c i j = 1 then (p : ℝ) else 1 - (p : ℝ)) =
        ∏ x : Fin n × Fin n, if toMat c x.1 x.2 = 1 then (p : ℝ) else 1 - (p : ℝ) :=
      (Fintype.prod_prod_type fun x : Fin n × Fin n ↦
        if toMat c x.1 x.2 = 1 then (p : ℝ) else 1 - (p : ℝ)).symm
    rw [hprod_xy, ← Equiv.Perm.biUnion_orbitsFinset π,
      Finset.prod_biUnion (Equiv.Perm.pairwiseDisjoint_orbitsFinset π),
      ← Finset.prod_coe_sort orb]
    refine Finset.prod_congr rfl fun O _ ↦ ?_
    have hval : ∀ x ∈ O.1, toMat c x.1 x.2 = c O := fun x hx ↦ by
      rcases Equiv.Perm.mem_orbitsFinset.mp O.2 with ⟨y, hy⟩
      have hxy := Equiv.Perm.mem_permOrbit.mp (hy ▸ hx)
      have hmk : mkOrb x = O :=
        Subtype.ext ((Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr hxy.symm).trans hy)
      simp [toMat, hmk]
    calc ∏ x ∈ O.1, (if toMat c x.1 x.2 = 1 then (p : ℝ) else 1 - (p : ℝ))
        = (if c O = 1 then (p : ℝ) else 1 - (p : ℝ)) ^ O.1.card := by
          rw [Finset.prod_congr rfl fun x hx ↦ by rw [hval x hx], Finset.prod_const]
      _ = if c O = 1 then (p : ℝ) ^ O.1.card else (1 - (p : ℝ)) ^ O.1.card := by
          split_ifs <;> rfl
  rw [bernoulliMatrixMeasure_real_eq_sum, ← Finset.sum_filter]
  have hsum : ∑ M ∈ Finset.univ.filter (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦
        M ∈ {M | permuteRowsCols M σ τ = M}),
      (bernoulliMatrixMeasure n p).real {M} =
      ∑ c : ↥orb → Fin 2, (bernoulliMatrixMeasure n p).real {toMat c} :=
    (Finset.sum_bij (fun c _ ↦ toMat c)
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstab c⟩)
      (fun _ _ _ _ h ↦ hinj h)
      (fun M hM ↦ let ⟨c, hc⟩ := hsurj M (Finset.mem_filter.mp hM).2; ⟨c, Finset.mem_univ c, hc⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum]
  simp_rw [hwt]
  rw [← Fintype.prod_sum (fun (O : ↥orb) (a : Fin 2) ↦
    if a = 1 then (p : ℝ) ^ O.1.card else (1 - (p : ℝ)) ^ O.1.card),
    Finset.prod_coe_sort orb (fun O ↦
      ∑ a : Fin 2, if a = 1 then (p : ℝ) ^ O.card else (1 - (p : ℝ)) ^ O.card)]
  exact Finset.prod_congr rfl fun O _ ↦ by rw [Fin.sum_univ_two]; simp [add_comm]

/-- Cycle-decomposition formula for the stabilizer probability: a `σ`-orbit `A` and a
`τ`-orbit `B` produce `gcd(|A|, |B|)` disjoint orbits of length `lcm(|A|, |B|)`. -/
theorem prob_permuteRowsCols_eq_cycle_prod (n : ℕ) (p : unitInterval)
    (σ τ : Equiv.Perm (Fin n)) :
    (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | permuteRowsCols M σ τ = M} =
      ∏ A ∈ σ.orbitsFinset, ∏ B ∈ τ.orbitsFinset,
        ((p : ℝ) ^ Nat.lcm A.card B.card + (1 - (p : ℝ)) ^ Nat.lcm A.card B.card) ^
          Nat.gcd A.card B.card := by
  rw [prob_permuteRowsCols_eq_prod_orbits]
  let π : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongr σ τ
  let part (AB : Finset (Fin n) × Finset (Fin n)) : Finset (Finset (Fin n × Fin n)) :=
    π.orbitsFinset.filter fun O ↦ O ⊆ AB.1 ×ˢ AB.2
  have hpart_union : (σ.orbitsFinset ×ˢ τ.orbitsFinset).biUnion part = π.orbitsFinset := by
    ext O
    simp only [Finset.mem_biUnion, Finset.mem_product, part, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hO, _⟩ ↦ hO, fun hO ↦ ?_⟩
    rcases Equiv.Perm.mem_orbitsFinset.mp hO with ⟨⟨a, b⟩, rfl⟩
    refine ⟨(σ.permOrbit a, τ.permOrbit b),
      ⟨Equiv.Perm.permOrbit_mem_orbitsFinset σ a, Equiv.Perm.permOrbit_mem_orbitsFinset τ b⟩,
      hO, fun ⟨a', b'⟩ hm ↦ ?_⟩
    have ⟨h1, h2⟩ := sameCycle_prodCongr_mp (Equiv.Perm.mem_permOrbit.mp hm)
    exact Finset.mem_product.mpr
      ⟨Equiv.Perm.mem_permOrbit.mpr h1, Equiv.Perm.mem_permOrbit.mpr h2⟩
  have hpart_disj :
      ((σ.orbitsFinset ×ˢ τ.orbitsFinset : Finset (Finset (Fin n) × Finset (Fin n))) :
        Set (Finset (Fin n) × Finset (Fin n))).PairwiseDisjoint part := by
    intro AB₁ hAB₁ AB₂ hAB₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro O hO₁ hO₂
    rcases Finset.mem_filter.mp hO₁ with ⟨hOmem, hsub₁⟩
    rcases Finset.card_pos.mp (permOrbit_card_pos_of_mem hOmem) with ⟨⟨a, b⟩, hab⟩
    have hsub₂ := (Finset.mem_filter.mp hO₂).2
    have hAB₁' := Finset.mem_product.mp (Finset.mem_coe.mp hAB₁)
    have hAB₂' := Finset.mem_product.mp (Finset.mem_coe.mp hAB₂)
    have hA : AB₁.1 = AB₂.1 := by_contra fun hAne ↦ Finset.disjoint_left.mp
      (Equiv.Perm.pairwiseDisjoint_orbitsFinset σ hAB₁'.1 hAB₂'.1 hAne)
      (Finset.mem_product.mp (hsub₁ hab)).1 (Finset.mem_product.mp (hsub₂ hab)).1
    have hB : AB₁.2 = AB₂.2 := by_contra fun hBne ↦ Finset.disjoint_left.mp
      (Equiv.Perm.pairwiseDisjoint_orbitsFinset τ hAB₁'.2 hAB₂'.2 hBne)
      (Finset.mem_product.mp (hsub₁ hab)).2 (Finset.mem_product.mp (hsub₂ hab)).2
    exact hne (Prod.ext hA hB)
  rw [← hpart_union, Finset.prod_biUnion hpart_disj, Finset.prod_product]
  refine Finset.prod_congr rfl fun A hA ↦ Finset.prod_congr rfl fun B hB ↦ ?_
  rw [Finset.prod_congr rfl fun O hO ↦ by
    rw [card_permOrbit_of_subset_product hA hB (Finset.mem_filter.mp hO).1
      (Finset.mem_filter.mp hO).2],
    Finset.prod_const, card_orbitsFinset_prodCongr_subset_product σ τ hA hB]

private lemma orbit_factor_le_exp {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) {k : ℕ} (hk : 2 ≤ k) :
    p ^ k + (1 - p) ^ k ≤ Real.exp (-p * (k : ℝ) + 4 * (k : ℝ) * p ^ 2) := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hrat_le_2p : p / (1 - p) ≤ 2 * p := (div_le_iff₀ h1p_pos).mpr (by nlinarith)
  have hpow_le : (p / (1 - p)) ^ k ≤ 4 * p ^ 2 := by
    calc (p / (1 - p)) ^ k ≤ (p / (1 - p)) ^ 2 :=
          pow_le_pow_of_le_one (div_nonneg hp0 h1p_pos.le)
            ((div_le_one h1p_pos).mpr (by linarith)) hk
      _ ≤ (2 * p) ^ 2 := by gcongr
      _ = 4 * p ^ 2 := by ring
  have hfact : p ^ k + (1 - p) ^ k = (1 - p) ^ k * (1 + (p / (1 - p)) ^ k) := by
    rw [mul_add, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero k h1p_pos.ne')]
    ring
  have h1p_exp : (1 - p) ^ k ≤ Real.exp (-p * (k : ℝ)) := by
    calc (1 - p) ^ k ≤ (Real.exp (-p)) ^ k := by gcongr; linarith [Real.add_one_le_exp (-p)]
      _ = Real.exp (-p * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hterm_exp : 1 + (p / (1 - p)) ^ k ≤ Real.exp (4 * (k : ℝ) * p ^ 2) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    calc 1 + (p / (1 - p)) ^ k ≤ 1 + 4 * p ^ 2 := by linarith
      _ ≤ Real.exp (4 * p ^ 2) := by linarith [Real.add_one_le_exp (4 * p ^ 2)]
      _ ≤ Real.exp (4 * (k : ℝ) * p ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
  rw [hfact]
  exact (mul_le_mul h1p_exp hterm_exp (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm

/-- Exponential upper bound on the stabilizer probability `P(permuteRowsCols M σ τ = M)` in terms
of the fixed-point counts `σ.fixedPointCount` and `τ.fixedPointCount` for `p ≤ 1 / 2`. -/
theorem prob_permuteRowsCols_le_exp (n : ℕ) (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2)
    (σ τ : Equiv.Perm (Fin n)) :
    (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | permuteRowsCols M σ τ = M} ≤
      Real.exp (-(p : ℝ) * (n : ℝ) ^ 2 +
        (p : ℝ) * ((σ.fixedPointCount : ℝ) * (τ.fixedPointCount : ℝ)) +
        4 * ((n : ℝ) ^ 2 - (σ.fixedPointCount : ℝ) * (τ.fixedPointCount : ℝ)) *
          (p : ℝ) ^ 2) := by
  rw [prob_permuteRowsCols_eq_prod_orbits]
  let π : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongr σ τ
  let big := π.orbitsFinset.filter fun O ↦ 2 ≤ O.card
  have hprod_eq : ∏ O ∈ π.orbitsFinset, ((p : ℝ) ^ O.card + (1 - (p : ℝ)) ^ O.card) =
      ∏ O ∈ big, ((p : ℝ) ^ O.card + (1 - (p : ℝ)) ^ O.card) := by
    rw [← Finset.prod_filter_mul_prod_filter_not π.orbitsFinset (fun O ↦ 2 ≤ O.card)]
    have hones : ∏ O ∈ π.orbitsFinset.filter (fun O ↦ ¬ 2 ≤ O.card),
        ((p : ℝ) ^ O.card + (1 - (p : ℝ)) ^ O.card) = 1 :=
      Finset.prod_eq_one fun O hO ↦ by
        rcases Finset.mem_filter.mp hO with ⟨hOmem, hnot⟩
        have hpos := permOrbit_card_pos_of_mem hOmem
        rw [show O.card = 1 by omega]
        ring
    rw [hones, mul_one]
  have hsum_nat : ∑ O ∈ big, O.card = n ^ 2 - σ.fixedPointCount * τ.fixedPointCount := by
    have h := sum_card_orbitsFinset_ge_two π
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at h
    simpa [big, π, fixedPointCount_prodCongr] using h
  have hfix_le : σ.fixedPointCount * τ.fixedPointCount ≤ n ^ 2 := by
    have h1 := Equiv.Perm.fixedPointCount_le_card σ
    have h2 := Equiv.Perm.fixedPointCount_le_card τ
    rw [Fintype.card_fin] at h1 h2
    rw [sq]
    exact Nat.mul_le_mul h1 h2
  have hsum_real : (∑ O ∈ big, (O.card : ℝ)) =
      (n : ℝ) ^ 2 - (σ.fixedPointCount : ℝ) * (τ.fixedPointCount : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hsum_nat
    rw [Nat.cast_sum, Nat.cast_sub hfix_le, Nat.cast_pow, Nat.cast_mul] at h
    exact h
  rw [hprod_eq]
  calc ∏ O ∈ big, ((p : ℝ) ^ O.card + (1 - (p : ℝ)) ^ O.card)
      ≤ ∏ O ∈ big, Real.exp (-(p : ℝ) * (O.card : ℝ) + 4 * (O.card : ℝ) * (p : ℝ) ^ 2) :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ by have := p.2.1; have := sub_nonneg.mpr p.2.2; positivity)
          (fun O hO ↦ orbit_factor_le_exp p.2.1 hp (Finset.mem_filter.mp hO).2)
    _ = Real.exp (∑ O ∈ big, (-(p : ℝ) * (O.card : ℝ) + 4 * (O.card : ℝ) * (p : ℝ) ^ 2)) :=
        (Real.exp_sum _ _).symm
    _ = _ := by
        congr 1
        have hlin : ∑ O ∈ big, (-(p : ℝ) * (O.card : ℝ) + 4 * (O.card : ℝ) * (p : ℝ) ^ 2) =
            (-(p : ℝ) + 4 * (p : ℝ) ^ 2) * ∑ O ∈ big, (O.card : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hlin, hsum_real]
        ring

/-- Counterexample witnessing the omitted `gcd(|A|, |B|)` exponent in the intermediate Section 5
inequality: for `n = 2`, `p = 1 / 2`, and `σ = τ = Equiv.swap (0 : Fin 2) 1`, the cycle product
over non-singleton orbit pairs equals `4`, whereas omitting `gcd` yields `Real.exp 1 < 4`. -/
theorem thresh_line656_exponent_counterexample :
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let p : ℝ := 1 / 2
    let S := (σ.orbitsFinset ×ˢ σ.orbitsFinset).filter fun AB ↦ (AB.1.card, AB.2.card) ≠ (1, 1)
    (∏ AB ∈ S,
        (1 + (p / (1 - p)) ^ Nat.lcm AB.1.card AB.2.card) ^ Nat.gcd AB.1.card AB.2.card) = 4 ∧
      Real.exp (∑ _AB ∈ S, (p / (1 - p)) ^ 2) = Real.exp 1 ∧
      Real.exp (∑ _AB ∈ S, (p / (1 - p)) ^ 2) <
        ∏ AB ∈ S,
          (1 + (p / (1 - p)) ^ Nat.lcm AB.1.card AB.2.card) ^ Nat.gcd AB.1.card AB.2.card := by
  intro σ p S
  have horb0 : σ.permOrbit 0 = Finset.univ := by
    ext x
    fin_cases x
    · simp only [Fin.isValue, Finset.mem_univ, iff_true]
      exact Equiv.Perm.self_mem_permOrbit σ 0
    · simp only [Fin.isValue, Finset.mem_univ, iff_true, Equiv.Perm.mem_permOrbit]
      exact ⟨1, by decide⟩
  have horb1 : σ.permOrbit 1 = Finset.univ := by
    have hcy : σ.SameCycle 1 0 := ⟨1, by decide⟩
    rw [Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr hcy, horb0]
  have horbs : σ.orbitsFinset = {Finset.univ} := by
    ext O
    simp only [Equiv.Perm.mem_orbitsFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      fin_cases x <;> simp [horb0, horb1]
    · rintro rfl
      exact ⟨0, horb0⟩
  have hS : S = {(Finset.univ, Finset.univ)} := by
    ext ⟨A, B⟩
    simp only [S, horbs, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, _⟩
      rfl
    · rintro h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, by decide⟩
  have hprod :
      (∏ AB ∈ S,
          (1 + (p / (1 - p)) ^ Nat.lcm AB.1.card AB.2.card) ^ Nat.gcd AB.1.card AB.2.card) =
        4 := by
    rw [hS, Finset.prod_singleton]
    norm_num [p]
  have hexp : Real.exp (∑ _AB ∈ S, (p / (1 - p)) ^ 2) = Real.exp 1 := by
    rw [hS, Finset.sum_singleton]
    norm_num [p]
  refine ⟨hprod, hexp, ?_⟩
  rw [hprod, hexp]
  linarith [Real.exp_one_lt_d9]

end PermutationGraph

end Papers.arxiv_2310_16715
