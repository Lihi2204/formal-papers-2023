module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Tao Liu, Ruida Zhou, P. R.
   Kumar, Shahin Shahrampour, "Provably Fast Convergence of Independent Natural Policy Gradient
   for Markov Potential Games", arXiv:2310.09727 (v2), https://arxiv.org/abs/2310.09727v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09727.SuboptimalityGap

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Second-Order Performance Difference Bounds for General Markov Potential Games

This module formalizes the second-order performance difference machinery and general-MPG
one-step potential ascent bound from Appendix C (`def_general_MPG`, `lem:perf_diff_ding`,
`lem:2nd_ord_perf_diff_ding`, `lem:general_perf_bound`) of `arXiv:2310.09727v2`, under standard
Lean axioms:

* Hybrid strategy profile telescoping (`dingHybrid`, `sub_eq_sum_single_add_sum_pairs`).
* Master second-order performance difference inequalities
  (`StochasticGame.abs_secondOrderPerfDiff_evalValueFn_of_bound`,
  `StochasticGame.abs_secondOrderPerfDiff_evalValueFn_le`,
  `StochasticGame.secondOrderPerfDiff_twoPlayer`,
  `StochasticGame.abs_secondOrderPerfDiff_valueFn_le`).
* One-step expected potential improvement lower bound and monotonicity for general Markov
  potential games (`StochasticGame.expectedGeneralPotential_mpgNpgStep_sub_ge`,
  `StochasticGame.expectedGeneralPotential_mpgNpgStep_ge`).
-/

public section

namespace Papers.arxiv_2310_09727

open Filter
open scoped BigOperators Topology

/-! ## Section 1: Second-Order Performance Difference Decomposition -/

/-- Hybrid profile interpolating between `π` and `π'` at fixed pair `i`, `j` with values `ui`, `uj`:
coordinates `< i` and between `i` and `j` follow `π`, coordinates `> j` follow `π'`, and
coordinates `e i`, `e j` take `ui`, `uj`. -/
def dingHybrid {ι : Type*} [DecidableEq ι] {X : ι → Type*} (π π' : ∀ k : ι, X k)
    {n : ℕ} (e : Fin n ≃ ι) (i j : Fin n) (ui : X (e i)) (uj : X (e j)) : ∀ k : ι, X k :=
  fun k ↦ if hki : k = e i then hki ▸ ui
    else if hkj : k = e j then hkj ▸ uj
    else if (e.symm k).1 < j.1 then π k else π' k

/-- Definitional unfolding of `dingHybrid`. -/
theorem dingHybrid_def {ι : Type*} [DecidableEq ι] {X : ι → Type*} (π π' : ∀ k : ι, X k)
    {n : ℕ} (e : Fin n ≃ ι) (i j : Fin n) (ui : X (e i)) (uj : X (e j)) :
    dingHybrid π π' e i j ui uj =
      fun k ↦ if hki : k = e i then hki ▸ ui
        else if hkj : k = e j then hkj ▸ uj
        else if (e.symm k).1 < j.1 then π k else π' k := (rfl)

/-- Evaluating `dingHybrid` at `e i` yields `ui`. -/
@[simp] theorem dingHybrid_apply_fst {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (π π' : ∀ k : ι, X k) {n : ℕ} (e : Fin n ≃ ι) (i j : Fin n) (ui : X (e i))
    (uj : X (e j)) : dingHybrid π π' e i j ui uj (e i) = ui := by
  simp [dingHybrid]

/-- Evaluating `dingHybrid` at `e j` when `i ≠ j` yields `uj`. -/
@[simp] theorem dingHybrid_apply_snd {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (π π' : ∀ k : ι, X k) {n : ℕ} (e : Fin n ≃ ι) {i j : Fin n} (hij : i ≠ j)
    (ui : X (e i)) (uj : X (e j)) : dingHybrid π π' e i j ui uj (e j) = uj := by
  have hne : e j ≠ e i := fun h ↦ hij (e.injective h).symm
  simp [dingHybrid, hne]

/-- Updating `dingHybrid` at `e i` preserves the hybrid profile structure on all other agents. -/
theorem update_dingHybrid_fst {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (π π' : ∀ k : ι, X k) {n : ℕ} (e : Fin n ≃ ι) (i j : Fin n) (ui ui' : X (e i))
    (uj : X (e j)) :
    Function.update (dingHybrid π π' e i j ui uj) (e i) ui' =
      dingHybrid π π' e i j ui' uj := by
  funext k
  by_cases hki : k = e i
  · subst hki; simp [dingHybrid]
  · rw [Function.update_of_ne hki]; simp [dingHybrid, hki]

/-- Updating `dingHybrid` at `e j` when `i ≠ j` preserves the hybrid profile structure on all
other agents. -/
theorem update_dingHybrid_snd {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (π π' : ∀ k : ι, X k) {n : ℕ} (e : Fin n ≃ ι) {i j : Fin n} (hij : i ≠ j)
    (ui : X (e i)) (uj uj' : X (e j)) :
    Function.update (dingHybrid π π' e i j ui uj) (e j) uj' =
      dingHybrid π π' e i j ui uj' := by
  funext k
  by_cases hkj : k = e j
  · subst hkj; have hne : e j ≠ e i := fun h ↦ hij (e.injective h).symm
    simp [dingHybrid, hne]
  · rw [Function.update_of_ne hkj]; simp [dingHybrid, hkj]

/-- Second-order performance difference telescoping identity (`lem:perf_diff_ding`): for any
real-valued functional $\Psi$ on product strategies and any $\pi, \pi'$,
$\Psi(\pi') - \Psi(\pi)$ decomposes into first-order unilateral deviations plus second-order
mixed differences over ordered pairs $i < j$. -/
theorem sub_eq_sum_single_add_sum_pairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} (Ψ : (∀ i : ι, X i) → ℝ) (e : Fin (Fintype.card ι) ≃ ι)
    (π π' : ∀ i : ι, X i) :
    Ψ π' - Ψ π =
      ∑ i : ι, (Ψ (Function.update π i (π' i)) - Ψ π) +
        ∑ i : Fin (Fintype.card ι),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ i < j),
            (Ψ (dingHybrid π π' e i j (π' (e i)) (π' (e j))) -
              Ψ (dingHybrid π π' e i j (π (e i)) (π' (e j))) -
              Ψ (dingHybrid π π' e i j (π' (e i)) (π (e j))) +
              Ψ (dingHybrid π π' e i j (π (e i)) (π (e j)))) := by
  let n := Fintype.card ι
  let tail : ℕ → ∀ k : ι, X k := fun m k ↦ if (e.symm k).1 < m then π k else π' k
  have hlt : ∀ k : ι, (e.symm k).1 < n := fun k ↦ (e.symm k).isLt
  have htail0 : tail 0 = π' := by funext k; simp [tail]
  have htailn : tail n = π := by funext k; simp [tail, hlt k]
  have hstep1 : Ψ π' - Ψ π =
      ∑ i : Fin n, (Ψ (tail i.1) - Ψ (tail (i.1 + 1))) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ Ψ (tail m) - Ψ (tail (m + 1))) n]
    have htel : ∑ m ∈ Finset.range n, (Ψ (tail m) - Ψ (tail (m + 1))) =
        Ψ (tail 0) - Ψ (tail n) := by
      have h := congrArg Neg.neg (Finset.sum_range_sub (fun m ↦ Ψ (tail m)) n)
      simpa only [← Finset.sum_neg_distrib, neg_sub] using h
    rw [htel, htail0, htailn]
  let inner : ∀ i : Fin n, ℕ → X (e i) → ∀ k : ι, X k :=
    fun i m ui k ↦ if hki : k = e i then hki ▸ ui
      else if (e.symm k).1 < m then π k else π' k
  let δ : Fin n → ℕ → ℝ := fun i m ↦
    Ψ (inner i m (π' (e i))) - Ψ (inner i m (π (e i)))
  have hmatch1 : ∀ i : Fin n, Ψ (tail i.1) - Ψ (tail (i.1 + 1)) = δ i (i.1 + 1) := by
    intro i
    have hL : inner i (i.1 + 1) (π' (e i)) = tail i.1 := by
      funext k
      by_cases hki : k = e i
      · subst hki; simp [inner, tail]
      · have hne : (e.symm k).1 ≠ i.1 := fun h ↦ hki (by simpa using congrArg e (Fin.ext h))
        have hiff : ((e.symm k).1 < i.1 + 1) ↔ ((e.symm k).1 < i.1) := by omega
        simp [inner, tail, hki, hiff]
    have hR : inner i (i.1 + 1) (π (e i)) = tail (i.1 + 1) := by
      funext k
      by_cases hki : k = e i
      · subst hki; simp [inner, tail]
      · simp [inner, tail, hki]
    dsimp only [δ]; rw [hL, hR]
  have hmatchN : ∀ i : Fin n, δ i n = Ψ (Function.update π (e i) (π' (e i))) - Ψ π := by
    intro i
    have hL : inner i n (π' (e i)) = Function.update π (e i) (π' (e i)) := by
      funext k
      by_cases hki : k = e i
      · subst hki; simp [inner]
      · simp [inner, hki, hlt k]
    have hR : inner i n (π (e i)) = π := by
      funext k
      by_cases hki : k = e i
      · subst hki; simp [inner]
      · simp [inner, hki, hlt k]
    dsimp only [δ]; rw [hL, hR]
  have hmatchPair : ∀ (i j : Fin n), i < j →
      δ i j.1 - δ i (j.1 + 1) =
        Ψ (dingHybrid π π' e i j (π' (e i)) (π' (e j))) -
          Ψ (dingHybrid π π' e i j (π (e i)) (π' (e j))) -
          Ψ (dingHybrid π π' e i j (π' (e i)) (π (e j))) +
          Ψ (dingHybrid π π' e i j (π (e i)) (π (e j))) := by
    intro i j hij
    have hne_ji : e j ≠ e i := fun h ↦ hij.ne (e.injective h).symm
    have hL : ∀ ui : X (e i), inner i j.1 ui = dingHybrid π π' e i j ui (π' (e j)) := by
      intro ui; funext k
      by_cases hki : k = e i
      · subst hki; simp [inner, dingHybrid]
      · by_cases hkj : k = e j
        · subst hkj; simp [inner, dingHybrid, hne_ji]
        · simp [inner, dingHybrid, hki, hkj]
    have hR : ∀ ui : X (e i), inner i (j.1 + 1) ui = dingHybrid π π' e i j ui (π (e j)) := by
      intro ui; funext k
      by_cases hki : k = e i
      · subst hki; simp [inner, dingHybrid]
      · by_cases hkj : k = e j
        · subst hkj; simp [inner, dingHybrid, hne_ji]
        · have hne : (e.symm k).1 ≠ j.1 := fun h ↦ hkj (by simpa using congrArg e (Fin.ext h))
          have hiff : ((e.symm k).1 < j.1 + 1) ↔ ((e.symm k).1 < j.1) := by omega
          simp [inner, dingHybrid, hki, hkj, hiff]
    dsimp only [δ]; rw [hL, hL, hR, hR]; ring
  have hsplit : ∀ i : Fin n,
      δ i (i.1 + 1) = δ i n + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        (Ψ (dingHybrid π π' e i j (π' (e i)) (π' (e j))) -
          Ψ (dingHybrid π π' e i j (π (e i)) (π' (e j))) -
          Ψ (dingHybrid π π' e i j (π' (e i)) (π (e j))) +
          Ψ (dingHybrid π π' e i j (π (e i)) (π (e j)))) := by
    intro i
    have htel : ∑ m ∈ Finset.range (n - (i.1 + 1)),
          (δ i (i.1 + 1 + m) - δ i (i.1 + 1 + (m + 1))) =
        δ i (i.1 + 1) - δ i n := by
      have h := congrArg Neg.neg
        (Finset.sum_range_sub (fun m ↦ δ i (i.1 + 1 + m)) (n - (i.1 + 1)))
      have hlen : i.1 + 1 + (n - (i.1 + 1)) = n := Nat.add_sub_of_le i.isLt
      rw [← Finset.sum_neg_distrib, neg_sub, add_zero, hlen] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [neg_sub, Nat.add_assoc]
    have hsum_bij :
        ∑ m ∈ Finset.range (n - (i.1 + 1)), (δ i (i.1 + 1 + m) - δ i (i.1 + 1 + (m + 1))) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
            (Ψ (dingHybrid π π' e i j (π' (e i)) (π' (e j))) -
              Ψ (dingHybrid π π' e i j (π (e i)) (π' (e j))) -
              Ψ (dingHybrid π π' e i j (π' (e i)) (π (e j))) +
              Ψ (dingHybrid π π' e i j (π (e i)) (π (e j)))) := by
      refine Finset.sum_bij (fun m hm ↦ ⟨i.1 + 1 + m, by
          have := Finset.mem_range.mp hm; omega⟩)
        (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change i.1 < i.1 + 1 + m; omega⟩)
        (fun m₁ _ m₂ _ h ↦ by
          have hv := congrArg Fin.val h; simp only at hv; omega)
        (fun j hj ↦ by
          have hij : i.1 < j.1 := (Finset.mem_filter.mp hj).2
          have hj_lt : j.1 < n := j.isLt
          refine ⟨j.1 - (i.1 + 1), Finset.mem_range.mpr (by omega),
            Fin.ext (Nat.add_sub_of_le hij)⟩)
        (fun m hm ↦ by
          have hij : i < (⟨i.1 + 1 + m, by have := Finset.mem_range.mp hm; omega⟩ : Fin n) :=
            by change i.1 < i.1 + 1 + m; omega
          exact hmatchPair i _ hij)
    linarith
  have hterm_all : ∀ i : Fin n,
      Ψ (tail i.1) - Ψ (tail (i.1 + 1)) =
        (Ψ (Function.update π (e i) (π' (e i))) - Ψ π) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
            (Ψ (dingHybrid π π' e i j (π' (e i)) (π' (e j))) -
              Ψ (dingHybrid π π' e i j (π (e i)) (π' (e j))) -
              Ψ (dingHybrid π π' e i j (π' (e i)) (π (e j))) +
              Ψ (dingHybrid π π' e i j (π (e i)) (π (e j)))) := fun i ↦ by
    rw [hmatch1 i, hsplit i, hmatchN i]
  rw [hstep1]
  simp_rw [hterm_all, Finset.sum_add_distrib]
  dsimp only [n]
  congr 1
  exact Equiv.sum_comp e (fun i ↦ Ψ (Function.update π i (π' i)) - Ψ π)

/-! ## Section 2: Second-Order Performance Difference Inequality -/

/-- Squared Euclidean ($\ell_2$) distance `∑ x, ((p x).toReal - (q x).toReal) ^ 2` between two
finite probability mass functions. -/
noncomputable def pmfL2DistSq {X : Type*} [Fintype X] (p q : PMF X) : ℝ :=
  ∑ x : X, ((p x).toReal - (q x).toReal) ^ 2

/-- Definitional unfolding of `pmfL2DistSq`. -/
theorem pmfL2DistSq_def {X : Type*} [Fintype X] (p q : PMF X) :
    pmfL2DistSq p q = ∑ x : X, ((p x).toReal - (q x).toReal) ^ 2 := (rfl)

/-- Nonnegativity of `pmfL2DistSq`. -/
theorem pmfL2DistSq_nonneg {X : Type*} [Fintype X] (p q : PMF X) : 0 ≤ pmfL2DistSq p q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sq_sum_le_card_mul_sum_sq_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hid : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp only [sub_sq]
    have hs1 : ∑ i ∈ s, ∑ _j ∈ s, f i ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hs2 : ∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs3 : ∑ _i ∈ s, ∑ j ∈ s, f j ^ 2 = (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2, hs3]
    ring
  linarith

private lemma sq_sum_mul_le_sum_mul_sq {α : Type*} (s : Finset α) (d f : α → ℝ)
    (hd_nn : ∀ i ∈ s, 0 ≤ d i) (hd_sum : ∑ i ∈ s, d i = 1) :
    (∑ i ∈ s, d i * f i) ^ 2 ≤ ∑ i ∈ s, d i * f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, d i * d j * (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hd_nn i hi) (hd_nn j hj)) (sq_nonneg _)
  have hid : ∑ i ∈ s, ∑ j ∈ s, d i * d j * (f i - f j) ^ 2 =
      2 * ((∑ i ∈ s, d i * f i ^ 2) - (∑ i ∈ s, d i * f i) ^ 2) := by
    have hexp : ∀ i j, d i * d j * (f i - f j) ^ 2 =
        d j * (d i * f i ^ 2) - 2 * ((d i * f i) * (d j * f j)) + d i * (d j * f j ^ 2) :=
      fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i ∈ s, ∑ j ∈ s, d j * (d i * f i ^ 2) = ∑ i ∈ s, d i * f i ^ 2 := by
      simp_rw [← Finset.sum_mul, hd_sum, one_mul]
    have h2 : ∑ i ∈ s, ∑ j ∈ s, 2 * ((d i * f i) * (d j * f j)) =
        2 * (∑ i ∈ s, d i * f i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have h3 : ∑ i ∈ s, ∑ j ∈ s, d i * (d j * f j ^ 2) = ∑ j ∈ s, d j * f j ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hd_sum, one_mul]
    rw [h1, h2, h3]; ring
  linarith

/-- Cauchy-Schwarz inequality `pmfL1Dist p q ^ 2 ≤ |X| * pmfL2DistSq p q`. -/
theorem pmfL1Dist_sq_le_card_mul_pmfL2DistSq {X : Type*} [Fintype X] (p q : PMF X) :
    pmfL1Dist p q ^ 2 ≤ (Fintype.card X : ℝ) * pmfL2DistSq p q := by
  rw [pmfL1Dist_def, pmfL2DistSq_def]
  have h := sq_sum_le_card_mul_sum_sq_finset (Finset.univ : Finset X)
    (fun x ↦ |(p x).toReal - (q x).toReal|)
  simpa only [sq_abs, Finset.card_univ] using h

/-- Maximum local action-space cardinality $\max_{i \in \iota} |\mathcal{A}_i|$. -/
def maxActionCard (ι : Type*) [Fintype ι] [Nonempty ι] (A : ι → Type*) [∀ i, Fintype (A i)] :
    ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ Fintype.card (A i))

/-- Definitional unfolding of `maxActionCard`. -/
theorem maxActionCard_def (ι : Type*) [Fintype ι] [Nonempty ι] (A : ι → Type*)
    [∀ i, Fintype (A i)] :
    maxActionCard ι A = Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ Fintype.card (A i)) :=
  (rfl)

/-- Every agent's action space cardinality is at most `maxActionCard ι A`. -/
theorem card_le_maxActionCard {ι : Type*} [Fintype ι] [Nonempty ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (i : ι) : Fintype.card (A i) ≤ maxActionCard ι A :=
  Finset.le_sup' (fun j : ι ↦ Fintype.card (A j)) (Finset.mem_univ i)

/-- Positivity $1 \le \mathrm{maxActionCard}\;\iota\;A$ when action spaces are nonempty. -/
theorem one_le_maxActionCard (ι : Type*) [Fintype ι] [Nonempty ι] (A : ι → Type*)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] : 1 ≤ maxActionCard ι A := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (Fintype.card_pos : 0 < Fintype.card (A i₀)).trans_le (card_le_maxActionCard i₀)

private abbrev RestAction {ι : Type*} (A : ι → Type*) (i j : ι) : Type _ :=
  ∀ k : {k : ι // k ≠ i ∧ k ≠ j}, A k.1

private def insertTwoAction {ι : Type*} [DecidableEq ι] {A : ι → Type*} {i j : ι}
    (ai : A i) (aj : A j) (ar : RestAction A i j) : JointAction A :=
  fun k ↦ if hki : k = i then hki ▸ ai
    else if hkj : k = j then hkj ▸ aj else ar ⟨k, hki, hkj⟩

@[simp] private lemma insertTwoAction_fst {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    {i j : ι} (ai : A i) (aj : A j) (ar : RestAction A i j) :
    insertTwoAction ai aj ar i = ai := by simp [insertTwoAction]

@[simp] private lemma insertTwoAction_snd {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    {i j : ι} (hij : i ≠ j) (ai : A i) (aj : A j) (ar : RestAction A i j) :
    insertTwoAction ai aj ar j = aj := by simp [insertTwoAction, hij.symm]

@[simp] private lemma insertTwoAction_rest {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    {i j : ι} (ai : A i) (aj : A j) (ar : RestAction A i j)
    (k : {k : ι // k ≠ i ∧ k ≠ j}) : insertTwoAction ai aj ar k.1 = ar k := by
  simp [insertTwoAction, k.2.1, k.2.2]

private def jointActionPairEquiv {ι : Type*} [DecidableEq ι] (A : ι → Type*) {i j : ι}
    (hij : i ≠ j) : JointAction A ≃ A i × A j × RestAction A i j where
  toFun a := (a i, a j, fun k ↦ a k.1)
  invFun p := insertTwoAction p.1 p.2.1 p.2.2
  left_inv a := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [insertTwoAction]
    · by_cases hkj : k = j
      · subst hkj; simp [insertTwoAction, hki]
      · simp [insertTwoAction, hki, hkj]
  right_inv p := by
    refine Prod.ext (by simp) (Prod.ext (by simp [insertTwoAction_snd hij]) ?_)
    funext k; simp

private noncomputable def restPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    (π : ∀ k, PMF (A k)) (i j : ι) : PMF (RestAction A i j) :=
  PMF.pi (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ π k.1)

private lemma toReal_pi_insertTwoAction {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    (π : ∀ k, PMF (A k)) {i j : ι} (hij : i ≠ j) (ai : A i) (aj : A j)
    (ar : RestAction A i j) :
    (PMF.pi π (insertTwoAction ai aj ar)).toReal =
      (π i ai).toReal * (π j aj).toReal * (restPMF π i j ar).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod, restPMF, PMF.pi_apply, ENNReal.toReal_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hfst : (π i (insertTwoAction ai aj ar i)).toReal = (π i ai).toReal := by simp
  have hsnd : (π j (insertTwoAction ai aj ar j)).toReal = (π j aj).toReal := by
    simp [insertTwoAction_snd hij]
  rw [hfst, hsnd, ← mul_assoc]
  congr 1
  symm
  refine Finset.prod_bij (fun (k : {k : ι // k ≠ i ∧ k ≠ j}) _ ↦ k.1)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2.2, Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_univ _⟩⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
      (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
    (fun k _ ↦ by simp)

private lemma sum_jointAction_pi_pair_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ k, Fintype (A k)] (π : ∀ k, PMF (A k)) {i j : ι} (hij : i ≠ j)
    (f : JointAction A → ℝ) :
    ∑ a : JointAction A, (PMF.pi π a).toReal * f a =
      ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j,
        (π i ai).toReal * (π j aj).toReal * (restPMF π i j ar).toReal *
          f (insertTwoAction ai aj ar) := by
  rw [← Equiv.sum_comp (jointActionPairEquiv A hij).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ai _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun aj _ ↦ ?_
  refine Finset.sum_congr rfl fun ar _ ↦ ?_
  simp only [jointActionPairEquiv, Equiv.coe_fn_symm_mk]
  rw [toReal_pi_insertTwoAction π hij]

namespace StochasticGame

private lemma sum_jointAction_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ k, Fintype (A k)] {i j : ι} (hij : i ≠ j) (f : JointAction A → ℝ) :
    ∑ a : JointAction A, f a =
      ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j, f (insertTwoAction ai aj ar) := by
  rw [← Equiv.sum_comp (jointActionPairEquiv A hij).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ai _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

private lemma toReal_jointPolicy_update_two_insertTwoAction {ι S : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} (π_base : DecentralizedPolicy ι S A) {i j : ι}
    (hij : i ≠ j) (w₁ : S → PMF (A i)) (w₂ : S → PMF (A j)) (s : S)
    (ai : A i) (aj : A j) (ar : RestAction A i j) :
    (jointPolicy (Function.update (Function.update π_base i w₁) j w₂) s
        (insertTwoAction ai aj ar)).toReal =
      (w₁ s ai).toReal * (w₂ s aj).toReal *
        (restPMF (fun k ↦ π_base k s) i j ar).toReal := by
  rw [jointPolicy_def, toReal_pi_insertTwoAction _ hij]
  have h1 : Function.update (Function.update π_base i w₁) j w₂ i s = w₁ s := by
    rw [Function.update_of_ne hij, Function.update_self]
  have h2 : Function.update (Function.update π_base i w₁) j w₂ j s = w₂ s := by
    rw [Function.update_self]
  have hr : restPMF (fun k ↦ Function.update (Function.update π_base i w₁) j w₂ k s) i j =
      restPMF (fun k ↦ π_base k s) i j := by
    dsimp only [restPMF]
    congr 1
    funext k
    rw [Function.update_of_ne k.2.2, Function.update_of_ne k.2.1]
  rw [h1, h2, hr]

section SecondOrderPDL

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
  [∀ k, Fintype (A k)]

private lemma expectedEvalValueFn_update_sub_abs_le (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (j : ι) (τ : DecentralizedPolicy ι S A) (v : S → PMF (A j))
    (hadv : ∀ s a, |M.evalAdvFn g τ s a| ≤ B)
    (μ : PMF S) (hExplor : M.HasExplorationFrom μ) (τ_ref : DecentralizedPolicy ι S A) :
    ∀ s', |M.evalValueFn g (Function.update τ j v) s' - M.evalValueFn g τ s'| ≤
      (M.mismatchCoeffFrom μ * B / (1 - M.γ)) *
        ∑ s'' : S, M.stateVisitationFrom μ τ_ref s'' * pmfL1Dist (v s'') (τ j s'') := by
  intro s'
  have hγ_pos := M.one_sub_γ_pos
  have hm_nn : 0 ≤ M.mismatchCoeffFrom μ := (M.mismatchCoeffFrom_pos hExplor).le
  have hpdl := M.expectedEvalValueFn_sub_eq g (PMF.pure s') τ (Function.update τ j v)
  rw [expectedEvalValueFn_pure, expectedEvalValueFn_pure] at hpdl
  rw [hpdl, abs_mul, abs_of_pos (div_pos zero_lt_one hγ_pos)]
  have hinner : ∀ s'' : S,
      |∑ a : JointAction A,
        ((jointPolicy (Function.update τ j v) s'' a).toReal -
          (jointPolicy τ s'' a).toReal) * M.evalAdvFn g τ s'' a| ≤
        B * pmfL1Dist (v s'') (τ j s'') := fun s'' ↦ by
    have hup : (fun k ↦ Function.update τ j v k s'') =
        Function.update (fun k ↦ τ k s'') j (v s'') := by
      funext k; by_cases hk : k = j <;> [subst hk; skip] <;> simp [*]
    simp only [sub_mul, Finset.sum_sub_distrib, jointPolicy_def]
    rw [hup, sum_jointAction_pi_mul _ j, sum_jointAction_pi_mul _ j]
    simp only [Function.update_self, otherPMF_update_self, ← Finset.sum_sub_distrib, ← sub_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ aj : A j,
          |((v s'' aj).toReal - (τ j s'' aj).toReal) *
            ∑ a_neg : OtherAction A j, (otherPMF (fun k ↦ τ k s'') j a_neg).toReal *
              M.evalAdvFn g τ s'' (insertAction aj a_neg)|
        ≤ ∑ aj : A j, |(v s'' aj).toReal - (τ j s'' aj).toReal| * B := by
          refine Finset.sum_le_sum fun aj _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ a_neg : OtherAction A j,
                |(otherPMF (fun k ↦ τ k s'') j a_neg).toReal *
                  M.evalAdvFn g τ s'' (insertAction aj a_neg)|
              ≤ ∑ a_neg : OtherAction A j,
                  (otherPMF (fun k ↦ τ k s'') j a_neg).toReal * B := by
                refine Finset.sum_le_sum fun a_neg _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                exact mul_le_mul_of_nonneg_left (hadv s'' _) ENNReal.toReal_nonneg
            _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ = B * pmfL1Dist (v s'') (τ j s'') := by
          rw [← Finset.sum_mul, pmfL1Dist_def, mul_comm]
  have hsum :
      |∑ s'' : S, M.stateVisitationFrom (PMF.pure s') (Function.update τ j v) s'' *
          ∑ a : JointAction A,
            ((jointPolicy (Function.update τ j v) s'' a).toReal -
              (jointPolicy τ s'' a).toReal) * M.evalAdvFn g τ s'' a| ≤
        (M.mismatchCoeffFrom μ * B) *
          ∑ s'' : S, M.stateVisitationFrom μ τ_ref s'' * pmfL1Dist (v s'') (τ j s'') := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s'' : S,
          |M.stateVisitationFrom (PMF.pure s') (Function.update τ j v) s'' *
            ∑ a : JointAction A,
              ((jointPolicy (Function.update τ j v) s'' a).toReal -
                (jointPolicy τ s'' a).toReal) * M.evalAdvFn g τ s'' a|
        ≤ ∑ s'' : S, (M.mismatchCoeffFrom μ * M.stateVisitationFrom μ τ_ref s'') *
            (B * pmfL1Dist (v s'') (τ j s'')) := by
          refine Finset.sum_le_sum fun s'' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (M.stateVisitationFrom_nonneg _ _ s'')]
          have hv1 : M.stateVisitationFrom (PMF.pure s') (Function.update τ j v) s'' ≤
              M.mismatchCoeffFrom μ * M.stateVisitationFrom μ τ_ref s'' :=
            (M.stateVisitationFrom_le_one (PMF.pure s') _ s'').trans
              (one_le_mismatchCoeffFrom_mul_stateVisitationFrom hExplor τ_ref s'')
          exact mul_le_mul hv1 (hinner s'') (abs_nonneg _)
            (mul_nonneg hm_nn (M.stateVisitationFrom_nonneg μ τ_ref s''))
      _ = (M.mismatchCoeffFrom μ * B) *
            ∑ s'' : S, M.stateVisitationFrom μ τ_ref s'' * pmfL1Dist (v s'') (τ j s'') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
  calc (1 / (1 - M.γ)) *
        |∑ s'' : S, M.stateVisitationFrom (PMF.pure s') (Function.update τ j v) s'' *
          ∑ a : JointAction A,
            ((jointPolicy (Function.update τ j v) s'' a).toReal -
              (jointPolicy τ s'' a).toReal) * M.evalAdvFn g τ s'' a|
      ≤ (1 / (1 - M.γ)) * ((M.mismatchCoeffFrom μ * B) *
          ∑ s'' : S, M.stateVisitationFrom μ τ_ref s'' * pmfL1Dist (v s'') (τ j s'')) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hγ_pos.le)
    _ = (M.mismatchCoeffFrom μ * B / (1 - M.γ)) *
          ∑ s'' : S, M.stateVisitationFrom μ τ_ref s'' * pmfL1Dist (v s'') (τ j s'') := by
        ring

/-- Master second-order performance difference inequality for any two distinct players `i ≠ j`,
any base profile `π_base`, and any evaluation reward `g` whose advantage under `(u₁, u₂)` is
uniformly bounded by `B`: the mixed second-order value difference at initial distribution `μ` is
bounded by `(M_μ * B / (1 - γ)^2) * ∑_s d_μ^{v₁, v₂}(s) (‖v₁(s) - u₁(s)‖₁² + ‖v₂(s) - u₂(s)‖₁²)`.
-/
theorem abs_secondOrderPerfDiff_evalValueFn_of_bound (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (μ : PMF S) (hExplor : M.HasExplorationFrom μ)
    {i j : ι} (hij : i ≠ j) (π_base : DecentralizedPolicy ι S A)
    (u₁ v₁ : S → PMF (A i)) (u₂ v₂ : S → PMF (A j)) {B : ℝ} (hB : 0 ≤ B)
    (hadv : ∀ s a,
      |M.evalAdvFn g (Function.update (Function.update π_base i u₁) j u₂) s a| ≤ B) :
    |M.expectedEvalValueFn g μ (Function.update (Function.update π_base i u₁) j u₂) -
        M.expectedEvalValueFn g μ (Function.update (Function.update π_base i v₁) j u₂) -
        M.expectedEvalValueFn g μ (Function.update (Function.update π_base i u₁) j v₂) +
        M.expectedEvalValueFn g μ (Function.update (Function.update π_base i v₁) j v₂)| ≤
      (M.mismatchCoeffFrom μ * B / (1 - M.γ) ^ 2) *
        ∑ s : S, M.stateVisitationFrom μ (Function.update (Function.update π_base i v₁) j v₂) s *
          (pmfL1Dist (v₁ s) (u₁ s) ^ 2 + pmfL1Dist (v₂ s) (u₂ s) ^ 2) := by
  let p : (S → PMF (A i)) → (S → PMF (A j)) → DecentralizedPolicy ι S A :=
    fun w₁ w₂ ↦ Function.update (Function.update π_base i w₁) j w₂
  change |M.expectedEvalValueFn g μ (p u₁ u₂) - M.expectedEvalValueFn g μ (p v₁ u₂) -
      M.expectedEvalValueFn g μ (p u₁ v₂) + M.expectedEvalValueFn g μ (p v₁ v₂)| ≤ _
  set τ₁₂ := p u₁ u₂
  set τ₁'₂ := p v₁ u₂
  set τ₁₂' := p u₁ v₂
  set τ₁'₂' := p v₁ v₂
  have hτ₁'₂_eq : τ₁'₂ = Function.update τ₁₂ i v₁ := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [τ₁'₂, τ₁₂, p, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [τ₁'₂, τ₁₂, p, hij.symm]
      · simp [τ₁'₂, τ₁₂, p, hki, hkj]
  have hτ₁₂'_eq : τ₁₂' = Function.update τ₁₂ j v₂ := by
    dsimp only [τ₁₂', τ₁₂, p]
    rw [Function.update_idem]
  have hγ_pos := M.one_sub_γ_pos
  have hγ_ne := M.one_sub_γ_ne_zero
  have hm_ge := one_le_mismatchCoeffFrom hExplor
  have hm_nn : 0 ≤ M.mismatchCoeffFrom μ := (M.mismatchCoeffFrom_pos hExplor).le
  have hpdl1 := M.expectedEvalValueFn_sub_eq g μ τ₁₂ τ₁'₂'
  have hpdl2 := M.expectedEvalValueFn_sub_eq g μ τ₁'₂ τ₁'₂'
  have hpdl3 := M.expectedEvalValueFn_sub_eq g μ τ₁₂' τ₁'₂'
  have hexpand : M.expectedEvalValueFn g μ τ₁₂ - M.expectedEvalValueFn g μ τ₁'₂ -
        M.expectedEvalValueFn g μ τ₁₂' + M.expectedEvalValueFn g μ τ₁'₂' =
      (1 / (1 - M.γ)) * ∑ s : S, M.stateVisitationFrom μ τ₁'₂' s *
        ∑ a : JointAction A,
          (-((jointPolicy τ₁'₂' s a).toReal - (jointPolicy τ₁₂ s a).toReal) *
              M.evalAdvFn g τ₁₂ s a +
            ((jointPolicy τ₁'₂' s a).toReal - (jointPolicy τ₁'₂ s a).toReal) *
              M.evalAdvFn g τ₁'₂ s a +
            ((jointPolicy τ₁'₂' s a).toReal - (jointPolicy τ₁₂' s a).toReal) *
              M.evalAdvFn g τ₁₂' s a) := by
    have hfactor : ∀ (f₁ f₂ f₃ : S → JointAction A → ℝ),
        -(1 / (1 - M.γ) * ∑ s, M.stateVisitationFrom μ τ₁'₂' s * ∑ a, f₁ s a) +
          1 / (1 - M.γ) * ∑ s, M.stateVisitationFrom μ τ₁'₂' s * ∑ a, f₂ s a +
          1 / (1 - M.γ) * ∑ s, M.stateVisitationFrom μ τ₁'₂' s * ∑ a, f₃ s a =
        1 / (1 - M.γ) * ∑ s, M.stateVisitationFrom μ τ₁'₂' s *
          ∑ a, (-f₁ s a + f₂ s a + f₃ s a) := fun f₁ f₂ f₃ ↦ by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hid : M.expectedEvalValueFn g μ τ₁₂ - M.expectedEvalValueFn g μ τ₁'₂ -
        M.expectedEvalValueFn g μ τ₁₂' + M.expectedEvalValueFn g μ τ₁'₂' =
      -(M.expectedEvalValueFn g μ τ₁'₂' - M.expectedEvalValueFn g μ τ₁₂) +
        (M.expectedEvalValueFn g μ τ₁'₂' - M.expectedEvalValueFn g μ τ₁'₂) +
        (M.expectedEvalValueFn g μ τ₁'₂' - M.expectedEvalValueFn g μ τ₁₂') := by ring
    rw [hid, hpdl1, hpdl2, hpdl3]
    simpa only [neg_mul] using hfactor _ _ _
  set C₁ : ℝ := (M.mismatchCoeffFrom μ * B / (1 - M.γ)) *
    ∑ s'' : S, M.stateVisitationFrom μ τ₁'₂' s'' * pmfL1Dist (v₁ s'') (u₁ s'')
  set C₂ : ℝ := (M.mismatchCoeffFrom μ * B / (1 - M.γ)) *
    ∑ s'' : S, M.stateVisitationFrom μ τ₁'₂' s'' * pmfL1Dist (v₂ s'') (u₂ s'')
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (div_nonneg (mul_nonneg hm_nn hB) hγ_pos.le)
    (Finset.sum_nonneg fun s'' _ ↦ mul_nonneg (M.stateVisitationFrom_nonneg μ τ₁'₂' s'')
      (pmfL1Dist_nonneg _ _))
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (div_nonneg (mul_nonneg hm_nn hB) hγ_pos.le)
    (Finset.sum_nonneg fun s'' _ ↦ mul_nonneg (M.stateVisitationFrom_nonneg μ τ₁'₂' s'')
      (pmfL1Dist_nonneg _ _))
  have hτ₁₂_i : τ₁₂ i = u₁ := by simp [τ₁₂, p, hij]
  have hτ₁₂_j : τ₁₂ j = u₂ := by simp [τ₁₂, p]
  have hV₁ : ∀ s' : S, |M.evalValueFn g τ₁'₂ s' - M.evalValueFn g τ₁₂ s'| ≤ C₁ := by
    rw [hτ₁'₂_eq]
    simpa only [hτ₁₂_i] using
      M.expectedEvalValueFn_update_sub_abs_le g hB i τ₁₂ v₁ hadv μ hExplor τ₁'₂'
  have hV₂ : ∀ s' : S, |M.evalValueFn g τ₁₂' s' - M.evalValueFn g τ₁₂ s'| ≤ C₂ := by
    rw [hτ₁₂'_eq]
    simpa only [hτ₁₂_j] using
      M.expectedEvalValueFn_update_sub_abs_le g hB j τ₁₂ v₂ hadv μ hExplor τ₁'₂'
  have hstate : ∀ s : S,
      |∑ a : JointAction A,
        (-((jointPolicy τ₁'₂' s a).toReal - (jointPolicy τ₁₂ s a).toReal) *
            M.evalAdvFn g τ₁₂ s a +
          ((jointPolicy τ₁'₂' s a).toReal - (jointPolicy τ₁'₂ s a).toReal) *
            M.evalAdvFn g τ₁'₂ s a +
          ((jointPolicy τ₁'₂' s a).toReal - (jointPolicy τ₁₂' s a).toReal) *
            M.evalAdvFn g τ₁₂' s a)| ≤
        B * pmfL1Dist (v₁ s) (u₁ s) * pmfL1Dist (v₂ s) (u₂ s) +
          M.γ * C₁ * pmfL1Dist (v₂ s) (u₂ s) +
          M.γ * C₂ * pmfL1Dist (v₁ s) (u₁ s) := by
    intro s
    rw [sum_jointAction_pair hij]
    let q₁ : A i → ℝ := fun ai ↦ (v₁ s ai).toReal
    let p₁ : A i → ℝ := fun ai ↦ (u₁ s ai).toReal
    let δ₁ : A i → ℝ := fun ai ↦ q₁ ai - p₁ ai
    let q₂ : A j → ℝ := fun aj ↦ (v₂ s aj).toReal
    let p₂ : A j → ℝ := fun aj ↦ (u₂ s aj).toReal
    let δ₂ : A j → ℝ := fun aj ↦ q₂ aj - p₂ aj
    let r : RestAction A i j → ℝ := fun ar ↦ (restPMF (fun k ↦ π_base k s) i j ar).toReal
    have hsum_q₁ : ∑ ai : A i, q₁ ai = 1 := PMF.sum_toReal_eq_one (v₁ s)
    have hsum_q₂ : ∑ aj : A j, q₂ aj = 1 := PMF.sum_toReal_eq_one (v₂ s)
    have hsum_r : ∑ ar : RestAction A i j, r ar = 1 :=
      PMF.sum_toReal_eq_one (restPMF (fun k ↦ π_base k s) i j)
    have hsum_δ₁ : ∑ ai : A i, δ₁ ai = 0 := by
      simp [δ₁, Finset.sum_sub_distrib, q₁, p₁, PMF.sum_toReal_eq_one]
    have hsum_δ₂ : ∑ aj : A j, δ₂ aj = 0 := by
      simp [δ₂, Finset.sum_sub_distrib, q₂, p₂, PMF.sum_toReal_eq_one]
    have hterm_eq : ∀ ai aj ar,
        (-((jointPolicy τ₁'₂' s (insertTwoAction ai aj ar)).toReal -
              (jointPolicy τ₁₂ s (insertTwoAction ai aj ar)).toReal) *
            M.evalAdvFn g τ₁₂ s (insertTwoAction ai aj ar) +
          ((jointPolicy τ₁'₂' s (insertTwoAction ai aj ar)).toReal -
              (jointPolicy τ₁'₂ s (insertTwoAction ai aj ar)).toReal) *
            M.evalAdvFn g τ₁'₂ s (insertTwoAction ai aj ar) +
          ((jointPolicy τ₁'₂' s (insertTwoAction ai aj ar)).toReal -
              (jointPolicy τ₁₂' s (insertTwoAction ai aj ar)).toReal) *
            M.evalAdvFn g τ₁₂' s (insertTwoAction ai aj ar)) =
        δ₁ ai * δ₂ aj * r ar * M.evalAdvFn g τ₁₂ s (insertTwoAction ai aj ar) +
          q₁ ai * δ₂ aj * r ar *
            (M.evalAdvFn g τ₁'₂ s (insertTwoAction ai aj ar) -
              M.evalAdvFn g τ₁₂ s (insertTwoAction ai aj ar)) +
          δ₁ ai * q₂ aj * r ar *
            (M.evalAdvFn g τ₁₂' s (insertTwoAction ai aj ar) -
              M.evalAdvFn g τ₁₂ s (insertTwoAction ai aj ar)) := by
      intro ai aj ar
      simp only [τ₁₂, τ₁'₂, τ₁₂', τ₁'₂', p,
        toReal_jointPolicy_update_two_insertTwoAction π_base hij]
      dsimp only [δ₁, δ₂, q₁, q₂, p₁, p₂, r]
      ring
    simp_rw [hterm_eq, Finset.sum_add_distrib]
    set S₁ := ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j,
      δ₁ ai * δ₂ aj * r ar * M.evalAdvFn g τ₁₂ s (insertTwoAction ai aj ar)
    set S₂ := ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j,
      q₁ ai * δ₂ aj * r ar *
        (M.evalAdvFn g τ₁'₂ s (insertTwoAction ai aj ar) -
          M.evalAdvFn g τ₁₂ s (insertTwoAction ai aj ar))
    set S₃ := ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j,
      δ₁ ai * q₂ aj * r ar *
        (M.evalAdvFn g τ₁₂' s (insertTwoAction ai aj ar) -
          M.evalAdvFn g τ₁₂ s (insertTwoAction ai aj ar))
    have hS₁ : |S₁| ≤ B * pmfL1Dist (v₁ s) (u₁ s) * pmfL1Dist (v₂ s) (u₂ s) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ ai : A i, |∑ aj : A j, ∑ ar : RestAction A i j,
            δ₁ ai * δ₂ aj * r ar * M.evalAdvFn g τ₁₂ s (insertTwoAction ai aj ar)|
          ≤ ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j,
              |δ₁ ai| * |δ₂ aj| * r ar * B := by
            refine Finset.sum_le_sum fun ai _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun aj _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ar _ ↦ ?_))
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ r ar)]
            exact mul_le_mul_of_nonneg_left (hadv s (insertTwoAction ai aj ar))
              (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ENNReal.toReal_nonneg)
        _ = B * pmfL1Dist (v₁ s) (u₁ s) * pmfL1Dist (v₂ s) (u₂ s) := by
            have hinner : ∀ (ai : A i) (aj : A j),
                ∑ ar : RestAction A i j, |δ₁ ai| * |δ₂ aj| * r ar * B =
                  |δ₁ ai| * |δ₂ aj| * B := fun ai aj ↦ by
              have hcongr : ∀ ar : RestAction A i j,
                  |δ₁ ai| * |δ₂ aj| * r ar * B = (|δ₁ ai| * |δ₂ aj| * B) * r ar :=
                fun _ ↦ by ring
              simp_rw [hcongr, ← Finset.mul_sum, hsum_r, mul_one]
            have hinner2 : ∀ ai : A i,
                ∑ aj : A j, |δ₁ ai| * |δ₂ aj| * B =
                  (|δ₁ ai| * B) * pmfL1Dist (v₂ s) (u₂ s) := fun ai ↦ by
              have hcongr : ∀ aj : A j,
                  |δ₁ ai| * |δ₂ aj| * B = (|δ₁ ai| * B) * |δ₂ aj| := fun _ ↦ by ring
              simp_rw [hcongr, ← Finset.mul_sum, pmfL1Dist_def]; rfl
            have hsum_d1 : ∑ ai : A i, |δ₁ ai| = pmfL1Dist (v₁ s) (u₁ s) :=
              (pmfL1Dist_def (v₁ s) (u₁ s)).symm
            have hB1 : ∀ ai : A i, |δ₁ ai| * B = B * |δ₁ ai| := fun _ ↦ mul_comm _ _
            simp_rw [hinner, hinner2]
            rw [← Finset.sum_mul]
            simp_rw [hB1]
            rw [← Finset.mul_sum, hsum_d1]
    have hS₂ : |S₂| ≤ M.γ * C₁ * pmfL1Dist (v₂ s) (u₂ s) := by
      have hcancel : S₂ = ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j,
          q₁ ai * δ₂ aj * r ar *
            (M.γ * ∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal *
              (M.evalValueFn g τ₁'₂ s' - M.evalValueFn g τ₁₂ s')) := by
        have hconst_zero : ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j,
            q₁ ai * δ₂ aj * r ar * (M.evalValueFn g τ₁'₂ s - M.evalValueFn g τ₁₂ s) = 0 := by
          have hs_ar : ∀ (ai : A i) (aj : A j),
              ∑ ar : RestAction A i j, q₁ ai * δ₂ aj * r ar *
                  (M.evalValueFn g τ₁'₂ s - M.evalValueFn g τ₁₂ s) =
                (q₁ ai * (M.evalValueFn g τ₁'₂ s - M.evalValueFn g τ₁₂ s)) * δ₂ aj :=
            fun ai aj ↦ by
              have hcongr : ∀ ar : RestAction A i j,
                  q₁ ai * δ₂ aj * r ar * (M.evalValueFn g τ₁'₂ s - M.evalValueFn g τ₁₂ s) =
                    ((q₁ ai * (M.evalValueFn g τ₁'₂ s - M.evalValueFn g τ₁₂ s)) * δ₂ aj) * r ar :=
                fun _ ↦ by ring
              simp_rw [hcongr, ← Finset.mul_sum, hsum_r, mul_one]
          simp_rw [hs_ar, ← Finset.mul_sum, hsum_δ₂, mul_zero, Finset.sum_const_zero]
        have hterm : ∀ ai aj ar,
            q₁ ai * δ₂ aj * r ar *
                (M.evalAdvFn g τ₁'₂ s (insertTwoAction ai aj ar) -
                  M.evalAdvFn g τ₁₂ s (insertTwoAction ai aj ar)) =
              q₁ ai * δ₂ aj * r ar *
                  (M.γ * ∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal *
                    (M.evalValueFn g τ₁'₂ s' - M.evalValueFn g τ₁₂ s')) -
                q₁ ai * δ₂ aj * r ar * (M.evalValueFn g τ₁'₂ s - M.evalValueFn g τ₁₂ s) :=
          fun ai aj ar ↦ by
            simp only [evalAdvFn_apply, evalQFn_apply, mul_sub, Finset.sum_sub_distrib]
            ring
        dsimp only [S₂]
        simp_rw [hterm, Finset.sum_sub_distrib]
        rw [hconst_zero, sub_zero]
      rw [hcancel]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ ai : A i, |∑ aj : A j, ∑ ar : RestAction A i j,
            q₁ ai * δ₂ aj * r ar *
              (M.γ * ∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal *
                (M.evalValueFn g τ₁'₂ s' - M.evalValueFn g τ₁₂ s'))|
          ≤ ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j,
              q₁ ai * |δ₂ aj| * r ar * (M.γ * C₁) := by
            refine Finset.sum_le_sum fun ai _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun aj _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ar _ ↦ ?_))
            have hbound_s' : |M.γ * ∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal *
                (M.evalValueFn g τ₁'₂ s' - M.evalValueFn g τ₁₂ s')| ≤ M.γ * C₁ := by
              rw [abs_mul, abs_of_pos M.hγ_pos]
              refine mul_le_mul_of_nonneg_left ?_ M.hγ_pos.le
              calc |∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal *
                    (M.evalValueFn g τ₁'₂ s' - M.evalValueFn g τ₁₂ s')|
                  ≤ ∑ s' : S, |(M.P s (insertTwoAction ai aj ar) s').toReal *
                      (M.evalValueFn g τ₁'₂ s' - M.evalValueFn g τ₁₂ s')| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal * C₁ := by
                    refine Finset.sum_le_sum fun s' _ ↦ ?_
                    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                    exact mul_le_mul_of_nonneg_left (hV₁ s') ENNReal.toReal_nonneg
                _ = C₁ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ q₁ ai),
              abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ r ar)]
            exact mul_le_mul_of_nonneg_left hbound_s'
              (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) ENNReal.toReal_nonneg)
        _ = M.γ * C₁ * pmfL1Dist (v₂ s) (u₂ s) := by
            have hinner : ∀ (ai : A i) (aj : A j),
                ∑ ar : RestAction A i j, q₁ ai * |δ₂ aj| * r ar * (M.γ * C₁) =
                  (q₁ ai * (M.γ * C₁)) * |δ₂ aj| := fun ai aj ↦ by
              have hcongr : ∀ ar : RestAction A i j,
                  q₁ ai * |δ₂ aj| * r ar * (M.γ * C₁) =
                    ((q₁ ai * (M.γ * C₁)) * |δ₂ aj|) * r ar := fun _ ↦ by ring
              simp_rw [hcongr, ← Finset.mul_sum, hsum_r, mul_one]
            have hsum_d2 : ∑ aj : A j, |δ₂ aj| = pmfL1Dist (v₂ s) (u₂ s) :=
              (pmfL1Dist_def (v₂ s) (u₂ s)).symm
            simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, hsum_q₁, one_mul, hsum_d2]
    have hS₃ : |S₃| ≤ M.γ * C₂ * pmfL1Dist (v₁ s) (u₁ s) := by
      have hcancel : S₃ = ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j,
          δ₁ ai * q₂ aj * r ar *
            (M.γ * ∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal *
              (M.evalValueFn g τ₁₂' s' - M.evalValueFn g τ₁₂ s')) := by
        have hconst_zero : ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j,
            δ₁ ai * q₂ aj * r ar * (M.evalValueFn g τ₁₂' s - M.evalValueFn g τ₁₂ s) = 0 := by
          have hs_ar : ∀ (ai : A i) (aj : A j),
              ∑ ar : RestAction A i j, δ₁ ai * q₂ aj * r ar *
                  (M.evalValueFn g τ₁₂' s - M.evalValueFn g τ₁₂ s) =
                (δ₁ ai * (M.evalValueFn g τ₁₂' s - M.evalValueFn g τ₁₂ s)) * q₂ aj :=
            fun ai aj ↦ by
              have hcongr : ∀ ar : RestAction A i j,
                  δ₁ ai * q₂ aj * r ar * (M.evalValueFn g τ₁₂' s - M.evalValueFn g τ₁₂ s) =
                    ((δ₁ ai * (M.evalValueFn g τ₁₂' s - M.evalValueFn g τ₁₂ s)) * q₂ aj) * r ar :=
                fun _ ↦ by ring
              simp_rw [hcongr, ← Finset.mul_sum, hsum_r, mul_one]
          simp_rw [hs_ar, ← Finset.mul_sum, hsum_q₂, mul_one, ← Finset.sum_mul, hsum_δ₁,
            zero_mul]
        have hterm : ∀ ai aj ar,
            δ₁ ai * q₂ aj * r ar *
                (M.evalAdvFn g τ₁₂' s (insertTwoAction ai aj ar) -
                  M.evalAdvFn g τ₁₂ s (insertTwoAction ai aj ar)) =
              δ₁ ai * q₂ aj * r ar *
                  (M.γ * ∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal *
                    (M.evalValueFn g τ₁₂' s' - M.evalValueFn g τ₁₂ s')) -
                δ₁ ai * q₂ aj * r ar * (M.evalValueFn g τ₁₂' s - M.evalValueFn g τ₁₂ s) :=
          fun ai aj ar ↦ by
            simp only [evalAdvFn_apply, evalQFn_apply, mul_sub, Finset.sum_sub_distrib]
            ring
        dsimp only [S₃]
        simp_rw [hterm, Finset.sum_sub_distrib]
        rw [hconst_zero, sub_zero]
      rw [hcancel]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ ai : A i, |∑ aj : A j, ∑ ar : RestAction A i j,
            δ₁ ai * q₂ aj * r ar *
              (M.γ * ∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal *
                (M.evalValueFn g τ₁₂' s' - M.evalValueFn g τ₁₂ s'))|
          ≤ ∑ ai : A i, ∑ aj : A j, ∑ ar : RestAction A i j,
              |δ₁ ai| * q₂ aj * r ar * (M.γ * C₂) := by
            refine Finset.sum_le_sum fun ai _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun aj _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ar _ ↦ ?_))
            have hbound_s' : |M.γ * ∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal *
                (M.evalValueFn g τ₁₂' s' - M.evalValueFn g τ₁₂ s')| ≤ M.γ * C₂ := by
              rw [abs_mul, abs_of_pos M.hγ_pos]
              refine mul_le_mul_of_nonneg_left ?_ M.hγ_pos.le
              calc |∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal *
                    (M.evalValueFn g τ₁₂' s' - M.evalValueFn g τ₁₂ s')|
                  ≤ ∑ s' : S, |(M.P s (insertTwoAction ai aj ar) s').toReal *
                      (M.evalValueFn g τ₁₂' s' - M.evalValueFn g τ₁₂ s')| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ s' : S, (M.P s (insertTwoAction ai aj ar) s').toReal * C₂ := by
                    refine Finset.sum_le_sum fun s' _ ↦ ?_
                    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                    exact mul_le_mul_of_nonneg_left (hV₂ s') ENNReal.toReal_nonneg
                _ = C₂ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ q₂ aj),
              abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ r ar)]
            exact mul_le_mul_of_nonneg_left hbound_s'
              (mul_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
        _ = M.γ * C₂ * pmfL1Dist (v₁ s) (u₁ s) := by
            have hinner : ∀ (ai : A i) (aj : A j),
                ∑ ar : RestAction A i j, |δ₁ ai| * q₂ aj * r ar * (M.γ * C₂) =
                  (|δ₁ ai| * (M.γ * C₂)) * q₂ aj := fun ai aj ↦ by
              have hcongr : ∀ ar : RestAction A i j,
                  |δ₁ ai| * q₂ aj * r ar * (M.γ * C₂) =
                    ((|δ₁ ai| * (M.γ * C₂)) * q₂ aj) * r ar := fun _ ↦ by ring
              simp_rw [hcongr, ← Finset.mul_sum, hsum_r, mul_one]
            have hsum_d1 : ∑ ai : A i, |δ₁ ai| = pmfL1Dist (v₁ s) (u₁ s) :=
              (pmfL1Dist_def (v₁ s) (u₁ s)).symm
            simp_rw [hinner, ← Finset.mul_sum, hsum_q₂, mul_one, ← Finset.sum_mul, hsum_d1]
            ring
    exact (abs_add_le (S₁ + S₂) S₃).trans (add_le_add ((abs_add_le S₁ S₂).trans
      (add_le_add hS₁ hS₂)) hS₃)
  set d : S → ℝ := fun s ↦ M.stateVisitationFrom μ τ₁'₂' s
  set L₁ : S → ℝ := fun s ↦ pmfL1Dist (v₁ s) (u₁ s)
  set L₂ : S → ℝ := fun s ↦ pmfL1Dist (v₂ s) (u₂ s)
  have hd_nn : ∀ s ∈ Finset.univ, 0 ≤ d s := fun s _ ↦ M.stateVisitationFrom_nonneg μ τ₁'₂' s
  have hd_sum : ∑ s ∈ Finset.univ, d s = 1 := M.sum_stateVisitationFrom_eq_one μ τ₁'₂'
  have hCS₁ : (∑ s : S, d s * L₁ s) ^ 2 ≤ ∑ s : S, d s * L₁ s ^ 2 :=
    sq_sum_mul_le_sum_mul_sq Finset.univ d L₁ hd_nn hd_sum
  have hCS₂ : (∑ s : S, d s * L₂ s) ^ 2 ≤ ∑ s : S, d s * L₂ s ^ 2 :=
    sq_sum_mul_le_sum_mul_sq Finset.univ d L₂ hd_nn hd_sum
  have hterm1 : (1 / (1 - M.γ)) * ∑ s : S, d s * (B * L₁ s * L₂ s) ≤
      (B / (2 * (1 - M.γ))) * ∑ s : S, d s * (L₁ s ^ 2 + L₂ s ^ 2) := by
    have hpt : ∀ s : S, d s * (B * L₁ s * L₂ s) ≤
        (B / 2) * (d s * (L₁ s ^ 2 + L₂ s ^ 2)) := fun s ↦ by
      have ham : L₁ s * L₂ s ≤ (L₁ s ^ 2 + L₂ s ^ 2) / 2 := by
        nlinarith [sq_nonneg (L₁ s - L₂ s)]
      have h1 : B * L₁ s * L₂ s ≤ (B / 2) * (L₁ s ^ 2 + L₂ s ^ 2) := by
        calc B * L₁ s * L₂ s = B * (L₁ s * L₂ s) := by ring
          _ ≤ B * ((L₁ s ^ 2 + L₂ s ^ 2) / 2) := mul_le_mul_of_nonneg_left ham hB
          _ = (B / 2) * (L₁ s ^ 2 + L₂ s ^ 2) := by ring
      nlinarith [M.stateVisitationFrom_nonneg μ τ₁'₂' s]
    calc (1 / (1 - M.γ)) * ∑ s : S, d s * (B * L₁ s * L₂ s)
        ≤ (1 / (1 - M.γ)) * ∑ s : S, (B / 2) * (d s * (L₁ s ^ 2 + L₂ s ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hpt s)
            (div_nonneg zero_le_one hγ_pos.le)
      _ = (B / (2 * (1 - M.γ))) * ∑ s : S, d s * (L₁ s ^ 2 + L₂ s ^ 2) := by
          rw [← Finset.mul_sum]; field_simp [hγ_ne]
  have hterm23 : (1 / (1 - M.γ)) * ∑ s : S, d s * (M.γ * C₁ * L₂ s + M.γ * C₂ * L₁ s) ≤
      (M.γ * M.mismatchCoeffFrom μ * B / (1 - M.γ) ^ 2) *
        ∑ s : S, d s * (L₁ s ^ 2 + L₂ s ^ 2) := by
    have hsum_eq : ∑ s : S, d s * (M.γ * C₁ * L₂ s + M.γ * C₂ * L₁ s) =
        2 * (M.γ * M.mismatchCoeffFrom μ * B / (1 - M.γ)) *
          ((∑ s : S, d s * L₁ s) * (∑ s : S, d s * L₂ s)) := by
      have hcongr : ∀ s : S,
          d s * (M.γ * C₁ * L₂ s + M.γ * C₂ * L₁ s) =
            (M.γ * C₁) * (d s * L₂ s) + (M.γ * C₂) * (d s * L₁ s) := fun _ ↦ by ring
      simp_rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [C₁, C₂, d, L₁, L₂]
      ring
    have ham_sum : 2 * ((∑ s : S, d s * L₁ s) * (∑ s : S, d s * L₂ s)) ≤
        ∑ s : S, d s * (L₁ s ^ 2 + L₂ s ^ 2) := by
      have h1 : 2 * ((∑ s : S, d s * L₁ s) * (∑ s : S, d s * L₂ s)) ≤
          (∑ s : S, d s * L₁ s) ^ 2 + (∑ s : S, d s * L₂ s) ^ 2 := by
        nlinarith [sq_nonneg ((∑ s : S, d s * L₁ s) - ∑ s : S, d s * L₂ s)]
      calc 2 * ((∑ s : S, d s * L₁ s) * (∑ s : S, d s * L₂ s))
          ≤ (∑ s : S, d s * L₁ s) ^ 2 + (∑ s : S, d s * L₂ s) ^ 2 := h1
        _ ≤ (∑ s : S, d s * L₁ s ^ 2) + ∑ s : S, d s * L₂ s ^ 2 := add_le_add hCS₁ hCS₂
        _ = ∑ s : S, d s * (L₁ s ^ 2 + L₂ s ^ 2) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcoeff_nn : 0 ≤ M.γ * M.mismatchCoeffFrom μ * B / (1 - M.γ) ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg M.hγ_pos.le hm_nn) hB) (pow_nonneg hγ_pos.le 2)
    calc (1 / (1 - M.γ)) * ∑ s : S, d s * (M.γ * C₁ * L₂ s + M.γ * C₂ * L₁ s)
        = (M.γ * M.mismatchCoeffFrom μ * B / (1 - M.γ) ^ 2) *
            (2 * ((∑ s : S, d s * L₁ s) * (∑ s : S, d s * L₂ s))) := by
          rw [hsum_eq]; field_simp [hγ_ne]
      _ ≤ (M.γ * M.mismatchCoeffFrom μ * B / (1 - M.γ) ^ 2) *
            ∑ s : S, d s * (L₁ s ^ 2 + L₂ s ^ 2) :=
          mul_le_mul_of_nonneg_left ham_sum hcoeff_nn
  have hcomb : B / (2 * (1 - M.γ)) + M.γ * M.mismatchCoeffFrom μ * B / (1 - M.γ) ^ 2 ≤
      M.mismatchCoeffFrom μ * B / (1 - M.γ) ^ 2 := by
    have hdiff : M.mismatchCoeffFrom μ * B / (1 - M.γ) ^ 2 -
          (B / (2 * (1 - M.γ)) + M.γ * M.mismatchCoeffFrom μ * B / (1 - M.γ) ^ 2) =
        B * (1 - M.γ) * (2 * M.mismatchCoeffFrom μ - 1) / (2 * (1 - M.γ) ^ 2) := by
      field_simp [hγ_ne]; ring
    have hnn : 0 ≤ B * (1 - M.γ) * (2 * M.mismatchCoeffFrom μ - 1) / (2 * (1 - M.γ) ^ 2) := by
      have h2m : 0 ≤ 2 * M.mismatchCoeffFrom μ - 1 := by linarith
      positivity
    linarith
  have hsum_nn : 0 ≤ ∑ s : S, d s * (L₁ s ^ 2 + L₂ s ^ 2) :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (M.stateVisitationFrom_nonneg μ τ₁'₂' s) (by positivity)
  rw [hexpand, abs_mul, abs_of_pos (div_pos zero_lt_one hγ_pos)]
  calc (1 / (1 - M.γ)) * |∑ s : S, d s * ∑ a : JointAction A, _|
      ≤ (1 / (1 - M.γ)) * ∑ s : S, d s * |∑ a : JointAction A, _| := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hγ_pos.le)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (M.stateVisitationFrom_nonneg μ τ₁'₂' s)]
    _ ≤ (1 / (1 - M.γ)) * ∑ s : S, d s *
          (B * L₁ s * L₂ s + M.γ * C₁ * L₂ s + M.γ * C₂ * L₁ s) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hstate s) (M.stateVisitationFrom_nonneg μ τ₁'₂' s))
          (div_nonneg zero_le_one hγ_pos.le)
    _ = (1 / (1 - M.γ)) * ∑ s : S, d s * (B * L₁ s * L₂ s) +
          (1 / (1 - M.γ)) * ∑ s : S, d s * (M.γ * C₁ * L₂ s + M.γ * C₂ * L₁ s) := by
        have hsplit : ∀ s : S, d s * (B * L₁ s * L₂ s + M.γ * C₁ * L₂ s + M.γ * C₂ * L₁ s) =
            d s * (B * L₁ s * L₂ s) + d s * (M.γ * C₁ * L₂ s + M.γ * C₂ * L₁ s) :=
          fun _ ↦ by ring
        simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
    _ ≤ (B / (2 * (1 - M.γ)) + M.γ * M.mismatchCoeffFrom μ * B / (1 - M.γ) ^ 2) *
          ∑ s : S, d s * (L₁ s ^ 2 + L₂ s ^ 2) := by
        linarith
    _ ≤ (M.mismatchCoeffFrom μ * B / (1 - M.γ) ^ 2) *
          ∑ s : S, d s * (L₁ s ^ 2 + L₂ s ^ 2) :=
        mul_le_mul_of_nonneg_right hcomb hsum_nn

/-- Specialization of `abs_secondOrderPerfDiff_evalValueFn_of_bound` to any `[0, 1]`-bounded
reward function `g`, yielding the factor `M_μ / (1 - γ) ^ 3`. -/
theorem abs_secondOrderPerfDiff_evalValueFn_le (M : StochasticGame ι S A)
    (g : S → JointAction A → ℝ) (hg₀ : ∀ s a, 0 ≤ g s a) (hg₁ : ∀ s a, g s a ≤ 1)
    (μ : PMF S) (hExplor : M.HasExplorationFrom μ)
    {i j : ι} (hij : i ≠ j) (π_base : DecentralizedPolicy ι S A)
    (u₁ v₁ : S → PMF (A i)) (u₂ v₂ : S → PMF (A j)) :
    |M.expectedEvalValueFn g μ (Function.update (Function.update π_base i u₁) j u₂) -
        M.expectedEvalValueFn g μ (Function.update (Function.update π_base i v₁) j u₂) -
        M.expectedEvalValueFn g μ (Function.update (Function.update π_base i u₁) j v₂) +
        M.expectedEvalValueFn g μ (Function.update (Function.update π_base i v₁) j v₂)| ≤
      (M.mismatchCoeffFrom μ / (1 - M.γ) ^ 3) *
        ∑ s : S, M.stateVisitationFrom μ (Function.update (Function.update π_base i v₁) j v₂) s *
          (pmfL1Dist (v₁ s) (u₁ s) ^ 2 + pmfL1Dist (v₂ s) (u₂ s) ^ 2) := by
  have h := M.abs_secondOrderPerfDiff_evalValueFn_of_bound g μ hExplor hij π_base u₁ v₁ u₂ v₂
    (B := 1 / (1 - M.γ)) (div_nonneg zero_le_one M.one_sub_γ_pos.le)
    (fun s a ↦ M.abs_evalAdvFn_le hg₀ hg₁ _ s a)
  refine h.trans_eq ?_
  have hid : M.mismatchCoeffFrom μ * (1 / (1 - M.γ)) / (1 - M.γ) ^ 2 =
      M.mismatchCoeffFrom μ / (1 - M.γ) ^ 3 := by
    field_simp [M.one_sub_γ_ne_zero]
  rw [hid]

/-- Sharp mismatch-coefficient second-order performance difference bound for agent `i`'s
expected value function `M.expectedValueFn i` under `M.HasExploration`, using
`|M.advFn i τ s a| ≤ M.mismatchCoeff` to eliminate a factor of `1 / (1 - γ)`. -/
theorem abs_secondOrderPerfDiff_valueFn_le (M : StochasticGame ι S A)
    (hExplor : M.HasExploration) {i j : ι} (hij : i ≠ j)
    (π_base : DecentralizedPolicy ι S A) (u₁ v₁ : S → PMF (A i)) (u₂ v₂ : S → PMF (A j)) :
    |M.expectedValueFn i (Function.update (Function.update π_base i u₁) j u₂) -
        M.expectedValueFn i (Function.update (Function.update π_base i v₁) j u₂) -
        M.expectedValueFn i (Function.update (Function.update π_base i u₁) j v₂) +
        M.expectedValueFn i (Function.update (Function.update π_base i v₁) j v₂)| ≤
      (M.mismatchCoeff ^ 2 / (1 - M.γ) ^ 2) *
        ∑ s : S, M.stateVisitation (Function.update (Function.update π_base i v₁) j v₂) s *
          (pmfL1Dist (v₁ s) (u₁ s) ^ 2 + pmfL1Dist (v₂ s) (u₂ s) ^ 2) := by
  have hm_nn : 0 ≤ M.mismatchCoeff := (M.mismatchCoeff_pos hExplor).le
  have hExplorFrom : M.HasExplorationFrom M.ρ := by rwa [← hasExploration_def]
  simp only [expectedValueFn_def, stateVisitation_def]
  have h := M.abs_secondOrderPerfDiff_evalValueFn_of_bound (M.r i) M.ρ hExplorFrom hij π_base
    u₁ v₁ u₂ v₂ (B := M.mismatchCoeff) hm_nn fun s a ↦ by
      simpa only [← advFn_def] using M.abs_advFn_le_mismatchCoeff hExplor i _ s a
  rw [← mismatchCoeff_def, ← sq] at h
  exact h

end SecondOrderPDL

/-- Two-player second-order performance difference inequality (`lem:2nd_ord_perf_diff_ding` of
Ding et al.): for a `[0, 1]`-bounded reward `g` on a two-player stochastic game (`ι = Fin 2`),
the mixed second-order value difference is bounded by
`(2 * M_μ * max |A_i| / (1 - γ)^4) * ∑_s d_μ^{π₁', π₂'}(s) (‖π₁(s) - π₁'(s)‖₂² +`
`‖π₂(s) - π₂'(s)‖₂²)`. -/
theorem secondOrderPerfDiff_twoPlayer {S : Type*} [Fintype S] {A : Fin 2 → Type*}
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] (M : StochasticGame (Fin 2) S A)
    (g : S → JointAction A → ℝ) (hg₀ : ∀ s a, 0 ≤ g s a) (hg₁ : ∀ s a, g s a ≤ 1)
    (μ : PMF S) (hExplor : M.HasExplorationFrom μ)
    (π₁ π₁' : S → PMF (A 0)) (π₂ π₂' : S → PMF (A 1)) :
    let mk : (S → PMF (A 0)) → (S → PMF (A 1)) → DecentralizedPolicy (Fin 2) S A :=
      fun w₁ w₂ i ↦ if hi : i = 0 then hi ▸ w₁ else (show i = 1 by omega) ▸ w₂
    M.expectedEvalValueFn g μ (mk π₁ π₂) - M.expectedEvalValueFn g μ (mk π₁' π₂) -
        M.expectedEvalValueFn g μ (mk π₁ π₂') + M.expectedEvalValueFn g μ (mk π₁' π₂') ≤
      (2 * M.mismatchCoeffFrom μ * (maxActionCard (Fin 2) A : ℝ) / (1 - M.γ) ^ 4) *
        ∑ s : S, M.stateVisitationFrom μ (mk π₁' π₂') s *
          (pmfL2DistSq (π₁ s) (π₁' s) + pmfL2DistSq (π₂ s) (π₂' s)) := by
  intro mk
  let π_base : DecentralizedPolicy (Fin 2) S A := mk π₁ π₂
  have hmk : ∀ w₁ w₂, mk w₁ w₂ = Function.update (Function.update π_base 0 w₁) 1 w₂ := by
    intro w₁ w₂; funext i; fin_cases i <;> simp [mk, π_base]
  rw [hmk π₁ π₂, hmk π₁' π₂, hmk π₁ π₂', hmk π₁' π₂']
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hbase := (le_abs_self _).trans (M.abs_secondOrderPerfDiff_evalValueFn_le g hg₀ hg₁ μ
    hExplor h01 π_base π₁ π₁' π₂ π₂')
  have hγ_pos := M.one_sub_γ_pos
  have hγ_le_one : 1 - M.γ ≤ 1 := by linarith [M.hγ_pos]
  have hm_nn : 0 ≤ M.mismatchCoeffFrom μ := (M.mismatchCoeffFrom_pos hExplor).le
  have hmax_pos : (1 : ℝ) ≤ maxActionCard (Fin 2) A := by
    exact_mod_cast one_le_maxActionCard (Fin 2) A
  have hcoeff : M.mismatchCoeffFrom μ / (1 - M.γ) ^ 3 ≤
      2 * M.mismatchCoeffFrom μ / (1 - M.γ) ^ 4 := by
    have hpow : (1 - M.γ) ^ 4 ≤ (1 - M.γ) ^ 3 := by
      have : (1 - M.γ) ^ 4 = (1 - M.γ) ^ 3 * (1 - M.γ) := by ring
      rw [this]
      exact mul_le_of_le_one_right (pow_nonneg hγ_pos.le 3) hγ_le_one
    have h1 : M.mismatchCoeffFrom μ / (1 - M.γ) ^ 3 ≤ M.mismatchCoeffFrom μ / (1 - M.γ) ^ 4 :=
      div_le_div_of_nonneg_left hm_nn (pow_pos hγ_pos 4) hpow
    have h2 : M.mismatchCoeffFrom μ / (1 - M.γ) ^ 4 ≤
        2 * M.mismatchCoeffFrom μ / (1 - M.γ) ^ 4 :=
      div_le_div_of_nonneg_right (by linarith) (pow_nonneg hγ_pos.le 4)
    exact h1.trans h2
  have hl1_to_l2 : ∀ s : S,
      pmfL1Dist (π₁' s) (π₁ s) ^ 2 + pmfL1Dist (π₂' s) (π₂ s) ^ 2 ≤
        (maxActionCard (Fin 2) A : ℝ) *
          (pmfL2DistSq (π₁ s) (π₁' s) + pmfL2DistSq (π₂ s) (π₂' s)) := fun s ↦ by
    have h1 : pmfL1Dist (π₁' s) (π₁ s) ^ 2 ≤
        (maxActionCard (Fin 2) A : ℝ) * pmfL2DistSq (π₁ s) (π₁' s) := by
      rw [pmfL1Dist_comm]
      exact (pmfL1Dist_sq_le_card_mul_pmfL2DistSq (π₁ s) (π₁' s)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_maxActionCard (A := A) 0))
          (pmfL2DistSq_nonneg _ _))
    have h2 : pmfL1Dist (π₂' s) (π₂ s) ^ 2 ≤
        (maxActionCard (Fin 2) A : ℝ) * pmfL2DistSq (π₂ s) (π₂' s) := by
      rw [pmfL1Dist_comm]
      exact (pmfL1Dist_sq_le_card_mul_pmfL2DistSq (π₂ s) (π₂' s)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_maxActionCard (A := A) 1))
          (pmfL2DistSq_nonneg _ _))
    linarith
  have hsum_le :
      ∑ s : S, M.stateVisitationFrom μ (Function.update (Function.update π_base 0 π₁') 1 π₂') s *
          (pmfL1Dist (π₁' s) (π₁ s) ^ 2 + pmfL1Dist (π₂' s) (π₂ s) ^ 2) ≤
        (maxActionCard (Fin 2) A : ℝ) *
          ∑ s : S, M.stateVisitationFrom μ
            (Function.update (Function.update π_base 0 π₁') 1 π₂') s *
              (pmfL2DistSq (π₁ s) (π₁' s) + pmfL2DistSq (π₂ s) (π₂' s)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hl1_to_l2 s) (M.stateVisitationFrom_nonneg μ _ s)
  have hsum_nn : 0 ≤ ∑ s : S, M.stateVisitationFrom μ
      (Function.update (Function.update π_base 0 π₁') 1 π₂') s *
        (pmfL1Dist (π₁' s) (π₁ s) ^ 2 + pmfL1Dist (π₂' s) (π₂ s) ^ 2) :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (M.stateVisitationFrom_nonneg μ _ s) (by positivity)
  calc _ ≤ (M.mismatchCoeffFrom μ / (1 - M.γ) ^ 3) *
          ∑ s : S, M.stateVisitationFrom μ
            (Function.update (Function.update π_base 0 π₁') 1 π₂') s *
              (pmfL1Dist (π₁' s) (π₁ s) ^ 2 + pmfL1Dist (π₂' s) (π₂ s) ^ 2) := hbase
    _ ≤ (2 * M.mismatchCoeffFrom μ / (1 - M.γ) ^ 4) *
          ∑ s : S, M.stateVisitationFrom μ
            (Function.update (Function.update π_base 0 π₁') 1 π₂') s *
              (pmfL1Dist (π₁' s) (π₁ s) ^ 2 + pmfL1Dist (π₂' s) (π₂ s) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff hsum_nn
    _ ≤ (2 * M.mismatchCoeffFrom μ / (1 - M.γ) ^ 4) * ((maxActionCard (Fin 2) A : ℝ) *
          ∑ s : S, M.stateVisitationFrom μ
            (Function.update (Function.update π_base 0 π₁') 1 π₂') s *
              (pmfL2DistSq (π₁ s) (π₁' s) + pmfL2DistSq (π₂ s) (π₂' s))) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg (mul_nonneg zero_le_two hm_nn)
          (pow_nonneg hγ_pos.le 4))
    _ = (2 * M.mismatchCoeffFrom μ * (maxActionCard (Fin 2) A : ℝ) / (1 - M.γ) ^ 4) *
          ∑ s : S, M.stateVisitationFrom μ
            (Function.update (Function.update π_base 0 π₁') 1 π₂') s *
              (pmfL2DistSq (π₁ s) (π₁' s) + pmfL2DistSq (π₂ s) (π₂' s)) := by
        ring

/-! ## Section 3: Performance Improvement Bound for General Markov Potential Games -/

section GeneralPerfBound

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
  [∀ k, Fintype (A k)]

private lemma sum_fin_pairs_add_le {n : ℕ} {f : Fin n → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (f i + f j) ≤
      2 * (n : ℝ) * ∑ k : Fin n, f k := by
  calc ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (f i + f j)
      ≤ ∑ i : Fin n, ∑ j : Fin n, (f i + f j) :=
        Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ ↦ add_nonneg (hf i) (hf j)
    _ = 2 * (n : ℝ) * ∑ k : Fin n, f k := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring

/-- General-MPG one-step potential improvement lower bound (`lem:general_perf_bound`) for
independent natural policy gradient under `IsGeneralMarkovPotentialGame` and `HasExploration`. -/
theorem expectedGeneralPotential_mpgNpgStep_sub_ge [Nonempty ι]
    (M : StochasticGame ι S A) {Φ : DecentralizedPolicy ι S A → S → ℝ}
    (hMPG : M.IsGeneralMarkovPotentialGame Φ) (hExplor : M.HasExploration)
    (π : DecentralizedPolicy ι S A) {η : ℝ} (hη : 0 ≤ η) :
    (1 / (1 - M.γ) -
        2 * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) * (Fintype.card ι : ℝ) * η /
          (1 - M.γ) ^ 3) *
      ∑ i : ι, ∑ s : S,
        M.stateVisitation (Function.update π i (M.mpgNpgStep η π i)) s *
          ∑ ai : A i, (M.mpgNpgStep η π i s ai).toReal * M.marginalAdvFn i π s ai ≤
      M.expectedGeneralPotential Φ (M.mpgNpgStep η π) - M.expectedGeneralPotential Φ π := by
  obtain ⟨s₀, _⟩ := M.ρ.support_nonempty
  let _ : ∀ j, Nonempty (A j) := fun j ↦ ⟨(π j s₀).support_nonempty.choose⟩
  set π' := M.mpgNpgStep η π
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hγ_pos := M.one_sub_γ_pos
  have hγ_ne := M.one_sub_γ_ne_zero
  have hm_nn : 0 ≤ M.mismatchCoeff := (M.mismatchCoeff_pos hExplor).le
  have hdecomp := sub_eq_sum_single_add_sum_pairs (M.expectedGeneralPotential Φ) e π π'
  let imp : ι → ℝ := fun i ↦
    ∑ s : S, M.stateVisitation (Function.update π i (π' i)) s *
      ∑ ai : A i, (π' i s ai).toReal * M.marginalAdvFn i π s ai
  have himp_nn : ∀ i : ι, 0 ≤ imp i := fun i ↦
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (M.stateVisitation_nonneg _ s)
      (M.sum_mpgNpgStep_mul_marginalAdvFn_nonneg π hη i s)
  have himp_sum_nn : 0 ≤ ∑ i : ι, imp i := Finset.sum_nonneg fun i _ ↦ himp_nn i
  have hsingle : ∀ i : ι,
      M.expectedGeneralPotential Φ (Function.update π i (π' i)) -
          M.expectedGeneralPotential Φ π =
        (1 / (1 - M.γ)) * imp i := fun i ↦ by
    rw [← M.expectedValueFn_update_sub_eq_expectedGeneralPotential_sub hMPG i π (π' i),
      expectedValueFn_def, expectedValueFn_def,
      M.expectedEvalValueFn_update_sub_eq (M.r i) M.ρ i π (π' i)]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [stateVisitation_def]
    congr 1
    simp only [sub_mul, Finset.sum_sub_distrib, ← marginalAdvFn_def,
      M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero]
  have hpair : ∀ (p q : Fin (Fintype.card ι)), p < q →
      |M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π' (e q))) -
          M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π' (e q))) -
          M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π (e q))) +
          M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π (e q)))| ≤
        (M.mismatchCoeff ^ 3 * η / (1 - M.γ) ^ 3) * (imp (e p) + imp (e q)) := by
    intro p q hpq
    have hij : e p ≠ e q := fun h ↦ hpq.ne (e.injective h)
    let π_base := dingHybrid π π' e p q (π (e p)) (π (e q))
    have hmk : ∀ (u₁ : S → PMF (A (e p))) (u₂ : S → PMF (A (e q))),
        dingHybrid π π' e p q u₁ u₂ =
          Function.update (Function.update π_base (e p) u₁) (e q) u₂ := by
      intro u₁ u₂
      dsimp only [π_base]
      rw [update_dingHybrid_fst, update_dingHybrid_snd _ _ _ hpq.ne]
    have hpot1 :
        M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π' (e q))) -
            M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π' (e q))) =
          M.expectedValueFn (e p)
              (Function.update (Function.update π_base (e p) (π' (e p))) (e q) (π' (e q))) -
            M.expectedValueFn (e p)
              (Function.update (Function.update π_base (e p) (π (e p))) (e q) (π' (e q))) := by
      rw [← hmk (π' (e p)) (π' (e q)), ← hmk (π (e p)) (π' (e q)),
        ← update_dingHybrid_fst π π' e p q (π (e p)) (π' (e p)) (π' (e q))]
      exact (M.expectedValueFn_update_sub_eq_expectedGeneralPotential_sub hMPG (e p) _ _).symm
    have hpot2 :
        M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π (e q))) -
            M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π (e q))) =
          M.expectedValueFn (e p)
              (Function.update (Function.update π_base (e p) (π' (e p))) (e q) (π (e q))) -
            M.expectedValueFn (e p)
              (Function.update (Function.update π_base (e p) (π (e p))) (e q) (π (e q))) := by
      rw [← hmk (π' (e p)) (π (e q)), ← hmk (π (e p)) (π (e q)),
        ← update_dingHybrid_fst π π' e p q (π (e p)) (π' (e p)) (π (e q))]
      exact (M.expectedValueFn_update_sub_eq_expectedGeneralPotential_sub hMPG (e p) _ _).symm
    have hrearr :
        M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π' (e q))) -
            M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π' (e q))) -
            M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π (e q))) +
            M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π (e q))) =
          M.expectedValueFn (e p)
              (Function.update (Function.update π_base (e p) (π (e p))) (e q) (π (e q))) -
            M.expectedValueFn (e p)
              (Function.update (Function.update π_base (e p) (π' (e p))) (e q) (π (e q))) -
            M.expectedValueFn (e p)
              (Function.update (Function.update π_base (e p) (π (e p))) (e q) (π' (e q))) +
            M.expectedValueFn (e p)
              (Function.update (Function.update π_base (e p) (π' (e p))) (e q) (π' (e q))) := by
      linarith [hpot1, hpot2]
    rw [hrearr]
    have h2nd := M.abs_secondOrderPerfDiff_valueFn_le hExplor hij π_base
      (π (e p)) (π' (e p)) (π (e q)) (π' (e q))
    set τ₁'₂' := Function.update (Function.update π_base (e p) (π' (e p))) (e q) (π' (e q))
    have hst : ∀ s : S,
        M.stateVisitation τ₁'₂' s *
            (pmfL1Dist (π' (e p) s) (π (e p) s) ^ 2 +
              pmfL1Dist (π' (e q) s) (π (e q) s) ^ 2) ≤
          (M.mismatchCoeff * (η / (1 - M.γ))) *
            (M.stateVisitation (Function.update π (e p) (π' (e p))) s *
                ∑ ai : A (e p), (π' (e p) s ai).toReal * M.marginalAdvFn (e p) π s ai +
              M.stateVisitation (Function.update π (e q) (π' (e q))) s *
                ∑ aj : A (e q), (π' (e q) s aj).toReal * M.marginalAdvFn (e q) π s aj) := by
      intro s
      have hl1_p : pmfL1Dist (π' (e p) s) (π (e p) s) ^ 2 ≤
          (η / (1 - M.γ)) *
            ∑ ai : A (e p), (π' (e p) s ai).toReal * M.marginalAdvFn (e p) π s ai := by
        have hp := pmfL1Dist_expTiltPMF_sq_le (π (e p) s)
          (M.marginalAdvFn (e p) π s) (η / (1 - M.γ))
        simpa only [π', mpgNpgStep_apply, sub_mul, Finset.sum_sub_distrib,
          M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero] using hp
      have hl1_q : pmfL1Dist (π' (e q) s) (π (e q) s) ^ 2 ≤
          (η / (1 - M.γ)) *
            ∑ aj : A (e q), (π' (e q) s aj).toReal * M.marginalAdvFn (e q) π s aj := by
        have hq := pmfL1Dist_expTiltPMF_sq_le (π (e q) s)
          (M.marginalAdvFn (e q) π s) (η / (1 - M.γ))
        simpa only [π', mpgNpgStep_apply, sub_mul, Finset.sum_sub_distrib,
          M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero] using hq
      have hvis_p : M.stateVisitation τ₁'₂' s ≤
          M.mismatchCoeff * M.stateVisitation (Function.update π (e p) (π' (e p))) s := by
        rw [stateVisitation_def]
        exact (M.stateVisitationFrom_le_one M.ρ τ₁'₂' s).trans
          (M.one_le_mismatchCoeff_mul_stateVisitation hExplor _ s)
      have hvis_q : M.stateVisitation τ₁'₂' s ≤
          M.mismatchCoeff * M.stateVisitation (Function.update π (e q) (π' (e q))) s := by
        rw [stateVisitation_def]
        exact (M.stateVisitationFrom_le_one M.ρ τ₁'₂' s).trans
          (M.one_le_mismatchCoeff_mul_stateVisitation hExplor _ s)
      have hterm_p : M.stateVisitation τ₁'₂' s * pmfL1Dist (π' (e p) s) (π (e p) s) ^ 2 ≤
          (M.mismatchCoeff * (η / (1 - M.γ))) *
            (M.stateVisitation (Function.update π (e p) (π' (e p))) s *
              ∑ ai : A (e p), (π' (e p) s ai).toReal * M.marginalAdvFn (e p) π s ai) := by
        have h1 := mul_le_mul hvis_p hl1_p (sq_nonneg _)
          (mul_nonneg hm_nn (M.stateVisitation_nonneg _ s))
        linarith
      have hterm_q : M.stateVisitation τ₁'₂' s * pmfL1Dist (π' (e q) s) (π (e q) s) ^ 2 ≤
          (M.mismatchCoeff * (η / (1 - M.γ))) *
            (M.stateVisitation (Function.update π (e q) (π' (e q))) s *
              ∑ aj : A (e q), (π' (e q) s aj).toReal * M.marginalAdvFn (e q) π s aj) := by
        have h1 := mul_le_mul hvis_q hl1_q (sq_nonneg _)
          (mul_nonneg hm_nn (M.stateVisitation_nonneg _ s))
        linarith
      linarith
    have hsum_st :
        ∑ s : S, M.stateVisitation τ₁'₂' s *
            (pmfL1Dist (π' (e p) s) (π (e p) s) ^ 2 +
              pmfL1Dist (π' (e q) s) (π (e q) s) ^ 2) ≤
          (M.mismatchCoeff * (η / (1 - M.γ))) * (imp (e p) + imp (e q)) := by
      calc ∑ s : S, M.stateVisitation τ₁'₂' s *
            (pmfL1Dist (π' (e p) s) (π (e p) s) ^ 2 +
              pmfL1Dist (π' (e q) s) (π (e q) s) ^ 2)
          ≤ ∑ s : S, (M.mismatchCoeff * (η / (1 - M.γ))) *
              (M.stateVisitation (Function.update π (e p) (π' (e p))) s *
                  ∑ ai : A (e p), (π' (e p) s ai).toReal * M.marginalAdvFn (e p) π s ai +
                M.stateVisitation (Function.update π (e q) (π' (e q))) s *
                  ∑ aj : A (e q), (π' (e q) s aj).toReal * M.marginalAdvFn (e q) π s aj) :=
            Finset.sum_le_sum fun s _ ↦ hst s
        _ = (M.mismatchCoeff * (η / (1 - M.γ))) * (imp (e p) + imp (e q)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine h2nd.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hsum_st
      (div_nonneg (pow_nonneg hm_nn 2) (pow_nonneg hγ_pos.le 2))
    refine hmul.trans_eq ?_
    field_simp [hγ_ne]
  have herr_sum :
      |∑ p : Fin (Fintype.card ι),
          ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ p < q),
            (M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π' (e q))) -
              M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π' (e q))) -
              M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π (e q))) +
              M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π (e q))))| ≤
        (2 * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) * (Fintype.card ι : ℝ) * η /
            (1 - M.γ) ^ 3) * ∑ i : ι, imp i := by
    have hstep1 :
        |∑ p : Fin (Fintype.card ι),
            ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ p < q),
              (M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π' (e q))) -
                M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π' (e q))) -
                M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π (e q))) +
                M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π (e q))))| ≤
          (M.mismatchCoeff ^ 3 * η / (1 - M.γ) ^ 3) *
            ∑ p : Fin (Fintype.card ι),
              ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ p < q),
                (imp (e p) + imp (e q)) := by
      calc _ ≤ ∑ p : Fin (Fintype.card ι),
              |∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ p < q), _| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin (Fintype.card ι),
              ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ p < q),
                (M.mismatchCoeff ^ 3 * η / (1 - M.γ) ^ 3) * (imp (e p) + imp (e q)) :=
            Finset.sum_le_sum fun p _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦
                hpair p q (Finset.mem_filter.mp hq).2)
        _ = (M.mismatchCoeff ^ 3 * η / (1 - M.γ) ^ 3) *
              ∑ p : Fin (Fintype.card ι),
                ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ p < q),
                  (imp (e p) + imp (e q)) := by
            simp_rw [← Finset.mul_sum]
    have hpairs_le :
        ∑ p : Fin (Fintype.card ι),
            ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ p < q),
              (imp (e p) + imp (e q)) ≤
          2 * (Fintype.card ι : ℝ) * ∑ i : ι, imp i := by
      have h1 := sum_fin_pairs_add_le (fun k : Fin (Fintype.card ι) ↦ himp_nn (e k))
      rwa [Equiv.sum_comp e imp] at h1
    have hcoeff_nn : 0 ≤ M.mismatchCoeff ^ 3 * η / (1 - M.γ) ^ 3 :=
      div_nonneg (mul_nonneg (pow_nonneg hm_nn 3) hη) (pow_nonneg hγ_pos.le 3)
    have hmax_ge : (1 : ℝ) ≤ (maxActionCard ι A : ℝ) := by
      exact_mod_cast one_le_maxActionCard ι A
    calc _ ≤ (M.mismatchCoeff ^ 3 * η / (1 - M.γ) ^ 3) *
              (2 * (Fintype.card ι : ℝ) * ∑ i : ι, imp i) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hpairs_le hcoeff_nn)
      _ ≤ (M.mismatchCoeff ^ 3 * η / (1 - M.γ) ^ 3) *
            ((maxActionCard ι A : ℝ) * (2 * (Fintype.card ι : ℝ) * ∑ i : ι, imp i)) := by
          refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
          exact le_mul_of_one_le_left (mul_nonneg (by positivity) himp_sum_nn) hmax_ge
      _ = (2 * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) * (Fintype.card ι : ℝ) * η /
              (1 - M.γ) ^ 3) * ∑ i : ι, imp i := by ring
  have hsingle_sum :
      ∑ i : ι, (M.expectedGeneralPotential Φ (Function.update π i (π' i)) -
          M.expectedGeneralPotential Φ π) =
        (1 / (1 - M.γ)) * ∑ i : ι, imp i := by
    simp_rw [hsingle, ← Finset.mul_sum]
  have hneg := neg_abs_le (∑ p : Fin (Fintype.card ι),
    ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ p < q),
      (M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π' (e q))) -
        M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π' (e q))) -
        M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π' (e p)) (π (e q))) +
        M.expectedGeneralPotential Φ (dingHybrid π π' e p q (π (e p)) (π (e q)))))
  change (1 / (1 - M.γ) -
      2 * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) * (Fintype.card ι : ℝ) * η /
        (1 - M.γ) ^ 3) * ∑ i : ι, imp i ≤
      M.expectedGeneralPotential Φ π' - M.expectedGeneralPotential Φ π
  linarith

/-- Monotonicity of the expected general potential along `mpgNpgStep` whenever
$0 \le \eta \le (1 - \gamma)^2 / (2 M^3 \max_i |\mathcal{A}_i|\, n)$. -/
theorem expectedGeneralPotential_mpgNpgStep_ge [Nonempty ι]
    (M : StochasticGame ι S A) {Φ : DecentralizedPolicy ι S A → S → ℝ}
    (hMPG : M.IsGeneralMarkovPotentialGame Φ) (hExplor : M.HasExploration)
    (π : DecentralizedPolicy ι S A) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη_le : 2 * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) * (Fintype.card ι : ℝ) * η ≤
      (1 - M.γ) ^ 2) :
    M.expectedGeneralPotential Φ π ≤ M.expectedGeneralPotential Φ (M.mpgNpgStep η π) := by
  have hγ_pos := M.one_sub_γ_pos
  have hstep := M.expectedGeneralPotential_mpgNpgStep_sub_ge hMPG hExplor π hη₀
  have hfactor : 0 ≤ 1 / (1 - M.γ) -
      2 * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) * (Fintype.card ι : ℝ) * η /
        (1 - M.γ) ^ 3 := by
    have hdiv : 2 * M.mismatchCoeff ^ 3 * (maxActionCard ι A : ℝ) * (Fintype.card ι : ℝ) * η /
        (1 - M.γ) ^ 3 ≤ (1 - M.γ) ^ 2 / (1 - M.γ) ^ 3 :=
      div_le_div_of_nonneg_right hη_le (pow_nonneg hγ_pos.le 3)
    have hid : (1 - M.γ) ^ 2 / (1 - M.γ) ^ 3 = 1 / (1 - M.γ) := by
      field_simp [M.one_sub_γ_ne_zero]
    linarith
  have hsum_nn : 0 ≤ ∑ i : ι, ∑ s : S,
      M.stateVisitation (Function.update π i (M.mpgNpgStep η π i)) s *
        ∑ ai : A i, (M.mpgNpgStep η π i s ai).toReal * M.marginalAdvFn i π s ai :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (M.stateVisitation_nonneg _ s)
        (M.sum_mpgNpgStep_mul_marginalAdvFn_nonneg π hη₀ i s)
  linarith [mul_nonneg hfactor hsum_nn]

end GeneralPerfBound

end StochasticGame

end Papers.arxiv_2310_09727


