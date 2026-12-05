module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoran D. Mitrovic, Ivan D. Arandjelovic,
   "Some fixed points results for extended nonlinear contractions defined on $d-CS$ spaces",
   arXiv:2309.10429, https://arxiv.org/abs/2309.10429. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.Basic
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2309_10429.DCSpaces

import Mathlib.Tactic

/-!
# Iterated Maximum Distances and Space-Class Inclusions for $d$-CS Spaces

This module formalizes under standard Lean axioms the iterated maximum distance construction
`iterMaxDist` (as well as its diagonal-free counterpart `uncondIterMaxDist`) and the inclusions
of complete metric, symmetric, quasi-metric, quasi-$b$-metric, and $b$-metric spaces into $d$-CS
spaces, together with a verified counterexample for the distinct-maps formulation of the iterated
maximum lemma in Aranđelović and Mitrović (`arXiv:2309.10429`).

## Main declarations

* `Papers.arxiv_2309_10429.iterMaxDist`, `uncondIterMaxDist`: iterated maximum distances
  $\max_{0 \le i \le n} d(f^i(x), g^i(y))$ (with zeroed diagonal vs. without zeroed diagonal).
* `Papers.arxiv_2309_10429.isDCSSpace_iterMaxDist`, `satisfiesW3_iterMaxDist`,
  `satisfiesJMS_iterMaxDist`: repaired single-map $d$-CS completeness of `iterMaxDist d f f n`
  (unconditional on self-distances) and zero-diagonal inheritance of `(W3)` and `(JMS)`.
* `Papers.arxiv_2309_10429.isDCSSpace_uncondIterMaxDist`, `satisfiesW3_uncondIterMaxDist`,
  `satisfiesJMS_uncondIterMaxDist`: unconditional inheritance of $d$-CS, `(W3)`, and `(JMS)` for
  the non-zeroed-diagonal `uncondIterMaxDist`.
* `Papers.arxiv_2309_10429.errata_lemma3_1_distinct_maps_counterexample`: counterexample on
  `Fin 3 × Option ℕ` showing `iterMaxDist` with two distinct left sequentially $d$-continuous
  maps need not be a $d$-CS space.
* `Papers.arxiv_2309_10429.IsQuasiBMetric`, `IsCompleteQuasiBMetric`, `IsCompleteSymmetric`,
  `isDCSSpace_of_metricSpace`, `IsCompleteQuasiMetric.isDCSSpace`,
  `IsCompleteQuasiBMetric.isDCSSpace`, `IsCompleteSymmetric.isDCSSpace`,
  `isDCSSpace_of_bMetric`: bridges from classical and generalized metric classes into $d$-CS
  spaces.

## Source correspondence

* Abstract and Section 1: `isDCSSpace_of_metricSpace`, `IsCompleteSymmetric.isDCSSpace`,
  `IsCompleteQuasiMetric.isDCSSpace`, `IsCompleteQuasiBMetric.isDCSSpace`,
  `isDCSSpace_of_bMetric`, `satisfiesW3_of_bMetric`, `satisfiesJMS_of_bMetric`.
* Section 3, Lemma 3.9: `iterMaxDist`, `uncondIterMaxDist`,
  `isDCSSpace_iterMaxDist`, `satisfiesW3_iterMaxDist`, `satisfiesJMS_iterMaxDist`, and
  `errata_lemma3_1_distinct_maps_counterexample`.

## Formalization Notes

* Section 3, Lemma 3.9: With two distinct left sequentially $d$-continuous
  maps $f \ne g$, `iterMaxDist d f g n` need not define a $d$-CS space (witnessed by
  `errata_lemma3_1_distinct_maps_counterexample` on `Fin 3 × Option ℕ`, satisfying `(A1)`,
  `IsDCSSpace`, `(W3)`, and `(JMS)`). Restricting to the single-map case $f = g$ (applied in
  Theorem 4.6) makes `IsDCSSpace (iterMaxDist d f f n)` valid unconditionally without requiring
  $d(x, x) = 0$ (`isDCSSpace_iterMaxDist`); the proof's auxiliary remarks $d \le d_*$ and
  `(W3)`/`(JMS)` inheritance on zeroed-diagonal `iterMaxDist` use $d(x, x) = 0$ and hold
  unconditionally on `uncondIterMaxDist`.
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_2309_10429

/-! ### Lemma 3.9: Iterated maximum distances and counterexample for distinct maps -/

section IterMaxDist

variable {X : Type*}

/-- Iterated maximum distance $d_*(x, y) = \max_{0 \le i \le n} d(f^i(x), g^i(y))$ for
$x \ne y$, zeroed on the diagonal. -/
noncomputable def iterMaxDist (d : X → X → ℝ) (f g : X → X) (n : ℕ) (x y : X) : ℝ := by
  classical
  exact if x = y then 0 else (Finset.Iic n).sup' Finset.nonempty_Iic (fun i ↦ d (f^[i] x) (g^[i] y))

/-- Definitional unfolding of `iterMaxDist`. -/
theorem iterMaxDist_def (d : X → X → ℝ) (f g : X → X) (n : ℕ) (x y : X) :
    iterMaxDist d f g n x y =
      (by classical exact if x = y then 0 else
        (Finset.Iic n).sup' Finset.nonempty_Iic (fun i ↦ d (f^[i] x) (g^[i] y))) := rfl

/-- `iterMaxDist` vanishes on the diagonal. -/
@[simp]
theorem iterMaxDist_self (d : X → X → ℝ) (f g : X → X) (n : ℕ) (x : X) :
    iterMaxDist d f g n x x = 0 := by classical simp [iterMaxDist]

/-- Off-diagonal evaluation of `iterMaxDist`. -/
theorem iterMaxDist_of_ne {d : X → X → ℝ} {f g : X → X} {n : ℕ} {x y : X} (hxy : x ≠ y) :
    iterMaxDist d f g n x y =
      (Finset.Iic n).sup' Finset.nonempty_Iic (fun i ↦ d (f^[i] x) (g^[i] y)) := by
  classical simp [iterMaxDist, hxy]

/-- `iterMaxDist` is nonnegative whenever `d` is nonnegative. -/
theorem isNonnegDist_iterMaxDist {d : X → X → ℝ} (hd : IsNonnegDist d) (f g : X → X) (n : ℕ) :
    IsNonnegDist (iterMaxDist d f g n) := by
  classical
  intro x y
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [iterMaxDist_of_ne hxy]
    exact (hd x y).trans
      (Finset.le_sup' (fun i ↦ d (f^[i] x) (g^[i] y)) (Finset.mem_Iic.mpr (Nat.zero_le n)))

/-- Off-diagonal bound `d (f^[i] x) (g^[i] y) ≤ iterMaxDist d f g n x y` for `i ≤ n`. -/
theorem iterate_le_iterMaxDist_of_ne {d : X → X → ℝ} {f g : X → X} {n i : ℕ} (hi : i ≤ n)
    {x y : X} (hxy : x ≠ y) :
    d (f^[i] x) (g^[i] y) ≤ iterMaxDist d f g n x y := by
  rw [iterMaxDist_of_ne hxy]
  exact Finset.le_sup' (fun j ↦ d (f^[j] x) (g^[j] y)) (Finset.mem_Iic.mpr hi)

/-- Off-diagonal bound `d x y ≤ iterMaxDist d f g n x y`. -/
theorem le_iterMaxDist_of_ne {d : X → X → ℝ} (f g : X → X) (n : ℕ) {x y : X} (hxy : x ≠ y) :
    d x y ≤ iterMaxDist d f g n x y := by
  simpa using iterate_le_iterMaxDist_of_ne (f := f) (g := g) (Nat.zero_le n) hxy

/-- Pointwise domination `d x y ≤ iterMaxDist d f g n x y` when `d` vanishes on the diagonal. -/
theorem le_iterMaxDist {d : X → X → ℝ} (hdiag : ∀ x, d x x = 0) (f g : X → X) (n : ℕ)
    (x y : X) : d x y ≤ iterMaxDist d f g n x y := by
  by_cases hxy : x = y
  · subst hxy; simp [hdiag]
  · exact le_iterMaxDist_of_ne f g n hxy

/-- Iterate domination for `f = g` when `d` vanishes on the diagonal. -/
theorem iterate_le_iterMaxDist_same {d : X → X → ℝ} (hdiag : ∀ x, d x x = 0) (f : X → X)
    {n i : ℕ} (hi : i ≤ n) (x y : X) :
    d (f^[i] x) (f^[i] y) ≤ iterMaxDist d f f n x y := by
  by_cases hxy : x = y
  · subst hxy; simp [hdiag]
  · exact iterate_le_iterMaxDist_of_ne hi hxy

private lemma exists_strictMono_ne_and_surj_of_finite_fibers {u : ℕ → X}
    (hfin : ∀ x : X, {k : ℕ | u k = x}.Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ ⦃i j : ℕ⦄, i < j → u (φ i) ≠ u (φ j)) ∧
      ∀ k : ℕ, ∃ i : ℕ, u k = u (φ i) := by
  classical
  have hnext : ∀ (s : Finset X) (m : ℕ), ∃ k : ℕ, m < k ∧ u k ∉ s := by
    intro s m
    have hfin_s : {k : ℕ | u k ∈ s}.Finite := by
      have heq : {k : ℕ | u k ∈ s} = ⋃ x ∈ (s : Set X), {k : ℕ | u k = x} := by
        ext k; simp
      rw [heq]
      exact s.finite_toSet.biUnion (fun x _ ↦ hfin x)
    have hfin_le : {k : ℕ | k ≤ m ∨ u k ∈ s}.Finite :=
      (Set.finite_le_nat m).union hfin_s
    rcases hfin_le.infinite_compl.nonempty with ⟨k, hk⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_le] at hk
    exact ⟨k, hk.1, hk.2⟩
  let step : Finset X × ℕ → Finset X × ℕ := fun p ↦
    let k := Nat.find (hnext p.1 p.2)
    (insert (u k) p.1, k)
  let state : ℕ → Finset X × ℕ := fun j ↦ step^[j] ({u 0}, 0)
  let φ : ℕ → ℕ := fun j ↦ (state j).2
  have hstate_succ : ∀ j : ℕ, state (j + 1) = step (state j) :=
    fun j ↦ Function.iterate_succ_apply' step j ({u 0}, 0)
  have hφ_succ : ∀ j : ℕ, φ (j + 1) = Nat.find (hnext (state j).1 (state j).2) := by
    intro j
    dsimp [φ]
    rw [hstate_succ j]
  have hφ_lt_succ : ∀ j : ℕ, φ j < φ (j + 1) := by
    intro j
    rw [hφ_succ j]
    exact (Nat.find_spec (hnext (state j).1 (state j).2)).1
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ hφ_lt_succ
  have hmem_self : ∀ j : ℕ, u (φ j) ∈ (state j).1 := by
    intro j
    cases j with
    | zero => simp [φ, state]
    | succ j =>
      rw [hφ_succ j, hstate_succ j]
      exact Finset.mem_insert_self _ _
  have hsub_succ : ∀ j : ℕ, (state j).1 ⊆ (state (j + 1)).1 := by
    intro j
    rw [hstate_succ j]
    exact Finset.subset_insert _ _
  have hsub : ∀ ⦃i j : ℕ⦄, i ≤ j → (state i).1 ⊆ (state j).1 := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.rfl
    | @step m _ ih => exact ih.trans (hsub_succ m)
  have hne : ∀ ⦃i j : ℕ⦄, i < j → u (φ i) ≠ u (φ j) := by
    intro i j hij
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hij))
    have him : i ≤ m := Nat.lt_succ_iff.mp hij
    have hmem : u (φ i) ∈ (state m).1 := hsub him (hmem_self i)
    have hnotmem : u (φ (m + 1)) ∉ (state m).1 := by
      rw [hφ_succ m]
      exact (Nat.find_spec (hnext (state m).1 (state m).2)).2
    intro heq
    exact hnotmem (heq ▸ hmem)
  have hcover_state : ∀ k : ℕ, ∃ j : ℕ, u k ∈ (state j).1 := by
    intro k
    by_cases hk0 : k = 0
    · exact ⟨0, by simp [hk0, state]⟩
    · by_contra hnot
      push Not at hnot
      have hge : k ≤ φ k := hφ_strict.id_le k
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero hk0
      have hlt_find : ∃ j : ℕ, φ j < m + 1 ∧ m + 1 ≤ φ (j + 1) := by
        by_contra hall
        push Not at hall
        have hall_lt : ∀ j : ℕ, φ j < m + 1 := by
          intro j
          induction j with
          | zero => simp [φ, state]
          | succ j ih => exact hall j ih
        exact Nat.not_lt.mpr hge (hall_lt (m + 1))
      rcases hlt_find with ⟨j, hj1, hj2⟩
      have hcand : (state j).2 < m + 1 ∧ u (m + 1) ∉ (state j).1 := ⟨hj1, hnot j⟩
      have hmin : φ (j + 1) ≤ m + 1 := by
        rw [hφ_succ j]
        exact Nat.find_min' (hnext (state j).1 (state j).2) hcand
      have heq_idx : φ (j + 1) = m + 1 := le_antisymm hmin hj2
      exact hnot (j + 1) (heq_idx ▸ hmem_self (j + 1))
  have hstate_in_range : ∀ j : ℕ, ∀ x ∈ (state j).1, ∃ i ≤ j, x = u (φ i) := by
    intro j
    induction j with
    | zero =>
      intro x hx
      simp only [state, Function.iterate_zero_apply, Finset.mem_singleton] at hx
      exact ⟨0, le_rfl, hx⟩
    | succ j ih =>
      intro x hx
      rw [hstate_succ j] at hx
      rcases Finset.mem_insert.mp hx with rfl | hxj
      · exact ⟨j + 1, le_rfl, by rw [hφ_succ j]⟩
      · rcases ih x hxj with ⟨i, hij, rfl⟩
        exact ⟨i, Nat.le_succ_of_le hij, rfl⟩
  refine ⟨φ, hφ_strict, hne, fun k ↦ ?_⟩
  rcases hcover_state k with ⟨j, hj⟩
  rcases hstate_in_range j (u k) hj with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- For a single left sequentially $d$-continuous map `f`, `iterMaxDist d f f n` defines a $d$-CS
space without requiring $d(x, x) = 0$, `(W3)`, or `(JMS)`. -/
theorem isDCSSpace_iterMaxDist {d : X → X → ℝ} (hd : IsDCSSpace d)
    {f : X → X} (hf : IsLeftSeqContinuous d f) (n : ℕ) :
    IsDCSSpace (iterMaxDist d f f n) := by
  refine ⟨isNonnegDist_iterMaxDist hd.nonneg f f n, fun u hu ↦ ?_⟩
  by_cases hinf : ∃ z : X, {k : ℕ | u k = z}.Infinite
  · rcases hinf with ⟨z, hz_inf⟩
    refine ⟨z, ?_⟩
    rw [dConvergesTo_iff_eps (isNonnegDist_iterMaxDist hd.nonneg f f n)]
    intro ε hε
    rcases isLeftCauchy_iff.mp hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    rcases Set.Infinite.exists_gt hz_inf k with ⟨m, hm_mem, hkm⟩
    have hmz : u m = z := hm_mem
    rw [← hmz]
    exact hN hk hkm
  · push Not at hinf
    rcases exists_strictMono_ne_and_surj_of_finite_fibers hinf with ⟨φ, hφ_mono, hφ_ne, hφ_surj⟩
    have huφ_cauchy : IsLeftCauchy d (u ∘ φ) := by
      rw [isLeftCauchy_iff]
      intro ε hε
      rcases isLeftCauchy_iff.mp hu ε hε with ⟨N, hN⟩
      refine ⟨N, fun i j hi hij ↦ ?_⟩
      have h1 : N ≤ φ i := hi.trans (hφ_mono.id_le i)
      have h2 : φ i < φ j := hφ_mono hij
      exact (le_iterMaxDist_of_ne f f n (hφ_ne hij)).trans_lt (hN h1 h2)
    rcases hd.exists_dConvergesTo huφ_cauchy with ⟨z, hzφ⟩
    have hzu : DConvergesTo d u z := by
      rw [dConvergesTo_iff_eps hd.nonneg] at hzφ ⊢
      intro ε hε
      rcases hzφ ε hε with ⟨J, hJ⟩
      have hbad_fin : {k : ℕ | ∃ i < J, u k = u (φ i)}.Finite := by
        have heq : {k : ℕ | ∃ i < J, u k = u (φ i)} =
            ⋃ i ∈ Finset.range J, {k : ℕ | u k = u (φ i)} := by
          ext k; simp
        rw [heq]
        exact (Finset.range J).finite_toSet.biUnion (fun i _ ↦ hinf (u (φ i)))
      classical
      let B : Finset ℕ := hbad_fin.toFinset
      refine ⟨B.sup id + 1, fun k hk ↦ ?_⟩
      rcases hφ_surj k with ⟨i, hik⟩
      by_cases hiJ : i < J
      · exfalso
        have hkB : k ∈ B := hbad_fin.mem_toFinset.mpr ⟨i, hiJ, hik⟩
        have hle : k ≤ B.sup id := Finset.le_sup (f := id) hkB
        omega
      · rw [hik]
        exact hJ i (le_of_not_gt hiJ)
    refine ⟨z, ?_⟩
    rw [dConvergesTo_iff_eps (isNonnegDist_iterMaxDist hd.nonneg f f n)]
    intro ε hε
    have hit : ∀ i : ℕ, ∃ N_i : ℕ, ∀ k ≥ N_i, d (f^[i] (u k)) (f^[i] z) < ε := fun i ↦
      (dConvergesTo_iff_eps hd.nonneg).mp (hf.iterate i hzu) ε hε
    choose N_i hN_i using hit
    let N : ℕ := (Finset.Iic n).sup' Finset.nonempty_Iic N_i
    refine ⟨N, fun k hk ↦ ?_⟩
    by_cases hkz : u k = z
    · simpa [hkz] using hε
    · rw [iterMaxDist_of_ne hkz, Finset.sup'_lt_iff]
      intro i hi
      exact hN_i i k ((Finset.le_sup' N_i hi).trans hk)

/-- Whenever `d` satisfies `(W3)` and vanishes on the diagonal, `iterMaxDist d f g n` satisfies
`(W3)`. -/
theorem satisfiesW3_iterMaxDist {d : X → X → ℝ} (hd : IsNonnegDist d) (hw3 : SatisfiesW3 d)
    (hdiag : ∀ x, d x x = 0) (f g : X → X) (n : ℕ) :
    SatisfiesW3 (iterMaxDist d f g n) :=
  fun _ _ _ hx hy ↦ hw3 (hx.mono_dist hd (le_iterMaxDist hdiag f g n))
    (hy.mono_dist hd (le_iterMaxDist hdiag f g n))

/-- For a single map `f` and zero diagonal, `iterMaxDist d f f n` inherits `(JMS)`. -/
theorem satisfiesJMS_iterMaxDist {d : X → X → ℝ} (hd : IsNonnegDist d) (hjms : SatisfiesJMS d)
    (hdiag : ∀ x, d x x = 0) (f : X → X) (n : ℕ) :
    SatisfiesJMS (iterMaxDist d f f n) := by
  rcases (satisfiesJMS_iff_exists_lt hd).mp hjms with ⟨δ, hδ, η, hη, hbound⟩
  rw [satisfiesJMS_iff_exists_lt (isNonnegDist_iterMaxDist hd f f n)]
  refine ⟨δ, hδ, max η 1, lt_max_of_lt_right zero_lt_one, fun x y z hsum ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp [lt_max_of_lt_right zero_lt_one]
  · rw [iterMaxDist_of_ne hxy, Finset.sup'_lt_iff]
    intro i hi
    have hhi := Finset.mem_Iic.mp hi
    have hxz := iterate_le_iterMaxDist_same hdiag f hhi x z
    have hyz := iterate_le_iterMaxDist_same hdiag f hhi y z
    exact lt_of_lt_of_le (hbound (f^[i] x) (f^[i] y) (f^[i] z) (by linarith)) (le_max_left η 1)

/-- Unconditional (non-zeroed diagonal) iterated maximum distance
$d_\#(x, y) = \max_{0 \le i \le n} d(f^i(x), f^i(y))$, requiring no $d(x, x) = 0$ assumption. -/
noncomputable def uncondIterMaxDist (d : X → X → ℝ) (f : X → X) (n : ℕ) (x y : X) : ℝ :=
  (Finset.Iic n).sup' Finset.nonempty_Iic (fun i ↦ d (f^[i] x) (f^[i] y))

/-- Definitional unfolding of `uncondIterMaxDist`. -/
theorem uncondIterMaxDist_def (d : X → X → ℝ) (f : X → X) (n : ℕ) (x y : X) :
    uncondIterMaxDist d f n x y =
      (Finset.Iic n).sup' Finset.nonempty_Iic (fun i ↦ d (f^[i] x) (f^[i] y)) := rfl

/-- Pointwise formula for `uncondIterMaxDist`. -/
@[simp, grind =]
theorem uncondIterMaxDist_apply (d : X → X → ℝ) (f : X → X) (n : ℕ) (x y : X) :
    uncondIterMaxDist d f n x y =
      (Finset.Iic n).sup' Finset.nonempty_Iic (fun i ↦ d (f^[i] x) (f^[i] y)) := rfl

/-- Upper-bound characterization for `uncondIterMaxDist`. -/
theorem uncondIterMaxDist_le_iff {d : X → X → ℝ} {f : X → X} {n : ℕ} {x y : X} {c : ℝ} :
    uncondIterMaxDist d f n x y ≤ c ↔ ∀ i ≤ n, d (f^[i] x) (f^[i] y) ≤ c := by
  simp [uncondIterMaxDist]

/-- `uncondIterMaxDist` dominates `d (f^[i] x) (f^[i] y)` for every `i ≤ n`. -/
theorem iterate_le_uncondIterMaxDist {d : X → X → ℝ} (f : X → X) {n i : ℕ} (hi : i ≤ n)
    (x y : X) : d (f^[i] x) (f^[i] y) ≤ uncondIterMaxDist d f n x y :=
  Finset.le_sup' (fun j ↦ d (f^[j] x) (f^[j] y)) (Finset.mem_Iic.mpr hi)

/-- `uncondIterMaxDist` dominates `d` everywhere without a zero-diagonal assumption. -/
theorem le_uncondIterMaxDist {d : X → X → ℝ} (f : X → X) (n : ℕ) (x y : X) :
    d x y ≤ uncondIterMaxDist d f n x y := by
  simpa using iterate_le_uncondIterMaxDist f (Nat.zero_le n) x y

/-- `uncondIterMaxDist` is nonnegative whenever `d` is nonnegative. -/
theorem isNonnegDist_uncondIterMaxDist {d : X → X → ℝ} (hd : IsNonnegDist d) (f : X → X) (n : ℕ) :
    IsNonnegDist (uncondIterMaxDist d f n) :=
  fun x y ↦ (hd x y).trans (le_uncondIterMaxDist f n x y)

/-- `uncondIterMaxDist` defines a $d$-CS space without requiring zero diagonal. -/
theorem isDCSSpace_uncondIterMaxDist {d : X → X → ℝ} (hd : IsDCSSpace d)
    {f : X → X} (hf : IsLeftSeqContinuous d f) (n : ℕ) :
    IsDCSSpace (uncondIterMaxDist d f n) := by
  refine ⟨isNonnegDist_uncondIterMaxDist hd.nonneg f n, fun u hu ↦ ?_⟩
  rcases hd.exists_dConvergesTo (hu.mono_dist (le_uncondIterMaxDist f n)) with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [dConvergesTo_iff_eps (isNonnegDist_uncondIterMaxDist hd.nonneg f n)]
  intro ε hε
  have hit : ∀ i : ℕ, ∃ N_i : ℕ, ∀ k ≥ N_i, d (f^[i] (u k)) (f^[i] z) < ε := fun i ↦
    (dConvergesTo_iff_eps hd.nonneg).mp (hf.iterate i hz) ε hε
  choose N_i hN_i using hit
  let N : ℕ := (Finset.Iic n).sup' Finset.nonempty_Iic N_i
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [uncondIterMaxDist_apply, Finset.sup'_lt_iff]
  intro i hi
  exact hN_i i k ((Finset.le_sup' N_i hi).trans hk)

/-- `uncondIterMaxDist` satisfies `(W3)` whenever `d` satisfies `(W3)`. -/
theorem satisfiesW3_uncondIterMaxDist {d : X → X → ℝ} (hd : IsNonnegDist d) (hw3 : SatisfiesW3 d)
    (f : X → X) (n : ℕ) : SatisfiesW3 (uncondIterMaxDist d f n) :=
  fun _ _ _ hx hy ↦ hw3 (hx.mono_dist hd (le_uncondIterMaxDist f n))
    (hy.mono_dist hd (le_uncondIterMaxDist f n))

/-- `uncondIterMaxDist` satisfies `(JMS)` without requiring zero diagonal. -/
theorem satisfiesJMS_uncondIterMaxDist {d : X → X → ℝ} (hd : IsNonnegDist d) (hjms : SatisfiesJMS d)
    (f : X → X) (n : ℕ) : SatisfiesJMS (uncondIterMaxDist d f n) := by
  rcases (satisfiesJMS_iff_exists_lt hd).mp hjms with ⟨δ, hδ, η, hη, hbound⟩
  rw [satisfiesJMS_iff_exists_lt (isNonnegDist_uncondIterMaxDist hd f n)]
  refine ⟨δ, hδ, η, hη, fun x y z hsum ↦ ?_⟩
  rw [uncondIterMaxDist_apply, Finset.sup'_lt_iff]
  intro i hi
  have hhi := Finset.mem_Iic.mp hi
  have hxz := iterate_le_uncondIterMaxDist (d := d) f hhi x z
  have hyz := iterate_le_uncondIterMaxDist (d := d) f hhi y z
  exact hbound (f^[i] x) (f^[i] y) (f^[i] z) (by linarith)

/-! #### Errata counterexample for Lemma 3.9 with distinct maps `f, g` -/

/-- Counterexample distance on `Fin 3 × Option ℕ` witnessing that `iterMaxDist` need not
preserve $d$-CS when applied to two distinct maps `f ≠ g`. -/
noncomputable def l31Dist (x y : Fin 3 × Option ℕ) : ℝ :=
  if x = y then 0
  else match x, y with
  | (i, some n), (j, none) => if i = j then 1 / ((n : ℝ) + 1) else 1
  | (i, some n), (j, some m) =>
      if (i = j ∨ (i = 1 ∧ j = 2)) ∧ n < m then 1 / ((n : ℝ) + 1) else 1
  | _, _ => 1

/-- Left sequentially continuous map `f` for the distinct-maps counterexample. -/
def l31MapF : Fin 3 × Option ℕ → Fin 3 × Option ℕ
  | (0, x) => (1, x)
  | (1, x) => (1, x)
  | (2, x) => (2, x)

/-- Left sequentially continuous map `g` for the distinct-maps counterexample. -/
def l31MapG : Fin 3 × Option ℕ → Fin 3 × Option ℕ
  | (0, x) => (2, x)
  | (1, x) => (1, x)
  | (2, x) => (2, x)

/-- Nonnegativity and `(A1)` for `l31Dist`. -/
theorem isNonneg_a1_l31Dist : IsNonnegDist l31Dist ∧ SatisfiesA1 l31Dist := by
  have hpos_val : ∀ x y : Fin 3 × Option ℕ, x ≠ y → 0 < l31Dist x y := by
    rintro ⟨i, ox⟩ ⟨j, oy⟩ hne
    cases ox with
    | none => simp [l31Dist, hne]
    | some n =>
      cases oy with
      | none => simp only [l31Dist, hne, ↓reduceIte]; split_ifs <;> positivity
      | some m => simp only [l31Dist, hne, ↓reduceIte]; split_ifs <;> positivity
  refine ⟨fun x y ↦ ?_, fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ by simp [l31Dist, h]⟩⟩
  · by_cases hxy : x = y
    · simp [l31Dist, hxy]
    · exact (hpos_val x y hxy).le
  · by_contra hne; exact (hpos_val x y hne).ne' h

/-- Every value of `l31Dist` is at most `1`. -/
theorem l31Dist_le_one (x y : Fin 3 × Option ℕ) : l31Dist x y ≤ 1 := by
  rcases x with ⟨i, ox⟩; rcases y with ⟨j, oy⟩
  by_cases hxy : (i, ox) = (j, oy)
  · simp [l31Dist, hxy]
  · cases ox with
    | none => simp [l31Dist, hxy]
    | some n =>
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
        div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      cases oy with
      | none => simp only [l31Dist, hxy, ↓reduceIte]; split_ifs <;> linarith
      | some m => simp only [l31Dist, hxy, ↓reduceIte]; split_ifs <;> linarith

/-- `(X, l31Dist)` satisfies `(JMS)` since `l31Dist ≤ 1`. -/
theorem satisfiesJMS_l31Dist : SatisfiesJMS l31Dist := by
  rw [satisfiesJMS_iff_exists_lt isNonneg_a1_l31Dist.1]
  exact ⟨1, zero_lt_one, 2, by norm_num, fun x y _ _ ↦ (l31Dist_le_one x y).trans_lt (by norm_num)⟩

private theorem l31Dist_lt_one_cases {x y : Fin 3 × Option ℕ} (h : l31Dist x y < 1) :
    x = y ∨
      (∃ i n, x = (i, some n) ∧ y = (i, none)) ∨
      (∃ i j n m, (i = j ∨ (i = 1 ∧ j = 2)) ∧ n < m ∧
        x = (i, some n) ∧ y = (j, some m)) := by
  rcases x with ⟨i, ox⟩; rcases y with ⟨j, oy⟩
  by_cases hxy : (i, ox) = (j, oy)
  · exact Or.inl hxy
  · right
    cases ox with
    | none => simp [l31Dist, hxy] at h
    | some n =>
      cases oy with
      | none =>
        simp only [l31Dist, hxy, ↓reduceIte] at h
        split_ifs at h with hij
        · left; exact ⟨i, n, rfl, by simp [hij]⟩
        · linarith
      | some m =>
        simp only [l31Dist, hxy, ↓reduceIte] at h
        split_ifs at h with hc
        · right; exact ⟨i, j, n, m, hc.1, hc.2, rfl, rfl⟩
        · linarith

private theorem dConvergesTo_l31_some {u : ℕ → Fin 3 × Option ℕ} {i : Fin 3} {m : ℕ}
    (hu : DConvergesTo l31Dist u (i, some m)) :
    ∀ᶠ k in atTop, u k = (i, some m) := by
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  rcases (dConvergesTo_iff_eps isNonneg_a1_l31Dist.1).mp hu _ hpos with ⟨N, hN⟩
  refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
  have hlt1 : l31Dist (u k) (i, some m) < 1 := lt_of_lt_of_le (hN k hk)
    (div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]))
  rcases l31Dist_lt_one_cases hlt1 with heq | ⟨_, _, _, heq⟩ | ⟨i', j', n', m', hc, hnm, hu', hy'⟩
  · exact heq
  · simp at heq
  · have hj' : j' = i := by simpa using (congrArg Prod.fst hy').symm
    have hm' : m' = m := by simpa using (congrArg Prod.snd hy').symm
    subst hj'; subst hm'
    have hge : 1 / ((m' : ℝ) + 1) ≤ 1 / ((n' : ℝ) + 1) := by gcongr
    have hne : (i', some n') ≠ (j', some m') := fun h ↦ by
      have : n' = m' := by simpa using congrArg Prod.snd h
      omega
    have hval : l31Dist (u k) (j', some m') = 1 / ((n' : ℝ) + 1) := by
      rw [hu']
      dsimp only [l31Dist]
      split_ifs with h1 h2
      · exact absurd h1 hne
      · rfl
      · exact absurd ⟨‹i' = j' ∨ i' = 1 ∧ j' = 2›, hnm⟩ h2
    linarith [hN k hk]

/-- `(Fin 3 × Option ℕ, l31Dist)` satisfies `(W3)`. -/
theorem satisfiesW3_l31Dist : SatisfiesW3 l31Dist := by
  intro u x y hx hy
  have hconst_lim : ∀ {a b : Fin 3 × Option ℕ},
      (∀ᶠ k in atTop, u k = a) → DConvergesTo l31Dist u b → a = b := by
    intro a b ha hb
    rcases eventually_atTop.mp ha with ⟨N, hN⟩
    have h0 : l31Dist a b = 0 := by
      refine le_antisymm ?_ (isNonneg_a1_l31Dist.1 a b)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases (dConvergesTo_iff_eps isNonneg_a1_l31Dist.1).mp hb ε hε with ⟨M, hM⟩
      have hlt := hM (max N M) (le_max_right N M)
      rw [hN (max N M) (le_max_left N M)] at hlt
      linarith
    exact (isNonneg_a1_l31Dist.2 a b).mp h0
  rcases x with ⟨i, ox⟩; rcases y with ⟨j, oy⟩
  cases ox with
  | some m => exact hconst_lim (dConvergesTo_l31_some hx) hy
  | none =>
    cases oy with
    | some m => exact (hconst_lim (dConvergesTo_l31_some hy) hx).symm
    | none =>
      rcases (dConvergesTo_iff_eps isNonneg_a1_l31Dist.1).mp hx 1 zero_lt_one with ⟨N₁, hN₁⟩
      rcases (dConvergesTo_iff_eps isNonneg_a1_l31Dist.1).mp hy 1 zero_lt_one with ⟨N₂, hN₂⟩
      let K := max N₁ N₂
      have hcopy : ∀ {c : Fin 3}, l31Dist (u K) (c, none) < 1 → (u K).1 = c := by
        intro c hc
        rcases l31Dist_lt_one_cases hc with heq | ⟨i', _, hu', hy'⟩ | ⟨_, _, _, _, _, _, _, hy'⟩
        · simp [heq]
        · have hc' : c = i' := by simpa using congrArg Prod.fst hy'
          simp [hu', hc']
        · simp at hy'
      exact Prod.ext ((hcopy (hN₁ K (le_max_left _ _))).symm.trans
        (hcopy (hN₂ K (le_max_right _ _)))) rfl

private theorem l31_leftCauchy_converges_in_copy {u : ℕ → Fin 3 × Option ℕ} {i : Fin 3}
    (hu : IsLeftCauchy l31Dist u) (hcopy : ∃ N₀, ∀ k ≥ N₀, (u k).1 = i) :
    ∃ z : Fin 3 × Option ℕ, DConvergesTo l31Dist u z := by
  by_cases hev : ∃ N, ∀ k ≥ N, u k = u N
  · rcases hev with ⟨N, hN⟩
    refine ⟨u N, ?_⟩
    rw [dConvergesTo_iff_eps isNonneg_a1_l31Dist.1]
    exact fun ε hε ↦ ⟨N, fun k hk ↦ by simpa [hN k hk, isNonneg_a1_l31Dist.2.self] using hε⟩
  · rcases hcopy with ⟨N₀, hN₀⟩
    rcases hu 1 zero_lt_one with ⟨N₁, hN₁⟩
    let M₀ := max N₀ N₁
    have hsome : ∀ k ≥ M₀, ∃ n, u k = (i, some n) := by
      intro k hk
      rcases huk : u k with ⟨ik, ok⟩
      have hik : ik = i := by rw [← hN₀ k (le_trans (le_max_left _ _) hk), huk]
      subst hik
      cases ok with
      | none =>
        exfalso; apply hev
        refine ⟨k, fun m hm ↦ ?_⟩
        rcases eq_or_lt_of_le hm with rfl | hkm
        · rfl
        · have hlt : l31Dist (ik, none) (u m) < 1 :=
            huk ▸ hN₁ (le_trans (le_max_right _ _) hk) hkm
          rcases l31Dist_lt_one_cases hlt with heq | ⟨_, _, hx, _⟩ | ⟨_, _, _, _, _, _, hx, _⟩
          · exact huk ▸ heq.symm
          · simp at hx
          · simp at hx
      | some n => exact ⟨n, rfl⟩
    refine ⟨(i, none), ?_⟩
    rw [dConvergesTo_iff_eps isNonneg_a1_l31Dist.1]
    intro ε hε
    rcases hu (min ε 1) (lt_min hε zero_lt_one) with ⟨N₂, hN₂⟩
    let K := max M₀ N₂
    have hnot : ∃ k₁ ≥ K, ∃ k₂ > k₁, u k₁ ≠ u k₂ := by
      by_contra h; push Not at h; apply hev
      refine ⟨K, fun m hm ↦ ?_⟩
      rcases eq_or_lt_of_le hm with rfl | hkm
      · rfl
      · exact (h K le_rfl m hkm).symm
    rcases hnot with ⟨k₁, hk₁, k₂, hk₁₂, hne⟩
    rcases hsome k₁ (le_trans (le_max_left _ _) hk₁) with ⟨n₁, hn₁⟩
    rcases hsome k₂ (le_trans (le_max_left _ _) (hk₁.trans hk₁₂.le)) with ⟨n₂, hn₂⟩
    have hlt_12 := hN₂ (le_trans (le_max_right _ _) hk₁) hk₁₂
    have hmono_some : ∀ {a b na nb}, u a = (i, some na) → u b = (i, some nb) →
        l31Dist (u a) (u b) < 1 → u a ≠ u b → na < nb := by
      intro a b na nb ha hb hlt hab
      rw [ha, hb] at hlt
      rcases l31Dist_lt_one_cases hlt with heq | ⟨_, _, _, hy⟩ | ⟨_, _, n', m', _, hnm, hx, hy⟩
      · exact absurd (ha.trans (heq.trans hb.symm)) hab
      · simp at hy
      · have : na = n' := by simpa using congrArg Prod.snd hx
        have : nb = m' := by simpa using congrArg Prod.snd hy
        omega
    have hn₁₂ : n₁ < n₂ :=
      hmono_some hn₁ hn₂ (lt_of_lt_of_le hlt_12 (min_le_right _ _)) hne
    have hdist1 : 1 / ((n₁ : ℝ) + 1) < ε := by
      have hne' : (i, some n₁) ≠ (i, some n₂) := fun h ↦ by simp at h; omega
      have hval : l31Dist (i, some n₁) (i, some n₂) = 1 / ((n₁ : ℝ) + 1) := by
        dsimp only [l31Dist]; split_ifs <;> simp_all
      rw [← hval, ← hn₁, ← hn₂]
      exact lt_of_lt_of_le hlt_12 (min_le_left _ _)
    refine ⟨k₂, fun k hk ↦ ?_⟩
    rcases hsome k (le_trans (le_max_left _ _) (hk₁.trans (hk₁₂.le.trans hk))) with ⟨nk, hnk⟩
    have hn₂k : n₂ ≤ nk := by
      rcases eq_or_lt_of_le hk with rfl | hk₂k
      · exact (by simpa using congrArg Prod.snd (hn₂.symm.trans hnk) : n₂ = nk).le
      · by_cases heq : u k₂ = u k
        · exact (by simpa using congrArg Prod.snd (hn₂.symm.trans (heq.trans hnk)) : n₂ = nk).le
        · exact (hmono_some hn₂ hnk (lt_of_lt_of_le (hN₂ (le_trans (le_max_right _ _)
            (hk₁.trans hk₁₂.le)) hk₂k) (min_le_right _ _)) heq).le
    have hdistk : 1 / ((nk : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
      gcongr; exact_mod_cast hn₁₂.le.trans hn₂k
    have hvalk : l31Dist (u k) (i, none) = 1 / ((nk : ℝ) + 1) := by simp [l31Dist, hnk]
    linarith

/-- `(Fin 3 × Option ℕ, l31Dist)` is a $d$-CS space. -/
theorem isDCSSpace_l31Dist : IsDCSSpace l31Dist := by
  refine ⟨isNonneg_a1_l31Dist.1, fun u hu ↦ ?_⟩
  rcases hu 1 zero_lt_one with ⟨N, hN⟩
  have hstay : ∀ {c : Fin 3}, c ≠ 1 → ∀ m ≥ N, (u m).1 = c → ∀ k ≥ m, (u k).1 = c := by
    intro c hc m hm hcopy k hk
    rcases eq_or_lt_of_le hk with rfl | hmk
    · exact hcopy
    · rcases l31Dist_lt_one_cases (hN hm hmk) with heq | ⟨i, _, hx, hy⟩ |
        ⟨i, j, _, _, hc', _, hx, hy⟩
      · rw [← heq]; exact hcopy
      · have hi : i = c := by simpa [hx] using hcopy
        simp [hy, hi]
      · have hi : i = c := by simpa [hx] using hcopy
        have hij : i = j := by rcases hc' with h | ⟨h, _⟩ <;> [exact h; exact absurd (hi ▸ h) hc]
        have hj : j = c := hij ▸ hi
        simp [hy, hj]
  by_cases h0 : ∃ m ≥ N, (u m).1 = 0
  · rcases h0 with ⟨m₀, hm₀, hcopy⟩
    exact l31_leftCauchy_converges_in_copy hu ⟨m₀, hstay (by decide) m₀ hm₀ hcopy⟩
  · by_cases h2 : ∃ m ≥ N, (u m).1 = 2
    · rcases h2 with ⟨m₂, hm₂, hcopy⟩
      exact l31_leftCauchy_converges_in_copy hu ⟨m₂, hstay (by decide) m₂ hm₂ hcopy⟩
    · push Not at h0 h2
      refine l31_leftCauchy_converges_in_copy (i := 1) hu ⟨N, fun k hk ↦ ?_⟩
      have hk0 := h0 k hk; have hk2 := h2 k hk
      rcases hfin : (u k).1 with ⟨v, hv⟩
      omega

/-- Both `l31MapF` and `l31MapG` are left sequentially $d$-continuous with respect to `l31Dist`. -/
theorem isLeftSeqContinuous_l31MapF_and_G :
    IsLeftSeqContinuous l31Dist l31MapF ∧ IsLeftSeqContinuous l31Dist l31MapG := by
  have hcont : ∀ (M : Fin 3 × Option ℕ → Fin 3 × Option ℕ),
      (∀ n, M (0, n) = ((M (0, none)).1, n)) →
      (∀ i n, i ≠ 0 → M (i, n) = (i, n)) →
      IsLeftSeqContinuous l31Dist M := by
    intro M hM0 hMne u x hx
    rcases x with ⟨i, ox⟩
    cases ox with
    | some m =>
      rcases eventually_atTop.mp (dConvergesTo_l31_some hx) with ⟨N, hN⟩
      rw [dConvergesTo_iff_eps isNonneg_a1_l31Dist.1]
      exact fun ε hε ↦ ⟨N, fun k hk ↦ by simpa [hN k hk, isNonneg_a1_l31Dist.2.self] using hε⟩
    | none =>
      rw [dConvergesTo_iff_eps isNonneg_a1_l31Dist.1]
      intro ε hε
      have hx_eps := (dConvergesTo_iff_eps isNonneg_a1_l31Dist.1).mp hx (min ε 1)
        (lt_min hε zero_lt_one)
      rcases hx_eps with ⟨N, hN⟩
      refine ⟨N, fun k hk ↦ ?_⟩
      have hlt1 : l31Dist (u k) (i, none) < 1 := lt_of_lt_of_le (hN k hk) (min_le_right _ _)
      have hlte : l31Dist (u k) (i, none) < ε := lt_of_lt_of_le (hN k hk) (min_le_left _ _)
      rcases l31Dist_lt_one_cases hlt1 with heq | ⟨i', n', hu, hy⟩ | ⟨_, _, _, _, _, _, _, hy⟩
      · simpa [heq, isNonneg_a1_l31Dist.2.self] using hε
      · have hi : i' = i := by simpa using (congrArg Prod.fst hy).symm
        subst hi
        rw [hu]
        fin_cases i'
        · have hdist : l31Dist (M (0, some n')) (M (0, none)) = 1 / ((n' : ℝ) + 1) := by
            rw [hM0 (some n'), hM0 none]; simp [l31Dist]
          have horig : l31Dist (0, some n') (0, none) = 1 / ((n' : ℝ) + 1) := by simp [l31Dist]
          have horig_lt : l31Dist (0, some n') (0, none) < ε := by simpa [hu] using hlte
          change l31Dist (M (0, some n')) (M (0, none)) < ε
          linarith
        · simpa [hMne 1 (some n') (by decide), hMne 1 none (by decide), hu] using hlte
        · simpa [hMne 2 (some n') (by decide), hMne 2 none (by decide), hu] using hlte
      · simp at hy
  exact ⟨hcont l31MapF (fun _ ↦ rfl) (fun i _ hi ↦ by fin_cases i <;> simp_all [l31MapF]),
    hcont l31MapG (fun _ ↦ rfl) (fun i _ hi ↦ by fin_cases i <;> simp_all [l31MapG])⟩

/-- Errata counterexample for the iterated maximum distance with distinct maps
`l31MapF ≠ l31MapG`: `u k = (0, some k)` is left Cauchy in
`iterMaxDist l31Dist l31MapF l31MapG 1`, yet converges to no point in either `iterMaxDist` or
its `dcTopology`. -/
theorem errata_lemma3_1_distinct_maps_counterexample :
    IsDCSSpace l31Dist ∧ SatisfiesW3 l31Dist ∧ SatisfiesJMS l31Dist ∧
      IsLeftSeqContinuous l31Dist l31MapF ∧ IsLeftSeqContinuous l31Dist l31MapG ∧
      IsLeftCauchy (iterMaxDist l31Dist l31MapF l31MapG 1) (fun k : ℕ ↦ (0, some k)) ∧
      (∀ z : Fin 3 × Option ℕ,
        ¬ DConvergesTo (iterMaxDist l31Dist l31MapF l31MapG 1) (fun k : ℕ ↦ (0, some k)) z) ∧
      (∀ z : Fin 3 × Option ℕ,
        ¬ Tendsto (fun k : ℕ ↦ (0, some k)) atTop
          (@nhds _ (dcTopology (iterMaxDist l31Dist l31MapF l31MapG 1)) z)) ∧
      ¬ IsDCSSpace (iterMaxDist l31Dist l31MapF l31MapG 1) := by
  let dstar := iterMaxDist l31Dist l31MapF l31MapG 1
  let u : ℕ → Fin 3 × Option ℕ := fun k ↦ (0, some k)
  have hu_lc : IsLeftCauchy dstar u := by
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n m hn hnm ↦ ?_⟩
    have hne : u n ≠ u m := by simp [u]; omega
    rw [show dstar (u n) (u m) = (Finset.Iic 1).sup' Finset.nonempty_Iic
      (fun i ↦ l31Dist (l31MapF^[i] (u n)) (l31MapG^[i] (u m))) from iterMaxDist_of_ne hne]
    rw [Finset.sup'_lt_iff]
    intro i hi
    have hval : 1 / ((n : ℝ) + 1) < ε := by
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      rw [div_lt_iff₀ hnpos]; nlinarith
    have hi1 := Finset.mem_Iic.mp hi
    interval_cases i
    · have h0 : l31Dist (0, some n) (0, some m) = 1 / ((n : ℝ) + 1) := by
        have hnm' : (0, some n) ≠ (0, some m) := fun h ↦ by simp at h; omega
        dsimp only [l31Dist]; split_ifs <;> simp_all
      simpa [u, h0] using hval
    · have h1 : l31Dist (1, some n) (2, some m) = 1 / ((n : ℝ) + 1) := by
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        simp [l31Dist, h12, hnm]
      simpa [u, l31MapF, l31MapG, h1] using hval
  have hno_dconv : ∀ z, ¬ DConvergesTo dstar u z := by
    intro z hz
    have hle_d : ∀ a b, l31Dist a b ≤ dstar a b :=
      le_iterMaxDist isNonneg_a1_l31Dist.2.self l31MapF l31MapG 1
    have hz_d : DConvergesTo l31Dist u z := hz.mono_dist isNonneg_a1_l31Dist.1 hle_d
    have hnone : DConvergesTo l31Dist u (0, none) := by
      rw [dConvergesTo_iff_eps isNonneg_a1_l31Dist.1]
      intro ε hε
      rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
      refine ⟨N, fun k hk ↦ ?_⟩
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have hval : l31Dist (0, some k) (0, none) = 1 / ((k : ℝ) + 1) := by simp [l31Dist]
      rw [show u k = (0, some k) from rfl, hval, div_lt_iff₀ hkpos]; nlinarith
    have hzeq : z = (0, none) := satisfiesW3_l31Dist hz_d hnone
    subst hzeq
    have hd_nonneg := isNonnegDist_iterMaxDist isNonneg_a1_l31Dist.1 l31MapF l31MapG 1
    rcases (dConvergesTo_iff_eps hd_nonneg).mp hz 1 zero_lt_one with ⟨N, hN⟩
    have hlt := hN N le_rfl
    have hge : (1 : ℝ) ≤ dstar (u N) (0, none) := by
      have hne : u N ≠ (0, none) := by simp [u]
      have hle := iterate_le_iterMaxDist_of_ne (d := l31Dist) (f := l31MapF) (g := l31MapG)
        (n := 1) (i := 1) le_rfl hne
      have hval : l31Dist (1, some N) (2, none) = 1 := by
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        simp [l31Dist, h12]
      simpa [dstar, u, l31MapF, l31MapG, hval] using hle
    linarith
  have hno_top : ∀ z, ¬ Tendsto u atTop (@nhds _ (dcTopology dstar) z) := by
    intro z htz
    let k0 : ℕ := match z with | (0, some m) => m + 1 | _ => 0
    let A : Set (Fin 3 × Option ℕ) := {w | ∃ k ≥ k0, w = u k}
    have hz_not_mem : z ∉ A := by
      rintro ⟨k, hk, hzk⟩
      rcases z with ⟨i, ox⟩
      fin_cases i
      · cases ox with
        | none => simp [u] at hzk
        | some m =>
          have hkm : m = k := by simpa [u] using hzk
          have hk0 : m + 1 ≤ k := hk
          omega
      · simp [u] at hzk
      · simp [u] at hzk
    have hA_closed : @IsClosed _ (dcTopology dstar) A := by
      rw [isClosed_dcTopology_iff]
      intro x hx
      by_cases hxA : x ∈ A
      · exact hxA
      · exfalso
        have hpos_x : ∃ c : ℝ, 0 < c ∧ ∀ a ∈ A, c ≤ dstar a x := by
          rcases x with ⟨j, ox⟩
          fin_cases j
          · cases ox with
            | none =>
              refine ⟨1, zero_lt_one, fun a ⟨k, hk, ha⟩ ↦ ?_⟩
              subst ha
              have hax : u k ≠ (0, none) := fun h ↦ hxA ⟨k, hk, h.symm⟩
              have hle := iterate_le_iterMaxDist_of_ne (d := l31Dist) (f := l31MapF)
                (g := l31MapG) (n := 1) (i := 1) le_rfl hax
              have hval : l31Dist (1, some k) (2, none) = 1 := by
                have h12 : (1 : Fin 3) ≠ 2 := by decide
                simp [l31Dist, h12]
              simpa [dstar, u, l31MapF, l31MapG, hval] using hle
            | some m =>
              refine ⟨1 / ((m : ℝ) + 1), by positivity, fun a ⟨k, hk, ha⟩ ↦ ?_⟩
              subst ha
              have hax : u k ≠ (0, some m) := fun h ↦ hxA ⟨k, hk, h.symm⟩
              have hle := le_iterMaxDist_of_ne (d := l31Dist) l31MapF l31MapG 1 hax
              have hkm_ne : k ≠ m := fun h ↦ hax (by simp [u, h])
              have hne' : (0, some k) ≠ (0, some m) := fun h ↦ hkm_ne (by simpa using h)
              by_cases hkm : k < m
              · have hval : l31Dist (0, some k) (0, some m) = 1 / ((k : ℝ) + 1) := by
                  dsimp only [l31Dist]; split_ifs <;> simp_all
                have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
                exact hdiv.trans (by simpa [dstar, u, hval] using hle)
              · have hval : l31Dist (0, some k) (0, some m) = 1 := by
                  dsimp only [l31Dist]; split_ifs <;> simp_all
                have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 :=
                  div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
                exact hdiv.trans (by simpa [dstar, u, hval] using hle)
          · refine ⟨1, zero_lt_one, fun a ⟨k, hk, ha⟩ ↦ ?_⟩
            subst ha
            have hax : u k ≠ (1, ox) := fun h ↦ hxA ⟨k, hk, h.symm⟩
            have hle := le_iterMaxDist_of_ne (d := l31Dist) l31MapF l31MapG 1 hax
            have h01 : (0 : Fin 3) ≠ 1 := by decide
            have hval : l31Dist (0, some k) (1, ox) = 1 := by cases ox <;> simp [l31Dist, h01]
            simpa [dstar, u, hval] using hle
          · refine ⟨1, zero_lt_one, fun a ⟨k, hk, ha⟩ ↦ ?_⟩
            subst ha
            have hax : u k ≠ (2, ox) := fun h ↦ hxA ⟨k, hk, h.symm⟩
            have hle := le_iterMaxDist_of_ne (d := l31Dist) l31MapF l31MapG 1 hax
            have h02 : (0 : Fin 3) ≠ 2 := by decide
            have hval : l31Dist (0, some k) (2, ox) = 1 := by cases ox <;> simp [l31Dist, h02]
            simpa [dstar, u, hval] using hle
        rcases hpos_x with ⟨c, hc, hgec⟩
        have hle_c : ENNReal.ofReal c ≤ setDist dstar A x := by
          simp only [setDist_apply, le_iInf_iff]
          intro a ha
          exact ENNReal.ofReal_le_ofReal (hgec a ha)
        rw [hx] at hle_c
        have : ENNReal.ofReal c = 0 := le_antisymm hle_c bot_le
        have : c ≤ 0 := ENNReal.ofReal_eq_zero.mp this
        linarith
    have hnhds : Aᶜ ∈ @nhds _ (dcTopology dstar) z :=
      @IsOpen.mem_nhds _ (dcTopology dstar) _ _ hA_closed.isOpen_compl hz_not_mem
    rcases eventually_atTop.mp (htz.eventually hnhds) with ⟨N, hN⟩
    exact (hN (max N k0) (le_max_left N k0)) ⟨max N k0, le_max_right N k0, rfl⟩
  exact ⟨isDCSSpace_l31Dist, satisfiesW3_l31Dist, satisfiesJMS_l31Dist,
    isLeftSeqContinuous_l31MapF_and_G.1, isLeftSeqContinuous_l31MapF_and_G.2,
    hu_lc, hno_dconv, hno_top, fun hdcs ↦ let ⟨z, hz⟩ := hdcs.2 u hu_lc; hno_dconv z hz⟩

end IterMaxDist

/-! ### Abstract and Section 1: Space-class bridges into $d$-CS spaces -/

section SpaceClassBridges

variable {X : Type*}

/-- Quasi-$b$-metric distance with constant $s \ge 1$. -/
def IsQuasiBMetric (s : ℝ) (d : X → X → ℝ) : Prop :=
  1 ≤ s ∧ IsNonnegDist d ∧ SatisfiesA1 d ∧ ∀ x y z, d x y ≤ s * (d x z + d z y)

/-- Definitional unfolding of `IsQuasiBMetric`. -/
theorem isQuasiBMetric_def (s : ℝ) (d : X → X → ℝ) :
    IsQuasiBMetric s d =
      (1 ≤ s ∧ IsNonnegDist d ∧ SatisfiesA1 d ∧ ∀ x y z, d x y ≤ s * (d x z + d z y)) := rfl

/-- Characterization of `IsQuasiBMetric`. -/
@[simp, grind =]
theorem isQuasiBMetric_iff {s : ℝ} {d : X → X → ℝ} :
    IsQuasiBMetric s d ↔
      1 ≤ s ∧ IsNonnegDist d ∧ SatisfiesA1 d ∧ ∀ x y z, d x y ≤ s * (d x z + d z y) := Iff.rfl

/-- At $s = 1$, quasi-$b$-metric spaces coincide with quasi-metric spaces. -/
theorem isQuasiBMetric_one_iff {d : X → X → ℝ} :
    IsQuasiBMetric 1 d ↔ IsQuasiMetric d := by
  simp [isQuasiBMetric_iff, isQuasiMetric_iff, satisfiesA3_iff]

/-- Left completeness of a quasi-$b$-metric space. -/
def IsCompleteQuasiBMetric (s : ℝ) (d : X → X → ℝ) : Prop :=
  IsQuasiBMetric s d ∧ ∀ u : ℕ → X, IsLeftCauchy d u → ∃ x : X, DConvergesTo d u x

/-- Definitional unfolding of `IsCompleteQuasiBMetric`. -/
theorem isCompleteQuasiBMetric_def (s : ℝ) (d : X → X → ℝ) :
    IsCompleteQuasiBMetric s d =
      (IsQuasiBMetric s d ∧ ∀ u : ℕ → X, IsLeftCauchy d u → ∃ x : X, DConvergesTo d u x) := rfl

/-- Characterization of `IsCompleteQuasiBMetric`. -/
@[simp, grind =]
theorem isCompleteQuasiBMetric_iff {s : ℝ} {d : X → X → ℝ} :
    IsCompleteQuasiBMetric s d ↔
      IsQuasiBMetric s d ∧ ∀ u : ℕ → X, IsLeftCauchy d u → ∃ x : X, DConvergesTo d u x := Iff.rfl

/-- Completeness of a symmetric space `(X, d)`. -/
def IsCompleteSymmetric (d : X → X → ℝ) : Prop :=
  IsSymmetricDist d ∧ ∀ u : ℕ → X, BMetric.IsCauchySeq d u → ∃ x : X, DConvergesTo d u x

/-- Definitional unfolding of `IsCompleteSymmetric`. -/
theorem isCompleteSymmetric_def (d : X → X → ℝ) :
    IsCompleteSymmetric d =
      (IsSymmetricDist d ∧ ∀ u : ℕ → X, BMetric.IsCauchySeq d u → ∃ x : X, DConvergesTo d u x) :=
  rfl

/-- Characterization of `IsCompleteSymmetric`. -/
@[simp, grind =]
theorem isCompleteSymmetric_iff {d : X → X → ℝ} :
    IsCompleteSymmetric d ↔
      IsSymmetricDist d ∧ ∀ u : ℕ → X, BMetric.IsCauchySeq d u → ∃ x : X, DConvergesTo d u x :=
  Iff.rfl

/-- Under symmetry and zero diagonal, left Cauchy sequences coincide with `BMetric.IsCauchySeq`. -/
theorem isLeftCauchy_iff_bMetric_isCauchySeq {d : X → X → ℝ} (hsym : SatisfiesA2 d)
    (hdiag : ∀ x, d x x = 0) {u : ℕ → X} :
    IsLeftCauchy d u ↔ BMetric.IsCauchySeq d u := by
  constructor
  · intro hu ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hN hm hlt
    · simpa [hdiag] using hε
    · rw [hsym (u m) (u n)]
      exact hN hn hgt
  · intro hu ε hε
    rcases hu ε hε with ⟨N, hN⟩
    exact ⟨N, fun n m hn hnm ↦ hN n hn m (hn.trans hnm.le)⟩

/-- Every complete quasi-metric space is a $d$-CS space. -/
theorem IsCompleteQuasiMetric.isDCSSpace {d : X → X → ℝ} (hd : IsCompleteQuasiMetric d) :
    IsDCSSpace d :=
  ⟨hd.1.nonneg, hd.2⟩

/-- Every complete quasi-$b$-metric space is a $d$-CS space. -/
theorem IsCompleteQuasiBMetric.isDCSSpace {s : ℝ} {d : X → X → ℝ}
    (hd : IsCompleteQuasiBMetric s d) : IsDCSSpace d :=
  ⟨hd.1.2.1, hd.2⟩

/-- Every complete symmetric space is a $d$-CS space. -/
theorem IsCompleteSymmetric.isDCSSpace {d : X → X → ℝ} (hd : IsCompleteSymmetric d) :
    IsDCSSpace d :=
  ⟨hd.1.1, fun u hu ↦ hd.2 u ((isLeftCauchy_iff_bMetric_isCauchySeq hd.1.2.2 hd.1.2.1.self).mp hu)⟩

/-- Every $b$-metric space satisfies `(W3)`. -/
theorem satisfiesW3_of_bMetric {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) :
    SatisfiesW3 d :=
  fun _ _ _ hx hy ↦ hd.convergesTo_unique hx hy

/-- Every $b$-metric space satisfies `(JMS)`. -/
theorem satisfiesJMS_of_bMetric {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) :
    SatisfiesJMS d := by
  rw [satisfiesJMS_iff_exists_lt hd.nonneg]
  refine ⟨1, zero_lt_one, s, hd.pos, fun x y z hsum ↦ ?_⟩
  have htri : d x y ≤ s * (d x z + d z y) := hd.triangle x y z
  rw [hd.symm z y] at htri
  have hmul : s * (d x z + d y z) < s * 1 := mul_lt_mul_of_pos_left hsum hd.pos
  linarith

/-- Every complete $b$-metric space is a $d$-CS space. -/
theorem isDCSSpace_of_bMetric {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    (hcomp : BMetric.IsComplete d) : IsDCSSpace d :=
  ⟨hd.nonneg, fun u hu ↦ hcomp u ((isLeftCauchy_iff_bMetric_isCauchySeq hd.symm hd.self).mp hu)⟩

/-- Every complete Mathlib `MetricSpace` is a $d$-CS space satisfying `(W3)` and `(JMS)`. -/
theorem isDCSSpace_of_metricSpace [MetricSpace X] [CompleteSpace X] :
    IsDCSSpace (dist : X → X → ℝ) ∧
      SatisfiesW3 (dist : X → X → ℝ) ∧
      SatisfiesJMS (dist : X → X → ℝ) :=
  ⟨isDCSSpace_of_bMetric BMetric.isBMetric_dist (BMetric.isComplete_dist_iff.mpr inferInstance),
   satisfiesW3_of_bMetric BMetric.isBMetric_dist,
   satisfiesJMS_of_bMetric BMetric.isBMetric_dist⟩

end SpaceClassBridges

end Papers.arxiv_2309_10429
