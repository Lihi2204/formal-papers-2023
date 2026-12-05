module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière,
   "On linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   Copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Kupisch
public import Papers.arxiv_2305_02250.DyckLinear

/-!
# Staircase Specialization and Benchmark Enumerations in $\nu$-Dyck Lattices

This module formalizes the classical staircase specialization $(NE)^n$ from Section 2 together with
the Section 1 and Section 2 $\nu$-Dyck linear-interval benchmark enumerations of Ceballos and
Chenevière, *"On linear intervals in the alt $\nu$-Tamari lattices"* (`arXiv:2305.02250v1`):

- **Staircase path $(NE)^n$ and classical Dyck lattice specialization**: defines `staircasePath n`
  representing $(NE)^n = (0, 1, \dots, 1)$, proves its step-word identity
  `toLatticePath_steps_bottom_staircasePath`, computes its prefix sums and East-step count,
  constructs the bounded-lattice order isomorphism
  `nuDyckStaircaseOrderIso : NuDyck (staircasePath n) ≃o DyckAreaVec n`, deduces the Catalan
  cardinality formula `card_nuDyck_staircasePath`, and composes with `DyckWord.equivDyckAreaVec` to
  obtain `nuDyckStaircaseEquivDyckWord`.
- **Boundary counts and length upper bound in $\mathrm{Dyck}_\nu$**: establishes length-$0$ and
  length-$1$ interval counts (`nuDyck_card_linearIntervals_zero_eq_card`,
  `nuDyck_card_linearIntervals_one_eq_marked`) and proves vanishing above $\max(m, n)$
  (`nuDyck_card_linearIntervals_eq_zero_of_gt`).
- **Section 1 & Section 2 benchmark enumerations and non-vacuity witnesses**: proves exact lattice
  cardinalities and complete linear-interval distributions for $\nu = ENEEN = (1, 2, 0)$
  (`(7, 8, 4, 1, 0)` with positive left/right witnesses and negative non-linearity witnesses),
  $\nu = ENEENN = (1, 2, 0, 0)$ (`16` elements and distribution `(16, 24, 16, 3, 0)` together with
  its three explicit pairwise-distinct length-$3$ chains), and the classical staircase $(NE)^3$
  (`(5, 5, 2, 0)` with positive length-$2$ chains and a four-element diamond non-linearity
  witness).

## Main declarations

- `Papers.arxiv_2305_02250.staircasePath`,
  `Papers.arxiv_2305_02250.toLatticePath_steps_bottom_staircasePath`,
  `Papers.arxiv_2305_02250.prefixSum_staircasePath`,
  `Papers.arxiv_2305_02250.eastCount_staircasePath`.
- `Papers.arxiv_2305_02250.nuDyckStaircaseOrderIso`,
  `Papers.arxiv_2305_02250.card_nuDyck_staircasePath`,
  `Papers.arxiv_2305_02250.nuDyckStaircaseEquivDyckWord`.
- `Papers.arxiv_2305_02250.nuDyck_card_linearIntervals_zero_eq_card`,
  `Papers.arxiv_2305_02250.nuDyck_card_linearIntervals_one_eq_marked`,
  `Papers.arxiv_2305_02250.nuDyck_card_linearIntervals_eq_zero_of_gt`.
- `Papers.arxiv_2305_02250.card_nuDyck_eneen`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_linearIntervals_distribution`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_leftInterval_three_witness`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_rightInterval_two_witness`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_rightShift_nonlinear_witness`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_bot_top_not_linear`.
- `Papers.arxiv_2305_02250.card_nuDyck_eneenn`,
  `Papers.arxiv_2305_02250.nuDyck_eneenn_linearIntervals_distribution`,
  `Papers.arxiv_2305_02250.nuDyck_eneenn_three_chains_witness`.
- `Papers.arxiv_2305_02250.staircasePath_small_benchmarks`,
  `Papers.arxiv_2305_02250.nuDyck_staircase_three_linearIntervals_distribution`,
  `Papers.arxiv_2305_02250.nuDyck_staircase_three_chains_witness`,
  `Papers.arxiv_2305_02250.nuDyck_staircase_three_diamond_not_linear`.

## Source correspondence

Anchored to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`):
- Section 1:
  `Papers.arxiv_2305_02250.card_nuDyck_eneenn`,
  `Papers.arxiv_2305_02250.nuDyck_eneenn_linearIntervals_card_zero`,
  `Papers.arxiv_2305_02250.nuDyck_eneenn_linearIntervals_card_one`,
  `Papers.arxiv_2305_02250.nuDyck_eneenn_linearIntervals_card_two`,
  `Papers.arxiv_2305_02250.nuDyck_eneenn_linearIntervals_card_three`,
  `Papers.arxiv_2305_02250.nuDyck_eneenn_linearIntervals_card_four`,
  `Papers.arxiv_2305_02250.nuDyck_eneenn_linearIntervals_distribution`,
  `Papers.arxiv_2305_02250.nuDyck_eneenn_three_chains_witness`.
- Section 2:
  `Papers.arxiv_2305_02250.card_nuDyck_eneen`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_linearIntervals_card_zero`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_linearIntervals_card_one`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_linearIntervals_card_two`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_linearIntervals_card_three`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_linearIntervals_card_four`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_linearIntervals_distribution`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_leftInterval_three_witness`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_rightInterval_two_witness`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_rightShift_nonlinear_witness`,
  `Papers.arxiv_2305_02250.nuDyck_eneen_bot_top_not_linear`.
- Section 2, staircase specialization remark ($(NE)^n$):
  `Papers.arxiv_2305_02250.staircasePath`,
  `Papers.arxiv_2305_02250.toLatticePath_steps_bottom_staircasePath`,
  `Papers.arxiv_2305_02250.eastCount_staircasePath`,
  `Papers.arxiv_2305_02250.prefixSum_staircasePath`,
  `Papers.arxiv_2305_02250.nuDyckStaircaseOrderIso`,
  `Papers.arxiv_2305_02250.card_nuDyck_staircasePath`,
  `Papers.arxiv_2305_02250.nuDyckStaircaseEquivDyckWord`,
  `Papers.arxiv_2305_02250.staircasePath_small_benchmarks`,
  `Papers.arxiv_2305_02250.nuDyck_staircase_three_linearIntervals_distribution`,
  `Papers.arxiv_2305_02250.nuDyck_staircase_three_chains_witness`,
  `Papers.arxiv_2305_02250.nuDyck_staircase_three_diamond_not_linear`.
- Section 2.1, boundary linear-interval counts and maximum length bound:
  `Papers.arxiv_2305_02250.nuDyck_card_linearIntervals_zero_eq_card`,
  `Papers.arxiv_2305_02250.nuDyck_card_linearIntervals_one_eq_marked`,
  `Papers.arxiv_2305_02250.nuDyck_card_linearIntervals_eq_zero_of_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Order Finset

/-! ### Staircase Path $(NE)^n$ and Specialization to the Classical Dyck Lattice -/

section StaircaseSpecialization

/-- The staircase path $(NE)^n$ represented by its row-step sequence `(0, 1, …, 1)` of length
`n + 1`, with `0` initial East steps on row `0` and `1` East step on each row `1, …, n`. -/
def staircasePath (n : ℕ) : Fin (n + 1) → ℕ := fun i ↦ if i.1 = 0 then 0 else 1

/-- Definitional expansion of `staircasePath`. -/
theorem staircasePath_def (n : ℕ) :
    staircasePath n = fun i ↦ if i.1 = 0 then 0 else 1 := rfl

@[simp, grind =] theorem staircasePath_apply (n : ℕ) (i : Fin (n + 1)) :
    staircasePath n i = if i.1 = 0 then 0 else 1 := rfl

private lemma ofFn_staircasePath (n : ℕ) :
    List.ofFn (staircasePath n) = 0 :: List.replicate n 1 := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn, staircasePath_apply]
  cases i with
  | zero => simp
  | succ k => simp

private lemma stepsOfRowList_one_replicate (k : ℕ) :
    stepsOfRowList (1 :: List.replicate k 1) =
      false :: (List.replicate k [true, false]).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, stepsOfRowList_cons_cons, List.replicate_one, List.singleton_append,
      ih, List.replicate_succ, List.flatten_cons]
    rfl

/-- The minimal $\nu$-path on `staircasePath n` has exact alternating step word $(NE)^n$
(`(List.replicate n [true, false]).flatten`). -/
theorem toLatticePath_steps_bottom_staircasePath (n : ℕ) :
    (NuPath.bottom (staircasePath n)).toLatticePath.steps =
      (List.replicate n [true, false]).flatten := by
  rw [NuPath.toLatticePath_steps, NuPath.rowSteps_bottom, ofFn_staircasePath]
  cases n with
  | zero => simp
  | succ k =>
    rw [List.replicate_succ, stepsOfRowList_cons_cons, List.replicate_zero, List.nil_append,
      stepsOfRowList_one_replicate, List.replicate_succ, List.flatten_cons]
    rfl

/-- Prefix sums of `staircasePath n` equal `min (k - 1) n` for every `k : ℕ`. -/
@[simp, grind =] theorem prefixSum_staircasePath (n k : ℕ) :
    TauCeti.prefixSum k (staircasePath n) = min (k - 1) n := by
  induction k with
  | zero => rw [TauCeti.prefixSum_zero]; simp
  | succ k ih =>
    by_cases hk : k < n + 1
    · rw [TauCeti.prefixSum_succ hk, ih, staircasePath_apply]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte]; omega
    · rw [TauCeti.prefixSum_of_le (by omega), ← TauCeti.prefixSum_of_le (k := k) (by omega), ih]
      omega

/-- For `k ≤ n + 1`, the `k`-th prefix sum of `staircasePath n` equals `k - 1`. -/
theorem prefixSum_staircasePath_of_le {n k : ℕ} (hk : k ≤ n + 1) :
    TauCeti.prefixSum k (staircasePath n) = k - 1 := by
  rw [prefixSum_staircasePath]; omega

/-- The total number of East steps of `staircasePath n` is `n`. -/
@[simp, grind =] theorem eastCount_staircasePath (n : ℕ) :
    NuPath.eastCount (staircasePath n) = n := by
  rw [NuPath.eastCount_def, ← TauCeti.prefixSum_of_le (k := n + 1) le_rfl, prefixSum_staircasePath]
  omega

/-- Every $\nu$-path above `staircasePath n` has `0` initial East steps on row `0`. -/
@[simp, grind =] theorem rowSteps_zero_of_staircasePath {n : ℕ}
    (μ : NuPath (staircasePath n)) : μ.rowSteps 0 = 0 := by
  have h := μ.prefixSum_le 0
  rw [Fin.val_zero, zero_add, TauCeti.prefixSum_succ (Nat.zero_lt_succ n),
    TauCeti.prefixSum_zero, zero_add, prefixSum_staircasePath] at h
  exact Nat.eq_zero_of_le_zero h

/-- For `μ : NuPath (staircasePath n)` and `i : Fin n`, cumulative East steps up through row `i`
are bounded above by `i.1`. -/
theorem prefixSum_le_index_of_staircasePath {n : ℕ} (μ : NuPath (staircasePath n)) (i : Fin n) :
    TauCeti.prefixSum (i.1 + 1) μ.rowSteps ≤ i.1 := by
  have h := μ.prefixSum_le i.castSucc
  rw [Fin.val_castSucc, prefixSum_staircasePath] at h; omega

/-- Horizontal deficits `i.1 - prefixSum (i.1 + 1) μ.rowSteps` of a `(staircasePath n)`-path form
a `DyckAreaVec n`. -/
theorem isDyckAreaVec_of_staircasePath {n : ℕ} (μ : NuPath (staircasePath n)) :
    IsDyckAreaVec (fun i : Fin n ↦ i.1 - TauCeti.prefixSum (i.1 + 1) μ.rowSteps) := by
  rw [isDyckAreaVec_iff]
  refine ⟨fun i ↦ Nat.sub_le _ _, fun i hi ↦ ?_⟩
  have hmono : TauCeti.prefixSum (i.1 + 1) μ.rowSteps ≤
      TauCeti.prefixSum (i.1 + 1 + 1) μ.rowSteps :=
    TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ _)
  have hle := prefixSum_le_index_of_staircasePath μ i
  dsimp only; omega

/-- Bounded-lattice order isomorphism between the $\nu$-Dyck lattice on `staircasePath n`
($(NE)^n$) and the classical Dyck lattice modeled by `DyckAreaVec n`. -/
def nuDyckStaircaseOrderIso (n : ℕ) : NuDyck (staircasePath n) ≃o DyckAreaVec n where
  toFun μ := DyckAreaVec.mk
    (fun i ↦ i.1 - TauCeti.prefixSum (i.1 + 1) μ.path.rowSteps)
    (isDyckAreaVec_of_staircasePath μ.path)
  invFun a := ⟨NuPath.ofPrefixSum (staircasePath n)
    (fun k ↦ if k = 0 then 0 else if h : k - 1 < n then (k - 1) - a.1 ⟨k - 1, h⟩ else n)
    rfl
    (fun k hk ↦ by
      by_cases hk0 : k = 0
      · subst hk0; exact Nat.zero_le _
      · by_cases hlt : k < n
        · have hk1 : k - 1 < n := by omega
          have hk2 : (k + 1) - 1 < n := by omega
          simp only [hk0, Nat.succ_ne_zero, hk1, hk2, ↓reduceIte, ↓reduceDIte]
          have hstep := a.step_le ⟨k - 1, hk1⟩ (by dsimp only; omega)
          have hidx := a.le_index ⟨k - 1, hk1⟩
          have heq : (⟨(k + 1) - 1, hk2⟩ : Fin n) =
              ⟨(⟨k - 1, hk1⟩ : Fin n).1 + 1, by dsimp only; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq]; dsimp only at hidx hstep ⊢; omega
        · have hk1 : k - 1 < n := by omega
          have hk2 : ¬ ((k + 1) - 1 < n) := by omega
          simp only [hk0, Nat.succ_ne_zero, hk1, hk2, ↓reduceIte, ↓reduceDIte]; omega)
    (fun j ↦ by
      rw [prefixSum_staircasePath]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with hj <;> [omega; (have := j.isLt; omega)])
    (by rw [← NuPath.eastCount_def, eastCount_staircasePath]; simp)⟩
  left_inv μ := by
    refine NuDyck.ext (NuPath.ext_of_prefixSum fun j ↦ ?_)
    rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (k := j.1 + 1) j.isLt]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, DyckAreaVec.val_mk]
    split_ifs with hjn
    · have hle := prefixSum_le_index_of_staircasePath μ.path ⟨j.1, hjn⟩
      dsimp only at hle ⊢; omega
    · have hj_last : j.1 + 1 = n + 1 := by have := j.isLt; omega
      rw [hj_last, TauCeti.prefixSum_of_le le_rfl, μ.path.sum_rowSteps, eastCount_staircasePath]
  right_inv a := by
    refine DyckAreaVec.ext fun i ↦ ?_
    rw [DyckAreaVec.val_mk, NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (k := i.1 + 1) (by omega),
      ite_eq_right (Nat.succ_ne_zero _)]
    have hi' : (i.1 + 1) - 1 < n := by omega
    rw [dite_eq_left hi', show (⟨(i.1 + 1) - 1, hi'⟩ : Fin n) = i from Fin.ext (by dsimp)]
    have hle := a.le_index i; omega
  map_rel_iff' {x y} := by
    rw [DyckAreaVec.le_def, NuDyck.le_iff]
    refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
    · by_cases hjn : j.1 < n
      · have hi : j.1 - TauCeti.prefixSum (j.1 + 1) x.path.rowSteps ≤
            j.1 - TauCeti.prefixSum (j.1 + 1) y.path.rowSteps := h ⟨j.1, hjn⟩
        have hx := prefixSum_le_index_of_staircasePath x.path ⟨j.1, hjn⟩
        have hy := prefixSum_le_index_of_staircasePath y.path ⟨j.1, hjn⟩
        dsimp only at hx hy; omega
      · have hj_last : j.1 + 1 = n + 1 := by have := j.isLt; omega
        rw [hj_last, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
          x.path.sum_rowSteps, y.path.sum_rowSteps]
    · change i.1 - TauCeti.prefixSum (i.1 + 1) x.path.rowSteps ≤
        i.1 - TauCeti.prefixSum (i.1 + 1) y.path.rowSteps
      have hi := h i.castSucc; rw [Fin.val_castSucc] at hi
      have hx := prefixSum_le_index_of_staircasePath x.path i
      have hy := prefixSum_le_index_of_staircasePath y.path i; omega

@[simp, grind =] theorem val_nuDyckStaircaseOrderIso_apply (n : ℕ)
    (μ : NuDyck (staircasePath n)) (i : Fin n) :
    (nuDyckStaircaseOrderIso n μ).1 i =
      i.1 - TauCeti.prefixSum (i.1 + 1) μ.path.rowSteps := rfl

@[simp, grind =] theorem prefixSum_nuDyckStaircaseOrderIso_symm (n : ℕ)
    (a : DyckAreaVec n) (i : Fin n) :
    TauCeti.prefixSum (i.1 + 1) ((nuDyckStaircaseOrderIso n).symm a).path.rowSteps =
      i.1 - a.1 i := by
  have h := congrArg (fun b : DyckAreaVec n ↦ b.1 i)
    ((nuDyckStaircaseOrderIso n).apply_symm_apply a)
  simp only [val_nuDyckStaircaseOrderIso_apply] at h
  have hps := prefixSum_le_index_of_staircasePath ((nuDyckStaircaseOrderIso n).symm a).path i
  have ha := a.le_index i; omega

/-- The cardinality of the $\nu$-Dyck lattice on `staircasePath n` equals the `n`-th Catalan
number `catalan n`. -/
theorem card_nuDyck_staircasePath (n : ℕ) :
    Fintype.card (NuDyck (staircasePath n)) = catalan n := by
  rw [Fintype.card_congr (nuDyckStaircaseOrderIso n).toEquiv, DyckAreaVec.card_eq_catalan]

/-- Explicit bijection between `NuDyck (staircasePath n)` and classical `DyckWord`s of
semilength `n`. -/
def nuDyckStaircaseEquivDyckWord (n : ℕ) :
    NuDyck (staircasePath n) ≃ {p : DyckWord // p.semilength = n} :=
  (nuDyckStaircaseOrderIso n).toEquiv.trans (DyckWord.equivDyckAreaVec n).symm

@[simp, grind =] theorem nuDyckStaircaseEquivDyckWord_apply (n : ℕ)
    (μ : NuDyck (staircasePath n)) :
    nuDyckStaircaseEquivDyckWord n μ =
      (DyckWord.equivDyckAreaVec n).symm (nuDyckStaircaseOrderIso n μ) := rfl

@[simp, grind =] theorem nuDyckStaircaseEquivDyckWord_symm_apply (n : ℕ)
    (p : {p : DyckWord // p.semilength = n}) :
    (nuDyckStaircaseEquivDyckWord n).symm p =
      (nuDyckStaircaseOrderIso n).symm (DyckWord.equivDyckAreaVec n p) := rfl

end StaircaseSpecialization

/-! ### Boundary Counts and Maximum Length Bound in $\mathrm{Dyck}_\nu$ -/

section BoundaryCounts

/-- Trivial linear intervals of length `0` in `NuDyck ν` correspond bijectively to the elements
of `NuDyck ν`. -/
theorem nuDyck_card_linearIntervals_zero_eq_card {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (Order.linearIntervalsFinset (NuDyck ν) 0).card = Fintype.card (NuDyck ν) := by
  rw [Order.card_linearIntervalsFinset, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun p := p.1.1
      invFun x := ⟨(x, x), Order.isLinearInterval_zero_iff.mpr rfl⟩
      left_inv p := Subtype.ext (Prod.ext rfl (Order.isLinearInterval_zero_iff.mp p.2))
      right_inv _ := rfl }

/-- Linear intervals of length `1` (cover edges) in `NuDyck ν` have cardinality equal to the
number of valleys, i.e., $\nu$-paths marked at a North step preceded by at least `1` East step. -/
theorem nuDyck_card_linearIntervals_one_eq_marked {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (Order.linearIntervalsFinset (NuDyck ν) 1).card =
      Nat.card {q : NuPath ν × Fin n // 1 ≤ q.1.rowSteps q.2.castSucc} := by
  rw [Order.card_linearIntervalsFinset]
  refine Nat.card_congr (Equiv.trans ?_ (leftIntervalEquivMarked ν le_rfl))
  have hiff : ∀ p : NuDyck ν × NuDyck ν,
      Order.IsLinearInterval p.1 p.2 1 ↔ IsDyckLeftInterval p.1 p.2 1 := fun p ↦ by
    rw [Order.isLinearInterval_one_iff, NuDyck.covBy_iff, isDyckLeftInterval_iff]
    exact ⟨fun ⟨k, hk, hy⟩ ↦ ⟨le_rfl, k, hk, by rw [leftShiftPath_one]; exact hy⟩,
      fun ⟨_, k, hk, hy⟩ ↦ ⟨k, hk, by rwa [leftShiftPath_one] at hy⟩⟩
  exact
    { toFun p := ⟨p.1, (hiff p.1).mp p.2⟩
      invFun p := ⟨p.1, (hiff p.1).mpr p.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- Every linear interval in `NuDyck ν` has length at most `max (NuPath.eastCount ν) n`. -/
theorem nuDyck_card_linearIntervals_eq_zero_of_gt {n : ℕ} (ν : Fin (n + 1) → ℕ) {ℓ : ℕ}
    (hℓ : max (NuPath.eastCount ν) n < ℓ) :
    (Order.linearIntervalsFinset (NuDyck ν) ℓ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [Order.mem_linearIntervalsFinset, isLinearInterval_iff (by omega)] at hp
  rcases hp with ⟨_, k, hk, _⟩ | ⟨_, r, _, h2, _, _⟩
  · have hle := p.1.path.rowSteps_le_eastCount k.castSucc
    have hgt : NuPath.eastCount ν < ℓ := (le_max_left _ _).trans_lt hℓ; omega
  · have hgt : n < ℓ := (le_max_right _ _).trans_lt hℓ; omega

end BoundaryCounts

/-! ### Benchmark Enumerations and Witnesses ($\nu = ENEEN$, $\nu = ENEENN$, and $(NE)^3$) -/

section PaperBenchmarks

/-! #### Benchmark Poset $\nu = ENEEN = (1, 2, 0)$ (7 Elements) -/

private def EneenPoset : Type := Fin 7

private instance instDecidableEqEneenPoset : DecidableEq EneenPoset :=
  inferInstanceAs (DecidableEq (Fin 7))
private instance instFintypeEneenPoset : Fintype EneenPoset :=
  inferInstanceAs (Fintype (Fin 7))

private def eneenPS0 (i : Fin 7) : ℕ := ![1, 1, 1, 0, 0, 0, 0] i
private def eneenPS1 (i : Fin 7) : ℕ := ![3, 2, 1, 3, 2, 1, 0] i
private def eneenIdx (s0 s1 : ℕ) : ℕ := if s0 = 1 then 3 - s1 else 6 - s1

private lemma eneenIdx_eq (i : Fin 7) : eneenIdx (eneenPS0 i) (eneenPS1 i) = i.1 := by
  fin_cases i <;> rfl

private instance instPartialOrderEneenPoset : PartialOrder EneenPoset where
  le a b := eneenPS0 b ≤ eneenPS0 a ∧ eneenPS1 b ≤ eneenPS1 a
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := ⟨hbc.1.trans hab.1, hbc.2.trans hab.2⟩
  le_antisymm a b hab hba := by
    change Fin 7 at a b
    have hidx : eneenIdx (eneenPS0 a) (eneenPS1 a) = eneenIdx (eneenPS0 b) (eneenPS1 b) := by
      rw [le_antisymm hba.1 hab.1, le_antisymm hba.2 hab.2]
    rw [eneenIdx_eq, eneenIdx_eq] at hidx; exact Fin.ext hidx

private instance instDecidableLEEneenPoset : DecidableLE EneenPoset :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
private instance instDecidableLTEneenPoset : DecidableLT EneenPoset := decidableLTOfDecidableLE
private instance instLocallyFiniteOrderEneenPoset : LocallyFiniteOrder EneenPoset :=
  Fintype.toLocallyFiniteOrder

private def eneenRowSteps (i : Fin 7) : Fin 3 → ℕ :=
  ![![1, 2, 0], ![1, 1, 1], ![1, 0, 2], ![0, 3, 0], ![0, 2, 1], ![0, 1, 2], ![0, 0, 3]] i

private lemma eneen_ps (f : Fin 3 → ℕ) :
    TauCeti.prefixSum 1 f = f 0 ∧ TauCeti.prefixSum 2 f = f 0 + f 1 ∧
      TauCeti.prefixSum 3 f = f 0 + f 1 + f 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_three]; simp
  · rw [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_three]; simp
  · rw [TauCeti.prefixSum_of_le le_rfl, Fin.sum_univ_three]

private lemma eneen_bounds (x : NuPath ![1, 2, 0]) :
    x.rowSteps 0 ≤ 1 ∧ x.rowSteps 0 + x.rowSteps 1 ≤ 3 ∧
      x.rowSteps 0 + x.rowSteps 1 + x.rowSteps 2 = 3 := by
  have hps := eneen_ps x.rowSteps; have hn := eneen_ps ![1, 2, 0]
  have hp0 := x.prefixSum_le 0; have hp1 := x.prefixSum_le 1; have hsum := x.sum_eq
  simp only [Fin.val_zero, Fin.val_one, zero_add] at hp0 hp1
  rw [hps.1, hn.1] at hp0; rw [hps.2.1, hn.2.1] at hp1
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum; dsimp at hp0 hp1 hsum; omega

private def eneenToPoset (x : NuDyck ![1, 2, 0]) : EneenPoset :=
  if x.path.rowSteps 0 = 1 then
    if x.path.rowSteps 1 = 2 then (0 : Fin 7) else if x.path.rowSteps 1 = 1 then (1 : Fin 7)
    else (2 : Fin 7)
  else
    if x.path.rowSteps 1 = 3 then (3 : Fin 7) else if x.path.rowSteps 1 = 2 then (4 : Fin 7)
    else if x.path.rowSteps 1 = 1 then (5 : Fin 7) else (6 : Fin 7)

private def eneenOfPoset (i : EneenPoset) : NuDyck ![1, 2, 0] :=
  ⟨⟨eneenRowSteps i,
    by
      change Fin 7 at i; intro j
      have hp := eneen_ps (eneenRowSteps i); have hn := eneen_ps ![1, 2, 0]
      fin_cases i <;> fin_cases j <;> simp_all [eneenRowSteps],
    by
      change Fin 7 at i; rw [Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases i <;> decide⟩⟩

private lemma eneenToPoset_spec (x : NuPath ![1, 2, 0]) :
    eneenRowSteps (eneenToPoset ⟨x⟩) = x.rowSteps ∧
      eneenPS0 (eneenToPoset ⟨x⟩) = x.rowSteps 0 ∧
      eneenPS1 (eneenToPoset ⟨x⟩) = x.rowSteps 0 + x.rowSteps 1 := by
  obtain ⟨h0, h1, hsum⟩ := eneen_bounds x
  dsimp [eneenToPoset, eneenPS0, eneenPS1]
  rcases (show x.rowSteps 0 = 0 ∨ x.rowSteps 0 = 1 by omega) with ha | ha
  · rw [ite_eq_right (by omega)]
    rcases (show x.rowSteps 1 = 0 ∨ x.rowSteps 1 = 1 ∨
        x.rowSteps 1 = 2 ∨ x.rowSteps 1 = 3 by omega) with hb | hb | hb | hb <;>
      refine ⟨funext fun i ↦ ?_, by simp [ha, hb], by simp [ha, hb]⟩ <;>
      fin_cases i <;> simp [ha, hb, eneenRowSteps] <;> omega
  · rw [ite_eq_left ha]
    rcases (show x.rowSteps 1 = 0 ∨ x.rowSteps 1 = 1 ∨
        x.rowSteps 1 = 2 by omega) with hb | hb | hb <;>
      refine ⟨funext fun i ↦ ?_, by simp [ha, hb], by simp [ha, hb]⟩ <;>
      fin_cases i <;> simp [ha, hb, eneenRowSteps] <;> omega

private def eneenOrderIso : NuDyck ![1, 2, 0] ≃o EneenPoset where
  toFun := eneenToPoset
  invFun := eneenOfPoset
  left_inv x := NuDyck.ext (NuPath.ext (eneenToPoset_spec x.path).1)
  right_inv i := by
    change Fin 7 at i
    fin_cases i <;> rfl
  map_rel_iff' {a b} := by
    have hpa := eneen_ps a.path.rowSteps; have hpb := eneen_ps b.path.rowSteps
    have hae := eneenToPoset_spec a.path; have hbe := eneenToPoset_spec b.path
    change (eneenPS0 (eneenToPoset b) ≤ eneenPS0 (eneenToPoset a) ∧
        eneenPS1 (eneenToPoset b) ≤ eneenPS1 (eneenToPoset a)) ↔
      ∀ j : Fin 3, TauCeti.prefixSum (j.1 + 1) b.path.rowSteps ≤
        TauCeti.prefixSum (j.1 + 1) a.path.rowSteps
    rw [hae.2.1, hae.2.2, hbe.2.1, hbe.2.2]
    have has := (eneen_bounds a.path).2.2; have hbs := (eneen_bounds b.path).2.2
    refine ⟨fun ⟨h0, h1⟩ j ↦ ?_, fun h ↦ ?_⟩
    · fin_cases j
      · simpa [hpa.1, hpb.1] using h0
      · simpa [hpa.2.1, hpb.2.1] using h1
      · dsimp; rw [hpa.2.2, hpb.2.2]; omega
    · have h0 := h 0; have h1 := h 1; simp only [Fin.val_zero, Fin.val_one, zero_add] at h0 h1
      exact ⟨hpa.1 ▸ hpb.1 ▸ h0, hpa.2.1 ▸ hpb.2.1 ▸ h1⟩

/-- Number of trivial linear intervals (`ℓ = 0`) in `NuDyck ![1, 2, 0]` (`ENEEN`) is `7`. -/
theorem nuDyck_eneen_linearIntervals_card_zero :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0]) 0).card = 7 := by
  rw [OrderIso.card_linearIntervals_eq eneenOrderIso 0]; decide

/-- Number of cover edges (`ℓ = 1`) in `NuDyck ![1, 2, 0]` (`ENEEN`) is `8`. -/
theorem nuDyck_eneen_linearIntervals_card_one :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0]) 1).card = 8 := by
  rw [OrderIso.card_linearIntervals_eq eneenOrderIso 1]; decide

/-- Number of linear intervals of length `2` in `NuDyck ![1, 2, 0]` (`ENEEN`) is `4`. -/
theorem nuDyck_eneen_linearIntervals_card_two :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0]) 2).card = 4 := by
  rw [OrderIso.card_linearIntervals_eq eneenOrderIso 2]; decide

/-- Number of linear intervals of length `3` in `NuDyck ![1, 2, 0]` (`ENEEN`) is `1`. -/
theorem nuDyck_eneen_linearIntervals_card_three :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0]) 3).card = 1 := by
  rw [OrderIso.card_linearIntervals_eq eneenOrderIso 3]; decide

/-- Number of linear intervals of length `4` in `NuDyck ![1, 2, 0]` (`ENEEN`) is `0`. -/
theorem nuDyck_eneen_linearIntervals_card_four :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0]) 4).card = 0 := by
  rw [OrderIso.card_linearIntervals_eq eneenOrderIso 4]; decide

/-- Exact cardinality `7` of the $\nu$-Dyck lattice for `ν = ENEEN = ![1, 2, 0]`. -/
theorem card_nuDyck_eneen : Fintype.card (NuDyck ![1, 2, 0]) = 7 := by
  rw [← nuDyck_card_linearIntervals_zero_eq_card, nuDyck_eneen_linearIntervals_card_zero]

/-- Complete linear-interval distribution `(7, 8, 4, 1, 0)` of `NuDyck ![1, 2, 0]` (`ENEEN`). -/
theorem nuDyck_eneen_linearIntervals_distribution :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0]) 0).card = 7 ∧
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0]) 1).card = 8 ∧
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0]) 2).card = 4 ∧
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0]) 3).card = 1 ∧
    ∀ ℓ ≥ 4, (Order.linearIntervalsFinset (NuDyck ![1, 2, 0]) ℓ).card = 0 := by
  refine ⟨nuDyck_eneen_linearIntervals_card_zero, nuDyck_eneen_linearIntervals_card_one,
    nuDyck_eneen_linearIntervals_card_two, nuDyck_eneen_linearIntervals_card_three, fun ℓ hℓ ↦ ?_⟩
  apply nuDyck_card_linearIntervals_eq_zero_of_gt
  have hec : NuPath.eastCount ![1, 2, 0] = 3 := by
    rw [NuPath.eastCount_def, Fin.sum_univ_three]; decide
  rw [hec]; omega

/-- Positive benchmark in `NuDyck ![1, 2, 0]`: shifting `3` East steps from row `1` to row `2`
in `(0, 3, 0)` yields the unique linear left interval `[(0, 3, 0), ⊤]` of length `3`. -/
theorem nuDyck_eneen_leftInterval_three_witness :
    let x : NuDyck ![1, 2, 0] :=
      ⟨⟨![0, 3, 0],
        by intro j; fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
        by decide⟩⟩
    IsDyckLeftInterval x (⊤ : NuDyck ![1, 2, 0]) 3 ∧
      Order.IsLinearInterval x (⊤ : NuDyck ![1, 2, 0]) 3 := by
  intro x
  have hl : IsDyckLeftInterval x (⊤ : NuDyck ![1, 2, 0]) 3 := by
    refine ⟨by decide, 1, by decide, ?_⟩
    ext i; rw [NuDyck.path_top, NuPath.rowSteps_top, NuPath.eastCount_def, Fin.sum_univ_three]
    fin_cases i <;> decide
  exact ⟨hl, hl.isLinearInterval⟩

/-- Positive benchmark in `NuDyck ![1, 2, 0]`: shifting `1` East step across `2` North steps
from `(1, 0, 2)` to `(0, 0, 3) = ⊤` yields the unique linear right interval of length `2`. -/
theorem nuDyck_eneen_rightInterval_two_witness :
    let x : NuDyck ![1, 2, 0] :=
      ⟨⟨![1, 0, 2],
        by intro j; fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
        by decide⟩⟩
    IsDyckRightInterval x (⊤ : NuDyck ![1, 2, 0]) 2 ∧
      Order.IsLinearInterval x (⊤ : NuDyck ![1, 2, 0]) 2 := by
  intro x
  have hr : IsDyckRightInterval x (⊤ : NuDyck ![1, 2, 0]) 2 := by
    refine ⟨by decide, 0, by decide, by decide, fun j hj1 hj2 ↦ ?_, ?_⟩
    · fin_cases j <;> simp at hj1 hj2; decide
    · ext i; rw [NuDyck.path_top, NuPath.rowSteps_top, NuPath.eastCount_def, Fin.sum_univ_three]
      fin_cases i <;> decide
  exact ⟨hr, hr.isLinearInterval⟩

/-- Negative sharpness benchmark in `NuDyck ![1, 2, 0]`: `(1, 1, 1) ≤ (0, 1, 2)` applies
`rightShiftPath` at `r = 0, ℓ = 2` without intermediate row `1` vanishing, so the interval is
non-linear (contains incomparable elements `(1, 0, 2)` and `(0, 2, 1)`). -/
theorem nuDyck_eneen_rightShift_nonlinear_witness :
    let x : NuDyck ![1, 2, 0] :=
      ⟨⟨![1, 1, 1],
        by intro j; fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
        by decide⟩⟩
    let y : NuDyck ![1, 2, 0] := ⟨rightShiftPath x.path 0 2 (by decide) (by decide)⟩
    ¬ Order.IsLinearInterval x y 2 := by
  intro x y hlin
  let z1 : NuDyck ![1, 2, 0] :=
    ⟨⟨![1, 0, 2],
      by intro j; fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
      by decide⟩⟩
  let z2 : NuDyck ![1, 2, 0] :=
    ⟨⟨![0, 2, 1],
      by intro j; fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
      by decide⟩⟩
  have hm1 : z1 ∈ Set.Icc x y :=
    ⟨fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
     fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide)⟩
  have hm2 : z2 ∈ Set.Icc x y :=
    ⟨fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
     fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide)⟩
  rcases hlin.isChain.total hm1 hm2 with h | h
  · have h1 := h 1; rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def] at h1; revert h1; decide
  · have h0 := h 0; rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def] at h0; revert h0; decide

/-- Negative benchmark in `NuDyck ![1, 2, 0]`: the full interval `[⊥, ⊤]` is not linear for any
length `ℓ`. -/
theorem nuDyck_eneen_bot_top_not_linear (ℓ : ℕ) :
    ¬ Order.IsLinearInterval (⊥ : NuDyck ![1, 2, 0]) ⊤ ℓ := by
  intro hlin
  let z1 : NuDyck ![1, 2, 0] :=
    ⟨⟨![1, 0, 2],
      by intro j; fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
      by decide⟩⟩
  let z2 : NuDyck ![1, 2, 0] :=
    ⟨⟨![0, 2, 1],
      by intro j; fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
      by decide⟩⟩
  rcases hlin.isChain.total (⟨bot_le, le_top⟩ : z1 ∈ Set.Icc ⊥ ⊤)
    (⟨bot_le, le_top⟩ : z2 ∈ Set.Icc ⊥ ⊤) with h | h
  · have h1 := h 1; rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def] at h1; revert h1; decide
  · have h0 := h 0; rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def] at h0; revert h0; decide

/-! #### Benchmark Poset $\nu = ENEENN = (1, 2, 0, 0)$ (16 Elements) -/

private def EneennPoset : Type := Fin 16

private instance instDecidableEqEneennPoset : DecidableEq EneennPoset :=
  inferInstanceAs (DecidableEq (Fin 16))
private instance instFintypeEneennPoset : Fintype EneennPoset :=
  inferInstanceAs (Fintype (Fin 16))

private def eneennRowSteps (i : Fin 16) (j : Fin 4) : ℕ :=
  match i.1, j.1 with
  | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 3 => 1 | 3, 0 => 1 | 3, 2 => 2
  | 4, 0 => 1 | 4, 2 => 1 | 4, 3 => 1 | 5, 0 => 1 | 5, 3 => 2
  | 6, 1 => 3 | 7, 1 => 2 | 7, 2 => 1 | 8, 1 => 2 | 8, 3 => 1
  | 9, 1 => 1 | 9, 2 => 2 | 10, 1 => 1 | 10, 2 => 1 | 10, 3 => 1
  | 11, 1 => 1 | 11, 3 => 2 | 12, 2 => 3 | 13, 2 => 2 | 13, 3 => 1
  | 14, 2 => 1 | 14, 3 => 2 | 15, 3 => 3 | _, _ => 0

private def eneennPS0 (i : Fin 16) : ℕ := eneennRowSteps i 0
private def eneennPS1 (i : Fin 16) : ℕ := eneennRowSteps i 0 + eneennRowSteps i 1
private def eneennPS2 (i : Fin 16) : ℕ :=
  eneennRowSteps i 0 + eneennRowSteps i 1 + eneennRowSteps i 2

private def eneennIdxOfPS (s0 s1 s2 : ℕ) : ℕ :=
  (if 1 - s0 = 0 then 0 else 6) + (3 - s1) * (3 - s1 + 1) / 2 + (3 - s2)

private lemma eneennIdxOfPS_eq (i : Fin 16) :
    eneennIdxOfPS (eneennPS0 i) (eneennPS1 i) (eneennPS2 i) = i.1 := by
  fin_cases i <;> rfl

private lemma eneennRowSteps_valid (i : Fin 16) :
    eneennRowSteps i 0 ≤ 1 ∧
      eneennRowSteps i 0 + eneennRowSteps i 1 + eneennRowSteps i 2 + eneennRowSteps i 3 = 3 := by
  fin_cases i <;> decide

private lemma eneennPS_of_idx :
    ∀ (s0 : Fin 2) (s1 s2 : Fin 4), s0.1 ≤ s1.1 → s1.1 ≤ s2.1 →
      ∃ hlt : eneennIdxOfPS s0.1 s1.1 s2.1 < 16,
        eneennPS0 ⟨_, hlt⟩ = s0.1 ∧ eneennPS1 ⟨_, hlt⟩ = s1.1 ∧ eneennPS2 ⟨_, hlt⟩ = s2.1 := by
  decide

private instance instPartialOrderEneennPoset : PartialOrder EneennPoset where
  le a b := eneennPS0 b ≤ eneennPS0 a ∧ eneennPS1 b ≤ eneennPS1 a ∧ eneennPS2 b ≤ eneennPS2 a
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.trans hab.2.2⟩
  le_antisymm a b hab hba := by
    change Fin 16 at a b
    have hidx : eneennIdxOfPS (eneennPS0 a) (eneennPS1 a) (eneennPS2 a) =
        eneennIdxOfPS (eneennPS0 b) (eneennPS1 b) (eneennPS2 b) := by
      rw [le_antisymm hba.1 hab.1, le_antisymm hba.2.1 hab.2.1, le_antisymm hba.2.2 hab.2.2]
    rw [eneennIdxOfPS_eq, eneennIdxOfPS_eq] at hidx
    exact Fin.ext hidx

private instance instDecidableLEEneennPoset : DecidableLE EneennPoset :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private lemma eneenn_ps (f : Fin 4 → ℕ) :
    TauCeti.prefixSum 1 f = f 0 ∧
    TauCeti.prefixSum 2 f = f 0 + f 1 ∧
    TauCeti.prefixSum 3 f = f 0 + f 1 + f 2 ∧
    TauCeti.prefixSum 4 f = f 0 + f 1 + f 2 + f 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]; simp
  · rw [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]; simp
  · rw [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]; simp
  · rw [TauCeti.prefixSum_of_le le_rfl, Fin.sum_univ_four]

private lemma eneenn_bounds (x : NuPath ![1, 2, 0, 0]) :
    x.rowSteps 0 ≤ 1 ∧
      x.rowSteps 0 + x.rowSteps 1 + x.rowSteps 2 + x.rowSteps 3 = 3 := by
  have hps := eneenn_ps x.rowSteps
  have hn := eneenn_ps ![1, 2, 0, 0]
  have hp0 := x.prefixSum_le 0
  have hsum := x.sum_eq
  simp only [Fin.val_zero, zero_add] at hp0
  rw [hps.1, hn.1] at hp0
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  dsimp at hp0 hsum
  omega

private def eneennToPoset (x : NuPath ![1, 2, 0, 0]) : EneennPoset :=
  let s0 : Fin 2 := ⟨x.rowSteps 0, by have := (eneenn_bounds x).1; omega⟩
  let s1 : Fin 4 := ⟨x.rowSteps 0 + x.rowSteps 1, by have := (eneenn_bounds x).2; omega⟩
  let s2 : Fin 4 :=
    ⟨x.rowSteps 0 + x.rowSteps 1 + x.rowSteps 2, by have := (eneenn_bounds x).2; omega⟩
  ⟨eneennIdxOfPS s0.1 s1.1 s2.1,
    (eneennPS_of_idx s0 s1 s2 (by dsimp [s0, s1]; omega) (by dsimp [s1, s2]; omega)).1⟩

private def eneennOfPoset (i : EneennPoset) : NuPath ![1, 2, 0, 0] where
  rowSteps := eneennRowSteps i
  prefixSum_le j := by
    change Fin 16 at i
    obtain ⟨h0, hsum⟩ := eneennRowSteps_valid i
    have hp := eneenn_ps (eneennRowSteps i)
    have hn := eneenn_ps ![1, 2, 0, 0]
    fin_cases j
    · simp only [zero_add, hp.1, hn.1]; exact h0
    · simp only [hp.2.1, hn.2.1]; dsimp at *; omega
    · simp only [hp.2.2.1, hn.2.2.1]; dsimp at *; omega
    · change TauCeti.prefixSum 4 _ ≤ TauCeti.prefixSum 4 _
      rw [hp.2.2.2, hn.2.2.2]; dsimp at *; omega
  sum_eq := by
    change Fin 16 at i
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    exact (eneennRowSteps_valid i).2

private lemma eneennOfPoset_toPoset (x : NuPath ![1, 2, 0, 0]) :
    eneennRowSteps (eneennToPoset x) = x.rowSteps := by
  obtain ⟨hx0, hxsum⟩ := eneenn_bounds x
  let s0 : Fin 2 := ⟨x.rowSteps 0, by omega⟩
  let s1 : Fin 4 := ⟨x.rowSteps 0 + x.rowSteps 1, by omega⟩
  let s2 : Fin 4 := ⟨x.rowSteps 0 + x.rowSteps 1 + x.rowSteps 2, by omega⟩
  obtain ⟨_, hp0, hp1, hp2⟩ :=
    eneennPS_of_idx s0 s1 s2 (by dsimp [s0, s1]; omega) (by dsimp [s1, s2]; omega)
  have hisum := (eneennRowSteps_valid (eneennToPoset x)).2
  dsimp only [eneennPS0, eneennPS1, eneennPS2, s0, s1, s2] at hp0 hp1 hp2
  change eneennRowSteps (eneennToPoset x) 0 = _ at hp0
  change eneennRowSteps (eneennToPoset x) 0 + eneennRowSteps (eneennToPoset x) 1 = _ at hp1
  change eneennRowSteps (eneennToPoset x) 0 + eneennRowSteps (eneennToPoset x) 1 +
    eneennRowSteps (eneennToPoset x) 2 = _ at hp2
  funext k; fin_cases k
  · change eneennRowSteps (eneennToPoset x) 0 = x.rowSteps 0; omega
  · change eneennRowSteps (eneennToPoset x) 1 = x.rowSteps 1; omega
  · change eneennRowSteps (eneennToPoset x) 2 = x.rowSteps 2; omega
  · change eneennRowSteps (eneennToPoset x) 3 = x.rowSteps 3; omega

private def eneennPathEquiv : NuPath ![1, 2, 0, 0] ≃ Fin 16 where
  toFun := eneennToPoset
  invFun := eneennOfPoset
  left_inv x := NuPath.ext (eneennOfPoset_toPoset x)
  right_inv i := Fin.ext (eneennIdxOfPS_eq i)

private def eneennOrderIso : NuDyck ![1, 2, 0, 0] ≃o EneennPoset where
  toFun x := eneennPathEquiv x.path
  invFun i := ⟨eneennPathEquiv.symm i⟩
  left_inv x := NuDyck.ext (eneennPathEquiv.left_inv x.path)
  right_inv i := eneennPathEquiv.right_inv i
  map_rel_iff' {a b} := by
    have hpa := eneenn_ps a.path.rowSteps
    have hpb := eneenn_ps b.path.rowSteps
    have ha_eq : eneennRowSteps (eneennPathEquiv a.path) = a.path.rowSteps :=
      eneennOfPoset_toPoset a.path
    have hb_eq : eneennRowSteps (eneennPathEquiv b.path) = b.path.rowSteps :=
      eneennOfPoset_toPoset b.path
    change (eneennPS0 (eneennPathEquiv b.path) ≤ eneennPS0 (eneennPathEquiv a.path) ∧
        eneennPS1 (eneennPathEquiv b.path) ≤ eneennPS1 (eneennPathEquiv a.path) ∧
        eneennPS2 (eneennPathEquiv b.path) ≤ eneennPS2 (eneennPathEquiv a.path)) ↔
      ∀ j : Fin 4, TauCeti.prefixSum (j.1 + 1) b.path.rowSteps ≤
        TauCeti.prefixSum (j.1 + 1) a.path.rowSteps
    simp only [eneennPS0, eneennPS1, eneennPS2, ha_eq, hb_eq]
    have has := (eneenn_bounds a.path).2
    have hbs := (eneenn_bounds b.path).2
    refine ⟨fun ⟨h0, h1, h2⟩ j ↦ ?_, fun h ↦ ?_⟩
    · fin_cases j
      · simpa [hpa.1, hpb.1] using h0
      · simpa [hpa.2.1, hpb.2.1] using h1
      · simpa [hpa.2.2.1, hpb.2.2.1] using h2
      · dsimp; rw [hpa.2.2.2, hpb.2.2.2]; omega
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add] at h0 h1 h2
      exact ⟨hpa.1 ▸ hpb.1 ▸ h0, hpa.2.1 ▸ hpb.2.1 ▸ h1, hpa.2.2.1 ▸ hpb.2.2.1 ▸ h2⟩

private lemma eneenn_leftMarked_card (ℓ : ℕ) :
    Nat.card {q : NuPath ![1, 2, 0, 0] × Fin 3 // ℓ ≤ q.1.rowSteps q.2.castSucc} =
      (Finset.univ.filter fun q : Fin 16 × Fin 3 ↦
        ℓ ≤ eneennRowSteps q.1 q.2.castSucc).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun q := ⟨(eneennToPoset q.1.1, q.1.2), by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [congrFun (eneennOfPoset_toPoset q.1.1) q.1.2.castSucc]
        exact q.2⟩
      invFun q := ⟨(eneennOfPoset q.1.1, q.1.2), (Finset.mem_filter.mp q.2).2⟩
      left_inv q := Subtype.ext (Prod.ext (NuPath.ext (eneennOfPoset_toPoset q.1.1)) rfl)
      right_inv q := Subtype.ext (Prod.ext (Fin.ext (eneennIdxOfPS_eq q.1.1)) rfl) }

private lemma eneenn_rightMarked_card (ℓ : ℕ) :
    Nat.card {q : NuPath ![1, 2, 0, 0] × Fin 4 //
        1 ≤ q.1.rowSteps q.2 ∧ q.2.1 + ℓ ≤ 3 ∧
          ∀ j : Fin 4, q.2.1 < j.1 → j.1 < q.2.1 + ℓ → q.1.rowSteps j = 0} =
      (Finset.univ.filter fun q : Fin 16 × Fin 4 ↦
        1 ≤ eneennRowSteps q.1 q.2 ∧ q.2.1 + ℓ ≤ 3 ∧
          ∀ j : Fin 4, q.2.1 < j.1 → j.1 < q.2.1 + ℓ → eneennRowSteps q.1 j = 0).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun q := ⟨(eneennToPoset q.1.1, q.1.2), by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        rw [eneennOfPoset_toPoset q.1.1]
        exact q.2⟩
      invFun q := ⟨(eneennOfPoset q.1.1, q.1.2), (Finset.mem_filter.mp q.2).2⟩
      left_inv q := Subtype.ext (Prod.ext (NuPath.ext (eneennOfPoset_toPoset q.1.1)) rfl)
      right_inv q := Subtype.ext (Prod.ext (Fin.ext (eneennIdxOfPS_eq q.1.1)) rfl) }

/-- Exact cardinality `16` of the $\nu$-Dyck lattice for `ν = ENEENN = ![1, 2, 0, 0]`. -/
theorem card_nuDyck_eneenn : Fintype.card (NuDyck ![1, 2, 0, 0]) = 16 :=
  Fintype.card_congr eneennOrderIso.toEquiv

/-- Number of trivial linear intervals (`ℓ = 0`) in `NuDyck ![1, 2, 0, 0]` (`ENEENN`) is `16`. -/
theorem nuDyck_eneenn_linearIntervals_card_zero :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0, 0]) 0).card = 16 := by
  rw [nuDyck_card_linearIntervals_zero_eq_card, card_nuDyck_eneenn]

/-- Number of cover edges (`ℓ = 1`) in `NuDyck ![1, 2, 0, 0]` (`ENEENN`) is `24`. -/
theorem nuDyck_eneenn_linearIntervals_card_one :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0, 0]) 1).card = 24 := by
  rw [nuDyck_card_linearIntervals_one_eq_marked, eneenn_leftMarked_card]; decide

/-- Number of linear intervals of length `2` in `NuDyck ![1, 2, 0, 0]` (`ENEENN`) is `16`. -/
theorem nuDyck_eneenn_linearIntervals_card_two :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0, 0]) 2).card = 16 := by
  rw [card_linearIntervalsFinset_eq_sum_marked _ (by decide), eneenn_leftMarked_card,
    eneenn_rightMarked_card]; decide

/-- Number of linear intervals of length `3` in `NuDyck ![1, 2, 0, 0]` (`ENEENN`) is `3`. -/
theorem nuDyck_eneenn_linearIntervals_card_three :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0, 0]) 3).card = 3 := by
  rw [card_linearIntervalsFinset_eq_sum_marked _ (by decide), eneenn_leftMarked_card,
    eneenn_rightMarked_card]; decide

private lemma eastCount_eneenn : NuPath.eastCount ![1, 2, 0, 0] = 3 := by
  rw [NuPath.eastCount_def, Fin.sum_univ_four]; decide

/-- Number of linear intervals of length `4` in `NuDyck ![1, 2, 0, 0]` (`ENEENN`) is `0`. -/
theorem nuDyck_eneenn_linearIntervals_card_four :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0, 0]) 4).card = 0 :=
  nuDyck_card_linearIntervals_eq_zero_of_gt _ (by rw [eastCount_eneenn]; decide)

/-- Complete linear-interval distribution `(16, 24, 16, 3, 0)` of `NuDyck ![1, 2, 0, 0]`. -/
theorem nuDyck_eneenn_linearIntervals_distribution :
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0, 0]) 0).card = 16 ∧
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0, 0]) 1).card = 24 ∧
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0, 0]) 2).card = 16 ∧
    (Order.linearIntervalsFinset (NuDyck ![1, 2, 0, 0]) 3).card = 3 ∧
    ∀ ℓ ≥ 4, (Order.linearIntervalsFinset (NuDyck ![1, 2, 0, 0]) ℓ).card = 0 :=
  ⟨nuDyck_eneenn_linearIntervals_card_zero, nuDyck_eneenn_linearIntervals_card_one,
    nuDyck_eneenn_linearIntervals_card_two, nuDyck_eneenn_linearIntervals_card_three,
    fun _ hℓ ↦ nuDyck_card_linearIntervals_eq_zero_of_gt _ (by rw [eastCount_eneenn]; omega)⟩

/-- Explicit witness of the three distinct linear intervals of length `3` in `NuDyck ![1, 2, 0, 0]`:
two left intervals `[(0, 3, 0, 0), (0, 0, 3, 0)]` and `[(0, 0, 3, 0), (0, 0, 0, 3)]`, and one
right interval `[(1, 0, 0, 2), (0, 0, 0, 3)]`. -/
theorem nuDyck_eneenn_three_chains_witness :
    let p0300 : NuDyck ![1, 2, 0, 0] :=
      ⟨⟨![0, 3, 0, 0],
        fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
        by decide⟩⟩
    let p0030 : NuDyck ![1, 2, 0, 0] :=
      ⟨⟨![0, 0, 3, 0],
        fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
        by decide⟩⟩
    let p1002 : NuDyck ![1, 2, 0, 0] :=
      ⟨⟨![1, 0, 0, 2],
        fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
        by decide⟩⟩
    p0300 ≠ p0030 ∧ p0300 ≠ p1002 ∧ p0030 ≠ p1002 ∧
    IsDyckLeftInterval p0300 p0030 3 ∧
    IsDyckLeftInterval p0030 (⊤ : NuDyck ![1, 2, 0, 0]) 3 ∧
    IsDyckRightInterval p1002 (⊤ : NuDyck ![1, 2, 0, 0]) 3 ∧
    Order.IsLinearInterval p0300 p0030 3 ∧
    Order.IsLinearInterval p0030 (⊤ : NuDyck ![1, 2, 0, 0]) 3 ∧
    Order.IsLinearInterval p1002 (⊤ : NuDyck ![1, 2, 0, 0]) 3 := by
  intro p0300 p0030 p1002
  have hl1 : IsDyckLeftInterval p0300 p0030 3 :=
    ⟨by decide, 1, by decide, NuPath.ext (funext fun i ↦ by fin_cases i <;> decide)⟩
  have hl2 : IsDyckLeftInterval p0030 (⊤ : NuDyck ![1, 2, 0, 0]) 3 := by
    refine ⟨by decide, 2, by decide, NuPath.ext (funext fun i ↦ ?_)⟩
    rw [NuDyck.path_top, NuPath.rowSteps_top, eastCount_eneenn]
    fin_cases i <;> decide
  have hr : IsDyckRightInterval p1002 (⊤ : NuDyck ![1, 2, 0, 0]) 3 := by
    refine ⟨by decide, 0, by decide, by decide, fun j hj1 hj2 ↦ ?_,
      NuPath.ext (funext fun i ↦ ?_)⟩
    · fin_cases j <;> [simp at hj1; decide; decide; simp at hj2]
    · rw [NuDyck.path_top, NuPath.rowSteps_top, eastCount_eneenn]
      fin_cases i <;> decide
  exact ⟨fun h ↦ by have := congrArg (fun x ↦ x.path.rowSteps 1) h; simp [p0300, p0030] at this,
    fun h ↦ by have := congrArg (fun x ↦ x.path.rowSteps 0) h; simp [p0300, p1002] at this,
    fun h ↦ by have := congrArg (fun x ↦ x.path.rowSteps 0) h; simp [p0030, p1002] at this,
    hl1, hl2, hr, hl1.isLinearInterval, hl2.isLinearInterval, hr.isLinearInterval⟩

/-! #### Benchmark Staircase Lattice $(NE)^3$ (`staircasePath 3`, 5 Elements) -/

private def StaircaseThreePoset : Type := Fin 5

private instance instDecidableEqStaircaseThreePoset : DecidableEq StaircaseThreePoset :=
  inferInstanceAs (DecidableEq (Fin 5))
private instance instFintypeStaircaseThreePoset : Fintype StaircaseThreePoset :=
  inferInstanceAs (Fintype (Fin 5))

private def staircaseThreeArea (i : Fin 5) (j : Fin 3) : ℕ :=
  match i.1, j.1 with
  | 1, 2 => 1 | 2, 1 => 1 | 3, 1 => 1 | 3, 2 => 1
  | 4, 1 => 1 | 4, 2 => 2 | _, _ => 0

private def staircaseThreeIdx (a1 a2 : ℕ) : ℕ := if a1 = 0 then a2 else 2 + a2

private lemma staircaseThreeIdx_eq (i : Fin 5) :
    staircaseThreeIdx (staircaseThreeArea i 1) (staircaseThreeArea i 2) = i.1 := by
  fin_cases i <;> rfl

private instance instPartialOrderStaircaseThreePoset : PartialOrder StaircaseThreePoset where
  le a b := staircaseThreeArea a 1 ≤ staircaseThreeArea b 1 ∧
    staircaseThreeArea a 2 ≤ staircaseThreeArea b 2
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  le_antisymm a b hab hba := by
    change Fin 5 at a b
    have hidx : staircaseThreeIdx (staircaseThreeArea a 1) (staircaseThreeArea a 2) =
        staircaseThreeIdx (staircaseThreeArea b 1) (staircaseThreeArea b 2) := by
      rw [le_antisymm hab.1 hba.1, le_antisymm hab.2 hba.2]
    rw [staircaseThreeIdx_eq, staircaseThreeIdx_eq] at hidx; exact Fin.ext hidx

private instance instDecidableLEStaircaseThreePoset : DecidableLE StaircaseThreePoset :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private def dyckAreaVecThreeToPoset (a : DyckAreaVec 3) : StaircaseThreePoset :=
  if a.1 1 = 0 then if a.1 2 = 0 then (0 : Fin 5) else (1 : Fin 5)
  else if a.1 2 = 0 then (2 : Fin 5) else if a.1 2 = 1 then (3 : Fin 5) else (4 : Fin 5)

private def dyckAreaVecThreeOfPoset (i : StaircaseThreePoset) : DyckAreaVec 3 :=
  DyckAreaVec.mk (staircaseThreeArea i) (by change Fin 5 at i; fin_cases i <;> decide)

private lemma staircaseThreeArea_toPoset (a : DyckAreaVec 3) :
    staircaseThreeArea (dyckAreaVecThreeToPoset a) = a.1 := by
  have h0 : a.1 0 = 0 := DyckAreaVec.val_zero a
  have h1 : a.1 1 ≤ 1 := a.le_index 1
  have h2 : a.1 2 ≤ 2 := a.le_index 2
  have hs : a.1 2 ≤ a.1 1 + 1 := a.step_le 1 (by decide)
  funext j
  rcases (show a.1 1 = 0 ∨ a.1 1 = 1 by omega) with ha1 | ha1
  · rcases (show a.1 2 = 0 ∨ a.1 2 = 1 by omega) with ha2 | ha2 <;>
      fin_cases j <;> simp [dyckAreaVecThreeToPoset, staircaseThreeArea, h0, ha1, ha2]
  · rcases (show a.1 2 = 0 ∨ a.1 2 = 1 ∨ a.1 2 = 2 by omega) with ha2 | ha2 | ha2 <;>
      fin_cases j <;> simp [dyckAreaVecThreeToPoset, staircaseThreeArea, h0, ha1, ha2]

private def staircaseThreeOrderIso : NuDyck (staircasePath 3) ≃o StaircaseThreePoset :=
  (nuDyckStaircaseOrderIso 3).trans
    { toFun := dyckAreaVecThreeToPoset
      invFun := dyckAreaVecThreeOfPoset
      left_inv a := DyckAreaVec.ext (congrFun (staircaseThreeArea_toPoset a))
      right_inv i := Fin.ext (by change Fin 5 at i; fin_cases i <;> rfl)
      map_rel_iff' {a b} := by
        change (staircaseThreeArea (dyckAreaVecThreeToPoset a) 1 ≤
            staircaseThreeArea (dyckAreaVecThreeToPoset b) 1 ∧
          staircaseThreeArea (dyckAreaVecThreeToPoset a) 2 ≤
            staircaseThreeArea (dyckAreaVecThreeToPoset b) 2) ↔ a ≤ b
        rw [staircaseThreeArea_toPoset a, staircaseThreeArea_toPoset b, DyckAreaVec.le_def]
        refine ⟨fun ⟨h1, h2⟩ j ↦ ?_, fun h ↦ ⟨h 1, h 2⟩⟩
        fin_cases j <;> [simp; exact h1; exact h2] }

/-- Exact cardinality and linear-interval distribution `(5, 5, 2, 0)` of the classical staircase
Dyck lattice `NuDyck (staircasePath 3)` ($(NE)^3$). -/
theorem nuDyck_staircase_three_linearIntervals_distribution :
    Fintype.card (NuDyck (staircasePath 3)) = 5 ∧
    (Order.linearIntervalsFinset (NuDyck (staircasePath 3)) 0).card = 5 ∧
    (Order.linearIntervalsFinset (NuDyck (staircasePath 3)) 1).card = 5 ∧
    (Order.linearIntervalsFinset (NuDyck (staircasePath 3)) 2).card = 2 ∧
    ∀ ℓ ≥ 3, (Order.linearIntervalsFinset (NuDyck (staircasePath 3)) ℓ).card = 0 := by
  refine ⟨by rw [card_nuDyck_staircasePath, catalan_eq_centralBinom_div]; decide,
    ?_, ?_, ?_, fun ℓ hℓ ↦ ?_⟩
  · rw [OrderIso.card_linearIntervals_eq staircaseThreeOrderIso 0]; decide
  · rw [OrderIso.card_linearIntervals_eq staircaseThreeOrderIso 1]; decide
  · rw [OrderIso.card_linearIntervals_eq staircaseThreeOrderIso 2]; decide
  · rcases eq_or_lt_of_le hℓ with rfl | hgt
    · rw [OrderIso.card_linearIntervals_eq staircaseThreeOrderIso 3]; decide
    · exact nuDyck_card_linearIntervals_eq_zero_of_gt _ (by rw [eastCount_staircasePath]; omega)

/-- Small-size staircase checks for `n = 0, 1, 2, 3`: concrete row-step vectors `![0]`, `![0, 1]`,
`![0, 1, 1, 1]` and Catalan cardinalities `(1, 1, 2, 5)`. -/
theorem staircasePath_small_benchmarks :
    staircasePath 0 = ![0] ∧ staircasePath 1 = ![0, 1] ∧ staircasePath 3 = ![0, 1, 1, 1] ∧
    Fintype.card (NuDyck (staircasePath 0)) = 1 ∧
    Fintype.card (NuDyck (staircasePath 1)) = 1 ∧
    Fintype.card (NuDyck (staircasePath 2)) = 2 ∧
    Fintype.card (NuDyck (staircasePath 3)) = 5 := by
  refine ⟨funext fun i ↦ by fin_cases i; decide,
    funext fun i ↦ by fin_cases i <;> decide,
    funext fun i ↦ by fin_cases i <;> decide, ?_, ?_, ?_, ?_⟩ <;>
    (rw [card_nuDyck_staircasePath, catalan_eq_centralBinom_div]; decide)

/-- Positive witness of the two linear intervals of length `2` in `NuDyck (staircasePath 3)`:
one left interval `[(0, 0, 2, 1), ⊤]` and one right interval `[(0, 1, 0, 2), ⊤]`. -/
theorem nuDyck_staircase_three_chains_witness :
    let pLeft : NuDyck (staircasePath 3) :=
      ⟨⟨![0, 0, 2, 1],
        fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, prefixSum_staircasePath]; decide),
        by decide⟩⟩
    let pRight : NuDyck (staircasePath 3) :=
      ⟨⟨![0, 1, 0, 2],
        fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, prefixSum_staircasePath]; decide),
        by decide⟩⟩
    IsDyckLeftInterval pLeft (⊤ : NuDyck (staircasePath 3)) 2 ∧
    IsDyckRightInterval pRight (⊤ : NuDyck (staircasePath 3)) 2 ∧
    Order.IsLinearInterval pLeft (⊤ : NuDyck (staircasePath 3)) 2 ∧
    Order.IsLinearInterval pRight (⊤ : NuDyck (staircasePath 3)) 2 := by
  intro pLeft pRight
  have hl : IsDyckLeftInterval pLeft (⊤ : NuDyck (staircasePath 3)) 2 := by
    refine ⟨by decide, 2, by decide, NuPath.ext (funext fun i ↦ ?_)⟩
    rw [NuDyck.path_top, NuPath.rowSteps_top, eastCount_staircasePath]; fin_cases i <;> decide
  have hr : IsDyckRightInterval pRight (⊤ : NuDyck (staircasePath 3)) 2 := by
    refine ⟨by decide, 1, by decide, by decide,
      fun j hj1 hj2 ↦ by fin_cases j <;> [simp at hj1; simp at hj1; decide; simp at hj2],
      NuPath.ext (funext fun i ↦ ?_)⟩
    rw [NuDyck.path_top, NuPath.rowSteps_top, eastCount_staircasePath]; fin_cases i <;> decide
  exact ⟨hl, hr, hl.isLinearInterval, hr.isLinearInterval⟩

/-- Non-linearity witness in `NuDyck (staircasePath 3)`: the four-element diamond interval
`[⊥, (0, 0, 1, 2)]` has rank `2` (`4` elements) yet is not linear for any `ℓ` because its two
coatoms `(0, 1, 0, 2)` and `(0, 0, 2, 1)` are incomparable. -/
theorem nuDyck_staircase_three_diamond_not_linear (ℓ : ℕ) :
    let y : NuDyck (staircasePath 3) :=
      (nuDyckStaircaseOrderIso 3).symm (DyckAreaVec.mk ![0, 1, 1] (by decide))
    ⊥ < y ∧ ¬ Order.IsLinearInterval (⊥ : NuDyck (staircasePath 3)) y ℓ := by
  intro y
  let ay : DyckAreaVec 3 := DyckAreaVec.mk ![0, 1, 1] (by decide)
  let a1 : DyckAreaVec 3 := DyckAreaVec.mk ![0, 0, 1] (by decide)
  let a2 : DyckAreaVec 3 := DyckAreaVec.mk ![0, 1, 0] (by decide)
  have hbot : nuDyckStaircaseOrderIso 3 (⊥ : NuDyck (staircasePath 3)) = ⊥ :=
    OrderIso.map_bot (nuDyckStaircaseOrderIso 3)
  have hy : nuDyckStaircaseOrderIso 3 y = ay :=
    (nuDyckStaircaseOrderIso 3).apply_symm_apply ay
  have hlt_a : (⊥ : DyckAreaVec 3) < ay :=
    lt_of_le_of_ne bot_le fun h ↦ by
      have h1 := congrArg (fun u : DyckAreaVec 3 ↦ u.1 1) h; simp [ay] at h1
  refine ⟨by rwa [← (nuDyckStaircaseOrderIso 3).lt_iff_lt, hbot, hy], ?_⟩
  rw [← (nuDyckStaircaseOrderIso 3).isLinearInterval_iff _ _ ℓ, hbot, hy]
  intro hlin
  have hm1 : a1 ∈ Set.Icc (⊥ : DyckAreaVec 3) ay := ⟨bot_le, by decide⟩
  have hm2 : a2 ∈ Set.Icc (⊥ : DyckAreaVec 3) ay := ⟨bot_le, by decide⟩
  have htot := hlin.isChain.total hm1 hm2
  revert htot; decide

end PaperBenchmarks

end Papers.arxiv_2305_02250
