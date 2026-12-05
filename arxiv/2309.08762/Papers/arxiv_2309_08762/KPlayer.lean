module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Explicit Expressions for Moments of the Duration of a 3-Player Gambler's Ruin",
   arXiv:2309.08762 (arXiv:2309.08762v1), https://arxiv.org/abs/2309.08762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2309_08762.ThreePlayerChain

import TauCeti.Probability.Kernel.Composition.Power

/-!
# K-Player Fair Gambler's Ruin Until One Survivor and Sheldon Ross's Formula

This module formalizes the `k`-player fair gambler's ruin Markov chain `kPlayerKernel` on
`Fin k → ℕ` stopped when at most one player retains positive capital (`kOneSurvivor k`) in
`arXiv:2309.08762v1`, establishing almost-sure termination, finite-slice regularity,
binomial-moment recurrences, Poisson uniqueness, Sheldon Ross's exact expected-duration formula
`E[D(A)] = ∑_{1 ≤ i < j ≤ k} A_i A_j`, and the interior coupling with `threePlayerKernel` when
`k = 3`.

## Main declarations

* `Papers.arxiv_2309_08762.kOneSurvivor`, `Papers.arxiv_2309_08762.kActivePairs`,
  `Papers.arxiv_2309_08762.kTransfer`, `Papers.arxiv_2309_08762.kPlayerKernel`,
  `Papers.arxiv_2309_08762.kPlayerDuration`, `Papers.arxiv_2309_08762.kPlayerBinomMoment`,
  `Papers.arxiv_2309_08762.kPlayerRawMoment`: `k`-player chain, duration, and moments.
* `Papers.arxiv_2309_08762.KSlice`, `Papers.arxiv_2309_08762.kSliceVal`,
  `Papers.arxiv_2309_08762.kSliceKernel`, `Papers.arxiv_2309_08762.kSlice_reach_boundary`,
  `Papers.arxiv_2309_08762.kPlayer_ae_ruinTime_ne_top`,
  `Papers.arxiv_2309_08762.kPlayer_memLp`,
  `Papers.arxiv_2309_08762.kPlayer_binomMoment_step`,
  `Papers.arxiv_2309_08762.kPlayer_poisson_unique`: finite-slice regularity and uniqueness.
* `Papers.arxiv_2309_08762.kPlayer_expectation_eq`: Sheldon Ross's formula.
* `Papers.arxiv_2309_08762.kPlayerKernel_three_eq_threePlayerKernel_of_interior`: interior
  coupling between `kPlayerKernel 3` and `threePlayerKernel`.

## Source correspondence

* `main.tex` lines 339–346, 415–423 (`k`-player gambler's ruin
  until one player survives and Sheldon Ross's expectation formula).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2309_08762

section KPlayerChain

/-- Absorbing boundary for the `k`-player gambler's ruin until at most one player has positive
capital. -/
def kOneSurvivor (k : ℕ) : Set (Fin k → ℕ) :=
  {A | (Finset.univ.filter fun i : Fin k ↦ 0 < A i).card ≤ 1}

/-- Definitional unfolding of `kOneSurvivor`. -/
theorem kOneSurvivor_def (k : ℕ) :
    kOneSurvivor k = {A | (Finset.univ.filter fun i : Fin k ↦ 0 < A i).card ≤ 1} := (rfl)

/-- Membership equivalence for `kOneSurvivor`. -/
@[simp, grind =]
theorem mem_kOneSurvivor_iff {k : ℕ} {A : Fin k → ℕ} :
    A ∈ kOneSurvivor k ↔ (Finset.univ.filter fun i : Fin k ↦ 0 < A i).card ≤ 1 := by
  rw [kOneSurvivor_def, Set.mem_ofPred_eq]

/-- Measurability of `kOneSurvivor k`. -/
theorem measurableSet_kOneSurvivor (k : ℕ) : MeasurableSet (kOneSurvivor k) :=
  MeasurableSet.of_discrete

/-- Ordered pairs `(i, j)` of distinct active players (`0 < A i` and `0 < A j`). -/
def kActivePairs (k : ℕ) (A : Fin k → ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ 0 < A p.1 ∧ 0 < A p.2

/-- Definitional unfolding of `kActivePairs`. -/
theorem kActivePairs_def (k : ℕ) (A : Fin k → ℕ) :
    kActivePairs k A = Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ 0 < A p.1 ∧ 0 < A p.2 := (rfl)

/-- Membership equivalence for `kActivePairs`. -/
@[simp, grind =]
theorem mem_kActivePairs_iff {k : ℕ} {A : Fin k → ℕ} {p : Fin k × Fin k} :
    p ∈ kActivePairs k A ↔ p.1 ≠ p.2 ∧ 0 < A p.1 ∧ 0 < A p.2 := by
  simp only [kActivePairs_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Outside `kOneSurvivor k`, there is at least one active ordered pair. -/
theorem kActivePairs_nonempty_of_notMem {k : ℕ} {A : Fin k → ℕ} (hA : A ∉ kOneSurvivor k) :
    (kActivePairs k A).Nonempty := by
  rw [mem_kOneSurvivor_iff, not_le] at hA
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hA
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact ⟨(i, j), mem_kActivePairs_iff.mpr ⟨hij, hi, hj⟩⟩

/-- Transfer one dollar from player `i` to player `j`. -/
def kTransfer {k : ℕ} (A : Fin k → ℕ) (i j : Fin k) : Fin k → ℕ :=
  Function.update (Function.update A i (A i - 1)) j (A j + 1)

/-- Definitional unfolding of `kTransfer`. -/
theorem kTransfer_def {k : ℕ} (A : Fin k → ℕ) (i j : Fin k) :
    kTransfer A i j = Function.update (Function.update A i (A i - 1)) j (A j + 1) := (rfl)

@[simp]
theorem kTransfer_apply_left {k : ℕ} (A : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) :
    kTransfer A i j i = A i - 1 := by
  rw [kTransfer_def, Function.update_of_ne hij, Function.update_self]

@[simp]
theorem kTransfer_apply_right {k : ℕ} (A : Fin k → ℕ) (i j : Fin k) :
    kTransfer A i j j = A j + 1 := by
  rw [kTransfer_def, Function.update_self]

@[simp]
theorem kTransfer_apply_of_ne {k : ℕ} (A : Fin k → ℕ) {i j l : Fin k}
    (hli : l ≠ i) (hlj : l ≠ j) :
    kTransfer A i j l = A l := by
  rw [kTransfer_def, Function.update_of_ne hlj, Function.update_of_ne hli]

/-- Transferring one dollar between distinct players (`0 < A i`) preserves total capital. -/
theorem sum_kTransfer_eq {k : ℕ} (A : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) (hi : 0 < A i) :
    ∑ l : Fin k, kTransfer A i j l = ∑ l : Fin k, A l := by
  have hi_er : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase Finset.univ (kTransfer A i j) (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) (kTransfer A i j) hi_er,
    ← Finset.add_sum_erase Finset.univ A (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) A hi_er]
  have hrest : ∑ l ∈ (Finset.univ.erase j).erase i, kTransfer A i j l =
      ∑ l ∈ (Finset.univ.erase j).erase i, A l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hl
    exact kTransfer_apply_of_ne A hl.1 hl.2.1
  rw [kTransfer_apply_right, kTransfer_apply_left A hij, hrest]
  omega

/-- Canonical Markov transition kernel on `Fin k → ℕ` for the `k`-player fair gambler's ruin
stopped when at most one player survives. -/
def kPlayerKernel (k : ℕ) : Kernel (Fin k → ℕ) (Fin k → ℕ) :=
  Kernel.ofFunOfCountable fun A ↦
    if (Finset.univ.filter fun i : Fin k ↦ 0 < A i).card ≤ 1 then Measure.dirac A
    else ((kActivePairs k A).card : ℝ≥0∞)⁻¹ •
      ∑ p ∈ kActivePairs k A, Measure.dirac (kTransfer A p.1 p.2)

/-- Pointwise evaluation formula for `kPlayerKernel`. -/
theorem kPlayerKernel_apply (k : ℕ) (A : Fin k → ℕ) :
    kPlayerKernel k A =
      if (Finset.univ.filter fun i : Fin k ↦ 0 < A i).card ≤ 1 then Measure.dirac A
      else ((kActivePairs k A).card : ℝ≥0∞)⁻¹ •
        ∑ p ∈ kActivePairs k A, Measure.dirac (kTransfer A p.1 p.2) := (rfl)

private lemma measure_finset_sum_dirac_univ {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → α) :
    (∑ i ∈ s, Measure.dirac (f i)) Set.univ = (s.card : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      ih, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]

/-- `kPlayerKernel k` is a Markov transition kernel. -/
instance instIsMarkovKernelKPlayerKernel (k : ℕ) : IsMarkovKernel (kPlayerKernel k) := by
  refine ⟨fun A ↦ ⟨?_⟩⟩
  rw [kPlayerKernel_apply]; split_ifs with hA
  · simp
  · rw [smul_apply, smul_eq_mul, measure_finset_sum_dirac_univ]
    have hnot : A ∉ kOneSurvivor k := by rwa [mem_kOneSurvivor_iff]
    have hpos : (kActivePairs k A).card ≠ 0 := (kActivePairs_nonempty_of_notMem hnot).card_ne_zero
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _)

/-- On the boundary `A ∈ kOneSurvivor k`, `kPlayerKernel k` stays put at `A`. -/
@[simp]
theorem kPlayerKernel_apply_of_mem {k : ℕ} {A : Fin k → ℕ} (hA : A ∈ kOneSurvivor k) :
    kPlayerKernel k A = Measure.dirac A := by
  have hmem := mem_kOneSurvivor_iff.mp hA
  simp only [kPlayerKernel_apply, hmem, ↓reduceIte]

/-- Outside `kOneSurvivor k`, `kPlayerKernel k` chooses an active ordered pair uniformly. -/
theorem kPlayerKernel_apply_of_notMem {k : ℕ} {A : Fin k → ℕ} (hA : A ∉ kOneSurvivor k) :
    kPlayerKernel k A =
      ((kActivePairs k A).card : ℝ≥0∞)⁻¹ •
        ∑ p ∈ kActivePairs k A, Measure.dirac (kTransfer A p.1 p.2) := by
  have hnot := mem_kOneSurvivor_iff.not.mp hA
  simp only [kPlayerKernel_apply, hnot, ↓reduceIte]

private lemma integrable_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) (s : Finset ι) (g : ι → α) :
    Integrable f (∑ i ∈ s, Measure.dirac (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (integrable_dirac (by simp)).add_measure ih

private lemma integral_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) (s : Finset ι) (g : ι → α) :
    (∫ y, f y ∂(∑ i ∈ s, Measure.dirac (g i))) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,
      integral_add_measure (integrable_dirac (by simp)) (integrable_finset_sum_dirac f s g),
      integral_dirac, ih, Finset.sum_insert ha]

/-- Every real-valued function `f : (Fin k → ℕ) → ℝ` integrates against `kPlayerKernel k A`
outside `kOneSurvivor k` to the average over `kActivePairs k A`. -/
theorem integral_kPlayerKernel_of_notMem {k : ℕ} (f : (Fin k → ℕ) → ℝ) {A : Fin k → ℕ}
    (hA : A ∉ kOneSurvivor k) :
    ∫ B, f B ∂kPlayerKernel k A =
      ((kActivePairs k A).card : ℝ)⁻¹ * ∑ p ∈ kActivePairs k A, f (kTransfer A p.1 p.2) := by
  rw [kPlayerKernel_apply_of_notMem hA, integral_smul_measure,
    integral_finset_sum_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The `k`-player ruin duration random variable `D(ω) : ℕ`. -/
def kPlayerDuration (k : ℕ) (ω : ℕ → (Fin k → ℕ)) : ℕ :=
  ruinDuration (kOneSurvivor k) ω

/-- Definitional unfolding of `kPlayerDuration`. -/
theorem kPlayerDuration_def (k : ℕ) (ω : ℕ → (Fin k → ℕ)) :
    kPlayerDuration k ω = ruinDuration (kOneSurvivor k) ω := (rfl)

/-- Binomial moment `f_i(A) = E[choose D(A) i]` for the `k`-player gambler's ruin. -/
def kPlayerBinomMoment (k : ℕ) (A : Fin k → ℕ) (i : ℕ) : ℝ :=
  binomMoment (kPlayerKernel k) (kOneSurvivor k) A i

/-- Definitional unfolding of `kPlayerBinomMoment`. -/
theorem kPlayerBinomMoment_def (k : ℕ) (A : Fin k → ℕ) (i : ℕ) :
    kPlayerBinomMoment k A i = binomMoment (kPlayerKernel k) (kOneSurvivor k) A i := (rfl)

/-- Zeroth `k`-player binomial moment is `1`. -/
@[simp, grind =]
theorem kPlayerBinomMoment_zero (k : ℕ) (A : Fin k → ℕ) : kPlayerBinomMoment k A 0 = 1 :=
  binomMoment_zero (kPlayerKernel k) (kOneSurvivor k) A

/-- Positive `k`-player binomial moments vanish when at most one player has positive capital. -/
theorem kPlayerBinomMoment_of_boundary {k : ℕ} {A : Fin k → ℕ} (hA : A ∈ kOneSurvivor k)
    {i : ℕ} (hi : 0 < i) : kPlayerBinomMoment k A i = 0 :=
  binomMoment_eq_zero_of_mem (kPlayerKernel k) (measurableSet_kOneSurvivor k) hA hi

/-- Raw `i`-th moment `E[D(A)^i]` for the `k`-player gambler's ruin. -/
def kPlayerRawMoment (k : ℕ) (A : Fin k → ℕ) (i : ℕ) : ℝ :=
  moment (fun ω ↦ (kPlayerDuration k ω : ℝ)) i
    (markovChainLaw (Measure.dirac A) (kPlayerKernel k))

/-- Definitional unfolding of `kPlayerRawMoment`. -/
theorem kPlayerRawMoment_def (k : ℕ) (A : Fin k → ℕ) (i : ℕ) :
    kPlayerRawMoment k A i =
      moment (fun ω ↦ (kPlayerDuration k ω : ℝ)) i
        (markovChainLaw (Measure.dirac A) (kPlayerKernel k)) := (rfl)

/-- Finite fixed-total-capital slice `{A : Fin k → Fin (M + 1) // ∑ i, (A i).1 = M}` for the
`k`-player gambler's ruin chain. -/
abbrev KSlice (k M : ℕ) : Type :=
  {A : Fin k → Fin (M + 1) // ∑ i : Fin k, (A i).1 = M}

/-- Embed a slice state `x : KSlice k M` into `Fin k → ℕ`. -/
def kSliceVal (k M : ℕ) (x : KSlice k M) : Fin k → ℕ := fun i ↦ (x.1 i).1

/-- Definitional unfolding of `kSliceVal`. -/
theorem kSliceVal_def (k M : ℕ) (x : KSlice k M) :
    kSliceVal k M x = fun i ↦ (x.1 i).1 := (rfl)

private def kSliceTransfer {k M : ℕ} (x : KSlice k M) (i j : Fin k) (hij : i ≠ j)
    (hi : 0 < (x.1 i).1) : KSlice k M :=
  ⟨fun l ↦ ⟨kTransfer (kSliceVal k M x) i j l, by
    have hle : (x.1 i).1 + (x.1 j).1 ≤ M := by
      have hi_er : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      have hdecomp := Finset.add_sum_erase Finset.univ (fun r : Fin k ↦ (x.1 r).1)
        (Finset.mem_univ j)
      have hdecomp2 := Finset.add_sum_erase (Finset.univ.erase j) (fun r : Fin k ↦ (x.1 r).1) hi_er
      have hsum : ∑ r : Fin k, (x.1 r).1 = M := x.2
      omega
    by_cases hlj : l = j
    · rw [hlj, kTransfer_apply_right, kSliceVal_def]
      change (x.1 j).1 + 1 < M + 1
      omega
    · by_cases hli : l = i
      · rw [hli, kTransfer_apply_left _ hij, kSliceVal_def]
        exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (x.1 i).2
      · rw [kTransfer_apply_of_ne _ hli hlj, kSliceVal_def]; exact (x.1 l).2⟩,
   by
    change ∑ l : Fin k, kTransfer (kSliceVal k M x) i j l = M
    rw [sum_kTransfer_eq _ hij hi]
    exact x.2⟩

private def kSliceFun (k M : ℕ) (x : KSlice k M) : Measure (KSlice k M) :=
  if (Finset.univ.filter fun i : Fin k ↦ 0 < (x.1 i).1).card ≤ 1 then Measure.dirac x
  else ((kActivePairs k (kSliceVal k M x)).card : ℝ≥0∞)⁻¹ •
    ∑ p ∈ (kActivePairs k (kSliceVal k M x)).attach,
      Measure.dirac (kSliceTransfer x p.1.1 p.1.2
        (mem_kActivePairs_iff.mp p.2).1 (mem_kActivePairs_iff.mp p.2).2.1)

/-- Restricted finite-slice Markov transition kernel on `KSlice k M`. -/
def kSliceKernel (k M : ℕ) : Kernel (KSlice k M) (KSlice k M) :=
  Kernel.ofFunOfCountable (kSliceFun k M)

private theorem kSliceKernel_apply (k M : ℕ) (x : KSlice k M) :
    kSliceKernel k M x = kSliceFun k M x := (rfl)

/-- `kSliceKernel k M` is a Markov transition kernel on the finite slice `KSlice k M`. -/
instance instIsMarkovKernelKSliceKernel (k M : ℕ) : IsMarkovKernel (kSliceKernel k M) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [kSliceKernel_apply]; dsimp only [kSliceFun]; split_ifs with hmem
  · simp
  · rw [smul_apply, smul_eq_mul, measure_finset_sum_dirac_univ, Finset.card_attach]
    have hnot : kSliceVal k M x ∉ kOneSurvivor k := by
      simpa only [mem_kOneSurvivor_iff, kSliceVal_def] using hmem
    have hpos : (kActivePairs k (kSliceVal k M x)).card ≠ 0 :=
      (kActivePairs_nonempty_of_notMem hnot).card_ne_zero
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _)

private lemma measure_map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β} (hg : Measurable g) (s : Finset ι) (μ : ι → Measure α) :
    (∑ i ∈ s, μ i).map g = ∑ i ∈ s, (μ i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.map_add _ _ hg, ih, Finset.sum_insert ha]

private lemma kSliceKernel_map_val (k M : ℕ) (x : KSlice k M) :
    (kSliceKernel k M x).map (kSliceVal k M) = kPlayerKernel k (kSliceVal k M x) := by
  rw [kSliceKernel_apply, kPlayerKernel_apply]; dsimp only [kSliceFun]
  have hm : Measurable (kSliceVal k M) := measurable_of_countable _
  have hcond : (Finset.univ.filter fun i : Fin k ↦ 0 < (x.1 i).1).card =
      (Finset.univ.filter fun i : Fin k ↦ 0 < kSliceVal k M x i).card := rfl
  rw [hcond]; split_ifs with hmem
  · exact Measure.map_dirac' hm x
  · rw [Measure.map_smul _ hm.aemeasurable, measure_map_finset_sum hm]
    congr 1
    calc ∑ p ∈ (kActivePairs k (kSliceVal k M x)).attach,
          (Measure.dirac (kSliceTransfer x p.1.1 p.1.2 _ _)).map (kSliceVal k M)
        = ∑ p ∈ (kActivePairs k (kSliceVal k M x)).attach,
            Measure.dirac (kTransfer (kSliceVal k M x) p.1.1 p.1.2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Measure.map_dirac' hm]
          rfl
      _ = ∑ p ∈ kActivePairs k (kSliceVal k M x),
            Measure.dirac (kTransfer (kSliceVal k M x) p.1 p.2) := by
          exact Finset.sum_attach (kActivePairs k (kSliceVal k M x))
            fun p ↦ Measure.dirac (kTransfer (kSliceVal k M x) p.1 p.2)

/-- Every finite-slice state `x : KSlice k M` reaches the one-survivor boundary with positive
probability in finitely many steps of `kSliceKernel k M`. -/
theorem kSlice_reach_boundary (k M : ℕ) (x : KSlice k M) :
    ∃ n : ℕ, 0 < (kSliceKernel k M ^ n) x (kSliceVal k M ⁻¹' kOneSurvivor k) := by
  have hdec : ∀ (d : ℕ) (z : KSlice k M),
      M - Finset.univ.sup (fun i : Fin k ↦ (z.1 i).1) = d →
      ∃ n : ℕ, 0 < (kSliceKernel k M ^ n) z (kSliceVal k M ⁻¹' kOneSurvivor k) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro z hd
      by_cases hmem : kSliceVal k M z ∈ kOneSurvivor k
      · refine ⟨0, ?_⟩
        rw [pow_zero, Kernel.one_def, Kernel.id_apply,
          Measure.dirac_apply' _ MeasurableSet.of_discrete]
        simp [hmem]
      · set act : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ 0 < (z.1 i).1
        have hact_gt : 1 < act.card := by
          simpa only [mem_kOneSurvivor_iff, kSliceVal_def, not_le] using hmem
        have hact_ne : act.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨iMax, hiMax_mem, hiMax_eq⟩ := Finset.exists_mem_eq_sup' hact_ne (fun i ↦ (z.1 i).1)
        have hiMax_pos : 0 < (z.1 iMax).1 := (Finset.mem_filter.mp hiMax_mem).2
        have hle_max : ∀ l : Fin k, (z.1 l).1 ≤ (z.1 iMax).1 := fun l ↦ by
          by_cases hl : l ∈ act
          · rw [← hiMax_eq]; exact Finset.le_sup' (fun i ↦ (z.1 i).1) hl
          · have hl0 : (z.1 l).1 = 0 := by
              simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                Nat.le_zero] at hl
              exact hl
            omega
        have hsup_eq : Finset.univ.sup (fun i : Fin k ↦ (z.1 i).1) = (z.1 iMax).1 := by
          apply le_antisymm
          · exact Finset.sup_le (f := fun i : Fin k ↦ (z.1 i).1) fun l _ ↦ hle_max l
          · exact Finset.le_sup (f := fun i : Fin k ↦ (z.1 i).1) (Finset.mem_univ iMax)
        have herase_ne : (act.erase iMax).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hiMax_mem]
          omega
        obtain ⟨j, hj_mem⟩ := herase_ne
        have hj_ne : j ≠ iMax := (Finset.mem_erase.mp hj_mem).1
        have hj_pos : 0 < (z.1 j).1 :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp hj_mem).2).2
        let z' : KSlice k M := kSliceTransfer z j iMax hj_ne hj_pos
        have hmax_lt : (z.1 iMax).1 < M := by
          have hj_er : j ∈ Finset.univ.erase iMax :=
            Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩
          have hsum_z : ∑ r : Fin k, (z.1 r).1 = M := z.2
          have hd1 := Finset.add_sum_erase Finset.univ (fun r : Fin k ↦ (z.1 r).1)
            (Finset.mem_univ iMax)
          have hd2 := Finset.add_sum_erase (Finset.univ.erase iMax) (fun r : Fin k ↦ (z.1 r).1)
            hj_er
          omega
        have hz'_max : (z.1 iMax).1 + 1 ≤ Finset.univ.sup (fun i : Fin k ↦ (z'.1 i).1) := by
          have h1 : (z'.1 iMax).1 = (z.1 iMax).1 + 1 := by
            change kTransfer (kSliceVal k M z) j iMax iMax = (z.1 iMax).1 + 1
            rw [kTransfer_apply_right, kSliceVal_def]
          rw [← h1]
          exact Finset.le_sup (f := fun i : Fin k ↦ (z'.1 i).1) (Finset.mem_univ iMax)
        have hd_lt : M - Finset.univ.sup (fun i : Fin k ↦ (z'.1 i).1) < d := by
          rw [← hd, hsup_eq]; omega
        obtain ⟨n, hn⟩ := ih (M - Finset.univ.sup (fun i : Fin k ↦ (z'.1 i).1)) hd_lt z' rfl
        refine ⟨1 + n, Kernel.pow_add_apply_pos (y := z') ?_ hn⟩
        rw [pow_one, kSliceKernel_apply]; dsimp only [kSliceFun]
        have hcond : ¬(Finset.univ.filter fun i : Fin k ↦ 0 < (z.1 i).1).card ≤ 1 := by
          simpa only [mem_kOneSurvivor_iff, kSliceVal_def] using hmem
        simp only [hcond, ↓reduceIte, smul_apply, smul_eq_mul]
        refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) ?_
        have hp_pair : (j, iMax) ∈ kActivePairs k (kSliceVal k M z) :=
          mem_kActivePairs_iff.mpr ⟨hj_ne, hj_pos, hiMax_pos⟩
        have hmem_att : (⟨(j, iMax), hp_pair⟩ :
            {x // x ∈ kActivePairs k (kSliceVal k M z)}) ∈
            (kActivePairs k (kSliceVal k M z)).attach := Finset.mem_attach _ _
        have hsum_ge : (1 : ℝ≥0∞) ≤ (∑ p ∈ (kActivePairs k (kSliceVal k M z)).attach,
            Measure.dirac (kSliceTransfer z p.1.1 p.1.2
              (mem_kActivePairs_iff.mp p.2).1 (mem_kActivePairs_iff.mp p.2).2.1)) {z'} := by
          have hle := Finset.single_le_sum (f := fun p :
              {x // x ∈ kActivePairs k (kSliceVal k M z)} ↦
              (Measure.dirac (kSliceTransfer z p.1.1 p.1.2
                (mem_kActivePairs_iff.mp p.2).1 (mem_kActivePairs_iff.mp p.2).2.1) :
                Measure (KSlice k M)) {z'})
            (fun _ _ ↦ zero_le) hmem_att
          have heq1 : (Measure.dirac (kSliceTransfer z j iMax hj_ne hj_pos) :
              Measure (KSlice k M)) {z'} = 1 := by simp [z']
          have hfin_sum : (∑ p ∈ (kActivePairs k (kSliceVal k M z)).attach,
              Measure.dirac (kSliceTransfer z p.1.1 p.1.2
                (mem_kActivePairs_iff.mp p.2).1 (mem_kActivePairs_iff.mp p.2).2.1)) {z'} =
              ∑ p ∈ (kActivePairs k (kSliceVal k M z)).attach,
                (Measure.dirac (kSliceTransfer z p.1.1 p.1.2
                  (mem_kActivePairs_iff.mp p.2).1 (mem_kActivePairs_iff.mp p.2).2.1) :
                  Measure (KSlice k M)) {z'} := by
            classical
            clear hle heq1 hn hd_lt ih
            induction (kActivePairs k (kSliceVal k M z)).attach using Finset.induction_on with
            | empty => simp
            | @insert a s ha ihs =>
              rw [Finset.sum_insert ha, add_apply, ihs, Finset.sum_insert ha]
          rw [hfin_sum]
          exact heq1.symm.le.trans hle
        exact (zero_lt_one.trans_le hsum_ge).ne'
  exact hdec (M - Finset.univ.sup (fun i : Fin k ↦ (x.1 i).1)) x rfl

private def mkKSlice (k : ℕ) (A : Fin k → ℕ) : KSlice k (∑ i : Fin k, A i) :=
  ⟨fun i ↦ ⟨A i, Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i))⟩, rfl⟩

private lemma kSliceVal_mkKSlice (k : ℕ) (A : Fin k → ℕ) :
    kSliceVal k (∑ i : Fin k, A i) (mkKSlice k A) = A := rfl

/-- Almost-sure finiteness of the `k`-player gambler's ruin stopping time from every starting
capital configuration `A`. -/
theorem kPlayer_ae_ruinTime_ne_top (k : ℕ) (A : Fin k → ℕ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac A) (kPlayerKernel k),
      ruinTime (kOneSurvivor k) ω ≠ ⊤ := by
  have h := (finite_slice_moments_api (kSliceKernel k (∑ i, A i)) (kPlayerKernel k)
    (kSliceKernel_map_val k (∑ i, A i)) (measurableSet_kOneSurvivor k)
    (kSlice_reach_boundary k (∑ i, A i))).1 (mkKSlice k A)
  rwa [kSliceVal_mkKSlice] at h

/-- All polynomial powers `D^p` are integrable for the `k`-player ruin duration at every `A`. -/
theorem kPlayer_memLp (k : ℕ) (A : Fin k → ℕ) (p : ℕ) :
    MemLp (fun ω ↦ (kPlayerDuration k ω : ℝ)) p
      (markovChainLaw (Measure.dirac A) (kPlayerKernel k)) := by
  have h := (finite_slice_moments_api (kSliceKernel k (∑ i, A i)) (kPlayerKernel k)
    (kSliceKernel_map_val k (∑ i, A i)) (measurableSet_kOneSurvivor k)
    (kSlice_reach_boundary k (∑ i, A i))).2.2.1 (mkKSlice k A) p
  rw [kSliceVal_mkKSlice] at h
  simpa only [kPlayerDuration_def] using h

/-- **K-player binomial-moment recurrence**: for `A ∉ kOneSurvivor k` and `0 < i`,
`f_i(A)` is the average of `f_i + f_{i-1}` over `kActivePairs k A`. -/
theorem kPlayer_binomMoment_step {k : ℕ} {A : Fin k → ℕ} (hA : A ∉ kOneSurvivor k)
    {i : ℕ} (hi : 0 < i) :
    kPlayerBinomMoment k A i =
      ((kActivePairs k A).card : ℝ)⁻¹ *
          ∑ p ∈ kActivePairs k A, kPlayerBinomMoment k (kTransfer A p.1 p.2) i +
        ((kActivePairs k A).card : ℝ)⁻¹ *
          ∑ p ∈ kActivePairs k A, kPlayerBinomMoment k (kTransfer A p.1 p.2) (i - 1) := by
  have h := finite_slice_binomMoment_step (kSliceKernel k (∑ r, A r)) (kPlayerKernel k)
    (kSliceKernel_map_val k (∑ r, A r)) (measurableSet_kOneSurvivor k)
    (kSlice_reach_boundary k (∑ r, A r)) (x := mkKSlice k A)
    (by rwa [kSliceVal_mkKSlice]) hi
  rw [kSliceVal_mkKSlice] at h
  rw [kPlayerBinomMoment_def, h,
    integral_kPlayerKernel_of_notMem _ hA, integral_kPlayerKernel_of_notMem _ hA]
  simp only [kPlayerBinomMoment_def]

/-- **Maximum-principle uniqueness for the `k`-player chain**: any two functions on `Fin k → ℕ`
that agree on `kOneSurvivor k` and have equal discrete Poisson increments outside `kOneSurvivor k`
are equal everywhere. -/
theorem kPlayer_poisson_unique {k : ℕ} {g₁ g₂ : (Fin k → ℕ) → ℝ}
    (hbdry : ∀ B ∈ kOneSurvivor k, g₁ B = g₂ B)
    (hstep : ∀ B ∉ kOneSurvivor k,
      g₁ B - ((kActivePairs k B).card : ℝ)⁻¹ *
          ∑ p ∈ kActivePairs k B, g₁ (kTransfer B p.1 p.2) =
        g₂ B - ((kActivePairs k B).card : ℝ)⁻¹ *
          ∑ p ∈ kActivePairs k B, g₂ (kTransfer B p.1 p.2))
    (A : Fin k → ℕ) : g₁ A = g₂ A := by
  let M : ℕ := ∑ i : Fin k, A i
  have h := eq_of_finite_slice_poisson_eq (kSliceKernel k M) (kPlayerKernel k)
    (kSliceKernel_map_val k M) (kSlice_reach_boundary k M)
    hbdry (fun x hx ↦ by
      rw [integral_kPlayerKernel_of_notMem _ hx, integral_kPlayerKernel_of_notMem _ hx]
      exact hstep (kSliceVal k M x) hx)
    (mkKSlice k A)
  rwa [kSliceVal_mkKSlice] at h

private def rossPotential (k : ℕ) (A : Fin k → ℕ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2), (A p.1 : ℝ) * (A p.2 : ℝ)

private lemma rossPotential_of_mem {k : ℕ} {A : Fin k → ℕ} (hA : A ∈ kOneSurvivor k) :
    rossPotential k A = 0 := by
  rw [mem_kOneSurvivor_iff] at hA
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  by_contra hnz
  have hnz1 : A p.1 ≠ 0 := fun h ↦ hnz (by simp [h])
  have hnz2 : A p.2 ≠ 0 := fun h ↦ hnz (by simp [h])
  have h2 : 1 < (Finset.univ.filter fun i : Fin k ↦ 0 < A i).card :=
    Finset.one_lt_card.mpr
      ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hnz1⟩,
       p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hnz2⟩, hp.ne⟩
  omega

private lemma two_mul_rossPotential (k : ℕ) (A : Fin k → ℕ) :
    2 * rossPotential k A = (∑ i : Fin k, (A i : ℝ)) ^ 2 - ∑ i : Fin k, (A i : ℝ) ^ 2 := by
  have hsq : (∑ i : Fin k, (A i : ℝ)) ^ 2 =
      ∑ p : Fin k × Fin k, (A p.1 : ℝ) * (A p.2 : ℝ) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    rfl
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 = p.2),
      (A p.1 : ℝ) * (A p.2 : ℝ) = ∑ i : Fin k, (A i : ℝ) ^ 2 := by
    symm
    refine Finset.sum_bij (fun i _ ↦ (i, i)) (fun i _ ↦ by simp)
      (fun a₁ _ a₂ _ h ↦ (Prod.mk.inj h).1)
      (fun p hp ↦ ?_)
      (fun i _ ↦ by ring)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩
  have hlt : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.2 < p.1),
      (A p.1 : ℝ) * (A p.2 : ℝ) = rossPotential k A := by
    refine Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun a₁ _ a₂ _ h ↦ Prod.swap_inj.mp h)
      (fun p hp ↦ ⟨p.swap, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp,
        Prod.swap_swap p⟩)
      (fun p _ ↦ by simp [mul_comm])
  have hpart : (∑ p : Fin k × Fin k, (A p.1 : ℝ) * (A p.2 : ℝ)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 = p.2),
        (A p.1 : ℝ) * (A p.2 : ℝ)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2),
        (A p.1 : ℝ) * (A p.2 : ℝ)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.2 < p.1),
        (A p.1 : ℝ) * (A p.2 : ℝ)) := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k × Fin k))
      (fun p ↦ p.1 = p.2) (fun p ↦ (A p.1 : ℝ) * (A p.2 : ℝ))
    have h2 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun p : Fin k × Fin k ↦ ¬ p.1 = p.2)
      (fun p ↦ p.1 < p.2) (fun p ↦ (A p.1 : ℝ) * (A p.2 : ℝ))
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have hsub1 : (Finset.univ.filter fun p : Fin k × Fin k ↦ ¬ p.1 = p.2 ∧ p.1 < p.2) =
        Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2 := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
    have hsub2 : (Finset.univ.filter fun p : Fin k × Fin k ↦ ¬ p.1 = p.2 ∧ ¬ p.1 < p.2) =
        Finset.univ.filter fun p : Fin k × Fin k ↦ p.2 < p.1 := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h.2) (Ne.symm h.1),
        fun h ↦ ⟨ne_of_gt h, not_lt_of_gt h⟩⟩
    rw [hsub1, hsub2] at h2
    linarith
  rw [hsq, hpart, hdiag, hlt]
  dsimp only [rossPotential]
  ring

private lemma sum_kTransfer_sq_sub {k : ℕ} (A : Fin k → ℕ) {i j : Fin k}
    (hij : i ≠ j) (hi : 0 < A i) :
    (∑ l : Fin k, (kTransfer A i j l : ℝ) ^ 2) - ∑ l : Fin k, (A l : ℝ) ^ 2 =
      2 * (A j : ℝ) - 2 * (A i : ℝ) + 2 := by
  have hi_er : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase Finset.univ (fun l ↦ (kTransfer A i j l : ℝ) ^ 2)
      (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) (fun l ↦ (kTransfer A i j l : ℝ) ^ 2) hi_er,
    ← Finset.add_sum_erase Finset.univ (fun l ↦ (A l : ℝ) ^ 2) (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) (fun l ↦ (A l : ℝ) ^ 2) hi_er]
  have hrest : ∑ l ∈ (Finset.univ.erase j).erase i, (kTransfer A i j l : ℝ) ^ 2 =
      ∑ l ∈ (Finset.univ.erase j).erase i, (A l : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hl
    rw [kTransfer_apply_of_ne A hl.1 hl.2.1]
  rw [kTransfer_apply_right, kTransfer_apply_left A hij, hrest, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hi, Nat.cast_one]
  ring

private lemma rossPotential_sub_kTransfer {k : ℕ} (A : Fin k → ℕ) {i j : Fin k}
    (hij : i ≠ j) (hi : 0 < A i) :
    rossPotential k A - rossPotential k (kTransfer A i j) = (A j : ℝ) - (A i : ℝ) + 1 := by
  have hsum : ∑ l : Fin k, (kTransfer A i j l : ℝ) = ∑ l : Fin k, (A l : ℝ) := by
    exact_mod_cast sum_kTransfer_eq A hij hi
  have hsq_sub := sum_kTransfer_sq_sub A hij hi
  have h1 := two_mul_rossPotential k A
  have h2 := two_mul_rossPotential k (kTransfer A i j)
  rw [hsum] at h2
  linarith

private lemma rossPotential_poisson_step {k : ℕ} {B : Fin k → ℕ} (hB : B ∉ kOneSurvivor k) :
    rossPotential k B - ((kActivePairs k B).card : ℝ)⁻¹ *
        ∑ p ∈ kActivePairs k B, rossPotential k (kTransfer B p.1 p.2) = 1 := by
  have hswap : ∑ p ∈ kActivePairs k B, (B p.2 : ℝ) = ∑ p ∈ kActivePairs k B, (B p.1 : ℝ) :=
    Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by
        simp only [mem_kActivePairs_iff, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩)
      (fun a₁ _ a₂ _ h ↦ Prod.swap_inj.mp h)
      (fun p hp ↦ ⟨p.swap, by
        simp only [mem_kActivePairs_iff, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩, Prod.swap_swap p⟩)
      (fun _ _ ↦ rfl)
  have hsum_diff : ∑ p ∈ kActivePairs k B,
      (rossPotential k B - rossPotential k (kTransfer B p.1 p.2)) =
      ((kActivePairs k B).card : ℝ) := by
    calc ∑ p ∈ kActivePairs k B, (rossPotential k B - rossPotential k (kTransfer B p.1 p.2))
        = ∑ p ∈ kActivePairs k B, ((B p.2 : ℝ) - (B p.1 : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp' := mem_kActivePairs_iff.mp hp
          exact rossPotential_sub_kTransfer B hp'.1 hp'.2.1
      _ = (∑ p ∈ kActivePairs k B, (B p.2 : ℝ)) - (∑ p ∈ kActivePairs k B, (B p.1 : ℝ)) +
            ((kActivePairs k B).card : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one]
      _ = ((kActivePairs k B).card : ℝ) := by rw [hswap, sub_self, zero_add]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_diff
  have hcard_ne : ((kActivePairs k B).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (kActivePairs_nonempty_of_notMem hB).card_ne_zero
  have hmul := congrArg (fun t : ℝ ↦ ((kActivePairs k B).card : ℝ)⁻¹ * t) hsum_diff
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul] at hmul
  exact hmul

/-- **Sheldon Ross's expectation formula**: for any `k : ℕ` and initial capitals `A : Fin k → ℕ`,
the expected duration of the `k`-player fair gambler's ruin until one player survives equals
`∑_{i < j} A_i A_j`. -/
theorem kPlayer_expectation_eq (k : ℕ) (A : Fin k → ℕ) :
    kPlayerRawMoment k A 1 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2), (A p.1 : ℝ) * (A p.2 : ℝ) := by
  have hbinom : kPlayerBinomMoment k A 1 = kPlayerRawMoment k A 1 := by
    have hdur : (fun ω : ℕ → Fin k → ℕ ↦ (kPlayerDuration k ω : ℝ)) =
        fun ω ↦ (ruinDuration (kOneSurvivor k) ω : ℝ) := by
      ext ω; rw [kPlayerDuration_def]
    have hfac :=
      factorial_mul_binomMoment_eq_factorialMoment (kPlayerKernel k) (kOneSurvivor k) A 1
    rw [Nat.factorial_one, Nat.cast_one, one_mul, factorialMoment_one,
      ← kPlayerBinomMoment_def, ← hdur, ← kPlayerRawMoment_def] at hfac
    exact hfac
  have hross : rossPotential k A = kPlayerBinomMoment k A 1 := by
    refine kPlayer_poisson_unique
      (g₁ := rossPotential k) (g₂ := fun B ↦ kPlayerBinomMoment k B 1)
      (fun B hB ↦ by
        rw [rossPotential_of_mem hB, kPlayerBinomMoment_of_boundary hB Nat.zero_lt_one])
      (fun B hB ↦ ?_) A
    rw [rossPotential_poisson_step hB]
    have hstep := kPlayer_binomMoment_step hB Nat.zero_lt_one
    simp only [Nat.sub_self, kPlayerBinomMoment_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one] at hstep
    have hcard_ne : ((kActivePairs k B).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (kActivePairs_nonempty_of_notMem hB).card_ne_zero
    rw [inv_mul_cancel₀ hcard_ne] at hstep
    linarith
  rw [← hbinom, ← hross]
  rfl

/-- **Three-player interior coupling**: whenever all three players have positive capital,
pushing `kPlayerKernel 3 A` forward along `s ↦ (s 0, s 1, s 2)` recovers
`threePlayerKernel (A 0, A 1, A 2)`. -/
theorem kPlayerKernel_three_eq_threePlayerKernel_of_interior {A : Fin 3 → ℕ}
    (h0 : 0 < A 0) (h1 : 0 < A 1) (h2 : 0 < A 2) :
    (kPlayerKernel 3 A).map (fun s ↦ (s 0, s 1, s 2)) = threePlayerKernel (A 0, A 1, A 2) := by
  have hnot : A ∉ kOneSurvivor 3 := by
    rw [mem_kOneSurvivor_iff, not_le]
    have huniv : (Finset.univ.filter fun i : Fin 3 ↦ 0 < A i) = Finset.univ := by
      ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    omega
  have hact : kActivePairs 3 A = {(1, 0), (0, 1), (2, 0), (0, 2), (2, 1), (1, 2)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  have hcard : (kActivePairs 3 A).card = 6 := by rw [hact]; decide
  have hm : Measurable (fun s : Fin 3 → ℕ ↦ (s 0, s 1, s 2)) := measurable_of_countable _
  rw [kPlayerKernel_apply_of_notMem hnot, threePlayerKernel_apply_of_pos h0 h1 h2,
    Measure.map_smul _ hm.aemeasurable, hcard, measure_map_finset_sum hm, hact]
  norm_num only
  congr 1
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Measure.map_dirac' hm]
  have hk10 : (kTransfer A 1 0 0, kTransfer A 1 0 1, kTransfer A 1 0 2) =
      (A 0 + 1, A 1 - 1, A 2) := by
    rw [kTransfer_apply_right, kTransfer_apply_left A (by decide : (1 : Fin 3) ≠ 0),
      kTransfer_apply_of_ne A (by decide : (2 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 0)]
  have hk01 : (kTransfer A 0 1 0, kTransfer A 0 1 1, kTransfer A 0 1 2) =
      (A 0 - 1, A 1 + 1, A 2) := by
    rw [kTransfer_apply_left A (by decide : (0 : Fin 3) ≠ 1), kTransfer_apply_right,
      kTransfer_apply_of_ne A (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
  have hk20 : (kTransfer A 2 0 0, kTransfer A 2 0 1, kTransfer A 2 0 2) =
      (A 0 + 1, A 1, A 2 - 1) := by
    rw [kTransfer_apply_right,
      kTransfer_apply_of_ne A (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0),
      kTransfer_apply_left A (by decide : (2 : Fin 3) ≠ 0)]
  have hk02 : (kTransfer A 0 2 0, kTransfer A 0 2 1, kTransfer A 0 2 2) =
      (A 0 - 1, A 1, A 2 + 1) := by
    rw [kTransfer_apply_left A (by decide : (0 : Fin 3) ≠ 2),
      kTransfer_apply_of_ne A (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
      kTransfer_apply_right]
  have hk21 : (kTransfer A 2 1 0, kTransfer A 2 1 1, kTransfer A 2 1 2) =
      (A 0, A 1 + 1, A 2 - 1) := by
    rw [kTransfer_apply_of_ne A (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1),
      kTransfer_apply_right, kTransfer_apply_left A (by decide : (2 : Fin 3) ≠ 1)]
  have hk12 : (kTransfer A 1 2 0, kTransfer A 1 2 1, kTransfer A 1 2 2) =
      (A 0, A 1 - 1, A 2 + 1) := by
    rw [kTransfer_apply_of_ne A (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      kTransfer_apply_left A (by decide : (1 : Fin 3) ≠ 2), kTransfer_apply_right]
  change Measure.dirac (kTransfer A 1 0 0, kTransfer A 1 0 1, kTransfer A 1 0 2) +
    (Measure.dirac (kTransfer A 0 1 0, kTransfer A 0 1 1, kTransfer A 0 1 2) +
    (Measure.dirac (kTransfer A 2 0 0, kTransfer A 2 0 1, kTransfer A 2 0 2) +
    (Measure.dirac (kTransfer A 0 2 0, kTransfer A 0 2 1, kTransfer A 0 2 2) +
    (Measure.dirac (kTransfer A 2 1 0, kTransfer A 2 1 1, kTransfer A 2 1 2) +
    Measure.dirac (kTransfer A 1 2 0, kTransfer A 1 2 1, kTransfer A 1 2 2))))) = _
  rw [hk10, hk01, hk20, hk02, hk21, hk12]
  ac_rfl

end KPlayerChain

end Papers.arxiv_2309_08762

end
