module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2311_08796.MultiWalker.Events

import Papers.arxiv_2311_08796.MultiWalker.LabelExchange
import Papers.arxiv_2311_08796.MultiWalker.LawInvariance
import Papers.arxiv_2311_08796.MultiWalker.ReturnOrFiniteNew

/-!
# Interacting Edge-Reinforced Random Walks on $\mathbb{Z}$: Recurrence vs. Finite-Range Dichotomy

Formalization of the main multi-walker dichotomy on $\mathbb{Z}$ from Gantert--Michel--Reis
(`arXiv:2311.08796v1`, §4.1--4.2, Theorem 17 / `\label{thm:allRecurrentOrAllFiniteRange}`): for any
$K$-walker interacting edge-reinforced random walk starting with all but finitely many initial edge
weights equal to $1$, almost surely either all $K$ walkers are recurrent or all $K$ walkers have
finite range, so
$$\mathbb{P}[\forall i,\, X^{(i)} \text{ is recurrent}]
  + \mathbb{P}[\forall i,\, X^{(i)} \text{ has finite range}] = 1.$$

## Main declarations

* `Papers.arxiv_2311_08796.forall_hasFiniteRangeWalker_of_forall_visitsOnlyFinitelyManyNewNodes`:
  if every walker visits only finitely many nodes not previously visited by any walker, then every
  walker has finite range.
* `Papers.arxiv_2311_08796.IsMultiWalkerERRW.ae_not_recurrent_imp_visitsOnlyFinitelyManyNewNodes`:
  almost surely every non-recurrent walker visits only finitely many previously unvisited nodes.
* `Papers.arxiv_2311_08796.IsMultiWalkerERRW.ae_all_recurrent_or_all_finiteRange`:
  almost-sure dichotomy between simultaneous recurrence and simultaneous finite range of all `K`
  walkers.
* `Papers.arxiv_2311_08796.IsMultiWalkerERRW.prob_allRecurrent_add_prob_allFiniteRange_eq_one`
  and `probReal_allRecurrent_add_probReal_allFiniteRange_eq_one`: the probabilities of the two
  collective regimes sum to `1` in `ℝ≥0∞` and `ℝ`.

## Source correspondence

* Theorem 17 (`\label{thm:allRecurrentOrAllFiniteRange}`, proof in §4.2): formalized by
  `IsMultiWalkerERRW.ae_all_recurrent_or_all_finiteRange`,
  `IsMultiWalkerERRW.prob_allRecurrent_add_prob_allFiniteRange_eq_one`, and
  `IsMultiWalkerERRW.probReal_allRecurrent_add_probReal_allFiniteRange_eq_one`.

## Formalization notes

None. All results are proved under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_08796

/-! ### Collective Recurrence and Finite-Range Events -/

/-- Measurability of the event that all `K` walkers are recurrent. -/
theorem measurableSet_forall_isRecurrentWalker {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) :
    MeasurableSet {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker X i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_isRecurrentWalker hX i

/-- Measurability of the event that all `K` walkers have finite range. -/
theorem measurableSet_forall_hasFiniteRangeWalker {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) :
    MeasurableSet {ω | ∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_hasFiniteRangeWalker hX i

/-- All `K` walkers have finite range if and only if the union of their visited ranges is
finite. -/
theorem forall_hasFiniteRangeWalker_iff_iUnion_finite {K : ℕ} {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℤ) (ω : Ω) :
    (∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i) ↔
      (⋃ i : Fin K, Set.range (fun n ↦ X i n ω)).Finite :=
  ⟨fun h ↦ Set.finite_iUnion fun i ↦ (mem_hasFiniteRangeWalker_iff X i ω).mp (h i),
    fun h i ↦ (mem_hasFiniteRangeWalker_iff X i ω).mpr
      (h.subset (Set.subset_iUnion (fun j ↦ Set.range (fun n ↦ X j n ω)) i))⟩

/-- For `K ≥ 1`, the event that all walkers are recurrent is disjoint from the event that all
walkers have finite range. -/
theorem disjoint_forall_isRecurrentWalker_forall_hasFiniteRangeWalker {K : ℕ} [NeZero K]
    {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) :
    Disjoint {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker X i}
      {ω | ∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i} :=
  Set.disjoint_left.mpr fun _ hrec hfin ↦
    Set.disjoint_left.mp (isRecurrentWalker_disjoint_hasFiniteRangeWalker X (0 : Fin K))
      (hrec 0) (hfin 0)

/-- If every walker visits only finitely many nodes not previously visited by any walker, then
every walker has finite range. -/
theorem forall_hasFiniteRangeWalker_of_forall_visitsOnlyFinitelyManyNewNodes {K : ℕ} {Ω : Type*}
    {X : Fin K → ℕ → Ω → ℤ} {ω : Ω}
    (hnew : ∀ i : Fin K, ω ∈ VisitsOnlyFinitelyManyNewNodes X i) :
    ∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i := by
  classical
  rw [forall_hasFiniteRangeWalker_iff_iUnion_finite]
  have hunion_fin :
      (⋃ i : Fin K, {z : ℤ | ∃ n : ℕ, X i n ω = z ∧ ∀ j : Fin K, ∀ m < n, X j m ω ≠ z}).Finite :=
    Set.finite_iUnion fun i ↦ (mem_visitsOnlyFinitelyManyNewNodes_iff X i ω).mp (hnew i)
  refine hunion_fin.subset ?_
  rintro z ⟨_, ⟨i₀, rfl⟩, n₀, rfl⟩
  let z₀ : ℤ := X i₀ n₀ ω
  have hvis : (∃ m : ℕ, ∃ j : Fin K, X j m ω = z₀) := ⟨n₀, i₀, rfl⟩
  let n₁ : ℕ := Nat.find hvis
  obtain ⟨i₁, hi₁⟩ := Nat.find_spec hvis
  exact Set.mem_iUnion.mpr ⟨i₁, n₁, hi₁, fun j m hm heq ↦ Nat.find_min hvis hm ⟨j, heq⟩⟩

/-! ### Step 1: Non-Recurrent Walkers Visit Only Finitely Many New Nodes -/

private theorem ae_avoid_after_imp_visitsOnlyFinitelyManyNewNodes
    {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) (i : Fin K) (z : ℤ) (n₀ : ℕ) :
    ∀ᵐ ω ∂P, (∀ m ≥ n₀, X i m ω ≠ z) → ω ∈ VisitsOnlyFinitelyManyNewNodes X i := by
  let A : Set Ω := {ω | ∀ m ≥ n₀, X i m ω ≠ z}
  let E : Set Ω := {ω | (∀ m ≥ n₀, X i m ω ≠ z) → ω ∈ VisitsOnlyFinitelyManyNewNodes X i}
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋂ m : ℕ, ⋂ (_ : n₀ ≤ m), {ω | X i m ω ≠ z} from by ext ω; simp [A]]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      ((h.measurable_X i m) (measurableSet_singleton z)).compl
  have hE_meas : MeasurableSet E := by
    rw [show E = Aᶜ ∪ VisitsOnlyFinitelyManyNewNodes X i from by
      ext ω; simp [E, A, imp_iff_not_or]]
    exact hA_meas.compl.union (measurableSet_visitsOnlyFinitelyManyNewNodes h.measurable_X i)
  have hPE_one : P E = 1 := by
    refine h.ae_of_forall_cond_prefix n₀ hE_meas fun γ hpos ↦ ?_
    let C : Set Ω := {ω | ∀ m : Fin (n₀ + 1), ∀ j, X j m ω = γ m j}
    let Q : Measure Ω := P[|C]
    have hQ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hpos.ne'
    have hshift := h.cond_shift n₀ γ hpos
    have hW'_fin : {w : ℤ | W w (prefixCrossingCount γ w + 0) ≠ 1}.Finite := by
      simpa only [Nat.add_zero] using finite_ne_one_shiftCount_of_finite hW_fin γ
    have haeQ : ∀ᵐ ω ∂Q, ω ∈ E := by
      filter_upwards [hshift.ae_hit_or_visitsOnlyFinitelyManyNewNodes hW'_fin i z] with ω hω hav
      rcases hω with ⟨k, hk⟩ | hfin
      · exact absurd hk (hav (n₀ + k) (Nat.le_add_right n₀ k))
      · rwa [visitsOnlyFinitelyManyNewNodes_shift X n₀ i] at hfin
    have hcompl : Q Eᶜ = 0 := ae_iff.mp haeQ
    have hsum := measure_add_measure_compl (μ := Q) hE_meas
    rwa [hcompl, add_zero, measure_univ] at hsum
  refine ae_iff.mpr ?_
  change P Eᶜ = 0
  rw [measure_compl hE_meas (measure_ne_top P E), measure_univ, hPE_one, tsub_self]

/-- Under a reinforcement scheme where all but finitely many initial edge weights equal `1`,
almost surely every walker that is not recurrent visits only finitely many nodes not previously
visited by any walker. -/
theorem IsMultiWalkerERRW.ae_not_recurrent_imp_visitsOnlyFinitelyManyNewNodes
    {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) :
    ∀ᵐ ω ∂P, ∀ i : Fin K, ω ∉ IsRecurrentWalker X i →
      ω ∈ VisitsOnlyFinitelyManyNewNodes X i := by
  have hall : ∀ (i : Fin K) (z : ℤ) (n₀ : ℕ), ∀ᵐ ω ∂P,
      (∀ m ≥ n₀, X i m ω ≠ z) → ω ∈ VisitsOnlyFinitelyManyNewNodes X i :=
    fun i z n₀ ↦ ae_avoid_after_imp_visitsOnlyFinitelyManyNewNodes h hW_fin i z n₀
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun z ↦ ae_all_iff.mpr (hall i z)]
    with ω hω i hnot
  rw [mem_isRecurrentWalker_iff] at hnot
  push Not at hnot
  obtain ⟨z, hz_fin⟩ := hnot
  obtain ⟨N, hN⟩ := hz_fin.bddAbove
  exact hω i z (N + 1) fun m hm heq ↦ absurd (hN heq) (by omega)

/-! ### Step 2: Deterministic Trajectory Meeting Arguments -/

private theorem abs_step_le_one_of_single_mover {K : ℕ} {y : Fin K → ℕ → ℤ}
    (hstep : ∀ n : ℕ, ∃ j : Fin K, (y j (n + 1) = y j n + 1 ∨ y j (n + 1) = y j n - 1) ∧
      ∀ k ≠ j, y k (n + 1) = y k n)
    (i : Fin K) (n : ℕ) : |y i (n + 1) - y i n| ≤ 1 := by
  obtain ⟨j, hj, hne⟩ := hstep n
  by_cases hij : i = j
  · subst hij; rcases hj with hj | hj <;> rw [hj] <;> norm_num
  · rw [hne i hij, sub_self, abs_zero]; exact zero_le_one

private theorem abs_diff_step_le_one_of_single_mover {K : ℕ} {y : Fin K → ℕ → ℤ}
    (hstep : ∀ n : ℕ, ∃ j : Fin K, (y j (n + 1) = y j n + 1 ∨ y j (n + 1) = y j n - 1) ∧
      ∀ k ≠ j, y k (n + 1) = y k n)
    (i₁ i₂ : Fin K) (n : ℕ) :
    |(y i₁ (n + 1) - y i₂ (n + 1)) - (y i₁ n - y i₂ n)| ≤ 1 := by
  obtain ⟨j, hj, hne⟩ := hstep n
  by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
  · subst h1; subst h2; simp
  · subst h1; rw [hne i₂ h2]
    rcases hj with hj | hj <;> rw [hj] <;>
      exact abs_le.mpr ⟨by omega, by omega⟩
  · subst h2; rw [hne i₁ h1]
    rcases hj with hj | hj <;> rw [hj] <;>
      exact abs_le.mpr ⟨by omega, by omega⟩
  · rw [hne i₁ h1, hne i₂ h2]; simp

private theorem gt_of_ne_after_of_step_le_one {u : ℕ → ℤ}
    (hstep : ∀ n, |u (n + 1) - u n| ≤ 1) {z : ℤ} {N₀ : ℕ}
    (hne : ∀ n ≥ N₀, u n ≠ z) (h0 : z < u N₀) {n : ℕ} (hn : N₀ ≤ n) : z < u n := by
  by_contra hle
  have hstep' : ∀ k, |(u (k + 1) - z) - (u k - z)| ≤ 1 := fun k ↦ by
    have hk := abs_le.mp (hstep k); exact abs_le.mpr ⟨by omega, by omega⟩
  obtain ⟨m, hm, hm0⟩ := exists_eq_between_of_step_le_one (f := fun k ↦ u k - z)
    hstep' hn (Or.inr ⟨by omega, by omega⟩)
  exact hne m hm.1 (sub_eq_zero.mp hm0)

private theorem unbounded_above_of_gt_of_infinite_range {u : ℕ → ℤ} {z : ℤ} {N₀ : ℕ}
    (hinf : ¬ (Set.range u).Finite) (hgt : ∀ n ≥ N₀, z < u n) (B : ℤ) :
    ∃ n ≥ N₀, B < u n := by
  by_contra hbdd
  push Not at hbdd
  refine hinf (((Set.finite_Icc z B).union
    ((Set.finite_lt_nat N₀).image u)).subset ?_)
  rintro w ⟨n, rfl⟩
  by_cases hn : n < N₀
  · exact Or.inr ⟨n, hn, rfl⟩
  · have hge : N₀ ≤ n := not_lt.mp hn
    exact Or.inl ⟨(hgt n hge).le, hbdd n hge⟩

private theorem meetInfinitelyOften_of_recurrent_of_finiteRange {K : ℕ} {Ω : Type*}
    {X : Fin K → ℕ → Ω → ℤ} {i₁ i₂ : Fin K} {ω : Ω}
    (hstep : ∀ n : ℕ, ∃ j : Fin K,
      (X j (n + 1) ω = X j n ω + 1 ∨ X j (n + 1) ω = X j n ω - 1) ∧
      ∀ k ≠ j, X k (n + 1) ω = X k n ω)
    (hrec₁ : ω ∈ IsRecurrentWalker X i₁) (hfin₂ : ω ∈ HasFiniteRangeWalker X i₂) :
    ω ∈ MeetInfinitelyOften X i₁ i₂ := by
  obtain ⟨M, hM⟩ := (hasFiniteRangeWalker_iff_exists_abs_le X i₂ ω).mp hfin₂
  rw [meetInfinitelyOften_iff_frequently, Filter.frequently_atTop]
  intro N
  rw [mem_isRecurrentWalker_iff] at hrec₁
  obtain ⟨n₁, hn₁_eq, hn₁_gt⟩ := (hrec₁ ((M : ℤ) + 1)).exists_gt N
  obtain ⟨n₂, hn₂_eq, hn₂_gt⟩ := (hrec₁ (-((M : ℤ) + 1))).exists_gt n₁
  have hbd₁ := abs_le.mp (hM n₁)
  have hbd₂ := abs_le.mp (hM n₂)
  have hdiff_step := abs_diff_step_le_one_of_single_mover (y := fun j k ↦ X j k ω) hstep i₁ i₂
  obtain ⟨n, hn_mem, hn_zero⟩ := exists_eq_between_of_step_le_one
    (f := fun k ↦ X i₁ k ω - X i₂ k ω) hdiff_step hn₂_gt.le
    (Or.inr ⟨by rw [Set.mem_ofPred_eq] at hn₂_eq; omega,
      by rw [Set.mem_ofPred_eq] at hn₁_eq; omega⟩)
  exact ⟨n, hn₁_gt.le.trans hn_mem.1, sub_eq_zero.mp hn_zero⟩

private theorem exists_rec_meetInfinitelyOften_of_gt {K : ℕ} (y : Fin K → ℕ → ℤ) {i₂ : Fin K}
    (hstep_single : ∀ n, |y i₂ (n + 1) - y i₂ n| ≤ 1)
    (hstep_diff : ∀ i j n, |(y i (n + 1) - y j (n + 1)) - (y i n - y j n)| ≤ 1)
    (Rec : Set (Fin K))
    (hrec_vis : ∀ i ∈ Rec, ∀ w : ℤ, {n : ℕ | y i n = w}.Infinite)
    (hnonrec_new : ∀ i ∉ Rec,
      {w : ℤ | ∃ n : ℕ, y i n = w ∧ ∀ j : Fin K, ∀ m < n, y j m ≠ w}.Finite)
    {z : ℤ} {N₀ : ℕ} (hgt : ∀ n ≥ N₀, z < y i₂ n)
    (hunbdd : ∀ B : ℤ, ∃ n ≥ N₀, B < y i₂ n) :
    ∃ i₃ ∈ Rec, {n : ℕ | y i₂ n = y i₃ n}.Infinite := by
  classical
  let S_nonrec : Set ℤ :=
    ⋃ (j : Fin K) (_ : j ∉ Rec), {w : ℤ | ∃ n : ℕ, y j n = w ∧ ∀ k : Fin K, ∀ m < n, y k m ≠ w}
  have hS_fin : S_nonrec.Finite :=
    Set.finite_iUnion fun j ↦ Set.finite_iUnion fun hj ↦ hnonrec_new j hj
  obtain ⟨B₀, hB₀⟩ := hS_fin.bddAbove
  have hunion_inf : (⋃ i₃ ∈ Rec, {n : ℕ | y i₂ n = y i₃ n}).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun T ↦ ?_
    let T₁ : ℕ := max N₀ (T + 1)
    let S_T₁ : Set ℤ := (fun p : Fin K × Fin (T₁ + 1) ↦ y p.1 p.2) '' Set.univ
    obtain ⟨B₁, hB₁⟩ := (Set.finite_univ.image
      (fun p : Fin K × Fin (T₁ + 1) ↦ y p.1 p.2)).bddAbove
    let B : ℤ := max z (max B₀ B₁)
    obtain ⟨t, _, ht_gt⟩ := hunbdd B
    let w : ℤ := y i₂ t
    have hvis : ∃ m : ℕ, ∃ j : Fin K, y j m = w := ⟨t, i₂, rfl⟩
    let s₁ : ℕ := Nat.find hvis
    obtain ⟨i₃, hi₃_eq⟩ := Nat.find_spec hvis
    have hs₁_gt_T₁ : T₁ < s₁ := by
      by_contra hle
      have hw_mem : w ∈ S_T₁ := ⟨(i₃, ⟨s₁, Nat.lt_succ_of_le (not_lt.mp hle)⟩),
        Set.mem_univ _, hi₃_eq⟩
      have hw_le : w ≤ B₁ := hB₁ hw_mem
      have hB₁_le : B₁ ≤ B := (le_max_right B₀ B₁).trans (le_max_right z _)
      exact absurd ht_gt (not_lt.mpr (hw_le.trans hB₁_le))
    have hi₃_rec : i₃ ∈ Rec := by
      by_contra hnot_rec
      have hw_mem : w ∈ S_nonrec := Set.mem_iUnion.mpr ⟨i₃, Set.mem_iUnion.mpr ⟨hnot_rec,
        s₁, hi₃_eq, fun k m hm heq ↦ Nat.find_min hvis hm ⟨k, heq⟩⟩⟩
      have hw_le : w ≤ B₀ := hB₀ hw_mem
      have hB₀_le : B₀ ≤ B := (le_max_left B₀ B₁).trans (le_max_right z _)
      exact absurd ht_gt (not_lt.mpr (hw_le.trans hB₀_le))
    have hy_T₁_lt : y i₂ T₁ < w := by
      have hmem : y i₂ T₁ ∈ S_T₁ := ⟨(i₂, ⟨T₁, Nat.lt_succ_self T₁⟩), Set.mem_univ _, rfl⟩
      have hle : y i₂ T₁ ≤ B₁ := hB₁ hmem
      have hB₁_le : B₁ ≤ B := (le_max_right B₀ B₁).trans (le_max_right z _)
      exact (hle.trans hB₁_le).trans_lt ht_gt
    have hy_s₁_le : y i₂ s₁ ≤ w := by
      by_contra hgt_w
      have hstep_w : ∀ k, |(y i₂ (k + 1) - w) - (y i₂ k - w)| ≤ 1 := fun k ↦ by
        have hk := abs_le.mp (hstep_single k); exact abs_le.mpr ⟨by omega, by omega⟩
      obtain ⟨r, hr_mem, hr_eq⟩ := exists_eq_between_of_step_le_one
        (f := fun k ↦ y i₂ k - w) hstep_w hs₁_gt_T₁.le (Or.inl ⟨by omega, by omega⟩)
      have hr_lt : r < s₁ := lt_of_le_of_ne hr_mem.2 fun h_eq ↦ by
        subst h_eq; exact hgt_w (by omega)
      exact Nat.find_min hvis hr_lt ⟨i₂, sub_eq_zero.mp hr_eq⟩
    obtain ⟨s₂, hs₂_eq, hs₂_gt⟩ := (hrec_vis i₃ hi₃_rec z).exists_gt s₁
    have hs₂_ge_N₀ : N₀ ≤ s₂ :=
      ((le_max_left N₀ (T + 1)).trans hs₁_gt_T₁.le).trans hs₂_gt.le
    have hy_s₂_gt : z < y i₂ s₂ := hgt s₂ hs₂_ge_N₀
    have hi₃_s₁ : y i₃ s₁ = w := hi₃_eq
    obtain ⟨n, hn_mem, hn_zero⟩ := exists_eq_between_of_step_le_one
      (f := fun k ↦ y i₂ k - y i₃ k) (hstep_diff i₂ i₃) hs₂_gt.le
      (Or.inl ⟨by omega, by rw [Set.mem_ofPred_eq] at hs₂_eq; omega⟩)
    refine ⟨n, Set.mem_iUnion₂.mpr ⟨i₃, hi₃_rec, sub_eq_zero.mp hn_zero⟩, ?_⟩
    have hT_lt_T₁ : T < T₁ := Nat.lt_of_succ_le (le_max_right N₀ (T + 1))
    exact (hT_lt_T₁.trans hs₁_gt_T₁).trans_le hn_mem.1
  by_contra hnone
  push Not at hnone
  exact hunion_inf ((Set.toFinite Rec).biUnion fun i₃ hi₃ ↦ hnone i₃ hi₃)

private theorem exists_rec_meetInfinitelyOften_of_not_recurrent_of_infiniteRange
    {K : ℕ} {Ω : Type*} {X : Fin K → ℕ → Ω → ℤ} {i₂ : Fin K} {ω : Ω}
    (hstep : ∀ n : ℕ, ∃ j : Fin K,
      (X j (n + 1) ω = X j n ω + 1 ∨ X j (n + 1) ω = X j n ω - 1) ∧
      ∀ k ≠ j, X k (n + 1) ω = X k n ω)
    (hnonrec_new : ∀ i : Fin K, ω ∉ IsRecurrentWalker X i →
      ω ∈ VisitsOnlyFinitelyManyNewNodes X i)
    (hnot₂ : ω ∉ IsRecurrentWalker X i₂)
    (hinf₂ : ω ∉ HasFiniteRangeWalker X i₂) :
    ∃ i₃ : Fin K, ω ∈ IsRecurrentWalker X i₃ ∧ ω ∈ MeetInfinitelyOften X i₂ i₃ := by
  rw [mem_isRecurrentWalker_iff] at hnot₂
  push Not at hnot₂
  obtain ⟨z, hz_fin⟩ := hnot₂
  obtain ⟨N, hN⟩ := hz_fin.bddAbove
  let N₀ : ℕ := N + 1
  have hne : ∀ n ≥ N₀, X i₂ n ω ≠ z := fun n hn heq ↦ absurd (hN heq) (by omega)
  let Rec : Set (Fin K) := {i | ω ∈ IsRecurrentWalker X i}
  have hsingle := abs_step_le_one_of_single_mover (y := fun j k ↦ X j k ω) hstep i₂
  have hdiff := abs_diff_step_le_one_of_single_mover (y := fun j k ↦ X j k ω) hstep
  have hinf₂_range : ¬ (Set.range (fun n ↦ X i₂ n ω)).Finite :=
    fun hfin ↦ hinf₂ ((mem_hasFiniteRangeWalker_iff X i₂ ω).mpr hfin)
  rcases lt_or_gt_of_ne (hne N₀ le_rfl) with hlt | hgt
  · have hstep_neg : ∀ n, |-X i₂ (n + 1) ω - -X i₂ n ω| ≤ 1 := fun n ↦ by
      have hn := abs_le.mp (hsingle n); exact abs_le.mpr ⟨by omega, by omega⟩
    have hdiff_neg : ∀ i j n,
        |((-X i (n + 1) ω) - (-X j (n + 1) ω)) - ((-X i n ω) - (-X j n ω))| ≤ 1 := fun i j n ↦ by
      have hn := abs_le.mp (hdiff i j n); exact abs_le.mpr ⟨by omega, by omega⟩
    have hgt_neg : ∀ n ≥ N₀, -z < -X i₂ n ω := fun n hn ↦
      gt_of_ne_after_of_step_le_one hstep_neg
        (fun m hm h_eq ↦ hne m hm (neg_inj.mp h_eq)) (neg_lt_neg hlt) hn
    have hinf_neg : ¬ (Set.range (fun n ↦ -X i₂ n ω)).Finite := fun hfin ↦ by
      have hmem : ω ∈ HasFiniteRangeWalker (fun j n ω ↦ -X j n ω) i₂ :=
        (mem_hasFiniteRangeWalker_iff _ i₂ ω).mpr hfin
      rw [hasFiniteRangeWalker_neg] at hmem
      exact hinf₂ hmem
    have hnew_neg : ∀ i ∉ Rec, {w : ℤ | ∃ n : ℕ, -X i n ω = w ∧
        ∀ j : Fin K, ∀ m < n, -X j m ω ≠ w}.Finite := fun i hi ↦ by
      have hmem : ω ∈ VisitsOnlyFinitelyManyNewNodes (fun j n ω ↦ -X j n ω) i := by
        rw [visitsOnlyFinitelyManyNewNodes_neg]; exact hnonrec_new i hi
      exact (mem_visitsOnlyFinitelyManyNewNodes_iff _ i ω).mp hmem
    have hrec_neg : ∀ i ∈ Rec, ∀ w : ℤ, {n : ℕ | -X i n ω = w}.Infinite := fun i hi w ↦ by
      have hmem : ω ∈ IsRecurrentWalker (fun j n ω ↦ -X j n ω) i := by
        rw [isRecurrentWalker_neg]; exact hi
      exact (mem_isRecurrentWalker_iff _ i ω).mp hmem w
    obtain ⟨i₃, hi₃_rec, hmeet_neg⟩ := exists_rec_meetInfinitelyOften_of_gt
      (fun j n ↦ -X j n ω) hstep_neg hdiff_neg Rec hrec_neg hnew_neg hgt_neg
      (unbounded_above_of_gt_of_infinite_range hinf_neg hgt_neg)
    refine ⟨i₃, hi₃_rec, (mem_meetInfinitelyOften_iff X i₂ i₃ ω).mpr ?_⟩
    simpa only [neg_inj] using hmeet_neg
  · have hgt_pos : ∀ n ≥ N₀, z < X i₂ n ω := fun n hn ↦
      gt_of_ne_after_of_step_le_one hsingle hne hgt hn
    obtain ⟨i₃, hi₃_rec, hmeet_pos⟩ := exists_rec_meetInfinitelyOften_of_gt
      (fun j n ↦ X j n ω) hsingle hdiff Rec
      (fun i hi w ↦ (mem_isRecurrentWalker_iff X i ω).mp hi w)
      (fun i hi ↦ (mem_visitsOnlyFinitelyManyNewNodes_iff X i ω).mp (hnonrec_new i hi))
      hgt_pos (unbounded_above_of_gt_of_infinite_range hinf₂_range hgt_pos)
    exact ⟨i₃, hi₃_rec, (mem_meetInfinitelyOften_iff X i₂ i₃ ω).mpr hmeet_pos⟩

private theorem all_recurrent_or_all_finiteRange_of_trajectory {K : ℕ} {Ω : Type*}
    {X : Fin K → ℕ → Ω → ℤ} {ω : Ω}
    (hnonrec_new : ∀ i : Fin K, ω ∉ IsRecurrentWalker X i →
      ω ∈ VisitsOnlyFinitelyManyNewNodes X i)
    (hstep : ∀ n : ℕ, ∃ j : Fin K,
      (X j (n + 1) ω = X j n ω + 1 ∨ X j (n + 1) ω = X j n ω - 1) ∧
      ∀ k ≠ j, X k (n + 1) ω = X k n ω)
    (hexch_inf : ∀ i₁ i₂ : Fin K, ω ∈ MeetInfinitelyOften X i₁ i₂ →
      (ω ∉ HasFiniteRangeWalker X i₁ ∨ ω ∉ HasFiniteRangeWalker X i₂) →
      ω ∉ HasFiniteRangeWalker X i₁ ∧ ω ∉ HasFiniteRangeWalker X i₂)
    (hexch_rec : ∀ i₁ i₂ : Fin K, ω ∈ MeetInfinitelyOften X i₁ i₂ →
      (ω ∈ IsRecurrentWalker X i₁ ∨ ω ∈ IsRecurrentWalker X i₂) →
      ω ∈ IsRecurrentWalker X i₁ ∧ ω ∈ IsRecurrentWalker X i₂) :
    (∀ i : Fin K, ω ∈ IsRecurrentWalker X i) ∨
      (∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i) := by
  by_cases hex : ∃ i₁ : Fin K, ω ∈ IsRecurrentWalker X i₁
  · left
    obtain ⟨i₁, hrec₁⟩ := hex
    intro i₂
    by_contra hnot₂
    by_cases hfin₂ : ω ∈ HasFiniteRangeWalker X i₂
    · have hmeet := meetInfinitelyOften_of_recurrent_of_finiteRange hstep hrec₁ hfin₂
      have hinf₁ : ω ∉ HasFiniteRangeWalker X i₁ := fun hfin₁ ↦
        Set.disjoint_left.mp (isRecurrentWalker_disjoint_hasFiniteRangeWalker X i₁) hrec₁ hfin₁
      exact (hexch_inf i₁ i₂ hmeet (Or.inl hinf₁)).2 hfin₂
    · obtain ⟨i₃, hrec₃, hmeet⟩ :=
        exists_rec_meetInfinitelyOften_of_not_recurrent_of_infiniteRange
          hstep hnonrec_new hnot₂ hfin₂
      exact hnot₂ (hexch_rec i₂ i₃ hmeet (Or.inr hrec₃)).1
  · right
    push Not at hex
    exact forall_hasFiniteRangeWalker_of_forall_visitsOnlyFinitelyManyNewNodes
      fun i ↦ hnonrec_new i (hex i)

/-! ### Main Dichotomy Theorem and Probability Corollaries -/

namespace IsMultiWalkerERRW

variable {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
  {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Almost-sure dichotomy for a `K`-walker interacting ERRW starting with all but finitely many
initial edge weights equal to `1`: almost surely either every walker is recurrent or every walker
has finite range. -/
theorem ae_all_recurrent_or_all_finiteRange (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) :
    ∀ᵐ ω ∂P, (∀ i : Fin K, ω ∈ IsRecurrentWalker X i) ∨
      (∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i) := by
  filter_upwards [h.ae_not_recurrent_imp_visitsOnlyFinitelyManyNewNodes hW_fin,
    ae_all_iff.mpr h.step_support,
    ae_all_iff.mpr fun i₁ ↦ ae_all_iff.mpr (h.labelExchange_bothInf_pair i₁),
    ae_all_iff.mpr fun i₁ ↦ ae_all_iff.mpr (h.labelExchange_bothRec_pair i₁)]
    with ω hnonrec hstep hexch_inf hexch_rec
  exact all_recurrent_or_all_finiteRange_of_trajectory hnonrec hstep hexch_inf hexch_rec

/-- Under a reinforcement scheme where all but finitely many initial edge weights equal `1`,
almost surely no walker is transient. -/
theorem ae_not_isTransientWalker (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) :
    ∀ᵐ ω ∂P, ∀ i : Fin K, ω ∉ IsTransientWalker X i := by
  filter_upwards [h.ae_all_recurrent_or_all_finiteRange hW_fin] with ω hω i
  rcases hω with hrec | hfin
  · exact isRecurrentWalker_subset_compl_isTransientWalker X i (hrec i)
  · exact hasFiniteRangeWalker_subset_compl_isTransientWalker X i (hfin i)

/-- Under a reinforcement scheme where all but finitely many initial edge weights equal `1`,
almost surely a given walker `i₀` is recurrent if and only if all `K` walkers are recurrent. -/
theorem ae_isRecurrentWalker_iff_forall (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) (i₀ : Fin K) :
    ∀ᵐ ω ∂P, ω ∈ IsRecurrentWalker X i₀ ↔ ∀ i : Fin K, ω ∈ IsRecurrentWalker X i := by
  filter_upwards [h.ae_all_recurrent_or_all_finiteRange hW_fin] with ω hω
  refine ⟨fun hi₀ ↦ ?_, fun hall ↦ hall i₀⟩
  rcases hω with hrec | hfin
  · exact hrec
  · exact (Set.disjoint_left.mp (isRecurrentWalker_disjoint_hasFiniteRangeWalker X i₀)
      hi₀ (hfin i₀)).elim

/-- Under a reinforcement scheme where all but finitely many initial edge weights equal `1`,
almost surely a given walker `i₀` has finite range if and only if all `K` walkers have finite
range. -/
theorem ae_hasFiniteRangeWalker_iff_forall (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) (i₀ : Fin K) :
    ∀ᵐ ω ∂P, ω ∈ HasFiniteRangeWalker X i₀ ↔ ∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i := by
  filter_upwards [h.ae_all_recurrent_or_all_finiteRange hW_fin] with ω hω
  refine ⟨fun hi₀ ↦ ?_, fun hall ↦ hall i₀⟩
  rcases hω with hrec | hfin
  · exact (Set.disjoint_left.mp (isRecurrentWalker_disjoint_hasFiniteRangeWalker X i₀)
      (hrec i₀) hi₀).elim
  · exact hfin

/-- For any `K`-walker interacting ERRW starting with all but finitely many initial edge weights
equal to `1`, the probability that all walkers are recurrent plus the probability that all walkers
have finite range equals `1` in `ℝ≥0∞`. -/
theorem prob_allRecurrent_add_prob_allFiniteRange_eq_one (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) :
    P {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker X i} +
      P {ω | ∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i} = 1 := by
  let R : Set Ω := {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker X i}
  let F : Set Ω := {ω | ∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i}
  have hF_meas : MeasurableSet F := measurableSet_forall_hasFiniteRangeWalker h.measurable_X
  have hdisj : Disjoint R F :=
    disjoint_forall_isRecurrentWalker_forall_hasFiniteRangeWalker X
  have hae : (R ∪ F : Set Ω) =ᵐ[P] Set.univ := by
    filter_upwards [h.ae_all_recurrent_or_all_finiteRange hW_fin] with ω hω
    exact ⟨fun _ ↦ trivial, fun _ ↦ hω⟩
  rw [← measure_union hdisj hF_meas, measure_congr hae, measure_univ]

/-- Real-valued probability version of
`IsMultiWalkerERRW.prob_allRecurrent_add_prob_allFiniteRange_eq_one`. -/
theorem probReal_allRecurrent_add_probReal_allFiniteRange_eq_one (h : IsMultiWalkerERRW W x₀ X P)
    (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite) :
    P.real {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker X i} +
      P.real {ω | ∀ i : Fin K, ω ∈ HasFiniteRangeWalker X i} = 1 := by
  have h1 := congrArg ENNReal.toReal (h.prob_allRecurrent_add_prob_allFiniteRange_eq_one hW_fin)
  rwa [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one] at h1

end IsMultiWalkerERRW

/-- Specialization of `IsMultiWalkerERRW.prob_allRecurrent_add_prob_allFiniteRange_eq_one` to the
canonical Ionescu--Tulcea path-space measure `multiWalkerERRWMeasure`. -/
theorem prob_allRecurrent_add_prob_allFiniteRange_canonical (K : ℕ) [NeZero K]
    {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W) (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite)
    (x₀ : Fin K → ℤ) :
    let P := multiWalkerERRWMeasure K W hW x₀
    P {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker multiCoord i} +
      P {ω | ∀ i : Fin K, ω ∈ HasFiniteRangeWalker multiCoord i} = 1 :=
  (isMultiWalkerERRW_canonical K W hW x₀).prob_allRecurrent_add_prob_allFiniteRange_eq_one hW_fin

/-- Real-valued specialization of
`IsMultiWalkerERRW.probReal_allRecurrent_add_probReal_allFiniteRange_eq_one` to the canonical
path-space measure `multiWalkerERRWMeasure`. -/
theorem probReal_allRecurrent_add_probReal_allFiniteRange_canonical (K : ℕ) [NeZero K]
    {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W) (hW_fin : {z : ℤ | W z 0 ≠ 1}.Finite)
    (x₀ : Fin K → ℤ) :
    let P := multiWalkerERRWMeasure K W hW x₀
    P.real {ω | ∀ i : Fin K, ω ∈ IsRecurrentWalker multiCoord i} +
      P.real {ω | ∀ i : Fin K, ω ∈ HasFiniteRangeWalker multiCoord i} = 1 :=
  (isMultiWalkerERRW_canonical K W hW x₀).probReal_allRecurrent_add_probReal_allFiniteRange_eq_one
    hW_fin

end Papers.arxiv_2311_08796

end
