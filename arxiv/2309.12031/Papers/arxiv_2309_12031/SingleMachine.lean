module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12031.Simulation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Clairvoyant Scheduling on a Single Machine (Section 3)

Formalization of Section 3 (`non-clairvoyant single`) of `arXiv:2309.12031`:

* `IsPredecessorPartition`: any partition `{T(i)}_{i ∈ F(U)}` of unfinished jobs `U` assigning
  each unfinished job to an available predecessor.
* `dfsForest`, `alg1Rate`, `alg1Rule`: **Algorithm 1** (`alg1`), which computes a DFS forest
  over the available jobs `F_t` and sets `R_i(t) = w(T(i)) / w(U_t)`.
* `predecessorPartition_two_competitive`, `alg1_two_competitive`: **Theorem 3.1**
  (`thm:non-clrv-single`), proving `2`-competitiveness against every feasible preemptive
  single-machine schedule.
* `example1_completion_times`: **Example 1** (`exa:single machine non-clairvoyant`), verifying
  `C_1 = 10`, `C_2 = 17`, `C_3 = 14`, `C_4 = 18`.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset

/-! ### Predecessor partitions and Algorithm 1 -/

section PredecessorPartition

variable {J : Type*}

/-- A partition `{T(i)}_{i ∈ F(U)}` of the unfinished job set `U` such that every `j ∈ T(i)` is
reachable from `i` in the precedence graph (`arXiv:2309.12031`, Section 3). -/
structure IsPredecessorPartition [DecidableEq J] (I : SchedulingInstance J) (U : Finset J)
    (T : J → Finset J) : Prop where
  /-- Each tree `T(i)` is contained in `U`. -/
  subset_U : ∀ i ∈ I.available U, T i ⊆ U
  /-- Every job in `T(i)` is reachable from the available root `i`. -/
  reachable : ∀ i ∈ I.available U, ∀ j ∈ T i, I.Reachable i j
  /-- Trees rooted at distinct available jobs are disjoint. -/
  pairwiseDisjoint : (I.available U : Set J).PairwiseDisjoint T
  /-- The trees cover all unfinished jobs `U`. -/
  biUnion_eq : (I.available U).biUnion T = U

theorem IsPredecessorPartition.sum_weights [DecidableEq J] {I : SchedulingInstance J}
    {U : Finset J} {T : J → Finset J} (hT : IsPredecessorPartition I U T) :
    ∑ i ∈ I.available U, I.subsetWeight (T i) = I.subsetWeight U := by
  rw [← I.subsetWeight_biUnion hT.pairwiseDisjoint, hT.biUnion_eq]

/-- Auxiliary DFS loop of Algorithm 1 (`alg1`, `arXiv:2309.12031`, lines 195–200): iterates over
a list `L` of available jobs, assigning `T(i) = S(i) ∩ U'` and updating `U' ← U' \ T(i)`. -/
noncomputable def dfsForestAux [DecidableEq J] (I : SchedulingInstance J) :
    List J → Finset J → (J → Finset J)
  | [], _ => fun _ => ∅
  | i :: rest, U' => by
    classical
    let Ti := U'.filter fun j => I.Reachable i j
    exact Function.update (dfsForestAux I rest (U' \ Ti)) i Ti

private theorem dfsForestAux_spec [DecidableEq J] (I : SchedulingInstance J) :
    ∀ (L : List J) (U' : Finset J), L.Nodup →
      let T := dfsForestAux I L U'
      (∀ i ∈ L, T i ⊆ U') ∧
      (∀ i ∈ L, ∀ j ∈ T i, I.Reachable i j) ∧
      (∀ i₁ ∈ L, ∀ i₂ ∈ L, i₁ ≠ i₂ → Disjoint (T i₁) (T i₂)) ∧
      (∀ j ∈ U', (∃ i ∈ L, I.Reachable i j) → ∃ i ∈ L, j ∈ T i) := by
  classical
  intro L
  induction L with
  | nil =>
    intro U' _
    simp [dfsForestAux]
  | cons a rest ih =>
    intro U' hnd
    obtain ⟨ha_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    set Ta := U'.filter fun j => I.Reachable a j
    have hsub := ih (U' \ Ta) hnd_rest
    set Trest := dfsForestAux I rest (U' \ Ta)
    have hT_a : dfsForestAux I (a :: rest) U' a = Ta := by
      simp [dfsForestAux, Ta]
    have hT_ne : ∀ {x}, x ≠ a → dfsForestAux I (a :: rest) U' x = Trest x := by
      intro x hx
      simp [dfsForestAux, Ta, Trest, hx]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hirest
      · rw [hT_a]
        exact Finset.filter_subset _ _
      · have hne : i ≠ a := fun h => ha_not (h ▸ hirest)
        rw [hT_ne hne]
        exact (hsub.1 i hirest).trans Finset.sdiff_subset
    · intro i hi j hj
      rcases List.mem_cons.mp hi with rfl | hirest
      · rw [hT_a] at hj
        exact (Finset.mem_filter.mp hj).2
      · have hne : i ≠ a := fun h => ha_not (h ▸ hirest)
        rw [hT_ne hne] at hj
        exact hsub.2.1 i hirest j hj
    · intro i₁ hi₁ i₂ hi₂ hne
      rcases List.mem_cons.mp hi₁ with h1eq | h1 <;> rcases List.mem_cons.mp hi₂ with h2eq | h2
      · exact absurd (h1eq.trans h2eq.symm) hne
      · have h2ne : i₂ ≠ a := fun h => ha_not (h ▸ h2)
        rw [h1eq, hT_a, hT_ne h2ne]
        exact Finset.disjoint_of_subset_right (hsub.1 i₂ h2) disjoint_sdiff_self_right
      · have h1ne : i₁ ≠ a := fun h => ha_not (h ▸ h1)
        rw [h2eq, hT_a, hT_ne h1ne]
        exact Finset.disjoint_of_subset_left (hsub.1 i₁ h1) disjoint_sdiff_self_left
      · have h1ne : i₁ ≠ a := fun h => ha_not (h ▸ h1)
        have h2ne : i₂ ≠ a := fun h => ha_not (h ▸ h2)
        rw [hT_ne h1ne, hT_ne h2ne]
        exact hsub.2.2.1 i₁ h1 i₂ h2 hne
    · intro j hj ⟨i, hiL, hij⟩
      by_cases hja : I.Reachable a j
      · exact ⟨a, List.mem_cons_self, by rw [hT_a]; exact Finset.mem_filter.mpr ⟨hj, hja⟩⟩
      · have hj' : j ∈ U' \ Ta := by
          refine Finset.mem_sdiff.mpr ⟨hj, ?_⟩
          simp [Ta, hja]
        have hirest : i ∈ rest := by
          rcases List.mem_cons.mp hiL with rfl | h
          · exact absurd hij hja
          · exact h
        obtain ⟨k, hk, hjk⟩ := hsub.2.2.2 j hj' ⟨i, hirest, hij⟩
        have hkne : k ≠ a := fun h => ha_not (h ▸ hk)
        exact ⟨k, List.mem_cons_of_mem a hk, by rwa [hT_ne hkne]⟩

/-- The DFS forest computed by Algorithm 1 (`alg1`) for an ordering `L` of `F(U)`. -/
noncomputable def dfsForest [DecidableEq J] (I : SchedulingInstance J) (U : Finset J)
    (L : List J) : J → Finset J :=
  dfsForestAux I L U

theorem dfsForest_isPredecessorPartition [Finite J] [DecidableEq J] (I : SchedulingInstance J)
    (U : Finset J) {L : List J} (hnd : L.Nodup) (hmem : ∀ i, i ∈ L ↔ i ∈ I.available U) :
    IsPredecessorPartition I U (dfsForest I U L) := by
  have hspec := dfsForestAux_spec I L U hnd
  refine
    { subset_U := fun i hi => hspec.1 i ((hmem i).mpr hi)
      reachable := fun i hi => hspec.2.1 i ((hmem i).mpr hi)
      pairwiseDisjoint := fun i₁ hi₁ i₂ hi₂ hne =>
        hspec.2.2.1 i₁ ((hmem i₁).mpr hi₁) i₂ ((hmem i₂).mpr hi₂) hne
      biUnion_eq := ?_ }
  ext j
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hiF, hjTi⟩
    exact hspec.1 i ((hmem i).mpr hiF) hjTi
  · intro hjU
    obtain ⟨i, hiF, hij⟩ := I.exists_available_reachable hjU
    obtain ⟨k, hkL, hjk⟩ := hspec.2.2.2 j hjU ⟨i, (hmem i).mpr hiF, hij⟩
    exact ⟨k, (hmem k).mp hkL, hjk⟩

/-- Single-machine processing rates defined by a predecessor partition `T`:
`R_i = w(T(i)) / w(U)` when `w(U) > 0`, and rate `1` on an arbitrary available job when `w(U) = 0`
(where remaining jobs have zero weight and do not affect the objective). -/
noncomputable def partitionRate (I : SchedulingInstance J) (U : Finset J) (T : J → Finset J) :
    J → ℝ := by
  classical
  exact if 0 < I.subsetWeight U then
    fun i => if i ∈ I.available U then I.subsetWeight (T i) / I.subsetWeight U else 0
  else if hF : (I.available U).Nonempty then
    fun i => if i = hF.choose then 1 else 0
  else fun _ => 0

theorem partitionRate_of_weight_pos_mem {I : SchedulingInstance J} {U : Finset J} {T : J → Finset J}
    (hw : 0 < I.subsetWeight U) {i : J} (hi : i ∈ I.available U) :
    partitionRate I U T i = I.subsetWeight (T i) / I.subsetWeight U := by
  classical
  simp [partitionRate, hw, hi]

theorem partitionRate_of_weight_pos_not_mem {I : SchedulingInstance J} {U : Finset J}
    {T : J → Finset J} (hw : 0 < I.subsetWeight U) {i : J} (hi : i ∉ I.available U) :
    partitionRate I U T i = 0 := by
  classical
  simp [partitionRate, hw, hi]

/-- A single-machine rate rule `rule` is a **predecessor-partition rule** if on every nonempty
upward-closed set `U` with `w(U) > 0`, its rates are given by `w(T(i)) / w(U)` for some
`IsPredecessorPartition I U T`. -/
def IsPredecessorPartitionRule [Fintype J] [DecidableEq J] (I : SchedulingInstance J)
    (rule : RateRule I 1) : Prop :=
  ∀ U : Finset J, I.IsUpwardClosed U → 0 < I.subsetWeight U →
    ∃ T : J → Finset J, IsPredecessorPartition I U T ∧
      ∀ i ∈ I.available U, rule.rate U i = I.subsetWeight (T i) / I.subsetWeight U

/-- Build a `RateRule I 1` from any choice of predecessor partition `T_of U` for each
upward-closed `U`. -/
noncomputable def mkPredecessorPartitionRule [Fintype J] [DecidableEq J] (I : SchedulingInstance J)
    (T_of : Finset J → J → Finset J)
    (hT : ∀ U, I.IsUpwardClosed U → IsPredecessorPartition I U (T_of U)) :
    RateRule I 1 where
  rate U := partitionRate I U (T_of U)
  rate_nonneg U _ j := by
    classical
    unfold partitionRate
    by_cases hw : 0 < I.subsetWeight U
    · simp only [hw, ↓reduceIte]
      by_cases hjF : j ∈ I.available U
      · simp only [hjF, ↓reduceIte]
        exact div_nonneg (I.subsetWeight_nonneg _) hw.le
      · simp [hjF]
    · simp only [hw, ↓reduceIte]
      split_ifs
      · dsimp only; split_ifs <;> norm_num
      · norm_num
  rate_le_one U hU j := by
    classical
    unfold partitionRate
    by_cases hw : 0 < I.subsetWeight U
    · simp only [hw, ↓reduceIte]
      by_cases hjF : j ∈ I.available U
      · simp only [hjF, ↓reduceIte]
        exact (div_le_one hw).mpr (I.subsetWeight_mono ((hT U hU).subset_U j hjF))
      · simp [hjF]
    · simp only [hw, ↓reduceIte]
      split_ifs
      · dsimp only; split_ifs <;> norm_num
      · norm_num
  sum_rate_le U hU := by
    classical
    by_cases hw : 0 < I.subsetWeight U
    · simp only [Nat.cast_one]
      have hsub : ∑ x : J, partitionRate I U (T_of U) x =
          ∑ x ∈ I.available U, partitionRate I U (T_of U) x :=
        (Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
          partitionRate_of_weight_pos_not_mem hw hx).symm
      rw [hsub]
      have hcongr : ∑ x ∈ I.available U, partitionRate I U (T_of U) x =
          (∑ x ∈ I.available U, I.subsetWeight (T_of U x)) / I.subsetWeight U := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x hx => partitionRate_of_weight_pos_mem hw hx
      rw [hcongr, (hT U hU).sum_weights, div_self hw.ne']
    · unfold partitionRate
      simp only [hw, ↓reduceIte, Nat.cast_one]
      split_ifs with hF
      · dsimp only
        rw [Finset.sum_eq_single hF.choose (fun x _ hx => by simp [hx])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
      · simp
  rate_zero_of_not_available U _ j hj := by
    classical
    unfold partitionRate
    by_cases hw : 0 < I.subsetWeight U
    · simp [hw, hj]
    · simp only [hw, ↓reduceIte]
      split_ifs with hF
      · dsimp only
        split_ifs with hEq
        · exact absurd (hEq ▸ hF.choose_spec) hj
        · rfl
      · rfl
  exists_pos_rate U hU hne := by
    classical
    by_cases hw : 0 < I.subsetWeight U
    · by_contra hall
      push Not at hall
      have hsum0 : ∑ i ∈ I.available U, I.subsetWeight (T_of U i) / I.subsetWeight U ≤ 0 :=
        Finset.sum_nonpos fun i hi => by
          rw [← partitionRate_of_weight_pos_mem (T := T_of U) hw hi]
          exact hall i hi
      rw [← Finset.sum_div, (hT U hU).sum_weights, div_self hw.ne'] at hsum0
      linarith
    · have hF : (I.available U).Nonempty := I.available_nonempty hne
      refine ⟨hF.choose, hF.choose_spec, ?_⟩
      unfold partitionRate
      simp only [hw, ↓reduceIte, hF, ↓reduceDIte, ↓reduceIte, zero_lt_one]

theorem mkPredecessorPartitionRule_isPredecessorPartitionRule [Fintype J] [DecidableEq J]
    (I : SchedulingInstance J) (T_of : Finset J → J → Finset J)
    (hT : ∀ U, I.IsUpwardClosed U → IsPredecessorPartition I U (T_of U)) :
    IsPredecessorPartitionRule I (mkPredecessorPartitionRule I T_of hT) := by
  intro U hU hw
  refine ⟨T_of U, hT U hU, fun i hi => ?_⟩
  exact partitionRate_of_weight_pos_mem hw hi

/-- **Algorithm 1** (`alg1`, `arXiv:2309.12031`, Section 3) as a non-clairvoyant single-machine
`RateRule`, parameterized by any chosen ordering `order U` of the available jobs `F(U)`. -/
noncomputable def alg1Rule [Fintype J] [DecidableEq J] (I : SchedulingInstance J)
    (order : Finset J → List J)
    (hnd : ∀ U, (order U).Nodup)
    (hmem : ∀ U i, i ∈ order U ↔ i ∈ I.available U) :
    RateRule I 1 :=
  mkPredecessorPartitionRule I (fun U => dfsForest I U (order U))
    (fun U _ => dfsForest_isPredecessorPartition I U (hnd U) (hmem U))

theorem alg1Rule_isPredecessorPartitionRule [Fintype J] [DecidableEq J] (I : SchedulingInstance J)
    (order : Finset J → List J)
    (hnd : ∀ U, (order U).Nodup)
    (hmem : ∀ U i, i ∈ order U ↔ i ∈ I.available U) :
    IsPredecessorPartitionRule I (alg1Rule I order hnd hmem) :=
  mkPredecessorPartitionRule_isPredecessorPartitionRule I _ _

end PredecessorPartition

/-! ### Quadratic sum lower bound and Theorem 3.1 -/

/-- Elementary quadratic identity used in the proofs of Theorem 3.1 (`main.tex:251`) and
Lemma 4.2 (`main.tex:429`): for any linear order on a finite set `F` and weights `a : α → ℝ`,
`∑_{i ∈ F} a i * ∑_{k ∈ F, k ≤ i} a k ≥ (1 / 2) * (∑_{i ∈ F} a i)^2`. -/
theorem half_sq_sum_le_triangular_sum {α : Type*} (F : Finset α)
    (a : α → ℝ) (ord : α → ℕ) (hinj : ∀ x ∈ F, ∀ y ∈ F, ord x = ord y → x = y) :
    (1 / 2 : ℝ) * (∑ i ∈ F, a i) ^ 2 ≤
      ∑ i ∈ F, a i * ∑ k ∈ F with ord k ≤ ord i, a k := by
  classical
  have hsq_nonneg : 0 ≤ ∑ i ∈ F, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hdouble : 2 * ∑ i ∈ F, a i * ∑ k ∈ F with ord k ≤ ord i, a k =
      (∑ i ∈ F, a i) ^ 2 + ∑ i ∈ F, a i ^ 2 := by
    have h1 : ∑ i ∈ F, a i * ∑ k ∈ F with ord k ≤ ord i, a k =
        ∑ i ∈ F, ∑ k ∈ F, if ord k ≤ ord i then a i * a k else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    have h2 : ∑ i ∈ F, ∑ k ∈ F, (if ord k ≤ ord i then a i * a k else 0) =
        ∑ i ∈ F, ∑ k ∈ F, (if ord i ≤ ord k then a i * a k else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
        split_ifs <;> ring
    have hpair : ∀ i ∈ F, ∀ k ∈ F,
        (if ord k ≤ ord i then a i * a k else 0) + (if ord i ≤ ord k then a i * a k else 0) =
          a i * a k + (if i = k then a i ^ 2 else 0) := by
      intro i hi k hk
      by_cases hik : i = k
      · subst hik; simp [sq]
      · have hne : ord i ≠ ord k := fun h => hik (hinj i hi k hk h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hlt.le, not_le.mpr hlt, hik]
        · simp [hgt.le, not_le.mpr hgt, hik]
    have hsum_add : 2 * ∑ i ∈ F, a i * ∑ k ∈ F with ord k ≤ ord i, a k =
        ∑ i ∈ F, ∑ k ∈ F, (a i * a k + (if i = k then a i ^ 2 else 0)) := by
      calc 2 * ∑ i ∈ F, a i * ∑ k ∈ F with ord k ≤ ord i, a k
          = (∑ i ∈ F, ∑ k ∈ F, if ord k ≤ ord i then a i * a k else 0) +
            (∑ i ∈ F, ∑ k ∈ F, if ord i ≤ ord k then a i * a k else 0) := by
              rw [h1, ← h2]; ring
        _ = ∑ i ∈ F, ∑ k ∈ F,
            ((if ord k ≤ ord i then a i * a k else 0) +
              (if ord i ≤ ord k then a i * a k else 0)) := by
              simp only [Finset.sum_add_distrib]
        _ = ∑ i ∈ F, ∑ k ∈ F, (a i * a k + (if i = k then a i ^ 2 else 0)) :=
              Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => hpair i hi k hk
    rw [hsum_add]
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_ite_eq F i]
      exact ite_eq_left hi
  linarith

section Theorem31

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Core induction of **Theorem 3.1** (`thm:non-clrv-single`, `arXiv:2309.12031`, lines 238–259):
on any upward-closed subset `U` with remaining processing times `rem ≥ 0`, every
predecessor-partition rule achieves total weighted completion time at most twice that of any
topological ordering `σ` of `U`. -/
theorem simulateFrom_weightedCompletion_le_two_mul_topo (I : SchedulingInstance J)
    (rule : RateRule I 1) (hrule : IsPredecessorPartitionRule I rule)
    {U : Finset J} (hU : I.IsUpwardClosed U) {rem : J → ℝ} (hrem : ∀ i ∈ U, 0 ≤ rem i)
    (ord : J → ℕ)
    (hinj : ∀ x ∈ U, ∀ y ∈ U, ord x = ord y → x = y)
    (hord : ∀ x ∈ U, ∀ y ∈ U, I.prec x y → ord x < ord y) :
    ∑ j ∈ U, I.w j * (simulateFrom I rule U hU 0 rem).completion j ≤
      2 * ∑ j ∈ U, I.w j * (∑ k ∈ U with ord k ≤ ord j, rem k) := by
  suffices h : ∀ (n : ℕ) (U : Finset J) (hU : I.IsUpwardClosed U), U.card = n →
      ∀ (rem : J → ℝ), (∀ i ∈ U, 0 ≤ rem i) →
        ∀ (ord : J → ℕ), (∀ x ∈ U, ∀ y ∈ U, ord x = ord y → x = y) →
        (∀ x ∈ U, ∀ y ∈ U, I.prec x y → ord x < ord y) →
        ∑ j ∈ U, I.w j * (simulateFrom I rule U hU 0 rem).completion j ≤
          2 * ∑ j ∈ U, I.w j * (∑ k ∈ U with ord k ≤ ord j, rem k) from
    h U.card U hU rfl rem hrem ord hinj hord
  intro n
  induction n with
  | zero =>
    intro U _ hcard _ _ _ _ _
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU0
    simp
  | succ n ih =>
    intro U hU hcard rem hrem ord hinj hord
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hw0 : I.subsetWeight U ≤ 0
    · have hw_zero : ∀ j ∈ U, I.w j = 0 := by
        have hsum0 : ∑ j ∈ U, I.w j = 0 := by
          rw [← I.subsetWeight_eq_sum]
          exact le_antisymm hw0 (I.subsetWeight_nonneg U)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => I.w_nonneg j).mp hsum0
      have hL : ∑ j ∈ U, I.w j * (simulateFrom I rule U hU 0 rem).completion j = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [hw_zero j hj]
      have hR : ∑ j ∈ U, I.w j * (∑ k ∈ U with ord k ≤ ord j, rem k) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [hw_zero j hj]
      rw [hL, hR]
      linarith
    · have hwpos : 0 < I.subsetWeight U := lt_of_not_ge hw0
      obtain ⟨T, hT, hrateT⟩ := hrule U hU hwpos
      have hs := simulateFrom_nonempty I rule hU hne 0 hrem
      set r := rule.rate U
      set hpos := rule.exists_pos_rate U hU hne
      set ev := nextEvent I U rem r hpos
      set j₀ := ev.1
      set Δ := ev.2
      have hspec := nextEvent_spec hpos hrem (rule.rate_nonneg U hU)
      have hj₀F : j₀ ∈ I.available U := hspec.1
      have hj₀U : j₀ ∈ U := I.available_subset U hj₀F
      have hΔ0 : 0 ≤ Δ := hspec.2.1
      let U' := U.erase j₀
      have hU'card : U'.card = n := by
        rw [Finset.card_erase_of_mem hj₀U, hcard]; omega
      let hU' := I.isUpwardClosed_erase hU hj₀F
      let rem' : J → ℝ := fun i => if i ∈ I.available U then rem i - r i * Δ else rem i
      have hrem' : ∀ i ∈ U', 0 ≤ rem' i := by
        intro i hi
        dsimp only [rem']
        split_ifs with hiF
        · linarith [hspec.2.2.1 i hiF]
        · exact hrem i (Finset.mem_of_mem_erase hi)
      -- Step 1: Decompose LHS using `simulateFrom_shift`.
      have hshift := simulateFrom_shift I rule hU' Δ hrem'
      have hcomp_eq : (simulateFrom I rule U hU 0 rem).completion =
          fun k => if k = j₀ then 0 + Δ
            else (simulateFrom I rule U' hU' (0 + Δ) rem').completion k :=
        hs.2.1
      have hLHS : ∑ j ∈ U, I.w j * (simulateFrom I rule U hU 0 rem).completion j =
          I.subsetWeight U * Δ +
            ∑ j ∈ U', I.w j * (simulateFrom I rule U' hU' 0 rem').completion j := by
        rw [hcomp_eq, ← Finset.add_sum_erase _ _ hj₀U]
        dsimp only
        rw [ite_eq_left rfl, zero_add]
        have hsumU' : ∑ j ∈ U', I.w j *
            (if j = j₀ then Δ else (simulateFrom I rule U' hU' Δ rem').completion j) =
            ∑ j ∈ U', I.w j * Δ +
              ∑ j ∈ U', I.w j * (simulateFrom I rule U' hU' 0 rem').completion j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          rw [ite_eq_right hjne, hshift.1 j hj]
          ring
        change I.w j₀ * Δ + ∑ j ∈ U', I.w j *
            (if j = j₀ then Δ else (simulateFrom I rule U' hU' Δ rem').completion j) = _
        rw [hsumU']
        have hwsplit : I.subsetWeight U = I.w j₀ + ∑ j ∈ U', I.w j := by
          rw [I.subsetWeight_eq_sum]
          exact (Finset.add_sum_erase U I.w hj₀U).symm
        rw [hwsplit, add_mul, Finset.sum_mul]
        ring
      -- Step 2: Lower-bound the topological schedule on `U` by `U'` plus the shortening term.
      have hord_reach : ∀ x ∈ U, ∀ y ∈ U, I.Reachable x y → ord x ≤ ord y := by
        intro x hx y hy hxy
        have hrel := I.reachable_iff.mp hxy
        clear hxy
        induction hrel with
        | refl => exact le_rfl
        | @tail b c hab hbc ih' =>
          have hbU : b ∈ U :=
            SchedulingInstance.IsUpwardClosed.mem_of_reachable I hU hx (I.reachable_iff.mpr hab)
          exact (ih' hbU).trans (hord b hbU c hy hbc).le
      have hshorten_U' : ∀ j ∈ U',
          (∑ k ∈ U with ord k ≤ ord j, rem k) - (∑ k ∈ U' with ord k ≤ ord j, rem' k) =
            ∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ := by
        intro j hj
        have hdiff_k : ∀ k ∈ U,
            rem k - (if k = j₀ then 0 else rem' k) =
              if k ∈ I.available U then r k * Δ else 0 := by
          intro k _
          by_cases hkj₀ : k = j₀
          · rw [ite_eq_left hkj₀, hkj₀, ite_eq_left hj₀F, sub_zero]
            exact hspec.2.2.2.1.symm
          · rw [ite_eq_right hkj₀]
            dsimp only [rem']
            split_ifs <;> ring
        have hU'_eq : ∑ k ∈ U' with ord k ≤ ord j, rem' k =
            ∑ k ∈ U with ord k ≤ ord j, (if k = j₀ then 0 else rem' k) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          rw [← Finset.add_sum_erase U
            (fun k => if ord k ≤ ord j then (if k = j₀ then 0 else rem' k) else 0) hj₀U]
          rw [ite_eq_left rfl, ite_self, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [ite_eq_right (Finset.mem_erase.mp hk).1]
        rw [hU'_eq, ← Finset.sum_sub_distrib]
        calc ∑ k ∈ U with ord k ≤ ord j, (rem k - if k = j₀ then 0 else rem' k)
            = ∑ k ∈ U with ord k ≤ ord j, (if k ∈ I.available U then r k * Δ else 0) :=
              Finset.sum_congr rfl fun k hk => hdiff_k k (Finset.mem_filter.mp hk).1
          _ = ∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ := by
              rw [Finset.sum_filter, Finset.sum_filter]
              rw [← Finset.sum_subset (I.available_subset U)
                (fun k _ hkF => by simp [hkF])]
              refine Finset.sum_congr rfl fun k hkF => by simp [hkF]
      have hshorten_j₀ :
          ∑ k ∈ I.available U with ord k ≤ ord j₀, r k * Δ ≤
            ∑ k ∈ U with ord k ≤ ord j₀, rem k := by
        calc ∑ k ∈ I.available U with ord k ≤ ord j₀, r k * Δ
            ≤ ∑ k ∈ I.available U with ord k ≤ ord j₀, rem k :=
              Finset.sum_le_sum fun k hk => hspec.2.2.1 k (Finset.mem_filter.mp hk).1
          _ ≤ ∑ k ∈ U with ord k ≤ ord j₀, rem k :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset_filter _ (I.available_subset U))
                fun k hk _ => hrem k (Finset.mem_filter.mp hk).1
      have hRHS_split :
          ∑ j ∈ U', I.w j * (∑ k ∈ U' with ord k ≤ ord j, rem' k) +
            ∑ j ∈ U, I.w j * (∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) ≤
          ∑ j ∈ U, I.w j * (∑ k ∈ U with ord k ≤ ord j, rem k) := by
        rw [← Finset.add_sum_erase U (fun j => I.w j * ∑ k ∈ U with ord k ≤ ord j, rem k) hj₀U]
        rw [← Finset.add_sum_erase U
          (fun j => I.w j * ∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) hj₀U]
        have hsum_eq : ∑ j ∈ U', I.w j * (∑ k ∈ U' with ord k ≤ ord j, rem' k) +
            ∑ j ∈ U', I.w j * (∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) =
            ∑ j ∈ U', I.w j * (∑ k ∈ U with ord k ≤ ord j, rem k) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hsh := hshorten_U' j hj
          have hadd : (∑ k ∈ U' with ord k ≤ ord j, rem' k) +
              (∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) =
              ∑ k ∈ U with ord k ≤ ord j, rem k := by linarith
          rw [← mul_add, hadd]
        have hj₀_term := mul_le_mul_of_nonneg_left hshorten_j₀ (I.w_nonneg j₀)
        linarith
      -- Step 3: Bound the shortening sum by `(1 / 2) * w(U) * Δ`.
      have hshort_lb :
          (1 / 2 : ℝ) * I.subsetWeight U * Δ ≤
            ∑ j ∈ U, I.w j * (∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) := by
        have hrew : ∑ j ∈ U, I.w j * (∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) =
            (Δ / I.subsetWeight U) *
              ∑ i ∈ I.available U, ∑ j ∈ T i, I.w j *
                (∑ k ∈ I.available U with ord k ≤ ord j, I.subsetWeight (T k)) := by
          have hbi : ∑ j ∈ U, I.w j * (∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) =
              ∑ j ∈ (I.available U).biUnion T,
                I.w j * (∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ) := by
            rw [hT.biUnion_eq]
          rw [hbi, Finset.sum_biUnion hT.pairwiseDisjoint, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hiF => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hinner : ∑ k ∈ I.available U with ord k ≤ ord j, r k * Δ =
              (Δ / I.subsetWeight U) *
                ∑ k ∈ I.available U with ord k ≤ ord j, I.subsetWeight (T k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkF : k ∈ I.available U := (Finset.mem_filter.mp hk).1
            have hrk : r k = I.subsetWeight (T k) / I.subsetWeight U := hrateT k hkF
            rw [hrk]
            ring
          rw [hinner]
          ring
        have hstep_reach :
            ∑ i ∈ I.available U, I.subsetWeight (T i) *
              (∑ k ∈ I.available U with ord k ≤ ord i, I.subsetWeight (T k)) ≤
            ∑ i ∈ I.available U, ∑ j ∈ T i, I.w j *
              (∑ k ∈ I.available U with ord k ≤ ord j, I.subsetWeight (T k)) := by
          refine Finset.sum_le_sum fun i hiF => ?_
          rw [I.subsetWeight_eq_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun j hjTi => ?_
          refine mul_le_mul_of_nonneg_left ?_ (I.w_nonneg j)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => I.subsetWeight_nonneg _
          intro k hk
          simp only [Finset.mem_filter] at hk ⊢
          have hij : I.Reachable i j := hT.reachable i hiF j hjTi
          have hord_ij : ord i ≤ ord j :=
            hord_reach i (I.available_subset U hiF) j (hT.subset_U i hiF hjTi) hij
          exact ⟨hk.1, hk.2.trans hord_ij⟩
        have hquad := half_sq_sum_le_triangular_sum (I.available U)
          (fun i => I.subsetWeight (T i)) ord
          (fun x hx y hy => hinj x (I.available_subset U hx) y (I.available_subset U hy))
        rw [hT.sum_weights] at hquad
        rw [hrew]
        have hfac : 0 ≤ Δ / I.subsetWeight U := div_nonneg hΔ0 hwpos.le
        have hmul := mul_le_mul_of_nonneg_left (hquad.trans hstep_reach) hfac
        have hsimp : (Δ / I.subsetWeight U) * ((1 / 2 : ℝ) * I.subsetWeight U ^ 2) =
            (1 / 2 : ℝ) * I.subsetWeight U * Δ := by
          field_simp [hwpos.ne']
        linarith
      -- Step 4: Apply induction hypothesis to `U'`.
      have hIH := ih U' hU' hU'card rem' hrem' ord
        (fun x hx y hy => hinj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
        (fun x hx y hy => hord x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      linarith

/-- **Generalized Theorem 3.1**: Every single-machine predecessor-partition rate rule is
`2`-competitive against every feasible preemptive single-machine schedule `S`. -/
theorem predecessorPartition_two_competitive (I : SchedulingInstance J)
    (rule : RateRule I 1) (hrule : IsPredecessorPartitionRule I rule)
    (S : SingleMachineSchedule I) :
    (simulateSingleSchedule I rule).objective ≤ 2 * S.objective := by
  obtain ⟨σ, htopo, hle⟩ := I.exists_topoOrder_completion_le zero_lt_one S
  have hbound := simulateFrom_weightedCompletion_le_two_mul_topo I rule hrule
    I.isUpwardClosed_univ (fun i _ => I.p_nonneg i) (fun j => (σ.symm j).val)
    (fun x _ y _ h => σ.symm.injective (Fin.ext h))
    (fun x _ y _ h => SchedulingInstance.IsTopoOrder.prec_lt I htopo h)
  have htopo_eq : ∀ j : J, (∑ k ∈ Finset.univ with (σ.symm k).val ≤ (σ.symm j).val, I.p k) =
      I.topoCompletion 1 σ j := by
    intro j
    rw [I.topoCompletion_eq_div, div_one]
    refine Finset.sum_bij (fun k _ => σ.symm k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact Fin.le_iff_val_le_val.mpr hk
    · intro k₁ _ k₂ _ h
      exact σ.symm.injective h
    · intro a ha
      refine ⟨σ a, ?_, σ.symm_apply_apply a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simpa using Fin.le_iff_val_le_val.mp ha
    · intro k _
      simp
  have hobj_eq : (simulateSingleSchedule I rule).objective =
      ∑ j ∈ Finset.univ,
        I.w j * (simulateFrom I rule Finset.univ I.isUpwardClosed_univ 0 I.p).completion j := by
    rw [FeasibleSchedule.objective_eq_sum, simulateSingleSchedule_completion,
      simulate_eq_simulateFrom]
  calc (simulateSingleSchedule I rule).objective
      ≤ 2 * ∑ j ∈ Finset.univ, I.w j *
          (∑ k ∈ Finset.univ with (σ.symm k).val ≤ (σ.symm j).val, I.p k) := by
        rwa [hobj_eq]
    _ = 2 * I.weightedCompletionTime (I.topoCompletion 1 σ) := by
        rw [I.weightedCompletionTime_eq_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [htopo_eq j]
    _ ≤ 2 * S.objective := by
        rw [I.weightedCompletionTime_eq_sum, S.objective_eq_sum]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (I.w_nonneg j)

/-- **Theorem 3.1** (`thm:non-clrv-single`, `arXiv:2309.12031`, Section 3):
Using Algorithm 1 at time `0` and at the first `n - 1` job completion times is a `2`-competitive
non-clairvoyant strategy for total weighted completion time minimization on a single machine. -/
theorem alg1_two_competitive (I : SchedulingInstance J)
    (order : Finset J → List J)
    (hnd : ∀ U, (order U).Nodup)
    (hmem : ∀ U i, i ∈ order U ↔ i ∈ I.available U)
    (S : SingleMachineSchedule I) :
    (simulateSingleSchedule I (alg1Rule I order hnd hmem)).objective ≤ 2 * S.objective :=
  predecessorPartition_two_competitive I (alg1Rule I order hnd hmem)
    (alg1Rule_isPredecessorPartitionRule I order hnd hmem) S

end Theorem31

/-! ### Example 1 (`exa:single machine non-clairvoyant`) -/

section Example1

/-- Instance from **Example 1** (`exa:single machine non-clairvoyant`, `arXiv:2309.12031`,
lines 207–233): 4 jobs with `w = (1, 2, 1, 1)`, `p = (6, 4, 3, 5)`, and single precedence
constraint `1 → 2` (indexed `0 → 1` in `Fin 4`). -/
@[expose] def example1Instance : SchedulingInstance (Fin 4) where
  p := ![6, 4, 3, 5]
  w := ![1, 2, 1, 1]
  prec i j := i = 0 ∧ j = 1
  p_nonneg j := by fin_cases j <;> norm_num
  w_nonneg j := by fin_cases j <;> norm_num
  acyclic j h := by
    have hlt : ∀ {a b : Fin 4}, Relation.TransGen (fun i j : Fin 4 => i = 0 ∧ j = 1) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩; decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩; exact Nat.lt_trans ih (by decide)
    exact Nat.lt_irrefl j.val (hlt h)

theorem example1Instance_p : example1Instance.p = ![6, 4, 3, 5] := rfl

theorem example1Instance_w : example1Instance.w = ![1, 2, 1, 1] := rfl

theorem example1Instance_prec (i j : Fin 4) : example1Instance.prec i j ↔ i = 0 ∧ j = 1 := Iff.rfl

/-- Decidability of the precedence relation of `example1Instance`. -/
instance instDecidableRelExample1Prec : DecidableRel example1Instance.prec :=
  fun i j => decidable_of_iff (i = 0 ∧ j = 1) (example1Instance_prec i j).symm

/-- Canonical ordering of available jobs in `Fin n` by ascending index. -/
noncomputable def finOrder {n : ℕ} (I : SchedulingInstance (Fin n)) (U : Finset (Fin n)) :
    List (Fin n) := by
  classical exact (List.finRange n).filter fun i => decide (i ∈ I.available U)

theorem finOrder_nodup {n : ℕ} (I : SchedulingInstance (Fin n)) (U : Finset (Fin n)) :
    (finOrder I U).Nodup := by
  classical
  exact (List.nodup_finRange n).filter _

theorem mem_finOrder {n : ℕ} (I : SchedulingInstance (Fin n)) (U : Finset (Fin n)) (i : Fin n) :
    i ∈ finOrder I U ↔ i ∈ I.available U := by
  classical
  simp [finOrder]

/-- **Example 1 verification** (`exa:single machine non-clairvoyant`, `arXiv:2309.12031`,
line 216): Algorithm 1 on `example1Instance` produces completion times
`C_1 = 10`, `C_2 = 17`, `C_3 = 14`, `C_4 = 18` (and objective `1*10 + 2*17 + 1*14 + 1*18 = 76`). -/
theorem example1_completion_times :
    let sim := simulate example1Instance
      (alg1Rule example1Instance (finOrder example1Instance)
        (finOrder_nodup example1Instance) (mem_finOrder example1Instance))
    sim.completion 0 = 10 ∧ sim.completion 1 = 17 ∧
      sim.completion 2 = 14 ∧ sim.completion 3 = 18 := by
  classical
  set I := example1Instance
  set rule := alg1Rule I (finOrder I) (finOrder_nodup I) (mem_finOrder I)
  have hreach : ∀ a b : Fin 4, I.Reachable a b ↔ a = b ∨ (a = 0 ∧ b = 1) := by
    intro a b
    constructor
    · intro h
      have hrel := I.reachable_iff.mp h
      clear h
      induction hrel with
      | refl => exact Or.inl rfl
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨rfl, rfl⟩
        rcases ih with rfl | ⟨rfl, h01⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd h01 (by decide)
    · rintro (rfl | ⟨rfl, rfl⟩)
      · exact I.reachable_refl _
      · exact I.reachable_of_prec ⟨rfl, rfl⟩
  -- Phase 1: U₀ = {0, 1, 2, 3}, F₀ = {0, 2, 3}, rates (3/5, 0, 1/5, 1/5), j₀ = 0, Δ₀ = 10.
  set U0 : Finset (Fin 4) := Finset.univ
  have hF0 : I.available U0 = {0, 2, 3} := by
    ext x; fin_cases x <;> simp [SchedulingInstance.mem_available, U0, I, example1Instance]
  have hord0 : finOrder I U0 = [0, 2, 3] := by
    simp [finOrder, hF0, List.finRange]
  have hr0 : rule.rate U0 = ![3 / 5, 0, 1 / 5, 1 / 5] := by
    ext x
    have hw0 : I.subsetWeight U0 = 5 := by
      rw [I.subsetWeight_eq_sum]
      simp [U0, Fin.sum_univ_four, I, example1Instance]
      norm_num
    have hT0 : dfsForest I U0 (finOrder I U0) 0 = {0, 1} ∧
        dfsForest I U0 (finOrder I U0) 2 = {2} ∧
        dfsForest I U0 (finOrder I U0) 3 = {3} := by
      simp only [dfsForest, hord0, dfsForestAux]
      refine ⟨?_, ?_, ?_⟩
      · ext y; fin_cases y <;> simp [U0, hreach]
      · ext y; fin_cases y <;> simp [U0, hreach]
      · ext y; fin_cases y <;> simp [U0, hreach]
    have h0 : rule.rate U0 0 = 3 / 5 := by
      change partitionRate I U0 (dfsForest I U0 (finOrder I U0)) 0 = 3 / 5
      rw [partitionRate_of_weight_pos_mem (by linarith) (by rw [hF0]; simp), hw0, hT0.1]
      simp [SchedulingInstance.subsetWeight_eq_sum, I, example1Instance]; norm_num
    have h1 : rule.rate U0 1 = 0 := by
      change partitionRate I U0 (dfsForest I U0 (finOrder I U0)) 1 = 0
      exact partitionRate_of_weight_pos_not_mem (by linarith) (by rw [hF0]; simp)
    have h2 : rule.rate U0 2 = 1 / 5 := by
      change partitionRate I U0 (dfsForest I U0 (finOrder I U0)) 2 = 1 / 5
      rw [partitionRate_of_weight_pos_mem (by linarith) (by rw [hF0]; simp), hw0, hT0.2.1]
      simp [SchedulingInstance.subsetWeight_eq_sum, I, example1Instance]
    have h3 : rule.rate U0 3 = 1 / 5 := by
      change partitionRate I U0 (dfsForest I U0 (finOrder I U0)) 3 = 1 / 5
      rw [partitionRate_of_weight_pos_mem (by linarith) (by rw [hF0]; simp), hw0, hT0.2.2]
      simp [SchedulingInstance.subsetWeight_eq_sum, I, example1Instance]
    fin_cases x <;> simp [h0, h1, h2, h3]
  have hne0 : U0.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hstep0 := simulateFrom_nonempty I rule I.isUpwardClosed_univ hne0 0 (fun i _ => I.p_nonneg i)
  have hev0 : nextEvent I U0 I.p (rule.rate U0)
      (rule.exists_pos_rate U0 I.isUpwardClosed_univ hne0) = (0, 10) := by
    have hsp := nextEvent_spec (rule.exists_pos_rate U0 I.isUpwardClosed_univ hne0)
      (fun i _ => I.p_nonneg i) (rule.rate_nonneg U0 I.isUpwardClosed_univ)
    set ev := nextEvent I U0 I.p (rule.rate U0) (rule.exists_pos_rate U0 I.isUpwardClosed_univ hne0)
    have h0le : rule.rate U0 0 * ev.2 ≤ I.p 0 := hsp.2.2.1 0 (by rw [hF0]; simp)
    have h2le : rule.rate U0 2 * ev.2 ≤ I.p 2 := hsp.2.2.1 2 (by rw [hF0]; simp)
    have h3le : rule.rate U0 3 * ev.2 ≤ I.p 3 := hsp.2.2.1 3 (by rw [hF0]; simp)
    have hmem0 : ev.1 ∈ ({0, 2, 3} : Finset (Fin 4)) := hF0 ▸ hsp.1
    have heq := hsp.2.2.2.1
    rw [hr0] at h0le h2le h3le heq
    have hΔle : ev.2 ≤ 10 := by
      simp only [I, example1Instance, Matrix.cons_val_zero] at h0le
      linarith
    have h1 : ev.1 = 0 := by
      rcases Finset.mem_insert.mp hmem0 with h | h
      · exact h
      · rcases Finset.mem_insert.mp h with h | h
        · rw [h] at heq
          simp only [I, example1Instance, Matrix.cons_val] at heq
          linarith
        · rw [Finset.mem_singleton.mp h] at heq
          simp only [I, example1Instance, Matrix.cons_val] at heq
          linarith
    rw [h1] at heq
    simp only [I, example1Instance, Matrix.cons_val_zero] at heq
    exact Prod.ext h1 (by linarith)
  -- Phase 2: U₁ = {1, 2, 3}, F₁ = {1, 2, 3}, rem₁ = (_, 4, 1, 3), rates (0, 1/2, 1/4, 1/4),
  -- j₁ = 2, Δ₁ = 4.
  set U1 : Finset (Fin 4) := U0.erase 0
  have hU1_eq : U1 = {1, 2, 3} := by ext x; fin_cases x <;> simp [U1, U0]
  have hU1c : I.IsUpwardClosed U1 :=
    I.isUpwardClosed_erase I.isUpwardClosed_univ (by rw [hF0]; simp)
  have hF1 : I.available U1 = {1, 2, 3} := by
    ext x; fin_cases x <;> simp [SchedulingInstance.mem_available, hU1_eq, I, example1Instance]
  have hord1 : finOrder I U1 = [1, 2, 3] := by
    simp [finOrder, hF1, List.finRange]
  have hr1 : rule.rate U1 = ![0, 1 / 2, 1 / 4, 1 / 4] := by
    ext x
    have hw1 : I.subsetWeight U1 = 4 := by
      rw [I.subsetWeight_eq_sum]
      simp [hU1_eq, I, example1Instance]; norm_num
    have hT1 : dfsForest I U1 (finOrder I U1) 1 = {1} ∧
        dfsForest I U1 (finOrder I U1) 2 = {2} ∧
        dfsForest I U1 (finOrder I U1) 3 = {3} := by
      simp only [dfsForest, hord1, dfsForestAux]
      refine ⟨?_, ?_, ?_⟩
      · ext y; fin_cases y <;> simp [hU1_eq, hreach]
      · ext y; fin_cases y <;> simp [hU1_eq, hreach]
      · ext y; fin_cases y <;> simp [hU1_eq, hreach]
    have h0 : rule.rate U1 0 = 0 := by
      change partitionRate I U1 (dfsForest I U1 (finOrder I U1)) 0 = 0
      exact partitionRate_of_weight_pos_not_mem (by linarith) (by rw [hF1]; simp)
    have h1 : rule.rate U1 1 = 1 / 2 := by
      change partitionRate I U1 (dfsForest I U1 (finOrder I U1)) 1 = 1 / 2
      rw [partitionRate_of_weight_pos_mem (by linarith) (by rw [hF1]; simp), hw1, hT1.1]
      simp [SchedulingInstance.subsetWeight_eq_sum, I, example1Instance]; norm_num
    have h2 : rule.rate U1 2 = 1 / 4 := by
      change partitionRate I U1 (dfsForest I U1 (finOrder I U1)) 2 = 1 / 4
      rw [partitionRate_of_weight_pos_mem (by linarith) (by rw [hF1]; simp), hw1, hT1.2.1]
      simp [SchedulingInstance.subsetWeight_eq_sum, I, example1Instance]
    have h3 : rule.rate U1 3 = 1 / 4 := by
      change partitionRate I U1 (dfsForest I U1 (finOrder I U1)) 3 = 1 / 4
      rw [partitionRate_of_weight_pos_mem (by linarith) (by rw [hF1]; simp), hw1, hT1.2.2]
      simp [SchedulingInstance.subsetWeight_eq_sum, I, example1Instance]
    fin_cases x <;> simp [h0, h1, h2, h3]
  set rem1 : Fin 4 → ℝ := fun i => if i ∈ I.available U0 then I.p i - rule.rate U0 i * 10 else I.p i
  have hrem1_vals : rem1 1 = 4 ∧ rem1 2 = 1 ∧ rem1 3 = 3 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [rem1, hF0]; simp [I, example1Instance]
    · simp only [rem1, hF0, hr0]; simp [I, example1Instance]; norm_num
    · simp only [rem1, hF0, hr0]; simp [I, example1Instance]; norm_num
  have hrem1_nn : ∀ i ∈ U1, 0 ≤ rem1 i := by
    intro i hi
    rw [hU1_eq] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · linarith [hrem1_vals.1]
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · linarith [hrem1_vals.2.1]
      · rw [Finset.mem_singleton.mp hi]; linarith [hrem1_vals.2.2]
  have hne1 : U1.Nonempty := ⟨1, by rw [hU1_eq]; simp⟩
  have hstep1 := simulateFrom_nonempty I rule hU1c hne1 10 hrem1_nn
  have hev1 : nextEvent I U1 rem1 (rule.rate U1) (rule.exists_pos_rate U1 hU1c hne1) = (2, 4) := by
    have hsp :=
      nextEvent_spec (rule.exists_pos_rate U1 hU1c hne1) hrem1_nn (rule.rate_nonneg U1 hU1c)
    set ev := nextEvent I U1 rem1 (rule.rate U1) (rule.exists_pos_rate U1 hU1c hne1)
    have h1le := hsp.2.2.1 1 (by rw [hF1]; simp)
    have h2le := hsp.2.2.1 2 (by rw [hF1]; simp)
    have h3le := hsp.2.2.1 3 (by rw [hF1]; simp)
    have hmem1 : ev.1 ∈ ({1, 2, 3} : Finset (Fin 4)) := hF1 ▸ hsp.1
    have heq := hsp.2.2.2.1
    rw [hr1] at h1le h2le h3le heq
    have hΔle : ev.2 ≤ 4 := by
      simp only [Matrix.cons_val] at h2le
      linarith [hrem1_vals.2.1]
    have hj : ev.1 = 2 := by
      rcases Finset.mem_insert.mp hmem1 with h | h
      · rw [h] at heq; simp only [Matrix.cons_val] at heq; linarith [hrem1_vals.1]
      · rcases Finset.mem_insert.mp h with h | h
        · exact h
        · rw [Finset.mem_singleton.mp h] at heq; simp only [Matrix.cons_val] at heq
          linarith [hrem1_vals.2.2]
    rw [hj] at heq
    simp only [Matrix.cons_val] at heq
    exact Prod.ext hj (by linarith [hrem1_vals.2.1])
  -- Phase 3: U₂ = {1, 3}, F₂ = {1, 3}, rem₂ = (_, 2, _, 2), rates (0, 2/3, 0, 1/3), j₂ = 1, Δ₂ = 3.
  set U2 : Finset (Fin 4) := U1.erase 2
  have hU2_eq : U2 = {1, 3} := by ext x; fin_cases x <;> simp [U2, hU1_eq]
  have hU2c : I.IsUpwardClosed U2 := I.isUpwardClosed_erase hU1c (by rw [hF1]; simp)
  have hF2 : I.available U2 = {1, 3} := by
    ext x; fin_cases x <;> simp [SchedulingInstance.mem_available, hU2_eq, I, example1Instance]
  have hord2 : finOrder I U2 = [1, 3] := by
    simp [finOrder, hF2, List.finRange]
  have hr2 : rule.rate U2 = ![0, 2 / 3, 0, 1 / 3] := by
    ext x
    have hw2 : I.subsetWeight U2 = 3 := by
      rw [I.subsetWeight_eq_sum]
      simp [hU2_eq, I, example1Instance]; norm_num
    have hT2 : dfsForest I U2 (finOrder I U2) 1 = {1} ∧
        dfsForest I U2 (finOrder I U2) 3 = {3} := by
      simp only [dfsForest, hord2, dfsForestAux]
      refine ⟨?_, ?_⟩
      · ext y; fin_cases y <;> simp [hU2_eq, hreach]
      · ext y; fin_cases y <;> simp [hU2_eq, hreach]
    have h0 : rule.rate U2 0 = 0 := by
      change partitionRate I U2 (dfsForest I U2 (finOrder I U2)) 0 = 0
      exact partitionRate_of_weight_pos_not_mem (by linarith) (by rw [hF2]; simp)
    have h1 : rule.rate U2 1 = 2 / 3 := by
      change partitionRate I U2 (dfsForest I U2 (finOrder I U2)) 1 = 2 / 3
      rw [partitionRate_of_weight_pos_mem (by linarith) (by rw [hF2]; simp), hw2, hT2.1]
      simp [SchedulingInstance.subsetWeight_eq_sum, I, example1Instance]
    have h2 : rule.rate U2 2 = 0 := by
      change partitionRate I U2 (dfsForest I U2 (finOrder I U2)) 2 = 0
      exact partitionRate_of_weight_pos_not_mem (by linarith) (by rw [hF2]; simp)
    have h3 : rule.rate U2 3 = 1 / 3 := by
      change partitionRate I U2 (dfsForest I U2 (finOrder I U2)) 3 = 1 / 3
      rw [partitionRate_of_weight_pos_mem (by linarith) (by rw [hF2]; simp), hw2, hT2.2]
      simp [SchedulingInstance.subsetWeight_eq_sum, I, example1Instance]
    fin_cases x <;> simp [h0, h1, h2, h3]
  set rem2 : Fin 4 → ℝ :=
    fun i => if i ∈ I.available U1 then rem1 i - rule.rate U1 i * 4 else rem1 i
  have hrem2_vals : rem2 1 = 2 ∧ rem2 3 = 2 := by
    simp only [rem2, hF1, hr1]
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, true_or, ↓reduceIte, Matrix.cons_val]
      linarith [hrem1_vals.1]
    · simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte, Matrix.cons_val]
      linarith [hrem1_vals.2.2]
  have hrem2_nn : ∀ i ∈ U2, 0 ≤ rem2 i := by
    intro i hi
    rw [hU2_eq] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · linarith [hrem2_vals.1]
    · rw [Finset.mem_singleton.mp hi]; linarith [hrem2_vals.2]
  have hne2 : U2.Nonempty := ⟨1, by rw [hU2_eq]; simp⟩
  have hstep2 := simulateFrom_nonempty I rule hU2c hne2 14 hrem2_nn
  have hev2 : nextEvent I U2 rem2 (rule.rate U2) (rule.exists_pos_rate U2 hU2c hne2) = (1, 3) := by
    have hsp :=
      nextEvent_spec (rule.exists_pos_rate U2 hU2c hne2) hrem2_nn (rule.rate_nonneg U2 hU2c)
    set ev := nextEvent I U2 rem2 (rule.rate U2) (rule.exists_pos_rate U2 hU2c hne2)
    have h1le := hsp.2.2.1 1 (by rw [hF2]; simp)
    have h3le := hsp.2.2.1 3 (by rw [hF2]; simp)
    have hmem2 : ev.1 ∈ ({1, 3} : Finset (Fin 4)) := hF2 ▸ hsp.1
    have heq := hsp.2.2.2.1
    rw [hr2] at h1le h3le heq
    have hΔle : ev.2 ≤ 3 := by
      simp only [Matrix.cons_val] at h1le
      linarith [hrem2_vals.1]
    have hj : ev.1 = 1 := by
      rcases Finset.mem_insert.mp hmem2 with h | h
      · exact h
      · rw [Finset.mem_singleton.mp h] at heq; simp only [Matrix.cons_val] at heq
        linarith [hrem2_vals.2]
    rw [hj] at heq
    simp only [Matrix.cons_val] at heq
    exact Prod.ext hj (by linarith [hrem2_vals.1])
  -- Phase 4: U₃ = {3}, F₃ = {3}, rem₃(3) = 1, rate(3) = 1, j₃ = 3, Δ₃ = 1, C₃ = 18.
  set U3 : Finset (Fin 4) := U2.erase 1
  have hU3_eq : U3 = {3} := by ext x; fin_cases x <;> simp [U3, hU2_eq]
  have hU3c : I.IsUpwardClosed U3 := I.isUpwardClosed_erase hU2c (by rw [hF2]; simp)
  have hF3 : I.available U3 = {3} := by
    ext x; fin_cases x <;> simp [SchedulingInstance.mem_available, hU3_eq, I, example1Instance]
  have hord3 : finOrder I U3 = [3] := by
    simp [finOrder, hF3, List.finRange]
  have hr3 : rule.rate U3 3 = 1 := by
    have hw3 : I.subsetWeight U3 = 1 := by
      rw [I.subsetWeight_eq_sum]
      simp [hU3_eq, I, example1Instance]
    have hT3 : dfsForest I U3 (finOrder I U3) 3 = {3} := by
      simp only [dfsForest, hord3, dfsForestAux]
      ext y; fin_cases y <;> simp [hU3_eq, hreach]
    change partitionRate I U3 (dfsForest I U3 (finOrder I U3)) 3 = _
    rw [partitionRate_of_weight_pos_mem (by linarith) (by rw [hF3]; simp), hw3, hT3]
    simp [SchedulingInstance.subsetWeight_eq_sum, I, example1Instance]
  set rem3 : Fin 4 → ℝ :=
    fun i => if i ∈ I.available U2 then rem2 i - rule.rate U2 i * 3 else rem2 i
  have hrem3_val : rem3 3 = 1 := by
    simp only [rem3, hF2, hr2, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte,
      Matrix.cons_val]
    linarith [hrem2_vals.2]
  have hrem3_nn : ∀ i ∈ U3, 0 ≤ rem3 i := by
    intro i hi
    rw [hU3_eq, Finset.mem_singleton] at hi
    subst hi; linarith [hrem3_val]
  have hne3 : U3.Nonempty := ⟨3, by rw [hU3_eq]; simp⟩
  have hstep3 := simulateFrom_nonempty I rule hU3c hne3 17 hrem3_nn
  have hev3 : nextEvent I U3 rem3 (rule.rate U3) (rule.exists_pos_rate U3 hU3c hne3) = (3, 1) := by
    have hsp :=
      nextEvent_spec (rule.exists_pos_rate U3 hU3c hne3) hrem3_nn (rule.rate_nonneg U3 hU3c)
    set ev := nextEvent I U3 rem3 (rule.rate U3) (rule.exists_pos_rate U3 hU3c hne3)
    have hj : ev.1 = 3 := by
      have hm := hsp.1
      rw [hF3, Finset.mem_singleton] at hm
      exact hm
    have heq := hsp.2.2.2.1
    rw [hj, hr3, hrem3_val] at heq
    exact Prod.ext hj (by linarith)
  -- Stitch the four phases together.
  have hc0 : (simulate I rule).completion =
      fun k => if k = 0 then (10 : ℝ) else (simulateFrom I rule U1 hU1c 10 rem1).completion k := by
    rw [simulate_eq_simulateFrom, hstep0.2.1]
    have hev0' : nextEvent I Finset.univ I.p (rule.rate Finset.univ)
        (rule.exists_pos_rate Finset.univ I.isUpwardClosed_univ hne0) = (0, 10) := hev0
    simp only [hev0', zero_add]
    rfl
  have hc1 : (simulateFrom I rule U1 hU1c 10 rem1).completion =
      fun k => if k = 2 then (14 : ℝ) else (simulateFrom I rule U2 hU2c 14 rem2).completion k := by
    rw [hstep1.2.1]
    simp only [hev1]
    ext k
    have h14 : (10 : ℝ) + 4 = 14 := by norm_num
    simp [h14, U2, rem2]
  have hc2 : (simulateFrom I rule U2 hU2c 14 rem2).completion =
      fun k => if k = 1 then (17 : ℝ) else (simulateFrom I rule U3 hU3c 17 rem3).completion k := by
    rw [hstep2.2.1]
    simp only [hev2]
    ext k
    have h17 : (14 : ℝ) + 3 = 17 := by norm_num
    simp [h17, U3, rem3]
  have hc3 : (simulateFrom I rule U3 hU3c 17 rem3).completion 3 = 18 := by
    rw [hstep3.2.1]
    simp [hev3]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hc0]
  · simp [hc0, hc1, hc2]
  · simp [hc0, hc1]
  · simp [hc0, hc1, hc2, hc3]

end Example1

end Papers.arxiv_2309_12031
