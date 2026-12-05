module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2311_08796.MultiWalker.Model

/-!
# Interacting Edge-Reinforced Random Walks on $\mathbb{Z}$: Path Events and Discrete IVT

Pathwise asymptotic events from Definition 19 of
Gantert--Michel--Reis (`arXiv:2311.08796v1`), together with their filter characterizations,
measurability, mutual inclusions, invariances under spatial translation/reflection, time shift,
and walker permutation, and the discrete intermediate value theorem for unit-step integer walks.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_08796

/-! ### Definition 19 Events, Characterizations, and Measurability -/

/-- Event that walker `i` is transient (visits every integer only finitely often). -/
def IsTransientWalker {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) : Set Ω :=
  {ω | ∀ z : ℤ, {n : ℕ | X i n ω = z}.Finite}
/-- Membership characterization of `IsTransientWalker`. -/
theorem mem_isTransientWalker_iff {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i : Fin K)
    (ω : Ω) : ω ∈ IsTransientWalker X i ↔ ∀ z : ℤ, {n : ℕ | X i n ω = z}.Finite := by rfl
/-- Filter-eventually characterization of `IsTransientWalker`. -/
theorem isTransientWalker_iff_eventually {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i : Fin K)
    (ω : Ω) : ω ∈ IsTransientWalker X i ↔ ∀ z : ℤ, ∀ᶠ n in Filter.atTop, X i n ω ≠ z := by
  simp only [mem_isTransientWalker_iff, Filter.eventually_atTop]
  refine forall_congr' fun z ↦ ⟨fun h ↦ ?_, fun ⟨N, hN⟩ ↦ (Set.finite_lt_nat N).subset fun n hn ↦
    by by_contra hle; exact hN n (not_lt.mp hle) hn⟩
  obtain ⟨N, hN⟩ := h.bddAbove; exact ⟨N + 1, fun n hn heq ↦ absurd (hN heq) (by omega)⟩
/-- Measurability of the transience event for walker `i`. -/
theorem measurableSet_isTransientWalker {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i : Fin K) :
    MeasurableSet (IsTransientWalker X i) := by
  rw [show IsTransientWalker X i = ⋂ z : ℤ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
      {ω | X i n ω ≠ z} from by ext ω; simp [isTransientWalker_iff_eventually, eventually_atTop]]
  exact MeasurableSet.iInter fun z ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ ((hX i n) (measurableSet_singleton z)).compl

/-- Event that walker `i` is recurrent (visits every integer infinitely often). -/
def IsRecurrentWalker {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) : Set Ω :=
  {ω | ∀ z : ℤ, {n : ℕ | X i n ω = z}.Infinite}
/-- Membership characterization of `IsRecurrentWalker`. -/
theorem mem_isRecurrentWalker_iff {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i : Fin K)
    (ω : Ω) : ω ∈ IsRecurrentWalker X i ↔ ∀ z : ℤ, {n : ℕ | X i n ω = z}.Infinite := by rfl
/-- Filter-frequently characterization of `IsRecurrentWalker`. -/
theorem isRecurrentWalker_iff_frequently {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i : Fin K)
    (ω : Ω) : ω ∈ IsRecurrentWalker X i ↔ ∀ z : ℤ, ∃ᶠ n in Filter.atTop, X i n ω = z := by
  simp only [mem_isRecurrentWalker_iff, Filter.frequently_atTop]
  refine forall_congr' fun z ↦ ⟨fun h N ↦ ?_, fun h ↦ Set.infinite_of_forall_exists_gt fun N ↦
    by obtain ⟨n, hn, heq⟩ := h (N + 1); exact ⟨n, heq, by omega⟩⟩
  obtain ⟨n, hn, hN⟩ := h.exists_gt N; exact ⟨n, hN.le, hn⟩
/-- Measurability of the recurrence event for walker `i`. -/
theorem measurableSet_isRecurrentWalker {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i : Fin K) :
    MeasurableSet (IsRecurrentWalker X i) := by
  rw [show IsRecurrentWalker X i = ⋂ z : ℤ, ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n),
      {ω | X i n ω = z} from by ext ω; simp [isRecurrentWalker_iff_frequently, frequently_atTop]]
  exact MeasurableSet.iInter fun z ↦ MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ (hX i n) (measurableSet_singleton z)

/-- Event that walker `i` has finite range (visits only finitely many distinct integers). -/
def HasFiniteRangeWalker {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) : Set Ω :=
  {ω | (Set.range (fun n ↦ X i n ω)).Finite}
/-- Membership characterization of `HasFiniteRangeWalker`. -/
theorem mem_hasFiniteRangeWalker_iff {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i : Fin K)
    (ω : Ω) : ω ∈ HasFiniteRangeWalker X i ↔ (Set.range (fun n ↦ X i n ω)).Finite := by rfl
/-- Bounded-trajectory characterization of `HasFiniteRangeWalker`. -/
theorem hasFiniteRangeWalker_iff_exists_abs_le {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (i : Fin K) (ω : Ω) :
    ω ∈ HasFiniteRangeWalker X i ↔ ∃ M : ℕ, ∀ n : ℕ, |X i n ω| ≤ (M : ℤ) := by
  rw [mem_hasFiniteRangeWalker_iff]; constructor
  · intro hfin; rcases hfin.bddAbove with ⟨b, hb⟩; rcases hfin.bddBelow with ⟨a, ha⟩
    refine ⟨max a.natAbs b.natAbs, fun n ↦ ?_⟩
    have hza : a ≤ X i n ω := ha ⟨n, rfl⟩; have hzb : X i n ω ≤ b := hb ⟨n, rfl⟩
    have ha' := neg_abs_le a; have hb' := le_abs_self b
    rw [← Int.natCast_natAbs a] at ha'; rw [← Int.natCast_natAbs b] at hb'
    rw [abs_le]; constructor <;> omega
  · rintro ⟨M, hM⟩
    exact (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset fun z ⟨n, hn⟩ ↦
      abs_le.mp (hn ▸ hM n)
/-- Measurability of the finite-range event for walker `i`. -/
theorem measurableSet_hasFiniteRangeWalker {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i : Fin K) :
    MeasurableSet (HasFiniteRangeWalker X i) := by
  rw [show HasFiniteRangeWalker X i = ⋃ M : ℕ, ⋂ n : ℕ, {ω | |X i n ω| ≤ (M : ℤ)} from by
    ext ω; simp [hasFiniteRangeWalker_iff_exists_abs_le]]
  exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun n ↦
    hX i n (MeasurableSet.of_discrete : MeasurableSet {z : ℤ | |z| ≤ (M : ℤ)})

/-- Event that walkers `i` and `j` occupy the same node at infinitely many times. -/
def MeetInfinitelyOften {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i j : Fin K) : Set Ω :=
  {ω | {n : ℕ | X i n ω = X j n ω}.Infinite}
/-- Membership characterization of `MeetInfinitelyOften`. -/
theorem mem_meetInfinitelyOften_iff {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (i j : Fin K) (ω : Ω) :
    ω ∈ MeetInfinitelyOften X i j ↔ {n : ℕ | X i n ω = X j n ω}.Infinite := by rfl
/-- Filter-frequently characterization of `MeetInfinitelyOften`. -/
theorem meetInfinitelyOften_iff_frequently {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (i j : Fin K) (ω : Ω) :
    ω ∈ MeetInfinitelyOften X i j ↔ ∃ᶠ n in Filter.atTop, X i n ω = X j n ω := by
  simp only [mem_meetInfinitelyOften_iff, Filter.frequently_atTop]; constructor
  · intro h N; obtain ⟨n, hn, hN⟩ := h.exists_gt N; exact ⟨n, hN.le, hn⟩
  · intro h; exact Set.infinite_of_forall_exists_gt fun N ↦
      by obtain ⟨n, hn, heq⟩ := h (N + 1); exact ⟨n, heq, by omega⟩
/-- Symmetry of `MeetInfinitelyOften` in the two walker indices. -/
theorem meetInfinitelyOften_symm {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i j : Fin K) :
    MeetInfinitelyOften X i j = MeetInfinitelyOften X j i := by
  ext ω; simp [MeetInfinitelyOften, eq_comm]
/-- Measurability of the meeting-infinitely-often event. -/
theorem measurableSet_meetInfinitelyOften {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i j : Fin K) :
    MeasurableSet (MeetInfinitelyOften X i j) := by
  rw [show MeetInfinitelyOften X i j = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n),
      {ω | X i n ω = X j n ω} from by
    ext ω; simp [meetInfinitelyOften_iff_frequently, frequently_atTop]]
  exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_eq_fun (hX i n) (hX j n)

/-- Event that walker `i` visits only finitely many nodes not previously visited by any walker. -/
def VisitsOnlyFinitelyManyNewNodes {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) :
    Set Ω := {ω | {z : ℤ | ∃ n : ℕ, X i n ω = z ∧ ∀ j : Fin K, ∀ m < n, X j m ω ≠ z}.Finite}
/-- Membership characterization of `VisitsOnlyFinitelyManyNewNodes`. -/
theorem mem_visitsOnlyFinitelyManyNewNodes_iff {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (i : Fin K) (ω : Ω) : ω ∈ VisitsOnlyFinitelyManyNewNodes X i ↔
      {z : ℤ | ∃ n : ℕ, X i n ω = z ∧ ∀ j : Fin K, ∀ m < n, X j m ω ≠ z}.Finite := by rfl
/-- Equivalent characterization requiring only that no *other* walker `j ≠ i` visited `z`
strictly before `i` first visits `z`. -/
theorem mem_visitsOnlyFinitelyManyNewNodes_iff_ne {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (i : Fin K) (ω : Ω) : ω ∈ VisitsOnlyFinitelyManyNewNodes X i ↔
      {z : ℤ | ∃ n : ℕ, X i n ω = z ∧ ∀ j ≠ i, ∀ m < n, X j m ω ≠ z}.Finite := by
  rw [mem_visitsOnlyFinitelyManyNewNodes_iff]
  rw [show {z : ℤ | ∃ n : ℕ, X i n ω = z ∧ ∀ j : Fin K, ∀ m < n, X j m ω ≠ z} =
      {z : ℤ | ∃ n : ℕ, X i n ω = z ∧ ∀ j ≠ i, ∀ m < n, X j m ω ≠ z} from by
    ext z; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hn, hall⟩ ↦ ⟨n, hn, fun j _ ↦ hall j⟩, fun ⟨n, hn, hne⟩ ↦ ?_⟩
    classical
    let S : Set ℕ := {k : ℕ | X i k ω = z}; have hS : S.Nonempty := ⟨n, hn⟩
    refine ⟨Nat.find hS, Nat.find_spec hS, fun j m hm ↦ ?_⟩
    by_cases hji : j = i <;> [exact hji ▸ Nat.find_min hS hm;
      exact hne j hji m (hm.trans_le (Nat.find_le hn))]]
/-- Measurability of `VisitsOnlyFinitelyManyNewNodes`. -/
theorem measurableSet_visitsOnlyFinitelyManyNewNodes {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i : Fin K) :
    MeasurableSet (VisitsOnlyFinitelyManyNewNodes X i) := by
  rw [show VisitsOnlyFinitelyManyNewNodes X i =
      ⋃ M : ℕ, ⋂ z : ℤ, ⋂ (_ : (M : ℤ) < |z|), ⋂ n : ℕ,
        {ω | X i n ω = z ∧ ∀ j : Fin K, ∀ m < n, X j m ω ≠ z}ᶜ from by
    ext ω; simp only [mem_visitsOnlyFinitelyManyNewNodes_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall, not_not]; constructor
    · intro hfin; obtain ⟨b, hb⟩ := hfin.bddAbove; obtain ⟨a, ha⟩ := hfin.bddBelow
      refine ⟨max a.natAbs b.natAbs, fun z hz n hn ↦ ?_⟩; by_contra hne; push Not at hne
      have hza : a ≤ z := ha ⟨n, hn, hne⟩; have hzb : z ≤ b := hb ⟨n, hn, hne⟩
      have ha' := neg_abs_le a; have hb' := le_abs_self b
      rw [← Int.natCast_natAbs a] at ha'; rw [← Int.natCast_natAbs b] at hb'
      rcases lt_abs.mp hz with hz1 | hz2 <;> omega
    · rintro ⟨M, hM⟩; refine (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset fun z ⟨n, hn, hall⟩ ↦ ?_
      refine abs_le.mp (by by_contra hgt; push Not at hgt
                           obtain ⟨j, m, hm, hjm⟩ := hM z hgt n hn; exact hall j m hm hjm)]
  refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun z ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.compl ?_
  rw [Set.ofPred_and]; refine ((hX i n) (measurableSet_singleton z)).inter ?_
  rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun j ↦ ?_
  rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun m ↦ ?_
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ ↦ ((hX j m) (measurableSet_singleton z)).compl

/-! ### Mutual Inclusions and Event Invariances -/

/-- A recurrent walker is not transient. -/
theorem isRecurrentWalker_subset_compl_isTransientWalker {K : ℕ} {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) :
    IsRecurrentWalker X i ⊆ (IsTransientWalker X i)ᶜ := by
  intro ω hrec htr; exact (hrec 0) (htr 0)

/-- A walker with finite range is not transient. -/
theorem hasFiniteRangeWalker_subset_compl_isTransientWalker {K : ℕ} {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) :
    HasFiniteRangeWalker X i ⊆ (IsTransientWalker X i)ᶜ := by
  intro ω hfin htr
  have huniv : (Set.univ : Set ℕ) = ⋃ z ∈ Set.range (fun n ↦ X i n ω), {n | X i n ω = z} := by
    ext n; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq, exists_prop,
      exists_exists_eq_and, true_iff]; exact ⟨n, rfl⟩
  have hfin_univ : (Set.univ : Set ℕ).Finite := by
    rw [huniv]; exact hfin.biUnion fun z _ ↦ htr z
  exact Set.infinite_univ hfin_univ

/-- Recurrence and finite range are disjoint events. -/
theorem isRecurrentWalker_disjoint_hasFiniteRangeWalker {K : ℕ} {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) :
    Disjoint (IsRecurrentWalker X i) (HasFiniteRangeWalker X i) := by
  rw [Set.disjoint_left]; intro ω hrec hfin
  obtain ⟨M, hM⟩ := (hasFiniteRangeWalker_iff_exists_abs_le X i ω).mp hfin
  obtain ⟨n, hn⟩ := (hrec (M + 1)).nonempty
  have hle := (abs_le.mp (hM n)).2; rw [hn] at hle; omega

/-- Every walker with finite range visits only finitely many new nodes. -/
theorem hasFiniteRangeWalker_subset_visitsOnlyFinitelyManyNewNodes {K : ℕ} {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) :
    HasFiniteRangeWalker X i ⊆ VisitsOnlyFinitelyManyNewNodes X i := by
  intro ω hfin; exact hfin.subset fun z ⟨n, hn, _⟩ ↦ ⟨n, hn⟩

private theorem eventually_add_atTop_iff (n₀ : ℕ) (p : ℕ → Prop) :
    (∀ᶠ m in Filter.atTop, p (n₀ + m)) ↔ ∀ᶠ n in Filter.atTop, p n := by
  simp only [Filter.eventually_atTop]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨n₀ + M, fun n hn ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun m hm ↦ hN _ (by omega)⟩⟩
  have h := hM (n - n₀) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at h

private theorem frequently_add_atTop_iff (n₀ : ℕ) (p : ℕ → Prop) :
    (∃ᶠ m in Filter.atTop, p (n₀ + m)) ↔ ∃ᶠ n in Filter.atTop, p n := by
  simp only [Filter.frequently_atTop]
  refine ⟨fun h N ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨m, _, hm⟩ := h N; exact ⟨n₀ + m, by omega, hm⟩
  · obtain ⟨n, hn, hpn⟩ := h (n₀ + N); refine ⟨n - n₀, by omega, ?_⟩
    rwa [Nat.add_sub_cancel' (by omega)]

/-- Transience is invariant under spatial translation. -/
@[simp] theorem isTransientWalker_translate {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (z₀ : ℤ) (i : Fin K) :
    IsTransientWalker (fun j n ω ↦ X j n ω + z₀) i = IsTransientWalker X i := by
  ext ω; simp only [mem_isTransientWalker_iff]
  have heq : ∀ z, {n | X i n ω + z₀ = z} = {n | X i n ω = z - z₀} := fun z ↦ by
    ext n; simp [eq_sub_iff_add_eq]
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · simpa [heq (z + z₀)] using h (z + z₀)
  · rw [heq]; exact h (z - z₀)

/-- Transience is invariant under spatial reflection. -/
@[simp] theorem isTransientWalker_neg {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (i : Fin K) : IsTransientWalker (fun j n ω ↦ -X j n ω) i = IsTransientWalker X i := by
  ext ω; simp only [mem_isTransientWalker_iff]; constructor <;> intro h z <;>
    simpa [neg_eq_iff_eq_neg] using h (-z)

/-- Transience is invariant under time shifts. -/
@[simp] theorem isTransientWalker_shift {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (n₀ : ℕ) (i : Fin K) :
    IsTransientWalker (fun j m ω ↦ X j (n₀ + m) ω) i = IsTransientWalker X i := by
  ext ω; simp only [isTransientWalker_iff_eventually]
  exact forall_congr' fun z ↦ eventually_add_atTop_iff n₀ fun n ↦ X i n ω ≠ z

/-- Transience under a walker permutation `e` evaluates at `e i`. -/
@[simp] theorem isTransientWalker_permute {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (e : Equiv.Perm (Fin K)) (i : Fin K) :
    IsTransientWalker (fun j n ω ↦ X (e j) n ω) i = IsTransientWalker X (e i) := by
  ext ω; rfl

/-- Recurrence is invariant under spatial translation. -/
@[simp] theorem isRecurrentWalker_translate {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (z₀ : ℤ) (i : Fin K) :
    IsRecurrentWalker (fun j n ω ↦ X j n ω + z₀) i = IsRecurrentWalker X i := by
  ext ω; simp only [mem_isRecurrentWalker_iff]
  have heq : ∀ z, {n | X i n ω + z₀ = z} = {n | X i n ω = z - z₀} := fun z ↦ by
    ext n; simp [eq_sub_iff_add_eq]
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · simpa [heq (z + z₀)] using h (z + z₀)
  · rw [heq]; exact h (z - z₀)

/-- Recurrence is invariant under spatial reflection. -/
@[simp] theorem isRecurrentWalker_neg {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (i : Fin K) : IsRecurrentWalker (fun j n ω ↦ -X j n ω) i = IsRecurrentWalker X i := by
  ext ω; simp only [mem_isRecurrentWalker_iff]; constructor <;> intro h z <;>
    simpa [neg_eq_iff_eq_neg] using h (-z)

/-- Recurrence is invariant under time shifts. -/
@[simp] theorem isRecurrentWalker_shift {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (n₀ : ℕ) (i : Fin K) :
    IsRecurrentWalker (fun j m ω ↦ X j (n₀ + m) ω) i = IsRecurrentWalker X i := by
  ext ω; simp only [isRecurrentWalker_iff_frequently]
  exact forall_congr' fun z ↦ frequently_add_atTop_iff n₀ fun n ↦ X i n ω = z

/-- Recurrence under a walker permutation `e` evaluates at `e i`. -/
@[simp] theorem isRecurrentWalker_permute {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (e : Equiv.Perm (Fin K)) (i : Fin K) :
    IsRecurrentWalker (fun j n ω ↦ X (e j) n ω) i = IsRecurrentWalker X (e i) := by
  ext ω; rfl

/-- Finite range is invariant under spatial translation. -/
@[simp] theorem hasFiniteRangeWalker_translate {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (z₀ : ℤ) (i : Fin K) :
    HasFiniteRangeWalker (fun j n ω ↦ X j n ω + z₀) i = HasFiniteRangeWalker X i := by
  ext ω; simp only [mem_hasFiniteRangeWalker_iff]
  rw [show Set.range (fun n ↦ X i n ω + z₀) = (fun z ↦ z + z₀) '' Set.range (fun n ↦ X i n ω)
    from Set.range_comp (fun z ↦ z + z₀) (fun n ↦ X i n ω)]
  exact Set.finite_image_iff (add_left_injective z₀).injOn

/-- Finite range is invariant under spatial reflection. -/
@[simp] theorem hasFiniteRangeWalker_neg {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (i : Fin K) : HasFiniteRangeWalker (fun j n ω ↦ -X j n ω) i = HasFiniteRangeWalker X i := by
  ext ω; simp only [mem_hasFiniteRangeWalker_iff]
  rw [show Set.range (fun n ↦ -X i n ω) = Neg.neg '' Set.range (fun n ↦ X i n ω) from
    Set.range_comp Neg.neg (fun n ↦ X i n ω)]
  exact Set.finite_image_iff neg_injective.injOn

/-- Finite range is invariant under time shifts. -/
@[simp] theorem hasFiniteRangeWalker_shift {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (n₀ : ℕ) (i : Fin K) :
    HasFiniteRangeWalker (fun j m ω ↦ X j (n₀ + m) ω) i = HasFiniteRangeWalker X i := by
  ext ω; simp only [mem_hasFiniteRangeWalker_iff]
  have hsub : Set.range (fun m ↦ X i (n₀ + m) ω) ⊆ Set.range (fun n ↦ X i n ω) := by
    rintro z ⟨m, rfl⟩; exact ⟨n₀ + m, rfl⟩
  refine ⟨fun hfin ↦ ?_, fun hfin ↦ hfin.subset hsub⟩
  have hunion : Set.range (fun n ↦ X i n ω) ⊆
      Set.range (fun m ↦ X i (n₀ + m) ω) ∪ (fun n ↦ X i n ω) '' {n | n < n₀} := by
    rintro z ⟨n, rfl⟩; by_cases hn : n < n₀
    · right; exact ⟨n, hn, rfl⟩
    · left; refine ⟨n - n₀, ?_⟩; dsimp only; rw [Nat.add_sub_cancel' (not_lt.mp hn)]
  exact (hfin.union ((Set.finite_lt_nat n₀).image _)).subset hunion

/-- Finite range under a walker permutation `e` evaluates at `e i`. -/
@[simp] theorem hasFiniteRangeWalker_permute {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (e : Equiv.Perm (Fin K)) (i : Fin K) :
    HasFiniteRangeWalker (fun j n ω ↦ X (e j) n ω) i = HasFiniteRangeWalker X (e i) := by
  ext ω; rfl

/-- Meeting infinitely often is invariant under spatial translation. -/
@[simp] theorem meetInfinitelyOften_translate {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (z₀ : ℤ) (i j : Fin K) :
    MeetInfinitelyOften (fun k n ω ↦ X k n ω + z₀) i j = MeetInfinitelyOften X i j := by
  ext ω; simp [MeetInfinitelyOften]

/-- Meeting infinitely often is invariant under spatial reflection. -/
@[simp] theorem meetInfinitelyOften_neg {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (i j : Fin K) :
    MeetInfinitelyOften (fun k n ω ↦ -X k n ω) i j = MeetInfinitelyOften X i j := by
  ext ω; simp [MeetInfinitelyOften]

/-- Meeting infinitely often is invariant under time shifts. -/
@[simp] theorem meetInfinitelyOften_shift {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (n₀ : ℕ) (i j : Fin K) :
    MeetInfinitelyOften (fun k m ω ↦ X k (n₀ + m) ω) i j = MeetInfinitelyOften X i j := by
  ext ω; simp only [meetInfinitelyOften_iff_frequently]
  exact frequently_add_atTop_iff n₀ fun n ↦ X i n ω = X j n ω

/-- Meeting infinitely often under a walker permutation `e` evaluates at `(e i, e j)`. -/
@[simp] theorem meetInfinitelyOften_permute {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (e : Equiv.Perm (Fin K)) (i j : Fin K) :
    MeetInfinitelyOften (fun k n ω ↦ X (e k) n ω) i j = MeetInfinitelyOften X (e i) (e j) := by
  ext ω; rfl

/-- Visiting only finitely many new nodes is invariant under spatial translation. -/
@[simp] theorem visitsOnlyFinitelyManyNewNodes_translate {K : ℕ} {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℤ) (z₀ : ℤ) (i : Fin K) :
    VisitsOnlyFinitelyManyNewNodes (fun j n ω ↦ X j n ω + z₀) i =
      VisitsOnlyFinitelyManyNewNodes X i := by
  ext ω; simp only [mem_visitsOnlyFinitelyManyNewNodes_iff]
  have heq : {z : ℤ | ∃ n, X i n ω + z₀ = z ∧ ∀ j, ∀ m < n, X j m ω + z₀ ≠ z} =
      (fun z ↦ z + z₀) '' {z : ℤ | ∃ n, X i n ω = z ∧ ∀ j, ∀ m < n, X j m ω ≠ z} := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨n, hn, hall⟩; refine ⟨z - z₀, ⟨n, by omega, fun j m hm heq ↦ ?_⟩, by omega⟩
      exact hall j m hm (by omega)
    · rintro ⟨w, ⟨n, rfl, hall⟩, rfl⟩; exact ⟨n, rfl, fun j m hm heq ↦ hall j m hm (by omega)⟩
  rw [heq]; exact Set.finite_image_iff (add_left_injective z₀).injOn

/-- Visiting only finitely many new nodes is invariant under spatial reflection. -/
@[simp] theorem visitsOnlyFinitelyManyNewNodes_neg {K : ℕ} {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℤ) (i : Fin K) :
    VisitsOnlyFinitelyManyNewNodes (fun j n ω ↦ -X j n ω) i =
      VisitsOnlyFinitelyManyNewNodes X i := by
  ext ω; simp only [mem_visitsOnlyFinitelyManyNewNodes_iff]
  have heq : {z : ℤ | ∃ n, -X i n ω = z ∧ ∀ j, ∀ m < n, -X j m ω ≠ z} =
      Neg.neg '' {z : ℤ | ∃ n, X i n ω = z ∧ ∀ j, ∀ m < n, X j m ω ≠ z} := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨n, hn, hall⟩; refine ⟨-z, ⟨n, by omega, fun j m hm heq ↦ ?_⟩, by omega⟩
      exact hall j m hm (by omega)
    · rintro ⟨w, ⟨n, rfl, hall⟩, rfl⟩; exact ⟨n, rfl, fun j m hm heq ↦ hall j m hm (by omega)⟩
  rw [heq]; exact Set.finite_image_iff neg_injective.injOn

/-- Visiting only finitely many new nodes is invariant under time shifts. -/
@[simp] theorem visitsOnlyFinitelyManyNewNodes_shift {K : ℕ} {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℤ) (n₀ : ℕ) (i : Fin K) :
    VisitsOnlyFinitelyManyNewNodes (fun j m ω ↦ X j (n₀ + m) ω) i =
      VisitsOnlyFinitelyManyNewNodes X i := by
  ext ω; simp only [mem_visitsOnlyFinitelyManyNewNodes_iff]
  let S₀ : Set ℤ := (fun p : Fin K × Fin n₀ ↦ X p.1 p.2 ω) '' Set.univ
  have hS₀ : S₀.Finite := Set.finite_univ.image _
  let A : Set ℤ := {z | ∃ n, X i n ω = z ∧ ∀ j, ∀ m < n, X j m ω ≠ z}
  let B : Set ℤ := {z | ∃ k, X i (n₀ + k) ω = z ∧ ∀ j, ∀ m < k, X j (n₀ + m) ω ≠ z}
  have hAB : A ⊆ B ∪ S₀ := by
    intro z ⟨n, hn, hall⟩; by_cases hlt : n < n₀
    · right; exact ⟨(i, ⟨n, hlt⟩), Set.mem_univ _, hn⟩
    · left; refine ⟨n - n₀, by rw [Nat.add_sub_cancel' (not_lt.mp hlt)]; exact hn,
        fun j m hm ↦ hall j (n₀ + m) (by omega)⟩
  have hBA : B ⊆ A ∪ S₀ := by
    intro z ⟨k, hk, hall⟩; by_cases hmem : z ∈ S₀
    · right; exact hmem
    · left; refine ⟨n₀ + k, hk, fun j m hm heq ↦ ?_⟩; by_cases hlt : m < n₀
      · exact hmem ⟨(j, ⟨m, hlt⟩), Set.mem_univ _, heq⟩
      · have := hall j (m - n₀) (by omega); rw [Nat.add_sub_cancel' (not_lt.mp hlt)] at this
        exact this heq
  exact ⟨fun hB ↦ (hB.union hS₀).subset hAB, fun hA ↦ (hA.union hS₀).subset hBA⟩

/-- Visiting only finitely many new nodes under a walker permutation `e` evaluates at `e i`. -/
@[simp] theorem visitsOnlyFinitelyManyNewNodes_permute {K : ℕ} {Ω : Type*}
    (X : Fin K → ℕ → Ω → ℤ) (e : Equiv.Perm (Fin K)) (i : Fin K) :
    VisitsOnlyFinitelyManyNewNodes (fun j n ω ↦ X (e j) n ω) i =
      VisitsOnlyFinitelyManyNewNodes X (e i) := by
  ext ω; simp only [mem_visitsOnlyFinitelyManyNewNodes_iff]
  have heq : {z : ℤ | ∃ n, X (e i) n ω = z ∧ ∀ j, ∀ m < n, X (e j) m ω ≠ z} =
      {z : ℤ | ∃ n, X (e i) n ω = z ∧ ∀ j, ∀ m < n, X j m ω ≠ z} := by
    ext z; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hn, hall⟩ ↦ ⟨n, hn, fun j m hm ↦ ?_⟩,
      fun ⟨n, hn, hall⟩ ↦ ⟨n, hn, fun j m hm ↦ hall (e j) m hm⟩⟩
    simpa [e.apply_symm_apply] using hall (e.symm j) m hm
  rw [heq]

/-! ### Discrete Intermediate Value Theorem and Step-Size Bound -/

private theorem exists_eq_between_of_step_le_one_aux (g : ℕ → ℤ)
    (hg : ∀ n, |g (n + 1) - g n| ≤ 1) {a b : ℕ} (hab : a ≤ b) (ha : g a ≤ 0) (hb : 0 ≤ g b) :
    ∃ n ∈ Set.Icc a b, g n = 0 := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, ⟨le_rfl, le_rfl⟩, le_antisymm ha hb⟩
  | succ k hak ih => exact if hk : 0 ≤ g k then let ⟨n, hm, hgn⟩ := ih hk
      ⟨n, ⟨hm.1, hm.2.trans (Nat.le_succ k)⟩, hgn⟩
    else have hbd := abs_le.mp (hg k); ⟨k + 1, ⟨hak.trans (Nat.le_succ k), le_rfl⟩, by omega⟩

/-- Discrete intermediate value theorem: a sequence `f : ℕ → ℤ` with steps of size at most `1`
that changes sign between `n₁` and `n₂` must hit `0` at some time in `[n₁, n₂]`. -/
theorem exists_eq_between_of_step_le_one {f : ℕ → ℤ}
    (hstep : ∀ n, |f (n + 1) - f n| ≤ 1) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (hsign : (f n₁ ≤ 0 ∧ 0 ≤ f n₂) ∨ (f n₂ ≤ 0 ∧ 0 ≤ f n₁)) : ∃ n ∈ Set.Icc n₁ n₂, f n = 0 := by
  rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact exists_eq_between_of_step_le_one_aux f hstep hn h1 h2
  · have hneg : ∀ n, |(-f (n + 1)) - (-f n)| ≤ 1 := fun n ↦ by
      have hbd := abs_le.mp (hstep n); exact abs_le.mpr ⟨by omega, by omega⟩
    obtain ⟨n, hm, hfn⟩ := exists_eq_between_of_step_le_one_aux (fun n ↦ -f n) hneg hn
      (by omega) (by omega)
    exact ⟨n, hm, by omega⟩

/-- Almost surely every walker takes steps of size at most `1` at every time. -/
theorem IsMultiWalkerERRW.ae_abs_step_le_one {K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P) (i : Fin K) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, |X i (n + 1) ω - X i n ω| ≤ 1 := by
  rw [ae_all_iff]; intro n; filter_upwards [h.step_support n] with ω ⟨j, hj, hne⟩
  by_cases hij : i = j
  · subst hij; rcases hj with hj | hj <;> rw [hj] <;> norm_num
  · rw [hne i hij, sub_self, abs_zero]; exact zero_le_one

end Papers.arxiv_2311_08796

end
