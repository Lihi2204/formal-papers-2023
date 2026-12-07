module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braden L. Crimmins, J. Alex Halderman,
   Bradley Sturt, "Improving the Security of United States Elections with Robust Optimization",
   arXiv:2308.02306 (v2), https://arxiv.org/abs/2308.02306v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2308_02306.MIPReformulations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Robust Logic and Accuracy Testing: Minimal Swaps and Oracle MIP Modification

Formalizes the swap-graph decomposition, minimal non-identity bijections, the modified binary
linear separation oracle, and the five-contest non-minimal swap benchmark from Crimmins,
Halderman, and Sturt (`arXiv:2308.02306v2`, Section 5.4, with proofs in Appendix F.5) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02306.BallotStyle.swapActiveContests`, `BallotStyle.swapEdgeRel`,
  `BallotStyle.swapGraph`, `BallotStyle.SwapComponent`, `BallotStyle.swapComponentSupp`, and
  `BallotStyle.swapComponentCount`: the undirected swap graph `𝒢^σ = (𝒱^σ, ℰ^σ)` and its
  connected components `𝒦^σ_1, …, 𝒦^σ_{K^σ}`.
- `Papers.arxiv_2308_02306.BallotStyle.IsMinimalSwap`: minimal non-identity bijections with a
  single connected swap-graph component (`defn:minimal`).
- `Papers.arxiv_2308_02306.BallotStyle.componentSwap`,
  `BallotStyle.isMinimalSwap_componentSwap`, `BallotStyle.componentSwap_isFeasibleOracle`, and
  `BallotStyle.iUnion_feasibleSetROSubset_componentSwap`: restriction of a swap to a connected
  component and decomposition of `(CUT)` and `ℱ(Σ̂ ∪ {σ})` (`thm:minimal`).
- `Papers.arxiv_2308_02306.oracleMIPModifiedObj`,
  `Papers.arxiv_2308_02306.BallotStyle.IsOptimalOracleMIPModified`,
  `BallotStyle.isMinimalSwap_and_isFeasibleOracle_of_isOptimalOracleMIPModified`, and
  `BallotStyle.exists_isOptimalOracleMIPModified`: modified binary linear separation oracle and
  optimality of minimal swaps (`prob:oracle_mip_modified`, `thm:minimal_reform`).
- `Papers.arxiv_2308_02306.figMinimalStyle`, `figMinimalPerm`,
  `swapComponentCount_figMinimalPerm`, and `not_isMinimalSwap_figMinimalPerm`: five-contest,
  eleven-candidate non-minimal swap benchmark (`fig:minimal`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v2`), lines 877–958
  (`appx:improvements:swap`, `defn:minimal`, `fig:minimal`, `thm:minimal`, `thm:minimal_reform`,
  `prob:oracle_mip_modified`) and lines 1657–1738 (proofs of `thm:minimal` and
  `thm:minimal_reform`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02306

section SwapGraphAndDecomposition

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- The subset `𝒱^σ` of contests containing at least one candidate moved by `σ`. -/
noncomputable def swapActiveContests (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) : Finset Contest := by
  classical
  exact Finset.univ.filter fun c : Contest ↦ ∃ i ∈ S.candidates c, σ i ≠ i

@[simp]
theorem mem_swapActiveContests_iff (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) {c : Contest} :
    c ∈ S.swapActiveContests σ ↔ ∃ i ∈ S.candidates c, σ i ≠ i := by
  classical
  simp [swapActiveContests]

/-- Every candidate belonging to a contest outside `𝒱^σ` is fixed by `σ`. -/
theorem apply_eq_of_notMem_swapActiveContests (S : BallotStyle Cand Contest)
    {σ : Equiv.Perm Cand} {c : Contest} (hc : c ∉ S.swapActiveContests σ)
    {i : Cand} (hi : i ∈ S.candidates c) : σ i = i := by
  rw [mem_swapActiveContests_iff] at hc
  push Not at hc
  exact hc i hi

/-- For every non-identity bijection `σ ∈ Σ`, the active contest set `𝒱^σ` is nonempty. -/
theorem swapActiveContests_nonempty (S : BallotStyle Cand Contest)
    {σ : Equiv.Perm Cand} (hσ : σ ∈ swapSet Cand) : (S.swapActiveContests σ).Nonempty := by
  obtain ⟨i, hi⟩ := mem_swapSet_iff_exists_ne.mp hσ
  exact ⟨S.contestOf i,
    (S.mem_swapActiveContests_iff σ).mpr ⟨i, S.mem_candidates_contestOf i, hi⟩⟩

/-- The symmetric contest relation `ℰ^σ` holding when `σ` maps a candidate of one contest into
the other. -/
def swapEdgeRel (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) (c c' : Contest) : Prop :=
  ∃ i ∈ S.candidates c, ∃ i' ∈ S.candidates c', σ i = i' ∨ σ i' = i

theorem swapEdgeRel_def (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) :
    S.swapEdgeRel σ =
      fun c c' ↦ ∃ i ∈ S.candidates c, ∃ i' ∈ S.candidates c', σ i = i' ∨ σ i' = i := by rfl

@[simp]
theorem swapEdgeRel_iff (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) (c c' : Contest) :
    S.swapEdgeRel σ c c' ↔
      ∃ i ∈ S.candidates c, ∃ i' ∈ S.candidates c', σ i = i' ∨ σ i' = i := by rfl

/-- Symmetry of the contest swap relation `ℰ^σ`. -/
theorem swapEdgeRel_symm (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand)
    {c c' : Contest} (h : S.swapEdgeRel σ c c') : S.swapEdgeRel σ c' c := by
  rcases h with ⟨i, hi, i', hi', hσ | hσ⟩
  · exact ⟨i', hi', i, hi, Or.inr hσ⟩
  · exact ⟨i', hi', i, hi, Or.inl hσ⟩

private theorem mem_swapActiveContests_pair_of_map (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) {c c' : Contest} (hne : c ≠ c') {i i' : Cand}
    (hi : i ∈ S.candidates c) (hi' : i' ∈ S.candidates c') (hσ : σ i = i') :
    c ∈ S.swapActiveContests σ ∧ c' ∈ S.swapActiveContests σ := by
  have hii' : i ≠ i' := fun heq ↦ hne (S.contest_eq_of_mem hi (heq ▸ hi'))
  exact ⟨(S.mem_swapActiveContests_iff σ).mpr ⟨i, hi, hσ ▸ hii'.symm⟩,
    (S.mem_swapActiveContests_iff σ).mpr ⟨i', hi', fun hfix ↦
      hii' (σ.injective (hσ.trans hfix.symm))⟩⟩

/-- Any distinct contests linked by `ℰ^σ` both belong to `𝒱^σ`. -/
theorem mem_swapActiveContests_of_swapEdgeRel_of_ne (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) {c c' : Contest} (hne : c ≠ c') (h : S.swapEdgeRel σ c c') :
    c ∈ S.swapActiveContests σ ∧ c' ∈ S.swapActiveContests σ := by
  rcases h with ⟨i, hi, i', hi', hσ | hσ⟩
  · exact S.mem_swapActiveContests_pair_of_map σ hne hi hi' hσ
  · exact (S.mem_swapActiveContests_pair_of_map σ hne.symm hi' hi hσ).symm

/-- The undirected swap graph `𝒢^σ` on the active contest set `𝒱^σ`. -/
def swapGraph (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) :
    SimpleGraph {c : Contest // c ∈ S.swapActiveContests σ} where
  Adj u v := u ≠ v ∧ S.swapEdgeRel σ u.1 v.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, S.swapEdgeRel_symm σ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem swapGraph_adj_iff (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand)
    (u v : {c : Contest // c ∈ S.swapActiveContests σ}) :
    (S.swapGraph σ).Adj u v ↔ u ≠ v ∧ S.swapEdgeRel σ u.1 v.1 := by rfl

/-- Type of connected components of the undirected swap graph `𝒢^σ`. -/
abbrev SwapComponent (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) : Type _ :=
  (S.swapGraph σ).ConnectedComponent

/-- The finite set `𝒦^σ_k ⊆ 𝒱^σ` of contests belonging to connected component `K` of `𝒢^σ`. -/
noncomputable def swapComponentSupp (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) : Finset Contest := by
  classical
  exact Finset.univ.filter fun c : Contest ↦
    ∃ h : c ∈ S.swapActiveContests σ, (S.swapGraph σ).connectedComponentMk ⟨c, h⟩ = K

@[simp]
theorem mem_swapComponentSupp_iff (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) {c : Contest} :
    c ∈ S.swapComponentSupp σ K ↔
      ∃ h : c ∈ S.swapActiveContests σ, (S.swapGraph σ).connectedComponentMk ⟨c, h⟩ = K := by
  classical
  simp [swapComponentSupp]

/-- Every contest in component `K`'s support belongs to `𝒱^σ`. -/
theorem swapComponentSupp_subset_swapActiveContests (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) :
    S.swapComponentSupp σ K ⊆ S.swapActiveContests σ :=
  fun _ hc ↦ ((S.mem_swapComponentSupp_iff σ K).mp hc).1

/-- Every connected component of `𝒢^σ` has nonempty contest support. -/
theorem swapComponentSupp_nonempty (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) :
    (S.swapComponentSupp σ K).Nonempty := by
  induction K using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨v.1, (S.mem_swapComponentSupp_iff σ _).mpr ⟨v.2, rfl⟩⟩

/-- Distinct connected components of `𝒢^σ` have disjoint contest supports. -/
theorem pairwiseDisjoint_swapComponentSupp (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) :
    Pairwise fun K₁ K₂ : S.SwapComponent σ ↦
      Disjoint (S.swapComponentSupp σ K₁) (S.swapComponentSupp σ K₂) := by
  intro K₁ K₂ hne
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  obtain ⟨_, rfl⟩ := (S.mem_swapComponentSupp_iff σ K₁).mp hc₁
  obtain ⟨_, rfl⟩ := (S.mem_swapComponentSupp_iff σ K₂).mp hc₂
  exact hne rfl

/-- The supports of the connected components of `𝒢^σ` union to `𝒱^σ`. -/
theorem iUnion_swapComponentSupp (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) :
    (⋃ K : S.SwapComponent σ, (S.swapComponentSupp σ K : Set Contest)) =
      (S.swapActiveContests σ : Set Contest) := by
  ext c
  simp only [Set.mem_iUnion, Finset.mem_coe, mem_swapComponentSupp_iff]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨(S.swapGraph σ).connectedComponentMk ⟨c, h⟩, h, rfl⟩⟩

/-- The number `K^σ` of connected components of the swap graph `𝒢^σ`. -/
noncomputable def swapComponentCount (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) : ℕ := by
  classical
  let _ : Fintype (S.SwapComponent σ) := Fintype.ofFinite (S.SwapComponent σ)
  exact Fintype.card (S.SwapComponent σ)

/-- `K^σ` equals `Nat.card` of the connected-component type of `𝒢^σ`. -/
theorem swapComponentCount_eq_natCard (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) :
    S.swapComponentCount σ = Nat.card (S.SwapComponent σ) := by
  classical
  let _ : Fintype (S.SwapComponent σ) := Fintype.ofFinite (S.SwapComponent σ)
  rw [swapComponentCount, Nat.card_eq_fintype_card]

/-- `K^σ` equals `Fintype.card` of `S.SwapComponent σ`. -/
theorem swapComponentCount_eq_fintypeCard (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) [Fintype (S.SwapComponent σ)] :
    S.swapComponentCount σ = Fintype.card (S.SwapComponent σ) := by
  rw [swapComponentCount_eq_natCard, Nat.card_eq_fintype_card]

/-- Every non-identity bijection `σ ∈ Σ` induces at least one connected component (`0 < K^σ`). -/
theorem swapComponentCount_pos (S : BallotStyle Cand Contest)
    {σ : Equiv.Perm Cand} (hσ : σ ∈ swapSet Cand) :
    0 < S.swapComponentCount σ := by
  obtain ⟨c, hc⟩ := S.swapActiveContests_nonempty hσ
  have _ : Nonempty (S.SwapComponent σ) := ⟨(S.swapGraph σ).connectedComponentMk ⟨c, hc⟩⟩
  rw [swapComponentCount_eq_natCard]
  exact Nat.card_pos

/-- A non-identity bijection `σ ∈ Σ` is minimal if its swap graph `𝒢^σ` has a single connected
component (`K^σ = 1`). -/
def IsMinimalSwap (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) : Prop :=
  σ ∈ swapSet Cand ∧ S.swapComponentCount σ = 1

theorem isMinimalSwap_def (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) :
    S.IsMinimalSwap σ = (σ ∈ swapSet Cand ∧ S.swapComponentCount σ = 1) := by rfl

@[simp]
theorem isMinimalSwap_iff (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) :
    S.IsMinimalSwap σ ↔ σ ∈ swapSet Cand ∧ S.swapComponentCount σ = 1 := by rfl

/-- Candidate membership in a connected component's contests is preserved by `σ`. -/
theorem contestOf_apply_mem_swapComponentSupp_iff (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) (i : Cand) :
    S.contestOf (σ i) ∈ S.swapComponentSupp σ K ↔
      S.contestOf i ∈ S.swapComponentSupp σ K := by
  by_cases hcc : S.contestOf (σ i) = S.contestOf i
  · rw [hcc]
  · have hedge : S.swapEdgeRel σ (S.contestOf i) (S.contestOf (σ i)) :=
      ⟨i, S.mem_candidates_contestOf i, σ i, S.mem_candidates_contestOf (σ i), Or.inl rfl⟩
    obtain ⟨hc, hc'⟩ := S.mem_swapActiveContests_of_swapEdgeRel_of_ne σ (Ne.symm hcc) hedge
    have hadj : (S.swapGraph σ).Adj ⟨S.contestOf i, hc⟩ ⟨S.contestOf (σ i), hc'⟩ :=
      ⟨fun heq ↦ hcc (congr_arg Subtype.val heq).symm, hedge⟩
    have hcomp := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    simp only [mem_swapComponentSupp_iff]
    exact ⟨fun ⟨_, hK⟩ ↦ ⟨hc, hcomp.trans hK⟩, fun ⟨_, hK⟩ ↦ ⟨hc', hcomp.symm.trans hK⟩⟩

/-- Restriction `σ_k` of `σ` to the contests in connected component `K`, acting as `σ` on
candidates of contests in `𝒦^σ_k` and as the identity elsewhere. -/
noncomputable def componentSwap (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) : Equiv.Perm Cand := by
  classical
  exact
    { toFun := fun i ↦ if S.contestOf i ∈ S.swapComponentSupp σ K then σ i else i
      invFun := fun i ↦ if S.contestOf i ∈ S.swapComponentSupp σ K then σ.symm i else i
      left_inv := fun i ↦ by
        by_cases hi : S.contestOf i ∈ S.swapComponentSupp σ K
        · simp [hi, (S.contestOf_apply_mem_swapComponentSupp_iff σ K i).mpr hi]
        · simp [hi]
      right_inv := fun i ↦ by
        by_cases hi : S.contestOf i ∈ S.swapComponentSupp σ K
        · have hiff := S.contestOf_apply_mem_swapComponentSupp_iff σ K (σ.symm i)
          rw [σ.apply_symm_apply] at hiff
          simp [hi, hiff.mp hi]
        · simp [hi] }

theorem componentSwap_apply (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand)
    (K : S.SwapComponent σ) (i : Cand)
    [Decidable (S.contestOf i ∈ S.swapComponentSupp σ K)] :
    S.componentSwap σ K i =
      if S.contestOf i ∈ S.swapComponentSupp σ K then σ i else i := by
  by_cases h : S.contestOf i ∈ S.swapComponentSupp σ K <;> simp [componentSwap, h]

/-- On candidates of any contest in `𝒦^σ_k`, `componentSwap σ K` agrees with `σ`. -/
theorem componentSwap_apply_of_mem (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand)
    (K : S.SwapComponent σ) {c : Contest} (hc : c ∈ S.swapComponentSupp σ K)
    {i : Cand} (hi : i ∈ S.candidates c) : S.componentSwap σ K i = σ i := by
  classical
  rw [S.componentSwap_apply, S.contestOf_eq_iff.mpr hi]
  simp only [hc, ↓reduceIte]

/-- On candidates of any contest outside `𝒦^σ_k`, `componentSwap σ K` acts as the identity. -/
theorem componentSwap_apply_of_notMem (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand)
    (K : S.SwapComponent σ) {c : Contest} (hc : c ∉ S.swapComponentSupp σ K)
    {i : Cand} (hi : i ∈ S.candidates c) : S.componentSwap σ K i = i := by
  classical
  rw [S.componentSwap_apply, S.contestOf_eq_iff.mpr hi]
  simp only [hc, ↓reduceIte]

/-- Each component restriction `σ_k` is a non-identity bijection (`σ_k ∈ Σ`). -/
theorem componentSwap_mem_swapSet (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) :
    S.componentSwap σ K ∈ swapSet Cand := by
  obtain ⟨c, hc⟩ := S.swapComponentSupp_nonempty σ K
  obtain ⟨i, hi, hne⟩ :=
    (S.mem_swapActiveContests_iff σ).mp (S.swapComponentSupp_subset_swapActiveContests σ K hc)
  exact mem_swapSet_iff_exists_ne.mpr ⟨i, S.componentSwap_apply_of_mem σ K hc hi ▸ hne⟩

/-- The active contests of `σ_k` are precisely the contests in component `K`. -/
theorem swapActiveContests_componentSwap (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) :
    S.swapActiveContests (S.componentSwap σ K) = S.swapComponentSupp σ K := by
  ext c
  rw [mem_swapActiveContests_iff]
  refine ⟨fun ⟨i, hi, hne⟩ ↦ by_contra fun hnot ↦
    hne (S.componentSwap_apply_of_notMem σ K hnot hi), fun hc ↦ ?_⟩
  obtain ⟨i, hi, hne⟩ :=
    (S.mem_swapActiveContests_iff σ).mp (S.swapComponentSupp_subset_swapActiveContests σ K hc)
  exact ⟨i, hi, S.componentSwap_apply_of_mem σ K hc hi ▸ hne⟩

private theorem swapEdgeRel_componentSwap_iff (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) {c c' : Contest}
    (hc : c ∈ S.swapComponentSupp σ K) (hc' : c' ∈ S.swapComponentSupp σ K) :
    S.swapEdgeRel (S.componentSwap σ K) c c' ↔ S.swapEdgeRel σ c c' := by
  simp only [swapEdgeRel_iff]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦
    exists_congr fun i' ↦ and_congr_right fun hi' ↦ ?_
  rw [S.componentSwap_apply_of_mem σ K hc hi, S.componentSwap_apply_of_mem σ K hc' hi']

/-- Every component restriction `σ_k` has a connected swap graph and is therefore minimal. -/
theorem isMinimalSwap_componentSwap (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) :
    S.IsMinimalSwap (S.componentSwap σ K) := by
  refine (S.isMinimalSwap_iff _).mpr ⟨S.componentSwap_mem_swapSet σ K, ?_⟩
  rw [swapComponentCount_eq_natCard, Nat.card_eq_one_iff_exists]
  obtain ⟨c₀, hc₀⟩ := S.swapComponentSupp_nonempty σ K
  have hc₀_act : c₀ ∈ S.swapActiveContests (S.componentSwap σ K) :=
    (S.swapActiveContests_componentSwap σ K).symm ▸ hc₀
  refine ⟨(S.swapGraph (S.componentSwap σ K)).connectedComponentMk ⟨c₀, hc₀_act⟩, fun C ↦ ?_⟩
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h u =>
    apply SimpleGraph.ConnectedComponent.sound
    have hu_supp : u.1 ∈ S.swapComponentSupp σ K := S.swapActiveContests_componentSwap σ K ▸ u.2
    obtain ⟨hu_act, hu_K⟩ := (S.mem_swapComponentSupp_iff σ K).mp hu_supp
    obtain ⟨hc₀_σ, hc₀_K⟩ := (S.mem_swapComponentSupp_iff σ K).mp hc₀
    have hreach_σ : Relation.ReflTransGen (S.swapGraph σ).Adj ⟨u.1, hu_act⟩ ⟨c₀, hc₀_σ⟩ :=
      (SimpleGraph.reachable_iff_reflTransGen _ _).mp
        (SimpleGraph.ConnectedComponent.exact (hu_K.trans hc₀_K.symm))
    suffices ∀ (w : {c : Contest // c ∈ S.swapActiveContests σ}),
        Relation.ReflTransGen (S.swapGraph σ).Adj ⟨u.1, hu_act⟩ w →
        ∀ (hw : w.1 ∈ S.swapActiveContests (S.componentSwap σ K)),
        (S.swapGraph (S.componentSwap σ K)).Reachable u ⟨w.1, hw⟩ from
      this ⟨c₀, hc₀_σ⟩ hreach_σ hc₀_act
    intro w hrt
    induction hrt with
    | refl => exact fun _ ↦ SimpleGraph.Reachable.refl u
    | tail h_ux hadj ih =>
      rename_i x y
      intro hy
      have hx_K : (S.swapGraph σ).connectedComponentMk x = K :=
        (SimpleGraph.ConnectedComponent.sound
          ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr h_ux)).symm.trans hu_K
      have hx_supp : x.1 ∈ S.swapComponentSupp σ K :=
        (S.mem_swapComponentSupp_iff σ K).mpr ⟨x.2, hx_K⟩
      have hy_supp : y.1 ∈ S.swapComponentSupp σ K := S.swapActiveContests_componentSwap σ K ▸ hy
      have hx_act : x.1 ∈ S.swapActiveContests (S.componentSwap σ K) :=
        (S.swapActiveContests_componentSwap σ K).symm ▸ hx_supp
      have hadj_τ : (S.swapGraph (S.componentSwap σ K)).Adj ⟨x.1, hx_act⟩ ⟨y.1, hy⟩ :=
        ⟨fun heq ↦ hadj.1 (Subtype.ext (Subtype.mk.inj heq)),
          (S.swapEdgeRel_componentSwap_iff σ K hx_supp hy_supp).mpr hadj.2⟩
      exact (ih hx_act).trans hadj_τ.reachable

private theorem swapContestCount_componentSwap_of_mem (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) {c : Contest}
    (hc : c ∈ S.swapComponentSupp σ K) (β₀ : Finset Cand) :
    S.swapContestCount (S.componentSwap σ K) c β₀ = S.swapContestCount σ c β₀ := by
  classical
  rw [swapContestCount_eq_card_filter, swapContestCount_eq_card_filter]
  exact congr_arg Finset.card
    (Finset.filter_congr fun j hj ↦ by rw [S.componentSwap_apply_of_mem σ K hc hj])

private theorem swapContestCount_componentSwap_of_notMem (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) {c : Contest}
    (hc : c ∉ S.swapComponentSupp σ K) (β₀ : Finset Cand) :
    S.swapContestCount (S.componentSwap σ K) c β₀ = S.contestCount c β₀ := by
  classical
  rw [swapContestCount_eq_card_filter, contestCount_eq_card_filter]
  exact congr_arg Finset.card
    (Finset.filter_congr fun j hj ↦ by rw [S.componentSwap_apply_of_notMem σ K hc hj])

/-- Candidate tally under `σ_k` equals `T^σ_i` on contests in `𝒦^σ_k` and `T*_i` outside. -/
theorem swapTally_componentSwap (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (σ : Equiv.Perm Cand) (K : S.SwapComponent σ) (i : Cand)
    [Decidable (S.contestOf i ∈ S.swapComponentSupp σ K)] :
    S.swapTally (S.componentSwap σ K) β i =
      if S.contestOf i ∈ S.swapComponentSupp σ K then S.swapTally σ β i
      else S.honestTally β i := by
  classical
  split_ifs with hc
  · rw [S.swapTally_eq_sum_ite, S.swapTally_eq_sum_ite]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [S.componentSwap_apply_of_mem σ K hc (S.mem_candidates_contestOf i),
      S.swapContestCount_componentSwap_of_mem σ K hc (β b)]
  · rw [S.swapTally_eq_sum_ite, S.honestTally_eq_sum_ite]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [S.componentSwap_apply_of_notMem σ K hc (S.mem_candidates_contestOf i),
      S.swapContestCount_componentSwap_of_notMem σ K hc (β b)]

private theorem swapTally_eq_honestTally_of_notMem_swapActiveContests
    (S : BallotStyle Cand Contest) {B : ℕ} (β : Fin B → Finset Cand)
    {σ : Equiv.Perm Cand} {i : Cand} (hc : S.contestOf i ∉ S.swapActiveContests σ) :
    S.swapTally σ β i = S.honestTally β i := by
  classical
  rw [S.swapTally_eq_sum_ite, S.honestTally_eq_sum_ite]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hcount : S.swapContestCount σ (S.contestOf i) (β b) =
      S.contestCount (S.contestOf i) (β b) := by
    rw [swapContestCount_eq_card_filter, contestCount_eq_card_filter]
    exact congr_arg Finset.card
      (Finset.filter_congr fun j hj ↦ by rw [S.apply_eq_of_notMem_swapActiveContests hc hj])
  rw [S.apply_eq_of_notMem_swapActiveContests hc (S.mem_candidates_contestOf i), hcount]

/-- Every component restriction `σ_k` of a `(CUT)`-feasible swap `σ` is itself feasible for
`(CUT)`. -/
theorem componentSwap_isFeasibleOracle (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} {σ : Equiv.Perm Cand} (hfeas : S.IsFeasibleOracle β σ)
    (K : S.SwapComponent σ) : S.IsFeasibleOracle β (S.componentSwap σ K) := by
  classical
  rw [S.isFeasibleOracle_iff] at hfeas ⊢
  refine ⟨S.componentSwap_mem_swapSet σ K, funext fun i ↦ ?_⟩
  rw [S.swapTally_componentSwap β σ K i]
  split_ifs
  · exact congr_fun hfeas.2 i
  · rfl

/-- Whenever `(CUT)` admits a feasible solution, it admits a minimal feasible solution. -/
theorem exists_isMinimalSwap_isFeasibleOracle (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} {σ : Equiv.Perm Cand} (hfeas : S.IsFeasibleOracle β σ) :
    ∃ σ' : Equiv.Perm Cand, S.IsMinimalSwap σ' ∧ S.IsFeasibleOracle β σ' := by
  obtain ⟨c, hc⟩ := S.swapActiveContests_nonempty ((S.isFeasibleOracle_iff β σ).mp hfeas).1
  let K : S.SwapComponent σ := (S.swapGraph σ).connectedComponentMk ⟨c, hc⟩
  exact ⟨S.componentSwap σ K, S.isMinimalSwap_componentSwap σ K,
    S.componentSwap_isFeasibleOracle hfeas K⟩

/-- Decomposing `σ` into its minimal component restrictions `σ_k` partitions the remaining
feasible region `ℱ(Σ̂ ∪ {σ})` as `⋃_k ℱ(Σ̂ ∪ {σ_k})`. -/
theorem iUnion_feasibleSetROSubset_componentSwap (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (SigmaHat : Finset (Equiv.Perm Cand))
    [DecidableEq (Equiv.Perm Cand)] :
    (⋃ K : S.SwapComponent σ,
      S.feasibleSetROSubset (insert (S.componentSwap σ K) SigmaHat)) =
      S.feasibleSetROSubset (insert σ SigmaHat) := by
  classical
  ext d
  simp only [Set.mem_iUnion, S.mem_feasibleSetROSubset_iff, S.isFeasibleROSubset_iff,
    Finset.forall_mem_insert]
  constructor
  · rintro ⟨K, hB, hval, hneK, hSigmaHat⟩
    refine ⟨hB, hval, ?_, hSigmaHat⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hneK
    rw [S.swapTally_componentSwap d.2 σ K i] at hi
    split_ifs at hi
    · exact fun heq ↦ hi (congr_fun heq i)
    · exact absurd rfl hi
  · rintro ⟨hB, hval, hne, hSigmaHat⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hc : S.contestOf i ∈ S.swapActiveContests σ :=
      by_contra fun hnot ↦ hi (S.swapTally_eq_honestTally_of_notMem_swapActiveContests d.2 hnot)
    let K : S.SwapComponent σ := (S.swapGraph σ).connectedComponentMk ⟨S.contestOf i, hc⟩
    have hcK : S.contestOf i ∈ S.swapComponentSupp σ K :=
      (S.mem_swapComponentSupp_iff σ K).mpr ⟨hc, rfl⟩
    refine ⟨K, hB, hval, fun heq ↦ ?_, hSigmaHat⟩
    have hi' := congr_fun heq i
    rw [S.swapTally_componentSwap d.2 σ K i] at hi'
    simp only [hcK, ↓reduceIte] at hi'
    exact hi hi'

/-- For any `(CUT)`-feasible `σ`, every component swap `σ_k` is `(CUT)`-feasible and
`⋃_k ℱ(Σ̂ ∪ {σ_k}) = ℱ(Σ̂ ∪ {σ})`. -/
theorem isFeasibleOracle_componentSwap_and_iUnion (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} {σ : Equiv.Perm Cand} (hfeas : S.IsFeasibleOracle β σ)
    (SigmaHat : Finset (Equiv.Perm Cand)) [DecidableEq (Equiv.Perm Cand)] :
    (∀ K : S.SwapComponent σ, S.IsFeasibleOracle β (S.componentSwap σ K)) ∧
      (⋃ K : S.SwapComponent σ,
        S.feasibleSetROSubset (insert (S.componentSwap σ K) SigmaHat)) =
        S.feasibleSetROSubset (insert σ SigmaHat) :=
  ⟨S.componentSwap_isFeasibleOracle hfeas,
    S.iUnion_feasibleSetROSubset_componentSwap σ SigmaHat⟩

end BallotStyle

end SwapGraphAndDecomposition

section ModifiedOracleMIP

/-! ### Modified Binary Linear Separation Oracle (`prob:oracle_mip_modified`) -/

/-- Off-diagonal objective `∑_i ∑_{j ≠ i} x_{i, j}` of the modified binary linear separation
oracle. -/
noncomputable def oracleMIPModifiedObj {Cand : Type*} [Fintype Cand]
    (x : Cand → Cand → ℝ) : ℝ := by
  classical
  exact ∑ i : Cand, ∑ j ∈ Finset.univ.erase i, x i j

/-- Explicit finite-sum formula for `oracleMIPModifiedObj`. -/
theorem oracleMIPModifiedObj_eq_sum {Cand : Type*} [Fintype Cand] [DecidableEq Cand]
    (x : Cand → Cand → ℝ) :
    oracleMIPModifiedObj x = ∑ i : Cand, ∑ j ∈ Finset.univ.erase i, x i j := by
  classical
  rw [oracleMIPModifiedObj]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ext j; simp

/-- Evaluated on a permutation matrix `permMatrix σ`, the modified oracle objective counts the
candidates moved by `σ`. -/
theorem oracleMIPModifiedObj_permMatrix {Cand : Type*} [Fintype Cand] [DecidableEq Cand]
    (σ : Equiv.Perm Cand) :
    oracleMIPModifiedObj (permMatrix σ) =
      ((Finset.univ.filter fun i : Cand ↦ σ i ≠ i).card : ℝ) := by
  rw [oracleMIPModifiedObj_eq_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hne
  · rw [Nat.cast_one, Finset.sum_eq_single (σ i)]
    · exact permMatrix_eq_one_iff.mpr rfl
    · exact fun j _ hj ↦ permMatrix_eq_zero_iff.mpr hj.symm
    · exact fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hnot
  · push Not at hne
    rw [Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj ↦ permMatrix_eq_zero_iff.mpr ?_
    rw [hne]
    exact (Finset.mem_erase.mp hj).1.symm

section BallotStyleMIP

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Optimality of a binary matrix `x` for the modified separation MIP minimizing off-diagonal
entries subject to `S.OracleMIPFeasible β x`. -/
def IsOptimalOracleMIPModified (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (x : Cand → Cand → ℝ) : Prop :=
  S.OracleMIPFeasible β x ∧
    ∀ x' : Cand → Cand → ℝ,
      S.OracleMIPFeasible β x' → oracleMIPModifiedObj x ≤ oracleMIPModifiedObj x'

theorem isOptimalOracleMIPModified_def (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (x : Cand → Cand → ℝ) :
    S.IsOptimalOracleMIPModified β x =
      (S.OracleMIPFeasible β x ∧
        ∀ x' : Cand → Cand → ℝ,
          S.OracleMIPFeasible β x' → oracleMIPModifiedObj x ≤ oracleMIPModifiedObj x') := by rfl

@[simp]
theorem isOptimalOracleMIPModified_iff (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (x : Cand → Cand → ℝ) :
    S.IsOptimalOracleMIPModified β x ↔
      S.OracleMIPFeasible β x ∧
        ∀ x' : Cand → Cand → ℝ,
          S.OracleMIPFeasible β x' → oracleMIPModifiedObj x ≤ oracleMIPModifiedObj x' := by rfl

/-- Every feasible binary matrix `x` of the separation MIP induces a unique permutation `σ`
satisfying `σ i = j ↔ x i j = 1`. -/
theorem existsUnique_perm_of_oracleMIPFeasible (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} {x : Cand → Cand → ℝ} (hx : S.OracleMIPFeasible β x) :
    ∃! σ : Equiv.Perm Cand, ∀ i j : Cand, σ i = j ↔ x i j = 1 := by
  rcases (S.oracleMIPFeasible_iff β x).mp hx with ⟨hbin, hrow, hcol, _, _, _⟩
  have hrowU : ∀ i : Cand, ∃! j : Cand, x i j = 1 :=
    fun i ↦ existsUnique_eq_one_of_sum_eq_one (hbin i) (hrow i)
  have hcolU : ∀ j : Cand, ∃! i : Cand, x i j = 1 :=
    fun j ↦ existsUnique_eq_one_of_sum_eq_one (fun i ↦ hbin i j) (hcol j)
  let σ₀ : Equiv.Perm Cand :=
    { toFun := fun i ↦ (hrowU i).choose
      invFun := fun j ↦ (hcolU j).choose
      left_inv := fun i ↦ ((hcolU ((hrowU i).choose)).choose_spec.2 i
        (hrowU i).choose_spec.1).symm
      right_inv := fun j ↦ ((hrowU ((hcolU j).choose)).choose_spec.2 j
        (hcolU j).choose_spec.1).symm }
  refine ⟨σ₀, fun i j ↦ ⟨fun heq ↦ heq ▸ (hrowU i).choose_spec.1,
    fun h1 ↦ ((hrowU i).choose_spec.2 j h1).symm⟩, fun σ₁ hσ₁ ↦ ?_⟩
  ext i
  exact (hσ₁ i (σ₀ i)).mpr (hrowU i).choose_spec.1

/-- Any optimal solution `x` to the modified separation MIP on an overvote-free deck encodes a
minimal non-identity bijection feasible for `(CUT)`. -/
theorem isMinimalSwap_and_isFeasibleOracle_of_isOptimalOracleMIPModified
    (S : BallotStyle Cand Contest) {B : ℕ} {β : Fin B → Finset Cand}
    (hβ : ∀ b : Fin B, β b ∈ S.validBallots) {x : Cand → Cand → ℝ}
    (hopt : S.IsOptimalOracleMIPModified β x) {σ : Equiv.Perm Cand}
    (hσ : ∀ i j : Cand, σ i = j ↔ x i j = 1) :
    S.IsMinimalSwap σ ∧ S.IsFeasibleOracle β σ := by
  classical
  obtain ⟨hx, hmin⟩ := (S.isOptimalOracleMIPModified_iff β x).mp hopt
  have hx_eq : x = permMatrix σ :=
    (eq_permMatrix_iff ((S.oracleMIPFeasible_iff β x).mp hx).1).mpr hσ
  have hfeas : S.IsFeasibleOracle β σ :=
    (S.oracleMIPFeasible_permMatrix_iff hβ σ).mp (hx_eq ▸ hx)
  have hσ_swap : σ ∈ swapSet Cand := ((S.isFeasibleOracle_iff β σ).mp hfeas).1
  refine ⟨(S.isMinimalSwap_iff σ).mpr ⟨hσ_swap, ?_⟩, hfeas⟩
  have hpos : 0 < S.swapComponentCount σ := S.swapComponentCount_pos hσ_swap
  by_contra hne1
  let _ : Fintype (S.SwapComponent σ) := Fintype.ofFinite (S.SwapComponent σ)
  have hgt1 : 1 < Fintype.card (S.SwapComponent σ) := by
    rw [← S.swapComponentCount_eq_fintypeCard σ]; omega
  obtain ⟨K₁, K₂, hK⟩ := Fintype.one_lt_card_iff.mp hgt1
  let σ₁ : Equiv.Perm Cand := S.componentSwap σ K₁
  have hx₁ : S.OracleMIPFeasible β (permMatrix σ₁) :=
    (S.oracleMIPFeasible_permMatrix_iff hβ σ₁).mpr (S.componentSwap_isFeasibleOracle hfeas K₁)
  have hsub : (Finset.univ.filter fun i : Cand ↦ σ₁ i ≠ i) ⊂
      (Finset.univ.filter fun i : Cand ↦ σ i ≠ i) := by
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨c₂, hc₂⟩ := S.swapComponentSupp_nonempty σ K₂
      obtain ⟨i₂, hi₂, hmove₂⟩ := (S.mem_swapActiveContests_iff σ).mp
        (S.swapComponentSupp_subset_swapActiveContests σ K₂ hc₂)
      have hc₂_not : c₂ ∉ S.swapComponentSupp σ K₁ :=
        Finset.disjoint_right.mp (S.pairwiseDisjoint_swapComponentSupp σ hK) hc₂
      refine ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hmove₂⟩, fun hmem ↦ ?_⟩
      exact (Finset.mem_filter.mp hmem).2 (S.componentSwap_apply_of_notMem σ K₁ hc₂_not hi₂)
    · intro i hi
      have hmove : S.componentSwap σ K₁ i ≠ i := (Finset.mem_filter.mp hi).2
      rw [S.componentSwap_apply] at hmove
      split_ifs at hmove
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmove⟩
      · exact absurd rfl hmove
  have hlt_real : ((Finset.univ.filter fun i : Cand ↦ σ₁ i ≠ i).card : ℝ) <
      ((Finset.univ.filter fun i : Cand ↦ σ i ≠ i).card : ℝ) := by
    exact_mod_cast Finset.card_lt_card hsub
  have hle := hmin (permMatrix σ₁) hx₁
  rw [hx_eq, oracleMIPModifiedObj_permMatrix, oracleMIPModifiedObj_permMatrix] at hle
  linarith

/-- Whenever `(CUT)` is feasible on an overvote-free deck, the modified separation MIP admits an
optimal solution. -/
theorem exists_isOptimalOracleMIPModified (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hβ : ∀ b : Fin B, β b ∈ S.validBallots)
    (hfeas : ∃ σ : Equiv.Perm Cand, S.IsFeasibleOracle β σ) :
    ∃ x : Cand → Cand → ℝ, S.IsOptimalOracleMIPModified β x := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := hfeas
  have hex : ∃ k : ℕ, ∃ x : Cand → Cand → ℝ,
      S.OracleMIPFeasible β x ∧ oracleMIPModifiedObj x = (k : ℝ) :=
    ⟨(Finset.univ.filter fun i : Cand ↦ σ₀ i ≠ i).card, permMatrix σ₀,
      (S.oracleMIPFeasible_permMatrix_iff hβ σ₀).mpr hσ₀, oracleMIPModifiedObj_permMatrix σ₀⟩
  obtain ⟨x_opt, hx_opt, hobj_opt⟩ := Nat.find_spec hex
  refine ⟨x_opt, (S.isOptimalOracleMIPModified_iff β x_opt).mpr ⟨hx_opt, fun x' hx' ↦ ?_⟩⟩
  obtain ⟨σ', _, rfl⟩ := (S.oracleMIPFeasible_iff_exists_perm hβ x').mp hx'
  have hk_le := Nat.find_min' hex ⟨permMatrix σ', hx', oracleMIPModifiedObj_permMatrix σ'⟩
  rw [hobj_opt, oracleMIPModifiedObj_permMatrix]
  exact_mod_cast hk_le

end BallotStyle

end BallotStyleMIP

end ModifiedOracleMIP

section NonMinimalBenchmark

/-! ### Five-Contest Non-Minimal Swap Benchmark (`fig:minimal`) -/

/-- Candidate partition `(3, 2, 2, 1, 3)` for the five-contest, eleven-candidate ballot style in
Figure 5(a) (`figures/non_minimal_swap.png`, 0-indexed): Contest 1 `{0, 1, 2}` (Candidates 1–3),
Contest 2 `{3, 4}` (Candidates 4–5), Contest 3 `{5, 6}` (Candidates 6–7), Contest 4 `{7}`
(Candidate 8), and Contest 5 `{8, 9, 10}` (Candidates 9–11). -/
def figMinimalCandidates : Fin 5 → Finset (Fin 11)
  | 0 => {0, 1, 2}
  | 1 => {3, 4}
  | 2 => {5, 6}
  | 3 => {7}
  | 4 => {8, 9, 10}

/-- Per-contest vote limits `maxVotes = 1` ("Vote for no more than 1") across all five contests in
Figure 5(a) (`figures/non_minimal_swap.png`). -/
def figMinimalMaxVotes : Fin 5 → ℕ := fun _ ↦ 1

/-- Five-contest, eleven-candidate ballot style from Figure 5(a) (`fig:nonminimal`). -/
def figMinimalStyle : BallotStyle (Fin 11) (Fin 5) where
  candidates := figMinimalCandidates
  maxVotes := figMinimalMaxVotes
  contest_nonempty := ⟨0⟩
  exists_contest := by decide
  pairwiseDisjoint := fun c₁ c₂ hne ↦ by
    fin_cases c₁ <;> fin_cases c₂ <;> (try exact absurd rfl hne) <;> decide
  one_le_maxVotes := by decide
  maxVotes_le_card := by decide

/-- Non-minimal candidate-to-target permutation `σ = (1 3)(7 10 9)` from Figure 5(a)
(`figures/non_minimal_swap.png`, 0-indexed): swaps Candidate 2 (`1`) and Candidate 4 (`3`), and
cycles `7 ↦ 10 ↦ 9 ↦ 7` so Target 8 (`7`) maps to Candidate 10 (`9`), Target 10 (`9`) maps to
Candidate 11 (`10`), and Target 11 (`10`) maps to Candidate 8 (`7`). -/
def figMinimalPerm : Equiv.Perm (Fin 11) :=
  Equiv.swap 1 3 * (Equiv.swap 7 9 * Equiv.swap 7 10)

/-- `figMinimalPerm` is a non-identity bijection (`∈ Σ`). -/
theorem figMinimalPerm_mem_swapSet : figMinimalPerm ∈ swapSet (Fin 11) :=
  mem_swapSet_iff_exists_ne.mpr ⟨1, by decide⟩

/-- The active contest set `𝒱^σ` of `figMinimalPerm` consists of `{0, 1, 3, 4}` (Contests 1, 2, 4,
and 5), leaving Contest 3 (`2`) inactive (`figures/undirected_graph_for_swap.png`). -/
theorem swapActiveContests_figMinimalPerm :
    figMinimalStyle.swapActiveContests figMinimalPerm = {0, 1, 3, 4} := by
  ext c; rw [BallotStyle.mem_swapActiveContests_iff]; fin_cases c <;> decide

/-- Contest 3 (`2`) is outside `𝒱^σ` under `figMinimalPerm`. -/
theorem contestThree_notMem_swapActiveContests_figMinimalPerm :
    (2 : Fin 5) ∉ figMinimalStyle.swapActiveContests figMinimalPerm := by
  rw [swapActiveContests_figMinimalPerm]; decide

/-- `figMinimalPerm` has four active contests (`|𝒱^σ| = 4`). -/
theorem card_swapActiveContests_figMinimalPerm :
    (figMinimalStyle.swapActiveContests figMinimalPerm).card = 4 := by
  rw [swapActiveContests_figMinimalPerm]; decide

/-- Self-loop structure of `ℰ^σ` in Figure 5(b) (`figures/undirected_graph_for_swap.png`):
Contests 1 (`0`), 2 (`1`), and 5 (`4`) carry self-loops, whereas single-candidate Contest 4 (`3`)
has no self-loop because its sole candidate `7` maps into Contest 5 (`10`). -/
theorem swapEdgeRel_selfLoops_figMinimalPerm :
    figMinimalStyle.swapEdgeRel figMinimalPerm 0 0 ∧
      figMinimalStyle.swapEdgeRel figMinimalPerm 1 1 ∧
      ¬ figMinimalStyle.swapEdgeRel figMinimalPerm 3 3 ∧
      figMinimalStyle.swapEdgeRel figMinimalPerm 4 4 := by
  simp only [BallotStyle.swapEdgeRel_iff]; decide

private def figMinimalSide
    (u : {c : Fin 5 // c ∈ figMinimalStyle.swapActiveContests figMinimalPerm}) : Bool :=
  decide (u.1 = 0 ∨ u.1 = 1)

private theorem figMinimalSide_eq_of_swapEdgeRel :
    ∀ c₁ c₂ : Fin 5, figMinimalStyle.swapEdgeRel figMinimalPerm c₁ c₂ →
      decide (c₁ = 0 ∨ c₁ = 1) = decide (c₂ = 0 ∨ c₂ = 1) := by
  simp only [BallotStyle.swapEdgeRel_iff]; decide

/-- The swap graph `𝒢^σ` of `figMinimalPerm` in Figure 5(b) has two connected components (`{0, 1}`
and `{3, 4}`). -/
theorem swapComponentCount_figMinimalPerm :
    figMinimalStyle.swapComponentCount figMinimalPerm = 2 := by
  rw [BallotStyle.swapComponentCount_eq_natCard]
  have hmem (c : Fin 5) (hc : c ∈ ({0, 1, 3, 4} : Finset (Fin 5))) :
      c ∈ figMinimalStyle.swapActiveContests figMinimalPerm :=
    swapActiveContests_figMinimalPerm.symm ▸ hc
  let G := figMinimalStyle.swapGraph figMinimalPerm
  have hadj01 : G.Adj ⟨0, hmem 0 (by decide)⟩ ⟨1, hmem 1 (by decide)⟩ :=
    ⟨fun h ↦ absurd (Subtype.mk.inj h) (by decide),
      show figMinimalStyle.swapEdgeRel figMinimalPerm 0 1 from
        ⟨1, by decide, 3, by decide, Or.inl (by decide)⟩⟩
  have hadj34 : G.Adj ⟨3, hmem 3 (by decide)⟩ ⟨4, hmem 4 (by decide)⟩ :=
    ⟨fun h ↦ absurd (Subtype.mk.inj h) (by decide),
      show figMinimalStyle.swapEdgeRel figMinimalPerm 3 4 from
        ⟨7, by decide, 10, by decide, Or.inl (by decide)⟩⟩
  have hreach : ∀ (u w : {c : Fin 5 // c ∈ figMinimalStyle.swapActiveContests figMinimalPerm}),
      G.Reachable u w → figMinimalSide u = figMinimalSide w := by
    intro u w hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => rfl
    | tail _ hadj ih => exact ih.trans (figMinimalSide_eq_of_swapEdgeRel _ _ hadj.2)
  let e : G.ConnectedComponent ≃ Bool :=
    { toFun := Quot.lift figMinimalSide fun u w hr ↦ hreach u w hr
      invFun := fun b ↦
        if b then G.connectedComponentMk ⟨0, hmem 0 (by decide)⟩
        else G.connectedComponentMk ⟨3, hmem 3 (by decide)⟩
      left_inv := fun C ↦ by
        induction C using SimpleGraph.ConnectedComponent.ind with
        | h u =>
          have hu : u.1 ∈ ({0, 1, 3, 4} : Finset (Fin 5)) :=
            swapActiveContests_figMinimalPerm ▸ u.2
          rcases u with ⟨c, hc⟩
          fin_cases c
          · rfl
          · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj01
          · simp at hu
          · rfl
          · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj34
      right_inv := fun b ↦ by cases b <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Consequently, `figMinimalPerm` from Figure 5 is not minimal (`fig:minimal`). -/
theorem not_isMinimalSwap_figMinimalPerm :
    ¬ figMinimalStyle.IsMinimalSwap figMinimalPerm := by
  rw [BallotStyle.isMinimalSwap_iff, swapComponentCount_figMinimalPerm]
  omega

end NonMinimalBenchmark

end Papers.arxiv_2308_02306
