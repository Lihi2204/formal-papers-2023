module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Eliminability and Characterization of A-Nash Implementation (Proposition 2 & Theorem 3)

Formalizes deviation graphs, eliminability, Proposition 2 (`prop:elimset`, `main.tex:482-484,
548-562`), a counterexample clarifying the observed-cycle requirement in the statement of
Proposition 2 (`main.tex:479`), and Theorem 3 (`thm:a-nashcharacterisation`, `main.tex:492-504`).

## Main definitions

* `Papers.arxiv_2307_05076.ConcurrentGame.Distinguishable`,
  `Papers.arxiv_2307_05076.ConcurrentGame.InitialDeviation`: distinguishability and initial
  unilateral deviations (`main.tex:348`).
* `Papers.arxiv_2307_05076.ConcurrentGame.DeviationGraph`,
  `Papers.arxiv_2307_05076.ConcurrentGame.DeviationPath`,
  `Papers.arxiv_2307_05076.ConcurrentGame.ObservedDeviationPath`: deviation graphs, literal
  deviation paths, and observed deviation paths (`main.tex:475-480`).
* `Papers.arxiv_2307_05076.ConcurrentGame.Eliminates`,
  `Papers.arxiv_2307_05076.ConcurrentGame.Eliminable`: elimination of strategy-profile sets
  under dynamic taxation schemes (`main.tex:480`).

## Main results

* `Papers.arxiv_2307_05076.eliminable_iff_exists_finite_deviationGraph`: Proposition 2
  (`prop:elimset`), characterizing eliminability of a finite set of strategy profiles via finite
  deviation graphs whose observed deviation cycles each involve at least two distinct agents.
* `Papers.arxiv_2307_05076.not_eliminable_of_literal_deviation_cycle_condition`: counterexample
  showing that restricting condition (2) of Proposition 2 to literal (unobserved) deviation cycles
  (`main.tex:479`) does not imply eliminability.
* `Papers.arxiv_2307_05076.ani_nonempty_iff`: Theorem 3 (`thm:a-nashcharacterisation`), proving
  `ANI(𝒢, Υ) ≠ ∅ ↔ ENI(𝒢, Υ) ≠ ∅ ∧ Eliminable 𝒢 (NE_{¬Υ}(𝒢⁰))`.
-/

namespace Papers.arxiv_2307_05076

public section

/-! ### Deviation Graphs and Eliminability (`main.tex:348, 475-481`) -/

namespace ConcurrentGame

variable {Φ : Type*}

/-- Two strategy profiles are distinguishable iff they generate distinct runs (`main.tex:348`). -/
def Distinguishable (G : ConcurrentGame Φ) (σ₁ σ₂ : StrategyProfile G.toArenaStructure) : Prop :=
  runOf G.toArenaStructure σ₁ ≠ runOf G.toArenaStructure σ₂

/-- Initial deviation `σ →_i σ'` for agent `i`: `σ' = (σ_{-i}, σ_i')` with `σ_i' ≠ σ_i`,
`i ∈ W(σ) → i ∈ W(σ')`, and `ρ(σ) ≠ ρ(σ')` (`main.tex:348`). -/
def InitialDeviation (G : ConcurrentGame Φ) (i : G.Agent)
    (σ σ' : StrategyProfile G.toArenaStructure) : Prop :=
  ∃ σi' : Strategy G.toArenaStructure i,
    σi' ≠ σ i ∧
    σ' = updateProfile σ i σi' ∧
    (i ∈ G.winners σ → i ∈ G.winners σ') ∧
    G.Distinguishable σ σ'

/-- If `σ →_i σ'` and `σ →_j σ'`, then `i = j` (a unilateral deviation uniquely determines the
deviating agent). -/
theorem InitialDeviation.agent_unique {G : ConcurrentGame Φ} {i j : G.Agent}
    {σ σ' : StrategyProfile G.toArenaStructure}
    (hi : G.InitialDeviation i σ σ') (hj : G.InitialDeviation j σ σ') : i = j := by
  by_contra hne
  obtain ⟨σi', hσi', rfl, -, -⟩ := hi
  obtain ⟨σj', -, hEq, -, -⟩ := hj
  have := congrFun hEq i
  rw [updateProfile_self, updateProfile_ne σ hne] at this
  exact hσi' this

/-- Every strictly beneficial deviation under any taxation scheme `T` is an initial deviation. -/
theorem initialDeviation_of_pref {G : ConcurrentGame Φ} {T : DynamicTax G.toArenaStructure}
    {i : G.Agent} {σ : StrategyProfile G.toArenaStructure} {σi' : Strategy G.toArenaStructure i}
    (hpref : G.Pref T i (runOf G.toArenaStructure (updateProfile σ i σi'))
        (runOf G.toArenaStructure σ)) :
    G.InitialDeviation i σ (updateProfile σ i σi') := by
  have hdist : G.Distinguishable σ (updateProfile σ i σi') := by
    intro heq
    rw [← heq, G.pref_iff_utility_gt] at hpref
    exact lt_irrefl _ hpref
  have hne : σi' ≠ σ i := by
    intro heq
    apply hdist
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji; rw [updateProfile_self, heq]
    · rw [updateProfile_ne σ hji]
  have hwin : i ∈ G.winners σ → i ∈ G.winners (updateProfile σ i σi') := by
    intro hw
    rw [G.mem_winners_iff] at hw ⊢
    rcases (G.pref_iff T i _ _).mp hpref with ⟨hdev, _⟩ | ⟨hiff, _⟩
    · exact hdev
    · exact hiff.mpr hw
  exact ⟨σi', hne, rfl, hwin, hdist⟩

/-- A deviation graph `Γ = (𝒱, E)` over strategy profiles of `G` (`main.tex:475`). -/
structure DeviationGraph (G : ConcurrentGame Φ) where
  /-- Set of vertices `𝒱 ⊆ Σ`. -/
  V : Set (StrategyProfile G.toArenaStructure)
  /-- Directed edges `E ⊆ 𝒱 × 𝒱` representing initial deviations. -/
  E : Set (StrategyProfile G.toArenaStructure × StrategyProfile G.toArenaStructure)
  edge_mem_V : ∀ p ∈ E, p.1 ∈ V ∧ p.2 ∈ V
  edge_initialDev : ∀ p ∈ E, ∃ i : G.Agent, G.InitialDeviation i p.1 p.2

/-- A deviation graph `Γ` is finite when its vertex set `𝒱` is finite (`main.tex:483`). -/
def DeviationGraph.IsFinite {G : ConcurrentGame Φ} (Γ : G.DeviationGraph) : Prop :=
  Γ.V.Finite

/-- A dynamic taxation scheme `T` induces `Γ` iff for all `σ, σ' ∈ 𝒱`, `(σ, σ') ∈ E` holds iff
some agent strictly prefers `σ'` to `σ` under `T` (`main.tex:475`). -/
def DeviationGraph.InducedBy {G : ConcurrentGame Φ} (Γ : G.DeviationGraph)
    (T : DynamicTax G.toArenaStructure) : Prop :=
  ∀ σ ∈ Γ.V, ∀ σ' ∈ Γ.V,
    (∃ i : G.Agent, G.Pref T i (runOf G.toArenaStructure σ') (runOf G.toArenaStructure σ)) ↔
      (σ, σ') ∈ Γ.E

/-- A non-trivial deviation path `P = (σ^1, …, σ^m)` (`m ≥ 2`, stored as `Fin (len + 2)`) in `Γ`
(`main.tex:475`). -/
structure DeviationPath {G : ConcurrentGame Φ} (Γ : G.DeviationGraph) where
  /-- Number of edges minus one (`m = len + 2 ≥ 2` vertices, `len + 1 ≥ 1` edges). -/
  len : ℕ
  /-- Vertices along the path. -/
  nodes : Fin (len + 2) → StrategyProfile G.toArenaStructure
  /-- Every consecutive pair is an edge in `Γ`. -/
  isEdge : ∀ j : Fin (len + 1), (nodes j.castSucc, nodes j.succ) ∈ Γ.E

/-- A deviation path `P` involves agent `i` iff some step is an `i`-deviation
(`main.tex:480`). -/
def DeviationPath.Involves {G : ConcurrentGame Φ} {Γ : G.DeviationGraph}
    (P : DeviationPath Γ) (i : G.Agent) : Prop :=
  ∃ j : Fin (P.len + 1), G.InitialDeviation i (P.nodes j.castSucc) (P.nodes j.succ)

/-- A literal deviation cycle as written in `main.tex:479`: a deviation path `(σ^1, …, σ^m)`
with `ρ(σ^1) = ρ(σ^m)`. -/
def DeviationPath.IsCycle {G : ConcurrentGame Φ} {Γ : G.DeviationGraph}
    (P : DeviationPath Γ) : Prop :=
  runOf G.toArenaStructure (P.nodes 0) = runOf G.toArenaStructure (P.nodes (Fin.last _))

/-- An observed deviation path `P_o = (ρ^1, …, ρ^m)` (`m ≥ 2`) together with an underlying sequence
of `Γ`-edges connecting runs (`main.tex:478`). -/
structure ObservedDeviationPath {G : ConcurrentGame Φ} (Γ : G.DeviationGraph) where
  /-- Number of steps minus one (`m = len + 2 ≥ 2` runs, `len + 1 ≥ 1` steps). -/
  len : ℕ
  /-- Sequence of runs `(ρ^1, …, ρ^m)`. -/
  runs : Fin (len + 2) → Run G.toArenaStructure
  /-- Source strategy profile of each underlying `Γ`-edge witnessing `ρ^j → ρ^{j+1}`. -/
  src : Fin (len + 1) → StrategyProfile G.toArenaStructure
  /-- Destination strategy profile of each underlying `Γ`-edge witnessing `ρ^j → ρ^{j+1}`. -/
  dst : Fin (len + 1) → StrategyProfile G.toArenaStructure
  src_run : ∀ j : Fin (len + 1), runOf G.toArenaStructure (src j) = runs j.castSucc
  dst_run : ∀ j : Fin (len + 1), runOf G.toArenaStructure (dst j) = runs j.succ
  isEdge : ∀ j : Fin (len + 1), (src j, dst j) ∈ Γ.E

/-- An observed deviation path `P_o` is an observed deviation cycle when `ρ^1 = ρ^m`. -/
def ObservedDeviationPath.IsCycle {G : ConcurrentGame Φ} {Γ : G.DeviationGraph}
    (P : ObservedDeviationPath Γ) : Prop :=
  P.runs 0 = P.runs (Fin.last _)

/-- An observed deviation path `P_o` involves agent `i` when some underlying step is an
`i`-deviation. -/
def ObservedDeviationPath.Involves {G : ConcurrentGame Φ} {Γ : G.DeviationGraph}
    (P : ObservedDeviationPath Γ) (i : G.Agent) : Prop :=
  ∃ j : Fin (P.len + 1), G.InitialDeviation i (P.src j) (P.dst j)

/-- A dynamic taxation scheme `T` eliminates a set `X ⊆ Σ` iff `NE(𝒢^T) ∩ X = ∅`
(`main.tex:480`). -/
def Eliminates (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure)
    (X : Set (StrategyProfile G.toArenaStructure)) : Prop :=
  G.NashEq T ∩ X = ∅

/-- A set `X ⊆ Σ` is eliminable iff some dynamic taxation scheme eliminates it (`main.tex:480`). -/
def Eliminable (G : ConcurrentGame Φ) (X : Set (StrategyProfile G.toArenaStructure)) : Prop :=
  ∃ T : DynamicTax G.toArenaStructure, G.Eliminates T X

theorem eliminates_iff (G : ConcurrentGame Φ) (T : DynamicTax G.toArenaStructure)
    (X : Set (StrategyProfile G.toArenaStructure)) :
    G.Eliminates T X ↔ ∀ σ ∈ X, σ ∉ G.NashEq T := by
  simp only [Eliminates, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, not_and]
  exact ⟨fun h σ hX hNE => h σ hNE hX, fun h σ hNE hX => h σ hX hNE⟩

end ConcurrentGame

open ConcurrentGame

/-! ### Auxiliary lemmas on runs and single-agent observed deviations -/

private theorem exists_action_ne_of_run_ne {Φ : Type*} {A : ArenaStructure Φ}
    {ρ₁ ρ₂ : Run A} (hne : ρ₁ ≠ ρ₂) : ∃ t : ℕ, ρ₁.actions t ≠ ρ₂.actions t := by
  by_contra h
  push Not at h
  exact hne (Run.ext_actions (funext h))

private theorem cesaroLiminf_bounds_of_eventually {f : ℕ → ℝ} {m M B : ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (hfB : ∀ j, f j ≤ B)
    (K : ℕ) (hm : ∀ j ≥ K, m ≤ f j) (hM : ∀ j ≥ K, f j ≤ M) :
    m ≤ cesaroLiminf f ∧ cesaroLiminf f ≤ M := by
  let g : ℕ → ℝ := fun j => f (j + K)
  have hshift : cesaroLiminf f = cesaroLiminf g :=
    cesaroLiminf_shift K (fun j => hf0 (j + K)) (fun j => hfB (j + K)) hf0 hfB (fun _ => rfl)
  rw [hshift]
  exact cesaroLiminf_bounds (fun j => hm (j + K) (by omega)) (fun j => hM (j + K) (by omega))

/-! ### Proposition 2: Characterization of Eliminability of Finite Sets -/

/-- Single-agent observed deviation relation on runs induced by a deviation graph `Γ`. -/
private def obsRel {Φ : Type*} {G : ConcurrentGame Φ} (Γ : G.DeviationGraph)
    (i : G.Agent) (ρ₁ ρ₂ : Run G.toArenaStructure) : Prop :=
  ∃ σ₁ σ₂ : StrategyProfile G.toArenaStructure,
    (σ₁, σ₂) ∈ Γ.E ∧
    G.InitialDeviation i σ₁ σ₂ ∧
    runOf G.toArenaStructure σ₁ = ρ₁ ∧
    runOf G.toArenaStructure σ₂ = ρ₂

/-- Append a single observed step to an `ObservedDeviationPath`. -/
private abbrev obsPathSnoc {Φ : Type*} {G : ConcurrentGame Φ} {Γ : G.DeviationGraph}
    (P : ObservedDeviationPath Γ) (σ₁ σ₂ : StrategyProfile G.toArenaStructure)
    (hE : (σ₁, σ₂) ∈ Γ.E) (hsrc : runOf G.toArenaStructure σ₁ = P.runs (Fin.last _)) :
    ObservedDeviationPath Γ where
  len := P.len + 1
  runs := Fin.snoc P.runs (runOf G.toArenaStructure σ₂)
  src := Fin.snoc P.src σ₁
  dst := Fin.snoc P.dst σ₂
  src_run := fun j => by
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last]
      rw [hsrc, Fin.snoc_castSucc]
    · intro k
      simp only [Fin.snoc_castSucc]
      exact P.src_run k
  dst_run := fun j => by
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last, Fin.succ_last]
    · intro k
      have hs : k.castSucc.succ = k.succ.castSucc := rfl
      rw [hs, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact P.dst_run k
  isEdge := fun j => by
    refine Fin.lastCases ?_ ?_ j
    · simpa using hE
    · intro k
      simpa using P.isEdge k

/-- Any transitive chain of `obsRel Γ i` steps yields a monochromatic `ObservedDeviationPath`. -/
private theorem obsPath_of_transGen {Φ : Type*} {G : ConcurrentGame Φ} {Γ : G.DeviationGraph}
    {i : G.Agent} {ρ₁ ρ₂ : Run G.toArenaStructure}
    (h : Relation.TransGen (obsRel Γ i) ρ₁ ρ₂) :
    ∃ P : ObservedDeviationPath Γ,
      P.runs 0 = ρ₁ ∧
      P.runs (Fin.last _) = ρ₂ ∧
      ∀ j : Fin (P.len + 1), G.InitialDeviation i (P.src j) (P.dst j) := by
  induction h with
  | single hab =>
    obtain ⟨σ₁, σ₂, hE, hdev, rfl, rfl⟩ := hab
    refine ⟨{
      len := 0
      runs := fun k => if k.val = 0 then runOf G.toArenaStructure σ₁
        else runOf G.toArenaStructure σ₂
      src := fun _ => σ₁
      dst := fun _ => σ₂
      src_run := fun j => by
        have hj : j = 0 := Fin.ext (by omega)
        subst hj; rfl
      dst_run := fun j => by
        have hj : j = 0 := Fin.ext (by omega)
        subst hj; rfl
      isEdge := fun _ => hE }, rfl, rfl, fun _ => hdev⟩
  | tail _ hbc ih =>
    obtain ⟨P, h0, hlast, hall⟩ := ih
    obtain ⟨σ₁, σ₂, hE, hdev, hσ₁, hσ₂⟩ := hbc
    refine ⟨obsPathSnoc P σ₁ σ₂ hE (hσ₁.trans hlast.symm), ?_, ?_, ?_⟩
    · dsimp only [obsPathSnoc]
      have h0eq : (0 : Fin (P.len + 3)) = (0 : Fin (P.len + 2)).castSucc := rfl
      rw [h0eq, Fin.snoc_castSucc]
      exact h0
    · dsimp only [obsPathSnoc]
      rw [Fin.snoc_last]
      exact hσ₂
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [obsPathSnoc, Fin.snoc_last]
        exact hdev
      · intro k
        simp only [obsPathSnoc, Fin.snoc_castSucc]
        exact hall k

/-- If every observed deviation cycle in `Γ` involves at least two distinct agents, then for each
agent `i` the relation `obsRel Γ i` has no transitive self-loops. -/
private theorem not_transGen_obsRel_self {Φ : Type*} {G : ConcurrentGame Φ}
    {Γ : G.DeviationGraph}
    (hcyc : ∀ P : ObservedDeviationPath Γ, P.IsCycle →
      ∃ i j : G.Agent, i ≠ j ∧ P.Involves i ∧ P.Involves j)
    (i : G.Agent) (ρ : Run G.toArenaStructure) :
    ¬ Relation.TransGen (obsRel Γ i) ρ ρ := by
  intro hloop
  obtain ⟨P, h0, hlast, hall⟩ := obsPath_of_transGen hloop
  have his : P.IsCycle := h0.trans hlast.symm
  obtain ⟨i₁, i₂, hne, ⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := hcyc P his
  have h1 : i₁ = i := hj₁.agent_unique (hall j₁)
  have h2 : i₂ = i := hj₂.agent_unique (hall j₂)
  exact hne (h1.trans h2.symm)

/-- Prefix-recording transition up to horizon `K`: appends `α` until length `K`, then freezes. -/
private def prefixNext {Φ : Type*} {A : ArenaStructure Φ} (K : ℕ)
    (q : Σ m : Fin (K + 1), Fin m.val → A.ActionProfile) (α : A.ActionProfile) :
    Σ m : Fin (K + 1), Fin m.val → A.ActionProfile :=
  if h : q.1.val < K then
    ⟨⟨q.1.val + 1, by omega⟩, fun j => if hj : j.val < q.1.val then q.2 ⟨j.val, hj⟩ else α⟩
  else q

private def prefixState {Φ : Type*} {A : ArenaStructure Φ} (K : ℕ) (ρ : Run A) :
    ℕ → Σ m : Fin (K + 1), Fin m.val → A.ActionProfile
  | 0 => ⟨⟨0, Nat.zero_lt_succ K⟩, Fin.elim0⟩
  | v + 1 => prefixNext K (prefixState K ρ v) (ρ.actions v)

private theorem prefixState_eq_rec {Φ : Type*} {A : ArenaStructure Φ} (K : ℕ) (ρ : Run A)
    (v : ℕ) :
    Nat.rec (motive := fun _ => Σ m : Fin (K + 1), Fin m.val → A.ActionProfile)
      ⟨⟨0, Nat.zero_lt_succ K⟩, Fin.elim0⟩
      (fun t q => prefixNext K q (ρ.actions t)) v = prefixState K ρ v := by
  induction v with
  | zero => rfl
  | succ v ih => exact congrArg (fun q => prefixNext K q (ρ.actions v)) ih

private theorem prefixState_le {Φ : Type*} {A : ArenaStructure Φ} (K : ℕ)
    (ρ : Run A) (v : ℕ) (hv : v ≤ K) :
    prefixState K ρ v = ⟨⟨v, by omega⟩, fun j => ρ.actions j.val⟩ := by
  induction v with
  | zero =>
    unfold prefixState
    refine Sigma.ext rfl ?_
    exact heq_of_eq (funext fun j => Fin.elim0 j)
  | succ v ih =>
    have ih' := ih (by omega)
    rw [prefixState, ih']
    unfold prefixNext
    have hlt : v < K := by omega
    simp only [hlt, ↓reduceDIte]
    refine Sigma.ext rfl ?_
    refine heq_of_eq (funext fun j => ?_)
    have hjlt : j.val < v + 1 := j.isLt
    by_cases hj : j.val < v
    · simp only [hj, ↓reduceDIte]
    · have hjv : j.val = v := by omega
      dsimp only
      rw [dite_eq_right hj, hjv]

private theorem prefixState_ge {Φ : Type*} {A : ArenaStructure Φ} (K : ℕ)
    (ρ : Run A) (v : ℕ) (hv : K ≤ v) :
    prefixState K ρ v = ⟨⟨K, Nat.lt_succ_self K⟩, fun j => ρ.actions j.val⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hv
  clear hv
  induction d with
  | zero => exact prefixState_le K ρ K le_rfl
  | succ d ih =>
    rw [show K + (d + 1) = (K + d) + 1 by omega, prefixState, ih]
    unfold prefixNext
    simp

/-- **Proposition 2 (`prop:elimset`, `main.tex:482-484, 548-562`)**: A finite set `X ⊆ Σ` of
strategy profiles is eliminable iff there exists a finite deviation graph `Γ = (𝒱, E)` such that
every `σ ∈ X` has an outgoing edge in `E` and every observed deviation cycle in `Γ` involves at
least two distinct agents. -/
theorem eliminable_iff_exists_finite_deviationGraph {Φ : Type*} (G : ConcurrentGame Φ)
    (X : Set (StrategyProfile G.toArenaStructure)) (hX : X.Finite) :
    G.Eliminable X ↔
      ∃ Γ : G.DeviationGraph,
        Γ.IsFinite ∧
        (∀ σ ∈ X, ∃ σ' ∈ Γ.V, (σ, σ') ∈ Γ.E) ∧
        (∀ P : ObservedDeviationPath Γ, P.IsCycle →
          ∃ i j : G.Agent, i ≠ j ∧ P.Involves i ∧ P.Involves j) := by
  constructor
  · rintro ⟨T, hElim⟩
    rw [G.eliminates_iff] at hElim
    have hdev_exists : ∀ σ : X, ∃ (i : G.Agent) (σi' : Strategy G.toArenaStructure i),
        G.Pref T i (runOf G.toArenaStructure (updateProfile σ.1 i σi'))
          (runOf G.toArenaStructure σ.1) := by
      intro ⟨σ, hσX⟩
      have hnot := hElim σ hσX
      rw [G.mem_nashEq_iff] at hnot
      push Not at hnot
      exact hnot
    choose ag dev hpref using hdev_exists
    let nextProf : X → StrategyProfile G.toArenaStructure :=
      fun s => updateProfile s.1 (ag s) (dev s)
    let Vset : Set (StrategyProfile G.toArenaStructure) := X ∪ Set.range nextProf
    let Eset : Set (StrategyProfile G.toArenaStructure × StrategyProfile G.toArenaStructure) :=
      { p | ∃ s : X, p = (s.1, nextProf s) }
    have hVfin : Vset.Finite := by
      have : Finite X := hX.to_subtype
      exact hX.union (Set.finite_range nextProf)
    let Γ : G.DeviationGraph :=
      { V := Vset
        E := Eset
        edge_mem_V := by
          rintro p ⟨s, rfl⟩
          exact ⟨Or.inl s.2, Or.inr ⟨s, rfl⟩⟩
        edge_initialDev := by
          rintro p ⟨s, rfl⟩
          exact ⟨ag s, G.initialDeviation_of_pref (hpref s)⟩ }
    refine ⟨Γ, hVfin, ?_, ?_⟩
    · intro σ hσX
      exact ⟨nextProf ⟨σ, hσX⟩, Or.inr ⟨⟨σ, hσX⟩, rfl⟩, ⟨⟨σ, hσX⟩, rfl⟩⟩
    · intro P hcyc
      obtain ⟨i₀, hi₀⟩ := Γ.edge_initialDev (P.src 0, P.dst 0) (P.isEdge 0)
      by_contra hnot2
      have hall_i₀ : ∀ j : Fin (P.len + 1), G.InitialDeviation i₀ (P.src j) (P.dst j) := by
        intro j
        obtain ⟨ij, hij⟩ := Γ.edge_initialDev (P.src j, P.dst j) (P.isEdge j)
        by_cases heq : ij = i₀
        · rwa [← heq]
        · exfalso
          exact hnot2 ⟨i₀, ij, Ne.symm heq, ⟨0, hi₀⟩, ⟨j, hij⟩⟩
      have hstep_lt : ∀ j : Fin (P.len + 1),
          G.utility T i₀ (P.runs j.castSucc) < G.utility T i₀ (P.runs j.succ) := by
        intro j
        obtain ⟨s, hs⟩ := P.isEdge j
        have h1 : P.src j = s.1 := congrArg Prod.fst hs
        have h2 : P.dst j = nextProf s := congrArg Prod.snd hs
        have hdev_s : G.InitialDeviation (ag s) (P.src j) (P.dst j) := by
          rw [h1, h2]
          exact G.initialDeviation_of_pref (hpref s)
        have hagi : ag s = i₀ := hdev_s.agent_unique (hall_i₀ j)
        have hpr : G.Pref T i₀ (runOf G.toArenaStructure (P.dst j))
            (runOf G.toArenaStructure (P.src j)) := by
          rw [h1, h2, ← hagi]
          exact hpref s
        rw [P.src_run j, P.dst_run j, G.pref_iff_utility_gt] at hpr
        exact hpr
      have hchain : ∀ k : Fin (P.len + 2), 0 < k.val →
          G.utility T i₀ (P.runs 0) < G.utility T i₀ (P.runs k) := by
        intro ⟨k, hk⟩ hkpos
        dsimp only at hkpos
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 0
          · subst hm
            exact hstep_lt 0
          · have hprev := ih (by omega) (by omega)
            have hcur := hstep_lt ⟨m, by omega⟩
            exact hprev.trans hcur
      have hlt : G.utility T i₀ (P.runs 0) < G.utility T i₀ (P.runs (Fin.last _)) :=
        hchain (Fin.last _) (Nat.succ_pos _)
      rw [hcyc] at hlt
      exact lt_irrefl _ hlt
  · rintro ⟨Γ, hVfin, hOut, hCyc⟩
    classical
    let _ := G.fintypeAgent
    let _ := G.fintypeAc
    let Rfin : Finset (Run G.toArenaStructure) := (hVfin.image (runOf G.toArenaStructure)).toFinset
    have hmem_Rfin : ∀ {σ}, σ ∈ Γ.V → runOf G.toArenaStructure σ ∈ Rfin := by
      intro σ hσ
      rw [Set.Finite.mem_toFinset]
      exact ⟨σ, hσ, rfl⟩
    let diffStep : Run G.toArenaStructure × Run G.toArenaStructure → ℕ :=
      fun p => if h : p.1 ≠ p.2 then Nat.find (exists_action_ne_of_run_ne h) else 0
    let K : ℕ := 1 + (Rfin ×ˢ Rfin).sup diffStep
    have hK_sep : ∀ ρ₁ ∈ Rfin, ∀ ρ₂ ∈ Rfin,
        (∀ j : Fin K, ρ₁.actions j.val = ρ₂.actions j.val) → ρ₁ = ρ₂ := by
      intro ρ₁ h₁ ρ₂ h₂ hpref
      by_contra hne
      let t := Nat.find (exists_action_ne_of_run_ne hne)
      have ht_ne : ρ₁.actions t ≠ ρ₂.actions t := Nat.find_spec (exists_action_ne_of_run_ne hne)
      have ht_le : t ≤ (Rfin ×ˢ Rfin).sup diffStep := by
        have hmem : (ρ₁, ρ₂) ∈ Rfin ×ˢ Rfin := Finset.mem_product.mpr ⟨h₁, h₂⟩
        have hle := Finset.le_sup (f := diffStep) hmem
        dsimp only [diffStep] at hle
        rwa [dite_eq_left hne] at hle
      have htK : t < K := by omega
      exact ht_ne (hpref ⟨t, htK⟩)
    let rank : G.Agent → Run G.toArenaStructure → ℕ :=
      fun i ρ => (Rfin.filter fun ρ' => Relation.TransGen (obsRel Γ i) ρ ρ').card
    have hrank_lt : ∀ i ρ₁ ρ₂, ρ₂ ∈ Rfin → obsRel Γ i ρ₁ ρ₂ → rank i ρ₂ < rank i ρ₁ := by
      intro i ρ₁ ρ₂ hρ₂ hobs
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro ρ' hρ'
        rw [Finset.mem_filter] at hρ' ⊢
        exact ⟨hρ'.1, Relation.TransGen.head hobs hρ'.2⟩
      · intro heq
        have hmem1 : ρ₂ ∈ Rfin.filter (fun ρ' => Relation.TransGen (obsRel Γ i) ρ₁ ρ') :=
          Finset.mem_filter.mpr ⟨hρ₂, Relation.TransGen.single hobs⟩
        rw [← heq, Finset.mem_filter] at hmem1
        exact not_transGen_obsRel_self hCyc i ρ₂ hmem1.2
    let Q := Σ m : Fin (K + 1), Fin m.val → G.ActionProfile
    let _ : Nonempty Q := ⟨⟨⟨0, Nat.zero_lt_succ K⟩, Fin.elim0⟩⟩
    let qInit : Q := ⟨⟨0, Nat.zero_lt_succ K⟩, Fin.elim0⟩
    let outFn : Q → StaticTax G.toArenaStructure := fun q =>
      if hK : q.1.val = K then
        let w : Fin K → G.ActionProfile := fun j => q.2 ⟨j.val, by omega⟩
        if hEx : ∃ ρ ∈ Rfin, (fun j : Fin K => ρ.actions j.val) = w then
          let ρ := Classical.choose hEx
          fun _ _ i => (rank i ρ : NNReal) * (G.maxCost i + 1)
        else fun _ _ _ => 0
      else fun _ _ _ => 0
    let T : DynamicTax G.toArenaStructure :=
      DynamicTax.ofFintype (Q := Q) (prefixNext K) outFn qInit
    have hT_tax : ∀ ρ ∈ Rfin, ∀ v ≥ K, ∀ i,
        T.inducedTax ρ v (ρ.states v) (ρ.actions v) i =
          (rank i ρ : NNReal) * (G.maxCost i + 1) := by
      intro ρ hρ v hv i
      rw [DynamicTax.ofFintype_inducedTax, prefixState_eq_rec, prefixState_ge K ρ v hv]
      have hEx : ∃ ρ' ∈ Rfin,
          (fun j : Fin K => ρ'.actions j.val) = (fun j : Fin K => ρ.actions j.val) :=
        ⟨ρ, hρ, rfl⟩
      dsimp only [outFn]
      rw [dite_eq_left rfl, dite_eq_left hEx]
      have hspec := Classical.choose_spec hEx
      have heq : Classical.choose hEx = ρ :=
        hK_sep _ hspec.1 ρ hρ (fun j => congrFun hspec.2 j)
      rw [heq]
    have hT_bounds : ∀ ρ ∈ Rfin, ∀ i,
        (rank i ρ : ℝ) * ((G.maxCost i : ℝ) + 1) ≤
          DynamicTax.runCost G.toConcurrentArena T i ρ ∧
        DynamicTax.runCost G.toConcurrentArena T i ρ ≤
          (G.maxCost i : ℝ) + (rank i ρ : ℝ) * ((G.maxCost i : ℝ) + 1) := by
      intro ρ hρ i
      rw [DynamicTax.runCost_eq]
      refine cesaroLiminf_bounds_of_eventually
        (B := (DynamicTax.maxTaxedCost G.toConcurrentArena T i : ℝ))
        (fun v => (DynamicTax.stepCost G.toConcurrentArena T i ρ v).coe_nonneg)
        (fun v => by exact_mod_cast DynamicTax.stepCost_le_maxTaxedCost G.toConcurrentArena T i ρ v)
        K ?_ ?_
      · intro v hv
        rw [DynamicTax.stepCost_eq_inducedTax, hT_tax ρ hρ v hv i]
        push_cast
        have h0 : (0 : ℝ) ≤ (G.cost (ρ.states v) (ρ.actions v) i : ℝ) :=
          (G.cost (ρ.states v) (ρ.actions v) i).coe_nonneg
        linarith
      · intro v hv
        rw [DynamicTax.stepCost_eq_inducedTax, hT_tax ρ hρ v hv i]
        push_cast
        have hle : (G.cost (ρ.states v) (ρ.actions v) i : ℝ) ≤ (G.maxCost i : ℝ) := by
          exact_mod_cast G.cost_le_maxCost (ρ.states v) (ρ.actions v) i
        linarith
    refine ⟨T, ?_⟩
    rw [G.eliminates_iff]
    intro σ hσX hσNE
    obtain ⟨σ', hσ'V, hE⟩ := hOut σ hσX
    obtain ⟨i, hdev⟩ := Γ.edge_initialDev (σ, σ') hE
    have hdev' := hdev
    obtain ⟨σi', -, hσ'eq, hwin, -⟩ := hdev'
    have hσV : σ ∈ Γ.V := (Γ.edge_mem_V (σ, σ') hE).1
    have hρ1 : runOf G.toArenaStructure σ ∈ Rfin := hmem_Rfin hσV
    have hρ2 : runOf G.toArenaStructure σ' ∈ Rfin := hmem_Rfin hσ'V
    have hobs : obsRel Γ i (runOf G.toArenaStructure σ) (runOf G.toArenaStructure σ') :=
      ⟨σ, σ', hE, hdev, rfl, rfl⟩
    have hrl : rank i (runOf G.toArenaStructure σ') + 1 ≤ rank i (runOf G.toArenaStructure σ) :=
      hrank_lt i _ _ hρ2 hobs
    have hb1 := (hT_bounds _ hρ1 i).1
    have hb2 := (hT_bounds _ hρ2 i).2
    have hcost_lt : DynamicTax.runCost G.toConcurrentArena T i (runOf G.toArenaStructure σ') <
        DynamicTax.runCost G.toConcurrentArena T i (runOf G.toArenaStructure σ) := by
      have hrlR : (rank i (runOf G.toArenaStructure σ') : ℝ) + 1 ≤
          (rank i (runOf G.toArenaStructure σ) : ℝ) := by exact_mod_cast hrl
      have hc0 : (0 : ℝ) ≤ (G.maxCost i : ℝ) := (G.maxCost i).coe_nonneg
      nlinarith
    have hpref : G.Pref T i (runOf G.toArenaStructure (updateProfile σ i σi'))
        (runOf G.toArenaStructure σ) := by
      rw [← hσ'eq, G.pref_iff]
      by_cases hw : (runOf G.toArenaStructure σ).Satisfies (G.goal i)
      · have hw' : (runOf G.toArenaStructure σ').Satisfies (G.goal i) :=
          (G.mem_winners_iff σ' i).mp (hwin ((G.mem_winners_iff σ i).mpr hw))
        exact Or.inr ⟨⟨fun _ => hw, fun _ => hw'⟩, hcost_lt⟩
      · by_cases hw' : (runOf G.toArenaStructure σ').Satisfies (G.goal i)
        · exact Or.inl ⟨hw', hw⟩
        · exact Or.inr ⟨⟨fun h => absurd h hw', fun h => absurd h hw⟩, hcost_lt⟩
    exact (G.mem_nashEq_iff T σ).mp hσNE i σi' hpref

/-! ### Counterexample to the Literal (Unobserved) Cycle Condition of Proposition 2 -/

/-- Four arena states `{s₀, s_a, s_b, s_dead}` for the Proposition 2 counterexample. -/
inductive CEState : Type
  | s0
  | sa
  | sb
  | sdead
  deriving DecidableEq

instance instFintypeCEState : Fintype CEState where
  elems := {.s0, .sa, .sb, .sdead}
  complete := fun s => by cases s <;> decide

/-- Transition function for the Proposition 2 literal-cycle counterexample. -/
def ceTrans (s : CEState) (α : Fin 1 → Fin 2) : CEState :=
  match s with
  | .s0 => if α 0 = 0 then .sa else .sb
  | .sa => if α 0 = 0 then .sa else .sdead
  | .sb => if α 0 = 1 then .sb else .sdead
  | .sdead => .sdead

/-- State labelling for the Proposition 2 literal-cycle counterexample. -/
def ceLabel (s : CEState) : Set Bool :=
  match s with
  | .sa => {true}
  | .sb => {false}
  | .s0 | .sdead => ∅

/-- One-agent four-state concurrent game refuting the literal (unobserved) cycle wording of
Proposition 2 (`main.tex:479, 482-484`). -/
abbrev ceGame : ConcurrentGame.{0, 0, 0, 0} Bool where
  S := CEState
  fintypeS := instFintypeCEState
  nonemptyS := ⟨.s0⟩
  Agent := Fin 1
  fintypeAgent := inferInstance
  Ac := fun _ => Fin 2
  fintypeAc := fun _ => inferInstance
  nonemptyAc := fun _ => ⟨0⟩
  trans := ceTrans
  label := ceLabel
  s₀ := .s0
  cost := fun _ _ _ => 0
  goal := fun _ => LTL.or (LTL.next (LTL.always (.var true))) (LTL.next (LTL.always (.var false)))

private def ceStrat (n : ℕ) (a : Fin 2) : Strategy ceGame.toArenaStructure 0 where
  stateCount := n
  next := fun _ _ => 0
  act := fun _ => a
  init := 0

private def ceProf (n : ℕ) (a : Fin 2) : StrategyProfile ceGame.toArenaStructure :=
  fun i => (Fin.eq_zero i).symm ▸ ceStrat n a

private theorem ceProf_actions (n : ℕ) (a : Fin 2) (t : ℕ) :
    (runOf ceGame.toArenaStructure (ceProf n a)).actions t 0 = a := by
  rw [runOf_actions, profileAction_apply]
  rfl

private theorem ceProf_run_eq (n₁ n₂ : ℕ) (a : Fin 2) :
    runOf ceGame.toArenaStructure (ceProf n₁ a) = runOf ceGame.toArenaStructure (ceProf n₂ a) := by
  apply Run.ext_actions
  funext t i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  rw [ceProf_actions, ceProf_actions]

private theorem ceGame_goal_iff (ρ : Run ceGame.toArenaStructure) :
    ρ.Satisfies (ceGame.goal 0) ↔
      ρ = runOf ceGame.toArenaStructure (ceProf 0 0) ∨
      ρ = runOf ceGame.toArenaStructure (ceProf 0 1) := by
  constructor
  · intro hsat
    rw [Run.satisfies_iff] at hsat
    rw [show ceGame.goal 0 =
      LTL.or (LTL.next (LTL.always (.var true))) (LTL.next (LTL.always (.var false))) from rfl,
      LTL.sat_or] at hsat
    rcases hsat with hp | hq
    · left
      rw [LTL.sat_next, LTL.sat_always_iff] at hp
      have hst : ∀ t, ρ.states (t + 1) = .sa := by
        intro t
        have hmem := hp (t + 1) (by omega)
        simp only [LTL.sat_var, Run.trace_apply] at hmem
        change true ∈ ceLabel (ρ.states (t + 1)) at hmem
        cases hs : ρ.states (t + 1) <;> simp [ceLabel, hs] at hmem
        rfl
      apply Run.ext_actions
      funext t i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      rw [ceProf_actions]
      cases t with
      | zero =>
        have h1 := hst 0
        rw [ρ.state_succ, ρ.state_zero] at h1
        change ceTrans .s0 (ρ.actions 0) = .sa at h1
        unfold ceTrans at h1
        generalize ρ.actions 0 0 = a at h1 ⊢
        rcases a with ⟨_ | _ | _, _⟩ <;> [rfl; cases h1; omega]
      | succ m =>
        have h1 := hst (m + 1)
        rw [ρ.state_succ, hst m] at h1
        change ceTrans .sa (ρ.actions (m + 1)) = .sa at h1
        unfold ceTrans at h1
        generalize ρ.actions (m + 1) 0 = a at h1 ⊢
        rcases a with ⟨_ | _ | _, _⟩ <;> [rfl; cases h1; omega]
    · right
      rw [LTL.sat_next, LTL.sat_always_iff] at hq
      have hst : ∀ t, ρ.states (t + 1) = .sb := by
        intro t
        have hmem := hq (t + 1) (by omega)
        simp only [LTL.sat_var, Run.trace_apply] at hmem
        change false ∈ ceLabel (ρ.states (t + 1)) at hmem
        cases hs : ρ.states (t + 1) <;> simp [ceLabel, hs] at hmem
        rfl
      apply Run.ext_actions
      funext t i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      rw [ceProf_actions]
      cases t with
      | zero =>
        have h1 := hst 0
        rw [ρ.state_succ, ρ.state_zero] at h1
        change ceTrans .s0 (ρ.actions 0) = .sb at h1
        unfold ceTrans at h1
        generalize ρ.actions 0 0 = a at h1 ⊢
        rcases a with ⟨_ | _ | _, _⟩ <;> [cases h1; rfl; omega]
      | succ m =>
        have h1 := hst (m + 1)
        rw [ρ.state_succ, hst m] at h1
        change ceTrans .sb (ρ.actions (m + 1)) = .sb at h1
        unfold ceTrans at h1
        generalize ρ.actions (m + 1) 0 = a at h1 ⊢
        rcases a with ⟨_ | _ | _, _⟩ <;> [cases h1; rfl; omega]
  · rintro (rfl | rfl)
    · rw [Run.satisfies_iff,
        show ceGame.goal 0 =
          LTL.or (LTL.next (LTL.always (.var true))) (LTL.next (LTL.always (.var false))) from rfl,
        LTL.sat_or]
      left
      rw [LTL.sat_next, LTL.sat_always_iff]
      intro t ht
      simp only [LTL.sat_var, Run.trace_apply]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hst : ∀ m, (runOf ceGame.toArenaStructure (ceProf 0 0)).states (m + 1) = .sa := by
        intro m
        induction m with
        | zero =>
          rw [runOf_states_succ, runOf_states_zero]
          change ceTrans .s0 _ = .sa
          have ha : profileAction (ceProf 0 0) 0 0 = 0 := by
            simpa [runOf_actions] using ceProf_actions 0 0 0
          unfold ceTrans; rw [ha]; rfl
        | succ m ih =>
          rw [runOf_states_succ, ih]
          change ceTrans .sa _ = .sa
          have ha : profileAction (ceProf 0 0) (m + 1) 0 = 0 := by
            simpa [runOf_actions] using ceProf_actions 0 0 (m + 1)
          unfold ceTrans; rw [ha]; rfl
      rw [show 1 + k = k + 1 by omega, hst k]
      simp [ceLabel]
    · rw [Run.satisfies_iff,
        show ceGame.goal 0 =
          LTL.or (LTL.next (LTL.always (.var true))) (LTL.next (LTL.always (.var false))) from rfl,
        LTL.sat_or]
      right
      rw [LTL.sat_next, LTL.sat_always_iff]
      intro t ht
      simp only [LTL.sat_var, Run.trace_apply]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hst : ∀ m, (runOf ceGame.toArenaStructure (ceProf 0 1)).states (m + 1) = .sb := by
        intro m
        induction m with
        | zero =>
          rw [runOf_states_succ, runOf_states_zero]
          change ceTrans .s0 _ = .sb
          have ha : profileAction (ceProf 0 1) 0 0 = 1 := by
            simpa [runOf_actions] using ceProf_actions 0 1 0
          unfold ceTrans; rw [ha]; rfl
        | succ m ih =>
          rw [runOf_states_succ, ih]
          change ceTrans .sb _ = .sb
          have ha : profileAction (ceProf 0 1) (m + 1) 0 = 1 := by
            simpa [runOf_actions] using ceProf_actions 0 1 (m + 1)
          unfold ceTrans; rw [ha]; rfl
      rw [show 1 + k = k + 1 by omega, hst k]
      simp [ceLabel]

/-- Counterexample to the literal wording of Proposition 2 (`main.tex:479, 482-484`) when
condition (2) is quantified over literal (unobserved) `DeviationPath` cycles instead of
`ObservedDeviationPath` cycles. -/
theorem not_eliminable_of_literal_deviation_cycle_condition :
    ∃ (Φ : Type) (_ : Fintype Φ) (_ : Nonempty Φ) (G : ConcurrentGame.{0, 0, 0, 0} Φ)
      (X : Set (StrategyProfile G.toArenaStructure)) (_ : X.Finite),
      (∃ Γ : G.DeviationGraph,
        Γ.IsFinite ∧
        (∀ σ ∈ X, ∃ σ' ∈ Γ.V, (σ, σ') ∈ Γ.E) ∧
        (∀ P : DeviationPath Γ, P.IsCycle →
          ∃ i j : G.Agent, i ≠ j ∧ P.Involves i ∧ P.Involves j)) ∧
      ¬ G.Eliminable X := by
  let σ₁ := ceProf 0 0
  let σ₂ := ceProf 0 1
  let σ₃ := ceProf 1 1
  let σ₄ := ceProf 1 0
  have hdist12 : ceGame.Distinguishable σ₁ σ₂ := by
    intro h
    have h0 := congrFun (congrArg (fun ρ => ρ.actions 0) h) 0
    rw [ceProf_actions, ceProf_actions] at h0
    exact absurd h0 (by decide)
  have hdist34 : ceGame.Distinguishable σ₃ σ₄ := by
    intro h
    have h0 := congrFun (congrArg (fun ρ => ρ.actions 0) h) 0
    rw [ceProf_actions, ceProf_actions] at h0
    exact absurd h0 (by decide)
  have hdev12 : ceGame.InitialDeviation 0 σ₁ σ₂ := by
    refine ⟨σ₂ 0, ?_, ?_, ?_, hdist12⟩
    · intro heq
      have hact := congrArg (fun s => s.act 0) heq
      exact absurd hact (by decide)
    · funext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      rw [updateProfile_self]
    · intro _
      rw [ceGame.mem_winners_iff]
      exact (ceGame_goal_iff _).mpr (Or.inr rfl)
  have hdev34 : ceGame.InitialDeviation 0 σ₃ σ₄ := by
    refine ⟨σ₄ 0, ?_, ?_, ?_, hdist34⟩
    · intro heq
      have hact := congrArg (fun s => s.act 0) heq
      exact absurd hact (by decide)
    · funext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      rw [updateProfile_self]
    · intro _
      rw [ceGame.mem_winners_iff, ceProf_run_eq 1 0 0]
      exact (ceGame_goal_iff _).mpr (Or.inl rfl)
  let X : Set (StrategyProfile ceGame.toArenaStructure) := {σ₁, σ₃}
  have hXfin : X.Finite := (Set.finite_singleton σ₃).insert σ₁
  let Γ : ceGame.DeviationGraph :=
    { V := {σ₁, σ₂, σ₃, σ₄}
      E := {(σ₁, σ₂), (σ₃, σ₄)}
      edge_mem_V := by
        rintro p (rfl | rfl) <;> simp
      edge_initialDev := by
        rintro p (rfl | rfl)
        · exact ⟨0, hdev12⟩
        · exact ⟨0, hdev34⟩ }
  have hΓfin : Γ.IsFinite :=
    (((Set.finite_singleton σ₄).insert σ₃).insert σ₂).insert σ₁
  refine ⟨Bool, inferInstance, ⟨true⟩, ceGame, X, hXfin, ⟨Γ, hΓfin, ?_, ?_⟩, ?_⟩
  · rintro σ (rfl | rfl)
    · exact ⟨σ₂, by simp [Γ], by simp [Γ]⟩
    · exact ⟨σ₄, by simp [Γ], by simp [Γ]⟩
  · intro P hcyc
    exfalso
    cases hlen : P.len with
    | zero =>
      have he := P.isEdge ⟨0, by omega⟩
      simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      have hlast : Fin.last (P.len + 1) = (⟨0, by omega⟩ : Fin (P.len + 1)).succ := by
        apply Fin.ext; simp [hlen]
      have hzero : (0 : Fin (P.len + 2)) = (⟨0, by omega⟩ : Fin (P.len + 1)).castSucc := by
        apply Fin.ext; simp
      rw [DeviationPath.IsCycle, hzero, hlast] at hcyc
      rcases he with he1 | he2
      · obtain ⟨h1, h2⟩ := Prod.mk.inj he1
        rw [h1, h2] at hcyc
        exact hdist12 hcyc
      · obtain ⟨h1, h2⟩ := Prod.mk.inj he2
        rw [h1, h2] at hcyc
        exact hdist34 hcyc
    | succ m =>
      have he0 := P.isEdge ⟨0, by omega⟩
      have he1 := P.isEdge ⟨1, by omega⟩
      simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at he0 he1
      have hmid : (⟨0, by omega⟩ : Fin (P.len + 1)).succ =
          (⟨1, by omega⟩ : Fin (P.len + 1)).castSucc := by
        apply Fin.ext; rfl
      have hne21 : σ₂ ≠ σ₁ := fun h => hdist12 (congrArg (runOf ceGame.toArenaStructure) h.symm)
      have hne23 : σ₂ ≠ σ₃ := fun h => by
        have hc := congrArg (fun s => (s 0).stateCount) h
        exact absurd hc (by decide)
      have hne41 : σ₄ ≠ σ₁ := fun h => by
        have hc := congrArg (fun s => (s 0).stateCount) h
        exact absurd hc (by decide)
      have hne43 : σ₄ ≠ σ₃ := fun h => hdist34 (congrArg (runOf ceGame.toArenaStructure) h.symm)
      rcases he0 with he0 | he0 <;> rcases he1 with he1 | he1
      · have h1 := congrArg Prod.snd he0
        have h2 := congrArg Prod.fst he1
        rw [hmid] at h1
        exact hne21 (h1.symm.trans h2)
      · have h1 := congrArg Prod.snd he0
        have h2 := congrArg Prod.fst he1
        rw [hmid] at h1
        exact hne23 (h1.symm.trans h2)
      · have h1 := congrArg Prod.snd he0
        have h2 := congrArg Prod.fst he1
        rw [hmid] at h1
        exact hne41 (h1.symm.trans h2)
      · have h1 := congrArg Prod.snd he0
        have h2 := congrArg Prod.fst he1
        rw [hmid] at h1
        exact hne43 (h1.symm.trans h2)
  · rintro ⟨T, hElim⟩
    rw [ceGame.eliminates_iff] at hElim
    have hnot1 := hElim σ₁ (Or.inl rfl)
    have hnot3 := hElim σ₃ (Or.inr rfl)
    rw [ceGame.mem_nashEq_iff] at hnot1 hnot3
    push Not at hnot1 hnot3
    obtain ⟨i1, d1, hp1⟩ := hnot1
    obtain ⟨i3, d3, hp3⟩ := hnot3
    have hi1 : i1 = 0 := Fin.eq_zero i1
    have hi3 : i3 = 0 := Fin.eq_zero i3
    subst hi1 hi3
    have hwin1 : (runOf ceGame.toArenaStructure σ₁).Satisfies (ceGame.goal 0) :=
      (ceGame_goal_iff _).mpr (Or.inl rfl)
    have hwin3 : (runOf ceGame.toArenaStructure σ₃).Satisfies (ceGame.goal 0) := by
      rw [ceProf_run_eq 1 0 1]
      exact (ceGame_goal_iff _).mpr (Or.inr rfl)
    rw [ceGame.pref_iff] at hp1 hp3
    have hlt_BA : DynamicTax.runCost ceGame.toConcurrentArena T 0
        (runOf ceGame.toArenaStructure σ₂) <
        DynamicTax.runCost ceGame.toConcurrentArena T 0
        (runOf ceGame.toArenaStructure σ₁) := by
      rcases hp1 with ⟨_, hnot⟩ | ⟨hiff, hlt⟩
      · exact absurd hwin1 hnot
      · have hdev_win := hiff.mpr hwin1
        rcases (ceGame_goal_iff _).mp hdev_win with heq | heq
        · rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
        · rwa [heq] at hlt
    have hlt_AB : DynamicTax.runCost ceGame.toConcurrentArena T 0
        (runOf ceGame.toArenaStructure σ₁) <
        DynamicTax.runCost ceGame.toConcurrentArena T 0
        (runOf ceGame.toArenaStructure σ₂) := by
      rcases hp3 with ⟨_, hnot⟩ | ⟨hiff, hlt⟩
      · exact absurd hwin3 hnot
      · have hdev_win := hiff.mpr hwin3
        rcases (ceGame_goal_iff _).mp hdev_win with heq | heq
        · rw [heq, ceProf_run_eq 1 0 1] at hlt; exact hlt
        · rw [heq, ceProf_run_eq 1 0 1] at hlt; exact absurd hlt (lt_irrefl _)
    exact lt_asymm hlt_BA hlt_AB

/-! ### Theorem 3: Characterization of A-Nash Implementation -/

/-- State update of the lasso-detector product machine tracking `σ_g` alongside taxation scheme
`T`. -/
private noncomputable def prodNext {Φ : Type*} {A : ArenaStructure Φ}
    (σg : StrategyProfile A) (T : DynamicTax A)
    (q : Option (∀ i : A.Agent, Fin ((σg i).stateCount + 1)) × Fin (T.stateCount + 1))
    (α : A.ActionProfile) :
    Option (∀ i : A.Agent, Fin ((σg i).stateCount + 1)) × Fin (T.stateCount + 1) :=
  let _ := Classical.decEq A.ActionProfile
  match q.1 with
  | some s =>
    if α = fun i => (σg i).act (s i) then
      (some (fun i => (σg i).next (s i) α), T.next q.2 α)
    else
      (none, T.next q.2 α)
  | none => (none, T.next q.2 α)

private noncomputable def prodState {Φ : Type*} {A : ArenaStructure Φ}
    (σg : StrategyProfile A) (T : DynamicTax A) (ρ : Run A) :
    ℕ → Option (∀ i : A.Agent, Fin ((σg i).stateCount + 1)) × Fin (T.stateCount + 1)
  | 0 => (some (fun i => (σg i).init), T.init)
  | v + 1 => prodNext σg T (prodState σg T ρ v) (ρ.actions v)

private theorem prodState_eq_rec {Φ : Type*} {A : ArenaStructure Φ}
    (σg : StrategyProfile A) (T : DynamicTax A) (ρ : Run A) (v : ℕ) :
    Nat.rec
      (motive := fun _ =>
        Option (∀ i : A.Agent, Fin ((σg i).stateCount + 1)) × Fin (T.stateCount + 1))
      (some (fun i => (σg i).init), T.init)
      (fun t q => prodNext σg T q (ρ.actions t)) v = prodState σg T ρ v := by
  induction v with
  | zero => rfl
  | succ v ih => exact congrArg (fun q => prodNext σg T q (ρ.actions v)) ih

private theorem prodState_snd {Φ : Type*} {A : ArenaStructure Φ}
    (σg : StrategyProfile A) (T : DynamicTax A) (ρ : Run A) (v : ℕ) :
    (prodState σg T ρ v).2 = T.runState ρ v := by
  induction v with
  | zero => rw [DynamicTax.runState_zero]; rfl
  | succ v ih =>
    rw [prodState, DynamicTax.runState_succ, ← ih]
    unfold prodNext
    cases (prodState σg T ρ v).1 with
    | none => rfl
    | some s => dsimp only; split_ifs <;> rfl

private theorem prodState_fst_match {Φ : Type*} {A : ArenaStructure Φ}
    (σg : StrategyProfile A) (T : DynamicTax A) (ρ : Run A) (v : ℕ)
    (hmatch : ∀ t < v, ρ.actions t = profileAction σg t) :
    (prodState σg T ρ v).1 = some (profileMachineState σg v) := by
  induction v with
  | zero =>
    unfold prodState
    dsimp only
    congr 1
    funext i
    exact (profileMachineState_zero σg i).symm
  | succ v ih =>
    have ih' := ih fun t ht => hmatch t (by omega)
    rw [prodState]
    unfold prodNext
    rw [ih']
    have hv : ρ.actions v = fun i => (σg i).act (profileMachineState σg v i) := by
      rw [hmatch v (Nat.lt_succ_self v)]
      funext i
      exact profileAction_apply σg v i
    dsimp only
    rw [ite_eq_left hv]
    dsimp only
    congr 1
    funext i
    rw [profileMachineState_succ, ← hmatch v (Nat.lt_succ_self v)]

private theorem prodState_fst_none_of_prev {Φ : Type*} {A : ArenaStructure Φ}
    (σg : StrategyProfile A) (T : DynamicTax A) (ρ : Run A) {t₀ : ℕ}
    (hnone : (prodState σg T ρ t₀).1 = none) :
    ∀ v ≥ t₀, (prodState σg T ρ v).1 = none := by
  intro v hv
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hv
  clear hv
  induction d with
  | zero => exact hnone
  | succ d ih =>
    rw [show t₀ + (d + 1) = (t₀ + d) + 1 by omega, prodState]
    unfold prodNext
    rw [ih]

/-- **Theorem 3 (`thm:a-nashcharacterisation`, `main.tex:492-504`)**: A dynamic taxation scheme
A-Nash implements `Υ` in `G` iff `Υ` is E-Nash implementable in `G` and the set `NE_{¬Υ}(𝒢⁰)` of
undesirable cost-free Nash equilibria is eliminable. -/
theorem ani_nonempty_iff {Φ : Type*} (G : ConcurrentGame Φ) (Υ : LTL Φ) :
    (G.ANI Υ).Nonempty ↔
      (G.ENI Υ).Nonempty ∧ G.Eliminable (G.NashEqCostFreeGoal (LTL.neg Υ)) := by
  constructor
  · rintro ⟨T, hT⟩
    rw [G.mem_ANI_iff] at hT
    obtain ⟨⟨σ₀, hσ₀⟩, hall⟩ := hT
    refine ⟨⟨T, (G.mem_ENI_iff Υ T).mpr ⟨σ₀, (G.mem_nashEqGoal_iff T Υ σ₀).mpr ⟨hσ₀, hall σ₀ hσ₀⟩⟩⟩,
      ⟨T, ?_⟩⟩
    rw [G.eliminates_iff]
    intro σ hbad hNE
    have hsat : (runOf G.toArenaStructure σ).Satisfies Υ := hall σ hNE
    have hneg : (runOf G.toArenaStructure σ).Satisfies (LTL.neg Υ) :=
      ((G.mem_nashEqCostFreeGoal_iff (LTL.neg Υ) σ).mp hbad).2
    rw [Run.satisfies_iff] at hsat
    rw [Run.satisfies_iff, LTL.sat_neg] at hneg
    exact hneg hsat
  · rintro ⟨hENI, ⟨T, hElim⟩⟩
    obtain ⟨σg, hσg⟩ := ((G.eni_nonempty_iff_costFree Υ).1).mp hENI
    obtain ⟨hσgNE, hσgΥ⟩ := (G.mem_nashEqCostFreeGoal_iff Υ σg).mp hσg
    rw [G.eliminates_iff] at hElim
    let ρg := runOf G.toArenaStructure σg
    classical
    let _ := G.fintypeAgent
    let Q := Option (∀ i : G.Agent, Fin ((σg i).stateCount + 1)) × Fin (T.stateCount + 1)
    let _ : Nonempty Q := ⟨(none, T.init)⟩
    let qInit : Q := (some (fun i => (σg i).init), T.init)
    let outFn : Q → StaticTax G.toArenaStructure := fun q s α i =>
      match q.1 with
      | some _ => 0
      | none => T.output q.2 s α i + (G.maxCost i + 1)
    let Tstar : DynamicTax G.toArenaStructure :=
      DynamicTax.ofFintype (Q := Q) (prodNext σg T) outFn qInit
    have hcost_good : ∀ i : G.Agent,
        DynamicTax.runCost G.toConcurrentArena Tstar i ρg ≤ (G.maxCost i : ℝ) := by
      intro i
      rw [DynamicTax.runCost_eq]
      refine (cesaroLiminf_bounds (m := 0) (M := (G.maxCost i : ℝ))
        (fun v => (DynamicTax.stepCost G.toConcurrentArena Tstar i ρg v).coe_nonneg) ?_).2
      intro v
      rw [DynamicTax.stepCost_eq_inducedTax, DynamicTax.ofFintype_inducedTax, prodState_eq_rec]
      have hfst := prodState_fst_match σg T ρg v (fun t _ => runOf_actions _ σg t)
      dsimp only [outFn]
      rw [hfst, add_zero]
      exact_mod_cast G.cost_le_maxCost (ρg.states v) (ρg.actions v) i
    have hcost_other : ∀ (ρ : Run G.toArenaStructure), ρ ≠ ρg → ∀ i : G.Agent,
        DynamicTax.runCost G.toConcurrentArena Tstar i ρ =
          DynamicTax.runCost G.toConcurrentArena T i ρ + ((G.maxCost i : ℝ) + 1) := by
      intro ρ hne i
      have hex : ∃ t : ℕ, ρ.actions t ≠ ρg.actions t := exists_action_ne_of_run_ne hne
      let t₀ := Nat.find hex
      have ht₀_ne : ρ.actions t₀ ≠ profileAction σg t₀ := by
        have hs : ρ.actions t₀ ≠ ρg.actions t₀ := Nat.find_spec hex
        rwa [runOf_actions] at hs
      have hbefore : ∀ t < t₀, ρ.actions t = profileAction σg t := by
        intro t ht
        have hnot := Nat.find_min hex ht
        push Not at hnot
        rwa [runOf_actions] at hnot
      have hnone_t1 : (prodState σg T ρ (t₀ + 1)).1 = none := by
        rw [prodState]
        unfold prodNext
        rw [prodState_fst_match σg T ρ t₀ hbefore]
        have hne' : ρ.actions t₀ ≠ fun j => (σg j).act (profileMachineState σg t₀ j) := by
          intro heq
          apply ht₀_ne
          rw [heq]
          funext j
          exact (profileAction_apply σg t₀ j).symm
        dsimp only
        rw [ite_eq_right hne']
      have hnone_ge : ∀ v ≥ t₀ + 1, (prodState σg T ρ v).1 = none :=
        prodState_fst_none_of_prev σg T ρ hnone_t1
      rw [DynamicTax.runCost_eq, DynamicTax.runCost_eq]
      let M : ℝ := max (DynamicTax.maxTaxedCost G.toConcurrentArena T i : ℝ)
        (DynamicTax.maxTaxedCost G.toConcurrentArena Tstar i : ℝ)
      refine cesaroLiminf_add_eventually_eq (M := M) (by positivity)
        (fun v => (DynamicTax.stepCost G.toConcurrentArena T i ρ v).coe_nonneg)
        (fun v =>
          (show (DynamicTax.stepCost G.toConcurrentArena T i ρ v : ℝ) ≤
              (DynamicTax.maxTaxedCost G.toConcurrentArena T i : ℝ) by
            exact_mod_cast DynamicTax.stepCost_le_maxTaxedCost
              G.toConcurrentArena T i ρ v).trans (le_max_left _ _))
        (fun v => (DynamicTax.stepCost G.toConcurrentArena Tstar i ρ v).coe_nonneg)
        (fun v =>
          (show (DynamicTax.stepCost G.toConcurrentArena Tstar i ρ v : ℝ) ≤
              (DynamicTax.maxTaxedCost G.toConcurrentArena Tstar i : ℝ) by
            exact_mod_cast DynamicTax.stepCost_le_maxTaxedCost
              G.toConcurrentArena Tstar i ρ v).trans (le_max_right _ _))
        (t₀ + 1) ?_
      intro v hv
      rw [DynamicTax.stepCost_eq_inducedTax, DynamicTax.stepCost_eq,
        DynamicTax.ofFintype_inducedTax, prodState_eq_rec]
      dsimp only [outFn]
      rw [hnone_ge v hv, prodState_snd σg T ρ v]
      push_cast
      ring
    refine ⟨Tstar, ?_⟩
    rw [G.mem_ANI_iff]
    constructor
    · refine ⟨σg, ?_⟩
      rw [G.mem_nashEq_iff]
      intro i σi' hpref
      let ρ' := runOf G.toArenaStructure (updateProfile σg i σi')
      by_cases heq : ρ' = ρg
      · change G.Pref Tstar i ρ' ρg at hpref
        rw [heq, G.pref_iff_utility_gt] at hpref
        exact lt_irrefl _ hpref
      · rw [G.pref_iff] at hpref
        rcases hpref with ⟨hdev, hnot⟩ | ⟨_, hlt⟩
        · exact hnot ((G.mem_nashEqCostFree_iff σg).mp hσgNE i σi' hdev)
        · have h1 := hcost_good i
          have h2 := hcost_other ρ' heq i
          have h3 := (DynamicTax.runCost_bounds G.toConcurrentArena T i ρ').1
          linarith
    · intro σ hσNE
      by_contra hnotΥ
      have hbad : σ ∈ G.NashEqCostFreeGoal (LTL.neg Υ) := by
        rw [G.mem_nashEqCostFreeGoal_iff]
        exact ⟨G.nashEq_subset_costFree Tstar hσNE, by
          rwa [Run.satisfies_iff, LTL.sat_neg, ← Run.satisfies_iff]⟩
      have hnotT := hElim σ hbad
      rw [G.mem_nashEq_iff] at hnotT
      push Not at hnotT
      obtain ⟨i, σi', hprefT⟩ := hnotT
      let ρ := runOf G.toArenaStructure σ
      let ρ' := runOf G.toArenaStructure (updateProfile σ i σi')
      have hρ_ne : ρ ≠ ρg := fun heq => hnotΥ (by
        change ρ.Satisfies Υ
        rw [heq]
        exact hσgΥ)
      have hprefStar : G.Pref Tstar i ρ' ρ := by
        rw [G.pref_iff] at hprefT ⊢
        rcases hprefT with ⟨hdev, hnot⟩ | ⟨hiff, hlt⟩
        · exact Or.inl ⟨hdev, hnot⟩
        · refine Or.inr ⟨hiff, ?_⟩
          rw [hcost_other ρ hρ_ne i]
          by_cases hρ'_eq : ρ' = ρg
          · rw [hρ'_eq]
            have h1 := hcost_good i
            have h2 := (DynamicTax.runCost_bounds G.toConcurrentArena T i ρ).1
            linarith
          · rw [hcost_other ρ' hρ'_eq i]
            linarith
      exact (G.mem_nashEq_iff Tstar σ).mp hσNE i σi' hprefStar

end

end Papers.arxiv_2307_05076
