module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.OmegaAcceptor
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Parity Games, 2-D Parity Games, and Parity Automata

Core mathematical definitions for the formalization of Keya Prakash, *"Checking History-Determinism
is NP-hard for Parity Automata"* (`arXiv:2310.13498`, Section 2 & Section 4.1).

## Main definitions

* `Papers.arxiv_2310_13498.SatisfiesParity`: the max-even parity acceptance condition on an
  infinite sequence of natural-number priorities.
* `Papers.arxiv_2310_13498.ParityGame`, `Papers.arxiv_2310_13498.TwoDimParityGame`:
  finite bipartite edge-priority parity games and 2-dimensional parity games, together with plays,
  strategies, positional strategies, winning predicates (`EveWins`, `AdamWins`), and good 2-D
  parity games (`TwoDimParityGame.IsGood`).
* `Papers.arxiv_2310_13498.ParityAutomaton`: nondeterministic parity automata with transition
  priorities, runs, ω-language (`language : Cslib.ωLanguage`), simulation games (`Simulates`),
  letter games / history-determinism (`IsHistoryDeterministic`), and `k`-token games
  (`EveWinsTokenGame`, `AdamWinsTokenGame`).
-/

public section

namespace Papers.arxiv_2310_13498

open Filter Cslib

/-! ### Parity conditions (§2.2) -/

/-- An infinite sequence of priorities `p : ℕ → ℕ` satisfies the max-even parity condition if there
is an even priority `m` occurring infinitely often such that eventually all priorities are `≤ m`. -/
@[expose] def SatisfiesParity (p : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, Even m ∧ (∃ᶠ k in atTop, p k = m) ∧ ∀ᶠ k in atTop, p k ≤ m

/-- Shifting a priority sequence preserves the parity condition. -/
theorem satisfiesParity_shift (p : ℕ → ℕ) (N : ℕ) :
    SatisfiesParity (fun n ↦ p (n + N)) ↔ SatisfiesParity p := by
  unfold SatisfiesParity
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  rw [frequently_atTop, frequently_atTop, eventually_atTop, eventually_atTop]
  constructor
  · rintro ⟨hfreq, K, hK⟩
    refine ⟨fun n ↦ ?_, K + N, fun b hb ↦ ?_⟩
    · obtain ⟨k, hk, hpm⟩ := hfreq n
      exact ⟨k + N, by omega, hpm⟩
    · have hsub := hK (b - N) (by omega)
      dsimp only at hsub
      rwa [Nat.sub_add_cancel (by omega)] at hsub
  · rintro ⟨hfreq, K, hK⟩
    refine ⟨fun n ↦ ?_, K, fun b hb ↦ hK (b + N) (by omega)⟩
    obtain ⟨k, hk, hpm⟩ := hfreq (n + N)
    refine ⟨k - N, by omega, ?_⟩
    dsimp only
    rwa [Nat.sub_add_cancel (by omega)]

/-- Two eventually equal priority sequences satisfy the parity condition together. -/
theorem satisfiesParity_of_eventually_eq {p q : ℕ → ℕ} (h : ∀ᶠ n in atTop, p n = q n) :
    SatisfiesParity p ↔ SatisfiesParity q := by
  rw [eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  rw [← satisfiesParity_shift p N, ← satisfiesParity_shift q N]
  have heq : (fun n ↦ p (n + N)) = fun n ↦ q (n + N) :=
    funext fun n ↦ hN (n + N) (by omega)
  rw [heq]

/-- For a bounded priority sequence, there exists a unique maximum priority occurring infinitely
often. -/
theorem exists_max_infOcc_of_bdd {p : ℕ → ℕ} {d : ℕ} (hbdd : ∀ n, p n ≤ d) :
    ∃ m : ℕ, (∃ᶠ k in atTop, p k = m) ∧ ∀ᶠ k in atTop, p k ≤ m := by
  classical
  let S : Finset ℕ := (Finset.range (d + 1)).filter fun m ↦ ∃ᶠ k in atTop, p k = m
  have hS_ne : S.Nonempty := by
    have hinf : ∃ᶠ k in atTop, p k ∈ (Finset.range (d + 1) : Set ℕ) :=
      Frequently.of_forall fun k ↦ by
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (hbdd k)
    have hfin : (Finset.range (d + 1) : Set ℕ).Finite := Finset.finite_toSet _
    obtain ⟨m, hm, hfreq⟩ := (hfin.frequently_exists (l := atTop) (p := fun m k ↦ p k = m)).mp
      (hinf.mono fun k hk ↦ ⟨p k, hk, rfl⟩)
    exact ⟨m, Finset.mem_filter.mpr ⟨by simpa using hm, hfreq⟩⟩
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hm_freq : ∃ᶠ k in atTop, p k = m := (Finset.mem_filter.mp hm_mem).2
  refine ⟨m, hm_freq, ?_⟩
  let above : Finset ℕ := (Finset.range (d + 1)).filter fun x ↦ m < x
  have h_all : ∀ x ∈ above, ∀ᶠ k in atTop, p k ≠ x := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [← not_frequently]
    intro hfreq
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx.1, hfreq⟩
    have hle : x ≤ m := Finset.le_max' S x hxS
    omega
  have hev : ∀ᶠ k in atTop, ∀ x ∈ above, p k ≠ x :=
    (Filter.eventually_all_finset above).mpr h_all
  refine hev.mono fun k hk ↦ ?_
  by_contra hgt
  have hmem : p k ∈ above := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd k)), by omega⟩
  exact hk (p k) hmem rfl

/-- The maximum infinitely-occurring priority is unique. -/
theorem eq_of_max_infOcc {p : ℕ → ℕ} {m₁ m₂ : ℕ}
    (h1f : ∃ᶠ k in atTop, p k = m₁) (h1b : ∀ᶠ k in atTop, p k ≤ m₁)
    (h2f : ∃ᶠ k in atTop, p k = m₂) (h2b : ∀ᶠ k in atTop, p k ≤ m₂) :
    m₁ = m₂ := by
  have h12 : m₁ ≤ m₂ := by
    obtain ⟨k, hkm, hle⟩ := (h1f.and_eventually h2b).exists
    omega
  have h21 : m₂ ≤ m₁ := by
    obtain ⟨k, hkm, hle⟩ := (h2f.and_eventually h1b).exists
    omega
  omega

/-- Dualisation of a bounded parity condition (§2.2): adding `1` to all priorities complements
acceptance. -/
theorem satisfiesParity_add_one_iff {p : ℕ → ℕ} {d : ℕ} (hbdd : ∀ n, p n ≤ d) :
    SatisfiesParity (fun n ↦ p n + 1) ↔ ¬ SatisfiesParity p := by
  obtain ⟨m, hmf, hmb⟩ := exists_max_infOcc_of_bdd hbdd
  have hm1f : ∃ᶠ k in atTop, p k + 1 = m + 1 := hmf.mono fun k hk ↦ by omega
  have hm1b : ∀ᶠ k in atTop, p k + 1 ≤ m + 1 := hmb.mono fun k hk ↦ by omega
  constructor
  · rintro ⟨m', hev', hf', hb'⟩ ⟨m'', hev'', hf'', hb''⟩
    have h1 : m' = m + 1 := eq_of_max_infOcc hf' hb' hm1f hm1b
    have h2 : m'' = m := eq_of_max_infOcc hf'' hb'' hmf hmb
    subst h1; subst h2
    exact (Nat.not_even_iff_odd.mpr hev''.add_one) hev'
  · intro hnot
    refine ⟨m + 1, ?_, hm1f, hm1b⟩
    have hodd : ¬ Even m := fun hev ↦ hnot ⟨m, hev, hmf, hmb⟩
    exact (Nat.not_even_iff_odd.mp hodd).add_one

/-- Bounded sequences with the same set of infinitely-occurring values agree on
`SatisfiesParity`. -/
theorem satisfiesParity_congr_infOcc {p q : ℕ → ℕ} {d : ℕ}
    (hp : ∀ n, p n ≤ d) (hq : ∀ n, q n ≤ d)
    (hinf : ∀ m, (∃ᶠ k in atTop, p k = m) ↔ (∃ᶠ k in atTop, q k = m)) :
    SatisfiesParity p ↔ SatisfiesParity q := by
  obtain ⟨mp, hmpf, hmpb⟩ := exists_max_infOcc_of_bdd hp
  obtain ⟨mq, hmqf, hmqb⟩ := exists_max_infOcc_of_bdd hq
  have hmp_le_mq : mp ≤ mq := by
    have hf : ∃ᶠ k in atTop, q k = mp := (hinf mp).mp hmpf
    obtain ⟨k, h1, h2⟩ := (hf.and_eventually hmqb).exists
    omega
  have hmq_le_mp : mq ≤ mp := by
    have hf : ∃ᶠ k in atTop, p k = mq := (hinf mq).mpr hmqf
    obtain ⟨k, h1, h2⟩ := (hf.and_eventually hmpb).exists
    omega
  have heq : mp = mq := by omega
  constructor
  · rintro ⟨m, hev, hmf, hmb⟩
    have hm : m = mp := eq_of_max_infOcc hmf hmb hmpf hmpb
    exact ⟨mq, heq ▸ hm ▸ hev, hmqf, hmqb⟩
  · rintro ⟨m, hev, hmf, hmb⟩
    have hm : m = mq := eq_of_max_infOcc hmf hmb hmqf hmqb
    exact ⟨mp, heq.symm ▸ hm ▸ hev, hmpf, hmpb⟩

/-- Padding a bounded priority sequence with a lower bound `c₀` (e.g. `0` or `1`) that is `≤` all
original values does not change parity acceptance. -/
theorem satisfiesParity_of_infOcc_pad {p q : ℕ → ℕ} {d c₀ : ℕ}
    (hp : ∀ n, p n ≤ d) (hq : ∀ n, q n ≤ d) (hc₀ : ∀ n, c₀ ≤ p n)
    (hinf_le : ∀ m, (∃ᶠ k in atTop, p k = m) → (∃ᶠ k in atTop, q k = m))
    (hinf_ge : ∀ m, (∃ᶠ k in atTop, q k = m) → (∃ᶠ k in atTop, p k = m) ∨ m = c₀) :
    SatisfiesParity q ↔ SatisfiesParity p := by
  obtain ⟨mp, hmpf, hmpb⟩ := exists_max_infOcc_of_bdd hp
  obtain ⟨mq, hmqf, hmqb⟩ := exists_max_infOcc_of_bdd hq
  have hc₀_le_mp : c₀ ≤ mp := by
    obtain ⟨k, hkm⟩ := hmpf.exists
    exact hkm ▸ hc₀ k
  have hmp_le_mq : mp ≤ mq := by
    obtain ⟨k, h1, h2⟩ := ((hinf_le mp hmpf).and_eventually hmqb).exists
    omega
  have hmq_le_mp : mq ≤ mp := by
    rcases hinf_ge mq hmqf with hpf | rfl
    · obtain ⟨k, h1, h2⟩ := (hpf.and_eventually hmpb).exists
      omega
    · exact hc₀_le_mp
  have heq : mp = mq := by omega
  constructor
  · rintro ⟨m, hev, hmf, hmb⟩
    have hm : m = mq := eq_of_max_infOcc hmf hmb hmqf hmqb
    exact ⟨mp, heq.symm ▸ hm ▸ hev, hmpf, hmpb⟩
  · rintro ⟨m, hev, hmf, hmb⟩
    have hm : m = mp := eq_of_max_infOcc hmf hmb hmpf hmpb
    exact ⟨mq, heq ▸ hm ▸ hev, hmqf, hmqb⟩

/-! ### Finite Bipartite Game Arenas, Parity Games, and 2-D Parity Games (§2.1, §2.3, §2.5) -/

/-- A directed edge in a parity game carrying a single priority. -/
@[ext]
structure ParityEdge where
  /-- Source vertex index. -/
  src : ℕ
  /-- Destination vertex index. -/
  dst : ℕ
  /-- Priority assigned to this edge. -/
  prio : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A directed edge in a 2-dimensional parity game carrying two priorities. -/
@[ext]
structure TwoDimEdge where
  /-- Source vertex index. -/
  src : ℕ
  /-- Destination vertex index. -/
  dst : ℕ
  /-- First priority function value `χ₁(e)`. -/
  prio1 : ℕ
  /-- Second priority function value `χ₂(e)`. -/
  prio2 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A finite bipartite edge-priority parity game (§2.1, §2.3).
Vertices are `0, ..., owner.length - 1`; `owner[v] = false` denotes an Adam vertex (`V_∀`) and
`owner[v] = true` denotes an Eve vertex (`V_∃`). -/
@[ext]
structure ParityGame where
  /-- Ownership vector (`false` = Adam, `true` = Eve); its length is the number of vertices. -/
  owner : List Bool
  /-- Initial vertex index (`v₀ ∈ V_∀`). -/
  init : ℕ
  /-- List of directed priority-labelled edges. -/
  edges : List ParityEdge
  /-- Upper bound `d` on edge priorities (priorities lie in `[0, d]`). -/
  maxPrio : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A finite bipartite 2-dimensional parity game (§2.5).
A play is winning for Eve iff satisfying the `prio1`-parity condition implies satisfying the
`prio2`-parity condition. -/
@[ext]
structure TwoDimParityGame where
  /-- Ownership vector (`false` = Adam, `true` = Eve); its length is the number of vertices. -/
  owner : List Bool
  /-- Initial vertex index (`v₀ ∈ V_∀`). -/
  init : ℕ
  /-- List of directed 2-D priority-labelled edges. -/
  edges : List TwoDimEdge
  /-- Upper bound `d₁` on `prio1`. -/
  maxPrio1 : ℕ
  /-- Upper bound `d₂` on `prio2`. -/
  maxPrio2 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Number of vertices of a parity game. -/
@[expose] def ParityGame.numVertices (G : ParityGame) : ℕ := G.owner.length

/-- `ParityGame.numVertices` equals the length of the ownership vector. -/
@[simp] theorem ParityGame.numVertices_eq (G : ParityGame) :
    G.numVertices = G.owner.length := rfl

/-- Number of vertices of a 2-D parity game. -/
@[expose] def TwoDimParityGame.numVertices (G : TwoDimParityGame) : ℕ := G.owner.length

/-- `TwoDimParityGame.numVertices` equals the length of the ownership vector. -/
@[simp] theorem TwoDimParityGame.numVertices_eq (G : TwoDimParityGame) :
    G.numVertices = G.owner.length := rfl

/-- Well-formedness of a finite bipartite parity game: valid Adam initial vertex, in-range
bipartite edges with priorities in `[0, maxPrio]`, and no dead-end vertices. -/
@[expose] def ParityGame.WellFormed (G : ParityGame) : Prop :=
  G.init < G.owner.length ∧
    G.owner.getD G.init true = false ∧
    (∀ e ∈ G.edges, e.src < G.owner.length ∧ e.dst < G.owner.length ∧
      G.owner.getD e.src false ≠ G.owner.getD e.dst false ∧ e.prio ≤ G.maxPrio) ∧
    ∀ v < G.owner.length, ∃ e ∈ G.edges, e.src = v

/-- Well-formedness of a finite bipartite 2-D parity game: valid Adam initial vertex, in-range
bipartite edges with priorities in `[0, maxPrio1]` and `[0, maxPrio2]`, and no dead ends. -/
@[expose] def TwoDimParityGame.WellFormed (G : TwoDimParityGame) : Prop :=
  G.init < G.owner.length ∧
    G.owner.getD G.init true = false ∧
    (∀ e ∈ G.edges, e.src < G.owner.length ∧ e.dst < G.owner.length ∧
      G.owner.getD e.src false ≠ G.owner.getD e.dst false ∧
      e.prio1 ≤ G.maxPrio1 ∧ e.prio2 ≤ G.maxPrio2) ∧
    ∀ v < G.owner.length, ∃ e ∈ G.edges, e.src = v

/-- Characterization of `TwoDimParityGame.WellFormed`. -/
theorem TwoDimParityGame.wellFormed_iff (G : TwoDimParityGame) :
    G.WellFormed ↔
      G.init < G.owner.length ∧
        G.owner.getD G.init true = false ∧
        (∀ e ∈ G.edges, e.src < G.owner.length ∧ e.dst < G.owner.length ∧
          G.owner.getD e.src false ≠ G.owner.getD e.dst false ∧
          e.prio1 ≤ G.maxPrio1 ∧ e.prio2 ≤ G.maxPrio2) ∧
        ∀ v < G.owner.length, ∃ e ∈ G.edges, e.src = v := Iff.rfl

/-- Decidable check for `ParityGame.WellFormed`. -/
@[expose] def ParityGame.isWellFormed (G : ParityGame) : Bool :=
  decide (G.init < G.owner.length) &&
    (G.owner.getD G.init true == false) &&
    G.edges.all (fun e ↦
      decide (e.src < G.owner.length) && decide (e.dst < G.owner.length) &&
        (G.owner.getD e.src false != G.owner.getD e.dst false) &&
        decide (e.prio ≤ G.maxPrio)) &&
    (List.range G.owner.length).all (fun v ↦ G.edges.any fun e ↦ e.src == v)

/-- Decidable check for `TwoDimParityGame.WellFormed`. -/
@[expose] def TwoDimParityGame.isWellFormed (G : TwoDimParityGame) : Bool :=
  decide (G.init < G.owner.length) &&
    (G.owner.getD G.init true == false) &&
    G.edges.all (fun e ↦
      decide (e.src < G.owner.length) && decide (e.dst < G.owner.length) &&
        (G.owner.getD e.src false != G.owner.getD e.dst false) &&
        decide (e.prio1 ≤ G.maxPrio1) && decide (e.prio2 ≤ G.maxPrio2)) &&
    (List.range G.owner.length).all (fun v ↦ G.edges.any fun e ↦ e.src == v)

/-- `ParityGame.isWellFormed` decides `ParityGame.WellFormed`. -/
theorem ParityGame.isWellFormed_eq_true_iff (G : ParityGame) :
    G.isWellFormed = true ↔ G.WellFormed := by
  simp only [isWellFormed, WellFormed, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, List.all_eq_true, List.any_eq_true, List.mem_range, and_assoc]

/-- `TwoDimParityGame.isWellFormed` decides `TwoDimParityGame.WellFormed`. -/
theorem TwoDimParityGame.isWellFormed_eq_true_iff (G : TwoDimParityGame) :
    G.isWellFormed = true ↔ G.WellFormed := by
  simp only [isWellFormed, WellFormed, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, List.all_eq_true, List.any_eq_true, List.mem_range, and_assoc]

/-! ### Plays and Strategies on Parity and 2-D Parity Games -/

/-- The current vertex after a finite sequence of edges in a parity game. -/
@[expose] def ParityGame.lastVertex (G : ParityGame) (h : List (Fin G.edges.length)) : ℕ :=
  match h.getLast? with
  | none => G.init
  | some i => (G.edges[i]).dst

/-- The empty history ends at `G.init`. -/
@[simp] theorem ParityGame.lastVertex_nil (G : ParityGame) : G.lastVertex [] = G.init := rfl

/-- A single-edge history ends at that edge's destination. -/
@[simp] theorem ParityGame.lastVertex_singleton (G : ParityGame) (e : Fin G.edges.length) :
    G.lastVertex [e] = (G.edges[e]).dst := rfl

/-- Appending an edge `e` sets `lastVertex` to `e`'s destination. -/
@[simp] theorem ParityGame.lastVertex_append_singleton (G : ParityGame)
    (h : List (Fin G.edges.length)) (e : Fin G.edges.length) :
    G.lastVertex (h ++ [e]) = (G.edges[e]).dst := by
  simp [lastVertex]

/-- When `h.getLast? = none`, `G.lastVertex h = G.init`. -/
theorem ParityGame.lastVertex_of_getLast?_eq_none {G : ParityGame}
    {h : List (Fin G.edges.length)} (hgl : h.getLast? = none) :
    G.lastVertex h = G.init := by
  simp [lastVertex, hgl]

/-- When `h.getLast? = some i`, `G.lastVertex h = (G.edges[i]).dst`. -/
theorem ParityGame.lastVertex_of_getLast?_eq_some {G : ParityGame}
    {h : List (Fin G.edges.length)} {i : Fin G.edges.length} (hgl : h.getLast? = some i) :
    G.lastVertex h = (G.edges[i]).dst := by
  simp [lastVertex, hgl]

/-- On a nonempty history `h`, `G.lastVertex h` is the destination of `h.getLast`. -/
theorem ParityGame.lastVertex_eq_getLast {G : ParityGame}
    {h : List (Fin G.edges.length)} (hne : h ≠ []) :
    G.lastVertex h = (G.edges[h.getLast hne]).dst := by
  simp [lastVertex, List.getLast?_eq_some_getLast hne]

/-- A finite sequence of edges `h` is a valid history in `G` starting at `G.init`. -/
@[expose] def ParityGame.IsHistory (G : ParityGame) (h : List (Fin G.edges.length)) : Prop :=
  ∀ k (hk : k < h.length),
    (G.edges[h[k]]).src =
      match k with
      | 0 => G.init
      | j + 1 => (G.edges[h[j]]).dst

/-- An infinite sequence of edge indices `ρ` is a valid play in `G` starting at `G.init`. -/
@[expose] def ParityGame.IsPlay (G : ParityGame) (ρ : ℕ → Fin G.edges.length) : Prop :=
  (G.edges[ρ 0]).src = G.init ∧ ∀ n, (G.edges[ρ (n + 1)]).src = (G.edges[ρ n]).dst

/-- A play `ρ` in `G` is winning for Eve if its priority sequence satisfies the parity condition. -/
@[expose] def ParityGame.EveWinsPlay (G : ParityGame) (ρ : ℕ → Fin G.edges.length) : Prop :=
  SatisfiesParity fun n ↦ (G.edges[ρ n]).prio

/-- Characterization of `ParityGame.EveWinsPlay`. -/
theorem ParityGame.eveWinsPlay_iff (G : ParityGame) (ρ : ℕ → Fin G.edges.length) :
    G.EveWinsPlay ρ ↔ SatisfiesParity fun n ↦ (G.edges[ρ n]).prio := Iff.rfl

/-- A strategy for Eve in `G` maps each finite history to a chosen edge index. -/
abbrev ParityGame.Strategy (G : ParityGame) : Type :=
  List (Fin G.edges.length) → Fin G.edges.length

/-- A strategy `σ` for Eve is valid if at every valid history ending at an Eve vertex, `σ` picks
an outgoing edge from that vertex. -/
@[expose] def ParityGame.IsValidEveStrategy (G : ParityGame) (σ : G.Strategy) : Prop :=
  ∀ h, G.IsHistory h → G.owner.getD (G.lastVertex h) false = true →
    (G.edges[σ h]).src = G.lastVertex h

/-- A play `ρ` is consistent with Eve's strategy `σ`. -/
@[expose] def ParityGame.FollowsEveStrategy (G : ParityGame) (σ : G.Strategy)
    (ρ : ℕ → Fin G.edges.length) : Prop :=
  ∀ n, G.owner.getD (G.edges[ρ n]).src false = true → ρ n = σ (List.ofFn fun i : Fin n ↦ ρ i.1)

/-- Eve wins the parity game `G` if she has a valid strategy winning every consistent play. -/
@[expose] def ParityGame.EveWins (G : ParityGame) : Prop :=
  ∃ σ : G.Strategy, G.IsValidEveStrategy σ ∧
    ∀ ρ, G.IsPlay ρ → G.FollowsEveStrategy σ ρ → G.EveWinsPlay ρ

/-- A strategy `τ` for Adam is valid if at every valid history ending at an Adam vertex, `τ` picks
an outgoing edge from that vertex. -/
@[expose] def ParityGame.IsValidAdamStrategy (G : ParityGame) (τ : G.Strategy) : Prop :=
  ∀ h, G.IsHistory h → G.owner.getD (G.lastVertex h) true = false →
    (G.edges[τ h]).src = G.lastVertex h

/-- A play `ρ` is consistent with Adam's strategy `τ`. -/
@[expose] def ParityGame.FollowsAdamStrategy (G : ParityGame) (τ : G.Strategy)
    (ρ : ℕ → Fin G.edges.length) : Prop :=
  ∀ n, G.owner.getD (G.edges[ρ n]).src true = false → ρ n = τ (List.ofFn fun i : Fin n ↦ ρ i.1)

/-- Adam wins the parity game `G` if he has a valid strategy making every consistent play losing
for Eve. -/
@[expose] def ParityGame.AdamWins (G : ParityGame) : Prop :=
  ∃ τ : G.Strategy, G.IsValidAdamStrategy τ ∧
    ∀ ρ, G.IsPlay ρ → G.FollowsAdamStrategy τ ρ → ¬ G.EveWinsPlay ρ

/-- Current vertex after a finite history in a 2-D parity game. -/
@[expose] def TwoDimParityGame.lastVertex (G : TwoDimParityGame)
    (h : List (Fin G.edges.length)) : ℕ :=
  match h.getLast? with
  | none => G.init
  | some i => (G.edges[i]).dst

/-- The empty history in a 2-D parity game ends at `G.init`. -/
@[simp] theorem TwoDimParityGame.lastVertex_nil (G : TwoDimParityGame) :
    G.lastVertex [] = G.init := rfl

/-- A single-edge history in a 2-D parity game ends at that edge's destination. -/
@[simp] theorem TwoDimParityGame.lastVertex_singleton (G : TwoDimParityGame)
    (e : Fin G.edges.length) :
    G.lastVertex [e] = (G.edges[e]).dst := rfl

/-- Appending an edge `e` sets `TwoDimParityGame.lastVertex` to `e`'s destination. -/
@[simp] theorem TwoDimParityGame.lastVertex_append_singleton (G : TwoDimParityGame)
    (h : List (Fin G.edges.length)) (e : Fin G.edges.length) :
    G.lastVertex (h ++ [e]) = (G.edges[e]).dst := by
  simp [lastVertex]

/-- When `h.getLast? = none`, `G.lastVertex h = G.init`. -/
theorem TwoDimParityGame.lastVertex_of_getLast?_eq_none {G : TwoDimParityGame}
    {h : List (Fin G.edges.length)} (hgl : h.getLast? = none) :
    G.lastVertex h = G.init := by
  simp [lastVertex, hgl]

/-- When `h.getLast? = some i`, `G.lastVertex h = (G.edges[i]).dst`. -/
theorem TwoDimParityGame.lastVertex_of_getLast?_eq_some {G : TwoDimParityGame}
    {h : List (Fin G.edges.length)} {i : Fin G.edges.length} (hgl : h.getLast? = some i) :
    G.lastVertex h = (G.edges[i]).dst := by
  simp [lastVertex, hgl]

/-- On a nonempty history `h`, `G.lastVertex h` is the destination of `h.getLast`. -/
theorem TwoDimParityGame.lastVertex_eq_getLast {G : TwoDimParityGame}
    {h : List (Fin G.edges.length)} (hne : h ≠ []) :
    G.lastVertex h = (G.edges[h.getLast hne]).dst := by
  simp [lastVertex, List.getLast?_eq_some_getLast hne]

/-- A finite history of edges in a 2-D parity game starting at `G.init`. -/
@[expose] def TwoDimParityGame.IsHistory (G : TwoDimParityGame)
    (h : List (Fin G.edges.length)) : Prop :=
  ∀ k (hk : k < h.length),
    (G.edges[h[k]]).src =
      match k with
      | 0 => G.init
      | j + 1 => (G.edges[h[j]]).dst

/-- Characterization of `TwoDimParityGame.IsHistory`. -/
theorem TwoDimParityGame.isHistory_iff (G : TwoDimParityGame)
    (h : List (Fin G.edges.length)) :
    G.IsHistory h ↔
      ∀ k (hk : k < h.length),
        (G.edges[h[k]]).src =
          match k with
          | 0 => G.init
          | j + 1 => (G.edges[h[j]]).dst := Iff.rfl

/-- An infinite play in a 2-D parity game starting at `G.init`. -/
@[expose] def TwoDimParityGame.IsPlay (G : TwoDimParityGame)
    (ρ : ℕ → Fin G.edges.length) : Prop :=
  (G.edges[ρ 0]).src = G.init ∧ ∀ n, (G.edges[ρ (n + 1)]).src = (G.edges[ρ n]).dst

/-- Characterization of `TwoDimParityGame.IsPlay`. -/
theorem TwoDimParityGame.isPlay_iff (G : TwoDimParityGame) (ρ : ℕ → Fin G.edges.length) :
    G.IsPlay ρ ↔
      (G.edges[ρ 0]).src = G.init ∧ ∀ n, (G.edges[ρ (n + 1)]).src = (G.edges[ρ n]).dst := Iff.rfl

/-- Eve wins a play `ρ` in a 2-D parity game iff `χ₁`-parity implies `χ₂`-parity (§2.5). -/
@[expose] def TwoDimParityGame.EveWinsPlay (G : TwoDimParityGame)
    (ρ : ℕ → Fin G.edges.length) : Prop :=
  SatisfiesParity (fun n ↦ (G.edges[ρ n]).prio1) →
    SatisfiesParity (fun n ↦ (G.edges[ρ n]).prio2)

/-- Characterization of `TwoDimParityGame.EveWinsPlay`. -/
theorem TwoDimParityGame.eveWinsPlay_iff (G : TwoDimParityGame) (ρ : ℕ → Fin G.edges.length) :
    G.EveWinsPlay ρ ↔
      (SatisfiesParity (fun n ↦ (G.edges[ρ n]).prio1) →
        SatisfiesParity (fun n ↦ (G.edges[ρ n]).prio2)) := Iff.rfl

/-- Disjunctive 2-D parity winning condition of Chatterjee–Henzinger–Piterman (Remark, §2.5):
a play satisfies either `χ₁` or `χ₂`. -/
@[expose] def TwoDimParityGame.EveWinsPlayDisj (G : TwoDimParityGame)
    (ρ : ℕ → Fin G.edges.length) : Prop :=
  SatisfiesParity (fun n ↦ (G.edges[ρ n]).prio1) ∨
    SatisfiesParity (fun n ↦ (G.edges[ρ n]).prio2)

/-- Characterization of `TwoDimParityGame.EveWinsPlayDisj`. -/
theorem TwoDimParityGame.eveWinsPlayDisj_iff (G : TwoDimParityGame)
    (ρ : ℕ → Fin G.edges.length) :
    G.EveWinsPlayDisj ρ ↔
      SatisfiesParity (fun n ↦ (G.edges[ρ n]).prio1) ∨
        SatisfiesParity (fun n ↦ (G.edges[ρ n]).prio2) := Iff.rfl

/-- A strategy in a 2-D parity game. -/
abbrev TwoDimParityGame.Strategy (G : TwoDimParityGame) : Type :=
  List (Fin G.edges.length) → Fin G.edges.length

/-- Validity of an Eve strategy in a 2-D parity game. -/
@[expose] def TwoDimParityGame.IsValidEveStrategy (G : TwoDimParityGame) (σ : G.Strategy) : Prop :=
  ∀ h, G.IsHistory h → G.owner.getD (G.lastVertex h) false = true →
    (G.edges[σ h]).src = G.lastVertex h

/-- Play consistency with an Eve strategy in a 2-D parity game. -/
@[expose] def TwoDimParityGame.FollowsEveStrategy (G : TwoDimParityGame) (σ : G.Strategy)
    (ρ : ℕ → Fin G.edges.length) : Prop :=
  ∀ n, G.owner.getD (G.edges[ρ n]).src false = true → ρ n = σ (List.ofFn fun i : Fin n ↦ ρ i.1)

/-- Eve wins the 2-D parity game `G`. -/
@[expose] def TwoDimParityGame.EveWins (G : TwoDimParityGame) : Prop :=
  ∃ σ : G.Strategy, G.IsValidEveStrategy σ ∧
    ∀ ρ, G.IsPlay ρ → G.FollowsEveStrategy σ ρ → G.EveWinsPlay ρ

/-- Eve wins the disjunctive 2-D parity game `G` (Remark, §2.5). -/
@[expose] def TwoDimParityGame.EveWinsDisj (G : TwoDimParityGame) : Prop :=
  ∃ σ : G.Strategy, G.IsValidEveStrategy σ ∧
    ∀ ρ, G.IsPlay ρ → G.FollowsEveStrategy σ ρ → G.EveWinsPlayDisj ρ

/-- Validity of an Adam strategy in a 2-D parity game. -/
@[expose] def TwoDimParityGame.IsValidAdamStrategy (G : TwoDimParityGame) (τ : G.Strategy) : Prop :=
  ∀ h, G.IsHistory h → G.owner.getD (G.lastVertex h) true = false →
    (G.edges[τ h]).src = G.lastVertex h

/-- Play consistency with an Adam strategy in a 2-D parity game. -/
@[expose] def TwoDimParityGame.FollowsAdamStrategy (G : TwoDimParityGame) (τ : G.Strategy)
    (ρ : ℕ → Fin G.edges.length) : Prop :=
  ∀ n, G.owner.getD (G.edges[ρ n]).src true = false → ρ n = τ (List.ofFn fun i : Fin n ↦ ρ i.1)

/-- Adam wins the 2-D parity game `G`. -/
@[expose] def TwoDimParityGame.AdamWins (G : TwoDimParityGame) : Prop :=
  ∃ τ : G.Strategy, G.IsValidAdamStrategy τ ∧
    ∀ ρ, G.IsPlay ρ → G.FollowsAdamStrategy τ ρ → ¬ G.EveWinsPlay ρ

/-- A positional strategy for Eve in a 2-D parity game chooses an outgoing edge depending only
on the current vertex. -/
@[expose] def TwoDimParityGame.IsPositionalWinningEveStrategy (G : TwoDimParityGame)
    (σ : ℕ → Fin G.edges.length) : Prop :=
  (∀ v < G.owner.length, G.owner.getD v false = true → (G.edges[σ v]).src = v) ∧
    ∀ ρ, G.IsPlay ρ →
      (∀ n, G.owner.getD (G.edges[ρ n]).src false = true → ρ n = σ (G.edges[ρ n]).src) →
      G.EveWinsPlay ρ

/-- A 2-D parity game is *good* (§4.1, Definition) if every play satisfying `χ₂` also satisfies
`χ₁`. -/
@[expose] def TwoDimParityGame.IsGood (G : TwoDimParityGame) : Prop :=
  ∀ ρ, G.IsPlay ρ →
    SatisfiesParity (fun n ↦ (G.edges[ρ n]).prio2) →
    SatisfiesParity (fun n ↦ (G.edges[ρ n]).prio1)

/-- The subtype of well-formed good 2-D parity games (§4.1). -/
abbrev GoodTwoDimParityGame : Type :=
  { G : TwoDimParityGame // G.WellFormed ∧ G.IsGood }

/-! ### Nondeterministic Parity Automata (§2.6) -/

/-- A priority-labelled transition `src —(sym : prio)→ dst` of a parity automaton. -/
@[ext]
structure Transition where
  /-- Source state index. -/
  src : ℕ
  /-- Input letter index. -/
  sym : ℕ
  /-- Destination state index. -/
  dst : ℕ
  /-- Transition priority. -/
  prio : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A finite nondeterministic transition-based parity automaton `A = (Q, Σ, q₀, Δ, Ω)` (§2.6).
States are `0, ..., numStates - 1` and letters are `0, ..., alphabetSize - 1`. -/
@[ext]
structure ParityAutomaton where
  /-- Number of states `|Q|`. -/
  numStates : ℕ
  /-- Alphabet size `|Σ|`. -/
  alphabetSize : ℕ
  /-- Initial state `q₀ < numStates`. -/
  init : ℕ
  /-- Transition list `Δ ⊆ Q × Σ × Q` with priorities `Ω : Δ → [minPrio, maxPrio]`. -/
  trans : List Transition
  /-- Lower bound `i` on priorities. -/
  minPrio : ℕ
  /-- Upper bound `j` on priorities. -/
  maxPrio : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Number of priorities (parity index) `j - i + 1` of a parity automaton (§2.6). -/
@[expose] def ParityAutomaton.parityIndex (A : ParityAutomaton) : ℕ :=
  A.maxPrio - A.minPrio + 1

/-- Well-formedness of a parity automaton: nonempty state set and alphabet, valid initial state,
`minPrio ≤ maxPrio`, in-range transitions with distinct `(src, sym, dst)` triples (`Δ ⊆ Q × Σ × Q`)
and priorities in `[minPrio, maxPrio]`. -/
@[expose] def ParityAutomaton.WellFormed (A : ParityAutomaton) : Prop :=
  0 < A.numStates ∧ 0 < A.alphabetSize ∧ A.init < A.numStates ∧ A.minPrio ≤ A.maxPrio ∧
    (∀ t ∈ A.trans, t.src < A.numStates ∧ t.sym < A.alphabetSize ∧ t.dst < A.numStates ∧
      A.minPrio ≤ t.prio ∧ t.prio ≤ A.maxPrio) ∧
    (A.trans.map fun t ↦ (t.src, t.sym, t.dst)).Nodup

/-- Decidable check for `ParityAutomaton.WellFormed`. -/
@[expose] def ParityAutomaton.isWellFormed (A : ParityAutomaton) : Bool :=
  decide (0 < A.numStates) && decide (0 < A.alphabetSize) &&
    decide (A.init < A.numStates) && decide (A.minPrio ≤ A.maxPrio) &&
    A.trans.all (fun t ↦
      decide (t.src < A.numStates) && decide (t.sym < A.alphabetSize) &&
        decide (t.dst < A.numStates) &&
        decide (A.minPrio ≤ t.prio) && decide (t.prio ≤ A.maxPrio)) &&
    decide (A.trans.map fun t ↦ (t.src, t.sym, t.dst)).Nodup

/-- `ParityAutomaton.isWellFormed` decides `ParityAutomaton.WellFormed`. -/
theorem ParityAutomaton.isWellFormed_eq_true_iff (A : ParityAutomaton) :
    A.isWellFormed = true ↔ A.WellFormed := by
  simp only [isWellFormed, WellFormed, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

/-- Characterization of `ParityAutomaton.WellFormed`. -/
theorem ParityAutomaton.wellFormed_iff (A : ParityAutomaton) :
    A.WellFormed ↔
      0 < A.numStates ∧ 0 < A.alphabetSize ∧ A.init < A.numStates ∧ A.minPrio ≤ A.maxPrio ∧
        (∀ t ∈ A.trans, t.src < A.numStates ∧ t.sym < A.alphabetSize ∧ t.dst < A.numStates ∧
          A.minPrio ≤ t.prio ∧ t.prio ≤ A.maxPrio) ∧
        (A.trans.map fun t ↦ (t.src, t.sym, t.dst)).Nodup := Iff.rfl

/-- A parity automaton is deterministic if from every state on every letter there is at most one
outgoing transition (§2.6). -/
@[expose] def ParityAutomaton.IsDeterministic (A : ParityAutomaton) : Prop :=
  ∀ t₁ ∈ A.trans, ∀ t₂ ∈ A.trans, t₁.src = t₂.src → t₁.sym = t₂.sym → t₁ = t₂

/-- A parity automaton is a Büchi automaton if all transition priorities lie in `[1, 2]` (§2.6). -/
@[expose] def ParityAutomaton.IsBuchi (A : ParityAutomaton) : Prop :=
  ∀ t ∈ A.trans, t.prio = 1 ∨ t.prio = 2

/-- A parity automaton is a co-Büchi automaton if all transition priorities lie in `[0, 1]`
(§2.6). -/
@[expose] def ParityAutomaton.IsCoBuchi (A : ParityAutomaton) : Prop :=
  ∀ t ∈ A.trans, t.prio = 0 ∨ t.prio = 1

/-- An infinite sequence of transition indices `r` is a run of `A` on the ω-word `w`. -/
@[expose] def ParityAutomaton.IsRun (A : ParityAutomaton) (w : ωSequence (Fin A.alphabetSize))
    (r : ℕ → Fin A.trans.length) : Prop :=
  (A.trans[r 0]).src = A.init ∧
    (∀ n, (A.trans[r n]).sym = (w n).1) ∧
    ∀ n, (A.trans[r (n + 1)]).src = (A.trans[r n]).dst

/-- An infinite run `r` of `A` on `w` is accepting if it is a valid run satisfying the parity
condition. -/
@[expose] def ParityAutomaton.IsAcceptingRun (A : ParityAutomaton)
    (w : ωSequence (Fin A.alphabetSize)) (r : ℕ → Fin A.trans.length) : Prop :=
  A.IsRun w r ∧ SatisfiesParity fun n ↦ (A.trans[r n]).prio

/-- The ω-language `L(A) ⊆ Σ^ω` recognised by `A`, reusing `Cslib.ωLanguage`. -/
@[expose] def ParityAutomaton.language (A : ParityAutomaton) : ωLanguage (Fin A.alphabetSize) :=
  { w | ∃ r, A.IsAcceptingRun w r }

/-- Canonical `Cslib.Automata.ωAcceptor` instance for a parity automaton over a fixed alphabet
size `α`. -/
@[ext]
structure ParityAutomatonOver (α : ℕ) where
  /-- The underlying parity automaton. -/
  autom : ParityAutomaton
  /-- Proof that the automaton has alphabet size `α`. -/
  alphabetSize_eq : autom.alphabetSize = α

instance (α : ℕ) : Cslib.Automata.ωAcceptor (ParityAutomatonOver α) (Fin α) where
  Accepts A w := ∃ r, A.autom.IsAcceptingRun ⟨fun n ↦ (w n).cast A.alphabetSize_eq.symm⟩ r

/-! ### Sink-Completed Steps for Simulation, Letter, and Token Games (§2.7–§2.9) -/

/-- A step in the rejecting-sink completion of `A`: either an actual transition of `A` or a
rejecting-sink step (priority `1`, target `none`) taken when no transition is available. -/
inductive ParityAutomaton.Step (A : ParityAutomaton) where
  /-- An actual transition from `A.trans`. -/
  | trans (i : Fin A.trans.length)
  /-- Transition into/within the rejecting sink state `none` (priority `1`). -/
  | sink
  deriving DecidableEq

/-- Destination state (in `Option ℕ`, where `none` is the rejecting sink) of a step. -/
@[expose] def ParityAutomaton.Step.dst {A : ParityAutomaton} : A.Step → Option ℕ
  | .trans i => some (A.trans[i]).dst
  | .sink => none

/-- Destination of a genuine transition step. -/
@[simp] theorem ParityAutomaton.Step.dst_trans {A : ParityAutomaton} (i : Fin A.trans.length) :
    (Step.trans i).dst = some (A.trans[i]).dst := rfl

/-- Destination of a rejecting sink step is `none`. -/
@[simp] theorem ParityAutomaton.Step.dst_sink {A : ParityAutomaton} :
    (Step.sink : A.Step).dst = none := rfl

/-- Priority of a step (`1` for rejecting sink steps). -/
@[expose] def ParityAutomaton.Step.prio {A : ParityAutomaton} : A.Step → ℕ
  | .trans i => (A.trans[i]).prio
  | .sink => 1

/-- Priority of a genuine transition step. -/
@[simp] theorem ParityAutomaton.Step.prio_trans {A : ParityAutomaton} (i : Fin A.trans.length) :
    (Step.trans i).prio = (A.trans[i]).prio := rfl

/-- Priority of a rejecting sink step is `1`. -/
@[simp] theorem ParityAutomaton.Step.prio_sink {A : ParityAutomaton} :
    (Step.sink : A.Step).prio = 1 := rfl

/-- Whether step `s` is legal from state `q : Option ℕ` on letter `a : ℕ`:
at `some q`, a genuine transition is required whenever one exists, and `sink` is taken iff no
transition from `q` on `a` exists; at `none`, only `sink` is legal. -/
@[expose] def ParityAutomaton.Step.ValidFrom {A : ParityAutomaton} (q : Option ℕ) (a : ℕ) :
    A.Step → Prop
  | .trans i => q = some (A.trans[i]).src ∧ (A.trans[i]).sym = a
  | .sink => match q with
    | none => True
    | some q₀ => ∀ t ∈ A.trans, ¬ (t.src = q₀ ∧ t.sym = a)

/-- From the rejecting sink `none`, the only legal step is `Step.sink`. -/
@[simp] theorem ParityAutomaton.Step.validFrom_none_iff {A : ParityAutomaton}
    (a : ℕ) (s : A.Step) :
    s.ValidFrom none a ↔ s = .sink := by
  cases s with
  | sink => simp [ValidFrom]
  | trans i => simp [ValidFrom]

/-- Legality characterization of a genuine transition step `Step.trans i`. -/
theorem ParityAutomaton.Step.validFrom_trans_iff {A : ParityAutomaton}
    (q : Option ℕ) (a : ℕ) (i : Fin A.trans.length) :
    (Step.trans i).ValidFrom q a ↔ q = some (A.trans[i]).src ∧ (A.trans[i]).sym = a := Iff.rfl

/-- Legality characterization of `Step.sink` from a non-sink state `some q₀`. -/
theorem ParityAutomaton.Step.validFrom_some_sink_iff {A : ParityAutomaton} (q₀ a : ℕ) :
    (Step.sink : A.Step).ValidFrom (some q₀) a ↔
      ∀ t ∈ A.trans, ¬ (t.src = q₀ ∧ t.sym = a) := Iff.rfl

/-- Every state `q : Option ℕ` and letter `a` admits at least one legal step. -/
theorem ParityAutomaton.Step.exists_validFrom (A : ParityAutomaton) (q : Option ℕ) (a : ℕ) :
    ∃ s : A.Step, s.ValidFrom q a := by
  classical
  cases q with
  | none => exact ⟨.sink, trivial⟩
  | some q₀ =>
    by_cases h : ∃ i : Fin A.trans.length, (A.trans[i]).src = q₀ ∧ (A.trans[i]).sym = a
    · obtain ⟨i, hsrc, hsym⟩ := h
      exact ⟨.trans i, congrArg some hsrc.symm, hsym⟩
    · refine ⟨.sink, fun t ht hpair ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
      exact h ⟨⟨i, hi⟩, hpair⟩

/-- An infinite sequence of steps `ρ` is a valid sink-completed run of `A` on `w`. -/
@[expose] def ParityAutomaton.IsStepRun (A : ParityAutomaton) (w : ωSequence (Fin A.alphabetSize))
    (ρ : ℕ → A.Step) : Prop :=
  (ρ 0).ValidFrom (some A.init) (w 0).1 ∧
    ∀ n, (ρ (n + 1)).ValidFrom (ρ n).dst (w (n + 1)).1

/-- Once a sink-completed run takes a `sink` step, all subsequent steps are `sink`. -/
theorem ParityAutomaton.IsStepRun.sink_forever {A : ParityAutomaton}
    {w : ωSequence (Fin A.alphabetSize)} {ρ : ℕ → A.Step} (hρ : A.IsStepRun w ρ)
    {k : ℕ} (hk : ρ k = .sink) : ∀ m, ρ (k + m) = .sink := by
  intro m
  induction m with
  | zero => simpa using hk
  | succ m ih =>
    have hv := hρ.2 (k + m)
    rw [ih] at hv
    cases hnext : ρ (k + m + 1) with
    | sink => rfl
    | trans i =>
      rw [hnext] at hv
      simp [Step.ValidFrom, Step.dst] at hv

/-- A sink-completed run is accepting iff it never enters the sink and is a genuine accepting run
of `A`. -/
theorem ParityAutomaton.exists_acceptingStepRun_iff (A : ParityAutomaton)
    (w : ωSequence (Fin A.alphabetSize)) :
    (∃ ρ : ℕ → A.Step, A.IsStepRun w ρ ∧ SatisfiesParity fun n ↦ (ρ n).prio) ↔
      w ∈ A.language := by
  constructor
  · rintro ⟨ρ, hρ, hpar⟩
    have hno_sink : ∀ n, ρ n ≠ .sink := by
      intro n hsink
      have hfor : ∀ m, (ρ (n + m)).prio = 1 := fun m ↦ by
        rw [hρ.sink_forever hsink m]; rfl
      have hev : ∀ᶠ k in atTop, (ρ k).prio = 1 :=
        eventually_atTop.mpr ⟨n, fun k hk ↦ by
          have := hfor (k - n)
          rwa [Nat.add_sub_of_le hk] at this⟩
      obtain ⟨m, hm_ev, hmf, _⟩ := hpar
      obtain ⟨k, hkm, hk1⟩ := (hmf.and_eventually hev).exists
      have hm1 : m = 1 := hkm.symm.trans hk1
      subst hm1
      exact Nat.not_even_one hm_ev
    choose r hr using fun n ↦ show ∃ i : Fin A.trans.length, ρ n = .trans i by
      cases h : ρ n with
      | trans i => exact ⟨i, rfl⟩
      | sink => exact absurd h (hno_sink n)
    refine ⟨r, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h0 := hρ.1
      rw [hr 0] at h0
      exact (Option.some.inj h0.1).symm
    · intro n
      cases n with
      | zero =>
        have h0 := hρ.1; rw [hr 0] at h0; exact h0.2
      | succ n =>
        have hn := hρ.2 n; rw [hr (n + 1)] at hn; exact hn.2
    · intro n
      have hn := hρ.2 n
      rw [hr (n + 1), hr n] at hn
      exact (Option.some.inj hn.1).symm
    · convert hpar using 1
      ext n
      rw [hr n]; rfl
  · rintro ⟨r, hr, hpar⟩
    refine ⟨fun n ↦ .trans (r n), ⟨?_, ?_⟩, hpar⟩
    · exact ⟨congrArg some hr.1.symm, hr.2.1 0⟩
    · intro n
      exact ⟨congrArg some (hr.2.2 n).symm, hr.2.1 (n + 1)⟩

/-! ### Simulation Game (§2.7) -/

/-- State reached by a finite list of steps starting from `some q₀`. -/
@[expose] def ParityAutomaton.stepsState (A : ParityAutomaton) (l : List A.Step) : Option ℕ :=
  match l.getLast? with
  | none => some A.init
  | some s => s.dst

/-- The empty step list stays at `some A.init`. -/
@[simp] theorem ParityAutomaton.stepsState_nil (A : ParityAutomaton) :
    A.stepsState [] = some A.init := rfl

/-- A singleton step list reaches that step's destination. -/
@[simp] theorem ParityAutomaton.stepsState_singleton (A : ParityAutomaton) (s : A.Step) :
    A.stepsState [s] = s.dst := rfl

/-- Appending a step `s` updates `stepsState` to `s.dst`. -/
@[simp] theorem ParityAutomaton.stepsState_append_singleton (A : ParityAutomaton)
    (l : List A.Step) (s : A.Step) :
    A.stepsState (l ++ [s]) = s.dst := by
  simp [stepsState]

/-- When `l.getLast? = none`, `A.stepsState l = some A.init`. -/
theorem ParityAutomaton.stepsState_of_getLast?_eq_none {A : ParityAutomaton}
    {l : List A.Step} (h : l.getLast? = none) :
    A.stepsState l = some A.init := by
  simp [stepsState, h]

/-- When `l.getLast? = some s`, `A.stepsState l = s.dst`. -/
theorem ParityAutomaton.stepsState_of_getLast?_eq_some {A : ParityAutomaton}
    {l : List A.Step} {s : A.Step} (h : l.getLast? = some s) :
    A.stepsState l = s.dst := by
  simp [stepsState, h]

/-- On a nonempty step list `l`, `A.stepsState l` is the destination of `l.getLast`. -/
theorem ParityAutomaton.stepsState_eq_getLast {A : ParityAutomaton}
    {l : List A.Step} (hne : l ≠ []) :
    A.stepsState l = (l.getLast hne).dst := by
  simp [stepsState, List.getLast?_eq_some_getLast hne]

/-- A strategy for Eve in the simulation game `Sim(A, B)` (§2.7): given the past sequence of
`(letter, Adam's B-step, Eve's A-step)` rounds and Adam's current `(letter, B-step)`, choose Eve's
next `A`-step. -/
abbrev SimStrategy (A B : ParityAutomaton) : Type :=
  List (Fin B.alphabetSize × B.Step × A.Step) → Fin B.alphabetSize → B.Step → A.Step

/-- A play of `Sim(A, B)` consists of an ω-word `w`, Adam's run `ρB` in `B`, and Eve's run `ρA`
in `A`. -/
@[expose] def IsSimPlay (A B : ParityAutomaton) (hα : A.alphabetSize = B.alphabetSize)
    (w : ωSequence (Fin B.alphabetSize)) (ρB : ℕ → B.Step) (ρA : ℕ → A.Step) : Prop :=
  B.IsStepRun w ρB ∧ A.IsStepRun ⟨fun n ↦ (w n).cast hα.symm⟩ ρA

/-- Validity of an Eve strategy in `Sim(A, B)`. -/
@[expose] def IsValidSimStrategy (A B : ParityAutomaton) (σ : SimStrategy A B) : Prop :=
  ∀ hist a sB,
    sB.ValidFrom (B.stepsState (hist.map fun r ↦ r.2.1)) a.1 →
    (σ hist a sB).ValidFrom (A.stepsState (hist.map fun r ↦ r.2.2)) a.1

/-- Consistency of a play `(w, ρB, ρA)` with Eve's simulation strategy `σ`. -/
@[expose] def FollowsSimStrategy (A B : ParityAutomaton) (σ : SimStrategy A B)
    (w : ωSequence (Fin B.alphabetSize)) (ρB : ℕ → B.Step) (ρA : ℕ → A.Step) : Prop :=
  ∀ n, ρA n = σ (List.ofFn fun i : Fin n ↦ (w i.1, ρB i.1, ρA i.1)) (w n) (ρB n)

/-- `A` simulates `B` (`B ≲ A`, Definition `Simulation game`, §2.7) if Eve has a winning strategy
in `Sim(A, B)`. -/
@[expose] def Simulates (A B : ParityAutomaton) : Prop :=
  ∃ hα : A.alphabetSize = B.alphabetSize,
    ∃ σ : SimStrategy A B, IsValidSimStrategy A B σ ∧
      ∀ w ρB ρA, IsSimPlay A B hα w ρB ρA → FollowsSimStrategy A B σ w ρB ρA →
        SatisfiesParity (fun n ↦ (ρB n).prio) → SatisfiesParity (fun n ↦ (ρA n).prio)

/-- An Adam strategy in `Sim(A, B)` picks the next `(letter, B-step)` from the past rounds. -/
abbrev SimAdamStrategy (A B : ParityAutomaton) : Type :=
  List (Fin B.alphabetSize × B.Step × A.Step) → Fin B.alphabetSize × B.Step

/-- Validity of an Adam strategy in `Sim(A, B)`. -/
@[expose] def IsValidSimAdamStrategy (A B : ParityAutomaton) (τ : SimAdamStrategy A B) : Prop :=
  ∀ hist, (τ hist).2.ValidFrom (B.stepsState (hist.map fun r ↦ r.2.1)) (τ hist).1.1

/-- Consistency of a play with Adam's simulation strategy `τ`. -/
@[expose] def FollowsSimAdamStrategy (A B : ParityAutomaton) (τ : SimAdamStrategy A B)
    (w : ωSequence (Fin B.alphabetSize)) (ρB : ℕ → B.Step) (ρA : ℕ → A.Step) : Prop :=
  ∀ n, (w n, ρB n) = τ (List.ofFn fun i : Fin n ↦ (w i.1, ρB i.1, ρA i.1))

/-- Adam wins `Sim(A, B)` if he has a valid strategy producing an accepting `B`-run while forcing
Eve's `A`-run to be rejecting. -/
@[expose] def AdamWinsSim (A B : ParityAutomaton) : Prop :=
  ∃ hα : A.alphabetSize = B.alphabetSize,
    ∃ τ : SimAdamStrategy A B, IsValidSimAdamStrategy A B τ ∧
      ∀ w ρB ρA, IsSimPlay A B hα w ρB ρA → FollowsSimAdamStrategy A B τ w ρB ρA →
        SatisfiesParity (fun n ↦ (ρB n).prio) ∧ ¬ SatisfiesParity (fun n ↦ (ρA n).prio)

/-! ### Letter Game and History-Determinism (§2.8) -/

/-- A strategy for Eve in the letter game of `A` resolves nondeterminism based solely on the prefix
of letters read so far (and her own past choices). -/
abbrev LetterStrategy (A : ParityAutomaton) : Type :=
  List (Fin A.alphabetSize × A.Step) → Fin A.alphabetSize → A.Step

/-- Validity of an Eve strategy in the letter game of `A`. -/
@[expose] def IsValidLetterStrategy (A : ParityAutomaton) (σ : LetterStrategy A) : Prop :=
  ∀ hist a, (σ hist a).ValidFrom (A.stepsState (hist.map Prod.snd)) a.1

/-- Consistency of a run `ρ` on `w` with Eve's letter-game strategy `σ`. -/
@[expose] def FollowsLetterStrategy (A : ParityAutomaton) (σ : LetterStrategy A)
    (w : ωSequence (Fin A.alphabetSize)) (ρ : ℕ → A.Step) : Prop :=
  ∀ n, ρ n = σ (List.ofFn fun i : Fin n ↦ (w i.1, ρ i.1)) (w n)

/-- A parity automaton `A` is *history-deterministic* (Definition `Letter game`, §2.8) if Eve has
a winning strategy in the letter game of `A`. -/
@[expose] def IsHistoryDeterministic (A : ParityAutomaton) : Prop :=
  ∃ σ : LetterStrategy A, IsValidLetterStrategy A σ ∧
    ∀ w ρ, A.IsStepRun w ρ → FollowsLetterStrategy A σ w ρ →
      w ∈ A.language → SatisfiesParity fun n ↦ (ρ n).prio

/-- Given a letter-game strategy `σ` and an infinite word `w`, the unique run prefix of `A`
generated by `σ` on `w`. -/
@[expose] def LetterStrategy.runPrefix (A : ParityAutomaton) (σ : LetterStrategy A)
    (w : ωSequence (Fin A.alphabetSize)) : ℕ → List (Fin A.alphabetSize × A.Step)
  | 0 => []
  | n + 1 =>
    let hist := runPrefix A σ w n
    hist ++ [(w n, σ hist (w n))]

/-- The `n`-th step chosen by a letter-game strategy `σ` on word `w`. -/
@[expose] def LetterStrategy.run (A : ParityAutomaton) (σ : LetterStrategy A)
    (w : ωSequence (Fin A.alphabetSize)) (n : ℕ) : A.Step :=
  σ (runPrefix A σ w n) (w n)

/-- Length of `LetterStrategy.runPrefix`. -/
theorem LetterStrategy.length_runPrefix (A : ParityAutomaton) (σ : LetterStrategy A)
    (w : ωSequence (Fin A.alphabetSize)) (n : ℕ) :
    (runPrefix A σ w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [runPrefix, ih]

/-- `LetterStrategy.runPrefix` equals `List.ofFn` of the prefix of `(w, σ.run w)`. -/
theorem LetterStrategy.runPrefix_eq_ofFn (A : ParityAutomaton) (σ : LetterStrategy A)
    (w : ωSequence (Fin A.alphabetSize)) (n : ℕ) :
    runPrefix A σ w n = List.ofFn fun i : Fin n ↦ (w i.1, σ.run A w i.1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runPrefix, List.ofFn_succ', List.concat_eq_append, ih]
    simp only [Fin.val_castSucc, Fin.val_last, run, ih]

/-- The run generated by a valid letter-game strategy is a valid step run following `σ`. -/
theorem LetterStrategy.isStepRun_run {A : ParityAutomaton} {σ : LetterStrategy A}
    (hσ : IsValidLetterStrategy A σ) (w : ωSequence (Fin A.alphabetSize)) :
    A.IsStepRun w (σ.run A w) ∧ FollowsLetterStrategy A σ w (σ.run A w) := by
  have hfollow : FollowsLetterStrategy A σ w (σ.run A w) := fun n ↦ by
    rw [run, runPrefix_eq_ofFn]
  refine ⟨⟨?_, ?_⟩, hfollow⟩
  · simpa [run, runPrefix, ParityAutomaton.stepsState] using hσ [] (w 0)
  · intro n
    have hv := hσ (runPrefix A σ w (n + 1)) (w (n + 1))
    have hlast : A.stepsState ((runPrefix A σ w (n + 1)).map Prod.snd) = (σ.run A w n).dst := by
      simp [runPrefix, run, ParityAutomaton.stepsState]
    rwa [hlast] at hv

/-! ### `k`-Token Games (§2.9) -/

/-- A round record in the `k`-token game of `A`: Adam's letter, Eve's step, and Adam's `k`
token steps. -/
abbrev TokenRound (k : ℕ) (A : ParityAutomaton) : Type :=
  Fin A.alphabetSize × A.Step × (Fin k → A.Step)

/-- A strategy for Eve in the `k`-token game of `A` chooses Eve's next step from the past rounds
and Adam's current letter (before seeing Adam's token steps for the current round). -/
abbrev TokenEveStrategy (k : ℕ) (A : ParityAutomaton) : Type :=
  List (TokenRound k A) → Fin A.alphabetSize → A.Step

/-- A strategy for Adam in the `k`-token game of `A` picks a letter from the past rounds and then
picks `k` token steps after seeing Eve's chosen step. -/
@[ext]
structure TokenAdamStrategy (k : ℕ) (A : ParityAutomaton) where
  /-- Adam's letter choice given the past rounds. -/
  letter : List (TokenRound k A) → Fin A.alphabetSize
  /-- Adam's `k` token transitions given the past rounds and Eve's current step. -/
  tokens : List (TokenRound k A) → A.Step → (Fin k → A.Step)

/-- A valid play of the `k`-token game of `A`. -/
@[expose] def IsTokenPlay (k : ℕ) (A : ParityAutomaton) (w : ωSequence (Fin A.alphabetSize))
    (ρE : ℕ → A.Step) (ρA : Fin k → ℕ → A.Step) : Prop :=
  A.IsStepRun w ρE ∧ ∀ j : Fin k, A.IsStepRun w (ρA j)

/-- Validity of an Eve strategy in the `k`-token game of `A`. -/
@[expose] def IsValidTokenEveStrategy (k : ℕ) (A : ParityAutomaton)
    (σ : TokenEveStrategy k A) : Prop :=
  ∀ hist a, (σ hist a).ValidFrom (A.stepsState (hist.map fun r ↦ r.2.1)) a.1

/-- Consistency of a `k`-token play with Eve's strategy `σ`. -/
@[expose] def FollowsTokenEveStrategy (k : ℕ) (A : ParityAutomaton) (σ : TokenEveStrategy k A)
    (w : ωSequence (Fin A.alphabetSize)) (ρE : ℕ → A.Step) (ρA : Fin k → ℕ → A.Step) : Prop :=
  ∀ n, ρE n = σ (List.ofFn fun i : Fin n ↦ (w i.1, ρE i.1, fun j ↦ ρA j i.1)) (w n)

/-- Eve wins the `k`-token game of `A` (Definition `$k$-token game`, §2.9). -/
@[expose] def EveWinsTokenGame (k : ℕ) (A : ParityAutomaton) : Prop :=
  ∃ σ : TokenEveStrategy k A, IsValidTokenEveStrategy k A σ ∧
    ∀ w ρE ρA, IsTokenPlay k A w ρE ρA → FollowsTokenEveStrategy k A σ w ρE ρA →
      (∃ j : Fin k, SatisfiesParity fun n ↦ (ρA j n).prio) →
      SatisfiesParity fun n ↦ (ρE n).prio

/-- Validity of an Adam strategy in the `k`-token game of `A`. -/
@[expose] def IsValidTokenAdamStrategy (k : ℕ) (A : ParityAutomaton)
    (τ : TokenAdamStrategy k A) : Prop :=
  ∀ hist sE j,
    (τ.tokens hist sE j).ValidFrom (A.stepsState (hist.map fun r ↦ r.2.2 j)) (τ.letter hist).1

/-- Consistency of a `k`-token play with Adam's strategy `τ`. -/
@[expose] def FollowsTokenAdamStrategy (k : ℕ) (A : ParityAutomaton) (τ : TokenAdamStrategy k A)
    (w : ωSequence (Fin A.alphabetSize)) (ρE : ℕ → A.Step) (ρA : Fin k → ℕ → A.Step) : Prop :=
  ∀ n,
    let hist := List.ofFn fun i : Fin n ↦ (w i.1, ρE i.1, fun j ↦ ρA j i.1)
    w n = τ.letter hist ∧ (fun j ↦ ρA j n) = τ.tokens hist (ρE n)

/-- Adam wins the `k`-token game of `A`. -/
@[expose] def AdamWinsTokenGame (k : ℕ) (A : ParityAutomaton) : Prop :=
  ∃ τ : TokenAdamStrategy k A, IsValidTokenAdamStrategy k A τ ∧
    ∀ w ρE ρA, IsTokenPlay k A w ρE ρA → FollowsTokenAdamStrategy k A τ w ρE ρA →
      (∃ j : Fin k, SatisfiesParity fun n ↦ (ρA j n).prio) ∧
      ¬ SatisfiesParity fun n ↦ (ρE n).prio

/-- Run prefix generated by pitting an Eve strategy `σ` against an Adam strategy `τ` in the
`k`-token game of `A`. -/
@[expose] def tokenPlayPrefix {k : ℕ} {A : ParityAutomaton} (σ : TokenEveStrategy k A)
    (τ : TokenAdamStrategy k A) : ℕ → List (TokenRound k A)
  | 0 => []
  | n + 1 =>
    let hist := tokenPlayPrefix σ τ n
    let a := τ.letter hist
    let sE := σ hist a
    let sA := τ.tokens hist sE
    hist ++ [(a, sE, sA)]

/-- If Adam has a winning strategy in the `k`-token game of `A`, then Eve does not win it. -/
theorem not_eveWinsTokenGame_of_adamWins {k : ℕ} {A : ParityAutomaton}
    (hA : AdamWinsTokenGame k A) : ¬ EveWinsTokenGame k A := by
  rintro ⟨σ, hσ, hσwin⟩
  obtain ⟨τ, hτ, hτwin⟩ := hA
  let w : ωSequence (Fin A.alphabetSize) := ⟨fun n ↦ τ.letter (tokenPlayPrefix σ τ n)⟩
  let ρE : ℕ → A.Step := fun n ↦ σ (tokenPlayPrefix σ τ n) (w n)
  let ρA : Fin k → ℕ → A.Step := fun j n ↦ τ.tokens (tokenPlayPrefix σ τ n) (ρE n) j
  have hpref : ∀ n, tokenPlayPrefix σ τ n =
      List.ofFn fun i : Fin n ↦ (w i.1, ρE i.1, fun j ↦ ρA j i.1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [tokenPlayPrefix, List.ofFn_succ', List.concat_eq_append]
      simp only [Fin.val_castSucc, Fin.val_last, ← ih]
      rfl
  have hplay : IsTokenPlay k A w ρE ρA := by
    refine ⟨⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
    · simpa [ρE, tokenPlayPrefix, ParityAutomaton.stepsState] using hσ [] (w 0)
    · intro n
      have hv := hσ (tokenPlayPrefix σ τ (n + 1)) (w (n + 1))
      have hlast : A.stepsState ((tokenPlayPrefix σ τ (n + 1)).map fun r ↦ r.2.1) =
          (ρE n).dst := by
        simp [tokenPlayPrefix, ρE, w, ParityAutomaton.stepsState]
      rwa [hlast] at hv
    · exact hτ [] (ρE 0) j
    · intro n
      have hv := hτ (tokenPlayPrefix σ τ (n + 1)) (ρE (n + 1)) j
      have hlast : A.stepsState ((tokenPlayPrefix σ τ (n + 1)).map fun r ↦ r.2.2 j) =
          (ρA j n).dst := by
        simp [tokenPlayPrefix, ρA, ρE, w, ParityAutomaton.stepsState]
      rwa [hlast] at hv
  have hfE : FollowsTokenEveStrategy k A σ w ρE ρA := fun n ↦ by
    dsimp only [ρE]; rw [hpref]
  have hfA : FollowsTokenAdamStrategy k A τ w ρE ρA := fun n ↦ by
    dsimp only
    rw [← hpref]
    exact ⟨rfl, rfl⟩
  obtain ⟨hAcc, hRej⟩ := hτwin w ρE ρA hplay hfA
  exact hRej (hσwin w ρE ρA hplay hfE hAcc)

/-- Language inclusion `L(A) ⊆ L(B)` for parity automata over the same alphabet. -/
@[expose] def LanguageSubset (A B : ParityAutomaton) : Prop :=
  ∃ hα : A.alphabetSize = B.alphabetSize,
    ∀ w : ωSequence (Fin A.alphabetSize),
      w ∈ A.language → (⟨fun n ↦ (w n).cast hα⟩ : ωSequence (Fin B.alphabetSize)) ∈ B.language

end Papers.arxiv_2310_13498
