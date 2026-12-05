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

public import Papers.arxiv_2307_05076.Automata.Piterman
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
# Finite Parity Games and Zielonka's Memoryless Determinacy

Formalizes finite two-player min-parity games (`ParityGame`), attractors (`ParityGame.attr`),
Zielonka's recursive algorithm (`ParityGame.zielonkaWin0`), and memoryless determinacy
(`ParityGame.zielonka_determinacy`).

## Main definitions

* `Papers.arxiv_2307_05076.ParityGame`: finite two-player min-parity game arena.
* `Papers.arxiv_2307_05076.ParityGame.attr`: `p`-attractor of a vertex set inside a sub-arena.
* `Papers.arxiv_2307_05076.ParityGame.zielonkaWin0`: Player 0's winning region via Zielonka's
  recursive decomposition.

## Main results

* `Papers.arxiv_2307_05076.ParityGame.zielonka_determinacy`: on every deadlock-free sub-arena,
  Player 0 has a positional winning strategy on `zielonkaWin0 G A` and Player 1 has a positional
  winning strategy on `A \ zielonkaWin0 G A`.
-/

namespace Papers.arxiv_2307_05076

public section

/-- A finite two-player min-parity game. `owner u = false` denotes Player 0 (Even), who wins when
the minimum priority visited infinitely often is even; `owner u = true` denotes Player 1 (Odd). -/
@[ext]
structure ParityGame where
  /-- Number of arena vertices. -/
  numVerts : ℕ
  /-- Vertex ownership (`false` = Player 0 / Even, `true` = Player 1 / Odd). -/
  owner : Fin numVerts → Bool
  /-- Non-negative priority assigned to each vertex. -/
  prio : Fin numVerts → ℕ
  /-- Directed adjacency predicate `edge u v = true` iff there is a move `u → v`. -/
  edge : Fin numVerts → Fin numVerts → Bool

/-- A sub-arena `A` is deadlock-free: every vertex in `A` has at least one successor in `A`. -/
@[expose]
def ParityGame.IsArena (G : ParityGame) (A : Finset (Fin G.numVerts)) : Prop :=
  ∀ u ∈ A, ∃ v ∈ A, G.edge u v = true

/-- An infinite play staying in `A` and following edges of `G`. -/
@[expose]
def ParityGame.IsPlay (G : ParityGame) (A : Finset (Fin G.numVerts))
    (ρ : ℕ → Fin G.numVerts) : Prop :=
  (∀ t, ρ t ∈ A) ∧ ∀ t, G.edge (ρ t) (ρ (t + 1)) = true

/-- Player `p` wins play `ρ` under the min-parity condition when the minimum priority occurring
infinitely often along `ρ` has parity `p` (`false` = even, `true` = odd). -/
@[expose]
def ParityGame.PlayerWins (G : ParityGame) (p : Bool) (ρ : ℕ → Fin G.numVerts) : Prop :=
  ∃ m : ℕ, decide (m % 2 = 1) = p ∧
    (∀ t, ∃ t' ≥ t, G.prio (ρ t') = m) ∧
    (∃ T, ∀ t ≥ T, m ≤ G.prio (ρ t))

/-- Play `ρ` conforms to positional strategy `σ` for player `p`. -/
@[expose]
def ParityGame.Conforms (G : ParityGame) (p : Bool)
    (σ : Fin G.numVerts → Fin G.numVerts) (ρ : ℕ → Fin G.numVerts) : Prop :=
  ∀ t, G.owner (ρ t) = p → ρ (t + 1) = σ (ρ t)

/-- Positional strategy `σ` is winning for player `p` from `W` inside sub-arena `A`, and `W` is
closed under `σ` (at `p`-vertices) and under all `A`-moves (at opponent vertices). -/
@[expose]
def ParityGame.PosWinning (G : ParityGame) (p : Bool)
    (A W : Finset (Fin G.numVerts)) (σ : Fin G.numVerts → Fin G.numVerts) : Prop :=
  W ⊆ A ∧
  (∀ u ∈ W, G.owner u = p → σ u ∈ W ∧ G.edge u (σ u) = true) ∧
  (∀ u ∈ W, G.owner u ≠ p → ∀ v ∈ A, G.edge u v = true → v ∈ W) ∧
  (∀ ρ, G.IsPlay A ρ → ρ 0 ∈ W → G.Conforms p σ ρ → G.PlayerWins p ρ)

/-- Every `ParityGame` has bounded priorities. -/
theorem ParityGame.prio_bdd (G : ParityGame) :
    ∃ B, ∀ u : Fin G.numVerts, G.prio u ≤ B := by
  refine ⟨(Finset.univ : Finset (Fin G.numVerts)).sup G.prio, fun u => ?_⟩
  exact Finset.le_sup (f := G.prio) (Finset.mem_univ u)

/-- Player 0 wins iff the minimum infinitely-often priority is even. -/
theorem ParityGame.playerWins_false_iff (G : ParityGame) (ρ : ℕ → Fin G.numVerts) :
    G.PlayerWins false ρ ↔
      ∃ m : ℕ, Even m ∧ (∀ t, ∃ t' ≥ t, G.prio (ρ t') = m) ∧
        (∃ T, ∀ t ≥ T, m ≤ G.prio (ρ t)) := by
  constructor
  · rintro ⟨m, hp, hinf, hbdd⟩
    refine ⟨m, ?_, hinf, hbdd⟩
    rw [Nat.even_iff]
    have : m % 2 ≠ 1 := by simpa using hp
    omega
  · rintro ⟨m, hev, hinf, hbdd⟩
    refine ⟨m, ?_, hinf, hbdd⟩
    rw [Nat.even_iff] at hev
    simp [hev]

/-- Player 1 wins iff the minimum infinitely-often priority is odd. -/
theorem ParityGame.playerWins_true_iff (G : ParityGame) (ρ : ℕ → Fin G.numVerts) :
    G.PlayerWins true ρ ↔
      ∃ m : ℕ, Odd m ∧ (∀ t, ∃ t' ≥ t, G.prio (ρ t') = m) ∧
        (∃ T, ∀ t ≥ T, m ≤ G.prio (ρ t)) := by
  constructor
  · rintro ⟨m, hp, hinf, hbdd⟩
    refine ⟨m, ?_, hinf, hbdd⟩
    rw [Nat.odd_iff]
    simpa using hp
  · rintro ⟨m, hodd, hinf, hbdd⟩
    refine ⟨m, ?_, hinf, hbdd⟩
    rw [Nat.odd_iff] at hodd
    simp [hodd]

/-- The parity winning condition is complementary between Player 0 and Player 1. -/
theorem ParityGame.playerWins_not_iff (G : ParityGame) (p : Bool) (ρ : ℕ → Fin G.numVerts) :
    G.PlayerWins (!p) ρ ↔ ¬ G.PlayerWins p ρ := by
  constructor
  · rintro ⟨m₁, hp₁, hinf₁, hbdd₁⟩ ⟨m₂, hp₂, hinf₂, hbdd₂⟩
    have hm : m₁ = m₂ := minInf_unique hinf₁ hbdd₁ hinf₂ hbdd₂
    subst hm
    rw [hp₁] at hp₂
    cases p <;> cases hp₂
  · intro hnot
    obtain ⟨B, hB⟩ := G.prio_bdd
    obtain ⟨m, _, hinf, hbdd⟩ := exists_minInf_of_bdd (fun t => G.prio (ρ t)) B (fun t => hB _)
    by_cases hp : decide (m % 2 = 1) = p
    · exact (hnot ⟨m, hp, hinf, hbdd⟩).elim
    · refine ⟨m, ?_, hinf, hbdd⟩
      cases h : decide (m % 2 = 1) <;> cases p <;> simp_all

/-- The parity winning condition is prefix-independent. -/
theorem ParityGame.playerWins_shift_iff (G : ParityGame) (p : Bool) (ρ : ℕ → Fin G.numVerts)
    (k : ℕ) :
    G.PlayerWins p (fun t => ρ (t + k)) ↔ G.PlayerWins p ρ := by
  constructor
  · rintro ⟨m, hp, hinf, T, hT⟩
    refine ⟨m, hp, fun t => ?_, T + k, fun t ht => ?_⟩
    · obtain ⟨t', ht', hm⟩ := hinf t
      exact ⟨t' + k, by omega, hm⟩
    · have hle := hT (t - k) (by omega)
      dsimp only at hle
      rwa [Nat.sub_add_cancel (by omega)] at hle
  · rintro ⟨m, hp, hinf, T, hT⟩
    refine ⟨m, hp, fun t => ?_, T, fun t ht => hT (t + k) (by omega)⟩
    obtain ⟨t', ht', hm⟩ := hinf (t + k)
    refine ⟨t' - k, by omega, ?_⟩
    dsimp only
    rwa [Nat.sub_add_cancel (by omega)]

/-- Any play starting in a `PosWinning` region and conforming to `σ` stays in `W` forever. -/
theorem ParityGame.PosWinning.mem_play {G : ParityGame} {p : Bool}
    {A W : Finset (Fin G.numVerts)} {σ : Fin G.numVerts → Fin G.numVerts}
    (hW : G.PosWinning p A W σ) {ρ : ℕ → Fin G.numVerts}
    (hPlay : G.IsPlay A ρ) (h0 : ρ 0 ∈ W) (hConf : G.Conforms p σ ρ) :
    ∀ t, ρ t ∈ W := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    by_cases ho : G.owner (ρ t) = p
    · rw [hConf t ho]
      exact (hW.2.1 (ρ t) ih ho).1
    · exact hW.2.2.1 (ρ t) ih ho (ρ (t + 1)) (hPlay.1 (t + 1)) (hPlay.2 t)

/-! ### Minimum Priority on Nonempty Sub-Arenas -/

/-- Minimum priority attained on a nonempty vertex set `A`. -/
def ParityGame.minPrio (G : ParityGame) (A : Finset (Fin G.numVerts)) (hA : A.Nonempty) : ℕ :=
  (A.image G.prio).min' (hA.image G.prio)

/-- Some vertex in `A` attains `G.minPrio A hA`. -/
theorem ParityGame.exists_eq_minPrio (G : ParityGame) (A : Finset (Fin G.numVerts))
    (hA : A.Nonempty) :
    ∃ u ∈ A, G.prio u = G.minPrio A hA :=
  Finset.mem_image.mp (Finset.min'_mem (A.image G.prio) (hA.image G.prio))

/-- Every vertex in `A` has priority at least `G.minPrio A hA`. -/
theorem ParityGame.minPrio_le (G : ParityGame) (A : Finset (Fin G.numVerts)) (hA : A.Nonempty)
    {u : Fin G.numVerts} (hu : u ∈ A) :
    G.minPrio A hA ≤ G.prio u :=
  Finset.min'_le (A.image G.prio) (G.prio u) (Finset.mem_image_of_mem G.prio hu)

/-- Characterization of `G.minPrio A hA`. -/
theorem ParityGame.minPrio_eq_of (G : ParityGame) (A : Finset (Fin G.numVerts)) (hA : A.Nonempty)
    {d : ℕ} (hex : ∃ u ∈ A, G.prio u = d) (hle : ∀ u ∈ A, d ≤ G.prio u) :
    G.minPrio A hA = d := by
  obtain ⟨u, hu, hdu⟩ := hex
  have h1 : G.minPrio A hA ≤ d := hdu ▸ G.minPrio_le A hA hu
  obtain ⟨v, hv, hdv⟩ := G.exists_eq_minPrio A hA
  have h2 : d ≤ G.minPrio A hA := hdv ▸ hle v hv
  omega

/-! ### Attractors -/

/-- One step of the `p`-attractor operator inside sub-arena `A`. -/
@[expose]
def ParityGame.attrStep (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) : Finset (Fin G.numVerts) :=
  S ∪ A.filter fun u =>
    if G.owner u = p then
      ∃ v ∈ S, G.edge u v = true
    else
      ∀ v ∈ A, G.edge u v = true → v ∈ S

theorem ParityGame.mem_attrStep_iff (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) (u : Fin G.numVerts) :
    u ∈ G.attrStep p A S ↔
      u ∈ S ∨ (u ∈ A ∧
        if G.owner u = p then ∃ v ∈ S, G.edge u v = true
        else ∀ v ∈ A, G.edge u v = true → v ∈ S) := by
  simp [ParityGame.attrStep]

/-- `k`-step iterated `p`-attractor of `S ∩ A` inside `A`. -/
def ParityGame.attrIter (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) : ℕ → Finset (Fin G.numVerts)
  | 0 => S ∩ A
  | k + 1 => G.attrStep p A (G.attrIter p A S k)

/-- Full `p`-attractor of `S ∩ A` inside `A`. -/
def ParityGame.attr (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) : Finset (Fin G.numVerts) :=
  G.attrIter p A S G.numVerts

theorem ParityGame.attrIter_zero (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) :
    G.attrIter p A S 0 = S ∩ A := by
  unfold ParityGame.attrIter; rfl

theorem ParityGame.attrIter_succ (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) (k : ℕ) :
    G.attrIter p A S (k + 1) = G.attrStep p A (G.attrIter p A S k) := by
  rfl

theorem ParityGame.attr_eq_attrIter (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) :
    G.attr p A S = G.attrIter p A S G.numVerts := by
  unfold ParityGame.attr; rfl

theorem ParityGame.subset_attrStep (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) :
    S ⊆ G.attrStep p A S :=
  Finset.subset_union_left

theorem ParityGame.attrStep_subset (G : ParityGame) (p : Bool)
    {A S : Finset (Fin G.numVerts)} (hS : S ⊆ A) :
    G.attrStep p A S ⊆ A :=
  Finset.union_subset hS (Finset.filter_subset _ A)

theorem ParityGame.attrIter_subset (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) (k : ℕ) :
    G.attrIter p A S k ⊆ A := by
  induction k with
  | zero => exact Finset.inter_subset_right
  | succ k ih => exact G.attrStep_subset p ih

theorem ParityGame.attrIter_mono (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    G.attrIter p A S k₁ ⊆ G.attrIter p A S k₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (G.subset_attrStep p A _)

theorem ParityGame.attrIter_eq_of_step_eq (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) {k : ℕ}
    (heq : G.attrIter p A S (k + 1) = G.attrIter p A S k) (m : ℕ) :
    G.attrIter p A S (k + m) = G.attrIter p A S k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change G.attrStep p A (G.attrIter p A S (k + m)) = G.attrIter p A S k
    rw [ih]
    exact heq

/-- The attractor reaches a fixed point within `G.numVerts` iterations. -/
theorem ParityGame.attr_fixed (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) :
    G.attrStep p A (G.attr p A S) = G.attr p A S := by
  by_contra hne
  have hstrict : ∀ k ≤ G.numVerts,
      (G.attrIter p A S k).card < (G.attrIter p A S (k + 1)).card := by
    intro k hk
    have hsub : G.attrIter p A S k ⊆ G.attrIter p A S (k + 1) := G.subset_attrStep p A _
    have hneq : G.attrIter p A S (k + 1) ≠ G.attrIter p A S k := by
      intro heq
      have h1 := G.attrIter_eq_of_step_eq p A S heq (G.numVerts - k)
      have h2 := G.attrIter_eq_of_step_eq p A S heq (G.numVerts - k + 1)
      rw [Nat.add_sub_cancel' hk] at h1
      rw [show k + (G.numVerts - k + 1) = G.numVerts + 1 by omega] at h2
      exact hne (by
        change G.attrIter p A S (G.numVerts + 1) = G.attrIter p A S G.numVerts
        rw [h1, h2])
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hneq h.symm⟩)
  have hcard : ∀ k ≤ G.numVerts + 1, k ≤ (G.attrIter p A S k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := hstrict k (by omega)
      have := ih (by omega)
      omega
  have hbig := hcard (G.numVerts + 1) le_rfl
  have hle : (G.attrIter p A S (G.numVerts + 1)).card ≤ G.numVerts := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (G.attrIter p A S (G.numVerts + 1))
  omega

theorem ParityGame.attr_subset (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) :
    G.attr p A S ⊆ A :=
  G.attrIter_subset p A S G.numVerts

theorem ParityGame.inter_subset_attr (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) :
    S ∩ A ⊆ G.attr p A S :=
  G.attrIter_mono p A S (Nat.zero_le G.numVerts)

theorem ParityGame.subset_attr (G : ParityGame) (p : Bool)
    {A S : Finset (Fin G.numVerts)} (hS : S ⊆ A) :
    S ⊆ G.attr p A S := by
  have := G.inter_subset_attr p A S
  rwa [Finset.inter_eq_left.mpr hS] at this

/-- Every `p`-vertex outside `attr p A S` has no `A`-edge into `attr p A S`. -/
theorem ParityGame.trap_sdiff_attr_owner (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) {u : Fin G.numVerts}
    (hu : u ∈ A \ G.attr p A S) (ho : G.owner u = p)
    {v : Fin G.numVerts} (hv : v ∈ A) (he : G.edge u v = true) :
    v ∈ A \ G.attr p A S := by
  rw [Finset.mem_sdiff] at hu ⊢
  refine ⟨hv, fun hvAttr => hu.2 ?_⟩
  rw [← G.attr_fixed p A S]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨hu.1, by simp only [ho, ↓reduceIte]; exact ⟨v, hvAttr, he⟩⟩)

/-- Every opponent vertex outside `attr p A S` has at least one `A`-edge staying outside
`attr p A S`. -/
theorem ParityGame.trap_sdiff_attr_opp (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) {u : Fin G.numVerts}
    (hu : u ∈ A \ G.attr p A S) (ho : G.owner u ≠ p) :
    ∃ v ∈ A \ G.attr p A S, G.edge u v = true := by
  rw [Finset.mem_sdiff] at hu
  by_contra hno
  push Not at hno
  apply hu.2
  rw [← G.attr_fixed p A S]
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu.1, ?_⟩)
  simp only [ho, ↓reduceIte]
  intro v hv he
  by_contra hvnot
  have hmem : v ∈ A \ G.attr p A S := Finset.mem_sdiff.mpr ⟨hv, hvnot⟩
  exact (hno v hmem) he

/-- Removing a `p`-attractor preserves deadlock-freedom of a sub-arena. -/
theorem ParityGame.isArena_sdiff_attr (G : ParityGame) (p : Bool)
    {A : Finset (Fin G.numVerts)} (hA : G.IsArena A) (S : Finset (Fin G.numVerts)) :
    G.IsArena (A \ G.attr p A S) := by
  intro u hu
  by_cases ho : G.owner u = p
  · obtain ⟨v, hv, he⟩ := hA u (Finset.mem_sdiff.mp hu).1
    exact ⟨v, G.trap_sdiff_attr_owner p A S hu ho hv he, he⟩
  · exact G.trap_sdiff_attr_opp p A S hu ho

/-- Existence of a positional attractor strategy with a strictly decreasing rank function into
`S ∩ A`. -/
theorem ParityGame.exists_attr_strat (G : ParityGame) (p : Bool)
    (A S : Finset (Fin G.numVerts)) :
    ∃ (σ : Fin G.numVerts → Fin G.numVerts) (rank : Fin G.numVerts → ℕ),
      (∀ u ∈ G.attr p A S \ (S ∩ A), G.owner u = p →
        σ u ∈ G.attr p A S ∧ G.edge u (σ u) = true ∧ rank (σ u) < rank u) ∧
      (∀ u ∈ G.attr p A S \ (S ∩ A), G.owner u ≠ p →
        ∀ v ∈ A, G.edge u v = true → v ∈ G.attr p A S ∧ rank v < rank u) := by
  classical
  have hEx : ∀ u, u ∈ G.attr p A S → ∃ k, u ∈ G.attrIter p A S k :=
    fun _ hu => ⟨G.numVerts, hu⟩
  let rank : Fin G.numVerts → ℕ := fun u =>
    if hu : u ∈ G.attr p A S then Nat.find (hEx u hu) else 0
  have hrank_mem : ∀ u (hu : u ∈ G.attr p A S), u ∈ G.attrIter p A S (rank u) := by
    intro u hu
    simp only [rank, hu, ↓reduceDIte]
    exact Nat.find_spec (hEx u hu)
  have hrank_le : ∀ u (hu : u ∈ G.attr p A S) k, u ∈ G.attrIter p A S k → rank u ≤ k := by
    intro u hu k hk
    simp only [rank, hu, ↓reduceDIte]
    exact Nat.find_min' (hEx u hu) hk
  have hrank_pos : ∀ u ∈ G.attr p A S \ (S ∩ A), 0 < rank u := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    by_contra h0
    have hrz : rank u = 0 := by omega
    have hmem := hrank_mem u hu.1
    rw [hrz] at hmem
    exact hu.2 hmem
  have hstep_prop : ∀ u (hu : u ∈ G.attr p A S \ (S ∩ A)),
      u ∈ G.attrStep p A (G.attrIter p A S (rank u - 1)) ∧
      u ∉ G.attrIter p A S (rank u - 1) := by
    intro u hu
    have hpos := hrank_pos u hu
    have huA := (Finset.mem_sdiff.mp hu).1
    have hmem := hrank_mem u huA
    have hpred : rank u - 1 + 1 = rank u := Nat.sub_add_cancel hpos
    rw [← hpred] at hmem
    refine ⟨hmem, fun hprev => ?_⟩
    have hle := hrank_le u huA (rank u - 1) hprev
    omega
  have hchoice : ∀ u : Fin G.numVerts,
      ∃ v : Fin G.numVerts,
        (u ∈ G.attr p A S \ (S ∩ A) → G.owner u = p →
          v ∈ G.attr p A S ∧ G.edge u v = true ∧ rank v < rank u) := by
    intro u
    by_cases hcond : u ∈ G.attr p A S \ (S ∩ A) ∧ G.owner u = p
    · rcases hcond with ⟨hu, ho⟩
      obtain ⟨hstep, hnot⟩ := hstep_prop u hu
      have hex : ∃ v ∈ G.attrIter p A S (rank u - 1), G.edge u v = true := by
        rcases Finset.mem_union.mp hstep with h1 | h2
        · exact (hnot h1).elim
        · have hf := (Finset.mem_filter.mp h2).2
          simpa only [ho, ↓reduceIte] using hf
      obtain ⟨v, hvPrev, he⟩ := hex
      have hpos := hrank_pos u hu
      have hleN : rank u - 1 ≤ G.numVerts := by
        have := hrank_le u (Finset.mem_sdiff.mp hu).1 G.numVerts (Finset.mem_sdiff.mp hu).1
        omega
      have hvAttr : v ∈ G.attr p A S := G.attrIter_mono p A S hleN hvPrev
      have hrv : rank v < rank u := by
        have := hrank_le v hvAttr (rank u - 1) hvPrev
        omega
      exact ⟨v, fun _ _ => ⟨hvAttr, he, hrv⟩⟩
    · refine ⟨u, fun hu ho => (hcond ⟨hu, ho⟩).elim⟩
  choose σ hσ using hchoice
  refine ⟨σ, rank, fun u hu ho => hσ u hu ho, fun u hu ho v hvA he => ?_⟩
  obtain ⟨hstep, hnot⟩ := hstep_prop u hu
  have hall : ∀ v ∈ A, G.edge u v = true → v ∈ G.attrIter p A S (rank u - 1) := by
    rcases Finset.mem_union.mp hstep with h1 | h2
    · exact (hnot h1).elim
    · have hf := (Finset.mem_filter.mp h2).2
      simpa only [ho, ↓reduceIte] using hf
  have hvPrev : v ∈ G.attrIter p A S (rank u - 1) := hall v hvA he
  have hpos := hrank_pos u hu
  have hleN : rank u - 1 ≤ G.numVerts := by
    have := hrank_le u (Finset.mem_sdiff.mp hu).1 G.numVerts (Finset.mem_sdiff.mp hu).1
    omega
  have hvAttr : v ∈ G.attr p A S := G.attrIter_mono p A S hleN hvPrev
  have hrv : rank v < rank u := by
    have := hrank_le v hvAttr (rank u - 1) hvPrev
    omega
  exact ⟨hvAttr, hrv⟩

/-- A play conforming to an attractor strategy on `attr p A S \ (S ∩ A)` reaches `S ∩ A` in
finitely many steps from any vertex in `attr p A S`. -/
theorem ParityGame.attr_reach {G : ParityGame} {p : Bool}
    {A S : Finset (Fin G.numVerts)}
    {σ : Fin G.numVerts → Fin G.numVerts} {rank : Fin G.numVerts → ℕ}
    (hOwn : ∀ u ∈ G.attr p A S \ (S ∩ A), G.owner u = p →
      σ u ∈ G.attr p A S ∧ G.edge u (σ u) = true ∧ rank (σ u) < rank u)
    (hOpp : ∀ u ∈ G.attr p A S \ (S ∩ A), G.owner u ≠ p →
      ∀ v ∈ A, G.edge u v = true → v ∈ G.attr p A S ∧ rank v < rank u)
    {ρ : ℕ → Fin G.numVerts} (hPlay : G.IsPlay A ρ) (hConf : G.Conforms p σ ρ)
    {t₀ : ℕ} (ht₀ : ρ t₀ ∈ G.attr p A S) :
    ∃ t₁ ≥ t₀, ρ t₁ ∈ S ∩ A := by
  suffices h : ∀ r t, ρ t ∈ G.attr p A S → rank (ρ t) = r → ∃ t₁ ≥ t, ρ t₁ ∈ S ∩ A by
    exact h (rank (ρ t₀)) t₀ ht₀ rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro t ht hr
    by_cases hS : ρ t ∈ S ∩ A
    · exact ⟨t, le_rfl, hS⟩
    · have hmem : ρ t ∈ G.attr p A S \ (S ∩ A) := Finset.mem_sdiff.mpr ⟨ht, hS⟩
      have hnext : ρ (t + 1) ∈ G.attr p A S ∧ rank (ρ (t + 1)) < rank (ρ t) := by
        by_cases ho : G.owner (ρ t) = p
        · rw [hConf t ho]
          have := hOwn (ρ t) hmem ho
          exact ⟨this.1, this.2.2⟩
        · exact hOpp (ρ t) hmem ho (ρ (t + 1)) (hPlay.1 (t + 1)) (hPlay.2 t)
      obtain ⟨t₁, ht₁, htarget⟩ := ih (rank (ρ (t + 1))) (hr ▸ hnext.2) (t + 1) hnext.1 rfl
      exact ⟨t₁, by omega, htarget⟩

/-! ### Zielonka's Recursive Algorithm and Memoryless Determinacy -/

private theorem card_sdiff_attr_lt (G : ParityGame) (p : Bool)
    {A S : Finset (Fin G.numVerts)} (hS : S ⊆ A) (hne : S.Nonempty) :
    (A \ G.attr p A S).card < A.card := by
  obtain ⟨u, hu⟩ := hne
  have huA : u ∈ A := hS hu
  have huAttr : u ∈ G.attr p A S := G.subset_attr p hS hu
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset, fun heq => by
      have : u ∈ A \ G.attr p A S := heq.symm ▸ huA
      exact (Finset.mem_sdiff.mp this).2 huAttr⟩)

/-- Internal Zielonka recursion bundled with the invariant `W ⊆ A`. -/
private def zielonkaWin0Sub (G : ParityGame) (A : Finset (Fin G.numVerts)) :
    { W : Finset (Fin G.numVerts) // W ⊆ A } :=
  if hA : A.Nonempty then
    let d := G.minPrio A hA
    let p := decide (d % 2 = 1)
    let U := A.filter (fun u => G.prio u = d)
    let attrU := G.attr p A U
    let A' := A \ attrU
    have hUne : U.Nonempty := by
      obtain ⟨u, hu, hdu⟩ := G.exists_eq_minPrio A hA
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hdu⟩⟩
    have hcard1 : A'.card < A.card :=
      card_sdiff_attr_lt G p (Finset.filter_subset _ A) hUne
    let W0' := zielonkaWin0Sub G A'
    let Wopp' := if p then W0'.1 else A' \ W0'.1
    if hWopp : Wopp' = ∅ then
      if p then ⟨∅, Finset.empty_subset A⟩ else ⟨A, Finset.Subset.rfl⟩
    else
      let B := G.attr (!p) A Wopp'
      let A'' := A \ B
      have hWoppSub : Wopp' ⊆ A := by
        dsimp only [Wopp']
        by_cases hp : p = true
        · simp only [hp]
          exact W0'.2.trans Finset.sdiff_subset
        · simp only [hp]
          exact Finset.sdiff_subset.trans Finset.sdiff_subset
      have hWoppNe : Wopp'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWopp
      have hcard2 : A''.card < A.card :=
        card_sdiff_attr_lt G (!p) hWoppSub hWoppNe
      let W0'' := zielonkaWin0Sub G A''
      if p then
        ⟨W0''.1 ∪ B, Finset.union_subset (W0''.2.trans Finset.sdiff_subset) (G.attr_subset _ A _)⟩
      else
        ⟨W0''.1, W0''.2.trans Finset.sdiff_subset⟩
  else ⟨∅, Finset.empty_subset A⟩
termination_by A.card
decreasing_by
  · exact hcard1
  · exact hcard2

/-- Zielonka's recursive algorithm computing Player 0's winning region on `A`. -/
def ParityGame.zielonkaWin0 (G : ParityGame) (A : Finset (Fin G.numVerts)) :
    Finset (Fin G.numVerts) :=
  (zielonkaWin0Sub G A).1

/-- `zielonkaWin0 G A` is always a subset of `A`. -/
theorem ParityGame.zielonkaWin0_subset (G : ParityGame) (A : Finset (Fin G.numVerts)) :
    G.zielonkaWin0 A ⊆ A :=
  (zielonkaWin0Sub G A).2

/-- Player `p`'s winning region according to Zielonka's algorithm. -/
def ParityGame.zielonkaWin (G : ParityGame) (p : Bool) (A : Finset (Fin G.numVerts)) :
    Finset (Fin G.numVerts) :=
  if p then A \ G.zielonkaWin0 A else G.zielonkaWin0 A

theorem ParityGame.zielonkaWin_false (G : ParityGame) (A : Finset (Fin G.numVerts)) :
    G.zielonkaWin false A = G.zielonkaWin0 A := by
  unfold ParityGame.zielonkaWin; rfl

theorem ParityGame.zielonkaWin_true (G : ParityGame) (A : Finset (Fin G.numVerts)) :
    G.zielonkaWin true A = A \ G.zielonkaWin0 A := by
  unfold ParityGame.zielonkaWin; rfl

/-- Unfolding equation for `zielonkaWin0` on a nonempty set `A`. -/
theorem ParityGame.zielonkaWin0_nonempty (G : ParityGame) {A : Finset (Fin G.numVerts)}
    (hA : A.Nonempty) :
    let d := G.minPrio A hA
    let p := decide (d % 2 = 1)
    let U := A.filter (fun u => G.prio u = d)
    let attrU := G.attr p A U
    let A' := A \ attrU
    let Wopp' := G.zielonkaWin (!p) A'
    G.zielonkaWin0 A =
      if Wopp' = ∅ then (if p then ∅ else A)
      else
        let B := G.attr (!p) A Wopp'
        let W0'' := G.zielonkaWin0 (A \ B)
        if p then W0'' ∪ B else W0'' := by
  dsimp only [ParityGame.zielonkaWin0]
  rw [zielonkaWin0Sub]
  simp only [hA, ↓reduceDIte]
  have hW : (if decide (G.minPrio A hA % 2 = 1) = true then
        (zielonkaWin0Sub G (A \ G.attr (decide (G.minPrio A hA % 2 = 1)) A
          (A.filter fun u => G.prio u = G.minPrio A hA))).1
      else
        (A \ G.attr (decide (G.minPrio A hA % 2 = 1)) A
          (A.filter fun u => G.prio u = G.minPrio A hA)) \
        (zielonkaWin0Sub G (A \ G.attr (decide (G.minPrio A hA % 2 = 1)) A
          (A.filter fun u => G.prio u = G.minPrio A hA))).1) =
      G.zielonkaWin (!decide (G.minPrio A hA % 2 = 1))
        (A \ G.attr (decide (G.minPrio A hA % 2 = 1)) A
          (A.filter fun u => G.prio u = G.minPrio A hA)) := by
    cases h : decide (G.minPrio A hA % 2 = 1) <;>
      simp [ParityGame.zielonkaWin, ParityGame.zielonkaWin0]
  simp only [hW]
  split_ifs
  · rfl
  · rfl
  · exact congrArg (fun X => (zielonkaWin0Sub G (A \ G.attr _ A X)).1 ∪ _) hW
  · exact congrArg (fun X => (zielonkaWin0Sub G (A \ G.attr _ A X)).1) hW

theorem ParityGame.zielonkaWin_subset (G : ParityGame) (p : Bool) (A : Finset (Fin G.numVerts)) :
    G.zielonkaWin p A ⊆ A := by
  cases p
  · exact G.zielonkaWin0_subset A
  · exact Finset.sdiff_subset

theorem ParityGame.zielonkaWin_not (G : ParityGame) (p : Bool) (A : Finset (Fin G.numVerts)) :
    G.zielonkaWin (!p) A = A \ G.zielonkaWin p A := by
  cases p
  · rfl
  · simp only [Bool.not_true, ParityGame.zielonkaWin, ↓reduceIte, Bool.false_eq_true]
    ext u
    simp only [Finset.mem_sdiff]
    constructor
    · intro hu; exact ⟨G.zielonkaWin0_subset A hu, fun h => h.2 hu⟩
    · rintro ⟨huA, hnot⟩
      by_contra h0
      exact hnot ⟨huA, h0⟩

private lemma eq_not_of_ne_bool {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- Auxiliary helper: `PosWinning` on the empty region `∅` holds trivially. -/
private theorem posWinning_empty (G : ParityGame) (p : Bool) (A : Finset (Fin G.numVerts)) :
    G.PosWinning p A ∅ id := by
  refine ⟨Finset.empty_subset A, ?_, ?_, ?_⟩
  · intro u hu; exact (Finset.notMem_empty u hu).elim
  · intro u hu; exact (Finset.notMem_empty u hu).elim
  · intro ρ _ h0; exact (Finset.notMem_empty (ρ 0) h0).elim

/-- **Zielonka's Memoryless Determinacy Theorem** for finite parity games: on every deadlock-free
sub-arena `A`, Player 0 has a positional winning strategy on `zielonkaWin0 G A`, and Player 1 has a
positional winning strategy on `A \ zielonkaWin0 G A`. -/
theorem ParityGame.zielonka_determinacy (G : ParityGame) (A : Finset (Fin G.numVerts))
    (hA : G.IsArena A) :
    (∃ σ₀, G.PosWinning false A (G.zielonkaWin0 A) σ₀) ∧
    (∃ σ₁, G.PosWinning true A (A \ G.zielonkaWin0 A) σ₁) := by
  suffices h : ∀ n (A : Finset (Fin G.numVerts)), A.card = n → G.IsArena A →
      (∃ σ₀, G.PosWinning false A (G.zielonkaWin0 A) σ₀) ∧
      (∃ σ₁, G.PosWinning true A (A \ G.zielonkaWin0 A) σ₁) by
    exact h A.card A rfl hA
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hcard hArena
    by_cases hAne : A.Nonempty
    · classical
      let d := G.minPrio A hAne
      let p := decide (d % 2 = 1)
      let U := A.filter (fun u => G.prio u = d)
      let attrU := G.attr p A U
      let A' := A \ attrU
      have hUSub : U ⊆ A := Finset.filter_subset _ A
      have hUne : U.Nonempty := by
        obtain ⟨u, hu, hdu⟩ := G.exists_eq_minPrio A hAne
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hdu⟩⟩
      have hcard' : A'.card < n := by
        rw [← hcard]; exact card_sdiff_attr_lt G p hUSub hUne
      have hArena' : G.IsArena A' := G.isArena_sdiff_attr p hArena U
      have hIH' := ih A'.card hcard' A' rfl hArena'
      have hPair : ∀ q : Bool,
          (∃ σ, G.PosWinning q A' (G.zielonkaWin q A') σ) := by
        intro q; cases q
        · exact hIH'.1
        · exact hIH'.2
      obtain ⟨σp', hσp'⟩ := hPair p
      obtain ⟨σopp', hσopp'⟩ := hPair (!p)
      let Wp' := G.zielonkaWin p A'
      let Wopp' := G.zielonkaWin (!p) A'
      have hUnfold : G.zielonkaWin0 A =
          if Wopp' = ∅ then (if p then ∅ else A)
          else
            let B := G.attr (!p) A Wopp'
            let W0'' := G.zielonkaWin0 (A \ B)
            if p then W0'' ∪ B else W0'' :=
        G.zielonkaWin0_nonempty hAne
      have hRet (h0 : ∃ σ₀, G.PosWinning false A (G.zielonkaWin false A) σ₀)
          (h1 : ∃ σ₁, G.PosWinning true A (G.zielonkaWin true A) σ₁) :
          (∃ σ₀, G.PosWinning false A (G.zielonkaWin0 A) σ₀) ∧
          (∃ σ₁, G.PosWinning true A (A \ G.zielonkaWin0 A) σ₁) := ⟨h0, h1⟩
      have hFromP :
          (∃ σp, G.PosWinning p A (G.zielonkaWin p A) σp) →
          (∃ σo, G.PosWinning (!p) A (G.zielonkaWin (!p) A) σo) →
          (∃ σ₀, G.PosWinning false A (G.zielonkaWin0 A) σ₀) ∧
          (∃ σ₁, G.PosWinning true A (A \ G.zielonkaWin0 A) σ₁) := by
        intro hp ho; cases hpEq : p
        · rw [hpEq] at hp ho; exact hRet hp ho
        · rw [hpEq] at hp ho; exact hRet ho hp
      by_cases hEmpty : Wopp' = ∅
      · -- Case 1: Opponent wins nothing in `A'`, so `p` wins all of `A`.
        have hWinP : G.zielonkaWin p A = A := by
          have hZ0 : G.zielonkaWin0 A = if p then ∅ else A := by
            simpa only [hEmpty, ↓reduceIte] using hUnfold
          cases hp : p
          · simp only [ParityGame.zielonkaWin, hp, Bool.false_eq_true, ↓reduceIte] at hZ0 ⊢
            exact hZ0
          · simp only [ParityGame.zielonkaWin, hp, ↓reduceIte] at hZ0 ⊢
            rw [hZ0, Finset.sdiff_empty]
        have hWinOpp : G.zielonkaWin (!p) A = ∅ := by
          rw [G.zielonkaWin_not, hWinP, Finset.sdiff_self]
        have hWp'Eq : Wp' = A' := by
          have hsub : Wp' ⊆ A' := G.zielonkaWin_subset p A'
          ext u
          refine ⟨fun hu => hsub hu, fun hu => ?_⟩
          by_contra hnot
          have : u ∈ Wopp' := by
            change u ∈ G.zielonkaWin (!p) A'
            rw [G.zielonkaWin_not]
            exact Finset.mem_sdiff.mpr ⟨hu, hnot⟩
          rw [hEmpty] at this
          exact Finset.notMem_empty u this
        obtain ⟨σattr, rank, hAttrOwn, hAttrOpp⟩ := G.exists_attr_strat p A U
        have hUedge : ∀ u : Fin G.numVerts, ∃ v : Fin G.numVerts,
            (u ∈ A → v ∈ A ∧ G.edge u v = true) := fun u =>
          if hu : u ∈ A then
            let ⟨v, hv, he⟩ := hArena u hu
            ⟨v, fun _ => ⟨hv, he⟩⟩
          else ⟨u, fun h => (hu h).elim⟩
        choose σU hσU using hUedge
        let σp : Fin G.numVerts → Fin G.numVerts := fun u =>
          if u ∈ A' then σp' u
          else if u ∈ U then σU u
          else σattr u
        apply hFromP
        · rw [hWinP]
          refine ⟨σp, Finset.Subset.rfl, ?_, ?_, ?_⟩
          · intro u hu ho
            by_cases hA' : u ∈ A'
            · simp only [σp, hA', ↓reduceIte]
              have huWp' : u ∈ G.zielonkaWin p A' := by change u ∈ Wp'; rwa [hWp'Eq]
              have hstep := hσp'.2.1 u huWp' ho
              have hmemA' : σp' u ∈ A' := by rw [← hWp'Eq]; exact hstep.1
              exact ⟨(Finset.mem_sdiff.mp hmemA').1, hstep.2⟩
            · by_cases hU : u ∈ U
              · simp only [σp, hA', hU, ↓reduceIte]
                exact hσU u hu
              · simp only [σp, hA', hU, ↓reduceIte]
                have huAttr : u ∈ attrU := by
                  by_contra hna; exact hA' (Finset.mem_sdiff.mpr ⟨hu, hna⟩)
                have huDiff : u ∈ attrU \ (U ∩ A) :=
                  Finset.mem_sdiff.mpr ⟨huAttr, fun h => hU (Finset.mem_inter.mp h).1⟩
                have hstep := hAttrOwn u huDiff ho
                exact ⟨G.attr_subset p A U hstep.1, hstep.2.1⟩
          · intro u _ _ v hv _; exact hv
          · intro ρ hPlay _ hConf
            by_cases hInfU : ∀ t, ∃ t' ≥ t, ρ t' ∈ U
            · refine ⟨d, rfl, ?_, 0, fun t _ => G.minPrio_le A hAne (hPlay.1 t)⟩
              intro t
              obtain ⟨t', ht', hu'⟩ := hInfU t
              exact ⟨t', ht', (Finset.mem_filter.mp hu').2⟩
            · push Not at hInfU
              obtain ⟨T₀, hT₀⟩ := hInfU
              have hNotAttr : ∀ t ≥ T₀, ρ t ∉ attrU := by
                intro t ht hInAttr
                have hConfAttr : G.Conforms p (fun u =>
                    if u ∈ attrU \ (U ∩ A) then σattr u else σp u) ρ := by
                  intro k ho
                  have hc := hConf k ho
                  by_cases hdiff : ρ k ∈ attrU \ (U ∩ A)
                  · simp only [hdiff, ↓reduceIte]
                    rw [hc]
                    have hna : ρ k ∉ A' := fun h =>
                      (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hdiff).1
                    have hnu : ρ k ∉ U := fun h =>
                      (Finset.mem_sdiff.mp hdiff).2 (Finset.mem_inter.mpr ⟨h, hUSub h⟩)
                    simp [σp, hna, hnu]
                  · simp only [hdiff, ↓reduceIte]; exact hc
                have hOwn' : ∀ u ∈ attrU \ (U ∩ A), G.owner u = p →
                    (if u ∈ attrU \ (U ∩ A) then σattr u else σp u) ∈ attrU ∧
                    G.edge u (if u ∈ attrU \ (U ∩ A) then σattr u else σp u) = true ∧
                    rank (if u ∈ attrU \ (U ∩ A) then σattr u else σp u) < rank u := by
                  intro u hu ho; simp only [hu, ↓reduceIte]; exact hAttrOwn u hu ho
                obtain ⟨t₁, ht₁, hhit⟩ :=
                  G.attr_reach hOwn' hAttrOpp hPlay hConfAttr hInAttr
                exact hT₀ t₁ (ht.trans ht₁) (Finset.mem_inter.mp hhit).1
              let ρ' : ℕ → Fin G.numVerts := fun k => ρ (k + T₀)
              have hPlay' : G.IsPlay A' ρ' := by
                refine ⟨fun k => Finset.mem_sdiff.mpr ⟨hPlay.1 (k + T₀), hNotAttr _ (by omega)⟩,
                  fun k => by
                    change G.edge (ρ (k + T₀)) (ρ (k + 1 + T₀)) = true
                    rw [show k + 1 + T₀ = k + T₀ + 1 by omega]
                    exact hPlay.2 (k + T₀)⟩
              have hConf' : G.Conforms p σp' ρ' := by
                intro k ho
                have hc := hConf (k + T₀) ho
                have hmemA' : ρ (k + T₀) ∈ A' := hPlay'.1 k
                change ρ (k + 1 + T₀) = σp' (ρ (k + T₀))
                rw [show k + 1 + T₀ = k + T₀ + 1 by omega]
                simpa [σp, hmemA'] using hc
              have h0' : ρ' 0 ∈ G.zielonkaWin p A' := by
                change ρ' 0 ∈ Wp'; rw [hWp'Eq]; exact hPlay'.1 0
              have hWin' : G.PlayerWins p ρ' :=
                hσp'.2.2.2 ρ' hPlay' h0' hConf'
              exact (G.playerWins_shift_iff p ρ T₀).mp hWin'
        · rw [hWinOpp]
          exact ⟨id, posWinning_empty G (!p) A⟩
      · -- Case 2: Opponent has a nonempty winning region `Wopp'` in `A'`.
        have hWoppSubA' : Wopp' ⊆ A' := G.zielonkaWin_subset (!p) A'
        have hWoppSubA : Wopp' ⊆ A := hWoppSubA'.trans Finset.sdiff_subset
        have hWoppNe : Wopp'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
        let B := G.attr (!p) A Wopp'
        let A'' := A \ B
        have hcard'' : A''.card < n := by
          rw [← hcard]; exact card_sdiff_attr_lt G (!p) hWoppSubA hWoppNe
        have hArena'' : G.IsArena A'' := G.isArena_sdiff_attr (!p) hArena Wopp'
        have hIH'' := ih A''.card hcard'' A'' rfl hArena''
        have hPair'' : ∀ q : Bool,
            (∃ σ, G.PosWinning q A'' (G.zielonkaWin q A'') σ) := by
          intro q; cases q
          · exact hIH''.1
          · exact hIH''.2
        obtain ⟨σp'', hσp''⟩ := hPair'' p
        obtain ⟨σopp'', hσopp''⟩ := hPair'' (!p)
        let Wp'' := G.zielonkaWin p A''
        let Wopp'' := G.zielonkaWin (!p) A''
        simp only [hEmpty, ↓reduceIte] at hUnfold
        have hWinP : G.zielonkaWin p A = Wp'' := by
          have hBsub : B ⊆ A := G.attr_subset (!p) A Wopp'
          cases hp : p
          · simp only [ParityGame.zielonkaWin, Wp'', A'', B, Wopp', hp, Bool.false_eq_true,
              ↓reduceIte, Bool.not_false] at hUnfold ⊢
            exact hUnfold
          · simp only [ParityGame.zielonkaWin, Wp'', A'', B, Wopp', hp, ↓reduceIte,
              Bool.not_true] at hUnfold ⊢
            rw [hUnfold]
            ext u
            simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
            tauto
        have hWinOpp : G.zielonkaWin (!p) A = Wopp'' ∪ B := by
          rw [G.zielonkaWin_not, hWinP]
          have hBsub : B ⊆ A := G.attr_subset (!p) A Wopp'
          have hWp''Sub : Wp'' ⊆ A'' := G.zielonkaWin_subset p A''
          have hWopp''Eq : Wopp'' = A'' \ Wp'' := G.zielonkaWin_not p A''
          rw [hWopp''Eq]
          ext u
          simp only [A'', Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨huA, huNot⟩
            by_cases huB : u ∈ B
            · exact Or.inr huB
            · exact Or.inl ⟨⟨huA, huB⟩, huNot⟩
          · rintro (⟨⟨huA, _⟩, huNot⟩ | huB)
            · exact ⟨huA, huNot⟩
            · exact ⟨hBsub huB, fun h => (Finset.mem_sdiff.mp (hWp''Sub h)).2 huB⟩
        apply hFromP
        · -- Subproof (2a): `p` wins `Wp''` in `A` with `σp''`.
          rw [hWinP]
          have hWp''Sub : Wp'' ⊆ A'' := hσp''.1
          have hOwn : ∀ u ∈ Wp'', G.owner u = p → σp'' u ∈ Wp'' ∧ G.edge u (σp'' u) = true :=
            hσp''.2.1
          have hOpp : ∀ u ∈ Wp'', G.owner u ≠ p → ∀ v ∈ A, G.edge u v = true → v ∈ Wp'' := by
            intro u hu ho v hvA he
            have hoNot : G.owner u = !p := eq_not_of_ne_bool ho
            have hvA'' : v ∈ A'' := G.trap_sdiff_attr_owner (!p) A Wopp' (hWp''Sub hu) hoNot hvA he
            exact hσp''.2.2.1 u hu ho v hvA'' he
          refine ⟨σp'', hWp''Sub.trans Finset.sdiff_subset, hOwn, hOpp, fun ρ hPlay h0 hConf => ?_⟩
          have hInWp'' : ∀ t, ρ t ∈ Wp'' := by
            intro t; induction t with
            | zero => exact h0
            | succ t iht =>
              by_cases ho : G.owner (ρ t) = p
              · rw [hConf t ho]; exact (hOwn _ iht ho).1
              · exact hOpp _ iht ho _ (hPlay.1 (t + 1)) (hPlay.2 t)
          have hPlay'' : G.IsPlay A'' ρ := ⟨fun t => hWp''Sub (hInWp'' t), hPlay.2⟩
          exact hσp''.2.2.2 ρ hPlay'' h0 hConf
        · -- Subproof (2b): `!p` wins `Wopp'' ∪ B` in `A`.
          rw [hWinOpp]
          obtain ⟨σattrB, rankB, hAttrBOwn, hAttrBOpp⟩ := G.exists_attr_strat (!p) A Wopp'
          let σopp : Fin G.numVerts → Fin G.numVerts := fun u =>
            if u ∈ Wopp'' then σopp'' u
            else if u ∈ Wopp' then σopp' u
            else σattrB u
          have hBsub : B ⊆ A := G.attr_subset (!p) A Wopp'
          have hWopp'SubB : Wopp' ⊆ B := G.subset_attr (!p) hWoppSubA
          have hWopp''DisjB : ∀ u ∈ Wopp'', u ∉ B :=
            fun u hu => (Finset.mem_sdiff.mp (hσopp''.1 hu)).2
          have hTrapWopp' : ∀ u ∈ Wopp', G.owner u ≠ !p →
              ∀ v ∈ A, G.edge u v = true → v ∈ Wopp' := by
            intro u hu ho v hvA he
            have hoP : G.owner u = p := by simpa only [Bool.not_not] using eq_not_of_ne_bool ho
            have hvA' : v ∈ A' :=
              G.trap_sdiff_attr_owner p A U (hWoppSubA' hu) hoP hvA he
            exact hσopp'.2.2.1 u hu ho v hvA' he
          have hOwn : ∀ u ∈ Wopp'' ∪ B, G.owner u = !p →
              σopp u ∈ Wopp'' ∪ B ∧ G.edge u (σopp u) = true := by
            intro u hu ho
            by_cases h1 : u ∈ Wopp''
            · simp only [σopp, h1, ↓reduceIte]
              have hst := hσopp''.2.1 u h1 ho
              exact ⟨Finset.mem_union_left _ hst.1, hst.2⟩
            · have huB : u ∈ B := by
                rcases Finset.mem_union.mp hu with h | h
                · exact (h1 h).elim
                · exact h
              by_cases h2 : u ∈ Wopp'
              · simp only [σopp, h1, h2, ↓reduceIte]
                have hst := hσopp'.2.1 u h2 ho
                exact ⟨Finset.mem_union_right _ (hWopp'SubB hst.1), hst.2⟩
              · simp only [σopp, h1, h2, ↓reduceIte]
                have hdiff : u ∈ B \ (Wopp' ∩ A) :=
                  Finset.mem_sdiff.mpr ⟨huB, fun h => h2 (Finset.mem_inter.mp h).1⟩
                have hst := hAttrBOwn u hdiff ho
                exact ⟨Finset.mem_union_right _ hst.1, hst.2.1⟩
          have hOpp : ∀ u ∈ Wopp'' ∪ B, G.owner u ≠ !p →
              ∀ v ∈ A, G.edge u v = true → v ∈ Wopp'' ∪ B := by
            intro u hu ho v hvA he
            by_cases h1 : u ∈ Wopp''
            · by_cases hvB : v ∈ B
              · exact Finset.mem_union_right _ hvB
              · have hvA'' : v ∈ A'' := Finset.mem_sdiff.mpr ⟨hvA, hvB⟩
                exact Finset.mem_union_left _ (hσopp''.2.2.1 u h1 ho v hvA'' he)
            · have huB : u ∈ B := by
                rcases Finset.mem_union.mp hu with h | h
                · exact (h1 h).elim
                · exact h
              by_cases h2 : u ∈ Wopp'
              · exact Finset.mem_union_right _ (hWopp'SubB (hTrapWopp' u h2 ho v hvA he))
              · have hdiff : u ∈ B \ (Wopp' ∩ A) :=
                  Finset.mem_sdiff.mpr ⟨huB, fun h => h2 (Finset.mem_inter.mp h).1⟩
                exact Finset.mem_union_right _ (hAttrBOpp u hdiff ho v hvA he).1
          refine ⟨σopp, Finset.union_subset (hσopp''.1.trans Finset.sdiff_subset) hBsub,
            hOwn, hOpp, fun ρ hPlay h0 hConf => ?_⟩
          have hInUnion : ∀ t, ρ t ∈ Wopp'' ∪ B := by
            intro t; induction t with
            | zero => exact h0
            | succ t iht =>
              by_cases ho : G.owner (ρ t) = !p
              · rw [hConf t ho]; exact (hOwn _ iht ho).1
              · exact hOpp _ iht ho _ (hPlay.1 (t + 1)) (hPlay.2 t)
          by_cases hHitB : ∃ t₀, ρ t₀ ∈ B
          · obtain ⟨t₀, ht₀⟩ := hHitB
            have hConfB : G.Conforms (!p) (fun u =>
                if u ∈ B \ (Wopp' ∩ A) then σattrB u else σopp u) ρ := by
              intro k ho
              have hc := hConf k ho
              by_cases hdiff : ρ k ∈ B \ (Wopp' ∩ A)
              · simp only [hdiff, ↓reduceIte]
                rw [hc]
                have hnot1 : ρ k ∉ Wopp'' := hWopp''DisjB _
                  |> fun hf h => hf h (Finset.mem_sdiff.mp hdiff).1
                have hnot2 : ρ k ∉ Wopp' := fun h =>
                  (Finset.mem_sdiff.mp hdiff).2 (Finset.mem_inter.mpr ⟨h, hWoppSubA h⟩)
                simp [σopp, hnot1, hnot2]
              · simp only [hdiff, ↓reduceIte]; exact hc
            have hAttrBOwn' : ∀ u ∈ B \ (Wopp' ∩ A), G.owner u = !p →
                (if u ∈ B \ (Wopp' ∩ A) then σattrB u else σopp u) ∈ B ∧
                G.edge u (if u ∈ B \ (Wopp' ∩ A) then σattrB u else σopp u) = true ∧
                rankB (if u ∈ B \ (Wopp' ∩ A) then σattrB u else σopp u) < rankB u := by
              intro u hu ho; simp only [hu, ↓reduceIte]; exact hAttrBOwn u hu ho
            obtain ⟨t₁, _, hhit⟩ :=
              G.attr_reach hAttrBOwn' hAttrBOpp hPlay hConfB ht₀
            have ht₁Wopp' : ρ t₁ ∈ Wopp' := (Finset.mem_inter.mp hhit).1
            have hStayWopp' : ∀ k, ρ (k + t₁) ∈ Wopp' := by
              intro k; induction k with
              | zero => simpa using ht₁Wopp'
              | succ k ihk =>
                have hnot1 : ρ (k + t₁) ∉ Wopp'' :=
                  fun h => hWopp''DisjB _ h (hWopp'SubB ihk)
                by_cases ho : G.owner (ρ (k + t₁)) = !p
                · have hc := hConf (k + t₁) ho
                  simp only [σopp, hnot1, ihk, ↓reduceIte] at hc
                  rw [Nat.succ_add, hc]
                  exact (hσopp'.2.1 _ ihk ho).1
                · rw [Nat.succ_add]
                  exact hTrapWopp' _ ihk ho _ (hPlay.1 (k + t₁ + 1)) (hPlay.2 (k + t₁))
            let ρ' : ℕ → Fin G.numVerts := fun k => ρ (k + t₁)
            have hPlay' : G.IsPlay A' ρ' :=
              ⟨fun k => hWoppSubA' (hStayWopp' k), fun k => by
                change G.edge (ρ (k + t₁)) (ρ (k + 1 + t₁)) = true
                rw [show k + 1 + t₁ = k + t₁ + 1 by omega]
                exact hPlay.2 (k + t₁)⟩
            have hConf' : G.Conforms (!p) σopp' ρ' := by
              intro k ho
              have hc := hConf (k + t₁) ho
              have hnot1 : ρ (k + t₁) ∉ Wopp'' :=
                fun h => hWopp''DisjB _ h (hWopp'SubB (hStayWopp' k))
              change ρ (k + 1 + t₁) = σopp' (ρ (k + t₁))
              rw [show k + 1 + t₁ = k + t₁ + 1 by omega]
              simpa [σopp, hnot1, hStayWopp' k] using hc
            have hWin' : G.PlayerWins (!p) ρ' :=
              hσopp'.2.2.2 ρ' hPlay' (by simpa [ρ'] using ht₁Wopp') hConf'
            exact (G.playerWins_shift_iff (!p) ρ t₁).mp hWin'
          · push Not at hHitB
            have hInWopp'' : ∀ t, ρ t ∈ Wopp'' := fun t => by
              rcases Finset.mem_union.mp (hInUnion t) with h | h
              · exact h
              · exact (hHitB t h).elim
            have hPlay'' : G.IsPlay A'' ρ := ⟨fun t => hσopp''.1 (hInWopp'' t), hPlay.2⟩
            have hConf'' : G.Conforms (!p) σopp'' ρ := by
              intro t ho
              have hc := hConf t ho
              simpa [σopp, hInWopp'' t] using hc
            exact hσopp''.2.2.2 ρ hPlay'' (hInWopp'' 0) hConf''
    · have hEmptyA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
      subst hEmptyA
      have hz : G.zielonkaWin0 ∅ = ∅ := by
        dsimp only [ParityGame.zielonkaWin0]
        rw [zielonkaWin0Sub]
        simp
      rw [hz, Finset.sdiff_empty]
      exact ⟨⟨id, posWinning_empty G false ∅⟩, ⟨id, posWinning_empty G true ∅⟩⟩

end

end Papers.arxiv_2307_05076
