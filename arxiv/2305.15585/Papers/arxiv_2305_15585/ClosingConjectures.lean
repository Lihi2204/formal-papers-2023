module

/- Source paper attribution (adapted work):
Authors: António Girão, Kevin Hendrey, Freddie Illingworth, Florian Lehner, Lukas Michel,
Michael Savery, Raphael Steiner.
Title: Chromatic number is not tournament-local.
Source: arXiv:2305.15585v2 (arXiv20231204.tex), https://arxiv.org/abs/2305.15585v2,
DOI https://doi.org/10.1016/j.jctb.2024.04.005.
Copyright © 2023–2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode;
see Section 5 for disclaimer of warranties).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the authors or licensor is implied. -/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Probability.Combinatorics.ExtremalGraph.Tournament

/-!
# Closing Open Question and Conjectures on Tournament-Local Graph Parameters

This module formalizes the closing open question and three open conjectures from Girão, Hendrey,
Illingworth, Lehner, Michel, Savery, and Steiner's *Chromatic number is not tournament-local*
(`arXiv:2305.15585v2`, `arXiv20231204.tex`), together with their universe-polymorphic finite-type
equivalences, structural reductions, unconditional base cases, and concrete witnesses:

1. **Out-neighborhood degeneracy question**: `Papers.arxiv_2305_15585.TournamentLocalDegeneracyAt`
   and `Papers.arxiv_2305_15585.TournamentLocalDegeneracyQuestion` ask whether sufficiently large
   chromatic number forces an out-neighborhood of degeneracy at least `d` in every tournament on the
   same vertex set. We establish the integer-quantified equivalence
   `Papers.arxiv_2305_15585.tournamentLocalDegeneracyQuestion_iff_forall_int`, the
   universe-polymorphic finite-type equivalence
   `Papers.arxiv_2305_15585.tournamentLocalDegeneracyAt_iff_forall_fintype`, antitonicity in `d`,
   and the unconditional base cases `d = 0` (`χ = 1`) and `d = 1` (`χ = 4`).
2. **Cycle-forcing conjecture**: `Papers.arxiv_2305_15585.TournamentLocalCycleConjecture`
   conjectures that sufficiently large chromatic number forces a non-acyclic out-neighborhood in
   every tournament on the same vertex set. We prove its finite-type equivalence and its exact
   equivalence with the `d = 2` instance of the degeneracy question
   (`Papers.arxiv_2305_15585.tournamentLocalCycleConjecture_iff_degeneracy_two`).
3. **Random-tournament chromatic-number conjecture**:
   `Papers.arxiv_2305_15585.RandomTournamentLocalChromaticAt` and
   `Papers.arxiv_2305_15585.RandomTournamentLocalChromaticConjecture` conjecture that for every
   `k ≥ 1`, a uniformly random tournament on `Fin N` asymptotically almost surely has the property
   that every graph of sufficiently large chromatic number on `Fin N` has an out-neighborhood of
   chromatic number at least `k`. We prove antitonicity in `k` and the unconditional base cases
   `k = 1` (`χ = 2`) and `k = 2` (`χ = 4`), where the event holds deterministically for every
   tournament.
4. **Sublogarithmic chromatic-threshold conjecture**:
   `Papers.arxiv_2305_15585.SublogarithmicTournamentLocalChromaticConjecture` conjectures the
   existence of `f(N) = o(log N)` such that every `N`-vertex graph with chromatic number at least
   `f(N)` and every tournament on the same vertex set admit an out-neighborhood of chromatic number
   at least `3`, together with its universe-polymorphic finite-type, asymptotic `Filter.atTop`, and
   `ℕ`-valued threshold equivalences.
5. **Concrete witnesses**: explicit computations on `⊤ : SimpleGraph (Fin 4)` with
   `Digraph.ofLinearOrder`, on `⊤ : SimpleGraph (Fin 3)` with `Digraph.cycTournamentFinThree`, and
   on `⊤ : SimpleGraph (Fin 4)` with a balanced-outdegree tournament, illustrating the boundary
   between acyclic/low-degeneracy and cyclic/high-degeneracy out-neighborhoods.

## Main declarations

- `Papers.arxiv_2305_15585.TournamentLocalDegeneracyAt`,
  `Papers.arxiv_2305_15585.TournamentLocalDegeneracyQuestion`,
  `Papers.arxiv_2305_15585.tournamentLocalDegeneracyQuestion_iff_forall_int`,
  `Papers.arxiv_2305_15585.tournamentLocalDegeneracyAt_iff_forall_fintype`,
  `Papers.arxiv_2305_15585.TournamentLocalDegeneracyAt.anti`,
  `Papers.arxiv_2305_15585.tournamentLocalDegeneracyAt_zero`,
  `Papers.arxiv_2305_15585.tournamentLocalDegeneracyAt_one`
- `Papers.arxiv_2305_15585.TournamentLocalCycleConjecture`,
  `Papers.arxiv_2305_15585.tournamentLocalCycleConjecture_iff_forall_fintype`,
  `Papers.arxiv_2305_15585.tournamentLocalCycleConjecture_iff_degeneracy_two`,
  `Papers.arxiv_2305_15585.tournamentLocalCycleConjecture_of_degeneracyQuestion`
- `Papers.arxiv_2305_15585.RandomTournamentLocalChromaticAt`,
  `Papers.arxiv_2305_15585.RandomTournamentLocalChromaticConjecture`,
  `Papers.arxiv_2305_15585.RandomTournamentLocalChromaticAt.anti`,
  `Papers.arxiv_2305_15585.randomTournamentLocalChromaticAt_one`,
  `Papers.arxiv_2305_15585.randomTournamentLocalChromaticAt_two`
- `Papers.arxiv_2305_15585.SublogarithmicTournamentLocalChromaticConjecture`,
  `Papers.arxiv_2305_15585.sublogarithmicTournamentLocalChromaticConjecture_iff_forall_fintype`,
  `Papers.arxiv_2305_15585.sublogarithmicTournamentLocalChromaticConjecture_iff_eventually`,
  `Papers.arxiv_2305_15585.sublogarithmicTournamentLocalChromaticConjecture_iff_nat`
- `Papers.arxiv_2305_15585.induce_outNeighborSet_top_fin_four_ofLinearOrder_zero`,
  `Papers.arxiv_2305_15585.induce_outNeighborSet_top_fin_three_cycTournamentFinThree`,
  `Papers.arxiv_2305_15585.exists_isTournament_top_fin_four_forall_outNeighborSet_isAcyclic`

## Source correspondence

Corresponds to `arXiv20231204.tex`, Section 5 (Closing remarks,
lines 257–282), with the base-case `3`-coloring argument from the first remark after
`\label{thm:countex}`:

- Closing remarks open question on out-neighborhood degeneracy:
  `Papers.arxiv_2305_15585.TournamentLocalDegeneracyAt`,
  `Papers.arxiv_2305_15585.TournamentLocalDegeneracyQuestion`,
  `Papers.arxiv_2305_15585.tournamentLocalDegeneracyQuestion_iff_forall_int`,
  `Papers.arxiv_2305_15585.tournamentLocalDegeneracyAt_iff_forall_fintype`,
  `Papers.arxiv_2305_15585.tournamentLocalDegeneracyAt_zero`,
  `Papers.arxiv_2305_15585.tournamentLocalDegeneracyAt_one`.
- Closing remarks cycle conjecture and `d = 2` remark:
  `Papers.arxiv_2305_15585.TournamentLocalCycleConjecture`,
  `Papers.arxiv_2305_15585.tournamentLocalCycleConjecture_iff_forall_fintype`,
  `Papers.arxiv_2305_15585.tournamentLocalCycleConjecture_iff_degeneracy_two`.
- Closing remarks random-tournament conjecture (noting line 274 prints `$G[N^+_T(v)] \ge k$` where
  `$\chi(G[N^+_T(v)]) \ge k$` is intended):
  `Papers.arxiv_2305_15585.RandomTournamentLocalChromaticAt`,
  `Papers.arxiv_2305_15585.RandomTournamentLocalChromaticConjecture`,
  `Papers.arxiv_2305_15585.randomTournamentLocalChromaticAt_one`,
  `Papers.arxiv_2305_15585.randomTournamentLocalChromaticAt_two`.
- Closing remarks sublogarithmic-threshold conjecture `f(N) = o(log N)`:
  `Papers.arxiv_2305_15585.SublogarithmicTournamentLocalChromaticConjecture`,
  `Papers.arxiv_2305_15585.sublogarithmicTournamentLocalChromaticConjecture_iff_forall_fintype`,
  `Papers.arxiv_2305_15585.sublogarithmicTournamentLocalChromaticConjecture_iff_eventually`,
  `Papers.arxiv_2305_15585.sublogarithmicTournamentLocalChromaticConjecture_iff_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_15585

open SimpleGraph
open scoped Asymptotics

section PrivateHelpers

/-- Pull back a digraph `T` on `V` along a bijection `e : W ≃ V`. -/
private def comapDigraph {V W : Type*} (e : W ≃ V) (T : Digraph V) : Digraph W where
  Adj u v := T.Adj (e u) (e v)

/-- Canonical digraph isomorphism between `comapDigraph e T` and `T`. -/
private def comapDigraphIso {V W : Type*} (e : W ≃ V) (T : Digraph V) :
    (comapDigraph e T).Iso T where
  toEquiv := e
  map_rel_iff' := Iff.rfl

/-- Canonical graph isomorphism between `G.comap e` and `G`. -/
private def comapGraphIso {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) :
    G.comap e ≃g G where
  toEquiv := e
  map_rel_iff' := Iff.rfl

/-- Graph isomorphism identifying the induced out-neighborhood of `v` in `(G.comap e,
comapDigraph e T)` with that of `e v` in `(G, T)`. -/
private def induceOutNeighborSetIso {V W : Type*} (e : W ≃ V) (G : SimpleGraph V)
    (T : Digraph V) (v : W) :
    (G.comap e).induce ((comapDigraph e T).outNeighborSet v) ≃g
      G.induce (T.outNeighborSet (e v)) where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by
    change T.Adj (e v) (e (e.symm y.1))
    rw [e.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := Iff.rfl

/-- If `G.Adj x y` and `T.Adj x y` in a tournament `T` whose every out-neighborhood induces an
edgeless subgraph of `G`, then `G` is `3`-colorable: color `N⁺_T(x)` with `0`,
`N⁺_T(y) \ N⁺_T(x)` with `1`, and the unique remaining vertex `x` with `2`. -/
private lemma colorable_three_of_adj_of_forall_induce_outNeighborSet_eq_bot {V : Type*}
    {G : SimpleGraph V} {T : Digraph V} (hT : T.IsTournament)
    (hbot : ∀ v : V, G.induce (T.outNeighborSet v) = ⊥) {x y : V}
    (hxy : G.Adj x y) (hTxy : T.Adj x y) : G.Colorable 3 := by
  classical
  have hno_edge : ∀ (v : V) {a b : V}, T.Adj v a → T.Adj v b → ¬ G.Adj a b := by
    intro v a b hva hvb hab
    have hind : (G.induce (T.outNeighborSet v)).Adj ⟨a, hva⟩ ⟨b, hvb⟩ := hab
    rw [hbot v] at hind
    exact hind
  have hrem : ∀ z : V, ¬ T.Adj x z → ¬ T.Adj y z → z = x := by
    intro z hxz hyz
    by_contra hzx
    have hzy : z ≠ y := fun heq ↦ hxz (heq ▸ hTxy)
    have hTzx : T.Adj z x := (hT.adj_iff_not_adj hzx).mpr hxz
    have hTzy : T.Adj z y := (hT.adj_iff_not_adj hzy).mpr hyz
    exact hno_edge z hTzx hTzy hxy
  refine ⟨Coloring.mk
    (fun z : V ↦ if T.Adj x z then (0 : Fin 3) else if T.Adj y z then 1 else 2) ?_⟩
  intro u v huv hcol
  by_cases hxu : T.Adj x u <;> by_cases hxv : T.Adj x v
  · exact hno_edge x hxu hxv huv
  · by_cases hyv : T.Adj y v <;> simp [hxu, hxv, hyv] at hcol
  · by_cases hyu : T.Adj y u <;> simp [hxu, hxv, hyu] at hcol
  · by_cases hyu : T.Adj y u <;> by_cases hyv : T.Adj y v
    · exact hno_edge y hyu hyv huv
    · simp [hxu, hxv, hyu, hyv] at hcol
    · simp [hxu, hxv, hyu, hyv] at hcol
    · have hu : u = x := hrem u hxu hyu
      have hv : v = x := hrem v hxv hyv
      exact huv.ne (hu.trans hv.symm)

/-- If every out-neighborhood of a tournament `T` induces an edgeless subgraph of `G`, then `G` is
`3`-colorable. -/
private lemma colorable_three_of_forall_induce_outNeighborSet_eq_bot {V : Type*}
    {G : SimpleGraph V} {T : Digraph V} (hT : T.IsTournament)
    (hbot : ∀ v : V, G.induce (T.outNeighborSet v) = ⊥) : G.Colorable 3 := by
  by_cases hG : G = ⊥
  · rw [hG]
    exact ⟨Coloring.mk (fun _ ↦ (0 : Fin 3)) fun h ↦ h.elim⟩
  · obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.mp hG
    rcases hT.adj_or_adj hxy.ne with hTxy | hTyx
    · exact colorable_three_of_adj_of_forall_induce_outNeighborSet_eq_bot hT hbot hxy hTxy
    · exact colorable_three_of_adj_of_forall_induce_outNeighborSet_eq_bot hT hbot hxy.symm hTyx

/-- Every graph with chromatic number at least `4` and every tournament on the same vertex set
possess a vertex whose out-neighborhood induces a non-edgeless subgraph. -/
private lemma exists_induce_outNeighborSet_ne_bot_of_four_le_chromaticNumber {V : Type*}
    {G : SimpleGraph V} {T : Digraph V} (hχ : (4 : ℕ∞) ≤ G.chromaticNumber)
    (hT : T.IsTournament) : ∃ v : V, G.induce (T.outNeighborSet v) ≠ ⊥ := by
  by_contra h
  push Not at h
  have hle : G.chromaticNumber ≤ (3 : ℕ∞) :=
    (colorable_three_of_forall_induce_outNeighborSet_eq_bot hT h).chromaticNumber_le
  exact absurd (hχ.trans hle) (by decide)

/-- If an event `E` on `Digraph (Fin N)` contains every tournament on `Fin N`, then it has
probability `1` under `Digraph.uniformTournamentMeasure (Fin N)`. -/
private lemma uniformTournamentMeasure_real_eq_one_of_forall_isTournament {N : ℕ}
    {E : Set (Digraph (Fin N))} (hE : ∀ T : Digraph (Fin N), T.IsTournament → T ∈ E) :
    (Digraph.uniformTournamentMeasure (Fin N)).real E = 1 := by
  have _ : Finite (Digraph (Fin N)) :=
    Finite.of_injective (fun D : Digraph (Fin N) ↦ D.Adj) fun _ _ h ↦ Digraph.ext h
  have hs_fin : ({T : Digraph (Fin N) | T.IsTournament} : Set (Digraph (Fin N))).Finite :=
    Set.toFinite _
  have hs_ne : ({T : Digraph (Fin N) | T.IsTournament} : Set (Digraph (Fin N))).Nonempty :=
    ⟨Digraph.ofLinearOrder inferInstance, Digraph.isTournament_ofLinearOrder _⟩
  rw [MeasureTheory.measureReal_def, Digraph.uniformTournamentMeasure_def,
    ProbabilityTheory.uniformOn_eq_one_of hs_fin hs_ne hE, ENNReal.toReal_one]

/-- On a finite vertex type, casting `G.chromaticNumber.toNat` back to `ℕ∞` recovers
`G.chromaticNumber`. -/
private lemma natCast_chromaticNumber_toNat {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber := by
  cases nonempty_fintype V
  exact ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card)

end PrivateHelpers

/-! ### 1. Open Question on Out-Neighborhood Degeneracy -/

section DegeneracyQuestion

/-- The `d`-level instance of the tournament-local degeneracy question: there exists a chromatic
threshold `χ` such that for every finite graph `G` on `Fin N` with `χ ≤ G.chromaticNumber` and
every tournament `T` on `Fin N`, some vertex `v` has out-neighborhood subgraph of degeneracy at
least `d`. -/
@[expose] def TournamentLocalDegeneracyAt (d : ℕ) : Prop :=
  ∃ χ : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
    (χ : ℕ∞) ≤ G.chromaticNumber → T.IsTournament →
      ∃ v : Fin N, d ≤ (G.induce (T.outNeighborSet v)).degeneracy

/-- Definitional expansion of `Papers.arxiv_2305_15585.TournamentLocalDegeneracyAt`. -/
theorem tournamentLocalDegeneracyAt_def (d : ℕ) :
    TournamentLocalDegeneracyAt d =
      ∃ χ : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
        (χ : ℕ∞) ≤ G.chromaticNumber → T.IsTournament →
          ∃ v : Fin N, d ≤ (G.induce (T.outNeighborSet v)).degeneracy := rfl

/-- The open question asking whether sufficiently large chromatic number forces an
out-neighborhood of arbitrarily large degeneracy in every tournament on the same vertex set. -/
@[expose] def TournamentLocalDegeneracyQuestion : Prop :=
  ∀ d : ℕ, TournamentLocalDegeneracyAt d

/-- Definitional expansion of `Papers.arxiv_2305_15585.TournamentLocalDegeneracyQuestion`. -/
theorem tournamentLocalDegeneracyQuestion_def :
    TournamentLocalDegeneracyQuestion = ∀ d : ℕ, TournamentLocalDegeneracyAt d := rfl

/-- Equivalence of `Papers.arxiv_2305_15585.TournamentLocalDegeneracyQuestion` with the
formulation quantifying over all integers `d : ℤ` and integer chromatic thresholds `χ : ℤ`. -/
theorem tournamentLocalDegeneracyQuestion_iff_forall_int :
    TournamentLocalDegeneracyQuestion ↔
      ∀ d : ℤ, ∃ χ : ℤ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
        χ ≤ (G.chromaticNumber.toNat : ℤ) → T.IsTournament →
          ∃ v : Fin N, d ≤ ((G.induce (T.outNeighborSet v)).degeneracy : ℤ) := by
  constructor
  · intro h d
    obtain ⟨χ₀, hχ₀⟩ := h d.toNat
    refine ⟨max (χ₀ : ℤ) 1, fun N G T hG hT ↦ ?_⟩
    have hχ : (χ₀ : ℕ∞) ≤ G.chromaticNumber := by
      rw [← natCast_chromaticNumber_toNat G, Nat.cast_le]; omega
    obtain ⟨v, hv⟩ := hχ₀ N G T hχ hT
    exact ⟨v, by omega⟩
  · intro h d
    obtain ⟨χ, hχ⟩ := h d
    refine ⟨χ.toNat, fun N G T hG hT ↦ ?_⟩
    rw [← natCast_chromaticNumber_toNat G, Nat.cast_le] at hG
    obtain ⟨v, hv⟩ := hχ N G T (by omega) hT
    exact ⟨v, Int.ofNat_le.mp hv⟩

/-- Universe-polymorphic equivalence between `Papers.arxiv_2305_15585.TournamentLocalDegeneracyAt`
formulated on `Fin N` and formulated over arbitrary finite vertex types `V : Type u`. -/
theorem tournamentLocalDegeneracyAt_iff_forall_fintype.{u} {d : ℕ} :
    TournamentLocalDegeneracyAt d ↔
      ∃ χ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (T : Digraph V),
        (χ : ℕ∞) ≤ G.chromaticNumber → T.IsTournament →
          ∃ v : V, d ≤ (G.induce (T.outNeighborSet v)).degeneracy := by
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, fun V _ G T hG hT ↦ ?_⟩
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    have hG' : (χ : ℕ∞) ≤ (G.comap e).chromaticNumber := by
      rwa [chromaticNumber_congr (comapGraphIso e G)]
    have hT' : (comapDigraph e T).IsTournament := (comapDigraphIso e T).isTournament_iff.mpr hT
    obtain ⟨v, hv⟩ := hχ (Fintype.card V) (G.comap e) (comapDigraph e T) hG' hT'
    exact ⟨e v, by rwa [← (induceOutNeighborSetIso e G T v).degeneracy_eq]⟩
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, fun N G T hG hT ↦ ?_⟩
    let e : ULift.{u} (Fin N) ≃ Fin N := Equiv.ulift
    have hG' : (χ : ℕ∞) ≤ (G.comap e).chromaticNumber := by
      rwa [chromaticNumber_congr (comapGraphIso e G)]
    have hT' : (comapDigraph e T).IsTournament := (comapDigraphIso e T).isTournament_iff.mpr hT
    obtain ⟨v, hv⟩ := hχ (ULift.{u} (Fin N)) (G.comap e) (comapDigraph e T) hG' hT'
    exact ⟨e v, by rwa [← (induceOutNeighborSetIso e G T v).degeneracy_eq]⟩

/-- `Papers.arxiv_2305_15585.TournamentLocalDegeneracyAt` is antitone in the target degeneracy
`d`. -/
theorem TournamentLocalDegeneracyAt.anti {d₁ d₂ : ℕ} (h : TournamentLocalDegeneracyAt d₂)
    (hle : d₁ ≤ d₂) : TournamentLocalDegeneracyAt d₁ := by
  obtain ⟨χ, hχ⟩ := h
  exact ⟨χ, fun N G T hG hT ↦ let ⟨v, hv⟩ := hχ N G T hG hT; ⟨v, hle.trans hv⟩⟩

/-- Antitonicity of `Papers.arxiv_2305_15585.TournamentLocalDegeneracyAt` as a function of
`d : ℕ`. -/
theorem tournamentLocalDegeneracyAt_antitone : Antitone TournamentLocalDegeneracyAt :=
  fun _ _ hle h ↦ h.anti hle

/-- Unconditional `d = 0` base case of the tournament-local degeneracy question (with threshold
`χ = 1`, ensuring the vertex set is nonempty). -/
theorem tournamentLocalDegeneracyAt_zero : TournamentLocalDegeneracyAt 0 := by
  refine ⟨1, fun N G _ hG _ ↦ ?_⟩
  have hne : G.chromaticNumber ≠ 0 := by
    intro h0
    rw [h0] at hG
    exact absurd hG (by decide)
  obtain ⟨v⟩ : Nonempty (Fin N) := not_isEmpty_iff.mp (mt chromaticNumber_eq_zero_iff.mpr hne)
  exact ⟨v, Nat.zero_le _⟩

/-- Unconditional `d = 1` base case of the tournament-local degeneracy question (with sharp
threshold `χ = 4`): every graph with chromatic number at least `4` and every tournament on the same
vertex set have a vertex whose out-neighborhood contains an edge, hence has degeneracy at least
`1`. -/
theorem tournamentLocalDegeneracyAt_one : TournamentLocalDegeneracyAt 1 := by
  refine ⟨4, fun N G T hG hT ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_induce_outNeighborSet_ne_bot_of_four_le_chromaticNumber hG hT
  refine ⟨v, Nat.one_le_iff_ne_zero.mpr ?_⟩
  exact mt degeneracy_eq_zero_iff_of_finite.mp hv

end DegeneracyQuestion

/-! ### 2. Open Conjecture on Forcing a Cycle in an Out-Neighborhood -/

section CycleConjecture

/-- The open conjecture that every finite graph of sufficiently large chromatic number and every
tournament on the same vertex set admit a vertex whose out-neighborhood induces a graph containing
a cycle (i.e. not acyclic). -/
@[expose] def TournamentLocalCycleConjecture : Prop :=
  ∃ χ : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
    (χ : ℕ∞) ≤ G.chromaticNumber → T.IsTournament →
      ∃ v : Fin N, ¬ (G.induce (T.outNeighborSet v)).IsAcyclic

/-- Definitional expansion of `Papers.arxiv_2305_15585.TournamentLocalCycleConjecture`. -/
theorem tournamentLocalCycleConjecture_def :
    TournamentLocalCycleConjecture =
      ∃ χ : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
        (χ : ℕ∞) ≤ G.chromaticNumber → T.IsTournament →
          ∃ v : Fin N, ¬ (G.induce (T.outNeighborSet v)).IsAcyclic := rfl

/-- Universe-polymorphic equivalence between
`Papers.arxiv_2305_15585.TournamentLocalCycleConjecture` formulated on `Fin N` and formulated
over arbitrary finite vertex types `V : Type u`. -/
theorem tournamentLocalCycleConjecture_iff_forall_fintype.{u} :
    TournamentLocalCycleConjecture ↔
      ∃ χ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (T : Digraph V),
        (χ : ℕ∞) ≤ G.chromaticNumber → T.IsTournament →
          ∃ v : V, ¬ (G.induce (T.outNeighborSet v)).IsAcyclic := by
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, fun V _ G T hG hT ↦ ?_⟩
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    have hG' : (χ : ℕ∞) ≤ (G.comap e).chromaticNumber := by
      rwa [chromaticNumber_congr (comapGraphIso e G)]
    have hT' : (comapDigraph e T).IsTournament := (comapDigraphIso e T).isTournament_iff.mpr hT
    obtain ⟨v, hv⟩ := hχ (Fintype.card V) (G.comap e) (comapDigraph e T) hG' hT'
    exact ⟨e v, fun hacyc ↦ hv ((induceOutNeighborSetIso e G T v).isAcyclic_iff.mpr hacyc)⟩
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, fun N G T hG hT ↦ ?_⟩
    let e : ULift.{u} (Fin N) ≃ Fin N := Equiv.ulift
    have hG' : (χ : ℕ∞) ≤ (G.comap e).chromaticNumber := by
      rwa [chromaticNumber_congr (comapGraphIso e G)]
    have hT' : (comapDigraph e T).IsTournament := (comapDigraphIso e T).isTournament_iff.mpr hT
    obtain ⟨v, hv⟩ := hχ (ULift.{u} (Fin N)) (G.comap e) (comapDigraph e T) hG' hT'
    exact ⟨e v, fun hacyc ↦ hv ((induceOutNeighborSetIso e G T v).isAcyclic_iff.mpr hacyc)⟩

/-- On finite graphs, forcing a non-acyclic out-neighborhood is equivalent to the `d = 2` case of
the tournament-local degeneracy question. -/
theorem tournamentLocalCycleConjecture_iff_degeneracy_two :
    TournamentLocalCycleConjecture ↔ TournamentLocalDegeneracyAt 2 := by
  rw [tournamentLocalCycleConjecture_def, tournamentLocalDegeneracyAt_def]
  refine exists_congr fun χ ↦ forall_congr' fun N ↦ forall_congr' fun G ↦
    forall_congr' fun T ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      exists_congr fun v ↦ ?_
  rw [← degeneracy_le_one_iff_isAcyclic, not_le]
  exact Nat.lt_iff_add_one_le

/-- An affirmative answer to `Papers.arxiv_2305_15585.TournamentLocalDegeneracyQuestion` implies
`Papers.arxiv_2305_15585.TournamentLocalCycleConjecture`. -/
theorem tournamentLocalCycleConjecture_of_degeneracyQuestion
    (h : TournamentLocalDegeneracyQuestion) : TournamentLocalCycleConjecture :=
  tournamentLocalCycleConjecture_iff_degeneracy_two.mpr (h 2)

end CycleConjecture

/-! ### 3. Open Conjecture on Uniformly Random Tournaments -/

section RandomTournamentConjecture

/-- The `k`-level instance of the random-tournament chromatic-number conjecture: there exists a
threshold `χ` such that with probability tending to `1` as `N → ∞`, a uniformly random tournament
`T` on `Fin N` has the property that every graph `G` on `Fin N` with `χ ≤ G.chromaticNumber`
contains a vertex `v` whose out-neighborhood has chromatic number at least `k`. -/
@[expose] def RandomTournamentLocalChromaticAt (k : ℕ) : Prop :=
  ∃ χ : ℕ, Filter.Tendsto
    (fun N : ℕ ↦ (Digraph.uniformTournamentMeasure (Fin N)).real
      {T : Digraph (Fin N) | ∀ G : SimpleGraph (Fin N), (χ : ℕ∞) ≤ G.chromaticNumber →
        ∃ v : Fin N, (k : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber})
    Filter.atTop (nhds 1)

/-- Definitional expansion of `Papers.arxiv_2305_15585.RandomTournamentLocalChromaticAt`. -/
theorem randomTournamentLocalChromaticAt_def (k : ℕ) :
    RandomTournamentLocalChromaticAt k =
      ∃ χ : ℕ, Filter.Tendsto
        (fun N : ℕ ↦ (Digraph.uniformTournamentMeasure (Fin N)).real
          {T : Digraph (Fin N) | ∀ G : SimpleGraph (Fin N), (χ : ℕ∞) ≤ G.chromaticNumber →
            ∃ v : Fin N, (k : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber})
        Filter.atTop (nhds 1) := rfl

/-- The open conjecture that for every positive integer `k`, a uniformly random tournament
asymptotically almost surely forces an out-neighborhood of chromatic number at least `k` for all
graphs of sufficiently large chromatic number on the same vertex set. -/
@[expose] def RandomTournamentLocalChromaticConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → RandomTournamentLocalChromaticAt k

/-- Definitional expansion of
`Papers.arxiv_2305_15585.RandomTournamentLocalChromaticConjecture`. -/
theorem randomTournamentLocalChromaticConjecture_def :
    RandomTournamentLocalChromaticConjecture =
      ∀ k : ℕ, 1 ≤ k → RandomTournamentLocalChromaticAt k := rfl

/-- `Papers.arxiv_2305_15585.RandomTournamentLocalChromaticAt` is antitone in the target
chromatic number `k`. -/
theorem RandomTournamentLocalChromaticAt.anti {k₁ k₂ : ℕ}
    (h : RandomTournamentLocalChromaticAt k₂) (hle : k₁ ≤ k₂) :
    RandomTournamentLocalChromaticAt k₁ := by
  obtain ⟨χ, hχ⟩ := h
  refine ⟨χ, tendsto_of_tendsto_of_tendsto_of_le_of_le hχ tendsto_const_nhds (fun N ↦ ?_)
    (fun N ↦ (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq
      MeasureTheory.probReal_univ)⟩
  refine MeasureTheory.measureReal_mono ?_
  intro T hT G hG
  obtain ⟨v, hv⟩ := hT G hG
  exact ⟨v, (Nat.cast_le.mpr hle).trans hv⟩

/-- Antitonicity of `Papers.arxiv_2305_15585.RandomTournamentLocalChromaticAt` as a function of
`k : ℕ`. -/
theorem randomTournamentLocalChromaticAt_antitone : Antitone RandomTournamentLocalChromaticAt :=
  fun _ _ hle h ↦ h.anti hle

/-- Unconditional `k = 1` base case of the random-tournament chromatic-number conjecture (with
threshold `χ = 2`): every tournament `T` on `Fin N` and every graph with at least one edge admit a
vertex with nonempty out-neighborhood, so the event has probability `1` for every `N`. -/
theorem randomTournamentLocalChromaticAt_one : RandomTournamentLocalChromaticAt 1 := by
  refine ⟨2, tendsto_const_nhds.congr fun N ↦ Eq.symm ?_⟩
  refine uniformTournamentMeasure_real_eq_one_of_forall_isTournament fun T hT G hG ↦ ?_
  obtain ⟨u, w, huw⟩ := ne_bot_iff_exists_adj.mp (two_le_chromaticNumber_iff_ne_bot.mp hG)
  have hnonempty : ∃ v : Fin N, Nonempty (T.outNeighborSet v) := by
    rcases hT.adj_or_adj huw.ne with hTuw | hTwu
    · exact ⟨u, ⟨⟨w, hTuw⟩⟩⟩
    · exact ⟨w, ⟨⟨u, hTwu⟩⟩⟩
  obtain ⟨v, hv⟩ := hnonempty
  refine ⟨v, Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ?_)⟩
  exact mt chromaticNumber_eq_zero_iff.mp (not_isEmpty_iff.mpr hv)

/-- Unconditional `k = 2` base case of the random-tournament chromatic-number conjecture (with
sharp threshold `χ = 4`): every tournament `T` on `Fin N` and every graph with chromatic number at
least `4` admit a vertex whose out-neighborhood contains an edge (chromatic number at least `2`),
so the event has probability `1` for every `N`. -/
theorem randomTournamentLocalChromaticAt_two : RandomTournamentLocalChromaticAt 2 := by
  refine ⟨4, tendsto_const_nhds.congr fun N ↦ Eq.symm ?_⟩
  refine uniformTournamentMeasure_real_eq_one_of_forall_isTournament fun T hT G hG ↦ ?_
  obtain ⟨v, hv⟩ := exists_induce_outNeighborSet_ne_bot_of_four_le_chromaticNumber hG hT
  exact ⟨v, two_le_chromaticNumber_iff_ne_bot.mpr hv⟩

end RandomTournamentConjecture

/-! ### 4. Open Conjecture on a Sublogarithmic Chromatic Threshold -/

section SublogarithmicConjecture

/-- The open conjecture asserting the existence of a function `f : ℕ → ℝ` with `f(N) = o(log N)`
such that every `N`-vertex graph `G` with chromatic number at least `f(N)` and every tournament
`T` on the same vertex set admit a vertex whose out-neighborhood has chromatic number at least
`3`. -/
@[expose] def SublogarithmicTournamentLocalChromaticConjecture : Prop :=
  ∃ f : ℕ → ℝ, (f =o[Filter.atTop] fun N : ℕ ↦ Real.log (N : ℝ)) ∧
    ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
      T.IsTournament → f N ≤ (G.chromaticNumber.toNat : ℝ) →
        ∃ v : Fin N, (3 : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber

/-- Definitional expansion of
`Papers.arxiv_2305_15585.SublogarithmicTournamentLocalChromaticConjecture`. -/
theorem sublogarithmicTournamentLocalChromaticConjecture_def :
    SublogarithmicTournamentLocalChromaticConjecture =
      ∃ f : ℕ → ℝ, (f =o[Filter.atTop] fun N : ℕ ↦ Real.log (N : ℝ)) ∧
        ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
          T.IsTournament → f N ≤ (G.chromaticNumber.toNat : ℝ) →
            ∃ v : Fin N, (3 : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber := rfl

/-- Universe-polymorphic equivalence between
`Papers.arxiv_2305_15585.SublogarithmicTournamentLocalChromaticConjecture` formulated on `Fin N`
and formulated over arbitrary finite vertex types `V : Type u`. -/
theorem sublogarithmicTournamentLocalChromaticConjecture_iff_forall_fintype.{u} :
    SublogarithmicTournamentLocalChromaticConjecture ↔
      ∃ f : ℕ → ℝ, (f =o[Filter.atTop] fun N : ℕ ↦ Real.log (N : ℝ)) ∧
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (T : Digraph V),
          T.IsTournament → f (Fintype.card V) ≤ (G.chromaticNumber.toNat : ℝ) →
            ∃ v : V, (3 : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber := by
  constructor
  · rintro ⟨f, hf, hfin⟩
    refine ⟨f, hf, fun V _ G T hT hG ↦ ?_⟩
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    have hG' : f (Fintype.card V) ≤ ((G.comap e).chromaticNumber.toNat : ℝ) := by
      rwa [chromaticNumber_congr (comapGraphIso e G)]
    have hT' : (comapDigraph e T).IsTournament := (comapDigraphIso e T).isTournament_iff.mpr hT
    obtain ⟨v, hv⟩ := hfin (Fintype.card V) (G.comap e) (comapDigraph e T) hT' hG'
    exact ⟨e v, by rwa [← chromaticNumber_congr (induceOutNeighborSetIso e G T v)]⟩
  · rintro ⟨f, hf, hft⟩
    refine ⟨f, hf, fun N G T hT hG ↦ ?_⟩
    let e : ULift.{u} (Fin N) ≃ Fin N := Equiv.ulift
    have hcard : Fintype.card (ULift.{u} (Fin N)) = N := by
      rw [Fintype.card_ulift, Fintype.card_fin]
    have hG' : f (Fintype.card (ULift.{u} (Fin N))) ≤ ((G.comap e).chromaticNumber.toNat : ℝ) := by
      rwa [hcard, chromaticNumber_congr (comapGraphIso e G)]
    have hT' : (comapDigraph e T).IsTournament := (comapDigraphIso e T).isTournament_iff.mpr hT
    obtain ⟨v, hv⟩ := hft (ULift.{u} (Fin N)) (G.comap e) (comapDigraph e T) hT' hG'
    exact ⟨e v, by rwa [← chromaticNumber_congr (induceOutNeighborSetIso e G T v)]⟩

/-- Equivalence of `Papers.arxiv_2305_15585.SublogarithmicTournamentLocalChromaticConjecture` with
its asymptotic `Filter.atTop` formulation: finitely many small vertex counts `N < N₀` are absorbed
by setting `f'(N) = N + 1` for `N < N₀`, preserving `f' =o[Filter.atTop] log` while making the
chromatic-number hypothesis vacuous below `N₀`. -/
theorem sublogarithmicTournamentLocalChromaticConjecture_iff_eventually :
    SublogarithmicTournamentLocalChromaticConjecture ↔
      ∃ f : ℕ → ℝ, (f =o[Filter.atTop] fun N : ℕ ↦ Real.log (N : ℝ)) ∧
        ∀ᶠ N in Filter.atTop, ∀ (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
          T.IsTournament → f N ≤ (G.chromaticNumber.toNat : ℝ) →
            ∃ v : Fin N, (3 : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber := by
  constructor
  · rintro ⟨f, hf, hall⟩
    exact ⟨f, hf, Filter.Eventually.of_forall hall⟩
  · rintro ⟨f, hf, hev⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    let f' : ℕ → ℝ := fun N ↦ if N < N₀ then (N + 1 : ℝ) else f N
    have hfeq : f =ᶠ[Filter.atTop] f' :=
      Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ by simp [f', not_lt.mpr hN]⟩
    refine ⟨f', hf.congr' hfeq Filter.EventuallyEq.rfl, fun N G T hT hG ↦ ?_⟩
    by_cases hN : N < N₀
    · have htoNat : G.chromaticNumber.toNat ≤ N := (Nat.cast_le (α := ℕ∞)).mp <| by
        simpa [natCast_chromaticNumber_toNat G, Fintype.card_fin] using G.chromaticNumber_le_card
      have hf' : f' N = (N + 1 : ℝ) := by simp [f', hN]
      exact absurd hG (not_le.mpr (hf' ▸ by exact_mod_cast Nat.lt_succ_of_le htoNat))
    · have hf' : f' N = f N := by simp [f', hN]
      exact hN₀ N (le_of_not_gt hN) G T hT (hf' ▸ hG)

/-- Equivalence of `Papers.arxiv_2305_15585.SublogarithmicTournamentLocalChromaticConjecture` with
its natural-number threshold formulation `f : ℕ → ℕ` using `(f N : ℕ∞) ≤ G.chromaticNumber`. -/
theorem sublogarithmicTournamentLocalChromaticConjecture_iff_nat :
    SublogarithmicTournamentLocalChromaticConjecture ↔
      ∃ f : ℕ → ℕ, ((fun N : ℕ ↦ (f N : ℝ)) =o[Filter.atTop] fun N : ℕ ↦ Real.log (N : ℝ)) ∧
        ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
          T.IsTournament → (f N : ℕ∞) ≤ G.chromaticNumber →
            ∃ v : Fin N, (3 : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber := by
  constructor
  · rintro ⟨f, hf, hall⟩
    let g : ℕ → ℕ := fun N ↦ ⌈f N⌉₊
    have hone : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] fun N : ℕ ↦ Real.log (N : ℝ) :=
      Asymptotics.isLittleO_const_left.mpr <| Or.inr <|
        Filter.tendsto_atTop_mono
          (fun N : ℕ ↦ (le_abs_self (Real.log (N : ℝ))).trans_eq (Real.norm_eq_abs _).symm)
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hg_bound : (fun N : ℕ ↦ (g N : ℝ)) =O[Filter.atTop] fun N : ℕ ↦ ‖f N‖ + 1 :=
      Asymptotics.IsBigO.of_norm_le fun N ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg (g N)), Real.norm_eq_abs]
        exact (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self (f N)))).trans
          (Nat.ceil_lt_add_one (abs_nonneg (f N))).le
    refine ⟨g, hg_bound.trans_isLittleO (hf.norm_left.add hone), fun N G T hT hG ↦ ?_⟩
    have hg_le : g N ≤ G.chromaticNumber.toNat :=
      (Nat.cast_le (α := ℕ∞)).mp (hG.trans_eq (natCast_chromaticNumber_toNat G).symm)
    exact hall N G T hT ((Nat.le_ceil (f N)).trans (Nat.cast_le.mpr hg_le))
  · rintro ⟨f, hf, hall⟩
    refine ⟨fun N ↦ (f N : ℝ), hf, fun N G T hT hG ↦ hall N G T hT ?_⟩
    exact ((Nat.cast_le (α := ℕ∞)).mpr ((Nat.cast_le (α := ℝ)).mp hG)).trans
      (ENat.natCast_toNat_le_self _)

end SublogarithmicConjecture

/-! ### 5. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete witness on `K_4` with the transitive tournament `Digraph.ofLinearOrder` on `Fin 4`:
the out-neighborhood of vertex `0` induces a copy of `K_3`, exhibiting degeneracy `2`,
non-acyclicity (a triangle), and chromatic number `3`. -/
theorem induce_outNeighborSet_top_fin_four_ofLinearOrder_zero :
    let T : Digraph (Fin 4) := Digraph.ofLinearOrder inferInstance
    let H := (⊤ : SimpleGraph (Fin 4)).induce (T.outNeighborSet 0)
    T.IsTournament ∧ (⊤ : SimpleGraph (Fin 4)).chromaticNumber = 4 ∧
      H.degeneracy = 2 ∧ ¬ H.IsAcyclic ∧ H.chromaticNumber = 3 := by
  intro T H
  have hT : T.IsTournament := Digraph.isTournament_ofLinearOrder _
  have hχ : (⊤ : SimpleGraph (Fin 4)).chromaticNumber = 4 := by
    rw [chromaticNumber_top, Fintype.card_fin]; rfl
  let e : Fin 3 ≃ T.outNeighborSet 0 :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_pos i⟩
      invFun := fun x ↦ x.1.pred (Fin.pos_iff_ne_zero.mp x.2)
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 (Fin.pos_iff_ne_zero.mp x.2)) }
  let iso : (⊤ : SimpleGraph (Fin 3)) ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        simp only [H, induce_adj, top_adj, ne_eq]
        exact (Subtype.val_injective.comp e.injective).eq_iff.not }
  have hdeg : H.degeneracy = 2 := by
    rw [← iso.degeneracy_eq, degeneracy_top_of_finite, Nat.card_fin]
  have hnot_acyc : ¬ H.IsAcyclic := by
    rw [← degeneracy_le_one_iff_isAcyclic, hdeg]
    omega
  have hχH : H.chromaticNumber = 3 := by
    rw [← chromaticNumber_congr iso, chromaticNumber_top, Fintype.card_fin]; rfl
  exact ⟨hT, hχ, hdeg, hnot_acyc, hχH⟩

/-- Concrete sharpness witness on `K_3` with the cyclic tournament `Digraph.cycTournamentFinThree`:
every out-neighborhood is a singleton, hence induces an edgeless acyclic subgraph of degeneracy `0`
and chromatic number `1`, showing that `χ = 4` is sharp for both `d = 1` degeneracy forcing and
`k = 2` chromatic-number forcing. -/
theorem induce_outNeighborSet_top_fin_three_cycTournamentFinThree :
    Digraph.cycTournamentFinThree.IsTournament ∧
      (⊤ : SimpleGraph (Fin 3)).chromaticNumber = 3 ∧
      ∀ v : Fin 3,
        let H := (⊤ : SimpleGraph (Fin 3)).induce (Digraph.cycTournamentFinThree.outNeighborSet v)
        H.degeneracy = 0 ∧ H.IsAcyclic ∧ H.chromaticNumber = 1 := by
  refine ⟨Digraph.isTournament_cycTournamentFinThree, by
    rw [chromaticNumber_top, Fintype.card_fin]; rfl, fun v ↦ ?_⟩
  intro H
  have hsub : Subsingleton (Digraph.cycTournamentFinThree.outNeighborSet v) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    fin_cases v <;> fin_cases a <;> fin_cases b <;>
      simp [Digraph.mem_outNeighborSet_iff, Digraph.cycTournamentFinThree_adj] at ha hb ⊢
  have hne : Nonempty (Digraph.cycTournamentFinThree.outNeighborSet v) := by
    fin_cases v
    · exact ⟨⟨1, Digraph.mem_outNeighborSet_iff.mpr (by decide)⟩⟩
    · exact ⟨⟨2, Digraph.mem_outNeighborSet_iff.mpr (by decide)⟩⟩
    · exact ⟨⟨0, Digraph.mem_outNeighborSet_iff.mpr (by decide)⟩⟩
  have hbot : H = ⊥ := eq_bot_iff_forall_not_adj.mpr fun a b hadj ↦
    hadj.ne (Subsingleton.elim a b)
  refine ⟨?_, IsAcyclic.of_subsingleton, chromaticNumber_eq_one_iff.mpr ⟨hbot, hne⟩⟩
  rw [hbot, degeneracy_bot]

/-- Concrete witness on `K_4` with a balanced-outdegree tournament (`outDegree ≤ 2` everywhere):
although `(⊤ : SimpleGraph (Fin 4)).chromaticNumber = 4`, every out-neighborhood induces an acyclic
subgraph of degeneracy at most `1` and chromatic number at most `2`, while some out-neighborhood
attains degeneracy `1` and chromatic number `2`. -/
theorem exists_isTournament_top_fin_four_forall_outNeighborSet_isAcyclic :
    ∃ T : Digraph (Fin 4), T.IsTournament ∧
      (∀ v : Fin 4,
        let H := (⊤ : SimpleGraph (Fin 4)).induce (T.outNeighborSet v)
        H.IsAcyclic ∧ H.degeneracy ≤ 1 ∧ H.chromaticNumber ≤ 2) ∧
      ∃ v : Fin 4,
        let H := (⊤ : SimpleGraph (Fin 4)).induce (T.outNeighborSet v)
        H.degeneracy = 1 ∧ H.chromaticNumber = 2 := by
  let T : Digraph (Fin 4) :=
    ⟨fun u v ↦
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)⟩
  have hT : T.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
    refine ⟨fun v ↦ by fin_cases v <;> simp [T], fun u v hne ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [T]
  have hcard : ∀ v : Fin 4, ENat.card (T.outNeighborSet v) ≤ 2 := by
    intro v
    classical
    have hsub : (T.outNeighborSet v).toFinset ⊆ match v with
        | 0 => ({1, 2} : Finset (Fin 4))
        | 1 => {2, 3}
        | 2 => {3}
        | 3 => {0} := by
      intro w hw
      rw [Set.mem_toFinset] at hw
      fin_cases v <;> fin_cases w <;> simp [T, Digraph.mem_outNeighborSet_iff] at hw ⊢
    have hle : Fintype.card (T.outNeighborSet v) ≤ 2 := by
      rw [← Set.toFinset_card]
      exact (Finset.card_le_card hsub).trans (by fin_cases v <;> decide)
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hle
  have hall : ∀ v : Fin 4,
      let H := (⊤ : SimpleGraph (Fin 4)).induce (T.outNeighborSet v)
      H.IsAcyclic ∧ H.degeneracy ≤ 1 ∧ H.chromaticNumber ≤ 2 := by
    intro v H
    have hacyc : H.IsAcyclic := IsAcyclic.of_card_le_two (hcard v)
    exact ⟨hacyc, hacyc.degeneracy_le_one, hacyc.chromaticNumber_le_two⟩
  refine ⟨T, hT, hall, 0, ?_⟩
  intro H
  have h1 : (1 : Fin 4) ∈ T.outNeighborSet 0 := by simp [T, Digraph.mem_outNeighborSet_iff]
  have h2 : (2 : Fin 4) ∈ T.outNeighborSet 0 := by simp [T, Digraph.mem_outNeighborSet_iff]
  have hadj : H.Adj ⟨1, h1⟩ ⟨2, h2⟩ := by simp [H]
  have hne_bot : H ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨⟨1, h1⟩, ⟨2, h2⟩, hadj⟩
  have hdeg_pos : 1 ≤ H.degeneracy :=
    Nat.one_le_iff_ne_zero.mpr (mt degeneracy_eq_zero_iff_of_finite.mp hne_bot)
  have hχ_ge : (2 : ℕ∞) ≤ H.chromaticNumber := two_le_chromaticNumber_iff_ne_bot.mpr hne_bot
  exact ⟨le_antisymm (hall 0).2.1 hdeg_pos, le_antisymm (hall 0).2.2 hχ_ge⟩

end Witnesses

end Papers.arxiv_2305_15585
