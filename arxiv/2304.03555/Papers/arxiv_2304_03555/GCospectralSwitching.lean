/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Francesco Belardo, Antonina P.
   Khramova, "A switching method for constructing cospectral gain graphs", arXiv:2304.03555,
   https://arxiv.org/abs/2304.03555, DOI: https://doi.org/10.1016/j.disc.2023.113838. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03555.WQHMatrix

/-!
# WQH Switching Construction and `G`- and `π`-Cospectral Switching Theorems

WQH-switched gain graph `(Γ^α, ψ^α)` and the main switching-cospectrality theorems for `G`-WQH
and `π`-WQH partitions of `G`-gain graphs:

1. **WQH switching construction (`wqhEdgeOpt`, `wqhSwitch`)**:
   - Unconditionally loopless/symmetric construction of `(Γ^α, ψ^α)`
     together with entrywise evaluation APIs for `(wqhSwitch Γ k C₀ C).adjMatrix R`.
2. **`G`-cospectral WQH switching (`adjMatrix_wqhSwitch_of_isGWQHPartition`,
   `areGCospectral_wqhSwitch_of_isGWQHPartition`)**:
   - Proves that for any `G`-WQH partition `(C₀, C)` of `Γ`, the WQH-switched gain graph
     `wqhSwitch Γ k C₀ C` has group-algebra adjacency matrix
     `wqhMatrix (MonoidAlgebra ℂ G) k C₀ C * Γ.adjMatrix ℂ * wqhMatrix (MonoidAlgebra ℂ G) k C₀ C`,
     and hence is `G`-cospectral to `Γ` by `SimpleGraph.GainGraph.areGCospectral_of_conj`.
3. **`π`-cospectral WQH switching (`repAdjMatrix_wqhSwitch_of_isPiWQHPartition`,
   `arePiCospectral_wqhSwitch_of_isPiWQHPartition`)**:
   - Proves that for any unitary matrix representation `π : G →* Matrix.unitaryGroup κ ℂ` and any
     `π`-WQH partition `(C₀, C)` of `Γ`, the represented adjacency matrix
     `(wqhSwitch Γ k C₀ C).repAdjMatrix ℂ π` equals the conjugation of `Γ.repAdjMatrix ℂ π` by
     `MonoidAlgebra.repMatrix ℂ π (wqhMatrix (MonoidAlgebra ℂ G) k C₀ C)`, evaluated directly over
     the matrix ring `Matrix κ κ ℂ` via `Matrix.compRingEquiv` and `map_wqhMatrix`, yielding
     `Γ.ArePiCospectral (wqhSwitch Γ k C₀ C) π` via `SimpleGraph.GainGraph.arePiCospectral_of_conj`.

## Main declarations

* `Papers.arxiv_2304_03555.wqhPairBlockOpt`, `Papers.arxiv_2304_03555.wqhForwardOpt`,
  `Papers.arxiv_2304_03555.wqhEdgeOpt`, `Papers.arxiv_2304_03555.wqhSwitch`,
  `Papers.arxiv_2304_03555.instDecidableRelWqhSwitchAdj`,
  `Papers.arxiv_2304_03555.IsNontrivialGWQHPartition`,
  `Papers.arxiv_2304_03555.IsNontrivialPiWQHPartition`.
* `Papers.arxiv_2304_03555.areGCospectral_of_conj_gainGraph`,
  `Papers.arxiv_2304_03555.adjMatrix_wqhSwitch_of_isGWQHPartition`,
  `Papers.arxiv_2304_03555.areGCospectral_wqhSwitch_of_isGWQHPartition`,
  `Papers.arxiv_2304_03555.repAdjMatrix_wqhSwitch_of_isPiWQHPartition`,
  `Papers.arxiv_2304_03555.arePiCospectral_wqhSwitch_of_isPiWQHPartition`.

## Source correspondence

* Lemma 1 (`[CDS2022, Lemma 2.6]`, `main.tex` lines 109–111):
  `areGCospectral_of_conj_gainGraph` (recalled from `SimpleGraph.GainGraph.areGCospectral_of_conj`
  in `PaperLib.Combinatorics.SpectralGraph.GainSwitching`).
* `main.tex` (lines 197–208):
  `wqhEdgeOpt`, `wqhSwitch`, `IsNontrivialGWQHPartition`, `IsNontrivialPiWQHPartition`.
* `main.tex` (lines 248–251):
  `adjMatrix_wqhSwitch_of_isGWQHPartition`, `areGCospectral_wqhSwitch_of_isGWQHPartition`.
* `main.tex` (lines 367–435):
  `repAdjMatrix_wqhSwitch_of_isPiWQHPartition`, `arePiCospectral_wqhSwitch_of_isPiWQHPartition`.

## Formalization Notes

* Minor matrix-`D` subscript typos appear in `main.tex` lines
  391–415 in the informal proof of `\label{t:picosp}` (swapping block indices on `Ψ` and `Ψ^*`);
  the theorem statement is unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2304_03555

open SimpleGraph SimpleGraph.GainGraph
open scoped Matrix GroupStarAlgebra

/-! ### 1. WQH Switching Construction `(Γ^α, ψ^α)` -/

section WQHSwitch

variable {V G : Type*} [Group G]

/-- Block-wise WQH edge-option replacement between `u ∈ C₀` and `v ∈ C i a`. -/
noncomputable def wqhPairBlockOpt (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    {k : ℕ} (C : Fin k → Fin 2 → Finset V) (u v : V) (i : Fin k) (a : Fin 2) : Option G := by
  classical
  exact if neighborhoodGainSum Γ (C i 0) u = neighborhoodGainSum Γ (C i 1) u then
    edgeOpt Γ u v
  else if h₀ : ∃ g₀ : Option G,
      neighborhoodGainSum Γ (C i 0) u = (C i 0).card • optionSingle ℂ g₀ then
    if h₁ : ∃ g₁ : Option G,
        neighborhoodGainSum Γ (C i 1) u = (C i 1).card • optionSingle ℂ g₁ then
      if a = 0 then Classical.choose h₁ else Classical.choose h₀
    else edgeOpt Γ u v
  else edgeOpt Γ u v

/-- Forward WQH edge-option replacement for `u ∈ C₀`, `v ∉ C₀`. -/
noncomputable def wqhForwardOpt (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (k : ℕ) (C : Fin k → Fin 2 → Finset V) (u v : V) : Option G := by
  classical
  exact if hmem : ∃ p : Fin k × Fin 2, v ∈ C p.1 p.2 then
    wqhPairBlockOpt Γ C u v (Classical.choose hmem).1 (Classical.choose hmem).2
  else edgeOpt Γ u v

/-- Optional edge gain of `(Γ^α, ψ^α)` (`d:alphagraph`, `main.tex` lines 197–206). -/
noncomputable def wqhEdgeOpt (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) (u v : V) : Option G := by
  classical
  exact if u ∈ C₀ ∧ v ∉ C₀ then wqhForwardOpt Γ k C u v
    else if u ∉ C₀ ∧ v ∈ C₀ then (wqhForwardOpt Γ k C v u).map (·⁻¹)
    else edgeOpt Γ u v

/-- Self-pairs always have `none` optional gain in `wqhEdgeOpt`. -/
@[simp]
theorem wqhEdgeOpt_self (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) (u : V) :
    wqhEdgeOpt Γ k C₀ C u u = none := by
  classical
  dsimp only [wqhEdgeOpt]
  split_ifs with h₁ h₂
  · exact absurd h₁.1 h₁.2
  · exact absurd h₂.2 h₂.1
  · exact edgeOpt_self Γ u

/-- Reversing endpoints inverts `wqhEdgeOpt`. -/
theorem wqhEdgeOpt_symm (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) (u v : V) :
    wqhEdgeOpt Γ k C₀ C v u = (wqhEdgeOpt Γ k C₀ C u v).map (·⁻¹) := by
  classical
  dsimp only [wqhEdgeOpt]
  by_cases hu : u ∈ C₀ <;> by_cases hv : v ∈ C₀
  · simp [hu, hv, edgeOpt_symm Γ u v]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv, edgeOpt_symm Γ u v]

/-- The WQH-switched gain graph `(Γ^α, ψ^α)` (`d:alphagraph`, `main.tex` lines 197–206). -/
noncomputable def wqhSwitch (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) : GainGraph V G where
  graph :=
    { Adj := fun u v ↦ (wqhEdgeOpt Γ k C₀ C u v).isSome = true
      symm := ⟨fun u v huv ↦ by rw [wqhEdgeOpt_symm, Option.isSome_map]; exact huv⟩
      loopless := ⟨fun u hu ↦ by rw [wqhEdgeOpt_self] at hu; exact Bool.noConfusion hu⟩ }
  gain d := (wqhEdgeOpt Γ k C₀ C d.fst d.snd).get (by simpa using d.adj)
  gain_symm d := by
    refine Option.some.inj ?_
    have h1 : some ((wqhEdgeOpt Γ k C₀ C d.symm.fst d.symm.snd).get
        (by simpa using d.symm.adj)) = wqhEdgeOpt Γ k C₀ C d.snd d.fst := Option.some_get _
    have h2 : some ((wqhEdgeOpt Γ k C₀ C d.fst d.snd).get (by simpa using d.adj)) =
        wqhEdgeOpt Γ k C₀ C d.fst d.snd := Option.some_get _
    rw [h1, wqhEdgeOpt_symm, ← Option.map_some, h2]

/-- Definitional characterization of `wqhSwitch`. -/
theorem wqhSwitch_def (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    (wqhSwitch Γ k C₀ C).graph.Adj = fun u v ↦ (wqhEdgeOpt Γ k C₀ C u v).isSome = true := rfl

/-- Adjacency characterization of `(wqhSwitch Γ k C₀ C).graph`. -/
theorem wqhSwitch_graph (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) (u v : V) :
    (wqhSwitch Γ k C₀ C).graph.Adj u v ↔ (wqhEdgeOpt Γ k C₀ C u v).isSome = true := Iff.rfl

/-- Decidability of adjacency for `wqhSwitch Γ k C₀ C`. -/
noncomputable scoped instance instDecidableRelWqhSwitchAdj (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((wqhEdgeOpt Γ k C₀ C u v).isSome = true))

/-- Optional edge gain of `wqhSwitch Γ k C₀ C` agrees with `wqhEdgeOpt Γ k C₀ C`. -/
@[simp]
theorem wqhSwitch_edgeOpt (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V)
    [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj] (u v : V) :
    edgeOpt (wqhSwitch Γ k C₀ C) u v = wqhEdgeOpt Γ k C₀ C u v := by
  rw [edgeOpt_def]
  split_ifs with h
  · simp [wqhSwitch]
  · cases heq : wqhEdgeOpt Γ k C₀ C u v
    · rfl
    · exact absurd ((wqhSwitch_graph Γ k C₀ C u v).mpr (by simp [heq])) h

/-- Adjacency matrix of `wqhSwitch Γ k C₀ C` at `(u, v)` equals `optionSingle R` applied to
`wqhEdgeOpt Γ k C₀ C u v`. -/
theorem wqhSwitch_adjMatrix_eq_optionSingle (R : Type*) [Semiring R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V)
    [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj] (u v : V) :
    (wqhSwitch Γ k C₀ C).adjMatrix R u v = optionSingle R (wqhEdgeOpt Γ k C₀ C u v) := by
  rw [← optionSingle_edgeOpt_eq_adjMatrix, wqhSwitch_edgeOpt]

/-- Off `C₀ × C₀` and cross-`C₀` pairs, `wqhSwitch` agrees with `Γ.adjMatrix R`. -/
theorem wqhSwitch_adjMatrix_of_not_mem_C₀ (R : Type*) [Semiring R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V}
    [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj] {u v : V} (hu : u ∉ C₀) (hv : v ∉ C₀) :
    (wqhSwitch Γ k C₀ C).adjMatrix R u v = Γ.adjMatrix R u v := by
  classical
  rw [wqhSwitch_adjMatrix_eq_optionSingle, wqhEdgeOpt]
  simp [hu, hv]

/-- Inside `C₀ × C₀`, `wqhSwitch` agrees with `Γ.adjMatrix R`. -/
theorem wqhSwitch_adjMatrix_of_mem_C₀_mem_C₀ (R : Type*) [Semiring R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V}
    [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj] {u v : V} (hu : u ∈ C₀) (hv : v ∈ C₀) :
    (wqhSwitch Γ k C₀ C).adjMatrix R u v = Γ.adjMatrix R u v := by
  classical
  rw [wqhSwitch_adjMatrix_eq_optionSingle, wqhEdgeOpt]
  simp [hu, hv]

private lemma wqhForwardOpt_of_mem [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V}
    (hpart : IsVertexPartition C₀ C) {u v : V} {i : Fin k} {a : Fin 2} (hv : v ∈ C i a) :
    wqhForwardOpt Γ k C u v = wqhPairBlockOpt Γ C u v i a := by
  classical
  have hmem : ∃ p : Fin k × Fin 2, v ∈ C p.1 p.2 := ⟨(i, a), hv⟩
  have h1 : wqhForwardOpt Γ k C u v =
      wqhPairBlockOpt Γ C u v (Classical.choose hmem).1 (Classical.choose hmem).2 := by
    simp [wqhForwardOpt, hmem]
  have hp := hpart.eq_of_mem_C (Classical.choose_spec hmem) hv
  rw [h1, hp.1, hp.2]

private lemma wqhForwardOpt_eq_of_eq [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V}
    (hpart : IsVertexPartition C₀ C) {u v : V} {i : Fin k} {a : Fin 2} (hv : v ∈ C i a)
    (heq : neighborhoodGainSum Γ (C i 0) u = neighborhoodGainSum Γ (C i 1) u) :
    wqhForwardOpt Γ k C u v = edgeOpt Γ u v := by
  classical
  rw [wqhForwardOpt_of_mem Γ hpart hv, wqhPairBlockOpt]
  simp [heq]

/-- When `u ∈ C₀`, `v ∈ C i a`, and `Ψ_{i,0}(u) = Ψ_{i,1}(u)`, `wqhSwitch` agrees with
`Γ.adjMatrix R` at `(u, v)`. -/
theorem wqhSwitch_adjMatrix_of_mem_C₀_eq [Fintype V] [DecidableEq V] (R : Type*) [Semiring R]
    (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V}
    {C : Fin k → Fin 2 → Finset V} [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj]
    (hpart : IsVertexPartition C₀ C) {u v : V} {i : Fin k} {a : Fin 2}
    (hu : u ∈ C₀) (hv : v ∈ C i a)
    (heq : neighborhoodGainSum Γ (C i 0) u = neighborhoodGainSum Γ (C i 1) u) :
    (wqhSwitch Γ k C₀ C).adjMatrix R u v = Γ.adjMatrix R u v := by
  classical
  have hedge : wqhEdgeOpt Γ k C₀ C u v = wqhForwardOpt Γ k C u v := by
    simp [wqhEdgeOpt, hu, hpart.notMem_C₀_of_mem_C hv]
  rw [wqhSwitch_adjMatrix_eq_optionSingle, hedge, wqhForwardOpt_eq_of_eq Γ hpart hv heq,
    optionSingle_edgeOpt_eq_adjMatrix]

/-- Symmetric version of `wqhSwitch_adjMatrix_of_mem_C₀_eq` for `(u, v)` with `u ∈ C i a` and
`v ∈ C₀`. -/
theorem wqhSwitch_adjMatrix_of_mem_C_eq [Fintype V] [DecidableEq V] (R : Type*) [Semiring R]
    (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V}
    {C : Fin k → Fin 2 → Finset V} [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj]
    (hpart : IsVertexPartition C₀ C) {u v : V} {i : Fin k} {a : Fin 2}
    (hu : u ∈ C i a) (hv : v ∈ C₀)
    (heq : neighborhoodGainSum Γ (C i 0) v = neighborhoodGainSum Γ (C i 1) v) :
    (wqhSwitch Γ k C₀ C).adjMatrix R u v = Γ.adjMatrix R u v := by
  classical
  have hedge : wqhEdgeOpt Γ k C₀ C u v = (wqhForwardOpt Γ k C v u).map (·⁻¹) := by
    simp [wqhEdgeOpt, hpart.notMem_C₀_of_mem_C hu, hv]
  rw [wqhSwitch_adjMatrix_eq_optionSingle, hedge, wqhForwardOpt_eq_of_eq Γ hpart hu heq,
    ← edgeOpt_symm Γ v u, optionSingle_edgeOpt_eq_adjMatrix]

private lemma wqhForwardOpt_eq_of_const [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V}
    (hpart : IsVertexPartition C₀ C) {u v : V} {i : Fin k} {a : Fin 2} (hv : v ∈ C i a)
    (hcard : (C i 0).card = (C i 1).card) {g₀ g₁ : Option G}
    (h₀ : neighborhoodGainSum Γ (C i 0) u = (C i 0).card • optionSingle ℂ g₀)
    (h₁ : neighborhoodGainSum Γ (C i 1) u = (C i 1).card • optionSingle ℂ g₁) :
    wqhForwardOpt Γ k C u v = if a = 0 then g₁ else g₀ := by
  classical
  have hpos : (C i a).card ≠ 0 := Finset.card_ne_zero.mpr ⟨v, hv⟩
  have hne0 : (C i 0).card ≠ 0 := by fin_cases a <;> simpa [hcard] using hpos
  have hne1 : (C i 1).card ≠ 0 := hcard ▸ hne0
  by_cases heq : neighborhoodGainSum Γ (C i 0) u = neighborhoodGainSum Γ (C i 1) u
  · rw [wqhForwardOpt_eq_of_eq Γ hpart hv heq]
    have hg01 : g₀ = g₁ := nsmul_optionSingle_injective ℂ hne0 (by
      change (C i 0).card • optionSingle ℂ g₀ = (C i 0).card • optionSingle ℂ g₁
      rw [← h₀, heq, h₁, hcard])
    fin_cases a
    · simp only [← hg01]; exact edgeOpt_eq_of_sum_adjMatrix_eq_nsmul_optionSingle Γ h₀ v hv
    · simp only [hg01]; exact edgeOpt_eq_of_sum_adjMatrix_eq_nsmul_optionSingle Γ h₁ v hv
  · rw [wqhForwardOpt_of_mem Γ hpart hv, wqhPairBlockOpt]
    have hex0 : ∃ g₀' : Option G,
        neighborhoodGainSum Γ (C i 0) u = (C i 0).card • optionSingle ℂ g₀' := ⟨g₀, h₀⟩
    have hex1 : ∃ g₁' : Option G,
        neighborhoodGainSum Γ (C i 1) u = (C i 1).card • optionSingle ℂ g₁' := ⟨g₁, h₁⟩
    have hg₀ : Classical.choose hex0 = g₀ := nsmul_optionSingle_injective ℂ hne0
      ((Classical.choose_spec hex0).symm.trans h₀)
    have hg₁ : Classical.choose hex1 = g₁ := nsmul_optionSingle_injective ℂ hne1
      ((Classical.choose_spec hex1).symm.trans h₁)
    simp only [heq, ↓reduceIte, hex0, ↓reduceDIte, hex1, hg₀, hg₁]

/-- When `u ∈ C₀`, `v ∈ C i a`, and `Ψ_{i,0}(u) = |C i 0| • g₀`, `Ψ_{i,1}(u) = |C i 1| • g₁`,
`wqhSwitch` swaps `g₀` and `g₁` between `C i 0` and `C i 1`. -/
theorem wqhSwitch_adjMatrix_of_mem_C₀_const [Fintype V] [DecidableEq V] (R : Type*) [Semiring R]
    (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V}
    {C : Fin k → Fin 2 → Finset V} [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj]
    (hpart : IsVertexPartition C₀ C) {i : Fin k} (hcard : (C i 0).card = (C i 1).card)
    {u v : V} {a : Fin 2} (hu : u ∈ C₀) (hv : v ∈ C i a) {g₀ g₁ : Option G}
    (h₀ : neighborhoodGainSum Γ (C i 0) u = (C i 0).card • optionSingle ℂ g₀)
    (h₁ : neighborhoodGainSum Γ (C i 1) u = (C i 1).card • optionSingle ℂ g₁) :
    (wqhSwitch Γ k C₀ C).adjMatrix R u v = optionSingle R (if a = 0 then g₁ else g₀) := by
  classical
  have hedge : wqhEdgeOpt Γ k C₀ C u v = wqhForwardOpt Γ k C u v := by
    simp [wqhEdgeOpt, hu, hpart.notMem_C₀_of_mem_C hv]
  rw [wqhSwitch_adjMatrix_eq_optionSingle, hedge, wqhForwardOpt_eq_of_const Γ hpart hv hcard h₀ h₁]

/-- Symmetric version of `wqhSwitch_adjMatrix_of_mem_C₀_const` for `(u, v)` with `u ∈ C i a`
and `v ∈ C₀`. -/
theorem wqhSwitch_adjMatrix_of_mem_C_const [Fintype V] [DecidableEq V] (R : Type*) [Semiring R]
    (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V}
    {C : Fin k → Fin 2 → Finset V} [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj]
    (hpart : IsVertexPartition C₀ C) {i : Fin k} (hcard : (C i 0).card = (C i 1).card)
    {u v : V} {a : Fin 2} (hu : u ∈ C i a) (hv : v ∈ C₀) {g₀ g₁ : Option G}
    (h₀ : neighborhoodGainSum Γ (C i 0) v = (C i 0).card • optionSingle ℂ g₀)
    (h₁ : neighborhoodGainSum Γ (C i 1) v = (C i 1).card • optionSingle ℂ g₁) :
    (wqhSwitch Γ k C₀ C).adjMatrix R u v =
      optionSingle R ((if a = 0 then g₁ else g₀).map (·⁻¹)) := by
  classical
  have hedge : wqhEdgeOpt Γ k C₀ C u v = (wqhForwardOpt Γ k C v u).map (·⁻¹) := by
    simp [wqhEdgeOpt, hpart.notMem_C₀_of_mem_C hu, hv]
  rw [wqhSwitch_adjMatrix_eq_optionSingle, hedge, wqhForwardOpt_eq_of_const Γ hpart hu hcard h₀ h₁]

/-- A `G`-WQH partition `(C₀, C)` of `Γ` is nontrivial (`main.tex` line 208) if `Γ` and its WQH
switch `wqhSwitch Γ k C₀ C` are not switching isomorphic. -/
def IsNontrivialGWQHPartition [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) : Prop :=
  IsGWQHPartition Γ k C₀ C ∧ ¬ Γ.AreSwitchingIso (wqhSwitch Γ k C₀ C)

/-- Definitional characterization of `IsNontrivialGWQHPartition`. -/
theorem isNontrivialGWQHPartition_def [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    IsNontrivialGWQHPartition Γ k C₀ C ↔
      IsGWQHPartition Γ k C₀ C ∧ ¬ Γ.AreSwitchingIso (wqhSwitch Γ k C₀ C) :=
  Iff.rfl

/-- A `π`-WQH partition `(C₀, C)` of `Γ` is nontrivial if `Γ` and its WQH switch
`wqhSwitch Γ k C₀ C` are not switching isomorphic. -/
def IsNontrivialPiWQHPartition [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : G →* Matrix.unitaryGroup κ ℂ) (k : ℕ) (C₀ : Finset V)
    (C : Fin k → Fin 2 → Finset V) : Prop :=
  IsPiWQHPartition Γ π k C₀ C ∧ ¬ Γ.AreSwitchingIso (wqhSwitch Γ k C₀ C)

/-- Definitional characterization of `IsNontrivialPiWQHPartition`. -/
theorem isNontrivialPiWQHPartition_def [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : G →* Matrix.unitaryGroup κ ℂ) (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    IsNontrivialPiWQHPartition Γ π k C₀ C ↔
      IsPiWQHPartition Γ π k C₀ C ∧ ¬ Γ.AreSwitchingIso (wqhSwitch Γ k C₀ C) :=
  Iff.rfl

end WQHSwitch

/-! ### 2. `G`-Cospectral and `π`-Cospectral Switching Theorems -/

/-- **Conjugation criterion for `G`-cospectrality** (`main.tex` lines 109–111): if `Q * R' = 1`,
`R' * Q = 1`, and `Γ₂.adjMatrix ℂ = Q * Γ₁.adjMatrix ℂ * R'`, then `Γ₁` and `Γ₂` are
`G`-cospectral (holding even without restricting `R'` to scalar multiples of `1_G`). -/
theorem areGCospectral_of_conj_gainGraph {V₁ V₂ G : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Group G] (Γ₁ : GainGraph V₁ G) (Γ₂ : GainGraph V₂ G)
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (Q : Matrix V₂ V₁ (MonoidAlgebra ℂ G)) (R' : Matrix V₁ V₂ (MonoidAlgebra ℂ G))
    (hQR : Q * R' = 1) (hRQ : R' * Q = 1)
    (hconj : Γ₂.adjMatrix ℂ = Q * Γ₁.adjMatrix ℂ * R') :
    Γ₁.AreGCospectral Γ₂ :=
  areGCospectral_of_conj Γ₁ Γ₂ Q R' hQR hRQ hconj

private lemma nonempty_C_zero_of_mem {V : Type*} {k : ℕ} {C : Fin k → Fin 2 → Finset V}
    (hcard : ∀ i : Fin k, (C i 0).card = (C i 1).card) {i : Fin k} {a : Fin 2} {u : V}
    (hu : u ∈ C i a) : (C i 0).Nonempty := by
  refine Finset.card_ne_zero.mp ?_
  have hne : (C i a).card ≠ 0 := Finset.card_ne_zero.mpr ⟨u, hu⟩
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · exact hne
  · simpa [hcard i] using hne

/-- Conjugating `Γ.adjMatrix ℂ` by `wqhMatrix (MonoidAlgebra ℂ G) k C₀ C` yields the group-algebra
adjacency matrix of `wqhSwitch Γ k C₀ C` whenever `(C₀, C)` is a `G`-WQH partition of `Γ`. -/
theorem adjMatrix_wqhSwitch_of_isGWQHPartition {V G : Type*} [Fintype V] [DecidableEq V]
    [Group G] (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V}
    {C : Fin k → Fin 2 → Finset V} [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj]
    (h : IsGWQHPartition Γ k C₀ C) :
    (wqhSwitch Γ k C₀ C).adjMatrix ℂ =
      wqhMatrix (MonoidAlgebra ℂ G) k C₀ C * Γ.adjMatrix ℂ *
        wqhMatrix (MonoidAlgebra ℂ G) k C₀ C := by
  have hpart := h.isVertexPartition
  have hcard := h.card_eq
  refine Matrix.ext fun u v ↦ ?_
  rcases hpart.mem_or_exists_mem u with hu | ⟨i, a, hu⟩ <;>
    rcases hpart.mem_or_exists_mem v with hv | ⟨j, b, hv⟩
  · rw [wqhSwitch_adjMatrix_of_mem_C₀_mem_C₀ ℂ Γ hu hv,
      wqhMatrix_mul_conj_apply_C₀_C₀ hpart (Γ.adjMatrix ℂ) hu hv]
  · rcases h.cond4 u hu j with heq | ⟨g₁, g₂, -, h₁, h₂⟩
    · rw [wqhSwitch_adjMatrix_of_mem_C₀_eq ℂ Γ hpart hu hv heq,
        wqhMatrix_mul_conj_apply_C₀_C_of_sum_eq hpart (Γ.adjMatrix ℂ) hu hv]
      simpa only [← neighborhoodGainSum_def] using heq
    · rw [wqhSwitch_adjMatrix_of_mem_C₀_const ℂ Γ hpart (hcard j) hu hv h₁ h₂]
      rw [neighborhoodGainSum_def] at h₁ h₂
      rw [wqhMatrix_mul_conj_apply_C₀_C_of_const hpart hcard (Γ.adjMatrix ℂ) hu hv
        (eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle Γ h₁)
        (eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle Γ h₂)]
      split_ifs <;> rfl
  · rcases h.cond4 v hv i with heq | ⟨g₁, g₂, -, h₁, h₂⟩
    · rw [wqhSwitch_adjMatrix_of_mem_C_eq ℂ Γ hpart hu hv heq,
        wqhMatrix_mul_conj_apply_C_C₀_of_sum_eq hpart (Γ.adjMatrix ℂ) hu hv]
      rw [sum_adjMatrix_col_eq_star, sum_adjMatrix_col_eq_star, heq]
    · rw [wqhSwitch_adjMatrix_of_mem_C_const ℂ Γ hpart (hcard i) hu hv h₁ h₂]
      rw [neighborhoodGainSum_def] at h₁ h₂
      rw [wqhMatrix_mul_conj_apply_C_C₀_of_const hpart hcard (Γ.adjMatrix ℂ) hu hv
        (adjMatrix_col_eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle Γ h₁)
        (adjMatrix_col_eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle Γ h₂)]
      split_ifs <;> rfl
  · obtain ⟨u₀, hu₀⟩ := nonempty_C_zero_of_mem hcard hu
    obtain ⟨v₀, hv₀⟩ := nonempty_C_zero_of_mem hcard hv
    rw [wqhSwitch_adjMatrix_of_not_mem_C₀ ℂ Γ (hpart.notMem_C₀_of_mem_C hu)
      (hpart.notMem_C₀_of_mem_C hv)]
    refine (wqhMatrix_mul_conj_apply_C_C hpart (hcard i) (hcard j) (Γ.adjMatrix ℂ)
      (neighborhoodGainSum Γ (C j 0) u₀) (star (neighborhoodGainSum Γ (C i 0) v₀))
      (neighborhoodGainSum Γ (C j 1) u₀) (star (neighborhoodGainSum Γ (C i 1) v₀))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv).symm
    · exact fun x hx ↦ h.same_block_const i j 0 0 hx hu₀
    · exact fun x hx ↦ (h.swap_block_eq i j hu₀ hx).1.symm
    · exact fun y hy ↦ by rw [sum_adjMatrix_col_eq_star, h.same_block_const j i 0 0 hy hv₀]
    · exact fun y hy ↦ by
        rw [sum_adjMatrix_col_eq_star]; exact congrArg star (h.swap_block_eq j i hv₀ hy).1.symm
    · exact fun x hx ↦ h.same_block_const i j 0 1 hx hu₀
    · exact fun x hx ↦ (h.swap_block_eq i j hu₀ hx).2.symm
    · exact fun y hy ↦ by
        rw [sum_adjMatrix_col_eq_star]; exact congrArg star (h.swap_block_eq j i hv₀ hy).2.symm
    · exact fun y hy ↦ by rw [sum_adjMatrix_col_eq_star, h.same_block_const j i 0 1 hy hv₀]

/-- A `G`-gain graph `Γ` and its WQH switch `wqhSwitch Γ k C₀ C` are `G`-cospectral whenever
`(C₀, C)` is a `G`-WQH partition of `Γ`. -/
theorem areGCospectral_wqhSwitch_of_isGWQHPartition {V G : Type*} [Fintype V] [DecidableEq V]
    [Group G] (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] {k : ℕ} {C₀ : Finset V}
    {C : Fin k → Fin 2 → Finset V} [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj]
    (h : IsGWQHPartition Γ k C₀ C) :
    Γ.AreGCospectral (wqhSwitch Γ k C₀ C) :=
  areGCospectral_of_conj Γ (wqhSwitch Γ k C₀ C)
    (wqhMatrix (MonoidAlgebra ℂ G) k C₀ C) (wqhMatrix (MonoidAlgebra ℂ G) k C₀ C)
    (wqhMatrix_mul_self h.isVertexPartition h.card_eq)
    (wqhMatrix_mul_self h.isVertexPartition h.card_eq)
    (adjMatrix_wqhSwitch_of_isGWQHPartition Γ h)

/-- Conjugating `Γ.repAdjMatrix ℂ π` by
`MonoidAlgebra.repMatrix ℂ π (wqhMatrix (MonoidAlgebra ℂ G) k C₀ C)` yields the represented
adjacency matrix of `wqhSwitch Γ k C₀ C` whenever `(C₀, C)` is a `π`-WQH partition of `Γ`. -/
theorem repAdjMatrix_wqhSwitch_of_isPiWQHPartition {V G κ : Type*} [Fintype V] [DecidableEq V]
    [Group G] [Fintype κ] [DecidableEq κ] (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (π : G →* Matrix.unitaryGroup κ ℂ) {k : ℕ} {C₀ : Finset V}
    {C : Fin k → Fin 2 → Finset V} [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj]
    (h : IsPiWQHPartition Γ π k C₀ C) :
    (wqhSwitch Γ k C₀ C).repAdjMatrix ℂ π =
      MonoidAlgebra.repMatrix ℂ π (wqhMatrix (MonoidAlgebra ℂ G) k C₀ C) *
        Γ.repAdjMatrix ℂ π *
        MonoidAlgebra.repMatrix ℂ π (wqhMatrix (MonoidAlgebra ℂ G) k C₀ C) := by
  let L : MonoidAlgebra ℂ G →+* Matrix κ κ ℂ := (MonoidAlgebra.liftUnitary ℂ π).toAlgHom.toRingHom
  let M : Matrix V V (Matrix κ κ ℂ) := (Γ.adjMatrix ℂ).map L
  let Q : Matrix V V (Matrix κ κ ℂ) := wqhMatrix (Matrix κ κ ℂ) k C₀ C
  have hQ : MonoidAlgebra.repMatrix ℂ π (wqhMatrix (MonoidAlgebra ℂ G) k C₀ C) =
      Matrix.compRingEquiv V κ ℂ Q := by
    rw [MonoidAlgebra.repMatrix_def, ← Matrix.compRingEquiv_apply]
    exact congrArg (Matrix.compRingEquiv V κ ℂ) (map_wqhMatrix L k C₀ C)
  have hM : Γ.repAdjMatrix ℂ π = Matrix.compRingEquiv V κ ℂ M := by
    rw [repAdjMatrix_def, MonoidAlgebra.repMatrix_def, ← Matrix.compRingEquiv_apply]; rfl
  have hsw : (wqhSwitch Γ k C₀ C).repAdjMatrix ℂ π =
      Matrix.compRingEquiv V κ ℂ (((wqhSwitch Γ k C₀ C).adjMatrix ℂ).map L) := by
    rw [repAdjMatrix_def, MonoidAlgebra.repMatrix_def, ← Matrix.compRingEquiv_apply]; rfl
  rw [hsw, hQ, hM, ← map_mul, ← map_mul]
  refine congrArg (Matrix.compRingEquiv V κ ℂ) (Matrix.ext fun u v ↦ ?_)
  have hpart := h.isVertexPartition
  have hcard := h.card_eq
  have hrow (S : Finset V) (x : V) :
      (∑ y ∈ S, M x y) = MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ S x) := by
    simp only [M, Matrix.map_apply, ← map_sum, ← neighborhoodGainSum_def]; rfl
  have hcol (S : Finset V) (y : V) :
      (∑ x ∈ S, M x y) = (MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ S y))ᴴ := by
    simp only [M, Matrix.map_apply]
    change (∑ x ∈ S, MonoidAlgebra.liftUnitary ℂ π (Γ.adjMatrix ℂ x y)) = _
    exact sum_liftUnitary_adjMatrix_col_eq_conjTranspose Γ π S y
  change L ((wqhSwitch Γ k C₀ C).adjMatrix ℂ u v) = (Q * M * Q) u v
  rcases hpart.mem_or_exists_mem u with hu | ⟨i, a, hu⟩ <;>
    rcases hpart.mem_or_exists_mem v with hv | ⟨j, b, hv⟩
  · rw [wqhSwitch_adjMatrix_of_mem_C₀_mem_C₀ ℂ Γ hu hv,
      wqhMatrix_mul_conj_apply_C₀_C₀ hpart M hu hv]; rfl
  · rcases h.cond4 u hu j with heq | ⟨g₁, g₂, -, h₁, h₂⟩
    · rw [wqhSwitch_adjMatrix_of_mem_C₀_eq ℂ Γ hpart hu hv heq,
        wqhMatrix_mul_conj_apply_C₀_C_of_sum_eq hpart M hu hv (by rw [hrow, hrow, heq])]; rfl
    · rw [wqhSwitch_adjMatrix_of_mem_C₀_const ℂ Γ hpart (hcard j) hu hv h₁ h₂]
      rw [neighborhoodGainSum_def] at h₁ h₂
      rw [wqhMatrix_mul_conj_apply_C₀_C_of_const hpart hcard M hu hv
        (fun y hy ↦ congrArg L (eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle Γ h₁ y hy))
        (fun y hy ↦ congrArg L (eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle Γ h₂ y hy))]
      split_ifs <;> rfl
  · rcases h.cond4 v hv i with heq | ⟨g₁, g₂, -, h₁, h₂⟩
    · rw [wqhSwitch_adjMatrix_of_mem_C_eq ℂ Γ hpart hu hv heq,
        wqhMatrix_mul_conj_apply_C_C₀_of_sum_eq hpart M hu hv (by rw [hcol, hcol, heq])]; rfl
    · rw [wqhSwitch_adjMatrix_of_mem_C_const ℂ Γ hpart (hcard i) hu hv h₁ h₂]
      rw [neighborhoodGainSum_def] at h₁ h₂
      rw [wqhMatrix_mul_conj_apply_C_C₀_of_const hpart hcard M hu hv
        (fun x hx ↦ congrArg L
          (adjMatrix_col_eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle Γ h₁ x hx))
        (fun x hx ↦ congrArg L
          (adjMatrix_col_eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle Γ h₂ x hx))]
      split_ifs <;> rfl
  · obtain ⟨u₀, hu₀⟩ := nonempty_C_zero_of_mem hcard hu
    obtain ⟨v₀, hv₀⟩ := nonempty_C_zero_of_mem hcard hv
    rw [wqhSwitch_adjMatrix_of_not_mem_C₀ ℂ Γ (hpart.notMem_C₀_of_mem_C hu)
      (hpart.notMem_C₀_of_mem_C hv)]
    refine (wqhMatrix_mul_conj_apply_C_C hpart (hcard i) (hcard j) M
      (MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 0) u₀))
      (MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C i 0) v₀))ᴴ
      (MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 1) u₀))
      (MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C i 1) v₀))ᴴ
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv).symm
    · exact fun x hx ↦ (hrow _ x).trans (h.same_block_const i j 0 0 hx hu₀)
    · exact fun x hx ↦ (hrow _ x).trans (h.swap_block_eq i j hu₀ hx).1.symm
    · exact fun y hy ↦ (hcol _ y).trans (congrArg _ (h.same_block_const j i 0 0 hy hv₀))
    · exact fun y hy ↦ (hcol _ y).trans (congrArg _ (h.swap_block_eq j i hv₀ hy).1.symm)
    · exact fun x hx ↦ (hrow _ x).trans (h.same_block_const i j 0 1 hx hu₀)
    · exact fun x hx ↦ (hrow _ x).trans (h.swap_block_eq i j hu₀ hx).2.symm
    · exact fun y hy ↦ (hcol _ y).trans (congrArg _ (h.swap_block_eq j i hv₀ hy).2.symm)
    · exact fun y hy ↦ (hcol _ y).trans (congrArg _ (h.same_block_const j i 0 1 hy hv₀))

/-- A `G`-gain graph `Γ` and its WQH switch `wqhSwitch Γ k C₀ C` are `π`-cospectral with respect
to a unitary matrix representation `π` whenever `(C₀, C)` is a `π`-WQH partition of `Γ`. -/
theorem arePiCospectral_wqhSwitch_of_isPiWQHPartition {V G κ : Type*} [Fintype V]
    [DecidableEq V] [Group G] [Fintype κ] [DecidableEq κ] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (π : G →* Matrix.unitaryGroup κ ℂ) {k : ℕ} {C₀ : Finset V}
    {C : Fin k → Fin 2 → Finset V} [DecidableRel (wqhSwitch Γ k C₀ C).graph.Adj]
    (h : IsPiWQHPartition Γ π k C₀ C) :
    Γ.ArePiCospectral (wqhSwitch Γ k C₀ C) π := by
  have hQQ : MonoidAlgebra.repMatrix ℂ π (wqhMatrix (MonoidAlgebra ℂ G) k C₀ C) *
      MonoidAlgebra.repMatrix ℂ π (wqhMatrix (MonoidAlgebra ℂ G) k C₀ C) = 1 := by
    rw [← MonoidAlgebra.repMatrix_mul, wqhMatrix_mul_self h.isVertexPartition h.card_eq,
      MonoidAlgebra.repMatrix_one]
  exact arePiCospectral_of_conj Γ (wqhSwitch Γ k C₀ C) π _ _ hQQ hQQ
    (repAdjMatrix_wqhSwitch_of_isPiWQHPartition Γ π h)

end Papers.arxiv_2304_03555
