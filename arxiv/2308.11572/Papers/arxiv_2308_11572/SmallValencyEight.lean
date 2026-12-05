module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2308_11572.Circulant
public import Papers.arxiv_2308_11572.DiameterTwo
public import Papers.arxiv_2308_11572.SchurRing
public import Papers.arxiv_2308_11572.SmallValencyEliminations

/-!
# Neumaier Cayley Graphs of Valency 8 (`arXiv:2308.11572v1`)

Parameter classification, structural characterizations, non-existence proofs, and explicit Cayley
and non-Cayley witnesses for valency-8 Neumaier graphs and Neumaier Cayley graphs, formalizing
Section 4.3 of Mojtaba Jazaeri, "Neumaier Cayley graphs" (`arXiv:2308.11572v1`), proved under
standard Lean axioms.

## Main declarations

- **Feasible parameters (`k = 8`)**: `Papers.«arxiv-2308.11572».valency_eight_feasible`,
  `Papers.«arxiv-2308.11572».valency_eight_cayley_feasible`.
- **Complete equipartite & lattice cases (`K_{8,8}`, `K_{4,4,4}`, `K_{2,2,2,2,2}`, `L_2(5)`)**:
  `Papers.«arxiv-2308.11572».valency_eight_sixteen_iso_bipartite`,
  `Papers.«arxiv-2308.11572».witness_cayley_sixteen_eight`,
  `Papers.«arxiv-2308.11572».valency_eight_twelve_iso_equipartite`,
  `Papers.«arxiv-2308.11572».witness_cayley_twelve_eight`,
  `Papers.«arxiv-2308.11572».valency_eight_ten_iso_equipartite`,
  `Papers.«arxiv-2308.11572».witness_cayley_ten_eight`,
  `Papers.«arxiv-2308.11572».valency_eight_twentyfive_iso_lattice`,
  `Papers.«arxiv-2308.11572».witness_cayley_twentyfive_eight`.
- **Triangular graph `T(6)` and non-Cayley theorem (`(15, 8, 4; 2, 5)`)**:
  `Papers.«arxiv-2308.11572».witness_johnson_fin6`,
  `Papers.«arxiv-2308.11572».no_neumaier_cayley_fifteen_eight`.
- **Four strictly Neumaier Cayley graphs on `24` vertices (`(24, 8, 2; 1, 4)`)**:
  `Papers.«arxiv-2308.11572».s4Cyc3`, `Papers.«arxiv-2308.11572».s4Cyc4`,
  `Papers.«arxiv-2308.11572».s4Set1`, `Papers.«arxiv-2308.11572».s4Set3`,
  `Papers.«arxiv-2308.11572».z2a4GenA`, `Papers.«arxiv-2308.11572».z2a4GenB`,
  `Papers.«arxiv-2308.11572».z2a4GenC`, `Papers.«arxiv-2308.11572».z2a4GenD`,
  `Papers.«arxiv-2308.11572».z2a4_presentation_relations`,
  `Papers.«arxiv-2308.11572».z2a4Set2`, `Papers.«arxiv-2308.11572».z2a4Set4`,
  `Papers.«arxiv-2308.11572».witness_cayley_s4_set1`,
  `Papers.«arxiv-2308.11572».witness_cayley_z2a4_set2`,
  `Papers.«arxiv-2308.11572».witness_cayley_s4_set3`,
  `Papers.«arxiv-2308.11572».witness_cayley_z2a4_set4`.

## Source correspondence

From `Neumaier_Cayley_graphs-22-08-2023.tex` (`arXiv:2308.11572v1`,
Section 4.3, lines 322–345):
- Valency-8 parameter determination (`c = 2, ..., 7`): `valency_eight_feasible`,
  `valency_eight_cayley_feasible`.
- Complete multipartite and lattice cases: `valency_eight_sixteen_iso_bipartite`,
  `witness_cayley_sixteen_eight`, `valency_eight_twelve_iso_equipartite`,
  `witness_cayley_twelve_eight`, `valency_eight_ten_iso_equipartite`, `witness_cayley_ten_eight`,
  `valency_eight_twentyfive_iso_lattice`, `witness_cayley_twentyfive_eight`.
- Four strictly Neumaier `(24, 8, 2; 1, 4)` Cayley graphs over `S_4` and `Z_2 × A_4` (referencing
  R. J. Evans, Ph.D. thesis, Queen Mary University of London, 2020, §4.4.1 / §4.A as external
  census context without axiomatizing it): `witness_cayley_s4_set1`, `witness_cayley_z2a4_set2`,
  `witness_cayley_s4_set3`, `witness_cayley_z2a4_set4`.
- Triangular case `(15, 8, 4; 2, 5)`: `witness_johnson_fin6`, `no_neumaier_cayley_fifteen_eight`.
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

/-! ### 1. Feasible Parameter Classification for Valency 8 -/

section FeasibleParameters

/-- Any `(n, 8, l; a, c)`-Neumaier graph (including every diameter-`2` `(n, 8, l; a, c)`-Neumaier
graph) has `(n, l, a, c)` in
`{(16, 0, 1, 2), (12, 4, 2, 3), (24, 2, 1, 4), (25, 3, 1, 5), (15, 4, 2, 5), (10, 6, 4, 5)}`. -/
theorem valency_eight_feasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith G n 8 l a c) :
    (n, l, a, c) ∈
      ({(16, 0, 1, 2), (12, 4, 2, 3), (24, 2, 1, 4), (25, 3, 1, 5), (15, 4, 2, 5),
        (10, 6, 4, 5)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
  have hc2 := hN.two_le_c; have hck := hN.c_le_k; have ha1 := hN.a_pos; have hac := hN.a_lt_c
  have hcl := hN.sub_two_le_l; have hlk := hN.l_add_one_lt_k
  have hcnt := hN.counting; have heq1 := eq_3_1 hN
  interval_cases c
  · have ha_eq : a = 1 := by omega
    subst ha_eq; obtain ⟨_, hl0, _, _⟩ := hN.of_c_eq_two; subst hl0
    have hn16 : n = 16 := by omega
    subst hn16; simp
  · interval_cases a
    · obtain ⟨hl1, _, _⟩ := remark_3_1 hN
      have hl_eq : l = 1 := by omega
      have hn21 : n = 21 := by omega
      subst hl_eq hn21; exact (not_isNeumaierWith_twentyone_eight_one_three hN).elim
    · have hl4 : l = 4 := by omega
      have hn12 : n = 12 := by omega
      subst hl4 hn12; simp
  · interval_cases a
    · obtain ⟨hl2, _, _⟩ := remark_3_1 hN
      have hl_eq : l = 2 := by omega
      have hn24 : n = 24 := by omega
      subst hl_eq hn24; simp
    · omega
    · omega
  · interval_cases a
    · obtain ⟨hl3, _, _⟩ := remark_3_1 hN
      have hl_eq : l = 3 := by omega
      have hn25 : n = 25 := by omega
      subst hl_eq hn25; simp
    · have hl4 : l = 4 := by omega
      have hn15 : n = 15 := by omega
      subst hl4 hn15; simp
    · omega
    · have hl6 : l = 6 := by omega
      have hn10 : n = 10 := by omega
      subst hl6 hn10; simp
  · interval_cases a <;> first | (have := (remark_3_1 hN).2.2; omega) | omega
  · interval_cases a <;> first | (have := (remark_3_1 hN).2.2; omega) | omega
  · interval_cases a <;> first | (have := (remark_3_1 hN).2.2; omega) | omega

end FeasibleParameters

/-! ### 2. Complete Equipartite and Lattice Cases -/

section EquipartiteAndLattice

private lemma cayley_equipartite_finset {r t : ℕ} [NeZero r] [NeZero t]
    (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ∃ S : Finset (Multiplicative (ZMod r × ZMod t)),
      let Γ := rightCayley (S : Set (Multiplicative (ZMod r × ZMod t)))
      IsNeumaierWith Γ (r * t) ((r - 1) * t) ((r - 2) * t) (r - 1) r ∧
        Γ.IsSRGWith (r * t) ((r - 1) * t) ((r - 2) * t) ((r - 1) * t) ∧
        Nonempty (completeEquipartiteGraph r t ≃g Γ) := by
  obtain ⟨hSRG, hN, ⟨φ⟩⟩ := example_4_6_completeEquipartite hr ht
  let S : Finset (Multiplicative (ZMod r × ZMod t)) :=
    Finset.univ.filter fun g ↦ (Multiplicative.toAdd g).1 ≠ 0
  have hS_eq : (S : Set (Multiplicative (ZMod r × ZMod t))) =
      Set.univ \ Set.range (fun y : ZMod t ↦ Multiplicative.ofAdd ((0 : ZMod r), y)) := by
    ext g; simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_sdiff, Set.mem_univ, Set.mem_range]
    exact ⟨fun h ⟨y, hy⟩ ↦ h (by rw [← hy]; simp), fun h h0 ↦ h ⟨(Multiplicative.toAdd g).2,
      Multiplicative.toAdd.injective (Prod.ext (by simpa using h0.symm) rfl)⟩⟩
  let ψ : completeEquipartiteGraph r t ≃g
      rightCayley (S : Set (Multiplicative (ZMod r × ZMod t))) :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        change (rightCayley (S : Set _)).Adj (φ a) (φ b) ↔ _
        rw [hS_eq]; exact φ.map_rel_iff' }
  exact ⟨S, (iso_isNeumaierWith_iff ψ).mp hN, ψ.isSRGWith_iff.mp hSRG, ⟨ψ⟩⟩

/-- Every `(16, 8, 0; 1, 2)`-Neumaier graph is complete multipartite, strongly regular with
parameters `(16, 8, 0, 8)`, and isomorphic to `completeEquipartiteGraph 2 8` (`K_{8,8}`). -/
theorem valency_eight_sixteen_iso_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 16 8 0 1 2) :
    G.IsCompleteMultipartite ∧ G.IsSRGWith 16 8 0 8 ∧
      Nonempty (G ≃g completeEquipartiteGraph 2 8) :=
  iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 2) (t := 8)
    hN.isEdgeRegularWith (by decide) (by decide)

/-- Strongly regular Neumaier Cayley realization of `(16, 8, 0; 1, 2)` (`K_{8,8}`) over
`Multiplicative (ZMod 2 × ZMod 8)`. -/
theorem witness_cayley_sixteen_eight :
    ∃ S : Finset (Multiplicative (ZMod 2 × ZMod 8)),
      let Γ := rightCayley (S : Set (Multiplicative (ZMod 2 × ZMod 8)))
      IsNeumaierWith Γ 16 8 0 1 2 ∧ Γ.IsSRGWith 16 8 0 8 ∧
        Nonempty (completeEquipartiteGraph 2 8 ≃g Γ) :=
  cayley_equipartite_finset (r := 2) (t := 8) (by decide) (by decide)

/-- Every `(12, 8, 4; 2, 3)`-Neumaier graph is complete multipartite, strongly regular with
parameters `(12, 8, 4, 8)`, and isomorphic to `completeEquipartiteGraph 3 4` (`K_{4,4,4}`). -/
theorem valency_eight_twelve_iso_equipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 12 8 4 2 3) :
    G.IsCompleteMultipartite ∧ G.IsSRGWith 12 8 4 8 ∧
      Nonempty (G ≃g completeEquipartiteGraph 3 4) :=
  iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 3) (t := 4)
    hN.isEdgeRegularWith (by decide) (by decide)

/-- Strongly regular Neumaier Cayley realization of `(12, 8, 4; 2, 3)` (`K_{4,4,4}`) over
`Multiplicative (ZMod 3 × ZMod 4)`. -/
theorem witness_cayley_twelve_eight :
    ∃ S : Finset (Multiplicative (ZMod 3 × ZMod 4)),
      let Γ := rightCayley (S : Set (Multiplicative (ZMod 3 × ZMod 4)))
      IsNeumaierWith Γ 12 8 4 2 3 ∧ Γ.IsSRGWith 12 8 4 8 ∧
        Nonempty (completeEquipartiteGraph 3 4 ≃g Γ) :=
  cayley_equipartite_finset (r := 3) (t := 4) (by decide) (by decide)

/-- Every `(10, 8, 6; 4, 5)`-Neumaier graph is complete multipartite, strongly regular with
parameters `(10, 8, 6, 8)`, and isomorphic to `completeEquipartiteGraph 5 2` (`K_{2,2,2,2,2}`). -/
theorem valency_eight_ten_iso_equipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 10 8 6 4 5) :
    G.IsCompleteMultipartite ∧ G.IsSRGWith 10 8 6 8 ∧
      Nonempty (G ≃g completeEquipartiteGraph 5 2) :=
  iso_completeEquipartiteGraph_of_isEdgeRegularWith (r := 5) (t := 2)
    hN.isEdgeRegularWith (by decide) (by decide)

/-- Strongly regular Neumaier Cayley realization of `(10, 8, 6; 4, 5)` (`K_{2,2,2,2,2}`) over
`Multiplicative (ZMod 5 × ZMod 2)`. -/
theorem witness_cayley_ten_eight :
    ∃ S : Finset (Multiplicative (ZMod 5 × ZMod 2)),
      let Γ := rightCayley (S : Set (Multiplicative (ZMod 5 × ZMod 2)))
      IsNeumaierWith Γ 10 8 6 4 5 ∧ Γ.IsSRGWith 10 8 6 8 ∧
        Nonempty (completeEquipartiteGraph 5 2 ≃g Γ) :=
  cayley_equipartite_finset (r := 5) (t := 2) (by decide) (by decide)

/-- Every `(25, 8, 3; 1, 5)`-Neumaier graph is isomorphic to `squareGridGraph (Fin 5)` (`L_2(5)`)
and is strongly regular with parameters `(25, 8, 3, 2)`. -/
theorem valency_eight_twentyfive_iso_lattice {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hN : IsNeumaierWith G 25 8 3 1 5) :
    Nonempty (G ≃g squareGridGraph (Fin 5)) ∧ G.IsSRGWith 25 8 3 2 :=
  iso_squareGridGraph_of_isNeumaierWith (m := 5) (by decide) hN

/-- Strongly regular Neumaier Cayley realization of `(25, 8, 3; 1, 5)` (`L_2(5)`) over
`Multiplicative (ZMod 5 × ZMod 5)`. -/
theorem witness_cayley_twentyfive_eight :
    ∃ S : Finset (Multiplicative (ZMod 5 × ZMod 5)),
      let Γ := rightCayley (S : Set (Multiplicative (ZMod 5 × ZMod 5)))
      IsNeumaierWith Γ 25 8 3 1 5 ∧ Γ.IsSRGWith 25 8 3 2 ∧
        Nonempty (squareGridGraph (Fin 5) ≃g Γ) := by
  obtain ⟨hSRG, hN, ⟨φ⟩⟩ := example_4_6_lattice (n := 5) (by decide)
  let S : Finset (Multiplicative (ZMod 5 × ZMod 5)) := Finset.univ.filter fun g ↦
    ((Multiplicative.toAdd g).1 = 0 ∧ (Multiplicative.toAdd g).2 ≠ 0) ∨
      ((Multiplicative.toAdd g).1 ≠ 0 ∧ (Multiplicative.toAdd g).2 = 0)
  have hS_eq : (S : Set (Multiplicative (ZMod 5 × ZMod 5))) =
      {g | ∃ i : ZMod 5, i ≠ 0 ∧ g = Multiplicative.ofAdd (0, i)} ∪
        {g | ∃ j : ZMod 5, j ≠ 0 ∧ g = Multiplicative.ofAdd (j, 0)} := by
    ext g; simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨_, h2, Multiplicative.toAdd.injective (Prod.ext (by simpa using h1) rfl)⟩
      · exact Or.inr ⟨_, h1, Multiplicative.toAdd.injective (Prod.ext rfl (by simpa using h2))⟩
    · rcases h with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ <;> [exact Or.inl ⟨rfl, hi⟩; exact Or.inr ⟨hj, rfl⟩]
  let ψ : squareGridGraph (Fin 5) ≃g
      rightCayley (S : Set (Multiplicative (ZMod 5 × ZMod 5))) :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        change (rightCayley (S : Set _)).Adj (φ a) (φ b) ↔ _
        rw [hS_eq]; exact φ.map_rel_iff' }
  exact ⟨S, (iso_isNeumaierWith_iff ψ).mp hN, ψ.isSRGWith_iff.mp hSRG, ⟨ψ⟩⟩

end EquipartiteAndLattice

/-! ### 3. Triangular Graph `T(6)` and Non-Existence of `(15, 8, 4; 2, 5)` Cayley Graphs -/

section TriangularFifteen

private def fin6Pairs : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5) | 9 => (2, 3)
  | 10 => (2, 4) | 11 => (2, 5) | 12 => (3, 4) | 13 => (3, 5) | 14 => (4, 5)

private lemma fin6Pairs_lt (i : Fin 15) : (fin6Pairs i).1 < (fin6Pairs i).2 := by revert i; decide
private lemma fin6Pairs_inj : Function.Injective fin6Pairs := by decide

private def t6FinAdj (i j : Fin 15) : Bool :=
  let p := fin6Pairs i; let q := fin6Pairs j
  (i != j) && ((p.1 == q.1) || (p.1 == q.2) || (p.2 == q.1) || (p.2 == q.2))

private def t6FinGraph : SimpleGraph (Fin 15) where
  Adj i j := t6FinAdj i j = true
  symm.symm i j h := by revert i j h; decide
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private instance instDecidableRelT6FinGraphAdj : DecidableRel t6FinGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (t6FinAdj i j = true))

private noncomputable def t6FinGraphIsoJohnson : t6FinGraph ≃g johnsonGraph (Fin 6) 2 where
  toEquiv := Equiv.ofBijective
    (fun i ↦ ⟨{(fin6Pairs i).1, (fin6Pairs i).2}, Finset.card_pair (fin6Pairs_lt i).ne⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h ↦ by
        have hv : ({(fin6Pairs i).1, (fin6Pairs i).2} : Finset (Fin 6)) =
            {(fin6Pairs j).1, (fin6Pairs j).2} := congrArg Subtype.val h
        have h1 : (fin6Pairs i).1 ∈ ({(fin6Pairs j).1, (fin6Pairs j).2} : Finset (Fin 6)) :=
          hv ▸ Finset.mem_insert_self _ _
        have h2 : (fin6Pairs i).2 ∈ ({(fin6Pairs j).1, (fin6Pairs j).2} : Finset (Fin 6)) :=
          hv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hi := fin6Pairs_lt i; have hj := fin6Pairs_lt j
        exact fin6Pairs_inj (Prod.ext (by omega) (by omega)),
       by rw [card_finset_card_eq, Fintype.card_fin, Fintype.card_fin]; decide⟩)
  map_rel_iff' {i j} := by
    change (({(fin6Pairs i).1, (fin6Pairs i).2} : Finset (Fin 6)) ∩
        {(fin6Pairs j).1, (fin6Pairs j).2}).card + 1 = 2 ↔ t6FinAdj i j = true
    revert i j; decide

/-- The triangular graph `T(6) = johnsonGraph (Fin 6) 2` is a strongly regular Neumaier graph with
parameters `(15, 8, 4; 2, 5)` and `IsSRGWith 15 8 4 4`. -/
theorem witness_johnson_fin6 :
    IsNeumaierWith (johnsonGraph (Fin 6) 2) 15 8 4 2 5 ∧
      (johnsonGraph (Fin 6) 2).IsSRGWith 15 8 4 4 := by
  have hSRG0 : t6FinGraph.IsSRGWith 15 8 4 4 := by
    refine ⟨by decide, fun v ↦ ?_, fun u v huv ↦ ?_, fun u v hne hna ↦ ?_⟩
    · rw [← card_neighborFinset_eq_degree]; revert v; decide
    · rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert u v huv; decide
    · rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert u v hne hna; decide
  have hC0 : t6FinGraph.IsRegularCliqueWith {0, 1, 2, 3, 4} 5 2 := by
    refine ⟨⟨fun x hx y hy hne ↦ ?_, ⟨0, by decide⟩, by decide, fun x hx ↦ ?_⟩, by decide⟩
    · revert x hx y hy hne; decide
    · revert x hx; decide
  have htop0 : t6FinGraph ≠ ⊤ := fun h ↦ by
    have hadj : t6FinGraph.Adj 0 14 := h ▸ (top_adj 0 14).mpr (by decide); revert hadj; decide
  have hN0 : IsNeumaierWith t6FinGraph 15 8 4 2 5 :=
    ⟨htop0, hSRG0.isEdgeRegularWith (by decide), ⟨_, hC0⟩⟩
  exact ⟨(iso_isNeumaierWith_iff t6FinGraphIsoJohnson).mp hN0,
    t6FinGraphIsoJohnson.isSRGWith_iff.mp hSRG0⟩

private def fin15MemMask (b0 b1 b2 b3 b4 b5 b6 : Bool) : Fin 15 → Bool
  | 0 => false
  | 1 => b0 | 14 => b0 | 2 => b1 | 13 => b1 | 3 => b2 | 12 => b2
  | 4 => b3 | 11 => b3 | 5 => b4 | 10 => b4 | 6 => b5 | 9 => b5 | 7 => b6 | 8 => b6

private def fin15Sub (x y : Fin 15) : Fin 15 := ⟨(x.1 + 15 - y.1) % 15, Nat.mod_lt _ (by decide)⟩

private lemma fin15_no_eight_four_mask (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    ¬ ((Finset.univ.filter fun x : Fin 15 ↦
          fin15MemMask b0 b1 b2 b3 b4 b5 b6 x = true).card = 8 ∧
        ∀ x : Fin 15, fin15MemMask b0 b1 b2 b3 b4 b5 b6 x = true →
          (Finset.univ.filter fun y : Fin 15 ↦
            fin15MemMask b0 b1 b2 b3 b4 b5 b6 y = true ∧
              fin15MemMask b0 b1 b2 b3 b4 b5 b6 (fin15Sub x y) = true).card = 4) := by
  revert b0 b1 b2 b3 b4 b5 b6; decide

private lemma fin15MemMask_eq {p : Fin 15 → Bool} (hp0 : p 0 = false)
    (hpneg : ∀ u : Fin 15, p (fin15Sub 0 u) = p u) (u : Fin 15) :
    fin15MemMask (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) u = p u := by
  fin_cases u <;>
    first | exact hp0.symm | rfl | exact (hpneg 7).symm | exact (hpneg 6).symm
          | exact (hpneg 5).symm | exact (hpneg 4).symm | exact (hpneg 3).symm
          | exact (hpneg 2).symm | exact (hpneg 1).symm

/-- No finite group `G` admits a Neumaier Cayley graph `rightCayley S` with parameters
`(15, 8, 4; 2, 5)` (in fact, no `(15, 8, 4)`-edge-regular Cayley graph exists). -/
theorem no_neumaier_cayley_fifteen_eight {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) [DecidableRel (rightCayley S).Adj] :
    ¬ IsNeumaierWith (rightCayley S) 15 8 4 2 5 := by
  intro hN
  obtain ⟨g, hg⟩ := (isCyclic_of_card_eq_fifteen hN.card_eq).exists_generator
  have hord : orderOf g = 15 := (orderOf_eq_card_of_forall_mem_zpowers hg).trans
    (Nat.card_eq_fintype_card.trans hN.card_eq)
  have hg15 : g ^ 15 = 1 := hord ▸ pow_orderOf_eq_one g
  have hmod : ∀ n : ℕ, g ^ n = g ^ (n % 15) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 15, pow_add, pow_mul, hg15, one_pow, one_mul]
  have hsub_pow : ∀ x y : Fin 15, g ^ (fin15Sub x y).1 = g ^ x.1 * (g ^ y.1)⁻¹ := fun x y ↦ by
    apply mul_right_cancel (b := g ^ y.1)
    rw [inv_mul_cancel_right, ← pow_add, hmod ((fin15Sub x y).1 + y.1), hmod x.1]
    congr 1; dsimp [fin15Sub]; have hx := x.isLt; have hy := y.isLt; omega
  have hinj : Function.Injective (fun x : Fin 15 ↦ g ^ x.1) := fun x y hxy ↦ by
    have h1 : g ^ (fin15Sub x y).1 = 1 := by dsimp at hxy; rw [hsub_pow, hxy, mul_inv_cancel]
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1; rw [hord] at hdvd
    have h0 : (fin15Sub x y).1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (fin15Sub x y).isLt
    dsimp [fin15Sub] at h0; have hx := x.isLt; have hy := y.isLt; exact Fin.ext (by omega)
  let e : Fin 15 ≃ G := Equiv.ofBijective (fun x ↦ g ^ x.1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hN.card_eq]⟩)
  have he_apply : ∀ u : Fin 15, e u = g ^ u.1 := fun _ ↦ rfl
  let p : Fin 15 → Bool := fun u ↦ decide ((rightCayley S).Adj (e u) 1)
  have hp0 : p 0 = false := by simp [p, he_apply]
  have hp_adj : ∀ x y : Fin 15, (rightCayley S).Adj (e x) (e y) ↔ p (fin15Sub x y) = true :=
    fun x y ↦ by
      simp only [p, decide_eq_true_eq, he_apply, hsub_pow x y]
      have hiso := (rightCayleyMulRightIso S (g ^ y.1)⁻¹).map_adj_iff (v := g ^ x.1)
        (w := g ^ y.1)
      simp only [rightCayleyMulRightIso_apply, mul_inv_cancel] at hiso; exact hiso.symm
  have hpneg : ∀ u : Fin 15, p (fin15Sub 0 u) = p u := fun u ↦ Bool.eq_iff_iff.mpr <| by
    rw [← hp_adj 0 u, adj_comm, hp_adj u 0,
      show fin15Sub u 0 = u from Fin.ext (by dsimp [fin15Sub]; have := u.isLt; omega)]
  have hmem_eq : fin15MemMask (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) = p :=
    funext (fin15MemMask_eq hp0 hpneg)
  have hER := hN.isEdgeRegularWith
  have hp_card : (Finset.univ.filter fun u : Fin 15 ↦ p u = true).card = 8 := by
    rw [← hER.card_neighborFinset_eq 1]
    have hmap : (rightCayley S).neighborFinset 1 =
        (Finset.univ.filter fun u : Fin 15 ↦ p u = true).map e.toEmbedding := by
      ext v; obtain ⟨u, rfl⟩ := e.surjective v; simp [mem_neighborFinset, p, adj_comm]
    rw [hmap, Finset.card_map]
  refine fin15_no_eight_four_mask (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) ⟨?_, fun x hx ↦ ?_⟩
  · simpa only [hmem_eq] using hp_card
  · simp only [hmem_eq] at hx ⊢
    have hadj : (rightCayley S).Adj (e x) 1 := of_decide_eq_true hx
    rw [← hER.card_commonNeighbors_eq hadj,
      ← (rightCayley S).card_neighborFinset_inter_eq_card_commonNeighbors]
    have hmap : (rightCayley S).neighborFinset (e x) ∩
          (rightCayley S).neighborFinset 1 =
        (Finset.univ.filter fun y : Fin 15 ↦
          p y = true ∧ p (fin15Sub x y) = true).map e.toEmbedding := by
      ext v; obtain ⟨y, rfl⟩ := e.surjective v
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding,
        e.injective.eq_iff, exists_eq_right, Finset.mem_filter, Finset.mem_univ, true_and,
        hp_adj x y]
      rw [adj_comm (G := rightCayley S) 1 (e y), and_comm]; simp [p]
    rw [hmap, Finset.card_map]

end TriangularFifteen

/-! ### 4. Four Strictly Neumaier Cayley Graphs on 24 Vertices -/

section StrictlyNeumaierTwentyFour

private lemma isNeumaierWith_twentyfour_of_table {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {S C : Finset G} [DecidableRel (rightCayley (S : Set G)).Adj]
    (e : Fin 24 ≃ G) (mulIdx : Fin 24 → Fin 24 → Fin 24) (invIdx : Fin 24 → Fin 24)
    (maskS maskC : Fin 24 → Bool) (he0 : e 0 = 1) (hmul : ∀ i j, e (mulIdx i j) = e i * e j)
    (hinv : ∀ i, e (invIdx i) = (e i)⁻¹)
    (hmaskS : ∀ i, e i ∈ S ↔ maskS i = true) (hmaskC : ∀ i, e i ∈ C ↔ maskC i = true)
    (h0S : maskS 0 = false) (hinvS : ∀ i, maskS i = true → maskS (invIdx i) = true)
    (hScard : (Finset.univ.filter fun i ↦ maskS i = true).card = 8)
    (hl : ∀ i, maskS i = true →
      (Finset.univ.filter fun j ↦ maskS j = true ∧ maskS (mulIdx i (invIdx j)) = true).card = 2)
    (hCcard : (Finset.univ.filter fun i ↦ maskC i = true).card = 4)
    (hCcl : ∀ i j, maskC i = true → maskC j = true → i ≠ j → maskS (mulIdx i (invIdx j)) = true)
    (hCnex : ∀ i, maskC i = false →
      (Finset.univ.filter fun j ↦ maskC j = true ∧ maskS (mulIdx i (invIdx j)) = true).card = 1) :
    IsNeumaierWith (rightCayley (S : Set G)) 24 8 2 1 4 ∧
      ¬ (rightCayley (S : Set G)).IsStronglyRegular := by
  let Γ := rightCayley (S : Set G)
  have hcardG : Fintype.card G = 24 := Fintype.card_fin 24 ▸ Fintype.card_congr e.symm
  have hS_map : S = (Finset.univ.filter fun i ↦ maskS i = true).map e.toEmbedding := by
    ext x; simpa [e.apply_symm_apply] using hmaskS (e.symm x)
  have hC_map : C = (Finset.univ.filter fun i ↦ maskC i = true).map e.toEmbedding := by
    ext x; simpa [e.apply_symm_apply] using hmaskC (e.symm x)
  have h1S_fin : (1 : G) ∉ S := by rw [← he0, hmaskS]; simp [h0S]
  have h1S : (1 : G) ∉ (S : Set G) := Finset.mem_coe.not.mpr h1S_fin
  have hS_inv : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := e.surjective x; rw [← hinv, hmaskS]; exact hinvS i ((hmaskS i).mp hx)
  have hSS : ∀ x ∈ (S : Set G), x⁻¹ ∈ (S : Set G) := fun x hx ↦
    Finset.mem_coe.mpr (hS_inv x (Finset.mem_coe.mp hx))
  have hSc : S.card = 8 := by rw [hS_map, Finset.card_map, hScard]
  have hCc : C.card = 4 := by rw [hC_map, Finset.card_map, hCcard]
  have hreg : Γ.IsRegularOfDegree 8 := hSc ▸ isRegularOfDegree_rightCayley_finset S h1S hSS
  have hadj_idx : ∀ i j : Fin 24, Γ.Adj (e i) (e j) ↔ maskS (mulIdx i (invIdx j)) = true :=
    fun i j ↦ by
      change (rightCayley (S : Set G)).Adj (e i) (e j) ↔ _
      rw [rightCayley_adj_iff_mem h1S hSS, Finset.mem_coe, ← hinv, ← hmul, hmaskS]
  have hcn1 : ∀ s ∈ S, Fintype.card (Γ.commonNeighbors s 1) = 2 := fun s hs ↦ by
    obtain ⟨i, rfl⟩ := e.surjective s
    rw [← Γ.card_neighborFinset_inter_eq_card_commonNeighbors,
      rightCayley_neighborFinset_one h1S_fin hS_inv]
    have heq : Γ.neighborFinset (e i) ∩ S =
        (Finset.univ.filter fun j ↦
          maskS j = true ∧ maskS (mulIdx i (invIdx j)) = true).map e.toEmbedding := by
      ext y; obtain ⟨j, rfl⟩ := e.surjective y
      simp [mem_neighborFinset, hadj_idx, hmaskS, and_comm]
    rw [heq, Finset.card_map]; exact hl i ((hmaskS i).mp hs)
  have hER : Γ.IsEdgeRegularWith 24 8 2 := ⟨hcardG, by decide, hreg, fun x y hxy ↦ by
    have hshift := (rightCayleyMulRightIso (S : Set G) y⁻¹).card_commonNeighbors_eq x y
    simp only [rightCayleyMulRightIso_apply, mul_inv_cancel] at hshift
    exact hshift.symm ▸ hcn1 _
      (Finset.mem_coe.mp ((rightCayley_adj_iff_mem h1S hSS x y).mp hxy))⟩
  have hC : Γ.IsRegularCliqueWith C 4 1 := by
    refine ⟨⟨fun u hu v hv huv ↦ ?_, Finset.card_pos.mp (by omega), Nat.one_pos, fun x hx ↦ ?_⟩,
      hCc⟩
    · obtain ⟨i, rfl⟩ := e.surjective u; obtain ⟨j, rfl⟩ := e.surjective v
      exact (hadj_idx i j).mpr
        (hCcl i j ((hmaskC i).mp hu) ((hmaskC j).mp hv) (fun h ↦ huv (congrArg e h)))
    · obtain ⟨i, rfl⟩ := e.surjective x
      have hiC : maskC i = false := Bool.eq_false_iff.mpr fun h ↦ hx ((hmaskC i).mpr h)
      have heq : Γ.neighborFinset (e i) ∩ C =
          (Finset.univ.filter fun j ↦
            maskC j = true ∧ maskS (mulIdx i (invIdx j)) = true).map e.toEmbedding := by
        ext u; obtain ⟨j, rfl⟩ := e.surjective u
        simp [mem_neighborFinset, hadj_idx, hmaskC, and_comm]
      rw [heq, Finset.card_map]; exact hCnex i hiC
  have htop : Γ ≠ ⊤ := fun ht ↦ by
    have hcard_ins : (insert (1 : G) S).card < Fintype.card G := by
      rw [Finset.card_insert_of_notMem h1S_fin, hSc, hcardG]; decide
    obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_ins
    rw [Finset.mem_insert, not_or] at hg
    have hadj : Γ.Adj g 1 := ht ▸ (top_adj g 1).mpr hg.1
    change (rightCayley (S : Set G)).Adj g 1 at hadj
    rw [rightCayley_adj_iff_mem h1S hSS, inv_one, mul_one, Finset.mem_coe] at hadj
    exact hg.2 hadj
  have hN : IsNeumaierWith Γ 24 8 2 1 4 := ⟨htop, hER, ⟨C, hC⟩⟩
  exact ⟨hN, fun hSR ↦
    let ⟨_, hμ⟩ := hN.isStronglyRegular_iff_exists_isSRGWith.mp hSR
    not_isSRGWith_twentyfour_eight_two hμ⟩

/-- Three-cycle `(a b c)` (`a ↦ b ↦ c ↦ a`) in `Equiv.Perm (Fin 4)`. -/
abbrev s4Cyc3 (a b c : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap a b * Equiv.swap b c

/-- Four-cycle `(a b c d)` (`a ↦ b ↦ c ↦ d ↦ a`) in `Equiv.Perm (Fin 4)`. -/
abbrev s4Cyc4 (a b c d : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.swap a b * Equiv.swap b c * Equiv.swap c d

/-- First connection set `S_1` on `Equiv.Perm (Fin 4)` (`0`-based encoding of
`{(1,3)(2,4), (1,4)(2,3), (1,3,4), (1,4,2), (1,4,3), (1,2,4), (1,2,4,3), (1,3,4,2)}`). -/
def s4Set1 : Finset (Equiv.Perm (Fin 4)) :=
  {Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2,
   s4Cyc3 0 2 3, s4Cyc3 0 3 1, s4Cyc3 0 3 2, s4Cyc3 0 1 3, s4Cyc4 0 1 3 2, s4Cyc4 0 2 3 1}

/-- Third connection set `S_3` on `Equiv.Perm (Fin 4)` (`0`-based encoding of
`{(1,4)(2,3), (1,3)(2,4), (1,2,4), (1,4,3), (1,4,2), (1,3,4), (1,4), (2,3)}`). -/
def s4Set3 : Finset (Equiv.Perm (Fin 4)) :=
  {Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 3,
   s4Cyc3 0 1 3, s4Cyc3 0 3 2, s4Cyc3 0 3 1, s4Cyc3 0 2 3, Equiv.swap 0 3, Equiv.swap 1 2}

/-- Generator `a = (1, 1)` of `Multiplicative (ZMod 2) × alternatingGroup (Fin 4)`. -/
def z2a4GenA : Multiplicative (ZMod 2) × alternatingGroup (Fin 4) := (Multiplicative.ofAdd 1, 1)

/-- Generator `b = (0, (0, 1, 2))` of `Multiplicative (ZMod 2) × alternatingGroup (Fin 4)`. -/
def z2a4GenB : Multiplicative (ZMod 2) × alternatingGroup (Fin 4) :=
  (Multiplicative.ofAdd 0, ⟨s4Cyc3 0 1 2, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    (Equiv.Perm.swap_isSwap_iff.mpr (by decide)) (Equiv.Perm.swap_isSwap_iff.mpr (by decide))⟩)

/-- Generator `c = (0, (0, 1)(2, 3))` of `Multiplicative (ZMod 2) × alternatingGroup (Fin 4)`. -/
def z2a4GenC : Multiplicative (ZMod 2) × alternatingGroup (Fin 4) :=
  (Multiplicative.ofAdd 0, ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      (Equiv.Perm.swap_isSwap_iff.mpr (by decide)) (Equiv.Perm.swap_isSwap_iff.mpr (by decide))⟩)

/-- Generator `d = (0, (0, 2)(1, 3))` of `Multiplicative (ZMod 2) × alternatingGroup (Fin 4)`. -/
def z2a4GenD : Multiplicative (ZMod 2) × alternatingGroup (Fin 4) :=
  (Multiplicative.ofAdd 0, ⟨Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      (Equiv.Perm.swap_isSwap_iff.mpr (by decide)) (Equiv.Perm.swap_isSwap_iff.mpr (by decide))⟩)

private lemma z2a4_eq_one_of_eval {g : Multiplicative (ZMod 2) × alternatingGroup (Fin 4)}
    (h1 : g.1 = 1) (h2 : ∀ k : Fin 4, (g.2 : Equiv.Perm (Fin 4)) k = k) : g = 1 :=
  Prod.ext h1 (Subtype.ext (Equiv.ext h2))

/-- Verification of all defining presentation relations of `Z_2 × A_4` on `(z2a4GenA, z2a4GenB,
z2a4GenC, z2a4GenD)`, including `c⁻¹ * b⁻¹ * c * b * d⁻¹ * c⁻¹ = 1` and
`d⁻¹ * b⁻¹ * d * b * c⁻¹ = 1`. -/
theorem z2a4_presentation_relations :
    z2a4GenA ^ 2 = 1 ∧ z2a4GenB ^ 3 = 1 ∧ z2a4GenC ^ 2 = 1 ∧ z2a4GenD ^ 2 = 1 ∧
      z2a4GenA⁻¹ * z2a4GenB⁻¹ * z2a4GenA * z2a4GenB = 1 ∧
      z2a4GenA⁻¹ * z2a4GenC⁻¹ * z2a4GenA * z2a4GenC = 1 ∧
      z2a4GenA⁻¹ * z2a4GenD⁻¹ * z2a4GenA * z2a4GenD = 1 ∧
      z2a4GenD⁻¹ * z2a4GenC⁻¹ * z2a4GenD * z2a4GenC = 1 ∧
      z2a4GenC⁻¹ * z2a4GenB⁻¹ * z2a4GenC * z2a4GenB * z2a4GenD⁻¹ * z2a4GenC⁻¹ = 1 ∧
      z2a4GenD⁻¹ * z2a4GenB⁻¹ * z2a4GenD * z2a4GenB * z2a4GenC⁻¹ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact z2a4_eq_one_of_eval (by decide) (fun k ↦ by revert k; decide)

/-- Second connection set `S_2 = {c*d, a*d, d, b*c*d, b*c, b^2*d, b^2*c*d, a*c}` on
`Multiplicative (ZMod 2) × alternatingGroup (Fin 4)`. -/
def z2a4Set2 : Finset (Multiplicative (ZMod 2) × alternatingGroup (Fin 4)) :=
  {z2a4GenC * z2a4GenD, z2a4GenA * z2a4GenD, z2a4GenD, z2a4GenB * z2a4GenC * z2a4GenD,
   z2a4GenB * z2a4GenC, z2a4GenB ^ 2 * z2a4GenD, z2a4GenB ^ 2 * z2a4GenC * z2a4GenD,
   z2a4GenA * z2a4GenC}

/-- Fourth connection set `S_4 = {a, b, c, d, b*c*d, b^2, a*c, b^2*d}` on
`Multiplicative (ZMod 2) × alternatingGroup (Fin 4)`. -/
def z2a4Set4 : Finset (Multiplicative (ZMod 2) × alternatingGroup (Fin 4)) :=
  {z2a4GenA, z2a4GenB, z2a4GenC, z2a4GenD, z2a4GenB * z2a4GenC * z2a4GenD, z2a4GenB ^ 2,
   z2a4GenA * z2a4GenC, z2a4GenB ^ 2 * z2a4GenD}

private def a4Perms : Fin 12 → Equiv.Perm (Fin 4)
  | 0 => 1 | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 2 => Equiv.swap 0 2 * Equiv.swap 1 3 | 3 => Equiv.swap 0 3 * Equiv.swap 1 2
  | 4 => s4Cyc3 0 1 2 | 5 => s4Cyc3 0 2 1 | 6 => s4Cyc3 0 1 3 | 7 => s4Cyc3 0 3 1
  | 8 => s4Cyc3 0 2 3 | 9 => s4Cyc3 0 3 2 | 10 => s4Cyc3 1 2 3 | 11 => s4Cyc3 1 3 2

private lemma a4Perms_mem (i : Fin 12) : a4Perms i ∈ alternatingGroup (Fin 4) := by
  fin_cases i
  · exact Subgroup.one_mem _
  all_goals
    dsimp only [a4Perms, s4Cyc3]
    exact Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      (Equiv.Perm.swap_isSwap_iff.mpr (by decide)) (Equiv.Perm.swap_isSwap_iff.mpr (by decide))

private def s4Perms : Fin 24 → Equiv.Perm (Fin 4) := fun i ↦
  if h : i.1 < 12 then a4Perms ⟨i.1, h⟩ else Equiv.swap 0 1 * a4Perms ⟨i.1 - 12, by omega⟩

private def s4InvIdxOfEval : Fin 4 → Fin 4 → Fin 4 → Fin 24
  | 0, 1, 2 => 0 | 1, 0, 3 => 1 | 2, 3, 0 => 2 | 3, 2, 1 => 3
  | 1, 2, 0 => 4 | 2, 0, 1 => 5 | 1, 3, 2 => 6 | 3, 0, 2 => 7
  | 2, 1, 3 => 8 | 3, 1, 0 => 9 | 0, 2, 3 => 10 | 0, 3, 1 => 11
  | 1, 0, 2 => 12 | 0, 1, 3 => 13 | 2, 3, 1 => 14 | 3, 2, 0 => 15
  | 0, 2, 1 => 16 | 2, 1, 0 => 17 | 0, 3, 2 => 18 | 3, 1, 2 => 19
  | 2, 0, 3 => 20 | 3, 0, 1 => 21 | 1, 2, 3 => 22 | 1, 3, 0 => 23 | _, _, _ => 0

private def s4ToFin24 (σ : Equiv.Perm (Fin 4)) : Fin 24 := s4InvIdxOfEval (σ 0) (σ 1) (σ 2)

private lemma s4Perms_inj : Function.Injective s4Perms := fun i j h ↦ by
  have hf : ∀ k : Fin 4, s4Perms i k = s4Perms j k := fun k ↦ congrArg (fun σ ↦ σ k) h
  revert i j hf; decide

private noncomputable def equivPerm4 : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  Equiv.ofBijective s4Perms ((Fintype.bijective_iff_injective_and_card s4Perms).mpr
    ⟨s4Perms_inj, by rw [Fintype.card_perm, Fintype.card_fin]; decide⟩)

private def s4MulIdx (i j : Fin 24) : Fin 24 := s4ToFin24 (s4Perms i * s4Perms j)
private def s4InvIdx (i : Fin 24) : Fin 24 := s4ToFin24 (s4Perms i)⁻¹

private lemma equivPerm4_zero : equivPerm4 0 = 1 :=
  Equiv.ext fun k ↦ by change s4Perms 0 k = (1 : Equiv.Perm (Fin 4)) k; revert k; decide

private lemma equivPerm4_mul (i j : Fin 24) :
    equivPerm4 (s4MulIdx i j) = equivPerm4 i * equivPerm4 j :=
  Equiv.ext fun k ↦ by
    change s4Perms (s4MulIdx i j) k = (s4Perms i * s4Perms j) k; revert i j k; decide

private lemma equivPerm4_inv (i : Fin 24) : equivPerm4 (s4InvIdx i) = (equivPerm4 i)⁻¹ :=
  Equiv.ext fun k ↦ by change s4Perms (s4InvIdx i) k = (s4Perms i)⁻¹ k; revert i k; decide

private def z2a4Fun : Fin 24 → Multiplicative (ZMod 2) × alternatingGroup (Fin 4) := fun i ↦
  if h : i.1 < 12 then (Multiplicative.ofAdd 0, ⟨a4Perms ⟨i.1, h⟩, a4Perms_mem _⟩)
  else (Multiplicative.ofAdd 1, ⟨a4Perms ⟨i.1 - 12, by omega⟩, a4Perms_mem _⟩)

private lemma z2a4Fun_inj : Function.Injective z2a4Fun := fun i j h ↦ by
  have h1 := congrArg Prod.fst h
  have h2 : ∀ k : Fin 4, ((z2a4Fun i).2 : Equiv.Perm (Fin 4)) k =
      ((z2a4Fun j).2 : Equiv.Perm (Fin 4)) k :=
    fun k ↦ congrArg (fun x ↦ (x.2 : Equiv.Perm (Fin 4)) k) h
  revert i j h1 h2; decide

private noncomputable def equivZ2A4 : Fin 24 ≃ Multiplicative (ZMod 2) × alternatingGroup (Fin 4) :=
  Equiv.ofBijective z2a4Fun ((Fintype.bijective_iff_injective_and_card z2a4Fun).mpr
    ⟨z2a4Fun_inj, by
      rw [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, card_alternatingGroup,
        Fintype.card_fin]; decide⟩)

private def z2a4ToFin24 (g : Multiplicative (ZMod 2) × alternatingGroup (Fin 4)) : Fin 24 :=
  let idx := (s4ToFin24 g.2.1).1 % 12
  if (Multiplicative.toAdd g.1).val = 0 then ⟨idx, by omega⟩ else ⟨idx + 12, by omega⟩

private def z2a4MulIdx (i j : Fin 24) : Fin 24 := z2a4ToFin24 (z2a4Fun i * z2a4Fun j)
private def z2a4InvIdx (i : Fin 24) : Fin 24 := z2a4ToFin24 (z2a4Fun i)⁻¹

private lemma equivZ2A4_zero : equivZ2A4 0 = 1 :=
  z2a4_eq_one_of_eval (by decide) (fun k ↦ by
    change ((z2a4Fun 0).2 : Equiv.Perm (Fin 4)) k = k; revert k; decide)

private lemma equivZ2A4_mul (i j : Fin 24) :
    equivZ2A4 (z2a4MulIdx i j) = equivZ2A4 i * equivZ2A4 j := by
  change z2a4Fun (z2a4MulIdx i j) = z2a4Fun i * z2a4Fun j
  refine Prod.ext (by revert i j; decide) (Subtype.ext (Equiv.ext fun k ↦ ?_))
  change ((z2a4Fun (z2a4MulIdx i j)).2 : Equiv.Perm (Fin 4)) k =
    (((z2a4Fun i).2 : Equiv.Perm (Fin 4)) * ((z2a4Fun j).2 : Equiv.Perm (Fin 4))) k
  revert i j k; decide

private lemma equivZ2A4_inv (i : Fin 24) : equivZ2A4 (z2a4InvIdx i) = (equivZ2A4 i)⁻¹ := by
  change z2a4Fun (z2a4InvIdx i) = (z2a4Fun i)⁻¹
  refine Prod.ext (by revert i; decide) (Subtype.ext (Equiv.ext fun k ↦ ?_))
  change ((z2a4Fun (z2a4InvIdx i)).2 : Equiv.Perm (Fin 4)) k =
    ((z2a4Fun i).2 : Equiv.Perm (Fin 4))⁻¹ k
  revert i k; decide

private lemma perm4_eq_iff (σ τ : Equiv.Perm (Fin 4)) : σ = τ ↔ ∀ k : Fin 4, σ k = τ k :=
  ⟨fun h k ↦ congrArg (fun f ↦ f k) h, Equiv.ext⟩

private lemma z2a4_eq_iff (x y : Multiplicative (ZMod 2) × alternatingGroup (Fin 4)) :
    x = y ↔ x.1 = y.1 ∧ ∀ k : Fin 4, (x.2 : Equiv.Perm (Fin 4)) k = (y.2 : Equiv.Perm (Fin 4)) k :=
  ⟨fun h ↦ ⟨congrArg Prod.fst h, fun k ↦ congrArg (fun z ↦ (z.2 : Equiv.Perm (Fin 4)) k) h⟩,
   fun ⟨h1, h2⟩ ↦ Prod.ext h1 (Subtype.ext (Equiv.ext h2))⟩

private def maskOfList (L : List (Fin 24)) (i : Fin 24) : Bool := L.contains i

/-- First `(24, 8, 2; 1, 4)` strictly Neumaier Cayley graph `Cay(S_4, S_1)`, with `(4, 1)`-regular
clique `{1, (0,3)(1,2), (0,1,3,2), (0,2,3,1)}`. -/
theorem witness_cayley_s4_set1 :
    let Γ := rightCayley (s4Set1 : Set (Equiv.Perm (Fin 4)))
    IsNeumaierWith Γ 24 8 2 1 4 ∧ ¬ Γ.IsStronglyRegular :=
  isNeumaierWith_twentyfour_of_table
    (C := {1, Equiv.swap 0 3 * Equiv.swap 1 2, s4Cyc4 0 1 3 2, s4Cyc4 0 2 3 1})
    equivPerm4 s4MulIdx s4InvIdx (maskOfList [2, 3, 6, 7, 8, 9, 20, 23])
    (maskOfList [0, 3, 20, 23]) equivPerm4_zero equivPerm4_mul equivPerm4_inv
    (fun i ↦ by change s4Perms i ∈ s4Set1 ↔ _
                simp only [s4Set1, Finset.mem_insert, Finset.mem_singleton, perm4_eq_iff]
                revert i; decide)
    (fun i ↦ by change s4Perms i ∈ ({1, Equiv.swap 0 3 * Equiv.swap 1 2, s4Cyc4 0 1 3 2,
                  s4Cyc4 0 2 3 1} : Finset _) ↔ _
                simp only [Finset.mem_insert, Finset.mem_singleton, perm4_eq_iff]; revert i; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Second `(24, 8, 2; 1, 4)` strictly Neumaier Cayley graph `Cay(Z_2 × A_4, S_2)`, with
`(4, 1)`-regular clique `{1, c*d, a*d, a*c}`. -/
theorem witness_cayley_z2a4_set2 :
    let Γ := rightCayley
      (z2a4Set2 : Set (Multiplicative (ZMod 2) × alternatingGroup (Fin 4)))
    IsNeumaierWith Γ 24 8 2 1 4 ∧ ¬ Γ.IsStronglyRegular :=
  isNeumaierWith_twentyfour_of_table
    (C := {1, z2a4GenC * z2a4GenD, z2a4GenA * z2a4GenD, z2a4GenA * z2a4GenC})
    equivZ2A4 z2a4MulIdx z2a4InvIdx (maskOfList [2, 3, 6, 7, 8, 9, 13, 14])
    (maskOfList [0, 3, 13, 14]) equivZ2A4_zero equivZ2A4_mul equivZ2A4_inv
    (fun i ↦ by change z2a4Fun i ∈ z2a4Set2 ↔ _
                simp only [z2a4Set2, Finset.mem_insert, Finset.mem_singleton, z2a4_eq_iff]
                revert i; decide)
    (fun i ↦ by change z2a4Fun i ∈ ({1, z2a4GenC * z2a4GenD, z2a4GenA * z2a4GenD,
                  z2a4GenA * z2a4GenC} : Finset _) ↔ _
                simp only [Finset.mem_insert, Finset.mem_singleton, z2a4_eq_iff]; revert i; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Third `(24, 8, 2; 1, 4)` strictly Neumaier Cayley graph `Cay(S_4, S_3)`, with `(4, 1)`-regular
clique `{1, (0,3)(1,2), (0,3), (1,2)}`. -/
theorem witness_cayley_s4_set3 :
    let Γ := rightCayley (s4Set3 : Set (Equiv.Perm (Fin 4)))
    IsNeumaierWith Γ 24 8 2 1 4 ∧ ¬ Γ.IsStronglyRegular :=
  isNeumaierWith_twentyfour_of_table
    (C := {1, Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.swap 0 3, Equiv.swap 1 2})
    equivPerm4 s4MulIdx s4InvIdx (maskOfList [2, 3, 6, 7, 8, 9, 16, 19])
    (maskOfList [0, 3, 16, 19]) equivPerm4_zero equivPerm4_mul equivPerm4_inv
    (fun i ↦ by change s4Perms i ∈ s4Set3 ↔ _
                simp only [s4Set3, Finset.mem_insert, Finset.mem_singleton, perm4_eq_iff]
                revert i; decide)
    (fun i ↦ by change s4Perms i ∈ ({1, Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.swap 0 3,
                  Equiv.swap 1 2} : Finset _) ↔ _
                simp only [Finset.mem_insert, Finset.mem_singleton, perm4_eq_iff]; revert i; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Fourth `(24, 8, 2; 1, 4)` strictly Neumaier Cayley graph `Cay(Z_2 × A_4, S_4)`, with
`(4, 1)`-regular clique `{1, a, c, a*c}`. -/
theorem witness_cayley_z2a4_set4 :
    let Γ := rightCayley
      (z2a4Set4 : Set (Multiplicative (ZMod 2) × alternatingGroup (Fin 4)))
    IsNeumaierWith Γ 24 8 2 1 4 ∧ ¬ Γ.IsStronglyRegular :=
  isNeumaierWith_twentyfour_of_table
    (C := {1, z2a4GenA, z2a4GenC, z2a4GenA * z2a4GenC})
    equivZ2A4 z2a4MulIdx z2a4InvIdx (maskOfList [1, 2, 4, 5, 6, 7, 12, 13])
    (maskOfList [0, 1, 12, 13]) equivZ2A4_zero equivZ2A4_mul equivZ2A4_inv
    (fun i ↦ by change z2a4Fun i ∈ z2a4Set4 ↔ _
                simp only [z2a4Set4, Finset.mem_insert, Finset.mem_singleton, z2a4_eq_iff]
                revert i; decide)
    (fun i ↦ by change z2a4Fun i ∈ ({1, z2a4GenA, z2a4GenC, z2a4GenA * z2a4GenC} : Finset _) ↔ _
                simp only [Finset.mem_insert, Finset.mem_singleton, z2a4_eq_iff]; revert i; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every Neumaier Cayley graph of valency `8` has parameters `(n, 8, l; a, c)` with `(n, l, a, c)`
in `{(16, 0, 1, 2), (12, 4, 2, 3), (24, 2, 1, 4), (25, 3, 1, 5), (10, 6, 4, 5)}` (ruling out
`(15, 4, 2, 5)` via `no_neumaier_cayley_fifteen_eight`). -/
theorem valency_eight_cayley_feasible {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} [DecidableRel (rightCayley S).Adj] {n l a c : ℕ}
    (hN : IsNeumaierWith (rightCayley S) n 8 l a c) :
    (n, l, a, c) ∈
      ({(16, 0, 1, 2), (12, 4, 2, 3), (24, 2, 1, 4), (25, 3, 1, 5),
        (10, 6, 4, 5)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
  have hf := valency_eight_feasible hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf ⊢
  rcases hf with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, h''⟩
    rcases Prod.mk.inj h'' with ⟨rfl, rfl⟩
    exact (no_neumaier_cayley_fifteen_eight S hN).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end StrictlyNeumaierTwentyFour

end Papers.arxiv_2308_11572
