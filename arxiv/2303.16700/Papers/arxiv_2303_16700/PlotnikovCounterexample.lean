module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v2), https://arxiv.org/abs/2303.16700v2.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2303_16700.OrderTypes
public import Papers.arxiv_2303_16700.PlotnikovCriterion

/-!
# Counterexample to Plotnikov's Hamiltonicity Criterion via a Minor of $D(C_6)$

Complete formalization of Theorem 13, Figure 2, and the
$D(C_6)$ contraction-minor construction in Section 3 (`\label{s:plotnikov}`, `Hamiltonicity.tex`,
lines 474–497) of J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro, *Disjointness graphs of
segments in $\mathbb{R}^2$ are almost all hamiltonian* (`arXiv:2303.16700v2`).

We construct the explicit $9$-vertex, $15$-edge counterexample graph $H$ from Figure 2
(`plotnikovGraph`), prove that $H$ is $2$-vertex-connected, non-Hamiltonian, has independence
number $\alpha(H) = 3$, and leaves at most $2$ connected components after any $2$-vertex deletion
(hence satisfies Plotnikov's separator bound and refutes `PlotnikovCriterion (Fin 9)`), and
realize $H$ explicitly as a `SimpleGraph.IsMinor`, `SimpleGraph.IsStepMinor`, and spanning
`deleteEdges` + `quotientGraph` contraction minor of $D(C_6)$ (`segmentDisjointnessGraph`
`convexHexagon`).

## Main declarations

- **Explicit $9$-vertex counterexample graph (`plotnikovGraph`)**:
  - `plotnikovGraph`, `instDecidableRelPlotnikovGraphAdj`, `plotnikovGraph_adj`: the $9$-vertex,
    $15$-edge graph on `Fin 9` formed by the five triangles `{0, 1, 2}`, `{3, 4, 5}`, `{6, 7, 8}`,
    `{0, 3, 6}`, and `{2, 5, 8}` (`v₁..v₉` indexed as `0..8`).
  - `isVertexConnected_two_plotnikovGraph`, `connected_plotnikovGraph`: $2$-vertex-connectivity
    and connectedness of `plotnikovGraph`.
  - `not_isHamiltonian_plotnikovGraph`, `not_hasSpanningCycle_plotnikovGraph`: non-Hamiltonicity
    and absence of spanning cycles in `plotnikovGraph`.
  - `indepNum_plotnikovGraph`, `card_connectedComponent_compl_two_le_two_plotnikovGraph`:
    exact independence number $\alpha(H) = 3$ and $2$-vertex-deletion component bound $\leq 2$.
  - `satisfiesPlotnikovBound_plotnikovGraph`, `plotnikovGraph_counterexample`,
    `not_plotnikovCriterion_fin_nine`: refutation of Plotnikov's criterion on `Fin 9`.
- **Canonical minor & contraction realization in $D(C_6)$**:
  - `plotnikovBranchSet`, `plotnikovBranchSet_iUnion`, `isMinorModel_plotnikovGraph_convexHexagon`,
    `isMinor_plotnikovGraph_convexHexagon`, `isStepMinor_plotnikovGraph_convexHexagon`,
    `exists_deleteEdges_quotientGraph_iso_plotnikovGraph`: explicit $9$-bag connected-fiber minor
    model, `SimpleGraph.IsMinor`, `SimpleGraph.IsStepMinor`, and spanning edge-deletion quotient
    realization of `plotnikovGraph` in `segmentDisjointnessGraph convexHexagon`.

## Source correspondence

- Section 3 (`Hamiltonicity.tex`, lines 474–484, Theorem 13 `\label{thm2}` and Figure 2
  `\label{fig:grapg_G}`):
  - `plotnikovGraph`, `isVertexConnected_two_plotnikovGraph`, `connected_plotnikovGraph`,
    `not_isHamiltonian_plotnikovGraph`, `not_hasSpanningCycle_plotnikovGraph`,
    `indepNum_plotnikovGraph`, `card_connectedComponent_compl_two_le_two_plotnikovGraph`,
    `satisfiesPlotnikovBound_plotnikovGraph`, `plotnikovGraph_counterexample`,
    `not_plotnikovCriterion_fin_nine`.
- Section 3 (`Hamiltonicity.tex`, lines 488–489, contraction minor of $D(C_6)$):
  - `plotnikovBranchSet`, `isMinorModel_plotnikovGraph_convexHexagon`,
    `isMinor_plotnikovGraph_convexHexagon`, `isStepMinor_plotnikovGraph_convexHexagon`,
    `exists_deleteEdges_quotientGraph_iso_plotnikovGraph`.

## Formalization notes

See `PlotnikovCriterion` (and `Papers/arxiv_2303_16700/README.md`, `## Formalization Notes`) for
the singleton independent set ($|X| = 1$) boundary note in Statement 12.
Theorem 13 and Figure 2 formalized here hold without
modification.
-/

public section

namespace Papers.arxiv_2303_16700

open SimpleGraph

/-! ### 1. The $9$-Vertex Counterexample Graph and Refutation of Plotnikov's Criterion -/

section CounterexampleGraph

/-- Explicit `9`-vertex, `15`-edge simple graph from Figure 2 of the
preprint, formed by the five triangles `{0, 1, 2}`, `{3, 4, 5}`, `{6, 7, 8}`, `{0, 3, 6}`, and
`{2, 5, 8}` (`v₁..v₉` indexed as `0..8`), serving as a counterexample to Plotnikov's
Hamiltonicity criterion. -/
@[expose] def plotnikovGraph : SimpleGraph (Fin 9) where
  Adj u v :=
    (match u.val, v.val with
      | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => true
      | 3, 4 | 4, 3 | 3, 5 | 5, 3 | 4, 5 | 5, 4 => true
      | 6, 7 | 7, 6 | 6, 8 | 8, 6 | 7, 8 | 8, 7 => true
      | 0, 3 | 3, 0 | 0, 6 | 6, 0 | 3, 6 | 6, 3 => true
      | 2, 5 | 5, 2 | 2, 8 | 8, 2 | 5, 8 | 8, 5 => true
      | _, _ => false) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `plotnikovGraph`. -/
instance instDecidableRelPlotnikovGraphAdj : DecidableRel plotnikovGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (match u.val, v.val with
      | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => true
      | 3, 4 | 4, 3 | 3, 5 | 5, 3 | 4, 5 | 5, 4 => true
      | 6, 7 | 7, 6 | 6, 8 | 8, 6 | 7, 8 | 8, 7 => true
      | 0, 3 | 3, 0 | 0, 6 | 6, 0 | 3, 6 | 6, 3 => true
      | 2, 5 | 5, 2 | 2, 8 | 8, 2 | 5, 8 | 8, 5 => true
      | _, _ => false) = true))

/-- Explicit edge characterization of `plotnikovGraph`. -/
theorem plotnikovGraph_adj (u v : Fin 9) :
    plotnikovGraph.Adj u v ↔
      ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∨
      ((u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
        (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)) ∨
      ((u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 6) ∨ (u = 6 ∧ v = 8) ∨ (u = 8 ∧ v = 6) ∨
        (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7)) ∨
      ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 0) ∨
        (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3)) ∨
      ((u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨ (u = 2 ∧ v = 8) ∨ (u = 8 ∧ v = 2) ∨
        (u = 5 ∧ v = 8) ∨ (u = 8 ∧ v = 5)) := by
  fin_cases u <;> fin_cases v <;> decide

private def plotnikovSingleHub (w : Fin 9) : Fin 9 :=
  if w = 0 then 3 else 0

private lemma plotnikovSingleHub_ne (w : Fin 9) : plotnikovSingleHub w ≠ w := by
  fin_cases w <;> decide

private def plotnikovPairHubs (a b : Fin 9) : Fin 9 × Fin 9 :=
  if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then (1, 3)
  else if (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) then (4, 0)
  else if (a = 6 ∧ b = 8) ∨ (a = 8 ∧ b = 6) then (7, 0)
  else if a ≠ 0 ∧ b ≠ 0 then (0, 0)
  else if a ≠ 3 ∧ b ≠ 3 then (3, 3)
  else (6, 6)

private def plotnikovStepMask (a b : Fin 9) (S : Fin 9 → Bool) (u : Fin 9) : Bool :=
  (u != a) && (u != b) &&
    (S u || (List.finRange 9).any (fun m ↦ S m && decide (plotnikovGraph.Adj u m)))

private def plotnikovReachMask : ℕ → Fin 9 → Fin 9 → Fin 9 → Fin 9 → Bool
  | 0, a, b, r, u => (u == r) && (u != a) && (u != b)
  | k + 1, a, b, r, u => plotnikovStepMask a b (plotnikovReachMask k a b r) u

private lemma plotnikovReachMask_sound (k : ℕ) {a b r u : Fin 9}
    (hr : r ∈ ({a, b}ᶜ : Set (Fin 9))) (h : plotnikovReachMask k a b r u = true) :
    ∃ hu : u ∈ ({a, b}ᶜ : Set (Fin 9)),
      (plotnikovGraph.induce ({a, b}ᶜ : Set (Fin 9))).Reachable ⟨u, hu⟩ ⟨r, hr⟩ := by
  induction k generalizing u with
  | zero =>
    simp only [plotnikovReachMask, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with ⟨⟨rfl, hua⟩, hub⟩
    exact ⟨hr, .refl _⟩
  | succ k ih =>
    simp only [plotnikovReachMask, plotnikovStepMask, Bool.and_eq_true, bne_iff_ne,
      Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨⟨hua, hub⟩, hprev | ⟨m, -, hmS, hadj⟩⟩
    · exact ih hprev
    · obtain ⟨hm, hreach⟩ := ih hmS
      have hu : u ∈ ({a, b}ᶜ : Set (Fin 9)) := by simp [hua, hub]
      exact ⟨hu, (Adj.reachable (G := plotnikovGraph.induce ({a, b}ᶜ : Set (Fin 9)))
        (u := ⟨u, hu⟩) (v := ⟨m, hm⟩) (of_decide_eq_true hadj)).trans hreach⟩

private lemma plotnikovSingleHub_cover (w v : Fin 9) (hv : v ≠ w) :
    plotnikovReachMask 3 w w (plotnikovSingleHub w) v = true := by
  revert w v hv
  decide

private lemma preconnected_compl_singleton_plotnikovGraph (w : Fin 9) :
    (plotnikovGraph.induce ({w}ᶜ : Set (Fin 9))).Preconnected := by
  have hpair : ({w, w}ᶜ : Set (Fin 9)) = ({w}ᶜ : Set (Fin 9)) := by
    rw [Set.pair_eq_singleton]
  have hr : plotnikovSingleHub w ∈ ({w, w}ᶜ : Set (Fin 9)) := by
    rw [hpair]
    exact plotnikovSingleHub_ne w
  have hreach_hub : ∀ u : ↥({w, w}ᶜ : Set (Fin 9)),
      (plotnikovGraph.induce ({w, w}ᶜ : Set (Fin 9))).Reachable u
        ⟨plotnikovSingleHub w, hr⟩ := by
    rintro ⟨u, hu⟩
    have huw : u ≠ w := by
      rw [hpair] at hu
      exact hu
    obtain ⟨_, hreach⟩ := plotnikovReachMask_sound 3 hr (plotnikovSingleHub_cover w u huw)
    exact hreach
  have hpre : (plotnikovGraph.induce ({w, w}ᶜ : Set (Fin 9))).Preconnected :=
    fun x y ↦ (hreach_hub x).trans (hreach_hub y).symm
  have hsub : ({w, w}ᶜ : Set (Fin 9)) ⊆ ({w}ᶜ : Set (Fin 9)) := by simp
  intro u v
  exact Reachable.map (plotnikovGraph.induceHomOfLE hsub).toHom
    (hpre ⟨u.1, hpair.symm ▸ u.2⟩ ⟨v.1, hpair.symm ▸ v.2⟩)

/-- The `9`-vertex graph `plotnikovGraph` is `2`-vertex-connected. -/
theorem isVertexConnected_two_plotnikovGraph : plotnikovGraph.IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨by simp only [ENat.card_eq_coe_natCard, Nat.card_fin]; decide, fun s hs ↦ ?_⟩
  have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
  intro u v
  by_cases hsemp : s = ∅
  · subst hsemp
    have hex : ∀ u1 v1 : Fin 9, ∃ w : Fin 9, w ≠ u1 ∧ w ≠ v1 := by decide
    obtain ⟨w, hwu, hwv⟩ := hex u.1 v.1
    obtain ⟨p⟩ :=
      preconnected_compl_singleton_plotnikovGraph w ⟨u.1, hwu.symm⟩ ⟨v.1, hwv.symm⟩
    let emb : plotnikovGraph.induce ({w}ᶜ : Set (Fin 9)) ↪g plotnikovGraph := Embedding.induce _
    exact ⟨(p.map emb.toHom).induce _ fun _ _ ↦ Set.notMem_empty _⟩
  · obtain ⟨w, hws⟩ := Set.nonempty_iff_ne_empty.mpr hsemp
    have hs_sub : s ⊆ {w} := fun z hz ↦ hsub hz hws
    have hc_sub : ({w}ᶜ : Set (Fin 9)) ⊆ sᶜ := Set.compl_subset_compl.mpr hs_sub
    have huw : u.1 ∈ ({w}ᶜ : Set (Fin 9)) := fun h ↦ u.2 (h ▸ hws)
    have hvw : v.1 ∈ ({w}ᶜ : Set (Fin 9)) := fun h ↦ v.2 (h ▸ hws)
    exact (preconnected_compl_singleton_plotnikovGraph w ⟨u.1, huw⟩ ⟨v.1, hvw⟩).map
      (plotnikovGraph.induceHomOfLE hc_sub).toHom

/-- The `9`-vertex graph `plotnikovGraph` is connected. -/
theorem connected_plotnikovGraph : plotnikovGraph.Connected :=
  isVertexConnected_two_plotnikovGraph.connected (by decide)

private lemma plotnikovGraph_nbr_mem_tri_or {u v : Fin 9} (hadj : plotnikovGraph.Adj u v) :
    (u = 1 → v = 0 ∨ v = 2) ∧
    (u = 4 → v = 3 ∨ v = 5) ∧
    (u = 7 → v = 6 ∨ v = 8) ∧
    (u = 0 → v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 6) ∧
    (u = 3 → v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6) ∧
    (u = 6 → v = 0 ∨ v = 3 ∨ v = 7 ∨ v = 8) := by
  revert u v hadj
  decide

/-- `plotnikovGraph` is not Hamiltonian: any spanning `9`-cycle subgraph `C ≤ plotnikovGraph`
must contain the two edges at each degree-`2` vertex (`1, 4, 7`), forcing `C` to avoid the
triangle bases `02, 35, 68` by connectedness and leaving either `3` or `6` with at most one cycle
neighbor. -/
theorem not_isHamiltonian_plotnikovGraph : ¬ plotnikovGraph.IsHamiltonian := by
  intro hHam
  rw [isHamiltonian_iff_cycleGraph_isContained (by decide), Fintype.card_fin] at hHam
  rcases hHam with ⟨f⟩
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp f.injective
  let e : Fin 9 ≃ Fin 9 := Equiv.ofBijective f hbij
  let C : SimpleGraph (Fin 9) := (cycleGraph 9).comap e.symm
  have hC_le : C ≤ plotnikovGraph := by
    intro u v huv
    have hadj : plotnikovGraph.Adj (f (e.symm u)) (f (e.symm v)) := f.toHom.map_adj huv
    have heu : f (e.symm u) = u := e.apply_symm_apply u
    have hev : f (e.symm v) = v := e.apply_symm_apply v
    rwa [heu, hev] at hadj
  let isoC : C ≃g cycleGraph 9 := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  have hC_conn : C.Connected := isoC.connected_iff.mpr connected_cycleGraph_add_one
  have hcyc : ∀ i w : Fin 9, (cycleGraph 9).Adj i w ↔ w = i - 1 ∨ w = i + 1 := by decide
  have hcyc_ne : ∀ i : Fin 9, i - 1 ≠ i + 1 := by decide
  have hC_deg2 :
      ∀ u : Fin 9, ∃ v₁ v₂ : Fin 9, v₁ ≠ v₂ ∧ ∀ w : Fin 9, C.Adj u w ↔ w = v₁ ∨ w = v₂ := by
    intro u
    refine ⟨e (e.symm u - 1), e (e.symm u + 1), e.injective.ne (hcyc_ne _), fun w ↦ ?_⟩
    change (cycleGraph 9).Adj (e.symm u) (e.symm w) ↔ _
    rw [hcyc]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (e.symm_apply_eq.mp h1))
        (fun h2 ↦ Or.inr (e.symm_apply_eq.mp h2)),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (e.symm_apply_eq.mpr h1))
        (fun h2 ↦ Or.inr (e.symm_apply_eq.mpr h2))⟩
  have hC_other : ∀ u a : Fin 9, ∃ b : Fin 9, b ≠ a ∧ C.Adj u b := by
    intro u a
    obtain ⟨v₁, v₂, hne, hv⟩ := hC_deg2 u
    by_cases h1 : v₁ = a
    · exact ⟨v₂, h1 ▸ hne.symm, (hv v₂).mpr (Or.inr rfl)⟩
    · exact ⟨v₁, h1, (hv v₁).mpr (Or.inl rfl)⟩
  have hC_no_third : ∀ {u a b c : Fin 9},
      C.Adj u a → C.Adj u b → a ≠ b → C.Adj u c → c = a ∨ c = b := by
    intro u a b c ha hb hab hc
    obtain ⟨v₁, v₂, _, hv⟩ := hC_deg2 u
    have ha' := (hv a).mp ha
    have hb' := (hv b).mp hb
    have hc' := (hv c).mp hc
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases hc' with rfl | rfl <;> tauto
  have h10 : C.Adj 1 0 := by
    obtain ⟨b, hb2, h1b⟩ := hC_other 1 2
    rcases (plotnikovGraph_nbr_mem_tri_or (hC_le h1b)).1 rfl with rfl | rfl
    · exact h1b
    · exact False.elim (hb2 rfl)
  have h12 : C.Adj 1 2 := by
    obtain ⟨b, hb0, h1b⟩ := hC_other 1 0
    have hmem := (plotnikovGraph_nbr_mem_tri_or (hC_le h1b)).1 rfl
    rcases hmem with rfl | rfl
    · exact False.elim (hb0 rfl)
    · exact h1b
  have h43 : C.Adj 4 3 := by
    obtain ⟨b, hb5, h4b⟩ := hC_other 4 5
    have hmem := (plotnikovGraph_nbr_mem_tri_or (hC_le h4b)).2.1 rfl
    rcases hmem with rfl | rfl
    · exact h4b
    · exact False.elim (hb5 rfl)
  have h45 : C.Adj 4 5 := by
    obtain ⟨b, hb3, h4b⟩ := hC_other 4 3
    have hmem := (plotnikovGraph_nbr_mem_tri_or (hC_le h4b)).2.1 rfl
    rcases hmem with rfl | rfl
    · exact False.elim (hb3 rfl)
    · exact h4b
  have h76 : C.Adj 7 6 := by
    obtain ⟨b, hb8, h7b⟩ := hC_other 7 8
    have hmem := (plotnikovGraph_nbr_mem_tri_or (hC_le h7b)).2.2.1 rfl
    rcases hmem with rfl | rfl
    · exact h7b
    · exact False.elim (hb8 rfl)
  have h78 : C.Adj 7 8 := by
    obtain ⟨b, hb6, h7b⟩ := hC_other 7 6
    have hmem := (plotnikovGraph_nbr_mem_tri_or (hC_le h7b)).2.2.1 rfl
    rcases hmem with rfl | rfl
    · exact False.elim (hb6 rfl)
    · exact h7b
  have hclosed : ∀ (S : Finset (Fin 9)) (a b : Fin 9),
      a ∈ S → b ∉ S → (∀ u ∈ S, ∀ v : Fin 9, C.Adj u v → v ∈ S) → False := by
    intro S a b ha hb hcl
    obtain ⟨p⟩ := hC_conn.preconnected a b
    have hmem : ∀ {x y : Fin 9} (q : C.Walk x y), x ∈ S → y ∈ S := by
      intro x y q hx
      induction q with
      | nil => exact hx
      | cons hadj _ ih => exact ih (hcl _ hx _ hadj)
    exact hb (hmem p ha)
  have hnot02 : ¬ C.Adj 0 2 := by
    intro h02
    refine hclosed {0, 1, 2} 0 3 (by decide) (by decide) fun u hu v huv ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · rcases hC_no_third h10.symm h02 (by decide) huv with rfl | rfl <;> tauto
    · rcases (plotnikovGraph_nbr_mem_tri_or (hC_le huv)).1 rfl with rfl | rfl <;> tauto
    · rcases hC_no_third h12.symm h02.symm (by decide) huv with rfl | rfl <;> tauto
  have hnot35 : ¬ C.Adj 3 5 := by
    intro h35
    refine hclosed {3, 4, 5} 3 0 (by decide) (by decide) fun u hu v huv ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · rcases hC_no_third h43.symm h35 (by decide) huv with rfl | rfl <;> tauto
    · rcases (plotnikovGraph_nbr_mem_tri_or (hC_le huv)).2.1 rfl with rfl | rfl <;> tauto
    · rcases hC_no_third h45.symm h35.symm (by decide) huv with rfl | rfl <;> tauto
  have hnot68 : ¬ C.Adj 6 8 := by
    intro h68
    refine hclosed {6, 7, 8} 6 0 (by decide) (by decide) fun u hu v huv ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · rcases hC_no_third h76.symm h68 (by decide) huv with rfl | rfl <;> tauto
    · rcases (plotnikovGraph_nbr_mem_tri_or (hC_le huv)).2.2.1 rfl with rfl | rfl <;> tauto
    · rcases hC_no_third h78.symm h68.symm (by decide) huv with rfl | rfl <;> tauto
  obtain ⟨w₀, hw₀_ne1, h0w₀⟩ := hC_other 0 1
  have hw₀_mem := (plotnikovGraph_nbr_mem_tri_or (hC_le h0w₀)).2.2.2.1 rfl
  rcases hw₀_mem with rfl | rfl | rfl | rfl
  · exact hw₀_ne1 rfl
  · exact hnot02 h0w₀
  · have hnot06 : ¬ C.Adj 0 6 := fun h06 ↦ by
      rcases hC_no_third h10.symm h0w₀ (by decide) h06 with h | h <;>
        exact absurd h (by decide)
    have hnot36 : ¬ C.Adj 3 6 := fun h36 ↦ by
      rcases hC_no_third h43.symm h0w₀.symm (by decide) h36 with h | h <;>
        exact absurd h (by decide)
    obtain ⟨w₆, hw₆_ne7, h6w₆⟩ := hC_other 6 7
    rcases (plotnikovGraph_nbr_mem_tri_or (hC_le h6w₆)).2.2.2.2.2 rfl with
      rfl | rfl | rfl | rfl
    · exact hnot06 h6w₆.symm
    · exact hnot36 h6w₆.symm
    · exact hw₆_ne7 rfl
    · exact hnot68 h6w₆
  · have hnot03 : ¬ C.Adj 0 3 := fun h03 ↦ by
      rcases hC_no_third h10.symm h0w₀ (by decide) h03 with h | h <;>
        exact absurd h (by decide)
    have hnot63 : ¬ C.Adj 6 3 := fun h63 ↦ by
      rcases hC_no_third h76.symm h0w₀.symm (by decide) h63 with h | h <;>
        exact absurd h (by decide)
    obtain ⟨w₃, hw₃_ne4, h3w₃⟩ := hC_other 3 4
    rcases (plotnikovGraph_nbr_mem_tri_or (hC_le h3w₃)).2.2.2.2.1 rfl with
      rfl | rfl | rfl | rfl
    · exact hnot03 h3w₃.symm
    · exact hw₃_ne4 rfl
    · exact hnot35 h3w₃
    · exact hnot63 h3w₃.symm

/-- `plotnikovGraph` has no spanning cycle. -/
theorem not_hasSpanningCycle_plotnikovGraph : ¬ HasSpanningCycle plotnikovGraph :=
  fun h ↦ not_isHamiltonian_plotnikovGraph h.isHamiltonian

/-- The independence number of `plotnikovGraph` equals `3` (attained by `{1, 4, 7}`). -/
theorem indepNum_plotnikovGraph : plotnikovGraph.indepNum = 3 := by
  apply le_antisymm
  · obtain ⟨T, hT⟩ := plotnikovGraph.exists_isNIndepSet_indepNum
    rw [← hT.card_eq]
    have hind := hT.isIndepSet
    have htri_le : ∀ a b c : Fin 9,
        plotnikovGraph.Adj a b → plotnikovGraph.Adj a c → plotnikovGraph.Adj b c →
        (T ∩ {a, b, c}).card ≤ 1 := by
      intro a b c hab hac hbc
      by_contra! hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl
      · exact hxy rfl
      · exact hind hx.1 hy.1 hxy hab
      · exact hind hx.1 hy.1 hxy hac
      · exact hind hx.1 hy.1 hxy hab.symm
      · exact hxy rfl
      · exact hind hx.1 hy.1 hxy hbc
      · exact hind hx.1 hy.1 hxy hac.symm
      · exact hind hx.1 hy.1 hxy hbc.symm
      · exact hxy rfl
    have hsub : T ⊆ ({0, 1, 2} ∪ {3, 4, 5}) ∪ {6, 7, 8} := by
      intro x _
      fin_cases x <;> simp
    have hunion : T = ((T ∩ {0, 1, 2}) ∪ (T ∩ {3, 4, 5})) ∪ (T ∩ {6, 7, 8}) := by
      rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
        Finset.inter_eq_left.mpr hsub]
    have h012 := htri_le 0 1 2 (by decide) (by decide) (by decide)
    have h345 := htri_le 3 4 5 (by decide) (by decide) (by decide)
    have h678 := htri_le 6 7 8 (by decide) (by decide) (by decide)
    calc T.card = (((T ∩ {0, 1, 2}) ∪ (T ∩ {3, 4, 5})) ∪ (T ∩ {6, 7, 8})).card :=
          congrArg Finset.card hunion
      _ ≤ ((T ∩ {0, 1, 2}) ∪ (T ∩ {3, 4, 5})).card + (T ∩ {6, 7, 8}).card :=
          Finset.card_union_le _ _
      _ ≤ (T ∩ {0, 1, 2}).card + (T ∩ {3, 4, 5}).card + (T ∩ {6, 7, 8}).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 := by omega
  · let S : Finset (Fin 9) := {1, 4, 7}
    have hindS : plotnikovGraph.IsIndepSet (S : Set (Fin 9)) := by
      intro x hx y hy hxy
      change x ∈ S at hx
      change y ∈ S at hy
      revert x y hx hy hxy
      decide
    have hcardS : S.card = 3 := by decide
    exact hcardS ▸ hindS.card_le_indepNum

private lemma plotnikovPairHubs_cover (a b v : Fin 9) (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    plotnikovReachMask 5 a b (plotnikovPairHubs a b).1 v = true ∨
      plotnikovReachMask 5 a b (plotnikovPairHubs a b).2 v = true := by
  revert b v hab hva hvb
  fin_cases a <;> decide

private lemma plotnikovPairHubs_mem (a b : Fin 9) (hab : a ≠ b) :
    (plotnikovPairHubs a b).1 ∈ ({a, b}ᶜ : Set (Fin 9)) ∧
      (plotnikovPairHubs a b).2 ∈ ({a, b}ᶜ : Set (Fin 9)) := by
  have hm : (plotnikovPairHubs a b).1 ≠ a ∧ (plotnikovPairHubs a b).1 ≠ b ∧
      (plotnikovPairHubs a b).2 ≠ a ∧ (plotnikovPairHubs a b).2 ≠ b := by
    revert a b hab
    decide
  simp [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]

/-- Deleting any `2`-element vertex set `U` from `plotnikovGraph` leaves at most `2` connected
components. -/
theorem card_connectedComponent_compl_two_le_two_plotnikovGraph (U : Set (Fin 9))
    (hU : U.ncard = 2) :
    Nat.card (plotnikovGraph.induce Uᶜ).ConnectedComponent ≤ 2 := by
  obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hU
  obtain ⟨hr₁, hr₂⟩ := plotnikovPairHubs_mem a b hab
  let G' := plotnikovGraph.induce ({a, b}ᶜ : Set (Fin 9))
  let g : Fin 2 → G'.ConnectedComponent :=
    fun i ↦ if i = 0 then G'.connectedComponentMk ⟨(plotnikovPairHubs a b).1, hr₁⟩
      else G'.connectedComponentMk ⟨(plotnikovPairHubs a b).2, hr₂⟩
  have hsurj : Function.Surjective g := by
    intro c
    obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep c
    have hva : v ≠ a := fun h ↦ hv (by simp [h])
    have hvb : v ≠ b := fun h ↦ hv (by simp [h])
    rcases plotnikovPairHubs_cover a b v hab hva hvb with h1 | h2
    · obtain ⟨_, hreach⟩ := plotnikovReachMask_sound 5 hr₁ h1
      exact ⟨0, ConnectedComponent.eq.mpr hreach.symm⟩
    · obtain ⟨_, hreach⟩ := plotnikovReachMask_sound 5 hr₂ h2
      exact ⟨1, ConnectedComponent.eq.mpr hreach.symm⟩
  calc Nat.card G'.ConnectedComponent ≤ Nat.card (Fin 2) := Nat.card_le_card_of_surjective g hsurj
    _ = 2 := Nat.card_fin 2

/-- `plotnikovGraph` satisfies Plotnikov's separator bound for all independent sets of size at least
`2`. -/
theorem satisfiesPlotnikovBound_plotnikovGraph : SatisfiesPlotnikovBound plotnikovGraph :=
  satisfiesPlotnikovBound_of_twoConnected_indepNum_lt_four
    isVertexConnected_two_plotnikovGraph
    (by rw [indepNum_plotnikovGraph]; norm_num)
    card_connectedComponent_compl_two_le_two_plotnikovGraph

/-- `plotnikovGraph` is connected and satisfies `SatisfiesPlotnikovBound`, yet has no spanning cycle
and is not Hamiltonian. -/
theorem plotnikovGraph_counterexample :
    plotnikovGraph.Connected ∧
      SatisfiesPlotnikovBound plotnikovGraph ∧
      ¬ HasSpanningCycle plotnikovGraph ∧
      ¬ plotnikovGraph.IsHamiltonian :=
  ⟨connected_plotnikovGraph, satisfiesPlotnikovBound_plotnikovGraph,
    not_hasSpanningCycle_plotnikovGraph, not_isHamiltonian_plotnikovGraph⟩

/-- Plotnikov's Hamiltonicity criterion is false on `9`-vertex graphs (`Fin 9`). -/
theorem not_plotnikovCriterion_fin_nine : ¬ PlotnikovCriterion (Fin 9) := by
  intro h
  exact not_hasSpanningCycle_plotnikovGraph
    ((h plotnikovGraph connected_plotnikovGraph).mpr satisfiesPlotnikovBound_plotnikovGraph)

/-! ### 2. Realization of `plotnikovGraph` as a Contraction Minor of $D(C_6)$ -/

private def hexChordGraph : SimpleGraph {p : Fin 6 × Fin 6 // p.1 < p.2} where
  Adj c₁ c₂ :=
    c₁.1.1 ≠ c₂.1.1 ∧ c₁.1.1 ≠ c₂.1.2 ∧ c₁.1.2 ≠ c₂.1.1 ∧ c₁.1.2 ≠ c₂.1.2 ∧
      ¬ ((c₁.1.1 < c₂.1.1 ∧ c₂.1.1 < c₁.1.2 ∧ c₁.1.2 < c₂.1.2) ∨
        (c₂.1.1 < c₁.1.1 ∧ c₁.1.1 < c₂.1.2 ∧ c₂.1.2 < c₁.1.2))
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1.symm, h3.symm, h2.symm, h4.symm, fun h ↦ h5 h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelHexChordGraphAdj : DecidableRel hexChordGraph.Adj :=
  fun c₁ c₂ ↦ inferInstanceAs (Decidable (
    c₁.1.1 ≠ c₂.1.1 ∧ c₁.1.1 ≠ c₂.1.2 ∧ c₁.1.2 ≠ c₂.1.1 ∧ c₁.1.2 ≠ c₂.1.2 ∧
      ¬ ((c₁.1.1 < c₂.1.1 ∧ c₂.1.1 < c₁.1.2 ∧ c₁.1.2 < c₂.1.2) ∨
        (c₂.1.1 < c₁.1.1 ∧ c₁.1.1 < c₂.1.2 ∧ c₂.1.2 < c₁.1.2))))

private lemma tripleOrientation_convexHexagonPt_of_lt {a b x : Fin 6}
    (hab : a < b) (hxa : x ≠ a) (hxb : x ≠ b) :
    tripleOrientation (convexHexagonPt a) (convexHexagonPt b) (convexHexagonPt x) =
      if a < x ∧ x < b then -1 else 1 := by
  split_ifs with hbetween
  · rw [tripleOrientation_eq_neg_one_iff,
      orientDet_swap_right (convexHexagonPt a) (convexHexagonPt x) (convexHexagonPt b)]
    linarith [orientDet_convexHexagonPt_pos hbetween.1 hbetween.2]
  · rw [tripleOrientation_eq_one_iff]
    rcases lt_trichotomy x a with hlt_xa | rfl | hgt_ax
    · rw [orientDet_cycle (convexHexagonPt x) (convexHexagonPt a) (convexHexagonPt b)]
      exact orientDet_convexHexagonPt_pos hlt_xa hab
    · exact False.elim (hxa rfl)
    · rcases lt_trichotomy x b with hlt_xb | rfl | hgt_bx
      · exact False.elim (hbetween ⟨hgt_ax, hlt_xb⟩)
      · exact False.elim (hxb rfl)
      · exact orientDet_convexHexagonPt_pos hab hgt_bx

private noncomputable def hexChordToSegment (c : {p : Fin 6 × Fin 6 // p.1 < p.2}) :
    SegmentOf convexHexagon :=
  mkSegmentOf (mem_convexHexagon_iff.mpr ⟨c.1.1, rfl⟩) (mem_convexHexagon_iff.mpr ⟨c.1.2, rfl⟩)
    (convexHexagonPt_injective.ne c.2.ne)

private lemma hexChordToSegment_bijective : Function.Bijective hexChordToSegment := by
  refine ⟨fun c₁ c₂ heq ↦ ?_, fun s ↦ ?_⟩
  · dsimp only [hexChordToSegment] at heq
    rw [mkSegmentOf_eq_iff] at heq
    have hmem1 : convexHexagonPt c₁.1.1 ∈
        ({convexHexagonPt c₂.1.1, convexHexagonPt c₂.1.2} : Set (EuclideanSpace ℝ (Fin 2))) :=
      heq ▸ Set.mem_insert _ _
    have hmem2 : convexHexagonPt c₁.1.2 ∈
        ({convexHexagonPt c₂.1.1, convexHexagonPt c₂.1.2} : Set (EuclideanSpace ℝ (Fin 2))) :=
      heq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, convexHexagonPt_injective.eq_iff]
      at hmem1 hmem2
    have hlt1 := c₁.2
    have hlt2 := c₂.2
    apply Subtype.ext
    ext <;>
      (rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2 <;> omega)
  · rcases s with ⟨_, x, hx, y, hy, hxy, rfl⟩
    obtain ⟨i, rfl⟩ := mem_convexHexagon_iff.mp hx
    obtain ⟨j, rfl⟩ := mem_convexHexagon_iff.mp hy
    have hij : i ≠ j := fun h ↦ hxy (congrArg convexHexagonPt h)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨⟨(i, j), hlt⟩, rfl⟩
    · refine ⟨⟨(j, i), hgt⟩, ?_⟩
      apply SegmentOf.ext
      simpa [hexChordToSegment] using segment_symm ℝ (convexHexagonPt j) (convexHexagonPt i)

private noncomputable def hexChordGraphIso :
    hexChordGraph ≃g segmentDisjointnessGraph convexHexagon where
  toEquiv := Equiv.ofBijective hexChordToSegment hexChordToSegment_bijective
  map_rel_iff' := by
    intro c₁ c₂
    rcases c₁ with ⟨⟨i, j⟩, hij⟩
    rcases c₂ with ⟨⟨k, l⟩, hkl⟩
    dsimp only at hij hkl
    have hi : convexHexagonPt i ∈ convexHexagon := mem_convexHexagon_iff.mpr ⟨i, rfl⟩
    have hj : convexHexagonPt j ∈ convexHexagon := mem_convexHexagon_iff.mpr ⟨j, rfl⟩
    have hk : convexHexagonPt k ∈ convexHexagon := mem_convexHexagon_iff.mpr ⟨k, rfl⟩
    have hl : convexHexagonPt l ∈ convexHexagon := mem_convexHexagon_iff.mpr ⟨l, rfl⟩
    have hij_pt : convexHexagonPt i ≠ convexHexagonPt j := convexHexagonPt_injective.ne hij.ne
    have hkl_pt : convexHexagonPt k ≠ convexHexagonPt l := convexHexagonPt_injective.ne hkl.ne
    have hval1 : (Equiv.ofBijective hexChordToSegment hexChordToSegment_bijective ⟨(i, j), hij⟩).1 =
        segment ℝ (convexHexagonPt i) (convexHexagonPt j) :=
      congrArg Subtype.val (Equiv.ofBijective_apply _ _ _)
    have hval2 : (Equiv.ofBijective hexChordToSegment hexChordToSegment_bijective ⟨(k, l), hkl⟩).1 =
        segment ℝ (convexHexagonPt k) (convexHexagonPt l) :=
      congrArg Subtype.val (Equiv.ofBijective_apply _ _ _)
    rw [segmentDisjointnessGraph_adj, hval1, hval2,
      disjoint_segment_iff_tripleOrientation isInGeneralPosition_convexHexagon
        hi hj hij_pt hk hl hkl_pt]
    change (Disjoint _ _ ∧ _) ↔
      (i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
        ¬ ((i < k ∧ k < j ∧ j < l) ∨ (k < i ∧ i < l ∧ l < j)))
    have hdisj_iff :
        Disjoint ({convexHexagonPt i, convexHexagonPt j} : Set (EuclideanSpace ℝ (Fin 2)))
            {convexHexagonPt k, convexHexagonPt l} ↔
          (i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) := by
      simp only [Set.disjoint_insert_left, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.disjoint_singleton_left, convexHexagonPt_injective.eq_iff, not_or]
      tauto
    by_cases hsep : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
    · rcases hsep with ⟨hik, hil, hjk, hjl⟩
      have hdisj := hdisj_iff.mpr ⟨hik, hil, hjk, hjl⟩
      have hok := tripleOrientation_convexHexagonPt_of_lt hij hik.symm hjk.symm
      have hol := tripleOrientation_convexHexagonPt_of_lt hij hil.symm hjl.symm
      have hoi := tripleOrientation_convexHexagonPt_of_lt hkl hik hil
      have hoj := tripleOrientation_convexHexagonPt_of_lt hkl hjk hjl
      have hsign_iff : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
          ((if P then (-1 : SignType) else 1) = -(if Q then (-1 : SignType) else 1)) ↔
            (P ↔ ¬ Q) := by
        intro P Q _ _
        by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      rw [hok, hol, hoi, hoj, hsign_iff, hsign_iff]
      refine ⟨fun ⟨_, hnc⟩ ↦ ⟨hik, hil, hjk, hjl, fun hcross ↦ hnc ?_⟩,
        fun ⟨_, _, _, _, hnc⟩ ↦ ⟨hdisj, fun ⟨hs1, hs2⟩ ↦ hnc ?_⟩⟩
      · omega
      · omega
    · refine ⟨fun ⟨hd, _⟩ ↦ False.elim (hsep (hdisj_iff.mp hd)),
        fun h ↦ False.elim (hsep ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)⟩

private def hexChordBag (c : {p : Fin 6 × Fin 6 // p.1 < p.2}) : Fin 9 :=
  match c.1.1.val, c.1.2.val with
  | 4, 5 | 1, 3 => 0
  | 0, 3 => 1
  | 1, 2 | 0, 4 => 2
  | 2, 3 | 1, 5 => 3
  | 1, 4 => 4
  | 0, 5 | 2, 4 => 5
  | 0, 1 | 3, 5 => 6
  | 2, 5 => 7
  | _, _ => 8

private def hexChordBagRoot : Fin 9 → {p : Fin 6 × Fin 6 // p.1 < p.2}
  | 0 => ⟨(4, 5), by decide⟩
  | 1 => ⟨(0, 3), by decide⟩
  | 2 => ⟨(1, 2), by decide⟩
  | 3 => ⟨(2, 3), by decide⟩
  | 4 => ⟨(1, 4), by decide⟩
  | 5 => ⟨(0, 5), by decide⟩
  | 6 => ⟨(0, 1), by decide⟩
  | 7 => ⟨(2, 5), by decide⟩
  | 8 => ⟨(3, 4), by decide⟩

private lemma hexChordBag_root_mem (w : Fin 9) : hexChordBag (hexChordBagRoot w) = w := by
  fin_cases w <;> rfl

private lemma hexChordBag_step_to_root (c : {p : Fin 6 × Fin 6 // p.1 < p.2}) :
    c = hexChordBagRoot (hexChordBag c) ∨
      hexChordGraph.Adj c (hexChordBagRoot (hexChordBag c)) := by
  revert c
  decide

private lemma hexChordGraph_adj_root {w₁ w₂ : Fin 9} (hadj : plotnikovGraph.Adj w₁ w₂) :
    hexChordGraph.Adj (hexChordBagRoot w₁) (hexChordBagRoot w₂) := by
  revert w₁ w₂ hadj
  decide

private lemma isMinorModel_plotnikovGraph_hexChordGraph :
    SimpleGraph.IsMinorModel plotnikovGraph hexChordGraph (fun w ↦ hexChordBag ⁻¹' {w}) := by
  refine ⟨fun w ↦ ⟨hexChordBagRoot w, hexChordBag_root_mem w⟩, fun w ↦ ?_,
    fun u v hne ↦ Set.disjoint_left.mpr fun _ hu hv ↦ hne (hu.symm.trans hv),
    fun w₁ w₂ hw ↦
      ⟨hexChordBagRoot w₁, hexChordBag_root_mem w₁, hexChordBagRoot w₂, hexChordBag_root_mem w₂,
        hexChordGraph_adj_root hw⟩⟩
  have hroot : hexChordBagRoot w ∈ hexChordBag ⁻¹' {w} := hexChordBag_root_mem w
  have hto_root : ∀ x : ↥(hexChordBag ⁻¹' {w}),
      (hexChordGraph.induce (hexChordBag ⁻¹' {w})).Reachable x ⟨hexChordBagRoot w, hroot⟩ := by
    rintro ⟨c, hc⟩
    have hcw : hexChordBag c = w := hc
    have hstep := hexChordBag_step_to_root c
    rw [hcw] at hstep
    rcases hstep with heq | hadj
    · have hsub : (⟨c, hc⟩ : ↥(hexChordBag ⁻¹' {w})) = ⟨hexChordBagRoot w, hroot⟩ :=
        Subtype.ext heq
      exact hsub ▸ .refl _
    · exact Adj.reachable hadj
  exact (connected_iff _).mpr
    ⟨fun x y ↦ (hto_root x).trans (hto_root y).symm, ⟨⟨hexChordBagRoot w, hroot⟩⟩⟩

/-- Explicit `9`-bag connected chord family in `SegmentOf convexHexagon` realizing
`plotnikovGraph` as a contraction minor of `segmentDisjointnessGraph convexHexagon`. -/
noncomputable def plotnikovBranchSet (w : Fin 9) : Set (SegmentOf convexHexagon) :=
  hexChordGraphIso '' (hexChordBag ⁻¹' {w})

private lemma mem_plotnikovBranchSet_iff {w : Fin 9} {s : SegmentOf convexHexagon} :
    s ∈ plotnikovBranchSet w ↔ hexChordBag (hexChordGraphIso.symm s) = w := by
  simp only [plotnikovBranchSet, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    simpa only [RelIso.symm_apply_apply] using hc
  · intro h
    exact ⟨hexChordGraphIso.symm s, h, hexChordGraphIso.apply_symm_apply s⟩

/-- The `9` branch sets `plotnikovBranchSet w` cover all `15` segments of `convexHexagon`. -/
theorem plotnikovBranchSet_iUnion : (⋃ w : Fin 9, plotnikovBranchSet w) = Set.univ := by
  ext s
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨hexChordBag (hexChordGraphIso.symm s), mem_plotnikovBranchSet_iff.mpr rfl⟩

/-- The `9`-bag family `plotnikovBranchSet` forms a canonical `SimpleGraph.IsMinorModel` of
`plotnikovGraph` in `segmentDisjointnessGraph convexHexagon`. -/
theorem isMinorModel_plotnikovGraph_convexHexagon :
    SimpleGraph.IsMinorModel plotnikovGraph (segmentDisjointnessGraph convexHexagon)
      plotnikovBranchSet := by
  have hm := isMinorModel_plotnikovGraph_hexChordGraph
  refine ⟨fun w ↦ (hm.nonempty w).image hexChordGraphIso, fun w ↦ ?_,
    fun u v hne ↦ Set.disjoint_left.mpr fun s hu hv ↦
      hne ((mem_plotnikovBranchSet_iff.mp hu).symm.trans (mem_plotnikovBranchSet_iff.mp hv)),
    fun w₁ w₂ hw ↦ ?_⟩
  · let isoFiber :
        hexChordGraph.induce (hexChordBag ⁻¹' {w}) ≃g
          (segmentDisjointnessGraph convexHexagon).induce (plotnikovBranchSet w) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨hexChordGraphIso x.1, Set.mem_image_of_mem _ x.2⟩
            invFun := fun y ↦ ⟨hexChordGraphIso.symm y.1, mem_plotnikovBranchSet_iff.mp y.2⟩
            left_inv := fun x ↦ Subtype.ext (hexChordGraphIso.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (hexChordGraphIso.apply_symm_apply y.1) }
        map_rel_iff' := hexChordGraphIso.map_adj_iff }
    exact isoFiber.connected_iff.mp (hm.connected w)
  · obtain ⟨x, hx, y, hy, hxy⟩ := hm.exists_adj hw
    exact ⟨hexChordGraphIso x, Set.mem_image_of_mem _ hx, hexChordGraphIso y,
      Set.mem_image_of_mem _ hy, hexChordGraphIso.map_adj_iff.mpr hxy⟩

/-- `plotnikovGraph` is a minor (`SimpleGraph.IsMinor`) of the edge disjointness graph
`segmentDisjointnessGraph convexHexagon` of the canonical convex hexagon $C_6$. -/
theorem isMinor_plotnikovGraph_convexHexagon :
    SimpleGraph.IsMinor plotnikovGraph (segmentDisjointnessGraph convexHexagon) :=
  ⟨plotnikovBranchSet, isMinorModel_plotnikovGraph_convexHexagon⟩

/-- `plotnikovGraph` is obtained from `segmentDisjointnessGraph convexHexagon` by a finite
sequence of edge/vertex deletions and edge contractions (`SimpleGraph.IsStepMinor`). -/
theorem isStepMinor_plotnikovGraph_convexHexagon :
    SimpleGraph.IsStepMinor plotnikovGraph (segmentDisjointnessGraph convexHexagon) :=
  SimpleGraph.isMinor_iff_isStepMinor.mp isMinor_plotnikovGraph_convexHexagon

/-- Spanning edge-deletion and connected-quotient realization: `segmentDisjointnessGraph
convexHexagon` admits an edge subset `E` and a `(G.deleteEdges E)`-connected equivalence relation
`s` on all `15` segments such that `plotnikovGraph` is isomorphic to
`(G.deleteEdges E).quotientGraph s`. -/
theorem exists_deleteEdges_quotientGraph_iso_plotnikovGraph :
    ∃ (E : Set (Sym2 (SegmentOf convexHexagon)))
      (s : Setoid (SegmentOf convexHexagon)),
      ((segmentDisjointnessGraph convexHexagon).deleteEdges E).IsConnectedSetoid s ∧
      Nonempty (plotnikovGraph ≃g
        ((segmentDisjointnessGraph convexHexagon).deleteEdges E).quotientGraph s) := by
  let φ : SegmentOf convexHexagon → Fin 9 := fun u ↦ hexChordBag (hexChordGraphIso.symm u)
  let s : Setoid (SegmentOf convexHexagon) := Setoid.ker φ
  let E : Set (Sym2 (SegmentOf convexHexagon)) :=
    {e | ∃ u₁ u₂ : SegmentOf convexHexagon,
      e = s(u₁, u₂) ∧ φ u₁ ≠ φ u₂ ∧ ¬ plotnikovGraph.Adj (φ u₁) (φ u₂)}
  let Gdel : SimpleGraph (SegmentOf convexHexagon) :=
    (segmentDisjointnessGraph convexHexagon).deleteEdges E
  refine ⟨E, s, SimpleGraph.isConnectedSetoid_iff _ _ |>.mpr fun v ↦ ?_, ⟨?_⟩⟩
  · have hset : {x : SegmentOf convexHexagon | s.r x v} = plotnikovBranchSet (φ v) := by
      ext x; exact mem_plotnikovBranchSet_iff.symm
    have hind_eq : Gdel.induce {x | s.r x v} =
        (segmentDisjointnessGraph convexHexagon).induce {x | s.r x v} := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [Gdel, induce_adj, deleteEdges_adj, and_iff_left_iff_imp]
      rintro _ ⟨u₁, u₂, heq, hu_ne, _⟩
      have hxv : φ x = φ v := hx
      have hyv : φ y = φ v := hy
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu_ne (hxv.trans hyv.symm)
      · exact hu_ne (hyv.trans hxv.symm)
    rw [hind_eq, hset]
    exact isMinorModel_plotnikovGraph_convexHexagon.connected (φ v)
  · have hφ_surj : Function.Surjective φ := fun w ↦
      ⟨hexChordGraphIso (hexChordBagRoot w), by simp [φ, hexChordBag_root_mem]⟩
    have hq_bij : Function.Bijective (Quotient.lift φ (fun _ _ h ↦ h)) := by
      refine ⟨fun c₁ c₂ h ↦ ?_, fun w ↦ ?_⟩
      · obtain ⟨u₁, rfl⟩ := Quotient.exists_rep c₁
        obtain ⟨u₂, rfl⟩ := Quotient.exists_rep c₂
        exact Quotient.sound h
      · obtain ⟨u, hu⟩ := hφ_surj w
        exact ⟨Quotient.mk s u, hu⟩
    let eQ : Quotient s ≃ Fin 9 := Equiv.ofBijective (Quotient.lift φ (fun _ _ h ↦ h)) hq_bij
    refine
      { toEquiv := eQ.symm
        map_rel_iff' := by
          intro w₁ w₂
          change (Gdel.quotientGraph s).Adj (eQ.symm w₁) (eQ.symm w₂) ↔ plotnikovGraph.Adj w₁ w₂
          obtain ⟨u₁, hu₁⟩ := Quotient.exists_rep (eQ.symm w₁)
          obtain ⟨u₂, hu₂⟩ := Quotient.exists_rep (eQ.symm w₂)
          have hw₁ : w₁ = φ u₁ := by
            calc w₁ = eQ (eQ.symm w₁) := (eQ.apply_symm_apply w₁).symm
              _ = eQ (Quotient.mk s u₁) := congrArg eQ hu₁.symm
              _ = φ u₁ := Equiv.ofBijective_apply _ _ _
          have hw₂ : w₂ = φ u₂ := by
            calc w₂ = eQ (eQ.symm w₂) := (eQ.apply_symm_apply w₂).symm
              _ = eQ (Quotient.mk s u₂) := congrArg eQ hu₂.symm
              _ = φ u₂ := Equiv.ofBijective_apply _ _ _
          rw [← hu₁, ← hu₂, SimpleGraph.quotientGraph_adj_iff, hw₁, hw₂]
          constructor
          · rintro ⟨hne, x, y, hxy, hx, hy⟩
            have hfx : φ x = φ u₁ := Quotient.exact hx
            have hfy : φ y = φ u₂ := Quotient.exact hy
            rw [deleteEdges_adj] at hxy
            by_contra hnot
            exact hxy.2 ⟨x, y, rfl, fun h ↦ hne (Quotient.sound (hfx.symm.trans (h.trans hfy))),
              hfx ▸ hfy ▸ hnot⟩
          · intro hadj
            refine ⟨fun h ↦ hadj.ne (Quotient.exact h), ?_⟩
            obtain ⟨x, hx, y, hy, hxy⟩ :=
              isMinorModel_plotnikovGraph_convexHexagon.exists_adj hadj
            have hfx : φ x = φ u₁ := mem_plotnikovBranchSet_iff.mp hx
            have hfy : φ y = φ u₂ := mem_plotnikovBranchSet_iff.mp hy
            refine ⟨x, y, deleteEdges_adj.mpr ⟨hxy, ?_⟩, Quotient.sound hfx, Quotient.sound hfy⟩
            rintro ⟨a, b, heq, _, hnot⟩
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot (hfx.symm ▸ hfy.symm ▸ hadj)
            · exact hnot (hfx.symm ▸ hfy.symm ▸ hadj.symm) }

end CounterexampleGraph

end Papers.arxiv_2303_16700
