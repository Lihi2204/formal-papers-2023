module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Kostitsyna, Tim Ophelders, Irene
   Parada, Tom Peters, Willem Sonke, Bettina Speckmann, "Optimal In-Place Compaction of Sliding
   Cubes", arXiv:2312.15096, https://arxiv.org/abs/2312.15096. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15096.PillarShoveShort

import Mathlib.Tactic

/-!
# Low and High Components, Finished High Components, and Clear Low Components

Formalization of Lemmas 6, 8, and 10, Corollaries 7 and 9, and the structural properties of the
low-high graph $\mathcal{LH}_\C$ (`main.tex:383-486`).

## Main results

* `lemma_high_component_pillar_non_cut`: Lemma 6 (unlabeled, `main.tex:413-417`).
* `corollary_high_component_pillar_starts_at_zero`: Corollary 7 (`col:z=0`, `main.tex:426-428`).
* `lemma_high_component_finished`: Lemma 8 (unlabeled, `main.tex:430-433`).
* `corollary_high_component_finished_contains_origin_up`,
  `corollary_at_most_one_finished_high_component`: Corollary 9 (`main.tex:444-446`).
* `lowHighGraph_connected`, `locallyFurthest_nonCut`, `maxDist_vertex_is_low_of_two_le`,
  `grid_l1_le_configGraph_dist`: structural properties of $\mathcal{LH}_\C$ (`main.tex:449-468`).
* `lemma_clear_low_component`: Lemma 10 (`lem:clear_low_component`, `main.tex:469-471`).
* `exists_clear_low_of_two_le_maxDist`: existence of a clear low component when $d \ge 2$
  (`main.tex:466`).
-/

namespace Papers.arxiv_2312_15096

public section

/-! ### Component helpers -/

/-- Every cube in a high component belongs to `C` and has `z > 0`. -/
theorem highCompCubes_subset_C {C : Finset Coord} (H : HighComp C) :
    highCompCubes C H ⊆ C := by
  intro c hc
  rw [highCompCubes_eq_compCubes] at hc
  exact (mem_highCubes.mp (compCubes_subset H hc)).1

/-- Every cube in a low component belongs to `C` and has `z = 0`. -/
theorem lowCompCubes_subset_C {C : Finset Coord} (L : LowComp C) :
    lowCompCubes C L ⊆ C := by
  intro c hc
  rw [lowCompCubes_eq_compCubes] at hc
  exact (mem_lowCubes.mp (compCubes_subset L hc)).1

/-- Triangle inequality for `SimpleGraph.dist` between reachable vertices. -/
private theorem simpleGraph_dist_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hvw.exists_walk_length_eq_dist
  have h := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at h
  exact h

/-- Every cube of `lhCubes C u` belongs to `C`. -/
theorem lhCubes_subset_C {C : Finset Coord} (u : LowHighVertex C) :
    lhCubes C u ⊆ C := by
  cases u with
  | inl L => rw [lhCubes_inl]; exact lowCompCubes_subset_C L
  | inr H => rw [lhCubes_inr]; exact highCompCubes_subset_C H

/-- `lhCubes C u` is connected for every vertex `u` of `lowHighGraph C`. -/
theorem isConnected_lhCubes {C : Finset Coord} (u : LowHighVertex C) :
    IsConnected (lhCubes C u) := by
  cases u with
  | inl L => rw [lhCubes_inl, lowCompCubes_eq_compCubes]; exact isConnected_compCubes L
  | inr H => rw [lhCubes_inr, highCompCubes_eq_compCubes]; exact isConnected_compCubes H

/-- Any high cube in `C` adjacent to a cube of `H` also belongs to `H`. -/
theorem mem_highCompCubes_of_adj {C : Finset Coord} {H : HighComp C} {u v : Coord}
    (hu : u ∈ highCompCubes C H) (hvC : v ∈ C) (hvz : 0 < v.2.2) (hadj : gridAdj u v) :
    v ∈ highCompCubes C H := by
  obtain ⟨huH, huEq⟩ := mem_highCompCubes_iff.mp hu
  have hvH : v ∈ highCubes C := mem_highCubes.mpr ⟨hvC, hvz⟩
  refine mem_highCompCubes_iff.mpr ⟨hvH, ?_⟩
  have hstep : (configGraph (highCubes C)).Adj ⟨u, huH⟩ ⟨v, hvH⟩ :=
    (configGraph_adj _ _).mpr hadj
  exact (SimpleGraph.ConnectedComponent.eq.mpr hstep.reachable.symm).trans huEq

/-- Any low cube in `C` adjacent to a cube of `L` also belongs to `L`. -/
theorem mem_lowCompCubes_of_adj {C : Finset Coord} {L : LowComp C} {u v : Coord}
    (hu : u ∈ lowCompCubes C L) (hvC : v ∈ C) (hvz : v.2.2 = 0) (hadj : gridAdj u v) :
    v ∈ lowCompCubes C L := by
  obtain ⟨huL, huEq⟩ := mem_lowCompCubes_iff.mp hu
  have hvL : v ∈ lowCubes C := mem_lowCubes.mpr ⟨hvC, hvz⟩
  refine mem_lowCompCubes_iff.mpr ⟨hvL, ?_⟩
  have hstep : (configGraph (lowCubes C)).Adj ⟨u, huL⟩ ⟨v, hvL⟩ :=
    (configGraph_adj _ _).mpr hadj
  exact (SimpleGraph.ConnectedComponent.eq.mpr hstep.reachable.symm).trans huEq

/-- No cube of `C` lies directly above a pillar of a high component `H`. -/
theorem pillar_of_highComp_notMem_above {C : Finset Coord} {H : HighComp C} {P : Subpillar}
    (hP : IsMaxSubpillar (highCompCubes C H) P) :
    (P.x, P.y, P.zt + 1) ∉ C := by
  intro hm
  have htop : (P.x, P.y, P.zt) ∈ highCompCubes C H := hP.subset P.top_mem_cubes
  have hzt : 0 < P.zt := (mem_highCubes.mp (mem_highCompCubes_iff.mp htop).1).2
  exact hP.notMem_above (mem_highCompCubes_of_adj htop hm (by dsimp; omega) gridAdj_vert_succ)

/-- If a nonempty subset `A` of a connected set `S` is a proper subset, then `SetsAdj A (S \ A)`. -/
theorem setsAdj_sdiff_of_connected {S A : Finset Coord} (hS : IsConnected S)
    (hsub : A ⊆ S) (hAne : A.Nonempty) (hBne : (S \ A).Nonempty) :
    SetsAdj A (S \ A) := by
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨hbS, hbA⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨w⟩ := hS.preconnected ⟨a, hsub ha⟩ ⟨b, hbS⟩
  have hex : ∀ {u v : ↥S} (p : (configGraph S).Walk u v),
      u.1 ∈ A → v.1 ∉ A → SetsAdj A (S \ A) := by
    intro u v p
    induction p with
    | nil => intro hu hv; exact (hv hu).elim
    | @cons u₁ u₂ u₃ hadj _ ih =>
      intro hu₁ hv
      by_cases hu₂ : u₂.1 ∈ A
      · exact ih hu₂ hv
      · exact setsAdj_iff.mpr ⟨u₁.1, hu₁, u₂.1, Finset.mem_sdiff.mpr ⟨u₂.2, hu₂⟩,
          (configGraph_adj u₁ u₂).mp hadj⟩
  exact hex w ha hbA

/-- If a connected component `K` of `T` satisfies `compCubes T K ⊆ S ⊆ T`, then `compCubes T K` is
also a connected component of `S`. -/
private theorem exists_compCubes_eq_of_subset {S T : Finset Coord} (hST : S ⊆ T)
    (K : (configGraph T).ConnectedComponent) (hKS : compCubes T K ⊆ S) :
    ∃ K' : (configGraph S).ConnectedComponent, compCubes S K' = compCubes T K := by
  obtain ⟨c, hc⟩ := compCubes_nonempty K
  let K' : (configGraph S).ConnectedComponent := (configGraph S).connectedComponentMk ⟨c, hKS hc⟩
  refine ⟨K', ?_⟩
  ext d
  rw [mem_compCubes_iff, mem_compCubes_iff]
  constructor
  · rintro ⟨hdS, hdK'⟩
    have hreachS : (configGraph S).Reachable ⟨d, hdS⟩ ⟨c, hKS hc⟩ :=
      SimpleGraph.ConnectedComponent.eq.mp hdK'
    have hreachT := configGraph_reachable_of_subset hST hdS (hKS hc) hreachS
    obtain ⟨hcT, hcK⟩ := mem_compCubes_iff.mp hc
    exact ⟨hST hdS, (SimpleGraph.ConnectedComponent.eq.mpr hreachT).trans hcK⟩
  · intro hdK
    have hdS : d ∈ S := hKS (mem_compCubes_iff.mpr hdK)
    refine ⟨hdS, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
    have hconn := isConnected_compCubes K
    have hr := hconn.preconnected ⟨d, mem_compCubes_iff.mpr hdK⟩ ⟨c, hc⟩
    exact configGraph_reachable_of_subset hKS (mem_compCubes_iff.mpr hdK) hc hr

/-! ### Lemma 6 (`main.tex:413-417`) and Corollary 7 (`col:z=0`, `main.tex:426-428`) -/

/-- **Lemma 6** (unlabeled, `main.tex:413-417`): Assume $\C$ does not admit any move of type
(a)–(f). Suppose that $H$ is a high component such that $\C \setminus H$ is connected. Then any
pillar $P$ of $H$ is a non-cut subpillar of $\C$. -/
theorem lemma_high_component_pillar_non_cut {C : Finset Coord} (hval : IsValidConfig C)
    (hnoAE : ¬ AdmitsAtoE C) (hnoF : ¬ AppliesF C)
    (H : HighComp C) (hcompl : IsConnected (C \ highCompCubes C H))
    {P : Subpillar} (hP : IsMaxSubpillar (highCompCubes C H) P) :
    IsSubpillar C P ∧ IsNonCutSet C P.cubes := by
  have hPsubC : IsSubpillar C P := isSubpillar_iff.mpr (hP.subset.trans (highCompCubes_subset_C H))
  refine ⟨hPsubC, isNonCutSet_iff.mpr (Or.inr ?_)⟩
  by_contra hdisc
  have hcompl_sub : C \ highCompCubes C H ⊆ C \ P.cubes := by
    intro c hc
    obtain ⟨hcC, hcH⟩ := Finset.mem_sdiff.mp hc
    exact Finset.mem_sdiff.mpr ⟨hcC, fun hcP ↦ hcH (hP.subset hcP)⟩
  obtain ⟨c₀, hc₀⟩ := hcompl.nonempty
  let K₀ : (configGraph (C \ P.cubes)).ConnectedComponent :=
    (configGraph (C \ P.cubes)).connectedComponentMk ⟨c₀, hcompl_sub hc₀⟩
  have hcompl_in_K₀ : C \ highCompCubes C H ⊆ compCubes (C \ P.cubes) K₀ := by
    intro u hu
    refine mem_compCubes_iff.mpr ⟨hcompl_sub hu, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
    exact configGraph_reachable_of_subset hcompl_sub hu hc₀ (hcompl.preconnected ⟨u, hu⟩ ⟨c₀, hc₀⟩)
  have hex_other : ∃ w, ∃ hw : w ∈ C \ P.cubes,
      (configGraph (C \ P.cubes)).connectedComponentMk ⟨w, hw⟩ ≠ K₀ := by
    by_contra hall
    push Not at hall
    apply hdisc
    rw [isConnected_iff]
    have : Nonempty ↥(C \ P.cubes) := ⟨⟨c₀, hcompl_sub hc₀⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    have hu : (configGraph (C \ P.cubes)).connectedComponentMk u = K₀ := hall u.1 u.2
    have hv : (configGraph (C \ P.cubes)).connectedComponentMk v = K₀ := hall v.1 v.2
    exact SimpleGraph.ConnectedComponent.eq.mp (hu.trans hv.symm)
  obtain ⟨w, hw, hwne⟩ := hex_other
  let K : (configGraph (C \ P.cubes)).ConnectedComponent :=
    (configGraph (C \ P.cubes)).connectedComponentMk ⟨w, hw⟩
  let H' := compCubes (C \ P.cubes) K
  have hH'sub_HP : H' ⊆ highCompCubes C H \ P.cubes := by
    intro u hu
    obtain ⟨huCP, huK⟩ := mem_compCubes_iff.mp hu
    obtain ⟨huC, huP⟩ := Finset.mem_sdiff.mp huCP
    refine Finset.mem_sdiff.mpr ⟨?_, huP⟩
    by_contra huNotH
    have huK₀ : (configGraph (C \ P.cubes)).connectedComponentMk ⟨u, huCP⟩ = K₀ :=
      (mem_compCubes_iff.mp (hcompl_in_K₀ (Finset.mem_sdiff.mpr ⟨huC, huNotH⟩))).2
    exact hwne (huK.symm.trans huK₀)
  have hHP_sub_CP : highCompCubes C H \ P.cubes ⊆ C \ P.cubes :=
    Finset.sdiff_subset_sdiff (highCompCubes_subset_C H) (Finset.Subset.refl _)
  obtain ⟨K', hK'eq⟩ := exists_compCubes_eq_of_subset hHP_sub_CP K hH'sub_HP
  obtain ⟨P', hP'H', hP'H, _, hP'ncH⟩ := lemma_common_non_cut H hP K'
  rw [hK'eq] at hP'H'
  have hH'_noadj_compl : ¬ SetsAdj H' (C \ highCompCubes C H) := by
    intro hadj
    obtain ⟨u, huH', v, hv, huv⟩ := setsAdj_iff.mp hadj
    have hv_notH' : v ∉ H' := fun hvH' ↦
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp (hH'sub_HP hvH')).1
    exact not_setsAdj_compCubes_sdiff K
      (setsAdj_iff.mpr ⟨u, huH', v, Finset.mem_sdiff.mpr ⟨hcompl_sub hv, hv_notH'⟩, huv⟩)
  have hP'below : (P'.x, P'.y, P'.zb - 1) ∉ C := by
    intro hm
    by_cases hmH : (P'.x, P'.y, P'.zb - 1) ∈ highCompCubes C H
    · exact hP'H.notMem_below hmH
    · exact hH'_noadj_compl (setsAdj_iff.mpr ⟨(P'.x, P'.y, P'.zb),
        hP'H'.subset P'.bottom_mem_cubes, (P'.x, P'.y, P'.zb - 1),
        Finset.mem_sdiff.mpr ⟨hm, hmH⟩, gridAdj_vert_pred⟩)
  have hP'C : IsMaxSubpillar C P' :=
    isPillar_iff.mpr ⟨hP'H.subset.trans (highCompCubes_subset_C H), hP'below,
      pillar_of_highComp_notMem_above hP'H⟩
  have hP'ncC : IsNonCutSet C P'.cubes := by
    rw [isNonCutSet_iff]; right
    have hdecomp : C \ P'.cubes = (C \ highCompCubes C H) ∪ (highCompCubes C H \ P'.cubes) := by
      ext c; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hcC, hcP'⟩
        by_cases hcH : c ∈ highCompCubes C H
        · exact Or.inr ⟨hcH, hcP'⟩
        · exact Or.inl ⟨hcC, hcH⟩
      · rintro (⟨hcC, hcH⟩ | ⟨hcH, hcP'⟩)
        · exact ⟨hcC, fun hcP' ↦ hcH (hP'H.subset hcP')⟩
        · exact ⟨highCompCubes_subset_C H hcH, hcP'⟩
    rw [hdecomp]
    by_cases hemp : highCompCubes C H \ P'.cubes = ∅
    · rw [hemp, Finset.union_empty]; exact hcompl
    · have hne : (highCompCubes C H \ P'.cubes).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      have hH_sdiff_conn : IsConnected (highCompCubes C H \ P'.cubes) :=
        hP'ncH.connected_of_nonempty hne
      have hlink : SetsAdj (C \ highCompCubes C H) (highCompCubes C H \ P'.cubes) := by
        have hHne : (highCompCubes C H).Nonempty := by
          rw [highCompCubes_eq_compCubes]; exact compCubes_nonempty H
        have hadjCH := setsAdj_sdiff_of_connected hval.connected (highCompCubes_subset_C H) hHne
          hcompl.nonempty
        obtain ⟨u, huH, v, hv, huv⟩ := setsAdj_iff.mp hadjCH
        have huNotP' : u ∉ P'.cubes := fun huP' ↦
          hH'_noadj_compl (setsAdj_iff.mpr ⟨u, hP'H'.subset huP', v, hv, huv⟩)
        exact setsAdj_iff.mpr ⟨v, hv, u, Finset.mem_sdiff.mpr ⟨huH, huNotP'⟩, gridAdj_symm huv⟩
      exact isConnected_union hcompl hH_sdiff_conn (Or.inr hlink)
  have hzb0 : P'.zb = 0 := all_nonCut_pillars_start_zero hval hnoAE hnoF hP'C hP'ncC
  have hzb_pos : 0 < P'.zb :=
    (mem_highCubes.mp (mem_highCompCubes_iff.mp (hP'H.subset P'.bottom_mem_cubes)).1).2
  omega

/-- **Corollary 7** (`col:z=0`, `main.tex:426-428`): Assume $\C$ admits no moves of type (a)–(f).
If $H$ is a high component such that $\C \setminus H$ is connected, then every pillar $P$ of $H$
starts at $z = 1$ with $(P.x, P.y, 0) \in \C$, and is part of a pillar of $\C$ starting at
$z = 0$. -/
theorem corollary_high_component_pillar_starts_at_zero {C : Finset Coord} (hval : IsValidConfig C)
    (hnoAE : ¬ AdmitsAtoE C) (hnoF : ¬ AppliesF C)
    (H : HighComp C) (hcompl : IsConnected (C \ highCompCubes C H))
    {P : Subpillar} (hP : IsMaxSubpillar (highCompCubes C H) P) :
    P.zb = 1 ∧ (P.x, P.y, 0) ∈ C ∧
      ∃ Q : Subpillar, IsMaxSubpillar C Q ∧ Q.zb = 0 ∧ P.cubes ⊆ Q.cubes := by
  obtain ⟨hPsubC, hPncC⟩ := lemma_high_component_pillar_non_cut hval hnoAE hnoF H hcompl hP
  have hzb_pos : 0 < P.zb :=
    (mem_highCubes.mp (mem_highCompCubes_iff.mp (hP.subset P.bottom_mem_cubes)).1).2
  have hbelow : (P.x, P.y, P.zb - 1) ∈ C := by
    by_contra hnot
    have hPC : IsMaxSubpillar C P :=
      isPillar_iff.mpr ⟨hPsubC.subset, hnot, pillar_of_highComp_notMem_above hP⟩
    have h0 := all_nonCut_pillars_start_zero hval hnoAE hnoF hPC hPncC
    omega
  have hzb1 : P.zb = 1 := by
    by_contra hne
    have hpos : 0 < P.zb - 1 := by omega
    exact hP.notMem_below (mem_highCompCubes_of_adj (hP.subset P.bottom_mem_cubes) hbelow hpos
      gridAdj_vert_pred)
  have h0mem : (P.x, P.y, 0) ∈ C := by rwa [hzb1, sub_self] at hbelow
  let Q : Subpillar := ⟨P.x, P.y, 0, P.zt, by have := P.hle; omega⟩
  have hQsub : Q.cubes ⊆ C := by
    intro ⟨cx, cy, cz⟩ hc
    rw [Subpillar.mem_cubes_iff] at hc; dsimp [Q] at hc
    by_cases hz0 : cz = 0
    · rcases hc with ⟨rfl, rfl, _, _⟩; rw [hz0]; exact h0mem
    · exact hPsubC.subset ((Subpillar.mem_cubes_iff P (cx, cy, cz)).mpr
        ⟨hc.1, hc.2.1, by dsimp; omega, hc.2.2.2⟩)
  have hQbelow : (Q.x, Q.y, Q.zb - 1) ∉ C := by
    intro hm; have := (hval.nonneg.mem hm).2.2; dsimp [Q] at this; omega
  have hQabove : (Q.x, Q.y, Q.zt + 1) ∉ C := by
    change (P.x, P.y, P.zt + 1) ∉ C
    exact pillar_of_highComp_notMem_above hP
  have hPQ : P.cubes ⊆ Q.cubes := by
    intro c hc; rw [Subpillar.mem_cubes_iff] at hc ⊢; dsimp [Q]; omega
  exact ⟨hzb1, h0mem, Q, isPillar_iff.mpr ⟨hQsub, hQbelow, hQabove⟩, rfl, hPQ⟩

/-! ### Lemma 8 (`main.tex:430-433`) and Corollary 9 (`main.tex:444-446`) -/

/-- **Lemma 8** (unlabeled, `main.tex:430-433`): Assume $\C$ does not admit any move of type
(a)–(f). If $H$ is a high component such that $\C \setminus H$ is connected, then $H$ consists
entirely of finished cubes. -/
theorem lemma_high_component_finished {C : Finset Coord} (hval : IsValidConfig C)
    (hnoAE : ¬ AdmitsAtoE C) (hnoF : ¬ AppliesF C)
    (H : HighComp C) (hcompl : IsConnected (C \ highCompCubes C H)) :
    ∀ c ∈ highCompCubes C H, IsFinishedCube C c := by
  classical
  have hcol_down : ∀ c ∈ highCompCubes C H, ∀ z' : ℤ, 0 ≤ z' → z' ≤ c.2.2 →
      (c.1, c.2.1, z') ∈ C := by
    intro c hc z' hz0 hzc
    let P := pillarOf (highCompCubes C H) c hc
    have hPp : IsMaxSubpillar (highCompCubes C H) P := pillarOf_isPillar hc
    have hcP := (Subpillar.mem_cubes_iff P c).mp (mem_pillarOf hc)
    obtain ⟨hzb1, h0mem, _, _, _, _⟩ :=
      corollary_high_component_pillar_starts_at_zero hval hnoAE hnoF H hcompl hPp
    by_cases hz'0 : z' = 0
    · rw [hz'0, hcP.1, hcP.2.1]; exact h0mem
    · exact highCompCubes_subset_C H (hPp.subset ((Subpillar.mem_cubes_iff P _).mpr
        ⟨hcP.1, hcP.2.1, by dsimp; omega, by dsimp; omega⟩))
  by_contra hnot
  push Not at hnot
  let U : Finset Coord := (highCompCubes C H).filter (fun c ↦ ¬ IsFinishedCube C c)
  have hUne : U.Nonempty := by
    obtain ⟨c, hcH, hcU⟩ := hnot
    exact ⟨c, Finset.mem_filter.mpr ⟨hcH, hcU⟩⟩
  -- Lexicographically maximize `(z, -y, -x)` over `U`.
  obtain ⟨c_z, hc_zU, hmax_z⟩ := Finset.exists_max_image U (fun d ↦ d.2.2) hUne
  let Uz := U.filter (fun d ↦ d.2.2 = c_z.2.2)
  have hUzne : Uz.Nonempty := ⟨c_z, Finset.mem_filter.mpr ⟨hc_zU, rfl⟩⟩
  obtain ⟨c_y, hc_yUz, hmin_y⟩ := Finset.exists_min_image Uz (fun d ↦ d.2.1) hUzne
  let Uzy := Uz.filter (fun d ↦ d.2.1 = c_y.2.1)
  have hUzyne : Uzy.Nonempty := ⟨c_y, Finset.mem_filter.mpr ⟨hc_yUz, rfl⟩⟩
  obtain ⟨c, hcUzy, hmin_x⟩ := Finset.exists_min_image Uzy (fun d ↦ d.1) hUzyne
  have hcUz : c ∈ Uz := (Finset.mem_filter.mp hcUzy).1
  have hcU : c ∈ U := (Finset.mem_filter.mp hcUz).1
  obtain ⟨hcH, hcUnfin⟩ := Finset.mem_filter.mp hcU
  have hc_z_eq : c.2.2 = c_z.2.2 := (Finset.mem_filter.mp hcUz).2
  have hc_y_eq : c.2.1 = c_y.2.1 := (Finset.mem_filter.mp hcUzy).2
  have hfin_above_z : ∀ d ∈ highCompCubes C H, c.2.2 < d.2.2 → IsFinishedCube C d := by
    intro d hdH hgt; by_contra hdu
    have := hmax_z d (Finset.mem_filter.mpr ⟨hdH, hdu⟩); omega
  have hfin_smaller_y : ∀ d ∈ highCompCubes C H, d.2.2 = c.2.2 → d.2.1 < c.2.1 →
      IsFinishedCube C d := by
    intro d hdH hdz hlt; by_contra hdu
    have := hmin_y d (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdH, hdu⟩, hdz.trans hc_z_eq⟩)
    omega
  have hfin_smaller_x : ∀ d ∈ highCompCubes C H, d.2.2 = c.2.2 → d.2.1 = c.2.1 → d.1 < c.1 →
      IsFinishedCube C d := by
    intro d hdH hdz hdy hlt; by_contra hdu
    have hdUz : d ∈ Uz := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hdH, hdu⟩, hdz.trans hc_z_eq⟩
    have := hmin_x d (Finset.mem_filter.mpr ⟨hdUz, hdy.trans hc_y_eq⟩)
    omega
  have hcz_pos : 1 ≤ c.2.2 := by
    have := (mem_highCubes.mp (mem_highCompCubes_iff.mp hcH).1).2; omega
  have hcC : c ∈ C := highCompCubes_subset_C H hcH
  have hcnn := hval.nonneg.mem hcC
  -- `c` is the top cube of its pillar in `H`, so `C.erase c` is connected.
  have hnot_above : (c.1, c.2.1, c.2.2 + 1) ∉ highCompCubes C H := by
    intro hm
    have hfin := hfin_above_z _ hm (by dsimp; omega)
    apply hcUnfin
    rw [isFinishedCube_iff]; intro x' y' z' hx0 hxc hy0 hyc hz0 hzc
    exact (isFinishedCube_iff.mp hfin) x' y' z' hx0 hxc hy0 hyc hz0 (by dsimp; omega)
  let P := pillarOf (highCompCubes C H) c hcH
  have hPp : IsMaxSubpillar (highCompCubes C H) P := pillarOf_isPillar hcH
  have hcP := (Subpillar.mem_cubes_iff P c).mp (mem_pillarOf hcH)
  have hPzt : P.zt = c.2.2 := by
    by_contra hne
    have hlt : c.2.2 < P.zt := lt_of_le_of_ne hcP.2.2.2 (Ne.symm hne)
    exact hnot_above (hPp.subset ((Subpillar.mem_cubes_iff P _).mpr
      ⟨hcP.1, hcP.2.1, by dsimp; omega, by dsimp; omega⟩))
  obtain ⟨hPsubC, hPncC⟩ := lemma_high_component_pillar_non_cut hval hnoAE hnoF H hcompl hPp
  obtain ⟨hPzb1, hP0mem, _, _, _, _⟩ :=
    corollary_high_component_pillar_starts_at_zero hval hnoAE hnoF H hcompl hPp
  have hP0_sdiff : (P.x, P.y, 0) ∈ C \ P.cubes := by
    refine Finset.mem_sdiff.mpr ⟨hP0mem, fun hm ↦ ?_⟩
    rw [Subpillar.mem_cubes_iff] at hm; dsimp at hm; omega
  have herase_conn : IsConnected (C.erase c) := by
    have hceq : c = (P.x, P.y, P.zt) := by
      rcases c with ⟨cx, cy, cz⟩; simp only [Prod.mk.injEq]; dsimp at hcP hPzt; omega
    rw [hceq]
    refine isConnected_erase_of_nonCut_subpillar hPsubC hPncC ⟨_, hP0_sdiff⟩ P.hle le_rfl
      (fun _ ↦ setsAdj_iff.mpr ⟨(P.x, P.y, 1),
        by rw [Subpillar.mem_cubes_iff]; dsimp; exact ⟨rfl, rfl, by omega, by omega⟩,
        (P.x, P.y, 0), hP0_sdiff, gridAdj_vert_pred⟩)
      (fun h ↦ (lt_irrefl _ h).elim)
  have hbelowC : (c.1, c.2.1, c.2.2 - 1) ∈ C := hcol_down c hcH (c.2.2 - 1) (by omega) (by omega)
  -- Case 1: `c.1 > 0` and `(c.1 - 1, c.2.1, c.2.2) ∉ H` contradicts `¬ AppliesF C`.
  have hx_ok : c.1 = 0 ∨ (c.1 - 1, c.2.1, c.2.2) ∈ highCompCubes C H := by
    by_cases hx0 : c.1 = 0
    · exact Or.inl hx0
    · right
      by_contra hnotxH
      have hnotxC : (c.1 - 1, c.2.1, c.2.2) ∉ C := fun hm ↦
        hnotxH (mem_highCompCubes_of_adj hcH hm (by dsimp; omega)
          (by rw [gridAdj_iff]; dsimp; ring_nf; norm_num))
      by_cases hbl : (c.1 - 1, c.2.1, c.2.2 - 1) ∈ C
      · have hside_x : IsSide c.1 c.2.1 (c.1 - 1) c.2.1 := by rw [isSide_iff]; ring_nf; norm_num
        have hm : IsMove C c (c.1 - 1, c.2.1, c.2.2) :=
          isMove_horiz_slide hside_x (Or.inr rfl) hcC hnotxC hbelowC hbl herase_conn
        have hnn' : IsNonneg (applyMove C c (c.1 - 1, c.2.1, c.2.2)) := by
          rw [isNonneg_iff]; intro d hd
          rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
          · dsimp; omega
          · exact hval.nonneg.mem hdC
        have hpot : configPotential (applyMove C c (c.1 -
          1, c.2.1, c.2.2)) < configPotential C := by
          have hd := configPotential_applyMove hcC hnotxC
          have hlt : cubePotential (c.1 - 1, c.2.1, c.2.2) < cubePotential c :=
            cubePotential_dec_x (x := c.1) (y := c.2.1) (z := c.2.2)
          omega
        exact hnoF (appliesF_iff.mpr (appliesFWith_iff.mpr
          ⟨c, mem_highCubes.mpr ⟨hcC, by omega⟩, (c.1 - 1, c.2.1, c.2.2), hm, hnn', hpot⟩))
      · have hside_x : IsSide c.1 c.2.1 (c.1 - 1) c.2.1 := by rw [isSide_iff]; ring_nf; norm_num
        have hm : IsMove C c (c.1 - 1, c.2.1, c.2.2 - 1) :=
          isMove_convex_down_via_below hside_x hcC hbl hbelowC hnotxC herase_conn
        have hnn' : IsNonneg (applyMove C c (c.1 - 1, c.2.1, c.2.2 - 1)) := by
          rw [isNonneg_iff]; intro d hd
          rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
          · dsimp; omega
          · exact hval.nonneg.mem hdC
        have hpot : configPotential (applyMove C c (c.1 - 1, c.2.1, c.2.2 - 1)) <
            configPotential C := by
          have hd := configPotential_applyMove hcC hbl
          have hlt : cubePotential (c.1 - 1, c.2.1, c.2.2 - 1) < cubePotential c :=
            cubePotential_dec_x_dec_z (x := c.1) (y := c.2.1) (z := c.2.2)
              (by omega) hcnn.2.1 hcz_pos
          omega
        exact hnoF (appliesF_iff.mpr (appliesFWith_iff.mpr
          ⟨c, mem_highCubes.mpr ⟨hcC, by omega⟩, (c.1 - 1, c.2.1, c.2.2 - 1), hm, hnn', hpot⟩))
  -- Case 2: `c.2.1 > 0` and `(c.1, c.2.1 - 1, c.2.2) ∉ H` contradicts `¬ AppliesF C`.
  have hy_ok : c.2.1 = 0 ∨ (c.1, c.2.1 - 1, c.2.2) ∈ highCompCubes C H := by
    by_cases hy0 : c.2.1 = 0
    · exact Or.inl hy0
    · right
      by_contra hnotyH
      have hnotyC : (c.1, c.2.1 - 1, c.2.2) ∉ C := fun hm ↦
        hnotyH (mem_highCompCubes_of_adj hcH hm (by dsimp; omega)
          (by rw [gridAdj_iff]; dsimp; ring_nf; norm_num))
      by_cases hbf : (c.1, c.2.1 - 1, c.2.2 - 1) ∈ C
      · have hside_y : IsSide c.1 c.2.1 c.1 (c.2.1 - 1) := by rw [isSide_iff]; ring_nf; norm_num
        have hm : IsMove C c (c.1, c.2.1 - 1, c.2.2) :=
          isMove_horiz_slide hside_y (Or.inr rfl) hcC hnotyC hbelowC hbf herase_conn
        have hnn' : IsNonneg (applyMove C c (c.1, c.2.1 - 1, c.2.2)) := by
          rw [isNonneg_iff]; intro d hd
          rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
          · dsimp; omega
          · exact hval.nonneg.mem hdC
        have hpot : configPotential (applyMove C c (c.1, c.2.1 -
          1, c.2.2)) < configPotential C := by
          have hd := configPotential_applyMove hcC hnotyC
          have hlt : cubePotential (c.1, c.2.1 - 1, c.2.2) < cubePotential c :=
            cubePotential_dec_y (x := c.1) (y := c.2.1) (z := c.2.2)
              hcnn.1 (by omega) (by omega)
          omega
        exact hnoF (appliesF_iff.mpr (appliesFWith_iff.mpr
          ⟨c, mem_highCubes.mpr ⟨hcC, by omega⟩, (c.1, c.2.1 - 1, c.2.2), hm, hnn', hpot⟩))
      · have hside_y : IsSide c.1 c.2.1 c.1 (c.2.1 - 1) := by rw [isSide_iff]; ring_nf; norm_num
        have hm : IsMove C c (c.1, c.2.1 - 1, c.2.2 - 1) :=
          isMove_convex_down_via_below hside_y hcC hbf hbelowC hnotyC herase_conn
        have hnn' : IsNonneg (applyMove C c (c.1, c.2.1 - 1, c.2.2 - 1)) := by
          rw [isNonneg_iff]; intro d hd
          rcases mem_applyMove.mp hd with rfl | ⟨_, hdC⟩
          · dsimp; omega
          · exact hval.nonneg.mem hdC
        have hpot : configPotential (applyMove C c (c.1, c.2.1 - 1, c.2.2 - 1)) <
            configPotential C := by
          have hd := configPotential_applyMove hcC hbf
          have hlt : cubePotential (c.1, c.2.1 - 1, c.2.2 - 1) < cubePotential c :=
            cubePotential_dec_y_dec_z (x := c.1) (y := c.2.1) (z := c.2.2)
              hcnn.1 (by omega) hcz_pos
          omega
        exact hnoF (appliesF_iff.mpr (appliesFWith_iff.mpr
          ⟨c, mem_highCubes.mpr ⟨hcC, by omega⟩, (c.1, c.2.1 - 1, c.2.2 - 1), hm, hnn', hpot⟩))
  -- Case 3: Both predecessors (when positive) are in `H`, hence finished, so `c` is finished.
  apply hcUnfin
  rw [isFinishedCube_iff]; intro x' y' z' hx0 hxc hy0 hyc hz0 hzc
  by_cases hxlt : x' < c.1
  · rcases hx_ok with h0 | hmem
    · omega
    · have hfin := hfin_smaller_x _ hmem rfl rfl (by dsimp; omega)
      exact (isFinishedCube_iff.mp hfin) x' y' z' hx0 (by dsimp; omega) hy0 hyc hz0 hzc
  · by_cases hylt : y' < c.2.1
    · rcases hy_ok with h0 | hmem
      · omega
      · have hfin := hfin_smaller_y _ hmem rfl (by dsimp; omega)
        exact (isFinishedCube_iff.mp hfin) x' y' z' hx0 hxc hy0 (by dsimp; omega) hz0 hzc
    · have hxeq : x' = c.1 := by omega
      have hyeq : y' = c.2.1 := by omega
      rw [hxeq, hyeq]
      exact hcol_down c hcH z' hz0 hzc

/-- **Corollary 9 (part 1)** (unlabeled, `main.tex:444-446`): Any high component of a nonnegative
configuration that contains a finished cube also contains `(0, 0, 1)`. -/
theorem corollary_high_component_finished_contains_origin_up {C : Finset Coord} (hnn : IsNonneg C)
    (H : HighComp C) (hfin : ∃ c ∈ highCompCubes C H, IsFinishedCube C c) :
    (0, 0, 1) ∈ highCompCubes C H := by
  obtain ⟨⟨x, y, z⟩, hcH, hcfin⟩ := hfin
  have hbox : ∀ x' y' z' : ℤ, 0 ≤ x' → x' ≤ x → 0 ≤ y' → y' ≤ y → 0 ≤ z' → z' ≤ z →
      (x', y', z') ∈ C := isFinishedCube_iff.mp hcfin
  have hcnn := hnn.mem (highCompCubes_subset_C H hcH)
  dsimp only at hcnn
  have hz_pos : 1 ≤ z := by
    have := (mem_highCubes.mp (mem_highCompCubes_iff.mp hcH).1).2; dsimp at this; omega
  have hwalk_x : ∀ (n : ℕ), (n : ℤ) ≤ x → (x - n, y, z) ∈ highCompCubes C H := by
    intro n
    induction n with
    | zero => intro _; simpa using hcH
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hmemC : (x - (k + 1 : ℕ), y, z) ∈ C :=
        hbox _ _ _ (by omega) (by omega) hcnn.2.1 le_rfl (by omega) le_rfl
      refine mem_highCompCubes_of_adj hprev hmemC (by dsimp; omega) ?_
      rw [gridAdj_iff]; dsimp; ring_nf; norm_num
  have h0yz : (0, y, z) ∈ highCompCubes C H := by
    have h := hwalk_x x.toNat (by omega)
    have hx_eq : x - (x.toNat : ℤ) = 0 := by omega
    rwa [hx_eq] at h
  have hwalk_y : ∀ (n : ℕ), (n : ℤ) ≤ y → (0, y - n, z) ∈ highCompCubes C H := by
    intro n
    induction n with
    | zero => intro _; simpa using h0yz
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hmemC : (0, y - (k + 1 : ℕ), z) ∈ C :=
        hbox _ _ _ le_rfl hcnn.1 (by omega) (by omega) (by omega) le_rfl
      refine mem_highCompCubes_of_adj hprev hmemC (by dsimp; omega) ?_
      rw [gridAdj_iff]; dsimp; ring_nf; norm_num
  have h00z : (0, 0, z) ∈ highCompCubes C H := by
    have h := hwalk_y y.toNat (by omega)
    have hy_eq : y - (y.toNat : ℤ) = 0 := by omega
    rwa [hy_eq] at h
  have hwalk_z : ∀ (n : ℕ), (n : ℤ) ≤ z - 1 → (0, 0, z - n) ∈ highCompCubes C H := by
    intro n
    induction n with
    | zero => intro _; simpa using h00z
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hmemC : (0, 0, z - (k + 1 : ℕ)) ∈ C :=
        hbox _ _ _ le_rfl hcnn.1 le_rfl hcnn.2.1 (by omega) (by omega)
      refine mem_highCompCubes_of_adj hprev hmemC (by dsimp; omega) ?_
      rw [gridAdj_iff]; dsimp; ring_nf; norm_num
  have h := hwalk_z (z - 1).toNat (by omega)
  have hz_eq : z - ((z - 1).toNat : ℤ) = 1 := by omega
  rwa [hz_eq] at h

/-- **Corollary 9 (part 2)** (unlabeled, `main.tex:444-446`): There is at most one high component
containing a finished cube. -/
theorem corollary_at_most_one_finished_high_component {C : Finset Coord} (hnn : IsNonneg C)
    {H₁ H₂ : HighComp C}
    (h₁ : ∃ c ∈ highCompCubes C H₁, IsFinishedCube C c)
    (h₂ : ∃ c ∈ highCompCubes C H₂, IsFinishedCube C c) :
    H₁ = H₂ := by
  have hm₁ := corollary_high_component_finished_contains_origin_up hnn H₁ h₁
  have hm₂ := corollary_high_component_finished_contains_origin_up hnn H₂ h₂
  exact (mem_highCompCubes_iff.mp hm₁).2.symm.trans (mem_highCompCubes_iff.mp hm₂).2

/-! ### Low-high graph structure (`main.tex:385-386, 449-468`) -/

/-- Map each cube of a nonnegative configuration `C` to its vertex in `lowHighGraph C`. -/
noncomputable def lhVertexOf {C : Finset Coord} (hnn : IsNonneg C) (c : Coord) (hc : c ∈ C) :
    LowHighVertex C :=
  if hz : c.2.2 = 0 then
    .inl ((configGraph (lowCubes C)).connectedComponentMk ⟨c, mem_lowCubes.mpr ⟨hc, hz⟩⟩)
  else
    .inr ((configGraph (highCubes C)).connectedComponentMk
      ⟨c, mem_highCubes.mpr ⟨hc, by have := (hnn.mem hc).2.2; omega⟩⟩)

/-- Every cube belongs to the cube set of its `lhVertexOf`. -/
theorem mem_lhCubes_lhVertexOf {C : Finset Coord} (hnn : IsNonneg C) {c : Coord} (hc : c ∈ C) :
    c ∈ lhCubes C (lhVertexOf hnn c hc) := by
  unfold lhVertexOf
  split_ifs with hz
  · rw [lhCubes_inl]; exact mem_lowCompCubes_iff.mpr ⟨mem_lowCubes.mpr ⟨hc, hz⟩, rfl⟩
  · rw [lhCubes_inr]
    exact mem_highCompCubes_iff.mpr ⟨mem_highCubes.mpr ⟨hc, by have := (hnn.mem hc).2.2; omega⟩,
      rfl⟩

/-- Uniqueness of the `LowHighVertex C` containing a cube `c ∈ C`. -/
theorem eq_lhVertexOf_of_mem {C : Finset Coord} (hnn : IsNonneg C)
    {u : LowHighVertex C} {c : Coord} (hc : c ∈ lhCubes C u) :
    u = lhVertexOf hnn c (lhCubes_subset_C u hc) := by
  cases u with
  | inl L =>
    rw [lhCubes_inl] at hc
    obtain ⟨hcL, hEq⟩ := mem_lowCompCubes_iff.mp hc
    have hz : c.2.2 = 0 := (mem_lowCubes.mp hcL).2
    simp only [lhVertexOf, hz, ↓reduceDIte, Sum.inl.injEq]
    exact hEq.symm
  | inr H =>
    rw [lhCubes_inr] at hc
    obtain ⟨hcH, hEq⟩ := mem_highCompCubes_iff.mp hc
    have hz : c.2.2 ≠ 0 := by have := (mem_highCubes.mp hcH).2; omega
    simp only [lhVertexOf, hz, ↓reduceDIte, Sum.inr.injEq]
    exact hEq.symm

/-- Distinct vertices of `lowHighGraph C` have disjoint cube sets. -/
theorem disjoint_lhCubes {C : Finset Coord} (hnn : IsNonneg C) {u v : LowHighVertex C}
    (hne : u ≠ v) : Disjoint (lhCubes C u) (lhCubes C v) := by
  refine Finset.disjoint_left.mpr fun c hcu hcv ↦ hne ?_
  exact (eq_lhVertexOf_of_mem hnn hcu).trans (eq_lhVertexOf_of_mem hnn hcv).symm

/-- `lowHighGraph C` is bipartite: no two low components are adjacent. -/
theorem not_lowHighGraph_adj_inl {C : Finset Coord} (L₁ L₂ : LowComp C) :
    ¬ (lowHighGraph C).Adj (.inl L₁) (.inl L₂) := by
  intro h
  obtain ⟨hne, hadj⟩ := (lowHighGraph_adj _ _).mp h
  rw [lhCubes_inl, lhCubes_inl] at hadj
  obtain ⟨u, hu, v, hv, huv⟩ := setsAdj_iff.mp hadj
  have h1 := mem_lowCompCubes_iff.mp hu
  have h2 := mem_lowCompCubes_iff.mp hv
  have hstep : (configGraph (lowCubes C)).Adj ⟨u, h1.1⟩ ⟨v, h2.1⟩ := (configGraph_adj _ _).mpr huv
  exact hne (congrArg Sum.inl (h1.2.symm.trans
    ((SimpleGraph.ConnectedComponent.eq.mpr hstep.reachable).trans h2.2)))

/-- `lowHighGraph C` is bipartite: no two high components are adjacent. -/
theorem not_lowHighGraph_adj_inr {C : Finset Coord} (H₁ H₂ : HighComp C) :
    ¬ (lowHighGraph C).Adj (.inr H₁) (.inr H₂) := by
  intro h
  obtain ⟨hne, hadj⟩ := (lowHighGraph_adj _ _).mp h
  rw [lhCubes_inr, lhCubes_inr] at hadj
  obtain ⟨u, hu, v, hv, huv⟩ := setsAdj_iff.mp hadj
  have h1 := mem_highCompCubes_iff.mp hu
  have h2 := mem_highCompCubes_iff.mp hv
  have hstep : (configGraph (highCubes C)).Adj ⟨u, h1.1⟩ ⟨v, h2.1⟩ := (configGraph_adj _ _).mpr huv
  exact hne (congrArg Sum.inr (h1.2.symm.trans
    ((SimpleGraph.ConnectedComponent.eq.mpr hstep.reachable).trans h2.2)))

/-- Adjacent vertices in `lowHighGraph C` have distinct distances from any fixed source `s`
(bipartiteness). -/
theorem lowHighGraph_dist_ne_of_adj {C : Finset Coord} (hG : (lowHighGraph C).Connected)
    {s u v : LowHighVertex C} (hadj : (lowHighGraph C).Adj u v) :
    (lowHighGraph C).dist s u ≠ (lowHighGraph C).dist s v := by
  have hparity : ∀ {a b : LowHighVertex C} (w : (lowHighGraph C).Walk a b),
      (a.isLeft ↔ b.isLeft) ↔ Even w.length := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy _ ih =>
      have hflip : ¬ (x.isLeft ↔ y.isLeft) := by
        cases x <;> cases y
        · exact (not_lowHighGraph_adj_inl _ _ hxy).elim
        · simp
        · simp
        · exact (not_lowHighGraph_adj_inr _ _ hxy).elim
      simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
      tauto
  intro heq
  obtain ⟨w₁, hw₁⟩ := hG.exists_walk_length_eq_dist s u
  obtain ⟨w₂, hw₂⟩ := hG.exists_walk_length_eq_dist s v
  have h1 := hparity w₁
  have h2 := hparity w₂
  have hflip : ¬ (u.isLeft ↔ v.isLeft) := by
    cases u <;> cases v
    · exact (not_lowHighGraph_adj_inl _ _ hadj).elim
    · simp
    · simp
    · exact (not_lowHighGraph_adj_inr _ _ hadj).elim
  have hev : Even w₁.length ↔ Even w₂.length := by rw [hw₁, hw₂, heq]
  tauto

/-- `lowHighGraph C` is connected whenever `C` is connected and nonnegative (`main.tex:385`). -/
theorem lowHighGraph_connected {C : Finset Coord} (hconn : IsConnected C) (hnn : IsNonneg C) :
    (lowHighGraph C).Connected := by
  obtain ⟨c₀, hc₀⟩ := hconn.nonempty
  have : Nonempty (LowHighVertex C) := ⟨lhVertexOf hnn c₀ hc₀⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨a, ha⟩ := (isConnected_lhCubes u).nonempty
  obtain ⟨b, hb⟩ := (isConnected_lhCubes v).nonempty
  obtain ⟨w⟩ := hconn.preconnected ⟨a, lhCubes_subset_C u ha⟩ ⟨b, lhCubes_subset_C v hb⟩
  have hwalk : ∀ {x y : ↥C} (p : (configGraph C).Walk x y),
      (lowHighGraph C).Reachable (lhVertexOf hnn x.1 x.2) (lhVertexOf hnn y.1 y.2) := by
    intro x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x₁ x₂ x₃ hadj _ ih =>
      by_cases heq : lhVertexOf hnn x₁.1 x₁.2 = lhVertexOf hnn x₂.1 x₂.2
      · rwa [heq]
      · have hstep : (lowHighGraph C).Adj (lhVertexOf hnn x₁.1 x₁.2)
            (lhVertexOf hnn x₂.1 x₂.2) :=
          (lowHighGraph_adj _ _).mpr ⟨heq, setsAdj_iff.mpr ⟨x₁.1, mem_lhCubes_lhVertexOf hnn x₁.2,
            x₂.1, mem_lhCubes_lhVertexOf hnn x₂.2, (configGraph_adj x₁ x₂).mp hadj⟩⟩
        exact hstep.reachable.trans ih
  rw [eq_lhVertexOf_of_mem hnn ha, eq_lhVertexOf_of_mem hnn hb]
  exact hwalk w

/-- Lift a walk in `lowHighGraph C` avoiding a predicate `P` to reachability in `configGraph S`
whenever every visited vertex's cube set lies in `S`. -/
private theorem lift_lh_walk {C S : Finset Coord} {P : LowHighVertex C → Prop}
    (hS : ∀ u, P u → lhCubes C u ⊆ S)
    {u v : LowHighVertex C} (w : (lowHighGraph C).Walk u v)
    (hP : ∀ x ∈ w.support, P x)
    {a b : Coord} (ha : a ∈ lhCubes C u) (hb : b ∈ lhCubes C v) :
    (configGraph S).Reachable ⟨a, hS u (hP u w.start_mem_support) ha⟩
      ⟨b, hS v (hP v w.end_mem_support) hb⟩ := by
  induction w generalizing a with
  | @nil u₀ =>
    exact configGraph_reachable_of_subset (hS u₀ (hP u₀ (by simp))) ha hb
      ((isConnected_lhCubes u₀).preconnected ⟨a, ha⟩ ⟨b, hb⟩)
  | @cons u₁ u₂ u₃ hadj w' ih =>
    have hP₁ : P u₁ := hP u₁ (by simp)
    have hP₂ : P u₂ := hP u₂ (by simp [w'.start_mem_support])
    have hPw' : ∀ x ∈ w'.support, P x := fun x hx ↦ hP x (by simp [hx])
    obtain ⟨x₁, hx₁, x₂, hx₂, hxadj⟩ := setsAdj_iff.mp ((lowHighGraph_adj _ _).mp hadj).2
    have hr1 : (configGraph S).Reachable ⟨a, hS u₁ hP₁ ha⟩ ⟨x₁, hS u₁ hP₁ hx₁⟩ :=
      configGraph_reachable_of_subset (hS u₁ hP₁) ha hx₁
        ((isConnected_lhCubes u₁).preconnected ⟨a, ha⟩ ⟨x₁, hx₁⟩)
    have hstep : (configGraph S).Adj ⟨x₁, hS u₁ hP₁ hx₁⟩ ⟨x₂, hS u₂ hP₂ hx₂⟩ :=
      (configGraph_adj _ _).mpr hxadj
    exact hr1.trans (hstep.reachable.trans (ih hPw' hx₂ hb))

/-- Every locally furthest vertex `u ∈ U` (`u ≠ .inl R`) is a non-cut subset of `C`
(`main.tex:455`). -/
theorem locallyFurthest_nonCut {C : Finset Coord} (hconn : IsConnected C) (hnn : IsNonneg C)
    (R : LowComp C) {u : LowHighVertex C} (hne : u ≠ .inl R) (hfur : IsLocallyFurthest C R u) :
    IsConnected (C \ lhCubes C u) := by
  classical
  have hG := lowHighGraph_connected hconn hnn
  obtain ⟨r₀, hr₀⟩ := (isConnected_lhCubes (.inl R)).nonempty
  have hr₀_sdiff : r₀ ∈ C \ lhCubes C u :=
    Finset.mem_sdiff.mpr ⟨lhCubes_subset_C _ hr₀,
      Finset.disjoint_left.mp (disjoint_lhCubes hnn hne.symm) hr₀⟩
  rw [isConnected_iff]
  have : Nonempty ↥(C \ lhCubes C u) := ⟨⟨r₀, hr₀_sdiff⟩⟩
  have hto_r : ∀ x : ↥(C \ lhCubes C u),
      (configGraph (C \ lhCubes C u)).Reachable ⟨r₀, hr₀_sdiff⟩ x := by
    intro ⟨x, hx⟩
    obtain ⟨hxC, hxu⟩ := Finset.mem_sdiff.mp hx
    let v := lhVertexOf hnn x hxC
    have hvne : v ≠ u := fun heq ↦ hxu (heq ▸ mem_lhCubes_lhVertexOf hnn hxC)
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist (.inl R) v
    have hno_u : ∀ z ∈ w.support, z ≠ u := by
      intro z hz hzu
      rcases hzu with rfl
      have hne_end : z ≠ v := hvne.symm
      -- Split `w` at `z`; the step immediately after `z` must have larger distance from `R`.
      let p := w.takeUntil z hz
      let q := w.dropUntil z hz
      have hlen_sum : p.length + q.length = w.length := by
        rw [← SimpleGraph.Walk.length_append]
        exact congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec w hz)
      have hq_pos : 0 < q.length := by
        cases hq : q with
        | nil => exact (hne_end rfl).elim
        | cons _ _ => simp
      cases hq : q with
      | nil => simp [hq] at hq_pos
      | @cons _ w₂ _ hadj q' =>
        have hp_le : (lowHighGraph C).dist (.inl R) z ≤ p.length := SimpleGraph.dist_le p
        have hq'_le : (lowHighGraph C).dist w₂ v ≤ q'.length := SimpleGraph.dist_le q'
        have htri := simpleGraph_dist_triangle (hG.preconnected (.inl R) w₂) (hG.preconnected w₂ v)
        have hlt := isLocallyFurthest_iff.mp hfur w₂ hadj
        have hq_len : q.length = q'.length + 1 := by simp [hq]
        omega
    have hS : ∀ z, z ≠ u → lhCubes C z ⊆ C \ lhCubes C u := fun z hz c hc ↦
      Finset.mem_sdiff.mpr ⟨lhCubes_subset_C z hc,
        Finset.disjoint_left.mp (disjoint_lhCubes hnn hz) hc⟩
    exact lift_lh_walk hS w hno_u hr₀ (mem_lhCubes_lhVertexOf hnn hxC)
  exact ⟨fun a b ↦ (hto_r a).symm.trans (hto_r b)⟩

/-- If `d ≥ 2` and `R` is a valid root, then no high component can achieve distance `≥ 2` and be
locally furthest (`main.tex:456, 462`). In particular, any global max-distance vertex at distance
`≥ 2` is a low component. -/
theorem maxDist_vertex_is_low_of_two_le {C : Finset Coord} (hval : IsValidConfig C)
    (hnoAE : ¬ AdmitsAtoE C) (hnoF : ¬ AppliesF C)
    {R : LowComp C} (hR : IsRoot C R)
    {u : LowHighVertex C} (hfur : IsLocallyFurthest C R u)
    (hge2 : 2 ≤ (lowHighGraph C).dist (.inl R) u) :
    ∃ L : LowComp C, u = .inl L := by
  cases u with
  | inl L => exact ⟨L, rfl⟩
  | inr H =>
    exfalso
    have hcompl : IsConnected (C \ highCompCubes C H) := by
      rw [← lhCubes_inr]
      exact locallyFurthest_nonCut hval.connected hval.nonneg R (by simp) hfur
    have hfin := lemma_high_component_finished hval hnoAE hnoF H hcompl
    obtain ⟨c, hcH⟩ := (isConnected_lhCubes (.inr H)).nonempty
    rw [lhCubes_inr] at hcH
    have h001 : (0, 0, 1) ∈ highCompCubes C H :=
      corollary_high_component_finished_contains_origin_up hval.nonneg H ⟨c, hcH, hfin c hcH⟩
    have h000C : (0, 0, 0) ∈ C :=
      (isFinishedCube_iff.mp (hfin (0, 0, 1) h001)) 0 0 0 le_rfl le_rfl le_rfl le_rfl le_rfl
        (by norm_num)
    have h000R : (0, 0, 0) ∈ lowCompCubes C R := isRoot_iff.mp hR h000C
    have hadjRH : (lowHighGraph C).Adj (.inl R) (.inr H) :=
      (lowHighGraph_adj _ _).mpr ⟨by simp, by
        rw [lhCubes_inl, lhCubes_inr]
        exact setsAdj_iff.mpr ⟨(0, 0, 0), h000R, (0, 0, 1), h001, gridAdj_vert_succ⟩⟩
    have hd1 : (lowHighGraph C).dist (.inl R) (.inr H) ≤ 1 := by
      have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadjRH SimpleGraph.Walk.nil)
      simpa using this
    omega

/-- Manhattan ($L_1$) lower bound on shortest-path distance in `configGraph S`. -/
theorem grid_l1_le_configGraph_dist {S : Finset Coord} {u v : ↥S}
    (hreach : (configGraph S).Reachable u v) :
    |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| ≤
      ((configGraph S).dist u v : ℤ) := by
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  rw [← hw]
  clear hw hreach
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    have hstep := (gridAdj_iff a.1 b.1).mp ((configGraph_adj a b).mp hab)
    have hx : |a.1.1 - c.1.1| ≤ |a.1.1 - b.1.1| + |b.1.1 - c.1.1| := by
      simpa [sub_add_sub_cancel] using abs_add_le (a.1.1 - b.1.1) (b.1.1 - c.1.1)
    have hy : |a.1.2.1 - c.1.2.1| ≤ |a.1.2.1 - b.1.2.1| + |b.1.2.1 - c.1.2.1| := by
      simpa [sub_add_sub_cancel] using abs_add_le (a.1.2.1 - b.1.2.1) (b.1.2.1 - c.1.2.1)
    have hz : |a.1.2.2 - c.1.2.2| ≤ |a.1.2.2 - b.1.2.2| + |b.1.2.2 - c.1.2.2| := by
      simpa [sub_add_sub_cancel] using abs_add_le (a.1.2.2 - b.1.2.2) (b.1.2.2 - c.1.2.2)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-! ### Lemma 10 (`lem:clear_low_component`, `main.tex:469-471`) -/

/-- **Lemma 10** (`lem:clear_low_component`, `main.tex:469-471`): Assume $\C$ is a valid
nonnegative configuration admitting no moves of types (a)–(f). Let $R$ be a low component, let
$L_0$ be a low component at maximum distance $d \ge 2$ from $R$ in $\mathcal{LH}_\C$, and let $H$
be a high component adjacent to $L_0$. Then at least one low component $L \in \mathcal{L}_H$
(locally furthest from $R$ and adjacent to $H$) is connected to $H$ via a pillar $P$ of $H$ that
is a clearing pillar for $L$ (a non-cut pillar of $\C \setminus L$). -/
theorem lemma_clear_low_component {C : Finset Coord} (hval : IsValidConfig C)
    (hnoAE : ¬ AdmitsAtoE C) (hnoF : ¬ AppliesF C)
    (R L₀ : LowComp C) (H : HighComp C)
    (hmax : ∀ v : LowHighVertex C,
      (lowHighGraph C).dist (.inl R) v ≤ (lowHighGraph C).dist (.inl R) (.inl L₀))
    (hd2 : 2 ≤ (lowHighGraph C).dist (.inl R) (.inl L₀))
    (hHL₀ : (lowHighGraph C).Adj (.inr H) (.inl L₀)) :
    ∃ (L : LowComp C) (P : Subpillar),
      IsLocallyFurthest C R (.inl L) ∧
      (lowHighGraph C).Adj (.inr H) (.inl L) ∧
      L ≠ R ∧
      IsConnected (C \ lowCompCubes C L) ∧
      IsMaxSubpillar (highCompCubes C H) P ∧
      IsClearingSubpillar C L P := by
  classical
  have hG := lowHighGraph_connected hval.connected hval.nonneg
  let d := (lowHighGraph C).dist (.inl R) (.inl L₀)
  -- `dist(R, H) = d - 1`
  have hdistH : (lowHighGraph C).dist (.inl R) (.inr H) + 1 = d := by
    have hle1 : (lowHighGraph C).dist (.inl R) (.inr H) ≤ d := hmax (.inr H)
    have hne : (lowHighGraph C).dist (.inl R) (.inr H) ≠ d :=
      lowHighGraph_dist_ne_of_adj hG hHL₀
    have htri := simpleGraph_dist_triangle (hG.preconnected (.inl R) (.inr H))
      (hG.preconnected (.inr H) (.inl L₀))
    have hd1 : (lowHighGraph C).dist (.inr H) (.inl L₀) ≤ 1 := by
      simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hHL₀ SimpleGraph.Walk.nil)
    omega
  -- Every vertex at distance `d` is locally furthest (belongs to `U`).
  have hfur_of_dist : ∀ v : LowHighVertex C,
      (lowHighGraph C).dist (.inl R) v = d → IsLocallyFurthest C R v := by
    intro v hv
    rw [isLocallyFurthest_iff]
    intro w hadj
    have hle := hmax w
    have hne := lowHighGraph_dist_ne_of_adj hG (s := .inl R) hadj
    omega
  -- Define `LH := {L : LowComp C | IsLocallyFurthest C R (.inl L) ∧ Adj (.inr H) (.inl L)}`.
  let LH : LowComp C → Prop := fun L ↦
    IsLocallyFurthest C R (.inl L) ∧ (lowHighGraph C).Adj (.inr H) (.inl L)
  have hLH_dist : ∀ L, LH L → (lowHighGraph C).dist (.inl R) (.inl L) = d := by
    intro L ⟨hfur, hadj⟩
    have hlt := isLocallyFurthest_iff.mp hfur (.inr H) hadj.symm
    have hle := hmax (.inl L)
    omega
  have hLH_iff_dist : ∀ L, (lowHighGraph C).Adj (.inr H) (.inl L) →
      (LH L ↔ (lowHighGraph C).dist (.inl R) (.inl L) = d) := by
    intro L hadj
    exact ⟨hLH_dist L, fun hd ↦ ⟨hfur_of_dist (.inl L) hd, hadj⟩⟩
  have hL₀_LH : LH L₀ := ⟨hfur_of_dist (.inl L₀) rfl, hHL₀⟩
  -- Define `C'` by removing all low components in `LH`.
  let C' : Finset Coord := C.filter fun c ↦ ∀ L : LowComp C, LH L → c ∉ lowCompCubes C L
  have hC'_sub : C' ⊆ C := Finset.filter_subset _ _
  have hH_sub_C' : highCompCubes C H ⊆ C' := by
    intro c hc
    refine Finset.mem_filter.mpr ⟨highCompCubes_subset_C H hc, fun L _ hcL ↦ ?_⟩
    exact Finset.disjoint_left.mp
      (disjoint_lhCubes hval.nonneg (by simp : (.inr H : LowHighVertex C) ≠ .inl L))
      (by rwa [lhCubes_inr]) (by rwa [lhCubes_inl])
  have hR_not_LH : ¬ LH R := by
    intro hR; have := hLH_dist R hR; simp [d] at this; omega
  have hR_sub_C' : lowCompCubes C R ⊆ C' := by
    intro c hc
    refine Finset.mem_filter.mpr ⟨lowCompCubes_subset_C R hc, fun L hL hcL ↦ ?_⟩
    have hc' : c ∈ lhCubes C (.inl R) := by rwa [lhCubes_inl]
    have hcL' : c ∈ lhCubes C (.inl L) := by rwa [lhCubes_inl]
    have heq : (Sum.inl R : LowHighVertex C) = .inl L :=
      (eq_lhVertexOf_of_mem hval.nonneg hc').trans (eq_lhVertexOf_of_mem hval.nonneg hcL').symm
    exact hR_not_LH (Sum.inl.inj heq ▸ hL)
  -- Helper: any vertex `v` not in `LH` (and `v ≠ .inr H`) has a shortest path from `R` avoiding
  -- both `.inr H` and all `.inl L` (`LH L`).
  have havoid_LH : ∀ v : LowHighVertex C, (∀ L, LH L → v ≠ .inl L) →
      ∃ w : (lowHighGraph C).Walk (.inl R) v,
        (∀ z ∈ w.support, ∀ L, LH L → z ≠ .inl L) ∧
        (v ≠ .inr H → ∀ z ∈ w.support, z ≠ .inr H) := by
    intro v hv
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist (.inl R) v
    refine ⟨w, ?_, ?_⟩
    · intro z hz L hL hzeq
      subst hzeq
      by_cases hvL : v = .inl L
      · exact hv L hL hvL
      · let p := w.takeUntil (.inl L) hz
        let q := w.dropUntil (.inl L) hz
        have hsum : p.length + q.length = w.length := by
          rw [← SimpleGraph.Walk.length_append]
          exact congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec w hz)
        have hqpos : 0 < q.length := by
          cases hq : q with
          | nil => exact (hvL rfl).elim
          | cons _ _ => simp
        have hple : d ≤ p.length := hLH_dist L hL ▸ SimpleGraph.dist_le p
        have hvle : w.length ≤ d := hw.symm ▸ hmax v
        omega
    · intro hvH z hz hzeq
      subst hzeq
      let p := w.takeUntil (.inr H) hz
      let q := w.dropUntil (.inr H) hz
      have hsum : p.length + q.length = w.length := by
        rw [← SimpleGraph.Walk.length_append]
        exact congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec w hz)
      cases hq : q with
      | nil => exact hvH rfl
      | @cons _ w₂ _ hadj q' =>
        have hple : d - 1 ≤ p.length := by have := SimpleGraph.dist_le p; omega
        have hq'_le : (lowHighGraph C).dist w₂ v ≤ q'.length := SimpleGraph.dist_le q'
        have htri := simpleGraph_dist_triangle (hG.preconnected (.inl R) w₂) (hG.preconnected w₂ v)
        have hqlen : q.length = q'.length + 1 := by simp [hq]
        have hw₂_dist : (lowHighGraph C).dist (.inl R) w₂ = d := by
          have hle := hmax w₂
          have hne := lowHighGraph_dist_ne_of_adj hG (s := .inl R) hadj
          omega
        cases w₂ with
        | inr H₂ => exact (not_lowHighGraph_adj_inr H H₂ hadj).elim
        | inl L₂ =>
          have hL₂_LH : LH L₂ := (hLH_iff_dist L₂ hadj).mpr hw₂_dist
          cases q' with
          | nil => exact hv L₂ hL₂_LH rfl
          | cons _ _ =>
            have hle := hmax v
            simp [SimpleGraph.Walk.length_cons] at hqlen
            omega
  -- `C'` is connected, and `C' \ H` is connected.
  obtain ⟨c_s, hc_sR⟩ := (isConnected_lhCubes (.inl R)).nonempty
  have hc_sR_low : c_s ∈ lowCompCubes C R := by rwa [lhCubes_inl] at hc_sR
  have hc_sC' : c_s ∈ C' := hR_sub_C' hc_sR_low
  have hC'_conn : IsConnected C' := by
    rw [isConnected_iff]
    have : Nonempty ↥C' := ⟨⟨c_s, hc_sC'⟩⟩
    have hto : ∀ x : ↥C', (configGraph C').Reachable ⟨c_s, hc_sC'⟩ x := by
      intro ⟨x, hx⟩
      obtain ⟨hxC, hxNotLH⟩ := Finset.mem_filter.mp hx
      let v := lhVertexOf hval.nonneg x hxC
      have hvNotLH : ∀ L, LH L → v ≠ .inl L := fun L hL hveq ↦ by
        have hm := mem_lhCubes_lhVertexOf hval.nonneg hxC
        rw [show lhVertexOf hval.nonneg x hxC = .inl L from hveq, lhCubes_inl] at hm
        exact hxNotLH L hL hm
      obtain ⟨w, hw1, _⟩ := havoid_LH v hvNotLH
      have hS : ∀ z, (∀ L, LH L → z ≠ .inl L) → lhCubes C z ⊆ C' := fun z hz c hc ↦
        Finset.mem_filter.mpr ⟨lhCubes_subset_C z hc, fun L hL hcL ↦
          Finset.disjoint_left.mp
            (disjoint_lhCubes hval.nonneg (hz L hL)) hc (by rwa [lhCubes_inl])⟩
      exact lift_lh_walk hS w hw1 hc_sR (mem_lhCubes_lhVertexOf hval.nonneg hxC)
    exact ⟨fun a b ↦ (hto a).symm.trans (hto b)⟩
  have hc_s_C'H : c_s ∈ C' \ highCompCubes C H :=
    Finset.mem_sdiff.mpr ⟨hc_sC', fun hm ↦
      Finset.disjoint_left.mp
        (disjoint_lhCubes hval.nonneg (by simp : (.inl R : LowHighVertex C) ≠ .inr H))
        hc_sR (by rwa [lhCubes_inr])⟩
  have hC'H_conn : IsConnected (C' \ highCompCubes C H) := by
    rw [isConnected_iff]
    have : Nonempty ↥(C' \ highCompCubes C H) := ⟨⟨c_s, hc_s_C'H⟩⟩
    have hto : ∀ x : ↥(C' \ highCompCubes C H),
        (configGraph (C' \ highCompCubes C H)).Reachable ⟨c_s, hc_s_C'H⟩ x := by
      intro ⟨x, hx⟩
      obtain ⟨hxC', hxNotH⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxC, hxNotLH⟩ := Finset.mem_filter.mp hxC'
      let v := lhVertexOf hval.nonneg x hxC
      have hvNotLH : ∀ L, LH L → v ≠ .inl L := fun L hL hveq ↦ by
        have hm := mem_lhCubes_lhVertexOf hval.nonneg hxC
        rw [show lhVertexOf hval.nonneg x hxC = .inl L from hveq, lhCubes_inl] at hm
        exact hxNotLH L hL hm
      have hvNotH : v ≠ .inr H := fun hveq ↦ by
        have hm := mem_lhCubes_lhVertexOf hval.nonneg hxC
        rw [show lhVertexOf hval.nonneg x hxC = .inr H from hveq, lhCubes_inr] at hm
        exact hxNotH hm
      obtain ⟨w, hw1, hw2⟩ := havoid_LH v hvNotLH
      have hS : ∀ z, ((∀ L, LH L → z ≠ .inl L) ∧ z ≠ .inr H) →
          lhCubes C z ⊆ C' \ highCompCubes C H := fun z ⟨hz1, hz2⟩ c hc ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨lhCubes_subset_C z hc, fun L hL hcL ↦
            Finset.disjoint_left.mp (disjoint_lhCubes hval.nonneg (hz1 L hL)) hc
              (by rwa [lhCubes_inl])⟩,
          fun hm ↦ Finset.disjoint_left.mp (disjoint_lhCubes hval.nonneg hz2) hc
            (by rwa [lhCubes_inr])⟩
      exact lift_lh_walk hS w (fun z hz ↦ ⟨hw1 z hz, hw2 hvNotH z hz⟩) hc_sR
        (mem_lhCubes_lhVertexOf hval.nonneg hxC)
    exact ⟨fun a b ↦ (hto a).symm.trans (hto b)⟩
  -- Define `H_LH`: cubes of `H` adjacent to some `L ∈ LH`.
  let H_LH : Finset Coord := (highCompCubes C H).filter fun c ↦
    ∃ L : LowComp C, LH L ∧ ∃ u ∈ lowCompCubes C L, gridAdj c u
  have hHLH_ne : H_LH.Nonempty := by
    have hsets := ((lowHighGraph_adj _ _).mp hHL₀).2
    rw [lhCubes_inr, lhCubes_inl] at hsets
    obtain ⟨c, hcH, u, huL₀, hadj⟩ := setsAdj_iff.mp hsets
    exact ⟨c, Finset.mem_filter.mpr ⟨hcH, L₀, hL₀_LH, u, huL₀, hadj⟩⟩
  -- Every cube `c ∈ H_LH` has `c.2.2 = 1` and `(c.1, c.2.1, 0) ∈ L`.
  have hHLH_z1 : ∀ c ∈ H_LH, c.2.2 = 1 ∧ ∃ L : LowComp C, LH L ∧
    (c.1, c.2.1, 0) ∈ lowCompCubes C L := by
    intro c hc
    obtain ⟨hcH, L, hL, u, huL, hadj⟩ := Finset.mem_filter.mp hc
    have hcz : 1 ≤ c.2.2 := by
      have := (mem_highCubes.mp (mem_highCompCubes_iff.mp hcH).1).2; omega
    have huz : u.2.2 = 0 := (mem_lowCubes.mp (mem_lowCompCubes_iff.mp huL).1).2
    have hdiff := (gridAdj_iff c u).mp hadj
    have habsx := abs_nonneg (c.1 - u.1)
    have habsy := abs_nonneg (c.2.1 - u.2.1)
    have habsz : |c.2.2 - u.2.2| = c.2.2 := by rw [huz, sub_zero, abs_of_nonneg (by omega)]
    have hcz1 : c.2.2 = 1 := by omega
    have hux : u.1 = c.1 := by
      have h0 : |c.1 - u.1| = 0 := by omega
      linarith [abs_eq_zero.mp h0]
    have huy : u.2.1 = c.2.1 := by
      have h0 : |c.2.1 - u.2.1| = 0 := by omega
      linarith [abs_eq_zero.mp h0]
    have hueq : u = (c.1, c.2.1, 0) := by
      rcases u with ⟨ux, uy, uz⟩; simp only [Prod.mk.injEq]; dsimp at hux huy huz; exact ⟨hux, huy,
        huz⟩
    exact ⟨hcz1, L, hL, hueq ▸ huL⟩
  -- Pick `c ∈ H_LH` farthest from `c_s` in `configGraph C'`.
  let distC' : Coord → ℕ := fun q ↦
    if hq : q ∈ C' then (configGraph C').dist ⟨c_s, hc_sC'⟩ ⟨q, hq⟩ else 0
  obtain ⟨c, hc_HLH, hc_max⟩ := Finset.exists_max_image H_LH distC' hHLH_ne
  have hcH : c ∈ highCompCubes C H := (Finset.mem_filter.mp hc_HLH).1
  obtain ⟨hcz1, L, hL_LH, hc0_L⟩ := hHLH_z1 c hc_HLH
  let P := pillarOf (highCompCubes C H) c hcH
  have hPp : IsMaxSubpillar (highCompCubes C H) P := pillarOf_isPillar hcH
  have hcP : c ∈ P.cubes := mem_pillarOf hcH
  have hcP_coords := (Subpillar.mem_cubes_iff P c).mp hcP
  have hPzb1 : P.zb = 1 := by
    have hge : 1 ≤ P.zb := by
      have := (mem_highCubes.mp (mem_highCompCubes_iff.mp (hPp.subset P.bottom_mem_cubes)).1).2
      dsimp at this; omega
    omega
  -- Claim 1: `P` is a non-cut set of `C'`, i.e. `C' \ P.cubes` is connected.
  have hC'P_conn : IsConnected (C' \ P.cubes) := by
    by_contra hdisc
    have hC'H_sub : C' \ highCompCubes C H ⊆ C' \ P.cubes := fun q hq ↦
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1, fun hqP ↦
        (Finset.mem_sdiff.mp hq).2 (hPp.subset hqP)⟩
    let K₀ : (configGraph (C' \ P.cubes)).ConnectedComponent :=
      (configGraph (C' \ P.cubes)).connectedComponentMk ⟨c_s, hC'H_sub hc_s_C'H⟩
    have hC'H_in_K₀ : C' \ highCompCubes C H ⊆ compCubes (C' \ P.cubes) K₀ := by
      intro q hq
      refine mem_compCubes_iff.mpr ⟨hC'H_sub hq, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
      exact configGraph_reachable_of_subset hC'H_sub hq hc_s_C'H
        (hC'H_conn.preconnected ⟨q, hq⟩ ⟨c_s, hc_s_C'H⟩)
    have hex_K : ∃ w, ∃ hw : w ∈ C' \ P.cubes,
        (configGraph (C' \ P.cubes)).connectedComponentMk ⟨w, hw⟩ ≠ K₀ := by
      by_contra hall; push Not at hall; apply hdisc
      rw [isConnected_iff]; have : Nonempty ↥(C' \ P.cubes) := ⟨⟨c_s, hC'H_sub hc_s_C'H⟩⟩
      exact ⟨fun a b ↦ SimpleGraph.ConnectedComponent.eq.mp
        ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩
    obtain ⟨w, hw, hwne⟩ := hex_K
    let K : (configGraph (C' \ P.cubes)).ConnectedComponent :=
      (configGraph (C' \ P.cubes)).connectedComponentMk ⟨w, hw⟩
    let H' := compCubes (C' \ P.cubes) K
    have hH'sub_HP : H' ⊆ highCompCubes C H \ P.cubes := by
      intro q hq
      obtain ⟨hqC'P, hqK⟩ := mem_compCubes_iff.mp hq
      obtain ⟨hqC', hqP⟩ := Finset.mem_sdiff.mp hqC'P
      refine Finset.mem_sdiff.mpr ⟨?_, hqP⟩
      by_contra hqNotH
      have hqK₀ := (mem_compCubes_iff.mp (hC'H_in_K₀ (Finset.mem_sdiff.mpr ⟨hqC', hqNotH⟩))).2
      exact hwne (hqK.symm.trans hqK₀)
    -- Show `H'` contains NO cube of `H_LH` using the 3D `L₁` distance inequality (`main.tex:482`).
    have hH'_disj_HLH : ∀ q ∈ H', q ∉ H_LH := by
      intro q hqH' hqHLH
      have hqz1 : q.2.2 = 1 := (hHLH_z1 q hqHLH).1
      have hqC' : q ∈ C' := hH_sub_C' (Finset.mem_sdiff.mp (hH'sub_HP hqH')).1
      have hqNotP : q ∉ P.cubes := (Finset.mem_sdiff.mp (hH'sub_HP hqH')).2
      -- Take a shortest walk in `C'` from `c_s` to `q`. It must intersect `P`.
      obtain ⟨walk, hwalk_len⟩ :=
        (hC'_conn.preconnected ⟨c_s, hc_sC'⟩ ⟨q, hqC'⟩).exists_walk_length_eq_dist
      have hhitsP : ∃ p ∈ walk.support, p.1 ∈ P.cubes := by
        by_contra hnoP
        push Not at hnoP
        have hlift : ∀ {a b : ↥C'} (p : (configGraph C').Walk a b)
            (hp : ∀ x ∈ p.support, x.1 ∉ P.cubes),
            (configGraph (C' \ P.cubes)).Reachable
              ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, hp a p.start_mem_support⟩⟩
              ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hp b p.end_mem_support⟩⟩ := by
          intro a b p hp
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ hadj p' ih =>
            have hstep : (configGraph (C' \ P.cubes)).Adj
                ⟨x₁.1, Finset.mem_sdiff.mpr ⟨x₁.2, hp x₁ (by simp)⟩⟩
                ⟨x₂.1, Finset.mem_sdiff.mpr ⟨x₂.2, hp x₂ (by simp [p'.start_mem_support])⟩⟩ :=
              (configGraph_adj _ _).mpr ((configGraph_adj x₁ x₂).mp hadj)
            exact hstep.reachable.trans (ih (fun x hx ↦ hp x (by simp [hx])))
        have hr := hlift walk hnoP
        have hqK := (mem_compCubes_iff.mp hqH').2
        exact hwne (hqK.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr hr.symm))
      obtain ⟨p, hp_supp, hpP⟩ := hhitsP
      let p1 := walk.takeUntil p hp_supp
      let p2 := walk.dropUntil p hp_supp
      have hlen_sum : p1.length + p2.length = walk.length := by
        rw [← SimpleGraph.Walk.length_append]
        exact congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec walk hp_supp)
      have hp_coords := (Subpillar.mem_cubes_iff P p.1).mp hpP
      -- Since `q.2.2 = 1` and `q ∉ P.cubes`, `(q.1, q.2.1) ≠ (P.x, P.y)`.
      have hxy_ne : (q.1, q.2.1) ≠ (P.x, P.y) := by
        intro heq
        apply hqNotP
        rw [Subpillar.mem_cubes_iff]
        exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq, by omega, by omega⟩
      have hxy_pos : 1 ≤ |p.1.1 - q.1| + |p.1.2.1 - q.2.1| := by
        rw [hp_coords.1, hp_coords.2.1]
        by_contra hlt
        have h1 := abs_nonneg (P.x - q.1); have h2 := abs_nonneg (P.y - q.2.1)
        have hx0 : |P.x - q.1| = 0 := by omega
        have hy0 : |P.y - q.2.1| = 0 := by omega
        exact hxy_ne (Prod.ext
          (by linarith [abs_eq_zero.mp hx0]) (by linarith [abs_eq_zero.mp hy0]))
      have hp2_ge : (p.1.2.2 : ℤ) ≤ (p2.length : ℤ) := by
        have hl1 := grid_l1_le_configGraph_dist p2.reachable
        dsimp only at hl1
        have hdle : (configGraph C').dist p ⟨q, hqC'⟩ ≤ p2.length := SimpleGraph.dist_le p2
        have hz_eq : |p.1.2.2 - q.2.2| = p.1.2.2 - 1 := by
          rw [hqz1, abs_of_nonneg (by omega)]
        omega
      -- Walk inside `P ⊆ C'` from `p` straight down to `c = (P.x, P.y, 1)` in `p.1.2.2 - 1` steps.
      have hp_to_c : ∀ (n : ℕ) (hn : (n : ℤ) ≤ P.zt - 1),
          (configGraph C').dist ⟨(P.x, P.y, (1 : ℤ) + n), hH_sub_C' (hPp.subset
            ((Subpillar.mem_cubes_iff P _).mpr ⟨rfl, rfl, by dsimp; omega, by dsimp; omega⟩))⟩
            ⟨c, hH_sub_C' hcH⟩ ≤ n := by
        intro n
        induction n with
        | zero =>
          intro _
          have heq : (P.x, P.y, (1 : ℤ)) = c := by
            rcases c with ⟨cx, cy, cz⟩; simp only [Prod.mk.injEq]; dsimp at hcP_coords hcz1; omega
          simp [heq]
        | succ k ih =>
          intro hk
          have hstep : (configGraph C').Adj
              ⟨(P.x, P.y, (1 : ℤ) + (k + 1 : ℕ)), hH_sub_C' (hPp.subset
                ((Subpillar.mem_cubes_iff P _).mpr ⟨rfl, rfl, by dsimp; omega, by dsimp; omega⟩))⟩
              ⟨(P.x, P.y, (1 : ℤ) + (k : ℕ)), hH_sub_C' (hPp.subset
                ((Subpillar.mem_cubes_iff P _).mpr
                  ⟨rfl, rfl, by dsimp; omega, by dsimp; omega⟩))⟩ := by
            rw [configGraph_adj, gridAdj_iff]; dsimp; ring_nf; norm_num
          have htri := simpleGraph_dist_triangle hstep.reachable
            (hC'_conn.preconnected _ ⟨c, hH_sub_C' hcH⟩)
          have h1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hstep SimpleGraph.Walk.nil)
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h1
          have h2 := ih (by omega)
          omega
      have hdist_pc : (configGraph C').dist p ⟨c, hH_sub_C' hcH⟩ ≤ (p.1.2.2 - 1).toNat := by
        have h := hp_to_c (p.1.2.2 - 1).toNat (by omega)
        have hpeq : p = ⟨(P.x, P.y, (1 : ℤ) + ((p.1.2.2 - 1).toNat : ℤ)),
            hH_sub_C' (hPp.subset ((Subpillar.mem_cubes_iff P _).mpr
              ⟨rfl, rfl, by dsimp; omega, by dsimp; omega⟩))⟩ := by
          apply Subtype.ext; rcases p with ⟨⟨px, py, pz⟩, _⟩
          simp only [Prod.mk.injEq]; dsimp at hp_coords; omega
        rwa [← hpeq] at h
      have htri_c := simpleGraph_dist_triangle (hC'_conn.preconnected ⟨c_s, hc_sC'⟩ p)
        (hC'_conn.preconnected p ⟨c, hH_sub_C' hcH⟩)
      have hp1_ge : (configGraph C').dist ⟨c_s, hc_sC'⟩ p ≤ p1.length := SimpleGraph.dist_le p1
      have hmax_q := hc_max q hqHLH
      simp only [distC', hqC', hH_sub_C' hcH, ↓reduceDIte] at hmax_q
      omega
    -- Apply Lemma 5 to `H'` as a component of `H \ P`, obtaining a non-cut pillar `P'` of `C`.
    have hHP_sub_C'P : highCompCubes C H \ P.cubes ⊆ C' \ P.cubes :=
      Finset.sdiff_subset_sdiff hH_sub_C' (Finset.Subset.refl _)
    obtain ⟨K', hK'eq⟩ := exists_compCubes_eq_of_subset hHP_sub_C'P K hH'sub_HP
    obtain ⟨P', hP'H', hP'H, _, hP'ncH⟩ := lemma_common_non_cut H hPp K'
    rw [hK'eq] at hP'H'
    have hH'_noadj_C'H : ¬ SetsAdj H' (C' \ highCompCubes C H) := by
      intro hadj
      obtain ⟨u, huH', v, hv, huv⟩ := setsAdj_iff.mp hadj
      have hv_notH' : v ∉ H' := fun hvH' ↦
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp (hH'sub_HP hvH')).1
      exact not_setsAdj_compCubes_sdiff K
        (setsAdj_iff.mpr ⟨u, huH', v, Finset.mem_sdiff.mpr ⟨hC'H_sub hv, hv_notH'⟩, huv⟩)
    have hH'_noadj_LH : ∀ L', LH L' → ¬ SetsAdj H' (lowCompCubes C L') := by
      intro L' hL' hadj
      obtain ⟨u, huH', v, hvL', huv⟩ := setsAdj_iff.mp hadj
      exact hH'_disj_HLH u huH' (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp (hH'sub_HP huH')).1, L', hL', v, hvL', huv⟩)
    have hP'below : (P'.x, P'.y, P'.zb - 1) ∉ C := by
      intro hm
      by_cases hmH : (P'.x, P'.y, P'.zb - 1) ∈ highCompCubes C H
      · exact hP'H.notMem_below hmH
      · by_cases hmC' : (P'.x, P'.y, P'.zb - 1) ∈ C'
        · exact hH'_noadj_C'H (setsAdj_iff.mpr ⟨(P'.x, P'.y, P'.zb),
            hP'H'.subset P'.bottom_mem_cubes, (P'.x, P'.y, P'.zb - 1),
            Finset.mem_sdiff.mpr ⟨hmC', hmH⟩, gridAdj_vert_pred⟩)
        · simp only [C', Finset.mem_filter] at hmC'
          push Not at hmC'
          obtain ⟨L', hL', hmL'⟩ := hmC' hm
          exact hH'_noadj_LH L' hL' (setsAdj_iff.mpr ⟨(P'.x, P'.y, P'.zb),
            hP'H'.subset P'.bottom_mem_cubes, (P'.x, P'.y, P'.zb - 1), hmL', gridAdj_vert_pred⟩)
    have hP'C : IsMaxSubpillar C P' :=
      isPillar_iff.mpr ⟨hP'H.subset.trans (highCompCubes_subset_C H), hP'below,
        pillar_of_highComp_notMem_above hP'H⟩
    -- Prove `C \ P'.cubes` is connected: every cube connects to `H \ P'.cubes` (containing `c`).
    have hP'ncC : IsNonCutSet C P'.cubes := by
      rw [isNonCutSet_iff]; right
      have hc_notP' : c ∉ P'.cubes := fun hcP' ↦
        (Finset.mem_sdiff.mp (hH'sub_HP (hP'H'.subset hcP'))).2 hcP
      have hHP'_conn : IsConnected (highCompCubes C H \ P'.cubes) :=
        hP'ncH.connected_of_nonempty ⟨c, Finset.mem_sdiff.mpr ⟨hcH, hc_notP'⟩⟩
      have hHP'_sub : highCompCubes C H \ P'.cubes ⊆ C \ P'.cubes :=
        Finset.sdiff_subset_sdiff (highCompCubes_subset_C H) (Finset.Subset.refl _)
      have hC'H_sub_CP' : C' \ highCompCubes C H ⊆ C \ P'.cubes := fun q hq ↦
        Finset.mem_sdiff.mpr ⟨hC'_sub (Finset.mem_sdiff.mp hq).1, fun hqP' ↦
          (Finset.mem_sdiff.mp hq).2 (hP'H.subset hqP')⟩
      have hlink_C'H : SetsAdj (C' \ highCompCubes C H) (highCompCubes C H \ P'.cubes) := by
        have hne_H : (highCompCubes C H).Nonempty := ⟨c, hcH⟩
        have hadj := setsAdj_sdiff_of_connected hC'_conn hH_sub_C' hne_H hC'H_conn.nonempty
        obtain ⟨u, huH, v, hv, huv⟩ := setsAdj_iff.mp hadj
        have huNotP' : u ∉ P'.cubes := fun huP' ↦
          hH'_noadj_C'H (setsAdj_iff.mpr ⟨u, hP'H'.subset huP', v, hv, huv⟩)
        exact setsAdj_iff.mpr ⟨v, hv, u, Finset.mem_sdiff.mpr ⟨huH, huNotP'⟩, gridAdj_symm huv⟩
      have hcore_conn : IsConnected ((C' \ highCompCubes C H) ∪ (highCompCubes C H \ P'.cubes)) :=
        isConnected_union hC'H_conn hHP'_conn (Or.inr hlink_C'H)
      rw [isConnected_iff]
      have hc_CP' : c ∈ C \ P'.cubes := hHP'_sub (Finset.mem_sdiff.mpr ⟨hcH, hc_notP'⟩)
      have : Nonempty ↥(C \ P'.cubes) := ⟨⟨c, hc_CP'⟩⟩
      have hto_c : ∀ q : ↥(C \ P'.cubes),
          (configGraph (C \ P'.cubes)).Reachable q ⟨c, hc_CP'⟩ := by
        intro ⟨q, hq⟩
        obtain ⟨hqC, hqP'⟩ := Finset.mem_sdiff.mp hq
        by_cases hqC' : q ∈ C'
        · have hsub_core : (C' \ highCompCubes C H) ∪ (highCompCubes C H \ P'.cubes) ⊆
              C \ P'.cubes := Finset.union_subset hC'H_sub_CP' hHP'_sub
          have hq_core : q ∈ (C' \ highCompCubes C H) ∪ (highCompCubes C H \ P'.cubes) := by
            by_cases hqH : q ∈ highCompCubes C H
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hqH, hqP'⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqC', hqH⟩)
          have hc_core : c ∈ (C' \ highCompCubes C H) ∪ (highCompCubes C H \ P'.cubes) :=
            Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcH, hc_notP'⟩)
          exact configGraph_reachable_of_subset hsub_core hq_core hc_core
            (hcore_conn.preconnected ⟨q, hq_core⟩ ⟨c, hc_core⟩)
        · simp only [C', Finset.mem_filter] at hqC'; push Not at hqC'
          obtain ⟨L', hL', hqL'⟩ := hqC' hqC
          have hsets' := ((lowHighGraph_adj _ _).mp hL'.2).2
          rw [lhCubes_inr, lhCubes_inl] at hsets'
          obtain ⟨u, huH, v, hvL', huv⟩ := setsAdj_iff.mp hsets'
          have huNotP' : u ∉ P'.cubes := fun huP' ↦
            hH'_noadj_LH L' hL' (setsAdj_iff.mpr ⟨u, hP'H'.subset huP', v, hvL', huv⟩)
          have hL'_sub : lowCompCubes C L' ⊆ C \ P'.cubes := fun x hx ↦
            Finset.mem_sdiff.mpr ⟨lowCompCubes_subset_C L' hx, fun hxP' ↦
              Finset.disjoint_left.mp
                (disjoint_lhCubes hval.nonneg (by simp : (.inl L' : LowHighVertex C) ≠ .inr H))
                (by rwa [lhCubes_inl]) (by rw [lhCubes_inr]; exact hP'H.subset hxP')⟩
          have hconnL' : IsConnected (lowCompCubes C L') := by
            rw [← lhCubes_inl]; exact isConnected_lhCubes (.inl L')
          have hr1 := configGraph_reachable_of_subset hL'_sub hqL' hvL'
            (hconnL'.preconnected ⟨q, hqL'⟩ ⟨v, hvL'⟩)
          have hstep : (configGraph (C \ P'.cubes)).Adj ⟨v, hL'_sub hvL'⟩
              ⟨u, hHP'_sub (Finset.mem_sdiff.mpr ⟨huH, huNotP'⟩)⟩ :=
            (configGraph_adj _ _).mpr (gridAdj_symm huv)
          have hr2 := configGraph_reachable_of_subset hHP'_sub (Finset.mem_sdiff.mpr ⟨huH, huNotP'⟩)
            (Finset.mem_sdiff.mpr ⟨hcH, hc_notP'⟩)
            (hHP'_conn.preconnected ⟨u, Finset.mem_sdiff.mpr ⟨huH, huNotP'⟩⟩
              ⟨c, Finset.mem_sdiff.mpr ⟨hcH, hc_notP'⟩⟩)
          exact hr1.trans (hstep.reachable.trans hr2)
      exact ⟨fun a b ↦ (hto_c a).trans (hto_c b).symm⟩
    have hzb0 := all_nonCut_pillars_start_zero hval hnoAE hnoF hP'C hP'ncC
    have hzb_pos : 0 < P'.zb :=
      (mem_highCubes.mp (mem_highCompCubes_iff.mp (hP'H.subset P'.bottom_mem_cubes)).1).2
    omega
  -- Claim 2: `L` and `P` satisfy all required properties (`IsClearingSubpillar C L P`).
  have hL_ne_R : L ≠ R := fun heq ↦ hR_not_LH (heq ▸ hL_LH)
  have hCL_conn : IsConnected (C \ lowCompCubes C L) := by
    rw [← lhCubes_inl]
    exact locallyFurthest_nonCut hval.connected hval.nonneg R (by simp [hL_ne_R]) hL_LH.1
  -- The unique `z = 0` cube adjacent to any cube of `P` is `(P.x, P.y, 0) ∈ L`.
  have hP_only_L : ∀ L' : LowComp C, L' ≠ L → ¬ SetsAdj P.cubes (lowCompCubes C L') := by
    intro L' hne' hadj
    obtain ⟨u, huP, v, hvL', huv⟩ := setsAdj_iff.mp hadj
    have hu_coords := (Subpillar.mem_cubes_iff P u).mp huP
    have hvz : v.2.2 = 0 := (mem_lowCubes.mp (mem_lowCompCubes_iff.mp hvL').1).2
    have hdiff := (gridAdj_iff u v).mp huv
    have habsx := abs_nonneg (u.1 - v.1)
    have habsy := abs_nonneg (u.2.1 - v.2.1)
    have habsz : |u.2.2 - v.2.2| = u.2.2 := by rw [hvz, sub_zero, abs_of_nonneg (by omega)]
    have huz1 : u.2.2 = 1 := by omega
    have hvx : v.1 = P.x := by
      have h0 : |P.x - v.1| = 0 := by rw [← hu_coords.1]; omega
      linarith [abs_eq_zero.mp h0]
    have hvy : v.2.1 = P.y := by
      have h0 : |P.y - v.2.1| = 0 := by rw [← hu_coords.2.1]; omega
      linarith [abs_eq_zero.mp h0]
    have hveq : v = (c.1, c.2.1, 0) := by
      rcases v with ⟨vx, vy, vz⟩; simp only [Prod.mk.injEq]
      dsimp at hvx hvy hvz hcP_coords; omega
    have hvL : v ∈ lowCompCubes C L := hveq ▸ hc0_L
    have hvL'lh : v ∈ lhCubes C (.inl L') := by rwa [lhCubes_inl]
    have hvLlh : v ∈ lhCubes C (.inl L) := by rwa [lhCubes_inl]
    exact hne' (Sum.inl.inj ((eq_lhVertexOf_of_mem hval.nonneg hvL'lh).trans
      (eq_lhVertexOf_of_mem hval.nonneg hvLlh).symm))
  have hP_pillar_CL : IsMaxSubpillar (C \ lowCompCubes C L) P := by
    refine isPillar_iff.mpr
      ⟨fun q hq ↦ Finset.mem_sdiff.mpr ⟨highCompCubes_subset_C H (hPp.subset hq),
        fun hm ↦ Finset.disjoint_left.mp
          (disjoint_lhCubes hval.nonneg (by simp : (.inr H : LowHighVertex C) ≠ .inl L))
          (by rw [lhCubes_inr]; exact hPp.subset hq) (by rwa [lhCubes_inl])⟩, ?_,
            fun hm ↦ pillar_of_highComp_notMem_above hPp (Finset.mem_sdiff.mp hm).1⟩
    intro hm
    have h1 : (P.x, P.y, P.zb - 1) = (c.1, c.2.1, 0) := by
      simp only [Prod.mk.injEq]; omega
    exact (Finset.mem_sdiff.mp hm).2 (h1 ▸ hc0_L)
  have hP_nc_CL : IsNonCutSet (C \ lowCompCubes C L) P.cubes := by
    rw [isNonCutSet_iff]; right
    have hC'P_sub : C' \ P.cubes ⊆ (C \ lowCompCubes C L) \ P.cubes := by
      intro q hq
      obtain ⟨hqC', hqP⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqC, hqNotLH⟩ := Finset.mem_filter.mp hqC'
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hqC, hqNotLH L hL_LH⟩, hqP⟩
    have hc_s_CLP : c_s ∈ (C \ lowCompCubes C L) \ P.cubes :=
      hC'P_sub (Finset.mem_sdiff.mpr ⟨hc_sC', fun hc_sP ↦
        (Finset.mem_sdiff.mp hc_s_C'H).2 (hPp.subset hc_sP)⟩)
    rw [isConnected_iff]
    have : Nonempty ↥((C \ lowCompCubes C L) \ P.cubes) := ⟨⟨c_s, hc_s_CLP⟩⟩
    have hto : ∀ q : ↥((C \ lowCompCubes C L) \ P.cubes),
        (configGraph ((C \ lowCompCubes C L) \ P.cubes)).Reachable q ⟨c_s, hc_s_CLP⟩ := by
      intro ⟨q, hq⟩
      obtain ⟨hqCL, hqP⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqC, hqNotL⟩ := Finset.mem_sdiff.mp hqCL
      by_cases hqC' : q ∈ C'
      · exact configGraph_reachable_of_subset hC'P_sub (Finset.mem_sdiff.mpr ⟨hqC', hqP⟩)
          (Finset.mem_sdiff.mpr ⟨hc_sC', fun h ↦ (Finset.mem_sdiff.mp hc_s_C'H).2 (hPp.subset h)⟩)
          (hC'P_conn.preconnected ⟨q, Finset.mem_sdiff.mpr ⟨hqC', hqP⟩⟩
            ⟨c_s, Finset.mem_sdiff.mpr ⟨hc_sC',
              fun h ↦ (Finset.mem_sdiff.mp hc_s_C'H).2 (hPp.subset h)⟩⟩)
      · simp only [C', Finset.mem_filter] at hqC'; push Not at hqC'
        obtain ⟨L', hL', hqL'⟩ := hqC' hqC
        have hneL' : L' ≠ L := fun heq ↦ hqNotL (heq ▸ hqL')
        have hsets' := ((lowHighGraph_adj _ _).mp hL'.2).2
        rw [lhCubes_inr, lhCubes_inl] at hsets'
        obtain ⟨u, huH, v, hvL', huv⟩ := setsAdj_iff.mp hsets'
        have huNotP : u ∉ P.cubes := fun huP ↦
          hP_only_L L' hneL' (setsAdj_iff.mpr ⟨u, huP, v, hvL', huv⟩)
        have hL'_sub : lowCompCubes C L' ⊆ (C \ lowCompCubes C L) \ P.cubes := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨lowCompCubes_subset_C L' hx,
              fun hm ↦ Finset.disjoint_left.mp
                (disjoint_lhCubes hval.nonneg (by simp [hneL'] : (.inl L' : LowHighVertex C) ≠
                  .inl L))
                (by rwa [lhCubes_inl]) (by rwa [lhCubes_inl])⟩,
            fun hxP ↦ Finset.disjoint_left.mp
              (disjoint_lhCubes hval.nonneg (by simp : (.inl L' : LowHighVertex C) ≠ .inr H))
              (by rwa [lhCubes_inl]) (by rw [lhCubes_inr]; exact hPp.subset hxP)⟩
        have hconnL' : IsConnected (lowCompCubes C L') := by
          rw [← lhCubes_inl]; exact isConnected_lhCubes (.inl L')
        have hr1 := configGraph_reachable_of_subset hL'_sub hqL' hvL'
          (hconnL'.preconnected ⟨q, hqL'⟩ ⟨v, hvL'⟩)
        have huC'P : u ∈ C' \ P.cubes := Finset.mem_sdiff.mpr ⟨hH_sub_C' huH, huNotP⟩
        have hstep : (configGraph ((C \ lowCompCubes C L) \ P.cubes)).Adj
            ⟨v, hL'_sub hvL'⟩ ⟨u, hC'P_sub huC'P⟩ :=
          (configGraph_adj _ _).mpr (gridAdj_symm huv)
        have hr2 := configGraph_reachable_of_subset hC'P_sub huC'P
          (Finset.mem_sdiff.mpr ⟨hc_sC', fun h ↦ (Finset.mem_sdiff.mp hc_s_C'H).2 (hPp.subset h)⟩)
          (hC'P_conn.preconnected ⟨u, huC'P⟩
            ⟨c_s, Finset.mem_sdiff.mpr ⟨hc_sC',
              fun h ↦ (Finset.mem_sdiff.mp hc_s_C'H).2 (hPp.subset h)⟩⟩)
        exact hr1.trans (hstep.reachable.trans hr2)
    exact ⟨fun a b ↦ (hto a).trans (hto b).symm⟩
  have hL_adj_P : SetsAdj (lowCompCubes C L) P.cubes :=
    setsAdj_iff.mpr ⟨(c.1, c.2.1, 0), hc0_L, c, hcP, by
      rw [gridAdj_iff]; dsimp; rw [hcz1]; ring_nf; norm_num⟩
  exact ⟨L, P, hL_LH.1, hL_LH.2, hL_ne_R, hCL_conn, hPp,
    isClearingPillar_iff.mpr ⟨hP_pillar_CL, hP_nc_CL, hL_adj_P⟩⟩

/-- Existence of a clear low component whenever the maximum distance `d` from a valid root `R` in
`lowHighGraph C` is at least `2` (`main.tex:466`). -/
theorem exists_clear_low_of_two_le_maxDist {C : Finset Coord} (hval : IsValidConfig C)
    (hnoAE : ¬ AdmitsAtoE C) (hnoF : ¬ AppliesF C)
    {R : LowComp C} (hR : IsRoot C R)
    (hge2 : ∃ v : LowHighVertex C, 2 ≤ (lowHighGraph C).dist (.inl R) v) :
    ∃ L : LowComp C, IsClearLow C R L := by
  classical
  have hG := lowHighGraph_connected hval.connected hval.nonneg
  -- `LowHighVertex C` is finite since `C` is finite.
  have hfin_low : Finite (LowComp C) := Finite.of_surjective
    (configGraph (lowCubes C)).connectedComponentMk Quot.exists_rep
  have hfin_high : Finite (HighComp C) := Finite.of_surjective
    (configGraph (highCubes C)).connectedComponentMk Quot.exists_rep
  let : Fintype (LowHighVertex C) := Fintype.ofFinite _
  obtain ⟨u₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun v : LowHighVertex C ↦ (lowHighGraph C).dist (.inl R) v) ⟨.inl R, Finset.mem_univ _⟩
  obtain ⟨v₀, hv₀⟩ := hge2
  have hu₀_ge2 : 2 ≤ (lowHighGraph C).dist (.inl R) u₀ := le_trans hv₀ (hmax v₀ (Finset.mem_univ _))
  have hu₀_fur : IsLocallyFurthest C R u₀ := by
    rw [isLocallyFurthest_iff]
    intro w hadj
    have hle := hmax w (Finset.mem_univ _)
    have hne := lowHighGraph_dist_ne_of_adj hG (s := .inl R) hadj
    omega
  obtain ⟨L₀, rfl⟩ := maxDist_vertex_is_low_of_two_le hval hnoAE hnoF hR hu₀_fur hu₀_ge2
  -- Pick a neighbor `H` of `L₀` in `lowHighGraph C`.
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist (.inl L₀) (.inl R)
  have hne : (Sum.inl L₀ : LowHighVertex C) ≠ .inl R := by
    intro heq; rw [heq, SimpleGraph.dist_self] at hu₀_ge2; omega
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ v₁ _ hadj _ =>
    cases v₁ with
    | inl L₁ => exact (not_lowHighGraph_adj_inl L₀ L₁ hadj).elim
    | inr H =>
      obtain ⟨L, P, _, _, hneR, hCL, _, hclear⟩ := lemma_clear_low_component hval hnoAE hnoF R L₀ H
        (fun v ↦ hmax v (Finset.mem_univ _)) hu₀_ge2 hadj.symm
      exact ⟨L, isClearLow_iff.mpr ⟨hCL, hneR, P, hclear⟩⟩

end

end Papers.arxiv_2312_15096

