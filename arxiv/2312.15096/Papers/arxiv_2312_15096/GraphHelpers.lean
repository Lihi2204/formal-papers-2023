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

public import Papers.arxiv_2312_15096.Defs

import Mathlib.Tactic

/-!
# Graph, Connectivity, and Pillar-Graph Helpers (Including Lemma 5)

Graph-theoretic, pillar-partition, and component-connectivity infrastructure for
`arXiv:2312.15096`, culminating in Lemma 5 (`lem:common_non_cut`, `main.tex:397-400`).

## Main results

* `isConnected_union`, `isConnected_subpillar`, `isConnected_erase_of_nonCut_subpillar`:
  connectivity gluing lemmas for cube sets and subpillars.
* `exists_pillar_containing`, `pillarGraph_connected_iff`: canonical partition of any finite set
  of cubes into maximal pillars and connectivity equivalence with the pillar graph $\mathcal{P}_S$.
* `exists_common_nonCut_pillar` and `lemma_common_non_cut`: Lemma 5 (`lem:common_non_cut`,
  `main.tex:397-400`) showing that every component $H'$ of $H \setminus P$ has a pillar that is
  non-cut in both $H'$ and $H$.
-/

namespace Papers.arxiv_2312_15096

public section

/-! ### Induced-graph connectivity helpers -/

/-- The cube set of a connected component of `configGraph S`. -/
noncomputable def compCubes (S : Finset Coord)
    (K : (configGraph S).ConnectedComponent) : Finset Coord := by
  classical
  exact (S.attach.filter fun c ↦ (configGraph S).connectedComponentMk c = K).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership in `compCubes S K`. -/
theorem mem_compCubes_iff {S : Finset Coord} {K : (configGraph S).ConnectedComponent} {c : Coord} :
    c ∈ compCubes S K ↔
      ∃ hc : c ∈ S, (configGraph S).connectedComponentMk ⟨c, hc⟩ = K := by
  classical
  simp only [compCubes, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨_, hK⟩, rfl⟩
    exact ⟨hx, hK⟩
  · rintro ⟨hc, hK⟩
    exact ⟨⟨c, hc⟩, ⟨Finset.mem_attach _ _, hK⟩, rfl⟩

/-- Every connected component of `configGraph S` is a subset of `S`. -/
theorem compCubes_subset {S : Finset Coord} (K : (configGraph S).ConnectedComponent) :
    compCubes S K ⊆ S := by
  intro c hc
  obtain ⟨hcS, _⟩ := mem_compCubes_iff.mp hc
  exact hcS

/-- Every connected component of `configGraph S` is nonempty. -/
theorem compCubes_nonempty {S : Finset Coord} (K : (configGraph S).ConnectedComponent) :
    (compCubes S K).Nonempty := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := K.exists_rep
  exact ⟨c, mem_compCubes_iff.mpr ⟨hc, rfl⟩⟩

/-- No cube in `compCubes S K` is adjacent to any cube in `S \ compCubes S K`. -/
theorem not_setsAdj_compCubes_sdiff {S : Finset Coord} (K : (configGraph S).ConnectedComponent) :
    ¬ SetsAdj (compCubes S K) (S \ compCubes S K) := by
  rw [setsAdj_iff]
  rintro ⟨a, ha, b, hb, hab⟩
  obtain ⟨haS, haK⟩ := mem_compCubes_iff.mp ha
  obtain ⟨hbS, hbnotK⟩ := Finset.mem_sdiff.mp hb
  have hadj : (configGraph S).Adj ⟨a, haS⟩ ⟨b, hbS⟩ := (configGraph_adj _ _).mpr hab
  have heq : (configGraph S).connectedComponentMk ⟨b, hbS⟩ = K :=
    (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans haK
  exact hbnotK (mem_compCubes_iff.mpr ⟨hbS, heq⟩)

/-- Every connected component of `configGraph S` is itself connected as a configuration. -/
theorem isConnected_compCubes {S : Finset Coord} (K : (configGraph S).ConnectedComponent) :
    IsConnected (compCubes S K) := by
  rw [isConnected_iff]
  obtain ⟨c₀, hc₀⟩ := compCubes_nonempty K
  have : Nonempty ↥(compCubes S K) := ⟨⟨c₀, hc₀⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨huS, huK⟩ := mem_compCubes_iff.mp u.2
  obtain ⟨hvS, hvK⟩ := mem_compCubes_iff.mp v.2
  have hreach : (configGraph S).Reachable ⟨u.1, huS⟩ ⟨v.1, hvS⟩ :=
    SimpleGraph.ConnectedComponent.exact (huK.trans hvK.symm)
  obtain ⟨w⟩ := hreach
  have hwalk : ∀ {a b : ↥S} (p : (configGraph S).Walk a b)
      (hmem : ∀ x ∈ p.support, x.1 ∈ compCubes S K),
      (configGraph (compCubes S K)).Reachable
        ⟨a.1, hmem a p.start_mem_support⟩
        ⟨b.1, hmem b p.end_mem_support⟩ := by
    intro a b p
    induction p with
    | nil =>
      intro _
      exact SimpleGraph.Reachable.refl _
    | @cons a₁ a₂ a₃ hadj p' ih =>
      intro hmem
      have hmem' : ∀ x ∈ p'.support, x.1 ∈ compCubes S K := fun x hx ↦
        hmem x (List.mem_cons_of_mem a₁ hx)
      have hstep : (configGraph (compCubes S K)).Adj
          ⟨a₁.1, hmem a₁ List.mem_cons_self⟩
          ⟨a₂.1, hmem' a₂ p'.start_mem_support⟩ :=
        (configGraph_adj _ _).mpr ((configGraph_adj a₁ a₂).mp hadj)
      exact hstep.reachable.trans (ih hmem')
  have hmem : ∀ x ∈ w.support, x.1 ∈ compCubes S K := by
    intro x hx
    refine mem_compCubes_iff.mpr ⟨x.2, ?_⟩
    exact (SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.Walk.reachable (w.takeUntil x hx)).symm).trans huK
  exact hwalk w hmem

/-- `lowCompCubes C L` equals `compCubes (lowCubes C) L`. -/
theorem lowCompCubes_eq_compCubes (C : Finset Coord) (L : LowComp C) :
    lowCompCubes C L = compCubes (lowCubes C) L := by
  ext c
  rw [mem_lowCompCubes_iff, mem_compCubes_iff]

/-- `highCompCubes C H` equals `compCubes (highCubes C) H`. -/
theorem highCompCubes_eq_compCubes (C : Finset Coord) (H : HighComp C) :
    highCompCubes C H = compCubes (highCubes C) H := by
  ext c
  rw [mem_highCompCubes_iff, mem_compCubes_iff]

/-- A singleton configuration is connected. -/
theorem isConnected_singleton (c : Coord) : IsConnected {c} := by
  rw [isConnected_iff]
  have : Nonempty ↥({c} : Finset Coord) := ⟨⟨c, Finset.mem_singleton_self c⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have huv : u = v := Subtype.ext ((Finset.mem_singleton.mp u.2).trans
    (Finset.mem_singleton.mp v.2).symm)
  subst huv
  exact SimpleGraph.Reachable.refl _

/-- Every connected configuration is nonempty. -/
theorem IsConnected.nonempty {S : Finset Coord} (h : IsConnected S) : S.Nonempty := by
  obtain ⟨⟨c, hc⟩⟩ := h.connected.nonempty
  exact ⟨c, hc⟩

/-- The union of two connected sets that intersect or are adjacent is connected. -/
theorem isConnected_union {A B : Finset Coord}
    (hA : IsConnected A) (hB : IsConnected B)
    (hlink : (A ∩ B).Nonempty ∨ SetsAdj A B) :
    IsConnected (A ∪ B) := by
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  have : Nonempty ↥(A ∪ B) := ⟨⟨a₀, Finset.mem_union_left B ha₀⟩⟩
  have hsubA : A ⊆ A ∪ B := Finset.subset_union_left
  have hsubB : B ⊆ A ∪ B := Finset.subset_union_right
  have bridge : ∃ x, ∃ hx : x ∈ A, ∃ y, ∃ hy : y ∈ B,
      (configGraph (A ∪ B)).Reachable ⟨x, hsubA hx⟩ ⟨y, hsubB hy⟩ := by
    rcases hlink with ⟨x, hx⟩ | h
    · rw [Finset.mem_inter] at hx
      exact ⟨x, hx.1, x, hx.2, SimpleGraph.Reachable.refl _⟩
    · rw [setsAdj_iff] at h
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      exact ⟨x, hx, y, hy, ((configGraph_adj _ _).mpr hxy).reachable⟩
  obtain ⟨x, hxA, y, hyB, hxy⟩ := bridge
  rw [isConnected_iff]
  refine ⟨fun u v ↦ ?_⟩
  have hto_x : ∀ w : ↥(A ∪ B),
      (configGraph (A ∪ B)).Reachable w ⟨x, hsubA hxA⟩ := by
    intro ⟨w, hw⟩
    rcases Finset.mem_union.mp hw with hwA | hwB
    · exact configGraph_reachable_of_subset hsubA hwA hxA (hA.preconnected ⟨w, hwA⟩ ⟨x, hxA⟩)
    · exact (configGraph_reachable_of_subset hsubB hwB hyB
        (hB.preconnected ⟨w, hwB⟩ ⟨y, hyB⟩)).trans hxy.symm
  exact (hto_x u).trans (hto_x v).symm

/-- Every subpillar is connected as a configuration. -/
theorem isConnected_subpillar (P : Subpillar) : IsConnected P.cubes := by
  rw [isConnected_iff]
  have : Nonempty ↥P.cubes := ⟨⟨(P.x, P.y, P.zb), P.bottom_mem_cubes⟩⟩
  have hmem_z : ∀ z : ℤ, P.zb ≤ z → z ≤ P.zt → (P.x, P.y, z) ∈ P.cubes := by
    intro z h1 h2
    rw [Subpillar.mem_cubes_iff]
    exact ⟨rfl, rfl, h1, h2⟩
  have hreach_bot : ∀ (n : ℕ) (h : P.zb + n ≤ P.zt),
      (configGraph P.cubes).Reachable
        ⟨(P.x, P.y, P.zb), P.bottom_mem_cubes⟩
        ⟨(P.x, P.y, P.zb + n), hmem_z (P.zb + n) (by omega) h⟩ := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk' : P.zb + (k : ℤ) ≤ P.zt := by omega
      have hstep : (configGraph P.cubes).Adj
          ⟨(P.x, P.y, P.zb + (k : ℤ)), hmem_z _ (by omega) hk'⟩
          ⟨(P.x, P.y, P.zb + ((k + 1 : ℕ) : ℤ)), hmem_z _ (by omega) hk⟩ := by
        rw [configGraph_adj, gridAdj_iff]
        dsimp only
        have : P.zb + (k : ℤ) - (P.zb + ((k + 1 : ℕ) : ℤ)) = -1 := by omega
        rw [this]
        norm_num
      exact (ih hk').trans hstep.reachable
  refine ⟨fun u v ↦ ?_⟩
  have hto_bot : ∀ w : ↥P.cubes,
      (configGraph P.cubes).Reachable ⟨(P.x, P.y, P.zb), P.bottom_mem_cubes⟩ w := by
    intro ⟨w, hw⟩
    have hw' := (Subpillar.mem_cubes_iff P w).mp hw
    let n : ℕ := (w.2.2 - P.zb).toNat
    have hn : P.zb + (n : ℤ) = w.2.2 := by omega
    have hle : P.zb + (n : ℤ) ≤ P.zt := by omega
    have hr := hreach_bot n hle
    have hweq : (⟨(P.x, P.y, P.zb + (n : ℤ)), hmem_z _ (by omega) hle⟩ : ↥P.cubes) = ⟨w, hw⟩ := by
      ext
      · exact hw'.1.symm
      · exact hw'.2.1.symm
      · exact hn
    exact hweq ▸ hr
  exact (hto_bot u).symm.trans (hto_bot v)

/-- Splitting a non-cut subpillar `P` at an interior height `z` leaves `C.erase (P.x, P.y, z)`
connected whenever the nonempty lower and upper remnants each touch `C \ P.cubes`. -/
theorem isConnected_erase_of_nonCut_subpillar {C : Finset Coord} {P : Subpillar}
    (hPsub : IsSubpillar C P) (hPnc : IsNonCutSet C P.cubes)
    (hne : (C \ P.cubes).Nonempty) {z : ℤ} (hzb : P.zb ≤ z) (hzt : z ≤ P.zt)
    (hlow : ∀ h : P.zb < z, SetsAdj
      (Subpillar.mk P.x P.y P.zb (z - 1) (by omega)).cubes (C \ P.cubes))
    (hhigh : ∀ h : z < P.zt, SetsAdj
      (Subpillar.mk P.x P.y (z + 1) P.zt (by omega)).cubes (C \ P.cubes)) :
    IsConnected (C.erase (P.x, P.y, z)) := by
  have hbase : IsConnected (C \ P.cubes) := hPnc.connected_of_nonempty hne
  let R : Finset Coord := C \ P.cubes
  let lo : Finset Coord := if h : P.zb < z then
    (Subpillar.mk P.x P.y P.zb (z - 1) (by omega)).cubes else ∅
  let hi : Finset Coord := if h : z < P.zt then
    (Subpillar.mk P.x P.y (z + 1) P.zt (by omega)).cubes else ∅
  have heq : C.erase (P.x, P.y, z) = (R ∪ lo) ∪ hi := by
    ext c
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, R, lo, hi]
    constructor
    · rintro ⟨hcne, hcC⟩
      by_cases hcP : c ∈ P.cubes
      · rw [Subpillar.mem_cubes_iff] at hcP
        have hcz : c.2.2 ≠ z := by
          intro heqz
          apply hcne
          rcases c with ⟨cx, cy, cz⟩
          simp only [Prod.mk.injEq]
          exact ⟨hcP.1, hcP.2.1, heqz⟩
        rcases lt_or_gt_of_ne hcz with hlt | hgt
        · left; right
          have hbz : P.zb < z := by omega
          simp only [hbz, ↓reduceDIte, Subpillar.mem_cubes_iff]
          exact ⟨hcP.1, hcP.2.1, hcP.2.2.1, by omega⟩
        · right
          have hzt' : z < P.zt := by omega
          simp only [hzt', ↓reduceDIte, Subpillar.mem_cubes_iff]
          exact ⟨hcP.1, hcP.2.1, by omega, hcP.2.2.2⟩
      · left; left; exact ⟨hcC, hcP⟩
    · rintro ((⟨hcC, hcP⟩ | hlo) | hhi)
      · refine ⟨fun heq ↦ hcP (heq ▸ (Subpillar.mem_cubes_iff P _).mpr ⟨rfl, rfl, hzb, hzt⟩), hcC⟩
      · split_ifs at hlo with hbz
        · rw [Subpillar.mem_cubes_iff] at hlo
          dsimp only at hlo
          refine ⟨fun heq ↦ by
            have := congrArg (fun p : Coord ↦ p.2.2) heq; dsimp only at this; omega,
            hPsub.subset ((Subpillar.mem_cubes_iff P c).mpr
              ⟨hlo.1, hlo.2.1, hlo.2.2.1, by omega⟩)⟩
        · simp at hlo
      · split_ifs at hhi with hzt'
        · rw [Subpillar.mem_cubes_iff] at hhi
          dsimp only at hhi
          refine ⟨fun heq ↦ by
            have := congrArg (fun p : Coord ↦ p.2.2) heq; dsimp only at this; omega,
            hPsub.subset ((Subpillar.mem_cubes_iff P c).mpr
              ⟨hhi.1, hhi.2.1, by omega, hhi.2.2.2⟩)⟩
        · simp at hhi
  rw [heq]
  have hRlo : IsConnected (R ∪ lo) := by
    by_cases hbz : P.zb < z
    · simp only [lo, hbz, ↓reduceDIte]
      exact isConnected_union hbase (isConnected_subpillar _) (Or.inr (hlow hbz).symm)
    · simp only [lo, hbz, ↓reduceDIte, Finset.union_empty]
      exact hbase
  by_cases hzt' : z < P.zt
  · simp only [hi, hzt', ↓reduceDIte]
    refine isConnected_union hRlo (isConnected_subpillar _) (Or.inr ?_)
    rw [setsAdj_iff]
    obtain ⟨a, ha, b, hb, hab⟩ := setsAdj_iff.mp (hhigh hzt')
    exact ⟨b, Finset.mem_union_left lo hb, a, ha, gridAdj_symm hab⟩
  · simp only [hi, hzt', ↓reduceDIte, Finset.union_empty]
    exact hRlo

/-! ### Maximal pillar decomposition and pillar-graph equivalence -/

/-- For every cube `c ∈ S`, there exists a maximal pillar of `S` containing `c`. -/
theorem exists_pillar_containing {S : Finset Coord} {c : Coord} (hc : c ∈ S) :
    ∃ P : Subpillar, IsMaxSubpillar S P ∧ c ∈ P.cubes := by
  have haux : ∀ n : ℕ, ∀ P : Subpillar, IsSubpillar S P → c ∈ P.cubes →
      S.card - P.cubes.card ≤ n → ∃ Q : Subpillar, IsMaxSubpillar S Q ∧ c ∈ Q.cubes := by
    intro n
    induction n with
    | zero =>
      intro P hPsub hcP hle
      have heq : P.cubes = S := Finset.eq_of_subset_of_card_le hPsub.subset (by omega)
      refine ⟨P, isPillar_iff.mpr ⟨hPsub.subset, ?_, ?_⟩, hcP⟩
      · intro hmem
        rw [← heq, Subpillar.mem_cubes_iff] at hmem
        dsimp only at hmem
        omega
      · intro hmem
        rw [← heq, Subpillar.mem_cubes_iff] at hmem
        dsimp only at hmem
        omega
    | succ k ih =>
      intro P hPsub hcP hle
      by_cases hbelow : (P.x, P.y, P.zb - 1) ∈ S
      · let Q : Subpillar := ⟨P.x, P.y, P.zb - 1, P.zt, by linarith [P.hle]⟩
        have hQsub : IsSubpillar S Q := by
          rw [isSubpillar_iff]
          intro d hd
          rw [Subpillar.mem_cubes_iff] at hd
          dsimp only [Q] at hd
          rcases eq_or_lt_of_le hd.2.2.1 with hdz | hdz
          · have : d = (P.x, P.y, P.zb - 1) := by
              rcases d with ⟨dx, dy, dz⟩
              dsimp only at hd hdz
              simp only [Prod.mk.injEq]
              exact ⟨hd.1, hd.2.1, hdz.symm⟩
            exact this ▸ hbelow
          · exact hPsub.subset ((Subpillar.mem_cubes_iff P d).mpr
              ⟨hd.1, hd.2.1, by omega, hd.2.2.2⟩)
        have hPQ : P.cubes ⊂ Q.cubes := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun d hd ↦ ?_, fun heq ↦ ?_⟩
          · rw [Subpillar.mem_cubes_iff] at hd ⊢
            dsimp only [Q]
            exact ⟨hd.1, hd.2.1, by omega, hd.2.2.2⟩
          · have hmem : (P.x, P.y, P.zb - 1) ∈ P.cubes := by
              rw [heq]; exact Q.bottom_mem_cubes
            rw [Subpillar.mem_cubes_iff] at hmem; dsimp only at hmem; omega
        have hlt := Finset.card_lt_card hPQ
        exact ih Q hQsub (hPQ.subset hcP) (by omega)
      · by_cases habove : (P.x, P.y, P.zt + 1) ∈ S
        · let Q : Subpillar := ⟨P.x, P.y, P.zb, P.zt + 1, by linarith [P.hle]⟩
          have hQsub : IsSubpillar S Q := by
            rw [isSubpillar_iff]
            intro d hd
            rw [Subpillar.mem_cubes_iff] at hd
            dsimp only [Q] at hd
            rcases eq_or_lt_of_le hd.2.2.2 with hdz | hdz
            · have : d = (P.x, P.y, P.zt + 1) := by
                rcases d with ⟨dx, dy, dz⟩
                dsimp only at hd hdz
                simp only [Prod.mk.injEq]
                exact ⟨hd.1, hd.2.1, hdz⟩
              exact this ▸ habove
            · exact hPsub.subset ((Subpillar.mem_cubes_iff P d).mpr
                ⟨hd.1, hd.2.1, hd.2.2.1, by omega⟩)
          have hPQ : P.cubes ⊂ Q.cubes := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun d hd ↦ ?_, fun heq ↦ ?_⟩
            · rw [Subpillar.mem_cubes_iff] at hd ⊢
              dsimp only [Q]
              exact ⟨hd.1, hd.2.1, hd.2.2.1, by omega⟩
            · have hmem : (P.x, P.y, P.zt + 1) ∈ P.cubes := by
                rw [heq]; exact Q.top_mem_cubes
              rw [Subpillar.mem_cubes_iff] at hmem; dsimp only at hmem; omega
          have hlt := Finset.card_lt_card hPQ
          exact ih Q hQsub (hPQ.subset hcP) (by omega)
        · exact ⟨P, isPillar_iff.mpr ⟨hPsub.subset, hbelow, habove⟩, hcP⟩
  let P₀ : Subpillar := ⟨c.1, c.2.1, c.2.2, c.2.2, le_rfl⟩
  have hP₀sub : IsSubpillar S P₀ := by
    rw [isSubpillar_iff]
    intro d hd
    rw [Subpillar.mem_cubes_iff] at hd
    dsimp only [P₀] at hd
    have : d = c := by
      rcases d with ⟨dx, dy, dz⟩
      rcases c with ⟨cx, cy, cz⟩
      dsimp only at hd
      simp only [Prod.mk.injEq]
      exact ⟨hd.1, hd.2.1, by omega⟩
    exact this ▸ hc
  have hcP₀ : c ∈ P₀.cubes := by
    rw [Subpillar.mem_cubes_iff]; dsimp only [P₀]; exact ⟨rfl, rfl, le_rfl, le_rfl⟩
  exact haux S.card P₀ hP₀sub hcP₀ (Nat.sub_le _ _)

/-- The unique pillar of `S` containing `c ∈ S`. -/
noncomputable def pillarOf (S : Finset Coord) (c : Coord) (hc : c ∈ S) : Subpillar :=
  (exists_pillar_containing hc).choose

/-- `pillarOf S c hc` is a pillar of `S`. -/
theorem pillarOf_isPillar {S : Finset Coord} {c : Coord} (hc : c ∈ S) :
    IsMaxSubpillar S (pillarOf S c hc) :=
  (exists_pillar_containing hc).choose_spec.1

/-- `c` belongs to `pillarOf S c hc`. -/
theorem mem_pillarOf {S : Finset Coord} {c : Coord} (hc : c ∈ S) :
    c ∈ (pillarOf S c hc).cubes :=
  (exists_pillar_containing hc).choose_spec.2

/-- Uniqueness of the pillar containing `c`. -/
theorem pillarOf_eq_of_isPillar {S : Finset Coord} {P : Subpillar} {c : Coord}
    (hP : IsMaxSubpillar S P) (hcP : c ∈ P.cubes) :
    pillarOf S c (hP.subset hcP) = P :=
  IsMaxSubpillar.eq_of_mem_inter (pillarOf_isPillar (hP.subset hcP)) hP
    (mem_pillarOf (hP.subset hcP)) hcP

/-- The set of pillars of a finite set `S` is finite. -/
noncomputable instance instFintypePillar (S : Finset Coord) :
    Fintype { P : Subpillar // IsMaxSubpillar S P } := by
  classical
  refine Fintype.ofSurjective
    (fun (c : ↥S) ↦ (⟨pillarOf S c.1 c.2, pillarOf_isPillar c.2⟩ :
      { P : Subpillar // IsMaxSubpillar S P })) ?_
  rintro ⟨P, hP⟩
  refine ⟨⟨(P.x, P.y, P.zb), hP.subset P.bottom_mem_cubes⟩, ?_⟩
  ext1
  exact pillarOf_eq_of_isPillar hP P.bottom_mem_cubes

/-- Reachability in `configGraph S` is equivalent to reachability in `pillarGraph S`. -/
theorem pillarGraph_reachable_iff {S : Finset Coord}
    {P Q : { P : Subpillar // IsMaxSubpillar S P }} {a b : Coord}
    (ha : a ∈ P.1.cubes) (hb : b ∈ Q.1.cubes) :
    (pillarGraph S).Reachable P Q ↔
      (configGraph S).Reachable ⟨a, P.2.subset ha⟩ ⟨b, Q.2.subset hb⟩ := by
  constructor
  · rintro ⟨w⟩
    have hlift : ∀ {P₁ P₂ : { P : Subpillar // IsMaxSubpillar S P }}
        (p : (pillarGraph S).Walk P₁ P₂)
        {x y : Coord} (hx : x ∈ P₁.1.cubes) (hy : y ∈ P₂.1.cubes),
        (configGraph S).Reachable ⟨x, P₁.2.subset hx⟩ ⟨y, P₂.2.subset hy⟩ := by
      intro P₁ P₂ p
      induction p with
      | @nil P₀ =>
        intro x y hx hy
        exact configGraph_reachable_of_subset P₀.2.subset hx hy
          ((isConnected_subpillar P₀.1).preconnected ⟨x, hx⟩ ⟨y, hy⟩)
      | @cons P₁ P₂ P₃ hadj p' ih =>
        intro x y hx hy
        obtain ⟨_, hadj'⟩ := (pillarGraph_adj P₁ P₂).mp hadj
        obtain ⟨u, hu, v, hv, huv⟩ := setsAdj_iff.mp hadj'
        have h1 : (configGraph S).Reachable ⟨x, P₁.2.subset hx⟩ ⟨u, P₁.2.subset hu⟩ :=
          configGraph_reachable_of_subset P₁.2.subset hx hu
            ((isConnected_subpillar P₁.1).preconnected ⟨x, hx⟩ ⟨u, hu⟩)
        have h2 : (configGraph S).Adj ⟨u, P₁.2.subset hu⟩ ⟨v, P₂.2.subset hv⟩ :=
          (configGraph_adj _ _).mpr huv
        exact (h1.trans h2.reachable).trans (ih hv hy)
    exact hlift w ha hb
  · rintro ⟨w⟩
    have hmap : ∀ {u v : ↥S}, (configGraph S).Walk u v →
        (pillarGraph S).Reachable
          ⟨pillarOf S u.1 u.2, pillarOf_isPillar u.2⟩
          ⟨pillarOf S v.1 v.2, pillarOf_isPillar v.2⟩ := by
      intro u v w'
      induction w' with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u₁ u₂ u₃ hadj _ ih =>
        by_cases hsame : pillarOf S u₁.1 u₁.2 = pillarOf S u₂.1 u₂.2
        · have heq : (⟨pillarOf S u₁.1 u₁.2, pillarOf_isPillar u₁.2⟩ :
              { P : Subpillar // IsMaxSubpillar S P }) =
              ⟨pillarOf S u₂.1 u₂.2, pillarOf_isPillar u₂.2⟩ := Subtype.ext hsame
          exact heq ▸ ih
        · have hstep : (pillarGraph S).Adj
              ⟨pillarOf S u₁.1 u₁.2, pillarOf_isPillar u₁.2⟩
              ⟨pillarOf S u₂.1 u₂.2, pillarOf_isPillar u₂.2⟩ :=
            (pillarGraph_adj _ _).mpr ⟨fun h ↦ hsame (congrArg Subtype.val h),
              setsAdj_iff.mpr ⟨u₁.1, mem_pillarOf u₁.2, u₂.1, mem_pillarOf u₂.2,
                (configGraph_adj u₁ u₂).mp hadj⟩⟩
          exact hstep.reachable.trans ih
    have hr := hmap w
    have hP : (⟨pillarOf S a (P.2.subset ha), pillarOf_isPillar (P.2.subset ha)⟩ :
        { P : Subpillar // IsMaxSubpillar S P }) = P := Subtype.ext (pillarOf_eq_of_isPillar P.2 ha)
    have hQ : (⟨pillarOf S b (Q.2.subset hb), pillarOf_isPillar (Q.2.subset hb)⟩ :
        { P : Subpillar // IsMaxSubpillar S P }) = Q := Subtype.ext (pillarOf_eq_of_isPillar Q.2 hb)
    simpa [hP, hQ] using hr

/-- `S` is connected iff its pillar graph $\mathcal{P}_S$ is connected (`main.tex:180, 238`). -/
theorem pillarGraph_connected_iff {S : Finset Coord} :
    (pillarGraph S).Connected ↔ IsConnected S := by
  constructor
  · intro hP
    obtain ⟨⟨P₀, hP₀⟩⟩ := hP.nonempty
    have : Nonempty ↥S := ⟨⟨(P₀.x, P₀.y, P₀.zb), hP₀.subset P₀.bottom_mem_cubes⟩⟩
    rw [isConnected_iff]
    refine ⟨fun u v ↦ ?_⟩
    exact (pillarGraph_reachable_iff (P := ⟨pillarOf S u.1 u.2, pillarOf_isPillar u.2⟩)
      (Q := ⟨pillarOf S v.1 v.2, pillarOf_isPillar v.2⟩)
      (mem_pillarOf u.2) (mem_pillarOf v.2)).mp (hP.preconnected _ _)
  · intro hS
    obtain ⟨c₀, hc₀⟩ := hS.nonempty
    have : Nonempty { P : Subpillar // IsMaxSubpillar S P } :=
      ⟨⟨pillarOf S c₀ hc₀, pillarOf_isPillar hc₀⟩⟩
    refine ⟨fun P Q ↦ ?_⟩
    exact (pillarGraph_reachable_iff P.1.bottom_mem_cubes Q.1.bottom_mem_cubes).mpr
      (hS.preconnected _ _)

/-- Deleting a pillar `P` from `S` preserves all other pillars of `S`. -/
theorem isPillar_sdiff_pillar_iff {S : Finset Coord} {P Q : Subpillar}
    (hP : IsMaxSubpillar S P) :
    IsMaxSubpillar (S \ P.cubes) Q ↔ IsMaxSubpillar S Q ∧ Q ≠ P := by
  constructor
  · intro hQ
    obtain ⟨hQsub, hbelow, habove⟩ := isPillar_iff.mp hQ
    have hQS : Q.cubes ⊆ S := hQsub.trans Finset.sdiff_subset
    have hdisj : Disjoint Q.cubes P.cubes :=
      Finset.disjoint_left.mpr fun c hcQ hcP ↦ (Finset.mem_sdiff.mp (hQsub hcQ)).2 hcP
    have hne : Q ≠ P := fun heq ↦
      Finset.disjoint_left.mp hdisj Q.bottom_mem_cubes (heq ▸ Q.bottom_mem_cubes)
    refine ⟨isPillar_iff.mpr ⟨hQS, ?_, ?_⟩, hne⟩
    · intro hmem
      have hmemP : (Q.x, Q.y, Q.zb - 1) ∈ P.cubes := by
        by_contra hnot
        exact hbelow (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)
      have hmemP' := (Subpillar.mem_cubes_iff P _).mp hmemP
      dsimp only at hmemP'
      have hqt : P.zt = Q.zb - 1 := by
        by_contra hne_t
        have hgt : Q.zb ≤ P.zt := by omega
        have hqb : (Q.x, Q.y, Q.zb) ∈ P.cubes := by
          rw [Subpillar.mem_cubes_iff]; dsimp only
          exact ⟨hmemP'.1, hmemP'.2.1, by omega, hgt⟩
        exact Finset.disjoint_left.mp hdisj Q.bottom_mem_cubes hqb
      have : (P.x, P.y, P.zt + 1) = (Q.x, Q.y, Q.zb) := by
        simp only [Prod.mk.injEq]; exact ⟨hmemP'.1.symm, hmemP'.2.1.symm, by omega⟩
      exact hP.notMem_above (this ▸ hQS Q.bottom_mem_cubes)
    · intro hmem
      have hmemP : (Q.x, Q.y, Q.zt + 1) ∈ P.cubes := by
        by_contra hnot
        exact habove (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)
      have hmemP' := (Subpillar.mem_cubes_iff P _).mp hmemP
      dsimp only at hmemP'
      have hqb : P.zb = Q.zt + 1 := by
        by_contra hne_b
        have hlt : P.zb ≤ Q.zt := by omega
        have hqt : (Q.x, Q.y, Q.zt) ∈ P.cubes := by
          rw [Subpillar.mem_cubes_iff]; dsimp only
          exact ⟨hmemP'.1, hmemP'.2.1, hlt, by omega⟩
        exact Finset.disjoint_left.mp hdisj Q.top_mem_cubes hqt
      have : (P.x, P.y, P.zb - 1) = (Q.x, Q.y, Q.zt) := by
        simp only [Prod.mk.injEq]; exact ⟨hmemP'.1.symm, hmemP'.2.1.symm, by omega⟩
      exact hP.notMem_below (this ▸ hQS Q.top_mem_cubes)
  · rintro ⟨hQ, hne⟩
    have hdisj : Disjoint Q.cubes P.cubes :=
      Finset.disjoint_left.mpr fun c hcQ hcP ↦ hne (IsMaxSubpillar.eq_of_mem_inter hQ hP hcQ hcP)
    exact isPillar_iff.mpr ⟨fun c hc ↦ Finset.mem_sdiff.mpr
        ⟨hQ.subset hc, Finset.disjoint_left.mp hdisj hc⟩,
      fun h ↦ hQ.notMem_below (Finset.mem_sdiff.mp h).1,
      fun h ↦ hQ.notMem_above (Finset.mem_sdiff.mp h).1⟩

/-- In any finite connected graph with at least two vertices, a vertex maximizing distance from
`r` is distinct from `r` and non-cut. -/
private theorem exists_nonCut_maxDist {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (r : V) :
    ∃ v : V, v ≠ r ∧ (G.induce {w | w ≠ v}).Connected := by
  classical
  have huniv : (Finset.univ : Finset V).Nonempty := ⟨r, Finset.mem_univ r⟩
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u ↦ G.dist r u) huniv
  have hvr : v ≠ r := by
    intro h
    obtain ⟨w, hwr⟩ : ∃ w : V, w ≠ r := by
      by_contra hall
      push Not at hall
      have hsub : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by
        rw [hall a, hall b]
      omega
    have hpos : 0 < G.dist r w := by
      have hne0 : G.dist r w ≠ 0 := by
        intro h0
        rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with hreq | hnr
        · exact hwr hreq.symm
        · exact hnr (hG.preconnected r w)
      omega
    have hle := hvmax w (Finset.mem_univ w)
    rw [h, SimpleGraph.dist_self] at hle
    omega
  refine ⟨v, hvr, ?_⟩
  have : Nonempty ({w : V | w ≠ v} : Set V) := ⟨⟨r, hvr.symm⟩⟩
  have hto_r : ∀ u : ({w : V | w ≠ v} : Set V),
      (G.induce {w | w ≠ v}).Reachable ⟨r, hvr.symm⟩ u := by
    intro ⟨u, huv⟩
    obtain ⟨p, hp⟩ := (hG.preconnected r u).exists_walk_length_eq_dist
    have hnotmem : ∀ x ∈ p.support, x ≠ v := by
      intro x hx hxv
      have hxv' : v ∈ p.support := hxv ▸ hx
      have hlen_le : G.dist r v ≤ (p.takeUntil v hxv').length :=
        SimpleGraph.dist_le (p.takeUntil v hxv')
      have hsplit : (p.takeUntil v hxv').length + (p.dropUntil v hxv').length = p.length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p hxv']
      have hdrop_pos : 0 < (p.dropUntil v hxv').length := by
        by_contra h0
        have heq0 : (p.dropUntil v hxv').length = 0 := by omega
        exact huv (SimpleGraph.Walk.eq_of_length_eq_zero heq0).symm
      have hmax := hvmax u (Finset.mem_univ u)
      omega
    exact ⟨p.induce {w | w ≠ v} hnotmem⟩
  exact ⟨fun a b ↦ (hto_r a).symm.trans (hto_r b)⟩

/-- Every finite connected graph on at least two vertices has two distinct non-cut vertices. -/
theorem exists_two_nonCut_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ (G.induce {w | w ≠ u}).Connected ∧ (G.induce {w | w ≠ v}).Connected := by
  obtain ⟨r⟩ := hG.nonempty
  obtain ⟨u, _, hu⟩ := exists_nonCut_maxDist hG hcard r
  obtain ⟨v, hvu, hv⟩ := exists_nonCut_maxDist hG hcard u
  exact ⟨u, v, hvu.symm, hu, hv⟩

/-- Removing a single vertex `P` from `pillarGraph S` is isomorphic to
`pillarGraph (S \ P.cubes)`. -/
noncomputable def pillarGraphSdiffIso {S : Finset Coord} {P : Subpillar} (hP : IsMaxSubpillar S P) :
    (pillarGraph S).induce {Q : { Q : Subpillar // IsMaxSubpillar S Q } | Q.1 ≠ P} ≃g
      pillarGraph (S \ P.cubes) where
  toFun Q := ⟨Q.1.1, (isPillar_sdiff_pillar_iff hP).mpr ⟨Q.1.2, Q.2⟩⟩
  invFun Q := ⟨⟨Q.1, ((isPillar_sdiff_pillar_iff hP).mp Q.2).1⟩,
    ((isPillar_sdiff_pillar_iff hP).mp Q.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro A B
    simp [pillarGraph_adj, Subtype.ext_iff]

/-- A pillar `P` of `S` is a non-cut set of `S` iff deleting `P` leaves `pillarGraph S` empty
or connected (`main.tex:238`). -/
theorem isNonCut_pillar_iff_pillarGraph {S : Finset Coord} {P : Subpillar}
    (hP : IsMaxSubpillar S P) :
    IsNonCutSet S P.cubes ↔
      S \ P.cubes = ∅ ∨
        ((pillarGraph S).induce
          {Q : { Q : Subpillar // IsMaxSubpillar S Q } | Q.1 ≠ P}).Connected := by
  rw [isNonCutSet_iff, ← pillarGraph_connected_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (h.map (pillarGraphSdiffIso hP).symm.toHom
        (pillarGraphSdiffIso hP).symm.surjective)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (h.map (pillarGraphSdiffIso hP).toHom (pillarGraphSdiffIso hP).surjective)

/-- Pillars of a connected component of `S` are precisely the pillars of `S` contained in that
component. -/
theorem isPillar_compCubes_iff {S : Finset Coord}
    {K : (configGraph S).ConnectedComponent} {Q : Subpillar} :
    IsMaxSubpillar (compCubes S K) Q ↔ IsMaxSubpillar S Q ∧ Q.cubes ⊆ compCubes S K := by
  constructor
  · intro hQ
    obtain ⟨hQsub, hbelow, habove⟩ := isPillar_iff.mp hQ
    have hQS : Q.cubes ⊆ S := hQsub.trans (compCubes_subset K)
    refine ⟨isPillar_iff.mpr ⟨hQS, ?_, ?_⟩, hQsub⟩
    · intro hmem
      have hnot : (Q.x, Q.y, Q.zb - 1) ∈ S \ compCubes S K := Finset.mem_sdiff.mpr ⟨hmem, hbelow⟩
      have hadj : gridAdj (Q.x, Q.y, Q.zb) (Q.x, Q.y, Q.zb - 1) := by
        rw [gridAdj_iff]; dsimp only; norm_num
      exact not_setsAdj_compCubes_sdiff K
        (setsAdj_iff.mpr ⟨_, hQsub Q.bottom_mem_cubes, _, hnot, hadj⟩)
    · intro hmem
      have hnot : (Q.x, Q.y, Q.zt + 1) ∈ S \ compCubes S K := Finset.mem_sdiff.mpr ⟨hmem, habove⟩
      have hadj : gridAdj (Q.x, Q.y, Q.zt) (Q.x, Q.y, Q.zt + 1) := by
        rw [gridAdj_iff]; dsimp only; norm_num
      exact not_setsAdj_compCubes_sdiff K
        (setsAdj_iff.mpr ⟨_, hQsub Q.top_mem_cubes, _, hnot, hadj⟩)
  · rintro ⟨hQ, hsub⟩
    exact isPillar_iff.mpr ⟨hsub, fun h ↦ hQ.notMem_below (compCubes_subset K h),
      fun h ↦ hQ.notMem_above (compCubes_subset K h)⟩

/-! ### Lemma 5 (`lem:common_non_cut`, `main.tex:397-400`) -/

/-- General form of Lemma 5 (`lem:common_non_cut`): for any connected configuration `H`, pillar
`P` of `H`, and connected component `H'` of `H \ P`, there exists a pillar `P'` of `H'` that is
both a non-cut pillar of `H'` and a non-cut pillar of `H`. -/
theorem exists_common_nonCut_pillar {H : Finset Coord} (hH : IsConnected H)
    {P : Subpillar} (hP : IsMaxSubpillar H P)
    (K : (configGraph (H \ P.cubes)).ConnectedComponent) :
    ∃ P' : Subpillar,
      IsMaxSubpillar (compCubes (H \ P.cubes) K) P' ∧
      IsMaxSubpillar H P' ∧
      IsNonCutSet (compCubes (H \ P.cubes) K) P'.cubes ∧
      IsNonCutSet H P'.cubes := by
  classical
  let H' := compCubes (H \ P.cubes) K
  have hH'conn : IsConnected H' := isConnected_compCubes K
  have hH'sub : H' ⊆ H \ P.cubes := compCubes_subset K
  have hH'H : H' ⊆ H := hH'sub.trans Finset.sdiff_subset
  have hH'ne : H'.Nonempty := compCubes_nonempty K
  -- Step 1: `H \ H'` is connected.
  have hPsub_compl : P.cubes ⊆ H \ H' := by
    intro c hcP
    exact Finset.mem_sdiff.mpr ⟨hP.subset hcP, fun hcH' ↦ (Finset.mem_sdiff.mp (hH'sub hcH')).2 hcP⟩
  have hcompl_conn : IsConnected (H \ H') := by
    rw [isConnected_iff]
    have hP0 : (P.x, P.y, P.zb) ∈ H \ H' := hPsub_compl P.bottom_mem_cubes
    have : Nonempty ↥(H \ H') := ⟨⟨(P.x, P.y, P.zb), hP0⟩⟩
    have hto_P : ∀ u : ↥(H \ H'),
        (configGraph (H \ H')).Reachable u ⟨(P.x, P.y, P.zb), hP0⟩ := by
      intro ⟨u, hu⟩
      obtain ⟨huH, huH'⟩ := Finset.mem_sdiff.mp hu
      by_cases huP : u ∈ P.cubes
      · exact configGraph_reachable_of_subset hPsub_compl huP P.bottom_mem_cubes
          ((isConnected_subpillar P).preconnected ⟨u, huP⟩ ⟨(P.x, P.y, P.zb), P.bottom_mem_cubes⟩)
      · have hreach : (configGraph H).Reachable ⟨u, huH⟩
            ⟨(P.x, P.y, P.zb), hP.subset P.bottom_mem_cubes⟩ :=
          hH.preconnected _ _
        obtain ⟨w⟩ := hreach
        have hstep : ∀ {a b : ↥H} (p : (configGraph H).Walk a b)
            (haH' : a.1 ∉ H') (_ : b.1 ∈ P.cubes),
            ∃ q : Coord, ∃ hqP : q ∈ P.cubes,
              (configGraph (H \ H')).Reachable ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, haH'⟩⟩
                ⟨q, hPsub_compl hqP⟩ := by
          intro a b p
          induction p with
          | @nil a₀ =>
            intro _ haP
            exact ⟨a₀.1, haP, SimpleGraph.Reachable.refl _⟩
          | @cons a₁ a₂ a₃ hadj p' ih =>
            intro ha₁H' hbP
            by_cases ha₁P : a₁.1 ∈ P.cubes
            · exact ⟨a₁.1, ha₁P, SimpleGraph.Reachable.refl _⟩
            · have ha₂H' : a₂.1 ∉ H' := by
                intro ha₂H'
                have ha₁s : a₁.1 ∈ (H \ P.cubes) \ H' :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨a₁.2, ha₁P⟩, ha₁H'⟩
                exact not_setsAdj_compCubes_sdiff K (setsAdj_iff.mpr
                  ⟨a₂.1, ha₂H', a₁.1, ha₁s, gridAdj_symm ((configGraph_adj a₁ a₂).mp hadj)⟩)
              obtain ⟨q, hqP, hqreach⟩ := ih ha₂H' hbP
              have hstep' : (configGraph (H \ H')).Adj
                  ⟨a₁.1, Finset.mem_sdiff.mpr ⟨a₁.2, ha₁H'⟩⟩
                  ⟨a₂.1, Finset.mem_sdiff.mpr ⟨a₂.2, ha₂H'⟩⟩ :=
                (configGraph_adj _ _).mpr ((configGraph_adj a₁ a₂).mp hadj)
              exact ⟨q, hqP, hstep'.reachable.trans hqreach⟩
        obtain ⟨q, hqP, hreach_q⟩ := hstep w huH' P.bottom_mem_cubes
        exact hreach_q.trans (configGraph_reachable_of_subset hPsub_compl hqP P.bottom_mem_cubes
          ((isConnected_subpillar P).preconnected ⟨q, hqP⟩ ⟨(P.x, P.y, P.zb), P.bottom_mem_cubes⟩))
    refine ⟨fun u v ↦ (hto_P u).trans (hto_P v).symm⟩
  -- Step 2: `H'` is adjacent to `P`.
  have hH'adjP : SetsAdj H' P.cubes := by
    obtain ⟨c, hcH'⟩ := hH'ne
    have hreach := hH.preconnected ⟨c, hH'H hcH'⟩ ⟨(P.x, P.y, P.zb), hP.subset P.bottom_mem_cubes⟩
    obtain ⟨w⟩ := hreach
    have hex : ∀ {a b : ↥H} (p : (configGraph H).Walk a b),
        a.1 ∈ H' → b.1 ∉ H' → SetsAdj H' (H \ H') := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons a₁ a₂ a₃ hadj p' ih =>
        intro ha₁ hb
        by_cases ha₂ : a₂.1 ∈ H'
        · exact ih ha₂ hb
        · exact setsAdj_iff.mpr
            ⟨a₁.1, ha₁, a₂.1, Finset.mem_sdiff.mpr ⟨a₂.2, ha₂⟩, (configGraph_adj a₁ a₂).mp hadj⟩
    have hbnot : (P.x, P.y, P.zb) ∉ H' := fun h ↦
      (Finset.mem_sdiff.mp (hH'sub h)).2 P.bottom_mem_cubes
    obtain ⟨u, huH', v, hv, huv⟩ := setsAdj_iff.mp (hex w hcH' hbnot)
    obtain ⟨hvH, hvH'⟩ := Finset.mem_sdiff.mp hv
    by_cases hvP : v ∈ P.cubes
    · exact setsAdj_iff.mpr ⟨u, huH', v, hvP, huv⟩
    · exfalso
      exact not_setsAdj_compCubes_sdiff K (setsAdj_iff.mpr
        ⟨u, huH', v, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvH, hvP⟩, hvH'⟩, huv⟩)
  -- Step 3: Analyze the pillar graph of `H'`.
  have hPGconn : (pillarGraph H').Connected := pillarGraph_connected_iff.mpr hH'conn
  by_cases hcard : Fintype.card { Q : Subpillar // IsMaxSubpillar H' Q } < 2
  · obtain ⟨⟨P', hP'⟩⟩ := hPGconn.nonempty
    have huniq : ∀ Q : { Q : Subpillar // IsMaxSubpillar H' Q }, Q = ⟨P', hP'⟩ := by
      intro Q
      by_contra hne
      have h2 : 2 ≤ Fintype.card { Q : Subpillar // IsMaxSubpillar H' Q } := by
        have hsub : ({Q, (⟨P', hP'⟩ : { Q : Subpillar // IsMaxSubpillar H' Q })} : Finset _).card ≤
            Fintype.card { Q : Subpillar // IsMaxSubpillar H' Q } := Finset.card_le_univ _
        rw [Finset.card_pair hne] at hsub
        exact hsub
      omega
    have hH'eq : H' = P'.cubes := by
      ext c
      constructor
      · intro hc
        have := huniq ⟨pillarOf H' c hc, pillarOf_isPillar hc⟩
        have hpeq : pillarOf H' c hc = P' := congrArg Subtype.val this
        exact hpeq ▸ mem_pillarOf hc
      · exact fun hc ↦ hP'.subset hc
    have hP'H : IsMaxSubpillar H P' :=
      ((isPillar_sdiff_pillar_iff hP).mp ((isPillar_compCubes_iff.mp hP').1)).1
    refine ⟨P', hP', hP'H, isNonCutSet_iff.mpr (Or.inl (by simp [H', hH'eq])),
      isNonCutSet_iff.mpr (Or.inr (by rw [← hH'eq]; exact hcompl_conn))⟩
  · push Not at hcard
    obtain ⟨Q₁, Q₂, hQne, hQ₁nc, hQ₂nc⟩ := exists_two_nonCut_of_connected hPGconn hcard
    have hQ₁H : IsMaxSubpillar H Q₁.1 :=
      ((isPillar_sdiff_pillar_iff hP).mp ((isPillar_compCubes_iff.mp Q₁.2).1)).1
    have hQ₂H : IsMaxSubpillar H Q₂.1 :=
      ((isPillar_sdiff_pillar_iff hP).mp ((isPillar_compCubes_iff.mp Q₂.2).1)).1
    have hset_eq : ∀ Q : { Q : Subpillar // IsMaxSubpillar H' Q },
        ({w : { Q : Subpillar // IsMaxSubpillar H' Q } | w ≠ Q} : Set _) =
        {w : { Q : Subpillar // IsMaxSubpillar H' Q } | w.1 ≠ Q.1} := by
      intro Q
      ext w
      simp [Subtype.ext_iff]
    have hQ₁sdiff_conn : IsConnected (H' \ Q₁.1.cubes) := by
      have hne1 : (H' \ Q₁.1.cubes).Nonempty := by
        obtain ⟨c, hc⟩ := Q₂.1.cubes_nonempty
        refine ⟨c, Finset.mem_sdiff.mpr ⟨Q₂.2.subset hc, fun hc1 ↦
          hQne (Subtype.ext (IsMaxSubpillar.eq_of_mem_inter Q₁.2 Q₂.2 hc1 hc))⟩⟩
      rw [hset_eq Q₁] at hQ₁nc
      exact ((isNonCut_pillar_iff_pillarGraph Q₁.2).mpr (Or.inr hQ₁nc)).connected_of_nonempty hne1
    have hQ₂sdiff_conn : IsConnected (H' \ Q₂.1.cubes) := by
      have hne2 : (H' \ Q₂.1.cubes).Nonempty := by
        obtain ⟨c, hc⟩ := Q₁.1.cubes_nonempty
        refine ⟨c, Finset.mem_sdiff.mpr ⟨Q₁.2.subset hc, fun hc2 ↦
          hQne (Subtype.ext (IsMaxSubpillar.eq_of_mem_inter Q₁.2 Q₂.2 hc hc2))⟩⟩
      rw [hset_eq Q₂] at hQ₂nc
      exact ((isNonCut_pillar_iff_pillarGraph Q₂.2).mpr (Or.inr hQ₂nc)).connected_of_nonempty hne2
    have hdecomp : ∀ Q : { Q : Subpillar // IsMaxSubpillar H' Q },
        H \ Q.1.cubes = (H' \ Q.1.cubes) ∪ (H \ H') := by
      intro Q
      ext c
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hcH, hcQ⟩
        by_cases hcH' : c ∈ H'
        · exact Or.inl ⟨hcH', hcQ⟩
        · exact Or.inr ⟨hcH, hcH'⟩
      · rintro (⟨hcH', hcQ⟩ | ⟨hcH, hcH'⟩)
        · exact ⟨hH'H hcH', hcQ⟩
        · exact ⟨hcH, fun hcQ ↦ hcH' (Q.2.subset hcQ)⟩
    obtain ⟨u, huH', v, hvP, huv⟩ := setsAdj_iff.mp hH'adjP
    by_cases huQ₁ : u ∈ Q₁.1.cubes
    · have hlink : SetsAdj (H' \ Q₂.1.cubes) (H \ H') := setsAdj_iff.mpr
        ⟨u, Finset.mem_sdiff.mpr ⟨huH', fun huQ₂ ↦
          hQne (Subtype.ext (IsMaxSubpillar.eq_of_mem_inter Q₁.2 Q₂.2 huQ₁ huQ₂))⟩,
          v, hPsub_compl hvP, huv⟩
      refine ⟨Q₂.1, Q₂.2, hQ₂H, isNonCutSet_iff.mpr (Or.inr hQ₂sdiff_conn),
        isNonCutSet_iff.mpr (Or.inr ?_)⟩
      rw [hdecomp Q₂]
      exact isConnected_union hQ₂sdiff_conn hcompl_conn (Or.inr hlink)
    · have hlink : SetsAdj (H' \ Q₁.1.cubes) (H \ H') := setsAdj_iff.mpr
        ⟨u, Finset.mem_sdiff.mpr ⟨huH', huQ₁⟩, v, hPsub_compl hvP, huv⟩
      refine ⟨Q₁.1, Q₁.2, hQ₁H, isNonCutSet_iff.mpr (Or.inr hQ₁sdiff_conn),
        isNonCutSet_iff.mpr (Or.inr ?_)⟩
      rw [hdecomp Q₁]
      exact isConnected_union hQ₁sdiff_conn hcompl_conn (Or.inr hlink)

/-- **Lemma 5** (`lem:common_non_cut`, `main.tex:397-400`): Let $H$ be a high component and $P$ be
a pillar of $H$. For every component $H'$ of $H \setminus P$, there exists a non-cut pillar of
$H'$ that is also a non-cut pillar of $H$. -/
theorem lemma_common_non_cut {C : Finset Coord} (H : HighComp C)
    {P : Subpillar} (hP : IsMaxSubpillar (highCompCubes C H) P)
    (H' : (configGraph (highCompCubes C H \ P.cubes)).ConnectedComponent) :
    ∃ P' : Subpillar,
      IsMaxSubpillar (compCubes (highCompCubes C H \ P.cubes) H') P' ∧
      IsMaxSubpillar (highCompCubes C H) P' ∧
      IsNonCutSet (compCubes (highCompCubes C H \ P.cubes) H') P'.cubes ∧
      IsNonCutSet (highCompCubes C H) P'.cubes := by
  have hHconn : IsConnected (highCompCubes C H) := by
    rw [highCompCubes_eq_compCubes]
    exact isConnected_compCubes H
  exact exists_common_nonCut_pillar hHconn hP H'

/-! ### Induced path helpers (for counterexamples and lower bounds) -/

/-- A nonempty list whose consecutive elements are grid-adjacent induces a connected cube set. -/
theorem isConnected_of_list_adj {L : List Coord} (hne : L ≠ [])
    (hadj : ∀ i (hi : i + 1 < L.length), gridAdj L[i] L[i + 1]) :
    IsConnected L.toFinset := by
  rw [isConnected_iff]
  have h0 : L[0]'(List.length_pos_iff.mpr hne) ∈ L.toFinset :=
    List.mem_toFinset.mpr (List.getElem_mem _)
  have : Nonempty ↥L.toFinset := ⟨⟨L[0]'(List.length_pos_iff.mpr hne), h0⟩⟩
  have hreach_idx : ∀ k (hk : k < L.length),
      (configGraph L.toFinset).Reachable
        ⟨L[0]'(List.length_pos_iff.mpr hne), h0⟩
        ⟨L[k], List.mem_toFinset.mpr (List.getElem_mem hk)⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ j ih =>
      intro hj
      have hstep : (configGraph L.toFinset).Adj
          ⟨L[j]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
          ⟨L[j + 1]'hj, List.mem_toFinset.mpr (List.getElem_mem _)⟩ :=
        (configGraph_adj _ _).mpr (hadj j hj)
      exact (ih (by omega)).trans hstep.reachable
  refine ⟨fun u v ↦ ?_⟩
  have hto : ∀ x : ↥L.toFinset,
      (configGraph L.toFinset).Reachable
        ⟨L[0]'(List.length_pos_iff.mpr hne), h0⟩ x := by
    intro ⟨x, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    exact hreach_idx i hi
  exact (hto u).symm.trans (hto v)

/-- If a finite set `S` can be partitioned into two nonempty sets `A` and `B` with no grid edges
between them, then `S` is not connected. -/
theorem not_isConnected_of_partition {S A B : Finset Coord}
    (hunion : S = A ∪ B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hdisj : Disjoint A B) (hno : ¬ SetsAdj A B) :
    ¬ IsConnected S := by
  intro hconn
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨w⟩ := hconn.preconnected
    ⟨a, hunion ▸ Finset.mem_union_left B ha⟩
    ⟨b, hunion ▸ Finset.mem_union_right A hb⟩
  have hex : ∀ {u v : ↥S} (p : (configGraph S).Walk u v),
      u.1 ∈ A → v.1 ∈ B → SetsAdj A B := by
    intro u v p
    induction p with
    | nil =>
      intro hu hv
      exact (Finset.disjoint_left.mp hdisj hu hv).elim
    | @cons u₁ u₂ u₃ hadj _ ih =>
      intro hu₁ hv
      have hu₂ : u₂.1 ∈ A ∪ B := hunion ▸ u₂.2
      rcases Finset.mem_union.mp hu₂ with hu₂A | hu₂B
      · exact ih hu₂A hv
      · exact setsAdj_iff.mpr ⟨u₁.1, hu₁, u₂.1, hu₂B, (configGraph_adj u₁ u₂).mp hadj⟩
  exact hno (hex w ha hb)

end

end Papers.arxiv_2312_15096
