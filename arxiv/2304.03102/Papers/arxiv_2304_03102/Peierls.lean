module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Henning, Christof Külske, Niklas
   Schubert, "Gibbs Properties of the Bernoulli field on inhomogeneous trees under the removal
   of isolated sites", arXiv:2304.03102, https://arxiv.org/abs/2304.03102, DOI:
   https://doi.org/10.61102/1024-2953-mprf.2023.29.5.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03102.PushoutBounds

import Mathlib.Algebra.Field.GeomSum

/-!
# Cutset Extraction, Peierls Spin-Flipping Bound, and Wrong Occupied Site Estimate

Extraction of adapted type-`0` and type-`1` cutset subtrees, the Peierls spin-flipping bound
`constrainedFirstLayerMeasure_adapted_le`, the critical threshold `p2Threshold` and error rate
`epsilonCutset` with `tendsto_epsilonCutset`, and the uniform and supremum ball bounds
`prop_wrong_occupied_site` and `prop_wrong_occupied_site_sSup` under standard Lean axioms.

## Main declarations

- `exists_adapted_cutset_type0`, `exists_adapted_cutset_type1`: extraction of repaired type-`0`
  and type-`1` cutset subtrees inside `ballFinset ρ M`.
- `constrainedFirstLayerMeasure_adapted_le`: Peierls spin-flipping bound for any adapted cutset.
- `p2Threshold`, `epsilonCutset`, `tendsto_epsilonCutset`,
  `two_le_dMax_implies_ballTwo_add_one_mul_epsilonCutset_lt_one`: explicit threshold and error
  bound tending to `0` as `p ↑ 1`.
- `prop_wrong_occupied_site`, `prop_wrong_occupied_site_sSup`: uniform and supremum bounds on
  ground-state deviation probabilities on `ballFinset ρ 2`.

## Source correspondence

Formalizes Sections 3–4 (`prop: Wrong occupied site`, `eq: Decomposition probability Peierls`,
`ineq: First Peierls estimation`, `eq: Wrong spin root`, `eq: cutset final`, and the threshold
estimate above `p2Threshold`) of `main.tex` (`arXiv:2304.03102`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter
open scoped Topology

section PeierlsAndProposition1

variable {V : Type*} {G : SimpleGraph V}

private lemma spliceConfig_ball_eq_true_of_notMem (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (M : ℕ) (ω : V → Bool) {v : V} (hv : v ∉ hG.ballFinset ρ M) :
    ProbabilityTheory.spliceConfig (hG.ballFinset ρ M) ω (fun _ ↦ true) v = true :=
  ProbabilityTheory.spliceConfig_of_notMem hv

private lemma spliceConfig_ball_eq_of_mem (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (M : ℕ) (ω : V → Bool) {v : V} (hv : v ∈ hG.ballFinset ρ M) :
    ProbabilityTheory.spliceConfig (hG.ballFinset ρ M) ω (fun _ ↦ true) v = ω v :=
  ProbabilityTheory.spliceConfig_of_mem hv

private lemma mem_ball_of_adj_lt (hG : G.IsTree) [G.LocallyFinite] {ρ x y : V} {M : ℕ}
    (hx : G.dist ρ x < M) (hxy : G.Adj x y) : y ∈ hG.ballFinset ρ M := by
  have htri : G.dist ρ y ≤ G.dist ρ x + G.dist x y := hG.connected.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy] at htri; exact mem_ball_iff_dist.mpr (by omega)

private lemma mem_ancestor_child_iff {hG : G.IsTree} [DecidableEq V]
    {o x y u : V} (hxy : hG.IsChild o x y) :
    u ∈ hG.ancestorFinset o y ↔ u = y ∨ u ∈ hG.ancestorFinset o x := by
  rw [hG.mem_ancestorFinset_iff, hG.mem_ancestorFinset_iff,
    hG.isAncestor_iff_eq_or_isAncestor_treeParent hxy.ne_root,
    hG.isAncestor_treeParent_of_isChild hxy]

private lemma eq_false_of_isolated_adj (hG : G.IsTree) [G.LocallyFinite] {ρ : V} {M : ℕ}
    {ω : V → Bool} (hω : ω ∈ constrainedFirstLayerEvent hG ρ M) {x y : V}
    (hxB : x ∈ hG.ballFinset ρ M) (hx : ω x = true) (hadj : G.Adj x y)
    (hyB : y ∈ hG.ballFinset ρ M) : ω y = false := by
  have hrem := (mem_constrainedFirstLayerEvent_iff hG).mp hω x hxB
  rw [removeIsolated_apply_eq_false] at hrem
  rcases hrem with hxf | hnf
  · rw [spliceConfig_ball_eq_of_mem hG ρ M ω hxB, hx] at hxf; cases hxf
  · have hyf := hnf y hadj; rwa [spliceConfig_ball_eq_of_mem hG ρ M ω hyB] at hyf

private lemma eq_false_on_sphere_of_constrainedFirstLayerEvent (hG : G.IsTree) [G.LocallyFinite]
    {ρ : V} {M : ℕ} {ω : V → Bool} (hdeg : ∀ v, 2 ≤ G.degree v)
    (hω : ω ∈ constrainedFirstLayerEvent hG ρ M) {v : V} (hv : G.dist ρ v = M) :
    ω v = false := by
  have hvB : v ∈ hG.ballFinset ρ M := mem_ball_iff_dist.mpr hv.le
  have hch_pos : 0 < (hG.childrenFinset ρ v).card := by
    by_cases hvρ : v = ρ
    · rw [hvρ, childrenFinset_card_root hG ρ]; have := hdeg ρ; omega
    · rw [childrenFinset_card_ne_root hG hvρ]; have := hdeg v; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hch_pos
  have hcv := (hG.mem_childrenFinset_iff).mp hc; have hdc := dist_child_eq hcv
  have hc_notB : c ∉ hG.ballFinset ρ M := by rw [mem_ball_iff_dist]; omega
  have hrem := (mem_constrainedFirstLayerEvent_iff hG).mp hω v hvB
  rw [removeIsolated_apply_eq_false] at hrem
  rcases hrem with hv_f | hnb_f
  · rwa [spliceConfig_ball_eq_of_mem hG ρ M ω hvB] at hv_f
  · have hcf := hnb_f c hcv.adj
    rw [spliceConfig_ball_eq_true_of_notMem hG ρ M ω hc_notB] at hcf; cases hcf

private lemma sector_ancestor_closed (hG : G.IsTree) {ρ o u v : V}
    (hv : v ∈ hG.sector ρ o) (huv : hG.IsAncestor o u v) : u ∈ hG.sector ρ o := by
  rw [hG.mem_sector_iff, hG.isAncestor_iff_dist_add_dist_eq] at hv ⊢
  have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp huv
  have htri1 : G.dist ρ u ≤ G.dist ρ o + G.dist o u := hG.connected.dist_triangle
  have htri2 : G.dist ρ v ≤ G.dist ρ u + G.dist u v := hG.connected.dist_triangle
  omega

private lemma exists_adapted_cutset_common (hG : G.IsTree) [G.LocallyFinite] {ρ o : V}
    {M : ℕ} {s : Fin 2} {ω : V → Bool} (hdeg : ∀ v, 2 ≤ G.degree v)
    (hoM : G.dist ρ o ≤ M) (hparM : (M - G.dist ρ o) % 2 ≠ s.val)
    (hω : ω ∈ constrainedFirstLayerEvent hG ρ M)
    (hωo : ω o = if s.val = 0 then groundState0 G o o else groundState1 G o o)
    (ho_eq : s.val = 1 → o = ρ)
    (hωp : s.val = 0 → o ≠ ρ → ω (hG.treeParent ρ o) = false) :
    ∃ Λ : Finset V, IsTypeChangingSubtree hG o s Λ ∧
      (Λ : Set V) ⊆ (hG.ballFinset ρ M : Set V) ∩ hG.sector ρ o ∧
      cutsetClosure hG o Λ ⊆ hG.ballFinset ρ M ∧ IsAdaptedToCutset hG o s Λ ω := by
  classical
  let gs : V → Bool := fun u ↦ if s.val = 0 then groundState0 G o u else groundState1 G o u
  let Λ : Finset V := (hG.ballFinset ρ M).filter fun v ↦
    v ∈ hG.sector ρ o ∧ ∀ u ∈ hG.ancestorFinset o v, ω u = gs u
  have hΛ_iff : ∀ v, v ∈ Λ ↔ v ∈ hG.ballFinset ρ M ∧ v ∈ hG.sector ρ o ∧
      ∀ u ∈ hG.ancestorFinset o v, ω u = gs u := fun v ↦ by simp [Λ]
  have hoΛ : o ∈ Λ := (hΛ_iff o).mpr ⟨mem_ball_iff_dist.mpr hoM, hG.self_mem_sector ρ o,
    fun u hu ↦ by rw [hG.ancestorFinset_root, Finset.mem_singleton] at hu; subst hu; exact hωo⟩
  have hroot : IsRootedSubtree hG o Λ := (isRootedSubtree_def hG o Λ).mpr ⟨hoΛ, fun v hv hne ↦ by
    obtain ⟨hvB, hvS, hvA⟩ := (hΛ_iff v).mp hv; have hp_anc := hG.treeParent_isAncestor hne
    have hpS := sector_ancestor_closed hG hvS hp_anc
    have hpB : hG.treeParent o v ∈ hG.ballFinset ρ M := by
      rw [mem_ball_iff_dist] at hvB ⊢
      have hlen : G.dist ρ (hG.treeParent o v) ≤ G.dist ρ v := by
        rw [← hG.isAncestor_iff_dist_add_dist_eq.mp hvS,
          ← hG.isAncestor_iff_dist_add_dist_eq.mp hpS]
        have := hG.vertexLength_le_of_isAncestor hp_anc
        simp only [SimpleGraph.vertexLength_def] at this; omega
      omega
    exact (hΛ_iff _).mpr ⟨hpB, hpS, fun u hu ↦ hvA u ((hG.mem_ancestorFinset_iff).mpr
      (hG.isAncestor_trans ((hG.mem_ancestorFinset_iff).mp hu) hp_anc))⟩⟩
  have hdist_lt : ∀ v ∈ Λ, G.dist ρ v < M := fun v hv ↦ by
    obtain ⟨hvB, hvS, hvA⟩ := (hΛ_iff v).mp hv; rw [mem_ball_iff_dist] at hvB
    by_contra hge; have hdvM : G.dist ρ v = M := by omega
    have := hG.isAncestor_iff_dist_add_dist_eq.mp hvS
    have hgs : gs v = true := (groundState_eq_true_iff G o v s).mpr (by
      rwa [show G.dist o v = M - G.dist ρ o by omega])
    have hωv : ω v = true :=
      hgs ▸ hvA v ((hG.mem_ancestorFinset_iff).mpr (hG.isAncestor_refl o v))
    have hvf := eq_false_on_sphere_of_constrainedFirstLayerEvent hG hdeg hω hdvM
    rw [hωv] at hvf; cases hvf
  have htype : IsTypeChangingSubtree hG o s Λ :=
    (isTypeChangingSubtree_def hG o s Λ).mpr ⟨hroot, fun x hx hpar y hy ↦ by
      obtain ⟨hxB, hxS, hxA⟩ := (hΛ_iff x).mp hx; have hxy := (hG.mem_childrenFinset_iff).mp hy
      have hωx : ω x = true := ((groundState_eq_true_iff G o x s).mpr hpar) ▸
        hxA x ((hG.mem_ancestorFinset_iff).mpr (hG.isAncestor_refl o x))
      have hyS : y ∈ hG.sector ρ o := if hxne : x = o then by
        subst hxne; rw [ho_eq (by simp at hpar; omega)]; simp
        else (isChild_root_of_mem_sector hxS hxne hxy).2
      have hyB := mem_ball_of_adj_lt hG (hdist_lt x hx) hxy.adj
      have hωy_f := eq_false_of_isolated_adj hG hω hxB hωx hxy.adj hyB
      have hdy_par : G.dist o y % 2 = s.val := by have := dist_child_eq hxy; omega
      exact (hΛ_iff y).mpr ⟨hyB, hyS, fun u hu ↦ by
        rcases (mem_ancestor_child_iff hxy).mp hu with rfl | hux
        · dsimp only [gs]; rw [hωy_f, (groundState_eq_false_iff G o u s).mpr hdy_par]
        · exact hxA u hux⟩⟩
  have hbdy : ∀ y ∈ cutsetBdy hG o Λ, y ∈ hG.ballFinset ρ M ∧ ω y = false := fun y hy ↦ by
    obtain ⟨x, hx, hxy, hyΛ⟩ := (mem_cutsetBdy_iff hG).mp hy
    obtain ⟨_, hxS, hxA⟩ := (hΛ_iff x).mp hx
    by_cases hpar_case : x = o ∧ o ≠ ρ ∧ y = hG.treeParent ρ o
    · rcases hpar_case with ⟨rfl, hne_ρ, rfl⟩
      have hp_dist : G.dist ρ (hG.treeParent ρ x) ≤ M := by
        have := hG.vertexLength_treeParent_add_one hne_ρ
        simp only [SimpleGraph.vertexLength_def] at this; omega
      have hs0 : s.val = 0 := by
        have hpx := ((isTypeChangingSubtree_iff_cutset_parity hG x s Λ).mp htype).2
          (x, hG.treeParent ρ x) ((mem_cutsetEdges_iff hG).mpr ⟨hx, hxy, hyΛ⟩)
        simpa using hpx.symm
      exact ⟨mem_ball_iff_dist.mpr hp_dist, hωp hs0 hne_ρ⟩
    · have hyS : y ∈ hG.sector ρ o := if hxne : x = o then by
        subst hxne; by_cases hoρ : x = ρ
        · subst hoρ; simp
        · exact ((hG.adj_iff_isChild_or_isChild (o := ρ)).mp hxy.adj).elim (fun h ↦ h.isAncestor)
            fun hup ↦ absurd (hG.isAncestor_treeParent_of_isChild hup).symm
              fun h ↦ hpar_case ⟨rfl, hoρ, h⟩
        else (isChild_root_of_mem_sector hxS hxne hxy).2
      have hyB := mem_ball_of_adj_lt hG (hdist_lt x hx) hxy.adj
      have hx_par : G.dist o x % 2 = s.val :=
        ((isTypeChangingSubtree_iff_cutset_parity hG o s Λ).mp htype).2 (x, y)
          ((mem_cutsetEdges_iff hG).mpr ⟨hx, hxy, hyΛ⟩)
      have := dist_child_eq hxy
      have hgs_y : gs y = true := (groundState_eq_true_iff G o y s).mpr (by omega)
      have hωy_ne : ω y ≠ gs y := fun heq ↦ hyΛ ((hΛ_iff y).mpr ⟨hyB, hyS, fun u hu ↦
        ((mem_ancestor_child_iff hxy).mp hu).elim (fun h ↦ h ▸ heq) (hxA u)⟩)
      rw [hgs_y] at hωy_ne; exact ⟨hyB, Bool.eq_false_iff.mpr hωy_ne⟩
  refine ⟨Λ, htype, fun v hv ↦ let ⟨h1, h2, _⟩ := (hΛ_iff v).mp (Finset.mem_coe.mp hv); ⟨h1, h2⟩,
    fun v hv ↦ ((mem_cutsetClosure_iff hG).mp hv).elim (fun h ↦ ((hΛ_iff v).mp h).1)
      fun h ↦ (hbdy v h).1, (isAdaptedToCutset_def hG o s Λ ω).mpr ⟨?_, ?_⟩⟩
  · exact fun x hx ↦ ((hΛ_iff x).mp hx).2.2 x
      ((hG.mem_ancestorFinset_iff).mpr (hG.isAncestor_refl o x))
  · exact fun y hy ↦ (hbdy y hy).2

/-- Extraction of a type-`0` cutset subtree inside `B_M ∩ sector(ρ, o)` when
`ω ∈ constrainedFirstLayerEvent hG ρ M` satisfies `ω o = 0` (and `ω (treeParent ρ o) = 0` if
`o ≠ ρ`) with `M - dist(ρ, o)` odd. -/
theorem exists_adapted_cutset_type0 (hG : G.IsTree) [G.LocallyFinite] {ρ o : V} {M : ℕ}
    {ω : V → Bool} (hdeg : ∀ v, 2 ≤ G.degree v)
    (hoM : G.dist ρ o ≤ M) (hM_odd : (M - G.dist ρ o) % 2 = 1)
    (hω : ω ∈ constrainedFirstLayerEvent hG ρ M)
    (hωo : ω o = false) (hωp : o ≠ ρ → ω (hG.treeParent ρ o) = false) :
    ∃ Λ : Finset V, IsTypeChangingSubtree hG o 0 Λ ∧
      (Λ : Set V) ⊆ (hG.ballFinset ρ M : Set V) ∩ hG.sector ρ o ∧
      cutsetClosure hG o Λ ⊆ hG.ballFinset ρ M ∧ IsAdaptedToCutset hG o 0 Λ ω :=
  exists_adapted_cutset_common hG hdeg hoM (by simp [hM_odd]) hω
    (by simp [hωo]) (fun h ↦ by simp at h) (fun _ ↦ hωp)

/-- Extraction of a type-`1` cutset subtree rooted at `ρ` inside `B_M` when
`ω ∈ constrainedFirstLayerEvent hG ρ M` satisfies `ω ρ = 1` with `M` even. -/
theorem exists_adapted_cutset_type1 (hG : G.IsTree) [G.LocallyFinite] {ρ : V} {M : ℕ}
    {ω : V → Bool} (hdeg : ∀ v, 2 ≤ G.degree v)
    (hM_even : M % 2 = 0) (hω : ω ∈ constrainedFirstLayerEvent hG ρ M) (hωρ : ω ρ = true) :
    ∃ Λ : Finset V, IsTypeChangingSubtree hG ρ 1 Λ ∧
      cutsetClosure hG ρ Λ ⊆ hG.ballFinset ρ M ∧ IsAdaptedToCutset hG ρ 1 Λ ω := by
  obtain ⟨Λ, htype, _, hcl, had⟩ := exists_adapted_cutset_common hG (o := ρ) (s := 1) hdeg
    (by simp) (by simp [hM_even]) hω (by simp [hωρ]) (fun _ ↦ rfl) (fun h ↦ by simp at h)
  exact ⟨Λ, htype, hcl, had⟩

private lemma flip_preserves_isolated (hG : G.IsTree) [G.LocallyFinite] {ρ o : V}
    {s : Fin 2} {M : ℕ} {Λ : Finset V} {η η' : V → Bool}
    (hΛ : IsTypeChangingSubtree hG o s Λ) (hΛsub : cutsetClosure hG o Λ ⊆ hG.ballFinset ρ M)
    (had : IsAdaptedToCutset hG o s Λ η)
    (hη'_in : ∀ v ∈ Λ, η' v = !(η v)) (hη'_out : ∀ v ∉ Λ, η' v = η v)
    (hiso : ∀ x ∈ hG.ballFinset ρ M, removeIsolated G
      (ProbabilityTheory.spliceConfig (hG.ballFinset ρ M) η (fun _ ↦ true)) x = false) :
    ∀ x ∈ hG.ballFinset ρ M, removeIsolated G
      (ProbabilityTheory.spliceConfig (hG.ballFinset ρ M) η' (fun _ ↦ true)) x = false := by
  have hΛ_root : IsRootedSubtree hG o Λ := ((isTypeChangingSubtree_def hG o s Λ).mp hΛ).1
  obtain ⟨had1, had2⟩ := (isAdaptedToCutset_def hG o s Λ η).mp had
  intro x hxB; rw [removeIsolated_apply_eq_false]
  let ωt' := ProbabilityTheory.spliceConfig (hG.ballFinset ρ M) η' (fun _ ↦ true)
  change ωt' x = false ∨ ∀ y, G.Adj x y → ωt' y = false
  have hsp : ∀ v ∈ hG.ballFinset ρ M, ωt' v = η' v := fun v hv ↦
    spliceConfig_ball_eq_of_mem hG ρ M η' hv
  by_cases hxΛ : x ∈ Λ
  · by_cases hx_true : η x = true
    · exact Or.inl (by rw [hsp x hxB, hη'_in x hxΛ, hx_true]; rfl)
    · have := (groundState_eq_false_iff G o x s).mp ((had1 x hxΛ) ▸ Bool.eq_false_iff.mpr hx_true)
      refine Or.inr fun y hadj ↦ ?_
      by_cases hyΛ : y ∈ Λ
      · have hdy_par : G.dist o y % 2 ≠ s.val := by
          rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with h | h <;>
            have := dist_child_eq h <;> omega
        rw [hsp y (hΛsub (subset_cutsetClosure hG o Λ hyΛ)), hη'_in y hyΛ, had1 y hyΛ,
          (groundState_eq_true_iff G o y s).mpr hdy_par]; rfl
      · rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hxy | hyx
        · have hyBdy : y ∈ cutsetBdy hG o Λ := (mem_cutsetBdy_iff hG).mpr ⟨x, hxΛ, hxy, hyΛ⟩
          rw [hsp y (hΛsub (cutsetBdy_subset_cutsetClosure hG o Λ hyBdy)),
            hη'_out y hyΛ, had2 y hyBdy]
        · exact absurd ((hG.isAncestor_treeParent_of_isChild hyx) ▸
            hΛ_root.treeParent_mem hxΛ hyx.ne_root) hyΛ
  · by_cases hx_false : η x = false
    · exact Or.inl (by rw [hsp x hxB, hη'_out x hxΛ, hx_false])
    · have hx_true := Bool.eq_true_of_not_eq_false hx_false
      have hxBdy : x ∉ cutsetBdy hG o Λ := fun h ↦ by rw [had2 x h] at hx_true; cases hx_true
      refine Or.inr fun y hadj ↦ ?_
      have hrem := hiso x hxB; rw [removeIsolated_apply_eq_false] at hrem
      rcases hrem with hxf | hnf
      · rw [spliceConfig_ball_eq_of_mem hG ρ M η hxB, hx_true] at hxf; cases hxf
      · have hy_sp := hnf y hadj
        by_cases hyB : y ∈ hG.ballFinset ρ M
        · rw [spliceConfig_ball_eq_of_mem hG ρ M η hyB] at hy_sp
          have hyΛ : y ∉ Λ := fun hyΛ ↦ ((hG.adj_iff_isChild_or_isChild (o := o)).mp hadj).elim
            (fun hxy ↦ hxΛ ((hG.isAncestor_treeParent_of_isChild hxy) ▸
              hΛ_root.treeParent_mem hyΛ hxy.ne_root))
            fun hyx ↦ hxBdy ((mem_cutsetBdy_iff hG).mpr ⟨y, hyΛ, hyx, hxΛ⟩)
          rw [hsp y hyB, hη'_out y hyΛ, hy_sp]
        · rw [spliceConfig_ball_eq_true_of_notMem hG ρ M η hyB] at hy_sp; cases hy_sp

private lemma bernoulliWeight_eq_pow {α : Type*} (p : ℝ) {Λ : Finset α} {η : α → Bool} {b : Bool}
    (hb : ∀ x ∈ Λ, η x = b) : bernoulliWeight p Λ η = (if b then p else 1 - p) ^ Λ.card := by
  rw [bernoulliWeight_def, Finset.prod_congr rfl fun x hx ↦ by rw [hb x hx], Finset.prod_const]

private lemma bernoulliWeight_bool_split {α : Type*} (p : ℝ) (Λ : Finset α)
    (g η : α → Bool) (hη : ∀ x ∈ Λ, η x = g x) :
    bernoulliWeight p Λ η = (1 - p) ^ (Λ.filter fun x ↦ g x = false).card *
      p ^ (Λ.filter fun x ↦ g x = true).card := by
  classical
  let Λ₀ := Λ.filter fun x ↦ g x = false; let Λ₁ := Λ.filter fun x ↦ g x = true
  have hsplit : Λ = Λ₀ ∪ Λ₁ := by
    ext x; simp only [Λ₀, Λ₁, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ by cases h : g x <;> simp [hx],
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint Λ₀ Λ₁ := Finset.disjoint_left.mpr fun x h0 h1 ↦ by
    have := (Finset.mem_filter.mp h0).2; rw [(Finset.mem_filter.mp h1).2] at this; cases this
  have h0_eq : (Λ.filter fun x ↦ g x = false) = Λ₀ := by ext; simp [Λ₀]
  have h1_eq : (Λ.filter fun x ↦ g x = true) = Λ₁ := by ext; simp [Λ₁]
  rw [h0_eq, h1_eq]
  nth_rw 1 [hsplit]
  rw [bernoulliWeight_union p hdisj,
    bernoulliWeight_eq_pow p (b := false) fun x hx ↦ by
      obtain ⟨hxΛ, hx0⟩ := Finset.mem_filter.mp hx; rw [hη x hxΛ, hx0],
    bernoulliWeight_eq_pow p (b := true) fun x hx ↦ by
      obtain ⟨hxΛ, hx1⟩ := Finset.mem_filter.mp hx; rw [hη x hxΛ, hx1]]
  simp

/-- Peierls spin-flipping bound: for `p ∈ (0, 1)`, any repaired type-`s` cutset `Λ` with
`cl(L) ⊆ B_M` and `0 ≤ N^L_repl` has probability at most `((1 - p) / p) ^ (N^L_repl).toNat`
under `ν_{B_M}`. -/
theorem constrainedFirstLayerMeasure_adapted_le (hG : G.IsTree) [G.LocallyFinite]
    (ρ o : V) (s : Fin 2) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (M : ℕ)
    {Λ : Finset V} (hΛ : IsTypeChangingSubtree hG o s Λ)
    (hΛsub : cutsetClosure hG o Λ ⊆ hG.ballFinset ρ M)
    (hrepl : 0 ≤ netReplacements G o s Λ) :
    (constrainedFirstLayerMeasure hG ρ p M).real {ω | IsAdaptedToCutset hG o s Λ ω} ≤
      ((1 - p) / p) ^ (netReplacements G o s Λ).toNat := by
  classical
  have hp_cc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  let B := hG.ballFinset ρ M
  let A : Set (B → Bool) := {ω | IsAdaptedToCutset hG o s Λ (constrainedExtend hG ρ M B ω)}
  let S : Set (B → Bool) :=
    {ω | ∀ x ∈ B, removeIsolated G (constrainedExtend hG ρ M B ω) x = false}
  have hev : {ω : V → Bool | IsAdaptedToCutset hG o s Λ ω} = B.restrict ⁻¹' A := by
    ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_preimage]; symm
    exact IsAdaptedToCutset.congr hG fun v hv ↦ constrainedExtend_of_mem hG _ (hΛsub hv)
  rw [hev, constrainedFirstLayerMeasure_real_preimage_restrict hG ρ hp M A]
  let flip : (B → Bool) → (B → Bool) := fun ω v ↦ if v.1 ∈ Λ then !(ω v) else ω v
  have hflip_inv : Function.Involutive flip := fun ω ↦ by ext v; dsimp [flip]; split_ifs <;> simp
  have hΛ_sub_B : Λ ⊆ B := fun v hv ↦ hΛsub (subset_cutsetClosure hG o Λ hv)
  have hin : ∀ ω v, v ∈ Λ →
      constrainedExtend hG ρ M B (flip ω) v = !(constrainedExtend hG ρ M B ω v) := fun ω v hv ↦ by
    simp [constrainedExtend_of_mem hG _ (hΛ_sub_B hv), flip, hv]
  have hout : ∀ ω v, v ∉ Λ →
      constrainedExtend hG ρ M B (flip ω) v = constrainedExtend hG ρ M B ω v := fun ω v hv ↦ by
    by_cases hvB : v ∈ B
    · simp [constrainedExtend_of_mem hG _ hvB, flip, hv]
    · simp [constrainedExtend_of_notMem_notMem hG _ hvB hvB]
  have hflip_mem : ∀ ω ∈ A ∩ S, flip ω ∈ S := by
    rintro ω ⟨hωA, hωS⟩
    have hsp_eq : ∀ η : B → Bool, ProbabilityTheory.spliceConfig B
        (constrainedExtend hG ρ M B η) (fun _ ↦ true) = constrainedExtend hG ρ M B η := fun η ↦ by
      ext v; by_cases hv : v ∈ B
      · exact ProbabilityTheory.spliceConfig_of_mem hv
      · rw [ProbabilityTheory.spliceConfig_of_notMem hv,
          constrainedExtend_of_notMem_notMem hG _ hv hv]
    have hres := flip_preserves_isolated hG hΛ hΛsub hωA (hin ω) (hout ω)
      (fun x hx ↦ by rw [hsp_eq]; exact hωS x hx)
    intro x hx; rw [← hsp_eq (flip ω)]; exact hres x hx
  have hweight_ratio : ∀ ω ∈ A ∩ S,
      bernoulliWeight p B (constrainedExtend hG ρ M B ω) =
        ((1 - p) / p) ^ (netReplacements G o s Λ).toNat *
          bernoulliWeight p B (constrainedExtend hG ρ M B (flip ω)) := by
    rintro ω ⟨hωA, _⟩
    have hωA1 := ((isAdaptedToCutset_def hG o s Λ _).mp hωA).1
    let η := constrainedExtend hG ρ M B ω; let η' := constrainedExtend hG ρ M B (flip ω)
    let gs : V → Bool := fun x ↦ if s.val = 0 then groundState0 G o x else groundState1 G o x
    let Λ₀ := Λ.filter fun x ↦ gs x = false; let Λ₁ := Λ.filter fun x ↦ gs x = true
    have hcongr_out : bernoulliWeight p (B \ Λ) η = bernoulliWeight p (B \ Λ) η' :=
      bernoulliWeight_congr p fun v hv ↦ (hout ω v (Finset.mem_sdiff.mp hv).2).symm
    have hη_in := bernoulliWeight_bool_split p Λ gs η hωA1
    have hη'_in := bernoulliWeight_bool_split p Λ (fun x ↦ !(gs x)) η' fun x hx ↦ by
      rw [show η' x = !(η x) from hin ω x hx]; dsimp only [η]; rw [hωA1 x hx]
    have hF1 : (Λ.filter fun x ↦ (!gs x) = false) = Λ₁ := by
      ext x; simp only [Λ₁, Finset.mem_filter]
      exact and_congr_right fun _ ↦ by cases gs x <;> simp
    have hF2 : (Λ.filter fun x ↦ (!gs x) = true) = Λ₀ := by
      ext x; simp only [Λ₀, Finset.mem_filter]
      exact and_congr_right fun _ ↦ by cases gs x <;> simp
    have hF0 : (Λ.filter fun x ↦ gs x = false) = Λ₀ := by ext; simp [Λ₀]
    have hF3 : (Λ.filter fun x ↦ gs x = true) = Λ₁ := by ext; simp [Λ₁]
    rw [hF0, hF3] at hη_in
    rw [hF1, hF2] at hη'_in
    have hnr_eq : netReplacements G o s Λ = (Λ₀.card : ℤ) - (Λ₁.card : ℤ) := by
      rw [netReplacements_def]
    have htoNat : (netReplacements G o s Λ).toNat = Λ₀.card - Λ₁.card := by rw [hnr_eq]; omega
    have hle : Λ₁.card ≤ Λ₀.card := by rw [hnr_eq] at hrepl; omega
    have hpow_eq : (1 - p) ^ Λ₀.card * p ^ Λ₁.card =
        ((1 - p) / p) ^ (netReplacements G o s Λ).toNat * (p ^ Λ₀.card * (1 - p) ^ Λ₁.card) := by
      rw [htoNat, div_pow]
      have h1 : (1 - p) ^ Λ₀.card = (1 - p) ^ Λ₁.card * (1 - p) ^ (Λ₀.card - Λ₁.card) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      have h2 : p ^ Λ₀.card = p ^ Λ₁.card * p ^ (Λ₀.card - Λ₁.card) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      have hp_ne : p ^ (Λ₀.card - Λ₁.card) ≠ 0 := pow_ne_zero _ hp.1.ne'
      rw [h1, h2]
      calc ((1 - p) ^ Λ₁.card * (1 - p) ^ (Λ₀.card - Λ₁.card)) * p ^ Λ₁.card
        _ = ((1 - p) ^ (Λ₀.card - Λ₁.card) / p ^ (Λ₀.card - Λ₁.card) *
              p ^ (Λ₀.card - Λ₁.card)) * ((1 - p) ^ Λ₁.card * p ^ Λ₁.card) := by
            rw [div_mul_cancel₀ _ hp_ne]; ring
        _ = (1 - p) ^ (Λ₀.card - Λ₁.card) / p ^ (Λ₀.card - Λ₁.card) *
              (p ^ Λ₁.card * p ^ (Λ₀.card - Λ₁.card) * (1 - p) ^ Λ₁.card) := by ring
    change bernoulliWeight p B η =
      ((1 - p) / p) ^ (netReplacements G o s Λ).toNat * bernoulliWeight p B η'
    rw [← Finset.sdiff_union_of_subset hΛ_sub_B, bernoulliWeight_union p Finset.sdiff_disjoint,
      bernoulliWeight_union p Finset.sdiff_disjoint, hcongr_out, hη_in, hη'_in, hpow_eq]; ring
  have hsum_A : ∑ ω : B → Bool, (A ∩ S).indicator
      (fun ω ↦ bernoulliWeight p B (constrainedExtend hG ρ M B ω)) ω ≤
      ((1 - p) / p) ^ (netReplacements G o s Λ).toNat * constrainedPartition hG ρ p M B := by
    rw [constrainedPartition_def]
    let f : (B → Bool) → ℝ := fun ω ↦ bernoulliWeight p B (constrainedExtend hG ρ M B ω)
    let FA := Finset.univ.filter (· ∈ A ∩ S); let FS := Finset.univ.filter (· ∈ S)
    have hsum_FA : ∑ ω : B → Bool, (A ∩ S).indicator f ω = ∑ ω ∈ FA, f ω := by
      simp only [FA, Set.indicator_apply, ← Finset.sum_filter]
    have hsum_FS : ∑ ω : B → Bool, S.indicator f ω = ∑ ω ∈ FS, f ω := by
      simp only [FS, Set.indicator_apply, ← Finset.sum_filter]
    rw [hsum_FA, hsum_FS, Finset.mul_sum]
    have hsum1 : ∑ ω ∈ FA, f ω =
        ∑ ω' ∈ FA.image flip, ((1 - p) / p) ^ (netReplacements G o s Λ).toNat * f ω' := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hflip_inv.injective h]
      exact Finset.sum_congr rfl fun ω hω ↦ hweight_ratio ω (Finset.mem_filter.mp hω).2
    have hsub_img : FA.image flip ⊆ FS := fun ω' hω' ↦ by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hω'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip_mem ω (Finset.mem_filter.mp hω).2⟩
    rw [hsum1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun ω' _ _ ↦
      mul_nonneg (pow_nonneg (div_nonneg (by linarith [hp.2]) hp.1.le) _)
        (bernoulliWeight_nonneg hp_cc _ _)
  exact (div_le_iff₀ (constrainedPartition_pos hG ρ hp M B)).mpr hsum_A

/-- Critical probability threshold `p₂(dMax)` above which the Peierls cutset sum converges and
`((1 + (dMax + 1)^2) + 1) * epsilonCutset dMax p < 1`. -/
noncomputable def p2Threshold (dMax : ℕ) : ℝ :=
  1 - 1 / (4 * ((dMax : ℝ) + 1) ^ (2 * (dMax + 1)) + 1)

/-- Definitional unfolding of `p2Threshold`. -/
theorem p2Threshold_def (dMax : ℕ) :
    p2Threshold dMax = 1 - 1 / (4 * ((dMax : ℝ) + 1) ^ (2 * (dMax + 1)) + 1) := by rfl

/-- Explicit Peierls error bound `ε(p)`. -/
noncomputable def epsilonCutset (dMax : ℕ) (p : ℝ) : ℝ :=
  2 * ((1 - p) / p) / (1 - ((dMax : ℝ) + 1) ^ (2 * (dMax + 1)) * ((1 - p) / p))

/-- Definitional unfolding of `epsilonCutset`. -/
theorem epsilonCutset_def (dMax : ℕ) (p : ℝ) :
    epsilonCutset dMax p =
      2 * ((1 - p) / p) / (1 - ((dMax : ℝ) + 1) ^ (2 * (dMax + 1)) * ((1 - p) / p)) := by rfl

/-- The Peierls threshold `p2Threshold dMax` strictly exceeds `1 / 2`. -/
theorem one_half_lt_p2Threshold (dMax : ℕ) : (1 / 2 : ℝ) < p2Threshold dMax := by
  rw [p2Threshold_def]
  have hpow : (1 : ℝ) ≤ ((dMax : ℝ) + 1) ^ (2 * (dMax + 1)) :=
    one_le_pow₀ (by linarith [show (0 : ℝ) ≤ dMax from Nat.cast_nonneg dMax])
  have hdiv : 1 / (4 * ((dMax : ℝ) + 1) ^ (2 * (dMax + 1)) + 1) ≤ 1 / 5 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- The Peierls threshold `p2Threshold dMax` is strictly less than `1`. -/
theorem p2Threshold_lt_one (dMax : ℕ) : p2Threshold dMax < 1 := by
  rw [p2Threshold_def]; exact sub_lt_self _ (one_div_pos.mpr (by positivity))

private lemma cutset_ratio_lt_one_fourth {dMax : ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioo (p2Threshold dMax) 1) :
    ((dMax : ℝ) + 1) ^ (2 * (dMax + 1)) * ((1 - p) / p) < 1 / 4 := by
  let A : ℝ := ((dMax : ℝ) + 1) ^ (2 * (dMax + 1))
  have hA_pos : 0 < A := by positivity
  have hp_lo : 1 - 1 / (4 * A + 1) < p := by simpa [p2Threshold_def, A] using hp.1
  have hp_pos : 0 < p := lt_trans (by linarith [one_half_lt_p2Threshold dMax]) hp.1
  have h1 := mul_lt_mul_of_pos_left hp_lo (by positivity : (0 : ℝ) < 4 * A + 1)
  have h2 : (4 * A + 1) * (1 - 1 / (4 * A + 1)) = 4 * A := by field_simp; ring
  rw [mul_div_assoc', div_lt_iff₀ hp_pos]; linarith

/-- The Peierls error `epsilonCutset dMax p` is nonnegative for `p ∈ (p2Threshold dMax, 1)`. -/
theorem epsilonCutset_nonneg {dMax : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (p2Threshold dMax) 1) :
    0 ≤ epsilonCutset dMax p := by
  rw [epsilonCutset_def]
  have hp_pos : 0 < p := lt_trans (by linarith [one_half_lt_p2Threshold dMax]) hp.1
  have hq : 0 ≤ (1 - p) / p := div_nonneg (by linarith [hp.2]) hp_pos.le
  have hr := cutset_ratio_lt_one_fourth hp; exact div_nonneg (by positivity) (by linarith)

/-- As `p ↑ 1`, `epsilonCutset dMax p → 0`. -/
theorem tendsto_epsilonCutset (dMax : ℕ) : Tendsto (epsilonCutset dMax) (𝓝[<] 1) (𝓝 0) := by
  let A : ℝ := ((dMax : ℝ) + 1) ^ (2 * (dMax + 1))
  have hq : Tendsto (fun p : ℝ ↦ (1 - p) / p) (𝓝 (1 : ℝ)) (𝓝 0) := by
    simpa [Pi.div_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).div tendsto_id one_ne_zero
  have hdiv : Tendsto (fun p : ℝ ↦ 2 * ((1 - p) / p) / (1 - A * ((1 - p) / p)))
      (𝓝 (1 : ℝ)) (𝓝 0) := by
    simpa only [Pi.div_def, zero_div, mul_zero, sub_zero] using
      (tendsto_const_nhds.mul hq).div ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.mul hq)) (by norm_num : (1 - A * 0 : ℝ) ≠ 0)
  have hfun : epsilonCutset dMax = fun p ↦ 2 * ((1 - p) / p) / (1 - A * ((1 - p) / p)) := by
    ext p; rw [epsilonCutset_def]
  rw [hfun]; exact hdiv.mono_left nhdsWithin_le_nhds

/-- For `dMax ≥ 2` and `p ∈ (p2Threshold dMax, 1)`, the Peierls error satisfies
`((1 + (dMax + 1)^2) + 1) * epsilonCutset dMax p < 1`, matching the threshold needed to rule out
quasilocality of the second-layer Gibbs specification. -/
theorem two_le_dMax_implies_ballTwo_add_one_mul_epsilonCutset_lt_one {dMax : ℕ}
    (hdMax : 2 ≤ dMax) {p : ℝ} (hp : p ∈ Set.Ioo (p2Threshold dMax) 1) :
    ((1 + ((dMax : ℝ) + 1) ^ 2 : ℝ) + 1) * epsilonCutset dMax p < 1 := by
  let A : ℝ := ((dMax : ℝ) + 1) ^ (2 * (dMax + 1))
  have hp_pos : 0 < p := lt_trans (by linarith [one_half_lt_p2Threshold dMax]) hp.1
  have hr : A * ((1 - p) / p) < 1 / 4 := cutset_ratio_lt_one_fourth hp
  have hq_lt : (1 - p) / p < 1 / (4 * A) := by
    rw [lt_div_iff₀ (by positivity : 0 < 4 * A)]; linarith
  have hnum_lt : 2 * ((1 - p) / p) < 2 / (4 * A) :=
    (mul_lt_mul_of_pos_left hq_lt two_pos).trans_eq (by ring)
  have hdenom_ge : (3 / 4 : ℝ) ≤ 1 - A * ((1 - p) / p) := by linarith
  have hnum_nn : 0 ≤ 2 * ((1 - p) / p) :=
    mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hp.2.le) hp_pos.le)
  have heps_lt : epsilonCutset dMax p < 2 / (3 * A) := by
    rw [epsilonCutset_def]
    calc 2 * ((1 - p) / p) / (1 - A * ((1 - p) / p))
        ≤ 2 * ((1 - p) / p) / (3 / 4 : ℝ) :=
          div_le_div_of_nonneg_left hnum_nn (by norm_num) hdenom_ge
      _ < (2 / (4 * A)) / (3 / 4 : ℝ) := div_lt_div_of_pos_right hnum_lt (by norm_num)
      _ = 2 / (3 * A) := by field_simp
  have hk_ge : (3 : ℝ) ≤ (dMax : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ dMax + 1)
  have hpow_ge : 81 * ((dMax : ℝ) + 1) ^ 2 ≤ A := by
    calc 81 * ((dMax : ℝ) + 1) ^ 2 = 3 ^ 4 * ((dMax : ℝ) + 1) ^ 2 := by norm_num
      _ ≤ ((dMax : ℝ) + 1) ^ 4 * ((dMax : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hk_ge 4) (by positivity)
      _ = ((dMax : ℝ) + 1) ^ 6 := by ring
      _ ≤ A := pow_le_pow_right₀ (by linarith) (by omega)
  have hk2 : (9 : ℝ) ≤ ((dMax : ℝ) + 1) ^ 2 := by nlinarith
  calc ((1 + ((dMax : ℝ) + 1) ^ 2 : ℝ) + 1) * epsilonCutset dMax p
      < ((1 + ((dMax : ℝ) + 1) ^ 2 : ℝ) + 1) * (2 / (3 * A)) :=
        mul_lt_mul_of_pos_left heps_lt (by positivity)
    _ ≤ 1 := by rw [← mul_div_assoc]; exact (div_le_one (by positivity)).mpr (by linarith)

private lemma measureReal_biUnion_finset_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (f : ι → Finset α)
    (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion f, g x ≤ ∑ i ∈ s, ∑ x ∈ f i, g x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hsub := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g)
    have hinter : 0 ≤ ∑ x ∈ f a ∩ s.biUnion f, g x := Finset.sum_nonneg fun x _ ↦ hg x
    linarith

private lemma geom_sum_mul_le {r q eps : ℝ} (N : ℕ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hq : 0 ≤ q)
    (heps : q / (1 - r) ≤ eps) : ∑ n ∈ Finset.range N, r ^ n * q ≤ eps := by
  rw [← Finset.sum_mul, geom_sum_eq hr1.ne N]; have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hfrac : (r ^ N - 1) / (r - 1) ≤ 1 / (1 - r) := by
    rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact ((mul_le_mul_of_nonneg_right hfrac hq).trans_eq (by ring)).trans heps

private lemma constrainedFirstLayerMeasure_exists_adapted_le (hG : G.IsTree) [G.LocallyFinite]
    (ρ o : V) (s : Fin 2) {dMax : ℕ} (hdeg_lo : ∀ v, 3 ≤ G.degree v)
    (hdeg_hi : ∀ v, G.degree v ≤ dMax + 1) {p : ℝ} (hp : p ∈ Set.Ioo (p2Threshold dMax) 1)
    (M : ℕ) :
    (constrainedFirstLayerMeasure hG ρ p M).real
        {ω | ∃ Λ : Finset V, IsTypeChangingSubtree hG o s Λ ∧
          cutsetClosure hG o Λ ⊆ hG.ballFinset ρ M ∧ IsAdaptedToCutset hG o s Λ ω} ≤
      epsilonCutset dMax p / 2 := by
  classical
  have hneV : Nonempty V := ⟨ρ⟩; have hdmin : 2 ≤ dMin G := two_le_dMin hdeg_lo
  have hdMax : 2 ≤ dMax := by have := hdeg_lo ρ; have := hdeg_hi ρ; omega
  have hp_oo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [one_half_lt_p2Threshold dMax, hp.1], hp.2⟩
  have hp_co : p ∈ Set.Ico (1 / 2 : ℝ) 1 :=
    ⟨by linarith [one_half_lt_p2Threshold dMax, hp.1], hp.2⟩
  let B := hG.ballFinset ρ M
  let 𝒞 : Finset (Finset V) := B.powerset.filter fun Λ ↦
    IsTypeChangingSubtree hG o s Λ ∧ cutsetClosure hG o Λ ⊆ B
  have hev_eq : {ω : V → Bool | ∃ Λ : Finset V, IsTypeChangingSubtree hG o s Λ ∧
      cutsetClosure hG o Λ ⊆ B ∧ IsAdaptedToCutset hG o s Λ ω} =
      ⋃ Λ ∈ 𝒞, {ω : V → Bool | IsAdaptedToCutset hG o s Λ ω} := by
    ext ω; simp only [𝒞, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨Λ, h1, h2, h3⟩ ↦
      ⟨Λ, ⟨fun _ hv ↦ h2 (subset_cutsetClosure hG o Λ hv), h1, h2⟩, h3⟩,
      fun ⟨Λ, ⟨_, h1, h2⟩, h3⟩ ↦ ⟨Λ, h1, h2, h3⟩⟩
  let N := B.card + 1; let 𝒞n : ℕ → Finset (Finset V) := fun n ↦ 𝒞.filter (PushoutDerives hG o s n)
  have h𝒞_sub : 𝒞 ⊆ (Finset.range N).biUnion 𝒞n := fun Λ hΛ ↦ by
    obtain ⟨_, htype, hcl⟩ := Finset.mem_filter.mp hΛ
    obtain ⟨n, hn⟩ := (lem_pushoutAlgorithm hG o s Λ).mp htype
    have hn_lt : n < N := by
      have := hn.card_ge_steps
      have := Finset.card_le_card (fun _ hv ↦ hcl (subset_cutsetClosure hG o Λ hv)); omega
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn_lt, Finset.mem_filter.mpr ⟨hΛ, hn⟩⟩
  let q : ℝ := (1 - p) / p; let A : ℝ := ((dMax : ℝ) + 1) ^ (2 * (dMax + 1)); let r : ℝ := A * q
  have hq_nonneg : 0 ≤ q := div_nonneg (by linarith [hp.2]) hp_oo.1.le
  have hq_le_one : q ≤ 1 := (div_le_one hp_oo.1).mpr (by linarith [hp_co.1])
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := lt_trans (cutset_ratio_lt_one_fourth hp) (by norm_num)
  have hdeg_ge1 : ∀ v, 1 ≤ G.degree v := fun v ↦ le_trans (by decide) (hdeg_lo v)
  have hn_bound : ∀ n, ∑ Λ ∈ 𝒞n n,
      (constrainedFirstLayerMeasure hG ρ p M).real {ω | IsAdaptedToCutset hG o s Λ ω} ≤
      r ^ n * q := fun n ↦ by
    have hterm : ∀ Λ ∈ 𝒞n n,
        (constrainedFirstLayerMeasure hG ρ p M).real {ω | IsAdaptedToCutset hG o s Λ ω} ≤
        q ^ (n + s.val + 1) := fun Λ hΛ ↦ by
      obtain ⟨hΛ𝒞, hder⟩ := Finset.mem_filter.mp hΛ
      obtain ⟨_, htype, hcl⟩ := Finset.mem_filter.mp hΛ𝒞
      have hrepl := (pushoutDerives_card_and_netReplacements_bounds hG hdeg_ge1 hdeg_hi hder).2
      have hmul : ((n : ℤ) + (s.val : ℤ)) * 1 ≤ ((n : ℤ) + (s.val : ℤ)) * ((dMin G : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      have hrepl_ge : (n + s.val + 1 : ℤ) ≤ netReplacements G o s Λ := by linarith
      have hrepl_nonneg : 0 ≤ netReplacements G o s Λ := by omega
      have htoNat_ge : n + s.val + 1 ≤ (netReplacements G o s Λ).toNat := by omega
      exact (constrainedFirstLayerMeasure_adapted_le hG ρ o s hp_oo M htype hcl
        hrepl_nonneg).trans (pow_le_pow_of_le_one hq_nonneg hq_le_one htoNat_ge)
    have hcard_le : (𝒞n n).card ≤ (dMax + 1) ^ (2 * (n + s.val) * (dMax + 1)) := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard (fun Λ hΛ ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hΛ)).2)
        (finite_pushoutDerives hG o s n hdeg_hi)).trans
        (card_pushoutDerives_le hG o s n hdeg_hi (by omega))
    have hcard_real : ((𝒞n n).card : ℝ) ≤ A ^ (n + s.val) :=
      (by exact_mod_cast hcard_le : ((𝒞n n).card : ℝ) ≤
        ((dMax + 1 : ℝ) ^ (2 * (n + s.val) * (dMax + 1)))).trans_eq (by
          dsimp [A]; rw [← pow_mul, show 2 * (dMax + 1) * (n + s.val) =
            2 * (n + s.val) * (dMax + 1) by ring])
    calc ∑ Λ ∈ 𝒞n n, (constrainedFirstLayerMeasure hG ρ p M).real
          {ω | IsAdaptedToCutset hG o s Λ ω}
        ≤ ∑ _Λ ∈ 𝒞n n, q ^ (n + s.val + 1) := Finset.sum_le_sum hterm
      _ = ((𝒞n n).card : ℝ) * q ^ (n + s.val + 1) := by simp
      _ ≤ A ^ (n + s.val) * q ^ (n + s.val + 1) :=
          mul_le_mul_of_nonneg_right hcard_real (pow_nonneg hq_nonneg _)
      _ = r ^ (n + s.val) * q := by dsimp [r]; rw [mul_pow, pow_succ q, mul_assoc]
      _ ≤ r ^ n * q := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hr_nonneg hr_lt_one.le (by omega)) hq_nonneg
  calc (constrainedFirstLayerMeasure hG ρ p M).real
          {ω | ∃ Λ : Finset V, IsTypeChangingSubtree hG o s Λ ∧
            cutsetClosure hG o Λ ⊆ B ∧ IsAdaptedToCutset hG o s Λ ω}
      = (constrainedFirstLayerMeasure hG ρ p M).real
          (⋃ Λ ∈ 𝒞, {ω : V → Bool | IsAdaptedToCutset hG o s Λ ω}) := by rw [hev_eq]
    _ ≤ ∑ Λ ∈ 𝒞, (constrainedFirstLayerMeasure hG ρ p M).real
          {ω : V → Bool | IsAdaptedToCutset hG o s Λ ω} := measureReal_biUnion_finset_le _ 𝒞 _
    _ ≤ ∑ Λ ∈ (Finset.range N).biUnion 𝒞n, (constrainedFirstLayerMeasure hG ρ p M).real
          {ω : V → Bool | IsAdaptedToCutset hG o s Λ ω} :=
        Finset.sum_le_sum_of_subset_of_nonneg h𝒞_sub fun _ _ _ ↦ ENNReal.toReal_nonneg
    _ ≤ ∑ n ∈ Finset.range N, ∑ Λ ∈ 𝒞n n, (constrainedFirstLayerMeasure hG ρ p M).real
          {ω : V → Bool | IsAdaptedToCutset hG o s Λ ω} :=
        sum_biUnion_le_sum _ _ _ (fun _ ↦ ENNReal.toReal_nonneg)
    _ ≤ ∑ n ∈ Finset.range N, r ^ n * q := Finset.sum_le_sum fun n _ ↦ hn_bound n
    _ ≤ epsilonCutset dMax p / 2 := geom_sum_mul_le N hr_nonneg hr_lt_one hq_nonneg
        (by rw [epsilonCutset_def]; dsimp [A, q, r]; ring_nf; rfl)

private lemma measureReal_wrong_le_of_subset (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    {p eps : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (M : ℕ) {S E₁ E₂ : Set (V → Bool)}
    (hsub : constrainedFirstLayerEvent hG ρ M ∩ S ⊆ E₁ ∪ E₂)
    (h1 : (constrainedFirstLayerMeasure hG ρ p M).real E₁ ≤ eps / 2)
    (h2 : (constrainedFirstLayerMeasure hG ρ p M).real E₂ ≤ eps / 2) :
    (constrainedFirstLayerMeasure hG ρ p M).real S ≤ eps := by
  have hprob := isProbabilityMeasure_constrainedFirstLayerMeasure hG ρ hp M
  have hinter : (constrainedFirstLayerMeasure hG ρ p M).real S =
      (constrainedFirstLayerMeasure hG ρ p M).real (constrainedFirstLayerEvent hG ρ M ∩ S) := by
    rw [measureReal_def, measureReal_def, constrainedFirstLayerMeasure_apply,
      constrainedFirstLayerMeasure_apply, ← Set.inter_assoc, Set.inter_self]
  rw [hinter]
  calc (constrainedFirstLayerMeasure hG ρ p M).real (constrainedFirstLayerEvent hG ρ M ∩ S)
      ≤ (constrainedFirstLayerMeasure hG ρ p M).real (E₁ ∪ E₂) := measureReal_mono hsub
    _ ≤ (constrainedFirstLayerMeasure hG ρ p M).real E₁ +
          (constrainedFirstLayerMeasure hG ρ p M).real E₂ := measureReal_union_le _ _
    _ ≤ eps := by linarith

private lemma exists_adapted_type0_root (hG : G.IsTree) [G.LocallyFinite] {ρ : V} {R : ℕ}
    {ω : V → Bool} (hdeg2 : ∀ v, 2 ≤ G.degree v)
    (hωE : ω ∈ constrainedFirstLayerEvent hG ρ (2 * R + 1)) (hωρ : ω ρ = false) :
    ∃ Λ : Finset V, IsTypeChangingSubtree hG ρ 0 Λ ∧
      cutsetClosure hG ρ Λ ⊆ hG.ballFinset ρ (2 * R + 1) ∧ IsAdaptedToCutset hG ρ 0 Λ ω := by
  obtain ⟨Λ, h1, _, h3, h4⟩ :=
    exists_adapted_cutset_type0 hG hdeg2 (by simp) (by simp) hωE hωρ (fun h ↦ absurd rfl h)
  exact ⟨Λ, h1, h3, h4⟩

/-- Type-1 ball bound: for all `R ≥ 2` and `x ∈ B_2(ρ)`,
`ν_{B_{2R+1}}(σ_x ≠ ω¹_x) ≤ epsilonCutset dMax p`. -/
theorem constrainedFirstLayerMeasure_wrong_type1_le (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) {dMax : ℕ} (hdeg_lo : ∀ v, 3 ≤ G.degree v) (hdeg_hi : ∀ v, G.degree v ≤ dMax + 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (p2Threshold dMax) 1) {R : ℕ} (hR : 2 ≤ R)
    {x : V} (hx : x ∈ hG.ballFinset ρ 2) :
    (constrainedFirstLayerMeasure hG ρ p (2 * R + 1)).real {ω | ω x ≠ groundState1 G ρ x} ≤
      epsilonCutset dMax p := by
  have hp_oo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [one_half_lt_p2Threshold dMax, hp.1], hp.2⟩
  have hdeg2 : ∀ v, 2 ≤ G.degree v := fun v ↦ le_trans (by decide) (hdeg_lo v)
  have hbound_o : ∀ o, (constrainedFirstLayerMeasure hG ρ p (2 * R + 1)).real
      {ω | ∃ Λ : Finset V, IsTypeChangingSubtree hG o 0 Λ ∧
        cutsetClosure hG o Λ ⊆ hG.ballFinset ρ (2 * R + 1) ∧ IsAdaptedToCutset hG o 0 Λ ω} ≤
      epsilonCutset dMax p / 2 := fun o ↦
    constrainedFirstLayerMeasure_exists_adapted_le hG ρ o 0 hdeg_lo hdeg_hi hp (2 * R + 1)
  have hx_dist := mem_ball_iff_dist.mp hx
  have hxB : x ∈ hG.ballFinset ρ (2 * R + 1) := mem_ball_iff_dist.mpr (by omega)
  have hρB : ρ ∈ hG.ballFinset ρ (2 * R + 1) := mem_ball_iff_dist.mpr (by simp)
  refine measureReal_wrong_le_of_subset hG ρ hp_oo (2 * R + 1) ?_ (hbound_o ρ) (hbound_o x)
  rintro ω ⟨hωE, hωx⟩
  rcases (by omega : G.dist ρ x = 0 ∨ G.dist ρ x = 1 ∨ G.dist ρ x = 2) with h0 | h1 | h2
  · obtain rfl := hG.vertexLength_eq_zero_iff.mp (by rw [SimpleGraph.vertexLength_def, h0])
    have hωf : ω x = false := Bool.eq_false_iff.mpr (by simpa using hωx)
    exact Or.inl (exists_adapted_type0_root hG hdeg2 hωE hωf)
  · have hωx_t : ω x = true := Bool.eq_true_of_not_eq_false fun h ↦ hωx (by
      rw [h, (groundState1_apply_eq_false G ρ x).mpr (by rw [h1]; decide)])
    exact Or.inl (exists_adapted_type0_root hG hdeg2 hωE (eq_false_of_isolated_adj hG hωE hxB
      hωx_t (SimpleGraph.dist_eq_one_iff_adj.mp h1).symm hρB))
  · have hxne : x ≠ ρ := by rintro rfl; simp at h2
    have hωx_f : ω x = false := Bool.eq_false_iff.mpr fun h ↦ hωx (by
      rw [h, (groundState1_apply_eq_true G ρ x).mpr (by rw [h2]; decide)])
    let y := hG.treeParent ρ x
    have hdy : G.dist ρ y = 1 := by
      have := dist_child_eq (hG.isChild_treeParent hxne); dsimp only [y]; omega
    have hyB : y ∈ hG.ballFinset ρ (2 * R + 1) := mem_ball_iff_dist.mpr (by rw [hdy]; omega)
    by_cases hωy : ω y = false
    · obtain ⟨Λ, h1', _, h3', h4'⟩ := exists_adapted_cutset_type0 hG hdeg2 (by omega)
        (by rw [h2]; omega) hωE hωx_f (fun _ ↦ hωy)
      exact Or.inr ⟨Λ, h1', h3', h4'⟩
    · exact Or.inl (exists_adapted_type0_root hG hdeg2 hωE (eq_false_of_isolated_adj hG hωE hyB
        (Bool.eq_true_of_not_eq_false hωy) (SimpleGraph.dist_eq_one_iff_adj.mp hdy).symm hρB))

private lemma adapted_type0_or_type1_of_dist_one (hG : G.IsTree) [G.LocallyFinite] {ρ z : V}
    {R : ℕ} {ω : V → Bool} (hdeg2 : ∀ v, 2 ≤ G.degree v) (hR : 2 ≤ R)
    (hωE : ω ∈ constrainedFirstLayerEvent hG ρ (2 * R)) (hdz : G.dist ρ z = 1)
    (hωz : ω z = false) :
    (∃ Λ : Finset V, IsTypeChangingSubtree hG ρ 1 Λ ∧
        cutsetClosure hG ρ Λ ⊆ hG.ballFinset ρ (2 * R) ∧ IsAdaptedToCutset hG ρ 1 Λ ω) ∨
    (∃ Λ : Finset V, IsTypeChangingSubtree hG z 0 Λ ∧
        cutsetClosure hG z Λ ⊆ hG.ballFinset ρ (2 * R) ∧ IsAdaptedToCutset hG z 0 Λ ω) := by
  by_cases hωρ : ω ρ = false
  · have hpar_eq : hG.treeParent ρ z = ρ := hG.isAncestor_treeParent_of_isChild
      (hG.isChild_iff_adj_and_dist_eq.mpr ⟨SimpleGraph.dist_eq_one_iff_adj.mp hdz, by simp [hdz]⟩)
    obtain ⟨Λ, h1', _, h3', h4'⟩ := exists_adapted_cutset_type0 hG hdeg2 (by rw [hdz]; omega)
      (by rw [hdz]; omega) hωE hωz (fun _ ↦ by rwa [hpar_eq])
    exact Or.inr ⟨Λ, h1', h3', h4'⟩
  · obtain ⟨Λ, h1', h3', h4'⟩ :=
      exists_adapted_cutset_type1 hG hdeg2 (by omega) hωE (Bool.eq_true_of_not_eq_false hωρ)
    exact Or.inl ⟨Λ, h1', h3', h4'⟩

/-- Type-0 ball bound: for all `R ≥ 2` and `x ∈ B_2(ρ)`,
`ν_{B_{2R}}(σ_x ≠ ω⁰_x) ≤ epsilonCutset dMax p`. -/
theorem constrainedFirstLayerMeasure_wrong_type0_le (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) {dMax : ℕ} (hdeg_lo : ∀ v, 3 ≤ G.degree v) (hdeg_hi : ∀ v, G.degree v ≤ dMax + 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (p2Threshold dMax) 1) {R : ℕ} (hR : 2 ≤ R)
    {x : V} (hx : x ∈ hG.ballFinset ρ 2) :
    (constrainedFirstLayerMeasure hG ρ p (2 * R)).real {ω | ω x ≠ groundState0 G ρ x} ≤
      epsilonCutset dMax p := by
  have hp_oo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [one_half_lt_p2Threshold dMax, hp.1], hp.2⟩
  have hdeg2 : ∀ v, 2 ≤ G.degree v := fun v ↦ le_trans (by decide) (hdeg_lo v)
  have hbound1 := constrainedFirstLayerMeasure_exists_adapted_le hG ρ ρ 1 hdeg_lo hdeg_hi hp (2 * R)
  have hbound0 : ∀ o, (constrainedFirstLayerMeasure hG ρ p (2 * R)).real
      {ω | ∃ Λ : Finset V, IsTypeChangingSubtree hG o 0 Λ ∧
        cutsetClosure hG o Λ ⊆ hG.ballFinset ρ (2 * R) ∧ IsAdaptedToCutset hG o 0 Λ ω} ≤
      epsilonCutset dMax p / 2 := fun o ↦
    constrainedFirstLayerMeasure_exists_adapted_le hG ρ o 0 hdeg_lo hdeg_hi hp (2 * R)
  have hx_dist := mem_ball_iff_dist.mp hx
  have hxB : x ∈ hG.ballFinset ρ (2 * R) := mem_ball_iff_dist.mpr (by omega)
  let p_or_x := if G.dist ρ x = 2 then hG.treeParent ρ x else x
  refine measureReal_wrong_le_of_subset hG ρ hp_oo (2 * R) ?_ hbound1 (hbound0 p_or_x)
  rintro ω ⟨hωE, hωx⟩
  rcases (by omega : G.dist ρ x = 0 ∨ G.dist ρ x = 1 ∨ G.dist ρ x = 2) with h0 | h1 | h2
  · obtain rfl := hG.vertexLength_eq_zero_iff.mp (by rw [SimpleGraph.vertexLength_def, h0])
    obtain ⟨Λ, h1', h3', h4'⟩ := exists_adapted_cutset_type1 hG hdeg2 (by omega) hωE
      (Bool.eq_true_of_not_eq_false (by simpa using hωx))
    exact Or.inl ⟨Λ, h1', h3', h4'⟩
  · rw [show p_or_x = x by simp [p_or_x, h1]]
    have hωx_f : ω x = false := Bool.eq_false_iff.mpr fun h ↦ hωx (by
      rw [h, (groundState0_apply_eq_true G ρ x).mpr (by rw [h1]; decide)])
    exact adapted_type0_or_type1_of_dist_one hG hdeg2 hR hωE h1 hωx_f
  · rw [show p_or_x = hG.treeParent ρ x by simp [p_or_x, h2]]
    have hxne : x ≠ ρ := by rintro rfl; simp at h2
    have hωx_t : ω x = true := Bool.eq_true_of_not_eq_false fun h ↦ hωx (by
      rw [h, (groundState0_apply_eq_false G ρ x).mpr (by rw [h2]; decide)])
    let y := hG.treeParent ρ x; have hy_child := hG.isChild_treeParent hxne
    have hdy : G.dist ρ y = 1 := by have := dist_child_eq hy_child; dsimp only [y]; omega
    have hyB : y ∈ hG.ballFinset ρ (2 * R) := mem_ball_iff_dist.mpr (by rw [hdy]; omega)
    exact adapted_type0_or_type1_of_dist_one hG hdeg2 hR hωE hdy
      (eq_false_of_isolated_adj hG hωE hxB hωx_t hy_child.adj.symm hyB)

/-- For any bounded tree with degrees in `[3, dMax + 1]` and `p ∈ (p2Threshold dMax, 1)`, every
`x ∈ B_2(ρ)` and `R ≥ 2` satisfies both the type-0 bound `ν_{B_{2R}}(σ_x ≠ ω⁰_x) ≤ ε(p)` and the
type-1 bound `ν_{B_{2R+1}}(σ_x ≠ ω¹_x) ≤ ε(p)`. -/
theorem prop_wrong_occupied_site (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {dMax : ℕ}
    (hdeg_lo : ∀ v, 3 ≤ G.degree v) (hdeg_hi : ∀ v, G.degree v ≤ dMax + 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (p2Threshold dMax) 1) :
    (∀ R ≥ 2, ∀ x ∈ hG.ballFinset ρ 2,
      (constrainedFirstLayerMeasure hG ρ p (2 * R)).real {ω | ω x ≠ groundState0 G ρ x} ≤
        epsilonCutset dMax p) ∧
    (∀ R ≥ 2, ∀ x ∈ hG.ballFinset ρ 2,
      (constrainedFirstLayerMeasure hG ρ p (2 * R + 1)).real {ω | ω x ≠ groundState1 G ρ x} ≤
        epsilonCutset dMax p) :=
  ⟨fun _ hR _ hx ↦ constrainedFirstLayerMeasure_wrong_type0_le hG ρ hdeg_lo hdeg_hi hp hR hx,
    fun _ hR _ hx ↦ constrainedFirstLayerMeasure_wrong_type1_le hG ρ hdeg_lo hdeg_hi hp hR hx⟩

/-- Supremum form of the wrong-occupied-site estimate: for every `x ∈ B_2(ρ)`, both suprema over
`R ≥ 2` of the deviation probabilities from `ω⁰` and `ω¹` are bounded by `epsilonCutset dMax p`.
-/
theorem prop_wrong_occupied_site_sSup (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {dMax : ℕ}
    (hdeg_lo : ∀ v, 3 ≤ G.degree v) (hdeg_hi : ∀ v, G.degree v ≤ dMax + 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (p2Threshold dMax) 1) {x : V} (hx : x ∈ hG.ballFinset ρ 2) :
    sSup {r : ℝ | ∃ R ≥ 2,
        r = (constrainedFirstLayerMeasure hG ρ p (2 * R)).real {ω | ω x ≠ groundState0 G ρ x}} ≤
      epsilonCutset dMax p ∧
    sSup {r : ℝ | ∃ R ≥ 2,
        r = (constrainedFirstLayerMeasure hG ρ p (2 * R + 1)).real
          {ω | ω x ≠ groundState1 G ρ x}} ≤
      epsilonCutset dMax p := by
  refine ⟨csSup_le ⟨_, 2, le_rfl, rfl⟩ ?_, csSup_le ⟨_, 2, le_rfl, rfl⟩ ?_⟩
  · rintro _ ⟨R, hR, rfl⟩
    exact constrainedFirstLayerMeasure_wrong_type0_le hG ρ hdeg_lo hdeg_hi hp hR hx
  · rintro _ ⟨R, hR, rfl⟩
    exact constrainedFirstLayerMeasure_wrong_type1_le hG ρ hdeg_lo hdeg_hi hp hR hx

end PeierlsAndProposition1

end Papers.arxiv_2304_03102

end
