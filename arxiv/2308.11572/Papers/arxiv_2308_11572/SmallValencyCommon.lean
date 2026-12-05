module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.SquareGrid
public import Papers.arxiv_2308_11572.Prelims

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Shared Structural Lemmas for Small Valencies (`arXiv:2308.11572v1`)

Reusable combinatorial and graph-theoretic lemmas supporting the classification of small-valency
Neumaier Cayley graphs (`k = 2, ..., 10`) in Mojtaba Jazaeri, "Neumaier Cayley graphs"
(`arXiv:2308.11572v1`, Section 4.3), proved in Lean with standard Lean axioms.

## Main declarations

- **Handshaking and clique-neighborhood parity**:
  `Papers.«arxiv-2308.11572».two_dvd_mul_of_isRegularOfDegree`,
  `Papers.«arxiv-2308.11572».six_dvd_mul_of_isEdgeRegularWith`,
  `Papers.«arxiv-2308.11572».two_dvd_sdiff_mul_l_of_isNeumaierWith`.
- **Complement-clique obstruction**:
  `Papers.«arxiv-2308.11572».l_eq_of_compl_clique_of_isNeumaierWith`.
- **Graph characterizations**:
  `Papers.«arxiv-2308.11572».iso_completeEquipartiteGraph_of_isEdgeRegularWith`,
  `Papers.«arxiv-2308.11572».iso_squareGridGraph_of_isNeumaierWith`.

## Source correspondence

From `Neumaier_Cayley_graphs-22-08-2023.tex` (`arXiv:2308.11572v1`,
Section 4.3, lines 306–377):
- Parity, triangle, and nexus-one clique-neighborhood divisibilities (`2 ∣ n * k`,
  `6 ∣ n * k * l`, `2 ∣ (k + 1 - c) * l`): `two_dvd_mul_of_isRegularOfDegree`,
  `six_dvd_mul_of_isEdgeRegularWith`, `two_dvd_sdiff_mul_l_of_isNeumaierWith`.
- Complement-clique parameter identity (`l = (a - 1) + (k - c)` when `n - c - 1 = k - a`):
  `l_eq_of_compl_clique_of_isNeumaierWith`.
- Uniqueness of complete equipartite graphs `K_{t,...,t}` and lattice graphs `L_2(m)`:
  `iso_completeEquipartiteGraph_of_isEdgeRegularWith`, `iso_squareGridGraph_of_isNeumaierWith`.
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

/-! ### 1. Edge, Triangle, and Clique-Neighborhood Handshaking -/

section Handshaking

/-- In any finite `k`-regular graph on `n` vertices, `2 ∣ n * k`. -/
theorem two_dvd_mul_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hcard : Fintype.card V = n)
    (hreg : G.IsRegularOfDegree k) : 2 ∣ n * k := by
  have hhs := G.sum_degrees_eq_twice_card_edges
  simp_rw [hreg.degree_eq, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hhs
  exact ⟨G.edgeFinset.card, hhs⟩

private def triVec {V : Type*} (s : V × V × V) : Fin 3 → V
  | 0 => s.1 | 1 => s.2.1 | 2 => s.2.2

private lemma strictMono_triVec {V : Type*} [Preorder V] {s : V × V × V}
    (h1 : s.1 < s.2.1) (h2 : s.2.1 < s.2.2) : StrictMono (triVec s) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [triVec, lt_trans h1 h2]

private lemma six_dvd_mul_of_isEdgeRegularWith_linearOrder {V : Type*} [Fintype V]
    [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k l : ℕ}
    (hG : G.IsEdgeRegularWith n k l) : 6 ∣ n * k * l := by
  let P : Finset (V × V × V) :=
    Finset.univ.filter fun t ↦ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2
  let E : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
  let T : Finset (V × V × V) := Finset.univ.filter fun s ↦
    s.1 < s.2.1 ∧ s.2.1 < s.2.2 ∧ G.Adj s.1 s.2.1 ∧ G.Adj s.2.1 s.2.2 ∧ G.Adj s.1 s.2.2
  have hE : E.card = n * k := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E)
      (t := (Finset.univ : Finset V)) fun _ _ ↦ Finset.mem_univ _
    have hcongr : ∑ v : V, (E.filter fun p ↦ p.1 = v).card = ∑ _v : V, k := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [← hG.card_neighborFinset_eq v]
      refine Finset.card_bij (fun p _ ↦ p.2)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, E, Finset.mem_univ, true_and] at hp
          rw [mem_neighborFinset, ← hp.2]; exact hp.1)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq)
        (fun w hw ↦ ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_neighborFinset G v w).mp hw⟩, rfl⟩, rfl⟩)
    rw [hfib, hcongr, Finset.sum_const, Finset.card_univ, hG.card_eq, smul_eq_mul]
  have hP : P.card = n * k * l := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V ↦ (t.1, t.2.1))
      (s := P) (t := E) fun t ht ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, P, E] at ht ⊢; exact ⟨Finset.mem_univ _, ht.2.1⟩
    have hcongr : ∑ p ∈ E, (P.filter fun t ↦ (t.1, t.2.1) = p).card = ∑ _p ∈ E, l := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp; rw [← hG.card_neighborFinset_inter_eq hp.2]
      refine Finset.card_bij (fun t _ ↦ t.2.2) (fun t ht ↦ by
        simp only [Finset.mem_filter, P] at ht
        rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset,
          ← congrArg Prod.fst ht.2, ← congrArg Prod.snd ht.2]; exact ⟨ht.1.2.2.2, ht.1.2.2.1⟩)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          simp only [Finset.mem_filter] at ht₁ ht₂
          exact Prod.ext ((congrArg Prod.fst ht₁.2).trans (congrArg Prod.fst ht₂.2).symm)
            (Prod.ext ((congrArg Prod.snd ht₁.2).trans (congrArg Prod.snd ht₂.2).symm) heq))
        (fun c hc ↦ by
          rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hc
          exact ⟨(p.1, p.2, c), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hp.2, hc.2, hc.1⟩, rfl⟩, rfl⟩)
    rw [hfib, hcongr, Finset.sum_const, smul_eq_mul, hE]
  have hT_adj : ∀ {s : V × V × V}, s ∈ T → ∀ {i j : Fin 3}, i ≠ j →
      G.Adj (triVec s i) (triVec s j) := fun {s} hs i j hij ↦ by
    rw [Finset.mem_filter] at hs; rcases hs with ⟨_, _, _, h12, h23, h13⟩
    fin_cases i <;> fin_cases j <;> simp_all [triVec, G.adj_comm]
  let f : T × Equiv.Perm (Fin 3) → P := fun ⟨⟨s, hs⟩, σ⟩ ↦
    ⟨(triVec s (σ 0), triVec s (σ 1), triVec s (σ 2)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hT_adj hs (σ.injective.ne (by decide)), hT_adj hs (σ.injective.ne (by decide)),
      hT_adj hs (σ.injective.ne (by decide))⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨⟨s₁, hs₁⟩, σ₁⟩ ⟨⟨s₂, hs₂⟩, σ₂⟩ hfeq ↦ ?_, fun ⟨⟨a, b, c⟩, hp⟩ ↦ ?_⟩
    · have hval := congrArg Subtype.val hfeq
      have happ : ∀ i : Fin 3, triVec s₁ (σ₁ i) = triVec s₂ (σ₂ i) := fun i ↦ by
        fin_cases i <;> [exact congrArg Prod.fst hval;
          exact congrArg (Prod.fst ∘ Prod.snd) hval; exact congrArg (Prod.snd ∘ Prod.snd) hval]
      let τ : Equiv.Perm (Fin 3) := σ₁.symm.trans σ₂
      have hvec : ∀ j : Fin 3, triVec s₁ j = triVec s₂ (τ j) :=
        fun j ↦ by simpa [τ] using happ (σ₁.symm j)
      rw [Finset.mem_filter] at hs₁ hs₂
      have hτ : StrictMono τ := fun i j hij ↦ (strictMono_triVec hs₂.2.1 hs₂.2.2.1).lt_iff_lt.mp
        (by rw [← hvec, ← hvec]; exact strictMono_triVec hs₁.2.1 hs₁.2.2.1 hij)
      have h01 := hτ (by decide : (0 : Fin 3) < 1)
      have h12 := hτ (by decide : (1 : Fin 3) < 2)
      have h2lt := (τ 2).isLt; have hτ1 : τ = 1 := by ext i; fin_cases i <;> simp <;> omega
      have hs_eq : s₁ = s₂ := by
        have hv0 := hvec 0; have hv1 := hvec 1; have hv2 := hvec 2
        rw [hτ1] at hv0 hv1 hv2; exact Prod.ext hv0 (Prod.ext hv1 hv2)
      have hσ_eq : σ₁ = σ₂ := Equiv.ext fun i ↦ by
        have hi : τ (σ₁ i) = σ₁ i := by rw [hτ1]; rfl
        simpa [τ] using hi.symm
      subst hs_eq hσ_eq; rfl
    · rw [Finset.mem_filter] at hp; dsimp only at hp; rcases hp with ⟨_, hab, hbc, hac⟩
      let mk : ∀ {x y z : V}, x < y → y < z → G.Adj x y → G.Adj y z → G.Adj x z → T :=
        fun {x y z} hx hy h1 h2 h3 ↦ ⟨(x, y, z), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hx, hy, h1, h2, h3⟩⟩
      let p12 := Equiv.swap (1 : Fin 3) 2; let p01 := Equiv.swap (0 : Fin 3) 1
      let p02 := Equiv.swap (0 : Fin 3) 2; let p012 := p01.trans p02; let p021 := p02.trans p01
      have hp12 : p12 0 = 0 ∧ p12 1 = 2 ∧ p12 2 = 1 := by decide
      have hp01 : p01 0 = 1 ∧ p01 1 = 0 ∧ p01 2 = 2 := by decide
      have hp02 : p02 0 = 2 ∧ p02 1 = 1 ∧ p02 2 = 0 := by decide
      have hp012 : p012 0 = 1 ∧ p012 1 = 2 ∧ p012 2 = 0 := by decide
      have hp021 : p021 0 = 2 ∧ p021 1 = 0 ∧ p021 2 = 1 := by decide
      rcases lt_or_gt_of_ne hab.ne with h1 | h1 <;> rcases lt_or_gt_of_ne hbc.ne with h2 | h2 <;>
        rcases lt_or_gt_of_ne hac.ne with h3 | h3
      · exact ⟨(mk h1 h2 hab hbc hac, 1), rfl⟩
      · exact (lt_asymm (h1.trans h2) h3).elim
      · exact ⟨(mk h3 h2 hac hbc.symm hab, p12), by simp [f, triVec, mk, hp12]⟩
      · exact ⟨(mk h3 h1 hac.symm hab hbc.symm, p012), by simp [f, triVec, mk, hp012]⟩
      · exact ⟨(mk h1 h3 hab.symm hac hbc, p01), by simp [f, triVec, mk, hp01]⟩
      · exact ⟨(mk h2 h3 hbc hac.symm hab.symm, p021), by simp [f, triVec, mk, hp021]⟩
      · exact (lt_asymm (h2.trans h1) h3).elim
      · exact ⟨(mk h2 h1 hbc.symm hab.symm hac.symm, p02), by simp [f, triVec, mk, hp02]⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hP, Fintype.card_perm,
    Fintype.card_fin, show Nat.factorial 3 = 6 by decide] at hcard
  exact ⟨T.card, by simpa [mul_comm] using hcard.symm⟩

/-- In any finite `(n, k, l)`-edge-regular graph, `6 ∣ n * k * l`. -/
theorem six_dvd_mul_of_isEdgeRegularWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k l : ℕ} (hG : G.IsEdgeRegularWith n k l) : 6 ∣ n * k * l := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hG.card_eq
  let φ : SimpleGraph.comap e.symm G ≃g G := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  exact six_dvd_mul_of_isEdgeRegularWith_linearOrder (φ.isEdgeRegularWith_iff.mpr hG)

/-- In any Neumaier graph with parameters `(n, k, l; 1, c)`, the induced subgraph on `N(v₀) \ C`
for any vertex `v₀` of a regular `(c, 1)`-clique `C` is `l`-regular on `k + 1 - c` vertices, so
`2 ∣ (k + 1 - c) * l`. -/
theorem two_dvd_sdiff_mul_l_of_isNeumaierWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k l c : ℕ} (hN : IsNeumaierWith G n k l 1 c) :
    2 ∣ (k + 1 - c) * l := by
  classical
  obtain ⟨C, hC⟩ := hN.exists_regularClique
  obtain ⟨v₀, hv₀⟩ := hC.nonempty
  let B : Finset V := G.neighborFinset v₀ \ C
  have hB_card : B.card = k + 1 - c := by
    have hs := hC.card_neighborFinset_sdiff_eq hN.isEdgeRegularWith hv₀
    have hck := hN.c_le_k; have hcp := hN.c_pos
    dsimp only [B]; omega
  have hB_reg : (G.induce (B : Set V)).IsRegularOfDegree l := fun u ↦ by
    have hu := Finset.mem_sdiff.mp u.2
    have huv₀ : G.Adj v₀ u.1 := (mem_neighborFinset G v₀ u.1).mp hu.1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hC.card_neighborFinset_inter_eq hu.2)
    have hv₀_mem : v₀ ∈ G.neighborFinset u.1 ∩ C :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G u.1 v₀).mpr huv₀.symm, hv₀⟩
    have hw_eq : w = v₀ := by rw [hw, Finset.mem_singleton] at hv₀_mem; exact hv₀_mem.symm
    have hinterC : G.neighborFinset u.1 ∩ C = {v₀} := hw_eq ▸ hw
    have heq : G.neighborFinset u.1 ∩ B = G.neighborFinset v₀ ∩ G.neighborFinset u.1 := by
      ext z; simp only [B, Finset.mem_inter, Finset.mem_sdiff, mem_neighborFinset]
      refine ⟨fun ⟨huz, hvz, _⟩ ↦ ⟨hvz, huz⟩, fun ⟨hvz, huz⟩ ↦ ⟨huz, hvz, fun hzC ↦ ?_⟩⟩
      have hzv₀ : z ∈ ({v₀} : Finset V) :=
        hinterC ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G u.1 z).mpr huz, hzC⟩
      rw [Finset.mem_singleton] at hzv₀
      exact hvz.ne hzv₀.symm
    have hdeg_eq : (G.induce (B : Set V)).degree u = (G.neighborFinset u.1 ∩ B).card := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun z _ ↦ z.1)
        (fun z hz ↦ by
          rw [mem_neighborFinset, induce_adj] at hz
          exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u.1 z.1).mpr hz, z.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ by
          rw [Finset.mem_inter, mem_neighborFinset] at hz
          exact ⟨⟨z, hz.2⟩, (mem_neighborFinset _ u ⟨z, hz.2⟩).mpr hz.1, rfl⟩)
    rw [hdeg_eq, heq, hN.isEdgeRegularWith.card_neighborFinset_inter_eq huv₀]
  exact two_dvd_mul_of_isRegularOfDegree (by simpa using hB_card) hB_reg

end Handshaking

/-! ### 2. Complement-Clique Obstruction -/

section ComplementCliqueObstruction

/-- If `G` is a Neumaier graph with parameters `(n, k, l; a, c)` satisfying `n - c - 1 = k - a`,
then `l = (a - 1) + (k - c)`. -/
theorem l_eq_of_compl_clique_of_isNeumaierWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k l a c : ℕ}
    (hN : IsNeumaierWith G n k l a c) (hnc : n - c - 1 = k - a) : l = (a - 1) + (k - c) := by
  obtain ⟨C, hC⟩ := hN.exists_regularClique
  obtain ⟨v, hvC⟩ := hC.exists_notMem_of_ne_top hN.ne_top
  have ha_pos := hN.a_pos; have hc_pos := hN.c_pos; have hck := hN.c_le_k; have hcn := hN.c_lt_n
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hC.card_neighborFinset_inter_eq hvC]; exact ha_pos)
  rw [Finset.mem_inter, mem_neighborFinset] at hu
  have huv : G.Adj u v := hu.1.symm; have huC : u ∈ C := hu.2
  have hv_sdiff_card : (G.neighborFinset v \ C).card = k - a := by
    have hadd := Finset.card_inter_add_card_sdiff (G.neighborFinset v) C
    rw [hC.card_neighborFinset_inter_eq hvC, hN.isEdgeRegularWith.card_neighborFinset_eq v] at hadd
    omega
  have heq_v : G.neighborFinset v \ C = (Finset.univ \ C).erase v := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ by
      rw [Finset.mem_sdiff, mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.1.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw.2⟩⟩) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩),
      hC.card_univ_sdiff_eq hN.isEdgeRegularWith, hv_sdiff_card, hnc]
  have hsplit : G.neighborFinset u ∩ G.neighborFinset v =
      (G.neighborFinset v ∩ C).erase u ∪ (G.neighborFinset u \ C).erase v := by
    ext w; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff,
      mem_neighborFinset]
    refine ⟨fun ⟨huw, hvw⟩ ↦ ?_, ?_⟩
    · by_cases hwC : w ∈ C <;>
        [exact Or.inl ⟨huw.ne.symm, hvw, hwC⟩; exact Or.inr ⟨hvw.ne.symm, huw, hwC⟩]
    · rintro (⟨hwu, hvw, hwC⟩ | ⟨hwv, huw, hwC⟩)
      · exact ⟨hC.isClique huC hwC hwu.symm, hvw⟩
      · have hm : w ∈ G.neighborFinset v \ C := heq_v.symm ▸ Finset.mem_erase.mpr
          ⟨hwv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩⟩
        rw [Finset.mem_sdiff, mem_neighborFinset] at hm; exact ⟨huw, hm.1⟩
  have hdis : Disjoint ((G.neighborFinset v ∩ C).erase u) ((G.neighborFinset u \ C).erase v) :=
    Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw₂).2).2
      (Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).2
  have hl : l = (G.neighborFinset u ∩ G.neighborFinset v).card :=
    (hN.isEdgeRegularWith.card_neighborFinset_inter_eq huv).symm
  rw [hl, hsplit, Finset.card_union_of_disjoint hdis,
    Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset G v u).mpr hu.1, huC⟩),
    Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G u v).mpr huv, hvC⟩),
    hC.card_neighborFinset_inter_eq hvC, hC.card_neighborFinset_sdiff_eq hN.isEdgeRegularWith huC]
  omega

end ComplementCliqueObstruction

/-! ### 3. Uniqueness of Complete Equipartite and Lattice Graphs -/

section EquipartiteAndGrid

/-- An `(r * t, (r - 1) * t, (r - 2) * t)`-edge-regular graph with `2 ≤ r` and `1 ≤ t` is
complete multipartite, strongly regular with parameters
`(r * t, (r - 1) * t, (r - 2) * t, (r - 1) * t)`, and isomorphic to `completeEquipartiteGraph r t`.
-/
theorem iso_completeEquipartiteGraph_of_isEdgeRegularWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r t : ℕ}
    (hG : G.IsEdgeRegularWith (r * t) ((r - 1) * t) ((r - 2) * t)) (hr : 2 ≤ r) (ht : 1 ≤ t) :
    G.IsCompleteMultipartite ∧ G.IsSRGWith (r * t) ((r - 1) * t) ((r - 2) * t) ((r - 1) * t) ∧
      Nonempty (G ≃g completeEquipartiteGraph r t) := by
  classical
  have hadj_cov : ∀ u v : V, G.Adj u v →
      (G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u =
        (Finset.univ.erase u).erase v := fun u v huv ↦ by
    have hsub : (G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u ⊆
        (Finset.univ.erase u).erase v := fun w hw ↦ by
      simp only [Finset.mem_union, Finset.mem_erase, mem_neighborFinset] at hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩⟩
      · rcases hw with ⟨hwv, _⟩ | ⟨_, hvw⟩ <;> [exact hwv; exact hvw.ne.symm]
      · rcases hw with ⟨_, huw⟩ | ⟨hwu, _⟩ <;> [exact huw.ne.symm; exact hwu]
    have hinter_eq : (G.neighborFinset u).erase v ∩ (G.neighborFinset v).erase u =
        G.neighborFinset u ∩ G.neighborFinset v := by
      ext w; simp only [Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
      exact ⟨fun ⟨⟨_, huw⟩, ⟨_, hvw⟩⟩ ↦ ⟨huw, hvw⟩,
        fun ⟨huw, hvw⟩ ↦ ⟨⟨hvw.ne.symm, huw⟩, ⟨huw.ne.symm, hvw⟩⟩⟩
    have hcu := Finset.card_union_add_card_inter
      ((G.neighborFinset u).erase v) ((G.neighborFinset v).erase u)
    rw [hinter_eq, hG.card_neighborFinset_inter_eq huv,
      Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr huv),
      Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr huv.symm),
      hG.card_neighborFinset_eq u, hG.card_neighborFinset_eq v] at hcu
    have h1rt : 1 ≤ (r - 1) * t := Nat.mul_pos (by omega) ht
    have hr_mul : 2 * ((r - 1) * t) = (r - 2) * t + r * t := by
      have h1 : (r - 1) * t + (r - 1) * t = 2 * ((r - 1) * t) := by ring
      have h2 : (r - 1) + (r - 1) = (r - 2) + r := by omega
      rw [← h1, ← Nat.add_mul, h2, Nat.add_mul]
    have huniv : ((Finset.univ.erase u).erase v).card = r * t - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hG.card_eq]; omega
    refine Finset.eq_of_subset_of_card_le hsub ?_; omega
  have hcm : G.IsCompleteMultipartite := ⟨fun x y z hxy hyz hxz ↦ by
    have hy_mem : y ∈ (Finset.univ.erase x).erase z := Finset.mem_erase.mpr
      ⟨fun h ↦ hxy (h ▸ hxz), Finset.mem_erase.mpr ⟨fun h ↦ hyz (h ▸ hxz), Finset.mem_univ y⟩⟩
    rw [← hadj_cov x z hxz, Finset.mem_union, Finset.mem_erase, Finset.mem_erase,
      mem_neighborFinset, mem_neighborFinset] at hy_mem
    rcases hy_mem with ⟨_, hxy'⟩ | ⟨_, hzy'⟩ <;> [exact hxy hxy'; exact hyz hzy'.symm]⟩
  have hSRG : G.IsSRGWith (r * t) ((r - 1) * t) ((r - 2) * t) ((r - 1) * t) :=
    hG.isSRGWith_iff.mpr fun u v _ hna ↦ by
      have hnbr : G.neighborFinset u = G.neighborFinset v := by
        ext w; simp only [mem_neighborFinset]
        exact ⟨fun huw ↦ by_contra fun hvw ↦ hcm.trans u v w hna hvw huw,
          fun hvw ↦ by_contra fun huw ↦ hcm.trans v u w (fun h ↦ hna h.symm) huw hvw⟩
      rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors, hnbr, Finset.inter_self,
        hG.card_neighborFinset_eq v]
  let part (u : V) : Finset V := Finset.univ.filter fun w ↦ ¬ G.Adj u w
  have hpart_mem : ∀ u w : V, w ∈ part u ↔ ¬ G.Adj u w := fun u w ↦ by simp [part]
  have hpart_eq : ∀ {u v : V}, ¬ G.Adj u v → part u = part v := fun {u v} huv ↦ by
    ext w; simp only [hpart_mem]
    exact ⟨fun hnuw hvw ↦ (hcm.trans v u w (fun h ↦ huv h.symm) hnuw) hvw,
      fun hnvw huw ↦ (hcm.trans u v w huv hnvw) huw⟩
  have hpart_card : ∀ u : V, (part u).card = t := fun u ↦ by
    have hsdiff : part u = Finset.univ \ G.neighborFinset u := by
      ext w; simp [part, mem_neighborFinset]
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hG.card_eq,
      hG.card_neighborFinset_eq u]
    have hsub : (r - 1) * t + t = r * t := by rw [← Nat.add_one_mul, show r - 1 + 1 = r by omega]
    omega
  let parts : Finset (Finset V) := Finset.univ.image part
  have hparts_disj : (parts : Set (Finset V)).PairwiseDisjoint id := fun P₁ h₁ P₂ h₂ hne ↦ by
    rw [Finset.mem_coe, Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨u₁, _, rfl⟩; rcases h₂ with ⟨u₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
    change w ∈ part u₁ at hw₁; change w ∈ part u₂ at hw₂; rw [hpart_mem] at hw₁ hw₂
    exact (hpart_eq hw₁).trans (hpart_eq hw₂).symm
  have hparts_cov : parts.biUnion id = Finset.univ := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, id_eq, iff_true]
    exact ⟨part u, Finset.mem_image_of_mem part (Finset.mem_univ u),
      (hpart_mem u u).mpr (G.loopless.irrefl u)⟩
  have hparts_card : parts.card = r := by
    have hbi := Finset.card_biUnion (s := parts) (t := id) hparts_disj
    rw [hparts_cov, Finset.card_univ, hG.card_eq] at hbi
    have hc : ∑ P ∈ parts, (id P).card = ∑ _P ∈ parts, t := Finset.sum_congr rfl fun P hP ↦ by
      rcases Finset.mem_image.mp hP with ⟨u, _, rfl⟩; exact hpart_card u
    rw [hc, Finset.sum_const, smul_eq_mul] at hbi; exact Nat.eq_of_mul_eq_mul_right ht hbi.symm
  let eParts : parts ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hparts_card])
  have hP_card : ∀ i : Fin r, (eParts.symm i).1.card = t := fun i ↦ by
    rcases Finset.mem_image.mp (eParts.symm i).2 with ⟨u, _, hu⟩; rw [← hu, hpart_card u]
  let eMem (i : Fin r) : (eParts.symm i).1 ≃ Fin t := Fintype.equivFinOfCardEq (by simp [hP_card i])
  let toV : Fin r × Fin t → V := fun (i, j) ↦ ((eMem i).symm j).1
  have hinj : Function.Injective toV := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ by
    have hi : i₁ = i₂ := by_contra fun hne ↦ by
      have hm₁ : toV (i₁, j₁) ∈ id (eParts.symm i₁).1 := ((eMem i₁).symm j₁).2
      have hm₂ : toV (i₂, j₂) ∈ id (eParts.symm i₂).1 := ((eMem i₂).symm j₂).2
      exact Finset.disjoint_left.mp (hparts_disj (eParts.symm i₁).2 (eParts.symm i₂).2
        (fun h ↦ hne (eParts.symm.injective (Subtype.ext h)))) hm₁ (heq ▸ hm₂)
    subst hi; exact Prod.ext rfl ((eMem i₁).symm.injective (Subtype.ext heq))
  have hbij : Function.Bijective toV := (Fintype.bijective_iff_injective_and_card toV).mpr
    ⟨hinj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hG.card_eq]⟩
  have hadj_iff : ∀ p q : Fin r × Fin t,
      G.Adj (toV p) (toV q) ↔ (completeEquipartiteGraph r t).Adj p q := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
    change G.Adj (toV (i₁, j₁)) (toV (i₂, j₂)) ↔ i₁ ≠ i₂
    obtain ⟨u₁, _, hu₁⟩ := Finset.mem_image.mp (eParts.symm i₁).2
    obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp (eParts.symm i₂).2
    have hm₁ : toV (i₁, j₁) ∈ part u₁ := hu₁ ▸ ((eMem i₁).symm j₁).2
    have hm₂ : toV (i₂, j₂) ∈ part u₂ := hu₂ ▸ ((eMem i₂).symm j₂).2
    have hpe₁ := (hpart_eq ((hpart_mem u₁ _).mp hm₁)).symm.trans hu₁
    have hpe₂ := (hpart_eq ((hpart_mem u₂ _).mp hm₂)).symm.trans hu₂
    refine ⟨fun hadj hi ↦ ?_, fun hne ↦ by_contra fun hna ↦ hne (eParts.symm.injective
      (Subtype.ext (hpe₁.symm.trans ((hpart_eq hna).trans hpe₂))))⟩
    subst hi; exact hcm.trans _ _ _ (fun h ↦ (hpart_mem u₁ _).mp hm₁ h.symm)
      ((hpart_mem u₁ _).mp (hu₁ ▸ ((eMem i₁).symm j₂).2)) hadj
  let isoRev : completeEquipartiteGraph r t ≃g G :=
    { toEquiv := Equiv.ofBijective toV hbij
      map_rel_iff' := fun {p q} ↦ by simpa using hadj_iff p q }
  exact ⟨hcm, hSRG, ⟨isoRev.symm⟩⟩

private lemma card_eq_one_of_sum_le_one {α : Type*} {S : Finset α} {f : α → ℕ}
    (hsum : ∑ d ∈ S, f d = S.card) (hle : ∀ d ∈ S, f d ≤ 1) {c : α} (hc : c ∈ S) : f c = 1 :=
  (Finset.sum_eq_sum_iff_of_le hle).mp (by simpa [Finset.sum_const, smul_eq_mul] using hsum) c hc

private noncomputable def rowNbr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : V → Finset V) (z c' : V) : V :=
  if h : (G.neighborFinset z ∩ R c').Nonempty then h.choose else z

private lemma rowNbr_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : V → Finset V} {z c' : V}
    (h1 : (G.neighborFinset z ∩ R c').card = 1) : rowNbr G R z c' ∈ R c' ∧
      G.Adj z (rowNbr G R z c') ∧ ∀ w ∈ R c', G.Adj z w → w = rowNbr G R z c' := by
  have hne : (G.neighborFinset z ∩ R c').Nonempty := Finset.card_pos.mp (by rw [h1]; omega)
  have hspec : rowNbr G R z c' ∈ G.neighborFinset z ∩ R c' := by
    dsimp only [rowNbr]; split_ifs; exact hne.choose_spec
  rw [Finset.mem_inter, mem_neighborFinset] at hspec
  refine ⟨hspec.2, hspec.1, fun w hw hadj ↦ ?_⟩
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
  have hm1 := hu ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G z _).mpr hspec.1, hspec.2⟩
  have hm2 := hu ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G z w).mpr hadj, hw⟩
  rw [Finset.mem_singleton] at hm1 hm2; exact hm2.trans hm1.symm

/-- For `2 ≤ m`, any Neumaier graph with parameters `(m ^ 2, 2 * (m - 1), m - 2; 1, m)` is
isomorphic to the square grid graph `squareGridGraph (Fin m)` and is strongly regular with
parameters `(m ^ 2, 2 * (m - 1), m - 2, 2)`. -/
theorem iso_squareGridGraph_of_isNeumaierWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (hN : IsNeumaierWith G (m ^ 2) (2 * (m - 1)) (m - 2) 1 m) :
    Nonempty (G ≃g squareGridGraph (Fin m)) ∧ G.IsSRGWith (m ^ 2) (2 * (m - 1)) (m - 2) 2 := by
  classical
  have : NeZero m := ⟨by omega⟩; obtain ⟨C, hC⟩ := hN.exists_regularClique
  let B (c : V) : Finset V := G.neighborFinset c \ C
  let R (c : V) : Finset V := insert c (B c)
  have hB_card : ∀ {c : V}, c ∈ C → (B c).card = m - 1 := fun {c} hc ↦ by
    have hs := hC.card_neighborFinset_sdiff_eq hN.isEdgeRegularWith hc
    dsimp only [B]; rw [hs]; omega
  have hR_card : ∀ {c : V}, c ∈ C → (R c).card = m := fun {c} hc ↦ by
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_sdiff.mp h).2 hc), hB_card hc]; omega
  have huniq_C : ∀ {x : V}, x ∉ C → ∃! c, c ∈ C ∧ G.Adj x c := fun {x} hx ↦ by
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hC.card_neighborFinset_inter_eq hx)
    have hmc := hc ▸ Finset.mem_singleton_self c; rw [Finset.mem_inter, mem_neighborFinset] at hmc
    refine ⟨c, ⟨hmc.2, hmc.1⟩, fun c' ⟨hc'C, hxc'⟩ ↦ Finset.mem_singleton.mp
      (hc ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G x c').mpr hxc', hc'C⟩)⟩
  have hR_disj : ∀ {c₁ c₂ : V}, c₁ ∈ C → c₂ ∈ C → c₁ ≠ c₂ → Disjoint (R c₁) (R c₂) :=
    fun hc₁ hc₂ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      rw [Finset.mem_insert] at hx₁ hx₂
      rcases hx₁ with rfl | hx₁ <;> rcases hx₂ with rfl | hx₂
      · exact hne rfl
      · exact (Finset.mem_sdiff.mp hx₂).2 hc₁
      · exact (Finset.mem_sdiff.mp hx₁).2 hc₂
      · rw [Finset.mem_sdiff, mem_neighborFinset] at hx₁ hx₂
        exact hne ((huniq_C hx₁.2).unique ⟨hc₁, hx₁.1.symm⟩ ⟨hc₂, hx₂.1.symm⟩)
  have hR_cov : ∀ x : V, ∃ c ∈ C, x ∈ R c := fun x ↦ by
    by_cases hxC : x ∈ C; · exact ⟨x, hxC, Finset.mem_insert_self x _⟩
    obtain ⟨c, ⟨hcC, hxc⟩, _⟩ := huniq_C hxC
    exact ⟨c, hcC, Finset.mem_insert_of_mem
      (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G c x).mpr hxc.symm, hxC⟩)⟩
  have hR_clique : ∀ {c : V}, c ∈ C → G.IsClique (R c : Set V) := fun {c} hc ↦ by
    have hBx : ∀ {x : V}, x ∈ B c → G.neighborFinset c ∩ G.neighborFinset x = (B c).erase x := by
      intro x hx; rw [Finset.mem_sdiff, mem_neighborFinset] at hx
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ by
        rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
        exact Finset.mem_erase.mpr ⟨hz.2.ne.symm, Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset G c z).mpr hz.1, fun hzC ↦ hz.1.ne
            ((huniq_C hx.2).unique ⟨hzC, hz.2⟩ ⟨hc, hx.1.symm⟩).symm⟩⟩) ?_
      rw [hN.isEdgeRegularWith.card_neighborFinset_inter_eq hx.1, Finset.card_erase_of_mem
        (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G c x).mpr hx.1, hx.2⟩), hB_card hc]; omega
    intro x hx y hy hxy; rw [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact (mem_neighborFinset G x y).mp (Finset.mem_sdiff.mp hy).1
    · exact ((mem_neighborFinset G y x).mp (Finset.mem_sdiff.mp hx).1).symm
    · have hm : y ∈ (B c).erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      rw [← hBx hx, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hm; exact hm.2
  have hdeg_le_one : ∀ {c z : V}, c ∈ C → z ∉ R c → (G.neighborFinset z ∩ R c).card ≤ 1 := by
    intro c z hc hz; by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (G.neighborFinset z ∩ R c).card)
    rw [Finset.mem_inter, mem_neighborFinset] at hx hy
    have heq : ((R c).erase x).erase y = G.neighborFinset x ∩ G.neighborFinset y := by
      refine Finset.eq_of_subset_of_card_le (fun w hw ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hw
        rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
        exact ⟨hR_clique hc hx.2 hw.2.2 hw.2.1.symm, hR_clique hc hy.2 hw.2.2 hw.1.symm⟩) ?_
      rw [hN.isEdgeRegularWith.card_neighborFinset_inter_eq (hR_clique hc hx.2 hy.2 hxy),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy.2⟩),
        Finset.card_erase_of_mem hx.2, hR_card hc]; omega
    exact hz ((Finset.erase_subset y _ |>.trans (Finset.erase_subset x _))
      (heq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G x z).mpr hx.1.symm,
        (mem_neighborFinset G y z).mpr hy.1.symm⟩))
  have hpart_sum : ∀ S : Finset V, ∑ d ∈ C, (S ∩ R d).card = S.card := fun S ↦ by
    have hsplit : S = C.biUnion (fun d ↦ S ∩ R d) := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hw; obtain ⟨d, hdC, hwd⟩ := hR_cov w; exact ⟨d, hdC, hw, hwd⟩
      · rintro ⟨_, _, hw, _⟩; exact hw
    conv_rhs => rw [hsplit]
    exact (Finset.card_biUnion fun d₁ hd₁ d₂ hd₂ hdne ↦
      (hR_disj hd₁ hd₂ hdne).mono Finset.inter_subset_right Finset.inter_subset_right).symm
  have hdeg_eq_one : ∀ {c c' z : V}, c ∈ C → c' ∈ C → c ≠ c' → z ∈ R c →
      (G.neighborFinset z ∩ R c').card = 1 := fun {c c' z} hc hc' hne hz ↦ by
    have hpart_deg := hpart_sum (G.neighborFinset z)
    have hself : (G.neighborFinset z ∩ R c).card = m - 1 := by
      have heq : G.neighborFinset z ∩ R c = (R c).erase z := by
        ext w; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun ⟨hzw, hw⟩ ↦ ⟨hzw.ne.symm, hw⟩, fun ⟨hwz, hw⟩ ↦ ⟨hR_clique hc hz hw hwz.symm, hw⟩⟩
      rw [heq, Finset.card_erase_of_mem hz, hR_card hc]
    rw [hN.isEdgeRegularWith.card_neighborFinset_eq z, ← Finset.add_sum_erase _ _ hc, hself]
      at hpart_deg
    refine card_eq_one_of_sum_le_one (by rw [Finset.card_erase_of_mem hc, hC.card_eq]; omega)
      (fun d hd ↦ hdeg_le_one (Finset.mem_erase.mp hd).2 fun hzd ↦ Finset.disjoint_left.mp
        (hR_disj hc (Finset.mem_erase.mp hd).2 (Finset.mem_erase.mp hd).1.symm) hz hzd)
      (Finset.mem_erase.mpr ⟨hne.symm, hc'⟩)
  have halign : ∀ {c₁ c₂ c₃ v₁ v₂ : V}, c₁ ∈ C → c₂ ∈ C → c₃ ∈ C →
      c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ → v₁ ∈ R c₁ → v₂ ∈ R c₂ → G.Adj v₁ v₂ →
      rowNbr G R v₁ c₃ = rowNbr G R v₂ c₃ := by
    intro c₁ c₂ c₃ v₁ v₂ hc₁ hc₂ hc₃ h12 h13 h23 hv₁ hv₂ hadj
    let N := G.neighborFinset v₁ ∩ G.neighborFinset v₂; have hpart_N := hpart_sum N
    have hN1 : (N ∩ R c₁).card = 0 := Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        rw [Finset.mem_inter, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
        have hs := rowNbr_spec (hdeg_eq_one hc₂ hc₁ h12.symm hv₂)
        exact hw.1.1.ne ((hs.2.2 w hw.2 hw.1.2).trans (hs.2.2 v₁ hv₁ hadj.symm).symm).symm)
    have hN2 : (N ∩ R c₂).card = 0 := Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        rw [Finset.mem_inter, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
        have hs := rowNbr_spec (hdeg_eq_one hc₁ hc₂ h12 hv₁)
        exact hw.1.2.ne ((hs.2.2 w hw.2 hw.1.1).trans (hs.2.2 v₂ hv₂ hadj).symm).symm)
    have hc₂_mem : c₂ ∈ C.erase c₁ := Finset.mem_erase.mpr ⟨h12.symm, hc₂⟩
    rw [hN.isEdgeRegularWith.card_neighborFinset_inter_eq hadj, ← Finset.add_sum_erase _ _ hc₁,
      hN1, zero_add, ← Finset.add_sum_erase _ _ hc₂_mem, hN2, zero_add] at hpart_N
    have hN3 := card_eq_one_of_sum_le_one (S := (C.erase c₁).erase c₂) (f := fun d ↦ (N ∩ R d).card)
      (by rw [Finset.card_erase_of_mem hc₂_mem, Finset.card_erase_of_mem hc₁, hC.card_eq]
          exact hpart_N)
      (fun d hd ↦ (Finset.card_le_card fun w hw ↦ Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1, (Finset.mem_inter.mp hw).2⟩).trans_eq
        (hdeg_eq_one hc₁ (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
          (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1.symm hv₁))
      (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, hc₃⟩⟩)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hN3]; omega)
    rw [Finset.mem_inter, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    exact ((rowNbr_spec (hdeg_eq_one hc₁ hc₃ h13 hv₁)).2.2 w hw.2 hw.1.1).symm.trans
      ((rowNbr_spec (hdeg_eq_one hc₂ hc₃ h23 hv₂)).2.2 w hw.2 hw.1.2)
  let eC : Fin m ≃ C := (Fintype.equivFinOfCardEq (n := m) (α := C)
    (by rw [← hC.card_eq]; convert Fintype.card_coe C)).symm
  let cF (i : Fin m) : V := (eC i).1; have hcF_mem : ∀ i : Fin m, cF i ∈ C := fun i ↦ (eC i).2
  have hcF_inj : Function.Injective cF := fun _ _ h ↦ eC.injective (Subtype.ext h)
  let c₀ : V := cF 0; let R₀ : Finset V := R c₀
  let e₀ : R₀ ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [← hR_card (hcF_mem 0)]; convert Fintype.card_coe R₀)
  have hrow_ex : ∀ v : V, ∃! i : Fin m, v ∈ R (cF i) := fun v ↦ by
    obtain ⟨c, hcC, hvc⟩ := hR_cov v
    refine ⟨eC.symm ⟨c, hcC⟩, by dsimp [cF]; rw [Equiv.apply_symm_apply]; exact hvc,
      fun j hvj ↦ by_contra fun hj ↦ Finset.disjoint_left.mp (hR_disj (hcF_mem j) hcC
        (fun h ↦ hj (eC.eq_symm_apply.mpr (Subtype.ext h)))) hvj hvc⟩
  let row (v : V) : Fin m := (hrow_ex v).choose
  have hrow_mem : ∀ v : V, v ∈ R (cF (row v)) := fun v ↦ (hrow_ex v).choose_spec.1
  have hw0 : ∀ {v : V}, row v ≠ 0 → rowNbr G R v c₀ ∈ R₀ ∧ G.Adj v (rowNbr G R v c₀) ∧
      ∀ w ∈ R₀, G.Adj v w → w = rowNbr G R v c₀ := fun {v} h0 ↦
    rowNbr_spec (hdeg_eq_one (hcF_mem (row v)) (hcF_mem 0) (fun h ↦ h0 (hcF_inj h)) (hrow_mem v))
  let proj (v : V) : V := if row v = 0 then v else rowNbr G R v c₀
  have hproj_mem : ∀ v : V, proj v ∈ R₀ := fun v ↦ by
    by_cases h0 : row v = 0
    · simp only [proj, h0, ↓reduceIte, R₀, c₀]; exact h0 ▸ hrow_mem v
    · simp only [proj, h0, ↓reduceIte]; exact (hw0 h0).1
  let toGrid (v : V) : Fin m × Fin m := (row v, e₀ ⟨proj v, hproj_mem v⟩)
  have hinj : Function.Injective toGrid := fun v₁ v₂ hgrid ↦ by
    have hr : row v₁ = row v₂ := congrArg Prod.fst hgrid
    have hp : proj v₁ = proj v₂ := congrArg Subtype.val (e₀.injective (congrArg Prod.snd hgrid))
    by_cases h0 : row v₁ = 0; · simpa [proj, h0, hr.symm.trans h0] using hp
    have h0' : row v₂ ≠ 0 := hr ▸ h0; have hw₁ := hw0 h0; have hw₂ := hw0 h0'
    have hpeq : rowNbr G R v₁ c₀ = rowNbr G R v₂ c₀ := by simpa [proj, h0, h0'] using hp
    have hw_spec := rowNbr_spec (hdeg_eq_one (hcF_mem 0) (hcF_mem (row v₁))
      (fun h ↦ h0 (hcF_inj h).symm) hw₁.1)
    exact (hw_spec.2.2 v₁ (hrow_mem v₁) hw₁.2.1.symm).trans
      (hw_spec.2.2 v₂ (hr ▸ hrow_mem v₂) (hpeq ▸ hw₂.2.1).symm).symm
  have hbij : Function.Bijective toGrid := (Fintype.bijective_iff_injective_and_card toGrid).mpr
    ⟨hinj, by rw [hN.card_eq, Fintype.card_prod, Fintype.card_fin, sq]⟩
  have hadj_iff : ∀ v₁ v₂ : V,
      G.Adj v₁ v₂ ↔ (squareGridGraph (Fin m)).Adj (toGrid v₁) (toGrid v₂) := fun v₁ v₂ ↦ by
    rw [squareGridGraph_adj]
    have hp_iff : e₀ ⟨proj v₁, hproj_mem v₁⟩ = e₀ ⟨proj v₂, hproj_mem v₂⟩ ↔
        proj v₁ = proj v₂ := by rw [e₀.apply_eq_iff_eq, Subtype.ext_iff]
    dsimp only [toGrid]; rw [hp_iff]
    by_cases hr : row v₁ = row v₂
    · have hne_iff : v₁ ≠ v₂ ↔ proj v₁ ≠ proj v₂ :=
        ⟨fun hne hp ↦ hne (hinj (Prod.ext hr (e₀.apply_eq_iff_eq.mpr (Subtype.ext hp)))),
          fun hne h ↦ hne (by subst h; rfl)⟩
      have hcl : G.Adj v₁ v₂ ↔ v₁ ≠ v₂ :=
        ⟨Adj.ne, fun hne ↦ hR_clique (hcF_mem (row v₁)) (hrow_mem v₁) (hr ▸ hrow_mem v₂) hne⟩
      simp [hr, hcl, hne_iff]
    · suffices G.Adj v₁ v₂ ↔ proj v₁ = proj v₂ by simp [hr, this]
      by_cases h1 : row v₁ = 0
      · have h2 : row v₂ ≠ 0 := fun h ↦ hr (h1.trans h.symm); have hw₂ := hw0 h2
        simp only [proj, h1, h2, ↓reduceIte]
        have hv₁_mem : v₁ ∈ R₀ := by dsimp [R₀, c₀]; rw [← h1]; exact hrow_mem v₁
        exact ⟨fun hadj ↦ hw₂.2.2 v₁ hv₁_mem hadj.symm, fun heq ↦ (heq ▸ hw₂.2.1).symm⟩
      by_cases h2 : row v₂ = 0
      · have hw₁ := hw0 h1; simp only [proj, h1, h2, ↓reduceIte]
        have hv₂_mem : v₂ ∈ R₀ := by dsimp [R₀, c₀]; rw [← h2]; exact hrow_mem v₂
        exact ⟨fun hadj ↦ (hw₁.2.2 v₂ hv₂_mem hadj).symm, fun heq ↦ heq ▸ hw₁.2.1⟩
      simp only [proj, h1, h2, ↓reduceIte]
      refine ⟨fun hadj ↦ halign (hcF_mem (row v₁)) (hcF_mem (row v₂)) (hcF_mem 0)
        (fun h ↦ hr (hcF_inj h)) (fun h ↦ h1 (hcF_inj h)) (fun h ↦ h2 (hcF_inj h))
        (hrow_mem v₁) (hrow_mem v₂) hadj, fun heq ↦ ?_⟩
      have hw₁ := hw0 h1; have hw₂ := hw0 h2
      have hal := halign (hcF_mem 0) (hcF_mem (row v₁)) (hcF_mem (row v₂))
        (fun h ↦ h1 (hcF_inj h).symm) (fun h ↦ h2 (hcF_inj h).symm)
        (fun h ↦ hr (hcF_inj h)) hw₁.1 (hrow_mem v₁) hw₁.2.1.symm
      have hv₂_eq : v₂ = rowNbr G R v₁ (cF (row v₂)) := ((rowNbr_spec (hdeg_eq_one (hcF_mem 0)
        (hcF_mem (row v₂)) (fun h ↦ h2 (hcF_inj h).symm) hw₁.1)).2.2 v₂ (hrow_mem v₂)
        (heq ▸ hw₂.2.1).symm).trans hal
      exact hv₂_eq ▸ (rowNbr_spec (hdeg_eq_one (hcF_mem (row v₁)) (hcF_mem (row v₂))
        (fun h ↦ hr (hcF_inj h)) (hrow_mem v₁))).2.1
  let φ : G ≃g squareGridGraph (Fin m) :=
    { toEquiv := Equiv.ofBijective toGrid hbij
      map_rel_iff' := fun {v₁ v₂} ↦ (hadj_iff v₁ v₂).symm }
  exact ⟨⟨φ⟩, (φ.isSRGWith_iff).mpr
    (by simpa using isSRGWith_squareGridGraph (α := Fin m) (by simpa using hm))⟩

end EquipartiteAndGrid

end Papers.arxiv_2308_11572
