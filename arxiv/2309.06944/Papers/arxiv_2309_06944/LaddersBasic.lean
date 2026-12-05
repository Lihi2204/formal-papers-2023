module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Kardoš, Edita Máčajová, Jean Paul
   Zerafa, "Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs", arXiv:2309.06944,
   https://arxiv.org/abs/2309.06944, DOI: https://doi.org/10.1007/s00493-024-00126-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06944.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Ladders, Möbius Ladders, and Quasi-Ladder Families (Claim 1, Part 1)

Defines the grid graph $P_2 \square P_m$ and the three families of cubic graphs on $2(m + 2)$
vertices ($m \ge 2$) from Section 3 of arXiv:2309.06944: ladders $L_{2(m+2)}$, Möbius ladders
$ML_{2(m+2)}$, and quasi-ladders $QL_{2(m+2)}$. Establishes the Hamiltonian-cycle complement
circuit-hitting criterion and proves Claim 1 (`HasCircuitHitting`) for ladders and Möbius
ladders.

## Main declarations
- `IsCubic.isPerfectMatchingSet_compl_hamiltonianCycle`,
  `IsCubic.hasCircuitHittingAt_of_hamiltonian_compl_and_second_pm`
- `gridGraph`, `ladderGraph`, `mobiusLadderGraph`,
  `quasiLadderGraph`
- `IsLadder`, `IsMobiusLadder`, `IsQuasiLadder`
- `isCubic_ladderGraph`, `isCubic_mobiusLadderGraph`,
  `isCubic_quasiLadderGraph`
- `hasCircuitHitting_ladderGraph`, `hasCircuitHitting_mobiusLadderGraph`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (definitions of $L_{2k}, ML_{2k}, QL_{2k}$, lines 202–211):
  `ladderGraph`, `mobiusLadderGraph`, `quasiLadderGraph`,
  `IsLadder`, `IsMobiusLadder`, `IsQuasiLadder`.
- Section 3 (Claim 1, lines 226–244): `hasCircuitHitting_ladderGraph`,
  `hasCircuitHitting_mobiusLadderGraph`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Hamiltonian-Complement Criterion and Cubic Bijection Isomorphisms -/

section Helpers

variable {V W : Type*}

private lemma simpleCycle_eq_of_edges_subset {G : SimpleGraph V} {C₁ C₂ : SimpleCycle G}
    (hsub : C₁.edges ⊆ C₂.edges) : C₁ = C₂ := by
  classical
  have h3 : 3 ≤ C₁.edges.card := C₁.three_le_length
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < C₁.edges.card)
  obtain ⟨v₀, hv₀₁⟩ : ∃ v₀, v₀ ∈ cycleVerts C₁ := by
    induction e₀ using Sym2.inductionOn with
    | _ a b => exact ⟨a, s(a, b), he₀, Sym2.mem_mk_left a b⟩
  obtain ⟨u, c, hc, hC₂⟩ := C₂.exists_ofWalk_eq
  have hv₀_supp : v₀ ∈ c.support := by
    obtain ⟨e, he, hve⟩ := hv₀₁
    have he₂ : e ∈ c.edges := by
      have := hsub he; rw [← hC₂, SimpleCycle.mem_edges_ofWalk_iff] at this; exact this
    induction e using Sym2.inductionOn with
    | _ a b =>
      exact (Sym2.mem_iff.mp hve).elim (· ▸ c.fst_mem_support_of_mem_edges he₂)
        (· ▸ c.snd_mem_support_of_mem_edges he₂)
  have hinc : ∀ v ∈ cycleVerts C₁, ∀ e, (e ∈ C₁.edges ∧ v ∈ e) ↔ (e ∈ C₂.edges ∧ v ∈ e) := by
    intro v hv₁ e
    have hv₂ : v ∈ cycleVerts C₂ := let ⟨f, hf, hvf⟩ := hv₁; ⟨f, hsub hf, hvf⟩
    have hfilt : C₁.edges.filter (fun f ↦ v ∈ f) = C₂.edges.filter (fun f ↦ v ∈ f) :=
      Finset.eq_of_subset_of_card_le
        (fun f hf ↦ Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hf).1,
          (Finset.mem_filter.mp hf).2⟩)
        (by rw [C₁.card_edges_incident_of_mem hv₁, C₂.card_edges_incident_of_mem hv₂])
    simpa [Finset.mem_filter] using Finset.ext_iff.mp hfilt e
  have hwalk : ∀ {a b : V} (p : G.Walk a b),
      (∀ e ∈ p.edges, e ∈ C₂.edges) → a ∈ cycleVerts C₁ → ∀ e ∈ p.edges, e ∈ C₁.edges := fun p ↦ by
    induction p with
    | nil => intro _ _ e he; simp at he
    | @cons x y z _ q ih =>
      intro hp hx₁ e he
      have hxy₁ : s(x, y) ∈ C₁.edges :=
        ((hinc x hx₁ s(x, y)).mpr ⟨hp _ (by simp), Sym2.mem_mk_left x y⟩).1
      rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ he) with rfl | heq
      · exact hxy₁
      · exact ih (fun f hf ↦ hp f (by simp [hf])) ⟨s(x, y), hxy₁, Sym2.mem_mk_right x y⟩ e heq
  refine SimpleCycle.ext (Finset.Subset.antisymm hsub fun e he ↦ ?_)
  have hrot : SimpleCycle.ofWalk (c.rotate v₀ hv₀_supp) (hc.rotate hv₀_supp) = C₂ := by
    rw [SimpleCycle.ofWalk_rotate c hc hv₀_supp, hC₂]
  have he' : e ∈ (c.rotate v₀ hv₀_supp).edges := by
    rw [← hrot, SimpleCycle.mem_edges_ofWalk_iff] at he; exact he
  exact hwalk (c.rotate v₀ hv₀_supp)
    (fun f hf ↦ by rw [← hrot, SimpleCycle.mem_edges_ofWalk_iff]; exact hf) hv₀₁ e he'

/-- In a cubic graph, the edge complement of a Hamiltonian cycle is a perfect matching. -/
theorem IsCubic.isPerfectMatchingSet_compl_hamiltonianCycle [DecidableEq V]
    {G : SimpleGraph V} (hG : IsCubic G) {u : V} (p : G.Walk u u) (hp : p.IsHamiltonianCycle) :
    IsPerfectMatchingSet G
      (G.edgeSet \ ((SimpleCycle.ofWalk p hp.isCycle).edges : Set (Sym2 V))) := by
  classical
  have : Fintype V := hp.isHamiltonian_tail.fintype
  let C : SimpleCycle G := SimpleCycle.ofWalk p hp.isCycle
  refine ⟨Set.sdiff_subset, fun v ↦ ?_⟩
  have hvC : v ∈ cycleVerts C := by
    have hv : v ∈ p.support := hp.mem_support v
    cases p with
    | nil => exact (hp.isCycle.ne_nil rfl).elim
    | @cons _ w _ _ q =>
      rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hv) with rfl | hq
      · exact ⟨s(v, w), by simp [C], Sym2.mem_mk_left v w⟩
      · have hinc : ∀ {a b : V} (r : G.Walk a b), v ∈ r.support →
            v = a ∨ ∃ e ∈ r.edges, v ∈ e := fun r ↦ by
          induction r with
          | nil => intro h; exact Or.inl (by simpa using h)
          | @cons a₁ b₁ _ _ s ih =>
            intro h
            rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ h) with rfl | hs
            · exact Or.inl rfl
            · rcases ih hs with hvb | ⟨e, he, hve⟩
              · exact Or.inr ⟨s(a₁, b₁), by simp, hvb ▸ Sym2.mem_mk_right a₁ b₁⟩
              · exact Or.inr ⟨e, by simp [he], hve⟩
        rcases hinc q hq with rfl | ⟨e, he, hve⟩
        · exact ⟨s(u, v), by simp [C], Sym2.mem_mk_right u v⟩
        · exact ⟨e, by simp [C, he], hve⟩
  let NC : Finset V := (G.neighborFinset v).filter fun w ↦ s(v, w) ∈ C.edges
  have hNC2 : NC.card = 2 := by
    rw [← C.card_edges_incident_of_mem hvC]
    refine Finset.card_bij (fun w _ ↦ s(v, w))
      (fun w hw ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Sym2.mem_mk_left v w⟩)
      (fun a ha b _ hab ↦ (Sym2.eq_iff.mp hab).elim And.right fun ⟨_, hva⟩ ↦
        ((mem_neighborFinset G v a).mp (Finset.mem_filter.mp ha).1 |>.ne hva.symm).elim)
      fun f hf ↦ let ⟨w, hw⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp hf).2
        ⟨w, Finset.mem_filter.mpr ⟨(mem_neighborFinset G v w).mpr
          (C.edges_subset_edgeSet (hw ▸ (Finset.mem_filter.mp hf).1)),
          hw ▸ (Finset.mem_filter.mp hf).1⟩, hw.symm⟩
  have hdiff : (G.neighborFinset v \ NC).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), card_neighborFinset_eq_degree,
      hG.degree_eq v, hNC2]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff
  have hw_mem : w ∈ G.neighborFinset v \ NC := by rw [hw_eq]; simp
  simp only [Finset.mem_sdiff, NC, Finset.mem_filter, mem_neighborFinset, not_and] at hw_mem
  refine ⟨w, ⟨hw_mem.1, hw_mem.2 hw_mem.1⟩, fun w' hw' ↦ ?_⟩
  have hw'mem : w' ∈ G.neighborFinset v \ NC := by
    simp only [Finset.mem_sdiff, NC, Finset.mem_filter, mem_neighborFinset, not_and]
    exact ⟨hw'.1, fun _ ↦ hw'.2⟩
  simpa [hw_eq] using hw'mem

/-- **Hamiltonian-complement circuit-hitting criterion** (Claim 1 method): in a cubic graph `G`,
if `M₁` is a perfect matching containing `e` whose edge complement `G.edgeSet \ M₁` is a single
simple cycle `C`, and `M₂` is any other perfect matching containing `e`, then `G` satisfies
`HasCircuitHittingAt e`. -/
theorem IsCubic.hasCircuitHittingAt_of_hamiltonian_compl_and_second_pm {G : SimpleGraph V}
    (hG : IsCubic G) {e : Sym2 V} (M₁ M₂ : Set (Sym2 V))
    (hM₁ : IsPerfectMatchingSet G M₁) (he₁ : e ∈ M₁) (C : SimpleCycle G)
    (hC : (C.edges : Set (Sym2 V)) = G.edgeSet \ M₁)
    (hM₂ : IsPerfectMatchingSet G M₂) (he₂ : e ∈ M₂) (hne : M₁ ≠ M₂) :
    HasCircuitHittingAt G e := by
  intro 𝒞 h𝒞
  by_cases h1 : ∀ D ∈ 𝒞, ∃ f ∈ M₁, f ∈ D.edges
  · exact ⟨M₁, hM₁, he₁, h1⟩
  · push Not at h1
    obtain ⟨D₀, hD₀, hD₀_miss⟩ := h1
    have hD₀_sub : D₀.edges ⊆ C.edges := fun f hf ↦ by
      have hf' : f ∈ G.edgeSet \ M₁ := ⟨D₀.edges_subset_edgeSet hf, fun hfM ↦ hD₀_miss f hfM hf⟩
      rwa [← hC] at hf'
    have hD₀_eq : D₀ = C := simpleCycle_eq_of_edges_subset hD₀_sub
    have hC_verts : (cycleVerts C) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
      obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := hG.exists_three_neighbors v
      obtain ⟨w₀, hw₀, huniq⟩ := hM₁.2 v
      have hne_pair : ∃ w ∈ G.neighborSet v, w ≠ w₀ := by
        by_cases ha : a = w₀
        · exact ⟨b, by rw [hN]; simp, ha ▸ hab.symm⟩
        · exact ⟨a, by rw [hN]; simp, ha⟩
      obtain ⟨w, hwN, hww₀⟩ := hne_pair
      have hvwC : s(v, w) ∈ C.edges := by
        have : s(v, w) ∈ G.edgeSet \ M₁ := ⟨hwN, fun h ↦ hww₀ (huniq w h)⟩
        rwa [← hC] at this
      exact ⟨s(v, w), hvwC, Sym2.mem_mk_left v w⟩
    have h𝒞_sing : ∀ D ∈ 𝒞, D = C := fun D hD ↦ by
      by_contra hneDC
      have h3 : 3 ≤ D.edges.card := D.three_le_length
      obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < D.edges.card)
      induction f using Sym2.inductionOn with
      | _ a b =>
        exact Set.disjoint_left.mp (h𝒞 hD hD₀ (hD₀_eq ▸ hneDC))
          ⟨s(a, b), hf, Sym2.mem_mk_left a b⟩ (hD₀_eq ▸ hC_verts.symm ▸ trivial)
    have hhit₂ : ∃ f ∈ M₂, f ∈ C.edges := by
      by_contra! hmiss₂
      have hM₂_sub : M₂ ⊆ M₁ := fun f hf ↦ by
        by_contra hf₁
        have hfC : f ∈ C.edges := by
          have : f ∈ G.edgeSet \ M₁ := ⟨hM₂.1 hf, hf₁⟩; rwa [← hC] at this
        exact hmiss₂ f hf hfC
      apply hne
      refine Set.Subset.antisymm (fun f hf₁ ↦ ?_) hM₂_sub
      induction f using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨w, hw₂⟩ := (hM₂.2 u).exists
        exact (hM₁.eq_of_mem_left (hM₂_sub hw₂) hf₁) ▸ hw₂
    exact ⟨M₂, hM₂, he₂, fun D hD ↦ h𝒞_sing D hD ▸ hhit₂⟩

private lemma mem_cycleGraph_cycle_edges_iff (n : ℕ) (e : Sym2 (Fin (n + 3))) :
    e ∈ (cycleGraph.cycle n).edges ↔ e ∈ (cycleGraph (n + 3)).edgeSet := by
  classical
  have hsub : (cycleGraph.cycle n).edges.toFinset ⊆ (cycleGraph (n + 3)).edgeFinset :=
    fun f hf ↦ mem_edgeFinset.mpr ((cycleGraph.cycle n).edges_subset_edgeSet
      (List.mem_toFinset.mp hf))
  have hcard1 : (cycleGraph.cycle n).edges.toFinset.card = n + 3 := by
    rw [List.toFinset_card_of_nodup cycleGraph.isCycle_cycle.isTrail.edges_nodup,
      Walk.length_edges, cycleGraph.length_cycle]
  have hcard2 : (cycleGraph (n + 3)).edgeFinset.card = n + 3 := by
    have hsum := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
    have hdeg : ∑ v : Fin (n + 3), (cycleGraph (n + 3)).degree v = 2 * (n + 3) := by
      rw [Finset.sum_congr rfl fun v _ ↦ cycleGraph_degree_three_le, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← List.mem_toFinset, heq, mem_edgeFinset]

lemma isPerfectMatchingSet_of_hamiltonian_bij
    {G : SimpleGraph V} (hG : IsCubic G) {n : ℕ} (φ : Fin (n + 3) ≃ V)
    (hadj : ∀ i : Fin (n + 3), G.Adj (φ i) (φ (i + 1))) :
    ∃ (C : SimpleCycle G) (M₁ : Set (Sym2 V)),
      IsPerfectMatchingSet G M₁ ∧ (C.edges : Set (Sym2 V)) = G.edgeSet \ M₁ ∧
      (∀ u v : V, s(u, v) ∈ C.edges ↔ (cycleGraph (n + 3)).Adj (φ.symm u) (φ.symm v)) ∧
      (∀ u v : V, s(u, v) ∈ M₁ ↔ G.Adj u v ∧ ¬ (cycleGraph (n + 3)).Adj (φ.symm u) (φ.symm v)) := by
  classical
  let φHom : cycleGraph (n + 3) →g G :=
    ⟨φ, fun {a b} hab ↦ by
      rw [cycleGraph_adj] at hab
      rcases hab with h | h
      · have ha : a = b + 1 := (sub_eq_iff_eq_add.mp h).trans (add_comm 1 b)
        rw [ha]; exact (hadj b).symm
      · have hb : b = a + 1 := (sub_eq_iff_eq_add.mp h).trans (add_comm 1 a)
        rw [hb]; exact hadj a⟩
  let w : G.Walk (φ 0) (φ 0) := (cycleGraph.cycle n).map φHom
  have hw : w.IsHamiltonianCycle := (Walk.IsHamiltonianCycle.cycleGraph_cycle n).map φ.bijective
  let C : SimpleCycle G := SimpleCycle.ofWalk w hw.isCycle
  let M₁ : Set (Sym2 V) := G.edgeSet \ (C.edges : Set (Sym2 V))
  have hM₁ : IsPerfectMatchingSet G M₁ := hG.isPerfectMatchingSet_compl_hamiltonianCycle w hw
  have hC_eq : (C.edges : Set (Sym2 V)) = G.edgeSet \ M₁ := by
    ext f; simp only [Finset.mem_coe, Set.mem_sdiff, M₁, not_and, not_not]
    exact ⟨fun hf ↦ ⟨C.edges_subset_edgeSet hf, fun _ ↦ hf⟩, fun ⟨hfG, hf⟩ ↦ hf hfG⟩
  have hC_mem : ∀ u v : V, s(u, v) ∈ C.edges ↔ (cycleGraph (n + 3)).Adj (φ.symm u) (φ.symm v) := by
    intro u v
    simp only [C, SimpleCycle.mem_edges_ofWalk_iff, w, Walk.edges_map, List.mem_map,
      mem_cycleGraph_cycle_edges_iff]
    refine ⟨fun ⟨x, hx, hxe⟩ ↦ ?_, fun h ↦ ⟨s(φ.symm u, φ.symm v), h, by simp [φHom]⟩⟩
    have hxeq : x = s(φ.symm u, φ.symm v) :=
      Sym2.map.injective φ.injective (by simpa [φHom] using hxe)
    rw [hxeq] at hx; exact hx
  refine ⟨C, M₁, hM₁, hC_eq, hC_mem, fun u v ↦ ?_⟩
  simp only [M₁, Set.mem_sdiff, mem_edgeSet, Finset.mem_coe, hC_mem]

lemma hasCircuitHittingAt_of_hamiltonian_bij_four_cycle
    {G : SimpleGraph V} (hG : IsCubic G) {n : ℕ} (φ : Fin (n + 3) ≃ V)
    (hadj : ∀ i : Fin (n + 3), G.Adj (φ i) (φ (i + 1)))
    {u v a b c d : V} (huv : G.Adj u v)
    (huv_off : ¬ (cycleGraph (n + 3)).Adj (φ.symm u) (φ.symm v))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hgab : G.Adj a b) (hgcd : G.Adj c d) (hgbc : G.Adj b c) (hgda : G.Adj d a)
    (hab_off : ¬ (cycleGraph (n + 3)).Adj (φ.symm a) (φ.symm b))
    (hcd_off : ¬ (cycleGraph (n + 3)).Adj (φ.symm c) (φ.symm d))
    (hne₁ : s(u, v) ≠ s(a, b)) (hne₂ : s(u, v) ≠ s(c, d)) :
    HasCircuitHittingAt G s(u, v) := by
  obtain ⟨C, M₁, hM₁, hC_eq, _, hM₁_mem⟩ := isPerfectMatchingSet_of_hamiltonian_bij hG φ hadj
  have he₁ : s(u, v) ∈ M₁ := (hM₁_mem u v).mpr ⟨huv, huv_off⟩
  have hmab : s(a, b) ∈ M₁ := (hM₁_mem a b).mpr ⟨hgab, hab_off⟩
  have hmcd : s(c, d) ∈ M₁ := (hM₁_mem c d).mpr ⟨hgcd, hcd_off⟩
  let M₂ : Set (Sym2 V) := (M₁ \ {s(a, b), s(c, d)}) ∪ {s(b, c), s(d, a)}
  have hM₂ : IsPerfectMatchingSet G M₂ :=
    hM₁.symmDiff_four_cycle hab hac had hbc hbd hcd hmab hmcd hgbc hgda
  have he₂ : s(u, v) ∈ M₂ := Or.inl ⟨he₁, by simp [hne₁, hne₂]⟩
  have hneM : M₁ ≠ M₂ := fun heq ↦ by
    have hmem : s(a, b) ∈ M₂ := heq ▸ hmab
    rcases hmem with ⟨_, hnot⟩ | (h | h)
    · exact hnot (Or.inl rfl)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
    · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> tauto
  exact hG.hasCircuitHittingAt_of_hamiltonian_compl_and_second_pm M₁ M₂ hM₁ he₁ C hC_eq hM₂ he₂ hneM

private noncomputable def isoOfBijHomIsCubic {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsCubic G) (hH : IsCubic H) (e : V ≃ W)
    (hmap : ∀ u v : V, G.Adj u v → H.Adj (e u) (e v)) : G ≃g H where
  toEquiv := e
  map_rel_iff' := fun {u v} ↦ ⟨fun huv ↦ by
    have hsub : e '' G.neighborSet u ⊆ H.neighborSet (e u) := by
      rintro _ ⟨x, hx, rfl⟩; exact hmap u x hx
    have hfin := hH.neighborSet_finite (e u)
    have hcard : (H.neighborSet (e u)).ncard ≤ (e '' G.neighborSet u).ncard := by
      rw [Set.ncard_image_of_injective _ e.injective, hG.ncard_neighborSet u,
        hH.ncard_neighborSet (e u)]
    have heq := Set.eq_of_subset_of_ncard_le hsub hcard hfin
    have hmem : e v ∈ e '' G.neighborSet u := heq ▸ huv
    obtain ⟨x, hx, hxe⟩ := hmem
    exact (e.injective hxe) ▸ hx, hmap u v⟩

private lemma not_cycleGraph_adj_of_val {N : ℕ} {a b : Fin (N + 2)}
    (h1 : (a.1 + 1) % (N + 2) ≠ b.1) (h2 : (b.1 + 1) % (N + 2) ≠ a.1) :
    ¬ (cycleGraph (N + 2)).Adj a b := by
  rw [cycleGraph_adj]
  rintro (h | h)
  · apply h2
    have hb : b + 1 = a := ((sub_eq_iff_eq_add.mp h).trans (add_comm 1 b)).symm
    have hval := congrArg Fin.val hb
    simpa [Fin.val_add] using hval
  · apply h1
    have ha : a + 1 = b := ((sub_eq_iff_eq_add.mp h).trans (add_comm 1 a)).symm
    have hval := congrArg Fin.val ha
    simpa [Fin.val_add] using hval

private lemma fin_sub_eq_one_of_succ {N : ℕ} {a b : Fin (N + 2)} (h : a.1 + 1 = b.1) :
    b - a = 1 := by
  rw [sub_eq_iff_eq_add]; ext; rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)]; omega

lemma fin_sub_eq_one_wrap {N : ℕ} :
    (0 : Fin (N + 2)) - ⟨N + 1, by omega⟩ = 1 := by
  rw [sub_eq_iff_eq_add]; ext
  change 0 = (1 % (N + 2) + (N + 1)) % (N + 2)
  rw [Nat.mod_eq_of_lt (by omega : 1 < N + 2), Nat.add_comm 1 (N + 1), Nat.mod_self]

private lemma fin_add_one_val {N : ℕ} (t : Fin (N + 2)) :
    (t + 1).1 = if t.1 + 1 < N + 2 then t.1 + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : t.1 + 1 = N + 2 := by omega
    rw [this, Nat.mod_self]

private lemma encard_eq_three_of_triple {α : Type*} {s : Set α} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hs : s = {a, b, c}) : s.encard = 3 := by
  rw [hs]; exact Set.encard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩

lemma forall_succ_adj_of_nat {G : SimpleGraph V} {N : ℕ} (φ : Fin (N + 2) ≃ V)
    (hstep : ∀ t : ℕ, ∀ ht : t + 1 < N + 2, G.Adj (φ ⟨t, by omega⟩) (φ ⟨t + 1, ht⟩))
    (hwrap : G.Adj (φ ⟨N + 1, by omega⟩) (φ ⟨0, by omega⟩)) :
    ∀ t : Fin (N + 2), G.Adj (φ t) (φ (t + 1)) := fun ⟨t, ht⟩ ↦ by
  by_cases h : t + 1 < N + 2
  · have h1 : (⟨t, ht⟩ + 1 : Fin (N + 2)) = ⟨t + 1, h⟩ := by ext; rw [fin_add_one_val]; simp [h]
    rw [h1]; exact hstep t h
  · have htN : t = N + 1 := by omega
    subst htN
    have h1 : (⟨N + 1, ht⟩ + 1 : Fin (N + 2)) = ⟨0, by omega⟩ := by
      ext; rw [fin_add_one_val]; simp
    rw [h1]; exact hwrap

lemma isPerfectMatchingSet_of_invol {G : SimpleGraph V} (partner : V → V)
    (hadj : ∀ v : V, G.Adj v (partner v)) (hinvol : ∀ v : V, partner (partner v) = v) :
    IsPerfectMatchingSet G {e | ∃ v : V, e = s(v, partner v)} := by
  refine ⟨fun e ⟨v, hv⟩ ↦ hv ▸ hadj v, fun v ↦ ⟨partner v, ⟨v, rfl⟩, fun w ⟨x, hx⟩ ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, ← h1]
  · rw [h2, h1, hinvol x]

lemma not_cyc_adj_of_lt {N : ℕ} (φ : Fin (N + 2) ≃ V)
    {u v : V} {a b : ℕ} (ha : (φ.symm u).1 = a) (hb : (φ.symm v).1 = b)
    (hlt : a + 1 < b) (hbound : b < N + 1 ∨ 0 < a) :
    ¬ (cycleGraph (N + 2)).Adj (φ.symm u) (φ.symm v) := by
  refine not_cycleGraph_adj_of_val ?_ ?_
  · have hlt' : (φ.symm u).1 + 1 < N + 2 := by omega
    rw [Nat.mod_eq_of_lt hlt']; omega
  · by_cases hb' : (φ.symm v).1 + 1 < N + 2
    · rw [Nat.mod_eq_of_lt hb']; omega
    · have hbn : (φ.symm v).1 = N + 1 := by omega
      rw [hbn, Nat.mod_self]; omega

lemma not_cyc_adj_of_gt {N : ℕ} (φ : Fin (N + 2) ≃ V)
    {u v : V} {a b : ℕ} (ha : (φ.symm u).1 = a) (hb : (φ.symm v).1 = b)
    (hgt : b + 1 < a) (hbound : a < N + 1 ∨ 0 < b) :
    ¬ (cycleGraph (N + 2)).Adj (φ.symm u) (φ.symm v) :=
  fun h ↦ not_cyc_adj_of_lt φ hb ha hgt hbound h.symm

end Helpers

/-! ### 2. Grid, Ladder, Möbius Ladder, and Quasi-Ladder Graphs -/

section Families

/-- The $2 \times m$ grid graph $P_2 \square P_m$ on `Fin 2 × Fin m`. -/
def gridGraph (m : ℕ) : SimpleGraph (Fin 2 × Fin m) where
  Adj p q := (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1))
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun p h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2 | h2⟩ <;> omega⟩

@[simp, grind =] lemma gridGraph_adj {m : ℕ} {p q : Fin 2 × Fin m} :
    (gridGraph m).Adj p q ↔
      (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) := Iff.rfl

/-- Graph obtained from the $2 \times m$ grid $P_2 \square P_m$ by attaching a 4-vertex cap graph
`cap` on `Fin 2 × Fin 2` to the four corner vertices `(r, 0)` and `(r, m - 1)`. -/
def gridWithCap (m : ℕ) (cap : SimpleGraph (Fin 2 × Fin 2)) :
    SimpleGraph ((Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2)) where
  Adj x y := match x, y with
    | Sum.inl p, Sum.inl q => (gridGraph m).Adj p q
    | Sum.inr p, Sum.inr q => cap.Adj p q
    | Sum.inl p, Sum.inr q => p.1 = q.1 ∧ ((q.2 = 0 ∧ p.2.1 = 0) ∨ (q.2 = 1 ∧ p.2.1 + 1 = m))
    | Sum.inr q, Sum.inl p => p.1 = q.1 ∧ ((q.2 = 0 ∧ p.2.1 = 0) ∨ (q.2 = 1 ∧ p.2.1 + 1 = m))
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl p => exact (gridGraph m).loopless.irrefl p h
    | inr p => exact cap.loopless.irrefl p h⟩

@[simp] lemma gridWithCap_adj_inl_inl (m : ℕ) (cap : SimpleGraph (Fin 2 × Fin 2))
    (p q : Fin 2 × Fin m) :
    (gridWithCap m cap).Adj (Sum.inl p) (Sum.inl q) ↔ (gridGraph m).Adj p q := Iff.rfl
@[simp] lemma gridWithCap_adj_inr_inr (m : ℕ) (cap : SimpleGraph (Fin 2 × Fin 2))
    (p q : Fin 2 × Fin 2) :
    (gridWithCap m cap).Adj (Sum.inr p) (Sum.inr q) ↔ cap.Adj p q := Iff.rfl
@[simp] lemma gridWithCap_adj_inl_inr (m : ℕ) (cap : SimpleGraph (Fin 2 × Fin 2))
    (p : Fin 2 × Fin m) (q : Fin 2 × Fin 2) :
    (gridWithCap m cap).Adj (Sum.inl p) (Sum.inr q) ↔
      p.1 = q.1 ∧ ((q.2 = 0 ∧ p.2.1 = 0) ∨ (q.2 = 1 ∧ p.2.1 + 1 = m)) := Iff.rfl
@[simp] lemma gridWithCap_adj_inr_inl (m : ℕ) (cap : SimpleGraph (Fin 2 × Fin 2))
    (q : Fin 2 × Fin 2) (p : Fin 2 × Fin m) :
    (gridWithCap m cap).Adj (Sum.inr q) (Sum.inl p) ↔
      p.1 = q.1 ∧ ((q.2 = 0 ∧ p.2.1 = 0) ∨ (q.2 = 1 ∧ p.2.1 + 1 = m)) := Iff.rfl

/-- The 4-cycle on `Fin 2 × Fin 2` missing the diagonals `(0,0)-(1,1)` and `(1,0)-(0,1)`. -/
def ladderCap : SimpleGraph (Fin 2 × Fin 2) where
  Adj p q := (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, _⟩ ↦ h1 rfl) (fun ⟨_, h2⟩ ↦ h2 rfl)⟩

@[simp] lemma ladderCap_adj (p q : Fin 2 × Fin 2) :
    ladderCap.Adj p q ↔ (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) := Iff.rfl

/-- The 4-cycle on `Fin 2 × Fin 2` missing the horizontal edges `(0,0)-(0,1)` and `(1,0)-(1,1)`. -/
def mobiusCap : SimpleGraph (Fin 2 × Fin 2) where
  Adj p q := p.1 ≠ q.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

@[simp] lemma mobiusCap_adj (p q : Fin 2 × Fin 2) : mobiusCap.Adj p q ↔ p.1 ≠ q.1 := Iff.rfl

/-- The 4-cycle on `Fin 2 × Fin 2` missing the vertical edges `(0,0)-(1,0)` and `(0,1)-(1,1)`. -/
def quasiCap : SimpleGraph (Fin 2 × Fin 2) where
  Adj p q := p.2 ≠ q.2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

@[simp] lemma quasiCap_adj (p q : Fin 2 × Fin 2) : quasiCap.Adj p q ↔ p.2 ≠ q.2 := Iff.rfl

/-- The ladder graph $L_{2(m+2)}$ (prism $P_2 \square C_{m+2}$) obtained from $P_2 \square P_m$
by attaching the 4-cycle on `Fin 2 × Fin 2` missing the edges $u'_1 v'_2$ and $u'_2 v'_1$. -/
def ladderGraph (m : ℕ) : SimpleGraph ((Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2)) :=
  gridWithCap m ladderCap
lemma ladderGraph_def (m : ℕ) : ladderGraph m = gridWithCap m ladderCap := rfl
@[simp] lemma ladderGraph_adj (m : ℕ) (x y : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2)) :
    (ladderGraph m).Adj x y ↔ (gridWithCap m ladderCap).Adj x y := Iff.rfl

/-- The Möbius ladder graph $ML_{2(m+2)}$ obtained from $P_2 \square P_m$ by attaching the
4-cycle on `Fin 2 × Fin 2` missing the edges $u'_1 v'_1$ and $u'_2 v'_2$. -/
def mobiusLadderGraph (m : ℕ) : SimpleGraph ((Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2)) :=
  gridWithCap m mobiusCap
lemma mobiusLadderGraph_def (m : ℕ) : mobiusLadderGraph m = gridWithCap m mobiusCap := rfl
@[simp] lemma mobiusLadderGraph_adj (m : ℕ) (x y : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2)) :
    (mobiusLadderGraph m).Adj x y ↔ (gridWithCap m mobiusCap).Adj x y := Iff.rfl

/-- The quasi-ladder graph $QL_{2(m+2)}$ obtained from $P_2 \square P_m$ by attaching the
4-cycle on `Fin 2 × Fin 2` missing the edges $u'_1 u'_2$ and $v'_1 v'_2$. -/
def quasiLadderGraph (m : ℕ) : SimpleGraph ((Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2)) :=
  gridWithCap m quasiCap
lemma quasiLadderGraph_def (m : ℕ) : quasiLadderGraph m = gridWithCap m quasiCap := rfl
@[simp] lemma quasiLadderGraph_adj (m : ℕ) (x y : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2)) :
    (quasiLadderGraph m).Adj x y ↔ (gridWithCap m quasiCap).Adj x y := Iff.rfl

lemma gridGraph_neighborSet_eq {m : ℕ} (hm : 2 ≤ m) (r : Fin 2) (j : Fin m) :
    (j.1 = 0 → (gridGraph m).neighborSet (r, j) = {(1 - r, j), (r, ⟨1, by omega⟩)}) ∧
    (j.1 ≠ 0 → j.1 + 1 = m →
      (gridGraph m).neighborSet (r, j) = {(1 - r, j), (r, ⟨j.1 - 1, by omega⟩)}) ∧
    (∀ (_hj0 : j.1 ≠ 0) (hjm : j.1 + 1 ≠ m), (gridGraph m).neighborSet (r, j) =
      {(1 - r, j), (r, ⟨j.1 - 1, by omega⟩),
        (r, ⟨j.1 + 1, Nat.lt_of_le_of_ne j.2 hjm⟩)}) := by
  have hriff : ∀ r' : Fin 2, r ≠ r' ↔ r' = 1 - r := fun r' ↦ by
    fin_cases r <;> fin_cases r' <;> decide
  refine ⟨fun hj0 ↦ ?_, fun hj0 hjm ↦ ?_, fun hj0 hjm ↦ ?_⟩ <;> ext ⟨r', j'⟩ <;>
    simp only [mem_neighborSet, gridGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, Fin.ext_iff, hriff]
  · refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2.symm⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.elim (fun h' ↦ ?_) (fun h' ↦ ?_)⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2.symm⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, Or.inl ?_⟩)⟩
    · change j.1 + 1 = j'.1 at h'; omega
    · exfalso; change j'.1 + 1 = j.1 at h'; omega
    · change j'.1 = 1 at h2; omega
  · refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2.symm⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.elim (fun h' ↦ ?_) (fun h' ↦ ?_)⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2.symm⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, Or.inr ?_⟩)⟩
    · exfalso; change j.1 + 1 = j'.1 at h'; omega
    · change j'.1 + 1 = j.1 at h'; omega
    · change j'.1 = j.1 - 1 at h2; omega
  · refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2.symm⟩)
        (fun ⟨h1, h2⟩ ↦ h2.elim (fun h' ↦ Or.inr (Or.inr ⟨h1.symm, ?_⟩))
          (fun h' ↦ Or.inr (Or.inl ⟨h1.symm, ?_⟩))),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2.symm⟩) (fun h' ↦ h'.elim
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, Or.inr ?_⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, Or.inl ?_⟩))⟩
    · change j.1 + 1 = j'.1 at h'; exact h'.symm
    · change j'.1 + 1 = j.1 at h'; omega
    · change j'.1 = j.1 - 1 at h2; omega
    · change j'.1 = j.1 + 1 at h2; exact h2.symm

private lemma isCubic_gridWithCap {m : ℕ} (hm : 2 ≤ m) {cap : SimpleGraph (Fin 2 × Fin 2)}
    (hcap : ∀ p : Fin 2 × Fin 2, (cap.neighborSet p).encard = 2) :
    IsCubic (gridWithCap m cap) := by
  have hrne : ∀ r : Fin 2, r ≠ 1 - r := fun r ↦ by fin_cases r <;> decide
  intro v; rcases v with ⟨r, j⟩ | ⟨r, c⟩
  · have hG := gridGraph_neighborSet_eq hm r j
    by_cases hj0 : j.1 = 0
    · have hN : (gridWithCap m cap).neighborSet (Sum.inl (r, j)) =
          insert (Sum.inr (r, 0)) (Sum.inl '' (gridGraph m).neighborSet (r, j)) := by
        ext x; rcases x with p | ⟨r', c'⟩
        · simp [mem_neighborSet, gridWithCap]
        · simp only [mem_neighborSet, gridWithCap, Set.mem_insert_iff, Set.mem_image,
            reduceCtorEq, and_false, exists_false, or_false, Sum.inr.injEq, Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.elim And.left fun ⟨_, hm1⟩ ↦ by omega⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1.symm, Or.inl ⟨h2, hj0⟩⟩⟩
      rw [hN, Set.encard_insert_of_notMem (by simp), Sum.inl_injective.encard_image, hG.1 hj0]
      exact congrArg (· + 1) (Set.encard_pair (fun h ↦ hrne r (congrArg Prod.fst h).symm))
    · by_cases hjm : j.1 + 1 = m
      · have hN : (gridWithCap m cap).neighborSet (Sum.inl (r, j)) =
            insert (Sum.inr (r, 1)) (Sum.inl '' (gridGraph m).neighborSet (r, j)) := by
          ext x; rcases x with p | ⟨r', c'⟩
          · simp [mem_neighborSet, gridWithCap]
          · simp only [mem_neighborSet, gridWithCap, Set.mem_insert_iff, Set.mem_image,
              reduceCtorEq, and_false, exists_false, or_false, Sum.inr.injEq, Prod.mk.injEq]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.elim (fun ⟨_, h0⟩ ↦ by omega) And.left⟩,
              fun ⟨h1, h2⟩ ↦ ⟨h1.symm, Or.inr ⟨h2, hjm⟩⟩⟩
        rw [hN, Set.encard_insert_of_notMem (by simp), Sum.inl_injective.encard_image,
          hG.2.1 hj0 hjm]
        exact congrArg (· + 1) (Set.encard_pair (fun h ↦ hrne r (congrArg Prod.fst h).symm))
      · have hN : (gridWithCap m cap).neighborSet (Sum.inl (r, j)) =
            Sum.inl '' (gridGraph m).neighborSet (r, j) := by
          ext x; rcases x with p | ⟨r', c'⟩
          · simp [mem_neighborSet, gridWithCap]
          · simp only [mem_neighborSet, gridWithCap, Set.mem_image, reduceCtorEq, and_false,
              exists_false, iff_false]
            rintro ⟨_, ⟨_, h0⟩ | ⟨_, hm1⟩⟩ <;> tauto
        rw [hN, Sum.inl_injective.encard_image, hG.2.2 hj0 hjm]
        exact Set.encard_eq_three.mpr ⟨_, _, _,
          (fun h ↦ hrne r (congrArg Prod.fst h).symm),
          (fun h ↦ hrne r (congrArg Prod.fst h).symm),
          (fun h ↦ by have := congrArg (fun p : Fin 2 × Fin m ↦ p.2.1) h; dsimp at this; omega),
          rfl⟩
  · let j₀ : Fin m := if c = 0 then ⟨0, by omega⟩ else ⟨m - 1, by omega⟩
    have hN : (gridWithCap m cap).neighborSet (Sum.inr (r, c)) =
        insert (Sum.inl (r, j₀)) (Sum.inr '' cap.neighborSet (r, c)) := by
      ext x; rcases x with ⟨r', j'⟩ | q
      · simp only [mem_neighborSet, gridWithCap, Set.mem_insert_iff, Set.mem_image,
          Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, or_false]
        fin_cases c
        · have hj₀ : j₀ = ⟨0, by omega⟩ := rfl
          rw [hj₀]
          refine and_congr_right fun _ ↦
            ⟨fun h ↦ Fin.ext (h.elim (fun ⟨_, h0⟩ ↦ h0) fun ⟨h0, _⟩ ↦ by cases h0),
             fun h ↦ Or.inl ⟨rfl, congrArg Fin.val h⟩⟩
        · have hj₀ : j₀ = ⟨m - 1, by omega⟩ := ite_eq_right_iff.mpr fun h ↦ by
            have := congrArg Fin.val h; contradiction
          rw [hj₀]
          refine and_congr_right fun _ ↦
            ⟨fun h ↦ Fin.ext (h.elim (fun ⟨h0, _⟩ ↦ by cases h0)
                fun ⟨_, hm1⟩ ↦ by change j'.1 = m - 1; omega),
             fun h ↦ Or.inr ⟨rfl, by have := congrArg Fin.val h; dsimp at this; omega⟩⟩
      · simp [mem_neighborSet, gridWithCap]
    rw [hN, Set.encard_insert_of_notMem (by simp), Sum.inr_injective.encard_image, hcap (r, c)]
    rfl

/-- For every `m ≥ 2`, `ladderGraph m` is cubic. -/
theorem isCubic_ladderGraph {m : ℕ} (hm : 2 ≤ m) : IsCubic (ladderGraph m) := by
  refine isCubic_gridWithCap hm fun ⟨r, c⟩ ↦ Set.encard_eq_two.mpr
    ⟨(1 - r, c), (r, 1 - c), by fin_cases r <;> fin_cases c <;> decide, ?_⟩
  ext ⟨r', c'⟩; fin_cases r <;> fin_cases c <;> fin_cases r' <;> fin_cases c' <;> simp [ladderCap]

/-- For every `m ≥ 2`, `mobiusLadderGraph m` is cubic. -/
theorem isCubic_mobiusLadderGraph {m : ℕ} (hm : 2 ≤ m) : IsCubic (mobiusLadderGraph m) := by
  refine isCubic_gridWithCap hm fun ⟨r, c⟩ ↦ Set.encard_eq_two.mpr
    ⟨(1 - r, 0), (1 - r, 1), by simp, ?_⟩
  ext ⟨r', c'⟩; fin_cases r <;> fin_cases c <;> fin_cases r' <;> fin_cases c' <;> simp [mobiusCap]

/-- For every `m ≥ 2`, `quasiLadderGraph m` is cubic. -/
theorem isCubic_quasiLadderGraph {m : ℕ} (hm : 2 ≤ m) : IsCubic (quasiLadderGraph m) := by
  refine isCubic_gridWithCap hm fun ⟨r, c⟩ ↦ Set.encard_eq_two.mpr
    ⟨(0, 1 - c), (1, 1 - c), by simp, ?_⟩
  ext ⟨r', c'⟩; fin_cases r <;> fin_cases c <;> fin_cases r' <;> fin_cases c' <;> simp [quasiCap]

/-- A finite graph is a ladder $L_{2(m+2)}$ ($m \ge 2$) if it is isomorphic to `ladderGraph m`. -/
def IsLadder {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g ladderGraph m)
lemma isLadder_def {V : Type*} (G : SimpleGraph V) :
    IsLadder G = ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g ladderGraph m) := rfl
@[simp, grind =] lemma isLadder_iff {V : Type*} (G : SimpleGraph V) :
    IsLadder G ↔ ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g ladderGraph m) := Iff.rfl

/-- A finite graph is a Möbius ladder $ML_{2(m+2)}$ ($m \ge 2$) if it is isomorphic to
`mobiusLadderGraph m`. -/
def IsMobiusLadder {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g mobiusLadderGraph m)
lemma isMobiusLadder_def {V : Type*} (G : SimpleGraph V) :
    IsMobiusLadder G = ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g mobiusLadderGraph m) := rfl
@[simp, grind =] lemma isMobiusLadder_iff {V : Type*} (G : SimpleGraph V) :
    IsMobiusLadder G ↔ ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g mobiusLadderGraph m) := Iff.rfl

/-- A finite graph is a quasi-ladder $QL_{2(m+2)}$ ($m \ge 2$) if it is isomorphic to
`quasiLadderGraph m`. -/
def IsQuasiLadder {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g quasiLadderGraph m)
lemma isQuasiLadder_def {V : Type*} (G : SimpleGraph V) :
    IsQuasiLadder G = ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g quasiLadderGraph m) := rfl
@[simp, grind =] lemma isQuasiLadder_iff {V : Type*} (G : SimpleGraph V) :
    IsQuasiLadder G ↔ ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g quasiLadderGraph m) := Iff.rfl

/-- Graph isomorphisms preserve `IsLadder`. -/
lemma iso_isLadder_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsLadder G ↔ IsLadder H :=
  ⟨fun ⟨m, hm, ⟨φ⟩⟩ ↦ ⟨m, hm, ⟨e.symm.trans φ⟩⟩, fun ⟨m, hm, ⟨φ⟩⟩ ↦ ⟨m, hm, ⟨e.trans φ⟩⟩⟩

/-- Graph isomorphisms preserve `IsMobiusLadder`. -/
lemma iso_isMobiusLadder_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsMobiusLadder G ↔ IsMobiusLadder H :=
  ⟨fun ⟨m, hm, ⟨φ⟩⟩ ↦ ⟨m, hm, ⟨e.symm.trans φ⟩⟩, fun ⟨m, hm, ⟨φ⟩⟩ ↦ ⟨m, hm, ⟨e.trans φ⟩⟩⟩

/-- Graph isomorphisms preserve `IsQuasiLadder`. -/
lemma iso_isQuasiLadder_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsQuasiLadder G ↔ IsQuasiLadder H :=
  ⟨fun ⟨m, hm, ⟨φ⟩⟩ ↦ ⟨m, hm, ⟨e.symm.trans φ⟩⟩, fun ⟨m, hm, ⟨φ⟩⟩ ↦ ⟨m, hm, ⟨e.trans φ⟩⟩⟩

end Families

/-! ### 3. Claim 1 for Ladders and Möbius Ladders -/

section LaddersAndMobius

private def prismGraph (m : ℕ) : SimpleGraph (Fin 2 × Fin (m + 2)) where
  Adj p q := (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ (cycleGraph (m + 2)).Adj p.2 q.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨h1, _⟩ ↦ h1 rfl)
    (fun ⟨_, h2⟩ ↦ (cycleGraph (m + 2)).loopless.irrefl p.2 h2)⟩

private lemma isCubic_prismGraph {m : ℕ} (hm : 2 ≤ m) : IsCubic (prismGraph m) := by
  intro ⟨r, i⟩
  have h1ne : (1 : Fin (m + 2)) ≠ -1 := by
    intro h; have := congrArg Fin.val h; simp [Fin.val_neg] at this; omega
  refine encard_eq_three_of_triple (a := (1 - r, i)) (b := (r, i - 1)) (c := (r, i + 1))
    (by intro h; have := congrArg Prod.fst h; fin_cases r <;> simp at this)
    (by intro h; have := congrArg Prod.fst h; fin_cases r <;> simp at this)
    (by intro h; have h2 : i - 1 = i + 1 := congrArg Prod.snd h
        apply h1ne; have h3 : (-1 : Fin (m + 2)) = 1 := by
          have : i + (-1) = i + 1 := by simpa [sub_eq_add_neg] using h2
          exact add_left_cancel this
        exact h3.symm) ?_
  ext ⟨r', j⟩
  simp only [mem_neighborSet, prismGraph, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨hr, rfl⟩ | ⟨rfl, hc⟩
    · left; exact ⟨by fin_cases r <;> fin_cases r' <;> simp_all, rfl⟩
    · have hmem : j ∈ (cycleGraph (m + 2)).neighborSet i := hc
      rw [cycleGraph_neighborSet] at hmem
      rcases hmem with rfl | rfl
      · right; left; exact ⟨rfl, rfl⟩
      · right; right; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨by fin_cases r <;> decide, rfl⟩
    · right; exact ⟨rfl, by rw [cycleGraph_adj]; left; simp⟩
    · right; exact ⟨rfl, by rw [cycleGraph_adj]; right; simp⟩

private noncomputable def ladderIsoPrism {m : ℕ} (hm : 2 ≤ m) :
    ladderGraph m ≃g prismGraph m := by
  let e : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) ≃ Fin 2 × Fin (m + 2) :=
    { toFun := fun x ↦ match x with
        | Sum.inl (r, j) => (r, ⟨j.1, by omega⟩)
        | Sum.inr (r, c) => (r, if c = 0 then ⟨m + 1, by omega⟩ else ⟨m, by omega⟩)
      invFun := fun (r, i) ↦
        if hi : i.1 < m then Sum.inl (r, ⟨i.1, hi⟩)
        else if i.1 = m then Sum.inr (r, 1) else Sum.inr (r, 0)
      left_inv := fun x ↦ by
        rcases x with ⟨r, ⟨j, hj⟩⟩ | ⟨r, c⟩
        · simp [hj]
        · fin_cases c <;> simp [show ¬ m + 1 < m by omega]
      right_inv := fun ⟨r, ⟨i, hi⟩⟩ ↦ by
        dsimp; split_ifs with h1 h2
        · rfl
        · exact Prod.ext rfl (Fin.ext (by dsimp; omega))
        · exact Prod.ext rfl (Fin.ext (by dsimp; omega)) }
  refine isoOfBijHomIsCubic (isCubic_ladderGraph hm) (isCubic_prismGraph hm) e fun u v huv ↦ ?_
  have hstep : ∀ {a b : Fin (m + 2)}, a.1 + 1 = b.1 → (cycleGraph (m + 2)).Adj a b := fun h ↦
    cycleGraph_adj.mpr (Or.inr (fin_sub_eq_one_of_succ h))
  have hwrap : (cycleGraph (m + 2)).Adj ⟨0, by omega⟩ ⟨m + 1, by omega⟩ :=
    cycleGraph_adj.mpr (Or.inl fin_sub_eq_one_wrap)
  rcases u with ⟨r₁, j₁⟩ | ⟨r₁, c₁⟩ <;> rcases v with ⟨r₂, j₂⟩ | ⟨r₂, c₂⟩
  · rcases huv with ⟨hr, hj⟩ | ⟨hr, h | h⟩
    · dsimp at hr hj; subst hj; exact Or.inl ⟨hr, rfl⟩
    · dsimp at hr h; subst hr; exact Or.inr ⟨rfl, hstep h⟩
    · dsimp at hr h; subst hr; exact Or.inr ⟨rfl, (hstep h).symm⟩
  · rcases huv with ⟨hr, ⟨hc, hj0⟩ | ⟨hc, hjm⟩⟩
    · dsimp at hr hc; subst hr; subst hc
      refine Or.inr ⟨rfl, ?_⟩
      have he0 : (e (Sum.inl (r₁, j₁))).2 = ⟨0, by omega⟩ := Fin.ext hj0
      rw [he0]; exact hwrap
    · dsimp at hr hc; subst hr; subst hc
      exact Or.inr ⟨rfl, hstep hjm⟩
  · rcases huv with ⟨hr, ⟨hc, hj0⟩ | ⟨hc, hjm⟩⟩
    · dsimp at hr hc; subst hr; subst hc
      refine Or.inr ⟨rfl, ?_⟩
      have he0 : (e (Sum.inl (r₂, j₂))).2 = ⟨0, by omega⟩ := Fin.ext hj0
      rw [he0]; exact hwrap.symm
    · dsimp at hr hc; subst hr; subst hc
      exact Or.inr ⟨rfl, (hstep hjm).symm⟩
  · rcases huv with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · dsimp at hr hc; subst hc; exact Or.inl ⟨hr, rfl⟩
    · dsimp at hr hc; subst hr
      fin_cases c₁ <;> fin_cases c₂
      · exact absurd rfl hc
      · exact Or.inr ⟨rfl, (hstep rfl).symm⟩
      · exact Or.inr ⟨rfl, hstep rfl⟩
      · exact absurd rfl hc

private def prismRot (m : ℕ) (c : Fin (m + 2)) : prismGraph m ≃g prismGraph m where
  toEquiv :=
    { toFun := fun (r, i) ↦ (r, i + c), invFun := fun (r, i) ↦ (r, i - c),
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  map_rel_iff' := fun {p q} ↦ by
    simp only [prismGraph, Equiv.coe_fn_mk, cycleGraph_adj, add_left_inj, add_sub_add_right_eq_sub]

private lemma prismRot_apply (m : ℕ) (c : Fin (m + 2)) (r : Fin 2) (i : Fin (m + 2)) :
    prismRot m c (r, i) = (r, i + c) := rfl

private def prismFlip (m : ℕ) : prismGraph m ≃g prismGraph m where
  toEquiv :=
    { toFun := fun (r, i) ↦ (1 - r, i), invFun := fun (r, i) ↦ (1 - r, i),
      left_inv := fun ⟨r, _⟩ ↦ by fin_cases r <;> rfl,
      right_inv := fun ⟨r, _⟩ ↦ by fin_cases r <;> rfl }
  map_rel_iff' := fun {p q} ↦ by
    rcases p with ⟨r₁, i₁⟩; rcases q with ⟨r₂, i₂⟩
    simp only [prismGraph, Equiv.coe_fn_mk]
    fin_cases r₁ <;> fin_cases r₂ <;> simp

private lemma prismFlip_apply (m : ℕ) (r : Fin 2) (i : Fin (m + 2)) :
    prismFlip m (r, i) = (1 - r, i) := rfl

private lemma hasCircuitHitting_prismGraph {m : ℕ} (hm : 2 ≤ m) :
    HasCircuitHitting (prismGraph m) := by
  let f : Fin ((2 * m + 1) + 3) → Fin 2 × Fin (m + 2) := fun t ↦
    if ht : t.1 < m + 2 then (0, ⟨t.1, ht⟩) else (1, ⟨2 * m + 3 - t.1, by omega⟩)
  let g : Fin 2 × Fin (m + 2) → Fin ((2 * m + 1) + 3) := fun (r, i) ↦
    if r = 0 then ⟨i.1, by omega⟩ else ⟨2 * m + 3 - i.1, by omega⟩
  let φ : Fin ((2 * m + 1) + 3) ≃ Fin 2 × Fin (m + 2) :=
    { toFun := f, invFun := g
      left_inv := fun ⟨t, ht⟩ ↦ Fin.ext (by
        by_cases h1 : t < m + 2
        · simp [f, g, h1]
        · simp [f, g, h1]; omega)
      right_inv := fun ⟨r, ⟨i, hi⟩⟩ ↦ by
        fin_cases r <;> dsimp [f, g]
        · simp [hi]
        · simp [show ¬ 2 * m + 3 - i < m + 2 by omega]; omega }
  have hstep : ∀ {a b : Fin (m + 2)}, a.1 + 1 = b.1 → (cycleGraph (m + 2)).Adj a b := fun h ↦
    cycleGraph_adj.mpr (Or.inr (fin_sub_eq_one_of_succ h))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hadj : ∀ t : Fin ((2 * m + 1) + 3), (prismGraph m).Adj (φ t) (φ (t + 1)) :=
    forall_succ_adj_of_nat φ (fun t ht ↦ by
      by_cases h1 : t + 1 < m + 2
      · have ht0 : t < m + 2 := by omega
        simp only [φ, f, Equiv.coe_fn_mk, ht0, h1, ↓reduceDIte]
        exact Or.inr ⟨rfl, hstep rfl⟩
      · by_cases h2 : t + 1 = m + 2
        · have ht0 : t < m + 2 := by omega
          simp only [φ, f, Equiv.coe_fn_mk, ht0, h1, ↓reduceDIte]
          exact Or.inl ⟨h01, Fin.ext (by dsimp; omega)⟩
        · have ht0 : ¬ t < m + 2 := by omega
          simp only [φ, f, Equiv.coe_fn_mk, ht0, h1, ↓reduceDIte]
          exact Or.inr ⟨rfl, (hstep (by dsimp; omega)).symm⟩)
      (by
        have h2m : ¬ 2 * m + 3 < m + 2 := by omega
        have h0m : (0 : ℕ) < m + 2 := by omega
        simp only [φ, f, Equiv.coe_fn_mk, h2m, h0m, ↓reduceDIte]
        exact Or.inl ⟨h01.symm, Fin.ext (by dsimp; omega)⟩)
  have hcub := isCubic_prismGraph hm
  have hwrap : (cycleGraph (m + 2)).Adj ⟨m + 1, by omega⟩ ⟨0, by omega⟩ :=
    (cycleGraph_adj.mpr (Or.inl fin_sub_eq_one_wrap)).symm
  have hg0 : ∀ i : Fin (m + 2), (g (0, i)).1 = i.1 := fun _ ↦ rfl
  have hg1 : ∀ i : Fin (m + 2), (g (1, i)).1 = 2 * m + 3 - i.1 := fun _ ↦ rfl
  let i1 : Fin (m + 2) := ⟨1, by omega⟩
  let i2 : Fin (m + 2) := ⟨2, by omega⟩
  have hi1 : i1.1 = 1 := rfl
  have hi2 : i2.1 = 2 := rfl
  have hrail : HasCircuitHittingAt (prismGraph m)
      s((0, ⟨m + 1, by omega⟩), (0, ⟨0, by omega⟩)) :=
    hasCircuitHittingAt_of_hamiltonian_bij_four_cycle hcub φ hadj
      (a := (0, i1)) (b := (1, i1)) (c := (1, i2)) (d := (0, i2))
      (Or.inr ⟨rfl, hwrap⟩)
      (not_cyc_adj_of_gt φ (hg0 _) (hg0 _) (by dsimp; omega) (Or.inl (by dsimp; omega)))
      (by simp) (by simp) (by simp [Fin.ext_iff, hi1, hi2]) (by simp [Fin.ext_iff, hi1, hi2])
      (by simp) (by simp) (Or.inl ⟨h01, rfl⟩) (Or.inl ⟨h01.symm, rfl⟩)
      (Or.inr ⟨rfl, hstep rfl⟩) (Or.inr ⟨rfl, (hstep rfl).symm⟩)
      (not_cyc_adj_of_lt φ (hg0 _) (hg1 _) (by rw [hi1]; omega) (Or.inl (by rw [hi1]; omega)))
      (not_cyc_adj_of_gt φ (hg1 _) (hg0 _) (by rw [hi2]; omega) (Or.inr (by rw [hi2]; omega)))
      (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [Fin.ext_iff, hi1] at h2)
      (fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h01 (congrArg Prod.fst h1)
        · simp [Fin.ext_iff] at h2)
  have hrung : HasCircuitHittingAt (prismGraph m) s((0, i1), (1, i1)) :=
    hasCircuitHittingAt_of_hamiltonian_bij_four_cycle hcub φ hadj
      (a := (0, ⟨0, by omega⟩)) (b := (0, ⟨m + 1, by omega⟩))
      (c := (1, ⟨m + 1, by omega⟩)) (d := (1, ⟨0, by omega⟩))
      (Or.inl ⟨h01, rfl⟩)
      (not_cyc_adj_of_lt φ (hg0 _) (hg1 _) (by rw [hi1]; omega) (Or.inl (by rw [hi1]; omega)))
      (by simp [Fin.ext_iff]) (by simp) (by simp) (by simp) (by simp) (by simp [Fin.ext_iff])
      (Or.inr ⟨rfl, hwrap.symm⟩) (Or.inr ⟨rfl, hwrap⟩) (Or.inl ⟨h01, rfl⟩) (Or.inl ⟨h01.symm, rfl⟩)
      (not_cyc_adj_of_lt φ (hg0 _) (hg0 _) (by dsimp; omega) (Or.inl (by dsimp; omega)))
      (not_cyc_adj_of_lt φ (hg1 _) (hg1 _) (by dsimp; omega) (Or.inr (by dsimp; omega)))
      (fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · simp [Fin.ext_iff, hi1] at h1
        · simp [Fin.ext_iff, hi1] at h1; omega)
      (fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h01 (congrArg Prod.fst h1))
  intro e he
  induction e using Sym2.inductionOn with
  | _ p q =>
    rcases p with ⟨r₁, j₁⟩; rcases q with ⟨r₂, j₂⟩
    rcases he with ⟨hr, hi⟩ | ⟨hr, hc⟩
    · dsimp at hr hi; subst hi
      have hrot := ((iso_hasCircuitHittingAt_iff (prismRot m (j₁ - i1)))).mp hrung
      have hsym : Sym2.map (prismRot m (j₁ - i1)) s((0, i1), (1, i1)) = s((r₁, j₁), (r₂, j₁)) := by
        rw [Sym2.map_mk, prismRot_apply, prismRot_apply, show i1 + (j₁ - i1) = j₁ by abel]
        fin_cases r₁ <;> fin_cases r₂ <;> first | exact absurd rfl hr | rfl | exact Sym2.eq_swap
      exact hsym ▸ hrot
    · dsimp at hr hc; subst hr
      rw [cycleGraph_adj] at hc
      have hcase : ∀ (a b : Fin (m + 2)), b - a = 1 →
          HasCircuitHittingAt (prismGraph m) s((r₁, a), (r₁, b)) := fun a b hba ↦ by
        have hrot := ((iso_hasCircuitHittingAt_iff (prismRot m b))).mp hrail
        have ha : (⟨m + 1, by omega⟩ : Fin (m + 2)) + b = a := by
          have hk1 : (⟨m + 1, by omega⟩ : Fin (m + 2)) + 1 = 0 := by
            ext; change (m + 1 + 1 % (m + 2)) % (m + 2) = 0
            rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2), Nat.mod_self]
          rw [sub_eq_iff_eq_add] at hba
          calc (⟨m + 1, by omega⟩ : Fin (m + 2)) + b
              = (⟨m + 1, by omega⟩ + 1) + a := by rw [hba, add_assoc]
            _ = a := by rw [hk1, zero_add]
        have heq0 : Sym2.map (prismRot m b) s((0, ⟨m + 1, by omega⟩), (0, ⟨0, by omega⟩)) =
            s((0, a), (0, b)) := by
          rw [Sym2.map_mk, prismRot_apply, prismRot_apply, ha,
            show (⟨0, by omega⟩ : Fin (m + 2)) + b = b from zero_add b]
        have h0 : HasCircuitHittingAt (prismGraph m) s((0, a), (0, b)) := heq0 ▸ hrot
        fin_cases r₁
        · exact h0
        · have hfl := ((iso_hasCircuitHittingAt_iff (prismFlip m))).mp h0
          have hmap : Sym2.map (prismFlip m) s((0, a), (0, b)) = s((1, a), (1, b)) := by
            rw [Sym2.map_mk, prismFlip_apply, prismFlip_apply]; rfl
          exact hmap ▸ hfl
      rcases hc with h | h
      · rw [Sym2.eq_swap]; exact hcase j₂ j₁ h
      · exact hcase j₁ j₂ h

/-- **Claim 1 (Ladders)**: every ladder graph $L_{2(m+2)}$ ($m \ge 2$) satisfies
`HasCircuitHitting`. -/
theorem hasCircuitHitting_ladderGraph {m : ℕ} (hm : 2 ≤ m) :
    HasCircuitHitting (ladderGraph m) :=
  (iso_hasCircuitHitting_iff (ladderIsoPrism hm)).mpr (hasCircuitHitting_prismGraph hm)

private def mobiusCycleGraph (m : ℕ) : SimpleGraph (Fin (2 * m + 4)) where
  Adj a b := a - b = 1 ∨ b - a = 1 ∨ a - b = ⟨m + 2, by omega⟩
  symm := ⟨fun a b h ↦ by
    rcases h with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · right; right
      have h2k : (⟨m + 2, by omega⟩ : Fin (2 * m + 4)) + ⟨m + 2, by omega⟩ = 0 := by
        ext; rw [Fin.val_add]; change (m + 2 + (m + 2)) % (2 * m + 4) = 0
        rw [show m + 2 + (m + 2) = 2 * m + 4 by omega, Nat.mod_self]
      have hba : b - a = -(a - b) := by abel
      rw [hba, h3]; exact (eq_neg_of_add_eq_zero_left h2k).symm⟩
  loopless := ⟨fun a h ↦ by
    rcases h with h1 | h1 | h1 <;>
      exact absurd (congrArg Fin.val (sub_self a ▸ h1)) (by simp)⟩

private lemma isCubic_mobiusCycleGraph {m : ℕ} (hm : 2 ≤ m) : IsCubic (mobiusCycleGraph m) := by
  let half : Fin (2 * m + 4) := ⟨m + 2, by omega⟩
  have h1val : (1 : Fin (2 * m + 4)).1 = 1 := by simp
  have hm1val : (-1 : Fin (2 * m + 4)).1 = 2 * m + 3 := by rw [Fin.val_neg, h1val]; simp
  have h1ne : (1 : Fin (2 * m + 4)) ≠ -1 := fun h ↦ by
    have := congrArg Fin.val h; rw [h1val, hm1val] at this; omega
  have h1half : (1 : Fin (2 * m + 4)) ≠ half := fun h ↦ by
    have := congrArg Fin.val h; rw [h1val] at this; dsimp [half] at this; omega
  have hm1half : (-1 : Fin (2 * m + 4)) ≠ half := fun h ↦ by
    have := congrArg Fin.val h; rw [hm1val] at this; dsimp [half] at this; omega
  have h2half : half + half = 0 := by
    ext; rw [Fin.val_add]; change (m + 2 + (m + 2)) % (2 * m + 4) = 0
    rw [show m + 2 + (m + 2) = 2 * m + 4 by omega, Nat.mod_self]
  have hneghalf : -half = half := (eq_neg_of_add_eq_zero_left h2half).symm
  intro a
  refine encard_eq_three_of_triple (a := a - 1) (b := a + 1) (c := a + half)
    (fun h ↦ h1ne (add_left_cancel (by simpa [sub_eq_add_neg] using h :
      a + (-1 : Fin (2 * m + 4)) = a + 1)).symm)
    (fun h ↦ hm1half (add_left_cancel (by simpa [sub_eq_add_neg] using h :
      a + (-1 : Fin (2 * m + 4)) = a + half)))
    (fun h ↦ h1half (add_left_cancel h)) ?_
  ext b; simp only [mem_neighborSet, mobiusCycleGraph, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h1 | h2 | h3
    · left; rw [sub_eq_iff_eq_add] at h1; rw [h1]; abel
    · right; left; rw [sub_eq_iff_eq_add] at h2; rw [h2]; abel
    · right; right; rw [show b = a - half by rw [sub_eq_iff_eq_add] at h3; rw [h3]; abel,
        sub_eq_add_neg, hneghalf]
  · rcases h with rfl | rfl | rfl
    · left; abel
    · right; left; abel
    · right; right; rw [sub_add_cancel_left, hneghalf]

private noncomputable def mobiusIsoCycle {m : ℕ} (hm : 2 ≤ m) :
    mobiusLadderGraph m ≃g mobiusCycleGraph m := by
  let e : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) ≃ Fin (2 * m + 4) :=
    { toFun := fun x ↦ match x with
        | Sum.inl (r, j) => if r = 0 then ⟨j.1, by omega⟩ else ⟨m + 2 + j.1, by omega⟩
        | Sum.inr (r, c) => match r, c with
          | ⟨0, _⟩, ⟨0, _⟩ => ⟨2 * m + 3, by omega⟩ | ⟨0, _⟩, ⟨1, _⟩ => ⟨m, by omega⟩
          | ⟨1, _⟩, ⟨0, _⟩ => ⟨m + 1, by omega⟩ | ⟨1, _⟩, ⟨1, _⟩ => ⟨2 * m + 2, by omega⟩
      invFun := fun i ↦
        if h1 : i.1 < m then Sum.inl (0, ⟨i.1, h1⟩) else if i.1 = m then Sum.inr (0, 1)
        else if i.1 = m + 1 then Sum.inr (1, 0)
        else if h2 : i.1 < 2 * m + 2 then Sum.inl (1, ⟨i.1 - (m + 2), by omega⟩)
        else if i.1 = 2 * m + 2 then Sum.inr (1, 1) else Sum.inr (0, 0)
      left_inv := fun x ↦ by
        rcases x with ⟨r, ⟨j, hj⟩⟩ | ⟨r, c⟩
        · fin_cases r
          · simp [hj]
          · simp [show ¬ m + 2 + j < m by omega, show m + 2 + j ≠ m by omega,
              show m + 2 + j ≠ m + 1 by omega, show m + 2 + j < 2 * m + 2 by omega]
        · fin_cases r <;> fin_cases c <;>
            simp [show ¬ 2 * m + 3 < m by omega, show ¬ 2 * m + 2 < m by omega,
              show ¬ m + 1 < m by omega, show 2 * m + 3 ≠ m by omega,
              show 2 * m + 3 ≠ m + 1 by omega, show ¬ 2 * m + 3 < 2 * m + 2 by omega,
              show 2 * m + 2 ≠ m by omega, show 2 * m + 2 ≠ m + 1 by omega]
      right_inv := fun ⟨i, hi⟩ ↦ by
        dsimp; split_ifs with h1 h2 h3 h4 h5
        · simp
        all_goals exact Fin.ext (by simp; omega) }
  refine isoOfBijHomIsCubic (isCubic_mobiusLadderGraph hm) (isCubic_mobiusCycleGraph hm) e
    fun u v huv ↦ ?_
  have hstep : ∀ {a b : Fin (2 * m + 4)}, a.1 + 1 = b.1 → (mobiusCycleGraph m).Adj a b := fun h ↦
    Or.inr (Or.inl (fin_sub_eq_one_of_succ h))
  have hspoke : ∀ {a b : Fin (2 * m + 4)}, a.1 + (m + 2) = b.1 →
      (mobiusCycleGraph m).Adj a b := fun {a b} h ↦
    SimpleGraph.Adj.symm (Or.inr (Or.inr (Fin.ext (by
      rw [Fin.sub_val_of_le (by change a.1 ≤ b.1; omega)]; dsimp; omega))))
  have hwrap : (mobiusCycleGraph m).Adj ⟨0, by omega⟩ ⟨2 * m + 3, by omega⟩ :=
    Or.inl fin_sub_eq_one_wrap
  have hinl_inr : ∀ (r₁ : Fin 2) (j₁ : Fin m) (r₂ c₂ : Fin 2),
      (mobiusLadderGraph m).Adj (Sum.inl (r₁, j₁)) (Sum.inr (r₂, c₂)) →
      (mobiusCycleGraph m).Adj (e (Sum.inl (r₁, j₁))) (e (Sum.inr (r₂, c₂))) := by
    rintro r₁ j₁ r₂ c₂ ⟨hr, ⟨hc, hj0⟩ | ⟨hc, hjm⟩⟩ <;> (dsimp at hr hc; subst hr; subst hc)
    · rcases r₁ with ⟨_ | _ | _, _⟩
      · have hj0' : j₁.1 = 0 := hj0
        have he0 : e (Sum.inl (⟨0, by decide⟩, j₁)) = ⟨0, by omega⟩ := Fin.ext (by simp [e, hj0'])
        have he0' : e (Sum.inr (⟨0, by decide⟩, 0)) = ⟨2 * m + 3, by omega⟩ := rfl
        rw [he0, he0']; exact hwrap
      · have hj0' : j₁.1 = 0 := hj0
        have he1 : e (Sum.inl (⟨1, by decide⟩, j₁)) = ⟨m + 2, by omega⟩ :=
          Fin.ext (by dsimp [e]; simp [hj0'])
        have he1' : e (Sum.inr (⟨1, by decide⟩, 0)) = ⟨m + 1, by omega⟩ := rfl
        rw [he1, he1']; exact (hstep rfl).symm
      · omega
    · rcases r₁ with ⟨_ | _ | _, _⟩
      · have hjm' : j₁.1 + 1 = m := hjm
        have he0 : e (Sum.inl (⟨0, by decide⟩, j₁)) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp [e]; omega)
        have he0' : e (Sum.inr (⟨0, by decide⟩, 1)) = ⟨m, by omega⟩ := rfl
        rw [he0, he0']; exact hstep (by dsimp; omega)
      · have hjm' : j₁.1 + 1 = m := hjm
        have he1 : e (Sum.inl (⟨1, by decide⟩, j₁)) = ⟨2 * m + 1, by omega⟩ :=
          Fin.ext (by dsimp [e]; omega)
        have he1' : e (Sum.inr (⟨1, by decide⟩, 1)) = ⟨2 * m + 2, by omega⟩ := rfl
        rw [he1, he1']; exact hstep rfl
      · omega
  rcases u with ⟨r₁, j₁⟩ | ⟨r₁, c₁⟩ <;> rcases v with ⟨r₂, j₂⟩ | ⟨r₂, c₂⟩
  · rcases huv with ⟨hr, hj⟩ | ⟨hr, h | h⟩
    · dsimp at hr hj; subst hj
      rcases r₁ with ⟨_ | _ | _, _⟩ <;> rcases r₂ with ⟨_ | _ | _, _⟩
      · exact absurd rfl hr
      · exact hspoke (by simp [e]; omega)
      · omega
      · exact (hspoke (by simp [e]; omega)).symm
      · exact absurd rfl hr
      all_goals omega
    · dsimp at hr h; subst hr
      rcases r₁ with ⟨_ | _ | _, _⟩ <;> exact hstep (by simp [e]; omega)
    · dsimp at hr h; subst hr
      rcases r₁ with ⟨_ | _ | _, _⟩ <;> exact (hstep (by simp [e]; omega)).symm
  · exact hinl_inr r₁ j₁ r₂ c₂ huv
  · exact (hinl_inr r₂ j₂ r₁ c₁ huv).symm
  · have hradj : r₁ ≠ r₂ := huv
    have hr01 : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r ↦ by fin_cases r <;> tauto
    have hc_adj : ∀ c₁' c₂' : Fin 2,
        (mobiusCycleGraph m).Adj (e (Sum.inr (0, c₁'))) (e (Sum.inr (1, c₂'))) := fun c₁' c₂' ↦ by
      rcases hr01 c₁' with rfl | rfl <;> rcases hr01 c₂' with rfl | rfl
      · exact (hspoke (by change (m + 1) + (m + 2) = 2 * m + 3; omega)).symm
      · exact (hstep (by change (2 * m + 2) + 1 = 2 * m + 3; omega)).symm
      · exact hstep (by change m + 1 = m + 1; omega)
      · exact hspoke (by change m + (m + 2) = 2 * m + 2; omega)
    rcases hr01 r₁ with rfl | rfl <;> rcases hr01 r₂ with rfl | rfl
    · exact absurd rfl hradj
    · exact hc_adj c₁ c₂
    · exact (hc_adj c₂ c₁).symm
    · exact absurd rfl hradj

private def mobiusShift (m : ℕ) (c : Fin (2 * m + 4)) :
    mobiusCycleGraph m ≃g mobiusCycleGraph m where
  toEquiv :=
    { toFun := fun a ↦ a + c, invFun := fun a ↦ a - c,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  map_rel_iff' := fun {a b} ↦ by
    simp only [mobiusCycleGraph, Equiv.coe_fn_mk, add_sub_add_right_eq_sub]

private lemma mobiusShift_apply (m : ℕ) (c a : Fin (2 * m + 4)) :
    mobiusShift m c a = a + c := rfl

private lemma hasCircuitHitting_mobiusCycleGraph {m : ℕ} (hm : 2 ≤ m) :
    HasCircuitHitting (mobiusCycleGraph m) := by
  let f : Fin ((2 * m + 1) + 3) → Fin (2 * m + 4) := fun t ↦
    if t.1 ≤ 1 then ⟨t.1, by omega⟩
    else if t.1 ≤ m + 3 then ⟨m + 5 - t.1, by omega⟩
    else ⟨t.1, by omega⟩
  have hf_val : ∀ t : Fin ((2 * m + 1) + 3),
      (f t).1 = if t.1 ≤ 1 then t.1 else if t.1 ≤ m + 3 then m + 5 - t.1 else t.1 := fun t ↦ by
    dsimp [f]; split_ifs <;> rfl
  let φ : Fin ((2 * m + 1) + 3) ≃ Fin (2 * m + 4) :=
    { toFun := f, invFun := f,
      left_inv := fun ⟨t, ht⟩ ↦ Fin.ext (by rw [hf_val, hf_val]; split_ifs <;> omega),
      right_inv := fun ⟨t, ht⟩ ↦ Fin.ext (by rw [hf_val, hf_val]; split_ifs <;> omega) }
  have hstep : ∀ {a b : Fin (2 * m + 4)}, a.1 + 1 = b.1 → (mobiusCycleGraph m).Adj a b := fun h ↦
    Or.inr (Or.inl (fin_sub_eq_one_of_succ h))
  have hspoke : ∀ {a b : Fin (2 * m + 4)}, a.1 + (m + 2) = b.1 →
      (mobiusCycleGraph m).Adj a b := fun {a b} h ↦
    SimpleGraph.Adj.symm (Or.inr (Or.inr (Fin.ext (by
      rw [Fin.sub_val_of_le (by change a.1 ≤ b.1; omega)]; dsimp; omega))))
  have hwrap : (mobiusCycleGraph m).Adj ⟨2 * m + 3, by omega⟩ ⟨0, by omega⟩ :=
    SimpleGraph.Adj.symm (Or.inl fin_sub_eq_one_wrap)
  have hadj : ∀ t : Fin ((2 * m + 1) + 3),
      (mobiusCycleGraph m).Adj (φ t) (φ (t + 1)) :=
    forall_succ_adj_of_nat φ (fun t ht ↦ by
      change (mobiusCycleGraph m).Adj (f ⟨t, by omega⟩) (f ⟨t + 1, ht⟩)
      by_cases h0 : t = 0
      · exact hstep (by rw [hf_val, hf_val]; dsimp; split_ifs <;> omega)
      · by_cases h1 : t = 1
        · exact hspoke (by rw [hf_val, hf_val]; dsimp; split_ifs <;> omega)
        · by_cases h2 : t ≤ m + 2
          · exact (hstep (by rw [hf_val, hf_val]; dsimp; split_ifs <;> omega)).symm
          · by_cases h3 : t = m + 3
            · exact hspoke (by rw [hf_val, hf_val]; dsimp; split_ifs <;> omega)
            · exact hstep (by rw [hf_val, hf_val]; dsimp; split_ifs <;> omega))
      (by
        change (mobiusCycleGraph m).Adj (f ⟨2 * m + 3, by omega⟩) (f ⟨0, by omega⟩)
        have hf1 : f ⟨2 * m + 3, by omega⟩ = ⟨2 * m + 3, by omega⟩ :=
          Fin.ext (by rw [hf_val]; dsimp; split_ifs <;> omega)
        have hf2 : f ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by rw [hf_val]; rfl)
        rw [hf1, hf2]
        exact hwrap)
  have hcub := isCubic_mobiusCycleGraph hm
  let u0 : Fin (2 * m + 4) := ⟨0, by omega⟩; let u1 : Fin (2 * m + 4) := ⟨1, by omega⟩
  let u2 : Fin (2 * m + 4) := ⟨2, by omega⟩; let uk : Fin (2 * m + 4) := ⟨m + 2, by omega⟩
  let uk1 : Fin (2 * m + 4) := ⟨m + 3, by omega⟩; let uk2 : Fin (2 * m + 4) := ⟨m + 4, by omega⟩
  let ukm1 : Fin (2 * m + 4) := ⟨m + 1, by omega⟩
  let ulast : Fin (2 * m + 4) := ⟨2 * m + 3, by omega⟩
  have hv0 : (φ.symm u0).1 = 0 := by change (f u0).1 = 0; rw [hf_val]; rfl
  have hv1 : (φ.symm u1).1 = 1 := by change (f u1).1 = 1; rw [hf_val]; rfl
  have hv2 : (φ.symm u2).1 = m + 3 := by change (f u2).1 = m + 3; rw [hf_val]; dsimp [u2]; omega
  have hvk : (φ.symm uk).1 = 3 := by
    change (f uk).1 = 3; rw [hf_val]; dsimp [uk]; split_ifs <;> omega
  have hvk1 : (φ.symm uk1).1 = 2 := by
    change (f uk1).1 = 2; rw [hf_val]; dsimp [uk1]; split_ifs <;> omega
  have hvk2 : (φ.symm uk2).1 = m + 4 := by
    change (f uk2).1 = m + 4; rw [hf_val]; dsimp [uk2]; split_ifs <;> omega
  have hvkm1 : (φ.symm ukm1).1 = 4 := by
    change (f ukm1).1 = 4; rw [hf_val]; dsimp [ukm1]; split_ifs <;> omega
  have hvlast : (φ.symm ulast).1 = 2 * m + 3 := by
    change (f ulast).1 = 2 * m + 3; rw [hf_val]; dsimp [ulast]; split_ifs <;> omega
  have hsp : HasCircuitHittingAt (mobiusCycleGraph m) s(u0, uk) :=
    hasCircuitHittingAt_of_hamiltonian_bij_four_cycle hcub φ hadj
      (a := u1) (b := u2) (c := uk2) (d := uk1) (hspoke (by dsimp [u0, uk]; omega))
      (not_cyc_adj_of_lt φ hv0 hvk (by omega) (Or.inl (by omega)))
      (by simp [Fin.ext_iff, u1, u2]) (by simp [Fin.ext_iff, u1, uk2])
      (by simp [Fin.ext_iff, u1, uk1]) (by simp [Fin.ext_iff, u2, uk2])
      (by simp [Fin.ext_iff, u2, uk1]) (by simp [Fin.ext_iff, uk2, uk1])
      (hstep rfl) (hstep rfl).symm (hspoke (by dsimp [u2, uk2]; omega))
      (by have h : (1 : ℕ) + (m + 2) = m + 3 := by omega
          exact (hspoke (a := u1) (b := uk1) h).symm)
      (not_cyc_adj_of_lt φ hv1 hv2 (by omega) (Or.inl (by omega)))
      (not_cyc_adj_of_gt φ hvk2 hvk1 (by omega) (Or.inr (by omega)))
      (fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [Fin.ext_iff, u0, u1, u2] at h1)
      (fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          simp [Fin.ext_iff, u0, uk1, uk2] at h1)
  have hrim : HasCircuitHittingAt (mobiusCycleGraph m) s(u1, u2) :=
    hasCircuitHittingAt_of_hamiltonian_bij_four_cycle hcub φ hadj
      (a := u0) (b := uk) (c := ukm1) (d := ulast) (hstep rfl)
      (not_cyc_adj_of_lt φ hv1 hv2 (by omega) (Or.inl (by omega)))
      (by simp [Fin.ext_iff, u0, uk]) (by simp [Fin.ext_iff, u0, ukm1])
      (by simp [Fin.ext_iff, u0, ulast]) (by simp [Fin.ext_iff, uk, ukm1])
      (by simp [Fin.ext_iff, uk, ulast]; omega) (by simp [Fin.ext_iff, ukm1, ulast]; omega)
      (hspoke (by dsimp [u0, uk]; omega)) (hspoke (by dsimp [ukm1, ulast]; omega))
      (hstep rfl).symm hwrap
      (not_cyc_adj_of_lt φ hv0 hvk (by omega) (Or.inl (by omega)))
      (not_cyc_adj_of_lt φ hvkm1 hvlast (by omega) (Or.inr (by omega)))
      (fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [Fin.ext_iff, u0, u1, uk] at h1)
      (fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · simp [Fin.ext_iff, u1, ukm1] at h1; omega
        · simp [Fin.ext_iff, u1, ulast] at h1)
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hrim_step : ∀ x y : Fin (2 * m + 4), y - x = 1 →
        HasCircuitHittingAt (mobiusCycleGraph m) s(x, y) := fun x y hxy ↦ by
      let c₁ : Fin (2 * m + 4) := ⟨1, by omega⟩
      let c₂ : Fin (2 * m + 4) := ⟨2, by omega⟩
      have hsh := ((iso_hasCircuitHittingAt_iff (mobiusShift m (x - c₁)))).mp hrim
      have h1 : c₁ + (x - c₁) = x := by abel
      have h2 : c₂ + (x - c₁) = y := by
        have h12 : c₂ - c₁ = 1 := fin_sub_eq_one_of_succ rfl
        rw [sub_eq_iff_eq_add.mp h12, sub_eq_iff_eq_add.mp hxy, add_assoc, h1]
      have hmap : Sym2.map (mobiusShift m (x - c₁)) s(c₁, c₂) = s(x, y) := by
        rw [Sym2.map_mk, mobiusShift_apply, mobiusShift_apply, h1, h2]
      exact hmap ▸ hsh
    rcases he with h1 | h2 | h3
    · rw [Sym2.eq_swap]; exact hrim_step b a h1
    · exact hrim_step a b h2
    · have hsh := ((iso_hasCircuitHittingAt_iff (mobiusShift m b))).mp hsp
      have h0b : (⟨0, by omega⟩ : Fin (2 * m + 4)) + b = b := zero_add b
      have hmap : Sym2.map (mobiusShift m b) s(⟨0, by omega⟩, ⟨m + 2, by omega⟩) = s(a, b) := by
        rw [Sym2.map_mk, mobiusShift_apply, mobiusShift_apply, h0b,
          (sub_eq_iff_eq_add.mp h3).symm, Sym2.eq_swap]
      exact hmap ▸ hsh

/-- **Claim 1 (Möbius ladders)**: every Möbius ladder graph $ML_{2(m+2)}$ ($m \ge 2$) satisfies
`HasCircuitHitting`. -/
theorem hasCircuitHitting_mobiusLadderGraph {m : ℕ} (hm : 2 ≤ m) :
    HasCircuitHitting (mobiusLadderGraph m) :=
  (iso_hasCircuitHitting_iff (mobiusIsoCycle hm)).mpr (hasCircuitHitting_mobiusCycleGraph hm)

end LaddersAndMobius

end Papers.arxiv_2309_06944
