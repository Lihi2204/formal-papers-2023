module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batmend Horoldagva, Chunlei Xu, "On Sombor
   Index of Graphs", arXiv:2305.04554, https://arxiv.org/abs/2305.04554. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04554.Defs
public import Papers.arxiv_2305_04554.BridgeContraction
public import Papers.arxiv_2305_04554.PendantShift

/-!
# Maximum Sombor Index of Unicyclic Graphs with Fixed Girth (`arXiv:2305.04554`, Theorem 3.4)

This module formalizes Theorem 3.4 (`theorem42`, `eq8`, `main.tex:267-337`) of Batmend Horoldagva
and Chunlei Xu, *"On Sombor Index of Graphs"* (`arXiv:2305.04554`), establishing the sharp upper
bound on the Sombor index of a unicyclic graph `G` of order `n` and girth `g` together with the
exact isomorphism characterization of equality (`unicyclicStar g (n - g)`):

- `isUnicyclic_unicyclicStar`, `girth_unicyclicStar`
- `girth_eq_length_of_isUnicyclic_of_isCycle`, `three_le_girth_of_isUnicyclic`,
  `girth_le_card_of_isUnicyclic`, `girth_pos_of_isUnicyclic`
- `somborIndex_le_of_isUnicyclic_girth` (**Theorem 3.4**)
- `somborIndex_unicyclicStar_4_2_witness` (non-vacuity witness at `n = 6, g = 4`)
-/

public section

namespace Papers.arxiv_2305_04554

open SimpleGraph Finset
open scoped Papers.arxiv_2305_04554

/-! ### 1. Girth and structural properties of unicyclic graphs and `unicyclicStar` -/

section UnicyclicGirth

private lemma cycleGraph_degree_two {g : ℕ} (hg : 3 ≤ g) (w : Fin g) :
    (cycleGraph g).degree w = 2 := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  have hnb : (cycleGraph (g' + 2)).neighborFinset w = {w - 1, w + 1} := by
    ext u
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, SimpleGraph.cycleGraph_adj]
    constructor
    · rintro (h | h)
      · left
        have h1 : w = 1 + u := eq_add_of_sub_eq h
        rw [h1]; abel_nf
      · right
        exact eq_add_of_sub_eq' h
    · rintro (rfl | rfl)
      · left; abel_nf
      · right; abel_nf
  have hne : w - 1 ≠ w + 1 := by
    intro heq
    have h2 : (1 : Fin (g' + 2)) + 1 = 0 := by
      have h1 : (w + 1) - (w - 1) = 0 := sub_eq_zero.mpr heq.symm
      have h3 : (w + 1) - (w - 1) = (1 : Fin (g' + 2)) + 1 := by abel
      exact h3.symm.trans h1
    have hval : ((1 : Fin (g' + 2)) + 1).val = 0 := congrArg Fin.val h2
    have h2lt : 2 < g' + 2 := by omega
    simp [Fin.val_add, Nat.mod_eq_of_lt h2lt] at hval
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

private lemma isUnicyclic_cycleGraph_of_three_le {g : ℕ} (hg : 3 ≤ g) :
    (cycleGraph g).IsUnicyclic := by
  rw [SimpleGraph.isUnicyclic_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    exact SimpleGraph.connected_cycleGraph_add_one
  · have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (cycleGraph g)
    have hdeg := cycleGraph_degree_two hg
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
    rw [Fintype.card_fin]
    omega

/-- The unicyclic star $U_{g+k, g}$ is unicyclic for all $g \ge 3$. -/
theorem isUnicyclic_unicyclicStar (g k : ℕ) (hg : 3 ≤ g) :
    (unicyclicStar g k (by omega)).IsUnicyclic :=
  (SimpleGraph.isUnicyclic_attachPendants_iff (cycleGraph g) _).mpr
    (isUnicyclic_cycleGraph_of_three_le hg)

/-- In a finite unicyclic graph, the girth equals the length of any cycle. -/
theorem girth_eq_length_of_isUnicyclic_of_isCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    G.girth = c.length := by
  obtain ⟨γ, _, hγ_uniq⟩ := hG.existsUnique_simpleCycle
  have hγc : SimpleCycle.ofWalk c hc = γ := hγ_uniq _ trivial
  have heg : G.egirth = (c.length : ℕ∞) := by
    apply le_antisymm
    · exact hc.egirth_le_length
    · rw [SimpleGraph.le_egirth]
      intro a p hp
      have hγp : SimpleCycle.ofWalk p hp = γ := hγ_uniq _ trivial
      have hlen : p.length = c.length := by
        rw [← SimpleCycle.length_ofWalk p hp, hγp, ← hγc, SimpleCycle.length_ofWalk c hc]
      rw [hlen]
  simpa [SimpleGraph.girth] using congrArg ENat.toNat heg

/-- Every finite unicyclic graph has girth at least `3`. -/
theorem three_le_girth_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    3 ≤ G.girth := by
  obtain ⟨γ, _, _⟩ := hG.existsUnique_simpleCycle
  obtain ⟨u, c, hc, hof⟩ := γ.exists_ofWalk_eq
  rw [girth_eq_length_of_isUnicyclic_of_isCycle hG hc]
  exact hc.three_le_length

/-- Every finite unicyclic graph has girth at most its number of vertices. -/
theorem girth_le_card_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    G.girth ≤ Fintype.card V := by
  obtain ⟨γ, _, _⟩ := hG.existsUnique_simpleCycle
  obtain ⟨u, c, hc, hof⟩ := γ.exists_ofWalk_eq
  rw [girth_eq_length_of_isUnicyclic_of_isCycle hG hc, ← SimpleCycle.length_ofWalk c hc, hof]
  exact γ.length_le_card

/-- Every finite unicyclic graph has positive girth. -/
theorem girth_pos_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    0 < G.girth := by
  have := three_le_girth_of_isUnicyclic hG
  omega

/-- The unicyclic star $U_{g+k, g}$ has girth `g` for all $g \ge 3$. -/
theorem girth_unicyclicStar (g k : ℕ) (hg : 3 ≤ g) :
    (unicyclicStar g k (by omega)).girth = g := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
  let U := unicyclicStar (g' + 3) k (by omega)
  have hU : U.IsUnicyclic := isUnicyclic_unicyclicStar (g' + 3) k hg
  let f : cycleGraph (g' + 3) →g U :=
    ⟨Sum.inl, fun {a b} hab ↦ (SimpleGraph.attachPendants_adj_inl_inl _ _ a b).mpr hab⟩
  let c := (cycleGraph.cycle g').map f
  have hc0 : (cycleGraph.cycle g').IsCycle := SimpleGraph.cycleGraph.isCycle_cycle
  have hc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.edges_map]
      exact hc0.edges_nodup.map (Sym2.map.injective Sum.inl_injective)
    · intro hnil
      have hlen : c.length = 0 := by rw [hnil]; rfl
      rw [SimpleGraph.Walk.length_map, SimpleGraph.cycleGraph.length_cycle] at hlen
      omega
    · have htail : c.support.tail = (cycleGraph.cycle g').support.tail.map Sum.inl := by
        rw [SimpleGraph.Walk.support_map, List.map_tail]
        rfl
      rw [htail]
      exact hc0.support_nodup.map Sum.inl_injective
  have hlen : c.length = g' + 3 := by
    rw [SimpleGraph.Walk.length_map, SimpleGraph.cycleGraph.length_cycle]
  exact (girth_eq_length_of_isUnicyclic_of_isCycle hU hc).trans hlen

private lemma mem_edges_iff_exists_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (e : Sym2 V) :
    e ∈ w.edges ↔ ∃ k < w.length, e = s(w.getVert k, w.getVert (k + 1)) := by
  induction w with
  | nil => simp
  | @cons a b c hab w' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, ih, SimpleGraph.Walk.length_cons]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, Nat.succ_pos _, by simp⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      rcases k with _ | k'
      · left; simp
      · right; exact ⟨k', Nat.lt_of_succ_lt_succ hk, by simp⟩

private lemma mem_support_iff_exists_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (x : V) :
    x ∈ w.support ↔ ∃ k ≤ w.length, w.getVert k = x := by
  induction w with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, SimpleGraph.Walk.length_nil,
      Nat.le_zero, exists_eq_left, SimpleGraph.Walk.getVert_nil]
    exact eq_comm
  | @cons a b c hab w' ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, ih, SimpleGraph.Walk.length_cons]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, Nat.zero_le _, by simp⟩
      · exact ⟨k + 1, Nat.succ_le_succ hk, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      rcases k with _ | k'
      · left; simp
      · right; exact ⟨k', Nat.le_of_succ_le_succ hk, by simp⟩

/-- If `H` is unicyclic and every bridge of `H` is a pendent edge, then `H` is isomorphic to
`(cycleGraph H.girth).attachPendants x` for some `x : Fin H.girth → ℕ` summing to
`Fintype.card V - H.girth`. -/
private lemma isUnicyclic_all_bridges_pendant_iso_attachPendants {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.IsUnicyclic)
    (hbr_pend : ∀ e ∈ H.edgeSet, H.IsBridge e → IsPendantEdge H e) :
    ∃ x : Fin H.girth → ℕ,
      (∑ j : Fin H.girth, x j = Fintype.card V - H.girth) ∧
      Nonempty (H ≃g (cycleGraph H.girth).attachPendants x) := by
  classical
  obtain ⟨γ, _, hγ_uniq⟩ := hH.existsUnique_simpleCycle
  obtain ⟨u₀, c, hc, hof⟩ := γ.exists_ofWalk_eq
  have hg_eq : H.girth = c.length := girth_eq_length_of_isUnicyclic_of_isCycle hH hc
  have hg3 : 3 ≤ H.girth := three_le_girth_of_isUnicyclic hH
  have : NeZero H.girth := ⟨by omega⟩
  have h1val : (1 : Fin H.girth).val = 1 := by
    change 1 % H.girth = 1; exact Nat.mod_eq_of_lt (by omega)
  have hbridge_notMem : ∀ e ∈ H.edgeSet, e ∉ c.edges → H.IsBridge e := by
    intro e he hnc
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem he]
    intro a p hp hep
    have hγp : SimpleCycle.ofWalk p hp = γ := hγ_uniq _ trivial
    have heγ : e ∈ γ.edges := hγp ▸ (SimpleCycle.mem_edges_ofWalk_iff p hp e).mpr hep
    exact hnc ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mp (hof.symm ▸ heγ))
  have hnonPend_iff : ∀ v : V, v ∈ H.nonPendantSet ↔ v ∈ c.support := by
    intro v
    constructor
    · intro hv
      by_contra hnc
      have hvu₀ : v ≠ u₀ := fun h ↦ hnc (h ▸ SimpleGraph.Walk.start_mem_support c)
      obtain ⟨p, hp⟩ := (hH.1 v u₀).exists_isPath
      cases p with
      | nil => exact hvu₀ rfl
      | @cons _ w _ hvw q =>
        have hsw_notMem : s(v, w) ∉ c.edges :=
          fun h ↦ hnc (SimpleGraph.Walk.fst_mem_support_of_mem_edges c h)
        have hpe : IsPendantEdge H s(v, w) :=
          hbr_pend s(v, w) (H.mem_edgeSet.mpr hvw) (hbridge_notMem s(v, w) hvw hsw_notMem)
        have hw_pend : H.IsPendant w := by
          rcases ((isPendantEdge_def H s(v, w)).mp hpe).2 with ⟨z, hz, hz_pend⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact ((SimpleGraph.mem_nonPendantSet_iff.mp hv) hz_pend).elim
          · exact hz_pend
        cases q with
        | nil =>
          have hu₀2 : 2 ≤ H.degree u₀ :=
            SimpleGraph.two_le_degree_of_mem_cycle_support hc (SimpleGraph.Walk.start_mem_support c)
          have hu₀1 : H.degree u₀ = 1 := SimpleGraph.isPendant_iff.mp hw_pend
          omega
        | @cons _ x _ hwx r =>
          obtain ⟨y, _, hy_uniq⟩ := hw_pend.existsUnique_adj
          have hxv : x = v := (hy_uniq x hwx).trans (hy_uniq v hvw.symm).symm
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inr (hxv ▸ SimpleGraph.Walk.start_mem_support r))
    · exact SimpleGraph.mem_nonPendantSet_of_mem_cycle_support hc
  let f : Fin H.girth → H.nonPendantSet :=
    fun i ↦ ⟨c.getVert i.val, (hnonPend_iff _).mpr (SimpleGraph.Walk.getVert_mem_support c i.val)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : c.getVert i.val = c.getVert j.val := congrArg Subtype.val hij
    have hi : i.val ≤ c.length - 1 := by omega
    have hj : j.val ≤ c.length - 1 := by omega
    exact Fin.ext (hc.getVert_injOn' hi hj hval)
  have hf_surj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    obtain ⟨k, hk, rfl⟩ := (mem_support_iff_exists_getVert c v).mp ((hnonPend_iff v).mp hv)
    rcases eq_or_lt_of_le hk with rfl | hlt
    · refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
      simp [f, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    · exact ⟨⟨k, by omega⟩, rfl⟩
  let eV : Fin H.girth ≃ H.nonPendantSet := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have heV_succ : ∀ i : Fin H.girth,
      (eV (i + 1)).1 = c.getVert (i.val + 1) := by
    intro i
    change c.getVert (i + 1 : Fin H.girth).val = c.getVert (i.val + 1)
    by_cases hlast : i.val + 1 = H.girth
    · have h1 : (i + 1 : Fin H.girth).val = 0 := by
        rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      rw [h1, hlast, hg_eq, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    · have hlt : i.val + 1 < H.girth := by omega
      have h1 : (i + 1 : Fin H.girth).val = i.val + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      rw [h1]
  have heV_adj : ∀ i j : Fin H.girth,
      (H.deletePendants).Adj (eV i) (eV j) ↔ (cycleGraph H.girth).Adj i j := by
    intro i j
    rw [SimpleGraph.deletePendants_adj]
    constructor
    · intro hadj
      have hmem_c : s((eV i).1, (eV j).1) ∈ c.edges := by
        by_contra hnc
        have hpe := hbr_pend _ (H.mem_edgeSet.mpr hadj) (hbridge_notMem _ hadj hnc)
        rcases ((isPendantEdge_def H _).mp hpe).2 with ⟨z, hz, hzp⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact (SimpleGraph.mem_nonPendantSet_iff.mp (eV i).2) hzp
        · exact (SimpleGraph.mem_nonPendantSet_iff.mp (eV j).2) hzp
      obtain ⟨k, hk, hkeq⟩ := (mem_edges_iff_exists_getVert c _).mp hmem_c
      let kf : Fin H.girth := ⟨k, by omega⟩
      have hkeq' : s((eV i).1, (eV j).1) = s((eV kf).1, (eV (kf + 1)).1) := by
        rw [heV_succ kf]; exact hkeq
      rw [Sym2.eq_iff] at hkeq'
      have hsub : i - j = 1 ∨ j - i = 1 := by
        rcases hkeq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi' : i = kf := hf_inj (Subtype.ext h1)
          have hj' : j = kf + 1 := hf_inj (Subtype.ext h2)
          right; rw [hi', hj']; abel
        · have hi' : i = kf + 1 := hf_inj (Subtype.ext h1)
          have hj' : j = kf := hf_inj (Subtype.ext h2)
          left; rw [hi', hj']; abel
      rw [SimpleGraph.cycleGraph_adj']
      rcases hsub with h1 | h1
      · left; rw [h1, h1val]
      · right; rw [h1, h1val]
    · intro hcyc
      rw [SimpleGraph.cycleGraph_adj'] at hcyc
      have hsub : i = j + 1 ∨ j = i + 1 := by
        rcases hcyc with h1 | h1
        · left
          have h1' : i - j = 1 := Fin.ext (h1.trans h1val.symm)
          exact eq_add_of_sub_eq' h1'
        · right
          have h1' : j - i = 1 := Fin.ext (h1.trans h1val.symm)
          exact eq_add_of_sub_eq' h1'
      rcases hsub with rfl | rfl
      · have hmem : s(c.getVert j.val, c.getVert (j.val + 1)) ∈ c.edges :=
          (mem_edges_iff_exists_getVert c _).mpr ⟨j.val, by omega, rfl⟩
        have hadj : H.Adj (eV j).1 (eV (j + 1)).1 := by
          rw [heV_succ j]
          exact H.mem_edgeSet.mp (SimpleGraph.Walk.edges_subset_edgeSet c hmem)
        exact hadj.symm
      · have hmem : s(c.getVert i.val, c.getVert (i.val + 1)) ∈ c.edges :=
          (mem_edges_iff_exists_getVert c _).mpr ⟨i.val, by omega, rfl⟩
        rw [heV_succ i]
        exact H.mem_edgeSet.mp (SimpleGraph.Walk.edges_subset_edgeSet c hmem)
  let eCyc : cycleGraph H.girth ≃g H.deletePendants :=
    { toEquiv := eV, map_rel_iff' := fun {a b} ↦ heV_adj a b }
  obtain ⟨eH⟩ := SimpleGraph.exists_iso_attachPendants_deletePendants hH.1 hH.not_isAcyclic
  let x : Fin H.girth → ℕ :=
    fun j ↦ H.degree (eCyc j).1 - (H.deletePendants).degree (eCyc j)
  let eAttach : (H.deletePendants).attachPendants
      (fun v ↦ H.degree v.1 - (H.deletePendants).degree v) ≃g
      (cycleGraph H.girth).attachPendants x :=
    SimpleGraph.attachPendantsCongr eCyc.symm (fun v ↦ by
      dsimp only [x]
      rw [eCyc.apply_symm_apply])
  let eFull : H ≃g (cycleGraph H.girth).attachPendants x := eH.trans eAttach
  have hcard : Fintype.card V = H.girth + ∑ j : Fin H.girth, x j := by
    have h1 := Fintype.card_congr eFull.toEquiv
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] at h1
    exact h1
  exact ⟨x, by omega, ⟨eFull⟩⟩

end UnicyclicGirth

/-! ### 2. Sombor index formula and rotation isomorphism for `(cycleGraph g).attachPendants x` -/

section AttachPendantsCycle

private lemma somborIndex_attachPendants_cycleGraph {g : ℕ} [NeZero g] (hg : 3 ≤ g)
    (x : Fin g → ℕ) :
    ((cycleGraph g).attachPendants x).somborIndex =
      ∑ j : Fin g, (x j : ℝ) * Real.sqrt (((x j + 2 : ℕ) : ℝ) ^ 2 + 1) +
      ∑ j : Fin g, ((x j + 2 : ℕ) : ℝ) *
        Real.sqrt (1 + (((x (j + 1) + 2 : ℕ) : ℝ) / ((x j + 2 : ℕ) : ℝ)) ^ 2) := by
  let G := (cycleGraph g).attachPendants x
  have hdeg_cyc : ∀ w : Fin g, (cycleGraph g).degree w = 2 := cycleGraph_degree_two hg
  have hdeg_inl : ∀ w : Fin g, G.degree (Sum.inl w) = x w + 2 := fun w ↦ by
    rw [SimpleGraph.degree_attachPendants_inl, hdeg_cyc w, add_comm]
  have hdeg_inr : ∀ p : Σ w : Fin g, Fin (x w), G.degree (Sum.inr p) = 1 :=
    SimpleGraph.degree_attachPendants_inr (cycleGraph g) x
  have h1val : (1 : Fin g).val = 1 := by
    change 1 % g = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2ne0 : (1 : Fin g) + 1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at hv
    simp at hv
  let fC : Fin g ↪ Sym2 (Fin g ⊕ Σ w : Fin g, Fin (x w)) :=
    ⟨fun j ↦ s(Sum.inl j, Sum.inl (j + 1)), fun i j hij ↦ by
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Sum.inl.inj h1
      · exfalso
        have hi : i = j + 1 := Sum.inl.inj h1
        have hj : i + 1 = j := Sum.inl.inj h2
        apply h2ne0
        have : (j + 1) + 1 = j := hi ▸ hj
        have hsub : ((j + 1) + 1) - j = 0 := sub_eq_zero.mpr this
        have hring : ((j + 1) + 1) - j = (1 : Fin g) + 1 := by abel
        exact hring.symm.trans hsub⟩
  let fP : (Σ w : Fin g, Fin (x w)) ↪ Sym2 (Fin g ⊕ Σ w : Fin g, Fin (x w)) :=
    ⟨fun p ↦ s(Sum.inl p.1, Sum.inr p), fun p q hpq ↦ by
      rw [Sym2.eq_iff] at hpq
      rcases hpq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h2
      · exact (Sum.inl_ne_inr h1).elim⟩
  have hdisj : Disjoint (Finset.univ.map fC) (Finset.univ.map fP) := by
    rw [Finset.disjoint_left]
    intro e hC hP
    rcases Finset.mem_map.mp hC with ⟨j, _, rfl⟩
    rcases Finset.mem_map.mp hP with ⟨p, _, hp⟩
    change s(Sum.inl p.1, Sum.inr p) = s(Sum.inl j, Sum.inl (j + 1)) at hp
    rw [Sym2.eq_iff] at hp
    rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Sum.inr_ne_inl h
  have hunion : G.edgeFinset = Finset.univ.map fC ∪ Finset.univ.map fP := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
        true_and]
      rcases a with i | p <;> rcases b with j | q
      · constructor
        · intro hadj
          have hcyc : (cycleGraph g).Adj i j :=
            (SimpleGraph.attachPendants_adj_inl_inl _ _ i j).mp hadj
          rw [SimpleGraph.cycleGraph_adj'] at hcyc
          left
          rcases hcyc with h1 | h1
          · refine ⟨j, ?_⟩
            have hi : i = j + 1 := eq_add_of_sub_eq' (Fin.ext (h1.trans h1val.symm))
            change s(Sum.inl j, Sum.inl (j + 1)) = s(Sum.inl i, Sum.inl j)
            rw [hi, Sym2.eq_swap]
          · refine ⟨i, ?_⟩
            have hj : j = i + 1 := eq_add_of_sub_eq' (Fin.ext (h1.trans h1val.symm))
            change s(Sum.inl i, Sum.inl (i + 1)) = s(Sum.inl i, Sum.inl j)
            rw [hj]
        · rintro (⟨k, hk⟩ | ⟨p, hp⟩)
          · change s(Sum.inl k, Sum.inl (k + 1)) = s(Sum.inl i, Sum.inl j) at hk
            have hadjk : (cycleGraph g).Adj k (k + 1) := by
              rw [SimpleGraph.cycleGraph_adj']
              right
              have hsub : (k + 1) - k = 1 := by abel
              rw [hsub, h1val]
            rw [Sym2.eq_iff] at hk
            rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · cases Sum.inl.inj h1; cases Sum.inl.inj h2
              exact (SimpleGraph.attachPendants_adj_inl_inl _ _ _ _).mpr hadjk
            · cases Sum.inl.inj h1; cases Sum.inl.inj h2
              exact ((SimpleGraph.attachPendants_adj_inl_inl _ _ _ _).mpr hadjk).symm
          · change s(Sum.inl p.1, Sum.inr p) = s(Sum.inl i, Sum.inl j) at hp
            rw [Sym2.eq_iff] at hp
            rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;> exact (Sum.inr_ne_inl h).elim
      · constructor
        · intro hadj
          have hi : i = q.1 := (SimpleGraph.attachPendants_adj_inl_inr _ _ i q).mp hadj
          right; exact ⟨q, by change s(Sum.inl q.1, Sum.inr q) = _; rw [hi]⟩
        · rintro (⟨k, hk⟩ | ⟨p, hp⟩)
          · change s(Sum.inl k, Sum.inl (k + 1)) = s(Sum.inl i, Sum.inr q) at hk
            rw [Sym2.eq_iff] at hk
            rcases hk with ⟨_, h⟩ | ⟨h, _⟩ <;> exact (Sum.inl_ne_inr h).elim
          · change s(Sum.inl p.1, Sum.inr p) = s(Sum.inl i, Sum.inr q) at hp
            rw [Sym2.eq_iff] at hp
            rcases hp with ⟨h1, h2⟩ | ⟨h1, _⟩
            · cases Sum.inl.inj h1; cases Sum.inr.inj h2
              exact (SimpleGraph.attachPendants_adj_inl_inr _ _ _ _).mpr rfl
            · exact (Sum.inl_ne_inr h1).elim
      · constructor
        · intro hadj
          have hj : j = p.1 := (SimpleGraph.attachPendants_adj_inr_inl _ _ p j).mp hadj
          right; exact ⟨p, by change s(Sum.inl p.1, Sum.inr p) = _; rw [hj, Sym2.eq_swap]⟩
        · rintro (⟨k, hk⟩ | ⟨q, hq⟩)
          · change s(Sum.inl k, Sum.inl (k + 1)) = s(Sum.inr p, Sum.inl j) at hk
            rw [Sym2.eq_iff] at hk
            rcases hk with ⟨h, _⟩ | ⟨_, h⟩ <;> exact (Sum.inl_ne_inr h).elim
          · change s(Sum.inl q.1, Sum.inr q) = s(Sum.inr p, Sum.inl j) at hq
            rw [Sym2.eq_iff] at hq
            rcases hq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact (Sum.inl_ne_inr h1).elim
            · cases Sum.inl.inj h1; cases Sum.inr.inj h2
              exact (SimpleGraph.attachPendants_adj_inr_inl _ _ _ _).mpr rfl
      · constructor
        · intro hadj; exact ((SimpleGraph.attachPendants_adj_inr_inr _ _ _ _).mp hadj).elim
        · rintro (⟨k, hk⟩ | ⟨r, hr⟩)
          · change s(Sum.inl k, Sum.inl (k + 1)) = s(Sum.inr p, Sum.inr q) at hk
            rw [Sym2.eq_iff] at hk
            rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (Sum.inl_ne_inr h).elim
          · change s(Sum.inl r.1, Sum.inr r) = s(Sum.inr p, Sum.inr q) at hr
            rw [Sym2.eq_iff] at hr
            rcases hr with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (Sum.inl_ne_inr h).elim
  rw [somborIndex_eq_sum_edgeFinset G, hunion, Finset.sum_union hdisj, add_comm,
    Finset.sum_map, Finset.sum_map]
  congr 1
  · have hP : ∑ p : Σ w : Fin g, Fin (x w),
        Sym2.lift ⟨fun u v ↦ somborTerm (G.degree u) (G.degree v),
          fun _ _ ↦ somborTerm_comm _ _⟩ (fP p) =
        ∑ j : Fin g, ∑ _ : Fin (x j), Real.sqrt (((x j + 2 : ℕ) : ℝ) ^ 2 + 1) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      change somborTerm (G.degree (Sum.inl j)) (G.degree (Sum.inr ⟨j, t⟩)) = _
      rw [hdeg_inl j, hdeg_inr ⟨j, t⟩, somborTerm_def]
      norm_num
    rw [hP]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change somborTerm (G.degree (Sum.inl j)) (G.degree (Sum.inl (j + 1))) = _
    rw [hdeg_inl j, hdeg_inl (j + 1), somborTerm_def]
    have hd_pos : (0 : ℝ) < ((x j + 2 : ℕ) : ℝ) := by positivity
    have hmul : ((x j + 2 : ℕ) : ℝ) ^ 2 *
        (1 + (((x (j + 1) + 2 : ℕ) : ℝ) / ((x j + 2 : ℕ) : ℝ)) ^ 2) =
        ((x j + 2 : ℕ) : ℝ) ^ 2 + ((x (j + 1) + 2 : ℕ) : ℝ) ^ 2 := by
      field_simp
    rw [← hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hd_pos)]

private lemma attachPendants_cycleGraph_iso_unicyclicStar_of_eq_sum {g : ℕ} (hg : 3 ≤ g)
    (x : Fin g → ℕ) {j₀ : Fin g} (hj₀ : x j₀ = ∑ j : Fin g, x j) :
    Nonempty ((cycleGraph g).attachPendants x ≃g
      unicyclicStar g (∑ j : Fin g, x j) (by omega)) := by
  have : NeZero g := ⟨by omega⟩
  let k := ∑ j : Fin g, x j
  have hzero : ∀ j : Fin g, j ≠ j₀ → x j = 0 := by
    intro j hj
    have hsplit : ∑ i : Fin g, x i = x j₀ + ∑ i ∈ Finset.univ.erase j₀, x i :=
      (Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)).symm
    have hrest : ∑ i ∈ Finset.univ.erase j₀, x i = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  let rot : cycleGraph g ≃g cycleGraph g :=
    { toEquiv := Equiv.subRight j₀
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.subRight_apply, SimpleGraph.cycleGraph_adj']
        have h1 : (a - j₀) - (b - j₀) = a - b := by abel
        have h2 : (b - j₀) - (a - j₀) = b - a := by abel
        rw [h1, h2] }
  have hcount : ∀ w : Fin g, x w = if rot w = ⟨0, by omega⟩ then k else 0 := by
    intro w
    have hrot_eq : rot w = (0 : Fin g) ↔ w = j₀ := by
      change w - j₀ = (0 : Fin g) ↔ w = j₀
      exact sub_eq_zero
    by_cases hw : w = j₀
    · subst hw
      have h0 : rot w = (0 : Fin g) := hrot_eq.mpr rfl
      change x w = if rot w = (0 : Fin g) then k else 0
      simp [h0, hj₀, k]
    · have h0 : rot w ≠ (0 : Fin g) := fun h ↦ hw (hrot_eq.mp h)
      change x w = if rot w = (0 : Fin g) then k else 0
      simp [h0, hzero w hw]
  exact ⟨SimpleGraph.attachPendantsCongr rot hcount⟩

end AttachPendantsCycle

/-! ### 3. Majorization and Karamata bound on `(cycleGraph g).attachPendants x` -/

section MajorizationBound

private noncomputable def seqA (g k : ℕ) (i : Fin (2 * g + k)) : ℝ :=
  if i.val < 2 then ((k + 2 : ℕ) : ℝ) / 2
  else if i.val < 2 * g - 2 then 1
  else 2 / ((k + 2 : ℕ) : ℝ)

private lemma seqA_nonneg (g k : ℕ) (i : Fin (2 * g + k)) : 0 ≤ seqA g k i := by
  unfold seqA
  split_ifs <;> positivity

private lemma antitone_seqA (g k : ℕ) : Antitone (seqA g k) := by
  intro i j hij
  have hval : i.val ≤ j.val := hij
  have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
  have h1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / 2 := by linarith
  have h2 : 2 / ((k + 2 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk2
  have h3 : 2 / ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / 2 := le_trans h2 h1
  unfold seqA
  split_ifs <;> first | exact le_rfl | exact h1 | exact h2 | exact h3 | omega

private lemma prefixSum_seqA {g : ℕ} (hg : 3 ≤ g) (k : ℕ) :
    ∀ r ≤ 2 * g + k,
      TauCeti.prefixSum r (seqA g k) =
        if r = 0 then 0
        else if r = 1 then ((k + 2 : ℕ) : ℝ) / 2
        else if r ≤ 2 * g - 2 then (k : ℝ) + (r : ℝ)
        else ((2 * g + k : ℕ) : ℝ) -
          (((2 * g + k) - r : ℕ) : ℝ) * (2 / ((k + 2 : ℕ) : ℝ)) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [TauCeti.prefixSum_zero]
  | succ r ih =>
    intro hr
    have hlt : r < 2 * g + k := by omega
    rw [TauCeti.prefixSum_succ hlt, ih (by omega)]
    unfold seqA
    by_cases hr0 : r = 0
    · subst hr0; simp
    · by_cases hr1 : r = 1
      · subst hr1
        have h2g : 2 ≤ 2 * g - 2 := by omega
        have h11 : (1 : ℕ) + 1 = 2 := rfl
        simp only [Nat.reduceEqDiff, ↓reduceIte, h11, h2g, Nat.one_lt_ofNat]
        push_cast; ring
      · by_cases hr_mid : r + 1 ≤ 2 * g - 2
        · have hr_le : r ≤ 2 * g - 2 := by omega
          have hr_lt : r < 2 * g - 2 := by omega
          have hr_ge2 : ¬ r < 2 := by omega
          simp only [hr0, hr1, hr_le, hr_mid, hr_ge2, hr_lt, ↓reduceIte, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, show r + 1 ≠ 1 by omega]
          push_cast; ring
        · by_cases hr_edge : r = 2 * g - 2
          · subst hr_edge
            have hge2 : ¬ (2 * g - 2 < 2) := by omega
            have hne0 : 2 * g - 2 ≠ 0 := by omega
            have hne1 : 2 * g - 2 ≠ 1 := by omega
            have hne1' : 2 * g - 2 + 1 ≠ 1 := by omega
            have hsub1 : 2 * g + k - (2 * g - 2 + 1) = k + 1 := by omega
            simp only [hne0, hne1, le_refl, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, hne1', hr_mid, hge2, lt_self_iff_false, hsub1]
            have hk_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            have hg_cast : ((2 * g - 2 : ℕ) : ℝ) = 2 * (g : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [hg_cast]
            push_cast
            field_simp [hk_ne]
            ring
          · have hr_gt : ¬ r ≤ 2 * g - 2 := by omega
            have hr_ge2 : ¬ r < 2 := by omega
            have hr_nlt : ¬ r < 2 * g - 2 := by omega
            have hne1' : r + 1 ≠ 1 := by omega
            have hsub : ((2 * g + k - r : ℕ) : ℝ) = ((2 * g + k - (r + 1) : ℕ) : ℝ) + 1 := by
              have hnat : 2 * g + k - r = (2 * g + k - (r + 1)) + 1 := by omega
              rw [hnat]; push_cast; ring
            simp only [hr0, hr1, hr_gt, hr_mid, hr_ge2, hr_nlt, ↓reduceIte, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, hne1']
            rw [hsub]
            ring

private lemma sum_seqA {g : ℕ} (hg : 3 ≤ g) (k : ℕ) :
    ∑ i : Fin (2 * g + k), seqA g k i = ((2 * g + k : ℕ) : ℝ) := by
  have h := prefixSum_seqA hg k (2 * g + k) le_rfl
  rw [TauCeti.prefixSum_of_le le_rfl] at h
  have hne0 : 2 * g + k ≠ 0 := by omega
  have hne1 : 2 * g + k ≠ 1 := by omega
  have hgt : ¬ 2 * g + k ≤ 2 * g - 2 := by omega
  simp only [hne0, hne1, hgt, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero] at h
  exact h

private lemma prefixSum_comp_seqA {g : ℕ} (hg : 3 ≤ g) (k : ℕ) (f : ℝ → ℝ) :
    ∀ r ≤ 2 * g + k,
      TauCeti.prefixSum r (fun i : Fin (2 * g + k) ↦ f (seqA g k i)) =
        if r ≤ 2 then (r : ℝ) * f (((k + 2 : ℕ) : ℝ) / 2)
        else if r ≤ 2 * g - 2 then
          2 * f (((k + 2 : ℕ) : ℝ) / 2) + ((r - 2 : ℕ) : ℝ) * f 1
        else
          2 * f (((k + 2 : ℕ) : ℝ) / 2) + ((2 * g - 4 : ℕ) : ℝ) * f 1 +
            ((r - (2 * g - 2) : ℕ) : ℝ) * f (2 / ((k + 2 : ℕ) : ℝ)) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [TauCeti.prefixSum_zero]
  | succ r ih =>
    intro hr
    have hlt : r < 2 * g + k := by omega
    rw [TauCeti.prefixSum_succ hlt, ih (by omega)]
    unfold seqA
    by_cases hr2 : r + 1 ≤ 2
    · have hr2' : r ≤ 2 := by omega
      have hrl2 : r < 2 := by omega
      simp only [hr2, hr2', hrl2, ↓reduceIte]
      push_cast; ring
    · by_cases hrmid : r + 1 ≤ 2 * g - 2
      · by_cases hr2' : r = 2
        · subst hr2'
          have h2le : 2 ≤ 2 := le_rfl
          have h2lt : 2 < 2 * g - 2 := by omega
          simp only [h2le, hr2, hrmid, ↓reduceIte, lt_self_iff_false, h2lt]
          norm_num
        · have hrn2 : ¬ r ≤ 2 := by omega
          have hrnl2 : ¬ r < 2 := by omega
          have hrlt : r < 2 * g - 2 := by omega
          have hrle : r ≤ 2 * g - 2 := by omega
          have hsub : ((r + 1 - 2 : ℕ) : ℝ) = ((r - 2 : ℕ) : ℝ) + 1 := by
            have hnat : r + 1 - 2 = (r - 2) + 1 := by omega
            rw [hnat]; push_cast; ring
          simp only [hrn2, hrnl2, hrle, hrlt, hr2, hrmid, ↓reduceIte]
          rw [hsub]; ring
      · by_cases hredge : r = 2 * g - 2
        · subst hredge
          have hrn2 : ¬ 2 * g - 2 ≤ 2 := by omega
          have hrnl2 : ¬ 2 * g - 2 < 2 := by omega
          have hsub1 : 2 * g - 2 - 2 = 2 * g - 4 := by omega
          have hsub2 : 2 * g - 2 + 1 - (2 * g - 2) = 1 := by omega
          simp only [hrn2, hrnl2, le_refl, lt_self_iff_false, hr2, hrmid, ↓reduceIte, hsub1, hsub2,
            Nat.cast_one, one_mul]
        · have hrn2 : ¬ r ≤ 2 := by omega
          have hrnl2 : ¬ r < 2 := by omega
          have hrnle : ¬ r ≤ 2 * g - 2 := by omega
          have hrnlt : ¬ r < 2 * g - 2 := by omega
          have hsub : ((r + 1 - (2 * g - 2) : ℕ) : ℝ) = ((r - (2 * g - 2) : ℕ) : ℝ) + 1 := by
            have hnat : r + 1 - (2 * g - 2) = (r - (2 * g - 2)) + 1 := by omega
            rw [hnat]; push_cast; ring
          simp only [hrn2, hrnl2, hrnle, hrnlt, hr2, hrmid, ↓reduceIte]
          rw [hsub]; ring

private lemma sum_sqrt_seqA {g : ℕ} (hg : 3 ≤ g) (k : ℕ) :
    ∑ i : Fin (2 * g + k), Real.sqrt (1 + (seqA g k i) ^ 2) =
      2 * Real.sqrt (((k + 2 : ℕ) : ℝ) ^ 2 + 4) + 2 * Real.sqrt 2 * ((g : ℝ) - 2) := by
  have h := prefixSum_comp_seqA hg k (fun t ↦ Real.sqrt (1 + t ^ 2)) (2 * g + k) le_rfl
  rw [TauCeti.prefixSum_of_le le_rfl] at h
  have hn1 : ¬ 2 * g + k ≤ 2 := by omega
  have hn2 : ¬ 2 * g + k ≤ 2 * g - 2 := by omega
  have hsub : 2 * g + k - (2 * g - 2) = k + 2 := by omega
  simp only [hn1, hn2, ↓reduceIte, hsub] at h
  rw [h]
  set a : ℝ := ((k + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have ht1 : 2 * Real.sqrt (1 + (a / 2) ^ 2) = Real.sqrt (a ^ 2 + 4) := by
    have hmul : (2 : ℝ) ^ 2 * (1 + (a / 2) ^ 2) = a ^ 2 + 4 := by ring
    rw [← hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have ht2 : ((2 * g - 4 : ℕ) : ℝ) * Real.sqrt (1 + (1 : ℝ) ^ 2) =
      2 * Real.sqrt 2 * ((g : ℝ) - 2) := by
    have hcast : ((2 * g - 4 : ℕ) : ℝ) = 2 * ((g : ℝ) - 2) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, one_pow, show (1 : ℝ) + 1 = 2 by norm_num]
    ring
  have ht3 : a * Real.sqrt (1 + (2 / a) ^ 2) = Real.sqrt (a ^ 2 + 4) := by
    have hmul : a ^ 2 * (1 + (2 / a) ^ 2) = a ^ 2 + 4 := by field_simp; ring
    rw [← hmul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (le_of_lt ha_pos)]
  rw [ht1, ht2, ht3]
  ring

private lemma somborIndex_attachPendants_cycleGraph_lt_of_forall_lt {g : ℕ} (hg : 3 ≤ g)
    (x : Fin g → ℕ) (hlt : ∀ j : Fin g, x j < ∑ i : Fin g, x i) :
    ((cycleGraph g).attachPendants x).somborIndex <
      (unicyclicStar g (∑ i : Fin g, x i) (by omega)).somborIndex := by
  have : NeZero g := ⟨by omega⟩
  let k := ∑ i : Fin g, x i
  have hk_pos : 0 < k := by
    have h0 := hlt ⟨0, by omega⟩
    omega
  let d : Fin g → ℕ := fun j ↦ x j + 2
  have hd_sum : ∑ j : Fin g, d j = 2 * g + k := by
    simp only [d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    change k + g * 2 = 2 * g + k
    omega
  -- Part 1: strict bound on pendent-edge contribution
  have hpend_lt : ∑ j : Fin g, (x j : ℝ) * Real.sqrt ((d j : ℝ) ^ 2 + 1) <
      (k : ℝ) * Real.sqrt (((k + 2 : ℕ) : ℝ) ^ 2 + 1) := by
    have hrhs : (k : ℝ) * Real.sqrt (((k + 2 : ℕ) : ℝ) ^ 2 + 1) =
        ∑ j : Fin g, (x j : ℝ) * Real.sqrt (((k + 2 : ℕ) : ℝ) ^ 2 + 1) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum]
    rw [hrhs]
    have hsqrt_lt : ∀ j : Fin g,
        Real.sqrt ((d j : ℝ) ^ 2 + 1) < Real.sqrt (((k + 2 : ℕ) : ℝ) ^ 2 + 1) := fun j ↦ by
      apply Real.sqrt_lt_sqrt (by positivity)
      have hdj : (d j : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show x j + 2 < k + 2 from by
        have := hlt j; omega)
      have hnn : (0 : ℝ) ≤ (d j : ℝ) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨j₀, _, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ j : Fin g, x j ≠ 0 by
      omega)
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (le_of_lt (hsqrt_lt j)) (Nat.cast_nonneg _)
    · exact ⟨j₀, Finset.mem_univ j₀,
        mul_lt_mul_of_pos_left (hsqrt_lt j₀) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj₀_ne))⟩
  -- Part 2: Karamata / majorization bound on cycle-edge contribution
  let ι := Σ j : Fin g, Fin (d j)
  have hcard_ι : Fintype.card ι = 2 * g + k := by
    simpa [ι, Fintype.card_sigma, Fintype.card_fin] using hd_sum
  let eι : Fin (2 * g + k) ≃ ι := (Fintype.equivFinOfCardEq hcard_ι).symm
  let Braw : ι → ℝ := fun z ↦ (d (z.1 + 1) : ℝ) / (d z.1 : ℝ)
  let B : Fin (2 * g + k) → ℝ := Braw ∘ eι
  have hsum_Braw : ∑ z : ι, Braw z = ((2 * g + k : ℕ) : ℝ) := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ j : Fin g, ∑ _ : Fin (d j), (d (j + 1) : ℝ) / (d j : ℝ) = (d (j + 1) : ℝ) := by
      intro j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd_ne : (d j : ℝ) ≠ 0 := by
        have : 0 < d j := by simp [d]
        exact_mod_cast this.ne'
      exact mul_div_cancel₀ _ hd_ne
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
    have hrot : ∑ j : Fin g, (d (j + 1) : ℝ) = ∑ j : Fin g, (d j : ℝ) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin g)) (fun j ↦ (d j : ℝ))
    rw [hrot, ← Nat.cast_sum, hd_sum]
  have hsum_B : ∑ i : Fin (2 * g + k), B i = ((2 * g + k : ℕ) : ℝ) :=
    (Equiv.sum_comp eι Braw).trans hsum_Braw
  have hsub_bound : ∀ T : Finset ι,
      ∑ z ∈ T, Braw z ≤ TauCeti.prefixSum T.card (seqA g k) := by
    intro T
    have hTle : T.card ≤ 2 * g + k := by
      rw [← hcard_ι]; exact Finset.card_le_univ T
    rw [prefixSum_seqA hg k T.card hTle]
    by_cases hr0 : T.card = 0
    · rw [Finset.card_eq_zero.mp hr0]
      simp
    · by_cases hr1 : T.card = 1
      · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hr1
        simp only [Finset.card_singleton, one_ne_zero, ↓reduceIte, Finset.sum_singleton]
        change (d (z.1 + 1) : ℝ) / (d z.1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / 2
        have hnum : (d (z.1 + 1) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
          have := hlt (z.1 + 1)
          exact_mod_cast (show x (z.1 + 1) + 2 ≤ k + 2 by omega)
        have hden : (2 : ℝ) ≤ (d z.1 : ℝ) := by exact_mod_cast (show 2 ≤ x z.1 + 2 by omega)
        exact div_le_div₀ (by positivity) hnum (by norm_num) hden
      · by_cases hrmid : T.card ≤ 2 * g - 2
        · simp only [hr0, hr1, hrmid, ↓reduceIte]
          have hfib : ∑ z ∈ T, Braw z =
              ∑ j : Fin g, ∑ z ∈ T.filter (fun z : ι ↦ z.1 = j), Braw z := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun z _ ↦ Finset.mem_univ z.1)]
          rw [hfib]
          have hcard_fib : ∑ j : Fin g, (T.filter (fun z : ι ↦ z.1 = j)).card = T.card := by
            simpa using Finset.sum_card_fiberwise_eq_card_filter T Finset.univ (fun z : ι ↦ z.1)
          have hterm : ∀ j : Fin g,
              ∑ z ∈ T.filter (fun z : ι ↦ z.1 = j), Braw z ≤
                ((T.filter (fun z : ι ↦ z.1 = j)).card : ℝ) + (x (j + 1) : ℝ) := by
            intro j
            let Tj := T.filter (fun z : ι ↦ z.1 = j)
            have hconst : ∑ z ∈ Tj, Braw z =
                (Tj.card : ℝ) * ((d (j + 1) : ℝ) / (d j : ℝ)) := by
              have hval : ∀ z ∈ Tj, Braw z = (d (j + 1) : ℝ) / (d j : ℝ) := fun z hz ↦ by
                have hzj : z.1 = j := (Finset.mem_filter.mp hz).2
                simp [Braw, hzj]
              rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
            rw [hconst]
            have hp_le : Tj.card ≤ d j := by
              let fib : Fin (d j) ↪ ι := ⟨fun t ↦ ⟨j, t⟩, fun _ _ h ↦
                eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
              have hsub_fib : Tj ⊆ Finset.univ.map fib := by
                intro z hz
                have hzj : z.1 = j := (Finset.mem_filter.mp hz).2
                rcases z with ⟨j', t⟩
                dsimp only at hzj
                subst hzj
                exact Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩
              calc Tj.card ≤ (Finset.univ.map fib).card := Finset.card_le_card hsub_fib
                _ = d j := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
            have hdj_pos : (0 : ℝ) < (d j : ℝ) := by
              have : 0 < d j := by simp [d]
              exact_mod_cast this
            rw [← mul_div_assoc, div_le_iff₀ hdj_pos]
            have hp_le' : (Tj.card : ℝ) ≤ (x j : ℝ) + 2 := by
              have : (Tj.card : ℝ) ≤ (d j : ℝ) := Nat.cast_le.mpr hp_le
              simpa [d] using this
            have hdj_eq : (d j : ℝ) = (x j : ℝ) + 2 := by simp [d]
            have hdj1_eq : (d (j + 1) : ℝ) = (x (j + 1) : ℝ) + 2 := by simp [d]
            rw [hdj_eq, hdj1_eq]
            have hp0 : (0 : ℝ) ≤ (Tj.card : ℝ) := Nat.cast_nonneg _
            have hx0 : (0 : ℝ) ≤ (x j : ℝ) := Nat.cast_nonneg _
            have hx10 : (0 : ℝ) ≤ (x (j + 1) : ℝ) := Nat.cast_nonneg _
            nlinarith
          calc ∑ j : Fin g, ∑ z ∈ T.filter (fun z : ι ↦ z.1 = j), Braw z
              ≤ ∑ j : Fin g, (((T.filter (fun z : ι ↦ z.1 = j)).card : ℝ) + (x (j + 1) : ℝ)) :=
                Finset.sum_le_sum fun j _ ↦ hterm j
            _ = (∑ j : Fin g, ((T.filter (fun z : ι ↦ z.1 = j)).card : ℝ)) +
                  ∑ j : Fin g, (x (j + 1) : ℝ) := Finset.sum_add_distrib
            _ = (T.card : ℝ) + (k : ℝ) := by
                have hx_rot : ∑ j : Fin g, (x (j + 1) : ℝ) = ∑ j : Fin g, (x j : ℝ) :=
                  Equiv.sum_comp (Equiv.addRight (1 : Fin g)) (fun j ↦ (x j : ℝ))
                rw [← Nat.cast_sum, hcard_fib, hx_rot, ← Nat.cast_sum]
            _ = (k : ℝ) + (T.card : ℝ) := add_comm _ _
        · simp only [hr0, hr1, hrmid, ↓reduceIte]
          have hcompl_card : Tᶜ.card = 2 * g + k - T.card := by
            rw [Finset.card_compl, hcard_ι]
          have hcompl_sum : ∑ z ∈ T, Braw z + ∑ z ∈ Tᶜ, Braw z = ((2 * g + k : ℕ) : ℝ) := by
            rw [Finset.sum_add_sum_compl, hsum_Braw]
          have hmin : ∀ z : ι, 2 / ((k + 2 : ℕ) : ℝ) ≤ Braw z := fun z ↦ by
            change 2 / ((k + 2 : ℕ) : ℝ) ≤ (d (z.1 + 1) : ℝ) / (d z.1 : ℝ)
            have hnum : (2 : ℝ) ≤ (d (z.1 + 1) : ℝ) := by
              exact_mod_cast (show 2 ≤ x (z.1 + 1) + 2 by omega)
            have hden : (d z.1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
              have := hlt z.1
              exact_mod_cast (show x z.1 + 2 ≤ k + 2 by omega)
            have hden_pos : (0 : ℝ) < (d z.1 : ℝ) := by
              have : 0 < d z.1 := by simp [d]
              exact_mod_cast this
            exact div_le_div₀ (by positivity) hnum hden_pos hden
          have hcompl_ge : (((2 * g + k) - T.card : ℕ) : ℝ) * (2 / ((k + 2 : ℕ) : ℝ)) ≤
              ∑ z ∈ Tᶜ, Braw z := by
            calc (((2 * g + k) - T.card : ℕ) : ℝ) * (2 / ((k + 2 : ℕ) : ℝ))
                = ∑ _ ∈ Tᶜ, (2 / ((k + 2 : ℕ) : ℝ)) := by
                  rw [Finset.sum_const, hcompl_card, nsmul_eq_mul]
              _ ≤ ∑ z ∈ Tᶜ, Braw z := Finset.sum_le_sum fun z _ ↦ hmin z
          linarith
  have hmaj : TauCeti.MajorizedBy B (seqA g k) := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
    refine ⟨?_, hsum_B.trans (sum_seqA hg k).symm⟩
    rw [TauCeti.weaklySubmajorizedBy_iff]
    intro r
    rw [TauCeti.decSort_eq_self_of_antitone (antitone_seqA g k)]
    by_cases hr : 2 * g + k ≤ r
    · rw [TauCeti.prefixSum_of_le hr, TauCeti.prefixSum_of_le hr, TauCeti.sum_decSort,
        hsum_B, sum_seqA hg k]
    · have hr_le : r ≤ 2 * g + k := by omega
      obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort B
      let S : Finset (Fin (2 * g + k)) := Finset.univ.filter (fun i ↦ i.val < r)
      have hScard : S.card = r := by
        let emb : Fin r ↪ Fin (2 * g + k) :=
          ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
        have hSeq : S = Finset.univ.map emb := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [hSeq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      let T : Finset ι := S.map (σ.trans eι).toEmbedding
      have hTcard : T.card = r := by rw [Finset.card_map, hScard]
      have hTsum : ∑ z ∈ T, Braw z = TauCeti.prefixSum r (TauCeti.decSort B) := by
        rw [TauCeti.prefixSum_def, hσ, Finset.sum_map]
        rfl
      rw [← hTsum, ← hTcard]
      exact hsub_bound T
  have hkar : ∑ i : Fin (2 * g + k), Real.sqrt (1 + (B i) ^ 2) ≤
      ∑ i : Fin (2 * g + k), Real.sqrt (1 + (seqA g k i) ^ 2) :=
    hmaj.sum_comp_le_of_convexOn strictConvexOn_sqrt_one_add_sq.convexOn
      (fun i ↦ Set.mem_Ici.mpr (seqA_nonneg g k i))
  have hcyc_eq : ∑ i : Fin (2 * g + k), Real.sqrt (1 + (B i) ^ 2) =
      ∑ j : Fin g, (d j : ℝ) * Real.sqrt (1 + ((d (j + 1) : ℝ) / (d j : ℝ)) ^ 2) := by
    change ∑ i : Fin (2 * g + k), Real.sqrt (1 + (Braw (eι i)) ^ 2) = _
    rw [Equiv.sum_comp eι (fun z ↦ Real.sqrt (1 + (Braw z) ^ 2)), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ∑ _ : Fin (d j), Real.sqrt (1 + ((d (j + 1) : ℝ) / (d j : ℝ)) ^ 2) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [somborIndex_attachPendants_cycleGraph hg x, somborIndex_unicyclicStar g k hg]
  rw [hcyc_eq, sum_sqrt_seqA hg k] at hkar
  linarith

end MajorizationBound

/-! ### 4. Main Theorem 3.4 (`theorem42`, `eq8`) and Non-Vacuity Witness -/

section MainTheorem

private lemma isUnicyclic_congr_dec {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.IsUnicyclic V _ G d₁ ↔ @SimpleGraph.IsUnicyclic V _ G d₂ := by
  rw [Subsingleton.elim d₁ d₂]

private lemma somborIndex_congr_dec {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.somborIndex V _ G d₁ = @SimpleGraph.somborIndex V _ G d₂ := by
  rw [Subsingleton.elim d₁ d₂]

private def cycleGraphCongr {m n : ℕ} (h : m = n) : cycleGraph m ≃g cycleGraph n := by
  subst h; exact SimpleGraph.Iso.refl

private def unicyclicStarCongr {g k₁ k₂ : ℕ} (hg : 0 < g) (hk : k₁ = k₂) :
    unicyclicStar g k₁ hg ≃g unicyclicStar g k₂ hg := by
  subst hk; exact SimpleGraph.Iso.refl

/-- **Theorem 3.4 (`theorem42`, `eq8`, `main.tex:267-337`)**: Let `G` be a unicyclic graph of order
`n` with girth `g`. Then
$$SO(G) \le 2\sqrt{(n - g + 2)^2 + 4} + (n - g)\sqrt{(n - g + 2)^2 + 1} + 2\sqrt{2}(g - 2),$$
with equality if and only if `G` is isomorphic to `unicyclicStar g (n - g) _` (the graph obtained by
attaching `n - g` pendent edges to a single vertex of $C_g$). -/
theorem somborIndex_le_of_isUnicyclic_girth {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    let n := Fintype.card V
    let g := G.girth
    G.somborIndex ≤
      2 * Real.sqrt (((n - g + 2 : ℕ) : ℝ) ^ 2 + 4) +
      ((n - g : ℕ) : ℝ) * Real.sqrt (((n - g + 2 : ℕ) : ℝ) ^ 2 + 1) +
      2 * Real.sqrt 2 * ((g : ℝ) - 2) ∧
    (G.somborIndex =
      2 * Real.sqrt (((n - g + 2 : ℕ) : ℝ) ^ 2 + 4) +
      ((n - g : ℕ) : ℝ) * Real.sqrt (((n - g + 2 : ℕ) : ℝ) ^ 2 + 1) +
      2 * Real.sqrt 2 * ((g : ℝ) - 2) ↔
      Nonempty (G ≃g unicyclicStar g (n - g) (girth_pos_of_isUnicyclic hG))) := by
  classical
  intro n g
  have hg3 : 3 ≤ g := three_le_girth_of_isUnicyclic hG
  have hg_le : g ≤ n := girth_le_card_of_isUnicyclic hG
  have hg_pos : 0 < g := girth_pos_of_isUnicyclic hG
  let k := n - g
  let U := unicyclicStar g k hg_pos
  have hU_so : U.somborIndex =
      2 * Real.sqrt (((k + 2 : ℕ) : ℝ) ^ 2 + 4) +
      (k : ℝ) * Real.sqrt (((k + 2 : ℕ) : ℝ) ^ 2 + 1) +
      2 * Real.sqrt 2 * ((g : ℝ) - 2) := somborIndex_unicyclicStar g k hg3
  have hcard_U :
      Fintype.card (Fin g ⊕ Σ w : Fin g, Fin (if w = ⟨0, hg_pos⟩ then k else 0)) = n := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    omega
  let eUV : V ≃ (Fin g ⊕ Σ w : Fin g, Fin (if w = ⟨0, hg_pos⟩ then k else 0)) :=
    Fintype.equivOfCardEq hcard_U.symm
  let U_V : SimpleGraph V := U.comap eUV
  let iso_UV : U_V ≃g U :=
    { toEquiv := eUV, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hUV_uni : U_V.IsUnicyclic :=
    iso_UV.isUnicyclic_iff.mpr (isUnicyclic_unicyclicStar g k hg3)
  have hUV_girth : U_V.girth = g :=
    iso_UV.girth_eq.trans (girth_unicyclicStar g k hg3)
  have hUV_so : U_V.somborIndex = U.somborIndex := iso_UV.somborIndex_eq
  let S : Finset (SimpleGraph V) := Finset.univ.filter (fun H ↦ H.IsUnicyclic ∧ H.girth = g)
  have hG_mem : G ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ G, (isUnicyclic_congr_dec _ _).mp hG, rfl⟩
  have hUV_mem : U_V ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ U_V, (isUnicyclic_congr_dec _ _).mp hUV_uni, hUV_girth⟩
  -- Every maximizer in `S` is isomorphic to `U`
  have hmax_iso : ∀ H ∈ S, (∀ H' ∈ S, H'.somborIndex ≤ H.somborIndex) → Nonempty (H ≃g U) := by
    intro H hH_mem hH_max
    rcases (Finset.mem_filter.mp hH_mem).2 with ⟨hH_uni, hH_girth⟩
    have hbr_pend : ∀ e ∈ H.edgeSet, H.IsBridge e → IsPendantEdge H e := by
      intro e he hbr
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := H.mem_edgeSet.mp he
        rw [isPendantEdge_def]
        refine ⟨he, ?_⟩
        by_contra hnp
        push Not at hnp
        have hdu1 : 1 ≤ H.degree u :=
          Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr huv⟩
        have hdv1 : 1 ≤ H.degree v :=
          Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset v u).mpr huv.symm⟩
        have hdu_ne1 : H.degree u ≠ 1 := fun h ↦ hnp u (by simp) h
        have hdv_ne1 : H.degree v ≠ 1 := fun h ↦ hnp v (by simp) h
        have hdu2 : 2 ≤ H.degree u := by omega
        have hdv2 : 2 ≤ H.degree v := by omega
        let H' := contractAttach H u v
        have hH'_mem : H' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ H',
          (isUnicyclic_congr_dec _ _).mp (contractAttach_isUnicyclic H hH_uni huv hbr),
          (contractAttach_girth_eq H huv hbr).trans hH_girth⟩
        have hle := hH_max H' hH'_mem
        rw [somborIndex_congr_dec _ (instDecidableRelContractAttach H u v)] at hle
        have hlt := somborIndex_lt_contractAttach H huv hbr hdu2 hdv2
        linarith
    obtain ⟨x, hx_sum, ⟨eH⟩⟩ := isUnicyclic_all_bridges_pendant_iso_attachPendants H hH_uni hbr_pend
    -- Transport `x` along `hH_girth : H.girth = g`
    let eCycCast : cycleGraph H.girth ≃g cycleGraph g := cycleGraphCongr hH_girth
    let x' : Fin g → ℕ := x ∘ eCycCast.symm
    have hx'_sum : ∑ j : Fin g, x' j = k := by
      have h1 : ∑ j : Fin g, x' j = ∑ j : Fin H.girth, x j := Equiv.sum_comp eCycCast.symm.toEquiv x
      rw [h1, hx_sum, hH_girth]
    let eH' : H ≃g (cycleGraph g).attachPendants x' :=
      eH.trans (SimpleGraph.attachPendantsCongr eCycCast (fun w ↦ by simp [x']))
    by_cases hall : ∀ j : Fin g, x' j < ∑ i : Fin g, x' i
    · exfalso
      have hlt := somborIndex_attachPendants_cycleGraph_lt_of_forall_lt hg3 x' hall
      rw [← eH'.somborIndex_eq] at hlt
      have hU_eq :
          (unicyclicStar g (∑ i : Fin g, x' i) (by omega)).somborIndex = U.somborIndex := by
        rw [somborIndex_unicyclicStar g _ hg3, somborIndex_unicyclicStar g k hg3, hx'_sum]
      have hge := hH_max U_V hUV_mem
      rw [somborIndex_congr_dec _ (SimpleGraph.instDecidableComapAdj _ _)] at hge
      linarith
    · push Not at hall
      obtain ⟨j₀, hj₀_ge⟩ := hall
      have hj₀_le : x' j₀ ≤ ∑ i : Fin g, x' i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      have hj₀_eq : x' j₀ = ∑ i : Fin g, x' i := le_antisymm hj₀_le hj₀_ge
      obtain ⟨eStar⟩ := attachPendants_cycleGraph_iso_unicyclicStar_of_eq_sum hg3 x' hj₀_eq
      exact ⟨(eH'.trans eStar).trans (unicyclicStarCongr hg_pos hx'_sum)⟩
  -- Pick a global maximizer `H` of `somborIndex` in `S`
  obtain ⟨H, hH_mem, hH_max⟩ := Finset.exists_max_image S (fun H ↦ H.somborIndex) ⟨G, hG_mem⟩
  obtain ⟨eHU⟩ := hmax_iso H hH_mem hH_max
  have hH_so : H.somborIndex = U.somborIndex := eHU.somborIndex_eq
  have hle_G : G.somborIndex ≤ U.somborIndex := by
    rw [somborIndex_congr_dec _ (Classical.decRel G.Adj), ← hH_so]
    exact hH_max G hG_mem
  rw [← hU_so]
  refine ⟨hle_G, ⟨fun heq ↦ ?_, fun ⟨eGU⟩ ↦ eGU.somborIndex_eq⟩⟩
  refine hmax_iso G hG_mem fun H' hH' ↦ ?_
  calc H'.somborIndex ≤ H.somborIndex := hH_max H' hH'
    _ = U.somborIndex := hH_so
    _ = G.somborIndex := heq.symm
    _ = @SimpleGraph.somborIndex V _ G (Classical.decRel G.Adj) :=
        somborIndex_congr_dec _ (Classical.decRel G.Adj)

/-- Concrete non-vacuity witness for Theorem 3.4 at `n = 6, g = 4` (`U_{6,4} = unicyclicStar 4 2`):
the hypotheses are jointly satisfied and the upper bound is attained with equality. -/
theorem somborIndex_unicyclicStar_4_2_witness :
    let U := unicyclicStar 4 2 (by decide)
    U.IsUnicyclic ∧
    Fintype.card (Fin 4 ⊕ Σ w : Fin 4, Fin (if w = ⟨0, by decide⟩ then 2 else 0)) = 6 ∧
    U.girth = 4 ∧
    U.somborIndex =
      2 * Real.sqrt (((6 - 4 + 2 : ℕ) : ℝ) ^ 2 + 4) +
      ((6 - 4 : ℕ) : ℝ) * Real.sqrt (((6 - 4 + 2 : ℕ) : ℝ) ^ 2 + 1) +
      2 * Real.sqrt 2 * ((4 : ℝ) - 2) := by
  refine ⟨isUnicyclic_unicyclicStar 4 2 (by decide), ?_, girth_unicyclicStar 4 2 (by decide), ?_⟩
  · simp [Fintype.card_sum, Fintype.card_sigma]
  · simpa using somborIndex_unicyclicStar 4 2 (by decide)

end MainTheorem

end Papers.arxiv_2305_04554

end
