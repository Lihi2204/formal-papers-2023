module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Christian
   Reiher, "The next case of Andrásfai's conjecture", arXiv:2308.06070,
   https://arxiv.org/abs/2308.06070, DOI: https://doi.org/10.1016/j.jctb.2024.12.010. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06070.Defs
public import Papers.arxiv_2308_06070.FortressTricks

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unique Pentagon Neighbours in Fortresses of Minimal Counterexamples

Formalization of the unique-neighbour fortress lemma for `andrasfaiGraph 2`-moulds from Tomasz
Łuczak, Joanna Polcyn, and Christian Reiher, *The next case of Andrásfai's conjecture*
(`arXiv:2308.06070`), proven under standard Lean axioms:
- `exists_fortress_unique_adj_of_pentagon_mould`: for a minimal counterexample `(n, s)`, an
  extremal graph `G ∈ 𝔈(n, s)`, and an `andrasfaiGraph 2`-mould `M`, there is a fortress vertex
  adjacent to a unique vertex in the image of `M.φ`.
-/

public section

namespace Papers.arxiv_2308_06070

open Finset SimpleGraph PaperLib

/-! ### Auxiliary Helpers for Edge Counting and Induced Subgraphs -/

/-- Double counting of edges between two finite vertex sets `A` and `B`. -/
private theorem sum_card_neighborFinset_inter_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have h1 : ∀ a : V, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    intro a
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext b
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ b : V, (G.neighborFinset b ∩ A).card = ∑ a ∈ A, if G.Adj b a then 1 else 0 := by
    intro b
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext a
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp [G.adj_comm]

/-- For a bipartition `(W, Wᶜ)`, the degree of every vertex splits across `W` and `Wᶜ`. -/
private theorem card_neighborFinset_inter_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) :
    (G.neighborFinset v ∩ W).card + (G.neighborFinset v ∩ Wᶜ).card = G.degree v := by
  have hdisj : Disjoint (G.neighborFinset v ∩ W) (G.neighborFinset v ∩ Wᶜ) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hu2).2) (Finset.mem_inter.mp hu1).2
  have hunion : (G.neighborFinset v ∩ W) ∪ (G.neighborFinset v ∩ Wᶜ) = G.neighborFinset v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree]

/-- Triangle-freeness passes to induced subgraphs. -/
private theorem cliqueFree_three_induce {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    (P : Set V) : (G.induce P).CliqueFree 3 := by
  intro t ht
  have hlift : G.IsNClique 3 (t.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    refine ⟨?_, by rw [Finset.card_map, ht.card_eq]⟩
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk]
      at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact ht.1 ha' hb' (fun h ↦ hab (congrArg Subtype.val h))
  exact hcf _ hlift

/-- Lifting an independent set from an induced subgraph preserves independence. -/
private theorem isIndepSet_map_val_of_induce {V : Type*} {G : SimpleGraph V} {P : Set V}
    {Q : Finset ↥P} (hQ : (G.induce P).IsIndepSet (Q : Set ↥P)) :
    G.IsIndepSet ((Q.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
  intro a ha b hb hab hadj
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at ha hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  exact hQ ha' hb' (fun h ↦ hab (congrArg Subtype.val h)) hadj

/-- Restricting an independent set contained in `Sᶜ` to `G.induce Sᶜ` bounds its size by the
independence number of `G.induce Sᶜ`. -/
private theorem card_le_indepNum_induce_of_disjoint {V : Type*} [Finite V]
    {G : SimpleGraph V} {S Z : Finset V} (hZ : G.IsIndepSet (Z : Set V)) (hdisj : Disjoint Z S) :
    Z.card ≤ (G.induce ((S : Set V)ᶜ)).indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Z' : Finset ↥((S : Set V)ᶜ) := Finset.univ.filter fun u ↦ u.1 ∈ Z
  have hZ'_ind : (G.induce ((S : Set V)ᶜ)).IsIndepSet (Z' : Set ↥((S : Set V)ᶜ)) := by
    intro u hu v hv huv hadj
    have hu' : u.1 ∈ Z := (Finset.mem_filter.mp hu).2
    have hv' : v.1 ∈ Z := (Finset.mem_filter.mp hv).2
    exact hZ hu' hv' (fun h ↦ huv (Subtype.ext h)) hadj
  have hcard : Z'.card = Z.card := by
    have hmap : Z'.map ⟨Subtype.val, Subtype.val_injective⟩ = Z := by
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Z']
      constructor
      · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
      · intro hv
        have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
        exact ⟨⟨v, by simpa using hvS⟩, hv, rfl⟩
    rw [← hmap, Finset.card_map]
  rw [← hcard]
  exact hZ'_ind.card_le_indepNum

/-! ### Existence of a Fortress Vertex with Unique Pentagon Neighbour -/

/-- For a minimal counterexample `(n, s)`, an extremal graph `G ∈ 𝔈(n, s)`, and an
`andrasfaiGraph 2`-mould `M`, there exists a fortress vertex adjacent to a unique vertex in the
image of `M.φ`. -/
theorem exists_fortress_unique_adj_of_pentagon_mould {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hmin : IsMinCounterexample (Fintype.card V) s)
    (hG : G.IsRamseyTuranExtremal 3 s)
    (M : Mould G s (SimpleGraph.andrasfaiGraph 2)) :
    ∃ X : { X : Finset V // G.IsNIndepSet s X },
      ∃! v : Fin 5, (fortress G s).Adj X (M.φ v) := by
  classical
  set n : ℕ := Fintype.card V
  have hlo : 4 * n < 11 * s := hmin.four_mul_lt_eleven_mul
  have hhi : 8 * s < 3 * n := hmin.eight_mul_lt_three_mul
  have h3s : n < 3 * s := hmin.lt_three_mul
  have h19 : 19 ≤ n := hmin.ge_nineteen_and_seven.1
  have h7 : 7 ≤ s := hmin.ge_nineteen_and_seven.2
  have hs_pos : 0 < s := by omega
  obtain ⟨hcf, hind, hedges⟩ := SimpleGraph.isRamseyTuranExtremal_iff.mp hG
  -- Pick one representative `b i ∈ M.ψ i` for each `i : Fin 5`.
  have hψ_ne : ∀ i : Fin 5, (M.ψ i).Nonempty := by
    intro i
    rw [← Finset.card_pos, (M.ψ_isNIndepSet i).card_eq]
    omega
  let b : Fin 5 → V := fun i ↦ (hψ_ne i).choose
  have hb_mem : ∀ i : Fin 5, b i ∈ M.ψ i := fun i ↦ (hψ_ne i).choose_spec
  have hb_inj : Function.Injective b := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (M.disjoint_ψ hcf hind hne) (hb_mem i) (hij ▸ hb_mem j)
  let S : Finset V := Finset.univ.image b
  have hS_card : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  -- Delete `S` to form `Gminus` on `n - 5` vertices.
  let Gminus : SimpleGraph ↥((S : Set V)ᶜ) := G.induce ((S : Set V)ᶜ)
  have hcard_minus : Fintype.card ↥((S : Set V)ᶜ) = n - 5 := by
    rw [Fintype.card_of_subtype Sᶜ (fun x ↦ by simp), Finset.card_compl, hS_card]
  have hcf_minus : Gminus.CliqueFree 3 := cliqueFree_three_induce hcf ((S : Set V)ᶜ)
  -- Compute `#Gminus.edgeFinset = #G.edgeFinset - (5 * s - 5)` via degree sums.
  have hdeg_b : ∀ i : Fin 5, G.degree (b i) = s := by
    intro i
    rw [← G.card_neighborFinset_eq_degree, M.neighborFinset_eq_φ hcf hind (hb_mem i),
      (M.φ i).2.card_eq]
  have hdeg_b_in_S : ∀ i : Fin 5, (G.neighborFinset (b i) ∩ S).card = 2 := by
    intro i
    have hEq : G.neighborFinset (b i) ∩ S =
        ((SimpleGraph.andrasfaiGraph 2).neighborFinset i).image b := by
      ext u
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_image, S,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, j, rfl⟩
        exact ⟨j, (M.adj_of_mem_ψ_iff hcf hind h3s (hb_mem i) (hb_mem j)).mp hadj, rfl⟩
      · rintro ⟨j, hadj, rfl⟩
        exact ⟨(M.adj_of_mem_ψ_iff hcf hind h3s (hb_mem i) (hb_mem j)).mpr hadj, j, rfl⟩
    rw [hEq, Finset.card_image_of_injective _ hb_inj, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.degree_andrasfaiGraph (by omega : 1 ≤ 2) i]
  have hsum_S_deg : ∑ v ∈ S, G.degree v = 5 * s := by
    rw [Finset.sum_image (fun i _ j _ h ↦ hb_inj h)]
    have hconst : ∀ i ∈ (Finset.univ : Finset (Fin 5)), G.degree (b i) = s := fun i _ ↦ hdeg_b i
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hsum_SS : ∑ v ∈ S, (G.neighborFinset v ∩ S).card = 10 := by
    rw [Finset.sum_image (fun i _ j _ h ↦ hb_inj h)]
    have hconst : ∀ i ∈ (Finset.univ : Finset (Fin 5)), (G.neighborFinset (b i) ∩ S).card = 2 :=
      fun i _ ↦ hdeg_b_in_S i
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hsum_ScS : ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card = 5 * s - 10 := by
    rw [sum_card_neighborFinset_inter_comm]
    have hsplit : ∑ v ∈ S, (G.neighborFinset v ∩ S).card +
        ∑ v ∈ S, (G.neighborFinset v ∩ Sᶜ).card = ∑ v ∈ S, G.degree v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ card_neighborFinset_inter_add_compl G S v
    omega
  have hsum_ScSc : ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ Sᶜ).card = 2 * #Gminus.edgeFinset := by
    rw [← Gminus.sum_degrees_eq_twice_card_edges]
    have hbi : ∑ w : ↥((S : Set V)ᶜ), Gminus.degree w =
        ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ Sᶜ).card := by
      refine Finset.sum_bij (fun w _ ↦ w.1) ?_ ?_ ?_ ?_
      · intro w _
        exact Finset.mem_compl.mpr w.2
      · intro w₁ _ w₂ _ h
        exact Subtype.ext h
      · intro v hv
        exact ⟨⟨v, Finset.mem_compl.mp hv⟩, Finset.mem_univ _, rfl⟩
      · intro w _
        rw [← Gminus.card_neighborFinset_eq_degree]
        have hmap : (Gminus.neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩ =
            G.neighborFinset w.1 ∩ Sᶜ := by
          ext u
          simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_inter,
            Finset.mem_compl, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨v, hv⟩, hadj, rfl⟩
            exact ⟨hadj, hv⟩
          · rintro ⟨hadj, hu⟩
            exact ⟨⟨u, hu⟩, hadj, rfl⟩
        rw [← hmap, Finset.card_map]
    exact hbi.symm
  have hedges_minus : #Gminus.edgeFinset + (5 * s - 5) = #G.edgeFinset := by
    have hG_deg : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
    have hpart : ∑ v : V, G.degree v = ∑ v ∈ S, G.degree v + ∑ v ∈ Sᶜ, G.degree v := by
      have hunion : S ∪ Sᶜ = Finset.univ := Finset.union_compl S
      rw [← hunion, Finset.sum_union disjoint_compl_right]
    have hSc_split : ∑ v ∈ Sᶜ, G.degree v =
        ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card + ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ Sᶜ).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ (card_neighborFinset_inter_add_compl G S v).symm
    omega
  -- Apply minimality at `(n - 5, s - 2)` to obtain `s - 1 ≤ Gminus.indepNum`.
  have hδ_lt : delta (n - 5) (s - 2) < delta n s := by
    simp only [delta_def]
    omega
  have hmin_le : (SimpleGraph.ramseyTuranNumber 3 (n - 5) (s - 2) : ℤ) ≤
      SimpleGraph.andrasfaiQuad 4 (n - 5) (s - 2) :=
    hmin.le_of_delta_lt hδ_lt
  have hlt_minus : SimpleGraph.ramseyTuranNumber 3 (n - 5) (s - 2) < #Gminus.edgeFinset := by
    have hg4 := andrasfaiQuad_four n s
    have hg4' := andrasfaiQuad_four (n - 5) (s - 2)
    have hce : SimpleGraph.andrasfaiQuad 4 n s < (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) :=
      ((isMinCounterexample_def n s).mp hmin).1
    have hdiff : SimpleGraph.andrasfaiQuad 4 (n - 5) (s - 2) =
        SimpleGraph.andrasfaiQuad 4 n s + 4 * (n : ℤ) - 16 * (s : ℤ) + 6 := by
      rw [hg4, hg4']
      have hn5 : 5 ≤ n := by omega
      have hs2 : 2 ≤ s := by omega
      rw [Nat.cast_sub hn5, Nat.cast_sub hs2]
      push_cast
      ring
    have hm_int : (#Gminus.edgeFinset : ℤ) + (5 * (s : ℤ) - 5) =
        (SimpleGraph.ramseyTuranNumber 3 n s : ℤ) := by
      have hcast : ((#Gminus.edgeFinset + (5 * s - 5) : ℕ) : ℤ) = (#G.edgeFinset : ℤ) := by
        exact_mod_cast hedges_minus
      have h5s : 5 ≤ 5 * s := by omega
      rw [Nat.cast_add, Nat.cast_sub h5s, hedges] at hcast
      push_cast at hcast
      exact hcast
    have hlt_int :
        (SimpleGraph.ramseyTuranNumber 3 (n - 5) (s - 2) : ℤ) < (#Gminus.edgeFinset : ℤ) := by
      linarith
    exact_mod_cast hlt_int
  have hind_minus_ge : s - 1 ≤ Gminus.indepNum := by
    by_contra hlt
    have hle : Gminus.indepNum ≤ s - 2 := by omega
    have hle_e := SimpleGraph.card_edgeFinset_le_ramseyTuranNumber hcf_minus hle
    rw [hcard_minus] at hle_e
    omega
  -- Lift a maximum independent set `Q_sub` of `Gminus` to `Q ⊆ V \ S`.
  obtain ⟨Q_sub, hQ_sub⟩ := Gminus.exists_isNIndepSet_indepNum
  let Q : Finset V := Q_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hQ_ind : G.IsIndepSet (Q : Set V) := isIndepSet_map_val_of_induce hQ_sub.1
  have hQ_card : Q.card = Gminus.indepNum := by rw [Finset.card_map, hQ_sub.card_eq]
  have hQ_le : Q.card ≤ s := hQ_ind.card_le_indepNum.trans hind
  have hQ_disj_S : Disjoint Q S := by
    rw [Finset.disjoint_left]
    intro v hvQ hvS
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Q] at hvQ
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := hvQ
    exact hw hvS
  -- Form `I = {i | M.ψ i ∩ Q ≠ ∅}` and `Qplus = Q ∪ I.image b`.
  let I : Finset (Fin 5) := Finset.univ.filter fun i ↦ (M.ψ i ∩ Q).Nonempty
  let Qplus : Finset V := Q ∪ I.image b
  have hQplus_ind : G.IsIndepSet (Qplus : Set V) := by
    intro u hu v hv huv hadj
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image, Qplus] at hu hv
    rcases hu with huQ | ⟨i, hiI, rfl⟩ <;> rcases hv with hvQ | ⟨j, hjI, rfl⟩
    · exact hQ_ind huQ hvQ huv hadj
    · obtain ⟨q₀, hq₀⟩ := (Finset.mem_filter.mp hjI).2
      rw [Finset.mem_inter] at hq₀
      have hu_φ : u ∈ (M.φ j).1 := by
        rw [← M.neighborFinset_eq_φ hcf hind (hb_mem j), SimpleGraph.mem_neighborFinset]
        exact hadj.symm
      have hadj' : G.Adj u q₀ := M.adj_φ_ψ j u hu_φ q₀ hq₀.1
      exact hQ_ind huQ hq₀.2 hadj'.ne hadj'
    · obtain ⟨q₀, hq₀⟩ := (Finset.mem_filter.mp hiI).2
      rw [Finset.mem_inter] at hq₀
      have hv_φ : v ∈ (M.φ i).1 := by
        rw [← M.neighborFinset_eq_φ hcf hind (hb_mem i), SimpleGraph.mem_neighborFinset]
        exact hadj
      have hadj' : G.Adj v q₀ := M.adj_φ_ψ i v hv_φ q₀ hq₀.1
      exact hQ_ind hvQ hq₀.2 hadj'.ne hadj'
    · obtain ⟨qᵢ, hqᵢ⟩ := (Finset.mem_filter.mp hiI).2
      obtain ⟨qⱼ, hqⱼ⟩ := (Finset.mem_filter.mp hjI).2
      rw [Finset.mem_inter] at hqᵢ hqⱼ
      have hij : (SimpleGraph.andrasfaiGraph 2).Adj i j :=
        (M.adj_of_mem_ψ_iff hcf hind h3s (hb_mem i) (hb_mem j)).mp hadj
      have hadj' : G.Adj qᵢ qⱼ :=
        (M.adj_of_mem_ψ_iff hcf hind h3s hqᵢ.1 hqⱼ.1).mpr hij
      exact hQ_ind hqᵢ.2 hqⱼ.2 hadj'.ne hadj'
  have hQ_disj_Ib : Disjoint Q (I.image b) :=
    hQ_disj_S.mono_right (Finset.image_subset_image (Finset.subset_univ I))
  have hQplus_card : Qplus.card = Q.card + I.card := by
    rw [Finset.card_union_of_disjoint hQ_disj_Ib, Finset.card_image_of_injective _ hb_inj]
  have hQplus_le : Qplus.card ≤ s := hQplus_ind.card_le_indepNum.trans hind
  have hI_le : I.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI_le with hI0 | hI1
  · -- Case `I = ∅`: force `δ(n, s) = 1`, then find a degree-`s` vertex in at most one `M.φ i`.
    have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI0
    have hQ_disj_ψ : ∀ i : Fin 5, Disjoint Q (M.ψ i) := by
      intro i
      rw [disjoint_comm, Finset.disjoint_iff_inter_eq_empty,
        ← Finset.not_nonempty_iff_eq_empty]
      intro hne
      have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hI_empty] at hi
      exact Finset.notMem_empty i hi
    obtain ⟨X, hQX⟩ := exists_fortress_disjoint_of_card_ge_pred hmin hG hQ_ind (by omega)
    let J : Finset (Fin 5) := Finset.univ.filter fun i ↦ M.ψ i ⊆ X.1
    have hJ_ind : (SimpleGraph.andrasfaiGraph 2).IsIndepSet ((J : Finset (Fin 5)) : Set _) := by
      intro i hi j hj _ hadj
      have hbi : b i ∈ X.1 := (Finset.mem_filter.mp hi).2 (hb_mem i)
      have hbj : b j ∈ X.1 := (Finset.mem_filter.mp hj).2 (hb_mem j)
      have hGadj : G.Adj (b i) (b j) :=
        (M.adj_of_mem_ψ_iff hcf hind h3s (hb_mem i) (hb_mem j)).mpr hadj
      exact X.2.1 hbi hbj hGadj.ne hGadj
    have hJ_le : J.card ≤ 2 :=
      SimpleGraph.card_le_of_isIndepSet_andrasfaiGraph (by omega : 1 ≤ 2) hJ_ind
    have hJc_ge : 3 ≤ Jᶜ.card := by
      have := Finset.card_add_card_compl J
      rw [Fintype.card_fin] at this
      omega
    have hX_disj_Jc : Disjoint X.1 (Jᶜ.biUnion M.ψ) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      have hnot_sub : ¬ M.ψ i ⊆ X.1 := by
        intro hsub
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub⟩)
      have hnot_ne : ¬ (M.ψ i ∩ X.1).Nonempty := by
        rw [M.inter_ψ_nonempty_iff_disjoint_φ hcf hind h3s X i,
          ← M.ψ_subset_iff_disjoint_φ hcf hind h3s X i]
        exact hnot_sub
      rw [Finset.not_nonempty_iff_eq_empty, Finset.inter_comm,
        ← Finset.disjoint_iff_inter_eq_empty] at hnot_ne
      exact hnot_ne
    have hQ_disj_Jc : Disjoint Q (Jᶜ.biUnion M.ψ) := by
      rw [Finset.disjoint_biUnion_right]
      intro i _
      exact hQ_disj_ψ i
    have hdisj_ψ : Set.PairwiseDisjoint ((Jᶜ : Finset (Fin 5)) : Set (Fin 5)) M.ψ :=
      fun i _ j _ hij ↦ M.disjoint_ψ hcf hind hij
    have hJc_biUnion_card : (Jᶜ.biUnion M.ψ).card = Jᶜ.card * (3 * s - n) := by
      rw [Finset.card_biUnion hdisj_ψ]
      have hconst : ∀ i ∈ Jᶜ, (M.ψ i).card = 3 * s - n := fun i _ ↦ (M.ψ_isNIndepSet i).card_eq
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have htotal_le : Q.card + X.1.card + Jᶜ.card * (3 * s - n) ≤ n := by
      have hd1 : Disjoint (Q ∪ X.1) (Jᶜ.biUnion M.ψ) :=
        Finset.disjoint_union_left.mpr ⟨hQ_disj_Jc, hX_disj_Jc⟩
      have hcard_u : (Q ∪ X.1 ∪ Jᶜ.biUnion M.ψ).card =
          Q.card + X.1.card + Jᶜ.card * (3 * s - n) := by
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hQX, hJc_biUnion_card]
      rw [← hcard_u]
      exact Finset.card_le_univ _
    have h3mul : 3 * (3 * s - n) ≤ Jᶜ.card * (3 * s - n) := Nat.mul_le_mul_right _ hJc_ge
    have hX_card : X.1.card = s := X.2.card_eq
    have hδ_eq : 11 * s = 4 * n + 1 := by omega
    have hα_eq : Gminus.indepNum = s - 1 := by omega
    -- Count vertices lying in at most one of `(M.φ i).1`.
    let degφ : V → ℕ := fun v ↦ (Finset.univ.filter fun i : Fin 5 ↦ v ∈ (M.φ i).1).card
    let C : Finset V := Finset.univ.filter fun v ↦ degφ v ≤ 1
    have hsum_degφ : ∑ v : V, degφ v = 5 * s := by
      have h1 : ∀ v : V, degφ v = ∑ i : Fin 5, if v ∈ (M.φ i).1 then 1 else 0 := by
        intro v
        dsimp only [degφ]
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
          (∑ v : V, if v ∈ (M.φ i).1 then 1 else 0) = s := by
        intro i _
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_one, (M.φ i).2.card_eq]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hCc_double : 2 * Cᶜ.card ≤ 5 * s := by
      calc 2 * Cᶜ.card
          = ∑ _v ∈ Cᶜ, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Cᶜ, degφ v := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hnot : ¬ degφ v ≤ 1 := by
              intro hle
              exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hle⟩)
            omega
        _ ≤ ∑ v : V, degφ v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = 5 * s := hsum_degφ
    have hC_ge : 3 * s - n ≤ C.card := by
      have := Finset.card_add_card_compl C
      omega
    -- Some `c ∈ C` has degree `> 4 * n - 10 * s = s - 1`, hence degree `s`.
    let L : Finset V := Finset.univ.filter fun x : V ↦ G.degree x ≤ 4 * n - 10 * s
    have hL_lt : L.card < C.card := (card_low_degree_lt hlo hhi hG).trans_le hC_ge
    obtain ⟨c, hcC, hcL⟩ : ∃ c ∈ C, c ∉ L := by
      by_contra hsub
      push Not at hsub
      have : C.card ≤ L.card := Finset.card_le_card fun x hx ↦ hsub x hx
      omega
    have hdeg_c_gt : 4 * n - 10 * s < G.degree c := by
      by_contra hle
      exact hcL (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩)
    have hdeg_c : G.degree c = s := by
      have hle : G.degree c ≤ s := (hcf.degree_le_indepNum c).trans hind
      omega
    let Z : Finset V := G.neighborFinset c
    have hZ_ind : G.IsIndepSet (Z : Set V) := by
      intro u hu v hv huv hadj
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu hv
      have htri : G.IsNClique 3 ({c, u, v} : Finset V) := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact absurd rfl hab
          · exact hu
          · exact hv
          · exact hu.symm
          · exact absurd rfl hab
          · exact hadj
          · exact hv.symm
          · exact hadj.symm
          · exact absurd rfl hab
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [huv]
          · simp [hu.ne, hv.ne]
      exact hcf {c, u, v} htri
    have hZ_card : Z.card = s := by rw [G.card_neighborFinset_eq_degree, hdeg_c]
    let Zv : { X : Finset V // G.IsNIndepSet s X } := ⟨Z, hZ_ind, hZ_card⟩
    -- Since `Gminus.indepNum = s - 1`, `Z` meets `S` at some `b i₀`.
    have hZS_not_disj : ¬ Disjoint Z S := by
      intro hdisj
      have hle : Z.card ≤ Gminus.indepNum := card_le_indepNum_induce_of_disjoint hZ_ind hdisj
      omega
    rw [Finset.not_disjoint_iff] at hZS_not_disj
    obtain ⟨w, hwZ, hwS⟩ := hZS_not_disj
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hwS
    have hc_in_φ : ∀ j : Fin 5, b j ∈ Z ↔ c ∈ (M.φ j).1 := by
      intro j
      rw [SimpleGraph.mem_neighborFinset, ← M.neighborFinset_eq_φ hcf hind (hb_mem j),
        SimpleGraph.mem_neighborFinset, G.adj_comm]
    have hdegφ_c : degφ c ≤ 1 := (Finset.mem_filter.mp hcC).2
    refine ⟨Zv, i₀, ?_, ?_⟩
    · dsimp only
      rw [fortress_adj_iff_disjoint hs_pos, disjoint_comm,
        ← M.inter_ψ_nonempty_iff_disjoint_φ hcf hind h3s Zv i₀]
      exact ⟨b i₀, Finset.mem_inter.mpr ⟨hb_mem i₀, hwZ⟩⟩
    · intro j hj
      rw [fortress_adj_iff_disjoint hs_pos, disjoint_comm,
        ← M.ψ_subset_iff_disjoint_φ hcf hind h3s Zv j] at hj
      have hbj : b j ∈ Z := hj (hb_mem j)
      have hcj : j ∈ Finset.univ.filter (fun i : Fin 5 ↦ c ∈ (M.φ i).1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hc_in_φ j).mp hbj⟩
      have hci₀ : i₀ ∈ Finset.univ.filter (fun i : Fin 5 ↦ c ∈ (M.φ i).1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, (hc_in_φ i₀).mp hwZ⟩
      exact Finset.card_le_one.mp hdegφ_c j hcj i₀ hci₀
  · -- Case `I.card = 1`: `Qplus` has size `s` and is adjacent to the unique element of `I`.
    obtain ⟨i₀, hI_eq⟩ := Finset.card_eq_one.mp hI1
    have hQplus_card_s : Qplus.card = s := by omega
    let Xv : { X : Finset V // G.IsNIndepSet s X } := ⟨Qplus, hQplus_ind, hQplus_card_s⟩
    refine ⟨Xv, i₀, ?_, ?_⟩
    · dsimp only
      rw [fortress_adj_iff_disjoint hs_pos, disjoint_comm,
        ← M.inter_ψ_nonempty_iff_disjoint_φ hcf hind h3s Xv i₀]
      have hbi₀ : b i₀ ∈ Qplus :=
        Finset.mem_union_right Q (Finset.mem_image.mpr ⟨i₀, by simp [hI_eq], rfl⟩)
      exact ⟨b i₀, Finset.mem_inter.mpr ⟨hb_mem i₀, hbi₀⟩⟩
    · intro j hj
      rw [fortress_adj_iff_disjoint hs_pos, disjoint_comm,
        ← M.inter_ψ_nonempty_iff_disjoint_φ hcf hind h3s Xv j] at hj
      obtain ⟨x, hx⟩ := hj
      rw [Finset.mem_inter] at hx
      rcases Finset.mem_union.mp hx.2 with hxQ | hxI
      · have hjI : j ∈ I :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨x, Finset.mem_inter.mpr ⟨hx.1, hxQ⟩⟩⟩
        rw [hI_eq, Finset.mem_singleton] at hjI
        exact hjI
      · obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp hxI
        rw [hI_eq, Finset.mem_singleton] at hkI
        subst hkI
        by_contra hne
        exact Finset.disjoint_left.mp (M.disjoint_ψ hcf hind hne) hx.1 (hb_mem k)

end Papers.arxiv_2308_06070
