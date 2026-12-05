module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Arras, Felix Joos, "Independent
   Sets in Discrete Tori of Odd Sidelength", arXiv:2310.02747, https://arxiv.org/abs/2310.02747,
   DOI: https://doi.org/10.1137/24m1703288. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02747.PolymerModel

/-!
# General Cluster Expansion Terms and Torus Vertex-Class Weights

This module derives general graph-level formulas for the first two cluster expansion terms
$L_1(\mathcal{P}(G, I))$ and $L_2(\mathcal{P}(G, I))$ of the independent-set polymer model,
together with the vertex-class, unit-step, and class-weight sum formulas on $\mathbb{Z}_m^n$
used in Section 4.2 of Patrick Arras and Felix Joos, *Independent Sets in Discrete Tori of Odd
Sidelength* (`arXiv:2310.02747`), proved under standard Lean axioms.

## Main declarations

- `clusterExpansionTerm_one_eq`: $L_1(\mathcal{P}(G, I)) = \sum_{v \notin I} 2^{-|N_G(v, I)|}$.
- `isTwoLinked_pair_iff`: characterization of $(2, I)$-linked non-adjacent pairs $\{v, w\}$.
- `clusterExpansionTerm_two_eq`: exact expansion of $L_2(\mathcal{P}(G, I))$ combining $2$-vertex
  polymers with pairs of incompatible singleton polymers.
- `evenClasses`, `unitVec`, `unitDir`, `classWeight`, and even-class sum evaluations.

## Source correspondence

Corresponds to the cluster classification in
`indepsets_odd_tori.tex` (`arXiv:2310.02747`), Section 4.2
(`L689–733`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_02747

/-! ### 1. General First and Second Cluster Expansion Terms -/

section GeneralClusterTerms

variable {V : Type*} [Fintype V] [DecidableEq V]

private def singletonPolymer (G : SimpleGraph V) (I : Finset V) (v : V)
    (hv : v ∈ Finset.univ \ I) : Polymer G I where
  val := {v}
  subset_compl := Finset.singleton_subset_iff.mpr hv
  isIndep := by simp
  twoLinked := isTwoLinked_singleton G I v

private lemma polymer_len_one_val_card_at {G : SimpleGraph V} {I : Finset V} {r : ℕ}
    (Γ : PolymerClusterAt G I r) (hlen : Γ.len.1 = 1) :
    (Γ.polymers ⟨0, by omega⟩).val.card = r := by
  have hsum : ∑ i : Fin Γ.len.1, (Γ.polymers i).val.card =
      (Γ.polymers ⟨0, by omega⟩).val.card := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro i _ hi
      exfalso
      apply hi
      ext
      have := i.isLt
      omega
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [← hsum]
  exact Γ.size_eq

private noncomputable def clusterOneEquiv (G : SimpleGraph V) (I : Finset V) :
    PolymerClusterAt G I 1 ≃ {v : V // v ∈ Finset.univ \ I} where
  toFun Γ :=
    let hlen : Γ.len.1 = 1 := le_antisymm Γ.len.2.2 Γ.len.2.1
    let h0 : 0 < Γ.len.1 := by omega
    let hcard := polymer_len_one_val_card_at Γ hlen
    let v := (Finset.card_eq_one.mp hcard).choose
    have hv : (Γ.polymers ⟨0, h0⟩).val = {v} := (Finset.card_eq_one.mp hcard).choose_spec
    ⟨v, (Γ.polymers ⟨0, h0⟩).subset_compl (hv ▸ Finset.mem_singleton_self v)⟩
  invFun v :=
    { len := ⟨1, le_rfl, le_rfl⟩
      polymers := fun _ ↦ singletonPolymer G I v.1 v.2
      connected := SimpleGraph.Connected.of_subsingleton
      size_eq := by simp [singletonPolymer] }
  left_inv Γ := by
    have hlen : Γ.len.1 = 1 := le_antisymm Γ.len.2.2 Γ.len.2.1
    refine PolymerClusterAt.ext hlen.symm fun i ↦ Polymer.ext ?_
    have hi : i.cast hlen.symm = ⟨0, by have := Γ.len.2.1; omega⟩ := Fin.ext (by omega)
    dsimp only
    rw [hi]
    exact ((Finset.card_eq_one.mp (polymer_len_one_val_card_at Γ hlen)).choose_spec).symm
  right_inv v := by
    apply Subtype.ext
    dsimp only
    have hcard := polymer_len_one_val_card_at
      { len := ⟨1, le_rfl, le_rfl⟩
        polymers := fun _ ↦ singletonPolymer G I v.1 v.2
        connected := SimpleGraph.Connected.of_subsingleton
        size_eq := by simp [singletonPolymer] } rfl
    have hv : ({v.1} : Finset V) = {(Finset.card_eq_one.mp hcard).choose} :=
      (Finset.card_eq_one.mp hcard).choose_spec
    exact (Finset.mem_singleton.mp (hv ▸ Finset.mem_singleton_self _)).symm

/-- General formula for the first cluster expansion term $L_1(\mathcal{P}(G, I))$ as the sum
of singleton polymer weights over $V(G) \setminus I$. -/
theorem clusterExpansionTerm_one_eq (G : SimpleGraph V) (I : Finset V) :
    clusterExpansionTerm G I 1 =
      ∑ v ∈ Finset.univ \ I, (2 : ℝ)⁻¹ ^ (relNeighborFinset G {v} I).card := by
  rw [clusterExpansionTerm_def]
  refine (Fintype.sum_equiv (clusterOneEquiv G I) _
    (fun v ↦ (2 : ℝ)⁻¹ ^ (relNeighborFinset G {v.1} I).card) fun Γ ↦ ?_).trans
    (Finset.sum_coe_sort (Finset.univ \ I)
      fun v ↦ (2 : ℝ)⁻¹ ^ (relNeighborFinset G {v} I).card)
  have hlen : Γ.len.1 = 1 := le_antisymm Γ.len.2.2 Γ.len.2.1
  have hsub : Subsingleton (Fin Γ.len.1) := Fin.subsingleton_iff_le_one.mpr hlen.le
  have : Nonempty (Fin Γ.len.1) := ⟨⟨0, by omega⟩⟩
  have hurs : ursellFunction (incompatGraph Γ.polymers) = 1 :=
    ursellFunction_subsingleton (incompatGraph Γ.polymers)
  have hprod : ∏ i : Fin Γ.len.1, Polymer.weight G I (Γ.polymers i) =
      Polymer.weight G I (Γ.polymers ⟨0, by omega⟩) := by
    rw [Finset.prod_eq_single ⟨0, by omega⟩]
    · intro i _ hi
      exact False.elim (hi (Subsingleton.elim i _))
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hv : (Γ.polymers ⟨0, by omega⟩).val = {(clusterOneEquiv G I Γ).1} :=
    (Finset.card_eq_one.mp (polymer_len_one_val_card_at Γ hlen)).choose_spec
  rw [hurs, one_mul, hprod, Polymer.weight_def, hv]

private lemma walk_cons_of_ne {W : Type*} {H : SimpleGraph W} {a b : W} (hab : a ≠ b)
    (p : H.Walk a b) :
    ∃ (u : W) (hadj : H.Adj a u) (p' : H.Walk u b), p = .cons hadj p' := by
  cases p with
  | nil => exact False.elim (hab rfl)
  | cons hadj p' => exact ⟨_, hadj, p', rfl⟩

/-- Characterization of $(2, I)$-linkedness for a non-adjacent pair $\{v, w\} \subseteq
V(G) \setminus I$ when $I$ is independent: $\{v, w\}$ is $(2, I)$-linked iff $v$ and $w$ share
a neighbor in $I$. -/
lemma isTwoLinked_pair_iff {G : SimpleGraph V} {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {v w : V} (hv : v ∉ I) (hw : w ∉ I) (hne : v ≠ w) (hnadj : ¬ G.Adj v w) :
    isTwoLinked G I {v, w} ↔
      (relNeighborFinset G {v} I ∩ relNeighborFinset G {w} I).Nonempty := by
  classical
  let U : Finset V := {v, w} ∪ relNeighborFinset G {v, w} I
  have hvU : v ∈ (U : Set V) := by simp [U]
  have hwU : w ∈ (U : Set V) := by simp [U]
  constructor
  · intro hconn
    rw [isTwoLinked_def] at hconn
    obtain ⟨p⟩ := hconn.preconnected ⟨v, hvU⟩ ⟨w, hwU⟩
    let q := p.toPath
    have hne_pt : (⟨v, hvU⟩ : ↥(U : Set V)) ≠ ⟨w, hwU⟩ := fun h ↦ hne (congrArg Subtype.val h)
    obtain ⟨u, hadj₁, p₁, hq⟩ := walk_cons_of_ne hne_pt q.val
    have hadj_vu : G.Adj v u.1 := hadj₁
    have huv : u.1 ≠ v := (G.ne_of_adj hadj_vu).symm
    have huw : u.1 ≠ w := fun h ↦ hnadj (h ▸ hadj_vu)
    have huN : u.1 ∈ relNeighborFinset G {v, w} I := by
      have huU := u.2
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, U] at huU
      rcases huU with (hu | hu) | hN
      · exact False.elim (huv hu)
      · exact False.elim (huw hu)
      · exact hN
    have huI : u.1 ∈ I := relNeighborFinset_subset_right G {v, w} I huN
    have hu_ne_w : u ≠ ⟨w, hwU⟩ := fun h ↦ by
      have heq : u.1 = w := congrArg Subtype.val h
      exact hw (heq ▸ huI)
    obtain ⟨z, hadj₂, p₂, hp₁⟩ := walk_cons_of_ne hu_ne_w p₁
    have hadj_uz : G.Adj u.1 z.1 := hadj₂
    have huz : u.1 ≠ z.1 := G.ne_of_adj hadj_uz
    have hz_not_I : z.1 ∉ I := fun hzI ↦ hI huI hzI huz hadj_uz
    have hz_mem : z.1 ∈ ({v, w} : Finset V) := by
      have hzU := z.2
      simp only [Finset.mem_coe, Finset.mem_union, U] at hzU
      rcases hzU with hzvw | hzN
      · exact hzvw
      · exact False.elim (hz_not_I (relNeighborFinset_subset_right G {v, w} I hzN))
    have hnodup : q.val.support.Nodup := q.property.support_nodup
    rw [hq, hp₁] at hnodup
    have hv_not_mem : (⟨v, hvU⟩ : ↥(U : Set V)) ∉ p₂.support := by
      have h1 : (⟨v, hvU⟩ : ↥(U : Set V)) ∉ u :: p₂.support := by
        simpa using (List.nodup_cons.mp hnodup).1
      exact fun h ↦ h1 (List.mem_cons_of_mem u h)
    have hz_in_p2 : z ∈ p₂.support := by
      cases p₂ <;> simp
    have hzv : z ≠ ⟨v, hvU⟩ := fun h ↦ hv_not_mem (h ▸ hz_in_p2)
    have hzw : z.1 = w := by
      rcases Finset.mem_insert.mp hz_mem with h | h
      · exact False.elim (hzv (Subtype.ext h))
      · exact Finset.mem_singleton.mp h
    have hadj_uw : G.Adj u.1 w := hzw ▸ hadj_uz
    refine ⟨u.1, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact (mem_relNeighborFinset G {v} I u.1).mpr
        ⟨⟨v, Finset.mem_singleton_self v, hadj_vu⟩,
          fun h ↦ hv (Finset.mem_singleton.mp h ▸ huI), huI⟩
    · exact (mem_relNeighborFinset G {w} I u.1).mpr
        ⟨⟨w, Finset.mem_singleton_self w, hadj_uw.symm⟩,
          fun h ↦ hw (Finset.mem_singleton.mp h ▸ huI), huI⟩
  · rintro ⟨u, hu⟩
    rw [Finset.mem_inter, mem_relNeighborFinset, mem_relNeighborFinset] at hu
    rcases hu with ⟨⟨⟨v', hv', hadj_vu⟩, _, huI⟩, ⟨⟨w', hw', hadj_wu⟩, _, _⟩⟩
    rw [Finset.mem_singleton] at hv' hw'
    have hadj_vu' : G.Adj v u := hv' ▸ hadj_vu
    have hadj_wu' : G.Adj w u := hw' ▸ hadj_wu
    have huN : u ∈ relNeighborFinset G {v, w} I :=
      (mem_relNeighborFinset G {v, w} I u).mpr
        ⟨⟨v, Finset.mem_insert_self v {w}, hadj_vu'⟩, fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact hv huI
          · rw [Finset.mem_singleton] at h'; exact hw (h' ▸ huI), huI⟩
    have huU : u ∈ (U : Set V) := Finset.mem_coe.mpr (Finset.mem_union_right _ huN)
    rw [isTwoLinked_def]
    have hreach_v_u : (G.induce (U : Set V)).Reachable ⟨v, hvU⟩ ⟨u, huU⟩ :=
      SimpleGraph.Adj.reachable hadj_vu'
    have hreach_u_w : (G.induce (U : Set V)).Reachable ⟨u, huU⟩ ⟨w, hwU⟩ :=
      SimpleGraph.Adj.reachable hadj_wu'.symm
    have hreach_v_w : (G.induce (U : Set V)).Reachable ⟨v, hvU⟩ ⟨w, hwU⟩ :=
      hreach_v_u.trans hreach_u_w
    have hreach_all : ∀ x : ↥(U : Set V),
        (G.induce (U : Set V)).Reachable ⟨v, hvU⟩ x := fun x ↦ by
      have hxU := x.2
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, U] at hxU
      rcases hxU with (h | h) | hN
      · exact (Subtype.ext h : x = ⟨v, hvU⟩) ▸ SimpleGraph.Reachable.refl _
      · exact (Subtype.ext h : x = ⟨w, hwU⟩) ▸ hreach_v_w
      · obtain ⟨⟨a, ha, hadj_ax⟩, _, _⟩ := (mem_relNeighborFinset G {v, w} I x.1).mp hN
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact SimpleGraph.Adj.reachable hadj_ax
        · rw [Finset.mem_singleton] at ha'
          subst ha'
          exact hreach_v_w.trans (SimpleGraph.Adj.reachable hadj_ax)
    have : Nonempty ↥(U : Set V) := ⟨⟨v, hvU⟩⟩
    exact ⟨fun x y ↦ (hreach_all x).symm.trans (hreach_all y)⟩

private lemma two_inv_pow_pair_eq (G : SimpleGraph V) {I : Finset V} {v w : V}
    (hv : v ∉ I) (hw : w ∉ I) :
    (2 : ℝ)⁻¹ ^ (relNeighborFinset G {v, w} I).card =
      (2 : ℝ) ^ (relNeighborFinset G {v} I ∩ relNeighborFinset G {w} I).card *
        ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {v} I).card *
          (2 : ℝ)⁻¹ ^ (relNeighborFinset G {w} I).card) := by
  have hunion : relNeighborFinset G {v, w} I =
      relNeighborFinset G {v} I ∪ relNeighborFinset G {w} I := by
    rw [show ({v, w} : Finset V) = {v} ∪ {w} by ext; simp]
    exact relNeighborFinset_union_left G (Finset.disjoint_singleton_left.mpr hv)
      (Finset.disjoint_singleton_left.mpr hw)
  have hcard := Finset.card_union_add_card_inter
    (relNeighborFinset G {v} I) (relNeighborFinset G {w} I)
  rw [← hunion] at hcard
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpow : (2 : ℝ)⁻¹ ^ (relNeighborFinset G {v, w} I).card *
      (2 : ℝ)⁻¹ ^ (relNeighborFinset G {v} I ∩ relNeighborFinset G {w} I).card =
      (2 : ℝ)⁻¹ ^ (relNeighborFinset G {v} I).card *
        (2 : ℝ)⁻¹ ^ (relNeighborFinset G {w} I).card := by
    rw [← pow_add, hcard, pow_add]
  calc (2 : ℝ)⁻¹ ^ (relNeighborFinset G {v, w} I).card
      = ((2 : ℝ) ^ (relNeighborFinset G {v} I ∩ relNeighborFinset G {w} I).card *
          (2 : ℝ)⁻¹ ^ (relNeighborFinset G {v} I ∩ relNeighborFinset G {w} I).card) *
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {v, w} I).card := by
        rw [← mul_pow, mul_inv_cancel₀ h2ne, one_pow, one_mul]
    _ = (2 : ℝ) ^ (relNeighborFinset G {v} I ∩ relNeighborFinset G {w} I).card *
          ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {v, w} I).card *
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {v} I ∩ relNeighborFinset G {w} I).card) := by
        ring
    _ = (2 : ℝ) ^ (relNeighborFinset G {v} I ∩ relNeighborFinset G {w} I).card *
          ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {v} I).card *
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {w} I).card) := by
        rw [hpow]

private noncomputable def clusterTwoSumEquiv (G : SimpleGraph V) (I : Finset V) :
    {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 1} ⊕
        {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 2} ≃
      PolymerClusterAt G I 2 where
  toFun s := s.elim Subtype.val Subtype.val
  invFun Γ :=
    if h : Γ.len.1 = 1 then Sum.inl ⟨Γ, h⟩
    else Sum.inr ⟨Γ, by have := Γ.len.2; omega⟩
  left_inv s := by
    rcases s with ⟨Γ, h⟩ | ⟨Γ, h⟩
    · simp [h]
    · simp [show Γ.len.1 ≠ 1 by omega]
  right_inv Γ := by
    by_cases h : Γ.len.1 = 1 <;> simp [h]

private noncomputable def clusterTwoLenOneEquiv (G : SimpleGraph V) (I : Finset V) :
    {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 1} ≃
      {S : Finset V //
        S ⊆ Finset.univ \ I ∧ S.card = 2 ∧ G.IsIndepSet (S : Set V) ∧ isTwoLinked G I S} where
  toFun Γ :=
    let h0 : 0 < Γ.1.len.1 := by omega
    let S := Γ.1.polymers ⟨0, h0⟩
    ⟨S.val, S.subset_compl, polymer_len_one_val_card_at Γ.1 Γ.2, S.isIndep, S.twoLinked⟩
  invFun S :=
    ⟨{ len := ⟨1, le_rfl, by omega⟩
       polymers := fun _ ↦ ⟨S.1, S.2.1, S.2.2.2.1, S.2.2.2.2⟩
       connected := SimpleGraph.Connected.of_subsingleton
       size_eq := by simpa using S.2.2.1 }, rfl⟩
  left_inv Γ := by
    apply Subtype.ext
    refine PolymerClusterAt.ext Γ.2.symm fun i ↦ Polymer.ext ?_
    have hi : i.cast Γ.2.symm = ⟨0, by omega⟩ := Fin.ext (by omega)
    dsimp only
    rw [hi]
  right_inv S := Subtype.ext rfl

private lemma polymer_len_two_val_cards {G : SimpleGraph V} {I : Finset V}
    (Γ : PolymerClusterAt G I 2) (hlen : Γ.len.1 = 2) :
    (Γ.polymers ⟨0, by omega⟩).val.card = 1 ∧
      (Γ.polymers ⟨1, by omega⟩).val.card = 1 := by
  have hs := Γ.size_eq
  have heq : ∑ i : Fin Γ.len.1, (Γ.polymers i).val.card =
      (Γ.polymers ⟨0, by omega⟩).val.card + (Γ.polymers ⟨1, by omega⟩).val.card := by
    have he := Equiv.sum_comp (finCongr hlen)
      (fun i : Fin 2 ↦ (Γ.polymers ⟨i.1, by omega⟩).val.card)
    have he' : ∑ x : Fin Γ.len.1,
        (Γ.polymers ⟨(finCongr hlen x).1, by omega⟩).val.card =
        ∑ x : Fin Γ.len.1, (Γ.polymers x).val.card :=
      Finset.sum_congr rfl fun x _ ↦ by congr 2
    rw [← he', he, Fin.sum_univ_two]
    rfl
  rw [heq] at hs
  have h0 := (Γ.polymers ⟨0, by omega⟩).card_pos
  have h1 := (Γ.polymers ⟨1, by omega⟩).card_pos
  omega

private noncomputable def clusterTwoLenTwoInv (G : SimpleGraph V) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V))
    (p : {p : V × V // p.1 ∈ Finset.univ \ I ∧ p.2 ∈ Finset.univ \ I ∧
      (p.1 = p.2 ∨ G.Adj p.1 p.2 ∨ (p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
        (relNeighborFinset G {p.1} I ∩ relNeighborFinset G {p.2} I).Nonempty))}) :
    {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 2} :=
  ⟨{ len := ⟨2, by omega, le_rfl⟩
     polymers := fun i ↦ if i.1 = 0 then singletonPolymer G I p.1.1 p.2.1
       else singletonPolymer G I p.1.2 p.2.2.1
     connected := by
       have hnot : ¬ (singletonPolymer G I p.1.1 p.2.1).Compatible
           (singletonPolymer G I p.1.2 p.2.2.1) := by
         rw [Polymer.compatible_def]
         rintro ⟨hind, hnt⟩
         dsimp only [singletonPolymer] at hind hnt
         rcases p.2.2.2 with heq | hadj | ⟨hne, hnadj, hne_inter⟩
         · apply hnt
           rw [heq, Finset.union_idempotent]
           exact isTwoLinked_singleton G I p.1.2
         · exact hind (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
             (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
             (G.ne_of_adj hadj) hadj
         · apply hnt
           rw [show ({p.1.1} ∪ {p.1.2} : Finset V) = {p.1.1, p.1.2} by ext; simp]
           exact (isTwoLinked_pair_iff hI (Finset.mem_sdiff.mp p.2.1).2
             (Finset.mem_sdiff.mp p.2.2.1).2 hne hnadj).mpr hne_inter
       have hadj01 : (incompatGraph (fun i : Fin 2 ↦
           if i.1 = 0 then singletonPolymer G I p.1.1 p.2.1
           else singletonPolymer G I p.1.2 p.2.2.1)).Adj 0 1 := by
         rw [incompatGraph_adj]
         exact ⟨by decide, hnot⟩
       have : Nonempty (Fin 2) := ⟨0⟩
       refine ⟨fun x y ↦ ?_⟩
       have hx : x.1 = 0 ∨ x.1 = 1 := by have := x.isLt; dsimp at this; omega
       have hy : y.1 = 0 ∨ y.1 = 1 := by have := y.isLt; dsimp at this; omega
       rcases hx with hx | hx <;> rcases hy with hy | hy
       · obtain rfl : x = 0 := Fin.ext hx
         obtain rfl : y = 0 := Fin.ext hy
         exact SimpleGraph.Reachable.refl _
       · obtain rfl : x = 0 := Fin.ext hx
         obtain rfl : y = 1 := Fin.ext hy
         exact SimpleGraph.Adj.reachable hadj01
       · obtain rfl : x = 1 := Fin.ext hx
         obtain rfl : y = 0 := Fin.ext hy
         exact SimpleGraph.Adj.reachable hadj01.symm
       · obtain rfl : x = 1 := Fin.ext hx
         obtain rfl : y = 1 := Fin.ext hy
         exact SimpleGraph.Reachable.refl _
     size_eq := by simp [Fin.sum_univ_two, singletonPolymer] }, rfl⟩

private noncomputable def clusterTwoLenTwoEquiv (G : SimpleGraph V) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) :
    {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 2} ≃
      {p : V × V // p.1 ∈ Finset.univ \ I ∧ p.2 ∈ Finset.univ \ I ∧
        (p.1 = p.2 ∨ G.Adj p.1 p.2 ∨ (p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
          (relNeighborFinset G {p.1} I ∩ relNeighborFinset G {p.2} I).Nonempty))} where
  toFun Γ := by
    have hcards := polymer_len_two_val_cards Γ.1 Γ.2
    let S0 := Γ.1.polymers ⟨0, by omega⟩
    let S1 := Γ.1.polymers ⟨1, by omega⟩
    let v := (Finset.card_eq_one.mp hcards.1).choose
    let w := (Finset.card_eq_one.mp hcards.2).choose
    have hv : S0.val = {v} := (Finset.card_eq_one.mp hcards.1).choose_spec
    have hw : S1.val = {w} := (Finset.card_eq_one.mp hcards.2).choose_spec
    have hvU : v ∈ Finset.univ \ I := S0.subset_compl (hv ▸ Finset.mem_singleton_self v)
    have hwU : w ∈ Finset.univ \ I := S1.subset_compl (hw ▸ Finset.mem_singleton_self w)
    have hcompat : ¬ S0.Compatible S1 := by
      have hadj : (incompatGraph Γ.1.polymers).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        obtain ⟨p⟩ := Γ.1.connected ⟨0, by omega⟩ ⟨1, by omega⟩
        cases p with
        | @cons _ j _ hij _ =>
          have h2 : Γ.1.len.1 = 2 := Γ.2
          have hj_lt : j.1 < 2 := by have := j.isLt; omega
          have hj_ne : j.1 ≠ 0 := fun h ↦
            ((incompatGraph Γ.1.polymers).ne_of_adj hij) (Fin.ext h.symm)
          have h1 : 1 < Γ.1.len.1 := by omega
          have hj : j = ⟨1, h1⟩ := Fin.ext (show j.1 = 1 by omega)
          exact hj ▸ hij
      exact ((incompatGraph_adj Γ.1.polymers _ _).mp hadj).2
    have hcond : v = w ∨ G.Adj v w ∨ (v ≠ w ∧ ¬ G.Adj v w ∧
        (relNeighborFinset G {v} I ∩ relNeighborFinset G {w} I).Nonempty) := by
      by_cases hvw : v = w
      · exact Or.inl hvw
      · by_cases hadj : G.Adj v w
        · exact Or.inr (Or.inl hadj)
        · refine Or.inr (Or.inr ⟨hvw, hadj, ?_⟩)
          rw [Polymer.compatible_def, hv, hw] at hcompat
          have hind : G.IsIndepSet (({v} ∪ {w} : Finset V) : Set V) := by
            intro a ha b hb hab hadj_ab
            simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union,
              Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact hab rfl
            · exact hadj hadj_ab
            · exact hadj hadj_ab.symm
            · exact hab rfl
          have htwo : isTwoLinked G I {v, w} := by
            rw [show ({v, w} : Finset V) = {v} ∪ {w} by ext; simp]
            by_contra hnt
            exact hcompat ⟨hind, hnt⟩
          exact (isTwoLinked_pair_iff hI (Finset.mem_sdiff.mp hvU).2
            (Finset.mem_sdiff.mp hwU).2 hvw hadj).mp htwo
    exact ⟨(v, w), hvU, hwU, hcond⟩
  invFun := clusterTwoLenTwoInv G I hI
  left_inv Γ := by
    apply Subtype.ext
    refine PolymerClusterAt.ext Γ.2.symm fun i ↦ Polymer.ext ?_
    dsimp only [clusterTwoLenTwoInv]
    have hlt : i.1 < 2 := i.isLt
    have hi : i.1 = 0 ∨ i.1 = 1 := by omega
    have hcards := polymer_len_two_val_cards Γ.1 Γ.2
    rcases hi with h0 | h1
    · have hi0 : i.cast Γ.2.symm = ⟨0, by omega⟩ := Fin.ext h0
      simp only [h0, ↓reduceIte, singletonPolymer, hi0]
      exact ((Finset.card_eq_one.mp hcards.1).choose_spec).symm
    · have hi1 : i.cast Γ.2.symm = ⟨1, by omega⟩ := Fin.ext h1
      have hne0 : i.1 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, singletonPolymer, hi1]
      exact ((Finset.card_eq_one.mp hcards.2).choose_spec).symm
  right_inv p := by
    apply Subtype.ext
    ext1 <;> dsimp only
    · have hcards := polymer_len_two_val_cards
        (clusterTwoLenTwoInv G I hI p).1 (clusterTwoLenTwoInv G I hI p).2
      have hspec := (Finset.card_eq_one.mp hcards.1).choose_spec
      change ({p.1.1} : Finset V) = {(Finset.card_eq_one.mp hcards.1).choose} at hspec
      exact (Finset.mem_singleton.mp (hspec ▸ Finset.mem_singleton_self _)).symm
    · have hcards := polymer_len_two_val_cards
        (clusterTwoLenTwoInv G I hI p).1 (clusterTwoLenTwoInv G I hI p).2
      have hspec := (Finset.card_eq_one.mp hcards.2).choose_spec
      change ({p.1.2} : Finset V) = {(Finset.card_eq_one.mp hcards.2).choose} at hspec
      exact (Finset.mem_singleton.mp (hspec ▸ Finset.mem_singleton_self _)).symm

/-- General formula for the second cluster expansion term $L_2(\mathcal{P}(G, I))$ combining
size-$2$ polymers with pairs of incompatible singleton polymers. -/
theorem clusterExpansionTerm_two_eq (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    clusterExpansionTerm G I 2 =
      (-1 / 2 : ℝ) *
          (∑ v ∈ Finset.univ \ I, (2 : ℝ)⁻¹ ^ (2 * (relNeighborFinset G {v} I).card)) +
        (-1 / 2 : ℝ) *
          (∑ p ∈ ((Finset.univ \ I) ×ˢ (Finset.univ \ I)).filter (fun p ↦ G.Adj p.1 p.2),
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
              (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card) +
        (1 / 2 : ℝ) *
          (∑ p ∈ ((Finset.univ \ I) ×ˢ (Finset.univ \ I)).filter
              (fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
                (relNeighborFinset G {p.1} I ∩ relNeighborFinset G {p.2} I).Nonempty),
            ((2 : ℝ) ^ (relNeighborFinset G {p.1} I ∩ relNeighborFinset G {p.2} I).card - 1) *
              ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
                (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card)) := by
  let U : Finset V := Finset.univ \ I
  let P₂ : Finset (V × V) := (U ×ˢ U).filter
    fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
      (relNeighborFinset G {p.1} I ∩ relNeighborFinset G {p.2} I).Nonempty
  let Q₂ : Finset (V × V) := (U ×ˢ U).filter
    fun p ↦ p.1 = p.2 ∨ G.Adj p.1 p.2 ∨ (p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
      (relNeighborFinset G {p.1} I ∩ relNeighborFinset G {p.2} I).Nonempty)
  let D_eq : Finset (V × V) := (U ×ˢ U).filter fun p ↦ p.1 = p.2
  let D_adj : Finset (V × V) := (U ×ˢ U).filter fun p ↦ G.Adj p.1 p.2
  have hsplit : clusterExpansionTerm G I 2 =
      (∑ Γ : {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 1}, Γ.1.weight) +
        (∑ Γ : {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 2}, Γ.1.weight) := by
    rw [clusterExpansionTerm_eq_sum_weight]
    have heq := Fintype.sum_equiv (clusterTwoSumEquiv G I)
      (fun s ↦ (s.elim Subtype.val Subtype.val).weight) PolymerClusterAt.weight
      fun s ↦ by cases s <;> rfl
    rw [← heq, Fintype.sum_sum_type]
    rfl
  have hsum1 :
      (∑ Γ : {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 1}, Γ.1.weight) =
        (1 / 2 : ℝ) * ∑ p ∈ P₂,
          (2 : ℝ) ^ (relNeighborFinset G {p.1} I ∩ relNeighborFinset G {p.2} I).card *
            ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
              (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card) := by
    classical
    let 𝒞₂ : Finset (Finset V) := (U.powersetCard 2).filter
      fun S : Finset V ↦ G.IsIndepSet (S : Set V) ∧ isTwoLinked G I S
    have h𝒞₂ :
        (∑ Γ : {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 1}, Γ.1.weight) =
          ∑ S ∈ 𝒞₂, (2 : ℝ)⁻¹ ^ (relNeighborFinset G S I).card := by
      let e₁ : {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 1} ≃ ↥𝒞₂ :=
        (clusterTwoLenOneEquiv G I).trans
          { toFun := fun S ↦ ⟨S.1, Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨S.2.1, S.2.2.1⟩, S.2.2.2⟩⟩
            invFun := fun S ↦
              let hm := Finset.mem_filter.mp S.2
              let hp := Finset.mem_powersetCard.mp hm.1
              ⟨S.1, hp.1, hp.2, hm.2⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
      refine (Fintype.sum_equiv e₁ _
        (fun S ↦ (2 : ℝ)⁻¹ ^ (relNeighborFinset G S.1 I).card) fun Γ ↦ ?_).trans
        (Finset.sum_coe_sort 𝒞₂ fun S ↦ (2 : ℝ)⁻¹ ^ (relNeighborFinset G S I).card)
      have hsub : Subsingleton (Fin Γ.1.len.1) := Fin.subsingleton_iff_le_one.mpr Γ.2.le
      have : Nonempty (Fin Γ.1.len.1) := ⟨⟨0, by omega⟩⟩
      have hurs : ursellFunction (incompatGraph Γ.1.polymers) = 1 :=
        ursellFunction_subsingleton (incompatGraph Γ.1.polymers)
      have hprod : ∏ i : Fin Γ.1.len.1, Polymer.weight G I (Γ.1.polymers i) =
          Polymer.weight G I (Γ.1.polymers ⟨0, by omega⟩) := by
        rw [Finset.prod_eq_single ⟨0, by omega⟩]
        · intro i _ hi
          exact False.elim (hi (Subsingleton.elim i _))
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      rw [PolymerClusterAt.weight_def, hurs, one_mul, hprod, Polymer.weight_def]
      rfl
    have hfib :
        ∑ p ∈ P₂, (2 : ℝ) ^ (relNeighborFinset G {p.1} I ∩ relNeighborFinset G {p.2} I).card *
          ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card) =
          2 * ∑ S ∈ 𝒞₂, (2 : ℝ)⁻¹ ^ (relNeighborFinset G S I).card := by
      have hmaps : ∀ p ∈ P₂, ({p.1, p.2} : Finset V) ∈ 𝒞₂ := fun p hp ↦ by
        obtain ⟨hpU, hne, hnadj, hne_inter⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1U, h2U⟩ := Finset.mem_product.mp hpU
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
          ?_, (isTwoLinked_pair_iff hI (Finset.mem_sdiff.mp h1U).2
            (Finset.mem_sdiff.mp h2U).2 hne hnadj).mpr hne_inter⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h1U
          · exact (Finset.mem_singleton.mp hx') ▸ h2U
        · intro a ha b hb hab hadj
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact hab rfl
          · exact hnadj hadj
          · exact hnadj hadj.symm
          · exact hab rfl
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSmem := Finset.mem_filter.mp hS
      have hSpow := Finset.mem_powersetCard.mp hSmem.1
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hSpow.2
      have haU : a ∈ U := hSpow.1 (Finset.mem_insert_self a {b})
      have hbU : b ∈ U := hSpow.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hnadj : ¬ G.Adj a b := fun hadj ↦ hSmem.2.1
        (Finset.mem_coe.mpr (Finset.mem_insert_self a {b}))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hab hadj
      have hne_inter : (relNeighborFinset G {a} I ∩ relNeighborFinset G {b} I).Nonempty :=
        (isTwoLinked_pair_iff hI (Finset.mem_sdiff.mp haU).2 (Finset.mem_sdiff.mp hbU).2
          hab hnadj).mp hSmem.2.2
      have hfib_eq :
          P₂.filter (fun p ↦ ({p.1, p.2} : Finset V) = {a, b}) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, P₂]
        constructor
        · rintro ⟨⟨_, hxy, _, _⟩, hpair⟩
          have hx : x ∈ ({a, b} : Finset V) := hpair ▸ Finset.mem_insert_self x {y}
          have hy : y ∈ ({a, b} : Finset V) :=
            hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact False.elim (hxy rfl)
          · left; exact ⟨rfl, Finset.mem_singleton.mp hy'⟩
          · right; exact ⟨Finset.mem_singleton.mp hx', rfl⟩
          · rw [Finset.mem_singleton] at hx' hy'; exact False.elim (hxy (hx'.trans hy'.symm))
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨Finset.mem_product.mpr ⟨haU, hbU⟩, hab, hnadj, hne_inter⟩, rfl⟩
          · refine ⟨⟨Finset.mem_product.mpr ⟨hbU, haU⟩, hab.symm, fun h ↦ hnadj h.symm, ?_⟩, ?_⟩
            · simpa [Finset.inter_comm] using hne_inter
            · ext z; simp [or_comm]
      have hval_ab : (2 : ℝ) ^ (relNeighborFinset G {a} I ∩ relNeighborFinset G {b} I).card *
          ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {a} I).card *
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {b} I).card) =
          (2 : ℝ)⁻¹ ^ (relNeighborFinset G {a, b} I).card :=
        (two_inv_pow_pair_eq G (Finset.mem_sdiff.mp haU).2 (Finset.mem_sdiff.mp hbU).2).symm
      have hval_ba : (2 : ℝ) ^ (relNeighborFinset G {b} I ∩ relNeighborFinset G {a} I).card *
          ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {b} I).card *
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {a} I).card) =
          (2 : ℝ)⁻¹ ^ (relNeighborFinset G {a, b} I).card := by
        rw [Finset.inter_comm, mul_comm ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {b} I).card),
          hval_ab]
      have hne_pair : (a, b) ≠ (b, a) := fun h ↦ hab (congrArg Prod.fst h)
      rw [hfib_eq, Finset.sum_pair hne_pair, hval_ab, hval_ba, two_mul]
    rw [h𝒞₂, hfib]
    ring
  have hsum2 :
      (∑ Γ : {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 2}, Γ.1.weight) =
        (-1 / 2 : ℝ) * ∑ p ∈ Q₂,
          (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card := by
    have hQ₂ :
        (∑ Γ : {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 2}, Γ.1.weight) =
          ∑ p ∈ Q₂, (-1 / 2 : ℝ) *
            ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
              (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card) := by
      let e₂ : {Γ : PolymerClusterAt G I 2 // Γ.len.1 = 2} ≃ ↥Q₂ :=
        (clusterTwoLenTwoEquiv G I hI).trans
          { toFun := fun p ↦ ⟨p.1, Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨p.2.1, p.2.2.1⟩, p.2.2.2⟩⟩
            invFun := fun p ↦
              let hm := Finset.mem_filter.mp p.2
              let hp := Finset.mem_product.mp hm.1
              ⟨p.1, hp.1, hp.2, hm.2⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
      refine (Fintype.sum_equiv e₂ _ _ fun Γ ↦ ?_).trans (Finset.sum_coe_sort Q₂ _)
      have hcard_fin : Fintype.card (Fin Γ.1.len.1) = 2 := by simp [Γ.2]
      have hurs : ursellFunction (incompatGraph Γ.1.polymers) = -1 / 2 :=
        ursellFunction_eq_neg_half_of_card_two hcard_fin Γ.1.connected
      have hcards := polymer_len_two_val_cards Γ.1 Γ.2
      have hv : (Γ.1.polymers ⟨0, by omega⟩).val = {(e₂ Γ).1.1} :=
        (Finset.card_eq_one.mp hcards.1).choose_spec
      have hw : (Γ.1.polymers ⟨1, by omega⟩).val = {(e₂ Γ).1.2} :=
        (Finset.card_eq_one.mp hcards.2).choose_spec
      have hprod : ∏ i : Fin Γ.1.len.1, Polymer.weight G I (Γ.1.polymers i) =
          Polymer.weight G I (Γ.1.polymers ⟨0, by omega⟩) *
            Polymer.weight G I (Γ.1.polymers ⟨1, by omega⟩) := by
        have he := Equiv.prod_comp (finCongr Γ.2)
          (fun i : Fin 2 ↦ Polymer.weight G I (Γ.1.polymers ⟨i.1, by omega⟩))
        have he' : ∏ x : Fin Γ.1.len.1,
            Polymer.weight G I (Γ.1.polymers ⟨(finCongr Γ.2 x).1, by omega⟩) =
            ∏ x : Fin Γ.1.len.1, Polymer.weight G I (Γ.1.polymers x) :=
          Finset.prod_congr rfl fun x _ ↦ by congr 2
        rw [← he', he, Fin.prod_univ_two]
        rfl
      rw [PolymerClusterAt.weight_def, hurs, hprod, Polymer.weight_def, Polymer.weight_def,
        hv, hw]
    rw [hQ₂, ← Finset.mul_sum]
  have hQ₂_split :
      (∑ p ∈ Q₂,
        (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
          (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card) =
        (∑ v ∈ U, (2 : ℝ)⁻¹ ^ (2 * (relNeighborFinset G {v} I).card)) +
          (∑ p ∈ D_adj,
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
              (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card) +
          (∑ p ∈ P₂,
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
              (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card) := by
    have hQ₂_eq : Q₂ = D_eq ∪ (D_adj ∪ P₂) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Q₂, D_eq, D_adj, P₂]
      constructor
      · rintro ⟨hpU, h1 | h2 | h3⟩
        · exact Or.inl ⟨hpU, h1⟩
        · exact Or.inr (Or.inl ⟨hpU, h2⟩)
        · exact Or.inr (Or.inr ⟨hpU, h3⟩)
      · rintro (⟨hpU, h1⟩ | ⟨hpU, h2⟩ | ⟨hpU, h3⟩)
        · exact ⟨hpU, Or.inl h1⟩
        · exact ⟨hpU, Or.inr (Or.inl h2)⟩
        · exact ⟨hpU, Or.inr (Or.inr h3)⟩
    have hdisj1 : Disjoint D_eq (D_adj ∪ P₂) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, heq⟩ := Finset.mem_filter.mp hp1
      rcases Finset.mem_union.mp hp2 with hadj | hp
      · exact (G.ne_of_adj (Finset.mem_filter.mp hadj).2) heq
      · exact (Finset.mem_filter.mp hp).2.1 heq
    have hdisj2 : Disjoint D_adj P₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2.2.1 (Finset.mem_filter.mp hp1).2
    have hdiag :
        ∑ p ∈ D_eq,
          (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card =
          ∑ v ∈ U, (2 : ℝ)⁻¹ ^ (2 * (relNeighborFinset G {v} I).card) := by
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ hfst
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext hfst (h1.symm.trans (hfst.trans h2))
      · intro v hv
        exact ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hv⟩, rfl⟩, rfl⟩
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        rw [h1, ← pow_add, two_mul]
    rw [hQ₂_eq, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hdiag, add_assoc]
  rw [hsplit, hsum1, hsum2, hQ₂_split]
  have hP₂ :
      (1 / 2 : ℝ) *
          (∑ p ∈ P₂,
            (2 : ℝ) ^ (relNeighborFinset G {p.1} I ∩ relNeighborFinset G {p.2} I).card *
              ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
                (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card)) +
        (-1 / 2 : ℝ) *
          (∑ p ∈ P₂,
            (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
              (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card) =
      (1 / 2 : ℝ) *
        ∑ p ∈ P₂,
          ((2 : ℝ) ^ (relNeighborFinset G {p.1} I ∩ relNeighborFinset G {p.2} I).card - 1) *
            ((2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.1} I).card *
              (2 : ℝ)⁻¹ ^ (relNeighborFinset G {p.2} I).card) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  linarith

end GeneralClusterTerms

/-! ### 2. Torus Vertex Classes, Unit Steps, Class Sums, and Difference Sets -/

section TorusDiffAndClassSums

/-- Even vertex classes `p : Fin m` (those with `Even p.val`), forming $\overline{I_0}$
when $m$ is odd. -/
def evenClasses (m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun p : Fin m ↦ Even p.val

@[simp]
lemma mem_evenClasses {m : ℕ} {p : Fin m} :
    p ∈ evenClasses m ↔ Even p.val := by
  simp [evenClasses]

private lemma odd_eq_two_mul_div_add_one' {m : ℕ} (hodd : Odd m) : m = 2 * (m / 2) + 1 := by
  rcases hodd with ⟨k, rfl⟩
  omega

private lemma evenClasses_card {m : ℕ} [NeZero m] (hodd : Odd m) :
    (evenClasses m).card = (m + 1) / 2 := by
  have hm_eq := odd_eq_two_mul_div_add_one' hodd
  have himg : evenClasses m =
      (Finset.range ((m + 1) / 2)).image fun k ↦ Fin.ofNat m (2 * k) := by
    ext p
    simp only [mem_evenClasses, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk⟩
      have hlt : p.val < m := p.isLt
      refine ⟨k, by omega, Fin.ext ?_⟩
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), hk]
      omega
    · rintro ⟨k, hk, rfl⟩
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact even_two_mul k
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
  have hv := congrArg Fin.val heq
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_val_one' {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : Fin m).val = 1 := by
  simp [Nat.mod_eq_of_lt hm]

private lemma fin_val_two' {m : ℕ} [NeZero m] (hm : 3 ≤ m) : (2 : Fin m).val = 2 := by
  change (Fin.ofNat m 2).val = 2
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hm]

private lemma fin_val_neg_nat {m : ℕ} [NeZero m] {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (-(Fin.ofNat m k)).val = m - k := by
  have hval : (Fin.ofNat m k).val = k := by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hkm]
  have hne : Fin.ofNat m k ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h
    rw [hval, Fin.val_zero] at this
    omega
  rw [Fin.val_neg]
  split_ifs with h0
  · exact False.elim (hne h0)
  · rw [hval]

private lemma fin_val_neg_one' {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (-1 : Fin m).val = m - 1 :=
  fin_val_neg_nat (m := m) (k := 1) le_rfl hm

private lemma fin_val_neg_two' {m : ℕ} [NeZero m] (hm : 3 ≤ m) : (-2 : Fin m).val = m - 2 :=
  fin_val_neg_nat (m := m) (k := 2) (by omega) hm

private lemma fin_val_neg_three' {m : ℕ} [NeZero m] (hm : 4 ≤ m) : (-3 : Fin m).val = m - 3 :=
  fin_val_neg_nat (m := m) (k := 3) (by omega) hm

lemma zero_mem_evenClasses {m : ℕ} [NeZero m] : (0 : Fin m) ∈ evenClasses m := by
  simp [mem_evenClasses]

lemma neg_one_mem_evenClasses {m : ℕ} [NeZero m] (hm : 2 ≤ m) (hodd : Odd m) :
    (-1 : Fin m) ∈ evenClasses m := by
  rw [mem_evenClasses, fin_val_neg_one' hm]
  rcases hodd with ⟨k, rfl⟩
  exact ⟨k, by omega⟩

private lemma two_mem_evenClasses {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    (2 : Fin m) ∈ evenClasses m := by
  rw [mem_evenClasses, fin_val_two' hm]
  exact ⟨1, rfl⟩

private lemma neg_three_mem_evenClasses {m : ℕ} [NeZero m] (hm : 4 ≤ m) (hodd : Odd m) :
    (-3 : Fin m) ∈ evenClasses m := by
  rw [mem_evenClasses, fin_val_neg_three' hm]
  rcases hodd with ⟨k, rfl⟩
  exact ⟨k - 1, by omega⟩

lemma zero_ne_neg_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (0 : Fin m) ≠ -1 := fun h ↦ by
  have := congrArg Fin.val h
  rw [Fin.val_zero, fin_val_neg_one' hm] at this
  omega

private lemma fin_ne_of_val {m : ℕ} {a b : Fin m} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq ↦ h (congrArg Fin.val heq)

lemma fin_five_ne {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    ((0 : Fin m) ≠ 1 ∧ (0 : Fin m) ≠ -1 ∧ (0 : Fin m) ≠ 2 ∧ (0 : Fin m) ≠ -2 ∧
      (1 : Fin m) ≠ -1 ∧ (1 : Fin m) ≠ 2 ∧ (1 : Fin m) ≠ -2 ∧
      (-1 : Fin m) ≠ 2 ∧ (-1 : Fin m) ≠ -2 ∧ (2 : Fin m) ≠ -2) ∧
    ((0 : Fin m) ≠ -3 ∧ (-1 : Fin m) ≠ -3) := by
  have h1 := fin_val_one' (m := m) (by omega)
  have h2 := fin_val_two' (m := m) (by omega)
  have hm1 := fin_val_neg_one' (m := m) (by omega)
  have hm2 := fin_val_neg_two' (m := m) (by omega)
  have hm3 := fin_val_neg_three' (m := m) (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    exact fin_ne_of_val (by simp only [Fin.val_zero, h1, h2, hm1, hm2, hm3]; omega)

lemma fin_two_eq_one_add_one {m : ℕ} [NeZero m] : (2 : Fin m) = 1 + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  change 2 % m = (1 % m + 1 % m) % m
  rw [← Nat.add_mod]

lemma fin_neg_one_add_two {m : ℕ} [NeZero m] (hm : 5 ≤ m) : (-1 : Fin m) + 2 = 1 := by
  apply Fin.ext
  rw [Fin.val_add, fin_val_neg_one' (by omega), fin_val_two' (by omega),
    fin_val_one' (by omega), show m - 1 + 2 = m + 1 by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

lemma fin_neg_three_add_two {m : ℕ} [NeZero m] (hm : 5 ≤ m) : (-3 : Fin m) + 2 = -1 := by
  apply Fin.ext
  rw [Fin.val_add, fin_val_neg_three' (by omega), fin_val_two' (by omega),
    fin_val_neg_one' (by omega), show m - 3 + 2 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]

lemma odd_val_add_one_iff {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) {p : Fin m}
    (hp : Even p.val) : Odd (p + 1).val ↔ p ≠ -1 := by
  have hp_lt : p.val < m := p.isLt
  by_cases hp1 : p = -1
  · subst hp1
    simp
  · have hne_val : p.val ≠ m - 1 := fun h ↦
      hp1 (Fin.ext (h.trans (fin_val_neg_one' (by omega)).symm))
    have hle : p.val ≤ m - 3 := by
      rcases hodd with ⟨k, hk⟩
      rcases hp with ⟨r, hr⟩
      omega
    have hval : (p + 1).val = p.val + 1 := by
      rw [Fin.val_add, fin_val_one' (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    rcases hp with ⟨r, hr⟩
    exact ⟨fun _ ↦ hp1, fun _ ↦ ⟨r, by omega⟩⟩

lemma odd_val_sub_one_iff {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) {p : Fin m}
    (hp : Even p.val) : Odd (p - 1).val ↔ p ≠ 0 := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_sub, ne_eq, not_true_eq_false, iff_false]
    rw [fin_val_neg_one' (by omega)]
    rcases hodd with ⟨k, rfl⟩
    exact Nat.not_odd_iff_even.mpr ⟨k, by omega⟩
  · have hpos : 1 ≤ p.val := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
    have h1le : (1 : Fin m) ≤ p := by
      change (1 : Fin m).val ≤ p.val
      rw [fin_val_one' (by omega)]
      exact hpos
    have hval : (p - 1).val = p.val - 1 := by
      rw [Fin.sub_val_of_le h1le, fin_val_one' (by omega)]
    rw [hval]
    rcases hp with ⟨r, hr⟩
    exact ⟨fun _ ↦ hp0, fun _ ↦ ⟨r - 1, by omega⟩⟩

lemma even_add_two_iff {m : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) {p : Fin m}
    (hp : Even p.val) : Even (p + 2 : Fin m).val ↔ p ≠ -1 := by
  by_cases hp1 : p = -1
  · subst hp1
    simp only [ne_eq, not_true_eq_false, iff_false]
    rw [fin_neg_one_add_two hm, fin_val_one' (by omega)]
    exact Nat.not_even_one
  · have hne_val : p.val ≠ m - 1 := fun h ↦
      hp1 (Fin.ext (h.trans (fin_val_neg_one' (by omega)).symm))
    have hp_lt : p.val < m := p.isLt
    have hle : p.val ≤ m - 3 := by
      rcases hodd with ⟨k, hk⟩
      rcases hp with ⟨r, hr⟩
      omega
    have hval : (p + 2 : Fin m).val = p.val + 2 := by
      rw [Fin.val_add, fin_val_two' (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    rcases hp with ⟨r, hr⟩
    exact ⟨fun _ ↦ hp1, fun _ ↦ ⟨r + 1, by omega⟩⟩

lemma even_sub_two_iff {m : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) {p : Fin m}
    (hp : Even p.val) : Even (p - 2 : Fin m).val ↔ p ≠ 0 := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_sub, ne_eq, not_true_eq_false, iff_false]
    rw [fin_val_neg_two' (by omega)]
    rcases hodd with ⟨k, rfl⟩
    exact Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩
  · have hpos : 1 ≤ p.val := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
    have hge2 : 2 ≤ p.val := by rcases hp with ⟨r, hr⟩; omega
    have h2le : (2 : Fin m) ≤ p := by
      change (2 : Fin m).val ≤ p.val
      rw [fin_val_two' (by omega)]
      exact hge2
    have hval : (p - 2 : Fin m).val = p.val - 2 := by
      rw [Fin.sub_val_of_le h2le, fin_val_two' (by omega)]
    rw [hval]
    rcases hp with ⟨r, hr⟩
    exact ⟨fun _ ↦ hp0, fun _ ↦ ⟨r - 1, by omega⟩⟩

/-- Standard $i$-th basis vector $e_i$ in $\mathbb{Z}_m^n$. -/
def unitVec (m n : ℕ) [NeZero m] (i : Fin n) : Fin n → Fin m :=
  fun j ↦ if j = i then 1 else 0

@[simp]
lemma unitVec_apply_self {m n : ℕ} [NeZero m] (i : Fin n) : unitVec m n i i = 1 := by
  simp [unitVec]

lemma unitVec_apply_of_ne {m n : ℕ} [NeZero m] {i j : Fin n} (h : j ≠ i) :
    unitVec m n i j = 0 := by
  simp [unitVec, h]

lemma vertexClass_unitVec {m n : ℕ} [NeZero m] (i : Fin n) :
    vertexClass (unitVec m n i) = 1 := by
  rw [vertexClass_def, Finset.sum_eq_single i]
  · exact unitVec_apply_self i
  · intro j _ hj; exact unitVec_apply_of_ne hj
  · intro h; exact False.elim (h (Finset.mem_univ i))

lemma vertexClass_add {m n : ℕ} [NeZero m] (u v : Fin n → Fin m) :
    vertexClass (u + v) = vertexClass u + vertexClass v := by
  simp [vertexClass_def, Finset.sum_add_distrib]

lemma vertexClass_sub {m n : ℕ} [NeZero m] (u v : Fin n → Fin m) :
    vertexClass (u - v) = vertexClass u - vertexClass v := by
  simp [vertexClass_def, Finset.sum_sub_distrib]

/-- Signed unit step $\pm e_i$ in $\mathbb{Z}_m^n$ (`true` for $+e_i$, `false` for $-e_i$). -/
def unitDir (m n : ℕ) [NeZero m] (p : Fin n × Bool) : Fin n → Fin m :=
  if p.2 then unitVec m n p.1 else -unitVec m n p.1

/-- Definitional unfolding of `unitDir`. -/
lemma unitDir_def (m n : ℕ) [NeZero m] (p : Fin n × Bool) :
    unitDir m n p = if p.2 then unitVec m n p.1 else -unitVec m n p.1 := by
  rfl

@[simp]
lemma unitDir_true {m n : ℕ} [NeZero m] (i : Fin n) :
    unitDir m n (i, true) = unitVec m n i := by
  simp [unitDir]

@[simp]
lemma unitDir_false {m n : ℕ} [NeZero m] (i : Fin n) :
    unitDir m n (i, false) = -unitVec m n i := by
  simp [unitDir]

lemma unitDir_apply {m n : ℕ} [NeZero m] (p : Fin n × Bool) (k : Fin n) :
    unitDir m n p k = if k = p.1 then (if p.2 then 1 else -1) else 0 := by
  cases hb : p.2 <;> by_cases hk : k = p.1 <;>
    simp [unitDir, hb, hk, unitVec_apply_self, unitVec_apply_of_ne]

lemma neg_unitDir {m n : ℕ} [NeZero m] (i : Fin n) (b : Bool) :
    -(unitDir m n (i, b)) = unitDir m n (i, !b) := by
  ext k
  rw [Pi.neg_apply, unitDir_apply, unitDir_apply]
  cases b <;> by_cases hk : k = i <;> simp [hk]

lemma vertexClass_add_unitDir {m n : ℕ} [NeZero m] (v : Fin n → Fin m) (p : Fin n × Bool) :
    vertexClass (v + unitDir m n p) =
      if p.2 then vertexClass v + 1 else vertexClass v - 1 := by
  cases hb : p.2
  · simp [unitDir, hb, vertexClass_add, vertexClass_neg, vertexClass_unitVec, sub_eq_add_neg]
  · simp [unitDir, hb, vertexClass_add, vertexClass_unitVec]

lemma discreteTorus_adj_unitDir_iff {m n : ℕ} [NeZero m] (hm : 3 ≤ m)
    (u v : Fin n → Fin m) :
    (discreteTorus m n).Adj u v ↔ ∃ p : Fin n × Bool, v = u + unitDir m n p := by
  rw [discreteTorus_adj_iff (by omega)]
  constructor
  · rintro ⟨j, hdiff, heq⟩
    rcases hdiff with hsub | hadd
    · refine ⟨(j, false), funext fun k ↦ ?_⟩
      by_cases hk : k = j
      · subst hk
        have hv : v k = u k - 1 := by rw [← hsub]; abel
        simp [unitDir, hv, sub_eq_add_neg]
      · simp [unitDir, unitVec_apply_of_ne hk, heq k hk]
    · refine ⟨(j, true), funext fun k ↦ ?_⟩
      by_cases hk : k = j
      · subst hk
        have hv : v k = u k + 1 := by rw [← hadd]; abel
        simp [unitDir, hv]
      · simp [unitDir, unitVec_apply_of_ne hk, heq k hk]
  · rintro ⟨⟨j, b⟩, rfl⟩
    refine ⟨j, ?_, fun k hk ↦ ?_⟩
    · cases b <;> simp [unitDir]
    · cases b <;> simp [unitDir, unitVec_apply_of_ne hk]

lemma unitDir_injective {m n : ℕ} [NeZero m] (hm : 3 ≤ m) :
    Function.Injective (unitDir m n) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
  have h1_ne_0 : (1 : Fin m) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h
    rw [fin_val_one' (by omega), Fin.val_zero] at this
    omega
  have hneg1_ne_0 : (-1 : Fin m) ≠ 0 := fun h ↦ h1_ne_0 (neg_eq_zero.mp h)
  have h1_ne_neg1 : (1 : Fin m) ≠ -1 := fun h ↦ by
    have := congrArg Fin.val h
    rw [fin_val_one' (by omega), fin_val_neg_one' (by omega)] at this
    omega
  have hi : i₁ = i₂ := by
    by_contra hne
    have hval := congrFun heq i₁
    cases b₁ <;> cases b₂ <;>
      simp only [unitDir, ↓reduceIte, Bool.false_eq_true, Pi.neg_apply,
        unitVec_apply_self, unitVec_apply_of_ne hne, neg_zero] at hval
    · exact hneg1_ne_0 hval
    · exact hneg1_ne_0 hval
    · exact h1_ne_0 hval
    · exact h1_ne_0 hval
  subst hi
  have hval := congrFun heq i₁
  cases b₁ <;> cases b₂ <;>
    simp only [unitDir, ↓reduceIte, Bool.false_eq_true, Pi.neg_apply, unitVec_apply_self] at hval
  · rfl
  · exact False.elim (h1_ne_neg1 hval.symm)
  · exact False.elim (h1_ne_neg1 hval)
  · rfl

/-- Singleton polymer weight $2^{-|N(v, I_0)|}$ for a vertex of class `p : Fin m`. -/
noncomputable def classWeight (m n : ℕ) [NeZero m] (p : Fin m) : ℝ :=
  if p = 0 ∨ p = -1 then (2 : ℝ)⁻¹ ^ n else (2 : ℝ)⁻¹ ^ (2 * n)

/-- Definitional unfolding of `classWeight`. -/
lemma classWeight_def (m n : ℕ) [NeZero m] (p : Fin m) :
    classWeight m n p = if p = 0 ∨ p = -1 then (2 : ℝ)⁻¹ ^ n else (2 : ℝ)⁻¹ ^ (2 * n) := by
  rfl

lemma classWeight_zero (m n : ℕ) [NeZero m] : classWeight m n 0 = (2 : ℝ)⁻¹ ^ n := by
  simp [classWeight]

lemma classWeight_neg_one (m n : ℕ) [NeZero m] : classWeight m n (-1) = (2 : ℝ)⁻¹ ^ n := by
  simp [classWeight]

lemma classWeight_of_ne {m n : ℕ} [NeZero m] {p : Fin m} (h0 : p ≠ 0) (hm1 : p ≠ -1) :
    classWeight m n p = (2 : ℝ)⁻¹ ^ (2 * n) := by
  simp [classWeight, h0, hm1]

private lemma evenClasses_erase_two_card {m : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) :
    ((((evenClasses m).erase 0).erase (-1) : Finset (Fin m)).card : ℝ) = ((m : ℝ) - 3) / 2 := by
  have hm1 : (-1 : Fin m) ∈ (evenClasses m).erase 0 :=
    Finset.mem_erase.mpr ⟨(zero_ne_neg_one (by omega)).symm,
      neg_one_mem_evenClasses (by omega) hodd⟩
  have hcard :
      (((evenClasses m).erase 0).erase (-1) : Finset (Fin m)).card = (m + 1) / 2 - 2 := by
    rw [Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem zero_mem_evenClasses,
      evenClasses_card hodd]
    omega
  rw [hcard]
  rcases hodd with ⟨k, rfl⟩
  have hk : 2 ≤ k := by omega
  have h1 : (2 * k + 1 + 1) / 2 - 2 = k - 1 := by omega
  rw [h1, Nat.cast_sub (by omega), Nat.cast_one]
  push_cast
  ring

private lemma evenClasses_erase_three_card {m : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m)
    {a b c : Fin m} (ha : a ∈ evenClasses m) (hb : b ∈ evenClasses m) (hc : c ∈ evenClasses m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (((((evenClasses m).erase a).erase b).erase c).card : ℝ) = ((m : ℝ) - 5) / 2 := by
  have hbc_mem : c ∈ ((evenClasses m).erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
  have hb_mem : b ∈ (evenClasses m).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hcard : ((((evenClasses m).erase a).erase b).erase c).card = (m + 1) / 2 - 3 := by
    rw [Finset.card_erase_of_mem hbc_mem, Finset.card_erase_of_mem hb_mem,
      Finset.card_erase_of_mem ha, evenClasses_card hodd]
    omega
  rw [hcard]
  rcases hodd with ⟨k, rfl⟩
  have hk : 2 ≤ k := by omega
  have h1 : (2 * k + 1 + 1) / 2 - 3 = k - 2 := by omega
  rw [h1, Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma sum_evenClasses_erase2 {m : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m)
    (f : Fin m → ℝ) (c : ℝ) (hc : ∀ p ∈ ((evenClasses m).erase 0).erase (-1), f p = c) :
    ∑ p ∈ evenClasses m, f p = f 0 + f (-1) + ((m : ℝ) - 3) / 2 * c := by
  have hm1 : (-1 : Fin m) ∈ (evenClasses m).erase 0 :=
    Finset.mem_erase.mpr ⟨(zero_ne_neg_one (by omega)).symm,
      neg_one_mem_evenClasses (by omega) hodd⟩
  rw [← Finset.add_sum_erase (evenClasses m) f zero_mem_evenClasses,
    ← Finset.add_sum_erase ((evenClasses m).erase 0) f hm1,
    Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
    evenClasses_erase_two_card hm hodd]
  ring

lemma sum_evenClasses_classWeight {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) :
    ∑ p ∈ evenClasses m, classWeight m n p =
      2 * (2 : ℝ)⁻¹ ^ n + ((m : ℝ) - 3) / 2 * (2 : ℝ)⁻¹ ^ (2 * n) := by
  rw [sum_evenClasses_erase2 hm hodd _ ((2 : ℝ)⁻¹ ^ (2 * n)) fun p hp ↦
    classWeight_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      (Finset.mem_erase.mp hp).1, classWeight_zero, classWeight_neg_one]
  ring

lemma sum_evenClasses_classWeight_sq {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) :
    ∑ p ∈ evenClasses m, classWeight m n p ^ 2 =
      2 * (2 : ℝ)⁻¹ ^ (2 * n) + ((m : ℝ) - 3) / 2 * (2 : ℝ)⁻¹ ^ (4 * n) := by
  rw [sum_evenClasses_erase2 hm hodd _ ((2 : ℝ)⁻¹ ^ (4 * n)) fun p hp ↦ by
    rw [classWeight_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      (Finset.mem_erase.mp hp).1, ← pow_mul]
    ring_nf]
  simp only [classWeight_zero, classWeight_neg_one, ← pow_mul]
  ring_nf

lemma sum_evenClasses_cross {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) :
    ∑ p ∈ evenClasses m,
        ((if p = 0 ∨ p = -1 then (1 : ℝ) else 3) * (classWeight m n p * classWeight m n p)) =
      2 * (2 : ℝ)⁻¹ ^ (2 * n) + 3 * ((m : ℝ) - 3) / 2 * (2 : ℝ)⁻¹ ^ (4 * n) := by
  rw [sum_evenClasses_erase2 hm hodd _ (3 * (2 : ℝ)⁻¹ ^ (4 * n)) fun p hp ↦ by
    have hp1 : p ≠ -1 := (Finset.mem_erase.mp hp).1
    have hp0 : p ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    simp only [hp0, hp1, or_self, ↓reduceIte, classWeight_of_ne hp0 hp1, ← pow_add]
    ring_nf]
  simp only [true_or, or_true, ↓reduceIte, classWeight_zero, classWeight_neg_one, ← pow_add,
    two_mul]
  ring

lemma sum_evenClasses_addTwo {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) :
    ∑ p ∈ evenClasses m,
        (if p = -1 then (0 : ℝ) else classWeight m n p * classWeight m n (p + 2)) =
      2 * (2 : ℝ)⁻¹ ^ (3 * n) + ((m : ℝ) - 5) / 2 * (2 : ℝ)⁻¹ ^ (4 * n) := by
  let f : Fin m → ℝ := fun p ↦ if p = -1 then 0 else classWeight m n p * classWeight m n (p + 2)
  obtain ⟨_, h0m1, h02, _, _, _, _, hm12, _, _⟩ := (fin_five_ne (m := m) hm).1
  obtain ⟨h0m3, hm1m3⟩ := (fin_five_ne (m := m) hm).2
  have hm1 : (-1 : Fin m) ∈ evenClasses m := neg_one_mem_evenClasses (by omega) hodd
  have h0 : (0 : Fin m) ∈ (evenClasses m).erase (-1) :=
    Finset.mem_erase.mpr ⟨h0m1, zero_mem_evenClasses⟩
  have hm3 : (-3 : Fin m) ∈ ((evenClasses m).erase (-1)).erase 0 :=
    Finset.mem_erase.mpr ⟨h0m3.symm, Finset.mem_erase.mpr ⟨hm1m3.symm,
      neg_three_mem_evenClasses (by omega) hodd⟩⟩
  change ∑ p ∈ evenClasses m, f p = _
  rw [← Finset.add_sum_erase (evenClasses m) f hm1,
    ← Finset.add_sum_erase ((evenClasses m).erase (-1)) f h0,
    ← Finset.add_sum_erase (((evenClasses m).erase (-1)).erase 0) f hm3]
  have hf_m1 : f (-1) = 0 := by simp [f]
  have hf_0 : f 0 = (2 : ℝ)⁻¹ ^ (3 * n) := by
    have h2_0 : (0 + 2 : Fin m) ≠ 0 := by simpa using h02.symm
    have h2_m1 : (0 + 2 : Fin m) ≠ -1 := by simpa using hm12.symm
    simp only [f, h0m1, ↓reduceIte, classWeight_zero, classWeight_of_ne h2_0 h2_m1, ← pow_add]
    rw [show n + 2 * n = 3 * n by ring]
  have hf_m3 : f (-3) = (2 : ℝ)⁻¹ ^ (3 * n) := by
    have hm3_2 : (-3 : Fin m) + 2 = -1 := fin_neg_three_add_two hm
    simp only [f, hm1m3.symm, ↓reduceIte, classWeight_of_ne h0m3.symm hm1m3.symm, hm3_2,
      classWeight_neg_one, ← pow_add]
    rw [show 2 * n + n = 3 * n by ring]
  have hrest :
      ∑ p ∈ (((evenClasses m).erase (-1)).erase 0).erase (-3), f p =
        ((m : ℝ) - 5) / 2 * (2 : ℝ)⁻¹ ^ (4 * n) := by
    have hconst : ∑ p ∈ (((evenClasses m).erase (-1)).erase 0).erase (-3), f p =
        ∑ _p ∈ (((evenClasses m).erase (-1)).erase 0).erase (-3), (2 : ℝ)⁻¹ ^ (4 * n) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_m3 : p ≠ -3 := (Finset.mem_erase.mp hp).1
      have hp_0 : p ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      have hp_m1 : p ≠ -1 :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1
      have hp_even : Even p.val := (mem_evenClasses).mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
      have hp2_ne0 : p + 2 ≠ 0 := fun h ↦ by
        have hpeq : p = -2 := eq_neg_of_add_eq_zero_left h
        rw [hpeq, fin_val_neg_two' (by omega)] at hp_even
        rcases hodd with ⟨k, rfl⟩
        exact Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩ hp_even
      have hp2_nem1 : p + 2 ≠ -1 := fun h ↦
        hp_m3 (add_right_cancel (h.trans (fin_neg_three_add_two hm).symm))
      simp only [f, hp_m1, ↓reduceIte, classWeight_of_ne hp_0 hp_m1,
        classWeight_of_ne hp2_ne0 hp2_nem1, ← pow_add]
      rw [show 2 * n + 2 * n = 4 * n by ring]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      evenClasses_erase_three_card hm hodd hm1 zero_mem_evenClasses
        (neg_three_mem_evenClasses (by omega) hodd) h0m1.symm hm1m3 h0m3]
  rw [hf_m1, hf_0, hf_m3, hrest]
  ring

lemma sum_evenClasses_subTwo {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) :
    ∑ p ∈ evenClasses m,
        (if p = 0 then (0 : ℝ) else classWeight m n p * classWeight m n (p - 2)) =
      2 * (2 : ℝ)⁻¹ ^ (3 * n) + ((m : ℝ) - 5) / 2 * (2 : ℝ)⁻¹ ^ (4 * n) := by
  let f : Fin m → ℝ := fun p ↦ if p = 0 then 0 else classWeight m n p * classWeight m n (p - 2)
  obtain ⟨_, h0m1, h02, _, _, _, _, hm12, _, _⟩ := (fin_five_ne (m := m) hm).1
  obtain ⟨h0m3, hm1m3⟩ := (fin_five_ne (m := m) hm).2
  have h0 : (0 : Fin m) ∈ evenClasses m := zero_mem_evenClasses
  have hm1 : (-1 : Fin m) ∈ (evenClasses m).erase 0 :=
    Finset.mem_erase.mpr ⟨h0m1.symm, neg_one_mem_evenClasses (by omega) hodd⟩
  have h2 : (2 : Fin m) ∈ ((evenClasses m).erase 0).erase (-1) :=
    Finset.mem_erase.mpr
      ⟨hm12.symm, Finset.mem_erase.mpr ⟨h02.symm, two_mem_evenClasses (by omega)⟩⟩
  change ∑ p ∈ evenClasses m, f p = _
  rw [← Finset.add_sum_erase (evenClasses m) f h0,
    ← Finset.add_sum_erase ((evenClasses m).erase 0) f hm1,
    ← Finset.add_sum_erase (((evenClasses m).erase 0).erase (-1)) f h2]
  have hf_0 : f 0 = 0 := by simp [f]
  have hf_m1 : f (-1) = (2 : ℝ)⁻¹ ^ (3 * n) := by
    have hm1_2 : (-1 : Fin m) - 2 = -3 :=
      sub_eq_iff_eq_add.mpr (fin_neg_three_add_two hm).symm
    simp only [f, h0m1.symm, ↓reduceIte, classWeight_neg_one, hm1_2,
      classWeight_of_ne h0m3.symm hm1m3.symm, ← pow_add]
    rw [show n + 2 * n = 3 * n by ring]
  have hf_2 : f 2 = (2 : ℝ)⁻¹ ^ (3 * n) := by
    have h2_2 : (2 : Fin m) - 2 = 0 := sub_self 2
    simp only [f, h02.symm, ↓reduceIte, classWeight_of_ne h02.symm hm12.symm, h2_2,
      classWeight_zero, ← pow_add]
    rw [show 2 * n + n = 3 * n by ring]
  have hrest :
      ∑ p ∈ (((evenClasses m).erase 0).erase (-1)).erase 2, f p =
        ((m : ℝ) - 5) / 2 * (2 : ℝ)⁻¹ ^ (4 * n) := by
    have hconst : ∑ p ∈ (((evenClasses m).erase 0).erase (-1)).erase 2, f p =
        ∑ _p ∈ (((evenClasses m).erase 0).erase (-1)).erase 2, (2 : ℝ)⁻¹ ^ (4 * n) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp_m1 : p ≠ -1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      have hp_0 : p ≠ 0 :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1
      have hp_even : Even p.val := (mem_evenClasses).mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
      have hp2_ne0 : p - 2 ≠ 0 := fun h ↦ hp_2 (sub_eq_zero.mp h)
      have hp2_nem1 : p - 2 ≠ -1 := fun h ↦ by
        have hpeq : p = 1 := calc
          p = (p - 2) + 2 := (sub_add_cancel p 2).symm
          _ = -1 + 2 := by rw [h]
          _ = 1 := fin_neg_one_add_two hm
        rw [hpeq, fin_val_one' (by omega)] at hp_even
        exact Nat.not_even_one hp_even
      simp only [f, hp_0, ↓reduceIte, classWeight_of_ne hp_0 hp_m1,
        classWeight_of_ne hp2_ne0 hp2_nem1, ← pow_add]
      rw [show 2 * n + 2 * n = 4 * n by ring]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      evenClasses_erase_three_card hm hodd h0 (neg_one_mem_evenClasses (by omega) hodd)
        (two_mem_evenClasses (by omega)) h0m1 h02 hm12]
  rw [hf_0, hf_m1, hf_2, hrest]
  ring

end TorusDiffAndClassSums

end Papers.arxiv_2310_02747
