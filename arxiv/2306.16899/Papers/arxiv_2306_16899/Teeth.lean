module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.Combs

import Mathlib.Tactic.Linarith

/-!
# Rule 5 (`rule:teeth`) and Lemma 7 (`lem:teeth`)

This module formalizes Section 3.3 (teeth reduction) of Dumas and Perez (2023),
*"An improved kernelization algorithm for Trivially Perfect Editing"* (`arXiv:2306.16899v2`):

* `ReducedRule5`: no comb `(C, R)` has three disjoint `(2k + 1)`-packings `R_a, R_b, R_c` of its
  teeth leaving a nonempty set `R' = R \ (R_a ∪ R_b ∪ R_c)`.
* `rule5_lift` and **Lemma 7** (`lem_teeth`, including Claims 3–5): safeness of Rule 5 for
  editing, deletion, and completion.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph

universe u

/-- An instance is *reduced under Rule 5* if for every comb `(C, R)` and any three disjoint
`(2k + 1)`-packings `p_a` of `Rlist`, `p_c` of `Rlist.reverse`, and `p_b` of
`(Rlist.take (l - p_c)).reverse`, there is nothing strictly between `R_a` and `R_b`
(`p_a + p_b + p_c = l`). -/
@[expose] def ReducedRule5 {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ {C R : Set V} (D : CombDecomp G C R) (pa pb pc : ℕ),
    IsRPacking D.Rlist (2 * k + 1) pa →
    IsRPacking D.Rlist.reverse (2 * k + 1) pc →
    IsRPacking (D.Rlist.take (D.l - pc)).reverse (2 * k + 1) pb →
    pa + pb + pc ≤ D.l → pa + pb + pc = D.l

/-- Helper: sum of sizes of the middle packing `(Rlist.take (l - pc)).reverse.take pb`. -/
theorem CombDecomp.sum_map_card_Rlist_mid_take {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) {pb pc : ℕ} (hbc : pb + pc ≤ D.l) :
    ((((D.Rlist.take (D.l - pc)).reverse).take pb).map Finset.card).sum =
      (⋃ (i : Fin D.l) (_ : D.l - pc - pb ≤ i.val ∧ i.val < D.l - pc), D.Rpart i).ncard := by
  classical
  let m := D.l - pc
  have h1 : (((D.Rlist.take m).reverse).take pb).map Finset.card =
      ((((List.finRange D.l).take m).reverse).take pb).map fun i ↦
        (Finset.univ.filter (· ∈ D.Rpart i)).card := by
    rw [List.map_take, List.map_reverse, List.map_take, D.map_card_Rlist, ← List.map_take,
      ← List.map_reverse, ← List.map_take]
    refine List.map_congr_left fun i _ ↦ ?_
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (by ext v; simp)
  rw [h1]
  let idx : Finset (Fin D.l) :=
    Finset.univ.filter fun i : Fin D.l ↦ m - pb ≤ i.val ∧ i.val < m
  have hnodup : ((((List.finRange D.l).take m).reverse).take pb).Nodup :=
    (List.nodup_reverse.mpr (List.nodup_finRange D.l).take).take
  have hlen_take : ((List.finRange D.l).take m).length = m := by
    rw [List.length_take, List.length_finRange]; omega
  have htoFinset : ((((List.finRange D.l).take m).reverse).take pb).toFinset = idx := by
    ext i
    simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · intro hi
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hi
      have hj_lt : j < pb := by
        have := List.length_take_le pb ((List.finRange D.l).take m).reverse
        omega
      simp only [List.getElem_take, List.getElem_reverse, hlen_take, List.getElem_finRange] at hget
      have hval : i.val = m - 1 - j := congrArg Fin.val hget.symm
      omega
    · rintro ⟨h1, h2⟩
      refine List.mem_of_getElem (i := m - 1 - i.val) (h := by
        rw [List.length_take, List.length_reverse, hlen_take]; omega) ?_
      simp only [List.getElem_take, List.getElem_reverse, hlen_take, List.getElem_finRange]
      ext; simp; omega
  rw [← List.sum_toFinset _ hnodup, htoFinset, ← Finset.card_biUnion]
  · rw [← Set.ncard_coe_finset]
    congr 1; ext v; simp [idx, m]
  · intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact Set.disjoint_left.mp (D.Rpart_disj hne)
      (Finset.mem_filter.mp hvi).2 (Finset.mem_filter.mp hvj).2

/-- Core lift for **Rule 5** (`rule:teeth`, **Lemma 7** `lem:teeth`, Claims 3–5):
removing `R' = ⋃_{pa ≤ i < l - pc - pb} R_i` from a comb `(C, R)` with three disjoint
`(2k + 1)`-packings `p_a, p_b, p_c` of its teeth preserves any `k`-editing, `k`-deletion, or
`k`-completion. -/
theorem rule5_lift {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {C R : Set V} (D : CombDecomp G C R) {pa pb pc : ℕ}
    (hpa : IsRPacking D.Rlist (2 * k + 1) pa)
    (hpc : IsRPacking D.Rlist.reverse (2 * k + 1) pc)
    (hpb : IsRPacking (D.Rlist.take (D.l - pc)).reverse (2 * k + 1) pb)
    (hdisj : pa + pb + pc ≤ D.l)
    {F' : Finset (Sym2
      ((⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pc - pb), D.Rpart i)ᶜ : Set V))}
    (hF' : IsKEditing
      (G.induce (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pc - pb), D.Rpart i)ᶜ) k F') :
    ∃ F : Finset (Sym2 V), IsKEditing G k F ∧
      ((∀ e ∈ F',
          e ∈ (G.induce
            (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pc - pb), D.Rpart i)ᶜ).edgeSet) →
        ∀ e ∈ F, e ∈ G.edgeSet) ∧
      ((∀ e ∈ F',
          e ∉ (G.induce
            (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pc - pb), D.Rpart i)ᶜ).edgeSet) →
        ∀ e ∈ F, e ∉ G.edgeSet) := by
  classical
  let R' : Set V := ⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pc - pb), D.Rpart i
  let G' : SimpleGraph (R'ᶜ : Set V) := G.induce R'ᶜ
  let H' : SimpleGraph (R'ᶜ : Set V) := editGraph G' F'
  have hpa_le : pa ≤ D.l := by omega
  have hpc_le : pc ≤ D.l := by omega
  have hbc_le : pb + pc ≤ D.l := by omega
  have hRa_sub : ∀ v, (∃ i : Fin D.l, i.val < pa ∧ v ∈ D.Rpart i) → v ∉ R' := by
    rintro v ⟨i, hi, hvi⟩ hvR'
    simp only [R', Set.mem_iUnion, exists_prop] at hvR'
    rcases hvR' with ⟨j, ⟨hj1, _⟩, hvj⟩
    exact Set.disjoint_left.mp (D.Rpart_disj (fun h ↦ by subst h; omega)) hvi hvj
  have hRb_sub : ∀ v, (∃ i : Fin D.l, D.l - pc - pb ≤ i.val ∧ i.val < D.l - pc ∧ v ∈ D.Rpart i) →
      v ∉ R' := by
    rintro v ⟨i, hi1, _, hvi⟩ hvR'
    simp only [R', Set.mem_iUnion, exists_prop] at hvR'
    rcases hvR' with ⟨j, ⟨_, hj2⟩, hvj⟩
    exact Set.disjoint_left.mp (D.Rpart_disj (fun h ↦ by subst h; omega)) hvi hvj
  have hRc_sub : ∀ v, (∃ i : Fin D.l, D.l - pc ≤ i.val ∧ v ∈ D.Rpart i) → v ∉ R' := by
    rintro v ⟨i, hi, hvi⟩ hvR'
    simp only [R', Set.mem_iUnion, exists_prop] at hvR'
    rcases hvR' with ⟨j, ⟨_, hj2⟩, hvj⟩
    exact Set.disjoint_left.mp (D.Rpart_disj (fun h ↦ by subst h; omega)) hvi hvj
  let RaFin : Finset (R'ᶜ : Set V) :=
    Finset.univ.filter fun x ↦ ∃ i : Fin D.l, i.val < pa ∧ x.1 ∈ D.Rpart i
  let RbFin : Finset (R'ᶜ : Set V) :=
    Finset.univ.filter fun x ↦
      ∃ i : Fin D.l, D.l - pc - pb ≤ i.val ∧ i.val < D.l - pc ∧ x.1 ∈ D.Rpart i
  let RcFin : Finset (R'ᶜ : Set V) :=
    Finset.univ.filter fun x ↦ ∃ i : Fin D.l, D.l - pc ≤ i.val ∧ x.1 ∈ D.Rpart i
  have hRa_card : 2 * k + 1 ≤ RaFin.card := by
    have heq : RaFin.card = (⋃ (i : Fin D.l) (_ : i.val < pa), D.Rpart i).ncard := by
      have h1 : (⋃ (i : Fin D.l) (_ : i.val < pa), D.Rpart i).ncard =
          (Finset.univ.filter fun v : V ↦ ∃ i : Fin D.l, i.val < pa ∧ v ∈ D.Rpart i).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
      rw [h1]
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        exact ⟨⟨v, hRa_sub v hv'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩, rfl⟩
    rw [heq, ← D.sum_map_card_Rlist_take pa hpa_le]
    exact hpa.2.2.1
  have hRb_card : 2 * k + 1 ≤ RbFin.card := by
    have heq : RbFin.card =
        (⋃ (i : Fin D.l) (_ : D.l - pc - pb ≤ i.val ∧ i.val < D.l - pc), D.Rpart i).ncard := by
      have h1 : (⋃ (i : Fin D.l) (_ : D.l - pc - pb ≤ i.val ∧ i.val < D.l - pc), D.Rpart i).ncard =
          (Finset.univ.filter fun v : V ↦
            ∃ i : Fin D.l, D.l - pc - pb ≤ i.val ∧ i.val < D.l - pc ∧ v ∈ D.Rpart i).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [and_assoc]
      rw [h1]
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        exact ⟨⟨v, hRb_sub v hv'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩, rfl⟩
    rw [heq, ← D.sum_map_card_Rlist_mid_take hbc_le]
    exact hpb.2.2.1
  have hRc_card : 2 * k + 1 ≤ RcFin.card := by
    have heq : RcFin.card = (⋃ (i : Fin D.l) (_ : D.l - pc ≤ i.val), D.Rpart i).ncard := by
      have h1 : (⋃ (i : Fin D.l) (_ : D.l - pc ≤ i.val), D.Rpart i).ncard =
          (Finset.univ.filter fun v : V ↦
            ∃ i : Fin D.l, D.l - pc ≤ i.val ∧ v ∈ D.Rpart i).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
      rw [h1]
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        exact ⟨⟨v, hRc_sub v hv'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩, rfl⟩
    rw [heq, ← D.sum_map_card_Rlist_reverse_take pc hpc_le]
    exact hpc.2.2.1
  have haff_le := card_affected_le F'
  have hFk : F'.card ≤ k := hF'.2.1
  have hex_unaff : ∀ (A : Finset (R'ᶜ : Set V)), 2 * k + 1 ≤ A.card →
      ∃ x ∈ A, ¬ IsAffected F' x := by
    intro A hA
    by_contra hall; push Not at hall
    have hle := (Finset.card_le_card (show A ⊆ Finset.univ.filter fun v ↦ ∃ e ∈ F', v ∈ e from
      fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall x hx⟩)).trans haff_le
    omega
  obtain ⟨ra, hraFin, hra_unaff⟩ := hex_unaff RaFin hRa_card
  obtain ⟨rb, hrbFin, hrb_unaff⟩ := hex_unaff RbFin hRb_card
  obtain ⟨rc, hrcFin, hrc_unaff⟩ := hex_unaff RcFin hRc_card
  obtain ⟨ia, hia_lt, hra_in⟩ := (Finset.mem_filter.mp hraFin).2
  obtain ⟨ib, hib_ge, hib_lt, hrb_in⟩ := (Finset.mem_filter.mp hrbFin).2
  obtain ⟨ic, hic_ge, hrc_in⟩ := (Finset.mem_filter.mp hrcFin).2
  have hab_lt : ia < ib := by rw [Fin.lt_def]; omega
  have hbc_lt : ib < ic := by rw [Fin.lt_def]; omega
  -- Helper: external neighborhood of any tooth R_j in G is V_p ∪ ⋃_{i ≤ j} C_i!
  have htooth_nbr : ∀ (j : Fin D.l) (r : V), r ∈ D.Rpart j →
      ∀ w : V, w ∉ D.Rpart j →
        (G.Adj r w ↔ w ∈ D.Vp ∨ ∃ i : Fin D.l, i ≤ j ∧ w ∈ D.Cpart i) := by
    intro j r hr w hwj
    by_cases hwC : w ∈ C
    · rw [D.C_eq] at hwC
      obtain ⟨iw, hiw⟩ := Set.mem_iUnion.mp hwC
      rw [G.adj_comm, D.adj_C_R iw w hiw j r hr]
      constructor
      · intro hle; exact Or.inr ⟨iw, hle, hiw⟩
      · rintro (hVp | ⟨i', hi', hwi'⟩)
        · exact (Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inl (D.Cpart_subset iw hiw))).elim
        · have heq : iw = i' := by
            by_contra hne; exact Set.disjoint_left.mp (D.Cpart_disj hne) hiw hwi'
          exact heq ▸ hi'
    · by_cases hwR : w ∈ R
      · rw [D.R_eq] at hwR
        obtain ⟨jw, hjw⟩ := Set.mem_iUnion.mp hwR
        have hne : j ≠ jw := fun h ↦ hwj (h ▸ hjw)
        constructor
        · intro hadj; exact (D.Rpart_nonadj hne r hr w hjw hadj).elim
        · rintro (hVp | ⟨i', _, hwi'⟩)
          · exact (Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inr (D.Rpart_subset jw hjw))).elim
          · exact (Set.disjoint_left.mp D.disj_CR (D.Cpart_subset i' hwi')
              (D.Rpart_subset jw hjw)).elim
      · have hwCR : w ∉ C ∪ R := fun h ↦ h.elim hwC hwR
        have h1 : w ∈ {z | z ∉ C ∪ R ∧ G.Adj r z} ↔ w ∈ D.Vp := by
          rw [D.ext_R r (D.Rpart_subset j hr)]
        simp only [Set.mem_ofPred_eq, hwCR, not_false_eq_true, true_and] at h1
        rw [h1]
        exact ⟨Or.inl, fun h ↦ h.resolve_right fun ⟨i', _, hi'⟩ ↦ hwC (D.Cpart_subset i' hi')⟩
  -- CLAIM 3 (`claim:rbclique`): N_{H'}(rb) \ R_b is a clique in H'!
  have hNb_clique : ∀ u v : (R'ᶜ : Set V),
      u.1 ∉ D.Rpart ib → v.1 ∉ D.Rpart ib → H'.Adj rb u → H'.Adj rb v → u ≠ v → H'.Adj u v := by
    intro u v huRb hvRb hru hrv huv
    have hruG : G.Adj rb.1 u.1 := (adj_editGraph_of_not_affected hrb_unaff).mp hru
    have hrvG : G.Adj rb.1 v.1 := (adj_editGraph_of_not_affected hrb_unaff).mp hrv
    have hcu : H'.Adj rc u := by
      rw [adj_editGraph_of_not_affected hrc_unaff]
      rcases (htooth_nbr ib rb.1 hrb_in u.1 huRb).mp hruG with hVp | ⟨iu, hiu, hiu_in⟩
      · have huRc : u.1 ∉ D.Rpart ic := fun h ↦
          Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inr (D.Rpart_subset ic h))
        exact (htooth_nbr ic rc.1 hrc_in u.1 huRc).mpr (Or.inl hVp)
      · have huRc : u.1 ∉ D.Rpart ic := fun h ↦
          Set.disjoint_left.mp D.disj_CR (D.Cpart_subset iu hiu_in) (D.Rpart_subset ic h)
        exact (htooth_nbr ic rc.1 hrc_in u.1 huRc).mpr
          (Or.inr ⟨iu, hiu.trans (le_of_lt hbc_lt), hiu_in⟩)
    have hcv : H'.Adj rc v := by
      rw [adj_editGraph_of_not_affected hrc_unaff]
      rcases (htooth_nbr ib rb.1 hrb_in v.1 hvRb).mp hrvG with hVp | ⟨iv, hiv, hiv_in⟩
      · have hvRc : v.1 ∉ D.Rpart ic := fun h ↦
          Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inr (D.Rpart_subset ic h))
        exact (htooth_nbr ic rc.1 hrc_in v.1 hvRc).mpr (Or.inl hVp)
      · have hvRc : v.1 ∉ D.Rpart ic := fun h ↦
          Set.disjoint_left.mp D.disj_CR (D.Cpart_subset iv hiv_in) (D.Rpart_subset ic h)
        exact (htooth_nbr ic rc.1 hrc_in v.1 hvRc).mpr
          (Or.inr ⟨iv, hiv.trans (le_of_lt hbc_lt), hiv_in⟩)
    have hrbc_ne : rb ≠ rc := fun h ↦
      Set.disjoint_left.mp (D.Rpart_disj (ne_of_lt hbc_lt)) hrb_in (h ▸ hrc_in)
    have hrbc_nadj : ¬ H'.Adj rb rc := fun h ↦
      D.Rpart_nonadj (ne_of_lt hbc_lt) rb.1 hrb_in rc.1 hrc_in
        ((adj_editGraph_of_not_affected hrb_unaff).mp h)
    by_contra hnadj
    exact (isTriviallyPerfect_iff_isP4C4Free.mp hF'.2.2).2 rb u rc v
      ⟨hru, hcu.symm, hcv, hrv.symm, hrbc_nadj, hnadj, hrbc_ne, huv⟩
  -- Define R_∘, C_∘, C_<, G_∘, F_∘, H_∘.
  let Ro : Set V := ⋃ (i : Fin D.l) (_ : ia < i ∧ i < ib), D.Rpart i
  let Co : Set V := ⋃ (i : Fin D.l) (_ : ia < i ∧ i ≤ ib), D.Cpart i
  let CL : Set V := ⋃ (i : Fin D.l) (_ : i ≤ ia), D.Cpart i
  have hR'_sub_Ro : R' ⊆ Ro := by
    intro v hv
    simp only [R', Ro, Set.mem_iUnion, exists_prop] at hv ⊢
    rcases hv with ⟨i, ⟨hi1, hi2⟩, hvi⟩
    exact ⟨i, ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩, hvi⟩
  have hRo_compl_sub : Roᶜ ⊆ R'ᶜ := Set.compl_subset_compl.mpr hR'_sub_Ro
  have hra_notRo : ra.1 ∉ Ro := by
    simp only [Ro, Set.mem_iUnion, exists_prop]; rintro ⟨i, ⟨hlt, _⟩, hi⟩
    exact Set.disjoint_left.mp (D.Rpart_disj (ne_of_lt hlt)) hra_in hi
  have hrb_notRo : rb.1 ∉ Ro := by
    simp only [Ro, Set.mem_iUnion, exists_prop]; rintro ⟨i, ⟨_, hlt⟩, hi⟩
    exact Set.disjoint_left.mp (D.Rpart_disj (ne_of_gt hlt)) hrb_in hi
  have hCo_notRo : ∀ v ∈ Co, v ∉ Ro := by
    intro v hvC hvR
    simp only [Co, Set.mem_iUnion, exists_prop] at hvC
    simp only [Ro, Set.mem_iUnion, exists_prop] at hvR
    rcases hvC with ⟨i, _, hi⟩; rcases hvR with ⟨j, _, hj⟩
    exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset i hi) (D.Rpart_subset j hj)
  let Go : SimpleGraph (Roᶜ : Set V) := G.induce Roᶜ
  let inc : (Roᶜ : Set V) ↪ (R'ᶜ : Set V) :=
    ⟨fun x ↦ ⟨x.1, hRo_compl_sub x.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let Fo : Finset (Sym2 (Roᶜ : Set V)) :=
    Finset.univ.filter fun e ↦ Sym2.map inc e ∈ F'
  have hFo_sub : ∀ e ∈ Fo, Sym2.map inc e ∈ F' := fun e he ↦ (Finset.mem_filter.mp he).2
  have hFo_card : Fo.card ≤ k := by
    calc Fo.card = (Fo.map ⟨Sym2.map inc, Sym2.map.injective inc.injective⟩).card :=
          (Finset.card_map _).symm
      _ ≤ F'.card := Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_map.mp hx with ⟨e, he, rfl⟩; exact hFo_sub e he
      _ ≤ k := hFk
  have hFo_nd : ∀ e ∈ Fo, ¬ e.IsDiag := by
    intro e he hd
    rcases e with ⟨a, b⟩
    rw [Sym2.mk_isDiag_iff] at hd; subst hd
    exact hF'.1 (Sym2.map inc s(a, a)) (hFo_sub _ he) (by simp)
  let Ho : SimpleGraph (Roᶜ : Set V) := editGraph Go Fo
  have hHo_eq_induce : ∀ x y : (Roᶜ : Set V),
      Ho.Adj x y ↔ H'.Adj (inc x) (inc y) := by
    intro x y
    simp only [Ho, Go, H', G', editGraph_adj, induce_adj, Fo, Finset.mem_filter, Finset.mem_univ,
      true_and, ne_eq, inc.injective.ne_iff]
    rfl
  have hHo_tp : IsTriviallyPerfect Ho := by
    let emb : Ho ↪g H' := ⟨inc, fun {x y} ↦ (hHo_eq_induce x y).symm⟩
    exact hF'.2.2.of_embedding emb
  let rao : (Roᶜ : Set V) := ⟨ra.1, hra_notRo⟩
  let rbo : (Roᶜ : Set V) := ⟨rb.1, hrb_notRo⟩
  have hrao_unaff : ¬ IsAffected Fo rao := by
    rintro ⟨e, he, hmem⟩
    refine hra_unaff ⟨Sym2.map inc e, hFo_sub e he, ?_⟩
    have : inc rao = ra := Subtype.ext rfl
    rw [← this]
    exact Sym2.mem_map.mpr ⟨rao, hmem, rfl⟩
  have hrbo_unaff : ¬ IsAffected Fo rbo := by
    rintro ⟨e, he, hmem⟩
    refine hrb_unaff ⟨Sym2.map inc e, hFo_sub e he, ?_⟩
    have : inc rbo = rb := Subtype.ext rfl
    rw [← this]
    exact Sym2.mem_map.mpr ⟨rbo, hmem, rfl⟩
  -- C_∘ is a clique module in G_∘!
  let Co_sub : Set (Roᶜ : Set V) := {x | x.1 ∈ Co}
  have hCo_clique_Go : Go.IsClique Co_sub := by
    intro x hx y hy hne
    simp only [Co_sub, Set.mem_ofPred_eq, Co, Set.mem_iUnion, exists_prop] at hx hy
    rcases hx with ⟨ix, _, hix⟩; rcases hy with ⟨iy, _, hiy⟩
    exact D.C_clique (D.Cpart_subset ix hix) (D.Cpart_subset iy hiy) (Subtype.coe_ne_coe.mpr hne)
  have hCo_mod_Go : Go.IsModule Co_sub := by
    intro x hx u v hu hv
    have hxCo : x.1 ∉ Co := hx
    simp only [Co_sub, Set.mem_ofPred_eq, Co, Set.mem_iUnion, exists_prop] at hu hv
    rcases hu with ⟨iu, ⟨hiu1, hiu2⟩, hiu⟩
    rcases hv with ⟨iv, ⟨hiv1, hiv2⟩, hiv⟩
    by_cases hxC : x.1 ∈ C
    · have hne_u : x.1 ≠ u.1 := fun h ↦ hxCo (by
        simp only [Co, Set.mem_iUnion, exists_prop]; exact ⟨iu, ⟨hiu1, hiu2⟩, h ▸ hiu⟩)
      have hne_v : x.1 ≠ v.1 := fun h ↦ hxCo (by
        simp only [Co, Set.mem_iUnion, exists_prop]; exact ⟨iv, ⟨hiv1, hiv2⟩, h ▸ hiv⟩)
      exact iff_of_true (D.C_clique hxC (D.Cpart_subset iu hiu) hne_u)
        (D.C_clique hxC (D.Cpart_subset iv hiv) hne_v)
    · by_cases hxR : x.1 ∈ R
      · rw [D.R_eq] at hxR
        obtain ⟨jx, hjx⟩ := Set.mem_iUnion.mp hxR
        have hnot_mid : ¬ (ia < jx ∧ jx < ib) := fun h ↦ x.2 (by
          simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨jx, h, hjx⟩)
        have hle_or_ge : jx ≤ ia ∨ ib ≤ jx := by
          by_contra h; push Not at h; exact hnot_mid h
        change G.Adj x.1 u.1 ↔ G.Adj x.1 v.1
        rw [G.adj_comm, D.adj_C_R iu u.1 hiu jx x.1 hjx,
          G.adj_comm, D.adj_C_R iv v.1 hiv jx x.1 hjx]
        rcases hle_or_ge with hle | hge
        · exact iff_of_false (not_le_of_gt (lt_of_le_of_lt hle hiu1))
            (not_le_of_gt (lt_of_le_of_lt hle hiv1))
        · exact iff_of_true (hiu2.trans hge) (hiv2.trans hge)
      · have hxCR : x.1 ∉ C ∪ R := fun h ↦ h.elim hxC hxR
        have h1 : x.1 ∈ {w | w ∉ C ∪ R ∧ G.Adj u.1 w} ↔ x.1 ∈ D.Vp ∪ D.Vf := by
          rw [D.ext_C u.1 (D.Cpart_subset iu hiu)]
        have h2 : x.1 ∈ {w | w ∉ C ∪ R ∧ G.Adj v.1 w} ↔ x.1 ∈ D.Vp ∪ D.Vf := by
          rw [D.ext_C v.1 (D.Cpart_subset iv hiv)]
        simp only [Set.mem_ofPred_eq, hxCR, not_false_eq_true, true_and] at h1 h2
        change G.Adj x.1 u.1 ↔ G.Adj x.1 v.1
        rw [G.adj_comm, h1, ← h2, G.adj_comm]
  -- CLAIM 4 (`claim:CMmodule`): pick vo ∈ Co_sub minimizing external edits in Fo, clone to clique.
  let CoFin : Finset (Roᶜ : Set V) := Finset.univ.filter (· ∈ Co_sub)
  have hCoFin_ne : CoFin.Nonempty := by
    obtain ⟨c₀, hc₀⟩ := (D.Cpart_crit ib).1
    have hc₀Co : c₀ ∈ Co := by
      simp only [Co, Set.mem_iUnion, exists_prop]
      exact ⟨ib, ⟨hab_lt, le_rfl⟩, hc₀⟩
    exact ⟨⟨c₀, hCo_notRo c₀ hc₀Co⟩, by simp [CoFin, Co_sub, hc₀Co]⟩
  let extEdits (x : (Roᶜ : Set V)) : Finset (Roᶜ : Set V) :=
    Finset.univ.filter fun y ↦ y ∉ Co_sub ∧ s(x, y) ∈ Fo
  obtain ⟨vo, hvoFin, hvo_min⟩ :=
    Finset.exists_min_image CoFin (fun x ↦ (extEdits x).card) hCoFin_ne
  have hvoCo : vo ∈ Co_sub := (Finset.mem_filter.mp hvoFin).2
  let Hstar : SimpleGraph (Roᶜ : Set V) := {
    Adj x y :=
      if x ∈ Co_sub then
        if y ∈ Co_sub then x ≠ y else Ho.Adj vo y
      else
        if y ∈ Co_sub then Ho.Adj x vo else Ho.Adj x y
    symm.symm x y := by
      split_ifs with hx hy
      · exact Ne.symm
      · exact Ho.adj_symm
      · exact Ho.adj_symm
      · exact Ho.adj_symm
    loopless.irrefl x := by
      split_ifs with hx
      · exact fun h ↦ h rfl
      · exact Ho.loopless.irrefl x }
  have hHstar_tp : IsTriviallyPerfect Hstar := by
    refine isTriviallyPerfect_clone_clique hHo_tp hvoCo Hstar ?_ ?_ ?_
    · intro x y hx hy; simp [Hstar, hx, hy]
    · intro x hx y hy hne; simp [Hstar, hx, hy, hne]
    · intro x hx y hy; simp [Hstar, hx, hy]
  let Fstar : Finset (Sym2 (Roᶜ : Set V)) := diffEdges Go Hstar
  have hHstar_eq : editGraph Go Fstar = Hstar := editGraph_diffEdges Go Hstar
  have hFstar_mem : ∀ x y : (Roᶜ : Set V),
      s(x, y) ∈ Fstar ↔
        (x ∉ Co_sub ∧ y ∉ Co_sub ∧ s(x, y) ∈ Fo) ∨
        (x ∈ Co_sub ∧ y ∉ Co_sub ∧ s(vo, y) ∈ Fo) ∨
        (x ∉ Co_sub ∧ y ∈ Co_sub ∧ s(vo, x) ∈ Fo) := by
    intro x y
    rw [mem_diffEdges]
    by_cases hx : x ∈ Co_sub <;> by_cases hy : y ∈ Co_sub
    · simp only [Hstar, hx, hy, ↓reduceIte, not_true_eq_false, false_and, true_and, or_self]
      exact ⟨fun ⟨hne, h⟩ ↦ h.mp (hCo_clique_Go hx hy hne) hne, False.elim⟩
    · have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
      have hvne : vo ≠ y := fun h ↦ hy (h ▸ hvoCo)
      have hmod : Go.Adj x y ↔ Go.Adj vo y := hCo_mod_Go.adj_iff_left hy hx hvoCo
      simp only [Hstar, hx, hy, ↓reduceIte, hne, ne_eq, not_false_eq_true, true_and, Ho,
        editGraph_adj, hvne, hmod, false_and]
      by_cases hG : Go.Adj vo y <;> by_cases hF : s(vo, y) ∈ Fo <;> simp [hG, hF]
    · have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
      have hvne : vo ≠ x := fun h ↦ hx (h ▸ hvoCo)
      have hmod : Go.Adj x y ↔ Go.Adj vo x := by
        rw [Go.adj_comm, hCo_mod_Go.adj_iff_left hx hy hvoCo]
      have hswap : s(x, vo) = s(vo, x) := Sym2.eq_swap
      simp only [Hstar, hx, hy, ↓reduceIte, hne, ne_eq, not_false_eq_true, true_and, Ho,
        editGraph_adj, hmod, false_and, false_or, hswap]
      have hvnx : x ≠ vo := hvne.symm
      have hGx : Go.Adj x vo ↔ Go.Adj vo x := Go.adj_comm _ _
      simp only [hvnx, not_false_eq_true, true_and, hGx]
      by_cases hG : Go.Adj vo x <;> by_cases hF : s(vo, x) ∈ Fo <;> simp [hG, hF]
    · simp only [Hstar, hx, hy, ↓reduceIte, Ho, editGraph_adj, not_false_eq_true, true_and,
        false_and, or_false]
      by_cases hne : x = y
      · subst hne
        simp only [ne_eq, not_true_eq_false, false_and, false_iff]
        intro hm; exact hFo_nd s(x, x) hm (Sym2.mk_isDiag_iff.mpr rfl)
      · simp only [hne, ne_eq, not_false_eq_true, true_and]
        by_cases hG : Go.Adj x y <;> by_cases hF : s(x, y) ∈ Fo <;> simp [hG, hF]
  have hFstar_card : Fstar.card ≤ Fo.card := by
    let Fstar_out : Finset (Sym2 (Roᶜ : Set V)) :=
      Fstar.filter fun e ↦ ∀ x ∈ e, x ∉ Co_sub
    let Fstar_cross : Finset (Sym2 (Roᶜ : Set V)) :=
      Fstar.filter fun e ↦ ¬ ∀ x ∈ e, x ∉ Co_sub
    have hsplit : Fstar.card = Fstar_out.card + Fstar_cross.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    let Fo_out : Finset (Sym2 (Roᶜ : Set V)) :=
      Fo.filter fun e ↦ ∀ x ∈ e, x ∉ Co_sub
    let Fo_cross : Finset (Sym2 (Roᶜ : Set V)) :=
      Fo.filter fun e ↦ ∃ x ∈ e, x ∈ Co_sub ∧ ∃ y ∈ e, y ∉ Co_sub
    have hdisj_Fo : Disjoint Fo_out Fo_cross := by
      rw [Finset.disjoint_left]
      rintro e he1 he2
      rcases (Finset.mem_filter.mp he2).2 with ⟨x, hxe, hxCo, _⟩
      exact (Finset.mem_filter.mp he1).2 x hxe hxCo
    have hFo_sum : Fo_out.card + Fo_cross.card ≤ Fo.card := by
      rw [← Finset.card_union_of_disjoint hdisj_Fo]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    have hout_le : Fstar_out.card ≤ Fo_out.card := by
      refine Finset.card_le_card fun e he ↦ ?_
      rcases e with ⟨a, b⟩
      have hmem := (Finset.mem_filter.mp he).1
      have hall := (Finset.mem_filter.mp he).2
      have ha : a ∉ Co_sub := hall a (Sym2.mem_mk_left _ _)
      have hb : b ∉ Co_sub := hall b (Sym2.mem_mk_right _ _)
      have hFo_ab : s(a, b) ∈ Fo := by
        rcases (hFstar_mem a b).mp hmem with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
        · exact h
        · exact (ha h).elim
        · exact (hb h).elim
      exact Finset.mem_filter.mpr ⟨hFo_ab, hall⟩
    have hsplit_e : ∀ e ∈ Fstar_cross, ∃ p : (Roᶜ : Set V) × (Roᶜ : Set V),
        p.1 ∈ Co_sub ∧ p.2 ∉ Co_sub ∧ e = s(p.1, p.2) := by
      intro e he
      rcases e with ⟨a, b⟩
      have hmem := (Finset.mem_filter.mp he).1
      have hnot := (Finset.mem_filter.mp he).2
      push Not at hnot
      rcases (hFstar_mem a b).mp hmem with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩
      · rcases hnot with ⟨z, hz, hzCo⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact (ha hzCo).elim
        · exact (hb hzCo).elim
      · exact ⟨(a, b), ha, hb, rfl⟩
      · exact ⟨(b, a), hb, ha, Sym2.eq_swap⟩
    have hcross_eq : Fstar_cross.card = CoFin.card * (extEdits vo).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun e he ↦ Classical.choose (hsplit_e e he)) ?_ ?_ ?_
      · intro e he
        let p := Classical.choose (hsplit_e e he)
        have hp := Classical.choose_spec (hsplit_e e he)
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, ?_⟩⟩
        have hm : s(p.1, p.2) ∈ Fstar := hp.2.2 ▸ (Finset.mem_filter.mp he).1
        rcases (hFstar_mem p.1 p.2).mp hm with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩
        · exact (h hp.1).elim
        · exact h
        · exact (h hp.1).elim
      · intro e₁ he₁ e₂ he₂ heq
        have hp1 := Classical.choose_spec (hsplit_e e₁ he₁)
        have hp2 := Classical.choose_spec (hsplit_e e₂ he₂)
        rw [hp1.2.2, hp2.2.2, heq]
      · rintro ⟨x, y⟩ hxy
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        have hxCo : x ∈ Co_sub := (Finset.mem_filter.mp hx).2
        rcases (Finset.mem_filter.mp hy).2 with ⟨hyNot, hvoFo⟩
        have he_mem : s(x, y) ∈ Fstar_cross := by
          refine Finset.mem_filter.mpr ⟨(hFstar_mem x y).mpr (Or.inr (Or.inl ⟨hxCo, hyNot, hvoFo⟩)),
            fun hall ↦ hall x (Sym2.mem_mk_left _ _) hxCo⟩
        refine ⟨s(x, y), he_mem, ?_⟩
        have hp := Classical.choose_spec (hsplit_e s(x, y) he_mem)
        rcases Sym2.eq_iff.mp hp.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1.symm h2.symm
        · exact (hyNot (h2 ▸ hp.1)).elim
    have hFo_cross_ge : CoFin.card * (extEdits vo).card ≤ Fo_cross.card := by
      have hsum_le : CoFin.card * (extEdits vo).card ≤ ∑ x ∈ CoFin, (extEdits x).card := by
        calc CoFin.card * (extEdits vo).card = ∑ _ ∈ CoFin, (extEdits vo).card := by simp
          _ ≤ ∑ x ∈ CoFin, (extEdits x).card := Finset.sum_le_sum fun x hx ↦ hvo_min x hx
      have hbi : ∑ x ∈ CoFin, (extEdits x).card = Fo_cross.card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
        · rintro ⟨x, y⟩ hxy
          rcases Finset.mem_sigma.mp hxy with ⟨hx, hy⟩
          have hxCo : x ∈ Co_sub := (Finset.mem_filter.mp hx).2
          rcases (Finset.mem_filter.mp hy).2 with ⟨hyNot, hFo_xy⟩
          exact Finset.mem_filter.mpr ⟨hFo_xy, x, Sym2.mem_mk_left _ _, hxCo, y,
            Sym2.mem_mk_right _ _, hyNot⟩
        · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
          rcases Finset.mem_sigma.mp h₁ with ⟨hx₁, hy₁⟩
          rcases Finset.mem_sigma.mp h₂ with ⟨hx₂, hy₂⟩
          have hx₁Co : x₁ ∈ Co_sub := (Finset.mem_filter.mp hx₁).2
          have hy₁Not : y₁ ∉ Co_sub := (Finset.mem_filter.mp hy₁).2.1
          have hx₂Co : x₂ ∈ Co_sub := (Finset.mem_filter.mp hx₂).2
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact (hy₁Not hx₂Co).elim
        · intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨x, hxe, hxCo, y, hye, hyNot⟩
          have hxy_ne : x ≠ y := fun h ↦ hyNot (h ▸ hxCo)
          have he_eq : e = s(x, y) := by
            rcases e with ⟨a, b⟩
            simp only [Sym2.mem_iff] at hxe hye
            rcases hxe with rfl | rfl <;> rcases hye with hy1 | hy2
            · exact (hxy_ne hy1.symm).elim
            · rw [hy2]
            · rw [hy1, Sym2.eq_swap]
            · exact (hxy_ne hy2.symm).elim
          refine ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxCo⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyNot, he_eq ▸ (Finset.mem_filter.mp he).1⟩⟩,
            he_eq.symm⟩
      omega
    omega
  have hrao_notCo : rao ∉ Co_sub := by
    simp only [Co_sub, Set.mem_ofPred_eq, Co, Set.mem_iUnion, exists_prop]
    rintro ⟨i, _, hi⟩
    exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset i hi) (D.Rpart_subset ia hra_in)
  have hrbo_notCo : rbo ∉ Co_sub := by
    simp only [Co_sub, Set.mem_ofPred_eq, Co, Set.mem_iUnion, exists_prop]
    rintro ⟨i, _, hi⟩
    exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset i hi) (D.Rpart_subset ib hrb_in)
  have hrao_unaff_star : ¬ IsAffected Fstar rao := by
    rintro ⟨e, he, hmem⟩
    rcases e with ⟨a, b⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · rcases (hFstar_mem rao b).mp he with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
      · exact hrao_unaff ⟨s(rao, b), h, Sym2.mem_mk_left _ _⟩
      · exact hrao_notCo h
      · exact hrao_unaff ⟨s(vo, rao), h, Sym2.mem_mk_right _ _⟩
    · rcases (hFstar_mem a rao).mp he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
      · exact hrao_unaff ⟨s(a, rao), h, Sym2.mem_mk_right _ _⟩
      · exact hrao_unaff ⟨s(vo, rao), h, Sym2.mem_mk_right _ _⟩
      · exact hrao_notCo h
  have hrbo_unaff_star : ¬ IsAffected Fstar rbo := by
    rintro ⟨e, he, hmem⟩
    rcases e with ⟨a, b⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · rcases (hFstar_mem rbo b).mp he with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
      · exact hrbo_unaff ⟨s(rbo, b), h, Sym2.mem_mk_left _ _⟩
      · exact hrbo_notCo h
      · exact hrbo_unaff ⟨s(vo, rbo), h, Sym2.mem_mk_right _ _⟩
    · rcases (hFstar_mem a rbo).mp he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
      · exact hrbo_unaff ⟨s(a, rbo), h, Sym2.mem_mk_right _ _⟩
      · exact hrbo_unaff ⟨s(vo, rbo), h, Sym2.mem_mk_right _ _⟩
      · exact hrbo_notCo h
  have hNb_clique_star : ∀ u v : (Roᶜ : Set V),
      u.1 ∉ D.Rpart ib → v.1 ∉ D.Rpart ib →
      Hstar.Adj rbo u → Hstar.Adj rbo v → u ≠ v → Hstar.Adj u v := by
    intro u v huRb hvRb hru hrv huv
    have hrb_vo_H' : H'.Adj rb (inc vo) := by
      rw [adj_editGraph_of_not_affected hrb_unaff]
      have hvo_in := hvoCo
      simp only [Co_sub, Set.mem_ofPred_eq, Co, Set.mem_iUnion, exists_prop] at hvo_in
      rcases hvo_in with ⟨iv, ⟨_, hiv2⟩, hiv⟩
      exact ((D.adj_C_R iv vo.1 hiv ib rb.1 hrb_in).mpr hiv2).symm
    have hvo_notRb : (inc vo).1 ∉ D.Rpart ib := by
      have hvo_in := hvoCo
      simp only [Co_sub, Set.mem_ofPred_eq, Co, Set.mem_iUnion, exists_prop] at hvo_in
      rcases hvo_in with ⟨iv, _, hiv⟩
      intro hRb
      exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset iv hiv) (D.Rpart_subset ib hRb)
    by_cases hu : u ∈ Co_sub <;> by_cases hv : v ∈ Co_sub
    · simp [Hstar, hu, hv, huv]
    · simp only [Hstar, hu, hv, ↓reduceIte]
      rw [hHo_eq_induce]
      have hrb_v_H' : H'.Adj rb (inc v) := by
        rw [adj_editGraph_of_not_affected hrb_unaff]
        rw [← hHstar_eq, adj_editGraph_of_not_affected hrbo_unaff_star] at hrv
        exact hrv
      exact hNb_clique (inc vo) (inc v) hvo_notRb hvRb hrb_vo_H' hrb_v_H'
        (fun h ↦ hv (inc.injective h ▸ hvoCo))
    · simp only [Hstar, hu, hv, ↓reduceIte]
      rw [hHo_eq_induce]
      have hrb_u_H' : H'.Adj rb (inc u) := by
        rw [adj_editGraph_of_not_affected hrb_unaff]
        rw [← hHstar_eq, adj_editGraph_of_not_affected hrbo_unaff_star] at hru
        exact hru
      exact hNb_clique (inc u) (inc vo) huRb hvo_notRb hrb_u_H' hrb_vo_H'
        (fun h ↦ hu (inc.injective h.symm ▸ hvoCo))
    · simp only [Hstar, hu, hv, ↓reduceIte]
      rw [hHo_eq_induce]
      have hrb_u_H' : H'.Adj rb (inc u) := by
        rw [adj_editGraph_of_not_affected hrb_unaff]
        rw [← hHstar_eq, adj_editGraph_of_not_affected hrbo_unaff_star] at hru
        exact hru
      have hrb_v_H' : H'.Adj rb (inc v) := by
        rw [adj_editGraph_of_not_affected hrb_unaff]
        rw [← hHstar_eq, adj_editGraph_of_not_affected hrbo_unaff_star] at hrv
        exact hrv
      exact hNb_clique (inc u) (inc v) huRb hvRb hrb_u_H' hrb_v_H' (inc.injective.ne huv)
  -- CLAIM 5 (`claim:tpteeth`): remove R_b \ {r_b}, reinsert R_∘ via Lemma 1, then blow up r_b!
  let Rb_rest : Set V := D.Rpart ib \ {rb.1}
  let Vtilde : Set V := (Ro ∪ Rb_rest)ᶜ
  have hVtilde_notRo : ∀ x : Vtilde, x.1 ∉ Ro := fun x h ↦ x.2 (Or.inl h)
  let embTilde : Vtilde ↪ (Roᶜ : Set V) :=
    ⟨fun x ↦ ⟨x.1, hVtilde_notRo x⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let Htilde : SimpleGraph Vtilde :=
    { Adj x y := Hstar.Adj (embTilde x) (embTilde y)
      symm.symm _ _ := Hstar.adj_symm
      loopless.irrefl _ := Hstar.loopless.irrefl _ }
  have hHtilde_tp : IsTriviallyPerfect Htilde :=
    hHstar_tp.of_embedding ⟨embTilde, Iff.rfl⟩
  have hrb_Vtilde : rb.1 ∈ Vtilde := by
    rintro (hRo | ⟨_, hne⟩)
    · exact hrb_notRo hRo
    · exact hne rfl
  have hra_Vtilde : ra.1 ∈ Vtilde := by
    rintro (hRo | ⟨hRb, _⟩)
    · exact hra_notRo hRo
    · exact Set.disjoint_left.mp (D.Rpart_disj (ne_of_lt hab_lt)) hra_in hRb
  let rbt : Vtilde := ⟨rb.1, hrb_Vtilde⟩
  let rat : Vtilde := ⟨ra.1, hra_Vtilde⟩
  let Stilde : Set Vtilde := closedNeighborSet Htilde rbt
  have hStilde_eq : ∀ x : Vtilde,
      x ∈ Stilde ↔ x.1 ∈ D.Vp ∪ CL ∪ Co ∨ x.1 = rb.1 := by
    intro x
    change x = rbt ∨ Hstar.Adj rbo (embTilde x) ↔ _
    rw [← hHstar_eq, adj_editGraph_of_not_affected hrbo_unaff_star]
    by_cases hxrb : x.1 = rb.1
    · constructor
      · intro _; exact Or.inr hxrb
      · intro _; exact Or.inl (Subtype.ext hxrb)
    · have hxnotRb : x.1 ∉ D.Rpart ib := fun h ↦ x.2 (Or.inr ⟨h, hxrb⟩)
      have hxne : x ≠ rbt := fun h ↦ hxrb (congrArg Subtype.val h)
      simp only [hxne, hxrb, false_or, or_false]
      change G.Adj rb.1 x.1 ↔ x.1 ∈ D.Vp ∪ CL ∪ Co
      rw [htooth_nbr ib rb.1 hrb_in x.1 hxnotRb]
      simp only [Set.mem_union, CL, Co, Set.mem_iUnion, exists_prop]
      constructor
      · rintro (hVp | ⟨i, hib, hi⟩)
        · exact Or.inl (Or.inl hVp)
        · by_cases hia : i ≤ ia
          · exact Or.inl (Or.inr ⟨i, hia, hi⟩)
          · exact Or.inr ⟨i, ⟨lt_of_not_ge hia, hib⟩, hi⟩
      · rintro ((hVp | ⟨i, hia, hi⟩) | ⟨i, ⟨_, hib⟩, hi⟩)
        · exact Or.inl hVp
        · exact Or.inr ⟨i, hia.trans (le_of_lt hab_lt), hi⟩
        · exact Or.inr ⟨i, hib, hi⟩
  have hStilde_max : Maximal Htilde.IsClique Stilde := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hne
      rcases hx with rfl | hrx <;> rcases hy with rfl | hry
      · exact (hne rfl).elim
      · exact hry
      · exact hrx.symm
      · have hxnotRb : x.1 ∉ D.Rpart ib := fun h ↦
          x.2 (Or.inr ⟨h, fun heq ↦ by
            have : x = rbt := Subtype.ext heq
            rw [this] at hrx; exact Htilde.loopless.irrefl rbt hrx⟩)
        have hynotRb : y.1 ∉ D.Rpart ib := fun h ↦
          y.2 (Or.inr ⟨h, fun heq ↦ by
            have : y = rbt := Subtype.ext heq
            rw [this] at hry; exact Htilde.loopless.irrefl rbt hry⟩)
        exact hNb_clique_star (embTilde x) (embTilde y) hxnotRb hynotRb hrx hry
          (embTilde.injective.ne hne)
    · intro T hTcl hST x hxT
      by_cases hxr : x = rbt
      · exact Or.inl hxr
      · exact Or.inr (hTcl (hST (Or.inl rfl)) hxT (Ne.symm hxr))
  have htilde_recons := (lem_TP_recons Htilde Stilde hStilde_max).mp hHtilde_tp
  have hrat_notS : rat ∉ Stilde := by
    rw [hStilde_eq]
    rintro (((hVp | hCL) | hCo) | hrb_eq)
    · exact Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inr (D.Rpart_subset ia hra_in))
    · simp only [CL, Set.mem_iUnion, exists_prop] at hCL
      rcases hCL with ⟨i, _, hi⟩
      exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset i hi) (D.Rpart_subset ia hra_in)
    · simp only [Co, Set.mem_iUnion, exists_prop] at hCo
      rcases hCo with ⟨i, _, hi⟩
      exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset i hi) (D.Rpart_subset ia hra_in)
    · exact Set.disjoint_left.mp (D.Rpart_disj (ne_of_lt hab_lt)) hra_in (hrb_eq ▸ hrb_in)
  let Ka : (Htilde.induce Stildeᶜ).ConnectedComponent :=
    (Htilde.induce Stildeᶜ).connectedComponentMk ⟨rat, hrat_notS⟩
  have hKa_nbr : ∀ s ∈ Stilde,
      (s ∈ setNeighborSet Htilde (Subtype.val '' Ka.supp) ↔ s.1 ∈ D.Vp ∪ CL) := by
    intro s hs
    have hsnot : s ∉ Subtype.val '' Ka.supp := by rintro ⟨z, _, rfl⟩; exact z.2 hs
    have hrat_in : rat ∈ Subtype.val '' Ka.supp := ⟨⟨rat, hrat_notS⟩, rfl, rfl⟩
    have hiff : s ∈ setNeighborSet Htilde (Subtype.val '' Ka.supp) ↔ Htilde.Adj s rat := by
      constructor
      · rintro ⟨_, u, hu, hus⟩
        exact ((htilde_recons.2.2 Ka).adj_iff hsnot hu hrat_in).mp hus.symm
      · intro h; exact ⟨hsnot, rat, hrat_in, h.symm⟩
    rw [hiff]
    change Hstar.Adj (embTilde s) rao ↔ _
    rw [Hstar.adj_comm, ← hHstar_eq, adj_editGraph_of_not_affected hrao_unaff_star]
    change G.Adj ra.1 s.1 ↔ s.1 ∈ D.Vp ∪ CL
    have hs_notRa : s.1 ∉ D.Rpart ia := by
      rw [hStilde_eq] at hs
      rcases hs with ((hVp | hCL) | hCo) | hrb_eq
      · exact fun h ↦ Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inr (D.Rpart_subset ia h))
      · simp only [CL, Set.mem_iUnion, exists_prop] at hCL
        rcases hCL with ⟨i, _, hi⟩
        exact fun h ↦ Set.disjoint_left.mp D.disj_CR (D.Cpart_subset i hi) (D.Rpart_subset ia h)
      · simp only [Co, Set.mem_iUnion, exists_prop] at hCo
        rcases hCo with ⟨i, _, hi⟩
        exact fun h ↦ Set.disjoint_left.mp D.disj_CR (D.Cpart_subset i hi) (D.Rpart_subset ia h)
      · intro h
        exact Set.disjoint_left.mp (D.Rpart_disj (ne_of_lt hab_lt)) h (hrb_eq ▸ hrb_in)
    rw [htooth_nbr ia ra.1 hra_in s.1 hs_notRa]
    simp only [Set.mem_union, CL, Set.mem_iUnion, exists_prop]
  -- Every component K of Htilde \ Stilde is either α (N ⊆ Vp ∪ CL) or β (N = Vp ∪ CL ∪ Co)!
  have htilde_ab : ∀ K : (Htilde.induce Stildeᶜ).ConnectedComponent,
      (∀ s ∈ setNeighborSet Htilde (Subtype.val '' K.supp), s.1 ∈ D.Vp ∪ CL) ∨
      (∀ s : Vtilde, s ∈ setNeighborSet Htilde (Subtype.val '' K.supp) ↔
        s.1 ∈ D.Vp ∪ CL ∪ Co) := by
    intro K
    have hK_sub_S : setNeighborSet Htilde (Subtype.val '' K.supp) ⊆ Stilde := by
      rintro v ⟨hvnot, _, ⟨⟨u, huS⟩, huK, rfl⟩, huv⟩
      by_contra hvS
      have huv_ind : (Htilde.induce Stildeᶜ).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := huv
      exact hvnot
        ⟨⟨v, hvS⟩, (ConnectedComponent.eq.mpr (Adj.reachable huv_ind).symm).trans huK, rfl⟩
    rcases htilde_recons.2.1 _ ⟨K, rfl⟩ _ ⟨Ka, rfl⟩ with hsub | hsup
    · left
      intro s hs
      exact (hKa_nbr s (hK_sub_S hs)).mp (hsub hs)
    · by_cases hall_sub : ∀ s ∈ setNeighborSet Htilde (Subtype.val '' K.supp), s.1 ∈ D.Vp ∪ CL
      · exact Or.inl hall_sub
      · right
        push Not at hall_sub
        obtain ⟨s₀, hs₀N, hs₀_not⟩ := hall_sub
        have hs₀S : s₀ ∈ Stilde := hK_sub_S hs₀N
        have hs₀_notrb : s₀.1 ≠ rb.1 := by
          intro hrb_eq
          have hsr : s₀ = rbt := Subtype.ext hrb_eq
          rcases hs₀N with ⟨_, u, ⟨⟨u', hu'S⟩, _, rfl⟩, hus⟩
          exact hu'S (Or.inr (hsr ▸ hus.symm))
        have hs₀_Co : s₀.1 ∈ Co := by
          rcases (hStilde_eq s₀).mp hs₀S with (h1 | hCo) | hrb_eq
          · exact (hs₀_not h1).elim
          · exact hCo
          · exact (hs₀_notrb hrb_eq).elim
        obtain ⟨u₀, hu₀⟩ := K.nonempty_supp
        have hu₀_in : u₀.1 ∈ Subtype.val '' K.supp := ⟨u₀, hu₀, rfl⟩
        have hs₀_adj : Htilde.Adj s₀ u₀.1 := by
          have hsnot : s₀ ∉ Subtype.val '' K.supp := by rintro ⟨z, _, rfl⟩; exact z.2 hs₀S
          rcases hs₀N with ⟨_, u, hu, hus⟩
          exact ((htilde_recons.2.2 K).adj_iff hsnot hu hu₀_in).mp hus.symm
        have hu₀_notCo : embTilde u₀.1 ∉ Co_sub := by
          intro huCo
          exact u₀.2 ((hStilde_eq u₀.1).mpr (Or.inl (Or.inr huCo)))
        intro s
        constructor
        · intro hsN
          have hsS := hK_sub_S hsN
          have hs_notrb : s.1 ≠ rb.1 := by
            intro hrb_eq
            have hsr : s = rbt := Subtype.ext hrb_eq
            rcases hsN with ⟨_, u, ⟨⟨u', hu'S⟩, _, rfl⟩, hus⟩
            exact hu'S (Or.inr (hsr ▸ hus.symm))
          exact ((hStilde_eq s).mp hsS).resolve_right hs_notrb
        · intro hs_mem
          have hsS : s ∈ Stilde := (hStilde_eq s).mpr (Or.inl hs_mem)
          rcases hs_mem with hVpCL | hCo
          · exact hsup ((hKa_nbr s hsS).mpr hVpCL)
          · have hsnot : s ∉ Subtype.val '' K.supp := by rintro ⟨z, _, rfl⟩; exact z.2 hsS
            refine ⟨hsnot, u₀.1, hu₀_in, ?_⟩
            change Hstar.Adj (embTilde u₀.1) (embTilde s)
            have hs₀_adj' : Hstar.Adj (embTilde s₀) (embTilde u₀.1) := hs₀_adj
            have hs₀Co' : embTilde s₀ ∈ Co_sub := hs₀_Co
            have hsCo' : embTilde s ∈ Co_sub := hCo
            simp only [Hstar, hs₀Co', hu₀_notCo, ↓reduceIte] at hs₀_adj'
            simp only [Hstar, hu₀_notCo, hsCo', ↓reduceIte]
            exact hs₀_adj'.symm
  -- Build Hb on Vb := Rb_restᶜ by reinserting Ro with its G-edges!
  let Vb : Set V := Rb_restᶜ
  let Hb : SimpleGraph Vb := {
    Adj x y :=
      if hx : x.1 ∈ Ro then G.Adj x.1 y.1
      else if hy : y.1 ∈ Ro then G.Adj x.1 y.1
      else Hstar.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
    symm.symm x y := by
      split_ifs with hx hy
      · exact G.adj_symm
      · exact G.adj_symm
      · exact G.adj_symm
      · exact Hstar.adj_symm
    loopless.irrefl x := by
      split_ifs with hx
      · exact G.loopless.irrefl x.1
      · exact Hstar.loopless.irrefl ⟨x.1, hx⟩ }
  have hrb_Vb : rb.1 ∈ Vb := fun ⟨_, hne⟩ ↦ hne rfl
  let rbb : Vb := ⟨rb.1, hrb_Vb⟩
  let Sb : Set Vb := {x : Vb | x.1 ∈ D.Vp ∪ CL ∪ Co ∨ x.1 = rb.1}
  have hSb_notRo : ∀ x ∈ Sb, x.1 ∉ Ro := by
    intro x hx hxRo
    simp only [Ro, Set.mem_iUnion, exists_prop] at hxRo
    rcases hxRo with ⟨j, ⟨hj1, hj2⟩, hj⟩
    rcases hx with ((hVp | hCL) | hCo) | hrb_eq
    · exact Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inr (D.Rpart_subset j hj))
    · simp only [CL, Set.mem_iUnion, exists_prop] at hCL
      rcases hCL with ⟨i, _, hi⟩
      exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset i hi) (D.Rpart_subset j hj)
    · simp only [Co, Set.mem_iUnion, exists_prop] at hCo
      rcases hCo with ⟨i, _, hi⟩
      exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset i hi) (D.Rpart_subset j hj)
    · exact Set.disjoint_left.mp (D.Rpart_disj (ne_of_lt hj2)) hj (hrb_eq ▸ hrb_in)
  have hSb_eq_closed : Sb = closedNeighborSet Hb rbb := by
    ext x
    change (x.1 ∈ D.Vp ∪ CL ∪ Co ∨ x.1 = rb.1) ↔ x = rbb ∨ Hb.Adj rbb x
    by_cases hxRo : x.1 ∈ Ro
    · have hxnotSb : ¬ (x.1 ∈ D.Vp ∪ CL ∪ Co ∨ x.1 = rb.1) := fun h ↦ hSb_notRo x h hxRo
      have hxne : x ≠ rbb := fun h ↦ hxnotSb (Or.inr (congrArg Subtype.val h))
      have hnotAdj : ¬ Hb.Adj rbb x := by
        simp only [Hb, rbb, hrb_notRo, hxRo, ↓reduceDIte]
        simp only [Ro, Set.mem_iUnion, exists_prop] at hxRo
        rcases hxRo with ⟨j, ⟨_, hj2⟩, hj⟩
        exact D.Rpart_nonadj (ne_of_gt hj2) rb.1 hrb_in x.1 hj
      exact iff_of_false hxnotSb (fun h ↦ h.elim hxne hnotAdj)
    · have hxVt : x.1 ∈ Vtilde := fun h ↦ h.elim hxRo x.2
      have h1 := (hStilde_eq ⟨x.1, hxVt⟩).symm
      refine h1.trans ?_
      change ((⟨x.1, hxVt⟩ : Vtilde) = rbt ∨ Htilde.Adj rbt ⟨x.1, hxVt⟩) ↔ x = rbb ∨ Hb.Adj rbb x
      simp only [Hb, rbb, hrb_notRo, hxRo, ↓reduceDIte]
      constructor
      · rintro (h | h)
        · exact Or.inl (Subtype.ext (Subtype.mk.inj h))
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Subtype.ext (show x.1 = rbt.1 from congrArg Subtype.val h))
        · exact Or.inr h
  have hSb_max : Maximal Hb.IsClique Sb := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hne
      have hxnot := hSb_notRo x hx
      have hynot := hSb_notRo y hy
      simp only [Hb, hxnot, hynot, ↓reduceDIte]
      have hxVt : x.1 ∈ Vtilde := fun h ↦ h.elim hxnot x.2
      have hyVt : y.1 ∈ Vtilde := fun h ↦ h.elim hynot y.2
      exact hStilde_max.prop ((hStilde_eq ⟨x.1, hxVt⟩).mpr hx) ((hStilde_eq ⟨y.1, hyVt⟩).mpr hy)
        (fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)))
    · intro T hTcl hST x hxT
      rw [hSb_eq_closed]
      by_cases hxr : x = rbb
      · exact Or.inl hxr
      · exact Or.inr (hTcl (hST (Or.inr rfl)) hxT (Ne.symm hxr))
  -- Prove Hb is trivially perfect via Lemma 1 (`lem_TP_recons`)!
  have hHb_tp : IsTriviallyPerfect Hb := by
    rw [lem_TP_recons Hb Sb hSb_max]
    -- Helper: no Hb-edge crosses between Ro and (Vb \ Sb) \ Ro!
    have hno_cross_Ro : ∀ {x y : Vb}, x.1 ∈ Ro → y ∉ Sb → y.1 ∉ Ro → ¬ Hb.Adj x y := by
      intro x y hxRo hySb hyRo hxy
      simp only [Hb, hxRo, ↓reduceDIte] at hxy
      simp only [Ro, Set.mem_iUnion, exists_prop] at hxRo
      rcases hxRo with ⟨j, ⟨hj1, hj2⟩, hj⟩
      have hynotj : y.1 ∉ D.Rpart j := fun h ↦ hyRo (by
        simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨j, ⟨hj1, hj2⟩, h⟩)
      rcases (htooth_nbr j x.1 hj y.1 hynotj).mp hxy with hVp | ⟨i, hij, hi⟩
      · exact hySb (Or.inl (Or.inl (Or.inl hVp)))
      · by_cases hia : i ≤ ia
        · exact hySb (Or.inl (Or.inl (Or.inr (by
            simp only [CL, Set.mem_iUnion, exists_prop]; exact ⟨i, hia, hi⟩))))
        · exact hySb (Or.inl (Or.inr (by
            simp only [Co, Set.mem_iUnion, exists_prop]
            exact ⟨i, ⟨lt_of_not_ge hia, hij.trans (le_of_lt hj2)⟩, hi⟩)))
    -- Every component K of Hb \ Sb is either wholly inside a single R_j (ia < j < ib),
    -- or wholly outside Ro (corresponding to a component of Htilde \ Stilde)!
    have hK_dich : ∀ K : (Hb.induce Sbᶜ).ConnectedComponent,
        (∃ j : Fin D.l, ia < j ∧ j < ib ∧ ∀ u ∈ Subtype.val '' K.supp, u.1 ∈ D.Rpart j) ∨
        (∃ Kt : (Htilde.induce Stildeᶜ).ConnectedComponent,
          (∀ u ∈ Subtype.val '' K.supp, u.1 ∉ Ro) ∧
          ∀ x : Vtilde, x ∈ Subtype.val '' Kt.supp ↔
            ∃ u ∈ Subtype.val '' K.supp, u.1 = x.1) := by
      intro K
      obtain ⟨u₀, hu₀⟩ := K.nonempty_supp
      by_cases hu₀Ro : u₀.1.1 ∈ Ro
      · left
        have hu₀Ro' := hu₀Ro
        simp only [Ro, Set.mem_iUnion, exists_prop] at hu₀Ro'
        obtain ⟨j, ⟨hj1, hj2⟩, hj⟩ := hu₀Ro'
        refine ⟨j, hj1, hj2, ?_⟩
        rintro u ⟨u', hu'K, rfl⟩
        obtain ⟨p⟩ := ConnectedComponent.exact (hu₀.trans hu'K.symm)
        have hwalk : ∀ {a b : (Sbᶜ : Set Vb)} (q : (Hb.induce Sbᶜ).Walk a b),
            a.1.1 ∈ D.Rpart j → b.1.1 ∈ D.Rpart j := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a b c hab q ih =>
            intro ha
            have haRo : a.1.1 ∈ Ro := by
              simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨j, ⟨hj1, hj2⟩, ha⟩
            have hbRo : b.1.1 ∈ Ro := by
              by_contra hnot
              exact hno_cross_Ro haRo b.2 hnot hab
            have habG : G.Adj a.1.1 b.1.1 := by simpa [Hb, haRo] using hab
            simp only [Ro, Set.mem_iUnion, exists_prop] at hbRo
            rcases hbRo with ⟨jb, _, hjb⟩
            have heq : j = jb := by
              by_contra hne; exact D.Rpart_nonadj hne a.1.1 ha b.1.1 hjb habG
            exact ih (heq ▸ hjb)
        exact hwalk p hj
      · right
        have hall_notRo : ∀ u ∈ Subtype.val '' K.supp, u.1 ∉ Ro := by
          rintro u ⟨u', hu'K, rfl⟩
          obtain ⟨p⟩ := ConnectedComponent.exact (hu₀.trans hu'K.symm)
          have hwalk' : ∀ {a b : (Sbᶜ : Set Vb)} (q : (Hb.induce Sbᶜ).Walk a b),
              a.1.1 ∉ Ro → b.1.1 ∉ Ro := by
            intro a b q
            induction q with
            | nil => exact id
            | @cons a b c hab q ih =>
              intro ha
              have hb : b.1.1 ∉ Ro := fun hbRo ↦ hno_cross_Ro hbRo a.2 ha hab.symm
              exact ih hb
          exact hwalk' p hu₀Ro
        have hu₀Vt : u₀.1.1 ∈ Vtilde := fun h ↦ h.elim hu₀Ro u₀.1.2
        have hu₀notSt : (⟨u₀.1.1, hu₀Vt⟩ : Vtilde) ∉ Stilde := fun h ↦
          u₀.2 ((hStilde_eq ⟨u₀.1.1, hu₀Vt⟩).mp h)
        let Kt : (Htilde.induce Stildeᶜ).ConnectedComponent :=
          (Htilde.induce Stildeᶜ).connectedComponentMk ⟨⟨u₀.1.1, hu₀Vt⟩, hu₀notSt⟩
        refine ⟨Kt, hall_notRo, fun x ↦ ?_⟩
        constructor
        · rintro ⟨⟨x', hx'S⟩, hx'K, rfl⟩
          have hx'Vb : x'.1 ∈ Vb := fun h ↦ x'.2 (Or.inr h)
          have hx'notSb : (⟨x'.1, hx'Vb⟩ : Vb) ∉ Sb := fun h ↦
            hx'S ((hStilde_eq x').mpr h)
          obtain ⟨p⟩ := ConnectedComponent.exact (hx'K.symm)
          have hwalk : ∀ {a b : (Stildeᶜ : Set Vtilde)} (q : (Htilde.induce Stildeᶜ).Walk a b),
              (Hb.induce Sbᶜ).Reachable
                ⟨⟨a.1.1, fun h ↦ a.1.2 (Or.inr h)⟩, fun h ↦ a.2 ((hStilde_eq a.1).mpr h)⟩
                ⟨⟨b.1.1, fun h ↦ b.1.2 (Or.inr h)⟩, fun h ↦ b.2 ((hStilde_eq b.1).mpr h)⟩ := by
            intro a b q
            induction q with
            | nil => exact Reachable.refl _
            | @cons a b c hab _ ih =>
              have hstep : (Hb.induce Sbᶜ).Adj
                  ⟨⟨a.1.1, fun h ↦ a.1.2 (Or.inr h)⟩, fun h ↦ a.2 ((hStilde_eq a.1).mpr h)⟩
                  ⟨⟨b.1.1, fun h ↦ b.1.2 (Or.inr h)⟩, fun h ↦ b.2 ((hStilde_eq b.1).mpr h)⟩ := by
                change Hb.Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩
                simp only [Hb, hVtilde_notRo a.1, hVtilde_notRo b.1, ↓reduceDIte]
                exact hab
              exact (Adj.reachable hstep).trans ih
          have hreach := hwalk p
          refine ⟨⟨x'.1, hx'Vb⟩, ⟨⟨⟨x'.1, hx'Vb⟩, hx'notSb⟩,
            (ConnectedComponent.eq.mpr hreach.symm).trans hu₀, rfl⟩, rfl⟩
        · rintro ⟨u, ⟨u', hu'K, rfl⟩, hux⟩
          obtain ⟨p⟩ := ConnectedComponent.exact (hu₀.trans hu'K.symm)
          have hwalk : ∀ {a b : (Sbᶜ : Set Vb)} (q : (Hb.induce Sbᶜ).Walk a b),
              (haRo : a.1.1 ∉ Ro) →
              (hbRo : b.1.1 ∉ Ro) →
              (Htilde.induce Stildeᶜ).Reachable
                ⟨⟨a.1.1, fun h ↦ h.elim haRo a.1.2⟩, fun h ↦ a.2 ((hStilde_eq _).mp h)⟩
                ⟨⟨b.1.1, fun h ↦ h.elim hbRo b.1.2⟩, fun h ↦ b.2 ((hStilde_eq _).mp h)⟩ := by
            intro a b q
            induction q with
            | nil => intro _ _; exact Reachable.refl _
            | @cons a b c hab _ ih =>
              intro ha hc
              have hb : b.1.1 ∉ Ro := fun hbRo ↦ hno_cross_Ro hbRo a.2 ha hab.symm
              have hstep : (Htilde.induce Stildeᶜ).Adj
                  ⟨⟨a.1.1, fun h ↦ h.elim ha a.1.2⟩, fun h ↦ a.2 ((hStilde_eq _).mp h)⟩
                  ⟨⟨b.1.1, fun h ↦ h.elim hb b.1.2⟩, fun h ↦ b.2 ((hStilde_eq _).mp h)⟩ := by
                change Hstar.Adj ⟨a.1.1, ha⟩ ⟨b.1.1, hb⟩
                simpa [Hb, ha, hb] using hab
              exact (Adj.reachable hstep).trans (ih hb hc)
          have hu'notRo : u'.1.1 ∉ Ro := hall_notRo u'.1 ⟨u', hu'K, rfl⟩
          have hreach := hwalk p hu₀Ro hu'notRo
          have hx_eq : x = ⟨u'.1.1, fun h ↦ h.elim hu'notRo u'.1.2⟩ := Subtype.ext hux.symm
          rw [hx_eq]
          exact ⟨⟨⟨u'.1.1, fun h ↦ h.elim hu'notRo u'.1.2⟩, fun h ↦ u'.2 ((hStilde_eq _).mp h)⟩,
            (ConnectedComponent.eq.mpr hreach.symm), rfl⟩
    -- Prove condition (iii) first: every component K of Hb \ Sb is a module of Hb!
    have hK_mod_Hb : ∀ K : (Hb.induce Sbᶜ).ConnectedComponent,
        Hb.IsModule (Subtype.val '' K.supp) := by
      intro K
      rw [isModule_iff_forall_or_forall_not]
      intro w hw
      by_cases hwS : w ∈ Sb
      · have hwnotRo := hSb_notRo w hwS
        rcases hK_dich K with ⟨j, hj1, hj2, hKj⟩ | ⟨Kt, hKnotRo, hKeq⟩
        · have hwnotj : w.1 ∉ D.Rpart j := fun h ↦ hwnotRo (by
            simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨j, ⟨hj1, hj2⟩, h⟩)
          rcases isModule_iff_forall_or_forall_not.mp (D.Rpart_mod j) hwnotj with hall | hnone
          · left
            intro u hu
            have huRo : u.1 ∈ Ro := by
              simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨j, ⟨hj1, hj2⟩, hKj u hu⟩
            simp only [Hb, hwnotRo, huRo, ↓reduceDIte]
            exact hall u.1 (hKj u hu)
          · right
            intro u hu hwu
            have huRo : u.1 ∈ Ro := by
              simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨j, ⟨hj1, hj2⟩, hKj u hu⟩
            simp only [Hb, hwnotRo, huRo, ↓reduceDIte] at hwu
            exact hnone u.1 (hKj u hu) hwu
        · have hwVt : w.1 ∈ Vtilde := fun h ↦ h.elim hwnotRo w.2
          have hwnotKt : (⟨w.1, hwVt⟩ : Vtilde) ∉ Subtype.val '' Kt.supp := by
            intro h
            rcases (hKeq ⟨w.1, hwVt⟩).mp h with ⟨u, huK, huw⟩
            exact hw (Subtype.ext huw ▸ huK)
          rcases isModule_iff_forall_or_forall_not.mp
              (htilde_recons.2.2 Kt) hwnotKt with hall | hnone
          · left
            intro u hu
            have hunotRo := hKnotRo u hu
            have huVt : u.1 ∈ Vtilde := fun h ↦ h.elim hunotRo u.2
            have huKt : (⟨u.1, huVt⟩ : Vtilde) ∈ Subtype.val '' Kt.supp :=
              (hKeq _).mpr ⟨u, hu, rfl⟩
            simp only [Hb, hwnotRo, hunotRo, ↓reduceDIte]
            exact hall _ huKt
          · right
            intro u hu hwu
            have hunotRo := hKnotRo u hu
            have huVt : u.1 ∈ Vtilde := fun h ↦ h.elim hunotRo u.2
            have huKt : (⟨u.1, huVt⟩ : Vtilde) ∈ Subtype.val '' Kt.supp :=
              (hKeq _).mpr ⟨u, hu, rfl⟩
            simp only [Hb, hwnotRo, hunotRo, ↓reduceDIte] at hwu
            exact hnone _ huKt hwu
      · right
        rintro u ⟨⟨u', hu'S⟩, hu'K, rfl⟩ hwu
        have hwu_ind : (Hb.induce Sbᶜ).Adj ⟨u', hu'S⟩ ⟨w, hwS⟩ := hwu.symm
        exact hw
          ⟨⟨w, hwS⟩, (ConnectedComponent.eq.mpr (Adj.reachable hwu_ind).symm).trans hu'K, rfl⟩
    refine ⟨?_, ?_, hK_mod_Hb⟩
    · -- (i) Hb[Sb ∪ K] is trivially perfect!
      intro K
      have hK_tp : IsTriviallyPerfect (Hb.induce (Subtype.val '' K.supp)) := by
        rcases hK_dich K with ⟨j, hj1, hj2, hKj⟩ | ⟨Kt, hKnotRo, hKeq⟩
        · let emb : Hb.induce (Subtype.val '' K.supp) ↪g G.induce (D.Rpart j) :=
            { toFun := fun ⟨u, hu⟩ ↦ ⟨u.1, hKj u hu⟩
              inj' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
              map_rel_iff' := fun {a b} ↦ by
                have haRo : a.1.1 ∈ Ro := by
                  simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨j, ⟨hj1, hj2⟩, hKj a.1 a.2⟩
                change G.Adj a.1.1 b.1.1 ↔ Hb.Adj a.1 b.1
                simp [Hb, haRo] }
          exact (D.Rpart_tp j).of_embedding emb
        · have hKt_tp : IsTriviallyPerfect (Htilde.induce (Subtype.val '' Kt.supp)) :=
            (htilde_recons.1 Kt).of_embedding {
              toFun := fun ⟨x, hx⟩ ↦ ⟨x, Or.inr hx⟩
              inj' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)
              map_rel_iff' := Iff.rfl }
          let emb : Hb.induce (Subtype.val '' K.supp) ↪g Htilde.induce (Subtype.val '' Kt.supp) :=
            { toFun := fun ⟨u, hu⟩ ↦
                ⟨⟨u.1, fun h ↦ h.elim (hKnotRo u hu) u.2⟩, (hKeq _).mpr ⟨u, hu, rfl⟩⟩
              inj' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦
                Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))
              map_rel_iff' := fun {a b} ↦ by
                change Hstar.Adj ⟨a.1.1, hKnotRo a.1 a.2⟩ ⟨b.1.1, hKnotRo b.1 b.2⟩ ↔ Hb.Adj a.1 b.1
                simp [Hb, hKnotRo a.1 a.2, hKnotRo b.1 b.2] }
          exact hKt_tp.of_embedding emb
      -- Since Sb is a clique in Hb and K is a module of Hb with Hb[K] TP, Hb[Sb ∪ K] is TP!
      rw [isTriviallyPerfect_iff_isP4C4Free]
      have hfK := isTriviallyPerfect_iff_isP4C4Free.mp hK_tp
      have hmodK := hK_mod_Hb K
      have hScl := hSb_max.prop
      have hdisjKS : ∀ x ∈ Sb, x ∉ Subtype.val '' K.supp := by
        rintro x hx ⟨w, _, rfl⟩; exact w.2 hx
      constructor
      · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩
        change Hb.Adj a b at hab; change Hb.Adj b c at hbc; change Hb.Adj c d at hcd
        change ¬ Hb.Adj a c at hac; change ¬ Hb.Adj a d at had; change ¬ Hb.Adj b d at hbd
        have hne_ac : a ≠ c := fun h ↦ by subst h; exact had hcd
        have hne_ad : a ≠ d := fun h ↦ by subst h; exact hac hcd.symm
        have hne_bd : b ≠ d := fun h ↦ by subst h; exact had hab
        rcases ha with haS | haK <;> rcases hb with hbS | hbK <;>
          rcases hc with hcS | hcK <;> rcases hd with hdS | hdK
        · exact hac (hScl haS hcS hne_ac)
        · exact hac (hScl haS hcS hne_ac)
        · exact had (hScl haS hdS hne_ad)
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) hcK hdK).mp hbc)
        · exact hac (hScl haS hcS hne_ac)
        · exact hac (hScl haS hcS hne_ac)
        · exact had (hScl haS hdS hne_ad)
        · exact hac ((hmodK.adj_iff (hdisjKS a haS) hbK hcK).mp hab)
        · exact hbd (hScl hbS hdS hne_bd)
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) haK hdK).mp hab.symm)
        · exact hbd (hScl hbS hdS hne_bd)
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) hcK hdK).mp hbc)
        · exact hac ((hmodK.adj_iff (hdisjKS c hcS) hbK haK).mp hbc.symm).symm
        · exact hac ((hmodK.adj_iff (hdisjKS c hcS) hbK haK).mp hbc.symm).symm
        · exact hbd ((hmodK.adj_iff (hdisjKS d hdS) hcK hbK).mp hcd.symm).symm
        · exact hfK.1 ⟨a, haK⟩ ⟨b, hbK⟩ ⟨c, hcK⟩ ⟨d, hdK⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩
      · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
        change Hb.Adj a b at hab; change Hb.Adj b c at hbc; change Hb.Adj c d at hcd
        change Hb.Adj d a at hda; change ¬ Hb.Adj a c at hac; change ¬ Hb.Adj b d at hbd
        have hne_ac' : a ≠ c := Subtype.coe_ne_coe.mpr hne_ac
        have hne_bd' : b ≠ d := Subtype.coe_ne_coe.mpr hne_bd
        rcases ha with haS | haK <;> rcases hb with hbS | hbK <;>
          rcases hc with hcS | hcK <;> rcases hd with hdS | hdK
        · exact hac (hScl haS hcS hne_ac')
        · exact hac (hScl haS hcS hne_ac')
        · exact hbd (hScl hbS hdS hne_bd')
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) hcK hdK).mp hbc)
        · exact hac (hScl haS hcS hne_ac')
        · exact hac (hScl haS hcS hne_ac')
        · exact hac ((hmodK.adj_iff (hdisjKS a haS) hbK hcK).mp hab)
        · exact hac ((hmodK.adj_iff (hdisjKS a haS) hbK hcK).mp hab)
        · exact hbd (hScl hbS hdS hne_bd')
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) haK hdK).mp hab.symm)
        · exact hbd (hScl hbS hdS hne_bd')
        · exact hbd ((hmodK.adj_iff (hdisjKS b hbS) haK hdK).mp hab.symm)
        · exact hac ((hmodK.adj_iff (hdisjKS c hcS) hbK haK).mp hbc.symm).symm
        · exact hac ((hmodK.adj_iff (hdisjKS c hcS) hbK haK).mp hbc.symm).symm
        · exact hbd ((hmodK.adj_iff (hdisjKS d hdS) hcK hbK).mp hcd.symm).symm
        · exact hfK.2 ⟨a, haK⟩ ⟨b, hbK⟩ ⟨c, hcK⟩ ⟨d, hdK⟩
            ⟨hab, hbc, hcd, hda, hac, hbd, Subtype.coe_ne_coe.mp hne_ac',
             Subtype.coe_ne_coe.mp hne_bd'⟩
    · -- (ii) {N_{Hb}(K)} is nested!
      have hN_sub_Sb : ∀ K : (Hb.induce Sbᶜ).ConnectedComponent,
          setNeighborSet Hb (Subtype.val '' K.supp) ⊆ Sb := by
        rintro K v ⟨hvnot, _, ⟨⟨u', hu'S⟩, hu'K, rfl⟩, huv⟩
        by_contra hvS
        have huv_ind : (Hb.induce Sbᶜ).Adj ⟨u', hu'S⟩ ⟨v, hvS⟩ := huv
        exact hvnot
          ⟨⟨v, hvS⟩, (ConnectedComponent.eq.mpr (Adj.reachable huv_ind).symm).trans hu'K, rfl⟩
      have hN_new : ∀ (K : (Hb.induce Sbᶜ).ConnectedComponent) (j : Fin D.l),
          ia < j → j < ib → (∀ u ∈ Subtype.val '' K.supp, u.1 ∈ D.Rpart j) →
          ∀ s : Vb, s ∈ setNeighborSet Hb (Subtype.val '' K.supp) ↔
            s.1 ∈ D.Vp ∨ ∃ i : Fin D.l, i ≤ j ∧ s.1 ∈ D.Cpart i := by
        intro K j hj1 hj2 hKj s
        obtain ⟨u₀, hu₀⟩ := K.nonempty_supp
        have hu₀j : u₀.1.1 ∈ D.Rpart j := hKj u₀.1 ⟨u₀, hu₀, rfl⟩
        have hu₀Ro : u₀.1.1 ∈ Ro := by
          simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨j, ⟨hj1, hj2⟩, hu₀j⟩
        constructor
        · intro hsN
          have hsS := hN_sub_Sb K hsN
          have hsnotRo := hSb_notRo s hsS
          have hsnotj : s.1 ∉ D.Rpart j := fun h ↦ hsnotRo (by
            simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨j, ⟨hj1, hj2⟩, h⟩)
          have hsnotK : s ∉ Subtype.val '' K.supp := by rintro ⟨z, _, rfl⟩; exact z.2 hsS
          rcases hsN with ⟨_, u, hu, hus⟩
          have hadj : Hb.Adj s u₀.1 := ((hK_mod_Hb K).adj_iff hsnotK hu ⟨u₀, hu₀, rfl⟩).mp hus.symm
          simp only [Hb, hsnotRo, hu₀Ro, ↓reduceDIte] at hadj
          exact (htooth_nbr j u₀.1.1 hu₀j s.1 hsnotj).mp hadj.symm
        · intro hs
          have hsS : s ∈ Sb := by
            rcases hs with hVp | ⟨i, hij, hi⟩
            · exact Or.inl (Or.inl (Or.inl hVp))
            · by_cases hia : i ≤ ia
              · exact Or.inl (Or.inl (Or.inr (by
                  simp only [CL, Set.mem_iUnion, exists_prop]; exact ⟨i, hia, hi⟩)))
              · exact Or.inl (Or.inr (by
                  simp only [Co, Set.mem_iUnion, exists_prop]
                  exact ⟨i, ⟨lt_of_not_ge hia, hij.trans (le_of_lt hj2)⟩, hi⟩))
          have hsnotRo := hSb_notRo s hsS
          have hsnotj : s.1 ∉ D.Rpart j := fun h ↦ hsnotRo (by
            simp only [Ro, Set.mem_iUnion, exists_prop]; exact ⟨j, ⟨hj1, hj2⟩, h⟩)
          have hsnotK : s ∉ Subtype.val '' K.supp := by rintro ⟨z, _, rfl⟩; exact z.2 hsS
          refine ⟨hsnotK, u₀.1, ⟨u₀, hu₀, rfl⟩, ?_⟩
          simp only [Hb, hu₀Ro, ↓reduceDIte]
          exact (htooth_nbr j u₀.1.1 hu₀j s.1 hsnotj).mpr hs
      have hN_old : ∀ (K : (Hb.induce Sbᶜ).ConnectedComponent)
          (Kt : (Htilde.induce Stildeᶜ).ConnectedComponent),
          (∀ u ∈ Subtype.val '' K.supp, u.1 ∉ Ro) →
          (∀ x : Vtilde, x ∈ Subtype.val '' Kt.supp ↔ ∃ u ∈ Subtype.val '' K.supp, u.1 = x.1) →
          ∀ s : Vb, s ∈ setNeighborSet Hb (Subtype.val '' K.supp) ↔
            ∃ hsVt : s.1 ∈ Vtilde,
              (⟨s.1, hsVt⟩ : Vtilde) ∈ setNeighborSet Htilde (Subtype.val '' Kt.supp) := by
        intro K Kt hKnotRo hKeq s
        constructor
        · intro hsN
          have hsS := hN_sub_Sb K hsN
          have hsnotRo := hSb_notRo s hsS
          have hsVt : s.1 ∈ Vtilde := fun h ↦ h.elim hsnotRo s.2
          refine ⟨hsVt, ?_⟩
          rcases hsN with ⟨hsnotK, u, huK, hus⟩
          have hunotRo := hKnotRo u huK
          have huVt : u.1 ∈ Vtilde := fun h ↦ h.elim hunotRo u.2
          refine ⟨fun h ↦ ?_, ⟨u.1, huVt⟩, (hKeq _).mpr ⟨u, huK, rfl⟩, ?_⟩
          · rcases (hKeq _).mp h with ⟨v, hvK, hvs⟩
            exact hsnotK (Subtype.ext hvs ▸ hvK)
          · change Hstar.Adj ⟨u.1, hunotRo⟩ ⟨s.1, hsnotRo⟩
            simpa [Hb, hunotRo, hsnotRo] using hus
        · rintro ⟨hsVt, hsnotKt, u, huKt, hus⟩
          rcases (hKeq u).mp huKt with ⟨u', hu'K, hu'eq⟩
          have hunotRo := hKnotRo u' hu'K
          have hsnotRo : s.1 ∉ Ro := hVtilde_notRo ⟨s.1, hsVt⟩
          refine ⟨fun h ↦ hsnotKt ((hKeq _).mpr ⟨s, h, rfl⟩), u', hu'K, ?_⟩
          simp only [Hb, hunotRo, hsnotRo, ↓reduceDIte]
          have h1 : (⟨u'.1, hunotRo⟩ : (Roᶜ : Set V)) = embTilde u := Subtype.ext hu'eq
          rw [h1]
          exact hus
      rintro _ ⟨K₁, rfl⟩ _ ⟨K₂, rfl⟩
      rcases hK_dich K₁ with ⟨j1, hj11, hj12, hK1⟩ | ⟨Kt1, hK1n, hK1e⟩ <;>
        rcases hK_dich K₂ with ⟨j2, hj21, hj22, hK2⟩ | ⟨Kt2, hK2n, hK2e⟩
      · rcases le_total j1 j2 with hle | hle
        · left; intro s hs
          rw [hN_new K₂ j2 hj21 hj22 hK2]
          rcases (hN_new K₁ j1 hj11 hj12 hK1 s).mp hs with hVp | ⟨i, hij, hi⟩
          · exact Or.inl hVp
          · exact Or.inr ⟨i, hij.trans hle, hi⟩
        · right; intro s hs
          rw [hN_new K₁ j1 hj11 hj12 hK1]
          rcases (hN_new K₂ j2 hj21 hj22 hK2 s).mp hs with hVp | ⟨i, hij, hi⟩
          · exact Or.inl hVp
          · exact Or.inr ⟨i, hij.trans hle, hi⟩
      · rcases htilde_ab Kt2 with h2α | h2β
        · right; intro s hs
          rcases (hN_old K₂ Kt2 hK2n hK2e s).mp hs with ⟨hsVt, hsKt⟩
          rw [hN_new K₁ j1 hj11 hj12 hK1]
          rcases h2α ⟨s.1, hsVt⟩ hsKt with hVp | hCL
          · exact Or.inl hVp
          · simp only [CL, Set.mem_iUnion, exists_prop] at hCL
            rcases hCL with ⟨i, hia, hi⟩
            exact Or.inr ⟨i, hia.trans (le_of_lt hj11), hi⟩
        · left; intro s hs
          have hsS := hN_sub_Sb K₁ hs
          have hsnotRo := hSb_notRo s hsS
          have hsVt : s.1 ∈ Vtilde := fun h ↦ h.elim hsnotRo s.2
          rw [hN_old K₂ Kt2 hK2n hK2e]
          refine ⟨hsVt, (h2β ⟨s.1, hsVt⟩).mpr ?_⟩
          rcases (hN_new K₁ j1 hj11 hj12 hK1 s).mp hs with hVp | ⟨i, hij, hi⟩
          · exact Or.inl (Or.inl hVp)
          · by_cases hia : i ≤ ia
            · exact Or.inl (Or.inr (by
                simp only [CL, Set.mem_iUnion, exists_prop]; exact ⟨i, hia, hi⟩))
            · exact Or.inr (by
                simp only [Co, Set.mem_iUnion, exists_prop]
                exact ⟨i, ⟨lt_of_not_ge hia, hij.trans (le_of_lt hj12)⟩, hi⟩)
      · rcases htilde_ab Kt1 with h1α | h1β
        · left; intro s hs
          rcases (hN_old K₁ Kt1 hK1n hK1e s).mp hs with ⟨hsVt, hsKt⟩
          rw [hN_new K₂ j2 hj21 hj22 hK2]
          rcases h1α ⟨s.1, hsVt⟩ hsKt with hVp | hCL
          · exact Or.inl hVp
          · simp only [CL, Set.mem_iUnion, exists_prop] at hCL
            rcases hCL with ⟨i, hia, hi⟩
            exact Or.inr ⟨i, hia.trans (le_of_lt hj21), hi⟩
        · right; intro s hs
          have hsS := hN_sub_Sb K₂ hs
          have hsnotRo := hSb_notRo s hsS
          have hsVt : s.1 ∈ Vtilde := fun h ↦ h.elim hsnotRo s.2
          rw [hN_old K₁ Kt1 hK1n hK1e]
          refine ⟨hsVt, (h1β ⟨s.1, hsVt⟩).mpr ?_⟩
          rcases (hN_new K₂ j2 hj21 hj22 hK2 s).mp hs with hVp | ⟨i, hij, hi⟩
          · exact Or.inl (Or.inl hVp)
          · by_cases hia : i ≤ ia
            · exact Or.inl (Or.inr (by
                simp only [CL, Set.mem_iUnion, exists_prop]; exact ⟨i, hia, hi⟩))
            · exact Or.inr (by
                simp only [Co, Set.mem_iUnion, exists_prop]
                exact ⟨i, ⟨lt_of_not_ge hia, hij.trans (le_of_lt hj22)⟩, hi⟩)
      · rcases htilde_recons.2.1 _ ⟨Kt1, rfl⟩ _ ⟨Kt2, rfl⟩ with hsub | hsub
        · left; intro s hs
          rcases (hN_old K₁ Kt1 hK1n hK1e s).mp hs with ⟨hsVt, hsKt⟩
          exact (hN_old K₂ Kt2 hK2n hK2e s).mpr ⟨hsVt, hsub hsKt⟩
        · right; intro s hs
          rcases (hN_old K₂ Kt2 hK2n hK2e s).mp hs with ⟨hsVt, hsKt⟩
          exact (hN_old K₁ Kt1 hK1n hK1e s).mpr ⟨hsVt, hsub hsKt⟩
  -- Finally, drop edits touching R_b from Fstar and lift to G; H = G △ F ≃g blowup Hb G[R_b] rbb!
  let Fout : Finset (Sym2 (Roᶜ : Set V)) :=
    Fstar.filter fun e ↦ ∀ x ∈ e, x.1 ∉ D.Rpart ib
  let F : Finset (Sym2 V) := liftEdit Fout
  have hFout_sub : Fout ⊆ Fstar := Finset.filter_subset _ _
  have hH_tp : IsTriviallyPerfect (editGraph G F) := by
    have hcl_rbb : Hb.IsClique (closedNeighborSet Hb rbb) := by
      rw [← hSb_eq_closed]; exact hSb_max.prop
    have hbp := prop_blowup hHb_tp (D.Rpart_tp ib) hcl_rbb
    let toV : {x : Vb // x ≠ rbb} ⊕ D.Rpart ib → V
      | .inl x => x.1.1
      | .inr m => m.1
    let ofV : V → {x : Vb // x ≠ rbb} ⊕ D.Rpart ib := fun v ↦
      if hv : v ∈ D.Rpart ib then .inr ⟨v, hv⟩
      else .inl ⟨⟨v, fun ⟨hRb, _⟩ ↦ hv hRb⟩, fun h ↦ hv (by
        have heq : v = rb.1 := congrArg Subtype.val h
        exact heq ▸ hrb_in)⟩
    have hleft : Function.LeftInverse ofV toV := by
      rintro (⟨⟨x, hx⟩, hne⟩ | ⟨m, hm⟩)
      · have hxnot : x ∉ D.Rpart ib := fun h ↦ hx ⟨h, fun heq ↦ hne (Subtype.ext heq)⟩
        simp [toV, ofV, hxnot]
      · simp [toV, ofV, hm]
    have hright : Function.RightInverse ofV toV := by
      intro v; by_cases hv : v ∈ D.Rpart ib <;> simp [toV, ofV, hv]
    have hnotF_Rb : ∀ {x y : V}, x ∈ D.Rpart ib → s(x, y) ∉ F := by
      intro x y hx hm
      rw [mem_liftEdit_pair] at hm
      rcases hm with ⟨hxRo, _, hmem⟩
      exact (Finset.mem_filter.mp hmem).2 ⟨x, hxRo⟩ (Sym2.mem_mk_left _ _) hx
    have hnotF_Ro : ∀ {x y : V}, x ∈ Ro → s(x, y) ∉ F := by
      intro x y hx hm
      rw [mem_liftEdit_pair] at hm
      rcases hm with ⟨hxRo, _, _⟩
      exact hxRo hx
    let iso : blowup Hb (G.induce (D.Rpart ib)) rbb ≃g editGraph G F :=
      { toEquiv := ⟨toV, ofV, hleft, hright⟩
        map_rel_iff' := by
          rintro (⟨⟨x, hx⟩, hne⟩ | ⟨m, hm⟩) (⟨⟨y, hy⟩, hne'⟩ | ⟨n, hn⟩)
          · have hxnotRb : x ∉ D.Rpart ib := fun h ↦ hx ⟨h, fun heq ↦ hne (Subtype.ext heq)⟩
            have hynotRb : y ∉ D.Rpart ib := fun h ↦ hy ⟨h, fun heq ↦ hne' (Subtype.ext heq)⟩
            change (editGraph G F).Adj x y ↔ Hb.Adj ⟨x, hx⟩ ⟨y, hy⟩
            by_cases hxRo : x ∈ Ro
            · simp only [Hb, hxRo, ↓reduceDIte, editGraph_adj, hnotF_Ro hxRo, not_false_eq_true,
                iff_true]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
            · by_cases hyRo : y ∈ Ro
              · have hnot : s(x, y) ∉ F := by rw [Sym2.eq_swap]; exact hnotF_Ro hyRo
                simp only [Hb, hxRo, hyRo, ↓reduceDIte, editGraph_adj, hnot, not_false_eq_true,
                  iff_true]
                exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
              · simp only [Hb, hxRo, hyRo, ↓reduceDIte]
                rw [← hHstar_eq]
                change x ≠ y ∧ (G.Adj x y ↔ s(x, y) ∉ F) ↔
                  (⟨x, hxRo⟩ : (Roᶜ : Set V)) ≠ ⟨y, hyRo⟩ ∧
                    (G.Adj x y ↔ s(⟨x, hxRo⟩, ⟨y, hyRo⟩) ∉ Fstar)
                have hiff : s(x, y) ∈ F ↔ s(⟨x, hxRo⟩, ⟨y, hyRo⟩) ∈ Fstar := by
                  rw [mem_liftEdit_pair]
                  constructor
                  · rintro ⟨_, _, hm⟩; exact (Finset.mem_filter.mp hm).1
                  · intro hm
                    refine ⟨hxRo, hyRo, Finset.mem_filter.mpr ⟨hm, fun z hz ↦ ?_⟩⟩
                    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
                have hne_iff : x ≠ y ↔ (⟨x, hxRo⟩ : (Roᶜ : Set V)) ≠ ⟨y, hyRo⟩ := by
                  simp [ne_eq]
                rw [hne_iff, hiff]
          · have hxnotRb : x ∉ D.Rpart ib := fun h ↦ hx ⟨h, fun heq ↦ hne (Subtype.ext heq)⟩
            change (editGraph G F).Adj x n ↔ Hb.Adj ⟨x, hx⟩ rbb
            have hnot : s(x, n) ∉ F := by rw [Sym2.eq_swap]; exact hnotF_Rb hn
            simp only [editGraph_adj, hnot, not_false_eq_true, iff_true]
            have hmod : G.Adj x n ↔ G.Adj x rb.1 := (D.Rpart_mod ib).adj_iff hxnotRb hn hrb_in
            rw [hmod]
            have hHb_rb : Hb.Adj ⟨x, hx⟩ rbb ↔ G.Adj x rb.1 := by
              by_cases hxRo : x ∈ Ro
              · simp [Hb, rbb, hxRo]
              · simp only [Hb, rbb, hxRo, hrb_notRo, ↓reduceDIte]
                rw [Hstar.adj_comm, ← hHstar_eq, adj_editGraph_of_not_affected hrbo_unaff_star]
                exact G.adj_comm _ _
            rw [hHb_rb]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hxnotRb (heq ▸ hn), h⟩⟩
          · have hynotRb : y ∉ D.Rpart ib := fun h ↦ hy ⟨h, fun heq ↦ hne' (Subtype.ext heq)⟩
            change (editGraph G F).Adj m y ↔ Hb.Adj rbb ⟨y, hy⟩
            have hnot : s(m, y) ∉ F := hnotF_Rb hm
            simp only [editGraph_adj, hnot, not_false_eq_true, iff_true]
            have hmod : G.Adj m y ↔ G.Adj rb.1 y := (D.Rpart_mod ib).adj_iff_left hynotRb hm hrb_in
            rw [hmod]
            have hHb_rb : Hb.Adj rbb ⟨y, hy⟩ ↔ G.Adj rb.1 y := by
              by_cases hyRo : y ∈ Ro
              · simp [Hb, rbb, hrb_notRo, hyRo]
              · simp only [Hb, rbb, hrb_notRo, hyRo, ↓reduceDIte]
                rw [← hHstar_eq, adj_editGraph_of_not_affected hrbo_unaff_star]; rfl
            rw [hHb_rb]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hynotRb (heq ▸ hm), h⟩⟩
          · change (editGraph G F).Adj m n ↔ G.Adj m n
            have hnot : s(m, n) ∉ F := hnotF_Rb hm
            simp only [editGraph_adj, hnot, not_false_eq_true, iff_true]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩ }
    exact (Iso.isTriviallyPerfect_iff iso).mp hbp
  refine ⟨F, ⟨?_, ?_, hH_tp⟩, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    intro hd
    exact diffEdges_nonDiag Go Hstar (hFout_sub he') (by
      rw [Sym2.mk_isDiag_iff]; exact Subtype.ext (Sym2.mk_isDiag_iff.mp hd))
  · calc F.card = Fout.card := Finset.card_map _
      _ ≤ Fstar.card := Finset.card_le_card hFout_sub
      _ ≤ Fo.card := hFstar_card
      _ ≤ k := hFo_card
  · intro hdel e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨x, y⟩
    rcases (hFstar_mem x y).mp (hFout_sub he') with
      ⟨_, _, hFo_xy⟩ | ⟨hx, hy, hFo_vy⟩ | ⟨hx, hy, hFo_vx⟩
    · exact hdel (Sym2.map inc s(x, y)) (hFo_sub s(x, y) hFo_xy)
    · have hGvy : Go.Adj vo y := hdel (Sym2.map inc s(vo, y)) (hFo_sub s(vo, y) hFo_vy)
      exact (hCo_mod_Go.adj_iff_left hy hx hvoCo).mpr hGvy
    · have hGvx : Go.Adj vo x := hdel (Sym2.map inc s(vo, x)) (hFo_sub s(vo, x) hFo_vx)
      exact ((hCo_mod_Go.adj_iff_left hx hy hvoCo).mpr hGvx).symm
  · intro hcomp e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨x, y⟩
    rcases (hFstar_mem x y).mp (hFout_sub he') with
      ⟨_, _, hFo_xy⟩ | ⟨hx, hy, hFo_vy⟩ | ⟨hx, hy, hFo_vx⟩
    · exact hcomp (Sym2.map inc s(x, y)) (hFo_sub s(x, y) hFo_xy)
    · have hGvy : ¬ Go.Adj vo y := hcomp (Sym2.map inc s(vo, y)) (hFo_sub s(vo, y) hFo_vy)
      exact fun h ↦ hGvy ((hCo_mod_Go.adj_iff_left hy hx hvoCo).mp h)
    · have hGvx : ¬ Go.Adj vo x := hcomp (Sym2.map inc s(vo, x)) (hFo_sub s(vo, x) hFo_vx)
      exact fun h ↦ hGvx ((hCo_mod_Go.adj_iff_left hx hy hvoCo).mp h.symm)

/-- **Lemma 7** (`lem:teeth`, `rule:teeth`): Rule 5 is safe for editing, deletion, and
completion. -/
theorem lem_teeth {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {C R : Set V} (D : CombDecomp G C R) {pa pb pc : ℕ}
    (hpa : IsRPacking D.Rlist (2 * k + 1) pa)
    (hpc : IsRPacking D.Rlist.reverse (2 * k + 1) pc)
    (hpb : IsRPacking (D.Rlist.take (D.l - pc)).reverse (2 * k + 1) pb)
    (hdisj : pa + pb + pc ≤ D.l) :
    let S : Set V := (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pc - pb), D.Rpart i)ᶜ
    (HasKEditing G k ↔ HasKEditing (G.induce S) k) ∧
    (HasKDeletion G k ↔ HasKDeletion (G.induce S) k) ∧
    (HasKCompletion G k ↔ HasKCompletion (G.induce S) k) := by
  intro S
  refine ⟨⟨fun h ↦ h.induce S, fun ⟨F', hF'⟩ ↦
      let ⟨F, hF, _, _⟩ := rule5_lift D hpa hpc hpb hdisj hF'
      ⟨F, hF⟩⟩,
    ⟨fun h ↦ h.induce S, fun ⟨F', hF', hd⟩ ↦
      let ⟨F, hF, hfd, _⟩ := rule5_lift D hpa hpc hpb hdisj hF'
      ⟨F, hF, hfd hd⟩⟩,
    ⟨fun h ↦ h.induce S, fun ⟨F', hF', hc⟩ ↦
      let ⟨F, hF, _, hfc⟩ := rule5_lift D hpa hpc hpb hdisj hF'
      ⟨F, hF, hfc hc⟩⟩⟩

end Papers.arxiv_2306_16899

end
