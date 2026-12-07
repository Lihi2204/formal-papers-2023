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

public import Papers.arxiv_2306_16899.PolyCombs

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Completeness of Triple-Enumerated Comb Reconstruction

This module proves `combCandidate_complete`: for any comb decomposition `D` of `G[vs]` with
`D.l ≥ 3`, picking representatives `x0 ∈ D.Cpart 0`, `x1 ∈ D.Cpart 1`, `xlast ∈ D.Cpart (D.l - 1)`
makes `(combCparts, combRparts, combVp, combVf)` pass `isValidComb` with exact shaft parts
`C_0..C_{l-1}`, exact teeth `R_0..R_{l-2}`, and a superset final tooth `R_{l-1}^* ⊇ D.Rpart (l-1)`.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph Cslib.Complexity

attribute [local instance] fintypeMemList

/-- Completeness of `combCparts`, `combRparts`, `combVp`, `combVf`: for ANY comb decomposition `D`
of `G[vs]` with `D.l ≥ 3`, picking representatives `x0 ∈ D.Cpart 0`, `x1 ∈ D.Cpart 1`,
`xlast ∈ D.Cpart (D.l - 1)` reconstructs a valid comb with identical shaft parts `C_0..C_{l-1}`,
identical teeth `R_0..R_{l-2}`, and a superset final tooth `R_{l-1}^* ⊇ D.Rpart (D.l - 1)`. -/
theorem combCandidate_complete (G : Cslib.Complexity.Graph) {vs : List ℕ} (hnd : vs.Nodup)
    {C R : Set {v : ℕ // v ∈ vs}} (D : CombDecomp (inducedVerts G vs) C R) (hl3 : 3 ≤ D.l) :
    ∃ x0 ∈ vs, ∃ x1 ∈ vs, ∃ xlast ∈ vs,
      let Cparts := combCparts G vs x0 x1 xlast
      let Rparts := combRparts G vs x0 x1 xlast
      let Vp := combVp G vs x0 x1
      let Vf := combVf G vs x0 x1 xlast
      isValidComb G vs Cparts Rparts Vp Vf = true ∧
      Cparts.length = D.l ∧
      Rparts.length = D.l ∧
      Cparts.map List.length = D.Clist.map Finset.card ∧
      (∀ i : Fin D.l, i.val < D.l - 1 →
        (Rparts.getD i.val []).length = (D.Rpart i).ncard) ∧
      (D.Rpart ⟨D.l - 1, by omega⟩).ncard ≤
        (Rparts.getD (D.l - 1) []).length := by
  classical
  have hCne : ∀ i : Fin D.l, (D.Cpart i).Nonempty := fun i ↦ (D.Cpart_crit i).1
  obtain ⟨x0, hx0⟩ := hCne ⟨0, by omega⟩
  obtain ⟨x1, hx1⟩ := hCne ⟨1, by omega⟩
  obtain ⟨xlast, hxlast⟩ := hCne ⟨D.l - 1, by omega⟩
  refine ⟨x0.1, x0.2, x1.1, x1.2, xlast.1, xlast.2, ?_⟩
  have hNbr_C : ∀ (i : Fin D.l) (c : {v : ℕ // v ∈ vs}), c ∈ D.Cpart i →
      ∀ w : {v : ℕ // v ∈ vs},
        w.1 ∈ closedNbr G vs c.1 ↔
          w ∈ D.Vp ∨ w ∈ D.Vf ∨ w ∈ C ∨ ∃ j : Fin D.l, i ≤ j ∧ w ∈ D.Rpart j := by
    intro i c hc w
    have hcC : c ∈ C := D.C_eq ▸ Set.mem_iUnion.mpr ⟨i, hc⟩
    simp only [mem_closedNbr, w.2, true_and]
    constructor
    · rintro (heq | hadj)
      · have : w = c := Subtype.ext heq; exact Or.inr (Or.inr (Or.inl (this ▸ hcC)))
      · by_cases hwCR : w ∈ C ∪ R
        · rcases hwCR with hwC | hwR
          · exact Or.inr (Or.inr (Or.inl hwC))
          · rw [D.R_eq] at hwR; rcases Set.mem_iUnion.mp hwR with ⟨j, hwj⟩
            exact Or.inr (Or.inr (Or.inr ⟨j, (D.adj_C_R i c hc j w hwj).mp hadj, hwj⟩))
        · have hmem : w ∈ {z | z ∉ C ∪ R ∧ (inducedVerts G vs).Adj c z} := ⟨hwCR, hadj⟩
          rw [D.ext_C c hcC] at hmem
          rcases hmem with hVp | hVf
          · exact Or.inl hVp
          · exact Or.inr (Or.inl hVf)
    · rintro (hVp | hVf | hwC | ⟨j, hij, hwj⟩)
      · have hmem : w ∈ D.Vp ∪ D.Vf := Or.inl hVp
        rw [← D.ext_C c hcC] at hmem; exact Or.inr hmem.2
      · have hmem : w ∈ D.Vp ∪ D.Vf := Or.inr hVf
        rw [← D.ext_C c hcC] at hmem; exact Or.inr hmem.2
      · by_cases heq : w = c
        · exact Or.inl (congrArg Subtype.val heq)
        · exact Or.inr (D.C_clique hcC hwC (Ne.symm heq))
      · exact Or.inr ((D.adj_C_R i c hc j w hwj).mpr hij)
  have hcrit_C : ∀ (i : Fin D.l) (c : {v : ℕ // v ∈ vs}), c ∈ D.Cpart i →
      ∀ w : {v : ℕ // v ∈ vs}, w.1 ∈ critClique G vs c.1 ↔ w ∈ D.Cpart i := by
    intro i c hc w
    rw [mem_critClique_iff G c.2]
    obtain ⟨u, hu_eq⟩ := isCriticalClique_iff_exists_eq.mp (D.Cpart_crit i)
    have hcu : TrueTwinEq (inducedVerts G vs) u c := by rwa [hu_eq] at hc
    constructor
    · rintro ⟨_, hcw⟩; rw [hu_eq]; exact hcu.trans hcw
    · intro hw
      have huw : TrueTwinEq (inducedVerts G vs) u w := by rwa [hu_eq] at hw
      exact ⟨w.2, hcu.symm.trans huw⟩
  let N0 := closedNbr G vs x0.1
  let N1 := closedNbr G vs x1.1
  let Nlast := closedNbr G vs xlast.1
  let C0 := critClique G vs x0.1
  let R0 := N0.filter fun w => !N1.contains w
  have hR0_iff : ∀ w : {v : ℕ // v ∈ vs}, w.1 ∈ R0 ↔ w ∈ D.Rpart ⟨0, by omega⟩ := by
    intro w
    simp only [R0, N0, N1, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem, hNbr_C ⟨0, by omega⟩ x0 hx0 w, hNbr_C ⟨1, by omega⟩ x1 hx1 w]
    constructor
    · rintro ⟨h1 | h2 | h3 | ⟨j, _, hwj⟩, hnot⟩
      · exact (hnot (Or.inl h1)).elim
      · exact (hnot (Or.inr (Or.inl h2))).elim
      · exact (hnot (Or.inr (Or.inr (Or.inl h3)))).elim
      · by_cases hj0 : j.val = 0
        · exact (Fin.ext hj0 : j = ⟨0, by omega⟩) ▸ hwj
        · exact (hnot (Or.inr (Or.inr (Or.inr ⟨j, Fin.le_def.mpr (by dsimp only; omega),
            hwj⟩)))).elim
    · intro hw0
      refine ⟨Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, le_rfl, hw0⟩)), ?_⟩
      have hwR : w ∈ R := D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hw0⟩
      rintro (hVp | hVf | hwC | ⟨j, hj1, hwj⟩)
      · exact Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inr hwR)
      · exact Set.disjoint_left.mp D.disj_Vf_CR hVf (Or.inr hwR)
      · exact Set.disjoint_left.mp D.disj_CR hwC hwR
      · have hne : (⟨0, by omega⟩ : Fin D.l) ≠ j := fun h ↦ by
          have : (0 : ℕ) = j.val := congrArg Fin.val h
          have : 1 ≤ j.val := hj1; omega
        exact Set.disjoint_left.mp (D.Rpart_disj hne) hw0 hwj
  let Ctail := vs.filter fun v =>
    Nlast.all (fun w => decide (w = v) || G.adjBool v w) &&
    (closedNbr G vs v).all (fun w => N0.contains w) &&
    decide ((closedNbr G vs v).length < N0.length) &&
    R0.all (fun r => decide (v ≠ r) && !G.adjBool v r)
  let Call := vs.filter fun v => C0.contains v || Ctail.contains v
  have hCall_iff : ∀ w : {v : ℕ // v ∈ vs}, w.1 ∈ Call ↔ w ∈ C := by
    intro w
    simp only [Call, C0, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem, w.2, true_and,
      hcrit_C ⟨0, by omega⟩ x0 hx0 w]
    constructor
    · rintro (hw0 | hwt)
      · exact D.C_eq ▸ Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hw0⟩
      · simp only [Ctail, List.mem_filter, Bool.and_eq_true, List.all_eq_true,
          Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff,
          List.contains_iff_mem, Bool.not_eq_true', Graph.adjBool_eq_false_iff] at hwt
        obtain ⟨_, ⟨⟨⟨hNlast_sub, _⟩, _⟩, hno_R0⟩⟩ := hwt
        by_contra hwC
        by_cases hwR : w ∈ R
        · rw [D.R_eq] at hwR; rcases Set.mem_iUnion.mp hwR with ⟨j, hwj⟩
          by_cases hjlast : j.val = D.l - 1
          · have htwin : TrueTwinEq (inducedVerts G vs) xlast w := by
              ext z
              simp only [mem_closedNeighborSet, inducedVerts_adj]
              constructor
              · intro hz
                have hzN : z.1 ∈ Nlast := by
                  simp only [Nlast, mem_closedNbr]
                  exact ⟨z.2, hz.imp (congrArg Subtype.val) id⟩
                rcases hNlast_sub z.1 hzN with heq | hadj
                · exact Or.inl (Subtype.ext heq)
                · exact Or.inr hadj
              · rintro (hzw | hadj)
                · have hxlast_adj : (inducedVerts G vs).Adj xlast w :=
                    (D.adj_C_R ⟨D.l - 1, by omega⟩ xlast hxlast j w hwj).mpr
                      (Fin.le_def.mpr (by dsimp only; omega))
                  rw [hzw]; exact Or.inr hxlast_adj
                · have hzN : z.1 ∈ Nlast := by
                    rw [hNbr_C ⟨D.l - 1, by omega⟩ xlast hxlast z]
                    by_cases hzCR : z ∈ C ∪ R
                    · rcases hzCR with hzC | hzR
                      · exact Or.inr (Or.inr (Or.inl hzC))
                      · rw [D.R_eq] at hzR; rcases Set.mem_iUnion.mp hzR with ⟨j', hzj'⟩
                        by_cases heq_j : j = j'
                        · exact Or.inr (Or.inr (Or.inr ⟨j', Fin.le_def.mpr (by
                            dsimp only; rw [← heq_j]; omega), hzj'⟩))
                        · exact (D.Rpart_nonadj heq_j w hwj z hzj' hadj).elim
                    · have hmem : z ∈ {u | u ∉ C ∪ R ∧ (inducedVerts G vs).Adj w u} :=
                        ⟨hzCR, hadj⟩
                      rw [D.ext_R w (D.R_eq ▸ Set.mem_iUnion.mpr ⟨j, hwj⟩)] at hmem
                      exact Or.inl hmem
                  simp only [Nlast, mem_closedNbr] at hzN
                  exact hzN.2.imp Subtype.ext id
            have hw_clast : w ∈ D.Cpart ⟨D.l - 1, by omega⟩ :=
              (hcrit_C ⟨D.l - 1, by omega⟩ xlast hxlast w).mp
                ((mem_critClique_iff G xlast.2).mpr ⟨w.2, htwin⟩)
            have hwC' : w ∈ C := by
              rw [D.C_eq]; exact Set.mem_iUnion.mpr ⟨⟨D.l - 1, by omega⟩, hw_clast⟩
            have hwR' : w ∈ R := by
              rw [D.R_eq]; exact Set.mem_iUnion.mpr ⟨j, hwj⟩
            exact Set.disjoint_left.mp D.disj_CR hwC' hwR'
          · obtain ⟨rlast, hrlast⟩ := D.Rpart_nonempty ⟨D.l - 1, by omega⟩
            have hrlastN : rlast.1 ∈ Nlast :=
              (hNbr_C ⟨D.l - 1, by omega⟩ xlast hxlast rlast).mpr
                (Or.inr (Or.inr (Or.inr ⟨⟨D.l - 1, by omega⟩, le_rfl, hrlast⟩)))
            rcases hNlast_sub rlast.1 hrlastN with heq | hadj
            · exact Set.disjoint_left.mp (D.Rpart_disj (fun h ↦ hjlast (congrArg Fin.val h)))
                hwj (Subtype.ext heq ▸ hrlast)
            · exact D.Rpart_nonadj (fun h ↦ hjlast (congrArg Fin.val h)) w hwj rlast hrlast hadj
        · have hwCR : w ∉ C ∪ R := fun h ↦ h.elim hwC hwR
          have hxlastN : xlast.1 ∈ Nlast := by simp [Nlast, mem_closedNbr, xlast.2]
          rcases hNlast_sub xlast.1 hxlastN with heq | hadj
          · exact hwC (Subtype.ext heq ▸ D.C_eq ▸
              Set.mem_iUnion.mpr ⟨⟨D.l - 1, by omega⟩, hxlast⟩)
          · have hmem : w ∈ {u | u ∉ C ∪ R ∧ (inducedVerts G vs).Adj xlast u} :=
              ⟨hwCR, hadj.symm⟩
            rw [D.ext_C xlast (D.C_eq ▸ Set.mem_iUnion.mpr ⟨⟨D.l - 1, by omega⟩, hxlast⟩)] at hmem
            rcases hmem with hVp | hVf
            · obtain ⟨r0, hr0⟩ := D.Rpart_nonempty ⟨0, by omega⟩
              have hr0_R0 : r0.1 ∈ R0 := (hR0_iff r0).mpr hr0
              have hadj_r0 : (inducedVerts G vs).Adj r0 w := by
                have h1 : w ∈ D.Vp := hVp
                rw [← D.ext_R r0 (D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hr0⟩)] at h1
                exact h1.2
              exact (hno_R0 r0.1 hr0_R0).2 hadj_r0.symm
            · obtain ⟨rlast, hrlast⟩ := D.Rpart_nonempty ⟨D.l - 1, by omega⟩
              have hrlastN : rlast.1 ∈ Nlast :=
                (hNbr_C ⟨D.l - 1, by omega⟩ xlast hxlast rlast).mpr
                  (Or.inr (Or.inr (Or.inr ⟨⟨D.l - 1, by omega⟩, le_rfl, hrlast⟩)))
              rcases hNlast_sub rlast.1 hrlastN with heq | hadj'
              · exact hwR (Subtype.ext heq ▸ D.R_eq ▸
                  Set.mem_iUnion.mpr ⟨⟨D.l - 1, by omega⟩, hrlast⟩)
              · have h1 : w ∈ {u | u ∉ C ∪ R ∧ (inducedVerts G vs).Adj rlast u} :=
                  ⟨hwCR, hadj'.symm⟩
                rw [D.ext_R rlast
                  (D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨D.l - 1, by omega⟩, hrlast⟩)] at h1
                exact Set.disjoint_left.mp D.disj_Vp_Vf h1 hVf
    · intro hwC
      rw [D.C_eq] at hwC; rcases Set.mem_iUnion.mp hwC with ⟨i, hwi⟩
      by_cases hi0 : i.val = 0
      · exact Or.inl ((Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ hwi)
      · right
        simp only [Ctail, List.mem_filter, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, Graph.adjBool_eq_true_iff, List.contains_iff_mem,
          Bool.not_eq_true', Graph.adjBool_eq_false_iff]
        refine ⟨w.2, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · intro z hzN
          have hzvs : z ∈ vs := List.filter_sublist.subset hzN
          have h1 := (hNbr_C ⟨D.l - 1, by omega⟩ xlast hxlast ⟨z, hzvs⟩).mp hzN
          have h2 : z ∈ closedNbr G vs w.1 := (hNbr_C i w hwi ⟨z, hzvs⟩).mpr (by
            rcases h1 with h | h | h | ⟨j, hj, hwj⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr ⟨j, Fin.le_def.mpr (by
                have : D.l - 1 ≤ j.val := hj; omega), hwj⟩)))
          exact (mem_closedNbr.mp h2).2
        · intro z hzN
          have hzvs : z ∈ vs := List.filter_sublist.subset hzN
          have h1 := (hNbr_C i w hwi ⟨z, hzvs⟩).mp hzN
          exact (hNbr_C ⟨0, by omega⟩ x0 hx0 ⟨z, hzvs⟩).mpr (by
            rcases h1 with h | h | h | ⟨j, _, hwj⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr ⟨j, Fin.le_def.mpr (Nat.zero_le _), hwj⟩)))
        · obtain ⟨r0, hr0⟩ := D.Rpart_nonempty ⟨0, by omega⟩
          have hr0_N0 : r0.1 ∈ N0 := (hNbr_C ⟨0, by omega⟩ x0 hx0 r0).mpr
            (Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, le_rfl, hr0⟩)))
          have hr0_not : r0.1 ∉ closedNbr G vs w.1 := by
            rw [hNbr_C i w hwi r0]
            have hr0R : r0 ∈ R := D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hr0⟩
            rintro (hVp | hVf | hC' | ⟨j, hij, hj⟩)
            · exact Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inr hr0R)
            · exact Set.disjoint_left.mp D.disj_Vf_CR hVf (Or.inr hr0R)
            · exact Set.disjoint_left.mp D.disj_CR hC' hr0R
            · have hne : (⟨0, by omega⟩ : Fin D.l) ≠ j := fun h ↦ by
                have : (0 : ℕ) = j.val := congrArg Fin.val h
                have : i.val ≤ j.val := hij; omega
              exact Set.disjoint_left.mp (D.Rpart_disj hne) hr0 hj
          have hsub : (closedNbr G vs w.1).toFinset ⊂ N0.toFinset := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz ↦ List.mem_toFinset.mpr ?_, fun heq ↦ hr0_not ?_⟩
            · have hz' := List.mem_toFinset.mp hz
              have hzvs : z ∈ vs := List.filter_sublist.subset hz'
              have h1 := (hNbr_C i w hwi ⟨z, hzvs⟩).mp hz'
              exact (hNbr_C ⟨0, by omega⟩ x0 hx0 ⟨z, hzvs⟩).mpr (by
                rcases h1 with h | h | h | ⟨j, _, hwj⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr ⟨j, Fin.le_def.mpr (Nat.zero_le _), hwj⟩)))
            · have : r0.1 ∈ N0.toFinset := List.mem_toFinset.mpr hr0_N0
              rw [← heq] at this; exact List.mem_toFinset.mp this
          have hlt := Finset.card_lt_card hsub
          have h1 : (closedNbr G vs w.1).toFinset.card = (closedNbr G vs w.1).length :=
            List.toFinset_card_of_nodup (hnd.sublist List.filter_sublist)
          have h2 : N0.toFinset.card = N0.length :=
            List.toFinset_card_of_nodup (hnd.sublist List.filter_sublist)
          omega
        · intro r hr
          have hrvs : r ∈ vs := List.filter_sublist.subset (List.filter_sublist.subset hr)
          have hr0 : (⟨r, hrvs⟩ : {v // v ∈ vs}) ∈ D.Rpart ⟨0, by omega⟩ :=
            (hR0_iff ⟨r, hrvs⟩).mp hr
          have hwC' : w ∈ C := by rw [D.C_eq]; exact Set.mem_iUnion.mpr ⟨i, hwi⟩
          have hrR' : (⟨r, hrvs⟩ : {v // v ∈ vs}) ∈ R := by
            rw [D.R_eq]; exact Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hr0⟩
          refine ⟨fun heq ↦ Set.disjoint_left.mp D.disj_CR hwC'
              ((Subtype.ext heq : w = ⟨r, hrvs⟩) ▸ hrR'), fun hadj ↦ ?_⟩
          have hij := (D.adj_C_R i w hwi ⟨0, by omega⟩ ⟨r, hrvs⟩ hr0).mp hadj
          have : i.val ≤ 0 := hij; omega
  let reps := Call.filter fun u => decide ((critClique G vs u).headD 0 = u)
  let creps := (List.range (vs.length + 1)).reverse.flatMap fun d =>
    reps.filter fun u => decide ((closedNbr G vs u).length = d)
  let Cparts := combCparts G vs x0.1 x1.1 xlast.1
  have hCparts_def : Cparts = creps.map (critClique G vs) := rfl
  have hrep_ex : ∀ i : Fin D.l, ∃ u : {v : ℕ // v ∈ vs}, u ∈ D.Cpart i ∧ u.1 ∈ reps := by
    intro i
    obtain ⟨c, hc⟩ := hCne i
    have hne : critClique G vs c.1 ≠ [] := fun h ↦ by
      have hc_in : c.1 ∈ critClique G vs c.1 := (hcrit_C i c hc c).mpr hc
      rw [h] at hc_in; cases hc_in
    let u := (critClique G vs c.1).headD 0
    have hu_in : u ∈ critClique G vs c.1 := by
      cases hcl : critClique G vs c.1 with
      | nil => exact (hne hcl).elim
      | cons a t =>
        simp only [u, hcl, List.headD_cons]
        exact List.mem_cons_self
    have huvs : u ∈ vs := (critClique_sublist G vs c.1).subset hu_in
    have huCi : (⟨u, huvs⟩ : {v // v ∈ vs}) ∈ D.Cpart i := (hcrit_C i c hc ⟨u, huvs⟩).mp hu_in
    have hcl_eq : critClique G vs u = critClique G vs c.1 :=
      eq_of_sublist_nodup hnd (critClique_sublist G vs u) (critClique_sublist G vs c.1) fun z ↦ by
        by_cases hz : z ∈ vs
        · rw [hcrit_C i ⟨u, huvs⟩ huCi ⟨z, hz⟩, hcrit_C i c hc ⟨z, hz⟩]
        · exact iff_of_false (fun h ↦ hz ((critClique_sublist G vs u).subset h))
            (fun h ↦ hz ((critClique_sublist G vs c.1).subset h))
    refine ⟨⟨u, huvs⟩, huCi, ?_⟩
    simp only [reps, List.mem_filter, decide_eq_true_eq]
    exact ⟨(hCall_iff ⟨u, huvs⟩).mpr (D.C_eq ▸ Set.mem_iUnion.mpr ⟨i, huCi⟩), by rw [hcl_eq]⟩
  let repOf (i : Fin D.l) : {v : ℕ // v ∈ vs} := Classical.choose (hrep_ex i)
  have hrepOf : ∀ i : Fin D.l, repOf i ∈ D.Cpart i ∧ (repOf i).1 ∈ reps :=
    fun i ↦ Classical.choose_spec (hrep_ex i)
  have hrep_uniq : ∀ (i : Fin D.l) (u : {v : ℕ // v ∈ vs}),
      u ∈ D.Cpart i → u.1 ∈ reps → u = repOf i := by
    intro i u hu hurep
    have hcl_eq : critClique G vs u.1 = critClique G vs (repOf i).1 :=
      eq_of_sublist_nodup hnd (critClique_sublist G vs u.1) (critClique_sublist G vs (repOf i).1)
        fun z ↦ by
          by_cases hz : z ∈ vs
          · rw [hcrit_C i u hu ⟨z, hz⟩, hcrit_C i (repOf i) (hrepOf i).1 ⟨z, hz⟩]
          · exact iff_of_false (fun h ↦ hz ((critClique_sublist G vs u.1).subset h))
              (fun h ↦ hz ((critClique_sublist G vs (repOf i).1).subset h))
    have h1 : (critClique G vs u.1).headD 0 = u.1 := by
      simpa [reps] using (List.mem_filter.mp hurep).2
    have h2 : (critClique G vs (repOf i).1).headD 0 = (repOf i).1 := by
      simpa [reps] using (List.mem_filter.mp (hrepOf i).2).2
    exact Subtype.ext (by rw [← h1, hcl_eq, h2])
  have hdeg_gt : ∀ {i j : Fin D.l}, i < j →
      (closedNbr G vs (repOf j).1).length < (closedNbr G vs (repOf i).1).length := by
    intro i j hij
    obtain ⟨ri, hri⟩ := D.Rpart_nonempty i
    have hri_in : ri.1 ∈ closedNbr G vs (repOf i).1 :=
      (hNbr_C i (repOf i) (hrepOf i).1 ri).mpr (Or.inr (Or.inr (Or.inr ⟨i, le_rfl, hri⟩)))
    have hri_not : ri.1 ∉ closedNbr G vs (repOf j).1 := by
      rw [hNbr_C j (repOf j) (hrepOf j).1 ri]
      have hriR : ri ∈ R := D.R_eq ▸ Set.mem_iUnion.mpr ⟨i, hri⟩
      rintro (hVp | hVf | hC' | ⟨j', hjj', hj'⟩)
      · exact Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inr hriR)
      · exact Set.disjoint_left.mp D.disj_Vf_CR hVf (Or.inr hriR)
      · exact Set.disjoint_left.mp D.disj_CR hC' hriR
      · have hne : i ≠ j' := fun h ↦ by
          have : i.val = j'.val := congrArg Fin.val h
          have : j.val ≤ j'.val := hjj'; have : i.val < j.val := hij; omega
        exact Set.disjoint_left.mp (D.Rpart_disj hne) hri hj'
    have hsub : (closedNbr G vs (repOf j).1).toFinset ⊂ (closedNbr G vs (repOf i).1).toFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz ↦ List.mem_toFinset.mpr ?_, fun heq ↦ hri_not ?_⟩
      · have hz' := List.mem_toFinset.mp hz
        have hzvs : z ∈ vs := List.filter_sublist.subset hz'
        have h1 := (hNbr_C j (repOf j) (hrepOf j).1 ⟨z, hzvs⟩).mp hz'
        exact (hNbr_C i (repOf i) (hrepOf i).1 ⟨z, hzvs⟩).mpr (by
          rcases h1 with h | h | h | ⟨j', hjj', hj'⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr ⟨j', le_trans (le_of_lt hij) hjj', hj'⟩)))
      · have : ri.1 ∈ (closedNbr G vs (repOf i).1).toFinset := List.mem_toFinset.mpr hri_in
        rw [← heq] at this; exact List.mem_toFinset.mp this
    have hlt := Finset.card_lt_card hsub
    have hnd_nbr : ∀ u, (closedNbr G vs u).Nodup := fun u ↦ hnd.sublist List.filter_sublist
    rwa [List.toFinset_card_of_nodup (hnd_nbr _), List.toFinset_card_of_nodup (hnd_nbr _)] at hlt
  have hcreps_eq : creps = (List.finRange D.l).map fun i ↦ (repOf i).1 := by
    have hmem_creps : ∀ u : ℕ, u ∈ creps ↔ ∃ i : Fin D.l, (repOf i).1 = u := by
      intro u
      simp only [creps, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨d, _, hurep, _⟩
        have huvs : u ∈ vs := List.filter_sublist.subset (List.filter_sublist.subset hurep)
        have huC : (⟨u, huvs⟩ : {v // v ∈ vs}) ∈ C :=
          (hCall_iff ⟨u, huvs⟩).mp (List.filter_sublist.subset hurep)
        rw [D.C_eq] at huC; rcases Set.mem_iUnion.mp huC with ⟨i, hui⟩
        exact ⟨i, congrArg Subtype.val (hrep_uniq i ⟨u, huvs⟩ hui hurep).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨(closedNbr G vs (repOf i).1).length,
          Nat.lt_succ_of_le List.filter_sublist.length_le, (hrepOf i).2, rfl⟩
    have hnd_creps : creps.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun d _ ↦ (hnd.sublist (List.filter_sublist.trans
        (List.filter_sublist.trans List.filter_sublist))), ?_⟩
      refine (List.nodup_reverse.mpr List.nodup_range).imp fun {d₁ d₂} hne ↦ ?_
      intro u hu₁ hu₂
      simp only [List.mem_filter, decide_eq_true_eq] at hu₁ hu₂
      exact hne (hu₁.2.symm.trans hu₂.2)
    have hpw_creps : creps.Pairwise fun a b ↦
        (closedNbr G vs b).length < (closedNbr G vs a).length := by
      have hge : creps.Pairwise fun a b ↦
          (closedNbr G vs b).length ≤ (closedNbr G vs a).length := by
        rw [List.pairwise_flatMap]
        refine ⟨fun d _ ↦ ?_, ?_⟩
        · exact List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ by
            have h1 := (List.mem_filter.mp (List.getElem_mem hi)).2
            have h2 := (List.mem_filter.mp (List.getElem_mem hj)).2
            simp only [decide_eq_true_eq] at h1 h2; omega
        · have hrev : (List.range (vs.length + 1)).reverse.Pairwise (· > ·) := by
            rw [List.pairwise_reverse]; exact List.pairwise_lt_range
          refine hrev.imp fun {d₁ d₂} hgt a ha b hb ↦ ?_
          have h1 := (List.mem_filter.mp ha).2; have h2 := (List.mem_filter.mp hb).2
          simp only [decide_eq_true_eq] at h1 h2; omega
      have hnd_pw : creps.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp hnd_creps
      rw [List.pairwise_iff_getElem] at hge hnd_pw ⊢
      intro p q hp hq hpq
      have hle := hge p q hp hq hpq
      have hne := hnd_pw p q hp hq hpq
      obtain ⟨i, hi⟩ := (hmem_creps creps[p]).mp (List.getElem_mem hp)
      obtain ⟨j, hj⟩ := (hmem_creps creps[q]).mp (List.getElem_mem hq)
      have hij : i ≠ j := fun h ↦ hne (by rw [← hi, ← hj, h])
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [← hi, ← hj] at hle ⊢; exact hdeg_gt hlt
      · rw [← hi, ← hj] at hle; have := hdeg_gt hgt; omega
    have hpw_map : ((List.finRange D.l).map fun i ↦ (repOf i).1).Pairwise fun a b ↦
        (closedNbr G vs b).length < (closedNbr G vs a).length := by
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro p q hp hq hpq
      simp only [List.getElem_finRange]
      exact hdeg_gt (Fin.lt_def.mpr hpq)
    have hperm : creps.Perm ((List.finRange D.l).map fun i ↦ (repOf i).1) := by
      refine (List.perm_ext_iff_of_nodup hnd_creps ?_).mpr fun u ↦ ?_
      · rw [List.nodup_map_iff_inj_on (List.nodup_finRange D.l)]
        intro i _ j _ heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hdeg_gt hlt; rw [heq] at this; omega
        · have := hdeg_gt hgt; rw [heq] at this; omega
      · simp [hmem_creps]
    exact hperm.eq_of_pairwise (fun {a b} _ _ h1 h2 ↦ by omega) hpw_creps hpw_map
  have hClen : Cparts.length = D.l := by simp [Cparts, hCparts_def, hcreps_eq]
  have hClen' : (combCparts G vs x0.1 x1.1 xlast.1).length = D.l := hClen
  have hCpart_iff : ∀ (i : Fin D.l) (w : {v : ℕ // v ∈ vs}),
      w.1 ∈ Cparts.getD i.val [] ↔ w ∈ D.Cpart i := by
    intro i w
    have hi : i.val < Cparts.length := hClen.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    simp only [Cparts, hCparts_def, hcreps_eq, List.getElem_map, List.getElem_finRange]
    exact hcrit_C i (repOf i) (hrepOf i).1 w
  have hChead : ∀ i : Fin D.l, (Cparts.getD i.val []).headD 0 = (repOf i).1 := by
    intro i
    have hi : i.val < Cparts.length := hClen.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    simp only [Cparts, hCparts_def, hcreps_eq, List.getElem_map, List.getElem_finRange]
    simpa [reps] using (List.mem_filter.mp (hrepOf i).2).2
  let Vp := combVp G vs x0.1 x1.1
  have hVp_iff : ∀ w : {v : ℕ // v ∈ vs}, w.1 ∈ Vp ↔ w ∈ D.Vp := by
    intro w
    obtain ⟨r0_ex, hr0_ex⟩ := D.Rpart_nonempty ⟨0, by omega⟩
    have hR0_ne : R0 ≠ [] := fun h ↦ by
      have h1 := (hR0_iff r0_ex).mpr hr0_ex; rw [h] at h1; cases h1
    let r0 := R0.headD 0
    have hr0_in : r0 ∈ R0 := by
      cases h : R0 with
      | nil => exact (hR0_ne h).elim
      | cons a t => simp only [r0, h, List.headD_cons]; exact List.mem_cons_self
    have hr0_vs : r0 ∈ vs := List.filter_sublist.subset (List.filter_sublist.subset hr0_in)
    have hr0_D : (⟨r0, hr0_vs⟩ : {v // v ∈ vs}) ∈ D.Rpart ⟨0, by omega⟩ :=
      (hR0_iff ⟨r0, hr0_vs⟩).mp hr0_in
    have hVp_eq : Vp = vs.filter fun z => G.adjBool r0 z && !C0.contains z && !R0.contains z := rfl
    rw [hVp_eq]
    simp only [List.mem_filter, Bool.and_eq_true, Graph.adjBool_eq_true_iff,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem, w.2, true_and,
      C0, hcrit_C ⟨0, by omega⟩ x0 hx0 w, hR0_iff w]
    constructor
    · rintro ⟨⟨hadj, hwC0⟩, hwR0⟩
      have hwCR : w ∉ C ∪ R := by
        rintro (hwC | hwR)
        · rw [D.C_eq] at hwC; rcases Set.mem_iUnion.mp hwC with ⟨i, hwi⟩
          have hi0 := (D.adj_C_R i w hwi ⟨0, by omega⟩ ⟨r0, hr0_vs⟩ hr0_D).mp hadj.symm
          exact hwC0 ((Fin.ext (Nat.eq_zero_of_le_zero hi0) : i = ⟨0, by omega⟩) ▸ hwi)
        · rw [D.R_eq] at hwR; rcases Set.mem_iUnion.mp hwR with ⟨j, hwj⟩
          by_cases hj0 : j.val = 0
          · exact hwR0 ((Fin.ext hj0 : j = ⟨0, by omega⟩) ▸ hwj)
          · exact D.Rpart_nonadj (fun h ↦ hj0 (congrArg Fin.val h).symm)
              ⟨r0, hr0_vs⟩ hr0_D w hwj hadj
      have h1 : w ∈ {u | u ∉ C ∪ R ∧ (inducedVerts G vs).Adj ⟨r0, hr0_vs⟩ u} := ⟨hwCR, hadj⟩
      rwa [D.ext_R ⟨r0, hr0_vs⟩ (D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hr0_D⟩)] at h1
    · intro hwVp
      have h1 : w ∈ D.Vp := hwVp
      rw [← D.ext_R ⟨r0, hr0_vs⟩ (D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hr0_D⟩)] at h1
      refine ⟨⟨h1.2, fun h ↦ h1.1 (Or.inl (D.C_eq ▸ Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, h⟩))⟩,
        fun h ↦ h1.1 (Or.inr (D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, h⟩))⟩
  let Rparts := combRparts G vs x0.1 x1.1 xlast.1
  let Vf := combVf G vs x0.1 x1.1 xlast.1
  have hRlen : Rparts.length = D.l := by
    rw [show Rparts = combRparts G vs x0.1 x1.1 xlast.1 from rfl, length_combRparts, hClen']
    omega
  have hRinit_iff : ∀ (i : Fin D.l), i.val < D.l - 1 → ∀ w : {v : ℕ // v ∈ vs},
      w.1 ∈ Rparts.getD i.val [] ↔ w ∈ D.Rpart i := by
    intro i hi w
    rw [show Rparts = combRparts G vs x0.1 x1.1 xlast.1 from rfl,
      getD_combRparts_of_lt G vs x0.1 x1.1 xlast.1 i.val (by rw [hClen']; omega)]
    dsimp only
    have hci : ((combCparts G vs x0.1 x1.1 xlast.1).getD i.val []).headD 0 = (repOf i).1 :=
      hChead i
    have hcnext : ((combCparts G vs x0.1 x1.1 xlast.1).getD (i.val + 1) []).headD 0 =
        (repOf ⟨i.val + 1, by omega⟩).1 := hChead ⟨i.val + 1, by omega⟩
    rw [hci, hcnext]
    simp only [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem, hNbr_C i (repOf i) (hrepOf i).1 w,
      hNbr_C ⟨i.val + 1, by omega⟩ (repOf ⟨i.val + 1, by omega⟩)
        (hrepOf ⟨i.val + 1, by omega⟩).1 w]
    constructor
    · rintro ⟨h1 | h2 | h3 | ⟨j, hij, hwj⟩, hnot⟩
      · exact (hnot (Or.inl h1)).elim
      · exact (hnot (Or.inr (Or.inl h2))).elim
      · exact (hnot (Or.inr (Or.inr (Or.inl h3)))).elim
      · by_cases heq : i = j
        · exact heq ▸ hwj
        · exact (hnot (Or.inr (Or.inr (Or.inr ⟨j, Fin.le_def.mpr (by
            have : i.val ≤ j.val := hij; have : i.val ≠ j.val := fun h ↦ heq (Fin.ext h)
            dsimp only; omega),
            hwj⟩)))).elim
    · intro hwi
      refine ⟨Or.inr (Or.inr (Or.inr ⟨i, le_rfl, hwi⟩)), ?_⟩
      have hwR : w ∈ R := D.R_eq ▸ Set.mem_iUnion.mpr ⟨i, hwi⟩
      rintro (hVp | hVf | hwC | ⟨j, hj, hwj⟩)
      · exact Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inr hwR)
      · exact Set.disjoint_left.mp D.disj_Vf_CR hVf (Or.inr hwR)
      · exact Set.disjoint_left.mp D.disj_CR hwC hwR
      · have hne : i ≠ j := fun h ↦ by
          have : i.val = j.val := congrArg Fin.val h; have : i.val + 1 ≤ j.val := hj; omega
        exact Set.disjoint_left.mp (D.Rpart_disj hne) hwi hwj
  have hCflat_iff : ∀ w : {v : ℕ // v ∈ vs}, w.1 ∈ Cparts.flatten ↔ w ∈ C := by
    intro w
    simp only [List.mem_flatten, D.C_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨Ci, hCi, hw⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hCi
      exact ⟨⟨i, hClen ▸ hi⟩,
        (hCpart_iff ⟨i, hClen ▸ hi⟩ w).mp (by rwa [List.getD_eq_getElem _ _ hi])⟩
    · rintro ⟨i, hwi⟩
      have hi : i.val < Cparts.length := hClen.symm ▸ i.isLt
      exact ⟨Cparts.getD i.val [], by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi,
        (hCpart_iff i w).mpr hwi⟩
  let clast := (Cparts.getD (Cparts.length - 1) []).headD 0
  let CandLast := (closedNbr G vs clast).filter fun w =>
    !Vp.contains w && !Cparts.flatten.contains w
  have hclast_eq : clast = (repOf ⟨D.l - 1, by omega⟩).1 := by
    simp only [clast, hClen]; exact hChead ⟨D.l - 1, by omega⟩
  have hCandLast_iff : ∀ w : {v : ℕ // v ∈ vs},
      w.1 ∈ CandLast ↔ w ∈ D.Vf ∨ w ∈ D.Rpart ⟨D.l - 1, by omega⟩ := by
    intro w
    simp only [CandLast, hclast_eq, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.contains_iff_mem, hVp_iff w, hCflat_iff w,
      hNbr_C ⟨D.l - 1, by omega⟩ (repOf ⟨D.l - 1, by omega⟩) (hrepOf ⟨D.l - 1, by omega⟩).1 w]
    constructor
    · rintro ⟨h1 | h2 | h3 | ⟨j, hj, hwj⟩, hnotVp, hnotC⟩
      · exact (hnotVp h1).elim
      · exact Or.inl h2
      · exact (hnotC h3).elim
      · have hj_eq : j = ⟨D.l - 1, by omega⟩ := Fin.ext (by
          dsimp only
          have : D.l - 1 ≤ j.val := hj
          have := j.isLt; omega)
        exact Or.inr (hj_eq ▸ hwj)
    · rintro (hVf | hwRlast)
      · refine ⟨Or.inr (Or.inl hVf),
          fun hVp ↦ Set.disjoint_left.mp D.disj_Vp_Vf hVp hVf,
          fun hC' ↦ Set.disjoint_left.mp D.disj_Vf_CR hVf (Or.inl hC')⟩
      · have hwR : w ∈ R := D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨D.l - 1, by omega⟩, hwRlast⟩
        refine ⟨Or.inr (Or.inr (Or.inr ⟨⟨D.l - 1, by omega⟩, le_rfl, hwRlast⟩)),
          fun hVp ↦ Set.disjoint_left.mp D.disj_Vp_CR hVp (Or.inr hwR),
          fun hC' ↦ Set.disjoint_left.mp D.disj_CR hC' hwR⟩
  let Rlast := Rparts.getD (D.l - 1) []
  have hRlast_eq : Rlast = CandLast.filter fun w =>
      let K := compOf G CandLast w
      isTPBool G K && K.all fun y => vs.all fun z =>
        if Vp.contains z || Cparts.flatten.contains z then G.adjBool y z
        else if K.contains z then true else !G.adjBool y z := by
    have h1 := getD_combRparts_last G vs x0.1 x1.1 xlast.1
    rw [hClen'] at h1
    simpa only [Rlast, Rparts, CandLast, clast, Vp, Cparts, hClen] using h1
  have hRlast_sup : ∀ w : {v : ℕ // v ∈ vs},
      w ∈ D.Rpart ⟨D.l - 1, by omega⟩ → w.1 ∈ Rlast := by
    intro w hwRlast
    have hwCL : w.1 ∈ CandLast := (hCandLast_iff w).mpr (Or.inr hwRlast)
    rw [hRlast_eq, List.mem_filter]
    simp only [Bool.and_eq_true, List.all_eq_true]
    have hK_sub : ∀ y ∈ compOf G CandLast w.1,
        ∃ hy : y ∈ vs, (⟨y, hy⟩ : {v // v ∈ vs}) ∈ D.Rpart ⟨D.l - 1, by omega⟩ := by
      intro y hy
      obtain ⟨hyCL, ⟨p⟩⟩ := (mem_compOf_iff G hwCL).mp hy
      have hwalk : ∀ {a b : {v // v ∈ CandLast}} (q : (inducedVerts G CandLast).Walk a b),
          (⟨a.1, List.filter_sublist.subset (List.filter_sublist.subset a.2)⟩ : {v // v ∈ vs}) ∈
            D.Rpart ⟨D.l - 1, by omega⟩ →
          (⟨b.1, List.filter_sublist.subset (List.filter_sublist.subset b.2)⟩ : {v // v ∈ vs}) ∈
            D.Rpart ⟨D.l - 1, by omega⟩ := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro haR
          have hbvs : b.1 ∈ vs := List.filter_sublist.subset (List.filter_sublist.subset b.2)
          rcases (hCandLast_iff ⟨b.1, hbvs⟩).mp b.2 with hbVf | hbR
          · exfalso
            have havs : a.1 ∈ vs := List.filter_sublist.subset (List.filter_sublist.subset a.2)
            have haR' : (⟨a.1, havs⟩ : {v // v ∈ vs}) ∈ R :=
              D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨D.l - 1, by omega⟩, haR⟩
            have hbCR : (⟨b.1, hbvs⟩ : {v // v ∈ vs}) ∉ C ∪ R :=
              Set.disjoint_left.mp D.disj_Vf_CR hbVf
            have h1 : (⟨b.1, hbvs⟩ : {v // v ∈ vs}) ∈ D.Vp := by
              rw [← D.ext_R ⟨a.1, havs⟩ haR']; exact ⟨hbCR, hab⟩
            exact Set.disjoint_left.mp D.disj_Vp_Vf h1 hbVf
          · exact ih hbR
      exact ⟨List.filter_sublist.subset (List.filter_sublist.subset hyCL), hwalk p hwRlast⟩
    refine ⟨hwCL, ?_, ?_⟩
    · rw [isTPBool_eq_true_iff]
      let emb : inducedVerts G (compOf G CandLast w.1) ↪g
          (inducedVerts G vs).induce (D.Rpart ⟨D.l - 1, by omega⟩) := {
        toFun := fun x ↦ ⟨⟨x.1, (hK_sub x.1 x.2).1⟩, (hK_sub x.1 x.2).2⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
        map_rel_iff' := Iff.rfl }
      exact (D.Rpart_tp ⟨D.l - 1, by omega⟩).of_embedding emb
    · intro y hy z hz
      obtain ⟨hyvs, hyR⟩ := hK_sub y hy
      have hyR_all : (⟨y, hyvs⟩ : {v // v ∈ vs}) ∈ R :=
        D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨D.l - 1, by omega⟩, hyR⟩
      split_ifs with h1 h2
      · simp only [Bool.or_eq_true, List.contains_iff_mem, hVp_iff ⟨z, hz⟩,
          hCflat_iff ⟨z, hz⟩] at h1
        rw [Graph.adjBool_eq_true_iff]
        rcases h1 with hzVp | hzC
        · have hmem : (⟨z, hz⟩ : {v // v ∈ vs}) ∈ D.Vp := hzVp
          rw [← D.ext_R ⟨y, hyvs⟩ hyR_all] at hmem; exact hmem.2
        · rw [D.C_eq] at hzC; rcases Set.mem_iUnion.mp hzC with ⟨i, hzi⟩
          exact ((D.adj_C_R i ⟨z, hz⟩ hzi ⟨D.l - 1, by omega⟩ ⟨y, hyvs⟩ hyR).mpr
            (Fin.le_def.mpr (by dsimp only; have := i.isLt; omega))).symm
      · rfl
      · simp only [Bool.not_eq_true', Graph.adjBool_eq_false_iff]
        intro hyz
        simp only [Bool.or_eq_true, List.contains_iff_mem, not_or,
          hVp_iff ⟨z, hz⟩, hCflat_iff ⟨z, hz⟩] at h1
        have hz_notK : z ∉ compOf G CandLast w.1 := by simpa [List.contains_iff_mem] using h2
        by_cases hzR : (⟨z, hz⟩ : {v // v ∈ vs}) ∈ R
        · rw [D.R_eq] at hzR; rcases Set.mem_iUnion.mp hzR with ⟨j, hzj⟩
          by_cases hj : j = ⟨D.l - 1, by omega⟩
          · have hzCL : z ∈ CandLast := (hCandLast_iff ⟨z, hz⟩).mpr (Or.inr (hj ▸ hzj))
            obtain ⟨hyCL, hwy⟩ := (mem_compOf_iff G hwCL).mp hy
            exact hz_notK ((mem_compOf_iff G hwCL).mpr ⟨hzCL,
              hwy.trans (SimpleGraph.Adj.reachable (G := inducedVerts G CandLast)
                (u := ⟨y, hyCL⟩) (v := ⟨z, hzCL⟩) hyz)⟩)
          · exact D.Rpart_nonadj (Ne.symm hj) ⟨y, hyvs⟩ hyR ⟨z, hz⟩ hzj hyz
        · have hzCR : (⟨z, hz⟩ : {v // v ∈ vs}) ∉ C ∪ R := fun h ↦ h.elim h1.2 hzR
          have hmem : (⟨z, hz⟩ : {v // v ∈ vs}) ∈ D.Vp := by
            rw [← D.ext_R ⟨y, hyvs⟩ hyR_all]; exact ⟨hzCR, hyz⟩
          exact h1.1 hmem
  have hRlast_sub_CL : Rlast.Sublist CandLast := by rw [hRlast_eq]; exact List.filter_sublist
  have hRlast_sub_vs : Rlast.Sublist vs := combRparts_sublist G vs x0.1 x1.1 xlast.1 _ (by
    have hlt : D.l - 1 < Rparts.length := by omega
    rw [show Rlast = Rparts[D.l - 1] from List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)
  have hRlast_adj : ∀ y ∈ Rlast, ∀ z ∈ vs,
      (z ∈ Vp ∨ z ∈ Cparts.flatten → G.toSimpleGraph.Adj y z) ∧
      (z ∉ Vp → z ∉ Cparts.flatten → z ∉ Rlast → ¬ G.toSimpleGraph.Adj y z) := by
    intro y hy z hz
    rw [hRlast_eq, List.mem_filter] at hy
    simp only [Bool.and_eq_true, List.all_eq_true] at hy
    have hyK : y ∈ compOf G CandLast y :=
      (mem_compOf_iff G hy.1).mpr ⟨hy.1, SimpleGraph.Reachable.refl _⟩
    have hspec := hy.2.2 y hyK z hz
    constructor
    · intro h1
      have hcond : (Vp.contains z || Cparts.flatten.contains z) = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem]; exact h1
      simp only [hcond, ↓reduceIte] at hspec
      exact (Graph.adjBool_eq_true_iff G _ _).mp hspec
    · intro hnotVp hnotC hnotRL
      have hcond : (Vp.contains z || Cparts.flatten.contains z) = false := by
        rw [Bool.or_eq_false_iff]
        simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
        exact ⟨hnotVp, hnotC⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hspec
      by_cases hzK : (compOf G CandLast y).contains z = true
      · exfalso
        have hzK' : z ∈ compOf G CandLast y := List.contains_iff_mem.mp hzK
        obtain ⟨hzCL, hyz⟩ := (mem_compOf_iff G hy.1).mp hzK'
        have hKeq : compOf G CandLast z = compOf G CandLast y :=
          eq_of_sublist_nodup (hnd.sublist (List.filter_sublist.trans List.filter_sublist))
            (compOf_sublist G CandLast z) (compOf_sublist G CandLast y) fun q ↦ by
              simp only [mem_compOf_iff G hzCL, mem_compOf_iff G hy.1]
              exact ⟨fun ⟨hq, hr⟩ ↦ ⟨hq, hyz.trans hr⟩, fun ⟨hq, hr⟩ ↦ ⟨hq, hyz.symm.trans hr⟩⟩
        have hzRL : z ∈ Rlast := by
          rw [hRlast_eq, List.mem_filter]
          simp only [Bool.and_eq_true, List.all_eq_true, hKeq]
          exact ⟨hzCL, hy.2.1, hy.2.2⟩
        exact hnotRL hzRL
      · simp only [hzK] at hspec
        exact (Graph.adjBool_eq_false_iff G _ _).mp (by simpa using hspec)
  have hRlast_tp : isTPBool G Rlast = true := by
    rw [isTPBool_eq_true_iff, isTriviallyPerfect_iff_isP4C4Free]
    have hK_tp : ∀ w ∈ Rlast, IsTriviallyPerfect (inducedVerts G (compOf G CandLast w)) := by
      intro w hw; rw [hRlast_eq, List.mem_filter] at hw
      simp only [Bool.and_eq_true] at hw
      exact (isTPBool_eq_true_iff G _).mp hw.2.1
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩
      have hta := isTriviallyPerfect_iff_isP4C4Free.mp (hK_tp a ha)
      have haCL := hRlast_sub_CL.subset ha; have hbCL := hRlast_sub_CL.subset hb
      have hcCL := hRlast_sub_CL.subset hc; have hdCL := hRlast_sub_CL.subset hd
      have r_ab : (inducedVerts G CandLast).Reachable ⟨a, haCL⟩ ⟨b, hbCL⟩ :=
        SimpleGraph.Adj.reachable hab
      have r_bc : (inducedVerts G CandLast).Reachable ⟨b, hbCL⟩ ⟨c, hcCL⟩ :=
        SimpleGraph.Adj.reachable hbc
      have r_cd : (inducedVerts G CandLast).Reachable ⟨c, hcCL⟩ ⟨d, hdCL⟩ :=
        SimpleGraph.Adj.reachable hcd
      have haK : a ∈ compOf G CandLast a :=
        (mem_compOf_iff G haCL).mpr ⟨haCL, SimpleGraph.Reachable.refl _⟩
      have hbK : b ∈ compOf G CandLast a := (mem_compOf_iff G haCL).mpr ⟨hbCL, r_ab⟩
      have hcK : c ∈ compOf G CandLast a := (mem_compOf_iff G haCL).mpr ⟨hcCL, r_ab.trans r_bc⟩
      have hdK : d ∈ compOf G CandLast a :=
        (mem_compOf_iff G haCL).mpr ⟨hdCL, (r_ab.trans r_bc).trans r_cd⟩
      exact hta.1 ⟨a, haK⟩ ⟨b, hbK⟩ ⟨c, hcK⟩ ⟨d, hdK⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      have hta := isTriviallyPerfect_iff_isP4C4Free.mp (hK_tp a ha)
      have haCL := hRlast_sub_CL.subset ha; have hbCL := hRlast_sub_CL.subset hb
      have hcCL := hRlast_sub_CL.subset hc; have hdCL := hRlast_sub_CL.subset hd
      have r_ab : (inducedVerts G CandLast).Reachable ⟨a, haCL⟩ ⟨b, hbCL⟩ :=
        SimpleGraph.Adj.reachable hab
      have r_bc : (inducedVerts G CandLast).Reachable ⟨b, hbCL⟩ ⟨c, hcCL⟩ :=
        SimpleGraph.Adj.reachable hbc
      have r_cd : (inducedVerts G CandLast).Reachable ⟨c, hcCL⟩ ⟨d, hdCL⟩ :=
        SimpleGraph.Adj.reachable hcd
      have haK : a ∈ compOf G CandLast a :=
        (mem_compOf_iff G haCL).mpr ⟨haCL, SimpleGraph.Reachable.refl _⟩
      have hbK : b ∈ compOf G CandLast a := (mem_compOf_iff G haCL).mpr ⟨hbCL, r_ab⟩
      have hcK : c ∈ compOf G CandLast a := (mem_compOf_iff G haCL).mpr ⟨hcCL, r_ab.trans r_bc⟩
      have hdK : d ∈ compOf G CandLast a :=
        (mem_compOf_iff G haCL).mpr ⟨hdCL, (r_ab.trans r_bc).trans r_cd⟩
      exact hta.2 ⟨a, haK⟩ ⟨b, hbK⟩ ⟨c, hcK⟩ ⟨d, hdK⟩
        ⟨hab, hbc, hcd, hda, hac, hbd,
          fun h ↦ hne_ac (Subtype.ext (Subtype.mk.inj h)),
          fun h ↦ hne_bd (Subtype.ext (Subtype.mk.inj h))⟩
  have hRlast_mod : isModuleBool G vs Rlast = true := by
    rw [isModuleBool_eq_true_iff G hRlast_sub_vs.subset]
    intro ⟨z, hz⟩ hz_not ⟨a, ha⟩ ⟨b, hb⟩ haRL hbRL
    simp only [Set.mem_ofPred_eq] at hz_not haRL hbRL
    simp only [inducedVerts_adj]
    by_cases h1 : z ∈ Vp ∨ z ∈ Cparts.flatten
    · exact iff_of_true ((hRlast_adj a haRL z hz).1 h1).symm ((hRlast_adj b hbRL z hz).1 h1).symm
    · push Not at h1
      exact iff_of_false
        (fun h ↦ (hRlast_adj a haRL z hz).2 h1.1 h1.2 hz_not h.symm)
        (fun h ↦ (hRlast_adj b hbRL z hz).2 h1.1 h1.2 hz_not h.symm)
  have hRlast_get : (combRparts G vs x0.1 x1.1 xlast.1).getD
      ((combRparts G vs x0.1 x1.1 xlast.1).length - 1) [] = Rlast := by
    change Rparts.getD (Rparts.length - 1) [] = Rlast
    simp only [Rlast, hRlen]
  have hVf_def : Vf = CandLast.filter fun v => !Rlast.contains v := by
    have h0 : Vf = CandLast.filter fun v =>
        !((combRparts G vs x0.1 x1.1 xlast.1).getD
          ((combRparts G vs x0.1 x1.1 xlast.1).length - 1) []).contains v := rfl
    rw [h0, hRlast_get]
  have hVf_iff : ∀ w : {v : ℕ // v ∈ vs}, w.1 ∈ Vf ↔ w ∈ D.Vf ∧ w.1 ∉ Rlast := by
    intro w
    rw [hVf_def, List.mem_filter]
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    constructor
    · rintro ⟨hCL, hn⟩
      rcases (hCandLast_iff w).mp hCL with hVf_w | hRL_w
      · exact ⟨hVf_w, hn⟩
      · exact (hn (hRlast_sup w hRL_w)).elim
    · rintro ⟨hVf_w, hn⟩
      exact ⟨(hCandLast_iff w).mpr (Or.inl hVf_w), hn⟩
  have hRflat_iff : ∀ w : {v : ℕ // v ∈ vs},
      w.1 ∈ Rparts.flatten ↔ w ∈ R ∨ w.1 ∈ Rlast := by
    intro w
    simp only [List.mem_flatten]
    constructor
    · rintro ⟨Ri, hRi, hw⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hRi
      have hi' : i < D.l := hRlen ▸ hi
      by_cases hlt : i < D.l - 1
      · have h1 := (hRinit_iff ⟨i, hi'⟩ hlt w).mp (by rwa [List.getD_eq_getElem _ _ hi])
        exact Or.inl (D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨i, hi'⟩, h1⟩)
      · have heq : i = D.l - 1 := by omega
        exact Or.inr (by
          rw [show Rlast = Rparts[D.l - 1] from List.getD_eq_getElem _ _ (by omega)]
          subst heq
          exact hw)
    · rintro (hwR | hwRL)
      · rw [D.R_eq] at hwR; rcases Set.mem_iUnion.mp hwR with ⟨i, hwi⟩
        by_cases hlt : i.val < D.l - 1
        · refine ⟨Rparts.getD i.val [], ?_, (hRinit_iff i hlt w).mpr hwi⟩
          rw [List.getD_eq_getElem _ _ (hRlen.symm ▸ i.isLt)]; exact List.getElem_mem _
        · have heq : i = ⟨D.l - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          refine ⟨Rlast, ?_, hRlast_sup w (heq ▸ hwi)⟩
          rw [show Rlast = Rparts[D.l - 1] from List.getD_eq_getElem _ _ (by omega)]
          exact List.getElem_mem _
      · refine ⟨Rlast, ?_, hwRL⟩
        rw [show Rlast = Rparts[D.l - 1] from List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
  have hvalid : isValidComb G vs Cparts Rparts Vp Vf = true := by
    refine isValidComb_of G vs Cparts Rparts Vp Vf (by omega) (by omega)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro Ci hCi
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hCi
      have hi' : i < D.l := hClen ▸ hi
      have hCi_eq : Cparts[i] = Cparts.getD i [] := (List.getD_eq_getElem _ _ hi).symm
      rw [hCi_eq, hChead ⟨i, hi'⟩]
      refine ⟨?_, (repOf ⟨i, hi'⟩).2, fun v hv ↦ ?_⟩
      · have hne : (repOf ⟨i, hi'⟩).1 ∈ Cparts.getD i [] :=
          (hCpart_iff ⟨i, hi'⟩ (repOf ⟨i, hi'⟩)).mpr (hrepOf ⟨i, hi'⟩).1
        cases h : Cparts.getD i [] with | nil => rw [h] at hne; cases hne | cons _ _ => simp
      · apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem, isTrueTwin_eq_true_iff G (repOf ⟨i, hi'⟩).2 hv,
          hCpart_iff ⟨i, hi'⟩ ⟨v, hv⟩]
        have h1 := hcrit_C ⟨i, hi'⟩ (repOf ⟨i, hi'⟩) (hrepOf ⟨i, hi'⟩).1 ⟨v, hv⟩
        rw [mem_critClique_iff G (repOf ⟨i, hi'⟩).2] at h1
        exact ⟨fun h ↦ (h1.mpr h).2, fun h ↦ h1.mp ⟨hv, h⟩⟩
    · intro i hi j hj
      by_cases heq : i = j
      · exact Or.inl heq
      · right; intro x hxi hxj
        have hxvs : x ∈ vs := (combCparts_sublist G vs x0.1 x1.1 xlast.1 _
          (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).subset hxi
        exact Set.disjoint_left.mp (D.Cpart_disj (i := ⟨i, hClen ▸ hi⟩) (j := ⟨j, hClen ▸ hj⟩)
          (fun h ↦ heq (congrArg Fin.val h)))
          ((hCpart_iff ⟨i, hClen ▸ hi⟩ ⟨x, hxvs⟩).mp hxi)
          ((hCpart_iff ⟨j, hClen ▸ hj⟩ ⟨x, hxvs⟩).mp hxj)
    · intro x hx y hy
      have hxvs : x ∈ vs := by
        rcases List.mem_flatten.mp hx with ⟨Ci, hCi, h⟩
        exact (combCparts_sublist G vs x0.1 x1.1 xlast.1 Ci hCi).subset h
      have hyvs : y ∈ vs := by
        rcases List.mem_flatten.mp hy with ⟨Ci, hCi, h⟩
        exact (combCparts_sublist G vs x0.1 x1.1 xlast.1 Ci hCi).subset h
      by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr (D.C_clique ((hCflat_iff ⟨x, hxvs⟩).mp hx) ((hCflat_iff ⟨y, hyvs⟩).mp hy)
          (fun h ↦ hxy (congrArg Subtype.val h)))
    · intro Ri hRi
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hRi
      have hi' : i < D.l := hRlen ▸ hi
      have hRi_eq : Rparts[i] = Rparts.getD i [] := (List.getD_eq_getElem _ _ hi).symm
      rw [hRi_eq]
      by_cases hlt : i < D.l - 1
      · obtain ⟨r, hr⟩ := D.Rpart_nonempty ⟨i, hi'⟩
        have hr_in : r.1 ∈ Rparts.getD i [] := (hRinit_iff ⟨i, hi'⟩ hlt r).mpr hr
        have hsub_i : (Rparts.getD i []).Sublist vs :=
          combRparts_sublist G vs x0.1 x1.1 xlast.1 _ (hRi_eq ▸ List.getElem_mem hi)
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · cases h : Rparts.getD i [] with | nil => rw [h] at hr_in; cases hr_in | cons _ _ => simp
        · rw [isTPBool_eq_true_iff]
          let hiso : inducedVerts G (Rparts.getD i []) ≃g
              (inducedVerts G vs).induce (D.Rpart ⟨i, hi'⟩) := {
            toFun := fun x ↦ ⟨⟨x.1, hsub_i.subset x.2⟩, (hRinit_iff ⟨i, hi'⟩ hlt _).mp x.2⟩
            invFun := fun y ↦ ⟨y.1.1, (hRinit_iff ⟨i, hi'⟩ hlt y.1).mpr y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
          exact (D.Rpart_tp ⟨i, hi'⟩).of_embedding hiso.toEmbedding
        · rw [isModuleBool_eq_true_iff G hsub_i.subset]
          have hset : {x : {v : ℕ // v ∈ vs} | x.1 ∈ Rparts.getD i []} = D.Rpart ⟨i, hi'⟩ := by
            ext x; exact hRinit_iff ⟨i, hi'⟩ hlt x
          rw [hset]; exact D.Rpart_mod ⟨i, hi'⟩
      · have heq : i = D.l - 1 := by omega
        rw [heq]
        obtain ⟨r, hr⟩ := D.Rpart_nonempty ⟨D.l - 1, by omega⟩
        have hr_in : r.1 ∈ Rlast := hRlast_sup r hr
        refine ⟨⟨?_, hRlast_tp⟩, hRlast_mod⟩
        change 1 ≤ Rlast.length
        cases h : Rlast with | nil => rw [h] at hr_in; cases hr_in | cons _ _ => simp
    · intro i hi j hj
      by_cases heq : i = j
      · exact Or.inl heq
      · right; intro x hxi y hyj
        have hi' : i < D.l := hClen ▸ hi
        have hj' : j < D.l := hClen ▸ hj
        have hxvs : x ∈ vs := (combRparts_sublist G vs x0.1 x1.1 xlast.1 _
          (by
            rw [List.getD_eq_getElem _ _ (hRlen.symm ▸ hi')]
            exact List.getElem_mem _)).subset hxi
        have hyvs : y ∈ vs := (combRparts_sublist G vs x0.1 x1.1 xlast.1 _
          (by
            rw [List.getD_eq_getElem _ _ (hRlen.symm ▸ hj')]
            exact List.getElem_mem _)).subset hyj
        by_cases hilt : i < D.l - 1
        · have hxRi : (⟨x, hxvs⟩ : {v // v ∈ vs}) ∈ D.Rpart ⟨i, hi'⟩ :=
            (hRinit_iff ⟨i, hi'⟩ hilt ⟨x, hxvs⟩).mp hxi
          by_cases hjlt : j < D.l - 1
          · have hyRj : (⟨y, hyvs⟩ : {v // v ∈ vs}) ∈ D.Rpart ⟨j, hj'⟩ :=
              (hRinit_iff ⟨j, hj'⟩ hjlt ⟨y, hyvs⟩).mp hyj
            have hne_ij : (⟨i, hi'⟩ : Fin D.l) ≠ ⟨j, hj'⟩ := fun h ↦ heq (congrArg Fin.val h)
            exact ⟨fun hxy ↦ Set.disjoint_left.mp (D.Rpart_disj hne_ij) hxRi
                ((Subtype.ext hxy : (⟨x, hxvs⟩ : {v // v ∈ vs}) = ⟨y, hyvs⟩) ▸ hyRj),
              fun hadj ↦ D.Rpart_nonadj hne_ij ⟨x, hxvs⟩ hxRi ⟨y, hyvs⟩ hyRj hadj⟩
          · have hj_eq : j = D.l - 1 := by omega
            have hyRL : y ∈ Rlast := by change y ∈ Rparts.getD (D.l - 1) []; rwa [← hj_eq]
            have hxR : (⟨x, hxvs⟩ : {v // v ∈ vs}) ∈ R :=
              D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨i, hi'⟩, hxRi⟩
            have hxnotVp : x ∉ Vp := fun h ↦ Set.disjoint_left.mp D.disj_Vp_CR
              ((hVp_iff ⟨x, hxvs⟩).mp h) (Or.inr hxR)
            have hxnotC : x ∉ Cparts.flatten := fun h ↦ Set.disjoint_left.mp D.disj_CR
              ((hCflat_iff ⟨x, hxvs⟩).mp h) hxR
            have hxnotRL : x ∉ Rlast := fun h ↦ by
              rcases (hCandLast_iff ⟨x, hxvs⟩).mp (hRlast_sub_CL.subset h) with hVf | hRlast'
              · exact Set.disjoint_left.mp D.disj_Vf_CR hVf (Or.inr hxR)
              · exact Set.disjoint_left.mp (D.Rpart_disj (i := ⟨i, hi'⟩)
                  (j := ⟨D.l - 1, by omega⟩) (fun h' ↦ by
                    have : i = D.l - 1 := congrArg Fin.val h'; omega)) hxRi hRlast'
            exact ⟨fun hxy ↦ hxnotRL (hxy ▸ hyRL),
              fun hadj ↦ (hRlast_adj y hyRL x hxvs).2 hxnotVp hxnotC hxnotRL hadj.symm⟩
        · have hi_eq : i = D.l - 1 := by omega
          have hjlt : j < D.l - 1 := by omega
          have hxRL : x ∈ Rlast := by change x ∈ Rparts.getD (D.l - 1) []; rwa [← hi_eq]
          have hyRj : (⟨y, hyvs⟩ : {v // v ∈ vs}) ∈ D.Rpart ⟨j, hj'⟩ :=
            (hRinit_iff ⟨j, hj'⟩ hjlt ⟨y, hyvs⟩).mp hyj
          have hyR : (⟨y, hyvs⟩ : {v // v ∈ vs}) ∈ R :=
            D.R_eq ▸ Set.mem_iUnion.mpr ⟨⟨j, hj'⟩, hyRj⟩
          have hynotVp : y ∉ Vp := fun h ↦ Set.disjoint_left.mp D.disj_Vp_CR
            ((hVp_iff ⟨y, hyvs⟩).mp h) (Or.inr hyR)
          have hynotC : y ∉ Cparts.flatten := fun h ↦ Set.disjoint_left.mp D.disj_CR
            ((hCflat_iff ⟨y, hyvs⟩).mp h) hyR
          have hynotRL : y ∉ Rlast := fun h ↦ by
            rcases (hCandLast_iff ⟨y, hyvs⟩).mp (hRlast_sub_CL.subset h) with hVf | hRlast'
            · exact Set.disjoint_left.mp D.disj_Vf_CR hVf (Or.inr hyR)
            · exact Set.disjoint_left.mp (D.Rpart_disj (i := ⟨j, hj'⟩)
                (j := ⟨D.l - 1, by omega⟩) (fun h' ↦ by
                  have : j = D.l - 1 := congrArg Fin.val h'; omega)) hyRj hRlast'
          exact ⟨fun hxy ↦ hynotRL (hxy ▸ hxRL),
            fun hadj ↦ (hRlast_adj x hxRL y hyvs).2 hynotVp hynotC hynotRL hadj⟩
    · intro x hxC hxR
      have hxvs : x ∈ vs := by
        rcases List.mem_flatten.mp hxC with ⟨Ci, hCi, h⟩
        exact (combCparts_sublist G vs x0.1 x1.1 xlast.1 Ci hCi).subset h
      have hxC' := (hCflat_iff ⟨x, hxvs⟩).mp hxC
      rcases (hRflat_iff ⟨x, hxvs⟩).mp hxR with hxR' | hxRL
      · exact Set.disjoint_left.mp D.disj_CR hxC' hxR'
      · have hCL := hRlast_sub_CL.subset hxRL
        simp only [CandLast, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hCL
        exact hCL.2.2 hxC
    · intro i hi j hj x hxi y hyj
      have hi' : i < D.l := hClen ▸ hi
      have hj' : j < D.l := hClen ▸ hj
      have hxvs : x ∈ vs := (combCparts_sublist G vs x0.1 x1.1 xlast.1 _
        (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).subset hxi
      have hyvs : y ∈ vs := (combRparts_sublist G vs x0.1 x1.1 xlast.1 _
        (by rw [List.getD_eq_getElem _ _ (hRlen.symm ▸ hj')]; exact List.getElem_mem _)).subset hyj
      have hxCi := (hCpart_iff ⟨i, hi'⟩ ⟨x, hxvs⟩).mp hxi
      apply Bool.eq_iff_iff.mpr
      simp only [Graph.adjBool_eq_true_iff, decide_eq_true_eq]
      by_cases hjlt : j < D.l - 1
      · have hyRj := (hRinit_iff ⟨j, hj'⟩ hjlt ⟨y, hyvs⟩).mp hyj
        simpa [inducedVerts_adj, Fin.le_def] using
          D.adj_C_R ⟨i, hi'⟩ ⟨x, hxvs⟩ hxCi ⟨j, hj'⟩ ⟨y, hyvs⟩ hyRj
      · have hj_eq : j = D.l - 1 := by omega
        have hyRL : y ∈ Rlast := by change y ∈ Rparts.getD (D.l - 1) []; rwa [← hj_eq]
        have hxC : x ∈ Cparts.flatten :=
          (hCflat_iff ⟨x, hxvs⟩).mpr (D.C_eq ▸ Set.mem_iUnion.mpr ⟨⟨i, hi'⟩, hxCi⟩)
        exact iff_of_true ((hRlast_adj y hyRL x hxvs).1 (Or.inr hxC)).symm (by omega)
    · intro x hxVp hxVf
      have hxvs : x ∈ vs := (combVp_sublist G vs x0.1 x1.1).subset hxVp
      exact Set.disjoint_left.mp D.disj_Vp_Vf ((hVp_iff ⟨x, hxvs⟩).mp hxVp)
        ((hVf_iff ⟨x, hxvs⟩).mp hxVf).1
    · intro x hxVp
      have hxvs : x ∈ vs := (combVp_sublist G vs x0.1 x1.1).subset hxVp
      have hxVp' := (hVp_iff ⟨x, hxvs⟩).mp hxVp
      refine ⟨fun hC ↦ Set.disjoint_left.mp D.disj_Vp_CR hxVp'
          (Or.inl ((hCflat_iff ⟨x, hxvs⟩).mp hC)), fun hR ↦ ?_⟩
      rcases (hRflat_iff ⟨x, hxvs⟩).mp hR with hR' | hRL
      · exact Set.disjoint_left.mp D.disj_Vp_CR hxVp' (Or.inr hR')
      · have hCL := hRlast_sub_CL.subset hRL
        simp only [CandLast, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hCL
        exact hCL.2.1 hxVp
    · intro x hxVf
      have hxvs : x ∈ vs := (combVf_sublist G vs x0.1 x1.1 xlast.1).subset hxVf
      obtain ⟨hxVf', hxnotRL⟩ := (hVf_iff ⟨x, hxvs⟩).mp hxVf
      refine ⟨fun hC ↦ Set.disjoint_left.mp D.disj_Vf_CR hxVf'
          (Or.inl ((hCflat_iff ⟨x, hxvs⟩).mp hC)), fun hR ↦ ?_⟩
      rcases (hRflat_iff ⟨x, hxvs⟩).mp hR with hR' | hRL
      · exact Set.disjoint_left.mp D.disj_Vf_CR hxVf' (Or.inr hR')
      · exact hxnotRL hRL
    · intro x hxC w hw
      have hxvs : x ∈ vs := by
        rcases List.mem_flatten.mp hxC with ⟨Ci, hCi, h⟩
        exact (combCparts_sublist G vs x0.1 x1.1 xlast.1 Ci hCi).subset h
      by_cases hwC : w ∈ Cparts.flatten
      · exact Or.inl (Or.inl hwC)
      · by_cases hwR : w ∈ Rparts.flatten
        · exact Or.inl (Or.inr hwR)
        · right
          apply Bool.eq_iff_iff.mpr
          simp only [Graph.adjBool_eq_true_iff, Bool.or_eq_true, List.contains_iff_mem,
            hVp_iff ⟨w, hw⟩, hVf_iff ⟨w, hw⟩]
          have hnc : (⟨w, hw⟩ : {v // v ∈ vs}) ∉ C := fun h ↦ hwC ((hCflat_iff ⟨w, hw⟩).mpr h)
          have hnr : (⟨w, hw⟩ : {v // v ∈ vs}) ∉ R :=
            fun h ↦ hwR ((hRflat_iff ⟨w, hw⟩).mpr (Or.inl h))
          have hnotRL : w ∉ Rlast := fun h ↦ hwR ((hRflat_iff ⟨w, hw⟩).mpr (Or.inr h))
          have h1 := Set.ext_iff.mp (D.ext_C ⟨x, hxvs⟩ ((hCflat_iff ⟨x, hxvs⟩).mp hxC)) ⟨w, hw⟩
          have h1' : G.toSimpleGraph.Adj x w ↔
              (⟨w, hw⟩ : {v // v ∈ vs}) ∈ D.Vp ∨ (⟨w, hw⟩ : {v // v ∈ vs}) ∈ D.Vf := by
            simpa [inducedVerts_adj, hnc, hnr] using h1
          rw [h1']; simp [hnotRL]
    · intro y hyR w hw
      have hyvs : y ∈ vs := by
        rcases List.mem_flatten.mp hyR with ⟨Ri, hRi, h⟩
        exact (combRparts_sublist G vs x0.1 x1.1 xlast.1 Ri hRi).subset h
      by_cases hwC : w ∈ Cparts.flatten
      · exact Or.inl (Or.inl hwC)
      · by_cases hwR : w ∈ Rparts.flatten
        · exact Or.inl (Or.inr hwR)
        · right
          apply Bool.eq_iff_iff.mpr
          simp only [Graph.adjBool_eq_true_iff, List.contains_iff_mem, hVp_iff ⟨w, hw⟩]
          rcases (hRflat_iff ⟨y, hyvs⟩).mp hyR with hyR' | hyRL
          · have hnc : (⟨w, hw⟩ : {v // v ∈ vs}) ∉ C := fun h ↦ hwC ((hCflat_iff ⟨w, hw⟩).mpr h)
            have hnr : (⟨w, hw⟩ : {v // v ∈ vs}) ∉ R :=
              fun h ↦ hwR ((hRflat_iff ⟨w, hw⟩).mpr (Or.inl h))
            have h1 := Set.ext_iff.mp (D.ext_R ⟨y, hyvs⟩ hyR') ⟨w, hw⟩
            simpa [inducedVerts_adj, hnc, hnr] using h1
          · have hnotRL : w ∉ Rlast := fun h ↦ hwR ((hRflat_iff ⟨w, hw⟩).mpr (Or.inr h))
            constructor
            · intro hyw
              by_contra hwnotVp
              exact (hRlast_adj y hyRL w hw).2 (fun h ↦ hwnotVp ((hVp_iff ⟨w, hw⟩).mp h))
                hwC hnotRL hyw
            · intro hwVp
              exact (hRlast_adj y hyRL w hw).1 (Or.inl ((hVp_iff ⟨w, hw⟩).mpr hwVp))
  have hCmap : Cparts.map List.length = D.Clist.map Finset.card := by
    refine List.ext_getElem (by simp [D.length_Clist, hClen]) fun i hi1 hi2 ↦ ?_
    have hi' : i < D.l := by simpa [hClen] using hi1
    simp only [List.getElem_map]
    rw [D.card_getElem_Clist i (by simpa using hi2)]
    have hsubi := combCparts_sublist G vs x0.1 x1.1 xlast.1 (Cparts.getD i [])
      (by rw [List.getD_eq_getElem _ _ (hClen.symm ▸ hi')]; exact List.getElem_mem _)
    rw [← List.getD_eq_getElem _ _ (hClen.symm ▸ hi'), ← ncard_sublist_eq_length hsubi hnd]
    exact congrArg Set.ncard (by ext x; exact hCpart_iff ⟨i, hi'⟩ x)
  have hRinit_len : ∀ i : Fin D.l, i.val < D.l - 1 →
      (Rparts.getD i.val []).length = (D.Rpart i).ncard := by
    intro i hi
    have hset : D.Rpart i = {x : {v // v ∈ vs} | x.1 ∈ Rparts.getD i.val []} := by
      ext x; exact (hRinit_iff i hi x).symm
    have hsubi := combRparts_sublist G vs x0.1 x1.1 xlast.1 (Rparts.getD i.val [])
      (by rw [List.getD_eq_getElem _ _ (hRlen.symm ▸ i.isLt)]; exact List.getElem_mem _)
    rw [hset, ncard_sublist_eq_length hsubi hnd]
  have hRlast_ge : (D.Rpart ⟨D.l - 1, by omega⟩).ncard ≤
      (Rparts.getD (D.l - 1) []).length := by
    change (D.Rpart ⟨D.l - 1, by omega⟩).ncard ≤ Rlast.length
    rw [← ncard_sublist_eq_length hRlast_sub_vs hnd]
    exact Set.ncard_le_ncard (fun x hx ↦ hRlast_sup x hx) (Set.toFinite _)
  exact ⟨hvalid, hClen, hRlen, hCmap, hRinit_len, hRlast_ge⟩

end Papers.arxiv_2306_16899

end
