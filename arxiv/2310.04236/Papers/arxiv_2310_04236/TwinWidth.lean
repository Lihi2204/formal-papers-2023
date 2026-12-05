module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.Basic

/-!
# Heredity and Symmetry Invariance of Planar and Permutation Twin-Width

Formalization of subset heredity of planar point-set twin-width and invariance of permutation
twin-width under pattern containment, reversal, complementation, and inversion from Section 2,
under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Partition Sequences and Heredity Under Subsets -/

theorem AxisRect.bbox_congr {A B : Finset Point2} (h : A = B) (hA : A.Nonempty) (hB : B.Nonempty) :
    AxisRect.bbox A hA = AxisRect.bbox B hB := by
  subst h; rfl

theorem AxisRect.bbox_inj_of_inGeneralPosition {P : Finset Point2} (hP : InGeneralPosition P)
    {A B : Finset Point2} (hAP : A ⊆ P) (hBP : B ⊆ P)
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) :
    AxisRect.bbox A hA ≠ AxisRect.bbox B hB := by
  intro heq
  have hxmin : A.inf' hA xCoord = B.inf' hB xCoord := congrArg AxisRect.xMin heq
  rcases Finset.exists_mem_eq_inf' hA xCoord with ⟨a, ha, hxa⟩
  rcases Finset.exists_mem_eq_inf' hB xCoord with ⟨b, hb, hxb⟩
  have hab : a = b := hP.xCoord_inj (hAP ha) (hBP hb) (hxa.symm.trans (hxmin.trans hxb))
  exact Finset.disjoint_left.mp hdisj ha (hab ▸ hb)

private noncomputable def partStep (P : Finset Point2) (ms : MergeSequence P) :
    ∀ (k : ℕ), k < P.card → AxisRect → Finset Point2
  | 0, _, R =>
    by
      classical
      exact if h : ∃ p ∈ P, AxisRect.singleton p = R then ({h.choose} : Finset Point2) else ∅
  | k + 1, hk, R =>
    by
      classical
      let A := Classical.choose (ms.step k hk)
      let B := Classical.choose (Classical.choose_spec (ms.step k hk))
      exact if R = A.merge B then
        partStep P ms k (Nat.lt_of_succ_lt hk) A ∪ partStep P ms k (Nat.lt_of_succ_lt hk) B
      else partStep P ms k (Nat.lt_of_succ_lt hk) R

private theorem partStep_succ_merge (P : Finset Point2) (ms : MergeSequence P)
    (k : ℕ) (hk : k + 1 < P.card) :
    let A := Classical.choose (ms.step k hk)
    let B := Classical.choose (Classical.choose_spec (ms.step k hk))
    partStep P ms (k + 1) hk (A.merge B) =
      partStep P ms k (Nat.lt_of_succ_lt hk) A ∪ partStep P ms k (Nat.lt_of_succ_lt hk) B := by
  simp [partStep]

private theorem partStep_succ_of_ne (P : Finset Point2) (ms : MergeSequence P)
    (k : ℕ) (hk : k + 1 < P.card) {R : AxisRect}
    (hR : R ≠ (Classical.choose (ms.step k hk)).merge
      (Classical.choose (Classical.choose_spec (ms.step k hk)))) :
    partStep P ms (k + 1) hk R = partStep P ms k (Nat.lt_of_succ_lt hk) R := by
  simp only [partStep]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hR

/-- Every merge sequence of a point set `P` in general position induces a compatible sequence of
partitions of `P` into nonempty subsets whose bounding boxes are the rectangles at each step. -/
theorem MergeSequence.exists_partitions {P : Finset Point2} (hP : InGeneralPosition P)
    (ms : MergeSequence P) :
    ∃ parts : Fin P.card → AxisRect → Finset Point2,
      (∀ (p : Point2) (hp : p ∈ P),
        parts ⟨0, Finset.Nonempty.card_pos ⟨p, hp⟩⟩ (AxisRect.singleton p) = {p}) ∧
      (∀ (i : Fin P.card) (R : AxisRect) (_hR : R ∈ ms.families i),
        ∃ hne : (parts i R).Nonempty, parts i R ⊆ P ∧ R = AxisRect.bbox (parts i R) hne) ∧
      (∀ (i : Fin P.card) (R S : AxisRect),
        R ∈ ms.families i → S ∈ ms.families i → R ≠ S → Disjoint (parts i R) (parts i S)) ∧
      (∀ (i : Fin P.card), (ms.families i).biUnion (parts i) = P) ∧
      (∀ (k : ℕ) (hk : k + 1 < P.card),
        ∃ A B, A ∈ ms.families ⟨k, Nat.lt_of_succ_lt hk⟩ ∧
          B ∈ ms.families ⟨k, Nat.lt_of_succ_lt hk⟩ ∧ A ≠ B ∧
          ms.families ⟨k + 1, hk⟩ =
            insert (A.merge B) ((ms.families ⟨k, Nat.lt_of_succ_lt hk⟩ \ {A}) \ {B}) ∧
          parts ⟨k + 1, hk⟩ (A.merge B) =
            parts ⟨k, Nat.lt_of_succ_lt hk⟩ A ∪ parts ⟨k, Nat.lt_of_succ_lt hk⟩ B ∧
          ∀ T ∈ (ms.families ⟨k, Nat.lt_of_succ_lt hk⟩ \ {A}) \ {B},
            parts ⟨k + 1, hk⟩ T = parts ⟨k, Nat.lt_of_succ_lt hk⟩ T) := by
  classical
  have hbuild : ∀ (k : ℕ) (hk : k < P.card),
      (∀ R ∈ ms.families ⟨k, hk⟩,
        ∃ hne : (partStep P ms k hk R).Nonempty,
          partStep P ms k hk R ⊆ P ∧ R = AxisRect.bbox (partStep P ms k hk R) hne) ∧
      (∀ R S, R ∈ ms.families ⟨k, hk⟩ → S ∈ ms.families ⟨k, hk⟩ → R ≠ S →
        Disjoint (partStep P ms k hk R) (partStep P ms k hk S)) ∧
      ((ms.families ⟨k, hk⟩).biUnion (partStep P ms k hk) = P) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨?_, ?_, ?_⟩
      · intro R hR
        rw [ms.init hk] at hR
        rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
        have hex : ∃ q ∈ P, AxisRect.singleton q = AxisRect.singleton p := ⟨p, hp, rfl⟩
        have hpart : partStep P ms 0 hk (AxisRect.singleton p) = {p} := by
          simp only [partStep, hex, ↓reduceDIte, Finset.singleton_inj]
          exact AxisRect.singleton_inj.mp hex.choose_spec.2
        refine ⟨by rw [hpart]; exact Finset.singleton_nonempty p,
          by rw [hpart]; exact Finset.singleton_subset_iff.mpr hp, ?_⟩
        rw [AxisRect.bbox_congr hpart (by rw [hpart]; exact Finset.singleton_nonempty p)
          (Finset.singleton_nonempty p)]
        exact (AxisRect.bbox_singleton p).symm
      · intro R S hR hS hRS
        rw [ms.init hk] at hR hS
        rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hS with ⟨q, hq, rfl⟩
        have hpq : p ≠ q := fun h ↦ hRS (congrArg AxisRect.singleton h)
        have hexp : ∃ u ∈ P, AxisRect.singleton u = AxisRect.singleton p := ⟨p, hp, rfl⟩
        have hexq : ∃ u ∈ P, AxisRect.singleton u = AxisRect.singleton q := ⟨q, hq, rfl⟩
        simp only [partStep, hexp, hexq, ↓reduceDIte, Finset.disjoint_singleton]
        rw [AxisRect.singleton_inj.mp hexp.choose_spec.2,
          AxisRect.singleton_inj.mp hexq.choose_spec.2]
        exact hpq
      · rw [ms.init hk]
        ext q
        simp only [Finset.mem_biUnion, Finset.mem_image, partStep]
        constructor
        · rintro ⟨R, ⟨p, hp, rfl⟩, hq⟩
          have hex : ∃ u ∈ P, AxisRect.singleton u = AxisRect.singleton p := ⟨p, hp, rfl⟩
          simp only [hex, ↓reduceDIte, Finset.mem_singleton] at hq
          rw [hq]; exact hex.choose_spec.1
        · intro hq
          have hex : ∃ u ∈ P, AxisRect.singleton u = AxisRect.singleton q := ⟨q, hq, rfl⟩
          refine ⟨AxisRect.singleton q, ⟨q, hq, rfl⟩, ?_⟩
          simp only [hex, ↓reduceDIte, Finset.mem_singleton]
          exact (AxisRect.singleton_inj.mp hex.choose_spec.2).symm
    | succ k ihk =>
      intro hk
      rcases ihk (Nat.lt_of_succ_lt hk) with ⟨hbox_k, hdisj_k, hunion_k⟩
      let A := Classical.choose (ms.step k hk)
      let B := Classical.choose (Classical.choose_spec (ms.step k hk))
      rcases Classical.choose_spec (Classical.choose_spec (ms.step k hk)) with ⟨hA, hB, hAB, hnext⟩
      rcases hbox_k A hA with ⟨hAne, hAP, hAbox⟩
      rcases hbox_k B hB with ⟨hBne, hBP, hBbox⟩
      have hnotmem : A.merge B ∉ (ms.families ⟨k, Nat.lt_of_succ_lt hk⟩ \ {A}) \ {B} := by
        intro hmem
        have hTmem := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1
        rcases hbox_k (A.merge B) hTmem.1 with ⟨hMne, hMP, hMbox⟩
        have hdisjMA := hdisj_k (A.merge B) A hTmem.1 hA (Finset.mem_singleton.not.mp hTmem.2)
        have hdisjMB := hdisj_k (A.merge B) B hTmem.1 hB
          (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hmem).2)
        have hdisjMAB := Finset.disjoint_union_right.mpr ⟨hdisjMA, hdisjMB⟩
        have hboxAB : A.merge B = AxisRect.bbox
            (partStep P ms k (Nat.lt_of_succ_lt hk) A ∪ partStep P ms k (Nat.lt_of_succ_lt hk) B)
            (hAne.mono Finset.subset_union_left) := by
          rw [AxisRect.bbox_union hAne hBne, ← hAbox, ← hBbox]
        exact AxisRect.bbox_inj_of_inGeneralPosition hP hMP (Finset.union_subset hAP hBP)
          hMne (hAne.mono Finset.subset_union_left) hdisjMAB (hMbox.symm.trans hboxAB)
      refine ⟨?_, ?_, ?_⟩
      · intro R hR
        rw [hnext] at hR
        rcases Finset.mem_insert.mp hR with rfl | hR'
        · have hpart_eq := partStep_succ_merge P ms k hk
          refine ⟨by rw [hpart_eq]; exact hAne.mono Finset.subset_union_left,
            by rw [hpart_eq]; exact Finset.union_subset hAP hBP, ?_⟩
          rw [AxisRect.bbox_congr hpart_eq
                (by rw [hpart_eq]; exact hAne.mono Finset.subset_union_left)
                (hAne.mono Finset.subset_union_left),
            AxisRect.bbox_union hAne hBne, ← hAbox, ← hBbox]
        · have hRne : R ≠ A.merge B := fun h ↦ hnotmem (h ▸ hR')
          have hRk : R ∈ ms.families ⟨k, Nat.lt_of_succ_lt hk⟩ :=
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).1
          have hpart_eq := partStep_succ_of_ne P ms k hk hRne
          rcases hbox_k R hRk with ⟨hRne', hRP, hRbox⟩
          refine ⟨by rw [hpart_eq]; exact hRne', by rw [hpart_eq]; exact hRP, ?_⟩
          rw [AxisRect.bbox_congr hpart_eq (by rw [hpart_eq]; exact hRne') hRne']
          exact hRbox
      · intro R S hR hS hRS
        rw [hnext] at hR hS
        rcases Finset.mem_insert.mp hR with rfl | hR' <;>
          rcases Finset.mem_insert.mp hS with rfl | hS'
        · exact absurd rfl hRS
        · have hSne : S ≠ A.merge B := fun h ↦ hnotmem (h ▸ hS')
          have hSdiff := Finset.mem_sdiff.mp hS'
          have hSdiff1 := Finset.mem_sdiff.mp hSdiff.1
          rw [partStep_succ_merge, partStep_succ_of_ne P ms k hk hSne]
          exact Finset.disjoint_union_left.mpr
            ⟨hdisj_k A S hA hSdiff1.1 (fun h ↦ hSdiff1.2 (Finset.mem_singleton.mpr h.symm)),
             hdisj_k B S hB hSdiff1.1 (fun h ↦ hSdiff.2 (Finset.mem_singleton.mpr h.symm))⟩
        · have hRne : R ≠ A.merge B := fun h ↦ hnotmem (h ▸ hR')
          have hRdiff := Finset.mem_sdiff.mp hR'
          have hRdiff1 := Finset.mem_sdiff.mp hRdiff.1
          rw [partStep_succ_merge, partStep_succ_of_ne P ms k hk hRne]
          exact Finset.disjoint_union_right.mpr
            ⟨hdisj_k R A hRdiff1.1 hA (Finset.mem_singleton.not.mp hRdiff1.2),
             hdisj_k R B hRdiff1.1 hB (Finset.mem_singleton.not.mp hRdiff.2)⟩
        · have hRne : R ≠ A.merge B := fun h ↦ hnotmem (h ▸ hR')
          have hSne : S ≠ A.merge B := fun h ↦ hnotmem (h ▸ hS')
          have hRk := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).1
          have hSk := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hS').1).1
          rw [partStep_succ_of_ne P ms k hk hRne, partStep_succ_of_ne P ms k hk hSne]
          exact hdisj_k R S hRk hSk hRS
      · rw [hnext, Finset.biUnion_insert, partStep_succ_merge]
        have heq_rest : (((ms.families ⟨k, Nat.lt_of_succ_lt hk⟩ \ {A}) \ {B}).biUnion
            (partStep P ms (k + 1) hk)) =
            ((ms.families ⟨k, Nat.lt_of_succ_lt hk⟩ \ {A}) \ {B}).biUnion
              (partStep P ms k (Nat.lt_of_succ_lt hk)) := by
          refine Finset.biUnion_congr rfl fun T hT ↦ ?_
          have hTne : T ≠ A.merge B := fun h ↦ hnotmem (h ▸ hT)
          exact partStep_succ_of_ne P ms k hk hTne
        rw [heq_rest]
        conv_rhs => rw [← hunion_k]
        ext q
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ((hqA | hqB) | ⟨T, ⟨⟨hT, _⟩, _⟩, hqT⟩)
          · exact ⟨A, hA, hqA⟩
          · exact ⟨B, hB, hqB⟩
          · exact ⟨T, hT, hqT⟩
        · rintro ⟨T, hT, hqT⟩
          by_cases hTA : T = A
          · subst hTA; exact Or.inl (Or.inl hqT)
          · by_cases hTB : T = B
            · subst hTB; exact Or.inl (Or.inr hqT)
            · exact Or.inr ⟨T, ⟨⟨hT, hTA⟩, hTB⟩, hqT⟩
  refine ⟨fun i R ↦ partStep P ms i.val i.isLt R, ?_, fun i ↦ (hbuild i.val i.isLt).1,
    fun i ↦ (hbuild i.val i.isLt).2.1, fun i ↦ (hbuild i.val i.isLt).2.2, ?_⟩
  · intro p hp
    have hex : ∃ q ∈ P, AxisRect.singleton q = AxisRect.singleton p := ⟨p, hp, rfl⟩
    simp only [partStep, hex, ↓reduceDIte, Finset.singleton_inj]
    exact AxisRect.singleton_inj.mp hex.choose_spec.2
  · intro k hk
    let A := Classical.choose (ms.step k hk)
    let B := Classical.choose (Classical.choose_spec (ms.step k hk))
    rcases Classical.choose_spec (Classical.choose_spec (ms.step k hk)) with ⟨hA, hB, hAB, hnext⟩
    refine ⟨A, B, hA, hB, hAB, hnext, partStep_succ_merge P ms k hk, fun T hT ↦ ?_⟩
    have hTne : T ≠ A.merge B := by
      intro h
      rcases (hbuild k (Nat.lt_of_succ_lt hk)).1 A hA with ⟨hAne, hAP, hAbox⟩
      rcases (hbuild k (Nat.lt_of_succ_lt hk)).1 B hB with ⟨hBne, hBP, hBbox⟩
      have hTdiff1 := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hT).1
      rcases (hbuild k (Nat.lt_of_succ_lt hk)).1 T hTdiff1.1 with ⟨hTne, hTP, hTbox⟩
      have hdisjTA := (hbuild k (Nat.lt_of_succ_lt hk)).2.1 T A hTdiff1.1 hA
        (Finset.mem_singleton.not.mp hTdiff1.2)
      have hdisjTB := (hbuild k (Nat.lt_of_succ_lt hk)).2.1 T B hTdiff1.1 hB
        (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hT).2)
      have hboxAB : A.merge B = AxisRect.bbox
          (partStep P ms k (Nat.lt_of_succ_lt hk) A ∪ partStep P ms k (Nat.lt_of_succ_lt hk) B)
          (hAne.mono Finset.subset_union_left) := by
        rw [AxisRect.bbox_union hAne hBne, ← hAbox, ← hBbox]
      exact AxisRect.bbox_inj_of_inGeneralPosition hP hTP (Finset.union_subset hAP hBP)
        hTne (hAne.mono Finset.subset_union_left)
        (Finset.disjoint_union_right.mpr ⟨hdisjTA, hdisjTB⟩)
        (hTbox.symm.trans (h.trans hboxAB))
    exact partStep_succ_of_ne P ms k hk hTne

/-- If `P` is in general position and `Q ⊆ P` is nonempty, then `tww(Q) ≤ tww(P)`. -/
theorem pointSetTwinWidth_le_of_subset {P Q : Finset Point2} (hP : InGeneralPosition P)
    (hQP : Q ⊆ P) (hQ : Q.Nonempty) :
    pointSetTwinWidth Q ≤ pointSetTwinWidth P := by
  classical
  have hPne : P.Nonempty := hQ.mono hQP
  rcases pointSetTwinWidth_spec hPne with ⟨ms, hms⟩
  rcases ms.exists_partitions hP with ⟨parts, hparts_init, hparts_box, hparts_disj, hparts_union,
    hparts_step⟩
  let d := pointSetTwinWidth P
  let L := P.card - 1
  have hL : L + 1 = P.card := Nat.sub_add_cancel hPne.card_pos
  let proj : Fin (L + 1) → Finset AxisRect := fun t ↦
    let idx : Fin P.card := ⟨t.val, by omega⟩
    (ms.families idx).biUnion fun R ↦
      if h : (parts idx R ∩ Q).Nonempty then {AxisRect.bbox (parts idx R ∩ Q) h} else ∅
  have hproj_mem : ∀ (t : Fin (L + 1)) (R' : AxisRect),
      R' ∈ proj t ↔ ∃ R ∈ ms.families ⟨t.val, by omega⟩,
        ∃ h : (parts ⟨t.val, by omega⟩ R ∩ Q).Nonempty,
          AxisRect.bbox (parts ⟨t.val, by omega⟩ R ∩ Q) h = R' := by
    intro t R'
    simp only [proj, Finset.mem_biUnion]
    constructor
    · rintro ⟨R, hR, hR'⟩
      split_ifs at hR' with h
      · exact ⟨R, hR, h, (Finset.mem_singleton.mp hR').symm⟩
      · simp at hR'
    · rintro ⟨R, hR, h, rfl⟩
      refine ⟨R, hR, ?_⟩
      simp [h]
  have hproj_inj : ∀ (t : Fin (L + 1)) {R₁ R₂ : AxisRect},
      R₁ ∈ ms.families ⟨t.val, by omega⟩ → R₂ ∈ ms.families ⟨t.val, by omega⟩ →
      ∀ (h₁ : (parts ⟨t.val, by omega⟩ R₁ ∩ Q).Nonempty)
        (h₂ : (parts ⟨t.val, by omega⟩ R₂ ∩ Q).Nonempty),
        AxisRect.bbox (parts ⟨t.val, by omega⟩ R₁ ∩ Q) h₁ =
          AxisRect.bbox (parts ⟨t.val, by omega⟩ R₂ ∩ Q) h₂ → R₁ = R₂ := by
    intro t R₁ R₂ hR₁ hR₂ h₁ h₂ hbox
    by_contra hne
    have hdisj := hparts_disj ⟨t.val, by omega⟩ R₁ R₂ hR₁ hR₂ hne
    have hdisjQ : Disjoint (parts ⟨t.val, by omega⟩ R₁ ∩ Q) (parts ⟨t.val, by omega⟩ R₂ ∩ Q) :=
      hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    exact AxisRect.bbox_inj_of_inGeneralPosition (hP.subset hQP)
      Finset.inter_subset_right Finset.inter_subset_right h₁ h₂ hdisjQ hbox
  have hproj_deg : ∀ (t : Fin (L + 1)) (R : AxisRect) (hR : R ∈ ms.families ⟨t.val, by omega⟩)
      (hRQ : (parts ⟨t.val, by omega⟩ R ∩ Q).Nonempty)
      (hmem : AxisRect.bbox (parts ⟨t.val, by omega⟩ R ∩ Q) hRQ ∈ proj t),
      (redGraph (proj t)).degree ⟨AxisRect.bbox (parts ⟨t.val, by omega⟩ R ∩ Q) hRQ, hmem⟩ ≤
        (redGraph (ms.families ⟨t.val, by omega⟩)).degree ⟨R, hR⟩ := by
    intro t R hR hRQ hmem
    rw [redGraph_degree_eq, redGraph_degree_eq]
    let idx : Fin P.card := ⟨t.val, by omega⟩
    let R' := AxisRect.bbox (parts idx R ∩ Q) hRQ
    have hle_R : R' ≤ R := by
      rcases hparts_box idx R hR with ⟨hRne, _, hRbox⟩
      rw [hRbox]
      exact AxisRect.bbox_mono hRQ Finset.inter_subset_left
    let pick : AxisRect → AxisRect := fun S' ↦
      if h : S' ∈ proj t then Classical.choose ((hproj_mem t S').mp h) else S'
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro S' hS'
      rcases Finset.mem_filter.mp hS' with ⟨hS'_mem, hS'_ne, hS'_hom⟩
      have hspec := Classical.choose_spec ((hproj_mem t S').mp hS'_mem)
      simp only [pick, hS'_mem, ↓reduceDIte]
      rcases hspec.2 with ⟨hSQ, hSbox⟩
      have hS := hspec.1
      have hSR : Classical.choose ((hproj_mem t S').mp hS'_mem) ≠ R := by
        intro h
        have hsub : parts ⟨t.val, by omega⟩ (Classical.choose ((hproj_mem t S').mp hS'_mem)) ∩ Q =
            parts ⟨t.val, by omega⟩ R ∩ Q := by rw [h]
        exact hS'_ne (hSbox.symm.trans (AxisRect.bbox_congr hsub hSQ hRQ))
      have hle_S : S' ≤ Classical.choose ((hproj_mem t S').mp hS'_mem) := by
        rcases hparts_box idx _ hS with ⟨hSne, _, hSbox0⟩
        calc S'
          _ = AxisRect.bbox (parts idx (Classical.choose ((hproj_mem t S').mp hS'_mem)) ∩ Q)
              hSQ := hSbox.symm
          _ ≤ AxisRect.bbox (parts idx (Classical.choose ((hproj_mem t S').mp hS'_mem)))
              hSne := AxisRect.bbox_mono hSQ Finset.inter_subset_left
          _ = Classical.choose ((hproj_mem t S').mp hS'_mem) := hSbox0.symm
      have hnot_hom : ¬ R.IsHomogeneous (Classical.choose ((hproj_mem t S').mp hS'_mem)) :=
        fun hhom ↦ hS'_hom (AxisRect.isHomogeneous_of_subrect hle_R hle_S hhom)
      exact Finset.mem_filter.mpr ⟨hS, hSR, hnot_hom⟩
    · intro S₁' hS₁' S₂' hS₂' heq
      have hS₁'_mem := (Finset.mem_filter.mp hS₁').1
      have hS₂'_mem := (Finset.mem_filter.mp hS₂').1
      simp only [pick, hS₁'_mem, hS₂'_mem, ↓reduceDIte] at heq
      have hspec₁ := Classical.choose_spec ((hproj_mem t S₁').mp hS₁'_mem)
      have hspec₂ := Classical.choose_spec ((hproj_mem t S₂').mp hS₂'_mem)
      rcases hspec₁.2 with ⟨_, hSbox₁⟩
      rcases hspec₂.2 with ⟨_, hSbox₂⟩
      have hsub_eq : parts ⟨t.val, by omega⟩
          (Classical.choose ((hproj_mem t S₁').mp hS₁'_mem)) ∩ Q =
          parts ⟨t.val, by omega⟩
            (Classical.choose ((hproj_mem t S₂').mp hS₂'_mem)) ∩ Q := by
        rw [heq]
      exact hSbox₁.symm.trans ((AxisRect.bbox_congr hsub_eq _ _).trans hSbox₂)
  let sms : StutterMergeSeq (Q.image AxisRect.singleton) d := {
    len := L
    families := proj
    init := by
      ext R'
      rw [hproj_mem]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨R, hR, hRQ, rfl⟩
        change R ∈ ms.families ⟨0, hPne.card_pos⟩ at hR
        rw [ms.init hPne.card_pos, Finset.mem_image] at hR
        rcases hR with ⟨p, hpP, rfl⟩
        have hp_eq := hparts_init p hpP
        have hpQ : p ∈ Q := by
          rcases hRQ with ⟨q, hq⟩
          change q ∈ parts ⟨0, hPne.card_pos⟩ (AxisRect.singleton p) ∩ Q at hq
          rw [hp_eq, Finset.mem_inter, Finset.mem_singleton] at hq
          rw [← hq.1]; exact hq.2
        refine ⟨p, hpQ, ?_⟩
        have hsing : parts ⟨0, hPne.card_pos⟩ (AxisRect.singleton p) ∩ Q = {p} := by
          rw [hp_eq]
          exact Finset.singleton_inter_of_mem hpQ
        exact (AxisRect.bbox_singleton p).symm.trans
          (AxisRect.bbox_congr hsing.symm (Finset.singleton_nonempty p) _)
      · rintro ⟨p, hpQ, rfl⟩
        have hp_eq := hparts_init p (hQP hpQ)
        have hsing : parts ⟨0, hPne.card_pos⟩ (AxisRect.singleton p) ∩ Q = {p} := by
          rw [hp_eq]
          exact Finset.singleton_inter_of_mem hpQ
        have hRQ : (parts ⟨0, hPne.card_pos⟩ (AxisRect.singleton p) ∩ Q).Nonempty := by
          rw [hsing]; exact Finset.singleton_nonempty p
        refine ⟨AxisRect.singleton p, ?_, hRQ, ?_⟩
        · change AxisRect.singleton p ∈ ms.families ⟨0, hPne.card_pos⟩
          rw [ms.init hPne.card_pos]; exact Finset.mem_image.mpr ⟨p, hQP hpQ, rfl⟩
        · change AxisRect.bbox (parts ⟨0, hPne.card_pos⟩ (AxisRect.singleton p) ∩ Q) _ =
            AxisRect.singleton p
          rw [AxisRect.bbox_congr hsing _ (Finset.singleton_nonempty p)]
          exact AxisRect.bbox_singleton p
    step := fun t ht ↦ by
      rcases hparts_step t (by omega) with ⟨A, B, hA, hB, hAB, hnext, hpartAB, hpartRest⟩
      let idx : Fin P.card := ⟨t, by omega⟩
      let idx' : Fin P.card := ⟨t + 1, by omega⟩
      by_cases hAQ : (parts idx A ∩ Q).Nonempty
      · by_cases hBQ : (parts idx B ∩ Q).Nonempty
        · right
          let A' := AxisRect.bbox (parts idx A ∩ Q) hAQ
          let B' := AxisRect.bbox (parts idx B ∩ Q) hBQ
          have hA'mem : A' ∈ proj ⟨t, Nat.lt_succ_of_lt ht⟩ :=
            (hproj_mem _ A').mpr ⟨A, hA, hAQ, rfl⟩
          have hB'mem : B' ∈ proj ⟨t, Nat.lt_succ_of_lt ht⟩ :=
            (hproj_mem _ B').mpr ⟨B, hB, hBQ, rfl⟩
          have hA'B' : A' ≠ B' := fun h ↦ hAB (hproj_inj ⟨t, Nat.lt_succ_of_lt ht⟩ hA hB hAQ hBQ h)
          have hABQ : (parts idx' (A.merge B) ∩ Q).Nonempty := by
            rw [hpartAB, Finset.union_inter_distrib_right]
            exact hAQ.mono Finset.subset_union_left
          have hmerge_eq : A'.merge B' = AxisRect.bbox (parts idx' (A.merge B) ∩ Q) hABQ := by
            have hu : parts idx' (A.merge B) ∩ Q = (parts idx A ∩ Q) ∪ (parts idx B ∩ Q) := by
              rw [hpartAB, Finset.union_inter_distrib_right]
            rw [AxisRect.bbox_congr hu hABQ (hAQ.mono Finset.subset_union_left),
              AxisRect.bbox_union hAQ hBQ]
          have hproj_next : proj ⟨t + 1, Nat.succ_lt_succ ht⟩ =
              insert (A'.merge B') ((proj ⟨t, Nat.lt_succ_of_lt ht⟩ \ {A'}) \ {B'}) := by
            ext R'
            rw [hproj_mem, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_sdiff,
              Finset.mem_singleton, Finset.mem_singleton, hproj_mem]
            constructor
            · rintro ⟨R, hR, hRQ, rfl⟩
              rw [hnext] at hR
              rcases Finset.mem_insert.mp hR with rfl | hRdiff
              · exact Or.inl hmerge_eq.symm
              · have hRdiff1 := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hRdiff).1
                have hRk : R ∈ ms.families idx := hRdiff1.1
                have hRA : R ≠ A := Finset.mem_singleton.not.mp hRdiff1.2
                have hRB : R ≠ B := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hRdiff).2
                have hpart_eq : parts idx' R = parts idx R := hpartRest R hRdiff
                have hRQ0 : (parts idx R ∩ Q).Nonempty := by rwa [← hpart_eq]
                refine Or.inr ⟨⟨⟨R, hRk, hRQ0, ?_⟩, ?_⟩, ?_⟩
                · exact AxisRect.bbox_congr (by rw [hpart_eq]) hRQ0 hRQ
                · intro h
                  have h' : AxisRect.bbox (parts idx R ∩ Q) hRQ0 = A' := by
                    rw [← h, AxisRect.bbox_congr (by rw [hpart_eq]) hRQ0 hRQ]
                  exact hRA (hproj_inj ⟨t, Nat.lt_succ_of_lt ht⟩ hRk hA hRQ0 hAQ h')
                · intro h
                  have h' : AxisRect.bbox (parts idx R ∩ Q) hRQ0 = B' := by
                    rw [← h, AxisRect.bbox_congr (by rw [hpart_eq]) hRQ0 hRQ]
                  exact hRB (hproj_inj ⟨t, Nat.lt_succ_of_lt ht⟩ hRk hB hRQ0 hBQ h')
            · rintro (rfl | ⟨⟨⟨R, hRk, hRQ0, rfl⟩, hRA'⟩, hRB'⟩)
              · exact ⟨A.merge B, by rw [hnext]; exact Finset.mem_insert_self _ _, hABQ,
                  hmerge_eq.symm⟩
              · have hRA : R ≠ A := fun h ↦ hRA' (by subst h; rfl)
                have hRB : R ≠ B := fun h ↦ hRB' (by subst h; rfl)
                have hRdiff : R ∈ (ms.families idx \ {A}) \ {B} :=
                  Finset.mem_sdiff.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨hRk, Finset.mem_singleton.not.mpr hRA⟩,
                      Finset.mem_singleton.not.mpr hRB⟩
                have hpart_eq := hpartRest R hRdiff
                have hRQ1 : (parts idx' R ∩ Q).Nonempty := by rwa [hpart_eq]
                refine ⟨R, by rw [hnext]; exact Finset.mem_insert_of_mem hRdiff, hRQ1, ?_⟩
                exact AxisRect.bbox_congr (by rw [hpart_eq]) hRQ1 hRQ0
          have hnot_in : A'.merge B' ∉ (proj ⟨t, Nat.lt_succ_of_lt ht⟩ \ {A'}) \ {B'} := by
            intro hmem
            have hmem1 := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1
            have hnotA' : A'.merge B' ≠ A' := Finset.mem_singleton.not.mp hmem1.2
            have hnotB' : A'.merge B' ≠ B' :=
              Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hmem).2
            rcases (hproj_mem ⟨t, Nat.lt_succ_of_lt ht⟩ (A'.merge B')).mp hmem1.1 with
              ⟨R, hRk, hRQ0, hRbox⟩
            have hRA : R ≠ A := fun h ↦ hnotA' (by rw [← hRbox]; subst h; rfl)
            have hRB : R ≠ B := fun h ↦ hnotB' (by rw [← hRbox]; subst h; rfl)
            have hdisj_union : Disjoint (parts idx R ∩ Q) (parts idx' (A.merge B) ∩ Q) := by
              rw [hpartAB, Finset.union_inter_distrib_right]
              exact Finset.disjoint_union_right.mpr
                ⟨(hparts_disj idx R A hRk hA hRA).mono
                    Finset.inter_subset_left Finset.inter_subset_left,
                 (hparts_disj idx R B hRk hB hRB).mono
                    Finset.inter_subset_left Finset.inter_subset_left⟩
            exact AxisRect.bbox_inj_of_inGeneralPosition (hP.subset hQP)
              Finset.inter_subset_right Finset.inter_subset_right hRQ0 hABQ hdisj_union
              (hRbox.trans hmerge_eq)
          have hcard_drop : (proj ⟨t + 1, Nat.succ_lt_succ ht⟩).card =
              (proj ⟨t, Nat.lt_succ_of_lt ht⟩).card - 1 := by
            rw [hproj_next, Finset.card_insert_of_notMem hnot_in,
              Finset.card_sdiff_of_subset (by simp [hB'mem, hA'B'.symm]),
              Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hA'mem)]
            simp only [Finset.card_singleton]
            have h2 : 2 ≤ (proj ⟨t, Nat.lt_succ_of_lt ht⟩).card :=
              Finset.one_lt_card.mpr ⟨A', hA'mem, B', hB'mem, hA'B'⟩
            omega
          exact ⟨A', B', hA'mem, hB'mem, hA'B', hproj_next, hcard_drop⟩
        · -- `hAQ` nonempty, `hBQ` empty -> stutter!
          left
          ext R'
          rw [hproj_mem, hproj_mem]
          constructor
          · rintro ⟨R, hR, hRQ, rfl⟩
            rw [hnext] at hR
            rcases Finset.mem_insert.mp hR with rfl | hRdiff
            · have hu : parts idx' (A.merge B) ∩ Q = parts idx A ∩ Q := by
                rw [hpartAB, Finset.union_inter_distrib_right,
                  Finset.not_nonempty_iff_eq_empty.mp hBQ, Finset.union_empty]
              exact ⟨A, hA, hAQ, AxisRect.bbox_congr hu.symm hAQ hRQ⟩
            · have hRk := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hRdiff).1).1
              have hpart_eq := hpartRest R hRdiff
              have hRQ0 : (parts idx R ∩ Q).Nonempty := by rwa [← hpart_eq]
              exact ⟨R, hRk, hRQ0, AxisRect.bbox_congr (by rw [hpart_eq]) hRQ0 hRQ⟩
          · rintro ⟨R, hRk, hRQ0, rfl⟩
            by_cases hRA : R = A
            · subst hRA
              have hu : parts idx' (R.merge B) ∩ Q = parts idx R ∩ Q := by
                rw [hpartAB, Finset.union_inter_distrib_right,
                  Finset.not_nonempty_iff_eq_empty.mp hBQ, Finset.union_empty]
              have hRQ1 : (parts idx' (R.merge B) ∩ Q).Nonempty := by rwa [hu]
              refine ⟨R.merge B, by rw [hnext]; exact Finset.mem_insert_self _ _,
                hRQ1, AxisRect.bbox_congr hu hRQ1 hRQ0⟩
            · by_cases hRB : R = B
              · subst hRB; exact absurd hRQ0 hBQ
              · have hRdiff : R ∈ (ms.families idx \ {A}) \ {B} :=
                  Finset.mem_sdiff.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨hRk, Finset.mem_singleton.not.mpr hRA⟩,
                      Finset.mem_singleton.not.mpr hRB⟩
                have hpart_eq := hpartRest R hRdiff
                have hRQ1 : (parts idx' R ∩ Q).Nonempty := by rwa [hpart_eq]
                refine ⟨R, by rw [hnext]; exact Finset.mem_insert_of_mem hRdiff,
                  hRQ1, AxisRect.bbox_congr (by rw [hpart_eq]) hRQ1 hRQ0⟩
      · -- `hAQ` empty -> stutter!
        left
        ext R'
        rw [hproj_mem, hproj_mem]
        constructor
        · rintro ⟨R, hR, hRQ, rfl⟩
          rw [hnext] at hR
          rcases Finset.mem_insert.mp hR with rfl | hRdiff
          · have hu : parts idx' (A.merge B) ∩ Q = parts idx B ∩ Q := by
              rw [hpartAB, Finset.union_inter_distrib_right,
                Finset.not_nonempty_iff_eq_empty.mp hAQ, Finset.empty_union]
            have hBQ : (parts idx B ∩ Q).Nonempty := by rwa [← hu]
            exact ⟨B, hB, hBQ, AxisRect.bbox_congr hu.symm hBQ hRQ⟩
          · have hRk := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hRdiff).1).1
            have hpart_eq := hpartRest R hRdiff
            have hRQ0 : (parts idx R ∩ Q).Nonempty := by rwa [← hpart_eq]
            exact ⟨R, hRk, hRQ0, AxisRect.bbox_congr (by rw [hpart_eq]) hRQ0 hRQ⟩
        · rintro ⟨R, hRk, hRQ0, rfl⟩
          by_cases hRA : R = A
          · subst hRA; exact absurd hRQ0 hAQ
          · by_cases hRB : R = B
            · subst hRB
              have hu : parts idx' (A.merge R) ∩ Q = parts idx R ∩ Q := by
                rw [hpartAB, Finset.union_inter_distrib_right,
                  Finset.not_nonempty_iff_eq_empty.mp hAQ, Finset.empty_union]
              have hRQ1 : (parts idx' (A.merge R) ∩ Q).Nonempty := by rwa [hu]
              refine ⟨A.merge R, by rw [hnext]; exact Finset.mem_insert_self _ _,
                hRQ1, AxisRect.bbox_congr hu hRQ1 hRQ0⟩
            · have hRdiff : R ∈ (ms.families idx \ {A}) \ {B} :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hRk, Finset.mem_singleton.not.mpr hRA⟩,
                  Finset.mem_singleton.not.mpr hRB⟩
              have hpart_eq := hpartRest R hRdiff
              have hRQ1 : (parts idx' R ∩ Q).Nonempty := by rwa [hpart_eq]
              refine ⟨R, by rw [hnext]; exact Finset.mem_insert_of_mem hRdiff,
                hRQ1, AxisRect.bbox_congr (by rw [hpart_eq]) hRQ1 hRQ0⟩
    final_card := by
      have hfinal := ms.final_card hPne.card_pos
      rcases Finset.card_eq_one.mp hfinal with ⟨Rlast, hRlast⟩
      let ilast : Fin P.card := ⟨P.card - 1, Nat.sub_lt hPne.card_pos Nat.one_pos⟩
      have hRlast_part : parts ilast Rlast = P := by
        have hu := hparts_union ilast
        rw [hRlast, Finset.singleton_biUnion] at hu
        exact hu
      have hRQ_last : (parts ilast Rlast ∩ Q).Nonempty := by
        rw [hRlast_part, Finset.inter_eq_right.mpr hQP]
        exact hQ
      have hproj_last : proj ⟨L, Nat.lt_succ_self L⟩ =
          {AxisRect.bbox (parts ilast Rlast ∩ Q) hRQ_last} := by
        ext R'
        rw [hproj_mem]
        simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨R, hR, _, rfl⟩
          have hR_eq : R = Rlast := by
            have hR' : R ∈ ms.families ilast := hR
            rw [hRlast, Finset.mem_singleton] at hR'
            exact hR'
          subst hR_eq
          exact AxisRect.bbox_congr rfl _ _
        · rintro rfl
          refine ⟨Rlast, ?_, hRQ_last, rfl⟩
          change Rlast ∈ ms.families ilast
          rw [hRlast]; exact Finset.mem_singleton_self _
      rw [hproj_last, Finset.card_singleton]
    wide := fun t R' hR' ↦ by
      rcases (hproj_mem t R').mp hR' with ⟨R, hR, hRQ, rfl⟩
      exact lt_of_le_of_lt (hproj_deg t R hR hRQ hR') (hms ⟨t.val, by omega⟩ R hR)
  }
  rcases mergeSequence_of_stutter sms with ⟨msQ, hmsQ⟩
  exact pointSetTwinWidth_le hQ hmsQ

/-! ### 2. Symmetries and Pattern Containment -/

private theorem card_image_nonHomogeneous_le (ℱ : Finset AxisRect) (g : AxisRect → AxisRect)
    (R : AxisRect) (hhom_imp : ∀ S ∈ ℱ, R.IsHomogeneous S → (g R).IsHomogeneous (g S)) :
    ((ℱ.image g).filter fun S' ↦ S' ≠ g R ∧ ¬ (g R).IsHomogeneous S').card ≤
      (ℱ.filter fun S ↦ S ≠ R ∧ ¬ R.IsHomogeneous S).card := by
  classical
  let pick : AxisRect → AxisRect := fun S' ↦
    if h : S' ∈ ℱ.image g then Classical.choose (Finset.mem_image.mp h) else S'
  refine Finset.card_le_card_of_injOn pick ?_ ?_
  · intro S' hS'
    rcases Finset.mem_filter.mp hS' with ⟨hS'_mem, hS'_ne, hS'_hom⟩
    have hspec := Classical.choose_spec (Finset.mem_image.mp hS'_mem)
    simp only [pick, hS'_mem, ↓reduceDIte]
    refine Finset.mem_filter.mpr ⟨hspec.1, fun h ↦ hS'_ne (by rw [← hspec.2, h]), fun hhom ↦ ?_⟩
    apply hS'_hom
    rw [← hspec.2]
    exact hhom_imp _ hspec.1 hhom
  · intro S₁' hS₁' S₂' hS₂' heq
    have hS₁'_mem := (Finset.mem_filter.mp hS₁').1
    have hS₂'_mem := (Finset.mem_filter.mp hS₂').1
    simp only [pick, hS₁'_mem, hS₂'_mem, ↓reduceDIte] at heq
    have hspec₁ := Classical.choose_spec (Finset.mem_image.mp hS₁'_mem)
    have hspec₂ := Classical.choose_spec (Finset.mem_image.mp hS₂'_mem)
    rw [← hspec₁.2, ← hspec₂.2, heq]

/-- If `f : Point2 → Point2` strictly preserves both `x`- and `y`-coordinates on `P`, then
`tww(P.image f) ≤ tww(P)`. -/
theorem pointSetTwinWidth_le_of_coordMono {P : Finset Point2} (hP : P.Nonempty)
    {f : Point2 → Point2}
    (hfx : ∀ p ∈ P, ∀ q ∈ P, xCoord p < xCoord q ↔ xCoord (f p) < xCoord (f q))
    (hfy : ∀ p ∈ P, ∀ q ∈ P, yCoord p < yCoord q ↔ yCoord (f p) < yCoord (f q)) :
    pointSetTwinWidth (P.image f) ≤ pointSetTwinWidth P := by
  classical
  have hfinj : Set.InjOn f P := by
    intro p hp q hq heq
    by_contra hpq
    have hx_eq : xCoord (f p) = xCoord (f q) := congrArg xCoord heq
    have hy_eq : yCoord (f p) = yCoord (f q) := congrArg yCoord heq
    have hx_p : xCoord p = xCoord q := by
      rcases lt_trichotomy (xCoord p) (xCoord q) with h | h | h
      · exact absurd ((hfx p hp q hq).mp h) (by rw [hx_eq]; exact lt_irrefl _)
      · exact h
      · exact absurd ((hfx q hq p hp).mp h) (by rw [hx_eq]; exact lt_irrefl _)
    have hy_p : yCoord p = yCoord q := by
      rcases lt_trichotomy (yCoord p) (yCoord q) with h | h | h
      · exact absurd ((hfy p hp q hq).mp h) (by rw [hy_eq]; exact lt_irrefl _)
      · exact h
      · exact absurd ((hfy q hq p hp).mp h) (by rw [hy_eq]; exact lt_irrefl _)
    exact hpq (point2_ext hx_p hy_p)
  have hcard_img : (P.image f).card = P.card := Finset.card_image_of_injOn hfinj
  have hImgNe : (P.image f).Nonempty := hP.image f
  rcases pointSetTwinWidth_spec hP with ⟨ms, hms⟩
  let mapX : ℝ → ℝ := fun x ↦
    if h : ∃ p ∈ P, xCoord p = x then xCoord (f h.choose) else x
  let mapY : ℝ → ℝ := fun y ↦
    if h : ∃ p ∈ P, yCoord p = y then yCoord (f h.choose) else y
  have hmapX_apply : ∀ p ∈ P, mapX (xCoord p) = xCoord (f p) := by
    intro p hp
    have hex : ∃ q ∈ P, xCoord q = xCoord p := ⟨p, hp, rfl⟩
    simp only [mapX, hex, ↓reduceDIte]
    have hqP : hex.choose ∈ P := hex.choose_spec.1
    have hqx : xCoord hex.choose = xCoord p := hex.choose_spec.2
    rcases lt_trichotomy (xCoord (f hex.choose)) (xCoord (f p)) with hlt | heq | hgt
    · exact absurd ((hfx hex.choose hqP p hp).mpr hlt) (by rw [hqx]; exact lt_irrefl _)
    · exact heq
    · exact absurd ((hfx p hp hex.choose hqP).mpr hgt) (by rw [hqx]; exact lt_irrefl _)
  have hmapY_apply : ∀ p ∈ P, mapY (yCoord p) = yCoord (f p) := by
    intro p hp
    have hex : ∃ q ∈ P, yCoord q = yCoord p := ⟨p, hp, rfl⟩
    simp only [mapY, hex, ↓reduceDIte]
    have hqP : hex.choose ∈ P := hex.choose_spec.1
    have hqy : yCoord hex.choose = yCoord p := hex.choose_spec.2
    rcases lt_trichotomy (yCoord (f hex.choose)) (yCoord (f p)) with hlt | heq | hgt
    · exact absurd ((hfy hex.choose hqP p hp).mpr hlt) (by rw [hqy]; exact lt_irrefl _)
    · exact heq
    · exact absurd ((hfy p hp hex.choose hqP).mpr hgt) (by rw [hqy]; exact lt_irrefl _)
  have hmapX_lt : ∀ {x₁ x₂ : ℝ},
      (∃ p ∈ P, xCoord p = x₁) → (∃ q ∈ P, xCoord q = x₂) →
        (mapX x₁ < mapX x₂ ↔ x₁ < x₂) := by
    rintro x₁ x₂ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    rw [hmapX_apply p hp, hmapX_apply q hq]
    exact (hfx p hp q hq).symm
  have hmapY_lt : ∀ {y₁ y₂ : ℝ},
      (∃ p ∈ P, yCoord p = y₁) → (∃ q ∈ P, yCoord q = y₂) →
        (mapY y₁ < mapY y₂ ↔ y₁ < y₂) := by
    rintro y₁ y₂ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    rw [hmapY_apply p hp, hmapY_apply q hq]
    exact (hfy p hp q hq).symm
  have hmapX_le : ∀ {x₁ x₂ : ℝ},
      (∃ p ∈ P, xCoord p = x₁) → (∃ q ∈ P, xCoord q = x₂) →
        (mapX x₁ ≤ mapX x₂ ↔ x₁ ≤ x₂) := by
    intro x₁ x₂ hx₁ hx₂
    rw [← not_lt, ← not_lt, hmapX_lt hx₂ hx₁]
  have hmapY_le : ∀ {y₁ y₂ : ℝ},
      (∃ p ∈ P, yCoord p = y₁) → (∃ q ∈ P, yCoord q = y₂) →
        (mapY y₁ ≤ mapY y₂ ↔ y₁ ≤ y₂) := by
    intro y₁ y₂ hy₁ hy₂
    rw [← not_lt, ← not_lt, hmapY_lt hy₂ hy₁]
  let mapRect : AxisRect → AxisRect := fun R ↦
    { xMin := mapX R.xMin
      xMax := max (mapX R.xMin) (mapX R.xMax)
      yMin := mapY R.yMin
      yMax := max (mapY R.yMin) (mapY R.yMax)
      hx := le_max_left _ _
      hy := le_max_left _ _ }
  have hcoords_in_P : ∀ (k : ℕ) (hk : k < P.card) (R : AxisRect), R ∈ ms.families ⟨k, hk⟩ →
      (∃ p ∈ P, xCoord p = R.xMin) ∧ (∃ p ∈ P, xCoord p = R.xMax) ∧
      (∃ p ∈ P, yCoord p = R.yMin) ∧ (∃ p ∈ P, yCoord p = R.yMax) := by
    intro k
    induction k with
    | zero =>
      intro hk R hR
      rw [ms.init hk] at hR
      rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    | succ k ihk =>
      intro hk R hR
      rcases ms.step k hk with ⟨A, B, hA, hB, _, hnext⟩
      rw [hnext] at hR
      rcases Finset.mem_insert.mp hR with rfl | hR'
      · rcases ihk (Nat.lt_of_succ_lt hk) A hA with
          ⟨⟨p₁, hp₁, hx₁⟩, ⟨p₂, hp₂, hx₂⟩, ⟨p₃, hp₃, hy₃⟩, ⟨p₄, hp₄, hy₄⟩⟩
        rcases ihk (Nat.lt_of_succ_lt hk) B hB with
          ⟨⟨q₁, hq₁, hxq₁⟩, ⟨q₂, hq₂, hxq₂⟩, ⟨q₃, hq₃, hyq₃⟩, ⟨q₄, hq₄, hyq₄⟩⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rcases le_total A.xMin B.xMin with h | h
          · exact ⟨p₁, hp₁, hx₁.trans (min_eq_left h).symm⟩
          · exact ⟨q₁, hq₁, hxq₁.trans (min_eq_right h).symm⟩
        · rcases le_total A.xMax B.xMax with h | h
          · exact ⟨q₂, hq₂, hxq₂.trans (max_eq_right h).symm⟩
          · exact ⟨p₂, hp₂, hx₂.trans (max_eq_left h).symm⟩
        · rcases le_total A.yMin B.yMin with h | h
          · exact ⟨p₃, hp₃, hy₃.trans (min_eq_left h).symm⟩
          · exact ⟨q₃, hq₃, hyq₃.trans (min_eq_right h).symm⟩
        · rcases le_total A.yMax B.yMax with h | h
          · exact ⟨q₄, hq₄, hyq₄.trans (max_eq_right h).symm⟩
          · exact ⟨p₄, hp₄, hy₄.trans (max_eq_left h).symm⟩
      · exact ihk (Nat.lt_of_succ_lt hk) R (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).1
  have hmapRect_xMax : ∀ {R : AxisRect},
      (∃ p ∈ P, xCoord p = R.xMin) → (∃ p ∈ P, xCoord p = R.xMax) →
        (mapRect R).xMax = mapX R.xMax := by
    intro R hx1 hx2
    exact max_eq_right ((hmapX_le hx1 hx2).mpr R.hx)
  have hmapRect_yMax : ∀ {R : AxisRect},
      (∃ p ∈ P, yCoord p = R.yMin) → (∃ p ∈ P, yCoord p = R.yMax) →
        (mapRect R).yMax = mapY R.yMax := by
    intro R hy1 hy2
    exact max_eq_right ((hmapY_le hy1 hy2).mpr R.hy)
  have hmapRect_sing : ∀ p ∈ P, mapRect (AxisRect.singleton p) = AxisRect.singleton (f p) := by
    intro p hp
    ext <;> simp [mapRect, AxisRect.singleton_def, hmapX_apply p hp, hmapY_apply p hp]
  have hmapRect_merge : ∀ {A B : AxisRect},
      (∃ p ∈ P, xCoord p = A.xMin) → (∃ p ∈ P, xCoord p = A.xMax) →
      (∃ p ∈ P, yCoord p = A.yMin) → (∃ p ∈ P, yCoord p = A.yMax) →
      (∃ q ∈ P, xCoord q = B.xMin) → (∃ q ∈ P, xCoord q = B.xMax) →
      (∃ q ∈ P, yCoord q = B.yMin) → (∃ q ∈ P, yCoord q = B.yMax) →
      mapRect (A.merge B) = (mapRect A).merge (mapRect B) := by
    intro A B hxA1 hxA2 hyA1 hyA2 hxB1 hxB2 hyB1 hyB2
    have hxM1 : ∃ p ∈ P, xCoord p = (A.merge B).xMin := by
      rcases le_total A.xMin B.xMin with h | h
      · rcases hxA1 with ⟨p, hp, hx⟩; exact ⟨p, hp, hx.trans (min_eq_left h).symm⟩
      · rcases hxB1 with ⟨q, hq, hx⟩; exact ⟨q, hq, hx.trans (min_eq_right h).symm⟩
    have hxM2 : ∃ p ∈ P, xCoord p = (A.merge B).xMax := by
      rcases le_total A.xMax B.xMax with h | h
      · rcases hxB2 with ⟨q, hq, hx⟩; exact ⟨q, hq, hx.trans (max_eq_right h).symm⟩
      · rcases hxA2 with ⟨p, hp, hx⟩; exact ⟨p, hp, hx.trans (max_eq_left h).symm⟩
    have hyM1 : ∃ p ∈ P, yCoord p = (A.merge B).yMin := by
      rcases le_total A.yMin B.yMin with h | h
      · rcases hyA1 with ⟨p, hp, hy⟩; exact ⟨p, hp, hy.trans (min_eq_left h).symm⟩
      · rcases hyB1 with ⟨q, hq, hy⟩; exact ⟨q, hq, hy.trans (min_eq_right h).symm⟩
    have hyM2 : ∃ p ∈ P, yCoord p = (A.merge B).yMax := by
      rcases le_total A.yMax B.yMax with h | h
      · rcases hyB2 with ⟨q, hq, hy⟩; exact ⟨q, hq, hy.trans (max_eq_right h).symm⟩
      · rcases hyA2 with ⟨p, hp, hy⟩; exact ⟨p, hp, hy.trans (max_eq_left h).symm⟩
    ext
    · simp only [mapRect, AxisRect.merge_xMin]
      rcases le_total A.xMin B.xMin with h | h
      · rw [min_eq_left h, min_eq_left ((hmapX_le hxA1 hxB1).mpr h)]
      · rw [min_eq_right h, min_eq_right ((hmapX_le hxB1 hxA1).mpr h)]
    · rw [AxisRect.merge_xMax, hmapRect_xMax hxM1 hxM2,
        hmapRect_xMax hxA1 hxA2, hmapRect_xMax hxB1 hxB2]
      simp only [AxisRect.merge_xMax]
      rcases le_total A.xMax B.xMax with h | h
      · rw [max_eq_right h, max_eq_right ((hmapX_le hxA2 hxB2).mpr h)]
      · rw [max_eq_left h, max_eq_left ((hmapX_le hxB2 hxA2).mpr h)]
    · simp only [mapRect, AxisRect.merge_yMin]
      rcases le_total A.yMin B.yMin with h | h
      · rw [min_eq_left h, min_eq_left ((hmapY_le hyA1 hyB1).mpr h)]
      · rw [min_eq_right h, min_eq_right ((hmapY_le hyB1 hyA1).mpr h)]
    · rw [AxisRect.merge_yMax, hmapRect_yMax hyM1 hyM2,
        hmapRect_yMax hyA1 hyA2, hmapRect_yMax hyB1 hyB2]
      simp only [AxisRect.merge_yMax]
      rcases le_total A.yMax B.yMax with h | h
      · rw [max_eq_right h, max_eq_right ((hmapY_le hyA2 hyB2).mpr h)]
      · rw [max_eq_left h, max_eq_left ((hmapY_le hyB2 hyA2).mpr h)]
  have hmapRect_inj : ∀ {A B : AxisRect},
      (∃ p ∈ P, xCoord p = A.xMin) → (∃ p ∈ P, xCoord p = A.xMax) →
      (∃ p ∈ P, yCoord p = A.yMin) → (∃ p ∈ P, yCoord p = A.yMax) →
      (∃ q ∈ P, xCoord q = B.xMin) → (∃ q ∈ P, xCoord q = B.xMax) →
      (∃ q ∈ P, yCoord q = B.yMin) → (∃ q ∈ P, yCoord q = B.yMax) →
      mapRect A = mapRect B → A = B := by
    intro A B hxA1 hxA2 hyA1 hyA2 hxB1 hxB2 hyB1 hyB2 heq
    have h1 := congrArg AxisRect.xMin heq
    have h2 := congrArg AxisRect.xMax heq
    rw [hmapRect_xMax hxA1 hxA2, hmapRect_xMax hxB1 hxB2] at h2
    have h3 := congrArg AxisRect.yMin heq
    have h4 := congrArg AxisRect.yMax heq
    rw [hmapRect_yMax hyA1 hyA2, hmapRect_yMax hyB1 hyB2] at h4
    ext
    · exact le_antisymm ((hmapX_le hxA1 hxB1).mp (le_of_eq h1))
        ((hmapX_le hxB1 hxA1).mp (le_of_eq h1.symm))
    · exact le_antisymm ((hmapX_le hxA2 hxB2).mp (le_of_eq h2))
        ((hmapX_le hxB2 hxA2).mp (le_of_eq h2.symm))
    · exact le_antisymm ((hmapY_le hyA1 hyB1).mp (le_of_eq h3))
        ((hmapY_le hyB1 hyA1).mp (le_of_eq h3.symm))
    · exact le_antisymm ((hmapY_le hyA2 hyB2).mp (le_of_eq h4))
        ((hmapY_le hyB2 hyA2).mp (le_of_eq h4.symm))
  have hmapRect_hom : ∀ {A B : AxisRect},
      (∃ p ∈ P, xCoord p = A.xMin) → (∃ p ∈ P, xCoord p = A.xMax) →
      (∃ p ∈ P, yCoord p = A.yMin) → (∃ p ∈ P, yCoord p = A.yMax) →
      (∃ q ∈ P, xCoord q = B.xMin) → (∃ q ∈ P, xCoord q = B.xMax) →
      (∃ q ∈ P, yCoord q = B.yMin) → (∃ q ∈ P, yCoord q = B.yMax) →
      ((mapRect A).IsHomogeneous (mapRect B) ↔ A.IsHomogeneous B) := by
    intro A B hxA1 hxA2 hyA1 hyA2 hxB1 hxB2 hyB1 hyB2
    simp only [AxisRect.IsHomogeneous_def]
    rw [hmapRect_xMax hxA1 hxA2, hmapRect_xMax hxB1 hxB2,
      hmapRect_yMax hyA1 hyA2, hmapRect_yMax hyB1 hyB2]
    dsimp only [mapRect]
    rw [hmapX_lt hxA2 hxB1, hmapX_lt hxB2 hxA1, hmapY_lt hyA2 hyB1, hmapY_lt hyB2 hyA1]
  let msImg : MergeSequence (P.image f) := {
    families := fun i ↦ (ms.families (i.cast hcard_img)).image mapRect
    init := fun h ↦ by
      change (ms.families ⟨0, hcard_img ▸ h⟩).image mapRect = _
      rw [ms.init (hcard_img ▸ h), Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun p hp ↦ hmapRect_sing p hp
    step := fun i hi ↦ by
      rcases ms.step i (hcard_img ▸ hi) with ⟨A, B, hA, hB, hAB, hnext⟩
      rcases hcoords_in_P i _ A hA with ⟨hxA1, hxA2, hyA1, hyA2⟩
      rcases hcoords_in_P i _ B hB with ⟨hxB1, hxB2, hyB1, hyB2⟩
      refine ⟨mapRect A, mapRect B, Finset.mem_image_of_mem _ hA, Finset.mem_image_of_mem _ hB,
        fun h ↦ hAB (hmapRect_inj hxA1 hxA2 hyA1 hyA2 hxB1 hxB2 hyB1 hyB2 h), ?_⟩
      have hcast_succ : ((⟨i + 1, hi⟩ : Fin (P.image f).card).cast hcard_img) =
          ⟨i + 1, hcard_img ▸ hi⟩ := rfl
      rw [hcast_succ, hnext, Finset.image_insert,
        hmapRect_merge hxA1 hxA2 hyA1 hyA2 hxB1 hxB2 hyB1 hyB2]
      congr 1
      ext R'
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨R, ⟨⟨hR, hRA⟩, hRB⟩, rfl⟩
        rcases hcoords_in_P i _ R hR with ⟨hxR1, hxR2, hyR1, hyR2⟩
        exact ⟨⟨⟨R, hR, rfl⟩,
          fun h ↦ hRA (hmapRect_inj hxR1 hxR2 hyR1 hyR2 hxA1 hxA2 hyA1 hyA2 h)⟩,
          fun h ↦ hRB (hmapRect_inj hxR1 hxR2 hyR1 hyR2 hxB1 hxB2 hyB1 hyB2 h)⟩
      · rintro ⟨⟨⟨R, hR, rfl⟩, hRA⟩, hRB⟩
        exact ⟨R, ⟨⟨hR, fun h ↦ hRA (congrArg mapRect h)⟩, fun h ↦ hRB (congrArg mapRect h)⟩, rfl⟩
    final_card := fun h ↦ by
      have hcast_last : ((⟨(P.image f).card - 1, Nat.sub_lt h Nat.one_pos⟩ :
          Fin (P.image f).card).cast hcard_img) =
          ⟨P.card - 1, Nat.sub_lt (hcard_img ▸ h) Nat.one_pos⟩ := by
        ext; simp [hcard_img]
      rw [hcast_last]
      rcases Finset.card_eq_one.mp (ms.final_card (hcard_img ▸ h)) with ⟨Rlast, hRlast⟩
      rw [hRlast, Finset.image_singleton, Finset.card_singleton]
  }
  refine pointSetTwinWidth_le hImgNe (ms := msImg) fun i R' hR' ↦ ?_
  rcases Finset.mem_image.mp hR' with ⟨R, hR, rfl⟩
  have hi_lt : i.val < P.card := hcard_img ▸ i.isLt
  rcases hcoords_in_P i.val hi_lt R hR with ⟨hxR1, hxR2, hyR1, hyR2⟩
  rw [redGraph_degree_eq]
  have hdeg_le : (((ms.families (i.cast hcard_img)).image mapRect).filter fun S' ↦
      S' ≠ mapRect R ∧ ¬ (mapRect R).IsHomogeneous S').card ≤
      ((ms.families (i.cast hcard_img)).filter fun S ↦ S ≠ R ∧ ¬ R.IsHomogeneous S).card := by
    refine card_image_nonHomogeneous_le _ mapRect R fun S hS hhom ↦ ?_
    rcases hcoords_in_P i.val hi_lt S hS with ⟨hxS1, hxS2, hyS1, hyS2⟩
    exact (hmapRect_hom hxR1 hxR2 hyR1 hyR2 hxS1 hxS2 hyS1 hyS2).mpr hhom
  have hlt := hms (i.cast hcard_img) R hR
  rw [redGraph_degree_eq] at hlt
  exact lt_of_le_of_lt hdeg_le hlt

/-- If `τ` contains `π`, then `tww(π) ≤ tww(τ)`. -/
theorem permTwinWidth_le_of_contains {n k : ℕ}
    {τ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)}
    (h : PermContainsPattern τ π) :
    permTwinWidth π ≤ permTwinWidth τ := by
  classical
  rcases h with ⟨ι, hι⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : permPointSet π = ∅ := by
      ext p; simp [permPointSet_def]
    simp [permTwinWidth_def, pointSetTwinWidth_def, hemp]
  · let Q : Finset Point2 := Finset.univ.image fun i : Fin k ↦
      mkPoint2 ((ι i : ℝ) + 1) ((τ (ι i) : ℝ) + 1)
    have hQP : Q ⊆ permPointSet τ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact Finset.mem_image.mpr ⟨ι i, Finset.mem_univ _, rfl⟩
    have hQne : Q.Nonempty := ⟨_, Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩⟩
    let f : Point2 → Point2 := fun p ↦
      if h : ∃ i : Fin k, mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1) = p then
        mkPoint2 ((ι h.choose : ℝ) + 1) ((τ (ι h.choose) : ℝ) + 1)
      else p
    have hf_apply : ∀ i : Fin k,
        f (mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1)) =
          mkPoint2 ((ι i : ℝ) + 1) ((τ (ι i) : ℝ) + 1) := by
      intro i
      have hex : ∃ j : Fin k, mkPoint2 ((j : ℝ) + 1) ((π j : ℝ) + 1) =
          mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1) := ⟨i, rfl⟩
      simp only [f, hex, ↓reduceDIte]
      rw [permPointSet_embed_injective π hex.choose_spec]
    have hQ_eq : (permPointSet π).image f = Q := by
      ext p
      simp only [permPointSet_def, Q, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (hf_apply i).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1), ⟨i, rfl⟩, hf_apply i⟩
    have hPπ : (permPointSet π).Nonempty := by
      rw [← Finset.card_pos, card_permPointSet]; exact hk
    have hle1 : pointSetTwinWidth Q ≤ pointSetTwinWidth (permPointSet π) := by
      rw [← hQ_eq]
      refine pointSetTwinWidth_le_of_coordMono hPπ ?_ ?_
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        rw [hf_apply i, hf_apply j]
        simp only [xCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt]
        exact ι.lt_iff_lt.symm
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        rw [hf_apply i, hf_apply j]
        simp only [yCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt]
        have hι' := hι i j
        dsimp only at hι'
        exact_mod_cast hι'.symm
    let g : Point2 → Point2 := fun q ↦
      if h : ∃ i : Fin k, mkPoint2 ((ι i : ℝ) + 1) ((τ (ι i) : ℝ) + 1) = q then
        mkPoint2 ((h.choose : ℝ) + 1) ((π h.choose : ℝ) + 1)
      else q
    have hg_apply : ∀ i : Fin k,
        g (mkPoint2 ((ι i : ℝ) + 1) ((τ (ι i) : ℝ) + 1)) =
          mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1) := by
      intro i
      have hex : ∃ j : Fin k, mkPoint2 ((ι j : ℝ) + 1) ((τ (ι j) : ℝ) + 1) =
          mkPoint2 ((ι i : ℝ) + 1) ((τ (ι i) : ℝ) + 1) := ⟨i, rfl⟩
      simp only [g, hex, ↓reduceDIte]
      have hij : ι hex.choose = ι i :=
        permPointSet_embed_injective τ hex.choose_spec
      rw [ι.injective hij]
    have hPπ_eq : Q.image g = permPointSet π := by
      ext p
      simp only [Q, permPointSet_def, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (hg_apply i).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨mkPoint2 ((ι i : ℝ) + 1) ((τ (ι i) : ℝ) + 1), ⟨i, rfl⟩, hg_apply i⟩
    have hle2 : pointSetTwinWidth (permPointSet π) ≤ pointSetTwinWidth Q := by
      rw [← hPπ_eq]
      refine pointSetTwinWidth_le_of_coordMono hQne ?_ ?_
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        rw [hg_apply i, hg_apply j]
        simp only [xCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt]
        exact ι.lt_iff_lt
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        rw [hg_apply i, hg_apply j]
        simp only [yCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt]
        have hι' := hι i j
        dsimp only at hι'
        exact_mod_cast hι'
    exact le_trans hle2 (pointSetTwinWidth_le_of_subset (inGeneralPosition_permPointSet τ) hQP hQne)

/-- Reflecting a planar point set across `x = 0` preserves twin-width. -/
theorem pointSetTwinWidth_image_negX (P : Finset Point2) :
    pointSetTwinWidth (P.image fun p ↦ mkPoint2 (-xCoord p) (yCoord p)) = pointSetTwinWidth P := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [pointSetTwinWidth_def]
  · let f : Point2 → Point2 := fun p ↦ mkPoint2 (-xCoord p) (yCoord p)
    have hff : ∀ p : Point2, f (f p) = p := by
      intro p; apply point2_ext <;> simp [f]
    have himg : (P.image f).image f = P := by
      ext p
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [hff]
      · intro hp; exact ⟨f p, ⟨p, hp, rfl⟩, hff p⟩
    have hle : ∀ Q : Finset Point2, Q.Nonempty →
        pointSetTwinWidth (Q.image f) ≤ pointSetTwinWidth Q := by
      intro Q hQ
      have hfinj : Function.Injective f := fun p q h ↦ by rw [← hff p, h, hff q]
      have hcard : (Q.image f).card = Q.card := Finset.card_image_of_injective Q hfinj
      rcases pointSetTwinWidth_spec hQ with ⟨ms, hms⟩
      let reflR : AxisRect → AxisRect := fun R ↦
        { xMin := -R.xMax, xMax := -R.xMin, yMin := R.yMin, yMax := R.yMax,
          hx := neg_le_neg R.hx, hy := R.hy }
      have hrefl_inj : Function.Injective reflR := by
        intro A B h
        ext
        · linarith [congrArg AxisRect.xMax h]
        · linarith [congrArg AxisRect.xMin h]
        · linarith [congrArg AxisRect.yMin h]
        · linarith [congrArg AxisRect.yMax h]
      have hrefl_merge : ∀ A B : AxisRect, reflR (A.merge B) = (reflR A).merge (reflR B) := by
        intro A B
        ext
        · simp only [reflR, AxisRect.merge_xMin, AxisRect.merge_xMax]
          rcases le_total A.xMax B.xMax with h | h <;> simp [h]
        · simp only [reflR, AxisRect.merge_xMin, AxisRect.merge_xMax]
          rcases le_total A.xMin B.xMin with h | h <;> simp [h]
        · rfl
        · rfl
      have hrefl_hom : ∀ A B : AxisRect, (reflR A).IsHomogeneous (reflR B) ↔ A.IsHomogeneous B := by
        intro A B
        simp only [AxisRect.IsHomogeneous_def, reflR, neg_lt_neg_iff]
        tauto
      let msRefl : MergeSequence (Q.image f) := {
        families := fun i ↦ (ms.families (i.cast hcard)).image reflR
        init := fun h ↦ by
          change (ms.families ⟨0, hcard ▸ h⟩).image reflR = _
          rw [ms.init (hcard ▸ h), Finset.image_image, Finset.image_image]
          refine Finset.image_congr fun p _ ↦ ?_
          ext <;> simp [reflR, f, AxisRect.singleton_def]
        step := fun i hi ↦ by
          rcases ms.step i (hcard ▸ hi) with ⟨A, B, hA, hB, hAB, hnext⟩
          refine ⟨reflR A, reflR B, Finset.mem_image_of_mem _ hA, Finset.mem_image_of_mem _ hB,
            hrefl_inj.ne hAB, ?_⟩
          have hcast_succ : ((⟨i + 1, hi⟩ : Fin (Q.image f).card).cast hcard) =
              ⟨i + 1, hcard ▸ hi⟩ := rfl
          rw [hcast_succ, hnext, Finset.image_insert, hrefl_merge]
          congr 1
          ext R'
          simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨R, ⟨⟨hR, hRA⟩, hRB⟩, rfl⟩
            exact ⟨⟨⟨R, hR, rfl⟩, hrefl_inj.ne hRA⟩, hrefl_inj.ne hRB⟩
          · rintro ⟨⟨⟨R, hR, rfl⟩, hRA⟩, hRB⟩
            exact ⟨R, ⟨⟨hR, fun h ↦ hRA (congrArg reflR h)⟩, fun h ↦ hRB (congrArg reflR h)⟩, rfl⟩
        final_card := fun h ↦ by
          have hcast_last : ((⟨(Q.image f).card - 1, Nat.sub_lt h Nat.one_pos⟩ :
              Fin (Q.image f).card).cast hcard) =
              ⟨Q.card - 1, Nat.sub_lt (hcard ▸ h) Nat.one_pos⟩ := by
            ext; simp [hcard]
          rw [hcast_last]
          rcases Finset.card_eq_one.mp (ms.final_card (hcard ▸ h)) with ⟨Rlast, hRlast⟩
          rw [hRlast, Finset.image_singleton, Finset.card_singleton]
      }
      refine pointSetTwinWidth_le (hQ.image f) (ms := msRefl) fun i R' hR' ↦ ?_
      rcases Finset.mem_image.mp hR' with ⟨R, hR, rfl⟩
      rw [redGraph_degree_eq]
      have hdeg_le : (((ms.families (i.cast hcard)).image reflR).filter fun S' ↦
          S' ≠ reflR R ∧ ¬ (reflR R).IsHomogeneous S').card ≤
          ((ms.families (i.cast hcard)).filter fun S ↦ S ≠ R ∧ ¬ R.IsHomogeneous S).card :=
        card_image_nonHomogeneous_le _ reflR R fun S _ hhom ↦ (hrefl_hom R S).mpr hhom
      have hlt := hms (i.cast hcard) R hR
      rw [redGraph_degree_eq] at hlt
      exact lt_of_le_of_lt hdeg_le hlt
    refine le_antisymm (hle P hP) ?_
    calc pointSetTwinWidth P
      _ = pointSetTwinWidth ((P.image f).image f) := by rw [himg]
      _ ≤ pointSetTwinWidth (P.image f) := hle (P.image f) (hP.image f)

/-- Reversing a permutation preserves its twin-width: `tww(permRev π) = tww(π)`. -/
theorem permTwinWidth_rev {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permTwinWidth (permRev π) = permTwinWidth π := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp1 : permPointSet (permRev π) = ∅ := by ext p; simp [permPointSet_def]
    have hemp2 : permPointSet π = ∅ := by ext p; simp [permPointSet_def]
    simp [permTwinWidth_def, pointSetTwinWidth_def, hemp1, hemp2]
  · let fNeg : Point2 → Point2 := fun p ↦ mkPoint2 (-xCoord p) (yCoord p)
    let Q := (permPointSet π).image fNeg
    have hQne : Q.Nonempty := by
      refine ⟨fNeg (mkPoint2 1 ((π ⟨0, hk⟩ : ℝ) + 1)), Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, by simp⟩
    let g : Point2 → Point2 := fun p ↦
      if h : ∃ i : Fin k, mkPoint2 ((i : ℝ) + 1) ((permRev π i : ℝ) + 1) = p then
        fNeg (mkPoint2 ((h.choose.rev : ℝ) + 1) ((π h.choose.rev : ℝ) + 1))
      else p
    have hg_apply : ∀ i : Fin k,
        g (mkPoint2 ((i : ℝ) + 1) ((permRev π i : ℝ) + 1)) =
          fNeg (mkPoint2 ((i.rev : ℝ) + 1) ((π i.rev : ℝ) + 1)) := by
      intro i
      have hex : ∃ j : Fin k, mkPoint2 ((j : ℝ) + 1) ((permRev π j : ℝ) + 1) =
          mkPoint2 ((i : ℝ) + 1) ((permRev π i : ℝ) + 1) := ⟨i, rfl⟩
      simp only [g, hex, ↓reduceDIte]
      rw [permPointSet_embed_injective (permRev π) hex.choose_spec]
    have hQ_eq : (permPointSet (permRev π)).image g = Q := by
      ext q
      simp only [permPointSet_def, Q, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨_, ⟨i.rev, rfl⟩, (hg_apply i).symm⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        refine ⟨mkPoint2 ((i.rev : ℝ) + 1) ((permRev π i.rev : ℝ) + 1), ⟨i.rev, rfl⟩, ?_⟩
        rw [hg_apply i.rev, Fin.rev_rev]
    have hPπ : (permPointSet (permRev π)).Nonempty := by
      rw [← Finset.card_pos, card_permPointSet]; exact hk
    have hle1 : pointSetTwinWidth Q ≤ pointSetTwinWidth (permPointSet (permRev π)) := by
      rw [← hQ_eq]
      refine pointSetTwinWidth_le_of_coordMono hPπ ?_ ?_
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        rw [hg_apply i, hg_apply j]
        simp only [fNeg, xCoord_mkPoint2, add_lt_add_iff_right, neg_lt_neg_iff,
          Nat.cast_lt, Fin.val_rev]
        have hi := i.isLt
        have hj := j.isLt
        omega
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        rw [hg_apply i, hg_apply j]
        simp only [fNeg, yCoord_mkPoint2, permRev_apply]
    let gInv : Point2 → Point2 := fun q ↦
      if h : ∃ i : Fin k, fNeg (mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1)) = q then
        mkPoint2 ((h.choose.rev : ℝ) + 1) ((permRev π h.choose.rev : ℝ) + 1)
      else q
    have hgInv_apply : ∀ i : Fin k,
        gInv (fNeg (mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1))) =
          mkPoint2 ((i.rev : ℝ) + 1) ((permRev π i.rev : ℝ) + 1) := by
      intro i
      have hex : ∃ j : Fin k, fNeg (mkPoint2 ((j : ℝ) + 1) ((π j : ℝ) + 1)) =
          fNeg (mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1)) := ⟨i, rfl⟩
      simp only [gInv, hex, ↓reduceDIte]
      have hx := congrArg xCoord hex.choose_spec
      simp only [fNeg, xCoord_mkPoint2, neg_inj, add_left_inj, Nat.cast_inj, Fin.val_inj] at hx
      have hrev : hex.choose.rev = i.rev := congrArg Fin.rev hx
      have hval1 : (hex.choose.rev : ℕ) = (i.rev : ℕ) := congrArg Fin.val hrev
      have hval2 : (permRev π hex.choose.rev : ℕ) = (permRev π i.rev : ℕ) :=
        congrArg (fun u : Fin k ↦ (permRev π u).val) hrev
      rw [hval1, hval2]
    have hPrev_eq : Q.image gInv = permPointSet (permRev π) := by
      ext p
      simp only [Q, permPointSet_def, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
        exact ⟨i.rev, (hgInv_apply i).symm⟩
      · rintro ⟨i, rfl⟩
        refine ⟨fNeg (mkPoint2 ((i.rev : ℝ) + 1) ((π i.rev : ℝ) + 1)),
          ⟨_, ⟨i.rev, rfl⟩, rfl⟩, ?_⟩
        rw [hgInv_apply i.rev, Fin.rev_rev]
    have hle2 : pointSetTwinWidth (permPointSet (permRev π)) ≤ pointSetTwinWidth Q := by
      rw [← hPrev_eq]
      refine pointSetTwinWidth_le_of_coordMono hQne ?_ ?_
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
        rcases Finset.mem_image.mp hp₀ with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
        rcases Finset.mem_image.mp hq₀ with ⟨j, _, rfl⟩
        rw [hgInv_apply i, hgInv_apply j]
        simp only [fNeg, xCoord_mkPoint2, add_lt_add_iff_right, neg_lt_neg_iff,
          Nat.cast_lt, Fin.val_rev]
        have hi := i.isLt
        have hj := j.isLt
        omega
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
        rcases Finset.mem_image.mp hp₀ with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
        rcases Finset.mem_image.mp hq₀ with ⟨j, _, rfl⟩
        rw [hgInv_apply i, hgInv_apply j]
        simp only [fNeg, yCoord_mkPoint2, permRev_apply, Fin.rev_rev]
    simp only [permTwinWidth_def]
    rw [le_antisymm hle2 hle1]
    exact pointSetTwinWidth_image_negX (permPointSet π)

/-- Swapping the `x`- and `y`-coordinates of a point set preserves twin-width. -/
theorem pointSetTwinWidth_image_swap (P : Finset Point2) :
    pointSetTwinWidth (P.image fun p ↦ mkPoint2 (yCoord p) (xCoord p)) = pointSetTwinWidth P := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [pointSetTwinWidth_def]
  · let f : Point2 → Point2 := fun p ↦ mkPoint2 (yCoord p) (xCoord p)
    have hff : ∀ p : Point2, f (f p) = p := by
      intro p; apply point2_ext <;> simp [f]
    have himg : (P.image f).image f = P := by
      ext p
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [hff]
      · intro hp; exact ⟨f p, ⟨p, hp, rfl⟩, hff p⟩
    have hle : ∀ Q : Finset Point2, Q.Nonempty →
        pointSetTwinWidth (Q.image f) ≤ pointSetTwinWidth Q := by
      intro Q hQ
      have hfinj : Function.Injective f := fun p q h ↦ by rw [← hff p, h, hff q]
      have hcard : (Q.image f).card = Q.card := Finset.card_image_of_injective Q hfinj
      rcases pointSetTwinWidth_spec hQ with ⟨ms, hms⟩
      let swapR : AxisRect → AxisRect := fun R ↦
        { xMin := R.yMin, xMax := R.yMax, yMin := R.xMin, yMax := R.xMax,
          hx := R.hy, hy := R.hx }
      have hswap_inj : Function.Injective swapR := by
        intro A B h
        ext
        · linarith [congrArg AxisRect.yMin h]
        · linarith [congrArg AxisRect.yMax h]
        · linarith [congrArg AxisRect.xMin h]
        · linarith [congrArg AxisRect.xMax h]
      have hswap_merge : ∀ A B : AxisRect, swapR (A.merge B) = (swapR A).merge (swapR B) := by
        intro A B; ext <;> rfl
      have hswap_hom : ∀ A B : AxisRect, (swapR A).IsHomogeneous (swapR B) ↔ A.IsHomogeneous B := by
        intro A B
        simp only [AxisRect.IsHomogeneous_def, swapR]
        tauto
      let msSwap : MergeSequence (Q.image f) := {
        families := fun i ↦ (ms.families (i.cast hcard)).image swapR
        init := fun h ↦ by
          change (ms.families ⟨0, hcard ▸ h⟩).image swapR = _
          rw [ms.init (hcard ▸ h), Finset.image_image, Finset.image_image]
          refine Finset.image_congr fun p _ ↦ ?_
          ext <;> simp [swapR, f, AxisRect.singleton_def]
        step := fun i hi ↦ by
          rcases ms.step i (hcard ▸ hi) with ⟨A, B, hA, hB, hAB, hnext⟩
          refine ⟨swapR A, swapR B, Finset.mem_image_of_mem _ hA, Finset.mem_image_of_mem _ hB,
            hswap_inj.ne hAB, ?_⟩
          have hcast_succ : ((⟨i + 1, hi⟩ : Fin (Q.image f).card).cast hcard) =
              ⟨i + 1, hcard ▸ hi⟩ := rfl
          rw [hcast_succ, hnext, Finset.image_insert, hswap_merge]
          congr 1
          ext R'
          simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨R, ⟨⟨hR, hRA⟩, hRB⟩, rfl⟩
            exact ⟨⟨⟨R, hR, rfl⟩, hswap_inj.ne hRA⟩, hswap_inj.ne hRB⟩
          · rintro ⟨⟨⟨R, hR, rfl⟩, hRA⟩, hRB⟩
            exact ⟨R, ⟨⟨hR, fun h ↦ hRA (congrArg swapR h)⟩, fun h ↦ hRB (congrArg swapR h)⟩, rfl⟩
        final_card := fun h ↦ by
          have hcast_last : ((⟨(Q.image f).card - 1, Nat.sub_lt h Nat.one_pos⟩ :
              Fin (Q.image f).card).cast hcard) =
              ⟨Q.card - 1, Nat.sub_lt (hcard ▸ h) Nat.one_pos⟩ := by
            ext; simp [hcard]
          rw [hcast_last]
          rcases Finset.card_eq_one.mp (ms.final_card (hcard ▸ h)) with ⟨Rlast, hRlast⟩
          rw [hRlast, Finset.image_singleton, Finset.card_singleton]
      }
      refine pointSetTwinWidth_le (hQ.image f) (ms := msSwap) fun i R' hR' ↦ ?_
      rcases Finset.mem_image.mp hR' with ⟨R, hR, rfl⟩
      rw [redGraph_degree_eq]
      have hdeg_le : (((ms.families (i.cast hcard)).image swapR).filter fun S' ↦
          S' ≠ swapR R ∧ ¬ (swapR R).IsHomogeneous S').card ≤
          ((ms.families (i.cast hcard)).filter fun S ↦ S ≠ R ∧ ¬ R.IsHomogeneous S).card :=
        card_image_nonHomogeneous_le _ swapR R fun S _ hhom ↦ (hswap_hom R S).mpr hhom
      have hlt := hms (i.cast hcard) R hR
      rw [redGraph_degree_eq] at hlt
      exact lt_of_le_of_lt hdeg_le hlt
    refine le_antisymm (hle P hP) ?_
    calc pointSetTwinWidth P
      _ = pointSetTwinWidth ((P.image f).image f) := by rw [himg]
      _ ≤ pointSetTwinWidth (P.image f) := hle (P.image f) (hP.image f)

/-- Inversion preserves permutation twin-width: `tww(π⁻¹) = tww(π)`. -/
theorem permTwinWidth_symm {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permTwinWidth π.symm = permTwinWidth π := by
  classical
  have himg : (permPointSet π).image (fun p ↦ mkPoint2 (yCoord p) (xCoord p)) =
      permPointSet π.symm := by
    ext q
    simp only [permPointSet_def, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨π i, ?_⟩
      simp
    · rintro ⟨j, rfl⟩
      refine ⟨mkPoint2 ((π.symm j : ℝ) + 1) ((π (π.symm j) : ℝ) + 1), ⟨π.symm j, rfl⟩, ?_⟩
      simp
  simp only [permTwinWidth_def, ← himg]
  exact pointSetTwinWidth_image_swap (permPointSet π)

/-- Complementing a permutation preserves its twin-width: `tww(permCompl π) = tww(π)`. -/
theorem permTwinWidth_compl {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permTwinWidth (permCompl π) = permTwinWidth π := by
  have hrel : permCompl π = (permRev π.symm).symm := by
    ext i
    have hu : (permRev π.symm).symm i = (π i).rev := by
      apply (permRev π.symm).injective
      simp [permRev_apply]
    rw [hu]
    simp [permCompl_apply]
  rw [hrel, permTwinWidth_symm, permTwinWidth_rev, permTwinWidth_symm]

end Papers.arxiv_2310_04236
