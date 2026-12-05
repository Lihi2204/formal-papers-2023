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

public import Papers.arxiv_2310_04236.TwinWidth

/-!
# Twin-Width of Inflations, Sums, and Separable Permutations

Formalization of **Observation 2.2** (`\label{obs:tww}`, bullets 3 and 4) of Berendsohn, Kozma,
and Opler (`arXiv:2310.04236v1`), under standard Lean axioms:
- `permTwinWidth_inflation`: `tww(π[ρ₀, ..., ρ_{k-1}]) = max (tww(π)) (sup_i tww(ρ i))`.
- `permTwinWidth_directSum` and `permTwinWidth_skewSum`: twin-width of direct and skew sums.
- `isSeparablePerm_iff_permTwinWidth_eq_one`: characterization of separable permutations as
  precisely those of twin-width `1`.
- `permTwinWidth_le_of_isKSeparablePerm`: `tww(π) ≤ k` for every `k`-separable permutation.
-/

public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Composable Merge Chains -/

private def MergeChain (M : ℕ) (ℱ₁ ℱ₂ : Finset AxisRect) : Prop :=
  ∃ (L : ℕ) (fam : Fin (L + 1) → Finset AxisRect),
    fam 0 = ℱ₁ ∧
    fam ⟨L, Nat.lt_succ_self L⟩ = ℱ₂ ∧
    (∀ (s : ℕ) (hs : s < L),
      ∃ R S, R ∈ fam ⟨s, Nat.lt_succ_of_lt hs⟩ ∧ S ∈ fam ⟨s, Nat.lt_succ_of_lt hs⟩ ∧ R ≠ S ∧
        fam ⟨s + 1, Nat.succ_lt_succ hs⟩ =
          insert (R.merge S) ((fam ⟨s, Nat.lt_succ_of_lt hs⟩ \ {R}) \ {S}) ∧
        (fam ⟨s + 1, Nat.succ_lt_succ hs⟩).card = (fam ⟨s, Nat.lt_succ_of_lt hs⟩).card - 1) ∧
    (∀ (s : Fin (L + 1)) (R : AxisRect) (hR : R ∈ fam s),
      (redGraph (fam s)).degree ⟨R, hR⟩ < M)

private theorem MergeChain.refl {M : ℕ} {ℱ : Finset AxisRect}
    (hwide : ∀ R (hR : R ∈ ℱ), (redGraph ℱ).degree ⟨R, hR⟩ < M) : MergeChain M ℱ ℱ :=
  ⟨0, fun _ ↦ ℱ, rfl, rfl, fun _ hs ↦ by omega, fun _ R hR ↦ hwide R hR⟩

private theorem MergeChain.mono {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) {ℱ₁ ℱ₂ : Finset AxisRect}
    (hc : MergeChain M₁ ℱ₁ ℱ₂) : MergeChain M₂ ℱ₁ ℱ₂ := by
  rcases hc with ⟨L, fam, h0, hend, hstep, hwide⟩
  exact ⟨L, fam, h0, hend, hstep, fun s R hR ↦ lt_of_lt_of_le (hwide s R hR) hM⟩

private theorem MergeChain.trans {M : ℕ} {ℱ₁ ℱ₂ ℱ₃ : Finset AxisRect}
    (h12 : MergeChain M ℱ₁ ℱ₂) (h23 : MergeChain M ℱ₂ ℱ₃) : MergeChain M ℱ₁ ℱ₃ := by
  rcases h12 with ⟨L₁, fam₁, h1_0, h1_end, h1_step, h1_wide⟩
  rcases h23 with ⟨L₂, fam₂, h2_0, h2_end, h2_step, h2_wide⟩
  let fam : Fin (L₁ + L₂ + 1) → Finset AxisRect := fun i ↦
    if hi : i.val ≤ L₁ then fam₁ ⟨i.val, Nat.lt_succ_of_le hi⟩ else fam₂ ⟨i.val - L₁, by omega⟩
  have hfam_left : ∀ (s : ℕ) (hs : s ≤ L₁),
      fam ⟨s, by omega⟩ = fam₁ ⟨s, Nat.lt_succ_of_le hs⟩ := fun s hs ↦ by simp [fam, hs]
  have hfam_right : ∀ (s : ℕ) (hs : s ≤ L₂),
      fam ⟨L₁ + s, by omega⟩ = fam₂ ⟨s, Nat.lt_succ_of_le hs⟩ := by
    intro s hs; rcases Nat.eq_zero_or_pos s with rfl | hspos
    · have heq : (⟨L₁ + 0, by omega⟩ : Fin (L₁ + L₂ + 1)) = ⟨L₁, by omega⟩ := by ext; simp
      rw [heq, hfam_left L₁ le_rfl, h1_end, ← h2_0]; rfl
    · have hnot : ¬ (L₁ + s ≤ L₁) := by omega
      simp only [fam, hnot, ↓reduceDIte]; congr 1; ext; simp
  refine ⟨L₁ + L₂, fam, (hfam_left 0 (Nat.zero_le _)).trans h1_0,
    (hfam_right L₂ le_rfl).trans h2_end, fun s hs ↦ ?_, fun i T hT ↦ ?_⟩
  · by_cases hs1 : s < L₁
    · rcases h1_step s hs1 with ⟨R, S, hR, hS, hRS, hnext, hcard⟩
      rw [hfam_left s (by omega), hfam_left (s + 1) (by omega)]
      exact ⟨R, S, hR, hS, hRS, hnext, hcard⟩
    · rcases h2_step (s - L₁) (by omega) with ⟨R, S, hR, hS, hRS, hnext, hcard⟩
      have heq0 : (⟨s, Nat.lt_succ_of_lt hs⟩ : Fin (L₁ + L₂ + 1)) =
          ⟨L₁ + (s - L₁), by omega⟩ := by ext; simp; omega
      have heq1 : (⟨s + 1, Nat.succ_lt_succ hs⟩ : Fin (L₁ + L₂ + 1)) =
          ⟨L₁ + (s - L₁ + 1), by omega⟩ := by ext; simp; omega
      rw [heq0, hfam_right (s - L₁) (by omega), heq1, hfam_right (s - L₁ + 1) (by omega)]
      exact ⟨R, S, hR, hS, hRS, hnext, hcard⟩
  · by_cases hi : i.val ≤ L₁
    · have h0 := hfam_left i.val hi
      have hw := h1_wide ⟨i.val, Nat.lt_succ_of_le hi⟩ T (by rwa [← h0])
      rw [redGraph_degree_eq] at hw ⊢; simpa [h0] using hw
    · have h0 : fam i = fam₂ ⟨i.val - L₁, by omega⟩ :=
        (congrArg fam (by ext; simp; omega : i = ⟨L₁ + (i.val - L₁), by omega⟩)).trans
          (hfam_right (i.val - L₁) (by omega))
      have hw := h2_wide ⟨i.val - L₁, by omega⟩ T (by rwa [← h0])
      rw [redGraph_degree_eq] at hw ⊢; simpa [h0] using hw

private theorem MergeChain.to_pointSetTwinWidth {P : Finset Point2} {M : ℕ} {Rlast : AxisRect}
    (hP : P.Nonempty) (hc : MergeChain M (P.image AxisRect.singleton) {Rlast}) :
    pointSetTwinWidth P ≤ M := by
  rcases hc with ⟨L, fam, hinit, hfinal, hstep, hwide⟩
  let sms : StutterMergeSeq (P.image AxisRect.singleton) M := {
    len := L, families := fam, init := hinit, step := fun t ht ↦ Or.inr (hstep t ht),
    final_card := by rw [hfinal, Finset.card_singleton], wide := hwide }
  rcases mergeSequence_of_stutter sms with ⟨ms, hms⟩; exact pointSetTwinWidth_le hP hms

private theorem MergeChain.union_bounded_left {M : ℕ} {ℱ₁ ℱ₁' ℱ₂ : Finset AxisRect}
    {B₁ : AxisRect} (hsub₁ : ∀ R ∈ ℱ₁, R ≤ B₁) (hh1 : ∀ S ∈ ℱ₂, B₁.IsHomogeneous S)
    (hw2 : ∀ S (hS : S ∈ ℱ₂), (redGraph ℱ₂).degree ⟨S, hS⟩ < M) (hc : MergeChain M ℱ₁ ℱ₁') :
    MergeChain M (ℱ₁ ∪ ℱ₂) (ℱ₁' ∪ ℱ₂) := by
  classical
  rcases hc with ⟨L', fam, h0, hend, hstep, hw1⟩
  have hfam_le : ∀ (t : ℕ) (ht : t < L' + 1) (R : AxisRect), R ∈ fam ⟨t, ht⟩ → R ≤ B₁ := by
    intro t; induction t with
    | zero => intro ht R hR; rw [show fam ⟨0, ht⟩ = ℱ₁ from h0] at hR; exact hsub₁ R hR
    | succ t iht =>
      intro ht R hR; rcases hstep t (by omega) with ⟨A, B, hA, hB, _, hnext, _⟩
      rw [hnext] at hR; rcases Finset.mem_insert.mp hR with rfl | hR'
      · exact AxisRect.merge_le (iht (by omega) A hA) (iht (by omega) B hB)
      · exact iht (by omega) R (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).1
  have hfam_hom : ∀ (t : ℕ) (ht : t < L' + 1) (R : AxisRect), R ∈ fam ⟨t, ht⟩ →
      ∀ U ∈ ℱ₂, R.IsHomogeneous U := fun t ht R hR U hU ↦
    AxisRect.isHomogeneous_of_subrect (hfam_le t ht R hR) (AxisRect.subrect_refl U) (hh1 U hU)
  have hdisj : ∀ s : Fin (L' + 1), Disjoint (fam s) ℱ₂ := fun s ↦ Finset.disjoint_left.mpr
    fun R hR hS ↦ AxisRect.not_isHomogeneous_self R (hfam_hom s.val s.isLt R hR R hS)
  refine ⟨L', fun s ↦ fam s ∪ ℱ₂, by dsimp only; rw [h0], by dsimp only; rw [hend],
    fun s hs ↦ ?_, fun s T hT ↦ ?_⟩
  · rcases hstep s hs with ⟨R, S, hR, hS, hRS, hnext, hcard⟩
    have hd0 := hdisj ⟨s, Nat.lt_succ_of_lt hs⟩; have hd1 := hdisj ⟨s + 1, Nat.succ_lt_succ hs⟩
    have hR2 := Finset.disjoint_left.mp hd0 hR; have hS2 := Finset.disjoint_left.mp hd0 hS
    have hsdiff_eq : ((fam ⟨s, Nat.lt_succ_of_lt hs⟩ ∪ ℱ₂) \ {R}) \ {S} =
        ((fam ⟨s, Nat.lt_succ_of_lt hs⟩ \ {R}) \ {S}) ∪ ℱ₂ := by
      ext T; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hT, hTR⟩, hTS⟩ ↦ hT.imp (fun h ↦ ⟨⟨h, hTR⟩, hTS⟩) id, fun h ↦ h.elim
        (fun ⟨⟨hT, hTR⟩, hTS⟩ ↦ ⟨⟨Or.inl hT, hTR⟩, hTS⟩)
        fun hT ↦ ⟨⟨Or.inr hT, fun e ↦ hR2 (e ▸ hT)⟩, fun e ↦ hS2 (e ▸ hT)⟩⟩
    refine ⟨R, S, Finset.mem_union_left _ hR, Finset.mem_union_left _ hS, hRS,
      by dsimp only; rw [hnext, hsdiff_eq, Finset.insert_union], ?_⟩
    dsimp only; rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd0, hcard]
    have hpos : 1 ≤ (fam ⟨s, Nat.lt_succ_of_lt hs⟩).card := Finset.card_pos.mpr ⟨R, hR⟩; omega
  · rw [redGraph_degree_eq]; rcases Finset.mem_union.mp hT with hT1 | hT2
    · have hsub : ((fam s ∪ ℱ₂).filter fun U ↦ U ≠ T ∧ ¬ T.IsHomogeneous U) ⊆
          ((fam s).filter fun U ↦ U ≠ T ∧ ¬ T.IsHomogeneous U) := fun U hU ↦ by
        rcases Finset.mem_filter.mp hU with ⟨hUm, hUne, hUnh⟩
        rcases Finset.mem_union.mp hUm with hU1 | hU2
        · exact Finset.mem_filter.mpr ⟨hU1, hUne, hUnh⟩
        · exact absurd (hfam_hom s.val s.isLt T hT1 U hU2) hUnh
      have hw := hw1 s T hT1; rw [redGraph_degree_eq] at hw
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hw
    · have hsub : ((fam s ∪ ℱ₂).filter fun U ↦ U ≠ T ∧ ¬ T.IsHomogeneous U) ⊆
          (ℱ₂.filter fun U ↦ U ≠ T ∧ ¬ T.IsHomogeneous U) := fun U hU ↦ by
        rcases Finset.mem_filter.mp hU with ⟨hUm, hUne, hUnh⟩
        rcases Finset.mem_union.mp hUm with hU1 | hU2
        · exact absurd (AxisRect.isHomogeneous_symm (hfam_hom s.val s.isLt U hU1 T hT2)) hUnh
        · exact Finset.mem_filter.mpr ⟨hU2, hUne, hUnh⟩
      have hw := hw2 T hT2; rw [redGraph_degree_eq] at hw
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hw

private theorem mergeChain_bbox_of_pointSet {P : Finset Point2} (hP : P.Nonempty)
    (hPgp : InGeneralPosition P) :
    MergeChain (pointSetTwinWidth P) (P.image AxisRect.singleton) {AxisRect.bbox P hP} := by
  rcases pointSetTwinWidth_spec hP with ⟨ms, hms⟩
  rcases ms.exists_partitions hPgp with ⟨parts, _, hparts_box, _, hparts_union, _⟩
  have hpos : 0 < P.card := hP.card_pos
  let ilast : Fin P.card := ⟨P.card - 1, Nat.sub_lt hpos Nat.one_pos⟩
  rcases Finset.card_eq_one.mp (ms.final_card hpos) with ⟨Rlast, hRlast⟩
  have hRlast_eq : Rlast = AxisRect.bbox P hP := by
    rcases hparts_box ilast Rlast (by rw [hRlast]; simp) with ⟨hne, _, hbox⟩
    have hu := hparts_union ilast; rw [hRlast, Finset.singleton_biUnion] at hu
    exact hbox.trans (AxisRect.bbox_congr hu hne hP)
  refine ⟨P.card - 1, fun s ↦ ms.families ⟨s.val, by omega⟩, ms.init hpos, ?_, ?_, ?_⟩
  · have heq : (⟨(P.card - 1 : ℕ), by omega⟩ : Fin P.card) = ilast := rfl
    dsimp only; rw [heq, hRlast, hRlast_eq]
  · intro s hs; rcases ms.step s (by omega) with ⟨R, S, hR, hS, hRS, hnext⟩
    refine ⟨R, S, hR, hS, hRS, hnext, ?_⟩
    have hc0 := ms.card_families ⟨s, by omega⟩
    have hc1 := ms.card_families ⟨s + 1, by omega⟩
    dsimp only at hc0 hc1 ⊢; omega
  · intro s R hR; exact hms ⟨s.val, by omega⟩ R hR

private theorem mergeChain_biUnion_to_bboxes {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    (s : Finset ι) (C : ι → Finset Point2) (hCgp : ∀ i ∈ s, InGeneralPosition (C i))
    (hCne : ∀ i ∈ s, (C i).Nonempty)
    (hChom : ∀ i (hi : i ∈ s), ∀ j (hj : j ∈ s), i ≠ j →
      (AxisRect.bbox (C i) (hCne i hi)).IsHomogeneous (AxisRect.bbox (C j) (hCne j hj)))
    (hCtww : ∀ i ∈ s, pointSetTwinWidth (C i) ≤ d) :
    MergeChain d ((s.biUnion C).image AxisRect.singleton) (s.image fun i ↦ bboxOpt (C i)) := by
  classical
  have hgen : ∀ (todo done : Finset ι), todo ⊆ s → done ⊆ s → Disjoint todo done →
      MergeChain d ((todo.biUnion C).image AxisRect.singleton ∪ done.image fun i ↦ bboxOpt (C i))
        ((todo ∪ done).image fun i ↦ bboxOpt (C i)) := by
    intro todo; induction todo using Finset.induction_on with
    | empty =>
      intro done _ hdone _; simp only [Finset.biUnion_empty, Finset.image_empty, Finset.empty_union]
      refine MergeChain.refl fun R hR ↦ ?_
      rw [redGraph_degree_eq]; rcases Finset.mem_image.mp hR with ⟨i, hi, rfl⟩
      rw [show ((done.image fun j ↦ bboxOpt (C j)).filter fun S ↦
          S ≠ bboxOpt (C i) ∧ ¬ (bboxOpt (C i)).IsHomogeneous S) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun S hS ⟨hSne, hnot⟩ ↦ by
          rcases Finset.mem_image.mp hS with ⟨j, hj, rfl⟩
          rw [bboxOpt_of_nonempty (hCne i (hdone hi)),
            bboxOpt_of_nonempty (hCne j (hdone hj))] at hnot
          exact hnot (hChom i (hdone hi) j (hdone hj) fun h ↦ hSne (by rw [h])), Finset.card_empty]
      exact hd
    | @insert x todo hx ih =>
      intro done hsub hdone hdisj
      have hxs : x ∈ s := hsub (Finset.mem_insert_self x todo)
      have hxne : (C x).Nonempty := hCne x hxs
      have hts : todo ⊆ s := (Finset.subset_insert x todo).trans hsub
      have hih := ih (insert x done) hts (Finset.insert_subset hxs hdone)
        (Finset.disjoint_insert_right.mpr ⟨hx, hdisj.mono_left (Finset.subset_insert x todo)⟩)
      let rest := (todo.biUnion C).image AxisRect.singleton ∪ done.image fun i ↦ bboxOpt (C i)
      have hBx_hom : ∀ S ∈ rest, (AxisRect.bbox (C x) hxne).IsHomogeneous S := fun S hS ↦ by
        rcases Finset.mem_union.mp hS with hS1 | hS2
        · rcases Finset.mem_image.mp hS1 with ⟨_, hp, rfl⟩
          rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
          exact AxisRect.isHomogeneous_of_subrect (AxisRect.subrect_refl _)
            (AxisRect.singleton_le_bbox hpj) (hChom x hxs j (hts hj) fun h ↦ hx (h ▸ hj))
        · rcases Finset.mem_image.mp hS2 with ⟨j, hj, rfl⟩
          rw [bboxOpt_of_nonempty (hCne j (hdone hj))]
          exact hChom x hxs j (hdone hj) fun h ↦
            Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x todo) (h ▸ hj)
      have hw_rest : ∀ S (hS : S ∈ rest), (redGraph rest).degree ⟨S, hS⟩ < d := by
        rcases ih done hts hdone (hdisj.mono_left (Finset.subset_insert x todo)) with
          ⟨_, fam, h0, _, _, hwide⟩
        intro S hS; have hw := hwide 0 S (by rw [h0]; exact hS)
        rw [redGraph_degree_eq] at hw ⊢; simpa [h0] using hw
      have hstep1 := MergeChain.union_bounded_left (fun R hR ↦ by
        rcases Finset.mem_image.mp hR with ⟨_, hp, rfl⟩; exact AxisRect.singleton_le_bbox hp)
        hBx_hom hw_rest ((mergeChain_bbox_of_pointSet hxne (hCgp x hxs)).mono (hCtww x hxs))
      rw [show ((insert x todo).biUnion C).image AxisRect.singleton ∪
          done.image (fun i ↦ bboxOpt (C i)) = (C x).image AxisRect.singleton ∪ rest by
          simp [rest, Finset.biUnion_insert, Finset.image_union, Finset.union_assoc],
        show insert x todo ∪ done = todo ∪ insert x done by ext; simp]
      exact hstep1.trans ((show ({AxisRect.bbox (C x) hxne} : Finset AxisRect) ∪ rest =
        (todo.biUnion C).image AxisRect.singleton ∪ (insert x done).image fun i ↦ bboxOpt (C i) by
        ext R; simp only [rest, Finset.mem_union, Finset.mem_singleton, Finset.image_insert,
          Finset.mem_insert, bboxOpt_of_nonempty hxne]; tauto) ▸ hih)
  simpa using hgen s ∅ Finset.Subset.rfl (Finset.empty_subset s) (Finset.disjoint_empty_right s)

private theorem mergeChain_lift_perm {k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin k))
    (blk : Fin k → Finset Point2) (hblk_ne : ∀ i, (blk i).Nonempty)
    (hblk_gp : InGeneralPosition (Finset.univ.biUnion blk))
    (hx : ∀ {i j : Fin k}, i < j →
      (AxisRect.bbox (blk i) (hblk_ne i)).xMax < (AxisRect.bbox (blk j) (hblk_ne j)).xMin)
    (hy : ∀ {i j : Fin k}, π i < π j →
      (AxisRect.bbox (blk i) (hblk_ne i)).yMax < (AxisRect.bbox (blk j) (hblk_ne j)).yMin) :
    ∃ Rlast : AxisRect,
      MergeChain (permTwinWidth π) (Finset.univ.image fun i ↦ bboxOpt (blk i)) {Rlast} := by
  classical
  let Pπ := permPointSet π
  have hPπcard : Pπ.card = k := card_permPointSet π
  have hPπne : Pπ.Nonempty := by rw [← Finset.card_pos, hPπcard]; exact hk
  have hPπpos : 0 < Pπ.card := hPπne.card_pos
  have hPπ_eq : (permPointSet π).card = Pπ.card := rfl
  rcases pointSetTwinWidth_spec hPπne with ⟨ms, hms⟩
  rcases ms.exists_partitions (inGeneralPosition_permPointSet π) with
    ⟨parts, hparts_init, hparts_box, hparts_disj, hparts_union, hparts_step⟩
  let ptπ : Fin k → Point2 := fun i ↦ mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1)
  let idxSet : Finset Point2 → Finset (Fin k) := fun S ↦ Finset.univ.filter fun i ↦ ptπ i ∈ S
  let liftPts : Finset Point2 → Finset Point2 := fun S ↦ (idxSet S).biUnion blk
  have hblk_disj : ∀ {i j : Fin k}, i ≠ j → Disjoint (blk i) (blk j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro p hpi hpj
    have h1 := AxisRect.singleton_le_bbox hpi; have h2 := AxisRect.singleton_le_bbox hpj
    rcases lt_or_gt_of_ne hij with h | h
    · exact absurd (hx h) (not_lt_of_ge (le_trans h2.1 h1.2.1))
    · exact absurd (hx h) (not_lt_of_ge (le_trans h1.1 h2.2.1))
  have hlift_ne : ∀ {S : Finset Point2}, S.Nonempty → S ⊆ Pπ → (liftPts S).Nonempty := by
    rintro S ⟨p, hp⟩ hSP; rcases Finset.mem_image.mp (hSP hp) with ⟨i, _, rfl⟩
    rcases hblk_ne i with ⟨q, hq⟩
    exact ⟨q, Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩, hq⟩⟩
  have hlift_sub : ∀ {S : Finset Point2}, liftPts S ⊆ Finset.univ.biUnion blk := by
    intro S p hp; rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hlift_inj : ∀ {S₁ S₂ : Finset Point2}, S₁.Nonempty → S₁ ⊆ Pπ →
      S₂.Nonempty → S₂ ⊆ Pπ → Disjoint S₁ S₂ → bboxOpt (liftPts S₁) ≠ bboxOpt (liftPts S₂) := by
    intro S₁ S₂ h1ne h1P h2ne h2P hdisj heq
    have hL1 := hlift_ne h1ne h1P; have hL2 := hlift_ne h2ne h2P
    rw [bboxOpt_of_nonempty hL1, bboxOpt_of_nonempty hL2] at heq
    refine AxisRect.bbox_inj_of_inGeneralPosition hblk_gp hlift_sub hlift_sub hL1 hL2 ?_ heq
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_biUnion.mp hp1 with ⟨i, hi, hpi⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨j, hj, hpj⟩
    have hij : i ≠ j := by
      rintro rfl
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    exact Finset.disjoint_left.mp (hblk_disj hij) hpi hpj
  have hlift_union : ∀ S₁ S₂ : Finset Point2,
      liftPts (S₁ ∪ S₂) = liftPts S₁ ∪ liftPts S₂ := fun S₁ S₂ ↦ by
    have hi : idxSet (S₁ ∪ S₂) = idxSet S₁ ∪ idxSet S₂ := by
      ext i; simp only [idxSet, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    dsimp only [liftPts]; rw [hi, Finset.union_biUnion]
  have hlift_hom : ∀ {S₁ S₂ : Finset Point2} (h1ne : S₁.Nonempty) (h1P : S₁ ⊆ Pπ)
      (h2ne : S₂.Nonempty) (h2P : S₂ ⊆ Pπ),
      (AxisRect.bbox S₁ h1ne).IsHomogeneous (AxisRect.bbox S₂ h2ne) →
      (bboxOpt (liftPts S₁)).IsHomogeneous (bboxOpt (liftPts S₂)) := by
    intro S₁ S₂ h1ne h1P h2ne h2P hhom
    rw [bboxOpt_of_nonempty (hlift_ne h1ne h1P), bboxOpt_of_nonempty (hlift_ne h2ne h2P)]
    have hx_sep : ∀ {A B : Finset Point2} (hAne : A.Nonempty) (hAP : A ⊆ Pπ)
        (hBne : B.Nonempty) (hBP : B ⊆ Pπ),
        (AxisRect.bbox A hAne).xMax < (AxisRect.bbox B hBne).xMin →
        (AxisRect.bbox (liftPts A) (hlift_ne hAne hAP)).xMax <
          (AxisRect.bbox (liftPts B) (hlift_ne hBne hBP)).xMin := by
      intro A B hAne hAP hBne hBP hlt
      rcases Finset.exists_mem_eq_sup' (hlift_ne hAne hAP) xCoord with ⟨p, hp, hxp⟩
      rcases Finset.exists_mem_eq_inf' (hlift_ne hBne hBP) xCoord with ⟨q, hq, hxq⟩
      rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
      rcases Finset.mem_biUnion.mp hq with ⟨j, hj, hqj⟩
      have hiA := (AxisRect.singleton_le_bbox (Finset.mem_filter.mp hi).2).2.1
      have hjB := (AxisRect.singleton_le_bbox (Finset.mem_filter.mp hj).2).1
      have hij : i < j := by
        have h' : (i : ℝ) + 1 < (j : ℝ) + 1 := lt_of_le_of_lt hiA (lt_of_lt_of_le hlt hjB)
        exact_mod_cast (add_lt_add_iff_right (1 : ℝ)).mp h'
      have h1 := (AxisRect.singleton_le_bbox hpi).2.1
      have h2 := (AxisRect.singleton_le_bbox hqj).1
      simp only [AxisRect.bbox_xMax, AxisRect.bbox_xMin, hxp, hxq]
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le (hx hij) h2)
    have hy_sep : ∀ {A B : Finset Point2} (hAne : A.Nonempty) (hAP : A ⊆ Pπ)
        (hBne : B.Nonempty) (hBP : B ⊆ Pπ),
        (AxisRect.bbox A hAne).yMax < (AxisRect.bbox B hBne).yMin →
        (AxisRect.bbox (liftPts A) (hlift_ne hAne hAP)).yMax <
          (AxisRect.bbox (liftPts B) (hlift_ne hBne hBP)).yMin := by
      intro A B hAne hAP hBne hBP hlt
      rcases Finset.exists_mem_eq_sup' (hlift_ne hAne hAP) yCoord with ⟨p, hp, hyp⟩
      rcases Finset.exists_mem_eq_inf' (hlift_ne hBne hBP) yCoord with ⟨q, hq, hyq⟩
      rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
      rcases Finset.mem_biUnion.mp hq with ⟨j, hj, hqj⟩
      have hiA := (AxisRect.singleton_le_bbox (Finset.mem_filter.mp hi).2).2.2.2
      have hjB := (AxisRect.singleton_le_bbox (Finset.mem_filter.mp hj).2).2.2.1
      have hij : π i < π j := by
        have h' : (π i : ℝ) + 1 < (π j : ℝ) + 1 := lt_of_le_of_lt hiA (lt_of_lt_of_le hlt hjB)
        exact_mod_cast (add_lt_add_iff_right (1 : ℝ)).mp h'
      have h1 := (AxisRect.singleton_le_bbox hpi).2.2.2
      have h2 := (AxisRect.singleton_le_bbox hqj).2.2.1
      simp only [AxisRect.bbox_yMax, AxisRect.bbox_yMin, hyp, hyq]
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le (hy hij) h2)
    exact ⟨hhom.1.imp (hx_sep h1ne h1P h2ne h2P) (hx_sep h2ne h2P h1ne h1P),
      hhom.2.imp (hy_sep h1ne h1P h2ne h2P) (hy_sep h2ne h2P h1ne h1P)⟩
  let fam : Fin Pπ.card → Finset AxisRect := fun s ↦
    (ms.families s).image fun R ↦ bboxOpt (liftPts (parts s R))
  have hfam_inj : ∀ s : Fin Pπ.card,
      Set.InjOn (fun R ↦ bboxOpt (liftPts (parts s R))) (ms.families s) := by
    intro s R₁ hR₁ R₂ hR₂ heq; by_contra hne
    rcases hparts_box s R₁ hR₁ with ⟨h1ne, h1P, _⟩
    rcases hparts_box s R₂ hR₂ with ⟨h2ne, h2P, _⟩
    exact hlift_inj h1ne h1P h2ne h2P (hparts_disj s R₁ R₂ hR₁ hR₂ hne) heq
  let ilast : Fin Pπ.card := ⟨Pπ.card - 1, Nat.sub_lt hPπpos Nat.one_pos⟩
  rcases Finset.card_eq_one.mp (ms.final_card hPπpos) with ⟨Rlast, hRlast⟩
  refine ⟨bboxOpt (liftPts (parts ilast Rlast)), Pπ.card - 1,
    fun s ↦ fam ⟨s.val, by omega⟩, ?_, ?_, ?_, ?_⟩
  · have hstep0 : ∀ i : Fin k, liftPts (parts ⟨0, hPπpos⟩ (AxisRect.singleton (ptπ i))) =
        blk i := fun i ↦ by
      rw [hparts_init (ptπ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)]
      have hidx_sing : idxSet {ptπ i} = {i} := by
        ext j; simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun h ↦ permPointSet_embed_injective π h, fun h ↦ by rw [h]⟩
      simp [liftPts, hidx_sing]
    have hz : (⟨(0 : Fin (Pπ.card - 1 + 1)).val, by omega⟩ : Fin Pπ.card) = ⟨0, hPπpos⟩ := rfl
    dsimp only [fam]; rw [hz, ms.init hPπpos, Finset.image_image]
    ext R
    constructor
    · intro hR
      rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
      dsimp only [Pπ] at hp; rw [permPointSet_def] at hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by dsimp; rw [hstep0]⟩
    · intro hR
      rcases Finset.mem_image.mp hR with ⟨i, _, rfl⟩
      refine Finset.mem_image.mpr ⟨ptπ i, ?_, by dsimp; rw [hstep0]⟩
      dsimp only [Pπ]; rw [permPointSet_def]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  · dsimp only [fam]
    have heq : (⟨Pπ.card - 1, by omega⟩ : Fin Pπ.card) = ilast := rfl
    rw [heq, hRlast, Finset.image_singleton]
  · intro s hs
    rcases hparts_step s (by omega) with ⟨A, B, hA, hB, hAB, hnext, hpartAB, hpartRest⟩
    let is0 : Fin Pπ.card := ⟨s, by omega⟩; let is1 : Fin Pπ.card := ⟨s + 1, by omega⟩
    let A' := bboxOpt (liftPts (parts is0 A)); let B' := bboxOpt (liftPts (parts is0 B))
    rcases hparts_box is0 A hA with ⟨hAne, hAP, _⟩
    rcases hparts_box is0 B hB with ⟨hBne, hBP, _⟩
    have hAB' : A' ≠ B' := hlift_inj hAne hAP hBne hBP (hparts_disj is0 A B hA hB hAB)
    have hmerge : A'.merge B' = bboxOpt (liftPts (parts is1 (A.merge B))) := by
      rw [hpartAB, hlift_union, bboxOpt_union (hlift_ne hAne hAP) (hlift_ne hBne hBP)]
    have hfam_next : fam is1 = insert (A'.merge B') ((fam is0 \ {A'}) \ {B'}) := by
      dsimp only [fam]; rw [hnext, Finset.image_insert, hmerge]; congr 1
      ext X
      constructor
      · intro hX
        rcases Finset.mem_image.mp hX with ⟨T, hT, rfl⟩
        have hT1 := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hT).1
        rcases hparts_box is0 T hT1.1 with ⟨hTne, hTP, _⟩
        rw [hpartRest T hT]
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
        exact ⟨⟨⟨T, hT1.1, rfl⟩, hlift_inj hTne hTP hAne hAP
            (hparts_disj is0 T A hT1.1 hA (Finset.mem_singleton.not.mp hT1.2))⟩,
          hlift_inj hTne hTP hBne hBP
            (hparts_disj is0 T B hT1.1 hB (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hT).2))⟩
      · intro hX
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image] at hX
        rcases hX with ⟨⟨⟨T, hT, rfl⟩, hTA'⟩, hTB'⟩
        have hTdiff : T ∈ (ms.families is0 \ {A}) \ {B} := Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hT, Finset.mem_singleton.not.mpr fun h ↦ hTA' (by subst h; rfl)⟩,
            Finset.mem_singleton.not.mpr fun h ↦ hTB' (by subst h; rfl)⟩
        exact Finset.mem_image.mpr ⟨T, hTdiff, by rw [hpartRest T hTdiff]⟩
    have hcard_drop : (fam is1).card = (fam is0).card - 1 := by
      dsimp only [fam]
      rw [Finset.card_image_of_injOn (hfam_inj is1), Finset.card_image_of_injOn (hfam_inj is0)]
      have hc0 : (ms.families is0).card = k - s :=
        (ms.card_families is0).trans (congrArg (· - s) (card_permPointSet π))
      have hc1 : (ms.families is1).card = k - (s + 1) :=
        (ms.card_families is1).trans (congrArg (· - (s + 1)) (card_permPointSet π))
      omega
    exact ⟨A', B', Finset.mem_image_of_mem _ hA, Finset.mem_image_of_mem _ hB, hAB',
      hfam_next, hcard_drop⟩
  · intro s X hX; rcases Finset.mem_image.mp hX with ⟨R, hR, rfl⟩
    let idx : Fin Pπ.card := ⟨s.val, by omega⟩; rw [redGraph_degree_eq]
    rcases hparts_box idx R hR with ⟨hRne, hRP, hRbox⟩
    let liftFn : AxisRect → AxisRect := fun T ↦ bboxOpt (liftPts (parts idx T))
    refine (Finset.card_le_card (t := ((ms.families idx).filter fun S ↦ S ≠ R ∧
        ¬ R.IsHomogeneous S).image liftFn) fun Y hY ↦ ?_).trans_lt
      (Finset.card_image_le.trans_lt (by
        simpa [redGraph_degree_eq, Pπ, ← permTwinWidth_def] using hms idx R hR))
    rcases Finset.mem_filter.mp hY with ⟨hYm, hYne, hYnh⟩
    rcases Finset.mem_image.mp hYm with ⟨S, hS, rfl⟩
    rcases hparts_box idx S hS with ⟨hSne, hSP, hSbox⟩
    exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, fun e ↦ hYne (by rw [e]),
      fun hh ↦ hYnh (by rw [hRbox, hSbox] at hh; exact hlift_hom hRne hRP hSne hSP hh)⟩, rfl⟩

/-! ### 2. Twin-Width of Permutation Inflations, Direct Sums, and Skew Sums -/

private theorem permContainsPattern_of_mono {n m : ℕ} {τ : Equiv.Perm (Fin n)}
    {π : Equiv.Perm (Fin m)} (f : Fin m → Fin n) (hf : StrictMono f)
    (hord : ∀ a b : Fin m, (τ (f a)).val < (τ (f b)).val ↔ (π a).val < (π b).val) :
    PermContainsPattern τ π :=
  ⟨OrderEmbedding.ofStrictMono f hf, fun a b ↦ by
    change ((τ (f a)).val : ℝ) < ((τ (f b)).val : ℝ) ↔ (π a).val < (π b).val
    rw [Nat.cast_lt]; exact hord a b⟩

/-- Twin-width of a permutation inflation: for `1 ≤ k` and `∀ i, 1 ≤ m i`,
`tww(π[ρ₀, ..., ρ_{k-1}]) = max (tww(π)) (sup_i tww(ρ i))`. -/
theorem permTwinWidth_inflation {k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin k))
    (m : Fin k → ℕ) (hm : ∀ i, 1 ≤ m i) (ρ : ∀ i : Fin k, Equiv.Perm (Fin (m i))) :
    permTwinWidth (permInflation π m ρ) =
      max (permTwinWidth π) (Finset.univ.sup fun i ↦ permTwinWidth (ρ i)) := by
  classical
  let σ := permInflation π m ρ
  have hπ_cont : PermContainsPattern σ π := by
    refine permContainsPattern_of_mono (fun i ↦ sigmaFinEquiv m ⟨i, ⟨0, hm i⟩⟩)
      (fun i j hij ↦ (sigmaFinEquiv_lt_iff m _ _).mpr (Or.inl hij)) fun i j ↦ ?_
    simp only [σ, permInflation_apply_sigma]
    have hi_lt : (ρ i ⟨0, hm i⟩).val < m (π.symm (π i)) := by
      rw [Equiv.symm_apply_apply]; exact (ρ i ⟨0, hm i⟩).isLt
    have hj_lt : (ρ j ⟨0, hm j⟩).val < m (π.symm (π j)) := by
      rw [Equiv.symm_apply_apply]; exact (ρ j ⟨0, hm j⟩).isLt
    constructor
    · intro hlt; rcases lt_trichotomy (π i) (π j) with h | heq | h
      · exact h
      · have hij : i = j := π.injective heq; subst hij; exact absurd hlt (lt_irrefl _)
      · have hle := blockOffset_le_of_lt (fun r ↦ m (π.symm r)) h; omega
    · intro hlt; have hle := blockOffset_le_of_lt (fun r ↦ m (π.symm r)) hlt; omega
  have hρ_cont : ∀ i : Fin k, PermContainsPattern σ (ρ i) := fun i ↦
    permContainsPattern_of_mono (fun a ↦ sigmaFinEquiv m ⟨i, a⟩)
      (fun a b hab ↦ (sigmaFinEquiv_lt_iff m _ _).mpr (Or.inr ⟨rfl, hab⟩)) fun a b ↦ by
      simp only [σ, permInflation_apply_sigma, add_lt_add_iff_left]
  have hge : max (permTwinWidth π) (Finset.univ.sup fun i ↦ permTwinWidth (ρ i)) ≤
      permTwinWidth σ := max_le (permTwinWidth_le_of_contains hπ_cont)
    (Finset.sup_le fun i _ ↦ permTwinWidth_le_of_contains (hρ_cont i))
  refine le_antisymm ?_ hge
  let M := max (permTwinWidth π) (Finset.univ.sup fun i ↦ permTwinWidth (ρ i))
  have hπne : (permPointSet π).Nonempty := by rw [← Finset.card_pos, card_permPointSet]; exact hk
  have hM1 : 1 ≤ M := le_trans (one_le_pointSetTwinWidth hπne) (le_max_left _ _)
  let pt : ∀ i : Fin k, Fin (m i) → Point2 := fun i a ↦
    mkPoint2 (((sigmaFinEquiv m ⟨i, a⟩).val : ℝ) + 1) (((σ (sigmaFinEquiv m ⟨i, a⟩)).val : ℝ) + 1)
  let blk : Fin k → Finset Point2 := fun i ↦ Finset.univ.image (pt i)
  have hPeq : permPointSet σ = Finset.univ.biUnion blk := by
    ext p; simp only [permPointSet_def, Finset.mem_biUnion, Finset.mem_univ, true_and, blk,
      Finset.mem_image]
    exact ⟨fun ⟨x, hx⟩ ↦ let q := (sigmaFinEquiv m).symm x
      ⟨q.1, q.2, by dsimp only [pt]; rw [Equiv.apply_symm_apply]; exact hx⟩,
      fun ⟨i, a, ha⟩ ↦ ⟨sigmaFinEquiv m ⟨i, a⟩, ha⟩⟩
  have hblk_ne : ∀ i : Fin k, (blk i).Nonempty := fun i ↦
    ⟨pt i ⟨0, hm i⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hblk_gp_all : InGeneralPosition (Finset.univ.biUnion blk) := by
    rw [← hPeq]; exact inGeneralPosition_permPointSet σ
  have hblk_gp : ∀ i : Fin k, InGeneralPosition (blk i) := fun i ↦
    hblk_gp_all.subset (Finset.subset_biUnion_of_mem blk (Finset.mem_univ i))
  have hblk_x : ∀ {i j : Fin k}, i < j →
      (AxisRect.bbox (blk i) (hblk_ne i)).xMax < (AxisRect.bbox (blk j) (hblk_ne j)).xMin := by
    intro i j hij
    rcases Finset.exists_mem_eq_sup' (hblk_ne i) xCoord with ⟨p, hp, hxp⟩
    rcases Finset.exists_mem_eq_inf' (hblk_ne j) xCoord with ⟨q, hq, hxq⟩
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
    simp only [AxisRect.bbox_xMax, AxisRect.bbox_xMin, hxp, hxq, pt, xCoord_mkPoint2,
      sigmaFinEquiv_val, add_lt_add_iff_right]
    have hle := blockOffset_le_of_lt m hij
    exact_mod_cast (by omega : blockOffset m i + a.val < blockOffset m j + b.val)
  have hblk_y : ∀ {i j : Fin k}, π i < π j →
      (AxisRect.bbox (blk i) (hblk_ne i)).yMax < (AxisRect.bbox (blk j) (hblk_ne j)).yMin := by
    intro i j hij
    rcases Finset.exists_mem_eq_sup' (hblk_ne i) yCoord with ⟨p, hp, hyp⟩
    rcases Finset.exists_mem_eq_inf' (hblk_ne j) yCoord with ⟨q, hq, hyq⟩
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
    simp only [AxisRect.bbox_yMax, AxisRect.bbox_yMin, hyp, hyq, pt, yCoord_mkPoint2,
      add_lt_add_iff_right]
    have ha : (ρ i a).val < m (π.symm (π i)) := by rw [Equiv.symm_apply_apply]; exact (ρ i a).isLt
    have hle := blockOffset_le_of_lt (fun r ↦ m (π.symm r)) hij
    have hlt_nat : (σ (sigmaFinEquiv m ⟨i, a⟩)).val < (σ (sigmaFinEquiv m ⟨j, b⟩)).val := by
      simp only [σ, permInflation_apply_sigma]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha _) (le_trans hle (Nat.le_add_right _ _))
    exact_mod_cast hlt_nat
  have hblk_hom : ∀ (i : Fin k) (_ : i ∈ Finset.univ) (j : Fin k) (_ : j ∈ Finset.univ),
      i ≠ j → (AxisRect.bbox (blk i) (hblk_ne i)).IsHomogeneous
        (AxisRect.bbox (blk j) (hblk_ne j)) := fun i _ j _ hij ↦
    ⟨(lt_or_gt_of_ne hij).elim (fun h ↦ Or.inl (hblk_x h)) (fun h ↦ Or.inr (hblk_x h)),
     (lt_or_gt_of_ne (π.injective.ne hij)).elim (fun h ↦ Or.inl (hblk_y h))
       (fun h ↦ Or.inr (hblk_y h))⟩
  have hblk_tww : ∀ i : Fin k, pointSetTwinWidth (blk i) ≤ M := fun i ↦ by
    have hρi_ne : (permPointSet (ρ i)).Nonempty := by
      rw [← Finset.card_pos, card_permPointSet]; exact hm i
    let f : Point2 → Point2 := fun p ↦
      if h : ∃ a : Fin (m i), mkPoint2 ((a : ℝ) + 1) ((ρ i a : ℝ) + 1) = p then pt i h.choose
      else p
    have hf_apply : ∀ a : Fin (m i), f (mkPoint2 ((a : ℝ) + 1) ((ρ i a : ℝ) + 1)) = pt i a := by
      intro a
      have hex : ∃ b : Fin (m i), mkPoint2 ((b : ℝ) + 1) ((ρ i b : ℝ) + 1) =
          mkPoint2 ((a : ℝ) + 1) ((ρ i a : ℝ) + 1) := ⟨a, rfl⟩
      simp only [f, hex, ↓reduceDIte]; rw [permPointSet_embed_injective (ρ i) hex.choose_spec]
    have himg : (permPointSet (ρ i)).image f = blk i := by
      ext p; simp only [permPointSet_def, blk, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, (hf_apply a).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨mkPoint2 ((a : ℝ) + 1) ((ρ i a : ℝ) + 1), ⟨a, rfl⟩, hf_apply a⟩
    have hle_ρ : pointSetTwinWidth (blk i) ≤ permTwinWidth (ρ i) := by
      rw [← himg]; refine pointSetTwinWidth_le_of_coordMono hρi_ne ?_ ?_
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
        rw [hf_apply a, hf_apply b]
        simp only [pt, xCoord_mkPoint2, sigmaFinEquiv_val, add_lt_add_iff_right, Nat.cast_lt]; omega
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
        rw [hf_apply a, hf_apply b]
        simp only [pt, yCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt,
          show (σ (sigmaFinEquiv m ⟨i, a⟩)).val =
            blockOffset (fun r ↦ m (π.symm r)) (π i) + (ρ i a).val from
              permInflation_apply_sigma π m ρ i a,
          show (σ (sigmaFinEquiv m ⟨i, b⟩)).val =
            blockOffset (fun r ↦ m (π.symm r)) (π i) + (ρ i b).val from
              permInflation_apply_sigma π m ρ i b]
        omega
    exact le_trans hle_ρ (le_trans (Finset.le_sup (f := fun j ↦ permTwinWidth (ρ j))
      (Finset.mem_univ i)) (le_max_right _ _))
  have hmc1 : MergeChain M ((permPointSet σ).image AxisRect.singleton)
      (Finset.univ.image fun i ↦ bboxOpt (blk i)) := by
    rw [hPeq]; exact mergeChain_biUnion_to_bboxes hM1 Finset.univ blk (fun i _ ↦ hblk_gp i)
      (fun i _ ↦ hblk_ne i) hblk_hom (fun i _ ↦ hblk_tww i)
  rcases mergeChain_lift_perm hk π blk hblk_ne hblk_gp_all hblk_x hblk_y with ⟨Rlast, hmc2⟩
  have hσne : (permPointSet σ).Nonempty := by
    rw [hPeq]; exact ⟨_, Finset.mem_biUnion.mpr ⟨⟨0, hk⟩, Finset.mem_univ _,
      (hblk_ne ⟨0, hk⟩).choose_spec⟩⟩
  exact (hmc1.trans (hmc2.mono (le_max_left _ _))).to_pointSetTwinWidth hσne

private theorem permTwinWidth_two_id : permTwinWidth (1 : Equiv.Perm (Fin 2)) = 1 := by
  let P := permPointSet (1 : Equiv.Perm (Fin 2))
  have hPne : P.Nonempty := by rw [← Finset.card_pos, card_permPointSet]; exact Nat.two_pos
  have hPcard : P.card = 2 := card_permPointSet _
  refine le_antisymm ?_ (one_le_pointSetTwinWidth hPne)
  let R₀ := AxisRect.singleton (mkPoint2 1 1); let R₁ := AxisRect.singleton (mkPoint2 2 2)
  have hPimg : P.image AxisRect.singleton = {R₀, R₁} := by
    ext R; simp only [P, permPointSet_def, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; fin_cases i
      · exact Or.inl (by simp [R₀])
      · exact Or.inr (by norm_num [R₁])
    · rintro (rfl | rfl)
      · exact ⟨_, ⟨0, rfl⟩, by simp [R₀]⟩
      · exact ⟨_, ⟨1, rfl⟩, by norm_num [R₁]⟩
  have hR01 : R₀ ≠ R₁ := fun h ↦ by have := congrArg AxisRect.xMin h; norm_num [R₀, R₁] at this
  have hhom : R₀.IsHomogeneous R₁ := by
    simp only [AxisRect.IsHomogeneous_def, R₀, R₁, AxisRect.singleton_xMax,
      AxisRect.singleton_xMin, AxisRect.singleton_yMax, AxisRect.singleton_yMin,
      xCoord_mkPoint2, yCoord_mkPoint2]; norm_num
  let ms : MergeSequence P := {
    families := fun i ↦ if i.val = 0 then P.image AxisRect.singleton else {R₀.merge R₁}
    init := fun _ ↦ rfl
    step := fun i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0; simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      refine ⟨R₀, R₁, hPimg ▸ Finset.mem_insert_self _ _, hPimg ▸ by simp, hR01, ?_⟩
      rw [hPimg]; ext T
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]; tauto
    final_card := fun _ ↦ by
      have hne0 : (⟨P.card - 1, Nat.sub_lt hPne.card_pos Nat.one_pos⟩ : Fin P.card).val ≠ 0 := by
        simp; omega
      simp [hne0]
  }
  refine pointSetTwinWidth_le hPne (ms := ms) fun i R hR ↦ ?_
  dsimp only [ms] at hR ⊢
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte] at hR ⊢
    rw [redGraph_degree_eq, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)]
    · exact Nat.one_pos
    · intro S hS ⟨hSR, hnh⟩
      simp only [hi, ↓reduceIte] at hS
      rw [hPimg] at hS hR
      rcases Finset.mem_insert.mp hR with rfl | hR1 <;>
        rcases Finset.mem_insert.mp hS with rfl | hS1
      · exact hSR rfl
      · rw [Finset.mem_singleton] at hS1; exact hnh (hS1 ▸ hhom)
      · rw [Finset.mem_singleton] at hR1; exact hnh (hR1 ▸ AxisRect.isHomogeneous_symm hhom)
      · rw [Finset.mem_singleton] at hR1 hS1; exact hSR (hS1.trans hR1.symm)
  · have hR' : R ∈ ({R₀.merge R₁} : Finset AxisRect) := by simpa [hi] using hR
    have hlt := redGraph_degree_lt_card {R₀.merge R₁} R hR'
    rw [Finset.card_singleton] at hlt
    have hdeg : (redGraph (if i.val = 0 then P.image AxisRect.singleton else {R₀.merge R₁})).degree
        ⟨R, hR⟩ = (redGraph {R₀.merge R₁}).degree ⟨R, hR'⟩ := by
      simp only [redGraph_degree_eq, hi, ↓reduceIte]
    rw [hdeg]; exact hlt

/-- Twin-width of a direct sum of nonempty permutations:
`tww(π ⊕ ρ) = max (tww(π)) (tww(ρ))`. -/
theorem permTwinWidth_directSum {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin ℓ)) :
    permTwinWidth (permDirectSum π ρ) = max (permTwinWidth π) (permTwinWidth ρ) := by
  let m : Fin 2 → ℕ := fun i ↦ match i with | ⟨0, _⟩ => k | ⟨1, _⟩ => ℓ
  let r : ∀ i : Fin 2, Equiv.Perm (Fin (m i)) := fun i ↦ match i with | ⟨0, _⟩ => π | ⟨1, _⟩ => ρ
  have hm : ∀ i : Fin 2, 1 ≤ m i := fun i ↦ by fin_cases i <;> [exact hk; exact hℓ]
  have hsum : ∑ i : Fin 2, m i = k + ℓ := Fin.sum_univ_two m
  let inf := permInflation (1 : Equiv.Perm (Fin 2)) m r
  have hsymm : (1 : Equiv.Perm (Fin 2)).symm = 1 := rfl
  have hval : ∀ x : Fin (k + ℓ), (inf (x.cast hsum.symm)).val = (permDirectSum π ρ x).val := by
    intro x; by_cases hx : x.val < k
    · let i : Fin k := ⟨x.val, hx⟩
      have hx_eq : x = Fin.castAdd ℓ i := by ext; rfl
      have hcast : x.cast hsum.symm = sigmaFinEquiv m ⟨0, i⟩ := by
        ext; simp [sigmaFinEquiv_val, blockOffset_zero, i]
      rw [hcast, permInflation_apply_sigma, hsymm]
      have hbo : blockOffset (fun j ↦ m ((1 : Equiv.Perm (Fin 2)) j))
          ((1 : Equiv.Perm (Fin 2)) 0) = 0 := by simp [blockOffset_def]
      rw [hbo, zero_add, hx_eq, permDirectSum_castAdd]; rfl
    · let j : Fin ℓ := ⟨x.val - k, by omega⟩
      have hx_eq : x = Fin.natAdd k j := by ext; simp [j]; omega
      have hIio : Finset.Iio (1 : Fin 2) = {0} := by ext u; fin_cases u <;> simp
      have hcast : x.cast hsum.symm = sigmaFinEquiv m ⟨1, j⟩ := by
        ext; simp only [Fin.val_cast, sigmaFinEquiv_val, j]
        have hbo : blockOffset m 1 = k := by
          simp only [blockOffset_def, hIio, Finset.sum_singleton]; rfl
        rw [hbo]; omega
      rw [hcast, permInflation_apply_sigma, hsymm]
      have hbo : blockOffset (fun u ↦ m ((1 : Equiv.Perm (Fin 2)) u))
          ((1 : Equiv.Perm (Fin 2)) 1) = k := by
        simp only [blockOffset_def, Equiv.Perm.one_apply, hIio, Finset.sum_singleton]; rfl
      rw [hbo, hx_eq, permDirectSum_natAdd]; rfl
  have hcont1 : PermContainsPattern inf (permDirectSum π ρ) :=
    permContainsPattern_of_mono (fun x ↦ x.cast hsum.symm)
      (fun _ _ h ↦ Fin.lt_def.mpr (Fin.lt_def.mp h)) fun a b ↦ by rw [hval a, hval b]
  have hcont2 : PermContainsPattern (permDirectSum π ρ) inf :=
    permContainsPattern_of_mono (fun x ↦ x.cast hsum)
      (fun _ _ h ↦ Fin.lt_def.mpr (Fin.lt_def.mp h)) fun a b ↦ by
      have ha := hval (a.cast hsum); have hb := hval (b.cast hsum)
      simp only [Fin.cast_cast, Fin.cast_eq_self] at ha hb; rw [ha, hb]
  have heq : permTwinWidth (permDirectSum π ρ) = permTwinWidth inf :=
    le_antisymm (permTwinWidth_le_of_contains hcont1) (permTwinWidth_le_of_contains hcont2)
  rw [heq, permTwinWidth_inflation (by omega) (1 : Equiv.Perm (Fin 2)) m hm r,
    permTwinWidth_two_id]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by ext i; fin_cases i <;> simp
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ permTwinWidth (r i)) =
      max (permTwinWidth π) (permTwinWidth ρ) := by
    rw [huniv, Finset.sup_insert, Finset.sup_singleton]
  have hπ1 : 1 ≤ permTwinWidth π :=
    one_le_pointSetTwinWidth (by rw [← Finset.card_pos, card_permPointSet]; exact hk)
  rw [hsup]; omega

private theorem permSkewSum_eq_compl_directSum {k ℓ : ℕ}
    (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin ℓ)) :
    permSkewSum π ρ = permCompl (permDirectSum (permCompl π) (permCompl ρ)) := by
  ext x; by_cases hx : x.val < k
  · let i : Fin k := ⟨x.val, hx⟩
    have hx_eq : x = Fin.castAdd ℓ i := by ext; rfl
    rw [hx_eq, permCompl_apply, permDirectSum_castAdd, permCompl_apply, permSkewSum_castAdd]
    simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_cast, Fin.val_natAdd]
    have hπ := (π i).isLt; omega
  · let j : Fin ℓ := ⟨x.val - k, by omega⟩
    have hx_eq : x = Fin.natAdd k j := by ext; simp [j]; omega
    rw [hx_eq, permCompl_apply, permDirectSum_natAdd, permCompl_apply, permSkewSum_natAdd]
    simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd]
    have hρ := (ρ j).isLt; omega

/-- Twin-width of a skew sum of nonempty permutations:
`tww(π ⊖ ρ) = max (tww(π)) (tww(ρ))`. -/
theorem permTwinWidth_skewSum {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin ℓ)) :
    permTwinWidth (permSkewSum π ρ) = max (permTwinWidth π) (permTwinWidth ρ) := by
  rw [permSkewSum_eq_compl_directSum, permTwinWidth_compl, permTwinWidth_directSum hk hℓ,
    permTwinWidth_compl, permTwinWidth_compl]

/-! ### 3. Separable and `k`-Separable Permutations -/

private theorem isSeparablePerm_congr {n m : ℕ} (h : n = m) {π : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin m)} (heq : ∀ i : Fin n, (π i).val = (σ (i.cast h)).val)
    (hπ : IsSeparablePerm π) : IsSeparablePerm σ := by
  subst h; convert hπ using 1; ext i; exact (heq i).symm

private theorem isSeparablePerm_compl {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : IsSeparablePerm π) : IsSeparablePerm (permCompl π) := by
  induction h with
  | one _ => exact IsSeparablePerm.one _
  | @directSum _ _ α β _ _ ih₁ ih₂ =>
    have heq : permCompl (permDirectSum α β) = permSkewSum (permCompl α) (permCompl β) := by
      have h := permSkewSum_eq_compl_directSum (permCompl α) (permCompl β)
      simp only [permCompl_permCompl] at h; exact h.symm
    rw [heq]; exact IsSeparablePerm.skewSum ih₁ ih₂
  | @skewSum _ _ _ _ _ _ ih₁ ih₂ =>
    rw [permSkewSum_eq_compl_directSum, permCompl_permCompl]
    exact IsSeparablePerm.directSum ih₁ ih₂

private theorem isSeparablePerm_of_block_lt {k n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hn : n₁ + n₂ = k) (π : Equiv.Perm (Fin k))
    (hmono : ∀ (a b : Fin k), a.val < n₁ → n₁ ≤ b.val → π a < π b)
    (ih : ∀ m < k, 1 ≤ m → ∀ σ : Equiv.Perm (Fin m), permTwinWidth σ = 1 → IsSeparablePerm σ)
    (htww : permTwinWidth π = 1) : IsSeparablePerm π := by
  let S₁ : Finset (Fin k) := Finset.Iio ⟨n₁, by omega⟩
  have hS₁_card : S₁.card = n₁ := Fin.card_Iio ⟨n₁, by omega⟩
  have hπ_lt : ∀ a : Fin k, a.val < n₁ → (π a).val < n₁ := fun a ha ↦ by
    have hsub : insert (π a) (Finset.Iio (π a)) ⊆ S₁.image π := fun y hy ↦ by
      have hu : π.symm y ∈ S₁ := by
        by_contra hu; simp only [S₁, Finset.mem_Iio, Fin.lt_def, not_lt] at hu
        have hlt := hmono a (π.symm y) ha hu; rw [Equiv.apply_symm_apply] at hlt
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact lt_irrefl _ hlt
        · exact lt_asymm (Finset.mem_Iio.mp hy') hlt
      exact Finset.mem_image.mpr ⟨π.symm y, hu, Equiv.apply_symm_apply _ y⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem Finset.notMem_Iio_self, Fin.card_Iio,
      Finset.card_image_of_injective _ π.injective, hS₁_card] at hc; omega
  have hπ_ge : ∀ b : Fin k, n₁ ≤ b.val → n₁ ≤ (π b).val := fun b hb ↦ by
    have hsub : S₁.image π ⊆ Finset.Iio (π b) := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      exact Finset.mem_Iio.mpr (hmono a b (Fin.lt_def.mp (Finset.mem_Iio.mp ha)) hb)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ π.injective, hS₁_card, Fin.card_Iio] at hc; omega
  let f₁ : Fin n₁ → Fin n₁ := fun x ↦ ⟨(π ⟨x.val, by omega⟩).val, hπ_lt ⟨x.val, by omega⟩ x.isLt⟩
  have hf₁_inj : Function.Injective f₁ := fun x y hxy ↦ by
    have hval := congrArg Fin.val hxy; dsimp only [f₁] at hval
    have hv := congrArg Fin.val (π.injective (Fin.ext hval))
    exact Fin.ext (by simpa using hv)
  let π₁ : Equiv.Perm (Fin n₁) :=
    Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨hf₁_inj, rfl⟩)
  let f₂ : Fin n₂ → Fin n₂ := fun y ↦
    ⟨(π ⟨n₁ + y.val, by omega⟩).val - n₁, by have := (π ⟨n₁ + y.val, by omega⟩).isLt; omega⟩
  have hf₂_inj : Function.Injective f₂ := fun x y hxy ↦ by
    have hx_ge := hπ_ge ⟨n₁ + x.val, by omega⟩ (by simp)
    have hy_ge := hπ_ge ⟨n₁ + y.val, by omega⟩ (by simp)
    have hv : (π ⟨n₁ + x.val, by omega⟩).val = (π ⟨n₁ + y.val, by omega⟩).val := by
      have hval := congrArg Fin.val hxy; dsimp only [f₂] at hval; omega
    exact Fin.ext (by have := congrArg Fin.val (π.injective (Fin.ext hv)); simp at this; omega)
  let π₂ : Equiv.Perm (Fin n₂) :=
    Equiv.ofBijective f₂ ((Fintype.bijective_iff_injective_and_card f₂).mpr ⟨hf₂_inj, rfl⟩)
  have hcont₁ : PermContainsPattern π π₁ :=
    permContainsPattern_of_mono (fun x : Fin n₁ ↦ (⟨x.val, by omega⟩ : Fin k))
      (fun _ _ h ↦ Fin.lt_def.mpr (Fin.lt_def.mp h)) fun a b ↦ by
      dsimp only [π₁, Equiv.ofBijective_apply, f₁]; rfl
  have hcont₂ : PermContainsPattern π π₂ :=
    permContainsPattern_of_mono (fun y : Fin n₂ ↦ (⟨n₁ + y.val, by omega⟩ : Fin k))
      (fun _ _ h ↦ Fin.lt_def.mpr (by have := Fin.lt_def.mp h; dsimp only; omega)) fun a b ↦ by
      have ha_ge := hπ_ge ⟨n₁ + a.val, by omega⟩ (by simp)
      have hb_ge := hπ_ge ⟨n₁ + b.val, by omega⟩ (by simp)
      simp only [π₂, Equiv.ofBijective_apply, f₂]; omega
  have htww₁ : permTwinWidth π₁ = 1 := le_antisymm (htww ▸ permTwinWidth_le_of_contains hcont₁)
    (one_le_pointSetTwinWidth (by rw [← Finset.card_pos, card_permPointSet]; exact hn₁))
  have htww₂ : permTwinWidth π₂ = 1 := le_antisymm (htww ▸ permTwinWidth_le_of_contains hcont₂)
    (one_le_pointSetTwinWidth (by rw [← Finset.card_pos, card_permPointSet]; exact hn₂))
  refine isSeparablePerm_congr hn ?_
    (IsSeparablePerm.directSum (ih n₁ (by omega) hn₁ π₁ htww₁) (ih n₂ (by omega) hn₂ π₂ htww₂))
  intro z; by_cases hz : z.val < n₁
  · have hz_eq : z = Fin.castAdd n₂ ⟨z.val, hz⟩ := by ext; rfl
    rw [hz_eq, permDirectSum_castAdd]; rfl
  · have hz_eq : z = Fin.natAdd n₁ ⟨z.val - n₁, by omega⟩ := by ext; simp; omega
    rw [hz_eq, permDirectSum_natAdd]
    have hz_ge := hπ_ge ⟨n₁ + (z.val - n₁), by omega⟩ (by simp)
    have hcast : (Fin.natAdd n₁ (π₂ ⟨z.val - n₁, by omega⟩)).val =
        n₁ + ((π ⟨n₁ + (z.val - n₁), by omega⟩).val - n₁) := rfl
    have hcast2 : Fin.cast hn (Fin.natAdd n₁ ⟨z.val - n₁, by omega⟩) =
        (⟨n₁ + (z.val - n₁), by omega⟩ : Fin k) := by ext; simp
    rw [hcast, hcast2]; omega

private theorem isSeparablePerm_of_tww_one :
    ∀ (k : ℕ), 1 ≤ k → ∀ (π : Equiv.Perm (Fin k)), permTwinWidth π = 1 → IsSeparablePerm π := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk π htww; by_cases hk2 : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1; exact IsSeparablePerm.one π
    · have hk_ge : 2 ≤ k := by omega
      let P := permPointSet π
      have hPcard : P.card = k := card_permPointSet π
      have hPne : P.Nonempty := by rw [← Finset.card_pos, hPcard]; exact hk
      rcases pointSetTwinWidth_spec hPne with ⟨ms, hms⟩
      have hms1 : ms.IsWide 1 := by
        rw [permTwinWidth_def] at htww; exact htww ▸ hms
      rcases ms.exists_partitions (inGeneralPosition_permPointSet π) with
        ⟨parts, _, hparts_box, hparts_disj, hparts_union, _⟩
      let i₀ : Fin P.card := ⟨k - 2, by rw [hPcard]; omega⟩
      have hcard2 : (ms.families i₀).card = 2 := by
        have hc : (ms.families i₀).card = k - (k - 2) :=
          (ms.card_families i₀).trans (congrArg (· - (k - 2)) (card_permPointSet π))
        omega
      rcases Finset.card_eq_two.mp hcard2 with ⟨R₁, R₂, hR₁₂, hfam⟩
      rcases hparts_box i₀ R₁ (by rw [hfam]; simp) with ⟨hP₁ne, _, hR₁box⟩
      rcases hparts_box i₀ R₂ (by rw [hfam]; simp) with ⟨hP₂ne, _, hR₂box⟩
      let P₁ := parts i₀ R₁; let P₂ := parts i₀ R₂
      have hdisj12 : Disjoint P₁ P₂ :=
        hparts_disj i₀ R₁ R₂ (by rw [hfam]; simp) (by rw [hfam]; simp) hR₁₂
      have hunion12 : P₁ ∪ P₂ = P := by
        have hu := hparts_union i₀; rw [hfam, Finset.biUnion_insert, Finset.singleton_biUnion] at hu
        exact hu
      have hR₁hom : R₁.IsHomogeneous R₂ := by
        have hlt := hms1 i₀ R₁ (by rw [hfam]; simp); rw [redGraph_degree_eq] at hlt
        have hemp : (ms.families i₀).filter (fun S ↦ S ≠ R₁ ∧ ¬ R₁.IsHomogeneous S) = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        by_contra hnh
        have hmem : R₂ ∈ (ms.families i₀).filter (fun S ↦ S ≠ R₁ ∧ ¬ R₁.IsHomogeneous S) :=
          Finset.mem_filter.mpr ⟨by rw [hfam]; simp, hR₁₂.symm, hnh⟩
        rw [hemp] at hmem; exact Finset.notMem_empty R₂ hmem
      have hsplit : ∃ (A B : Finset Point2) (hA : A.Nonempty) (hB : B.Nonempty),
          Disjoint A B ∧ A ∪ B = P ∧ (AxisRect.bbox A hA).xMax < (AxisRect.bbox B hB).xMin ∧
          ((AxisRect.bbox A hA).yMax < (AxisRect.bbox B hB).yMin ∨
            (AxisRect.bbox B hB).yMax < (AxisRect.bbox A hA).yMin) := by
        rw [hR₁box, hR₂box] at hR₁hom; rcases hR₁hom with ⟨hx | hx, hy⟩
        · exact ⟨P₁, P₂, hP₁ne, hP₂ne, hdisj12, hunion12, hx, hy⟩
        · exact ⟨P₂, P₁, hP₂ne, hP₁ne, hdisj12.symm, Finset.union_comm P₁ P₂ ▸ hunion12,
            hx, hy.symm⟩
      rcases hsplit with ⟨A, B, hAne, hBne, hABdisj, hABunion, hxmax_lt, hy_cases⟩
      let pt : Fin k → Point2 := fun i ↦ mkPoint2 ((i : ℝ) + 1) ((π i : ℝ) + 1)
      let SA : Finset (Fin k) := Finset.univ.filter fun i ↦ pt i ∈ A
      let SB : Finset (Fin k) := Finset.univ.filter fun i ↦ pt i ∈ B
      have hA_eq : SA.image pt = A := by
        ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, SA]
        refine ⟨fun ⟨i, hi, hpi⟩ ↦ hpi ▸ hi, fun hp ↦ ?_⟩
        rcases Finset.mem_image.mp (hABunion ▸ Finset.mem_union_left B hp) with ⟨i, _, rfl⟩
        exact ⟨i, hp, rfl⟩
      let n₁ := A.card; let n₂ := B.card
      have hn₁ : 1 ≤ n₁ := hAne.card_pos; have hn₂ : 1 ≤ n₂ := hBne.card_pos
      have hn_sum : n₁ + n₂ = k := by
        rw [← Finset.card_union_of_disjoint hABdisj, hABunion, hPcard]
      have hSA_card : SA.card = n₁ := by
        dsimp only [n₁]
        rw [← hA_eq, Finset.card_image_of_injective _ (permPointSet_embed_injective π)]
      have hSASB_union : SA ∪ SB = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          SA, SB]
        have hp : pt i ∈ A ∪ B := by
          rw [hABunion]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        exact Finset.mem_union.mp hp
      have hAB_x_lt : ∀ a ∈ SA, ∀ b ∈ SB, a < b := fun a ha b hb ↦ by
        have h1 := (AxisRect.singleton_le_bbox (Finset.mem_filter.mp ha).2).2.1
        have h2 := (AxisRect.singleton_le_bbox (Finset.mem_filter.mp hb).2).1
        have h3 : xCoord (pt a) < xCoord (pt b) := lt_of_le_of_lt h1 (lt_of_lt_of_le hxmax_lt h2)
        simp only [pt, xCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt] at h3
        exact Fin.lt_def.mpr h3
      have hSA_mem : ∀ i : Fin k, i ∈ SA ↔ i.val < n₁ := fun i ↦ by
        constructor
        · intro hi
          have hsub : insert i (Finset.Iio i) ⊆ SA := fun u hu ↦ by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hi
            · by_contra huSA
              have huSB := (Finset.mem_union.mp (hSASB_union ▸ Finset.mem_univ u)).resolve_left huSA
              exact lt_asymm (Finset.mem_Iio.mp hu') (hAB_x_lt i hi u huSB)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem Finset.notMem_Iio_self, Fin.card_Iio, hSA_card] at hc
          omega
        · intro hi; by_contra hiSA
          have hiSB := (Finset.mem_union.mp (hSASB_union ▸ Finset.mem_univ i)).resolve_left hiSA
          have hc := Finset.card_le_card (fun u hu ↦ Finset.mem_Iio.mpr (hAB_x_lt u hu i hiSB))
          rw [hSA_card, Fin.card_Iio] at hc; omega
      have hSB_mem : ∀ i : Fin k, n₁ ≤ i.val → i ∈ SB := fun i hi ↦ by
        rcases Finset.mem_union.mp (hSASB_union ▸ Finset.mem_univ i) with hiSA | hiSB
        · have := (hSA_mem i).mp hiSA; omega
        · exact hiSB
      rcases hy_cases with hy_lt | hy_gt
      · refine isSeparablePerm_of_block_lt hn₁ hn₂ hn_sum π (fun a b ha hb ↦ ?_) ih htww
        have h1 := (AxisRect.singleton_le_bbox (Finset.mem_filter.mp ((hSA_mem a).mpr ha)).2).2.2.2
        have h2 := (AxisRect.singleton_le_bbox (Finset.mem_filter.mp (hSB_mem b hb)).2).2.2.1
        have h3 : yCoord (pt a) < yCoord (pt b) := lt_of_le_of_lt h1 (lt_of_lt_of_le hy_lt h2)
        simp only [pt, yCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt] at h3
        exact Fin.lt_def.mpr h3
      · have hcompl : IsSeparablePerm (permCompl π) := by
          refine isSeparablePerm_of_block_lt hn₁ hn₂ hn_sum (permCompl π) (fun a b ha hb ↦ ?_) ih
            (by rw [permTwinWidth_compl, htww])
          have h1 := (AxisRect.singleton_le_bbox (Finset.mem_filter.mp (hSB_mem b hb)).2).2.2.2
          have h2 :=
            (AxisRect.singleton_le_bbox (Finset.mem_filter.mp ((hSA_mem a).mpr ha)).2).2.2.1
          have h3 : yCoord (pt b) < yCoord (pt a) := lt_of_le_of_lt h1 (lt_of_lt_of_le hy_gt h2)
          simp only [pt, yCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt] at h3
          simp only [permCompl_apply, Fin.lt_def, Fin.val_rev]
          have ha' := (π a).isLt; have hb' := (π b).isLt; omega
        rw [← permCompl_permCompl π]; exact isSeparablePerm_compl hcompl

/-- Characterization of separable permutations by twin-width: a nonempty permutation is separable
iff its twin-width equals `1`. -/
theorem isSeparablePerm_iff_permTwinWidth_eq_one {k : ℕ} (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin k)) : IsSeparablePerm π ↔ permTwinWidth π = 1 := by
  refine ⟨fun h ↦ ?_, isSeparablePerm_of_tww_one k hk π⟩
  induction h with
  | one σ =>
    have hσ : σ = 1 := by ext i; fin_cases i; simp
    subst hσ; exact permTwinWidth_one
  | directSum h₁ h₂ ih₁ ih₂ =>
    rw [permTwinWidth_directSum h₁.one_le_len h₂.one_le_len, ih₁ h₁.one_le_len,
      ih₂ h₂.one_le_len]; simp
  | skewSum h₁ h₂ ih₁ ih₂ =>
    rw [permTwinWidth_skewSum h₁.one_le_len h₂.one_le_len, ih₁ h₁.one_le_len,
      ih₂ h₂.one_le_len]; simp

private theorem permTwinWidth_le_len {t : ℕ} (π : Equiv.Perm (Fin t)) : permTwinWidth π ≤ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hemp : permPointSet π = ∅ := by ext p; simp [permPointSet_def]
    simp [permTwinWidth_def, pointSetTwinWidth_def, hemp]
  · have hP : (permPointSet π).Nonempty := by rw [← Finset.card_pos, card_permPointSet]; exact ht
    rcases exists_wide_mergeSequence hP with ⟨_, ms, _⟩
    refine pointSetTwinWidth_le hP (ms := ms) fun i R hR ↦ ?_
    have hlt := redGraph_degree_lt_card (ms.families i) R hR
    have hc := ms.card_families i; have hp := card_permPointSet π; omega

/-- Every `k`-separable permutation (`1 ≤ k`, `1 ≤ n`) has twin-width at most `k`. -/
theorem permTwinWidth_le_of_isKSeparablePerm {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin n)) (h : IsKSeparablePerm k π) : permTwinWidth π ≤ k := by
  induction h with
  | one σ =>
    have hσ : σ = 1 := by ext i; fin_cases i; simp
    subst hσ; simpa [permTwinWidth_one] using hk
  | @inflate t ht1 htk σ m ρ hρ ih =>
    have hm : ∀ i : Fin t, 1 ≤ m i := fun i ↦ (hρ i).one_le_len
    rw [permTwinWidth_inflation ht1 σ m hm ρ]
    exact max_le ((permTwinWidth_le_len σ).trans htk) (Finset.sup_le fun i _ ↦ ih i (hm i))

end Papers.arxiv_2310_04236
