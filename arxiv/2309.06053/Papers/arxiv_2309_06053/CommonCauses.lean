module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Richard Guo, Qingyuan Zhao, "Confounder
   selection via iterative graph expansion", arXiv:2309.06053, https://arxiv.org/abs/2309.06053,
   DOI: https://doi.org/10.1214/25-aos2577. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.LatentProjection
public import Papers.arxiv_2309_06053.Defs
public import Papers.arxiv_2309_06053.AdjustmentSet
public import Papers.arxiv_2309_06053.Preservation

/-!
# Common-Cause Characterization, Erratum 3, and Admissibility Helpers

This module formalizes the Section 5.4 common-cause characterization of `¬ HasConfArcConn`,
**Erratum 3** counterexamples (`erratum3_commonCause_dag_counterexample` and
`erratum3_commonCause_admg_counterexample`), and admissibility/blocking helpers for
`arXiv:2309.06053` (*Confounder selection via iterative graph expansion* by F. Richard Guo and
Qingyuan Zhao) on `Statistics.DirectedMixedGraph V` under standard Lean axioms.

## Main declarations

- `literalCommonCauses`, `commonCauses`,
- `hasConfArcConn_iff_commonCauses_or_bidir`, `hasConfArcConn_iff_nonempty_commonCauses_of_isDAG`,
  `not_hasConfArcConn_iff_commonCauses_eq_empty_of_isDAG`,
  `not_hasConfArcConn_latentProjection_iff_commonCauses_eq_empty`,
  `not_hasConfArcConn_latentProjection_finset_iff`,
- `erratum3_commonCause_dag_counterexample`, `erratum3_commonCause_admg_counterexample`,
- `mem_compl_and_not_descendants_of_mem_commonCauses`,
  `isAdjustmentSet_singleton_of_mem_commonCauses`, `not_mem_of_mem_commonCauses`,
  `not_subset_of_blocks_directedConn`, `blocks_T_union_of_blocks_S_union`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

/-! ### Section 5.4: Common-cause characterization and Erratum 3 -/

section CommonCauses
variable {V : Type*}

/-- Literal common-cause set $\mathcal{C}(A, B; T)$ as written in `main.tex:1851–1852`:
vertices `C` having unblocked directed paths to both `A` and `B` given `T`. -/
def literalCommonCauses (G : DirectedMixedGraph V) (A B : V) (T : Set V) : Set V :=
  {C | HasDirectedConn G C A T ∧ HasDirectedConn G C B T}

lemma literalCommonCauses_def (G : DirectedMixedGraph V) (A B : V) (T : Set V) :
    literalCommonCauses G A B T = {C | HasDirectedConn G C A T ∧ HasDirectedConn G C B T} := by
  rfl

@[simp, grind =] theorem mem_literalCommonCauses_iff {G : DirectedMixedGraph V} {A B C : V}
    {T : Set V} :
    C ∈ literalCommonCauses G A B T ↔ HasDirectedConn G C A T ∧ HasDirectedConn G C B T := by
  rfl

theorem literalCommonCauses_comm (G : DirectedMixedGraph V) (A B : V) (T : Set V) :
    literalCommonCauses G A B T = literalCommonCauses G B A T := by
  ext C; simp [and_comm]

/-- Repaired common-cause set `commonCauses G A B T`: vertices `C ∉ T ∪ {A, B}` with an
unblocked directed path `C ↝ A` given `insert B T` and `C ↝ B` given `insert A T`. -/
def commonCauses (G : DirectedMixedGraph V) (A B : V) (T : Set V) : Set V :=
  {C | C ∉ T ∧ C ≠ A ∧ C ≠ B ∧
    HasDirectedConn G C A (insert B T) ∧ HasDirectedConn G C B (insert A T)}

lemma commonCauses_def (G : DirectedMixedGraph V) (A B : V) (T : Set V) :
    commonCauses G A B T = {C | C ∉ T ∧ C ≠ A ∧ C ≠ B ∧
      HasDirectedConn G C A (insert B T) ∧ HasDirectedConn G C B (insert A T)} := by rfl

@[simp, grind =] theorem mem_commonCauses_iff {G : DirectedMixedGraph V} {A B C : V}
    {T : Set V} :
    C ∈ commonCauses G A B T ↔ C ∉ T ∧ C ≠ A ∧ C ≠ B ∧
      HasDirectedConn G C A (insert B T) ∧ HasDirectedConn G C B (insert A T) := by rfl

theorem commonCauses_comm (G : DirectedMixedGraph V) (A B : V) (T : Set V) :
    commonCauses G A B T = commonCauses G B A T := by
  ext C; simp only [mem_commonCauses_iff]; tauto

theorem commonCauses_anti {G : DirectedMixedGraph V} {A B : V} {T₁ T₂ : Set V} (h : T₁ ⊆ T₂) :
    commonCauses G A B T₂ ⊆ commonCauses G A B T₁ := fun _ hC ↦
  ⟨fun hT₁ ↦ hC.1 (h hT₁), hC.2.1, hC.2.2.1,
    hC.2.2.2.1.mono_compl (Set.insert_subset_insert h),
    hC.2.2.2.2.mono_compl (Set.insert_subset_insert h)⟩

theorem commonCauses_subset_literalCommonCauses (G : DirectedMixedGraph V) (A B : V)
    (T : Set V) : commonCauses G A B T ⊆ literalCommonCauses G A B T := fun _ hC ↦
  ⟨hC.2.2.2.1.mono_compl (Set.subset_insert B T),
    hC.2.2.2.2.mono_compl (Set.subset_insert A T)⟩

theorem commonCauses_subset_strictAncestors (G : DirectedMixedGraph V) (A B : V) (T : Set V) :
    commonCauses G A B T ⊆ G.strictAncestors A ∩ G.strictAncestors B := fun _ hC ↦
  ⟨mem_strictAncestors_iff.mpr (mem_strictDescendants_iff.mp hC.2.2.2.1.mem_strictDescendants),
    mem_strictAncestors_iff.mpr (mem_strictDescendants_iff.mp hC.2.2.2.2.mem_strictDescendants)⟩

end CommonCauses

private lemma hasDirectedConn_elim {V : Type*} {G : DirectedMixedGraph V} {u v : V} {T : Set V}
    (h : HasDirectedConn G u v T) :
    ∃ p : G.Walk u v, 0 < p.length ∧ p.IsPath ∧ p.IsDirected ∧ p.IsAncestrallyUnblocked T := by
  obtain ⟨p, hp⟩ := hasDirectedConn_iff.mp h
  obtain ⟨hp_dir, hunb⟩ := mem_unblockedDirectedPaths_iff.mp hp
  obtain ⟨hl, hpath, hdir⟩ := mem_directedPaths_iff.mp hp_dir
  exact ⟨p, hl, hpath, hdir, hunb⟩

section CommonCauseCharacterization
variable {V : Type*}

private lemma walk_split_of_mem_support {G : DirectedMixedGraph V} {x : V} :
    ∀ {u v : V} (p : G.Walk u v), x ∈ p.support →
      ∃ (p₁ : G.Walk u x) (p₂ : G.Walk x v), p = p₁.append p₂
  | _, _, .nil, hx => by
    rw [Walk.support_nil, List.mem_singleton] at hx; subst hx
    exact ⟨.nil, .nil, (Walk.nil_append .nil).symm⟩
  | _, _, .cons s q, hx => by
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨.nil, .cons s q, (Walk.nil_append _).symm⟩
    · obtain ⟨q₁, q₂, hq⟩ := walk_split_of_mem_support q hx'
      exact ⟨.cons s q₁, q₂, by rw [Walk.cons_append, hq]⟩

private lemma exists_last_mem_split {G : DirectedMixedGraph V} {A : V} {S : Set V}
    (hAn : A ∉ S) : ∀ {u : V} (p : G.Walk u A), (∃ z ∈ p.support, z ∈ S) →
      ∃ (w : V) (a₁ : G.Walk u w) (q₁ : G.Walk w A), w ∈ p.support ∧ w ∈ S ∧
        0 < q₁.length ∧ p = a₁.append q₁ ∧ ∀ x ∈ q₁.support, x ∈ S → x = w
  | _, .nil, ⟨z, hz, hzS⟩ => by
    rw [Walk.support_nil, List.mem_singleton] at hz; exact (hAn (hz ▸ hzS)).elim
  | u₀, .cons s r, hex => by
    classical
    by_cases hr : ∃ z ∈ r.support, z ∈ S
    · obtain ⟨w, a₁, q₁, hw, hwS, hq₁, hr_eq, huniq⟩ := exists_last_mem_split hAn r hr
      exact ⟨w, .cons s a₁, q₁, by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw,
        hwS, hq₁, by rw [Walk.cons_append, hr_eq], huniq⟩
    · have huS : u₀ ∈ S := by
        obtain ⟨z, hz, hzS⟩ := hex; rw [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (· ▸ hzS) fun hzr ↦ (hr ⟨z, hzr, hzS⟩).elim
      refine ⟨u₀, .nil, .cons s r, Walk.start_mem_support _, huS, by simp,
        (Walk.nil_append _).symm, fun x hx hxS ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hx
      exact hx.elim id fun hxr ↦ (hr ⟨x, hxr, hxS⟩).elim

private lemma isPath_append_of_inter_eq {G : DirectedMixedGraph V} {w B : V}
    {q : G.Walk w B} (hq : q.IsPath) : ∀ {A : V} {p : G.Walk A w}, p.IsPath →
      (∀ x ∈ p.support, x ∈ q.support → x = w) → (p.append q).IsPath
  | _, .nil, _, _ => by rw [Walk.nil_append]; exact hq
  | _, .cons _ r, hp, hinter => by
    rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp
    rw [Walk.cons_append, Walk.isPath_iff, Walk.support_cons, List.nodup_cons,
      Walk.mem_support_append_iff, not_or]
    exact ⟨⟨hp.1, fun haq ↦ hp.1 (hinter _ (Walk.start_mem_support _) haq ▸ r.end_mem_support)⟩,
      Walk.isPath_iff.mp (isPath_append_of_inter_eq hq (Walk.isPath_iff.mpr hp.2) fun x hx ↦
        hinter x (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hx))⟩

private lemma directed_avoid_of_unblocked {G : DirectedMixedGraph V} {u v : V} {T : Set V}
    {p : G.Walk u v} (hdir : p.IsDirected) (hunb : p.IsAncestrallyUnblocked T) :
    ∀ x ∈ p.interiorSupport, x ∉ T := by
  rw [Walk.isAncestrallyUnblocked_iff, hdir.isColliderFree.nonColliders_eq_interiorSupport] at hunb
  exact hunb.1

private lemma not_mem_support_of_avoiding {G : DirectedMixedGraph V} {u v z : V}
    {p : G.Walk u v} (hl : 0 < p.length) (huz : u ≠ z) (hvz : v ≠ z)
    (havoid : ∀ x ∈ p.interiorSupport, x ≠ z) : z ∉ p.support := by
  rw [Walk.mem_support_iff_of_length_pos hl]
  rintro (rfl | hz | rfl) <;> [exact huz rfl; exact havoid z hz rfl; exact hvz rfl]

private lemma hasConfArcConn_of_rev_directed_append_tail {G : DirectedMixedGraph V} {A w B : V}
    {T : Set V} {q₁ : G.Walk w A} {tail : G.Walk w B} (hq₁_pos : 0 < q₁.length)
    (htail_pos : 0 < tail.length) (hq₁_path : q₁.IsPath) (htail_path : tail.IsPath)
    (hq₁_dir : q₁.IsDirected) (htail_cf : tail.IsColliderFree) (htail_term : tail.hasTermHead)
    (hq₁_unb : ∀ x ∈ q₁.interiorSupport, x ∉ T) (htail_unb : ∀ x ∈ tail.interiorSupport, x ∉ T)
    (hwT : w ∉ T) (hinter : ∀ x ∈ q₁.support, x ∈ tail.support → x = w) :
    HasConfArcConn G A B T := by
  let r := q₁.reverse.append tail
  have hrev_pos : 0 < q₁.reverse.length := by simpa using hq₁_pos
  have hq₁_cf := hq₁_dir.isColliderFree
  have hr_col : r.colliders = [] := by
    rw [Walk.colliders_append hrev_pos htail_pos, Walk.hasTermHead_reverse,
      hq₁_dir.hasInitHead_eq_false, Bool.false_and, Walk.colliders_reverse,
      Walk.isColliderFree_iff.mp hq₁_cf, Walk.isColliderFree_iff.mp htail_cf]; simp
  have hr_cf : r.IsColliderFree := Walk.isColliderFree_iff.mpr hr_col
  have hr_unb : r.IsAncestrallyUnblocked T := by
    rw [Walk.isAncestrallyUnblocked_iff, Walk.nonColliders_append hrev_pos htail_pos, hr_col,
      Walk.hasTermHead_reverse, hq₁_dir.hasInitHead_eq_false, Bool.false_and,
      Walk.nonColliders_reverse, hq₁_cf.nonColliders_eq_interiorSupport,
      htail_cf.nonColliders_eq_interiorSupport]
    refine ⟨fun z hz ↦ ?_, by simp⟩
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append,
      List.mem_append, List.mem_reverse, List.mem_cons] at hz
    rcases hz with hz | rfl | hz <;> [exact hq₁_unb z hz; exact hwT; exact htail_unb z hz]
  exact hasConfArcConn_iff.mpr ⟨r, mem_unblockedConfoundingArcs_iff.mpr ⟨mem_confoundingArcs_iff.mpr
    ⟨by simp [r]; omega, isPath_append_of_inter_eq htail_path hq₁_path.reverse
      fun x hx ↦ hinter x (by simpa using hx),
      by rw [Walk.hasInitHead_append_of_length_pos _ hrev_pos, Walk.hasInitHead_reverse]
         exact hq₁_dir.hasTermHead_of_length_pos hq₁_pos,
      by rw [Walk.hasTermHead_append_of_length_pos _ htail_pos]; exact htail_term, hr_cf⟩,
    hr_unb⟩⟩

private lemma hasConfArcConn_of_intersecting_directed {G : DirectedMixedGraph V} {U₁ U₂ A B : V}
    {T : Set V} (hne : A ≠ B) (hU₁B : U₁ ≠ B) (hU₂A : U₂ ≠ A) (hU₁T : U₁ ∉ T)
    {p₁ : G.Walk U₁ A} {p₂ : G.Walk U₂ B} (hp₁_pos : 0 < p₁.length) (hp₁_path : p₁.IsPath)
    (hp₁_dir : p₁.IsDirected) (hp₁_unb : p₁.IsAncestrallyUnblocked (insert B T))
    (hp₂_pos : 0 < p₂.length) (hp₂_path : p₂.IsPath) (hp₂_dir : p₂.IsDirected)
    (hp₂_unb : p₂.IsAncestrallyUnblocked (insert A T))
    (hinter : ∃ z ∈ p₁.support, z ∈ p₂.support) : HasConfArcConn G A B T := by
  have hp₁_avoid := directed_avoid_of_unblocked hp₁_dir hp₁_unb
  have hp₂_avoid := directed_avoid_of_unblocked hp₂_dir hp₂_unb
  have hA_not : A ∉ p₂.support := not_mem_support_of_avoiding hp₂_pos hU₂A hne.symm
    fun x hx hxa ↦ hp₂_avoid x hx (hxa ▸ mem_insert A T)
  have hB_not : B ∉ p₁.support := not_mem_support_of_avoiding hp₁_pos hU₁B hne
    fun x hx hxb ↦ hp₁_avoid x hx (hxb ▸ mem_insert B T)
  obtain ⟨w, a₁, q₁, hw_p₁, hw_p₂, hq₁_pos, hp₁_eq, huniq⟩ :=
    exists_last_mem_split (S := {z | z ∈ p₂.support}) hA_not p₁ hinter
  obtain ⟨a₂, q₂, hp₂_eq⟩ := walk_split_of_mem_support p₂ hw_p₂
  have hq₂_pos : 0 < q₂.length := Nat.pos_of_ne_zero fun h0 ↦
    hB_not (Walk.eq_of_length_eq_zero h0 ▸ hw_p₁)
  have hwT : w ∉ T := by
    rw [Walk.mem_support_iff_of_length_pos hp₁_pos] at hw_p₁
    rcases hw_p₁ with rfl | hw_int | rfl
    · exact hU₁T
    · exact fun h ↦ hp₁_avoid w hw_int (mem_insert_of_mem B h)
    · exact (hA_not hw_p₂).elim
  rw [hp₁_eq] at hp₁_path hp₁_dir; rw [hp₂_eq] at hp₂_path hp₂_dir
  have hq₂_dir := (Walk.isDirected_append_iff.mp hp₂_dir).2
  exact hasConfArcConn_of_rev_directed_append_tail hq₁_pos hq₂_pos hp₁_path.of_append_right
    hp₂_path.of_append_right (Walk.isDirected_append_iff.mp hp₁_dir).2 hq₂_dir.isColliderFree
    (hq₂_dir.hasTermHead_of_length_pos hq₂_pos)
    (fun x hx h ↦ hp₁_avoid x (hp₁_eq ▸ Walk.interiorSupport_subset_append_right a₁ q₁ hx)
      (mem_insert_of_mem B h))
    (fun x hx h ↦ hp₂_avoid x (hp₂_eq ▸ Walk.interiorSupport_subset_append_right a₂ q₂ hx)
      (mem_insert_of_mem A h)) hwT (fun x hx₁ hx₂ ↦ huniq x hx₁ (hp₂_eq ▸ by simp [hx₂]))

private lemma hasConfArcConn_of_mem_commonCauses {G : DirectedMixedGraph V} {A B C : V}
    {T : Set V} (hne : A ≠ B) (hC : C ∈ commonCauses G A B T) : HasConfArcConn G A B T := by
  obtain ⟨hCT, hCA, hCB, hconn₁, hconn₂⟩ := mem_commonCauses_iff.mp hC
  obtain ⟨p₁, hp₁_pos, hp₁_path, hp₁_dir, hp₁_unb⟩ := hasDirectedConn_elim hconn₁
  obtain ⟨p₂, hp₂_pos, hp₂_path, hp₂_dir, hp₂_unb⟩ := hasDirectedConn_elim hconn₂
  exact hasConfArcConn_of_intersecting_directed hne hCB hCA hCT hp₁_pos hp₁_path hp₁_dir hp₁_unb
    hp₂_pos hp₂_path hp₂_dir hp₂_unb ⟨C, p₁.start_mem_support, p₂.start_mem_support⟩

private lemma hasDirectedConn_of_directed_subpath {G : DirectedMixedGraph V} {U A B : V}
    {T : Set V} {p₂ : G.Walk U B} (hp₂_pos : 0 < p₂.length) (hp₂_dir : p₂.IsDirected)
    (hp₂_path : p₂.IsPath) (hp₂_avoid : ∀ x ∈ p₂.interiorSupport, x ∉ T)
    (hA_not : A ∉ p₂.interiorSupport) : HasDirectedConn G U B (insert A T) := by
  refine hasDirectedConn_iff.mpr ⟨p₂, mem_unblockedDirectedPaths_iff.mpr
    ⟨mem_directedPaths_iff.mpr ⟨hp₂_pos, hp₂_path, hp₂_dir⟩, ?_⟩⟩
  have hcf := hp₂_dir.isColliderFree
  rw [Walk.isAncestrallyUnblocked_iff, hcf.nonColliders_eq_interiorSupport,
    Walk.isColliderFree_iff.mp hcf]
  exact ⟨fun x hx hxAT ↦ hxAT.elim (fun h ↦ hA_not (h ▸ hx)) (hp₂_avoid x hx), by simp⟩

private lemma hasDirectedConn_of_reverseDirected_subpath {G : DirectedMixedGraph V} {A U B : V}
    {T : Set V} {p₁ : G.Walk A U} (hp₁_pos : 0 < p₁.length) (hp₁_rev : p₁.IsReverseDirected)
    (hp₁_path : p₁.IsPath) (hp₁_avoid : ∀ x ∈ p₁.interiorSupport, x ∉ T)
    (hB_not : B ∉ p₁.interiorSupport) : HasDirectedConn G U A (insert B T) :=
  hasDirectedConn_of_directed_subpath (by simpa using hp₁_pos)
    (Walk.isDirected_reverse_iff.mpr hp₁_rev) hp₁_path.reverse
    (fun x hx ↦ hp₁_avoid x (by simpa [Walk.interiorSupport_reverse] using hx))
    (by simpa [Walk.interiorSupport_reverse] using hB_not)

private lemma commonCauses_or_bidir_of_hasConfArcConn {G : DirectedMixedGraph V} {A B : V}
    {T : Set V} (h : HasConfArcConn G A B T) :
    (commonCauses G A B T).Nonempty ∨
      ∃ U₁ U₂, U₁ ≠ B ∧ U₂ ≠ A ∧ G.bidirected.Adj U₁ U₂ ∧
        (U₁ = A ∨ (U₁ ∉ T ∧ HasDirectedConn G U₁ A (insert B T))) ∧
        (U₂ = B ∨ (U₂ ∉ T ∧ HasDirectedConn G U₂ B (insert A T))) := by
  obtain ⟨p, hp⟩ := hasConfArcConn_iff.mp h
  obtain ⟨hp_arc, hp_unb⟩ := mem_unblockedConfoundingArcs_iff.mp hp
  obtain ⟨-, hp_path, -, -, hp_cf⟩ := mem_confoundingArcs_iff.mp hp_arc
  have hp_avoid : ∀ z ∈ p.interiorSupport, z ∉ T := by
    rw [Walk.isAncestrallyUnblocked_iff, hp_cf.nonColliders_eq_interiorSupport] at hp_unb
    exact hp_unb.1
  rcases mem_confoundingArcs_trek_decomp hp_arc with
    ⟨C, p₁, p₂, hp₁_pos, hp₂_pos, hp₁_rev, hp₂_dir, rfl⟩ |
    ⟨U₁, U₂, p₁, hbi, p₂, hp₁_rev, hp₂_dir, rfl⟩
  · have hC_int : C ∈ (p₁.append p₂).interiorSupport := by
      rw [Walk.interiorSupport_append hp₁_pos hp₂_pos]; simp
    have hp_path' := hp_path
    rw [Walk.isPath_iff, Walk.support_eq_cons_interiorSupport_concat (by simp; omega),
      List.nodup_cons] at hp_path'
    have hA_not : A ∉ (p₁.append p₂).interiorSupport :=
      fun hA ↦ hp_path'.1 (List.mem_append_left _ hA)
    have hB_not : B ∉ (p₁.append p₂).interiorSupport := fun hB ↦
      (List.nodup_append.mp hp_path'.2).2.2 B hB B (List.mem_singleton.mpr rfl) rfl
    exact .inl ⟨C, mem_commonCauses_iff.mpr ⟨hp_avoid C hC_int, fun hCA ↦ hA_not (hCA ▸ hC_int),
      fun hCB ↦ hB_not (hCB ▸ hC_int),
      hasDirectedConn_of_reverseDirected_subpath hp₁_pos hp₁_rev hp_path.of_append_left
        (fun x hx ↦ hp_avoid x (Walk.interiorSupport_subset_append_left p₁ p₂ hx))
        (fun hB ↦ hB_not (Walk.interiorSupport_subset_append_left p₁ p₂ hB)),
      hasDirectedConn_of_directed_subpath hp₂_pos hp₂_dir hp_path.of_append_right
        (fun x hx ↦ hp_avoid x (Walk.interiorSupport_subset_append_right p₁ p₂ hx))
        (fun hA ↦ hA_not (Walk.interiorSupport_subset_append_right p₁ p₂ hA))⟩⟩
  · refine .inr ⟨U₁, U₂, ?_, ?_, hbi, ?_, ?_⟩
    · rintro rfl; have hs := hp_path.of_append_right
      rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hs; exact hs.1 p₂.end_mem_support
    · rintro rfl; cases p₁ with
      | nil => exact hbi.ne rfl
      | cons _ _ =>
        rw [Walk.isPath_iff, Walk.cons_append, Walk.support_cons, List.nodup_cons] at hp_path
        exact hp_path.1 (by simp [Walk.mem_support_append_iff])
    · cases p₁ with
      | nil => exact .inl rfl
      | cons s₁ r₁ =>
        let q₁ : G.Walk A U₁ := .cons s₁ r₁
        have hU₁_int : U₁ ∈ (q₁.append (.cons (.bidir hbi) p₂)).interiorSupport := by
          rw [Walk.interiorSupport_append (by simp [q₁]) (by simp)]; simp
        have hB_not : B ∉ q₁.interiorSupport := fun hB ↦ by
          rw [Walk.isPath_iff, Walk.support_eq_cons_interiorSupport_concat (by simp),
            List.nodup_cons, List.nodup_append] at hp_path
          exact hp_path.2.2.2 B (Walk.interiorSupport_subset_append_left q₁ _ hB) B
            (List.mem_singleton.mpr rfl) rfl
        exact .inr ⟨hp_avoid U₁ hU₁_int, hasDirectedConn_of_reverseDirected_subpath
          (by simp) hp₁_rev hp_path.of_append_left
          (fun x hx ↦ hp_avoid x (Walk.interiorSupport_subset_append_left q₁ _ hx)) hB_not⟩
    · cases p₂ with
      | nil => exact .inl rfl
      | cons s₂ r₂ =>
        have hq_tail := hp_path.of_append_right
        rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hq_tail
        have hq_sub := Walk.isSubwalk_append_right p₁ (.cons (.bidir hbi) (.cons s₂ r₂))
        have hU₂_int : U₂ ∈ (p₁.append (.cons (.bidir hbi) (.cons s₂ r₂))).interiorSupport :=
          hq_sub.interiorSupport_subset (by rw [Walk.interiorSupport_cons_cons]; simp)
        have hA_not : A ∉ (Walk.cons s₂ r₂).interiorSupport := fun hA ↦ by
          rw [Walk.isPath_iff, Walk.support_eq_cons_interiorSupport_concat (by simp),
            List.nodup_cons] at hp_path
          exact hp_path.1 (List.mem_append_left _ (hq_sub.interiorSupport_subset
            (by rw [Walk.interiorSupport_cons_cons]; exact List.mem_cons_of_mem _ hA)))
        exact .inr ⟨hp_avoid U₂ hU₂_int, hasDirectedConn_of_directed_subpath (by simp) hp₂_dir
          (Walk.isPath_iff.mpr hq_tail.2) (fun x hx ↦ hp_avoid x (hq_sub.interiorSupport_subset
            (by rw [Walk.interiorSupport_cons_cons]; exact List.mem_cons_of_mem _ hx))) hA_not⟩

private lemma bidir_tail_cf_and_term {G : DirectedMixedGraph V} {U₁ U₂ B : V}
    {p₂ : G.Walk U₂ B} (hp₂_pos : 0 < p₂.length) (hp₂_dir : p₂.IsDirected)
    (hbi : G.bidirected.Adj U₁ U₂) :
    (Walk.cons (.bidir hbi) p₂).IsColliderFree ∧ (Walk.cons (.bidir hbi) p₂).hasTermHead := by
  cases p₂ with
  | nil => simp at hp₂_pos
  | cons s₂ _ =>
    have hs₂ : s₂.hasInitHead = false := by simpa using hp₂_dir.hasInitHead_eq_false
    refine ⟨?_, by rw [Walk.hasTermHead_cons_of_length_pos _ hp₂_pos]
                   exact hp₂_dir.hasTermHead_of_length_pos hp₂_pos⟩
    rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons, Step.hasTermHead_bidir, Bool.true_and,
      hs₂]
    exact Walk.isColliderFree_iff.mp hp₂_dir.isColliderFree

private lemma hasConfArcConn_of_bidir_right {G : DirectedMixedGraph V} {A U₂ B : V} {T : Set V}
    (hne : A ≠ B) (hU₂A : U₂ ≠ A) (hbi : G.bidirected.Adj A U₂) (hU₂T : U₂ ∉ T)
    (hconn : HasDirectedConn G U₂ B (insert A T)) : HasConfArcConn G A B T := by
  obtain ⟨p₂, hp₂_pos, hp₂_path, hp₂_dir, hp₂_unb⟩ := hasDirectedConn_elim hconn
  have hp₂_avoid := directed_avoid_of_unblocked hp₂_dir hp₂_unb
  let r : G.Walk A B := .cons (.bidir hbi) p₂
  have hr_path : r.IsPath := by
    rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons]
    exact ⟨not_mem_support_of_avoiding hp₂_pos hU₂A hne.symm fun x hx h ↦
      hp₂_avoid x hx (h ▸ mem_insert A T), Walk.isPath_iff.mp hp₂_path⟩
  obtain ⟨hr_cf, hr_term⟩ := bidir_tail_cf_and_term hp₂_pos hp₂_dir hbi
  have hr_unb : r.IsAncestrallyUnblocked T := by
    cases p₂ with | nil => simp at hp₂_pos | cons _ _ =>
    rw [Walk.isAncestrallyUnblocked_iff, hr_cf.nonColliders_eq_interiorSupport,
      Walk.isColliderFree_iff.mp hr_cf, Walk.interiorSupport_cons_cons]
    exact ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hU₂T) fun hz' hzT ↦
      hp₂_avoid z hz' (mem_insert_of_mem A hzT), by simp⟩
  exact hasConfArcConn_iff.mpr ⟨r, mem_unblockedConfoundingArcs_iff.mpr
    ⟨mem_confoundingArcs_iff.mpr ⟨by simp [r], hr_path, by simp [r], hr_term, hr_cf⟩, hr_unb⟩⟩

private lemma hasConfArcConn_of_bidir_common {G : DirectedMixedGraph V} {A B U₁ U₂ : V}
    {T : Set V} (hne : A ≠ B) (hU₁B : U₁ ≠ B) (hU₂A : U₂ ≠ A) (hbi : G.bidirected.Adj U₁ U₂)
    (hU₁ : U₁ = A ∨ (U₁ ∉ T ∧ HasDirectedConn G U₁ A (insert B T)))
    (hU₂ : U₂ = B ∨ (U₂ ∉ T ∧ HasDirectedConn G U₂ B (insert A T))) :
    HasConfArcConn G A B T := by
  rcases hU₁ with rfl | ⟨hU₁T, hconn₁⟩ <;> rcases hU₂ with rfl | ⟨hU₂T, hconn₂⟩
  · exact hasConfArcConn_iff.mpr ⟨.single (.bidir hbi), mem_unblockedConfoundingArcs_iff.mpr
      ⟨mem_confoundingArcs_iff.mpr ⟨by simp, Walk.isPath_cons_nil_iff.mpr hne,
        by simp, by simp, Walk.isColliderFree_cons_nil _⟩, by simp⟩⟩
  · exact hasConfArcConn_of_bidir_right hne hU₂A hbi hU₂T hconn₂
  · exact (hasConfArcConn_of_bidir_right hne.symm hU₁B hbi.symm hU₁T hconn₁).symm
  · classical
    obtain ⟨p₁, hp₁_pos, hp₁_path, hp₁_dir, hp₁_unb⟩ := hasDirectedConn_elim hconn₁
    obtain ⟨p₂, hp₂_pos, hp₂_path, hp₂_dir, hp₂_unb⟩ := hasDirectedConn_elim hconn₂
    by_cases hinter : ∃ z ∈ p₁.support, z ∈ p₂.support
    · exact hasConfArcConn_of_intersecting_directed hne hU₁B hU₂A hU₁T hp₁_pos hp₁_path hp₁_dir
        hp₁_unb hp₂_pos hp₂_path hp₂_dir hp₂_unb hinter
    · push Not at hinter
      let tail : G.Walk U₁ B := .cons (.bidir hbi) p₂
      have htail_path : tail.IsPath := by
        rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons]
        exact ⟨hinter U₁ p₁.start_mem_support, Walk.isPath_iff.mp hp₂_path⟩
      obtain ⟨htail_cf, htail_term⟩ := bidir_tail_cf_and_term hp₂_pos hp₂_dir hbi
      refine hasConfArcConn_of_rev_directed_append_tail hp₁_pos (by simp [tail]) hp₁_path htail_path
        hp₁_dir htail_cf htail_term
        (fun x hx h ↦ directed_avoid_of_unblocked hp₁_dir hp₁_unb x hx (mem_insert_of_mem B h))
        (fun x hx h ↦ ?_) hU₁T fun x hx hx_tail ↦ ?_
      · cases p₂ with | nil => simp at hp₂_pos | cons _ _ =>
        rw [Walk.interiorSupport_cons_cons, List.mem_cons] at hx
        exact hx.elim (fun h' ↦ hU₂T (h' ▸ h)) fun hx' ↦
          directed_avoid_of_unblocked hp₂_dir hp₂_unb x hx' (mem_insert_of_mem A h)
      · rw [Walk.support_cons, List.mem_cons] at hx_tail
        exact hx_tail.elim id fun hx₂ ↦ (hinter x hx hx₂).elim

/-- **Repaired common-cause / bidirected characterization**: in any directed mixed graph `G`,
distinct `A ≠ B` are connected by an ancestrally unblocked confounding arc given `T` iff either
`commonCauses G A B T` is nonempty or there is a bidirected edge `U₁ ↔ U₂` reachable back to `A`
and `B` via unblocked directed paths avoiding `T` (and `{B}`, `{A}`, respectively). -/
theorem hasConfArcConn_iff_commonCauses_or_bidir {G : DirectedMixedGraph V} {A B : V}
    (hne : A ≠ B) (T : Set V) :
    HasConfArcConn G A B T ↔ (commonCauses G A B T).Nonempty ∨
      ∃ U₁ U₂, U₁ ≠ B ∧ U₂ ≠ A ∧ G.bidirected.Adj U₁ U₂ ∧
        (U₁ = A ∨ (U₁ ∉ T ∧ HasDirectedConn G U₁ A (insert B T))) ∧
        (U₂ = B ∨ (U₂ ∉ T ∧ HasDirectedConn G U₂ B (insert A T))) := by
  refine ⟨commonCauses_or_bidir_of_hasConfArcConn, ?_⟩
  rintro (⟨_, hC⟩ | ⟨_, _, hU₁B, hU₂A, hbi, hU₁, hU₂⟩)
  · exact hasConfArcConn_of_mem_commonCauses hne hC
  · exact hasConfArcConn_of_bidir_common hne hU₁B hU₂A hbi hU₁ hU₂

/-- **Repaired DAG common-cause characterization**: in any pure DAG `G`, distinct `A ≠ B` are
connected by an ancestrally unblocked confounding arc given `T` iff `commonCauses G A B T` is
nonempty. -/
theorem hasConfArcConn_iff_nonempty_commonCauses_of_isDAG {G : DirectedMixedGraph V}
    (hG : G.IsDAG) {A B : V} (hne : A ≠ B) (T : Set V) :
    HasConfArcConn G A B T ↔ (commonCauses G A B T).Nonempty := by
  rw [hasConfArcConn_iff_commonCauses_or_bidir hne T, hG.bidirected_eq_bot]
  simp

/-- Negated form of the repaired DAG common-cause characterization:
`¬ HasConfArcConn G A B T ↔ commonCauses G A B T = ∅`. -/
theorem not_hasConfArcConn_iff_commonCauses_eq_empty_of_isDAG {G : DirectedMixedGraph V}
    (hG : G.IsDAG) {A B : V} (hne : A ≠ B) (T : Set V) :
    ¬ HasConfArcConn G A B T ↔ commonCauses G A B T = ∅ := by
  rw [hasConfArcConn_iff_nonempty_commonCauses_of_isDAG hG hne T, Set.not_nonempty_iff_eq_empty]

/-- **Latent-projection common-cause characterization**: for a latent projection
`G := Gbar.latentProjection {v | obs v}` of a DAG `Gbar`, distinct observed vertices `A ≠ B`, and
`T : Set {v : Vbar // obs v}`, `¬ HasConfArcConn G A B T` holds iff
`commonCauses Gbar A.1 B.1 (Subtype.val '' T) = ∅`. -/
theorem not_hasConfArcConn_latentProjection_iff_commonCauses_eq_empty
    {Vbar : Type*} {Gbar : DirectedMixedGraph Vbar} (hGbar : Gbar.IsDAG)
    (obs : Vbar → Prop) {A B : {v : Vbar // obs v}} (hne : A ≠ B)
    (T : Set {v : Vbar // obs v}) :
    ¬ HasConfArcConn (Gbar.latentProjection {v | obs v}) A B T ↔
      commonCauses Gbar A.1 B.1 (Subtype.val '' T) = ∅ := by
  have hpres := thm2_preserve_confArc hGbar.isADMG (A := A.1) (B := B.1)
    (C := Subtype.val '' T) (V' := {v | obs v}) A.2 B.2 (Subtype.coe_image_subset {v | obs v} T)
  have hpre : {x : {v : Vbar | obs v} | x.1 ∈ Subtype.val '' T} = T := by
    ext x; simp [Subtype.val_injective.eq_iff]
  simp only [hpre, Subtype.coe_eta] at hpres
  rw [← hpres, not_hasConfArcConn_iff_commonCauses_eq_empty_of_isDAG hGbar
    (Subtype.coe_injective.ne hne)]

/-- `Finset` corollary of `not_hasConfArcConn_latentProjection_iff_commonCauses_eq_empty`. -/
theorem not_hasConfArcConn_latentProjection_finset_iff
    {Vbar : Type*} [DecidableEq Vbar] {Gbar : DirectedMixedGraph Vbar} (hGbar : Gbar.IsDAG)
    (obs : Vbar → Prop) {A B : {v : Vbar // obs v}} (hne : A ≠ B)
    (S L : Finset {v : Vbar // obs v}) :
    ¬ HasConfArcConn (Gbar.latentProjection {v | obs v}) A B ((S : Set _) ∪ (L : Set _)) ↔
      commonCauses Gbar A.1 B.1 (Subtype.val '' (↑(S ∪ L) : Set {v // obs v})) = ∅ := by
  simpa [Finset.coe_union] using not_hasConfArcConn_latentProjection_iff_commonCauses_eq_empty
    hGbar obs hne ((S ∪ L : Finset {v : Vbar // obs v}) : Set {v : Vbar // obs v})

end CommonCauseCharacterization

section Erratum3Counterexamples

/-- **Erratum 3a (pure DAG counterexample on `chainDAGFinThree`, $0 \to 2 \to 1$)**:
with `A = 2`, `B = 1`, `T = ∅`, `0 ∈ literalCommonCauses chainDAGFinThree 2 1 ∅` holds, whereas
`0 ∉ commonCauses chainDAGFinThree 2 1 ∅` (`commonCauses ... = ∅`) and
`¬ HasConfArcConn chainDAGFinThree 2 1 ∅`. -/
theorem erratum3_commonCause_dag_counterexample :
    (0 : Fin 3) ∈ literalCommonCauses chainDAGFinThree 2 1 ∅ ∧
      (0 : Fin 3) ∉ commonCauses chainDAGFinThree 2 1 ∅ ∧
      commonCauses chainDAGFinThree 2 1 ∅ = ∅ ∧
      ¬ HasConfArcConn chainDAGFinThree 2 1 ∅ := by
  have h02a : chainDAGFinThree.directed.Adj 0 2 :=
    (chainDAGFinThree_directed_adj 0 2).mpr (.inl ⟨rfl, rfl⟩)
  have h02 : HasDirectedConn chainDAGFinThree 0 2 ∅ :=
    (hasDirectedConn_empty_iff_mem_strictDescendants isDAG_chainDAGFinThree.isADMG).mpr
      (mem_strictDescendants_iff.mpr (.single h02a))
  have h01 : HasDirectedConn chainDAGFinThree 0 1 ∅ :=
    (hasDirectedConn_empty_iff_mem_strictDescendants isDAG_chainDAGFinThree.isADMG).mpr
      (mem_strictDescendants_iff.mpr
        (.head h02a (.single ((chainDAGFinThree_directed_adj 2 1).mpr (.inr ⟨rfl, rfl⟩)))))
  have hcc_empty : commonCauses chainDAGFinThree 2 1 ∅ = ∅ := by
    ext c; simp only [mem_commonCauses_iff, mem_empty_iff_false, iff_false]
    rintro ⟨_, hc2, _, -, hp₁⟩; obtain ⟨p, hl, -, hdir, hunb⟩ := hasDirectedConn_elim hp₁
    cases p with
    | nil => simp at hl
    | @cons _ m _ s q =>
      obtain ⟨hs, hq⟩ := Walk.isDirected_cons.mp hdir
      rcases (chainDAGFinThree_directed_adj c m).mp hs.adj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases q with | cons s₂ r =>
        obtain ⟨hs₂, _⟩ := Walk.isDirected_cons.mp hq
        rcases (chainDAGFinThree_directed_adj 2 _).mp hs₂.adj with ⟨h, _⟩ | ⟨_, rfl⟩
        · exact absurd h (by decide)
        · have h2nc : (2 : Fin 3) ∈ (Walk.cons s (Walk.cons s₂ r)).nonColliders := by
            rw [Walk.nonColliders_cons_cons, hs.hasTermHead, hs₂.hasInitHead]; simp
          exact (Walk.isAncestrallyUnblocked_iff.mp hunb).1 2 h2nc (by simp)
      · exact hc2 rfl
  exact ⟨⟨h02, h01⟩, fun hm ↦ by rw [hcc_empty] at hm; exact hm, hcc_empty,
    (not_hasConfArcConn_iff_commonCauses_eq_empty_of_isDAG isDAG_chainDAGFinThree
      (by decide) ∅).mpr hcc_empty⟩

/-- **Erratum 3b (ADMG counterexample on `bowADMGFinTwo`, $0 \to 1$ and $0 \leftrightarrow 1$)**:
both `literalCommonCauses` and `commonCauses` are empty, yet `HasConfArcConn bowADMGFinTwo 0 1 ∅`
holds via `0 ↔ 1`. -/
theorem erratum3_commonCause_admg_counterexample :
    literalCommonCauses bowADMGFinTwo 0 1 ∅ = ∅ ∧
      commonCauses bowADMGFinTwo 0 1 ∅ = ∅ ∧ HasConfArcConn bowADMGFinTwo 0 1 ∅ := by
  have hlit : literalCommonCauses bowADMGFinTwo 0 1 ∅ = ∅ := by
    ext c; simp only [mem_literalCommonCauses_iff, mem_empty_iff_false, iff_false, not_and]
    intro hc0 _
    obtain ⟨w, _, hadj⟩ := TransGen.tail'_iff.mp
      (mem_strictDescendants_iff.mp hc0.mem_strictDescendants)
    rcases (bowADMGFinTwo_directed_adj w 0).mp hadj with ⟨_, h0⟩; exact absurd h0 (by decide)
  refine ⟨hlit, Set.eq_empty_of_subset_empty
    ((commonCauses_subset_literalCommonCauses bowADMGFinTwo 0 1 ∅).trans hlit.subset),
    hasConfArcConn_iff.mpr ⟨.single (.bidir ((bowADMGFinTwo_bidirected_adj 0 1).mpr
      (.inl ⟨rfl, rfl⟩))), mem_unblockedConfoundingArcs_iff.mpr ⟨mem_confoundingArcs_iff.mpr
        ⟨by simp, Walk.isPath_cons_nil_iff.mpr (by decide), by simp, by simp,
          Walk.isColliderFree_cons_nil _⟩, by simp⟩⟩⟩

end Erratum3Counterexamples

/-! ### Section 5.4: Automatic target-admissibility and termination lemmas -/

section AdmissibilityAndTermination

/-- Whenever `S` is an adjustment set for `(X, Y)` in `G := Gbar.latentProjection {v | obs v}`
and `A, B ∈ S ∪ {X, Y}` (`A ≠ B`), every observed vertex `⟨C, hc⟩` with
`C ∈ commonCauses Gbar A.1 B.1 Tbar` automatically avoids `{A, B}` and satisfies
`IsAdjustmentSet G X Y {⟨C, hc⟩}` (i.e., avoids `{X, Y}` and strict descendants of `X` and `Y`). -/
theorem mem_compl_and_not_descendants_of_mem_commonCauses
    {Vbar : Type*} {Gbar : DirectedMixedGraph Vbar} (hGbar : Gbar.IsADMG)
    (obs : Vbar → Prop) {X Y A B : {v : Vbar // obs v}} (hne : A ≠ B)
    {S : Set {v : Vbar // obs v}}
    (hS : IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y S)
    (hA : A ∈ S ∪ ({X, Y} : Set {v : Vbar // obs v}))
    (hB : B ∈ S ∪ ({X, Y} : Set {v : Vbar // obs v}))
    {Tbar : Set Vbar} {C : Vbar} (hC : C ∈ commonCauses Gbar A.1 B.1 Tbar) (hc : obs C) :
    ({⟨C, hc⟩} : Set {v : Vbar // obs v}) ⊆ ({A, B} : Set {v : Vbar // obs v})ᶜ ∧
      IsAdjustmentSet (Gbar.latentProjection {v | obs v}) X Y {⟨C, hc⟩} := by
  let G := Gbar.latentProjection {v | obs v}; have hG : G.IsADMG := hGbar.latentProjection _
  obtain ⟨-, hSX, hSY⟩ := isAdjustmentSet_iff.mp hS
  obtain ⟨-, hCA, hCB, hconnA, hconnB⟩ := mem_commonCauses_iff.mp hC
  have no_reach : ∀ {W : {v : Vbar // obs v}}, (W = X ∨ W = Y) →
      Disjoint S (G.strictDescendants W) → ¬ ReflTransGen G.directed.Adj W ⟨C, hc⟩ := by
    intro W hW hSW hWC
    have hWC_bar := (hGbar.reflTransGen_latentProjection_directed_iff (S := {v | obs v})).mp hWC
    have checkZ : ∀ {Z : {v : Vbar // obs v}}, TransGen Gbar.directed.Adj C Z.1 →
        Z ∈ S ∪ ({X, Y} : Set _) → Z ≠ W ∧ Z ∈ ({X, Y} : Set _) := by
      intro Z hCZ hZ
      have hWZ : Z ∈ G.strictDescendants W := mem_strictDescendants_iff.mpr
        ((hGbar.transGen_latentProjection_directed_iff (S := {v | obs v})).mpr
          (TransGen.trans_right hWC_bar hCZ))
      rcases hZ with hZS | hZXY
      · exact (disjoint_left.mp hSW hZS hWZ).elim
      · exact ⟨fun hZW ↦ hG.notMem_strictDescendants_self W (hZW ▸ hWZ), hZXY⟩
    obtain ⟨hAnW, hAXY⟩ := checkZ (mem_strictDescendants_iff.mp hconnA.mem_strictDescendants) hA
    obtain ⟨hBnW, hBXY⟩ := checkZ (mem_strictDescendants_iff.mp hconnB.mem_strictDescendants) hB
    simp only [mem_insert_iff, mem_singleton_iff] at hAXY hBXY
    rcases hW with rfl | rfl <;> rcases hAXY with rfl | rfl <;> rcases hBXY with rfl | rfl <;>
      first | exact hAnW rfl | exact hBnW rfl | exact hne rfl
  refine ⟨?_, isAdjustmentSet_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rintro z rfl (rfl | rfl) <;> [exact hCA rfl; exact hCB rfl]
  · rintro z rfl (rfl | rfl) <;>
      [exact no_reach (.inl rfl) hSX .refl; exact no_reach (.inr rfl) hSY .refl]
  · exact disjoint_left.mpr fun z hz hd ↦ by
      obtain rfl := hz
      exact no_reach (.inl rfl) hSX (mem_strictDescendants_iff.mp hd).to_reflTransGen
  · exact disjoint_left.mpr fun z hz hd ↦ by
      obtain rfl := hz
      exact no_reach (.inr rfl) hSY (mem_strictDescendants_iff.mp hd).to_reflTransGen

/-- Plain `(A, B)` specialization of `mem_compl_and_not_descendants_of_mem_commonCauses`. -/
theorem isAdjustmentSet_singleton_of_mem_commonCauses
    {Vbar : Type*} {Gbar : DirectedMixedGraph Vbar} (hGbar : Gbar.IsADMG)
    (obs : Vbar → Prop) {A B : {v : Vbar // obs v}} (hne : A ≠ B)
    {Tbar : Set Vbar} {C : Vbar} (hC : C ∈ commonCauses Gbar A.1 B.1 Tbar) (hc : obs C) :
    IsAdjustmentSet (Gbar.latentProjection {v | obs v}) A B {⟨C, hc⟩} :=
  (mem_compl_and_not_descendants_of_mem_commonCauses hGbar obs hne
    (isAdjustmentSet_empty _ A B) (.inr (.inl rfl)) (.inr (.inr rfl)) hC hc).2

/-- Any observed vertex `C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' T)` is outside `T`. -/
theorem not_mem_of_mem_commonCauses {Vbar : Type*} {Gbar : DirectedMixedGraph Vbar}
    {obs : Vbar → Prop} {A B : {v : Vbar // obs v}} {T : Finset {v : Vbar // obs v}}
    {C : Vbar} (hC : C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})))
    (hc : obs C) : ⟨C, hc⟩ ∉ T := fun hmem ↦
  (mem_commonCauses_iff.mp hC).1 ⟨⟨C, hc⟩, hmem, rfl⟩

/-- Any mediator set `M` blocking `C ↝ A` given `insert B.1 (T ∪ M)` or `C ↝ B` given
`insert A.1 (T ∪ M)` cannot be a subset of `T` when `C ∈ commonCauses ... T`. -/
theorem not_subset_of_blocks_directedConn {Vbar : Type*} [DecidableEq Vbar]
    {Gbar : DirectedMixedGraph Vbar} {obs : Vbar → Prop} {A B : {v : Vbar // obs v}}
    {T M : Finset {v : Vbar // obs v}} {C : Vbar}
    (hC : C ∈ commonCauses Gbar A.1 B.1 (Subtype.val '' (T : Set {v // obs v})))
    (hblk :
      ¬ HasDirectedConn Gbar C A.1 (insert B.1 (Subtype.val '' (↑(T ∪ M) : Set {v // obs v}))) ∨
        ¬ HasDirectedConn Gbar C B.1 (insert A.1 (Subtype.val '' (↑(T ∪ M) : Set {v // obs v})))) :
    ¬ (M ⊆ T) := by
  intro hMT; rw [Finset.union_eq_left.mpr hMT] at hblk
  obtain ⟨-, -, -, hCA, hCB⟩ := mem_commonCauses_iff.mp hC
  exact hblk.elim (fun h ↦ h hCA) (fun h ↦ h hCB)

/-- If `S ⊆ T` and `M` blocks `C ↝ A` or `C ↝ B` relative to `S ∪ M`, then `M` also blocks
relative to `insert _ (T ∪ M)`. -/
theorem blocks_T_union_of_blocks_S_union {Vbar : Type*} [DecidableEq Vbar]
    {Gbar : DirectedMixedGraph Vbar} {obs : Vbar → Prop} {A B : {v : Vbar // obs v}}
    {S T M : Finset {v : Vbar // obs v}} (hST : S ⊆ T) {C : Vbar}
    (hblk :
      ¬ HasDirectedConn Gbar C A.1 (Subtype.val '' (↑(S ∪ M) : Set {v // obs v})) ∨
        ¬ HasDirectedConn Gbar C B.1 (Subtype.val '' (↑(S ∪ M) : Set {v // obs v}))) :
    ¬ HasDirectedConn Gbar C A.1 (insert B.1 (Subtype.val '' (↑(T ∪ M) : Set {v // obs v}))) ∨
      ¬ HasDirectedConn Gbar C B.1 (insert A.1 (Subtype.val '' (↑(T ∪ M) : Set {v // obs v}))) := by
  have hsub : Subtype.val '' (↑(S ∪ M) : Set {v // obs v}) ⊆
      Subtype.val '' (↑(T ∪ M) : Set {v // obs v}) :=
    Set.image_mono (Finset.coe_subset.mpr (Finset.union_subset_union_left hST))
  exact hblk.elim (fun hA ↦ .inl fun hc ↦ hA (hc.mono_compl (hsub.trans (Set.subset_insert _ _))))
    (fun hB ↦ .inr fun hc ↦ hB (hc.mono_compl (hsub.trans (Set.subset_insert _ _))))


end AdmissibilityAndTermination

end Papers.arxiv_2309_06053
