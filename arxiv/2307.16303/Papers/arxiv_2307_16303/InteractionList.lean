module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V A Kandappan, Vaishnavi Gujjula, Sivaram
   Ambikasaran, "HODLR3D: Hierarchical matrices for $N$-body problems in three dimensions",
   arXiv:2307.16303 (v1), https://arxiv.org/abs/2307.16303. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16303.Octree

/-!
# Interaction Classification, Clan Sets, and Hierarchical Block Partitions

Formalizes the five-way interaction classification (`InteractionKind`) of octree cubes, exact
geometric intersection characterizations for self, face-, edge-, and vertex-sharing neighbors, the
neighbor sets `finsetV`, `finsetE`, `finsetF`, `finsetW`, clan sets and interaction lists
(`clanSet`, `interactionList`), weak admissibility (`IsHODLR3DAdmissible`, `\label{def:admh3d}`),
and exact hierarchical block partition theorems (`hodlr3d_block_partition`,
`hodlr_evf_block_partition`, `hodlr_ev_block_partition`, `hmat_block_partition`).

## Main declarations

- `coordAbsDiff`, `coordLinfDist`, `coordL1Dist`, `InteractionKind`, `classify`: decidable five-way
  interaction classification between level-`l` octree coordinates.
- `Cube3D.subcube_inter_self`, `Cube3D.subcube_inter_face`, `Cube3D.subcube_inter_edge`,
  `Cube3D.subcube_inter_vertex`, `Cube3D.classify_eq_wellSeparated_iff_disjoint`,
  `Cube3D.classify_eq_vertex_iff_singleton`, `Cube3D.classify_eq_edge_iff_diam`,
  `Cube3D.classify_eq_face_iff_diam`: exact geometric equivalences for all interaction types.
- `finsetV`, `finsetE`, `finsetF`, `finsetW`, `clanSet`, `interactionList`, `IsHODLR3DAdmissible`,
  `Cube3D.isHODLR3DAdmissible_iff_subsingleton_inter`: Table 2 sets and Definition 1.
- `interactionList_evf`, `interactionList_ev`, `interactionList_hmat`, `hodlr3d_block_partition`,
  `hodlr_evf_block_partition`, `hodlr_ev_block_partition`, `hmat_block_partition`: hierarchical
  partition theorems for HODLR3D, HODLR(EVF), HODLR(EV), and $\mathcal{H}$-matrix
  ($\eta = \sqrt{3}$).

## Source correspondence

- `mainArticle.tex`: `\label{sec:OctTree}`, `\label{sec:HODLR3D}`,
  `\label{def:admh3d}`, `\label{table:Notations}`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16303

section InteractionClassification

/-- Coordinatewise index distance $|i_d - j_d|$ between two level-`l` octree coordinates. -/
def coordAbsDiff {l : ℕ} (i j : OctreeCoord l) (d : Fin 3) : ℕ :=
  Int.natAbs ((i d : ℤ) - (j d : ℤ))

/-- Definitional expansion of `coordAbsDiff`. -/
theorem coordAbsDiff_def {l : ℕ} (i j : OctreeCoord l) (d : Fin 3) :
    coordAbsDiff i j d = Int.natAbs ((i d : ℤ) - (j d : ℤ)) := rfl

@[simp]
theorem coordAbsDiff_self {l : ℕ} (i : OctreeCoord l) (d : Fin 3) :
    coordAbsDiff i i d = 0 := by simp [coordAbsDiff_def]

theorem coordAbsDiff_symm {l : ℕ} (i j : OctreeCoord l) (d : Fin 3) :
    coordAbsDiff i j d = coordAbsDiff j i d := by
  rw [coordAbsDiff, ← Int.natAbs_neg, neg_sub]
  rfl

theorem coordAbsDiff_eq_zero_iff {l : ℕ} (i j : OctreeCoord l) (d : Fin 3) :
    coordAbsDiff i j d = 0 ↔ i d = j d := by
  simp only [coordAbsDiff, Int.natAbs_eq_zero, sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]

/-- $\ell_\infty$ grid distance $\max_{d \in \{0,1,2\}} |i_d - j_d|$. -/
def coordLinfDist {l : ℕ} (i j : OctreeCoord l) : ℕ :=
  Finset.univ.sup (coordAbsDiff i j)

/-- $\ell_1$ grid distance $\sum_{d=0}^2 |i_d - j_d|$. -/
def coordL1Dist {l : ℕ} (i j : OctreeCoord l) : ℕ :=
  ∑ d : Fin 3, coordAbsDiff i j d

theorem coordLinfDist_le_iff {l : ℕ} (i j : OctreeCoord l) (m : ℕ) :
    coordLinfDist i j ≤ m ↔ ∀ d : Fin 3, coordAbsDiff i j d ≤ m := by
  simp [coordLinfDist, Finset.sup_le_iff]

@[simp]
theorem coordLinfDist_eq_zero_iff {l : ℕ} (i j : OctreeCoord l) :
    coordLinfDist i j = 0 ↔ i = j := by
  rw [← Nat.le_zero, coordLinfDist_le_iff]
  simp only [Nat.le_zero, coordAbsDiff_eq_zero_iff, funext_iff]

@[simp]
theorem coordL1Dist_eq_zero_iff {l : ℕ} (i j : OctreeCoord l) :
    coordL1Dist i j = 0 ↔ i = j := by
  simp only [coordL1Dist, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    coordAbsDiff_eq_zero_iff, funext_iff]

@[simp]
theorem coordLinfDist_self {l : ℕ} (i : OctreeCoord l) : coordLinfDist i i = 0 :=
  (coordLinfDist_eq_zero_iff i i).mpr rfl

@[simp]
theorem coordL1Dist_self {l : ℕ} (i : OctreeCoord l) : coordL1Dist i i = 0 :=
  (coordL1Dist_eq_zero_iff i i).mpr rfl

theorem coordLinfDist_ge_two_iff {l : ℕ} (i j : OctreeCoord l) :
    2 ≤ coordLinfDist i j ↔ isWellSeparated i j := by
  rw [isWellSeparated_iff]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hle : coordLinfDist i j ≤ 1 := (coordLinfDist_le_iff i j 1).mpr (fun d ↦ by
      have hd := hnot d
      simp only [coordAbsDiff]
      omega)
    omega
  · rintro ⟨d, hd⟩
    exact le_trans hd (Finset.le_sup (f := coordAbsDiff i j) (Finset.mem_univ d))

theorem coordL1Dist_bounds_of_linf_eq_one {l : ℕ} {i j : OctreeCoord l}
    (h : coordLinfDist i j = 1) :
    1 ≤ coordL1Dist i j ∧ coordL1Dist i j ≤ 3 := by
  have hle : ∀ d : Fin 3, coordAbsDiff i j d ≤ 1 := (coordLinfDist_le_iff i j 1).mp h.le
  have hne : i ≠ j := by
    intro heq
    rw [(coordLinfDist_eq_zero_iff i j).mpr heq] at h
    omega
  have hl1_ne : coordL1Dist i j ≠ 0 := by
    rw [ne_eq, coordL1Dist_eq_zero_iff]
    exact hne
  have hsum_le : coordL1Dist i j ≤ 3 := by
    calc
      coordL1Dist i j = ∑ d : Fin 3, coordAbsDiff i j d := rfl
      _ ≤ ∑ _d : Fin 3, 1 := Finset.sum_le_sum (fun d _ ↦ hle d)
      _ = 3 := by norm_num
  exact ⟨Nat.pos_of_ne_zero hl1_ne, hsum_le⟩

/-- Five-way interaction type between two level-`l` octree cubes. -/
inductive InteractionKind
  | self
  | face
  | edge
  | vertex
  | wellSeparated
  deriving DecidableEq, Repr

/-- Decidable five-way classification of two level-`l` octree coordinates. -/
def classify {l : ℕ} (i j : OctreeCoord l) : InteractionKind :=
  if coordLinfDist i j = 0 then .self
  else if coordLinfDist i j = 1 then
    if coordL1Dist i j = 1 then .face
    else if coordL1Dist i j = 2 then .edge
    else .vertex
  else .wellSeparated

@[simp, grind =]
theorem classify_eq_self_iff {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .self ↔ i = j := by
  rw [← coordLinfDist_eq_zero_iff]
  unfold classify
  split_ifs with h0 h1 hl1 hl2 <;> simp_all

theorem classify_self {l : ℕ} (i : OctreeCoord l) : classify i i = .self :=
  (classify_eq_self_iff i i).mpr rfl

theorem classify_eq_self_iff_l1 {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .self ↔ coordL1Dist i j = 0 := by
  rw [classify_eq_self_iff, coordL1Dist_eq_zero_iff]

@[simp, grind =]
theorem classify_eq_face_iff {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .face ↔ coordLinfDist i j = 1 ∧ coordL1Dist i j = 1 := by
  unfold classify
  split_ifs with h0 h1 hl1 hl2
  · exact ⟨(fun h ↦ nomatch h), fun ⟨h, _⟩ ↦ by omega⟩
  · exact ⟨fun _ ↦ ⟨h1, hl1⟩, fun _ ↦ rfl⟩
  · exact ⟨(fun h ↦ nomatch h), fun ⟨_, h⟩ ↦ absurd h hl1⟩
  · exact ⟨(fun h ↦ nomatch h), fun ⟨_, h⟩ ↦ absurd h hl1⟩
  · exact ⟨(fun h ↦ nomatch h), fun ⟨h, _⟩ ↦ absurd h h1⟩

@[simp, grind =]
theorem classify_eq_edge_iff {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .edge ↔ coordLinfDist i j = 1 ∧ coordL1Dist i j = 2 := by
  unfold classify
  split_ifs with h0 h1 hl1 hl2
  · exact ⟨(fun h ↦ nomatch h), fun ⟨h, _⟩ ↦ by omega⟩
  · exact ⟨(fun h ↦ nomatch h), fun ⟨_, h⟩ ↦ by omega⟩
  · exact ⟨fun _ ↦ ⟨h1, hl2⟩, fun _ ↦ rfl⟩
  · exact ⟨(fun h ↦ nomatch h), fun ⟨_, h⟩ ↦ absurd h hl2⟩
  · exact ⟨(fun h ↦ nomatch h), fun ⟨h, _⟩ ↦ absurd h h1⟩

@[simp, grind =]
theorem classify_eq_vertex_iff {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .vertex ↔ coordLinfDist i j = 1 ∧ coordL1Dist i j = 3 := by
  unfold classify
  split_ifs with h0 h1 hl1 hl2
  · exact ⟨(fun h ↦ nomatch h), fun ⟨h, _⟩ ↦ by omega⟩
  · exact ⟨(fun h ↦ nomatch h), fun ⟨_, h⟩ ↦ by omega⟩
  · exact ⟨(fun h ↦ nomatch h), fun ⟨_, h⟩ ↦ by omega⟩
  · have hb := coordL1Dist_bounds_of_linf_eq_one h1
    exact ⟨fun _ ↦ ⟨h1, by omega⟩, fun _ ↦ rfl⟩
  · exact ⟨(fun h ↦ nomatch h), fun ⟨h, _⟩ ↦ absurd h h1⟩

@[simp, grind =]
theorem classify_eq_wellSeparated_iff {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .wellSeparated ↔ isWellSeparated i j := by
  rw [← coordLinfDist_ge_two_iff]
  unfold classify
  split_ifs with h0 h1 hl1 hl2
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ by omega⟩
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ by omega⟩
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ by omega⟩
  · exact ⟨(fun h ↦ nomatch h), fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

theorem classify_symm {l : ℕ} (i j : OctreeCoord l) : classify i j = classify j i := by
  have hdiff : coordAbsDiff i j = coordAbsDiff j i := funext (coordAbsDiff_symm i j)
  have hlinf : coordLinfDist i j = coordLinfDist j i := by simp only [coordLinfDist, hdiff]
  have hl1 : coordL1Dist i j = coordL1Dist j i := by simp only [coordL1Dist, hdiff]
  simp only [classify, hlinf, hl1]

private lemma fin3_sum_eq_one_of_le_one {a : Fin 3 → ℕ} (hle : ∀ d, a d ≤ 1)
    (hsum : ∑ d : Fin 3, a d = 1) :
    ∃! d₀ : Fin 3, a d₀ = 1 ∧ ∀ d ≠ d₀, a d = 0 := by
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  rw [Fin.sum_univ_three] at hsum
  have huniq : ∀ d₀ d : Fin 3, a d₀ = 1 → a d = 1 → d = d₀ := by
    intro d₀ d hd₀ hd
    by_contra hne
    fin_cases d₀ <;> fin_cases d <;> simp_all <;> omega
  rcases Nat.eq_zero_or_pos (a 0) with ha0 | ha0
  · rcases Nat.eq_zero_or_pos (a 1) with ha1 | ha1
    · refine ⟨2, ⟨by omega, fun d hd ↦ ?_⟩, fun d ⟨hd1, _⟩ ↦ huniq 2 d (by omega) hd1⟩
      fin_cases d
      · exact ha0
      · exact ha1
      · exact absurd rfl hd
    · refine ⟨1, ⟨by omega, fun d hd ↦ ?_⟩, fun d ⟨hd1, _⟩ ↦ huniq 1 d (by omega) hd1⟩
      fin_cases d
      · exact ha0
      · exact absurd rfl hd
      · change a 2 = 0; omega
  · refine ⟨0, ⟨by omega, fun d hd ↦ ?_⟩, fun d ⟨hd1, _⟩ ↦ huniq 0 d (by omega) hd1⟩
    fin_cases d
    · exact absurd rfl hd
    · change a 1 = 0; omega
    · change a 2 = 0; omega

private lemma fin3_sum_eq_two_of_le_one {a : Fin 3 → ℕ} (hle : ∀ d, a d ≤ 1)
    (hsum : ∑ d : Fin 3, a d = 2) :
    ∃! d₀ : Fin 3, a d₀ = 0 ∧ ∀ d ≠ d₀, a d = 1 := by
  let b : Fin 3 → ℕ := fun d ↦ 1 - a d
  have hble : ∀ d, b d ≤ 1 := fun d ↦ Nat.sub_le 1 (a d)
  have hbsum : ∑ d : Fin 3, b d = 1 := by
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    rw [Fin.sum_univ_three] at hsum ⊢
    dsimp only [b]
    omega
  obtain ⟨d₀, ⟨hd₀, hother⟩, huniq⟩ := fin3_sum_eq_one_of_le_one hble hbsum
  refine ⟨d₀, ⟨by have := hle d₀; dsimp only [b] at hd₀; omega, fun d hd ↦ ?_⟩, ?_⟩
  · have := hle d
    have hbd := hother d hd
    dsimp only [b] at hbd
    omega
  · intro d ⟨hd0, hrest⟩
    refine huniq d ⟨by dsimp only [b]; omega, fun k hk ↦ ?_⟩
    have := hrest k hk
    dsimp only [b]
    omega

theorem classify_eq_face_iff_existsUnique {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .face ↔
      ∃! d₀ : Fin 3, coordAbsDiff i j d₀ = 1 ∧ ∀ d ≠ d₀, i d = j d := by
  rw [classify_eq_face_iff]
  constructor
  · rintro ⟨hlinf, hl1⟩
    obtain ⟨d₀, ⟨hd₀, hother⟩, huniq⟩ :=
      fin3_sum_eq_one_of_le_one ((coordLinfDist_le_iff i j 1).mp hlinf.le) hl1
    refine ⟨d₀, ⟨hd₀, fun d hd ↦ (coordAbsDiff_eq_zero_iff i j d).mp (hother d hd)⟩, ?_⟩
    rintro d ⟨hd1, hd0⟩
    exact huniq d ⟨hd1, fun k hk ↦ (coordAbsDiff_eq_zero_iff i j k).mpr (hd0 k hk)⟩
  · rintro ⟨d₀, ⟨hd₀, hother⟩, _⟩
    have hle : ∀ d : Fin 3, coordAbsDiff i j d ≤ 1 := fun d ↦ by
      by_cases hd : d = d₀
      · subst hd; omega
      · rw [(coordAbsDiff_eq_zero_iff i j d).mpr (hother d hd)]; omega
    refine ⟨le_antisymm ((coordLinfDist_le_iff i j 1).mpr hle)
      (hd₀ ▸ Finset.le_sup (Finset.mem_univ d₀)), ?_⟩
    rw [coordL1Dist, ← Finset.add_sum_erase _ _ (Finset.mem_univ d₀), hd₀]
    have hrest : ∑ d ∈ Finset.univ.erase d₀, coordAbsDiff i j d = 0 :=
      Finset.sum_eq_zero (fun d hd ↦
        (coordAbsDiff_eq_zero_iff i j d).mpr (hother d (Finset.ne_of_mem_erase hd)))
    omega

theorem classify_eq_edge_iff_existsUnique {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .edge ↔
      ∃! d₀ : Fin 3, i d₀ = j d₀ ∧ ∀ d ≠ d₀, coordAbsDiff i j d = 1 := by
  rw [classify_eq_edge_iff]
  constructor
  · rintro ⟨hlinf, hl1⟩
    obtain ⟨d₀, ⟨hd₀, hother⟩, huniq⟩ :=
      fin3_sum_eq_two_of_le_one ((coordLinfDist_le_iff i j 1).mp hlinf.le) hl1
    refine ⟨d₀, ⟨(coordAbsDiff_eq_zero_iff i j d₀).mp hd₀, hother⟩, ?_⟩
    rintro d ⟨hd0, hd1⟩
    exact huniq d ⟨(coordAbsDiff_eq_zero_iff i j d).mpr hd0, hd1⟩
  · rintro ⟨d₀, ⟨hd₀, hother⟩, _⟩
    have hle : ∀ d : Fin 3, coordAbsDiff i j d ≤ 1 := fun d ↦ by
      by_cases hd : d = d₀
      · subst hd; rw [(coordAbsDiff_eq_zero_iff i j d).mpr hd₀]; omega
      · rw [hother d hd]
    have hd1 : ∃ d : Fin 3, d ≠ d₀ := by fin_cases d₀ <;> [exact ⟨1, by decide⟩;
      exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    refine ⟨le_antisymm ((coordLinfDist_le_iff i j 1).mpr hle)
      (let ⟨d, hd⟩ := hd1; (hother d hd) ▸ Finset.le_sup (Finset.mem_univ d)), ?_⟩
    rw [coordL1Dist, ← Finset.add_sum_erase _ _ (Finset.mem_univ d₀),
      (coordAbsDiff_eq_zero_iff i j d₀).mpr hd₀, zero_add]
    have hrest : ∑ d ∈ Finset.univ.erase d₀, coordAbsDiff i j d =
        ∑ _d ∈ Finset.univ.erase d₀, 1 :=
      Finset.sum_congr rfl (fun d hd ↦ hother d (Finset.ne_of_mem_erase hd))
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ d₀), Finset.card_fin]
    norm_num

theorem classify_eq_vertex_iff_forall {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .vertex ↔ ∀ d : Fin 3, coordAbsDiff i j d = 1 := by
  rw [classify_eq_vertex_iff]
  constructor
  · rintro ⟨hlinf, hl1⟩ d
    have hle := (coordLinfDist_le_iff i j 1).mp hlinf.le
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    rw [coordL1Dist, Fin.sum_univ_three] at hl1
    fin_cases d
    · change coordAbsDiff i j 0 = 1; omega
    · change coordAbsDiff i j 1 = 1; omega
    · change coordAbsDiff i j 2 = 1; omega
  · intro hall
    refine ⟨le_antisymm ((coordLinfDist_le_iff i j 1).mpr (fun d ↦ (hall d).le))
      ((hall 0) ▸ Finset.le_sup (Finset.mem_univ 0)), ?_⟩
    rw [coordL1Dist, Fin.sum_univ_three, hall 0, hall 1, hall 2]

private lemma mem_subcube_inter_coord_eq_of_diff_one (B : Cube3D) {l : ℕ}
    {i j : OctreeCoord l} {d : Fin 3} (hd : coordAbsDiff i j d = 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hxi : x ∈ (B.subcube l i).toSet)
    (hxj : x ∈ (B.subcube l j).toSet) :
    x d = B.origin d + (max (i d).val (j d).val : ℝ) * (B.side / 2 ^ l) := by
  have h1 := hxi d; have h2 := hxj d
  simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side] at h1 h2
  simp only [coordAbsDiff] at hd
  rcases lt_trichotomy (i d).val (j d).val with hij | heq | hji
  · have hmax : max ((i d : ℕ) : ℝ) ((j d : ℕ) : ℝ) = ((j d : ℕ) : ℝ) :=
      max_eq_right (by exact_mod_cast hij.le)
    have hsucc_r : ((i d : ℕ) : ℝ) + 1 = ((j d : ℕ) : ℝ) := by
      exact_mod_cast (show (i d).val + 1 = (j d).val by omega)
    rw [hmax]
    rw [← hsucc_r, add_mul, one_mul] at h2 ⊢
    linarith [h1.2, h2.1]
  · omega
  · have hmax : max ((i d : ℕ) : ℝ) ((j d : ℕ) : ℝ) = ((i d : ℕ) : ℝ) :=
      max_eq_left (by exact_mod_cast hji.le)
    have hsucc_r : ((j d : ℕ) : ℝ) + 1 = ((i d : ℕ) : ℝ) := by
      exact_mod_cast (show (j d).val + 1 = (i d).val by omega)
    rw [hmax]
    rw [← hsucc_r, add_mul, one_mul] at h1 ⊢
    linarith [h1.1, h2.2]

private lemma coord_mem_subcube_of_eq_max_diff_one (B : Cube3D) {l : ℕ}
    {i j : OctreeCoord l} {d : Fin 3} (hd : coordAbsDiff i j d = 1)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x d = B.origin d + (max (i d).val (j d).val : ℝ) * (B.side / 2 ^ l)) :
    (B.subcube l i).origin d ≤ x d ∧ x d ≤ (B.subcube l i).origin d + (B.subcube l i).side ∧
    (B.subcube l j).origin d ≤ x d ∧ x d ≤ (B.subcube l j).origin d + (B.subcube l j).side := by
  have hs : 0 ≤ B.side / 2 ^ l := (div_pos B.side_pos (pow_pos zero_lt_two l)).le
  simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side]
  simp only [coordAbsDiff] at hd
  have hi1 : ((i d).val : ℝ) ≤ (max (i d).val (j d).val : ℝ) := by
    exact_mod_cast le_max_left (i d).val (j d).val
  have hi2 : (max (i d).val (j d).val : ℝ) ≤ ((i d).val : ℝ) + 1 := by
    exact_mod_cast (show max (i d).val (j d).val ≤ (i d).val + 1 by omega)
  have hj1 : ((j d).val : ℝ) ≤ (max (i d).val (j d).val : ℝ) := by
    exact_mod_cast le_max_right (i d).val (j d).val
  have hj2 : (max (i d).val (j d).val : ℝ) ≤ ((j d).val : ℝ) + 1 := by
    exact_mod_cast (show max (i d).val (j d).val ≤ (j d).val + 1 by omega)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Geometric characterization of `.self`: intersection is the whole cube `B.subcube l i`. -/
theorem Cube3D.subcube_inter_self (B : Cube3D) {l : ℕ} {i j : OctreeCoord l}
    (h : classify i j = .self) :
    (B.subcube l i).toSet ∩ (B.subcube l j).toSet = (B.subcube l i).toSet ∧
      Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) =
        (B.side / 2 ^ l) * Real.sqrt 3 := by
  obtain rfl := (classify_eq_self_iff i j).mp h
  simp

/-- Geometric characterization of `.face`: intersection is a nonempty 2D face of diameter
`(B.side / 2 ^ l) * Real.sqrt 2`. -/
theorem Cube3D.subcube_inter_face (B : Cube3D) {l : ℕ} {i j : OctreeCoord l}
    (h : classify i j = .face) :
    ∃! d₀ : Fin 3, coordAbsDiff i j d₀ = 1 ∧
      (B.subcube l i).toSet ∩ (B.subcube l j).toSet =
        {x ∈ (B.subcube l i).toSet |
          x d₀ = B.origin d₀ + (max (i d₀).val (j d₀).val : ℝ) * (B.side / 2 ^ l)} ∧
      Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) =
        (B.side / 2 ^ l) * Real.sqrt 2 := by
  obtain ⟨d₀, ⟨hd₀, hother⟩, huniq⟩ := (classify_eq_face_iff_existsUnique i j).mp h
  let s : ℝ := B.side / 2 ^ l
  have hs : 0 < s := div_pos B.side_pos (pow_pos zero_lt_two l)
  let c : ℝ := B.origin d₀ + (max (i d₀).val (j d₀).val : ℝ) * s
  have hinter : (B.subcube l i).toSet ∩ (B.subcube l j).toSet =
      {x ∈ (B.subcube l i).toSet | x d₀ = c} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxi, hxj⟩
      exact ⟨hxi, mem_subcube_inter_coord_eq_of_diff_one B hd₀ hxi hxj⟩
    · rintro ⟨hxi, hxd⟩
      refine ⟨hxi, fun d ↦ ?_⟩
      by_cases hd : d = d₀
      · subst hd; exact ⟨(coord_mem_subcube_of_eq_max_diff_one B hd₀ hxd).2.2.1,
          (coord_mem_subcube_of_eq_max_diff_one B hd₀ hxd).2.2.2⟩
      · simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side]
        rw [← hother d hd]
        exact hxi d
  have hdiam : Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) = s * Real.sqrt 2 := by
    rw [hinter]
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (mul_nonneg hs.le (Real.sqrt_nonneg 2))
      rintro x ⟨hxi, hxd⟩ y ⟨hyi, hyd⟩
      rw [EuclideanSpace.dist_eq]
      have hd0 : dist (x d₀) (y d₀) ^ 2 = 0 := by simp [hxd, hyd]
      have hcoord : ∀ d : Fin 3, dist (x d) (y d) ^ 2 ≤ s ^ 2 := fun d ↦ by
        rw [Real.dist_eq]
        have hx1 := (hxi d).1; have hx2 := (hxi d).2
        have hy1 := (hyi d).1; have hy2 := (hyi d).2
        simp only [Cube3D.subcube_side] at hx2 hy2
        exact sq_le_sq' (by linarith [abs_nonneg (x d - y d)])
          (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
      have hsum : ∑ d : Fin 3, dist (x d) (y d) ^ 2 ≤ 2 * s ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀), hd0, zero_add]
        calc
          ∑ d ∈ Finset.univ.erase d₀, dist (x d) (y d) ^ 2
            ≤ ∑ _d ∈ Finset.univ.erase d₀, s ^ 2 := Finset.sum_le_sum (fun d _ ↦ hcoord d)
          _ = 2 * s ^ 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ d₀), Finset.card_fin]
              norm_num
      calc
        Real.sqrt (∑ d : Fin 3, dist (x d) (y d) ^ 2) ≤ Real.sqrt (2 * s ^ 2) :=
          Real.sqrt_le_sqrt hsum
        _ = s * Real.sqrt 2 := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le, mul_comm]
    · let p₁ : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 (fun d ↦ if d = d₀ then c else B.origin d + (i d : ℝ) * s)
      let p₂ : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 (fun d ↦ if d = d₀ then c else B.origin d + ((i d : ℝ) + 1) * s)
      have hp₁ : p₁ ∈ {x ∈ (B.subcube l i).toSet | x d₀ = c} := by
        refine ⟨fun d ↦ ?_, by simp [p₁]⟩
        by_cases hd : d = d₀
        · subst hd
          have hb := coord_mem_subcube_of_eq_max_diff_one B hd₀ (by simp [p₁] : p₁ d = c)
          exact ⟨hb.1, hb.2.1⟩
        · simp [p₁, hd, s, hs.le]
      have hp₂ : p₂ ∈ {x ∈ (B.subcube l i).toSet | x d₀ = c} := by
        refine ⟨fun d ↦ ?_, by simp [p₂]⟩
        by_cases hd : d = d₀
        · subst hd
          have hb := coord_mem_subcube_of_eq_max_diff_one B hd₀ (by simp [p₂] : p₂ d = c)
          exact ⟨hb.1, hb.2.1⟩
        · simp only [p₂, hd, ↓reduceIte, Cube3D.subcube_origin_apply, Cube3D.subcube_side]
          refine ⟨by nlinarith, by nlinarith⟩
      have hdist : dist p₁ p₂ = s * Real.sqrt 2 := by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ d : Fin 3, dist (p₁ d) (p₂ d) ^ 2 = 2 * s ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
          simp only [p₁, p₂, ↓reduceIte, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add]
          have hrest : ∑ d ∈ Finset.univ.erase d₀,
              dist (if d = d₀ then c else B.origin d + (i d : ℝ) * s)
                   (if d = d₀ then c else B.origin d + ((i d : ℝ) + 1) * s) ^ 2 =
              ∑ _d ∈ Finset.univ.erase d₀, s ^ 2 := by
            refine Finset.sum_congr rfl (fun d hd ↦ ?_)
            have hne := Finset.ne_of_mem_erase hd
            simp [hne, Real.dist_eq]
            ring
          rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ d₀),
            Finset.card_fin]
          norm_num
        rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le, mul_comm]
      rw [← hdist]
      exact Metric.dist_le_diam_of_mem
        ((B.subcube l i).isBounded_toSet.subset (fun _ hx ↦ hx.1)) hp₁ hp₂
  refine ⟨d₀, ⟨hd₀, hinter, hdiam⟩, fun d ⟨hd1, _⟩ ↦ huniq d ⟨hd1, fun k hk ↦ ?_⟩⟩
  by_contra hne
  have : d = d₀ := by
    by_contra hdne
    have := hother d hdne
    rw [(coordAbsDiff_eq_zero_iff i j d).mpr this] at hd1
    omega
  subst this
  exact hne (hother k hk)

/-- Geometric characterization of `.edge`: intersection is a nonempty 1D edge of length
`B.side / 2 ^ l`. -/
theorem Cube3D.subcube_inter_edge (B : Cube3D) {l : ℕ} {i j : OctreeCoord l}
    (h : classify i j = .edge) :
    ∃! d₀ : Fin 3, i d₀ = j d₀ ∧
      (B.subcube l i).toSet ∩ (B.subcube l j).toSet =
        {x ∈ (B.subcube l i).toSet | ∀ d ≠ d₀,
          x d = B.origin d + (max (i d).val (j d).val : ℝ) * (B.side / 2 ^ l)} ∧
      Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) = B.side / 2 ^ l := by
  obtain ⟨d₀, ⟨hd₀, hother⟩, huniq⟩ := (classify_eq_edge_iff_existsUnique i j).mp h
  let s : ℝ := B.side / 2 ^ l
  have hs : 0 < s := div_pos B.side_pos (pow_pos zero_lt_two l)
  let c : Fin 3 → ℝ := fun d ↦ B.origin d + (max (i d).val (j d).val : ℝ) * s
  have hinter : (B.subcube l i).toSet ∩ (B.subcube l j).toSet =
      {x ∈ (B.subcube l i).toSet | ∀ d ≠ d₀, x d = c d} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxi, hxj⟩
      exact ⟨hxi, fun d hd ↦ mem_subcube_inter_coord_eq_of_diff_one B (hother d hd) hxi hxj⟩
    · rintro ⟨hxi, hxd⟩
      refine ⟨hxi, fun d ↦ ?_⟩
      by_cases hd : d = d₀
      · subst hd
        simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side]
        rw [← hd₀]; exact hxi d
      · have hb := coord_mem_subcube_of_eq_max_diff_one B (hother d hd) (hxd d hd)
        exact ⟨hb.2.2.1, hb.2.2.2⟩
  have hdiam : Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) = s := by
    rw [hinter]
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le hs.le
      rintro x ⟨hxi, hxd⟩ y ⟨hyi, hyd⟩
      rw [EuclideanSpace.dist_eq]
      have hsum : ∑ d : Fin 3, dist (x d) (y d) ^ 2 = dist (x d₀) (y d₀) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
        have hrest : ∑ d ∈ Finset.univ.erase d₀, dist (x d) (y d) ^ 2 = 0 :=
          Finset.sum_eq_zero (fun d hd ↦ by
            have hne := Finset.ne_of_mem_erase hd
            simp [hxd d hne, hyd d hne])
        rw [hrest, add_zero]
      rw [hsum, Real.sqrt_sq dist_nonneg, Real.dist_eq]
      have hx1 := (hxi d₀).1; have hx2 := (hxi d₀).2
      have hy1 := (hyi d₀).1; have hy2 := (hyi d₀).2
      simp only [Cube3D.subcube_side] at hx2 hy2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · let p₁ : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 (fun d ↦ if d = d₀ then B.origin d₀ + (i d₀ : ℝ) * s else c d)
      let p₂ : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 (fun d ↦ if d = d₀ then B.origin d₀ + ((i d₀ : ℝ) + 1) * s else c d)
      have hp₁ : p₁ ∈ {x ∈ (B.subcube l i).toSet | ∀ d ≠ d₀, x d = c d} := by
        refine ⟨fun d ↦ ?_, fun d hd ↦ by simp [p₁, hd]⟩
        by_cases hd : d = d₀
        · subst hd; simp [p₁, s, hs.le]
        · have hb := coord_mem_subcube_of_eq_max_diff_one B (hother d hd)
            (by simp [p₁, hd] : p₁ d = c d)
          exact ⟨hb.1, hb.2.1⟩
      have hp₂ : p₂ ∈ {x ∈ (B.subcube l i).toSet | ∀ d ≠ d₀, x d = c d} := by
        refine ⟨fun d ↦ ?_, fun d hd ↦ by simp [p₂, hd]⟩
        by_cases hd : d = d₀
        · subst hd
          simp only [p₂, ↓reduceIte, Cube3D.subcube_origin_apply, Cube3D.subcube_side]
          refine ⟨by nlinarith, by nlinarith⟩
        · have hb := coord_mem_subcube_of_eq_max_diff_one B (hother d hd)
            (by simp [p₂, hd] : p₂ d = c d)
          exact ⟨hb.1, hb.2.1⟩
      have hdist : dist p₁ p₂ = s := by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ d : Fin 3, dist (p₁ d) (p₂ d) ^ 2 = s ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
          have hrest : ∑ d ∈ Finset.univ.erase d₀, dist (p₁ d) (p₂ d) ^ 2 = 0 :=
            Finset.sum_eq_zero (fun d hd ↦ by simp [p₁, p₂, Finset.ne_of_mem_erase hd])
          rw [hrest, add_zero]
          simp [p₁, p₂, Real.dist_eq]
          ring
        rw [hsum, Real.sqrt_sq hs.le]
      rw [← hdist]
      exact Metric.dist_le_diam_of_mem
        ((B.subcube l i).isBounded_toSet.subset (fun _ hx ↦ hx.1)) hp₁ hp₂
  refine ⟨d₀, ⟨hd₀, hinter, hdiam⟩, fun d ⟨hdeq, _⟩ ↦ huniq d ⟨hdeq, fun k hk ↦ ?_⟩⟩
  by_cases hd0 : d = d₀
  · subst hd0; exact hother k hk
  · exfalso
    have := hother d hd0
    rw [(coordAbsDiff_eq_zero_iff i j d).mpr hdeq] at this
    omega

/-- Geometric characterization of `.vertex`: intersection is a singleton vertex. -/
theorem Cube3D.subcube_inter_vertex (B : Cube3D) {l : ℕ} {i j : OctreeCoord l}
    (h : classify i j = .vertex) :
    (B.subcube l i).toSet ∩ (B.subcube l j).toSet =
      {WithLp.toLp 2 (fun d ↦
        B.origin d + (max (i d).val (j d).val : ℝ) * (B.side / 2 ^ l))} := by
  have hall := (classify_eq_vertex_iff_forall i j).mp h
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxi, hxj⟩
    ext d
    exact mem_subcube_inter_coord_eq_of_diff_one B (hall d) hxi hxj
  · rintro rfl
    have hv : ∀ d,
        (WithLp.toLp 2 (fun k ↦
          B.origin k + (max (i k).val (j k).val : ℝ) * (B.side / 2 ^ l))) d =
          B.origin d + (max (i d).val (j d).val : ℝ) * (B.side / 2 ^ l) := fun _ ↦ rfl
    refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
    · have hb := coord_mem_subcube_of_eq_max_diff_one B (hall d) (hv d)
      exact ⟨hb.1, hb.2.1⟩
    · have hb := coord_mem_subcube_of_eq_max_diff_one B (hall d) (hv d)
      exact ⟨hb.2.2.1, hb.2.2.2⟩

/-- Geometric equivalence for `.wellSeparated`: disjoint subcube sets. -/
theorem Cube3D.classify_eq_wellSeparated_iff_disjoint (B : Cube3D) {l : ℕ}
    (i j : OctreeCoord l) :
    classify i j = .wellSeparated ↔ Disjoint (B.subcube l i).toSet (B.subcube l j).toSet := by
  rw [classify_eq_wellSeparated_iff, B.disjoint_subcube_iff_isWellSeparated]

/-- Geometric equivalence for `.vertex`: singleton intersection. -/
theorem Cube3D.classify_eq_vertex_iff_singleton (B : Cube3D) {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .vertex ↔
      ∃ v, (B.subcube l i).toSet ∩ (B.subcube l j).toSet = {v} := by
  constructor
  · intro h; exact ⟨_, B.subcube_inter_vertex h⟩
  · rintro ⟨v, hv⟩
    have hs : 0 < B.side / 2 ^ l := div_pos B.side_pos (pow_pos zero_lt_two l)
    have hdiam0 : Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) = 0 := by
      rw [hv, Metric.diam_singleton]
    have hne : ((B.subcube l i).toSet ∩ (B.subcube l j).toSet).Nonempty := by
      rw [hv]; exact ⟨v, rfl⟩
    cases hcl : classify i j
    · obtain ⟨_, hdiam⟩ := B.subcube_inter_self hcl
      linarith [mul_pos hs (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
    · obtain ⟨_, ⟨_, _, hdiam⟩, _⟩ := B.subcube_inter_face hcl
      linarith [mul_pos hs (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    · obtain ⟨_, ⟨_, _, hdiam⟩, _⟩ := B.subcube_inter_edge hcl
      linarith
    · rfl
    · have hdisj := (B.classify_eq_wellSeparated_iff_disjoint i j).mp hcl
      rw [Set.disjoint_iff_inter_eq_empty.mp hdisj] at hne
      simp at hne

/-- Geometric equivalence for `.edge`: intersection has diameter `B.side / 2 ^ l`. -/
theorem Cube3D.classify_eq_edge_iff_diam (B : Cube3D) {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .edge ↔
      Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) = B.side / 2 ^ l := by
  constructor
  · intro h; exact (B.subcube_inter_edge h).choose_spec.1.2.2
  · intro hdiam
    have hs : 0 < B.side / 2 ^ l := div_pos B.side_pos (pow_pos zero_lt_two l)
    have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1lt3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    cases hcl : classify i j
    · obtain ⟨_, hd⟩ := B.subcube_inter_self hcl; nlinarith
    · obtain ⟨_, ⟨_, _, hd⟩, _⟩ := B.subcube_inter_face hcl; nlinarith
    · rfl
    · rw [B.subcube_inter_vertex hcl, Metric.diam_singleton] at hdiam; linarith
    · have hdisj := (B.classify_eq_wellSeparated_iff_disjoint i j).mp hcl
      rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Metric.diam_empty] at hdiam; linarith

/-- Geometric equivalence for `.face`: intersection has diameter `(B.side / 2 ^ l) * √2`. -/
theorem Cube3D.classify_eq_face_iff_diam (B : Cube3D) {l : ℕ} (i j : OctreeCoord l) :
    classify i j = .face ↔
      Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) =
        (B.side / 2 ^ l) * Real.sqrt 2 := by
  constructor
  · intro h; exact (B.subcube_inter_face h).choose_spec.1.2.2
  · intro hdiam
    have hs : 0 < B.side / 2 ^ l := div_pos B.side_pos (pow_pos zero_lt_two l)
    have h2lt3 : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    cases hcl : classify i j
    · obtain ⟨_, hd⟩ := B.subcube_inter_self hcl; nlinarith
    · rfl
    · obtain ⟨_, ⟨_, _, hd⟩, _⟩ := B.subcube_inter_edge hcl; nlinarith
    · rw [B.subcube_inter_vertex hcl, Metric.diam_singleton] at hdiam; nlinarith [mul_pos hs hsq2]
    · have hdisj := (B.classify_eq_wellSeparated_iff_disjoint i j).mp hcl
      rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Metric.diam_empty] at hdiam
      nlinarith [mul_pos hs hsq2]

/-- Vertex-sharing neighbor set $\mathcal{V}_i^l$ (`table:Notations`). -/
def finsetV {l : ℕ} (i : OctreeCoord l) : Finset (OctreeCoord l) :=
  Finset.univ.filter (fun j ↦ classify i j = .vertex)

/-- Edge-sharing neighbor set $\mathcal{E}_i^l$ (`table:Notations`). -/
def finsetE {l : ℕ} (i : OctreeCoord l) : Finset (OctreeCoord l) :=
  Finset.univ.filter (fun j ↦ classify i j = .edge)

/-- Face-sharing neighbor set $\mathcal{F}_i^l$ (`table:Notations`). -/
def finsetF {l : ℕ} (i : OctreeCoord l) : Finset (OctreeCoord l) :=
  Finset.univ.filter (fun j ↦ classify i j = .face)

/-- Well-separated cluster set $\mathcal{W}_i^l$ (`table:Notations`). -/
def finsetW {l : ℕ} (i : OctreeCoord l) : Finset (OctreeCoord l) :=
  Finset.univ.filter (fun j ↦ classify i j = .wellSeparated)

@[simp, grind =]
theorem mem_finsetV {l : ℕ} {i j : OctreeCoord l} :
    j ∈ finsetV i ↔ classify i j = .vertex := by simp [finsetV]

@[simp, grind =]
theorem mem_finsetE {l : ℕ} {i j : OctreeCoord l} :
    j ∈ finsetE i ↔ classify i j = .edge := by simp [finsetE]

@[simp, grind =]
theorem mem_finsetF {l : ℕ} {i j : OctreeCoord l} :
    j ∈ finsetF i ↔ classify i j = .face := by simp [finsetF]

@[simp, grind =]
theorem mem_finsetW {l : ℕ} {i j : OctreeCoord l} :
    j ∈ finsetW i ↔ classify i j = .wellSeparated := by simp [finsetW]

/-- HODLR3D clan set $\hat{C}_{\mathcal{C}_i^{(l)}}$ (`table:Notations`). -/
def clanSet {l : ℕ} (i : OctreeCoord (l + 1)) : Finset (OctreeCoord (l + 1)) :=
  siblings i ∪ (finsetE (parentCoord i) ∪ finsetF (parentCoord i)).biUnion childCoords

/-- HODLR3D interaction list $\mathcal{I}_{\mathcal{C}_i^{(l)}}$ (`table:Notations`). -/
def interactionList {l : ℕ} (i : OctreeCoord (l + 1)) : Finset (OctreeCoord (l + 1)) :=
  clanSet i ∩ (finsetV i ∪ finsetW i)

/-- HODLR3D weak admissibility condition (`def:admh3d`): distinct clusters that are either
vertex-sharing or well-separated. -/
def IsHODLR3DAdmissible {l : ℕ} (i j : OctreeCoord l) : Prop :=
  i ≠ j ∧ (classify i j = .vertex ∨ classify i j = .wellSeparated)

@[simp, grind =]
theorem isHODLR3DAdmissible_iff {l : ℕ} (i j : OctreeCoord l) :
    IsHODLR3DAdmissible i j ↔
      i ≠ j ∧ (classify i j = .vertex ∨ classify i j = .wellSeparated) := Iff.rfl

/-- Geometric equivalence for `def:admh3d`: two distinct clusters are HODLR3D-admissible iff
their intersection is at most a single point (`Subsingleton`). -/
theorem Cube3D.isHODLR3DAdmissible_iff_subsingleton_inter (B : Cube3D) {l : ℕ}
    {i j : OctreeCoord l} (hne : i ≠ j) :
    IsHODLR3DAdmissible i j ↔
      ((B.subcube l i).toSet ∩ (B.subcube l j).toSet).Subsingleton := by
  have hs : 0 < B.side / 2 ^ l := div_pos B.side_pos (pow_pos zero_lt_two l)
  constructor
  · rintro ⟨_, h | h⟩
    · rw [B.subcube_inter_vertex h]; exact Set.subsingleton_singleton
    · rw [Set.disjoint_iff_inter_eq_empty.mp
        ((B.classify_eq_wellSeparated_iff_disjoint i j).mp h)]
      exact Set.subsingleton_empty
  · intro hsub
    refine ⟨hne, ?_⟩
    cases hcl : classify i j
    · exact absurd ((classify_eq_self_iff i j).mp hcl) hne
    · exfalso
      obtain ⟨_, ⟨_, _, hdiam⟩, _⟩ := B.subcube_inter_face hcl
      have hd0 : Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) = 0 :=
        Metric.diam_subsingleton hsub
      linarith [mul_pos hs (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    · exfalso
      obtain ⟨_, ⟨_, _, hdiam⟩, _⟩ := B.subcube_inter_edge hcl
      have hd0 : Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) = 0 :=
        Metric.diam_subsingleton hsub
      linarith
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Interaction list for HODLR(EVF): all siblings at the given level. -/
def interactionList_evf {l : ℕ} (i : OctreeCoord (l + 1)) : Finset (OctreeCoord (l + 1)) :=
  siblings i

/-- Clan set for HODLR(EV): siblings plus children of face-sharing neighbors of the parent. -/
def clanSet_ev {l : ℕ} (i : OctreeCoord (l + 1)) : Finset (OctreeCoord (l + 1)) :=
  siblings i ∪ (finsetF (parentCoord i)).biUnion childCoords

/-- Interaction list for HODLR(EV): clan elements sharing at most an edge, vertex, or disjoint. -/
def interactionList_ev {l : ℕ} (i : OctreeCoord (l + 1)) : Finset (OctreeCoord (l + 1)) :=
  clanSet_ev i ∩ (finsetE i ∪ finsetV i ∪ finsetW i)

/-- Clan set for $\mathcal{H}$-matrix ($\eta = \sqrt{3}$). -/
def clanSet_hmat {l : ℕ} (i : OctreeCoord (l + 1)) : Finset (OctreeCoord (l + 1)) :=
  siblings i ∪
    (finsetE (parentCoord i) ∪ finsetF (parentCoord i) ∪ finsetV (parentCoord i)).biUnion
      childCoords

/-- Interaction list for $\mathcal{H}$-matrix ($\eta = \sqrt{3}$). -/
def interactionList_hmat {l : ℕ} (i : OctreeCoord (l + 1)) : Finset (OctreeCoord (l + 1)) :=
  clanSet_hmat i ∩ finsetW i

private lemma coordAbsDiff_parent_eq_zero_of_eq {l : ℕ} {i j : OctreeCoord (l + 1)}
    {d : Fin 3} (h : i d = j d) : parentCoord i d = parentCoord j d := by
  ext; simp [parentCoord_apply, h]

private lemma coordAbsDiff_parent_le_one {l : ℕ} {i j : OctreeCoord (l + 1)}
    {d : Fin 3} (h : coordAbsDiff i j d ≤ 1) :
    coordAbsDiff (parentCoord i) (parentCoord j) d ≤ 1 := by
  simp only [coordAbsDiff, parentCoord_apply] at h ⊢; omega

private lemma classify_parent_ev_of_ev {l : ℕ} {i j : OctreeCoord (l + 1)}
    (h : classify i j = .self ∨ classify i j = .face) :
    classify (parentCoord i) (parentCoord j) = .self ∨
      classify (parentCoord i) (parentCoord j) = .face := by
  rcases h with hself | hface
  · left; rw [classify_eq_self_iff] at hself ⊢; rw [hself]
  · obtain ⟨d₀, ⟨hd₀, hother⟩, _⟩ := (classify_eq_face_iff_existsUnique i j).mp hface
    have hpother : ∀ d ≠ d₀, parentCoord i d = parentCoord j d :=
      fun d hd ↦ coordAbsDiff_parent_eq_zero_of_eq (hother d hd)
    have hpd0 : coordAbsDiff (parentCoord i) (parentCoord j) d₀ ≤ 1 :=
      coordAbsDiff_parent_le_one hd₀.le
    rcases Nat.eq_zero_or_pos (coordAbsDiff (parentCoord i) (parentCoord j) d₀) with hz | hpos
    · left; rw [classify_eq_self_iff]; ext d
      by_cases hd : d = d₀
      · subst hd; exact congrArg Fin.val ((coordAbsDiff_eq_zero_iff _ _ _).mp hz)
      · exact congrArg Fin.val (hpother d hd)
    · right; rw [classify_eq_face_iff_existsUnique]
      refine ⟨d₀, ⟨by omega, hpother⟩, fun d ⟨hd1, _⟩ ↦ ?_⟩
      by_contra hne
      have := (coordAbsDiff_eq_zero_iff (parentCoord i) (parentCoord j) d).mpr (hpother d hne)
      omega

private lemma classify_parent_hodlr3d {l : ℕ} {i j : OctreeCoord (l + 1)}
    (h : classify i j = .self ∨ classify i j = .face ∨ classify i j = .edge) :
    classify (parentCoord i) (parentCoord j) = .self ∨
      classify (parentCoord i) (parentCoord j) = .face ∨
      classify (parentCoord i) (parentCoord j) = .edge := by
  rcases h with hself | hface | hedge
  · rcases classify_parent_ev_of_ev (Or.inl hself) with hp | hp <;> simp [hp]
  · rcases classify_parent_ev_of_ev (Or.inr hface) with hp | hp <;> simp [hp]
  · obtain ⟨d₀, ⟨hd₀, hother⟩, _⟩ := (classify_eq_edge_iff_existsUnique i j).mp hedge
    have hpd0 : parentCoord i d₀ = parentCoord j d₀ := coordAbsDiff_parent_eq_zero_of_eq hd₀
    have hle : ∀ d : Fin 3, coordAbsDiff (parentCoord i) (parentCoord j) d ≤ 1 := fun d ↦ by
      by_cases hd : d = d₀
      · subst hd; rw [(coordAbsDiff_eq_zero_iff _ _ _).mpr hpd0]; omega
      · exact coordAbsDiff_parent_le_one (hother d hd).le
    have hlinf : coordLinfDist (parentCoord i) (parentCoord j) ≤ 1 :=
      (coordLinfDist_le_iff _ _ 1).mpr hle
    have hl1 : coordL1Dist (parentCoord i) (parentCoord j) ≤ 2 := by
      rw [coordL1Dist, ← Finset.add_sum_erase _ _ (Finset.mem_univ d₀),
        (coordAbsDiff_eq_zero_iff _ _ d₀).mpr hpd0, zero_add]
      calc
        ∑ d ∈ Finset.univ.erase d₀, coordAbsDiff (parentCoord i) (parentCoord j) d
          ≤ ∑ _d ∈ Finset.univ.erase d₀, 1 := Finset.sum_le_sum (fun d _ ↦ hle d)
        _ = 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ d₀), Finset.card_fin]
            norm_num
    rcases Nat.eq_zero_or_pos (coordLinfDist (parentCoord i) (parentCoord j)) with hz | hpos
    · left; rwa [classify_eq_self_iff, ← coordLinfDist_eq_zero_iff]
    · have hlinf1 : coordLinfDist (parentCoord i) (parentCoord j) = 1 := by omega
      have hl1_pos := (coordL1Dist_bounds_of_linf_eq_one hlinf1).1
      rcases Nat.lt_trichotomy (coordL1Dist (parentCoord i) (parentCoord j)) 2 with h1 | h2 | hgt
      · right; left; exact (classify_eq_face_iff _ _).mpr ⟨hlinf1, by omega⟩
      · right; right; exact (classify_eq_edge_iff _ _).mpr ⟨hlinf1, h2⟩
      · omega

private lemma classify_parent_not_wellSeparated {l : ℕ} {i j : OctreeCoord (l + 1)}
    (h : classify i j ≠ .wellSeparated) :
    classify (parentCoord i) (parentCoord j) ≠ .wellSeparated := by
  rw [ne_eq, classify_eq_wellSeparated_iff, isWellSeparated_iff] at h ⊢
  push Not at h ⊢
  intro d
  exact Nat.lt_succ_of_le (coordAbsDiff_parent_le_one (Nat.lt_succ_iff.mp (h d)))

theorem mem_interactionList_iff {l : ℕ} {i j : OctreeCoord (l + 1)} :
    j ∈ interactionList i ↔
      (classify (parentCoord i) (parentCoord j) = .self ∨
        classify (parentCoord i) (parentCoord j) = .edge ∨
        classify (parentCoord i) (parentCoord j) = .face) ∧
      (classify i j = .vertex ∨ classify i j = .wellSeparated) := by
  simp only [interactionList, clanSet, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
    mem_siblings, mem_finsetE, mem_finsetF, mem_childCoords, mem_finsetV, mem_finsetW]
  constructor
  · rintro ⟨⟨hp, _⟩ | ⟨D, hD, hjD⟩, hvw⟩
    · exact ⟨Or.inl ((classify_eq_self_iff _ _).mpr hp.symm), hvw⟩
    · rw [← hjD] at hD
      rcases hD with hE | hF
      · exact ⟨Or.inr (Or.inl hE), hvw⟩
      · exact ⟨Or.inr (Or.inr hF), hvw⟩
  · rintro ⟨hp, hvw⟩
    refine ⟨?_, hvw⟩
    have hne : j ≠ i := by rintro rfl; simp [classify_self] at hvw
    rcases hp with hself | hedge | hface
    · left; exact ⟨((classify_eq_self_iff _ _).mp hself).symm, hne⟩
    · right; exact ⟨parentCoord j, Or.inl hedge, rfl⟩
    · right; exact ⟨parentCoord j, Or.inr hface, rfl⟩

theorem mem_interactionList_evf_iff {l : ℕ} {i j : OctreeCoord (l + 1)} :
    j ∈ interactionList_evf i ↔
      classify (parentCoord i) (parentCoord j) = .self ∧ classify i j ≠ .self := by
  simp only [interactionList_evf, mem_siblings, ne_eq, classify_eq_self_iff]
  exact ⟨fun ⟨hp, hne⟩ ↦ ⟨hp.symm, fun h ↦ hne h.symm⟩,
    fun ⟨hp, hne⟩ ↦ ⟨hp.symm, fun h ↦ hne h.symm⟩⟩

theorem mem_interactionList_ev_iff {l : ℕ} {i j : OctreeCoord (l + 1)} :
    j ∈ interactionList_ev i ↔
      (classify (parentCoord i) (parentCoord j) = .self ∨
        classify (parentCoord i) (parentCoord j) = .face) ∧
      (classify i j = .edge ∨ classify i j = .vertex ∨ classify i j = .wellSeparated) := by
  simp only [interactionList_ev, clanSet_ev, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
    mem_siblings, mem_finsetF, mem_childCoords, mem_finsetE, mem_finsetV, mem_finsetW, or_assoc]
  constructor
  · rintro ⟨⟨hp, _⟩ | ⟨D, hD, hjD⟩, hevw⟩
    · exact ⟨Or.inl ((classify_eq_self_iff _ _).mpr hp.symm), hevw⟩
    · rw [← hjD] at hD; exact ⟨Or.inr hD, hevw⟩
  · rintro ⟨hp, hevw⟩
    refine ⟨?_, hevw⟩
    have hne : j ≠ i := by rintro rfl; simp [classify_self] at hevw
    rcases hp with hself | hface
    · left; exact ⟨((classify_eq_self_iff _ _).mp hself).symm, hne⟩
    · right; exact ⟨parentCoord j, hface, rfl⟩

theorem mem_interactionList_hmat_iff {l : ℕ} {i j : OctreeCoord (l + 1)} :
    j ∈ interactionList_hmat i ↔
      classify (parentCoord i) (parentCoord j) ≠ .wellSeparated ∧
      classify i j = .wellSeparated := by
  simp only [interactionList_hmat, clanSet_hmat, Finset.mem_inter, Finset.mem_union,
    Finset.mem_biUnion, mem_siblings, mem_finsetE, mem_finsetF, mem_finsetV, mem_childCoords,
    mem_finsetW]
  constructor
  · rintro ⟨⟨hp, _⟩ | ⟨D, hD, hjD⟩, hw⟩
    · refine ⟨?_, hw⟩
      rw [(classify_eq_self_iff _ _).mpr hp.symm]
      decide
    · rw [← hjD] at hD
      refine ⟨?_, hw⟩
      rcases hD with (hE | hF) | hV
      · simp [hE]
      · simp [hF]
      · simp [hV]
  · rintro ⟨hp, hw⟩
    refine ⟨?_, hw⟩
    have hne : j ≠ i := by rintro rfl; simp [classify_self] at hw
    cases hcl : classify (parentCoord i) (parentCoord j)
    · left; exact ⟨((classify_eq_self_iff _ _).mp hcl).symm, hne⟩
    · right; exact ⟨parentCoord j, Or.inl (Or.inr hcl), rfl⟩
    · right; exact ⟨parentCoord j, Or.inl (Or.inl hcl), rfl⟩
    · right; exact ⟨parentCoord j, Or.inr hcl, rfl⟩
    · exact absurd hcl hp

private lemma existsUnique_level_switch {L : ℕ} {P : ℕ → Prop}
    (h0 : P 0) (hdown : ∀ k, k + 1 ≤ L → P (k + 1) → P k) :
    Xor (P L) (∃! l : Fin L, P l.val ∧ ¬ P (l.val + 1)) := by
  have hmono : ∀ a b, a ≤ b → b ≤ L → P b → P a := by
    intro a b hab hbL hPb
    induction b with
    | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact hPb
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact hPb
      · exact ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hbL) (hdown b hbL hPb)
  by_cases hPL : P L
  · left
    refine ⟨hPL, ?_⟩
    rintro ⟨l, ⟨hl, hn⟩, _⟩
    exact hn (hmono (l.val + 1) L l.isLt le_rfl hPL)
  · right
    refine ⟨?_, hPL⟩
    have hex : ∃ m ≤ L, ¬ P m := ⟨L, le_rfl, hPL⟩
    classical
    let m := Nat.find hex
    have hm : m ≤ L ∧ ¬ P m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra hle
      have hm0 : m = 0 := by omega
      rw [hm0] at hm
      exact hm.2 h0
    let l : Fin L := ⟨m - 1, by omega⟩
    have hl_val : l.val + 1 = m := Nat.sub_add_cancel hm_pos
    have hPl : P l.val := by
      by_contra hnot
      exact Nat.find_min hex (show l.val < m by omega) ⟨by omega, hnot⟩
    refine ⟨l, ⟨hPl, ?_⟩, ?_⟩
    · rw [hl_val]; exact hm.2
    · rintro ⟨l', hl'⟩ ⟨hPl', hnPl'⟩
      ext
      rcases lt_trichotomy l' l.val with hlt | heq | hgt
      · exact absurd (hmono (l' + 1) l.val hlt (by omega) hPl) hnPl'
      · exact heq
      · exact absurd (hmono (l.val + 1) l' (by omega) (by omega) hPl') (by rw [hl_val]; exact hm.2)

private lemma block_partition_of_keep {L : ℕ}
    (keep : ∀ {l : ℕ}, OctreeCoord l → OctreeCoord l → Prop)
    (ilist : ∀ {l : ℕ}, OctreeCoord (l + 1) → Finset (OctreeCoord (l + 1)))
    (h0 : ∀ i j : OctreeCoord 0, keep i j)
    (hdown : ∀ {l : ℕ} (i j : OctreeCoord (l + 1)), keep i j → keep (parentCoord i) (parentCoord j))
    (hiff : ∀ {l : ℕ} (i j : OctreeCoord (l + 1)),
      j ∈ ilist i ↔ keep (parentCoord i) (parentCoord j) ∧ ¬ keep i j)
    (i j : OctreeCoord L) :
    Xor (keep i j)
      (∃! l : Fin L, ancCoord (l.val + 1) l.isLt j ∈ ilist (ancCoord (l.val + 1) l.isLt i)) := by
  let P : ℕ → Prop := fun k ↦ if hk : k ≤ L then keep (ancCoord k hk i) (ancCoord k hk j) else True
  have hP0 : P 0 := by simp only [P, Nat.zero_le, ↓reduceDIte]; exact h0 _ _
  have hPdown : ∀ k, k + 1 ≤ L → P (k + 1) → P k := by
    intro k hk hPk1
    simp only [P, hk, ↓reduceDIte, Nat.le_of_succ_le hk] at hPk1 ⊢
    have hanc := hdown _ _ hPk1
    rwa [parentCoord_ancCoord hk i, parentCoord_ancCoord hk j] at hanc
  have hsw := existsUnique_level_switch hP0 hPdown
  have hPL : P L ↔ keep i j := by simp only [P, le_rfl, ↓reduceDIte, ancCoord_self]
  have hstep : ∀ l : Fin L,
      (P l.val ∧ ¬ P (l.val + 1)) ↔
        ancCoord (l.val + 1) l.isLt j ∈ ilist (ancCoord (l.val + 1) l.isLt i) := by
    intro l
    have h1 : l.val ≤ L := l.isLt.le
    have h2 : l.val + 1 ≤ L := Nat.succ_le_of_lt l.isLt
    simp only [P, h1, h2, ↓reduceDIte, hiff, parentCoord_ancCoord h2]
  rcases hsw with ⟨hL, hnot⟩ | ⟨hex, hnL⟩
  · left
    refine ⟨hPL.mp hL, ?_⟩
    rintro ⟨l, hl, huniq⟩
    exact hnot ⟨l, (hstep l).mpr hl, fun y hy ↦ huniq y ((hstep y).mp hy)⟩
  · right
    refine ⟨?_, fun h ↦ hnL (hPL.mpr h)⟩
    obtain ⟨l, hl, huniq⟩ := hex
    exact ⟨l, (hstep l).mp hl, fun l' hl' ↦ huniq l' ((hstep l').mpr hl')⟩

/-- Hierarchical Block Partition Theorem for HODLR3D: every leaf pair `(i, j)` at depth `L`
belongs to **exactly one** of leaf self, leaf edge-sharing, leaf face-sharing, or a unique level
`l : Fin L` (`1 ≤ l + 1 ≤ L`) where the level-`(l + 1)` ancestors lie in `interactionList`. -/
theorem hodlr3d_block_partition {L : ℕ} (i j : OctreeCoord L) :
    Xor
      (i = j ∨ j ∈ finsetE i ∨ j ∈ finsetF i)
      (∃! l : Fin L,
        ancCoord (l.val + 1) l.isLt j ∈ interactionList (ancCoord (l.val + 1) l.isLt i)) := by
  let keep : ∀ {l}, OctreeCoord l → OctreeCoord l → Prop :=
    fun a b ↦ classify a b = .self ∨ classify a b = .face ∨ classify a b = .edge
  have hp := block_partition_of_keep keep interactionList
    (fun a b ↦ Or.inl ((classify_eq_self_iff a b).mpr (Subsingleton.elim a b)))
    (fun a b h ↦ classify_parent_hodlr3d h)
    (fun a b ↦ by
      rw [mem_interactionList_iff]
      cases h1 : classify (parentCoord a) (parentCoord b) <;>
        cases h2 : classify a b <;>
        simp only [keep, h1, h2] <;>
        decide) i j
  simpa only [keep, classify_eq_self_iff, mem_finsetE, mem_finsetF, or_comm, or_left_comm] using hp

/-- Hierarchical Block Partition Theorem for HODLR(EVF). -/
theorem hodlr_evf_block_partition {L : ℕ} (i j : OctreeCoord L) :
    Xor
      (i = j)
      (∃! l : Fin L,
        ancCoord (l.val + 1) l.isLt j ∈
          interactionList_evf (ancCoord (l.val + 1) l.isLt i)) := by
  let keep : ∀ {l}, OctreeCoord l → OctreeCoord l → Prop := fun a b ↦ classify a b = .self
  have hp := block_partition_of_keep keep interactionList_evf
    (fun a b ↦ (classify_eq_self_iff a b).mpr (Subsingleton.elim a b))
    (fun a b h ↦ by
      simp only [keep, classify_eq_self_iff] at h ⊢; rw [h])
    (fun a b ↦ mem_interactionList_evf_iff) i j
  simpa only [keep, classify_eq_self_iff] using hp

/-- Hierarchical Block Partition Theorem for HODLR(EV). -/
theorem hodlr_ev_block_partition {L : ℕ} (i j : OctreeCoord L) :
    Xor
      (i = j ∨ j ∈ finsetF i)
      (∃! l : Fin L,
        ancCoord (l.val + 1) l.isLt j ∈
          interactionList_ev (ancCoord (l.val + 1) l.isLt i)) := by
  let keep : ∀ {l}, OctreeCoord l → OctreeCoord l → Prop :=
    fun a b ↦ classify a b = .self ∨ classify a b = .face
  have hp := block_partition_of_keep keep interactionList_ev
    (fun a b ↦ Or.inl ((classify_eq_self_iff a b).mpr (Subsingleton.elim a b)))
    (fun a b h ↦ classify_parent_ev_of_ev h)
    (fun a b ↦ by
      rw [mem_interactionList_ev_iff]
      cases h1 : classify (parentCoord a) (parentCoord b) <;>
        cases h2 : classify a b <;>
        simp only [keep, h1, h2] <;>
        decide) i j
  simpa only [keep, classify_eq_self_iff, mem_finsetF] using hp

/-- Hierarchical Block Partition Theorem for $\mathcal{H}$-matrix ($\eta = \sqrt{3}$). -/
theorem hmat_block_partition {L : ℕ} (i j : OctreeCoord L) :
    Xor
      (classify i j ≠ .wellSeparated)
      (∃! l : Fin L,
        ancCoord (l.val + 1) l.isLt j ∈
          interactionList_hmat (ancCoord (l.val + 1) l.isLt i)) := by
  let keep : ∀ {l}, OctreeCoord l → OctreeCoord l → Prop := fun a b ↦ classify a b ≠ .wellSeparated
  exact block_partition_of_keep keep interactionList_hmat
    (fun a b ↦ by
      change classify a b ≠ .wellSeparated
      rw [(classify_eq_self_iff a b).mpr (Subsingleton.elim a b)]
      decide)
    (fun a b h ↦ classify_parent_not_wellSeparated h)
    (fun a b ↦ by
      rw [mem_interactionList_hmat_iff]
      change _ ↔ classify (parentCoord a) (parentCoord b) ≠ .wellSeparated ∧
        ¬ classify a b ≠ .wellSeparated
      simp only [not_not, and_comm]) i j

end InteractionClassification

end Papers.arxiv_2307_16303
