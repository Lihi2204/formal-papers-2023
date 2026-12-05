module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière, "On
   linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.NuTamari.RightFlushing
public import PaperLib.Order.Interval.LinearInterval

/-!
# Rotatable Nodes, $L$-Configurations, and Linear Tree Intervals in `NuTreeTamari`

Formalizes the $\nu$-tree rotation geometry of Section 3.3 of Ceballos and Chenevière, *"On linear
intervals in the alt $\nu$-Tamari lattices"* (`arXiv:2305.02250v1`): rotatable nodes and
single-rotation uniqueness (`IsRotatableNode`, `NuTreeRotationStepAt`), classical horizontal and
vertical $L$-configurations (`NuTreeHorizontalL`, `addNuTreeHorizontalL`, `NuTreeVerticalL`,
`subNuTreeVerticalL`), and the equivalence, $2 \le \ell$ disjointness, and forward linearity of
`IsNuTreeLeftInterval` and `IsNuTreeRightInterval` in `NuTreeTamari ν`.

## Main declarations

- `Papers.arxiv_2305_02250.IsRotatableNode`, `Papers.arxiv_2305_02250.NuTreeRotationStepAt`,
  `Papers.arxiv_2305_02250.rotationStep_iff_exists_stepAt`,
  `Papers.arxiv_2305_02250.isRotatableNode_iff_exists_stepAt`,
  `Papers.arxiv_2305_02250.nuTreeRotationStepAt_unique_node`,
  `Papers.arxiv_2305_02250.nuTreeRotationStepAt_unique_target`,
  `Papers.arxiv_2305_02250.NuTreeHorizontalL`,
  `Papers.arxiv_2305_02250.addNuTreeHorizontalLStage`,
  `Papers.arxiv_2305_02250.addNuTreeHorizontalL`, `Papers.arxiv_2305_02250.NuTreeVerticalL`,
  `Papers.arxiv_2305_02250.subNuTreeVerticalLStage`,
  `Papers.arxiv_2305_02250.subNuTreeVerticalL`, `Papers.arxiv_2305_02250.IsNuTreeLeftInterval`,
  `Papers.arxiv_2305_02250.IsNuTreeRightInterval`,
  `Papers.arxiv_2305_02250.isNuTreeLeftInterval_iff_horizontalL`,
  `Papers.arxiv_2305_02250.isNuTreeRightInterval_iff_verticalL`,
  `Papers.arxiv_2305_02250.not_isNuTreeLeftInterval_and_isNuTreeRightInterval`,
  `Papers.arxiv_2305_02250.IsNuTreeLeftInterval.isLinearInterval`,
  `Papers.arxiv_2305_02250.IsNuTreeRightInterval.isLinearInterval`.

## Source correspondence

Anchored to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`): Section 3.3
left/right interval definitions (`IsNuTreeLeftInterval`, `IsNuTreeRightInterval`,
`isNuTreeLeftInterval_iff_horizontalL`, `isNuTreeRightInterval_iff_verticalL`,
`not_isNuTreeLeftInterval_and_isNuTreeRightInterval`) and  forward
direction (`IsNuTreeLeftInterval.isLinearInterval`, `IsNuTreeRightInterval.isLinearInterval`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Order Finset

/-! ### Section 1: Rotatable Nodes and Single-Rotation Uniqueness in $\nu$-Trees -/

section RotatableNodes

private lemma mem_rectFinset_nw {p r u : ℕ × ℕ} (hx : p.1 ≤ r.1) (hy : r.2 ≤ p.2) :
    u ∈ rectFinset p r ↔ p.1 ≤ u.1 ∧ u.1 ≤ r.1 ∧ r.2 ≤ u.2 ∧ u.2 ≤ p.2 := by
  rw [mem_rectFinset, min_eq_left hx, max_eq_right hx, min_eq_right hy, max_eq_left hy]

private lemma incompatible_of_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {a b : ℕ × ℕ} (ha : a ∈ T.nodes) (hb : b ∈ T.nodes) (hx : a.1 < b.1) (hy : a.2 < b.2)
    (hbr : IsFerrersPoint ν (b.1, a.2)) : False :=
  T.compatible ha hb <| (nuIncompatible_iff_corners (T.mem_ferrersFinset ha)
    (T.mem_ferrersFinset hb)).mpr ⟨Or.inl ⟨hx, hy⟩, by
      rw [max_eq_right hx.le, min_eq_left hy.le]; exact hbr⟩

private lemma rowCount_rotateNW {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q r : ℕ × ℕ} (hp : p ∈ T.nodes) (hq : q ∈ T.nodes) (hr : r ∈ T.nodes)
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    (∀ y : Fin (n + 1), y.1 = q.2 → 1 ≤ T.rowCount y) ∧
      ∀ y : Fin (n + 1), (T.rotateNW hp hq hr hpx hpy hry hrx hrect).rowCount y =
        if y.1 = q.2 then T.rowCount y - 1
        else if y.1 = p.2 then T.rowCount y + 1 else T.rowCount y := by
  set y₀ : Fin (n + 1) := ⟨q.2, Nat.lt_succ_of_le (T.snd_le hq)⟩
  have hrc : 1 ≤ T.rowCount y₀ := by
    have hsub : ({q, r} : Finset (ℕ × ℕ)) ⊆ T.rowFinset y₀ := fun u hu ↦ by
      simp only [mem_insert, mem_singleton, NuTree.rowFinset_def, mem_filter] at hu ⊢
      rcases hu with rfl | rfl <;> [exact ⟨hq, rfl⟩; exact ⟨hr, hry⟩]
    have hc := card_le_card hsub
    rw [card_pair (fun h ↦ by have := congrArg Prod.fst h; omega), T.card_rowFinset] at hc; omega
  have hnotMem : (r.1, p.2) ∉ T.nodes := T.notMem_ne_of_rotation_nw hpx hpy hry hrx hrect
  refine ⟨fun y hy ↦ (Fin.ext hy : y = y₀) ▸ hrc, fun y ↦ ?_⟩
  set T' := T.rotateNW hp hq hr hpx hpy hry hrx hrect
  have hrf : T'.rowFinset y =
      if y.1 = q.2 then (T.rowFinset y).erase q
      else if y.1 = p.2 then insert (r.1, p.2) (T.rowFinset y) else T.rowFinset y := by
    ext u; rw [NuTree.rowFinset_def, NuTree.nodes_rotateNW]
    split_ifs with hyq hyp <;> simp only [NuTree.rowFinset_def, mem_erase, mem_filter, mem_insert]
    · exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hu ↦ by subst hu; omega) fun ⟨hne, hu⟩ ↦ ⟨hne, hu, h2⟩,
        fun ⟨hne, hu, h2⟩ ↦ ⟨Or.inr ⟨hne, hu⟩, h2⟩⟩
    · exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun ⟨_, hu⟩ ↦ Or.inr ⟨hu, h2⟩,
        fun h ↦ h.elim (fun hu ↦ ⟨Or.inl hu, hu ▸ hyp.symm⟩)
          fun ⟨hu, h2⟩ ↦ ⟨Or.inr ⟨fun hq' ↦ hyq (h2.symm.trans (hq' ▸ rfl)), hu⟩, h2⟩⟩
    · exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hu ↦ (hyp (h2.symm.trans (hu ▸ rfl))).elim)
          fun ⟨_, hu⟩ ↦ ⟨hu, h2⟩,
        fun ⟨hu, h2⟩ ↦ ⟨Or.inr ⟨fun hq' ↦ hyq (h2.symm.trans (hq' ▸ rfl)), hu⟩, h2⟩⟩
  have hc1 := T'.card_rowFinset y; have hc0 := T.card_rowFinset y; rw [hrf] at hc1
  by_cases hyq : y.1 = q.2
  · rw [ite_eq_left hyq] at hc1 ⊢
    rw [card_erase_of_mem (by rw [NuTree.rowFinset_def, mem_filter]; exact ⟨hq, hyq.symm⟩),
      hc0] at hc1
    have hy_eq : y = y₀ := Fin.ext hyq; rw [hy_eq] at hc1 hc0 ⊢; omega
  · rw [ite_eq_right hyq] at hc1 ⊢
    by_cases hyp : y.1 = p.2
    · rw [ite_eq_left hyp] at hc1 ⊢
      rw [card_insert_of_notMem (by rw [NuTree.rowFinset_def, mem_filter]; tauto), hc0] at hc1
      omega
    · rw [ite_eq_right hyp] at hc1 ⊢; omega

/-- A lattice point `q` is a rotatable node of `T : NuTree ν` if `q ∈ T.nodes`, `q.2 < n`, `q` is
the leftmost node of `T` in row `q.2`, and row `q.2` has reduced node count at least `1`. -/
def IsRotatableNode {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (q : ℕ × ℕ) : Prop :=
  q ∈ T.nodes ∧ ∃ hq : q.2 < n,
    q.1 = T.leftmostCol ⟨q.2, Nat.lt_succ_of_lt hq⟩ ∧ 1 ≤ T.rowCount ⟨q.2, Nat.lt_succ_of_lt hq⟩

/-- Definitional expansion of `IsRotatableNode`. -/
theorem isRotatableNode_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (q : ℕ × ℕ) :
    IsRotatableNode T q ↔ q ∈ T.nodes ∧ ∃ hq : q.2 < n,
      q.1 = T.leftmostCol ⟨q.2, Nat.lt_succ_of_lt hq⟩ ∧
        1 ≤ T.rowCount ⟨q.2, Nat.lt_succ_of_lt hq⟩ := Iff.rfl

/-- Oriented single $\nu$-tree rotation `T → T'` anchored at the bottom-left node `q`. -/
def NuTreeRotationStepAt {n : ℕ} {ν : Fin (n + 1) → ℕ} (T T' : NuTree ν) (q : ℕ × ℕ) : Prop :=
  ∃ p r : ℕ × ℕ, p ∈ T.nodes ∧ q ∈ T.nodes ∧ r ∈ T.nodes ∧
    p.1 = q.1 ∧ q.2 < p.2 ∧ r.2 = q.2 ∧ q.1 < r.1 ∧
    T.nodes ∩ rectFinset p r ⊆ {p, q, r} ∧ T'.nodes = insert (r.1, p.2) (T.nodes.erase q)

/-- Definitional expansion of `NuTreeRotationStepAt`. -/
theorem nuTreeRotationStepAt_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T T' : NuTree ν) (q : ℕ × ℕ) :
    NuTreeRotationStepAt T T' q ↔ ∃ p r : ℕ × ℕ, p ∈ T.nodes ∧ q ∈ T.nodes ∧ r ∈ T.nodes ∧
      p.1 = q.1 ∧ q.2 < p.2 ∧ r.2 = q.2 ∧ q.1 < r.1 ∧
      T.nodes ∩ rectFinset p r ⊆ {p, q, r} ∧
      T'.nodes = insert (r.1, p.2) (T.nodes.erase q) := Iff.rfl

/-- `NuTree.RotationStep T T'` holds iff `NuTreeRotationStepAt T T' q` holds for some `q`. -/
theorem rotationStep_iff_exists_stepAt {n : ℕ} {ν : Fin (n + 1) → ℕ} (T T' : NuTree ν) :
    NuTree.RotationStep T T' ↔ ∃ q, NuTreeRotationStepAt T T' q := by
  rw [NuTree.rotationStep_iff_nw]
  exact ⟨fun ⟨p, q, r, h⟩ ↦ ⟨q, p, r, h⟩, fun ⟨q, p, r, h⟩ ↦ ⟨p, q, r, h⟩⟩

/-- Any `NuTreeRotationStepAt T T' q` induces `NuTree.RotationStep T T'`. -/
theorem NuTreeRotationStepAt.rotationStep {n : ℕ} {ν : Fin (n + 1) → ℕ} {T T' : NuTree ν}
    {q : ℕ × ℕ} (h : NuTreeRotationStepAt T T' q) : NuTree.RotationStep T T' :=
  (rotationStep_iff_exists_stepAt T T').mpr ⟨q, h⟩

/-- Every `NuTreeRotationStepAt T T' q` forces `q` to be rotatable, raises `T.heightVec` at a
single column `c` from `q.2` to `T'.heightVec c`, and leaves all other columns unchanged. -/
theorem NuTreeRotationStepAt.heightVec_spec {n : ℕ} {ν : Fin (n + 1) → ℕ} {T T' : NuTree ν}
    {q : ℕ × ℕ} (h : NuTreeRotationStepAt T T' q) :
    IsRotatableNode T q ∧ ∃ c : Fin (NuPath.eastCount ν),
      (c.1 + 1, q.2) ∈ T.nodes ∧ (q.1, T'.heightVec c) ∈ T.nodes ∧ q.1 < c.1 + 1 ∧
      T.heightVec c = q.2 ∧ q.2 < T'.heightVec c ∧
      T.nodes ∩ rectFinset (q.1, T'.heightVec c) (c.1 + 1, q.2) ⊆
        {(q.1, T'.heightVec c), q, (c.1 + 1, q.2)} ∧
      (∀ x : Fin (NuPath.eastCount ν), x ≠ c → T'.heightVec x = T.heightVec x) ∧
      T'.nodes = insert (c.1 + 1, T'.heightVec c) (T.nodes.erase q) := by
  rcases h with ⟨p, r, hp, hq, hr, hpx, hpy, hry, hrx, hrect, hT'⟩
  have hT'_eq : T' = T.rotateNW hp hq hr hpx hpy hry hrx hrect := by
    ext u; rw [hT', NuTree.nodes_rotateNW]
  have hhv := T.heightVec_rotateNW hp hq hr hpx hpy hry hrx hrect
  rw [← hT'_eq] at hhv
  have hq2 : q.2 < n := lt_of_lt_of_le hpy (T.snd_le hp)
  let y₀ : Fin (n + 1) := ⟨q.2, Nat.lt_succ_of_lt hq2⟩
  have hleft : q.1 = T.leftmostCol y₀ := by
    symm; rw [T.leftmostCol_eq_iff]; refine ⟨hq, fun u hu huy ↦ ?_⟩
    by_contra hlt; push Not at hlt
    exact incompatible_of_lt T hu hp (hpx ▸ hlt) (by dsimp [y₀] at huy; omega)
      (by simpa [hpx, huy] using Combinatorics.mem_ferrersFinset.mp (T.mem_ferrersFinset hq))
  have hrc := (rowCount_rotateNW T hp hq hr hpx hpy hry hrx hrect).1 y₀ rfl
  let c : Fin (NuPath.eastCount ν) := ⟨r.1 - 1, by have := T.fst_le hr; omega⟩
  have hc1 : c.1 + 1 = r.1 := by dsimp [c]; omega
  have hr_eq : (c.1 + 1, q.2) = r := Prod.ext hc1 hry.symm
  have hp_eq : (q.1, T'.heightVec c) = p := Prod.ext hpx.symm hhv.2.1
  refine ⟨⟨hq, hq2, hleft, hrc⟩, c, hr_eq ▸ hr, hp_eq ▸ hp, by omega, hhv.2.2.1,
    hhv.2.1 ▸ hpy, by rw [hp_eq, hr_eq]; exact hrect,
    fun x hxc ↦ hhv.1 x fun heq ↦ hxc (Fin.ext (by omega)), ?_⟩
  rw [hc1, hhv.2.1, hT']

/-- Characterizes `IsRotatableNode T q`: `q` is rotatable iff some `T'` satisfies
`NuTreeRotationStepAt T T' q`. -/
theorem isRotatableNode_iff_exists_stepAt {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (q : ℕ × ℕ) : IsRotatableNode T q ↔ ∃ T' : NuTree ν, NuTreeRotationStepAt T T' q := by
  constructor
  · rintro ⟨hq, hq2, hleft, hrc⟩
    set y₀ : Fin (n + 1) := ⟨q.2, Nat.lt_succ_of_lt hq2⟩
    have hup_ne : (T.nodes.filter fun u ↦ u.1 = q.1 ∧ q.2 < u.2).Nonempty := by
      rcases Nat.eq_zero_or_pos q.1 with hq0 | hqpos
      · exact ⟨(0, n), mem_filter.mpr ⟨T.topLeft_mem, hq0.symm, hq2⟩⟩
      · let x' : Fin (NuPath.eastCount ν) := ⟨q.1 - 1, by have := T.fst_le hq; omega⟩
        exact ⟨(x'.1 + 1, T.heightVec x'), mem_filter.mpr ⟨T.heightVec_mem x', by dsimp [x']; omega,
          T.snd_lt_heightVec_of_eq_leftmostCol hq hqpos hleft⟩⟩
    set upSet := (T.nodes.filter fun u ↦ u.1 = q.1 ∧ q.2 < u.2).image Prod.snd
    set y₁ := upSet.min' (hup_ne.image Prod.snd)
    rcases mem_image.mp (upSet.min'_mem (hup_ne.image Prod.snd)) with ⟨p, hp_filt, hp_snd⟩
    rw [mem_filter] at hp_filt
    have hright_ne : ((T.rowFinset y₀).erase q).Nonempty := Finset.card_pos.mp (by
      rw [card_erase_of_mem (by rw [NuTree.rowFinset_def, mem_filter]; exact ⟨hq, rfl⟩),
        T.card_rowFinset]; omega)
    set rightSet := ((T.rowFinset y₀).erase q).image Prod.fst
    set x₁ := rightSet.min' (hright_ne.image Prod.fst)
    rcases mem_image.mp (rightSet.min'_mem (hright_ne.image Prod.fst)) with ⟨r, hr_er, hr_fst⟩
    rw [mem_erase, NuTree.rowFinset_def, mem_filter] at hr_er
    have hr_gt : q.1 < r.1 := lt_of_le_of_ne (hleft ▸ T.leftmostCol_le y₀ hr_er.2.1 hr_er.2.2)
      fun heq ↦ hr_er.1 (Prod.ext heq.symm hr_er.2.2)
    have hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r} := by
      intro s hs
      have hp_fst : p.1 = q.1 := hp_filt.2.1; have hp_gt : q.2 < p.2 := hp_filt.2.2
      have hr_snd : r.2 = q.2 := hr_er.2.2
      rw [mem_inter, mem_rectFinset_nw (by omega) (by omega)] at hs
      rcases hs with ⟨hsT, hsx1, hsx2, hsy1, hsy2⟩; simp only [mem_insert, mem_singleton]
      by_cases hs_left : s.1 = q.1
      · rcases eq_or_lt_of_le (show q.2 ≤ s.2 by omega) with hsy | hsy
        · exact Or.inr (Or.inl (Prod.ext hs_left hsy.symm))
        · have := upSet.min'_le s.2 (mem_image.mpr ⟨s, mem_filter.mpr ⟨hsT, hs_left, hsy⟩, rfl⟩)
          exact Or.inl (Prod.ext (hs_left.trans hp_fst.symm) (by omega))
      · by_cases hs_bot : s.2 = q.2
        · have := rightSet.min'_le s.1 (mem_image.mpr ⟨s, mem_erase.mpr
            ⟨fun h ↦ hs_left (congrArg Prod.fst h),
              by rw [NuTree.rowFinset_def, mem_filter]; exact ⟨hsT, hs_bot⟩⟩, rfl⟩)
          exact Or.inr (Or.inr (Prod.ext (by omega) (hs_bot.trans hr_snd.symm)))
        · exact (incompatible_of_lt T hq hsT (by omega) (by omega)
            ⟨hq2.le, by have := (Combinatorics.mem_ferrersFinset.mp
              (T.mem_ferrersFinset hr_er.2.1)).2; rw [hr_snd] at this; exact hsx2.trans this⟩).elim
    exact ⟨T.rotateNW hp_filt.1 hq hr_er.2.1 hp_filt.2.1 hp_filt.2.2 hr_er.2.2 hr_gt hrect,
      p, r, hp_filt.1, hq, hr_er.2.1, hp_filt.2.1, hp_filt.2.2, hr_er.2.2, hr_gt, hrect,
      NuTree.nodes_rotateNW _ _ _ _ _ _ _ _ _⟩
  · rintro ⟨T', hstep⟩; exact hstep.heightVec_spec.1

/-- Between fixed `T` and `T'`, the rotated bottom-left node `q` is uniquely determined. -/
theorem nuTreeRotationStepAt_unique_node {n : ℕ} {ν : Fin (n + 1) → ℕ} {T T' : NuTree ν}
    {q₁ q₂ : ℕ × ℕ} (h₁ : NuTreeRotationStepAt T T' q₁) (h₂ : NuTreeRotationStepAt T T' q₂) :
    q₁ = q₂ := by
  obtain ⟨⟨_, _, hq₁_left, _⟩, c₁, _, _, _, hc₁_eq, hc₁_lt, _, hc₁_other, _⟩ := h₁.heightVec_spec
  obtain ⟨⟨_, _, hq₂_left, _⟩, c₂, _, _, _, hc₂_eq, hc₂_lt, _, _, _⟩ := h₂.heightVec_spec
  have hc_eq : c₁ = c₂ := by by_contra hne; have := hc₁_other c₂ (Ne.symm hne); omega
  subst hc_eq; have hy : q₁.2 = q₂.2 := hc₁_eq.symm.trans hc₂_eq
  exact Prod.ext (by rw [hq₁_left, hq₂_left]; congr 1; exact Fin.ext hy) hy

/-- Rotating `T` at a fixed node `q` produces a uniquely determined target tree `T'`. -/
theorem nuTreeRotationStepAt_unique_target {n : ℕ} {ν : Fin (n + 1) → ℕ} {T T₁ T₂ : NuTree ν}
    {q : ℕ × ℕ} (h₁ : NuTreeRotationStepAt T T₁ q) (h₂ : NuTreeRotationStepAt T T₂ q) :
    T₁ = T₂ := by
  rcases h₁ with ⟨p₁, r₁, hp₁, _, hr₁, hp₁x, hp₁y, hr₁y, hr₁x, hrect₁, hT₁⟩
  rcases h₂ with ⟨p₂, r₂, hp₂, _, hr₂, hp₂x, hp₂y, hr₂y, hr₂x, hrect₂, hT₂⟩
  have hp_eq : p₁ = p₂ := by
    rcases lt_trichotomy p₁.2 p₂.2 with hlt | heq | hgt
    · have hm := hrect₂ (mem_inter.mpr ⟨hp₁, (mem_rectFinset_nw (by omega) (by omega)).mpr
        ⟨by omega, by omega, by omega, hlt.le⟩⟩)
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | rfl | h <;> [exact h; omega; (subst h; omega)]
    · exact Prod.ext (hp₁x.trans hp₂x.symm) heq
    · have hm := hrect₁ (mem_inter.mpr ⟨hp₂, (mem_rectFinset_nw (by omega) (by omega)).mpr
        ⟨by omega, by omega, by omega, hgt.le⟩⟩)
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | rfl | h <;> [exact h.symm; omega; (subst h; omega)]
  have hr_eq : r₁ = r₂ := by
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
    · have hm := hrect₂ (mem_inter.mpr ⟨hr₁, (mem_rectFinset_nw (by omega) (by omega)).mpr
        ⟨by omega, hlt.le, by omega, by omega⟩⟩)
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | rfl | h <;> [(subst h; omega); omega; exact h]
    · exact Prod.ext heq (hr₁y.trans hr₂y.symm)
    · have hm := hrect₁ (mem_inter.mpr ⟨hr₂, (mem_rectFinset_nw (by omega) (by omega)).mpr
        ⟨by omega, hgt.le, by omega, by omega⟩⟩)
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | rfl | h <;> [(subst h; omega); omega; exact h.symm]
  ext u; rw [hT₁, hT₂, hp_eq, hr_eq]

end RotatableNodes

/-! ### Section 2: Classical Horizontal and Vertical $L$-Configurations ($T + L$ and $T - L$) -/

section HorizontalAndVerticalL

/-- A horizontal $L$-configuration of length `ℓ ≥ 1` in `T : NuTree ν`: a top-left node `p ∈ T`
and `ℓ + 1` strictly left-to-right bottom nodes `q 0, ..., q ℓ ∈ T` in row `(q 0).2 < p.2` with
`p.1 = (q 0).1` and no other nodes of `T` in `rectFinset p (q (Fin.last ℓ))`. -/
@[ext]
structure NuTreeHorizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (ℓ : ℕ) where
  /-- Length positivity `1 ≤ ℓ`. -/ pos : 1 ≤ ℓ
  /-- Top-left corner `p` of the bounding rectangle. -/ p : ℕ × ℕ
  /-- Bottom row sequence `q 0, ..., q ℓ` ordered strictly from left to right. -/
  q : Fin (ℓ + 1) → ℕ × ℕ
  /-- `p` belongs to `T.nodes`. -/ p_mem : p ∈ T.nodes
  /-- Every `q k` belongs to `T.nodes`. -/ q_mem : ∀ k, q k ∈ T.nodes
  /-- `p` lies in the same column as `q 0`. -/ p_fst : p.1 = (q 0).1
  /-- All `q k` lie in the same row `(q 0).2`. -/ q_snd : ∀ k, (q k).2 = (q 0).2
  /-- `p` lies strictly above `q 0`. -/ lt_p_snd : (q 0).2 < p.2
  /-- Horizontal coordinates `(q k).1` are strictly increasing. -/
  strictMono_fst : StrictMono (fun k : Fin (ℓ + 1) ↦ (q k).1)
  /-- `T.nodes` intersects `rectFinset p (q (Fin.last ℓ))` in `{p, q 0, ..., q ℓ}`. -/
  inter_rect_eq : T.nodes ∩ rectFinset p (q (Fin.last ℓ)) = insert p (Finset.univ.image q)

/-- Every `L.q k.succ` (`k : Fin ℓ`) of `L : NuTreeHorizontalL T ℓ` has `1 ≤ (L.q k.succ).1` and
column index `(L.q k.succ).1 - 1 < NuPath.eastCount ν`. -/
theorem horizontalL_q_pos {n : ℕ} {ν : Fin (n + 1) → ℕ} {T : NuTree ν} {ℓ : ℕ}
    (L : NuTreeHorizontalL T ℓ) (k : Fin ℓ) :
    1 ≤ (L.q k.succ).1 ∧ (L.q k.succ).1 - 1 < NuPath.eastCount ν := by
  have hlt : (L.q 0).1 < (L.q k.succ).1 := L.strictMono_fst (Fin.succ_pos k)
  have := T.fst_le (L.q_mem k.succ); omega

private lemma horizontalL_q_inj {n : ℕ} {ν : Fin (n + 1) → ℕ} {T : NuTree ν} {ℓ : ℕ}
    (L : NuTreeHorizontalL T ℓ) : Function.Injective L.q :=
  fun _ _ h ↦ L.strictMono_fst.injective (congrArg Prod.fst h)

private lemma addSub_nodes_succ {ℓ : ℕ} (S : Finset (ℕ × ℕ))
    (f : Fin (ℓ + 1) → ℕ × ℕ) (g : Fin ℓ → ℕ × ℕ)
    (hgn : ∀ k : Fin ℓ, g k ∉ Set.range f) {m : ℕ} (hm : m < ℓ) :
    ((S \ ((Finset.univ.filter fun k : Fin (ℓ + 1) ↦ k.1 < m + 1).image f)) ∪
        ((Finset.univ.filter fun k : Fin ℓ ↦ k.1 < m + 1).image g)) =
      insert (g ⟨m, hm⟩)
        (((S \ ((Finset.univ.filter fun k : Fin (ℓ + 1) ↦ k.1 < m).image f)) ∪
          ((Finset.univ.filter fun k : Fin ℓ ↦ k.1 < m).image g)).erase (f ⟨m, by omega⟩)) := by
  ext u; simp only [mem_union, mem_sdiff, mem_image, mem_filter, mem_univ, true_and, mem_insert,
    mem_erase]
  constructor
  · rintro (⟨huS, hnot⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inr ⟨fun hq ↦ hnot ⟨⟨m, by omega⟩, by dsimp; omega, hq.symm⟩,
        Or.inl ⟨huS, fun ⟨k, hk, hqk⟩ ↦ hnot ⟨k, by omega, hqk⟩⟩⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with hkm | hlt
      · exact Or.inl (congrArg g (Fin.ext hkm))
      · exact Or.inr ⟨fun heq ↦ hgn k ⟨⟨m, by omega⟩, heq.symm⟩, Or.inr ⟨k, hlt, rfl⟩⟩
  · rintro (rfl | ⟨hne, ⟨huS, hnot⟩ | ⟨k, hk, rfl⟩⟩)
    · exact Or.inr ⟨⟨m, hm⟩, by dsimp; omega, rfl⟩
    · refine Or.inl ⟨huS, fun ⟨k, hk, hqk⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with hkm | hlt
      · exact hne (hqk.symm.trans (congrArg f (Fin.ext hkm)))
      · exact hnot ⟨k, hlt, hqk⟩
    · exact Or.inr ⟨k, by omega, rfl⟩

/-- Intermediate node set after rotating the first `m` bottom nodes of `L : NuTreeHorizontalL T ℓ`.
-/
def addNuTreeHorizontalLNodes {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeHorizontalL T ℓ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (T.nodes \ ((Finset.univ.filter fun k : Fin (ℓ + 1) ↦ k.1 < m).image L.q)) ∪
    ((Finset.univ.filter fun k : Fin ℓ ↦ k.1 < m).image fun k ↦ ((L.q k.succ).1, L.p.2))

/-- Definitional expansion of `addNuTreeHorizontalLNodes`. -/
theorem addNuTreeHorizontalLNodes_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeHorizontalL T ℓ) (m : ℕ) :
    addNuTreeHorizontalLNodes T L m =
      (T.nodes \ ((Finset.univ.filter fun k : Fin (ℓ + 1) ↦ k.1 < m).image L.q)) ∪
        ((Finset.univ.filter fun k : Fin ℓ ↦ k.1 < m).image fun k ↦ ((L.q k.succ).1, L.p.2)) :=
  rfl

private lemma addNuTreeHorizontalLNodes_succ {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeHorizontalL T ℓ) {m : ℕ} (hm : m < ℓ) :
    addNuTreeHorizontalLNodes T L (m + 1) =
      insert ((L.q ⟨m + 1, by omega⟩).1, L.p.2)
        ((addNuTreeHorizontalLNodes T L m).erase (L.q ⟨m, by omega⟩)) :=
  addSub_nodes_succ T.nodes L.q (fun k ↦ ((L.q k.succ).1, L.p.2))
    (fun _ ⟨j, hj⟩ ↦ L.lt_p_snd.ne' ((L.q_snd j) ▸ (congrArg Prod.snd hj).symm)) hm

/-- Single-step empty-rectangle witness at stage `m < ℓ` of `addNuTreeHorizontalLNodes`. -/
theorem step_rect_horizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeHorizontalL T ℓ) {m : ℕ} (hm : m < ℓ) :
    ((L.q ⟨m, by omega⟩).1, L.p.2) ∈ addNuTreeHorizontalLNodes T L m ∧
      L.q ⟨m, by omega⟩ ∈ addNuTreeHorizontalLNodes T L m ∧
      L.q ⟨m + 1, by omega⟩ ∈ addNuTreeHorizontalLNodes T L m ∧
      (L.q ⟨m, by omega⟩).2 < ((L.q ⟨m, by omega⟩).1, L.p.2).2 ∧
      (L.q ⟨m + 1, by omega⟩).2 = (L.q ⟨m, by omega⟩).2 ∧
      (L.q ⟨m, by omega⟩).1 < (L.q ⟨m + 1, by omega⟩).1 ∧
      addNuTreeHorizontalLNodes T L m ∩
          rectFinset ((L.q ⟨m, by omega⟩).1, L.p.2) (L.q ⟨m + 1, by omega⟩) ⊆
        {((L.q ⟨m, by omega⟩).1, L.p.2), L.q ⟨m, by omega⟩, L.q ⟨m + 1, by omega⟩} := by
  set pm : ℕ × ℕ := ((L.q ⟨m, by omega⟩).1, L.p.2)
  set qm : ℕ × ℕ := L.q ⟨m, by omega⟩; set rm : ℕ × ℕ := L.q ⟨m + 1, by omega⟩
  have hpm : pm ∈ addNuTreeHorizontalLNodes T L m := by
    simp only [addNuTreeHorizontalLNodes, mem_union, mem_sdiff, mem_image, mem_filter, mem_univ,
      true_and]
    rcases Nat.eq_zero_or_pos m with rfl | _
    · exact Or.inl ⟨(Prod.ext L.p_fst.symm rfl : pm = L.p) ▸ L.p_mem, fun ⟨_, hk, _⟩ ↦ by omega⟩
    · exact Or.inr ⟨⟨m - 1, by omega⟩, by dsimp; omega,
        Prod.ext (congrArg (fun idx ↦ (L.q idx).1) (Fin.ext (by dsimp; omega))) rfl⟩
  have hnot_in : ∀ idx : Fin (ℓ + 1), m ≤ idx.1 → L.q idx ∈ addNuTreeHorizontalLNodes T L m :=
    fun idx hidx ↦ mem_union_left _ (mem_sdiff.mpr ⟨L.q_mem _, fun hmem ↦ by
      rcases mem_image.mp hmem with ⟨k, hk, hqk⟩
      have : k.1 = idx.1 := congrArg Fin.val (horizontalL_q_inj L hqk)
      have := (mem_filter.mp hk).2; omega⟩)
  have hqm : qm ∈ addNuTreeHorizontalLNodes T L m := hnot_in ⟨m, by omega⟩ (by dsimp; omega)
  have hrm : rm ∈ addNuTreeHorizontalLNodes T L m := hnot_in ⟨m + 1, by omega⟩ (by dsimp; omega)
  have hlt_x : qm.1 < rm.1 := L.strictMono_fst (Fin.lt_def.mpr (by dsimp; omega))
  have hpy : qm.2 < pm.2 := by dsimp [pm, qm]; rw [L.q_snd]; exact L.lt_p_snd
  have hry : rm.2 = qm.2 := (L.q_snd _).trans (L.q_snd _).symm
  refine ⟨hpm, hqm, hrm, hpy, hry, hlt_x, fun u hu ↦ ?_⟩
  rcases mem_inter.mp hu with ⟨huTm, hur⟩
  rcases (mem_rectFinset_nw (show pm.1 ≤ rm.1 from hlt_x.le)
    (show rm.2 ≤ pm.2 from hry ▸ hpy.le)).mp hur with ⟨hux1, hux2, huy1, huy2⟩
  simp only [mem_insert, mem_singleton, addNuTreeHorizontalLNodes, mem_union, mem_sdiff, mem_image,
    mem_filter, mem_univ, true_and] at huTm ⊢
  rcases huTm with ⟨huT, hnotq⟩ | ⟨k, _, rfl⟩
  · have h0m : (L.q 0).1 ≤ qm.1 := L.strictMono_fst.monotone (Fin.zero_le _)
    have hml : rm.1 ≤ (L.q (Fin.last ℓ)).1 := L.strictMono_fst.monotone (Fin.le_last _)
    have hsub := L.inter_rect_eq ▸ mem_inter.mpr ⟨huT, (mem_rectFinset_nw
      (L.p_fst ▸ h0m.trans (hlt_x.le.trans hml)) ((L.q_snd _).trans_le L.lt_p_snd.le)).mpr
      ⟨L.p_fst ▸ h0m.trans hux1, hux2.trans hml,
        (L.q_snd _).trans_le ((L.q_snd _).symm.trans_le huy1), huy2⟩⟩
    simp only [mem_insert, mem_image, mem_univ, true_and] at hsub
    rcases hsub with rfl | ⟨k, rfl⟩
    · exact Or.inl (Prod.ext (L.p_fst.trans (le_antisymm (L.p_fst ▸ hux1) h0m).symm) rfl)
    · have hkm : m ≤ k.1 := not_lt.mp fun hlt ↦ hnotq ⟨k, hlt, rfl⟩
      rcases eq_or_lt_of_le (L.strictMono_fst.le_iff_le.mp hux2 : k ≤ ⟨m + 1, by omega⟩)
        with hkeq | hk_lt
      · exact Or.inr (Or.inr (congrArg L.q hkeq))
      · have : k.1 < m + 1 := by simpa using Fin.lt_def.mp hk_lt
        exact Or.inr (Or.inl (congrArg L.q (Fin.ext (by dsimp; omega))))
  · exact Or.inl (Prod.ext (le_antisymm
      (L.strictMono_fst.monotone (Fin.le_def.mpr (by dsimp; omega))) hux1) rfl)

/-- Every intermediate node set `addNuTreeHorizontalLNodes T L m` (`m ≤ ℓ`) is maximal compatible.
-/
theorem isMaximalCompatible_addNuTreeHorizontalLNodes {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (T : NuTree ν) {ℓ : ℕ} (L : NuTreeHorizontalL T ℓ) :
    ∀ m : ℕ, m ≤ ℓ → IsMaximalCompatible ν (ferrersFinset ν) (addNuTreeHorizontalLNodes T L m)
  | 0, _ => (by ext u; simp [addNuTreeHorizontalLNodes] :
      addNuTreeHorizontalLNodes T L 0 = T.nodes) ▸ T.isMaximal
  | m + 1, hm => by
      let Tm : NuTree ν := ⟨addNuTreeHorizontalLNodes T L m,
        isMaximalCompatible_addNuTreeHorizontalLNodes T L m (by omega)⟩
      obtain ⟨hpm, hqm, hrm, hpy, hry, hlt_x, hrect⟩ :=
        step_rect_horizontalL T L (m := m) (by omega)
      rw [addNuTreeHorizontalLNodes_succ T L (by omega)]
      exact isMaximalCompatible_rotate_nw Tm
        (p := ((L.q ⟨m, by omega⟩).1, L.p.2)) (q := L.q ⟨m, by omega⟩)
        (r := L.q ⟨m + 1, by omega⟩) hpm hqm hrm rfl hpy hry hlt_x hrect

/-- Stage `m` (`0 ≤ m ≤ ℓ`) of adding a horizontal $L$-configuration `L` to `T : NuTree ν`. -/
def addNuTreeHorizontalLStage {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeHorizontalL T ℓ) (m : ℕ) (hm : m ≤ ℓ) : NuTree ν :=
  ⟨addNuTreeHorizontalLNodes T L m, isMaximalCompatible_addNuTreeHorizontalLNodes T L m hm⟩

/-- The $\nu$-tree $T + L$ obtained from `T` by rotating the bottom nodes `q 0, ..., q (ℓ - 1)` of
`L : NuTreeHorizontalL T ℓ` from left to right. -/
def addNuTreeHorizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeHorizontalL T ℓ) : NuTree ν := addNuTreeHorizontalLStage T L ℓ le_rfl

/-- Stage `0` of adding a horizontal $L$-configuration returns `T`. -/
@[simp] theorem addNuTreeHorizontalLStage_zero {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {ℓ : ℕ} (L : NuTreeHorizontalL T ℓ) :
    addNuTreeHorizontalLStage T L 0 (Nat.zero_le ℓ) = T := by
  ext u; simp [addNuTreeHorizontalLStage, addNuTreeHorizontalLNodes]

private lemma addNuTreeHorizontalLStage_succ_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {ℓ : ℕ} (L : NuTreeHorizontalL T ℓ) {m : ℕ} (hm : m < ℓ) :
    let s := step_rect_horizontalL T L hm
    addNuTreeHorizontalLStage T L (m + 1) (Nat.succ_le_of_lt hm) =
      (addNuTreeHorizontalLStage T L m hm.le).rotateNW
        s.1 s.2.1 s.2.2.1 rfl s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 :=
  NuTree.ext (addNuTreeHorizontalLNodes_succ T L hm)

/-- Each consecutive stage of `addNuTreeHorizontalLStage` is a single rotation at `L.q ⟨m, _⟩`. -/
theorem rotationStepAt_addNuTreeHorizontalLStage {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {ℓ : ℕ} (L : NuTreeHorizontalL T ℓ) {m : ℕ} (hm : m < ℓ) :
    NuTreeRotationStepAt (addNuTreeHorizontalLStage T L m hm.le)
      (addNuTreeHorizontalLStage T L (m + 1) (Nat.succ_le_of_lt hm)) (L.q ⟨m, by omega⟩) := by
  obtain ⟨hpm, hqm, hrm, hpy, hry, hlt_x, hrect⟩ := step_rect_horizontalL T L hm
  exact ⟨((L.q ⟨m, by omega⟩).1, L.p.2), L.q ⟨m + 1, by omega⟩,
    hpm, hqm, hrm, rfl, hpy, hry, hlt_x, hrect, addNuTreeHorizontalLNodes_succ T L hm⟩

/-- Height vector at stage `m` of `addNuTreeHorizontalLStage`. -/
theorem heightVec_addNuTreeHorizontalLStage {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeHorizontalL T ℓ) :
    ∀ (m : ℕ) (hm : m ≤ ℓ),
      (∀ k : Fin ℓ, k.1 < m →
        (addNuTreeHorizontalLStage T L m hm).heightVec ⟨(L.q k.succ).1 - 1,
          (horizontalL_q_pos L k).2⟩ = L.p.2) ∧
      (∀ k : Fin ℓ, m ≤ k.1 →
        (addNuTreeHorizontalLStage T L m hm).heightVec ⟨(L.q k.succ).1 - 1,
          (horizontalL_q_pos L k).2⟩ = (L.q 0).2) ∧
      (∀ x : Fin (NuPath.eastCount ν), (∀ k : Fin ℓ, x.1 + 1 ≠ (L.q k.succ).1) →
        (addNuTreeHorizontalLStage T L m hm).heightVec x = T.heightVec x)
  | 0, _ => by
      rw [addNuTreeHorizontalLStage_zero]
      refine ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun k _ ↦ ?_, fun _ _ ↦ rfl⟩
      rw [T.heightVec_eq_iff]; dsimp only
      have hpos := (horizontalL_q_pos L k).1
      have hlt0 : (L.q 0).1 < (L.q k.succ).1 := L.strictMono_fst (Fin.succ_pos k)
      exact ⟨(Prod.ext (by omega) (L.q_snd k.succ).symm :
        ((L.q k.succ).1 - 1 + 1, (L.q 0).2) = L.q k.succ) ▸ L.q_mem k.succ,
        L.q 0, L.q_mem 0, rfl, by omega⟩
  | m + 1, hm => by
      obtain ⟨ih_lt, ih_ge, ih_out⟩ := heightVec_addNuTreeHorizontalLStage T L m (by omega)
      let s := step_rect_horizontalL T L (m := m) (by omega)
      obtain ⟨hhv1, hhv2, _, _⟩ := (addNuTreeHorizontalLStage T L m (by omega)).heightVec_rotateNW
        s.1 s.2.1 s.2.2.1 rfl s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2
      rw [← addNuTreeHorizontalLStage_succ_eq T L (by omega)] at hhv1 hhv2
      have hne_col : ∀ k : Fin ℓ, k.1 ≠ m →
          (⟨(L.q k.succ).1 - 1, (horizontalL_q_pos L k).2⟩ : Fin (NuPath.eastCount ν)).1 + 1 ≠
            (L.q ⟨m + 1, by omega⟩).1 := fun k hkm heq ↦ by
        dsimp only at heq; have := (horizontalL_q_pos L k).1
        have : k.1 + 1 = m + 1 := congrArg Fin.val (horizontalL_q_inj L
          (Prod.ext (by omega) ((L.q_snd k.succ).trans (L.q_snd ⟨m + 1, by omega⟩).symm)))
        omega
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun x hx ↦ ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with hkm | hlt
        · convert hhv2 using 2
          exact Fin.ext (congrArg (fun idx ↦ (L.q idx).1 - 1) (Fin.ext (by dsimp; omega)))
        · rw [hhv1 _ (hne_col k hlt.ne)]; exact ih_lt k hlt
      · rw [hhv1 _ (hne_col k (by omega))]; exact ih_ge k (by omega)
      · rw [hhv1 x (hx ⟨m, by omega⟩)]; exact ih_out x hx

/-- Height vector of `addNuTreeHorizontalL T L`. -/
theorem heightVec_addNuTreeHorizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeHorizontalL T ℓ) :
    (∀ k : Fin ℓ,
      (addNuTreeHorizontalL T L).heightVec ⟨(L.q k.succ).1 - 1, (horizontalL_q_pos L k).2⟩ =
        L.p.2) ∧
    (∀ x : Fin (NuPath.eastCount ν), (∀ k : Fin ℓ, x.1 + 1 ≠ (L.q k.succ).1) →
      (addNuTreeHorizontalL T L).heightVec x = T.heightVec x) := by
  obtain ⟨h1, _, h3⟩ := heightVec_addNuTreeHorizontalLStage T L ℓ le_rfl
  exact ⟨fun k ↦ h1 k k.isLt, h3⟩

/-- Row counts of `addNuTreeHorizontalL T L`: row `(L.q 0).2` decreases by `ℓ`, row `L.p.2`
increases by `ℓ`, and all other rows are unchanged. -/
theorem rowCount_addNuTreeHorizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeHorizontalL T ℓ) :
    ℓ ≤ T.rowCount ⟨(L.q 0).2, Nat.lt_succ_of_le (T.snd_le (L.q_mem 0))⟩ ∧
      ∀ y : Fin (n + 1),
        (addNuTreeHorizontalL T L).rowCount y =
          if y.1 = (L.q 0).2 then T.rowCount y - ℓ
          else if y.1 = L.p.2 then T.rowCount y + ℓ else T.rowCount y := by
  suffices ∀ (m : ℕ) (hm : m ≤ ℓ),
      m ≤ T.rowCount ⟨(L.q 0).2, Nat.lt_succ_of_le (T.snd_le (L.q_mem 0))⟩ ∧
      ∀ y : Fin (n + 1), (addNuTreeHorizontalLStage T L m hm).rowCount y =
        if y.1 = (L.q 0).2 then T.rowCount y - m
        else if y.1 = L.p.2 then T.rowCount y + m else T.rowCount y from this ℓ le_rfl
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hm_le, hm_eq⟩ := ih (by omega)
    let s := step_rect_horizontalL T L (m := m) (by omega)
    obtain ⟨hrc1, hrc_step⟩ := rowCount_rotateNW (addNuTreeHorizontalLStage T L m (by omega))
      s.1 s.2.1 s.2.2.1 rfl s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2
    rw [← addNuTreeHorizontalLStage_succ_eq T L (by omega)] at hrc_step
    have hq_snd_m : (L.q ⟨m, by omega⟩).2 = (L.q 0).2 := L.q_snd _
    have hrc1' := hrc1 ⟨(L.q 0).2, Nat.lt_succ_of_le (T.snd_le (L.q_mem 0))⟩ hq_snd_m.symm
    rw [hm_eq] at hrc1'; simp only [ite_true] at hrc1'
    refine ⟨by omega, fun y ↦ ?_⟩
    have hy := hrc_step y; have hmy := hm_eq y; dsimp only at hy; rw [hq_snd_m] at hy
    have hp_ne : L.p.2 ≠ (L.q 0).2 := L.lt_p_snd.ne'
    split_ifs at hy hmy ⊢ <;> omega

/-- Downward rotation preservation of `IsMaximalCompatible`: replacing the upper-right corner `q'`
of an empty rectangle `p □ r` by `(p.1, r.2)` preserves `IsMaximalCompatible ν (ferrersFinset ν)`.
-/
theorem isMaximalCompatible_rotate_ne {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q' r : ℕ × ℕ} (hp : p ∈ T.nodes) (hq' : q' ∈ T.nodes) (hr : r ∈ T.nodes)
    (hpy : p.2 = q'.2) (hpx : p.1 < q'.1) (hrx : r.1 = q'.1) (hry : r.2 < q'.2)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q', r}) :
    IsMaximalCompatible ν (ferrersFinset ν) (insert (p.1, r.2) (T.nodes.erase q')) := by
  let q : ℕ × ℕ := (p.1, r.2)
  have hrf := Combinatorics.mem_ferrersFinset.mp (T.mem_ferrersFinset hr)
  have hq_fer : q ∈ ferrersFinset ν :=
    Combinatorics.mem_ferrersFinset.mpr ⟨hrf.1, by dsimp [q]; have := hrf.2; omega⟩
  have hq_notMem : q ∉ T.nodes := fun hqT ↦ by
    have hm := hrect (mem_inter.mpr ⟨hqT, (mem_rectFinset_nw (show p.1 ≤ r.1 by omega)
      (show r.2 ≤ p.2 by omega)).mpr ⟨le_rfl, show q.1 ≤ r.1 by dsimp [q]; omega,
        le_rfl, show q.2 ≤ p.2 by dsimp [q]; omega⟩⟩)
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h | h <;>
      first | (have := congrArg Prod.snd h; dsimp [q] at this; omega) |
        (have := congrArg Prod.fst h; dsimp [q] at this; omega)
  have hcard : (insert q (T.nodes.erase q')).card = NuPath.eastCount ν + n + 1 := by
    rw [card_insert_of_notMem (by rw [mem_erase]; tauto), card_erase_of_mem hq', T.card_nodes]
    have := T.card_nodes; omega
  refine isMaximalCompatible_of_card_eq
    (insert_subset_iff.mpr ⟨hq_fer, (erase_subset _ _).trans T.isMaximal.subset⟩) ?_ hcard
  rw [isPairwiseNuCompatible_insert]
  refine ⟨fun u hu hincomp ↦ ?_, T.isMaximal.pairwise.mono (erase_subset _ _)⟩
  rcases mem_erase.mp hu with ⟨huq', huT⟩
  rcases (nuIncompatible_iff_corners hq_fer (T.mem_ferrersFinset huT)).mp hincomp with ⟨hord, hbr⟩
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change p.1 < u.1 at h1; change r.2 < u.2 at h2
    change IsFerrersPoint ν (max p.1 u.1, min r.2 u.2) at hbr
    rw [max_eq_right h1.le, min_eq_left h2.le] at hbr
    have hu_not_rect : u ∉ rectFinset p r := fun hur ↦ by
      have hm := hrect (mem_inter.mpr ⟨huT, hur⟩); simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;>
        first | exact huq' rfl | exact lt_irrefl _ h1 | exact lt_irrefl _ h2
    rw [mem_rectFinset_nw (by omega) (by omega)] at hu_not_rect
    rcases (by omega : r.1 < u.1 ∨ p.2 < u.2) with hux | huy
    · exact incompatible_of_lt T hr huT hux h2 hbr
    · exact incompatible_of_lt T hp huT h1 huy (hbr.mono_up (by omega) (T.snd_le hp))
  · change u.1 < p.1 at h1; change u.2 < r.2 at h2
    change IsFerrersPoint ν (max p.1 u.1, min r.2 u.2) at hbr
    rw [max_eq_left h1.le, min_eq_right h2.le] at hbr
    exact incompatible_of_lt T huT hp h1 (by omega) hbr

/-- A vertical $L$-configuration of length `ℓ ≥ 1` in `T : NuTree ν`: a top-left node `p ∈ T` and
`ℓ + 1` strictly top-to-bottom right-hand nodes `q' 0, ..., q' ℓ ∈ T` in column `(q' 0).1 > p.1`
with `(q' 0).2 = p.2`, `rectFinset p (q' (Fin.last ℓ)) ⊆ ferrersFinset ν`, and no other nodes of
`T` in `rectFinset p (q' (Fin.last ℓ))`. -/
@[ext]
structure NuTreeVerticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (ℓ : ℕ) where
  /-- Length positivity `1 ≤ ℓ`. -/ pos : 1 ≤ ℓ
  /-- Top-left corner `p` of the bounding rectangle. -/ p : ℕ × ℕ
  /-- Right column sequence `q' 0, ..., q' ℓ` ordered strictly from top to bottom. -/
  q' : Fin (ℓ + 1) → ℕ × ℕ
  /-- `p` belongs to `T.nodes`. -/ p_mem : p ∈ T.nodes
  /-- Every `q' k` belongs to `T.nodes`. -/ q'_mem : ∀ k, q' k ∈ T.nodes
  /-- `q' 0` lies in the same row as `p`. -/ q'_zero_snd : (q' 0).2 = p.2
  /-- All `q' k` lie in the same column `(q' 0).1`. -/ q'_fst : ∀ k, (q' k).1 = (q' 0).1
  /-- `p` lies strictly left of `q' 0`. -/ p_fst_lt : p.1 < (q' 0).1
  /-- Vertical coordinates `(q' k).2` are strictly decreasing. -/
  strictAnti_snd : StrictAnti (fun k : Fin (ℓ + 1) ↦ (q' k).2)
  /-- The bounding rectangle is contained in `ferrersFinset ν`. -/
  rect_subset : rectFinset p (q' (Fin.last ℓ)) ⊆ ferrersFinset ν
  /-- `T.nodes` intersects `rectFinset p (q' (Fin.last ℓ))` in `{p, q' 0, ..., q' ℓ}`. -/
  inter_rect_eq : T.nodes ∩ rectFinset p (q' (Fin.last ℓ)) = insert p (Finset.univ.image q')

/-- In any classical `NuTree ν`, `p ∈ T.nodes`, `r ∈ T.nodes`, `p.1 ≤ r.1`, and `r.2 ≤ p.2`
automatically guarantee `rectFinset p r ⊆ ferrersFinset ν`. -/
theorem rectFinset_subset_ferrersFinset_of_mem {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p r : ℕ × ℕ} (hp : p ∈ T.nodes) (hr : r ∈ T.nodes) (hx : p.1 ≤ r.1) (hy : r.2 ≤ p.2) :
    rectFinset p r ⊆ ferrersFinset ν := fun u hu ↦ by
  rw [mem_rectFinset_nw hx hy] at hu
  have hpf := Combinatorics.mem_ferrersFinset.mp (T.mem_ferrersFinset hp)
  have hrf := Combinatorics.mem_ferrersFinset.mp (T.mem_ferrersFinset hr)
  exact Combinatorics.mem_ferrersFinset.mpr ⟨hu.2.2.2.trans hpf.1, hu.2.1.trans (hrf.2.trans
    (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.add_le_add_right hu.2.2.1 1)))⟩

/-- For `L : NuTreeVerticalL T ℓ`, `1 ≤ (L.q' 0).1` and `(L.q' 0).1 - 1 < NuPath.eastCount ν`. -/
theorem verticalL_q'0_pos {n : ℕ} {ν : Fin (n + 1) → ℕ} {T : NuTree ν} {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) : 1 ≤ (L.q' 0).1 ∧ (L.q' 0).1 - 1 < NuPath.eastCount ν := by
  have := L.p_fst_lt; have := T.fst_le (L.q'_mem 0); omega

private lemma verticalL_q'_inj {n : ℕ} {ν : Fin (n + 1) → ℕ} {T : NuTree ν} {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) : Function.Injective L.q' :=
  fun _ _ h ↦ L.strictAnti_snd.injective (congrArg Prod.snd h)

private lemma verticalL_left_notMem {n : ℕ} {ν : Fin (n + 1) → ℕ} {T : NuTree ν} {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) (k : Fin ℓ) : (L.p.1, (L.q' k.succ).2) ∉ T.nodes := fun hmem ↦ by
  have hlt0 : (L.q' k.succ).2 < (L.q' 0).2 := L.strictAnti_snd (Fin.succ_pos k)
  have hge_last : (L.q' (Fin.last ℓ)).2 ≤ (L.q' k.succ).2 :=
    L.strictAnti_snd.antitone (Fin.le_last _)
  have hrect : (L.p.1, (L.q' k.succ).2) ∈ T.nodes ∩ rectFinset L.p (L.q' (Fin.last ℓ)) :=
    mem_inter.mpr ⟨hmem, (mem_rectFinset_nw (L.q'_fst _ ▸ L.p_fst_lt.le)
      (L.q'_zero_snd ▸ hge_last.trans hlt0.le)).mpr
      ⟨le_rfl, L.q'_fst _ ▸ L.p_fst_lt.le, hge_last, L.q'_zero_snd ▸ hlt0.le⟩⟩
  rw [L.inter_rect_eq, mem_insert, mem_image] at hrect
  rcases hrect with heq | ⟨j, _, hj⟩
  · have := congrArg Prod.snd heq; rw [← L.q'_zero_snd] at this; omega
  · have := congrArg Prod.fst hj; rw [L.q'_fst j] at this; have := L.p_fst_lt; omega

/-- Intermediate node set after rotating down the first `m` right-column nodes of
`L : NuTreeVerticalL T ℓ`. -/
def subNuTreeVerticalLNodes {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (T.nodes \ ((Finset.univ.filter fun k : Fin (ℓ + 1) ↦ k.1 < m).image L.q')) ∪
    ((Finset.univ.filter fun k : Fin ℓ ↦ k.1 < m).image fun k ↦ (L.p.1, (L.q' k.succ).2))

/-- Definitional expansion of `subNuTreeVerticalLNodes`. -/
theorem subNuTreeVerticalLNodes_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) (m : ℕ) :
    subNuTreeVerticalLNodes T L m =
      (T.nodes \ ((Finset.univ.filter fun k : Fin (ℓ + 1) ↦ k.1 < m).image L.q')) ∪
        ((Finset.univ.filter fun k : Fin ℓ ↦ k.1 < m).image fun k ↦ (L.p.1, (L.q' k.succ).2)) :=
  rfl

private lemma subNuTreeVerticalLNodes_succ {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) {m : ℕ} (hm : m < ℓ) :
    subNuTreeVerticalLNodes T L (m + 1) =
      insert (L.p.1, (L.q' ⟨m + 1, by omega⟩).2)
        ((subNuTreeVerticalLNodes T L m).erase (L.q' ⟨m, by omega⟩)) :=
  addSub_nodes_succ T.nodes L.q' (fun k ↦ (L.p.1, (L.q' k.succ).2))
    (fun _ ⟨j, hj⟩ ↦ L.p_fst_lt.ne ((L.q'_fst j) ▸ (congrArg Prod.fst hj).symm)) hm

private lemma step_rect_verticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) {m : ℕ} (hm : m < ℓ) :
    (L.p.1, (L.q' ⟨m, by omega⟩).2) ∈ subNuTreeVerticalLNodes T L m ∧
      L.q' ⟨m, by omega⟩ ∈ subNuTreeVerticalLNodes T L m ∧
      L.q' ⟨m + 1, by omega⟩ ∈ subNuTreeVerticalLNodes T L m ∧
      (L.p.1, (L.q' ⟨m, by omega⟩).2).1 < (L.q' ⟨m, by omega⟩).1 ∧
      (L.q' ⟨m + 1, by omega⟩).1 = (L.q' ⟨m, by omega⟩).1 ∧
      (L.q' ⟨m + 1, by omega⟩).2 < (L.q' ⟨m, by omega⟩).2 ∧
      subNuTreeVerticalLNodes T L m ∩
          rectFinset (L.p.1, (L.q' ⟨m, by omega⟩).2) (L.q' ⟨m + 1, by omega⟩) ⊆
        {(L.p.1, (L.q' ⟨m, by omega⟩).2), L.q' ⟨m, by omega⟩, L.q' ⟨m + 1, by omega⟩} := by
  set pm : ℕ × ℕ := (L.p.1, (L.q' ⟨m, by omega⟩).2)
  set q'm : ℕ × ℕ := L.q' ⟨m, by omega⟩; set rm : ℕ × ℕ := L.q' ⟨m + 1, by omega⟩
  have hpm : pm ∈ subNuTreeVerticalLNodes T L m := by
    simp only [subNuTreeVerticalLNodes, mem_union, mem_sdiff, mem_image, mem_filter, mem_univ,
      true_and]
    rcases Nat.eq_zero_or_pos m with rfl | _
    · exact Or.inl ⟨(Prod.ext rfl L.q'_zero_snd : pm = L.p) ▸ L.p_mem, fun ⟨_, hk, _⟩ ↦ by omega⟩
    · exact Or.inr ⟨⟨m - 1, by omega⟩, by dsimp; omega,
        Prod.ext rfl (congrArg (fun idx ↦ (L.q' idx).2) (Fin.ext (by dsimp; omega)))⟩
  have hnot_in : ∀ idx : Fin (ℓ + 1), m ≤ idx.1 → L.q' idx ∈ subNuTreeVerticalLNodes T L m :=
    fun idx hidx ↦ mem_union_left _ (mem_sdiff.mpr ⟨L.q'_mem _, fun hmem ↦ by
      rcases mem_image.mp hmem with ⟨k, hk, hqk⟩
      have : k.1 = idx.1 := congrArg Fin.val (verticalL_q'_inj L hqk)
      have := (mem_filter.mp hk).2; omega⟩)
  have hq'm : q'm ∈ subNuTreeVerticalLNodes T L m := hnot_in ⟨m, by omega⟩ (by dsimp; omega)
  have hrm : rm ∈ subNuTreeVerticalLNodes T L m := hnot_in ⟨m + 1, by omega⟩ (by dsimp; omega)
  have hpx : pm.1 < q'm.1 := by dsimp [pm, q'm]; rw [L.q'_fst]; exact L.p_fst_lt
  have hrx : rm.1 = q'm.1 := (L.q'_fst _).trans (L.q'_fst _).symm
  have hry : rm.2 < q'm.2 := L.strictAnti_snd (Fin.lt_def.mpr (by dsimp; omega))
  refine ⟨hpm, hq'm, hrm, hpx, hrx, hry, fun u hu ↦ ?_⟩
  rcases mem_inter.mp hu with ⟨huTm, hur⟩
  rcases (mem_rectFinset_nw (show pm.1 ≤ rm.1 from hrx ▸ hpx.le)
    (show rm.2 ≤ pm.2 from hry.le)).mp hur with ⟨hux1, hux2, huy1, huy2⟩
  simp only [mem_insert, mem_singleton, subNuTreeVerticalLNodes, mem_union, mem_sdiff, mem_image,
    mem_filter, mem_univ, true_and] at huTm ⊢
  rcases huTm with ⟨huT, hnotq⟩ | ⟨k, _, rfl⟩
  · have hy_top : pm.2 ≤ L.p.2 := L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le _)
    have hy_bot : (L.q' (Fin.last ℓ)).2 ≤ rm.2 := L.strictAnti_snd.antitone (Fin.le_last _)
    have hx_all : L.p.1 ≤ (L.q' (Fin.last ℓ)).1 := L.q'_fst (Fin.last ℓ) ▸ L.p_fst_lt.le
    have hy_all : (L.q' (Fin.last ℓ)).2 ≤ L.p.2 :=
      L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le _)
    have hsub := L.inter_rect_eq ▸ mem_inter.mpr ⟨huT, (mem_rectFinset_nw hx_all hy_all).mpr
      ⟨hux1, by rw [L.q'_fst (Fin.last ℓ), ← L.q'_fst ⟨m + 1, by omega⟩]; exact hux2,
        hy_bot.trans huy1, huy2.trans hy_top⟩⟩
    simp only [mem_insert, mem_image, mem_univ, true_and] at hsub
    rcases hsub with rfl | ⟨k, rfl⟩
    · exact Or.inl (Prod.ext rfl (le_antisymm huy2 hy_top))
    · have hkm : m ≤ k.1 := not_lt.mp fun hlt ↦ hnotq ⟨k, hlt, rfl⟩
      rcases eq_or_lt_of_le (L.strictAnti_snd.le_iff_ge.mp huy1 : k ≤ ⟨m + 1, by omega⟩)
        with hkeq | hk_lt
      · exact Or.inr (Or.inr (congrArg L.q' hkeq))
      · have : k.1 < m + 1 := by simpa using Fin.lt_def.mp hk_lt
        exact Or.inr (Or.inl (congrArg L.q' (Fin.ext (by dsimp; omega))))
  · exact Or.inl (Prod.ext rfl (le_antisymm huy2
      (L.strictAnti_snd.antitone (Fin.le_def.mpr (by dsimp; omega)))))

/-- Every intermediate node set `subNuTreeVerticalLNodes T L m` (`m ≤ ℓ`) is maximal compatible. -/
theorem isMaximalCompatible_subNuTreeVerticalLNodes {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (T : NuTree ν) {ℓ : ℕ} (L : NuTreeVerticalL T ℓ) :
    ∀ m : ℕ, m ≤ ℓ → IsMaximalCompatible ν (ferrersFinset ν) (subNuTreeVerticalLNodes T L m)
  | 0, _ => (by ext u; simp [subNuTreeVerticalLNodes] :
      subNuTreeVerticalLNodes T L 0 = T.nodes) ▸ T.isMaximal
  | m + 1, hm => by
      let Tm : NuTree ν := ⟨subNuTreeVerticalLNodes T L m,
        isMaximalCompatible_subNuTreeVerticalLNodes T L m (by omega)⟩
      obtain ⟨hpm, hq'm, hrm, hpx, hrx, hry, hrect⟩ :=
        step_rect_verticalL T L (m := m) (by omega)
      rw [subNuTreeVerticalLNodes_succ T L (by omega)]
      exact isMaximalCompatible_rotate_ne Tm
        (p := (L.p.1, (L.q' ⟨m, by omega⟩).2)) (q' := L.q' ⟨m, by omega⟩)
        (r := L.q' ⟨m + 1, by omega⟩) hpm hq'm hrm rfl hpx hrx hry hrect

/-- Stage `m` (`0 ≤ m ≤ ℓ`) of subtracting a vertical $L$-configuration `L` from `T : NuTree ν`. -/
def subNuTreeVerticalLStage {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) (m : ℕ) (hm : m ≤ ℓ) : NuTree ν :=
  ⟨subNuTreeVerticalLNodes T L m, isMaximalCompatible_subNuTreeVerticalLNodes T L m hm⟩

/-- The $\nu$-tree $T - L$ obtained from `T` by rotating down `q' 0, ..., q' (ℓ - 1)` of
`L : NuTreeVerticalL T ℓ` in order. -/
def subNuTreeVerticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) : NuTree ν := subNuTreeVerticalLStage T L ℓ le_rfl

/-- Stage `0` of subtracting a vertical $L$-configuration returns `T`. -/
@[simp] theorem subNuTreeVerticalLStage_zero {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {ℓ : ℕ} (L : NuTreeVerticalL T ℓ) :
    subNuTreeVerticalLStage T L 0 (Nat.zero_le ℓ) = T := by
  ext u; simp [subNuTreeVerticalLStage, subNuTreeVerticalLNodes]

/-- Upward NW-rotation witness inverting one downward step of `subNuTreeVerticalLStage`. -/
theorem upward_nw_of_verticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) {m : ℕ} (hm : m < ℓ) :
    let Tm := subNuTreeVerticalLStage T L m hm.le
    let Tm1 := subNuTreeVerticalLStage T L (m + 1) (Nat.succ_le_of_lt hm)
    let pm : ℕ × ℕ := (L.p.1, (L.q' ⟨m, by omega⟩).2)
    let qsw : ℕ × ℕ := (L.p.1, (L.q' ⟨m + 1, by omega⟩).2)
    let rm : ℕ × ℕ := L.q' ⟨m + 1, by omega⟩
    ∃ (hpm : pm ∈ Tm1.nodes) (hqsw : qsw ∈ Tm1.nodes) (hrm : rm ∈ Tm1.nodes)
      (hpy : qsw.2 < pm.2) (hrx : qsw.1 < rm.1)
      (hrect : Tm1.nodes ∩ rectFinset pm rm ⊆ {pm, qsw, rm}),
      Tm = Tm1.rotateNW hpm hqsw hrm rfl hpy rfl hrx hrect := by
  intro Tm Tm1 pm qsw rm
  obtain ⟨hpm0, hq'm0, hrm0, hpx, hrx0, hry, hrect0⟩ := step_rect_verticalL T L hm
  have hsucc := subNuTreeVerticalLNodes_succ T L hm
  have hpm1 : pm ∈ Tm1.nodes := by
    change pm ∈ subNuTreeVerticalLNodes T L (m + 1); rw [hsucc]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ hpx.ne (congrArg Prod.fst h), hpm0⟩)
  have hqsw1 : qsw ∈ Tm1.nodes := by
    change qsw ∈ subNuTreeVerticalLNodes T L (m + 1); rw [hsucc]; exact mem_insert_self _ _
  have hrm1 : rm ∈ Tm1.nodes := by
    change rm ∈ subNuTreeVerticalLNodes T L (m + 1); rw [hsucc]
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun h ↦ by have : m + 1 = m := congrArg Fin.val (verticalL_q'_inj L h); omega, hrm0⟩)
  have hrx : qsw.1 < rm.1 := by dsimp [qsw, rm]; rw [L.q'_fst]; exact L.p_fst_lt
  have hrect1 : Tm1.nodes ∩ rectFinset pm rm ⊆ {pm, qsw, rm} := fun u hu ↦ by
    rcases mem_inter.mp hu with ⟨hu1, hurect⟩
    change u ∈ subNuTreeVerticalLNodes T L (m + 1) at hu1
    rw [hsucc, mem_insert, mem_erase] at hu1; simp only [mem_insert, mem_singleton]
    rcases hu1 with rfl | ⟨hne_u, huTm⟩
    · exact Or.inr (Or.inl rfl)
    · rcases mem_insert.mp (hrect0 (mem_inter.mpr ⟨huTm, hurect⟩)) with rfl | h
      · exact Or.inl rfl
      · rcases mem_insert.mp h with h | h
        · exact (hne_u h).elim
        · rw [mem_singleton] at h; exact Or.inr (Or.inr h)
  refine ⟨hpm1, hqsw1, hrm1, hry, hrx, hrect1, ?_⟩
  ext u; rw [NuTree.nodes_rotateNW]
  change u ∈ subNuTreeVerticalLNodes T L m ↔
    u ∈ insert (rm.1, pm.2) ((subNuTreeVerticalLNodes T L (m + 1)).erase qsw)
  have hqsw_not : qsw ∉ subNuTreeVerticalLNodes T L m := fun hmem ↦ by
    simp only [subNuTreeVerticalLNodes, mem_union, mem_sdiff, mem_image, mem_filter, mem_univ,
      true_and] at hmem
    rcases hmem with ⟨huT, _⟩ | ⟨k, _, heq⟩
    · exact verticalL_left_notMem L ⟨m, hm⟩ huT
    · have : k.1 + 1 = m + 1 := congrArg Fin.val (L.strictAnti_snd.injective
        (by simpa [qsw] using congrArg Prod.snd heq))
      omega
  rw [show (rm.1, pm.2) = L.q' ⟨m, by omega⟩ from Prod.ext hrx0 rfl, hsucc,
    erase_insert (by rw [mem_erase]; tauto), insert_erase hq'm0]

/-- Upward rotation relation between consecutive stages `m + 1` and `m` of
`subNuTreeVerticalLStage`. -/
theorem rotationStepAt_subNuTreeVerticalLStage {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {ℓ : ℕ} (L : NuTreeVerticalL T ℓ) {m : ℕ} (hm : m < ℓ) :
    NuTreeRotationStepAt
      (subNuTreeVerticalLStage T L (m + 1) (Nat.succ_le_of_lt hm))
      (subNuTreeVerticalLStage T L m hm.le)
      (L.p.1, (L.q' ⟨m + 1, by omega⟩).2) := by
  obtain ⟨hpm, hqsw, hrm, hpy, hrx, hrect, hTm⟩ := upward_nw_of_verticalL T L hm
  exact ⟨_, _, hpm, hqsw, hrm, rfl, hpy, rfl, hrx, hrect, by rw [hTm, NuTree.nodes_rotateNW]⟩

/-- Height vector at stage `m` of `subNuTreeVerticalLStage`. -/
theorem heightVec_subNuTreeVerticalLStage {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) :
    ∀ (m : ℕ) (hm : m ≤ ℓ),
      (subNuTreeVerticalLStage T L m hm).heightVec ⟨(L.q' 0).1 - 1, (verticalL_q'0_pos L).2⟩ =
        (L.q' ⟨m, Nat.lt_succ_of_le hm⟩).2 ∧
      ∀ x : Fin (NuPath.eastCount ν), x.1 + 1 ≠ (L.q' 0).1 →
        (subNuTreeVerticalLStage T L m hm).heightVec x = T.heightVec x
  | 0, _ => by
      rw [subNuTreeVerticalLStage_zero]; refine ⟨?_, fun _ _ ↦ rfl⟩
      rw [T.heightVec_eq_iff]; dsimp only; have hpos := (verticalL_q'0_pos L).1
      exact ⟨(Prod.ext (by omega) rfl :
        ((L.q' 0).1 - 1 + 1, (L.q' ⟨0, Nat.zero_lt_succ ℓ⟩).2) = L.q' 0) ▸ L.q'_mem 0,
        L.p, L.p_mem, L.q'_zero_snd.symm, by have := L.p_fst_lt; omega⟩
  | m + 1, hm => by
      obtain ⟨_, ih_out⟩ := heightVec_subNuTreeVerticalLStage T L m (by omega)
      obtain ⟨hpm, hqsw, hrm, hpy, hrx, hrect, hTm⟩ :=
        upward_nw_of_verticalL T L (m := m) (by omega)
      obtain ⟨hhv1, _, hhv3, _⟩ := (subNuTreeVerticalLStage T L (m + 1) hm).heightVec_rotateNW
        hpm hqsw hrm rfl hpy rfl hrx hrect
      rw [← hTm] at hhv1
      refine ⟨?_, fun x hx ↦ ?_⟩
      · convert hhv3 using 2; exact Fin.ext (by dsimp; rw [L.q'_fst ⟨m + 1, by omega⟩])
      · rw [← hhv1 x (by rw [L.q'_fst]; exact hx), ih_out x hx]

/-- Height vector of `subNuTreeVerticalL T L`: drops column `(L.q' 0).1 - 1` from `(L.q' 0).2` to
`(L.q' (Fin.last ℓ)).2` and leaves every other column unchanged. -/
theorem heightVec_subNuTreeVerticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) :
    (subNuTreeVerticalL T L).heightVec ⟨(L.q' 0).1 - 1, (verticalL_q'0_pos L).2⟩ =
      (L.q' (Fin.last ℓ)).2 ∧
    ∀ x : Fin (NuPath.eastCount ν), x.1 + 1 ≠ (L.q' 0).1 →
      (subNuTreeVerticalL T L).heightVec x = T.heightVec x :=
  heightVec_subNuTreeVerticalLStage T L ℓ le_rfl

/-- Row counts of `subNuTreeVerticalL T L`: row `(L.q' 0).2` decreases by `1`, row
`(L.q' (Fin.last ℓ)).2` increases by `1`, and all intermediate and external rows are unchanged. -/
theorem rowCount_subNuTreeVerticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) {ℓ : ℕ}
    (L : NuTreeVerticalL T ℓ) :
    1 ≤ T.rowCount ⟨(L.q' 0).2, Nat.lt_succ_of_le (T.snd_le (L.q'_mem 0))⟩ ∧
      ∀ y : Fin (n + 1),
        (subNuTreeVerticalL T L).rowCount y =
          if y.1 = (L.q' 0).2 then T.rowCount y - 1
          else if y.1 = (L.q' (Fin.last ℓ)).2 then T.rowCount y + 1 else T.rowCount y := by
  set y0 : Fin (n + 1) := ⟨(L.q' 0).2, Nat.lt_succ_of_le (T.snd_le (L.q'_mem 0))⟩
  have htop_rc : 1 ≤ T.rowCount y0 := by
    have hsub : ({L.p, L.q' 0} : Finset (ℕ × ℕ)) ⊆ T.rowFinset y0 := fun u hu ↦ by
      simp only [mem_insert, mem_singleton] at hu; rw [NuTree.rowFinset_def, mem_filter]
      rcases hu with rfl | rfl <;> [exact ⟨L.p_mem, L.q'_zero_snd.symm⟩; exact ⟨L.q'_mem 0, rfl⟩]
    have hc := card_le_card hsub
    rw [card_pair (fun h ↦ L.p_fst_lt.ne (congrArg Prod.fst h)), T.card_rowFinset] at hc; omega
  suffices ∀ (m : ℕ) (hm : m ≤ ℓ), 1 ≤ m → ∀ y : Fin (n + 1),
      (subNuTreeVerticalLStage T L m hm).rowCount y =
        if y.1 = (L.q' 0).2 then T.rowCount y - 1
        else if y.1 = (L.q' ⟨m, Nat.lt_succ_of_le hm⟩).2 then T.rowCount y + 1
        else T.rowCount y from ⟨htop_rc, this ℓ le_rfl L.pos⟩
  intro m hm hm1; induction m with
  | zero => omega
  | succ m ih =>
    obtain ⟨hpm, hqsw, hrm, hpy, hrx, hrect, hTm⟩ := upward_nw_of_verticalL T L (m := m) (by omega)
    obtain ⟨hrc_pos, hrc_step⟩ := rowCount_rotateNW (subNuTreeVerticalLStage T L (m + 1) hm)
      hpm hqsw hrm rfl hpy rfl hrx hrect
    rw [← hTm] at hrc_step; intro y
    have hstep_y := hrc_step y; dsimp only at hstep_y
    have hlt_step : (L.q' ⟨m + 1, by omega⟩).2 < (L.q' ⟨m, by omega⟩).2 := hpy
    have hq_eq : (L.q' ⟨m + 1, Nat.lt_succ_of_le hm⟩).2 = (L.q' ⟨m + 1, by omega⟩).2 := rfl
    rw [hq_eq]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have h0_eq : (L.q' ⟨0, by omega⟩).2 = (L.q' 0).2 := rfl
      have h1_eq : (L.q' ⟨0 + 1, by omega⟩).2 = (L.q' ⟨1, by omega⟩).2 := rfl
      rw [subNuTreeVerticalLStage_zero, h0_eq, h1_eq] at hstep_y; rw [h0_eq, h1_eq] at hlt_step
      by_cases hy0 : y.1 = (L.q' 0).2
      · rw [ite_eq_right (by omega : y.1 ≠ (L.q' ⟨1, _⟩).2), ite_eq_left hy0] at hstep_y
        have hpos_m1 : 1 ≤ T.rowCount y := (Fin.ext hy0 : y = y0) ▸ htop_rc
        rw [ite_eq_left hy0]; omega
      · rw [ite_eq_right hy0]
        by_cases hy1 : y.1 = (L.q' ⟨1, by omega⟩).2
        · have h1_pos := hrc_pos y hy1
          rw [ite_eq_left hy1] at hstep_y ⊢; omega
        · rw [ite_eq_right hy1, ite_eq_right hy0] at hstep_y; rw [ite_eq_right hy1]
          exact hstep_y.symm
    · have ihm := ih (by omega) hmpos y
      have hlt0m : (L.q' ⟨m, by omega⟩).2 < (L.q' 0).2 :=
        L.strictAnti_snd (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by dsimp; omega)))
      by_cases hy0 : y.1 = (L.q' 0).2
      · rw [ite_eq_left hy0] at ihm ⊢
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hstep_y; omega
      · rw [ite_eq_right hy0] at ihm ⊢
        by_cases hym : y.1 = (L.q' ⟨m, by omega⟩).2
        · rw [ite_eq_left hym] at ihm
          rw [ite_eq_right (by omega), ite_eq_left hym] at hstep_y
          rw [ite_eq_right (by omega)]; omega
        · rw [ite_eq_right hym] at ihm; rw [ite_eq_right hym] at hstep_y
          by_cases hym1 : y.1 = (L.q' ⟨m + 1, by omega⟩).2
          · have h1_pos := hrc_pos y hym1
            rw [ite_eq_left hym1] at hstep_y ⊢; omega
          · rw [ite_eq_right hym1] at hstep_y ⊢; exact hstep_y.symm.trans ihm

end HorizontalAndVerticalL

/-! ### Section 3: Left and Right Intervals and Forward Linearity in `NuTreeTamari` -/

section NuTreeLinearForward

/-- An interval `[x, y]` in `NuTreeTamari ν` is a *left interval* of length `ℓ` if `1 ≤ ℓ` and
`y.tree` is obtained from `x.tree` by applying `ℓ` consecutive rotations from left to right at the
first `ℓ` nodes of a consecutive sequence `q 0, ..., q ℓ` in the same row of `x.tree`. -/
def IsNuTreeLeftInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuTreeTamari ν) (ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ ∃ (q : Fin (ℓ + 1) → ℕ × ℕ) (Tseq : Fin (ℓ + 1) → NuTree ν),
    (∀ k, q k ∈ x.tree.nodes) ∧ (∀ k, (q k).2 = (q 0).2) ∧
    StrictMono (fun k : Fin (ℓ + 1) ↦ (q k).1) ∧
    (∀ u ∈ x.tree.nodes, u.2 = (q 0).2 → (q 0).1 ≤ u.1 → u.1 ≤ (q (Fin.last ℓ)).1 →
      u ∈ Finset.univ.image q) ∧
    Tseq 0 = x.tree ∧ Tseq (Fin.last ℓ) = y.tree ∧
    ∀ m : Fin ℓ, NuTreeRotationStepAt (Tseq m.castSucc) (Tseq m.succ) (q m.castSucc)

/-- An interval `[x, y]` in `NuTreeTamari ν` is a *right interval* of length `ℓ` if `1 ≤ ℓ` and
`y.tree` is obtained from `x.tree` by applying `ℓ` consecutive rotations from bottom to top at the
first `ℓ` nodes of a consecutive sequence `q 0, ..., q ℓ` in the same column of `x.tree`. -/
def IsNuTreeRightInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuTreeTamari ν) (ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ ∃ (q : Fin (ℓ + 1) → ℕ × ℕ) (Tseq : Fin (ℓ + 1) → NuTree ν),
    (∀ k, q k ∈ x.tree.nodes) ∧ (∀ k, (q k).1 = (q 0).1) ∧
    StrictMono (fun k : Fin (ℓ + 1) ↦ (q k).2) ∧
    (∀ u ∈ x.tree.nodes, u.1 = (q 0).1 → (q 0).2 ≤ u.2 → u.2 ≤ (q (Fin.last ℓ)).2 →
      u ∈ Finset.univ.image q) ∧
    Tseq 0 = x.tree ∧ Tseq (Fin.last ℓ) = y.tree ∧
    ∀ m : Fin ℓ, NuTreeRotationStepAt (Tseq m.castSucc) (Tseq m.succ) (q m.castSucc)

/-- `[x, y]` is a left interval of length `ℓ` in `NuTreeTamari ν` iff `y.tree` is obtained from
`x.tree` by adding a horizontal $L$-configuration `NuTreeHorizontalL x.tree ℓ`. -/
theorem isNuTreeLeftInterval_iff_horizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (x y : NuTreeTamari ν) (ℓ : ℕ) :
    IsNuTreeLeftInterval x y ℓ ↔
      ∃ L : NuTreeHorizontalL x.tree ℓ, y.tree = addNuTreeHorizontalL x.tree L := by
  constructor
  · rintro ⟨hℓ, q, Tseq, hq_mem, hq_snd, hq_mono, hq_consec, hT0, hTl, hsteps⟩
    have hstep0 : NuTreeRotationStepAt x.tree (Tseq ⟨1, by omega⟩) (q 0) := by
      simpa [Fin.castSucc, Fin.succ, hT0] using hsteps ⟨0, hℓ⟩
    rcases hstep0 with ⟨p, r₀, hp, _, hr₀, hpx, hpy, hr₀y, hr₀x, hrect₀, _⟩
    have hx_le : p.1 ≤ (q (Fin.last ℓ)).1 := hpx.trans_le (hq_mono.monotone (Fin.zero_le _))
    have hy_le : (q (Fin.last ℓ)).2 ≤ p.2 := (hq_snd _).trans_le hpy.le
    have hrect_L : x.tree.nodes ∩ rectFinset p (q (Fin.last ℓ)) =
        insert p (Finset.univ.image q) := by
      refine Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rcases mem_inter.mp hu with ⟨huT, hur⟩
        rcases (mem_rectFinset_nw hx_le hy_le).mp hur with ⟨hux1, hux2, huy1, huy2⟩
        rw [hq_snd (Fin.last ℓ)] at huy1
        by_cases huy : u.2 = (q 0).2
        · exact mem_insert_of_mem (hq_consec u huT huy (hpx ▸ hux1) hux2)
        · by_cases hux : u.1 = (q 0).1
          · have hm := hrect₀ (mem_inter.mpr ⟨huT,
              (mem_rectFinset_nw (by omega) (by omega)).mpr ⟨by omega, by omega, by omega, huy2⟩⟩)
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> [exact mem_insert_self _ _; omega; omega]
          · have hfer := (Combinatorics.mem_ferrersFinset.mp
              (x.tree.mem_ferrersFinset (hq_mem (Fin.last ℓ)))).mono_left hux2
            rw [hq_snd (Fin.last ℓ)] at hfer
            exact (incompatible_of_lt x.tree (hq_mem 0) huT (by omega) (by omega)
              ((isFerrersPoint_iff _ _).mpr ⟨(isFerrersPoint_iff _ _).mp hfer |>.1,
                (isFerrersPoint_iff _ _).mp hfer |>.2⟩)).elim
      · simp only [mem_insert, mem_image, mem_univ, true_and] at hu
        rcases hu with rfl | ⟨k, rfl⟩
        · exact mem_inter.mpr ⟨hp, left_mem_rectFinset _ _⟩
        · exact mem_inter.mpr ⟨hq_mem k, (mem_rectFinset_nw hx_le hy_le).mpr
            ⟨hpx.trans_le (hq_mono.monotone (Fin.zero_le k)),
              hq_mono.monotone (Fin.le_last k), (hq_snd _).trans_le (hq_snd k).symm.le,
              (hq_snd k).trans_le hpy.le⟩⟩
    let L : NuTreeHorizontalL x.tree ℓ :=
      { pos := hℓ, p := p, q := q, p_mem := hp, q_mem := hq_mem, p_fst := hpx,
        q_snd := hq_snd, lt_p_snd := hpy, strictMono_fst := hq_mono, inter_rect_eq := hrect_L }
    have hstage : ∀ (m : ℕ) (hm : m ≤ ℓ),
        Tseq ⟨m, Nat.lt_succ_of_le hm⟩ = addNuTreeHorizontalLStage x.tree L m hm := by
      intro m hm; induction m with
      | zero => simpa using hT0
      | succ m ih =>
        let mf : Fin ℓ := ⟨m, by omega⟩
        have hc : mf.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
        have hs : mf.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext rfl
        have hs1 : NuTreeRotationStepAt (addNuTreeHorizontalLStage x.tree L m (by omega))
            (Tseq ⟨m + 1, Nat.lt_succ_of_le hm⟩) (q mf.castSucc) := by
          have h := hsteps mf; rwa [hc, hs, ih (by omega)] at h
        exact nuTreeRotationStepAt_unique_target hs1
          (rotationStepAt_addNuTreeHorizontalLStage x.tree L (m := m) (by omega))
    exact ⟨L, hTl.symm.trans (hstage ℓ le_rfl)⟩
  · rintro ⟨L, hy⟩
    refine ⟨L.pos, L.q, fun k ↦ addNuTreeHorizontalLStage x.tree L k.1 (Nat.le_of_lt_succ k.isLt),
      L.q_mem, L.q_snd, L.strictMono_fst, fun u huT huy hux1 hux2 ↦ ?_,
      addNuTreeHorizontalLStage_zero x.tree L, hy.symm, fun m ↦
      rotationStepAt_addNuTreeHorizontalLStage x.tree L m.isLt⟩
    have hmem := L.inter_rect_eq ▸ mem_inter.mpr ⟨huT,
      (mem_rectFinset_nw (L.p_fst.trans_le (L.strictMono_fst.monotone (Fin.zero_le _)))
        ((L.q_snd _).trans_le L.lt_p_snd.le)).mpr
        ⟨L.p_fst ▸ hux1, hux2, (L.q_snd _).trans_le huy.symm.le, huy.trans_le L.lt_p_snd.le⟩⟩
    exact (mem_insert.mp hmem).resolve_left fun hup ↦
      L.lt_p_snd.ne (huy.symm.trans (congrArg Prod.snd hup))

/-- `[x, y]` is a right interval of length `ℓ` in `NuTreeTamari ν` iff `x.tree` is obtained from
`y.tree` by subtracting a vertical $L$-configuration `NuTreeVerticalL y.tree ℓ`. -/
theorem isNuTreeRightInterval_iff_verticalL {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (x y : NuTreeTamari ν) (ℓ : ℕ) :
    IsNuTreeRightInterval x y ℓ ↔
      ∃ L : NuTreeVerticalL y.tree ℓ, x.tree = subNuTreeVerticalL y.tree L := by
  constructor
  · rintro ⟨hℓ, q, Tseq, hq_mem, hq_fst, hq_mono, hq_consec, hT0, hTl, hsteps⟩
    have hstep0 : NuTreeRotationStepAt x.tree (Tseq ⟨1, by omega⟩) (q 0) := by
      simpa [Fin.castSucc, Fin.succ, hT0] using hsteps ⟨0, hℓ⟩
    rcases hstep0 with ⟨p₀, r₀, hp₀, _, hr₀, hp₀x, hp₀y, hr₀y, hr₀x, hrect₀, _⟩
    have hq_inj : Function.Injective q := fun _ _ h ↦ hq_mono.injective (congrArg Prod.snd h)
    have hx_all : (q (Fin.last ℓ)).1 ≤ r₀.1 := (hq_fst _).trans_le hr₀x.le
    have hy_all : r₀.2 ≤ (q (Fin.last ℓ)).2 := hr₀y.trans_le (hq_mono.monotone (Fin.zero_le _))
    have hrect_x : x.tree.nodes ∩ rectFinset (q (Fin.last ℓ)) r₀ =
        insert r₀ (Finset.univ.image q) := by
      refine Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rcases mem_inter.mp hu with ⟨huT, hur⟩
        rcases (mem_rectFinset_nw hx_all hy_all).mp hur with ⟨hux1, hux2, huy1, huy2⟩
        rw [hq_fst] at hux1; rw [hr₀y] at huy1
        by_cases hux : u.1 = (q 0).1
        · exact mem_insert_of_mem (hq_consec u huT hux huy1 huy2)
        · by_cases huy : u.2 = (q 0).2
          · have hm := hrect₀ (mem_inter.mpr ⟨huT,
              (mem_rectFinset_nw (by omega) (by omega)).mpr ⟨by omega, hux2, by omega, by omega⟩⟩)
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> [omega; omega; exact mem_insert_self _ _]
          · have hfer := (Combinatorics.mem_ferrersFinset.mp
              (x.tree.mem_ferrersFinset hr₀)).mono_left hux2
            rw [hr₀y] at hfer
            exact (incompatible_of_lt x.tree (hq_mem 0) huT (by omega) (by omega) hfer).elim
      · simp only [mem_insert, mem_image, mem_univ, true_and] at hu
        rcases hu with rfl | ⟨k, rfl⟩
        · exact mem_inter.mpr ⟨hr₀, right_mem_rectFinset _ _⟩
        · exact mem_inter.mpr ⟨hq_mem k, (mem_rectFinset_nw hx_all hy_all).mpr
            ⟨(hq_fst _).trans_le (hq_fst k).symm.le, (hq_fst k).trans_le hr₀x.le,
              hr₀y.trans_le (hq_mono.monotone (Fin.zero_le k)), hq_mono.monotone (Fin.le_last k)⟩⟩
    have hTseq_nodes : ∀ (m : ℕ) (hm : m ≤ ℓ), (Tseq ⟨m, Nat.lt_succ_of_le hm⟩).nodes =
        (x.tree.nodes \ ((Finset.univ.filter fun k : Fin (ℓ + 1) ↦ k.1 < m).image q)) ∪
          ((Finset.univ.filter fun k : Fin ℓ ↦ k.1 < m).image fun k ↦ (r₀.1, (q k.succ).2)) := by
      intro m hm; induction m with
      | zero => simp [hT0]
      | succ m ih =>
        have ihm := ih (by omega)
        let Tm := Tseq ⟨m, by omega⟩; let pm := q ⟨m + 1, Nat.lt_succ_of_le hm⟩
        let qm := q ⟨m, by omega⟩; let rm : ℕ × ℕ := (r₀.1, qm.2)
        have hnot_in : ∀ (idx : Fin (ℓ + 1)), m ≤ idx.1 → q idx ∈ Tm.nodes := fun idx hidx ↦ by
          rw [ihm]; refine mem_union_left _ (mem_sdiff.mpr ⟨hq_mem _, fun hmem ↦ ?_⟩)
          rcases mem_image.mp hmem with ⟨(k : Fin (ℓ + 1)), hk, hqk⟩
          rw [hq_inj hqk] at hk; exact absurd (mem_filter.mp hk).2 (by omega)
        have hpm : pm ∈ Tm.nodes := hnot_in ⟨m + 1, Nat.lt_succ_of_le hm⟩ (by dsimp; omega)
        have hqm : qm ∈ Tm.nodes := hnot_in ⟨m, by omega⟩ (by dsimp; omega)
        have hrm : rm ∈ Tm.nodes := by
          rw [ihm, mem_union]; rcases Nat.eq_zero_or_pos m with rfl | _
          · exact Or.inl (mem_sdiff.mpr ⟨(Prod.ext rfl hr₀y.symm : rm = r₀) ▸ hr₀, by simp⟩)
          · exact Or.inr (mem_image.mpr ⟨⟨m - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
              dsimp; omega⟩, Prod.ext rfl (congrArg (fun idx ↦ (q idx).2)
              (Fin.ext (by dsimp; omega)))⟩)
        have hpx_m : pm.1 = qm.1 := (hq_fst _).trans (hq_fst _).symm
        have hpy_m : qm.2 < pm.2 := hq_mono (Fin.lt_def.mpr (by dsimp; omega))
        have hrx_m : qm.1 < rm.1 := (hq_fst _).trans_lt hr₀x
        have hrect_m : Tm.nodes ∩ rectFinset pm rm ⊆ {pm, qm, rm} := fun u hu ↦ by
          rcases mem_inter.mp hu with ⟨huTm, hur⟩
          rcases (mem_rectFinset_nw (hpx_m.trans_le hrx_m.le) hpy_m.le).mp hur with
            ⟨hux1, hux2, huy1, huy2⟩
          simp only [mem_insert, mem_singleton]
          rw [ihm, mem_union, mem_sdiff, mem_image, mem_image] at huTm
          rcases huTm with ⟨huT, hnotq⟩ | ⟨k, hk_f, rfl⟩
          · have hsub := hrect_x ▸ mem_inter.mpr ⟨huT, (mem_rectFinset_nw hx_all hy_all).mpr
              ⟨(hq_fst _).trans_le ((hq_fst _).symm.trans_le hux1), hux2,
                (hr₀y.trans_le (hq_mono.monotone (Fin.zero_le _))).trans huy1,
                huy2.trans (hq_mono.monotone (Fin.le_last _))⟩⟩
            simp only [mem_insert, mem_image, mem_univ, true_and] at hsub
            rcases hsub with rfl | ⟨k, rfl⟩
            · exact Or.inr (Or.inr (Prod.ext rfl (hr₀y.trans
                (le_antisymm (hr₀y ▸ huy1) (hq_mono.monotone (Fin.zero_le _))).symm)))
            · have hkm : m ≤ k.1 :=
                not_lt.mp fun hlt ↦ hnotq ⟨k, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
              rcases eq_or_lt_of_le (hq_mono.le_iff_le.mp huy2 : k ≤ ⟨m + 1, Nat.lt_succ_of_le hm⟩)
                with rfl | hk_lt
              · exact Or.inl rfl
              · have : k.1 < m + 1 := by simpa using Fin.lt_def.mp hk_lt
                exact Or.inr (Or.inl (congrArg q (Fin.ext (by dsimp; omega))))
          · have hk_lt : k.1 < m := (mem_filter.mp hk_f).2
            exact Or.inr (Or.inr (Prod.ext rfl (le_antisymm (hq_mono.monotone
              (Fin.le_def.mpr (by dsimp; omega))) huy1)))
        have hs1 : NuTreeRotationStepAt Tm (Tseq ⟨m + 1, Nat.lt_succ_of_le hm⟩) qm := by
          let mf : Fin ℓ := ⟨m, by omega⟩
          have hc : mf.castSucc = ⟨m, by omega⟩ := rfl
          have hs : mf.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
          have h := hsteps mf; rwa [hc, hs] at h
        have hs2 : NuTreeRotationStepAt Tm
            (Tm.rotateNW hpm hqm hrm hpx_m hpy_m rfl hrx_m hrect_m) qm :=
          ⟨pm, rm, hpm, hqm, hrm, hpx_m, hpy_m, rfl, hrx_m, hrect_m,
            NuTree.nodes_rotateNW _ _ _ _ _ _ _ _ _⟩
        rw [nuTreeRotationStepAt_unique_target hs1 hs2, NuTree.nodes_rotateNW, ihm]
        exact (addSub_nodes_succ x.tree.nodes q (fun k ↦ (r₀.1, (q k.succ).2))
          (fun _ ⟨j, hj⟩ ↦ hr₀x.ne' ((hq_fst j) ▸ (congrArg Prod.fst hj).symm))
          (by omega : m < ℓ)).symm
    have hy_nodes : y.tree.nodes =
        (x.tree.nodes \ ((Finset.univ.filter fun k : Fin (ℓ + 1) ↦ k.1 < ℓ).image q)) ∪
          (Finset.univ.image fun k : Fin ℓ ↦ (r₀.1, (q k.succ).2)) := by
      have h := hTl.symm ▸ hTseq_nodes ℓ le_rfl; convert h using 2; ext k; simp
    let q' : Fin (ℓ + 1) → ℕ × ℕ := fun j ↦ (r₀.1, (q j.rev).2)
    have hq'_last : q' (Fin.last ℓ) = r₀ := by
      dsimp [q']; rw [Fin.rev_last]; exact Prod.ext rfl hr₀y.symm
    have hp_mem_y : q (Fin.last ℓ) ∈ y.tree.nodes := by
      rw [hy_nodes]; refine mem_union_left _ (mem_sdiff.mpr ⟨hq_mem _, fun hmem ↦ ?_⟩)
      rcases mem_image.mp hmem with ⟨(k : Fin (ℓ + 1)), hk, hqk⟩
      rw [hq_inj hqk] at hk; exact absurd (mem_filter.mp hk).2 (by simp)
    have hq'_mem_y : ∀ j : Fin (ℓ + 1), q' j ∈ y.tree.nodes := fun j ↦ by
      rw [hy_nodes, mem_union]
      rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hj_lt
      · rw [hq'_last]; exact Or.inl (mem_sdiff.mpr ⟨hr₀, fun hmem ↦ by
          rcases mem_image.mp hmem with ⟨k, _, hqk⟩
          have := congrArg Prod.fst hqk; rw [hq_fst] at this; exact hr₀x.ne this⟩)
      · exact Or.inr (mem_image.mpr ⟨⟨ℓ - 1 - j.1, by omega⟩, mem_univ _,
          Prod.ext rfl (congrArg (fun idx ↦ (q idx).2) (Fin.ext (by dsimp [Fin.rev]; omega)))⟩)
    have hrect_L : y.tree.nodes ∩ rectFinset (q (Fin.last ℓ)) (q' (Fin.last ℓ)) =
        insert (q (Fin.last ℓ)) (Finset.univ.image q') := by
      rw [hq'_last]; refine Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rcases mem_inter.mp hu with ⟨huY, hurect⟩
        rw [hy_nodes, mem_union, mem_sdiff] at huY
        simp only [mem_insert, mem_image, mem_univ, true_and]
        rcases huY with ⟨huX, hnotq⟩ | hu_img
        · have hx_in := hrect_x ▸ mem_inter.mpr ⟨huX, hurect⟩
          simp only [mem_insert, mem_image, mem_univ, true_and] at hx_in
          rcases hx_in with rfl | ⟨k, rfl⟩
          · exact Or.inr ⟨Fin.last ℓ, hq'_last⟩
          · rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hk_lt
            · exact Or.inl rfl
            · exact (hnotq (mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk_lt⟩, rfl⟩)).elim
        · rcases mem_image.mp hu_img with ⟨k, _, rfl⟩
          exact Or.inr ⟨k.succ.rev, by dsimp [q']; rw [Fin.rev_rev]⟩
      · simp only [mem_insert, mem_image, mem_univ, true_and] at hu
        rcases hu with rfl | ⟨j, rfl⟩
        · exact mem_inter.mpr ⟨hp_mem_y, left_mem_rectFinset _ _⟩
        · exact mem_inter.mpr ⟨hq'_mem_y j, (mem_rectFinset_nw hx_all hy_all).mpr
            ⟨hx_all, le_rfl, hr₀y.trans_le (hq_mono.monotone (Fin.zero_le j.rev)),
              hq_mono.monotone (Fin.le_last j.rev)⟩⟩
    let L : NuTreeVerticalL y.tree ℓ :=
      { pos := hℓ, p := q (Fin.last ℓ), q' := q', p_mem := hp_mem_y, q'_mem := hq'_mem_y,
        q'_zero_snd := by dsimp [q']; rw [Fin.rev_zero], q'_fst := fun _ ↦ rfl,
        p_fst_lt := (hq_fst _).trans_lt hr₀x,
        strictAnti_snd := fun _ _ hij ↦ hq_mono (Fin.rev_lt_rev.mpr hij),
        rect_subset := rectFinset_subset_ferrersFinset_of_mem y.tree hp_mem_y
          (hq'_mem_y (Fin.last ℓ)) ((hq_fst _).trans_le hr₀x.le)
          (by rw [hq'_last, hr₀y]; exact hq_mono.monotone (Fin.zero_le _)),
        inter_rect_eq := hrect_L }
    refine ⟨L, NuTree.ext ?_⟩; change x.tree.nodes = subNuTreeVerticalLNodes y.tree L ℓ
    ext u; simp only [subNuTreeVerticalLNodes, hy_nodes, mem_union, mem_sdiff, mem_image,
      mem_filter, mem_univ, true_and]
    constructor
    · intro huX
      by_cases hq_in : ∃ k : Fin (ℓ + 1), k.1 < ℓ ∧ q k = u
      · rcases hq_in with ⟨k, hk, rfl⟩
        exact Or.inr ⟨⟨ℓ - 1 - k.1, by omega⟩, by dsimp; omega, Prod.ext
          ((hq_fst (Fin.last ℓ)).trans (hq_fst k).symm)
          (by dsimp [L, q']; congr 2; exact Fin.ext (by dsimp [Fin.rev]; omega))⟩
      · refine Or.inl ⟨Or.inl ⟨huX, hq_in⟩, fun ⟨j, hj, hju⟩ ↦ ?_⟩
        dsimp only [L, q'] at hju; subst hju
        have hlt_y : (q 0).2 < (q j.rev).2 :=
          hq_mono (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by dsimp [Fin.rev]; omega)))
        have hmem := hrect_x ▸ mem_inter.mpr ⟨huX, (mem_rectFinset_nw hx_all hy_all).mpr
          ⟨hx_all, le_rfl, hr₀y.trans_le hlt_y.le, hq_mono.monotone (Fin.le_last _)⟩⟩
        simp only [mem_insert, mem_image, mem_univ, true_and] at hmem
        rcases hmem with heq | ⟨k, heq⟩
        · have := congrArg Prod.snd heq; omega
        · have := congrArg Prod.fst heq; rw [hq_fst] at this; omega
    · rintro (⟨⟨huX, _⟩ | ⟨k, _, rfl⟩, hnotq'⟩ | ⟨k, _, rfl⟩)
      · exact huX
      · exact (hnotq' ⟨k.succ.rev, by dsimp [Fin.rev]; omega,
          by dsimp [L, q']; rw [Fin.rev_rev]⟩).elim
      · convert hq_mem k.succ.rev using 1
        exact Prod.ext
          (by dsimp [L, q']; exact (hq_fst (Fin.last ℓ)).trans (hq_fst k.succ.rev).symm) rfl
  · rintro ⟨L, hx⟩
    let q : Fin (ℓ + 1) → ℕ × ℕ := fun k ↦ (L.p.1, (L.q' k.rev).2)
    let Tseq : Fin (ℓ + 1) → NuTree ν :=
      fun k ↦ subNuTreeVerticalLStage y.tree L (ℓ - k.1) (by omega)
    have hq_mem : ∀ k, q k ∈ x.tree.nodes := fun k ↦ by
      rw [hx]; change q k ∈ subNuTreeVerticalLNodes y.tree L ℓ
      simp only [subNuTreeVerticalLNodes, mem_union, mem_sdiff, mem_image, mem_filter, mem_univ,
        true_and]
      rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hk_lt
      · have hqlast : q (Fin.last ℓ) = L.p :=
          Prod.ext rfl (by dsimp [q]; rw [Fin.rev_last]; exact L.q'_zero_snd)
        rw [hqlast]; refine Or.inl ⟨L.p_mem, fun ⟨j, _, hjp⟩ ↦ ?_⟩
        have := congrArg Prod.fst hjp; rw [L.q'_fst] at this; exact L.p_fst_lt.ne' this
      · have : k.1 < ℓ := hk_lt
        exact Or.inr ⟨⟨ℓ - 1 - k.1, by omega⟩, by dsimp; omega,
          Prod.ext rfl (congrArg (fun idx ↦ (L.q' idx).2) (Fin.ext (by dsimp [Fin.rev]; omega)))⟩
    refine ⟨L.pos, q, Tseq, hq_mem, fun _ ↦ rfl,
      fun _ _ hij ↦ L.strictAnti_snd (Fin.rev_lt_rev.mpr hij),
      fun u huX hux huy1 huy2 ↦ ?_, by dsimp [Tseq]; exact hx.symm,
      by dsimp [Tseq]; simp [subNuTreeVerticalLStage_zero], fun m ↦ ?_⟩
    · rw [hx] at huX; change u ∈ subNuTreeVerticalLNodes y.tree L ℓ at huX
      simp only [subNuTreeVerticalLNodes, mem_union, mem_sdiff, mem_image, mem_filter, mem_univ,
        true_and] at huX
      rcases huX with ⟨huY, _⟩ | ⟨j, _, rfl⟩
      · have hx_le : L.p.1 ≤ (L.q' (Fin.last ℓ)).1 := L.q'_fst _ ▸ L.p_fst_lt.le
        have hy_le : (L.q' (Fin.last ℓ)).2 ≤ L.p.2 :=
          L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le _)
        have hmem := L.inter_rect_eq ▸ mem_inter.mpr ⟨huY, (mem_rectFinset_nw hx_le hy_le).mpr
          ⟨hux.symm.le, hux.trans_le hx_le, by dsimp [q] at huy1; simpa using huy1,
            by dsimp [q] at huy2; rw [Fin.rev_last, L.q'_zero_snd] at huy2; exact huy2⟩⟩
        rcases mem_insert.mp hmem with rfl | hj
        · exact mem_image.mpr ⟨Fin.last ℓ, mem_univ _,
            by dsimp [q]; rw [Fin.rev_last]; exact Prod.ext rfl L.q'_zero_snd⟩
        · rcases mem_image.mp hj with ⟨j, _, rfl⟩
          dsimp only [q] at hux; rw [L.q'_fst] at hux; exact (L.p_fst_lt.ne' hux).elim
      · exact mem_image.mpr ⟨j.succ.rev, mem_univ _, by dsimp [q]; rw [Fin.rev_rev]⟩
    · let m' : ℕ := ℓ - 1 - m.1; have hm' : m' < ℓ := by omega
      have hs := rotationStepAt_subNuTreeVerticalLStage y.tree L hm'
      have h1 : Tseq m.castSucc = subNuTreeVerticalLStage y.tree L (m' + 1) (by omega) := by
        dsimp only [Tseq]; congr 1; dsimp [m']; omega
      have h2 : Tseq m.succ = subNuTreeVerticalLStage y.tree L m' hm'.le := by
        dsimp only [Tseq]; congr 1; dsimp [m']; omega
      have h3 : q m.castSucc = (L.p.1, (L.q' ⟨m' + 1, by omega⟩).2) :=
        Prod.ext rfl (congrArg (fun idx ↦ (L.q' idx).2) (Fin.ext (by dsimp [Fin.rev, m']; omega)))
      rwa [h1, h2, h3]

/-- Disjointness of left and right intervals of length `ℓ ≥ 2` in `NuTreeTamari ν`. -/
theorem not_isNuTreeLeftInterval_and_isNuTreeRightInterval {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {x y : NuTreeTamari ν} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ¬ (IsNuTreeLeftInterval x y ℓ ∧ IsNuTreeRightInterval x y ℓ) := by
  rintro ⟨hL, hR⟩
  obtain ⟨Lh, hy⟩ := (isNuTreeLeftInterval_iff_horizontalL x y ℓ).mp hL
  obtain ⟨Lv, hx⟩ := (isNuTreeRightInterval_iff_verticalL x y ℓ).mp hR
  let yb : Fin (n + 1) := ⟨(Lh.q 0).2, Nat.lt_succ_of_le (x.tree.snd_le (Lh.q_mem 0))⟩
  obtain ⟨hge, hrcL⟩ := rowCount_addNuTreeHorizontalL x.tree Lh
  have hrcL_yb := hrcL yb; rw [← hy, ite_eq_left rfl] at hrcL_yb
  obtain ⟨hrcLv, hrcR⟩ := rowCount_subNuTreeVerticalL y.tree Lv
  have hrcR_yb := hrcR yb; rw [← hx] at hrcR_yb
  have hlt : (Lv.q' (Fin.last ℓ)).2 < (Lv.q' 0).2 :=
    Lv.strictAnti_snd (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by dsimp; omega)))
  by_cases h1 : yb.1 = (Lv.q' 0).2
  · rw [ite_eq_left h1] at hrcR_yb
    have hyb_eq : yb = ⟨(Lv.q' 0).2, Nat.lt_succ_of_le (y.tree.snd_le (Lv.q'_mem 0))⟩ := Fin.ext h1
    rw [← hyb_eq] at hrcLv; dsimp only [yb] at hge hrcL_yb hrcLv hrcR_yb; omega
  · rw [ite_eq_right h1] at hrcR_yb; dsimp only [yb] at hge hrcL_yb hrcR_yb
    split_ifs at hrcR_yb <;> omega

private lemma leftColOfHeightVec_mono {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {h₁ h₂ : Fin (NuPath.eastCount ν) → ℕ} (hle : h₁ ≤ h₂) (y : Fin (n + 1)) :
    leftColOfHeightVec ν h₁ y ≤ leftColOfHeightVec ν h₂ y := by
  obtain ⟨hbd, hcond⟩ := leftColOfHeightVec_spec ν h₁ y
  exact le_leftColOfHeightVec ν h₂ y hbd
    (hcond.imp id fun ⟨x', hx', hyx'⟩ ↦ ⟨x', hx', hyx'.trans_le (hle x')⟩)

private lemma isLinearInterval_of_strictMono_Icc {α : Type*} [PartialOrder α] {a b : α} {ℓ : ℕ}
    (f : Fin (ℓ + 1) → α) (hf0 : f 0 = a) (hfl : f (Fin.last ℓ) = b) (hmono : StrictMono f)
    (hsurj : ∀ z, a ≤ z → z ≤ b → ∃ k, f k = z) : Order.IsLinearInterval a b ℓ := by
  have hab : a ≤ b := hf0 ▸ hfl ▸ hmono.monotone (Fin.zero_le (Fin.last ℓ))
  have hset : Set.Icc a b = Set.range f := by
    ext z; simp only [Set.mem_Icc, Set.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ hsurj z h1 h2, fun ⟨k, hk⟩ ↦
      ⟨hf0 ▸ hk ▸ hmono.monotone (Fin.zero_le k), hfl ▸ hk ▸ hmono.monotone (Fin.le_last k)⟩⟩
  refine ⟨hab, ?_, ?_⟩
  · rw [hset]; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact (le_total i j).imp (fun h ↦ hmono.monotone h) (fun h ↦ hmono.monotone h)
  · rw [hset, Nat.card_range_of_injective hmono.injective, Nat.card_fin]

/-- Every left interval of length `ℓ` in `NuTreeTamari ν` is a linear interval of length `ℓ`. -/
theorem IsNuTreeLeftInterval.isLinearInterval {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {x y : NuTreeTamari ν} {ℓ : ℕ} (h : IsNuTreeLeftInterval x y ℓ) :
    Order.IsLinearInterval x y ℓ := by
  obtain ⟨L, hy⟩ := (isNuTreeLeftInterval_iff_horizontalL x y ℓ).mp h
  let stage : Fin (ℓ + 1) → NuTreeTamari ν :=
    fun m ↦ ⟨addNuTreeHorizontalLStage x.tree L m.1 (Nat.le_of_lt_succ m.isLt)⟩
  let col : Fin ℓ → Fin (NuPath.eastCount ν) :=
    fun k ↦ ⟨(L.q k.succ).1 - 1, (horizontalL_q_pos L k).2⟩
  have hcol_fst : ∀ k : Fin ℓ, (col k).1 + 1 = (L.q k.succ).1 := fun k ↦ by
    have := (horizontalL_q_pos L k).1; dsimp [col]; omega
  have hmono : StrictMono stage := fun i j hij ↦ by
    obtain ⟨hi1, hi2, hi3⟩ :=
      heightVec_addNuTreeHorizontalLStage x.tree L i.1 (Nat.le_of_lt_succ i.isLt)
    obtain ⟨hj1, hj2, hj3⟩ :=
      heightVec_addNuTreeHorizontalLStage x.tree L j.1 (Nat.le_of_lt_succ j.isLt)
    have hle : (stage i).tree.heightVec ≤ (stage j).tree.heightVec := fun x' ↦ by
      by_cases hex : ∃ k : Fin ℓ, x'.1 + 1 = (L.q k.succ).1
      · rcases hex with ⟨k, hk⟩
        rw [show x' = col k from Fin.ext (by have := hcol_fst k; omega)]; dsimp only [stage]
        by_cases hki : k.1 < i.1
        · rw [hi1 k hki, hj1 k (hki.trans hij)]
        · rw [hi2 k (not_lt.mp hki)]
          by_cases hkj : k.1 < j.1
          · rw [hj1 k hkj]; exact L.lt_p_snd.le
          · rw [hj2 k (not_lt.mp hkj)]
      · push Not at hex; dsimp only [stage]; rw [hi3 x' hex, hj3 x' hex]
    refine lt_of_le_of_ne
      (NuTreeTamari.le_iff.mpr ((NuTree.tamariLE_iff_heightVec_le _ _).mpr hle)) fun heq ↦ ?_
    let ki : Fin ℓ := ⟨i.1, lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
    have hv := congrArg (fun w : NuTreeTamari ν ↦ w.tree.heightVec (col ki)) heq
    dsimp only [stage] at hv; rw [hi2 ki le_rfl, hj1 ki hij] at hv; exact L.lt_p_snd.ne hv
  refine isLinearInterval_of_strictMono_Icc stage
    (NuTreeTamari.ext (addNuTreeHorizontalLStage_zero x.tree L))
    (NuTreeTamari.ext hy.symm) hmono fun z hxz hzy ↦ ?_
  have hxz_hv := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hxz)
  have hzy_hv := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hzy)
  obtain ⟨hy1, hy_out⟩ := heightVec_addNuTreeHorizontalL x.tree L
  obtain ⟨_, hx2, _⟩ := heightVec_addNuTreeHorizontalLStage x.tree L 0 (Nat.zero_le ℓ)
  rw [addNuTreeHorizontalLStage_zero] at hx2; rw [← hy] at hy1 hy_out
  have hval_two : ∀ k : Fin ℓ,
      z.tree.heightVec (col k) = (L.q 0).2 ∨ z.tree.heightVec (col k) = L.p.2 := fun k ↦ by
    have hlo : (L.q 0).2 ≤ z.tree.heightVec (col k) := hx2 k (Nat.zero_le _) ▸ hxz_hv (col k)
    have hhi : z.tree.heightVec (col k) ≤ L.p.2 := hy1 k ▸ hzy_hv (col k)
    by_contra hneither; push Not at hneither
    set hval := z.tree.heightVec (col k)
    let hf : Fin (n + 1) := ⟨hval, Nat.lt_succ_of_le (z.tree.heightVec_le (col k))⟩
    have hzl_lt : z.tree.leftmostCol hf < (L.q k.succ).1 :=
      (hcol_fst k) ▸ z.tree.leftmostCol_heightVec_lt (col k)
    have hxl_le_zl : x.tree.leftmostCol hf ≤ z.tree.leftmostCol hf := by
      rw [x.tree.leftmostCol_eq_leftColOfHeightVec, z.tree.leftmostCol_eq_leftColOfHeightVec]
      exact leftColOfHeightVec_mono hxz_hv hf
    have hp_le_xl : L.p.1 ≤ x.tree.leftmostCol hf := by
      by_contra hlt; push Not at hlt
      have hfer := (Combinatorics.mem_ferrersFinset.mp
        (x.tree.mem_ferrersFinset (L.q_mem 0))).mono_up hlo (Nat.lt_succ_iff.mp hf.isLt)
      exact incompatible_of_lt x.tree (x.tree.leftmostCol_mem hf) L.p_mem hlt
        (show hval < L.p.2 by omega) (L.p_fst ▸ hfer)
    have hmem_rect := L.inter_rect_eq ▸ mem_inter.mpr ⟨x.tree.leftmostCol_mem hf,
      (mem_rectFinset_nw (L.p_fst.trans_le (L.strictMono_fst.monotone (Fin.zero_le _)))
        ((L.q_snd _).trans_le L.lt_p_snd.le)).mpr
        ⟨hp_le_xl, (hxl_le_zl.trans_lt hzl_lt).le.trans
            (L.strictMono_fst.monotone (Fin.le_last _)), (L.q_snd _).trans_le hlo, hhi⟩⟩
    rcases mem_insert.mp hmem_rect with heq | hj
    · exact hneither.2 (congrArg Prod.snd heq)
    · rcases mem_image.mp hj with ⟨j, _, heq⟩
      have := congrArg Prod.snd heq; rw [L.q_snd] at this; exact hneither.1 this.symm
  have hdown : ∀ k₁ k₂ : Fin ℓ, k₁ < k₂ → z.tree.heightVec (col k₁) = (L.q 0).2 →
      z.tree.heightVec (col k₂) = (L.q 0).2 := fun k₁ k₂ hk12 hk1 ↦ by
    have hck : col k₁ < col k₂ := Fin.lt_def.mpr (by
      have hlt := L.strictMono_fst (Fin.succ_lt_succ_iff.mpr hk12); dsimp only at hlt
      rw [← hcol_fst k₁, ← hcol_fst k₂] at hlt; omega)
    have hfer : IsFerrersPoint ν ((col k₂).1 + 1, z.tree.heightVec (col k₁)) := by
      rw [hcol_fst k₂, hk1, ← L.q_snd k₂.succ]
      exact Combinatorics.mem_ferrersFinset.mp (x.tree.mem_ferrersFinset (L.q_mem k₂.succ))
    have hle := z.tree.isTreeHeightVec.2 (col k₁) (col k₂) hck hfer
    have hge : (L.q 0).2 ≤ z.tree.heightVec (col k₂) := hx2 k₂ (Nat.zero_le _) ▸ hxz_hv (col k₂)
    omega
  by_cases hall : ∀ k : Fin ℓ, z.tree.heightVec (col k) = L.p.2
  · refine ⟨Fin.last ℓ, NuTreeTamari.ext (NuTree.heightVec_injective (funext fun x' ↦ ?_))⟩
    change (addNuTreeHorizontalL x.tree L).heightVec x' = z.tree.heightVec x'; rw [← hy]
    by_cases hex : ∃ k : Fin ℓ, x'.1 + 1 = (L.q k.succ).1
    · rcases hex with ⟨k, hk⟩
      rw [show x' = col k from Fin.ext (by have := hcol_fst k; omega), hy1 k, hall k]
    · push Not at hex; exact le_antisymm (hy_out x' hex ▸ hxz_hv x') (hzy_hv x')
  · push Not at hall
    let bad := Finset.univ.filter fun k : Fin ℓ ↦ z.tree.heightVec (col k) ≠ L.p.2
    have hbad_ne : bad.Nonempty := by
      rcases hall with ⟨k, hk⟩; exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
    let k₀ := bad.min' hbad_ne
    have hk₀_q : z.tree.heightVec (col k₀) = (L.q 0).2 :=
      (hval_two k₀).resolve_right (mem_filter.mp (bad.min'_mem hbad_ne)).2
    refine ⟨k₀.castSucc, NuTreeTamari.ext (NuTree.heightVec_injective (funext fun x' ↦ ?_))⟩
    obtain ⟨hs1, hs2, hs3⟩ := heightVec_addNuTreeHorizontalLStage x.tree L k₀.1 k₀.isLt.le
    by_cases hex : ∃ k : Fin ℓ, x'.1 + 1 = (L.q k.succ).1
    · rcases hex with ⟨k, hk⟩
      rw [show x' = col k from Fin.ext (by have := hcol_fst k; omega)]; dsimp only [stage]
      rcases lt_trichotomy k k₀ with hlt | rfl | hgt
      · have hnot : k ∉ bad := fun hmem ↦ (bad.min'_le k hmem).not_gt hlt
        exact (hs1 k hlt).trans (by_contra fun hne ↦ hnot (mem_filter.mpr ⟨mem_univ _, hne⟩) :
          z.tree.heightVec (col k) = L.p.2).symm
      · exact (hs2 k₀ le_rfl).trans hk₀_q.symm
      · exact (hs2 k hgt.le).trans (hdown k₀ k hgt hk₀_q).symm
    · push Not at hex; dsimp only [stage]
      exact (hs3 x' hex).trans (le_antisymm (hxz_hv x') (hy_out x' hex ▸ hzy_hv x'))

/-- Every right interval of length `ℓ` in `NuTreeTamari ν` is a linear interval of length `ℓ`. -/
theorem IsNuTreeRightInterval.isLinearInterval {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {x y : NuTreeTamari ν} {ℓ : ℕ} (h : IsNuTreeRightInterval x y ℓ) :
    Order.IsLinearInterval x y ℓ := by
  obtain ⟨L, hx⟩ := (isNuTreeRightInterval_iff_verticalL x y ℓ).mp h
  let c₀ : Fin (NuPath.eastCount ν) := ⟨(L.q' 0).1 - 1, (verticalL_q'0_pos L).2⟩
  have hc₀_fst : c₀.1 + 1 = (L.q' 0).1 := by have := (verticalL_q'0_pos L).1; dsimp [c₀]; omega
  let stage : Fin (ℓ + 1) → NuTreeTamari ν :=
    fun k ↦ ⟨subNuTreeVerticalLStage y.tree L (ℓ - k.1) (Nat.sub_le _ _)⟩
  have hmono : StrictMono stage := fun i j hij ↦ by
    obtain ⟨hi1, hi2⟩ := heightVec_subNuTreeVerticalLStage y.tree L (ℓ - i.1) (Nat.sub_le _ _)
    obtain ⟨hj1, hj2⟩ := heightVec_subNuTreeVerticalLStage y.tree L (ℓ - j.1) (Nat.sub_le _ _)
    have hlt_c0 : (stage i).tree.heightVec c₀ < (stage j).tree.heightVec c₀ := by
      dsimp only [stage]; rw [hi1, hj1]
      exact L.strictAnti_snd (Fin.lt_def.mpr (by dsimp; omega))
    have hle : (stage i).tree.heightVec ≤ (stage j).tree.heightVec := fun x' ↦ by
      by_cases hxc : x' = c₀
      · exact hxc ▸ hlt_c0.le
      · have hxne : x'.1 + 1 ≠ (L.q' 0).1 := fun heq ↦ hxc (Fin.ext (by omega))
        dsimp only [stage]; rw [hi2 x' hxne, hj2 x' hxne]
    exact lt_of_le_of_ne
      (NuTreeTamari.le_iff.mpr ((NuTree.tamariLE_iff_heightVec_le _ _).mpr hle))
      fun heq ↦ hlt_c0.ne (congrArg (fun w : NuTreeTamari ν ↦ w.tree.heightVec c₀) heq)
  refine isLinearInterval_of_strictMono_Icc stage
    (NuTreeTamari.ext (by dsimp [stage]; exact hx.symm))
    (NuTreeTamari.ext (by
      dsimp only [stage, Fin.val_last]; simp only [Nat.sub_self, subNuTreeVerticalLStage_zero]))
    hmono fun z hxz hzy ↦ ?_
  have hxz_hv := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hxz)
  have hzy_hv := (NuTree.tamariLE_iff_heightVec_le _ _).mp (NuTreeTamari.le_iff.mp hzy)
  obtain ⟨hx1, hx2⟩ := heightVec_subNuTreeVerticalL y.tree L
  obtain ⟨hy1, _⟩ := heightVec_subNuTreeVerticalLStage y.tree L 0 (Nat.zero_le ℓ)
  rw [subNuTreeVerticalLStage_zero] at hy1; rw [← hx] at hx1 hx2
  have hz_out : ∀ x' : Fin (NuPath.eastCount ν), x'.1 + 1 ≠ (L.q' 0).1 →
      z.tree.heightVec x' = y.tree.heightVec x' := fun x' hxne ↦
    le_antisymm (hzy_hv x') (hx2 x' hxne ▸ hxz_hv x')
  set hval := z.tree.heightVec c₀
  have hh_lo : (L.q' (Fin.last ℓ)).2 ≤ hval := hx1 ▸ hxz_hv c₀
  have hh_hi : hval ≤ (L.q' 0).2 := hy1 ▸ hzy_hv c₀
  rcases eq_or_lt_of_le hh_hi with hh_top | hh_lt
  · refine ⟨Fin.last ℓ, NuTreeTamari.ext (NuTree.heightVec_injective (funext fun x' ↦ ?_))⟩
    dsimp only [stage, Fin.val_last]; simp only [Nat.sub_self, subNuTreeVerticalLStage_zero]
    by_cases hxc : x' = c₀
    · rw [hxc]; exact hy1.trans hh_top.symm
    · exact (hz_out x' fun heq ↦ hxc (Fin.ext (by omega))).symm
  · let hf : Fin (n + 1) := ⟨hval, Nat.lt_succ_of_le (z.tree.heightVec_le c₀)⟩
    have hzl_lt : z.tree.leftmostCol hf < (L.q' 0).1 := hc₀_fst ▸ z.tree.leftmostCol_heightVec_lt c₀
    set yl := y.tree.leftmostCol hf
    have hyl_le : yl ≤ (L.q' 0).1 := by
      by_contra hgt; push Not at hgt
      have hspec := leftColOfHeightVec_spec ν y.tree.heightVec hf
      rw [← y.tree.leftmostCol_eq_leftColOfHeightVec] at hspec
      rcases hspec.2 with h0 | ⟨x', hx'_eq, hy_lt⟩
      · omega
      · have hz_le := le_leftColOfHeightVec ν z.tree.heightVec hf (hx'_eq ▸ hspec.1)
          (Or.inr ⟨x', rfl, (hz_out x' (by omega)).symm ▸ hy_lt⟩)
        rw [← z.tree.leftmostCol_eq_leftColOfHeightVec, ← hx'_eq] at hz_le; omega
    have hp_le_yl : L.p.1 ≤ yl := by
      by_contra hlt; push Not at hlt
      exact incompatible_of_lt y.tree (y.tree.leftmostCol_mem hf) L.p_mem hlt
        (L.q'_zero_snd ▸ hh_lt)
        (Combinatorics.mem_ferrersFinset.mp (L.rect_subset
          ((mem_rectFinset_nw (L.q'_fst _ ▸ L.p_fst_lt.le)
            (L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le _))).mpr
            ⟨le_rfl, L.q'_fst _ ▸ L.p_fst_lt.le, hh_lo, L.q'_zero_snd ▸ hh_lt.le⟩)))
    have hmem_rect : (yl, hval) ∈ y.tree.nodes ∩ rectFinset L.p (L.q' (Fin.last ℓ)) :=
      mem_inter.mpr ⟨y.tree.leftmostCol_mem hf,
        (mem_rectFinset_nw (L.q'_fst _ ▸ L.p_fst_lt.le)
          (L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le _))).mpr
          ⟨hp_le_yl, L.q'_fst _ ▸ hyl_le, hh_lo, L.q'_zero_snd ▸ hh_lt.le⟩⟩
    rw [L.inter_rect_eq, mem_insert, mem_image] at hmem_rect
    rcases hmem_rect with heq | ⟨j, _, heq⟩
    · exact (hh_lt.ne ((congrArg Prod.snd heq).trans L.q'_zero_snd.symm)).elim
    · have hj_snd : hval = (L.q' j).2 := (congrArg Prod.snd heq).symm
      refine ⟨j.rev, NuTreeTamari.ext (NuTree.heightVec_injective (funext fun x' ↦ ?_))⟩
      have hsub_rev : ℓ - j.rev.1 = j.1 := by dsimp [Fin.rev]; omega
      obtain ⟨hs1, hs2⟩ := heightVec_subNuTreeVerticalLStage y.tree L (ℓ - j.rev.1) (Nat.sub_le _ _)
      by_cases hxc : x' = c₀
      · rw [hxc]; dsimp only [stage]; rw [hs1]
        exact (congrArg (fun idx ↦ (L.q' idx).2) (Fin.ext hsub_rev)).trans hj_snd.symm
      · have hxne : x'.1 + 1 ≠ (L.q' 0).1 := fun heq' ↦ hxc (Fin.ext (by omega))
        dsimp only [stage]; rw [hs2 x' hxne, hz_out x' hxne]

end NuTreeLinearForward

end Papers.arxiv_2305_02250
