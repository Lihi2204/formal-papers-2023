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

public import Papers.arxiv_2310_04236.BSTModel
import Mathlib.Tactic.Linarith

/-!
# DHIKP BST-to-Arborally-Satisfied Converse (Section 3.1)

Formalization of the converse direction of the Demaine–Harmon–Iacono–Kane–Pătrașcu geometric
characterization of binary search trees (`\S 3.1`): every valid BST execution serving a sequence
`X : Fin n → Fin n` yields an arborally satisfied grid point set of cardinality equal to the total
number of touched nodes `∑ t, (touched t).card` and containing the access points
`((t + 1), (X t + 1))`. Consequently, for any permutation `X : Equiv.Perm (Fin n)`, there exists
an arborally satisfied superset `A ⊇ permPointSet X` with `A.card ≤ bstOpt n n X`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

private theorem mem_of_isTopSubtree_ancestor {n : ℕ} :
    ∀ {T : BinaryTree (Fin n)} {U : Finset (Fin n)} {u v : Fin n},
      IsTopSubtree T U → v ∈ U → isAncestorIn u v T → u ∈ U
  | .nil, _, _, _, _, _, hanc => absurd hanc id
  | .node r l r', U, u, v, htop, hvU, hanc => by
    rcases htop with rfl | ⟨hrU, hl, hr⟩
    · exact absurd hvU (Finset.notMem_empty v)
    · simp only [isAncestorIn_node_iff] at hanc
      rcases hanc with ⟨rfl, _⟩ | hL | hR
      · exact hrU
      · have hvL := isAncestorIn_mem_treeKeys _ _ hL
        exact (Finset.mem_inter.mp
          (mem_of_isTopSubtree_ancestor hl (Finset.mem_inter.mpr ⟨hvU, hvL⟩) hL)).1
      · have hvR := isAncestorIn_mem_treeKeys _ _ hR
        exact (Finset.mem_inter.mp
          (mem_of_isTopSubtree_ancestor hr (Finset.mem_inter.mpr ⟨hvU, hvR⟩) hR)).1

private theorem isAncestorIn_of_isTopSubtree_unique_in_interval {n : ℕ} :
    ∀ {T : BinaryTree (Fin n)} {U : Finset (Fin n)} {y₁ y₂ : Fin n},
      IsBST T → IsTopSubtree T U → U ⊆ treeKeys T →
      y₁ ∈ U → y₂ ∈ treeKeys T →
      (∀ w ∈ U, min y₁ y₂ ≤ w → w ≤ max y₁ y₂ → w = y₁) →
      isAncestorIn y₁ y₂ T
  | .nil, U, _, _, _, htop, _, hy₁, _, _ => by
    have hU0 : U = ∅ := htop
    subst hU0
    exact absurd hy₁ (Finset.notMem_empty _)
  | .node r l r', U, y₁, y₂, hbst, htop, hU_sub, hy₁, hy₂, huniq => by
    rcases hbst with ⟨hl_lt, hr_gt, hbst_l, hbst_r⟩
    rcases htop with rfl | ⟨hrU, hl_top, hr_top⟩
    · exact absurd hy₁ (Finset.notMem_empty _)
    · simp only [isAncestorIn_node_iff]
      by_cases hbet : min y₁ y₂ ≤ r ∧ r ≤ max y₁ y₂
      · exact Or.inl ⟨(huniq r hrU hbet.1 hbet.2).symm, hy₂⟩
      · have hry₁ : r ≠ y₁ := fun h ↦ by
          subst h; exact hbet ⟨min_le_left _ _, le_max_left _ _⟩
        have hry₂ : r ≠ y₂ := fun h ↦ by
          subst h; exact hbet ⟨min_le_right _ _, le_max_right _ _⟩
        have hy₁_mem := hU_sub hy₁
        simp only [treeKeys_node, Finset.mem_insert, Finset.mem_union] at hy₁_mem hy₂
        by_cases hlt : r < min y₁ y₂
        · have hry₁_lt : r < y₁ := lt_of_lt_of_le hlt (min_le_left _ _)
          have hry₂_lt : r < y₂ := lt_of_lt_of_le hlt (min_le_right _ _)
          have hy₁R : y₁ ∈ treeKeys r' := by
            rcases hy₁_mem with rfl | hL | hR
            · exact absurd rfl hry₁
            · exact absurd (hl_lt y₁ hL) (not_lt.mpr (le_of_lt hry₁_lt))
            · exact hR
          have hy₂R : y₂ ∈ treeKeys r' := by
            rcases hy₂ with rfl | hL | hR
            · exact absurd rfl hry₂
            · exact absurd (hl_lt y₂ hL) (not_lt.mpr (le_of_lt hry₂_lt))
            · exact hR
          exact Or.inr (Or.inr
            (isAncestorIn_of_isTopSubtree_unique_in_interval hbst_r hr_top
              Finset.inter_subset_right (Finset.mem_inter.mpr ⟨hy₁, hy₁R⟩) hy₂R
              fun w hw h1 h2 ↦ huniq w (Finset.mem_inter.mp hw).1 h1 h2))
        · have hgt : max y₁ y₂ < r := by
            by_contra hle; push Not at hle; exact hbet ⟨not_lt.mp hlt, hle⟩
          have hy₁r_lt : y₁ < r := lt_of_le_of_lt (le_max_left _ _) hgt
          have hy₂r_lt : y₂ < r := lt_of_le_of_lt (le_max_right _ _) hgt
          have hy₁L : y₁ ∈ treeKeys l := by
            rcases hy₁_mem with rfl | hL | hR
            · exact absurd rfl hry₁
            · exact hL
            · exact absurd (hr_gt y₁ hR) (not_lt.mpr (le_of_lt hy₁r_lt))
          have hy₂L : y₂ ∈ treeKeys l := by
            rcases hy₂ with rfl | hL | hR
            · exact absurd rfl hry₂
            · exact hL
            · exact absurd (hr_gt y₂ hR) (not_lt.mpr (le_of_lt hy₂r_lt))
          exact Or.inr (Or.inl
            (isAncestorIn_of_isTopSubtree_unique_in_interval hbst_l hl_top
              Finset.inter_subset_right (Finset.mem_inter.mpr ⟨hy₁, hy₁L⟩) hy₂L
              fun w hw h1 h2 ↦ huniq w (Finset.mem_inter.mp hw).1 h1 h2))

private theorem exists_mem_hangingSubtrees_of_not_mem {n : ℕ} :
    ∀ {T : BinaryTree (Fin n)} {U : Finset (Fin n)} {y₁ y₂ : Fin n},
      IsTopSubtree T U → y₁ ∉ U → isAncestorIn y₁ y₂ T →
      ∃ H ∈ hangingSubtrees T U, isAncestorIn y₁ y₂ H
  | .nil, _, _, _, _, _, hanc => absurd hanc id
  | .node v l r, U, y₁, y₂, htop, hy₁U, hanc => by
    simp only [hangingSubtrees_node]
    split_ifs with hvU
    · rcases htop with rfl | ⟨_, hl_top, hr_top⟩
      · exact absurd hvU (Finset.notMem_empty v)
      · simp only [isAncestorIn_node_iff] at hanc
        rcases hanc with ⟨rfl, _⟩ | hL | hR
        · exact absurd hvU hy₁U
        · rcases exists_mem_hangingSubtrees_of_not_mem hl_top
            (fun h ↦ hy₁U (Finset.mem_inter.mp h).1) hL with ⟨H, hHL, hancH⟩
          exact ⟨H, List.mem_append_left _ hHL, hancH⟩
        · rcases exists_mem_hangingSubtrees_of_not_mem hr_top
            (fun h ↦ hy₁U (Finset.mem_inter.mp h).1) hR with ⟨H, hHR, hancH⟩
          exact ⟨H, List.mem_append_right _ hHR, hancH⟩
    · exact ⟨.node v l r, List.mem_singleton.mpr rfl, hanc⟩

private theorem isAncestorIn_of_mem_hangingSubtrees {n : ℕ} :
    ∀ {T : BinaryTree (Fin n)} {U : Finset (Fin n)} {H : BinaryTree (Fin n)} {y₁ y₂ : Fin n},
      H ∈ hangingSubtrees T U → isAncestorIn y₁ y₂ H → isAncestorIn y₁ y₂ T
  | .nil, _, _, _, _, hH, _ => by simp at hH
  | .node v l r, U, H, y₁, y₂, hH, hanc => by
    simp only [hangingSubtrees_node] at hH
    simp only [isAncestorIn_node_iff]
    split_ifs at hH with hvU
    · rcases List.mem_append.mp hH with hHL | hHR
      · exact Or.inr (Or.inl (isAncestorIn_of_mem_hangingSubtrees hHL hanc))
      · exact Or.inr (Or.inr (isAncestorIn_of_mem_hangingSubtrees hHR hanc))
    · simp only [List.mem_singleton] at hH
      subst hH
      simp only [isAncestorIn_node_iff] at hanc
      exact hanc

private theorem isAncestorIn_step_of_not_mem {n : ℕ} {T T' : BinaryTree (Fin n)} {x : Fin n}
    {U : Finset (Fin n)} {y₁ y₂ : Fin n}
    (hstep : ValidBSTStep T T' x U) (hy₁U : y₁ ∉ U) (hanc : isAncestorIn y₁ y₂ T) :
    isAncestorIn y₁ y₂ T' := by
  rcases hstep with ⟨_, _, _, _, _, htop, _, hhang⟩
  rcases exists_mem_hangingSubtrees_of_not_mem htop hy₁U hanc with ⟨H, hHT, hancH⟩
  rw [hhang] at hHT
  exact isAncestorIn_of_mem_hangingSubtrees hHT hancH

/-- **DHIKP BST-to-Arborally-Satisfied Converse** (`\S 3.1`, Demaine et al. 2007): every valid BST
execution serving `X : Fin n → Fin n` produces an arborally satisfied grid point set `A` of size
`∑ t, (touched t).card` containing `((t + 1), (X t + 1))` for every `t : Fin n`. -/
theorem exists_arborallySatisfied_of_validBSTExecution {n : ℕ} (X : Fin n → Fin n)
    {T₀ : BinaryTree (Fin n)} {trees : Fin (n + 1) → BinaryTree (Fin n)}
    {touched : Fin n → Finset (Fin n)}
    (hexec : IsValidBSTExecution X T₀ trees touched) :
    ∃ A : Finset Point2,
      IsArborallySatisfied A ∧
      A.card = ∑ t : Fin n, (touched t).card ∧
      ∀ t : Fin n, mkPoint2 ((t.val : ℝ) + 1) (((X t).val : ℝ) + 1) ∈ A := by
  classical
  let colPts : Fin n → Finset Point2 := fun t ↦
    (touched t).image fun k ↦ mkPoint2 ((t.val : ℝ) + 1) ((k.val : ℝ) + 1)
  let A : Finset Point2 := (Finset.univ : Finset (Fin n)).biUnion colPts
  have hcol_card : ∀ t : Fin n, (colPts t).card = (touched t).card := by
    intro t
    refine Finset.card_image_of_injOn fun k₁ _ k₂ _ heq ↦ ?_
    simp only [mkPoint2_inj, add_left_inj, Nat.cast_inj, Fin.val_inj] at heq
    exact heq.2
  have hcardA : A.card = ∑ t : Fin n, (touched t).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun t _ ↦ hcol_card t
    · intro t₁ _ t₂ _ htne
      change Disjoint (colPts t₁) (colPts t₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨k₂, _, heq⟩
      simp only [mkPoint2_inj, add_left_inj, Nat.cast_inj, Fin.val_inj] at heq
      exact htne heq.1.symm
  have hX_sub : ∀ t : Fin n, mkPoint2 ((t.val : ℝ) + 1) (((X t).val : ℝ) + 1) ∈ A := by
    intro t
    have hXt : X t ∈ touched t := (hexec.2 t).2.2.2.2.1
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image.mpr ⟨X t, hXt, rfl⟩⟩
  refine ⟨A, ?_, hcardA, hX_sub⟩
  suffices hord : ∀ (t₁ t₂ : Fin n) (y₁ y₂ : Fin n),
      t₁ < t₂ → y₁ ≠ y₂ → y₁ ∈ touched t₁ → y₂ ∈ touched t₂ →
      ∃ r ∈ A,
        r ≠ mkPoint2 ((t₁.val : ℝ) + 1) ((y₁.val : ℝ) + 1) ∧
        r ≠ mkPoint2 ((t₂.val : ℝ) + 1) ((y₂.val : ℝ) + 1) ∧
        min ((t₁.val : ℝ) + 1) ((t₂.val : ℝ) + 1) ≤ xCoord r ∧
        xCoord r ≤ max ((t₁.val : ℝ) + 1) ((t₂.val : ℝ) + 1) ∧
        min ((y₁.val : ℝ) + 1) ((y₂.val : ℝ) + 1) ≤ yCoord r ∧
        yCoord r ≤ max ((y₁.val : ℝ) + 1) ((y₂.val : ℝ) + 1) by
    intro p hp q hq
    rcases Finset.mem_biUnion.mp hp with ⟨t₁, _, hp_col⟩
    rcases Finset.mem_image.mp hp_col with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_biUnion.mp hq with ⟨t₂, _, hq_col⟩
    rcases Finset.mem_image.mp hq_col with ⟨y₂, hy₂, rfl⟩
    by_cases ht : t₁ = t₂
    · subst ht; exact Or.inl rfl
    · by_cases hy : y₁ = y₂
      · subst hy; exact Or.inr (Or.inl rfl)
      · rcases lt_or_gt_of_ne ht with hlt | hgt
        · exact Or.inr (Or.inr (hord t₁ t₂ y₁ y₂ hlt hy hy₁ hy₂))
        · rcases hord t₂ t₁ y₂ y₁ hgt (Ne.symm hy) hy₂ hy₁ with
            ⟨r, hrA, hrq, hrp, hx1, hx2, hy1, hy2⟩
          rw [min_comm] at hx1 hy1
          rw [max_comm] at hx2 hy2
          exact Or.inr (Or.inr ⟨r, hrA, hrp, hrq, hx1, hx2, hy1, hy2⟩)
  intro t₁ t₂ y₁ y₂ ht₁₂ hy₁₂ hy₁ hy₂
  by_contra hno
  have hcast_le : ∀ {a b : Fin n}, a ≤ b → ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) + 1 :=
    fun {a b} hab ↦ by
      have : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hab)
      linarith
  have hbox_empty : ∀ (s : Fin n) (w : Fin n),
      t₁ ≤ s → s ≤ t₂ → min y₁ y₂ ≤ w → w ≤ max y₁ y₂ → w ∈ touched s →
      (s = t₁ ∧ w = y₁) ∨ (s = t₂ ∧ w = y₂) := by
    intro s w hs1 hs2 hw1 hw2 hws
    by_contra hne_pair
    apply hno
    have hrA : mkPoint2 ((s.val : ℝ) + 1) ((w.val : ℝ) + 1) ∈ A :=
      Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_image.mpr ⟨w, hws, rfl⟩⟩
    have hrp : mkPoint2 ((s.val : ℝ) + 1) ((w.val : ℝ) + 1) ≠
        mkPoint2 ((t₁.val : ℝ) + 1) ((y₁.val : ℝ) + 1) := by
      intro heq
      simp only [mkPoint2_inj, add_left_inj, Nat.cast_inj, Fin.val_inj] at heq
      exact hne_pair (Or.inl heq)
    have hrq : mkPoint2 ((s.val : ℝ) + 1) ((w.val : ℝ) + 1) ≠
        mkPoint2 ((t₂.val : ℝ) + 1) ((y₂.val : ℝ) + 1) := by
      intro heq
      simp only [mkPoint2_inj, add_left_inj, Nat.cast_inj, Fin.val_inj] at heq
      exact hne_pair (Or.inr heq)
    have hxmin : min ((t₁.val : ℝ) + 1) ((t₂.val : ℝ) + 1) = (t₁.val : ℝ) + 1 :=
      min_eq_left (hcast_le (le_of_lt ht₁₂))
    have hxmax : max ((t₁.val : ℝ) + 1) ((t₂.val : ℝ) + 1) = (t₂.val : ℝ) + 1 :=
      max_eq_right (hcast_le (le_of_lt ht₁₂))
    refine ⟨mkPoint2 ((s.val : ℝ) + 1) ((w.val : ℝ) + 1), hrA, hrp, hrq, ?_, ?_, ?_, ?_⟩
    · simp only [xCoord_mkPoint2, hxmin]; exact hcast_le hs1
    · simp only [xCoord_mkPoint2, hxmax]; exact hcast_le hs2
    · simp only [yCoord_mkPoint2]
      rcases le_total y₁ y₂ with hle | hge
      · rw [min_eq_left (hcast_le hle)]
        rw [min_eq_left hle] at hw1
        exact hcast_le hw1
      · rw [min_eq_right (hcast_le hge)]
        rw [min_eq_right hge] at hw1
        exact hcast_le hw1
    · simp only [yCoord_mkPoint2]
      rcases le_total y₁ y₂ with hle | hge
      · rw [max_eq_right (hcast_le hle)]
        rw [max_eq_right hle] at hw2
        exact hcast_le hw2
      · rw [max_eq_left (hcast_le hge)]
        rw [max_eq_left hge] at hw2
        exact hcast_le hw2
  have hanc_t₁1 : isAncestorIn y₁ y₂ (trees t₁.succ) := by
    rcases hexec.2 t₁ with ⟨_, hbst1, _, hkeys1, _, _, htop1, _⟩
    refine isAncestorIn_of_isTopSubtree_unique_in_interval hbst1 htop1
      (by rw [hkeys1]; exact Finset.subset_univ _) hy₁
      (by rw [hkeys1]; exact Finset.mem_univ y₂) ?_
    intro w hw hw1 hw2
    rcases hbox_empty t₁ w le_rfl (le_of_lt ht₁₂) hw1 hw2 hw with ⟨_, rfl⟩ | ⟨heq, _⟩
    · rfl
    · exact absurd heq (ne_of_lt ht₁₂)
  have hanc_prop : ∀ (d : ℕ) (hd : t₁.val + 1 + d ≤ t₂.val),
      isAncestorIn y₁ y₂ (trees ⟨t₁.val + 1 + d, by omega⟩) := by
    intro d
    induction d with
    | zero =>
      intro _
      have heq : (⟨t₁.val + 1 + 0, by omega⟩ : Fin (n + 1)) = t₁.succ := Fin.ext rfl
      rw [heq]
      exact hanc_t₁1
    | succ d ih =>
      intro hd
      let s : Fin n := ⟨t₁.val + 1 + d, by omega⟩
      have hscast : s.castSucc = ⟨t₁.val + 1 + d, by omega⟩ := Fin.ext rfl
      have hssucc : s.succ = ⟨t₁.val + 1 + (d + 1), by omega⟩ := Fin.ext (by simp [s]; omega)
      have hy₁_not_s : y₁ ∉ touched s := by
        intro hy₁s
        have hs_gt : t₁ < s := Fin.lt_def.mpr (by simp [s]; omega)
        have hs_lt : s < t₂ := Fin.lt_def.mpr (by simp [s]; omega)
        rcases hbox_empty s y₁ (le_of_lt hs_gt) (le_of_lt hs_lt)
          (min_le_left _ _) (le_max_left _ _) hy₁s with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact ne_of_gt hs_gt heq
        · exact ne_of_lt hs_lt heq
      rw [← hssucc]
      exact isAncestorIn_step_of_not_mem (hexec.2 s) hy₁_not_s (hscast ▸ ih (by omega))
  obtain ⟨d, hd⟩ : ∃ d, t₁.val + 1 + d = t₂.val := ⟨t₂.val - (t₁.val + 1), by omega⟩
  have hanc_t₂ : isAncestorIn y₁ y₂ (trees t₂.castSucc) := by
    have heq : (⟨t₁.val + 1 + d, by omega⟩ : Fin (n + 1)) = t₂.castSucc :=
      Fin.ext (by simp [hd])
    exact heq ▸ hanc_prop d (by omega)
  have htop_t₂ : IsTopSubtree (trees t₂.castSucc) (touched t₂) := (hexec.2 t₂).2.2.2.2.2.1
  have hy₁_t₂ : y₁ ∈ touched t₂ := mem_of_isTopSubtree_ancestor htop_t₂ hy₂ hanc_t₂
  rcases hbox_empty t₂ y₁ (le_of_lt ht₁₂) le_rfl
    (min_le_left _ _) (le_max_left _ _) hy₁_t₂ with ⟨heq, _⟩ | ⟨_, heq⟩
  · exact ne_of_gt ht₁₂ heq
  · exact hy₁₂ heq

/-- **DHIKP Arborally Satisfied Superset Upper Bound** (`\S 3.1`, Demaine et al. 2007): every
permutation access sequence `X : Equiv.Perm (Fin n)` admits an arborally satisfied superset
`A ⊇ permPointSet X` of cardinality at most `bstOpt n n X`. -/
theorem exists_arborallySatisfied_superset_le_bstOpt {n : ℕ} (X : Equiv.Perm (Fin n)) :
    ∃ A : Finset Point2,
      permPointSet X ⊆ A ∧ IsArborallySatisfied A ∧ A.card ≤ bstOpt n n X := by
  classical
  let costSet : Set ℕ :=
    { c : ℕ | ∃ (T₀ : BinaryTree (Fin n)) (trees : Fin (n + 1) → BinaryTree (Fin n))
      (touched : Fin n → Finset (Fin n)),
      IsValidBSTExecution (⇑X) T₀ trees touched ∧ ∑ t : Fin n, (touched t).card = c }
  have hne : costSet.Nonempty := by
    let T₀ : BinaryTree (Fin n) := treapOf (fun _ ↦ 0) Finset.univ
    refine ⟨∑ _t : Fin n, (Finset.univ : Finset (Fin n)).card, T₀, fun _ ↦ T₀,
      fun _ ↦ Finset.univ, ⟨rfl, fun t ↦ ?_⟩, rfl⟩
    have hbst : IsBST T₀ := isBST_treapAux _ Finset.univ.card Finset.univ le_rfl
    have hkeys : treeKeys T₀ = Finset.univ :=
      treeKeys_treapAux _ Finset.univ.card Finset.univ le_rfl
    have htop : IsTopSubtree T₀ Finset.univ :=
      isTopSubtree_treapAux _ Finset.univ.card Finset.univ Finset.univ le_rfl
        (Finset.Subset.refl _) (fun _ _ _ _ ↦ Finset.mem_univ _)
    exact ⟨hbst, hbst, hkeys, hkeys, Finset.mem_univ _, htop, htop, rfl⟩
  rcases Nat.sInf_mem hne with ⟨T₀, trees, touched, hexec, hcost⟩
  rcases exists_arborallySatisfied_of_validBSTExecution (⇑X) hexec with ⟨A, hsat, hcardA, hX_sub⟩
  refine ⟨A, ?_, hsat, ?_⟩
  · intro p hp
    rw [permPointSet_def] at hp
    rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
    exact hX_sub t
  · change A.card ≤ sInf costSet
    omega

private theorem isAncestorIn_left_mem_aux {n : ℕ} :
    ∀ (T : BinaryTree (Fin n)) (u v : Fin n), isAncestorIn u v T → u ∈ treeKeys T
  | .nil, _, _, h => by simp only [isAncestorIn_nil] at h
  | .node w l r, u, v, h => by
    simp only [isAncestorIn_node_iff, treeKeys_node, Finset.mem_insert,
      Finset.mem_union] at h ⊢
    rcases h with ⟨rfl, _⟩ | hl | hr
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (isAncestorIn_left_mem_aux l u v hl))
    · exact Or.inr (Or.inr (isAncestorIn_left_mem_aux r u v hr))

/-- In a binary search tree `T`, if `z` is an ancestor of `y` and `w ∈ treeKeys T` lies in
`[min z y, max z y]`, then `z` is also an ancestor of `w`. -/
theorem isAncestorIn_of_between {n : ℕ} :
    ∀ (T : BinaryTree (Fin n)) (z y w : Fin n),
      IsBST T → w ∈ treeKeys T → isAncestorIn z y T → min z y ≤ w → w ≤ max z y →
      isAncestorIn z w T
  | .nil, _, _, _, _, _, hanc, _, _ => by simp only [isAncestorIn_nil] at hanc
  | .node v l r, z, y, w, hbst, hw, hanc, hw1, hw2 => by
    rcases hbst with ⟨hl_lt, hr_gt, hbst_l, hbst_r⟩
    simp only [isAncestorIn_node_iff, treeKeys_node, Finset.mem_insert,
      Finset.mem_union] at hanc hw ⊢
    rcases hanc with ⟨rfl, _⟩ | hy_l | hy_r
    · exact Or.inl ⟨rfl, hw⟩
    · have hz_l := isAncestorIn_left_mem_aux l z y hy_l
      have hmax : max z y < v :=
        max_lt (hl_lt z hz_l) (hl_lt y (isAncestorIn_mem_treeKeys z y hy_l))
      have hwv : w < v := lt_of_le_of_lt hw2 hmax
      have hw_l : w ∈ treeKeys l := by
        rcases hw with rfl | hwL | hwR
        · exact absurd hwv (lt_irrefl _)
        · exact hwL
        · exact absurd (lt_trans hwv (hr_gt w hwR)) (lt_irrefl _)
      exact Or.inr (Or.inl (isAncestorIn_of_between l z y w hbst_l hw_l hy_l hw1 hw2))
    · have hz_r := isAncestorIn_left_mem_aux r z y hy_r
      have hmin : v < min z y :=
        lt_min (hr_gt z hz_r) (hr_gt y (isAncestorIn_mem_treeKeys z y hy_r))
      have hvw : v < w := lt_of_lt_of_le hmin hw1
      have hw_r : w ∈ treeKeys r := by
        rcases hw with rfl | hwL | hwR
        · exact absurd hvw (lt_irrefl _)
        · exact absurd (lt_trans (hl_lt w hwL) hvw) (lt_irrefl _)
        · exact hwR
      exact Or.inr (Or.inr (isAncestorIn_of_between r z y w hbst_r hw_r hy_r hw1 hw2))

/-- In an arborally satisfied grid point set `A`, any rectangle spanned by `(a, b) ∈ A` (`a ≤ t₁`,
`b ∈ [min z y_end, max z y_end] \ {y_end}`) and `(r_end, y_end) ∈ A` (`t₁ < r_end`) either
contains a distinct point `(r, w) ∈ A` with `t₁ < r ≤ r_end` and `w ∈ [min z y_end, max z y_end]`
or contains a prior point `(r, y_end) ∈ A` with `a ≤ r ≤ t₁`. -/
theorem exists_cross_of_box {n : ℕ} {A : Finset Point2} (hsat : IsArborallySatisfied A)
    (hA_grid : ∀ p ∈ A, ∃ (t : ℕ) (y : Fin n), p = mkPoint2 ((t : ℝ) + 1) ((y.val : ℝ) + 1))
    {t₁ r_end : ℕ} {z y_end : Fin n} (ht₁_lt : t₁ < r_end) :
    ∀ (a : ℕ) (b : Fin n),
      a ≤ t₁ → min z y_end ≤ b → b ≤ max z y_end → b ≠ y_end →
      mkPoint2 ((a : ℝ) + 1) ((b.val : ℝ) + 1) ∈ A →
      mkPoint2 ((r_end : ℝ) + 1) ((y_end.val : ℝ) + 1) ∈ A →
      (∃ (r : ℕ) (w : Fin n),
        t₁ < r ∧ r ≤ r_end ∧ min z y_end ≤ w ∧ w ≤ max z y_end ∧
        ¬ (r = r_end ∧ w = y_end) ∧
        mkPoint2 ((r : ℝ) + 1) ((w.val : ℝ) + 1) ∈ A) ∨
      (∃ r, a ≤ r ∧ r ≤ t₁ ∧ mkPoint2 ((r : ℝ) + 1) ((y_end.val : ℝ) + 1) ∈ A) := by
  classical
  let box := fun (a : ℕ) (b : Fin n) ↦
    A.filter fun p ↦
      (a : ℝ) + 1 ≤ xCoord p ∧ xCoord p ≤ (r_end : ℝ) + 1 ∧
      min ((b.val : ℝ) + 1) ((y_end.val : ℝ) + 1) ≤ yCoord p ∧
      yCoord p ≤ max ((b.val : ℝ) + 1) ((y_end.val : ℝ) + 1)
  suffices h : ∀ (m : ℕ) (a : ℕ) (b : Fin n),
      (box a b).card = m →
      a ≤ t₁ → min z y_end ≤ b → b ≤ max z y_end → b ≠ y_end →
      mkPoint2 ((a : ℝ) + 1) ((b.val : ℝ) + 1) ∈ A →
      mkPoint2 ((r_end : ℝ) + 1) ((y_end.val : ℝ) + 1) ∈ A →
      (∃ (r : ℕ) (w : Fin n),
        t₁ < r ∧ r ≤ r_end ∧ min z y_end ≤ w ∧ w ≤ max z y_end ∧
        ¬ (r = r_end ∧ w = y_end) ∧
        mkPoint2 ((r : ℝ) + 1) ((w.val : ℝ) + 1) ∈ A) ∨
      (∃ r, a ≤ r ∧ r ≤ t₁ ∧ mkPoint2 ((r : ℝ) + 1) ((y_end.val : ℝ) + 1) ∈ A) by
    intro a b ha hb1 hb2 hne hp1 hp2
    exact h _ a b rfl ha hb1 hb2 hne hp1 hp2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hcard hat₁ hb1 hb2 hbne hp1 hp2
    have hne_pts : mkPoint2 ((a : ℝ) + 1) ((b.val : ℝ) + 1) ≠
        mkPoint2 ((r_end : ℝ) + 1) ((y_end.val : ℝ) + 1) := by
      intro heq
      have hx := congrArg xCoord heq
      simp only [xCoord_mkPoint2, add_left_inj, Nat.cast_inj] at hx
      omega
    rcases hsat _ hp1 _ hp2 with hx | hy | ⟨p₃, hp₃A, hp₃1, hp₃2, hx1, hx2, hy1, hy2⟩
    · simp only [xCoord_mkPoint2, add_left_inj, Nat.cast_inj] at hx; omega
    · simp only [yCoord_mkPoint2, add_left_inj, Nat.cast_inj, Fin.val_inj] at hy
      exact absurd hy hbne
    · simp only [xCoord_mkPoint2, yCoord_mkPoint2] at hx1 hx2 hy1 hy2
      have hxmin : min ((a : ℝ) + 1) ((r_end : ℝ) + 1) = (a : ℝ) + 1 :=
        min_eq_left (by linarith [(Nat.cast_le (α := ℝ)).mpr (by omega : a ≤ r_end)])
      have hxmax : max ((a : ℝ) + 1) ((r_end : ℝ) + 1) = (r_end : ℝ) + 1 :=
        max_eq_right (by linarith [(Nat.cast_le (α := ℝ)).mpr (by omega : a ≤ r_end)])
      rw [hxmin] at hx1; rw [hxmax] at hx2
      rcases hA_grid p₃ hp₃A with ⟨r, w, rfl⟩
      simp only [xCoord_mkPoint2, yCoord_mkPoint2] at hx1 hx2 hy1 hy2
      have har : a ≤ r := Nat.cast_le (α := ℝ).mp (by linarith)
      have hr_end : r ≤ r_end := Nat.cast_le (α := ℝ).mp (by linarith)
      have hw_bet : min z y_end ≤ w ∧ w ≤ max z y_end := by
        rcases le_total b y_end with hby | hyb
        · have hymin : min ((b.val : ℝ) + 1) ((y_end.val : ℝ) + 1) = (b.val : ℝ) + 1 :=
            min_eq_left (by linarith [(Nat.cast_le (α := ℝ)).mpr hby])
          have hymax : max ((b.val : ℝ) + 1) ((y_end.val : ℝ) + 1) = (y_end.val : ℝ) + 1 :=
            max_eq_right (by linarith [(Nat.cast_le (α := ℝ)).mpr hby])
          rw [hymin] at hy1; rw [hymax] at hy2
          have hbw : b ≤ w := Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
          have hwy : w ≤ y_end := Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
          exact ⟨le_trans hb1 hbw, le_trans hwy (le_max_right z y_end)⟩
        · have hymin : min ((b.val : ℝ) + 1) ((y_end.val : ℝ) + 1) = (y_end.val : ℝ) + 1 :=
            min_eq_right (by linarith [(Nat.cast_le (α := ℝ)).mpr hyb])
          have hymax : max ((b.val : ℝ) + 1) ((y_end.val : ℝ) + 1) = (b.val : ℝ) + 1 :=
            max_eq_left (by linarith [(Nat.cast_le (α := ℝ)).mpr hyb])
          rw [hymin] at hy1; rw [hymax] at hy2
          have hyw : y_end ≤ w := Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
          have hwb : w ≤ b := Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
          exact ⟨le_trans (min_le_right z y_end) hyw, le_trans hwb hb2⟩
      by_cases hrt₁ : t₁ < r
      · refine Or.inl ⟨r, w, hrt₁, hr_end, hw_bet.1, hw_bet.2, ?_, hp₃A⟩
        rintro ⟨rfl, rfl⟩
        exact hp₃2 rfl
      · have hrt₁_le : r ≤ t₁ := Nat.not_lt.mp hrt₁
        by_cases hwy_eq : w = y_end
        · subst hwy_eq
          exact Or.inr ⟨r, har, hrt₁_le, hp₃A⟩
        · have hlt_card : (box r w).card < (box a b).card := by
            refine Finset.card_lt_card ⟨fun q hq ↦ ?_, fun hsub ↦ ?_⟩
            · simp only [box, Finset.mem_filter] at hq ⊢
              refine ⟨hq.1,
                le_trans (by linarith [(Nat.cast_le (α := ℝ)).mpr har]) hq.2.1,
                hq.2.2.1,
                le_trans (le_min hy1 (min_le_right _ _)) hq.2.2.2.1,
                le_trans hq.2.2.2.2 (max_le hy2 (le_max_right _ _))⟩
            · have hp1_mem : mkPoint2 ((a : ℝ) + 1) ((b.val : ℝ) + 1) ∈ box a b := by
                simp only [box, Finset.mem_filter, xCoord_mkPoint2, yCoord_mkPoint2]
                exact ⟨hp1, le_rfl,
                  by linarith [(Nat.cast_le (α := ℝ)).mpr (by omega : a ≤ r_end)],
                  min_le_left _ _, le_max_left _ _⟩
              have hp1_in := hsub hp1_mem
              simp only [box, Finset.mem_filter, xCoord_mkPoint2, yCoord_mkPoint2] at hp1_in
              have hra_eq : a = r :=
                le_antisymm har (Nat.cast_le (α := ℝ).mp (by linarith [hp1_in.2.1]))
              apply hp₃1
              simp only [mkPoint2_inj, add_left_inj, Nat.cast_inj, Fin.val_inj]
              refine ⟨hra_eq.symm, ?_⟩
              rcases le_total b y_end with hby | hyb
              · have hymin : min ((b.val : ℝ) + 1) ((y_end.val : ℝ) + 1) = (b.val : ℝ) + 1 :=
                  min_eq_left (by linarith [(Nat.cast_le (α := ℝ)).mpr hby])
                have hymax : max ((b.val : ℝ) + 1) ((y_end.val : ℝ) + 1) = (y_end.val : ℝ) + 1 :=
                  max_eq_right (by linarith [(Nat.cast_le (α := ℝ)).mpr hby])
                rw [hymin] at hy1; rw [hymax] at hy2
                have hbw : b ≤ w := Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
                have hwy : w ≤ y_end := Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
                have hymin' : min ((w.val : ℝ) + 1) ((y_end.val : ℝ) + 1) = (w.val : ℝ) + 1 :=
                  min_eq_left (by linarith [(Nat.cast_le (α := ℝ)).mpr hwy])
                rw [hymin'] at hp1_in
                have hwb : w ≤ b :=
                  Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith [hp1_in.2.2.2.1]))
                exact le_antisymm hwb hbw
              · have hymin : min ((b.val : ℝ) + 1) ((y_end.val : ℝ) + 1) = (y_end.val : ℝ) + 1 :=
                  min_eq_right (by linarith [(Nat.cast_le (α := ℝ)).mpr hyb])
                have hymax : max ((b.val : ℝ) + 1) ((y_end.val : ℝ) + 1) = (b.val : ℝ) + 1 :=
                  max_eq_left (by linarith [(Nat.cast_le (α := ℝ)).mpr hyb])
                rw [hymin] at hy1; rw [hymax] at hy2
                have hwb : w ≤ b := Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
                have hyw : y_end ≤ w := Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
                have hymax' : max ((w.val : ℝ) + 1) ((y_end.val : ℝ) + 1) = (w.val : ℝ) + 1 :=
                  max_eq_left (by linarith [(Nat.cast_le (α := ℝ)).mpr hyw])
                rw [hymax'] at hp1_in
                have hbw : b ≤ w :=
                  Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith [hp1_in.2.2.2.2]))
                exact le_antisymm hwb hbw
          rcases ih _ (hcard ▸ hlt_card) r w rfl hrt₁_le hw_bet.1 hw_bet.2 hwy_eq hp₃A hp2 with
            h_in | ⟨r', har', hr't₁, hp_r'⟩
          · exact Or.inl h_in
          · exact Or.inr ⟨r', le_trans har har', hr't₁, hp_r'⟩

end Papers.arxiv_2310_04236
