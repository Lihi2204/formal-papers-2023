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


public import Papers.arxiv_2310_04236.BSTGraft
import Mathlib.Tactic.Linarith

/-!
# Ancestor and Boundary Lemmas for Grafted Treaps

Auxiliary ancestor-relation and top-subtree boundary lemmas for `graftAux` and
`restrictBST`, supporting the DHIKP geometric-to-BST execution proof in `BSTExecution`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

theorem isAncestorIn_left_mem {n : ℕ} :
    ∀ {T : BinaryTree (Fin n)} {u v : Fin n}, isAncestorIn u v T → u ∈ treeKeys T
  | .nil, _, _, h => absurd h id
  | .node _ l r, _, _, h => by
    simp only [isAncestorIn_node_iff] at h
    rcases h with ⟨rfl, _⟩ | hL | hR
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (isAncestorIn_left_mem hL))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (isAncestorIn_left_mem hR))

theorem isTopSubtree_of_upwardClosed {n : ℕ} :
    ∀ (T : BinaryTree (Fin n)) (U : Finset (Fin n)),
      U ⊆ treeKeys T →
      (∀ u v, v ∈ U → isAncestorIn u v T → u ∈ U) →
      IsTopSubtree T U
  | .nil, U, hU_sub, _ => Finset.subset_empty.mp hU_sub
  | .node v l r, U, hU_sub, hup => by
    by_cases hU : U = ∅
    · exact Or.inl hU
    · right
      obtain ⟨w, hwU⟩ := Finset.nonempty_iff_ne_empty.mpr hU
      have hvU : v ∈ U := hup v w hwU (Or.inl ⟨rfl, hU_sub hwU⟩)
      refine ⟨hvU,
        isTopSubtree_of_upwardClosed l _ Finset.inter_subset_right ?_,
        isTopSubtree_of_upwardClosed r _ Finset.inter_subset_right ?_⟩
      · intro u z hz hanc
        exact Finset.mem_inter.mpr
          ⟨hup u z (Finset.mem_inter.mp hz).1 (Or.inr (Or.inl hanc)), isAncestorIn_left_mem hanc⟩
      · intro u z hz hanc
        exact Finset.mem_inter.mpr
          ⟨hup u z (Finset.mem_inter.mp hz).1 (Or.inr (Or.inr hanc)), isAncestorIn_left_mem hanc⟩

theorem mem_of_isTopSubtree_of_isAncestorIn {n : ℕ} :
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
          (mem_of_isTopSubtree_of_isAncestorIn hl (Finset.mem_inter.mpr ⟨hvU, hvL⟩) hL)).1
      · have hvR := isAncestorIn_mem_treeKeys _ _ hR
        exact (Finset.mem_inter.mp
          (mem_of_isTopSubtree_of_isAncestorIn hr (Finset.mem_inter.mpr ⟨hvU, hvR⟩) hR)).1

theorem isAncestorIn_treapAux_of_graftAux {n : ℕ} (prio : Fin n → ℕ)
    (T : BinaryTree (Fin n)) (hT_bst : IsBST T) (hT_keys : treeKeys T = Finset.univ) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)) (lo hi : Option (Fin n)) (u v : Fin n),
      S.card ≤ fuel → (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      (∀ k ∈ S, inOpenBounds lo hi k) →
      u ∈ S → v ∈ S →
      isAncestorIn u v (graftAux prio T fuel S lo hi) →
      isAncestorIn u v (treapAux prio fuel S)
  | 0, S, _, _, u, _, hfuel, _, _, huS, _, _ => by
    have : S = ∅ := Finset.card_eq_zero.mp (by omega); subst this
    exact absurd huS (Finset.notMem_empty u)
  | fuel + 1, S, lo, hi, u, v, hfuel, hlohi, hS_in, huS, hvS, hanc => by
    classical
    have hS : S.Nonempty := ⟨u, huS⟩
    simp only [graftAux_succ, treapAux_succ, hS, ↓reduceDIte, isAncestorIn_node_iff] at hanc ⊢
    set r := treapRoot prio hS with hr_def
    have hr : r ∈ S := hr_def ▸ treapRoot_mem prio hS
    have hr_bd := hS_in r hr
    have hlo_r : ∀ a ∈ lo, ∀ b ∈ some r, a < b := by
      intro a ha b hb; cases hb; exact hr_bd.1 a ha
    have hr_hi : ∀ a ∈ some r, ∀ b ∈ hi, a < b := by
      intro a ha b hb; cases ha; exact hr_bd.2 b hb
    have hL : (S.filter fun k ↦ k < r).card ≤ fuel := by
      have hlt : (S.filter fun k ↦ k < r).card < S.card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl _ (Finset.mem_filter.mp (hsub hr)).2⟩
      omega
    have hR : (S.filter fun k ↦ r < k).card ≤ fuel := by
      have hlt : (S.filter fun k ↦ r < k).card < S.card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl _ (Finset.mem_filter.mp (hsub hr)).2⟩
      omega
    have hL_in : ∀ k ∈ S.filter (fun k ↦ k < r), inOpenBounds lo (some r) k := by
      intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkS, hkr⟩
      exact ⟨(hS_in k hkS).1, fun b hb ↦ by cases hb; exact hkr⟩
    have hR_in : ∀ k ∈ S.filter (fun k ↦ r < k), inOpenBounds (some r) hi k := by
      intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkS, hrk⟩
      exact ⟨fun a ha ↦ by cases ha; exact hrk, (hS_in k hkS).2⟩
    rcases hanc with ⟨rfl, _⟩ | hancL | hancR
    · left; refine ⟨rfl, ?_⟩
      simp only [treeKeys_node, treeKeys_treapAux prio fuel _ hL,
        treeKeys_treapAux prio fuel _ hR, Finset.mem_insert, Finset.mem_union]
      rcases lt_trichotomy v r with hlt | rfl | hgt
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hvS, hlt⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hvS, hgt⟩))
    · right; left
      have huL : u ∈ S.filter (fun k ↦ k < r) := by
        have h1 := isAncestorIn_left_mem hancL
        rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ lo (some r) hL hlo_r hL_in,
          Finset.mem_filter] at h1
        exact Finset.mem_filter.mpr ⟨huS, h1.2.2 r (Option.mem_def.mpr rfl)⟩
      have hvL : v ∈ S.filter (fun k ↦ k < r) := by
        have h1 := isAncestorIn_mem_treeKeys u v hancL
        rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ lo (some r) hL hlo_r hL_in,
          Finset.mem_filter] at h1
        exact Finset.mem_filter.mpr ⟨hvS, h1.2.2 r (Option.mem_def.mpr rfl)⟩
      exact isAncestorIn_treapAux_of_graftAux prio T hT_bst hT_keys fuel _ lo (some r) u v
        hL hlo_r hL_in huL hvL hancL
    · right; right
      have huR : u ∈ S.filter (fun k ↦ r < k) := by
        have h1 := isAncestorIn_left_mem hancR
        rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ (some r) hi hR hr_hi hR_in,
          Finset.mem_filter] at h1
        exact Finset.mem_filter.mpr ⟨huS, h1.2.1 r (Option.mem_def.mpr rfl)⟩
      have hvR : v ∈ S.filter (fun k ↦ r < k) := by
        have h1 := isAncestorIn_mem_treeKeys u v hancR
        rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ (some r) hi hR hr_hi hR_in,
          Finset.mem_filter] at h1
        exact Finset.mem_filter.mpr ⟨hvS, h1.2.1 r (Option.mem_def.mpr rfl)⟩
      exact isAncestorIn_treapAux_of_graftAux prio T hT_bst hT_keys fuel _ (some r) hi u v
        hR hr_hi hR_in huR hvR hancR

theorem isAncestorIn_restrictBST_iff {n : ℕ} :
    ∀ (T : BinaryTree (Fin n)) (lo hi : Option (Fin n)) (u v : Fin n),
      IsBST T → (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      inOpenBounds lo hi u → inOpenBounds lo hi v →
      (isAncestorIn u v (restrictBST T lo hi) ↔ isAncestorIn u v T)
  | .nil, _, _, _, _, _, _, _, _ => Iff.rfl
  | .node r l r', lo, hi, u, v, hbst, hlohi, hu_bd, hv_bd => by
    rcases hbst with ⟨hl_lt, hr_gt, hbst_l, hbst_r⟩
    simp only [restrictBST]
    split_ifs with hr
    · have hlo_r : ∀ a ∈ lo, ∀ b ∈ some r, a < b := by
        intro a ha b hb; cases hb; exact hr.1 a ha
      have hr_hi : ∀ a ∈ some r, ∀ b ∈ hi, a < b := by
        intro a ha b hb; cases ha; exact hr.2 b hb
      simp only [isAncestorIn_node_iff]
      constructor
      · rintro (⟨hu_eq, hv⟩ | hL | hR)
        · left; refine ⟨hu_eq, ?_⟩
          simp only [treeKeys_node, treeKeys_restrictBST l lo (some r) hbst_l hlo_r,
            treeKeys_restrictBST r' (some r) hi hbst_r hr_hi,
            Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at hv ⊢
          rcases hv with rfl | ⟨hvL, _⟩ | ⟨hvR, _⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hvL)
          · exact Or.inr (Or.inr hvR)
        · have huL := isAncestorIn_left_mem hL
          have hvL := isAncestorIn_mem_treeKeys u v hL
          rw [treeKeys_restrictBST l lo (some r) hbst_l hlo_r, Finset.mem_filter] at huL hvL
          exact Or.inr (Or.inl
            ((isAncestorIn_restrictBST_iff l lo (some r) u v hbst_l hlo_r huL.2 hvL.2).mp hL))
        · have huR := isAncestorIn_left_mem hR
          have hvR := isAncestorIn_mem_treeKeys u v hR
          rw [treeKeys_restrictBST r' (some r) hi hbst_r hr_hi, Finset.mem_filter] at huR hvR
          exact Or.inr (Or.inr
            ((isAncestorIn_restrictBST_iff r' (some r) hi u v hbst_r hr_hi huR.2 hvR.2).mp hR))
      · rintro (⟨hu_eq, hv⟩ | hL | hR)
        · left; refine ⟨hu_eq, ?_⟩
          simp only [treeKeys_node, treeKeys_restrictBST l lo (some r) hbst_l hlo_r,
            treeKeys_restrictBST r' (some r) hi hbst_r hr_hi,
            Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at hv ⊢
          rcases hv with rfl | hvL | hvR
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hvL, hv_bd.1, fun b hb ↦ by cases hb; exact hl_lt v hvL⟩)
          · exact Or.inr (Or.inr ⟨hvR, fun a ha ↦ by cases ha; exact hr_gt v hvR, hv_bd.2⟩)
        · have huL := isAncestorIn_left_mem hL
          have hvL := isAncestorIn_mem_treeKeys u v hL
          have hu_bd' : inOpenBounds lo (some r) u :=
            ⟨hu_bd.1, fun b hb ↦ by cases hb; exact hl_lt u huL⟩
          have hv_bd' : inOpenBounds lo (some r) v :=
            ⟨hv_bd.1, fun b hb ↦ by cases hb; exact hl_lt v hvL⟩
          exact Or.inr (Or.inl
            ((isAncestorIn_restrictBST_iff l lo (some r) u v hbst_l hlo_r hu_bd' hv_bd').mpr hL))
        · have huR := isAncestorIn_left_mem hR
          have hvR := isAncestorIn_mem_treeKeys u v hR
          have hu_bd' : inOpenBounds (some r) hi u :=
            ⟨fun a ha ↦ by cases ha; exact hr_gt u huR, hu_bd.2⟩
          have hv_bd' : inOpenBounds (some r) hi v :=
            ⟨fun a ha ↦ by cases ha; exact hr_gt v hvR, hv_bd.2⟩
          exact Or.inr (Or.inr
            ((isAncestorIn_restrictBST_iff r' (some r) hi u v hbst_r hr_hi hu_bd' hv_bd').mpr hR))
    · cases lo with
      | some a =>
        simp only []
        split_ifs with hra
        · have har : r ≤ a := hra
          have hru : r < u := lt_of_le_of_lt har (hu_bd.1 a (Option.mem_def.mpr rfl))
          rw [isAncestorIn_restrictBST_iff r' (some a) hi u v hbst_r hlohi hu_bd hv_bd]
          simp only [isAncestorIn_node_iff]
          constructor
          · exact fun h ↦ Or.inr (Or.inr h)
          · rintro (⟨hu_eq, _⟩ | hL | hR)
            · subst hu_eq; exact absurd hru (lt_irrefl _)
            · exact absurd (hl_lt u (isAncestorIn_left_mem hL)) (not_lt.mpr (le_of_lt hru))
            · exact hR
        · have har : a < r := lt_of_not_ge hra
          have hex_hi : ∃ b ∈ hi, b ≤ r := by
            by_contra hno; push Not at hno
            exact hr ⟨fun x hx ↦ by cases hx; exact har, fun b hb ↦ hno b hb⟩
          rcases hex_hi with ⟨b, hb, hrb⟩
          have hur : u < r := lt_of_lt_of_le (hu_bd.2 b hb) hrb
          rw [isAncestorIn_restrictBST_iff l (some a) hi u v hbst_l hlohi hu_bd hv_bd]
          simp only [isAncestorIn_node_iff]
          constructor
          · exact fun h ↦ Or.inr (Or.inl h)
          · rintro (⟨hu_eq, _⟩ | hL | hR)
            · subst hu_eq; exact absurd hur (lt_irrefl _)
            · exact hL
            · exact absurd (hr_gt u (isAncestorIn_left_mem hR)) (not_lt.mpr (le_of_lt hur))
      | none =>
        have hex_hi : ∃ b ∈ hi, b ≤ r := by
          by_contra hno; push Not at hno
          exact hr ⟨fun _ h ↦ by simp at h, fun b hb ↦ hno b hb⟩
        rcases hex_hi with ⟨b, hb, hrb⟩
        have hur : u < r := lt_of_lt_of_le (hu_bd.2 b hb) hrb
        rw [isAncestorIn_restrictBST_iff l none hi u v hbst_l hlohi hu_bd hv_bd]
        simp only [isAncestorIn_node_iff]
        constructor
        · exact fun h ↦ Or.inr (Or.inl h)
        · rintro (⟨hu_eq, _⟩ | hL | hR)
          · subst hu_eq; exact absurd hur (lt_irrefl _)
          · exact hL
          · exact absurd (hr_gt u (isAncestorIn_left_mem hR)) (not_lt.mpr (le_of_lt hur))

theorem isAncestorIn_graftAux_iff_of_not_mem {n : ℕ} (prio : Fin n → ℕ)
    (T : BinaryTree (Fin n)) (hT_bst : IsBST T) (hT_keys : treeKeys T = Finset.univ) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)) (lo hi : Option (Fin n)) (u v : Fin n),
      S.card ≤ fuel → (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      (∀ k ∈ S, inOpenBounds lo hi k) →
      (∀ a b, b ∈ S → isAncestorIn a b (restrictBST T lo hi) → a ∈ S) →
      u ∉ S → v ∉ S → inOpenBounds lo hi u → inOpenBounds lo hi v →
      (isAncestorIn u v (graftAux prio T fuel S lo hi) ↔ isAncestorIn u v (restrictBST T lo hi))
  | 0, _, lo, hi, u, v, _, _, _, _, _, _, _, _ => Iff.rfl
  | fuel + 1, S, lo, hi, u, v, hfuel, hlohi, hS_in, hS_top, huS, hvS, hu_bd, hv_bd => by
    classical
    simp only [graftAux_succ]; split_ifs with hS
    · have hr := treapRoot_mem prio hS
      have hr_bd := hS_in _ hr
      have hur_ne : u ≠ treapRoot prio hS := fun h ↦ huS (h ▸ hr)
      have hvr_ne : v ≠ treapRoot prio hS := fun h ↦ hvS (h ▸ hr)
      have hlo_r : ∀ a ∈ lo, ∀ b ∈ some (treapRoot prio hS), a < b := by
        intro a ha b hb; cases hb; exact hr_bd.1 a ha
      have hr_hi : ∀ a ∈ some (treapRoot prio hS), ∀ b ∈ hi, a < b := by
        intro a ha b hb; cases ha; exact hr_bd.2 b hb
      have hL : (S.filter fun k ↦ k < treapRoot prio hS).card ≤ fuel := by
        have hlt : (S.filter fun k ↦ k < treapRoot prio hS).card < S.card :=
          Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
            lt_irrefl _ (Finset.mem_filter.mp (hsub hr)).2⟩
        omega
      have hR : (S.filter fun k ↦ treapRoot prio hS < k).card ≤ fuel := by
        have hlt : (S.filter fun k ↦ treapRoot prio hS < k).card < S.card :=
          Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
            lt_irrefl _ (Finset.mem_filter.mp (hsub hr)).2⟩
        omega
      have hL_in : ∀ k ∈ S.filter (fun k ↦ k < treapRoot prio hS),
          inOpenBounds lo (some (treapRoot prio hS)) k := by
        intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkS, hkr⟩
        exact ⟨(hS_in k hkS).1, fun b hb ↦ by cases hb; exact hkr⟩
      have hR_in : ∀ k ∈ S.filter (fun k ↦ treapRoot prio hS < k),
          inOpenBounds (some (treapRoot prio hS)) hi k := by
        intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkS, hrk⟩
        exact ⟨fun a ha ↦ by cases ha; exact hrk, (hS_in k hkS).2⟩
      have hL_top : ∀ a b, b ∈ S.filter (fun k ↦ k < treapRoot prio hS) →
          isAncestorIn a b (restrictBST T lo (some (treapRoot prio hS))) →
          a ∈ S.filter (fun k ↦ k < treapRoot prio hS) := by
        intro a b hb hanc_ab
        rcases Finset.mem_filter.mp hb with ⟨hbS, _⟩
        have ha_mem := isAncestorIn_left_mem hanc_ab
        rw [treeKeys_restrictBST T lo (some _) hT_bst hlo_r, Finset.mem_filter] at ha_mem
        have har : a < treapRoot prio hS := ha_mem.2.2 _ (Option.mem_def.mpr rfl)
        have ha_bd : inOpenBounds lo hi a :=
          ⟨ha_mem.2.1, fun c hc ↦ lt_trans har (hr_bd.2 c hc)⟩
        have hanc_T :=
          (isAncestorIn_restrictBST_iff T lo (some _) a b hT_bst hlo_r ha_mem.2 (hL_in b hb)).mp
            hanc_ab
        have haS := hS_top a b hbS
          ((isAncestorIn_restrictBST_iff T lo hi a b hT_bst hlohi ha_bd (hS_in b hbS)).mpr hanc_T)
        exact Finset.mem_filter.mpr ⟨haS, har⟩
      have hR_top : ∀ a b, b ∈ S.filter (fun k ↦ treapRoot prio hS < k) →
          isAncestorIn a b (restrictBST T (some (treapRoot prio hS)) hi) →
          a ∈ S.filter (fun k ↦ treapRoot prio hS < k) := by
        intro a b hb hanc_ab
        rcases Finset.mem_filter.mp hb with ⟨hbS, _⟩
        have ha_mem := isAncestorIn_left_mem hanc_ab
        rw [treeKeys_restrictBST T (some _) hi hT_bst hr_hi, Finset.mem_filter] at ha_mem
        have hra : treapRoot prio hS < a := ha_mem.2.1 _ (Option.mem_def.mpr rfl)
        have ha_bd : inOpenBounds lo hi a :=
          ⟨fun c hc ↦ lt_trans (hr_bd.1 c hc) hra, ha_mem.2.2⟩
        have hanc_T :=
          (isAncestorIn_restrictBST_iff T (some _) hi a b hT_bst hr_hi ha_mem.2 (hR_in b hb)).mp
            hanc_ab
        have haS := hS_top a b hbS
          ((isAncestorIn_restrictBST_iff T lo hi a b hT_bst hlohi ha_bd (hS_in b hbS)).mpr hanc_T)
        exact Finset.mem_filter.mpr ⟨haS, hra⟩
      have hbst_res := isBST_restrictBST T lo hi hT_bst hlohi
      have hkeys_res :
          treeKeys (restrictBST T lo hi) = Finset.univ.filter (inOpenBounds lo hi) := by
        rw [treeKeys_restrictBST T lo hi hT_bst hlohi, hT_keys]
      have hr_in_res : treapRoot prio hS ∈ treeKeys (restrictBST T lo hi) := by
        rw [hkeys_res]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_bd⟩
      rcases lt_or_gt_of_ne hur_ne with hur | hru
      · rcases lt_or_gt_of_ne hvr_ne with hvr | hrv
        · have hu_bd' : inOpenBounds lo (some (treapRoot prio hS)) u :=
            ⟨hu_bd.1, fun b hb ↦ by cases hb; exact hur⟩
          have hv_bd' : inOpenBounds lo (some (treapRoot prio hS)) v :=
            ⟨hv_bd.1, fun b hb ↦ by cases hb; exact hvr⟩
          simp only [isAncestorIn_node_iff, hur_ne, false_and, false_or]
          constructor
          · rintro (hancL | hancR)
            · rw [isAncestorIn_graftAux_iff_of_not_mem prio T hT_bst hT_keys fuel _ lo (some _) u v
                hL hlo_r hL_in hL_top (fun h ↦ huS (Finset.mem_filter.mp h).1)
                (fun h ↦ hvS (Finset.mem_filter.mp h).1) hu_bd' hv_bd'] at hancL
              exact (isAncestorIn_restrictBST_iff T lo hi u v hT_bst hlohi hu_bd hv_bd).mpr
                ((isAncestorIn_restrictBST_iff T lo (some _) u v hT_bst hlo_r hu_bd' hv_bd').mp
                  hancL)
            · exfalso
              have h1 := isAncestorIn_left_mem hancR
              rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ (some _) hi hR hr_hi hR_in,
                Finset.mem_filter] at h1
              exact not_lt.mpr (le_of_lt hur) (h1.2.1 _ (Option.mem_def.mpr rfl))
          · intro hanc
            left
            rw [isAncestorIn_graftAux_iff_of_not_mem prio T hT_bst hT_keys fuel _ lo (some _) u v
              hL hlo_r hL_in hL_top (fun h ↦ huS (Finset.mem_filter.mp h).1)
              (fun h ↦ hvS (Finset.mem_filter.mp h).1) hu_bd' hv_bd',
              isAncestorIn_restrictBST_iff T lo (some _) u v hT_bst hlo_r hu_bd' hv_bd']
            exact (isAncestorIn_restrictBST_iff T lo hi u v hT_bst hlohi hu_bd hv_bd).mp hanc
        · simp only [isAncestorIn_node_iff, hur_ne, false_and, false_or]
          constructor
          · rintro (hancL | hancR)
            · exfalso
              have h1 := isAncestorIn_mem_treeKeys u v hancL
              rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ lo (some _) hL hlo_r hL_in,
                Finset.mem_filter] at h1
              exact not_lt.mpr (le_of_lt hrv) (h1.2.2 _ (Option.mem_def.mpr rfl))
            · exfalso
              have h1 := isAncestorIn_left_mem hancR
              rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ (some _) hi hR hr_hi hR_in,
                Finset.mem_filter] at h1
              exact not_lt.mpr (le_of_lt hur) (h1.2.1 _ (Option.mem_def.mpr rfl))
          · intro hanc
            exfalso
            have hnot : ∀ (B : BinaryTree (Fin n)), IsBST B →
                treapRoot prio hS ∈ treeKeys B →
                (∀ a, isAncestorIn a (treapRoot prio hS) B → a ∈ S) →
                ¬ isAncestorIn u v B := by
              intro B
              induction B with
              | nil => intro _ h _ _; exact absurd h (Finset.notMem_empty _)
              | node w l r' ihl ihr =>
                intro hB hw hanc_r hancB
                rcases hB with ⟨hwL, hwR, hBl, hBr⟩
                simp only [isAncestorIn_node_iff] at hancB
                rcases hancB with ⟨hu_eq, _⟩ | hL' | hR'
                · exact huS (hanc_r u
                    ((isAncestorIn_node_iff u (treapRoot prio hS) w l r').mpr
                      (Or.inl ⟨hu_eq, hw⟩)))
                · have hvL := isAncestorIn_mem_treeKeys u v hL'
                  have hr_lt_w := lt_trans hrv (hwL v hvL)
                  simp only [treeKeys_node, Finset.mem_insert, Finset.mem_union] at hw
                  rcases hw with rfl | hrL | hrR
                  · exact lt_irrefl _ hr_lt_w
                  · refine ihl hBl hrL (fun a ha ↦ hanc_r a ?_) hL'
                    exact (isAncestorIn_node_iff a (treapRoot prio hS) w l r').mpr
                      (Or.inr (Or.inl ha))
                  · exact lt_irrefl _ (lt_trans hr_lt_w (hwR _ hrR))
                · have huR := isAncestorIn_left_mem hR'
                  have hw_lt_r := lt_trans (hwR u huR) hur
                  simp only [treeKeys_node, Finset.mem_insert, Finset.mem_union] at hw
                  rcases hw with rfl | hrL | hrR
                  · exact lt_irrefl _ hw_lt_r
                  · exact lt_irrefl _ (lt_trans (hwL _ hrL) hw_lt_r)
                  · refine ihr hBr hrR (fun a ha ↦ hanc_r a ?_) hR'
                    exact (isAncestorIn_node_iff a (treapRoot prio hS) w l r').mpr
                      (Or.inr (Or.inr ha))
            exact hnot (restrictBST T lo hi) hbst_res hr_in_res
              (fun a ha ↦ hS_top a (treapRoot prio hS) hr ha) hanc
      · rcases lt_or_gt_of_ne hvr_ne with hvr | hrv
        · simp only [isAncestorIn_node_iff, hur_ne, false_and, false_or]
          constructor
          · rintro (hancL | hancR)
            · exfalso
              have h1 := isAncestorIn_left_mem hancL
              rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ lo (some _) hL hlo_r hL_in,
                Finset.mem_filter] at h1
              exact not_lt.mpr (le_of_lt hru) (h1.2.2 _ (Option.mem_def.mpr rfl))
            · exfalso
              have h1 := isAncestorIn_mem_treeKeys u v hancR
              rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ (some _) hi hR hr_hi hR_in,
                Finset.mem_filter] at h1
              exact not_lt.mpr (le_of_lt hvr) (h1.2.1 _ (Option.mem_def.mpr rfl))
          · intro hanc
            exfalso
            have hnot : ∀ (B : BinaryTree (Fin n)), IsBST B →
                treapRoot prio hS ∈ treeKeys B →
                (∀ a, isAncestorIn a (treapRoot prio hS) B → a ∈ S) →
                ¬ isAncestorIn u v B := by
              intro B
              induction B with
              | nil => intro _ h _ _; exact absurd h (Finset.notMem_empty _)
              | node w l r' ihl ihr =>
                intro hB hw hanc_r hancB
                rcases hB with ⟨hwL, hwR, hBl, hBr⟩
                simp only [isAncestorIn_node_iff] at hancB
                rcases hancB with ⟨hu_eq, _⟩ | hL' | hR'
                · exact huS (hanc_r u
                    ((isAncestorIn_node_iff u (treapRoot prio hS) w l r').mpr
                      (Or.inl ⟨hu_eq, hw⟩)))
                · have huL := isAncestorIn_left_mem hL'
                  have hr_lt_w := lt_trans hru (hwL u huL)
                  simp only [treeKeys_node, Finset.mem_insert, Finset.mem_union] at hw
                  rcases hw with rfl | hrL | hrR
                  · exact lt_irrefl _ hr_lt_w
                  · refine ihl hBl hrL (fun a ha ↦ hanc_r a ?_) hL'
                    exact (isAncestorIn_node_iff a (treapRoot prio hS) w l r').mpr
                      (Or.inr (Or.inl ha))
                  · exact lt_irrefl _ (lt_trans hr_lt_w (hwR _ hrR))
                · have hvR := isAncestorIn_mem_treeKeys u v hR'
                  have hw_lt_r := lt_trans (hwR v hvR) hvr
                  simp only [treeKeys_node, Finset.mem_insert, Finset.mem_union] at hw
                  rcases hw with rfl | hrL | hrR
                  · exact lt_irrefl _ hw_lt_r
                  · exact lt_irrefl _ (lt_trans (hwL _ hrL) hw_lt_r)
                  · refine ihr hBr hrR (fun a ha ↦ hanc_r a ?_) hR'
                    exact (isAncestorIn_node_iff a (treapRoot prio hS) w l r').mpr
                      (Or.inr (Or.inr ha))
            exact hnot (restrictBST T lo hi) hbst_res hr_in_res
              (fun a ha ↦ hS_top a (treapRoot prio hS) hr ha) hanc
        · have hu_bd' : inOpenBounds (some (treapRoot prio hS)) hi u :=
            ⟨fun a ha ↦ by cases ha; exact hru, hu_bd.2⟩
          have hv_bd' : inOpenBounds (some (treapRoot prio hS)) hi v :=
            ⟨fun a ha ↦ by cases ha; exact hrv, hv_bd.2⟩
          simp only [isAncestorIn_node_iff, hur_ne, false_and, false_or]
          constructor
          · rintro (hancL | hancR)
            · exfalso
              have h1 := isAncestorIn_left_mem hancL
              rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ lo (some _) hL hlo_r hL_in,
                Finset.mem_filter] at h1
              exact not_lt.mpr (le_of_lt hru) (h1.2.2 _ (Option.mem_def.mpr rfl))
            · rw [isAncestorIn_graftAux_iff_of_not_mem prio T hT_bst hT_keys fuel _ (some _) hi u v
                hR hr_hi hR_in hR_top (fun h ↦ huS (Finset.mem_filter.mp h).1)
                (fun h ↦ hvS (Finset.mem_filter.mp h).1) hu_bd' hv_bd'] at hancR
              exact (isAncestorIn_restrictBST_iff T lo hi u v hT_bst hlohi hu_bd hv_bd).mpr
                ((isAncestorIn_restrictBST_iff T (some _) hi u v hT_bst hr_hi hu_bd' hv_bd').mp
                  hancR)
          · intro hanc
            right
            rw [isAncestorIn_graftAux_iff_of_not_mem prio T hT_bst hT_keys fuel _ (some _) hi u v
              hR hr_hi hR_in hR_top (fun h ↦ huS (Finset.mem_filter.mp h).1)
              (fun h ↦ hvS (Finset.mem_filter.mp h).1) hu_bd' hv_bd',
              isAncestorIn_restrictBST_iff T (some _) hi u v hT_bst hr_hi hu_bd' hv_bd']
            exact (isAncestorIn_restrictBST_iff T lo hi u v hT_bst hlohi hu_bd hv_bd).mp hanc
    · exact Iff.rfl

theorem exists_boundary_in_graftAux {n : ℕ} (prio : Fin n → ℕ) (T : BinaryTree (Fin n))
    (hT_bst : IsBST T) (hT_keys : treeKeys T = Finset.univ) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)) (lo hi : Option (Fin n)) (u y : Fin n),
      S.card ≤ fuel → (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      (∀ k ∈ S, inOpenBounds lo hi k) →
      u ∈ S → y ∉ S → inOpenBounds lo hi y →
      isAncestorIn u y (graftAux prio T fuel S lo hi) →
      ∃ z ∈ S, isAncestorIn u z (treapAux prio fuel S) ∧
        isAncestorIn z y (graftAux prio T fuel S lo hi)
  | 0, S, _, _, u, _, hfuel, _, _, huS, _, _, _ => by
    have : S = ∅ := Finset.card_eq_zero.mp (by omega); subst this
    exact absurd huS (Finset.notMem_empty u)
  | fuel + 1, S, lo, hi, u, y, hfuel, hlohi, hS_in, huS, hyS, hy_bd, hanc => by
    classical
    have hS : S.Nonempty := ⟨u, huS⟩
    simp only [graftAux_succ, treapAux_succ, hS, ↓reduceDIte, isAncestorIn_node_iff] at hanc ⊢
    set r := treapRoot prio hS with hr_def
    have hr : r ∈ S := hr_def ▸ treapRoot_mem prio hS
    have hr_bd := hS_in r hr
    have hlo_r : ∀ a ∈ lo, ∀ b ∈ some r, a < b := by
      intro a ha b hb; cases hb; exact hr_bd.1 a ha
    have hr_hi : ∀ a ∈ some r, ∀ b ∈ hi, a < b := by
      intro a ha b hb; cases ha; exact hr_bd.2 b hb
    have hL : (S.filter fun k ↦ k < r).card ≤ fuel := by
      have hlt : (S.filter fun k ↦ k < r).card < S.card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl _ (Finset.mem_filter.mp (hsub hr)).2⟩
      omega
    have hR : (S.filter fun k ↦ r < k).card ≤ fuel := by
      have hlt : (S.filter fun k ↦ r < k).card < S.card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl _ (Finset.mem_filter.mp (hsub hr)).2⟩
      omega
    have hL_in : ∀ k ∈ S.filter (fun k ↦ k < r), inOpenBounds lo (some r) k := by
      intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkS, hkr⟩
      exact ⟨(hS_in k hkS).1, fun b hb ↦ by cases hb; exact hkr⟩
    have hR_in : ∀ k ∈ S.filter (fun k ↦ r < k), inOpenBounds (some r) hi k := by
      intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkS, hrk⟩
      exact ⟨fun a ha ↦ by cases ha; exact hrk, (hS_in k hkS).2⟩
    rcases hanc with ⟨rfl, hy⟩ | hancL | hancR
    · exact ⟨r, huS, Or.inl ⟨rfl, by simp⟩, Or.inl ⟨rfl, hy⟩⟩
    · have hu_memL := isAncestorIn_left_mem hancL
      have hy_memL := isAncestorIn_mem_treeKeys u y hancL
      rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ lo (some r) hL hlo_r hL_in,
        Finset.mem_filter] at hu_memL hy_memL
      have huL : u ∈ S.filter (fun k ↦ k < r) :=
        Finset.mem_filter.mpr ⟨huS, hu_memL.2.2 r (Option.mem_def.mpr rfl)⟩
      have hyL : y ∉ S.filter (fun k ↦ k < r) := fun h ↦ hyS (Finset.mem_filter.mp h).1
      rcases exists_boundary_in_graftAux prio T hT_bst hT_keys fuel _ lo (some r) u y
        hL hlo_r hL_in huL hyL hy_memL.2 hancL with ⟨z, hzL, hanc_uz, hanc_zy⟩
      exact ⟨z, (Finset.mem_filter.mp hzL).1, Or.inr (Or.inl hanc_uz), Or.inr (Or.inl hanc_zy)⟩
    · have hu_memR := isAncestorIn_left_mem hancR
      have hy_memR := isAncestorIn_mem_treeKeys u y hancR
      rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ (some r) hi hR hr_hi hR_in,
        Finset.mem_filter] at hu_memR hy_memR
      have huR : u ∈ S.filter (fun k ↦ r < k) :=
        Finset.mem_filter.mpr ⟨huS, hu_memR.2.1 r (Option.mem_def.mpr rfl)⟩
      have hyR : y ∉ S.filter (fun k ↦ r < k) := fun h ↦ hyS (Finset.mem_filter.mp h).1
      rcases exists_boundary_in_graftAux prio T hT_bst hT_keys fuel _ (some r) hi u y
        hR hr_hi hR_in huR hyR hy_memR.2 hancR with ⟨z, hzR, hanc_uz, hanc_zy⟩
      exact ⟨z, (Finset.mem_filter.mp hzR).1, Or.inr (Or.inr hanc_uz), Or.inr (Or.inr hanc_zy)⟩


end Papers.arxiv_2310_04236
