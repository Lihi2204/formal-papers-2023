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
# BST Top-Subtree Restriction and Treap Grafting (Section 3.1)

Formalization of open-interval BST restriction (`restrictBST`), top-subtree treap grafting
(`graftTreap`), and invariance of hanging subtrees (`hangingSubtrees_graftTreap`) used in the
Demaine–Harmon–Iacono–Kane–Pătrașcu geometric-to-BST simulation.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-- Strict open-interval membership `(lo, hi)` in `Fin n`, where `none` denotes `-∞` or `+∞`. -/
def inOpenBounds {n : ℕ} (lo hi : Option (Fin n)) (k : Fin n) : Prop :=
  (∀ a ∈ lo, a < k) ∧ (∀ b ∈ hi, k < b)

theorem inOpenBounds_iff {n : ℕ} (lo hi : Option (Fin n)) (k : Fin n) :
    inOpenBounds lo hi k ↔ (∀ a ∈ lo, a < k) ∧ (∀ b ∈ hi, k < b) := Iff.rfl

instance instDecidablePredInOpenBounds {n : ℕ} (lo hi : Option (Fin n)) :
    DecidablePred (inOpenBounds lo hi) :=
  fun k ↦ inferInstanceAs (Decidable ((∀ a ∈ lo, a < k) ∧ (∀ b ∈ hi, k < b)))

/-- Restrict a binary search tree `T` to keys lying strictly in `(lo, hi)`. -/
def restrictBST {n : ℕ} :
    BinaryTree (Fin n) → Option (Fin n) → Option (Fin n) → BinaryTree (Fin n)
  | .nil, _, _ => .nil
  | .node v l r, lo, hi =>
    if _ : inOpenBounds lo hi v then
      .node v (restrictBST l lo (some v)) (restrictBST r (some v) hi)
    else
      match lo with
      | some a => if v ≤ a then restrictBST r lo hi else restrictBST l lo hi
      | none => restrictBST l lo hi

/-- The keys of `restrictBST T lo hi` are precisely the keys of `T` in `(lo, hi)`. -/
theorem treeKeys_restrictBST {n : ℕ} :
    ∀ (T : BinaryTree (Fin n)) (lo hi : Option (Fin n)),
      IsBST T → (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      treeKeys (restrictBST T lo hi) = (treeKeys T).filter (inOpenBounds lo hi)
  | .nil, _, _, _, _ => by simp [restrictBST]
  | .node v l r, lo, hi, hbst, hlohi => by
    rcases hbst with ⟨hl_lt, hr_gt, hbst_l, hbst_r⟩
    simp only [restrictBST]
    split_ifs with hv
    · have hlo_v : ∀ a ∈ lo, ∀ b ∈ some v, a < b := by
        intro a ha b hb; cases hb; exact hv.1 a ha
      have hv_hi : ∀ a ∈ some v, ∀ b ∈ hi, a < b := by
        intro a ha b hb; cases ha; exact hv.2 b hb
      simp only [treeKeys_node, treeKeys_restrictBST l lo (some v) hbst_l hlo_v,
        treeKeys_restrictBST r (some v) hi hbst_r hv_hi]
      ext k
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, inOpenBounds,
        Option.mem_def, Option.some.injEq, forall_eq']
      constructor
      · rintro (rfl | ⟨hkL, hlo, hkv⟩ | ⟨hkR, hvk, hhi⟩)
        · exact ⟨Or.inl rfl, hv.1, hv.2⟩
        · exact ⟨Or.inr (Or.inl hkL), hlo, fun b hb ↦ lt_trans hkv (hv.2 b hb)⟩
        · exact ⟨Or.inr (Or.inr hkR), fun a ha ↦ lt_trans (hv.1 a ha) hvk, hhi⟩
      · rintro ⟨rfl | hkL | hkR, hlo, hhi⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hkL, hlo, hl_lt k hkL⟩)
        · exact Or.inr (Or.inr ⟨hkR, hr_gt k hkR, hhi⟩)
    · cases lo with
      | some a =>
        simp only []
        split_ifs with hva
        · have heq : (treeKeys (.node v l r)).filter (inOpenBounds (some a) hi) =
              (treeKeys r).filter (inOpenBounds (some a) hi) := by
            ext k
            simp only [treeKeys_node, Finset.mem_filter,
              inOpenBounds, Option.mem_def, Option.some.injEq, forall_eq']
            constructor
            · rintro ⟨hk, hak, hhi⟩
              rcases Finset.mem_insert.mp hk with rfl | hkLR
              · exact absurd hak (not_lt.mpr hva)
              · rcases Finset.mem_union.mp hkLR with hkL | hkR
                · exact absurd (lt_of_lt_of_le (hl_lt k hkL) hva) (not_lt.mpr (le_of_lt hak))
                · exact ⟨hkR, hak, hhi⟩
            · rintro ⟨hkR, hak, hhi⟩
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hkR), hak, hhi⟩
          rw [heq]
          exact treeKeys_restrictBST r (some a) hi hbst_r hlohi
        · have hav : a < v := lt_of_not_ge hva
          have hhi_v : ∃ b ∈ hi, b ≤ v := by
            by_contra hno; push Not at hno
            exact hv ⟨fun x hx ↦ by cases hx; exact hav, fun b hb ↦ hno b hb⟩
          rcases hhi_v with ⟨b₀, hb₀, hvb₀⟩
          have heq : (treeKeys (.node v l r)).filter (inOpenBounds (some a) hi) =
              (treeKeys l).filter (inOpenBounds (some a) hi) := by
            ext k
            simp only [treeKeys_node, Finset.mem_filter,
              inOpenBounds, Option.mem_def, Option.some.injEq, forall_eq']
            constructor
            · rintro ⟨hk, hak, hhi⟩
              rcases Finset.mem_insert.mp hk with rfl | hkLR
              · exact absurd (hhi b₀ hb₀) (not_lt.mpr hvb₀)
              · rcases Finset.mem_union.mp hkLR with hkL | hkR
                · exact ⟨hkL, hak, hhi⟩
                · exact absurd (lt_trans (hr_gt k hkR) (hhi b₀ hb₀)) (not_lt.mpr hvb₀)
            · rintro ⟨hkL, hak, hhi⟩
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hkL), hak, hhi⟩
          rw [heq]
          exact treeKeys_restrictBST l (some a) hi hbst_l hlohi
      | none =>
        have hhi_v : ∃ b ∈ hi, b ≤ v := by
          by_contra hno; push Not at hno
          exact hv ⟨fun _ h ↦ by simp at h, fun b hb ↦ hno b hb⟩
        rcases hhi_v with ⟨b₀, hb₀, hvb₀⟩
        have heq : (treeKeys (.node v l r)).filter (inOpenBounds none hi) =
            (treeKeys l).filter (inOpenBounds none hi) := by
          ext k
          simp only [treeKeys_node, Finset.mem_filter,
            inOpenBounds, Option.mem_def]
          constructor
          · rintro ⟨hk, hlo, hhi⟩
            rcases Finset.mem_insert.mp hk with rfl | hkLR
            · exact absurd (hhi b₀ hb₀) (not_lt.mpr hvb₀)
            · rcases Finset.mem_union.mp hkLR with hkL | hkR
              · exact ⟨hkL, hlo, hhi⟩
              · exact absurd (lt_trans (hr_gt k hkR) (hhi b₀ hb₀)) (not_lt.mpr hvb₀)
          · rintro ⟨hkL, hlo, hhi⟩
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hkL), hlo, hhi⟩
        rw [heq]
        exact treeKeys_restrictBST l none hi hbst_l hlohi

/-- Restricting a BST to `(lo, hi)` preserves the BST invariant. -/
theorem isBST_restrictBST {n : ℕ} :
    ∀ (T : BinaryTree (Fin n)) (lo hi : Option (Fin n)),
      IsBST T → (∀ a ∈ lo, ∀ b ∈ hi, a < b) → IsBST (restrictBST T lo hi)
  | .nil, _, _, _, _ => trivial
  | .node v l r, lo, hi, hbst, hlohi => by
    rcases hbst with ⟨hl_lt, hr_gt, hbst_l, hbst_r⟩
    simp only [restrictBST]
    split_ifs with hv
    · have hlo_v : ∀ a ∈ lo, ∀ b ∈ some v, a < b := by
        intro a ha b hb; cases hb; exact hv.1 a ha
      have hv_hi : ∀ a ∈ some v, ∀ b ∈ hi, a < b := by
        intro a ha b hb; cases ha; exact hv.2 b hb
      refine ⟨?_, ?_, isBST_restrictBST l lo (some v) hbst_l hlo_v,
        isBST_restrictBST r (some v) hi hbst_r hv_hi⟩
      · intro u hu
        rw [treeKeys_restrictBST l lo (some v) hbst_l hlo_v, Finset.mem_filter] at hu
        exact hl_lt u hu.1
      · intro w hw
        rw [treeKeys_restrictBST r (some v) hi hbst_r hv_hi, Finset.mem_filter] at hw
        exact hr_gt w hw.1
    · cases lo with
      | some a =>
        simp only []
        split_ifs
        · exact isBST_restrictBST r (some a) hi hbst_r hlohi
        · exact isBST_restrictBST l (some a) hi hbst_l hlohi
      | none => exact isBST_restrictBST l none hi hbst_l hlohi

/-- When all keys of a BST `T` lie in `(lo, hi)`, `restrictBST T lo hi = T`. -/
theorem restrictBST_eq_self {n : ℕ} :
    ∀ (T : BinaryTree (Fin n)) (lo hi : Option (Fin n)),
      IsBST T → (∀ k ∈ treeKeys T, inOpenBounds lo hi k) → restrictBST T lo hi = T
  | .nil, _, _, _, _ => rfl
  | .node v l r, lo, hi, hbst, hall => by
    rcases hbst with ⟨hl_lt, hr_gt, hbst_l, hbst_r⟩
    have hv : inOpenBounds lo hi v := hall v (Finset.mem_insert_self v _)
    simp only [restrictBST, hv, ↓reduceDIte]
    congr 1
    · refine restrictBST_eq_self l lo (some v) hbst_l fun k hk ↦ ?_
      have hk' := hall k (Finset.mem_insert_of_mem (Finset.mem_union_left _ hk))
      exact ⟨hk'.1, fun b hb ↦ by cases hb; exact hl_lt k hk⟩
    · refine restrictBST_eq_self r (some v) hi hbst_r fun k hk ↦ ?_
      have hk' := hall k (Finset.mem_insert_of_mem (Finset.mem_union_right _ hk))
      exact ⟨fun a ha ↦ by cases ha; exact hr_gt k hk, hk'.2⟩

/-- Recursive helper replacing the top subtree `S` in `(lo, hi)` by a treap on `S` and
attaching restricted subtrees `restrictBST T lo' hi'` at the boundary intervals. -/
noncomputable def graftAux {n : ℕ} (prio : Fin n → ℕ) (T : BinaryTree (Fin n)) :
    ℕ → Finset (Fin n) → Option (Fin n) → Option (Fin n) → BinaryTree (Fin n)
  | 0, _, lo, hi => restrictBST T lo hi
  | fuel + 1, S, lo, hi =>
    by
      classical
      exact if hS : S.Nonempty then
        let r := treapRoot prio hS
        .node r (graftAux prio T fuel (S.filter fun k ↦ k < r) lo (some r))
          (graftAux prio T fuel (S.filter fun k ↦ r < k) (some r) hi)
      else restrictBST T lo hi

@[simp]
theorem graftAux_zero {n : ℕ} (prio : Fin n → ℕ) (T : BinaryTree (Fin n))
    (S : Finset (Fin n)) (lo hi : Option (Fin n)) :
    graftAux prio T 0 S lo hi = restrictBST T lo hi := rfl

theorem graftAux_succ {n : ℕ} (prio : Fin n → ℕ) (T : BinaryTree (Fin n))
    (fuel : ℕ) (S : Finset (Fin n)) (lo hi : Option (Fin n)) :
    graftAux prio T (fuel + 1) S lo hi =
      by
        classical
        exact if hS : S.Nonempty then
          let r := treapRoot prio hS
          .node r (graftAux prio T fuel (S.filter fun k ↦ k < r) lo (some r))
            (graftAux prio T fuel (S.filter fun k ↦ r < k) (some r) hi)
        else restrictBST T lo hi := rfl

/-- Graft a treap with priority `prio` on top subtree `U` onto the hanging subtrees of `T`. -/
noncomputable def graftTreap {n : ℕ} (prio : Fin n → ℕ) (T : BinaryTree (Fin n))
    (U : Finset (Fin n)) : BinaryTree (Fin n) :=
  graftAux prio T U.card U none none

theorem graftTreap_def {n : ℕ} (prio : Fin n → ℕ) (T : BinaryTree (Fin n))
    (U : Finset (Fin n)) :
    graftTreap prio T U = graftAux prio T U.card U none none := rfl

private theorem treapRoot_split_bounds {n : ℕ} (prio : Fin n → ℕ) {fuel : ℕ}
    {S : Finset (Fin n)} (hfuel : S.card ≤ fuel + 1) (hS : S.Nonempty)
    {lo hi : Option (Fin n)} (hS_in : ∀ k ∈ S, inOpenBounds lo hi k) :
    let r := treapRoot prio hS
    (∀ a ∈ lo, ∀ b ∈ some r, a < b) ∧
    (∀ a ∈ some r, ∀ b ∈ hi, a < b) ∧
    (S.filter fun k ↦ k < r).card ≤ fuel ∧
    (S.filter fun k ↦ r < k).card ≤ fuel ∧
    (∀ k ∈ S.filter fun k ↦ k < r, inOpenBounds lo (some r) k) ∧
    (∀ k ∈ S.filter fun k ↦ r < k, inOpenBounds (some r) hi k) := by
  have hr := treapRoot_mem prio hS
  have hr_bd := hS_in _ hr
  refine ⟨fun a ha b hb ↦ by cases hb; exact hr_bd.1 a ha,
    fun a ha b hb ↦ by cases ha; exact hr_bd.2 b hb, ?_, ?_, ?_, ?_⟩
  · have hlt : (S.filter fun k ↦ k < treapRoot prio hS).card < S.card :=
      Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
        lt_irrefl _ (Finset.mem_filter.mp (hsub hr)).2⟩
    omega
  · have hlt : (S.filter fun k ↦ treapRoot prio hS < k).card < S.card :=
      Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
        lt_irrefl _ (Finset.mem_filter.mp (hsub hr)).2⟩
    omega
  · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkS, hkr⟩
    exact ⟨(hS_in k hkS).1, fun b hb ↦ by cases hb; exact hkr⟩
  · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkS, hrk⟩
    exact ⟨fun a ha ↦ by cases ha; exact hrk, (hS_in k hkS).2⟩

/-- The keys of `graftAux prio T fuel S lo hi` are all elements of `(lo, hi)`. -/
theorem treeKeys_graftAux {n : ℕ} (prio : Fin n → ℕ) (T : BinaryTree (Fin n))
    (hT_bst : IsBST T) (hT_keys : treeKeys T = Finset.univ) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)) (lo hi : Option (Fin n)),
      S.card ≤ fuel → (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      (∀ k ∈ S, inOpenBounds lo hi k) →
      treeKeys (graftAux prio T fuel S lo hi) = Finset.univ.filter (inOpenBounds lo hi)
  | 0, S, lo, hi, _, hlohi, _ => by
    simp only [graftAux, treeKeys_restrictBST T lo hi hT_bst hlohi, hT_keys]
  | fuel + 1, S, lo, hi, hfuel, hlohi, hS_in => by
    classical
    simp only [graftAux]
    split_ifs with hS
    · have hr := treapRoot_mem prio hS
      have hr_bd := hS_in _ hr
      rcases treapRoot_split_bounds prio hfuel hS hS_in with
        ⟨hlo_r, hr_hi, hL_card, hR_card, hL_in, hR_in⟩
      simp only [treeKeys_node,
        treeKeys_graftAux prio T hT_bst hT_keys fuel _ lo (some _) hL_card hlo_r hL_in,
        treeKeys_graftAux prio T hT_bst hT_keys fuel _ (some _) hi hR_card hr_hi hR_in]
      ext k
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, inOpenBounds, Option.mem_def, Option.some.injEq, forall_eq']
      constructor
      · rintro (rfl | ⟨hlo, hkr⟩ | ⟨hrk, hhi⟩)
        · exact hr_bd
        · exact ⟨hlo, fun b hb ↦ lt_trans hkr (hr_bd.2 b hb)⟩
        · exact ⟨fun a ha ↦ lt_trans (hr_bd.1 a ha) hrk, hhi⟩
      · rintro ⟨hlo, hhi⟩
        rcases lt_trichotomy k (treapRoot prio hS) with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hlo, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hgt, hhi⟩)
    · simp only [treeKeys_restrictBST T lo hi hT_bst hlohi, hT_keys]

/-- `graftAux prio T fuel S lo hi` is a valid BST. -/
theorem isBST_graftAux {n : ℕ} (prio : Fin n → ℕ) (T : BinaryTree (Fin n))
    (hT_bst : IsBST T) (hT_keys : treeKeys T = Finset.univ) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)) (lo hi : Option (Fin n)),
      S.card ≤ fuel → (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      (∀ k ∈ S, inOpenBounds lo hi k) →
      IsBST (graftAux prio T fuel S lo hi)
  | 0, _, lo, hi, _, hlohi, _ => isBST_restrictBST T lo hi hT_bst hlohi
  | fuel + 1, S, lo, hi, hfuel, hlohi, hS_in => by
    classical
    simp only [graftAux]
    split_ifs with hS
    · rcases treapRoot_split_bounds prio hfuel hS hS_in with
        ⟨hlo_r, hr_hi, hL_card, hR_card, hL_in, hR_in⟩
      refine ⟨?_, ?_,
        isBST_graftAux prio T hT_bst hT_keys fuel _ lo (some _) hL_card hlo_r hL_in,
        isBST_graftAux prio T hT_bst hT_keys fuel _ (some _) hi hR_card hr_hi hR_in⟩
      · intro u hu
        rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ lo (some _) hL_card hlo_r hL_in,
          Finset.mem_filter] at hu
        exact hu.2.2 _ rfl
      · intro w hw
        rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ (some _) hi hR_card hr_hi hR_in,
          Finset.mem_filter] at hw
        exact hw.2.1 _ rfl
    · exact isBST_restrictBST T lo hi hT_bst hlohi

private theorem treeKeys_eq_empty_iff {n : ℕ} :
    ∀ (T : BinaryTree (Fin n)), treeKeys T = ∅ ↔ T = .nil
  | .nil => by simp [treeKeys]
  | .node v l r => by simp [treeKeys]

private theorem restrictBST_eq_nil_of_empty {n : ℕ} (T : BinaryTree (Fin n))
    (lo hi : Option (Fin n)) (hT_bst : IsBST T) (hlohi : ∀ a ∈ lo, ∀ b ∈ hi, a < b)
    (hemp : (treeKeys T).filter (inOpenBounds lo hi) = ∅) :
    restrictBST T lo hi = .nil := by
  rw [← treeKeys_eq_empty_iff, treeKeys_restrictBST T lo hi hT_bst hlohi, hemp]

private theorem restrictBST_restrictBST {n : ℕ} :
    ∀ (T : BinaryTree (Fin n)) (lo hi lo' hi' : Option (Fin n)),
      IsBST T →
      (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      (∀ a ∈ lo', ∀ b ∈ hi', a < b) →
      (∀ k : Fin n, inOpenBounds lo' hi' k → inOpenBounds lo hi k) →
      restrictBST (restrictBST T lo hi) lo' hi' = restrictBST T lo' hi'
  | .nil, _, _, _, _, _, _, _, _ => rfl
  | .node v l r, lo, hi, lo', hi', hbst, hlohi, hlohi', hsub => by
    by_cases hemp : (treeKeys (.node v l r)).filter (inOpenBounds lo' hi') = ∅
    · have hemp1 :
          (treeKeys (restrictBST (.node v l r) lo hi)).filter (inOpenBounds lo' hi') = ∅ := by
        rw [treeKeys_restrictBST _ lo hi hbst hlohi]
        ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hk hbd'
        have hk' : k ∈ (treeKeys (.node v l r)).filter (inOpenBounds lo' hi') :=
          Finset.mem_filter.mpr ⟨hk.1, hbd'⟩
        rw [hemp] at hk'; exact Finset.notMem_empty k hk'
      rw [restrictBST_eq_nil_of_empty _ lo' hi' (isBST_restrictBST _ lo hi hbst hlohi) hlohi' hemp1,
        restrictBST_eq_nil_of_empty _ lo' hi' hbst hlohi' hemp]
    · obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      rcases Finset.mem_filter.mp hk₀ with ⟨hk₀_mem, hk₀_bd'⟩
      have hk₀_bd : inOpenBounds lo hi k₀ := hsub k₀ hk₀_bd'
      rcases hbst with ⟨hl_lt, hr_gt, hbst_l, hbst_r⟩
      by_cases hv : inOpenBounds lo hi v
      · by_cases hv' : inOpenBounds lo' hi' v
        · simp only [restrictBST, dite_eq_left hv, dite_eq_left hv']
          have hlo_v : ∀ a ∈ lo, ∀ b ∈ some v, a < b := by
            intro a ha b hb; cases hb; exact hv.1 a ha
          have hv_hi : ∀ a ∈ some v, ∀ b ∈ hi, a < b := by
            intro a ha b hb; cases ha; exact hv.2 b hb
          have hlo'_v : ∀ a ∈ lo', ∀ b ∈ some v, a < b := by
            intro a ha b hb; cases hb; exact hv'.1 a ha
          have hv_hi' : ∀ a ∈ some v, ∀ b ∈ hi', a < b := by
            intro a ha b hb; cases ha; exact hv'.2 b hb
          congr 1
          · exact restrictBST_restrictBST l lo (some v) lo' (some v) hbst_l hlo_v hlo'_v
              fun k hk ↦ ⟨(hsub k ⟨hk.1, fun b hb ↦
                lt_trans (hk.2 v rfl) (hv'.2 b hb)⟩).1, hk.2⟩
          · exact restrictBST_restrictBST r (some v) hi (some v) hi' hbst_r hv_hi hv_hi'
              fun k hk ↦ ⟨hk.1, (hsub k ⟨fun a ha ↦
                lt_trans (hv'.1 a ha) (hk.1 v rfl), hk.2⟩).2⟩
        · have hlo_v : ∀ a ∈ lo, ∀ b ∈ some v, a < b := by
            intro a ha b hb; cases hb; exact hv.1 a ha
          have hv_hi : ∀ a ∈ some v, ∀ b ∈ hi, a < b := by
            intro a ha b hb; cases ha; exact hv.2 b hb
          simp only [restrictBST, dite_eq_left hv, dite_eq_right hv']
          cases lo' with
          | some a' =>
            simp only []
            by_cases hva' : v ≤ a'
            · simp only [ite_eq_left hva']
              exact restrictBST_restrictBST r (some v) hi (some a') hi' hbst_r hv_hi hlohi'
                fun k hk ↦ ⟨fun x hx ↦ by cases hx; exact lt_of_le_of_lt hva' (hk.1 a' rfl),
                  (hsub k hk).2⟩
            · simp only [ite_eq_right hva']
              have ha'v : a' < v := lt_of_not_ge hva'
              have hex_hi' : ∃ b' ∈ hi', b' ≤ v := by
                by_contra hno; push Not at hno
                exact hv' ⟨fun x hx ↦ by cases hx; exact ha'v, fun b' hb' ↦ hno b' hb'⟩
              rcases hex_hi' with ⟨b', hb', hvb'⟩
              exact restrictBST_restrictBST l lo (some v) (some a') hi' hbst_l hlo_v hlohi'
                fun k hk ↦ ⟨(hsub k hk).1, fun x hx ↦ by
                  cases hx; exact lt_of_lt_of_le (hk.2 b' hb') hvb'⟩
          | none =>
            have hex_hi' : ∃ b' ∈ hi', b' ≤ v := by
              by_contra hno; push Not at hno
              exact hv' ⟨fun _ h ↦ by simp at h, fun b' hb' ↦ hno b' hb'⟩
            rcases hex_hi' with ⟨b', hb', hvb'⟩
            exact restrictBST_restrictBST l lo (some v) none hi' hbst_l hlo_v hlohi'
              fun k hk ↦ ⟨(hsub k hk).1, fun x hx ↦ by
                cases hx; exact lt_of_lt_of_le (hk.2 b' hb') hvb'⟩
      · have hv' : ¬ inOpenBounds lo' hi' v := fun h ↦ hv (hsub v h)
        simp only [restrictBST, dite_eq_right hv]
        cases lo with
        | some a =>
          simp only []
          by_cases hva : v ≤ a
          · simp only [ite_eq_left hva]
            have ha_lt_k₀ : a < k₀ := hk₀_bd.1 a rfl
            have hv_lt_k₀ : v < k₀ := lt_of_le_of_lt hva ha_lt_k₀
            cases lo' with
            | some a' =>
              simp only [dite_eq_right hv']
              have hva' : v ≤ a' := by
                by_contra h
                exact hv' ⟨fun x hx ↦ by cases hx; exact lt_of_not_ge h,
                  fun b' hb' ↦ lt_trans hv_lt_k₀ (hk₀_bd'.2 b' hb')⟩
              simp only [ite_eq_left hva']
              exact restrictBST_restrictBST r (some a) hi (some a') hi' hbst_r hlohi hlohi' hsub
            | none =>
              exfalso
              exact hv' ⟨fun _ h ↦ by simp at h,
                fun b' hb' ↦ lt_trans hv_lt_k₀ (hk₀_bd'.2 b' hb')⟩
          · simp only [ite_eq_right hva]
            have hav : a < v := lt_of_not_ge hva
            have hex_hi : ∃ b ∈ hi, b ≤ v := by
              by_contra hno; push Not at hno
              exact hv ⟨fun x hx ↦ by cases hx; exact hav, fun b hb ↦ hno b hb⟩
            rcases hex_hi with ⟨b, hb, hvb⟩
            have hk₀_lt_v : k₀ < v := lt_of_lt_of_le (hk₀_bd.2 b hb) hvb
            cases lo' with
            | some a' =>
              simp only [dite_eq_right hv']
              have ha'v : a' < v := lt_trans (hk₀_bd'.1 a' rfl) hk₀_lt_v
              simp only [ite_eq_right (not_le.mpr ha'v)]
              exact restrictBST_restrictBST l (some a) hi (some a') hi' hbst_l hlohi hlohi' hsub
            | none =>
              simp only [dite_eq_right hv']
              exact restrictBST_restrictBST l (some a) hi none hi' hbst_l hlohi hlohi' hsub
        | none =>
          have hex_hi : ∃ b ∈ hi, b ≤ v := by
            by_contra hno; push Not at hno
            exact hv ⟨fun _ h ↦ by simp at h, fun b hb ↦ hno b hb⟩
          rcases hex_hi with ⟨b, hb, hvb⟩
          have hk₀_lt_v : k₀ < v := lt_of_lt_of_le (hk₀_bd.2 b hb) hvb
          cases lo' with
          | some a' =>
            simp only [dite_eq_right hv']
            have ha'v : a' < v := lt_trans (hk₀_bd'.1 a' rfl) hk₀_lt_v
            simp only [ite_eq_right (not_le.mpr ha'v)]
            exact restrictBST_restrictBST l none hi (some a') hi' hbst_l hlohi hlohi' hsub
          | none =>
            simp only [dite_eq_right hv']
            exact restrictBST_restrictBST l none hi none hi' hbst_l hlohi hlohi' hsub

private theorem restrictBST_graftAux_of_disjoint {n : ℕ} (prio : Fin n → ℕ) (T : BinaryTree (Fin n))
    (hT_bst : IsBST T) (hT_keys : treeKeys T = Finset.univ) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)) (lo hi lo' hi' : Option (Fin n)),
      S.card ≤ fuel →
      (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      (∀ k ∈ S, inOpenBounds lo hi k) →
      (∀ a ∈ lo', ∀ b ∈ hi', a < b) →
      (∀ k : Fin n, inOpenBounds lo' hi' k → inOpenBounds lo hi k) →
      (∀ k ∈ S, ¬ inOpenBounds lo' hi' k) →
      restrictBST (graftAux prio T fuel S lo hi) lo' hi' = restrictBST T lo' hi'
  | 0, _, lo, hi, lo', hi', _, hlohi, _, hlohi', hsub, _ =>
    restrictBST_restrictBST T lo hi lo' hi' hT_bst hlohi hlohi' hsub
  | fuel + 1, S, lo, hi, lo', hi', hfuel, hlohi, hS_in, hlohi', hsub, hdisj => by
    classical
    simp only [graftAux]
    split_ifs with hS
    · have hr := treapRoot_mem prio hS
      have hr_not_bd' := hdisj _ hr
      rcases treapRoot_split_bounds prio hfuel hS hS_in with
        ⟨hlo_r, hr_hi, hL_card, hR_card, hL_in, hR_in⟩
      simp only [restrictBST, hr_not_bd', ↓reduceDIte]
      cases lo' with
      | some a' =>
        simp only []
        split_ifs with hra'
        · exact restrictBST_graftAux_of_disjoint prio T hT_bst hT_keys fuel _
            (some (treapRoot prio hS)) hi (some a') hi' hR_card hr_hi hR_in hlohi'
            (fun k hk ↦ ⟨fun x hx ↦ by cases hx; exact lt_of_le_of_lt hra' (hk.1 a' rfl),
              (hsub k hk).2⟩)
            (fun k hk ↦ hdisj k (Finset.mem_filter.mp hk).1)
        · have ha'r : a' < treapRoot prio hS := lt_of_not_ge hra'
          have hex_hi' : ∃ b' ∈ hi', b' ≤ treapRoot prio hS := by
            by_contra hno; push Not at hno
            exact hr_not_bd' ⟨fun x hx ↦ by cases hx; exact ha'r, fun b' hb' ↦ hno b' hb'⟩
          rcases hex_hi' with ⟨b', hb', hrb'⟩
          exact restrictBST_graftAux_of_disjoint prio T hT_bst hT_keys fuel _
            lo (some (treapRoot prio hS)) (some a') hi' hL_card hlo_r hL_in hlohi'
            (fun k hk ↦ ⟨(hsub k hk).1, fun x hx ↦ by
              cases hx; exact lt_of_lt_of_le (hk.2 b' hb') hrb'⟩)
            (fun k hk ↦ hdisj k (Finset.mem_filter.mp hk).1)
      | none =>
        have hex_hi' : ∃ b' ∈ hi', b' ≤ treapRoot prio hS := by
          by_contra hno; push Not at hno
          exact hr_not_bd' ⟨fun _ h ↦ by simp at h, fun b' hb' ↦ hno b' hb'⟩
        rcases hex_hi' with ⟨b', hb', hrb'⟩
        exact restrictBST_graftAux_of_disjoint prio T hT_bst hT_keys fuel _
          lo (some (treapRoot prio hS)) none hi' hL_card hlo_r hL_in hlohi'
          (fun k hk ↦ ⟨(hsub k hk).1, fun x hx ↦ by
            cases hx; exact lt_of_lt_of_le (hk.2 b' hb') hrb'⟩)
          (fun k hk ↦ hdisj k (Finset.mem_filter.mp hk).1)
    · exact restrictBST_restrictBST T lo hi lo' hi' hT_bst hlohi hlohi' hsub

/-- `S` forms a connected top subtree of `graftAux prio T fuel S lo hi`. -/
theorem isTopSubtree_graftAux {n : ℕ} (prio : Fin n → ℕ) (T : BinaryTree (Fin n))
    (hT_bst : IsBST T) (hT_keys : treeKeys T = Finset.univ) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)) (lo hi : Option (Fin n)),
      S.card ≤ fuel → (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      (∀ k ∈ S, inOpenBounds lo hi k) →
      IsTopSubtree (graftAux prio T fuel S lo hi) S
  | 0, S, lo, hi, hfuel, _, _ => by
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    simp only [graftAux]
    rcases restrictBST T lo hi with _ | _ <;> simp [isTopSubtree_nil, isTopSubtree_node_iff]
  | fuel + 1, S, lo, hi, hfuel, hlohi, hS_in => by
    classical
    simp only [graftAux]
    split_ifs with hS
    · right
      have hr := treapRoot_mem prio hS
      rcases treapRoot_split_bounds prio hfuel hS hS_in with
        ⟨hlo_r, hr_hi, hL_card, hR_card, hL_in, hR_in⟩
      have hL_keys : S ∩ treeKeys (graftAux prio T fuel (S.filter fun k ↦ k < treapRoot prio hS)
          lo (some (treapRoot prio hS))) = S.filter (fun k ↦ k < treapRoot prio hS) := by
        rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ lo (some _) hL_card hlo_r hL_in]
        ext k; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          inOpenBounds, Option.mem_def, Option.some.injEq, forall_eq']
        exact ⟨fun ⟨hkS, _, hkr⟩ ↦ ⟨hkS, hkr⟩, fun ⟨hkS, hkr⟩ ↦ ⟨hkS, (hS_in k hkS).1, hkr⟩⟩
      have hR_keys : S ∩ treeKeys (graftAux prio T fuel (S.filter fun k ↦ treapRoot prio hS < k)
          (some (treapRoot prio hS)) hi) = S.filter (fun k ↦ treapRoot prio hS < k) := by
        rw [treeKeys_graftAux prio T hT_bst hT_keys fuel _ (some _) hi hR_card hr_hi hR_in]
        ext k; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          inOpenBounds, Option.mem_def, Option.some.injEq, forall_eq']
        exact ⟨fun ⟨hkS, hrk, _⟩ ↦ ⟨hkS, hrk⟩, fun ⟨hkS, hrk⟩ ↦ ⟨hkS, hrk, (hS_in k hkS).2⟩⟩
      rw [hL_keys, hR_keys]
      exact ⟨hr,
        isTopSubtree_graftAux prio T hT_bst hT_keys fuel _ lo (some _) hL_card hlo_r hL_in,
        isTopSubtree_graftAux prio T hT_bst hT_keys fuel _ (some _) hi hR_card hr_hi hR_in⟩
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hS0
      rcases restrictBST T lo hi with _ | _ <;> simp [isTopSubtree_nil, isTopSubtree_node_iff]

private noncomputable def leafBounds {n : ℕ} :
    ℕ → Finset (Fin n) → Option (Fin n) → Option (Fin n) → List (Option (Fin n) × Option (Fin n))
  | 0, _, _, _ => []
  | fuel + 1, U, lo, hi =>
    by
      classical
      exact if hU : U.Nonempty then
        let r := U.min' hU
        leafBounds fuel (U.filter fun k ↦ k < r) lo (some r) ++
          leafBounds fuel (U.erase r) (some r) hi
      else [(lo, hi)]

private theorem leafBounds_fuel_irrel {n : ℕ} :
    ∀ (fuel₁ fuel₂ : ℕ) (U : Finset (Fin n)) (lo hi : Option (Fin n)),
      U.card < fuel₁ → U.card < fuel₂ →
      leafBounds fuel₁ U lo hi = leafBounds fuel₂ U lo hi
  | 0, _, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, _, h2 => by omega
  | fuel₁ + 1, fuel₂ + 1, U, lo, hi, h1, h2 => by
    classical
    simp only [leafBounds]; split_ifs with hU
    · have hmin := Finset.min'_mem U hU
      have hcard_er : (U.erase (U.min' hU)).card < U.card := Finset.card_erase_lt_of_mem hmin
      have hcard_lt : (U.filter fun k ↦ k < U.min' hU).card < U.card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl _ (Finset.mem_filter.mp (hsub hmin)).2⟩
      rw [leafBounds_fuel_irrel fuel₁ fuel₂ _ lo (some _) (by omega) (by omega),
        leafBounds_fuel_irrel fuel₁ fuel₂ _ (some _) hi (by omega) (by omega)]
    · rfl

private theorem leafBounds_split {n : ℕ} :
    ∀ (m fuel : ℕ) (U : Finset (Fin n)) (lo hi : Option (Fin n)),
      U.card = m → U.card < fuel → ∀ r ∈ U,
      leafBounds fuel U lo hi =
        leafBounds fuel (U.filter fun k ↦ k < r) lo (some r) ++
        leafBounds fuel (U.filter fun k ↦ r < k) (some r) hi
  | 0, _, U, _, _, hU0, _, r, hrU => by
    have : U = ∅ := Finset.card_eq_zero.mp hU0; subst this
    exact absurd hrU (Finset.notMem_empty _)
  | m + 1, 0, _, _, _, _, hfuel, _, _ => by omega
  | m + 1, fuel + 1, U, lo, hi, hUcard, hfuel, r, hrU => by
    classical
    have hU : U.Nonempty := ⟨r, hrU⟩
    let r₀ := U.min' hU
    have hr₀_mem : r₀ ∈ U := Finset.min'_mem U hU
    have hr₀_le : r₀ ≤ r := Finset.min'_le U r hrU
    rcases eq_or_lt_of_le hr₀_le with hr_eq | hr_lt
    · have hr₀_eq : U.min' hU = r := hr_eq
      have hUL : U.filter (fun k ↦ k < r) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hkU hlt ↦ not_lt.mpr (hr₀_eq ▸ Finset.min'_le U k hkU) hlt
      have hUR : U.filter (fun k ↦ r < k) = U.erase r := by
        ext k; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hkU, hgt⟩ ↦ ⟨ne_of_gt hgt, hkU⟩,
          fun ⟨hkne, hkU⟩ ↦
            ⟨hkU, lt_of_le_of_ne (hr₀_eq ▸ Finset.min'_le U k hkU) hkne.symm⟩⟩
      have hcard_er_fuel : (U.erase r).card < fuel := by
        rw [Finset.card_erase_of_mem hrU, hUcard]; omega
      have hL_empty : ¬ (∅ : Finset (Fin n)).Nonempty := Finset.not_nonempty_empty
      conv_lhs => rw [leafBounds]; simp only [dite_eq_left hU, hr₀_eq]
      rw [hUL, hUR]
      conv_rhs => lhs; rw [leafBounds]; simp only [dite_eq_right hL_empty]
      rw [leafBounds_fuel_irrel fuel (fuel + 1) ∅ lo (some r) (by simp; omega) (by simp)]
      conv_lhs => lhs; rw [leafBounds]; simp only [dite_eq_right hL_empty]
      rw [leafBounds_fuel_irrel fuel (fuel + 1) _ _ _ hcard_er_fuel (by omega)]
    · have hr_er : r ∈ U.erase r₀ := Finset.mem_erase.mpr ⟨ne_of_gt hr_lt, hrU⟩
      have hcard_er : (U.erase r₀).card = m := by
        rw [Finset.card_erase_of_mem hr₀_mem, hUcard]; omega
      have ih_er := leafBounds_split m fuel (U.erase r₀) (some r₀) hi hcard_er (by omega) r hr_er
      have hleft_U : (U.filter fun k ↦ k < r).Nonempty :=
        ⟨r₀, Finset.mem_filter.mpr ⟨hr₀_mem, hr_lt⟩⟩
      have hmin_left : (U.filter fun k ↦ k < r).min' hleft_U = r₀ :=
        le_antisymm (Finset.min'_le _ r₀ (Finset.mem_filter.mpr ⟨hr₀_mem, hr_lt⟩))
          (Finset.min'_le _ _ (Finset.mem_filter.mp (Finset.min'_mem _ hleft_U)).1)
      have hfilt1 :
          (U.filter fun k ↦ k < r).filter (fun k ↦ k < r₀) = U.filter (fun k ↦ k < r₀) := by
        ext k; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, lt_trans h.2 hr_lt⟩, h.2⟩⟩
      have hfilt2 : (U.filter fun k ↦ k < r).erase r₀ =
          (U.erase r₀).filter (fun k ↦ k < r) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
      have hfilt3 : (U.erase r₀).filter (fun k ↦ r < k) = U.filter (fun k ↦ r < k) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hkU⟩, hkr⟩ ↦ ⟨hkU, hkr⟩,
          fun ⟨hkU, hkr⟩ ↦ ⟨⟨ne_of_gt (lt_trans hr_lt hkr), hkU⟩, hkr⟩⟩
      have hcard_left : ((U.filter fun k ↦ k < r).erase r₀).card < fuel := by
        have h1 := Finset.card_erase_lt_of_mem (hmin_left ▸ Finset.min'_mem _ hleft_U)
        have h2 := Finset.card_filter_le U (fun k ↦ k < r)
        omega
      have hcard_right : (U.filter fun k ↦ r < k).card < fuel := by
        have h1 : (U.filter fun k ↦ r < k).card < U.card :=
          Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
            not_lt.mpr hr₀_le (Finset.mem_filter.mp (hsub hr₀_mem)).2⟩
        omega
      conv_lhs => rw [leafBounds]; simp only [dite_eq_left hU]
      rw [ih_er]
      have hlb_left :
          leafBounds (fuel + 1) (U.filter fun k ↦ k < r) lo (some r) =
          leafBounds fuel (U.filter fun k ↦ k < r₀) lo (some r₀) ++
            leafBounds fuel ((U.erase r₀).filter fun k ↦ k < r) (some r₀) (some r) := by
        rw [leafBounds]
        simp only [dite_eq_left hleft_U, hmin_left, hfilt1, hfilt2]
      rw [hfilt3, leafBounds_fuel_irrel fuel (fuel + 1) _ _ _ hcard_right (by omega)]
      change leafBounds fuel (U.filter fun k ↦ k < r₀) lo (some r₀) ++
          (leafBounds fuel ((U.erase r₀).filter fun k ↦ k < r) (some r₀) (some r) ++
          leafBounds (fuel + 1) (U.filter fun k ↦ r < k) (some r) hi) = _
      rw [← List.append_assoc, ← hlb_left]

private theorem mem_some_self {α : Type*} (a : α) : a ∈ some a := rfl

private theorem leafBounds_props {n : ℕ} :
    ∀ (k m : ℕ) (U : Finset (Fin n)) (lo hi : Option (Fin n)) (p : Option (Fin n) × Option (Fin n)),
      U.card = k → U.card < m →
      (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      (∀ x ∈ U, inOpenBounds lo hi x) →
      p ∈ leafBounds m U lo hi →
      (∀ a ∈ p.1, ∀ b ∈ p.2, a < b) ∧
      (∀ z : Fin n, inOpenBounds p.1 p.2 z → inOpenBounds lo hi z) ∧
      (∀ x ∈ U, ¬ inOpenBounds p.1 p.2 x)
  | 0, m, U, lo, hi, p, h0, hm, hlohi, _, hp => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have : U = ∅ := Finset.card_eq_zero.mp h0; subst this
    simp only [leafBounds, Finset.not_nonempty_empty, ↓reduceDIte, List.mem_singleton] at hp
    subst hp
    exact ⟨hlohi, fun _ h ↦ h, fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
  | k + 1, m, U, lo, hi, p, hUcard, hm, hlohi, hU_in, hp => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    classical
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    let r := U.min' hU
    have hr_mem : r ∈ U := Finset.min'_mem U hU
    have hr_bd := hU_in r hr_mem
    have hlo_r : ∀ a ∈ lo, ∀ b ∈ some r, a < b := by
      intro a ha b hb; cases hb; exact hr_bd.1 a ha
    have hr_hi : ∀ a ∈ some r, ∀ b ∈ hi, a < b := by
      intro a ha b hb; cases ha; exact hr_bd.2 b hb
    simp only [leafBounds, dite_eq_left hU, List.mem_append] at hp
    rcases hp with hpL | hpR
    · have hUL_empty : U.filter (fun x ↦ x < r) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hxU hlt ↦ not_lt.mpr (Finset.min'_le U x hxU) hlt
      have hcardL : (U.filter fun x ↦ x < r).card = 0 := by rw [hUL_empty]; rfl
      rcases leafBounds_props 0 m' _ lo (some r) p hcardL (by omega) hlo_r
        (fun x hx ↦ by rw [hUL_empty] at hx; exact absurd hx (Finset.notMem_empty _)) hpL with
        ⟨h1, h2, _⟩
      refine ⟨h1, fun z hz ↦ ⟨(h2 z hz).1, fun b hb ↦
        lt_trans ((h2 z hz).2 r (mem_some_self r)) (hr_bd.2 b hb)⟩, fun x hxU hbd ↦ ?_⟩
      exact not_lt.mpr (Finset.min'_le U x hxU) ((h2 x hbd).2 r (mem_some_self r))
    · have hcardR : (U.erase r).card = k := by
        rw [Finset.card_erase_of_mem hr_mem, hUcard]; omega
      have hUR_in : ∀ x ∈ U.erase r, inOpenBounds (some r) hi x := by
        intro x hx
        have hxne := Finset.ne_of_mem_erase hx
        have hxU := Finset.mem_of_mem_erase hx
        exact ⟨fun a ha ↦ by cases ha; exact lt_of_le_of_ne (Finset.min'_le U x hxU) hxne.symm,
          (hU_in x hxU).2⟩
      rcases leafBounds_props k m' _ (some r) hi p hcardR (by omega) hr_hi hUR_in hpR with
        ⟨h1, h2, h3⟩
      refine ⟨h1, fun z hz ↦ ⟨fun a ha ↦ lt_trans (hr_bd.1 a ha) ((h2 z hz).1 r (mem_some_self r)),
        (h2 z hz).2⟩, fun x hxU hbd ↦ ?_⟩
      by_cases hxr : x = r
      · subst hxr; exact lt_irrefl _ ((h2 r hbd).1 r (mem_some_self r))
      · exact h3 x (Finset.mem_erase.mpr ⟨hxr, hxU⟩) hbd

private theorem leafBounds_exists_right_le {n : ℕ} :
    ∀ (m : ℕ) (U : Finset (Fin n)) (lo : Option (Fin n)) (v : Fin n)
      (p : Option (Fin n) × Option (Fin n)),
      (∀ x ∈ U, x < v) → p ∈ leafBounds m U lo (some v) → ∃ b ∈ p.2, b ≤ v
  | 0, _, _, _, _, _, hp => by simp [leafBounds] at hp
  | m + 1, U, lo, v, p, hU_lt, hp => by
    classical
    simp only [leafBounds] at hp
    split_ifs at hp with hU
    · rcases List.mem_append.mp hp with hpL | hpR
      · rcases leafBounds_exists_right_le m _ lo (U.min' hU) p
          (fun x hx ↦ (Finset.mem_filter.mp hx).2) hpL with ⟨b, hb, hble⟩
        exact ⟨b, hb, le_trans hble (le_of_lt (hU_lt _ (Finset.min'_mem U hU)))⟩
      · exact leafBounds_exists_right_le m _ (some _) v p
          (fun x hx ↦ hU_lt x (Finset.mem_of_mem_erase hx)) hpR
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨v, mem_some_self v, le_rfl⟩

private theorem leafBounds_exists_left_ge {n : ℕ} :
    ∀ (m : ℕ) (U : Finset (Fin n)) (v : Fin n) (hi : Option (Fin n))
      (p : Option (Fin n) × Option (Fin n)),
      (∀ x ∈ U, v < x) → p ∈ leafBounds m U (some v) hi → ∃ a ∈ p.1, v ≤ a
  | 0, _, _, _, _, _, hp => by simp [leafBounds] at hp
  | m + 1, U, v, hi, p, hU_gt, hp => by
    classical
    simp only [leafBounds] at hp
    split_ifs at hp with hU
    · rcases List.mem_append.mp hp with hpL | hpR
      · exact leafBounds_exists_left_ge m _ v (some _) p
          (fun x hx ↦ hU_gt x (Finset.mem_filter.mp hx).1) hpL
      · rcases leafBounds_exists_left_ge m _ (U.min' hU) hi p
          (fun x hx ↦ lt_of_le_of_ne (Finset.min'_le U x (Finset.mem_of_mem_erase hx))
            (Finset.ne_of_mem_erase hx).symm) hpR with ⟨a, ha, hage⟩
        exact ⟨a, ha, le_trans (le_of_lt (hU_gt _ (Finset.min'_mem U hU))) hage⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨v, mem_some_self v, le_rfl⟩

private noncomputable def nonEmptySubtrees {n : ℕ} (T : BinaryTree (Fin n))
    (bs : List (Option (Fin n) × Option (Fin n))) : List (BinaryTree (Fin n)) :=
  bs.filterMap fun p ↦
    match restrictBST T p.1 p.2 with
    | .nil => none
    | t => some t

private theorem hangingSubtrees_eq_nonEmptySubtrees {n : ℕ} (T : BinaryTree (Fin n)) :
    ∀ (T' : BinaryTree (Fin n)) (U : Finset (Fin n)) (lo hi : Option (Fin n)),
      IsBST T' → IsTopSubtree T' U → U ⊆ treeKeys T' →
      (∀ k ∈ treeKeys T', inOpenBounds lo hi k) →
      (∀ a ∈ lo, ∀ b ∈ hi, a < b) →
      (∀ p ∈ leafBounds (n + 2) U lo hi, restrictBST T' p.1 p.2 = restrictBST T p.1 p.2) →
      hangingSubtrees T' U = nonEmptySubtrees T (leafBounds (n + 2) U lo hi)
  | .nil, U, lo, hi, _, htop, _, _, _, hres => by
    have hU0 : U = ∅ := htop
    subst hU0
    have hnot : ¬ (∅ : Finset (Fin n)).Nonempty := Finset.not_nonempty_empty
    have hp_mem : (lo, hi) ∈ leafBounds (n + 2) ∅ lo hi := by
      simp [leafBounds, hnot]
    have hnil : restrictBST T lo hi = .nil := by
      rw [← hres (lo, hi) hp_mem]; rfl
    simp [hangingSubtrees_nil, leafBounds, hnot, nonEmptySubtrees, hnil]
  | .node v l r, U, lo, hi, hbst, htop, hU_sub, hall_in, hlohi, hres => by
    rcases hbst with ⟨hl_lt, hr_gt, hbst_l, hbst_r⟩
    have hv_in : inOpenBounds lo hi v := hall_in v (Finset.mem_insert_self v _)
    have hUcard : U.card < n + 2 := by
      have := Finset.card_le_univ U; rw [Fintype.card_fin] at this; omega
    simp only [hangingSubtrees_node]
    split_ifs with hvU
    · have htop' : IsTopSubtree l (U ∩ treeKeys l) ∧ IsTopSubtree r (U ∩ treeKeys r) := by
        rcases htop with rfl | ⟨_, hl, hr⟩
        · exact absurd hvU (Finset.notMem_empty v)
        · exact ⟨hl, hr⟩
      have hUL : U ∩ treeKeys l = U.filter (fun k ↦ k < v) := by
        ext k; simp only [Finset.mem_inter, Finset.mem_filter]
        refine ⟨fun ⟨hkU, hkL⟩ ↦ ⟨hkU, hl_lt k hkL⟩, fun ⟨hkU, hkv⟩ ↦ ⟨hkU, ?_⟩⟩
        have hk_mem := hU_sub hkU
        simp only [treeKeys_node, Finset.mem_insert, Finset.mem_union] at hk_mem
        rcases hk_mem with rfl | hkL | hkR
        · exact absurd hkv (lt_irrefl k)
        · exact hkL
        · exact absurd (lt_trans hkv (hr_gt k hkR)) (lt_irrefl k)
      have hUR : U ∩ treeKeys r = U.filter (fun k ↦ v < k) := by
        ext k; simp only [Finset.mem_inter, Finset.mem_filter]
        refine ⟨fun ⟨hkU, hkR⟩ ↦ ⟨hkU, hr_gt k hkR⟩, fun ⟨hkU, hvk⟩ ↦ ⟨hkU, ?_⟩⟩
        have hk_mem := hU_sub hkU
        simp only [treeKeys_node, Finset.mem_insert, Finset.mem_union] at hk_mem
        rcases hk_mem with rfl | hkL | hkR
        · exact absurd hvk (lt_irrefl k)
        · exact absurd (lt_trans (hl_lt k hkL) hvk) (lt_irrefl k)
        · exact hkR
      have hlo_v : ∀ a ∈ lo, ∀ b ∈ some v, a < b := by
        intro a ha b hb; cases hb; exact hv_in.1 a ha
      have hv_hi : ∀ a ∈ some v, ∀ b ∈ hi, a < b := by
        intro a ha b hb; cases ha; exact hv_in.2 b hb
      have hL_in : ∀ k ∈ treeKeys l, inOpenBounds lo (some v) k := by
        intro k hk
        have hk' := hall_in k (Finset.mem_insert_of_mem (Finset.mem_union_left _ hk))
        exact ⟨hk'.1, fun b hb ↦ by cases hb; exact hl_lt k hk⟩
      have hR_in : ∀ k ∈ treeKeys r, inOpenBounds (some v) hi k := by
        intro k hk
        have hk' := hall_in k (Finset.mem_insert_of_mem (Finset.mem_union_right _ hk))
        exact ⟨fun a ha ↦ by cases ha; exact hr_gt k hk, hk'.2⟩
      rw [leafBounds_split U.card (n + 2) U lo hi rfl hUcard v hvU,
        nonEmptySubtrees, List.filterMap_append]
      congr 1
      · rw [← hUL]
        refine hangingSubtrees_eq_nonEmptySubtrees T l (U ∩ treeKeys l) lo (some v)
          hbst_l htop'.1 Finset.inter_subset_right hL_in hlo_v fun p hp ↦ ?_
        have hp' : p ∈ leafBounds (n + 2) U lo hi := by
          rw [leafBounds_split U.card (n + 2) U lo hi rfl hUcard v hvU]
          exact List.mem_append_left _ (hUL ▸ hp)
        have hres_p := hres p hp'
        rcases leafBounds_props _ (n + 2) (U ∩ treeKeys l) lo (some v) p rfl
          (by have := Finset.card_le_univ (U ∩ treeKeys l); rw [Fintype.card_fin] at this; omega)
          hlo_v (fun x hx ↦ hL_in x (Finset.mem_inter.mp hx).2) hp with ⟨hp_bd, _, _⟩
        rcases leafBounds_exists_right_le (n + 2) (U ∩ treeKeys l) lo v p
          (fun x hx ↦ hl_lt x (Finset.mem_inter.mp hx).2) hp with ⟨b₀, hb₀, hbv⟩
        have hrestrict_l : restrictBST (.node v l r) p.1 p.2 = restrictBST l p.1 p.2 := by
          simp only [restrictBST]
          have hnot_v : ¬ inOpenBounds p.1 p.2 v := fun hv_p ↦
            not_lt.mpr hbv (hv_p.2 b₀ hb₀)
          rw [dite_eq_right hnot_v]
          rcases p with ⟨p1, p2⟩
          cases p1 with
          | none => rfl
          | some a =>
            simp only []
            have hav : a < v := lt_of_lt_of_le (hp_bd a (mem_some_self a) b₀ hb₀) hbv
            rw [ite_eq_right (not_le.mpr hav)]
        rw [← hrestrict_l, hres_p]
      · rw [← hUR]
        refine hangingSubtrees_eq_nonEmptySubtrees T r (U ∩ treeKeys r) (some v) hi
          hbst_r htop'.2 Finset.inter_subset_right hR_in hv_hi fun p hp ↦ ?_
        have hp' : p ∈ leafBounds (n + 2) U lo hi := by
          rw [leafBounds_split U.card (n + 2) U lo hi rfl hUcard v hvU]
          exact List.mem_append_right _ (hUR ▸ hp)
        have hres_p := hres p hp'
        rcases leafBounds_exists_left_ge (n + 2) (U ∩ treeKeys r) v hi p
          (fun x hx ↦ hr_gt x (Finset.mem_inter.mp hx).2) hp with ⟨a₀, ha₀, hva⟩
        have hrestrict_r : restrictBST (.node v l r) p.1 p.2 = restrictBST r p.1 p.2 := by
          simp only [restrictBST]
          have hnot_v : ¬ inOpenBounds p.1 p.2 v := fun hv_p ↦
            not_lt.mpr hva (hv_p.1 a₀ ha₀)
          rw [dite_eq_right hnot_v]
          rcases p with ⟨p1, p2⟩
          cases p1 with
          | none => simp at ha₀
          | some a =>
            simp only [] at ha₀ ⊢
            cases ha₀
            rw [ite_eq_left hva]
        rw [← hrestrict_r, hres_p]
    · have hU0 : U = ∅ := by
        rcases htop with rfl | ⟨hvU', _, _⟩
        · rfl
        · exact absurd hvU' hvU
      subst hU0
      have hnot : ¬ (∅ : Finset (Fin n)).Nonempty := Finset.not_nonempty_empty
      have hp_mem : (lo, hi) ∈ leafBounds (n + 2) ∅ lo hi := by
        simp [leafBounds, hnot]
      have heq : restrictBST T lo hi = .node v l r := by
        rw [← hres (lo, hi) hp_mem, restrictBST_eq_self (.node v l r) lo hi
          ⟨hl_lt, hr_gt, hbst_l, hbst_r⟩ hall_in]
      simp [leafBounds, hnot, nonEmptySubtrees, heq]

/-- Grafting a treap on a top subtree `U` of `T` preserves the list of hanging subtrees. -/
theorem hangingSubtrees_graftTreap {n : ℕ} (prio : Fin n → ℕ) (T : BinaryTree (Fin n))
    (U : Finset (Fin n)) (hT_bst : IsBST T) (hT_keys : treeKeys T = Finset.univ)
    (hT_top : IsTopSubtree T U) :
    hangingSubtrees (graftTreap prio T U) U = hangingSubtrees T U := by
  have hall_T : ∀ k ∈ treeKeys T, inOpenBounds none none k := fun _ _ ↦
    ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  have hnone : ∀ a ∈ (none : Option (Fin n)), ∀ b ∈ (none : Option (Fin n)), a < b :=
    fun _ h ↦ by simp at h
  have hUcard : U.card < n + 2 := by
    have := Finset.card_le_univ U; rw [Fintype.card_fin] at this; omega
  have h1 := hangingSubtrees_eq_nonEmptySubtrees T (graftTreap prio T U) U none none
    (isBST_graftAux prio T hT_bst hT_keys U.card U none none le_rfl hnone
      (fun k _ ↦ hall_T k (by simp [hT_keys])))
    (isTopSubtree_graftAux prio T hT_bst hT_keys U.card U none none le_rfl hnone
      (fun k _ ↦ hall_T k (by simp [hT_keys])))
    (by
      dsimp only [graftTreap]
      rw [treeKeys_graftAux prio T hT_bst hT_keys U.card U none none le_rfl hnone
        (fun k _ ↦ hall_T k (by simp [hT_keys]))]
      exact fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hall_T k (by simp [hT_keys])⟩)
    (fun _ _ ↦ ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩)
    hnone
    (fun p hp ↦ by
      rcases leafBounds_props U.card (n + 2) U none none p rfl hUcard hnone
        (fun k _ ↦ hall_T k (by simp [hT_keys])) hp with ⟨hp1, hp2, hp3⟩
      exact restrictBST_graftAux_of_disjoint prio T hT_bst hT_keys U.card U none none p.1 p.2
        le_rfl hnone (fun k _ ↦ hall_T k (by simp [hT_keys])) hp1 hp2 hp3)
  have h2 := hangingSubtrees_eq_nonEmptySubtrees T T U none none
    hT_bst hT_top (by rw [hT_keys]; exact Finset.subset_univ _) hall_T hnone
    (fun p _ ↦ rfl)
  rw [h1, h2]

end Papers.arxiv_2310_04236
