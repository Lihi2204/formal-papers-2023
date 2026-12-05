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

public import Papers.arxiv_2310_04236.PatternAss
public import Papers.arxiv_2310_04236.BSTModel
public import Papers.arxiv_2310_04236.BSTGraft
public import Papers.arxiv_2310_04236.BSTConverse
public import Papers.arxiv_2310_04236.BSTGraftAnc
public import Papers.arxiv_2310_04236.Perturbation
public import PaperLib.Combinatorics.Grid.FoxFurediHajnal
import Mathlib.Tactic.Linarith

/-!
# BST Subtree-Rearrangement Model and Theorem 1 (Sections 1 & 3.1)

Formalization of the Demaine–Harmon–Iacono–Kane–Pătrașcu geometric-to-BST execution equivalence
(`bstExecution_of_gridArborallySatisfied`, `bstExecution_of_gridArborallySatisfied_seq`,
`bstExecution_of_arborallySatisfied`, `bstExecution_iff_arborallySatisfied`, and
`bstOpt_eq_minArborallySatisfied`, combining with the converse
`exists_arborallySatisfied_of_validBSTExecution` in `BSTConverse`) and **Theorem 1**
(`bstOpt_le_of_avoidsPattern`, `bstOpt_le_of_avoidsPattern_seq`,
`bstOpt_le_of_avoidsPattern_seq_exp`, and `bstOpt_le_of_avoidsPattern_exp`) of Berendsohn, Kozma,
and Opler: every access sequence `X : Fin m → Fin n` (`1 ≤ n`, `1 ≤ m`) avoiding a permutation
pattern `π` of size `k ≥ 1` has offline optimal BST cost `O(m * c_{π[21]}^2)` unconditionally
(giving `2^{O(k log k)} * m` via Marcus–Tardos) and `2^{O(k)} * m` under Fox's
single-exponential Füredi–Hajnal bound hypothesis (`arXiv:1310.8378`).
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

private theorem le_of_mul_add_le_mul_add {a b m r₁ r₂ : ℕ}
    (h : a * m + r₁ ≤ b * m + r₂) (hr₂ : r₂ < m) : a ≤ b := by
  by_contra hlt
  have h1 : (b + 1) * m ≤ a * m := Nat.mul_le_mul_right m (by omega)
  rw [Nat.succ_mul] at h1
  omega

private noncomputable def gridCol (n : ℕ) (A : Finset Point2) (t : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun y : Fin n ↦ mkPoint2 ((t : ℝ) + 1) ((y.val : ℝ) + 1) ∈ A

private theorem mem_gridCol_iff {n : ℕ} {A : Finset Point2} {t : ℕ} {y : Fin n} :
    y ∈ gridCol n A t ↔ mkPoint2 ((t : ℝ) + 1) ((y.val : ℝ) + 1) ∈ A := by
  classical
  simp [gridCol]

private noncomputable def nextTouch (n m : ℕ) (A : Finset Point2) (t : ℕ) (k : Fin n) : ℕ := by
  classical
  let future := (Finset.range m).filter fun s ↦ t ≤ s ∧ k ∈ gridCol n A s
  exact if h : future.Nonempty then future.min' h else m + 1

private theorem le_nextTouch_of_not_mem_range {n m : ℕ} {A : Finset Point2} {t b : ℕ} {k : Fin n}
    (hb : b ≤ m + 1) (hno : ∀ s, t ≤ s → s < b → k ∉ gridCol n A s) :
    b ≤ nextTouch n m A t k := by
  classical
  simp only [nextTouch]; split_ifs with h
  · by_contra hlt; push Not at hlt
    rcases Finset.mem_filter.mp (Finset.min'_mem _ h) with ⟨_, htr, hkr⟩
    exact hno _ htr hlt hkr
  · exact hb

private structure DHIKPState (n : ℕ) where
  tree : BinaryTree (Fin n)
  lastTouch : Fin n → ℕ

private noncomputable def touchedAt (n : ℕ) (A : Finset Point2)
    (T : BinaryTree (Fin n)) (t : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u ↦ ∃ k ∈ gridCol n A t, isAncestorIn u k T

private noncomputable def stateSeq (n m : ℕ) (A : Finset Point2) : ℕ → DHIKPState n
  | 0 =>
    let prio₀ : Fin n → ℕ := fun k ↦ nextTouch n m A 0 k * (m + 2) + (m + 1)
    ⟨treapOf prio₀ Finset.univ, fun _ ↦ m + 1⟩
  | t + 1 =>
    let st := stateSeq n m A t
    let U := touchedAt n A st.tree t
    let lt' : Fin n → ℕ := fun k ↦ if k ∈ U then t else st.lastTouch k
    let prio' : Fin n → ℕ := fun k ↦ nextTouch n m A (t + 1) k * (m + 2) + lt' k
    ⟨graftTreap prio' st.tree U, lt'⟩

private theorem stateSeq_zero_tree (n m : ℕ) (A : Finset Point2) :
    (stateSeq n m A 0).tree =
      treapOf (fun k ↦ nextTouch n m A 0 k * (m + 2) + (m + 1)) Finset.univ := rfl

private theorem stateSeq_succ_tree (n m : ℕ) (A : Finset Point2) (t : ℕ) :
    (stateSeq n m A (t + 1)).tree =
      graftTreap
        (fun k ↦ nextTouch n m A (t + 1) k * (m + 2) +
          if k ∈ touchedAt n A (stateSeq n m A t).tree t then t else (stateSeq n m A t).lastTouch k)
        (stateSeq n m A t).tree (touchedAt n A (stateSeq n m A t).tree t) := rfl

private theorem stateSeq_bst_keys (n m : ℕ) (A : Finset Point2) :
    ∀ t : ℕ, IsBST (stateSeq n m A t).tree ∧ treeKeys (stateSeq n m A t).tree = Finset.univ
  | 0 =>
    ⟨isBST_treapAux _ Finset.univ.card Finset.univ le_rfl,
      treeKeys_treapAux _ Finset.univ.card Finset.univ le_rfl⟩
  | t + 1 => by
    rcases stateSeq_bst_keys n m A t with ⟨hbst, hkeys⟩
    have hall : ∀ k ∈ touchedAt n A (stateSeq n m A t).tree t, inOpenBounds none none k :=
      fun _ _ ↦ ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
    have hnone : ∀ a ∈ (none : Option (Fin n)), ∀ b ∈ (none : Option (Fin n)), a < b :=
      fun _ h ↦ by simp at h
    let prio' : Fin n → ℕ := fun k ↦
      nextTouch n m A (t + 1) k * (m + 2) +
        if k ∈ touchedAt n A (stateSeq n m A t).tree t then t else (stateSeq n m A t).lastTouch k
    refine ⟨isBST_graftAux prio' _ hbst hkeys _ _ none none le_rfl hnone hall, ?_⟩
    rw [stateSeq_succ_tree, graftTreap_def,
      treeKeys_graftAux prio' _ hbst hkeys _ _ none none le_rfl hnone hall]
    ext k; simp [inOpenBounds_iff]

private theorem stateSeq_lastTouch_le (n m : ℕ) (A : Finset Point2) :
    ∀ (t : ℕ), t ≤ m + 1 → ∀ (k : Fin n), (stateSeq n m A t).lastTouch k ≤ m + 1
  | 0, _, _ => le_rfl
  | t + 1, _, k => by
    dsimp only [stateSeq]
    split_ifs
    · omega
    · exact stateSeq_lastTouch_le n m A t (by omega) k

private theorem isTopSubtree_touchedAt (n m : ℕ) (A : Finset Point2) (t : ℕ) :
    IsTopSubtree (stateSeq n m A t).tree (touchedAt n A (stateSeq n m A t).tree t) := by
  classical
  rcases stateSeq_bst_keys n m A t with ⟨hbst, hkeys⟩
  refine isTopSubtree_of_upwardClosed _ _ (by rw [hkeys]; exact Finset.subset_univ _) ?_
  intro u v hv hanc
  simp only [touchedAt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with ⟨k, hk, hvk⟩
  exact ⟨k, hk, isAncestorIn_trans hbst hanc hvk⟩

private theorem nextTouch_le_of_mem_gridCol {n m : ℕ} {A : Finset Point2} {t s : ℕ} {k : Fin n}
    (hts : t ≤ s) (hsm : s < m) (hk : k ∈ gridCol n A s) : nextTouch n m A t k ≤ s := by
  classical
  have ht_mem : s ∈ (Finset.range m).filter fun r ↦ t ≤ r ∧ k ∈ gridCol n A r :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsm, hts, hk⟩
  have hne : ((Finset.range m).filter fun r ↦ t ≤ r ∧ k ∈ gridCol n A r).Nonempty := ⟨s, ht_mem⟩
  simp only [nextTouch, dite_eq_left hne]
  exact Finset.min'_le _ s ht_mem

private theorem nextTouch_le_of_isAncestorIn_graftTreap {n m : ℕ} (A : Finset Point2)
    (t : ℕ) (ht : t ≤ m + 1) {u v : Fin n}
    (hu : u ∈ touchedAt n A (stateSeq n m A t).tree t)
    (hv : v ∈ touchedAt n A (stateSeq n m A t).tree t)
    (hanc : isAncestorIn u v (stateSeq n m A (t + 1)).tree) :
    nextTouch n m A (t + 1) u ≤ nextTouch n m A (t + 1) v := by
  rcases stateSeq_bst_keys n m A t with ⟨hbst, hkeys⟩
  have hall : ∀ k ∈ touchedAt n A (stateSeq n m A t).tree t, inOpenBounds none none k :=
    fun _ _ ↦ ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  have hnone : ∀ a ∈ (none : Option (Fin n)), ∀ b ∈ (none : Option (Fin n)), a < b :=
    fun _ h ↦ by simp at h
  have htr := isAncestorIn_treapAux_of_graftAux _ (stateSeq n m A t).tree hbst hkeys
    _ _ none none u v le_rfl hnone hall hu hv hanc
  rcases isAncestorIn_heap _ _ _ u v le_rfl htr with ⟨_, _, hle⟩
  have h0 := le_of_mul_add_le_mul_add hle v.isLt
  dsimp only [stateSeq] at h0
  have hlt_v := stateSeq_lastTouch_le n m A t ht v
  have h1 : nextTouch n m A (t + 1) u * (m + 2) ≤ nextTouch n m A (t + 1) v * (m + 2) := by
    split_ifs at h0
    omega
  exact Nat.le_of_mul_le_mul_right h1 (by omega : 0 < m + 2)

private theorem isAncestorIn_stateSeq_succ_iff (n m : ℕ) (A : Finset Point2)
    (k : ℕ) {u v : Fin n}
    (hu : u ∉ touchedAt n A (stateSeq n m A k).tree k)
    (hv : v ∉ touchedAt n A (stateSeq n m A k).tree k) :
    isAncestorIn u v (stateSeq n m A (k + 1)).tree ↔
      isAncestorIn u v (stateSeq n m A k).tree := by
  rcases stateSeq_bst_keys n m A k with ⟨hbst_k, hkeys_k⟩
  have hall_k : ∀ z ∈ touchedAt n A (stateSeq n m A k).tree k,
      inOpenBounds none none z := fun _ _ ↦ ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  have hnone : ∀ a ∈ (none : Option (Fin n)), ∀ b ∈ (none : Option (Fin n)), a < b :=
    fun _ h ↦ by simp at h
  have hres_self : restrictBST (stateSeq n m A k).tree none none = (stateSeq n m A k).tree :=
    restrictBST_eq_self _ none none hbst_k fun _ _ ↦
      ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  let prio_k : Fin n → ℕ := fun z ↦
    nextTouch n m A (k + 1) z * (m + 2) +
      if z ∈ touchedAt n A (stateSeq n m A k).tree k then k
      else (stateSeq n m A k).lastTouch z
  have hiff := isAncestorIn_graftAux_iff_of_not_mem prio_k (stateSeq n m A k).tree
    hbst_k hkeys_k _ _ none none u v le_rfl hnone hall_k
    (fun a b hb hanc ↦ mem_of_isTopSubtree_of_isAncestorIn
      (isTopSubtree_touchedAt n m A k) hb (hres_self ▸ hanc))
    hu hv
    ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
    ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  rw [stateSeq_succ_tree, graftTreap_def, hiff, hres_self]

private theorem gridCol_subset_touchedAt (n m : ℕ) (A : Finset Point2) (t : ℕ) :
    gridCol n A t ⊆ touchedAt n A (stateSeq n m A t).tree t := by
  classical
  intro k hk
  simp only [touchedAt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨k, hk,
    isAncestorIn_self _ (by rw [(stateSeq_bst_keys n m A t).2]; exact Finset.mem_univ k)⟩

private theorem exists_prev_touch_of_not_mem_gridCol (n m : ℕ) (A : Finset Point2) :
    ∀ (t : ℕ), t < m → ∀ (u : Fin n),
      u ∈ touchedAt n A (stateSeq n m A t).tree t → u ∉ gridCol n A t →
      ∃ s < t, u ∈ touchedAt n A (stateSeq n m A s).tree s := by
  classical
  intro t ht u hu_touched hu_not_col
  by_contra hno
  push Not at hno
  have hu_not_col_le : ∀ s ≤ t, u ∉ gridCol n A s := by
    intro s hst
    rcases lt_or_eq_of_le hst with hlt | rfl
    · exact fun hk ↦ hno s hlt (gridCol_subset_touchedAt n m A s hk)
    · exact hu_not_col
  have hnt_u : t + 1 ≤ nextTouch n m A 0 u := by
    refine le_nextTouch_of_not_mem_range (by omega) fun s _ hst ↦ hu_not_col_le s (by omega)
  simp only [touchedAt, Finset.mem_filter, Finset.mem_univ, true_and] at hu_touched
  rcases hu_touched with ⟨y, hy_col, huy_anc⟩
  have hy_not_prev : ∀ s < t, y ∉ touchedAt n A (stateSeq n m A s).tree s := by
    intro s hst hy_s
    let S_y := (Finset.range t).filter fun r ↦ y ∈ touchedAt n A (stateSeq n m A r).tree r
    have hS_y : S_y.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hst, hy_s⟩⟩
    let s_max := S_y.max' hS_y
    have hs_max_mem := Finset.mem_filter.mp (Finset.max'_mem S_y hS_y)
    have hs_max_lt : s_max < t := Finset.mem_range.mp hs_max_mem.1
    have hy_smax : y ∈ touchedAt n A (stateSeq n m A s_max).tree s_max := hs_max_mem.2
    have hno_between : ∀ r, s_max < r → r < t →
        u ∉ touchedAt n A (stateSeq n m A r).tree r ∧
          y ∉ touchedAt n A (stateSeq n m A r).tree r := by
      intro r hr1 hr2
      refine ⟨hno r hr2, fun hy_r ↦ not_lt.mpr (Finset.le_max' S_y r
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr2, hy_r⟩)) hr1⟩
    have hanc_smax1 : isAncestorIn u y (stateSeq n m A (s_max + 1)).tree := by
      have hback : ∀ d : ℕ, s_max + 1 + d ≤ t →
          isAncestorIn u y (stateSeq n m A (s_max + 1 + d)).tree →
          isAncestorIn u y (stateSeq n m A (s_max + 1)).tree := by
        intro d
        induction d with
        | zero => intro _ h; exact h
        | succ d ih =>
          intro hle hanc_d
          have hstep_lt : s_max + 1 + d < t := by omega
          have hstep_gt : s_max < s_max + 1 + d := by omega
          rcases hno_between (s_max + 1 + d) hstep_gt hstep_lt with ⟨hu_no, hy_no⟩
          have hstep_eq : s_max + 1 + (d + 1) = (s_max + 1 + d) + 1 := by omega
          rw [hstep_eq, isAncestorIn_stateSeq_succ_iff n m A _ hu_no hy_no] at hanc_d
          exact ih (by omega) hanc_d
      obtain ⟨d, hd⟩ : ∃ d, s_max + 1 + d = t := ⟨t - (s_max + 1), by omega⟩
      exact hback d (by omega) (hd ▸ huy_anc)
    rcases stateSeq_bst_keys n m A s_max with ⟨hbst_s, hkeys_s⟩
    have hall_s : ∀ k ∈ touchedAt n A (stateSeq n m A s_max).tree s_max,
        inOpenBounds none none k := fun _ _ ↦ ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
    have hnone : ∀ a ∈ (none : Option (Fin n)), ∀ b ∈ (none : Option (Fin n)), a < b :=
      fun _ h ↦ by simp at h
    have htop_smax1 : IsTopSubtree (stateSeq n m A (s_max + 1)).tree
        (touchedAt n A (stateSeq n m A s_max).tree s_max) :=
      isTopSubtree_graftAux _ _ hbst_s hkeys_s _ _ none none le_rfl hnone hall_s
    have hu_smax := mem_of_isTopSubtree_of_isAncestorIn htop_smax1 hy_smax hanc_smax1
    exact hno s_max hs_max_lt hu_smax
  have hanc_zero : isAncestorIn u y (stateSeq n m A 0).tree := by
    have hback0 : ∀ k : ℕ, k ≤ t →
        isAncestorIn u y (stateSeq n m A k).tree → isAncestorIn u y (stateSeq n m A 0).tree := by
      intro k
      induction k with
      | zero => intro _ h; exact h
      | succ k ih =>
        intro hkt hanc_k
        rw [isAncestorIn_stateSeq_succ_iff n m A k (hno k (by omega)) (hy_not_prev k (by omega))]
          at hanc_k
        exact ih (by omega) hanc_k
    exact hback0 t le_rfl huy_anc
  rw [stateSeq_zero_tree] at hanc_zero
  rcases isAncestorIn_heap _ Finset.univ.card Finset.univ u y le_rfl hanc_zero with ⟨_, _, hle⟩
  have hnt_y : nextTouch n m A 0 y ≤ t := by
    classical
    have ht_mem : t ∈ (Finset.range m).filter fun s ↦ 0 ≤ s ∧ y ∈ gridCol n A s :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, Nat.zero_le _, hy_col⟩
    have hne : ((Finset.range m).filter fun s ↦ 0 ≤ s ∧ y ∈ gridCol n A s).Nonempty := ⟨t, ht_mem⟩
    simp only [nextTouch, dite_eq_left hne]
    exact Finset.min'_le _ t ht_mem
  have h0 := le_of_mul_add_le_mul_add hle y.isLt
  have h1 : nextTouch n m A 0 u * (m + 2) ≤ nextTouch n m A 0 y * (m + 2) := by omega
  have h2 : nextTouch n m A 0 u ≤ nextTouch n m A 0 y :=
    Nat.le_of_mul_le_mul_right h1 (by omega : 0 < m + 2)
  omega

private theorem exists_gridCol_cross_of_last {n : ℕ} {A : Finset Point2}
    (hsat : IsArborallySatisfied A)
    (hA_grid : ∀ p ∈ A, ∃ (t : ℕ) (y : Fin n), p = mkPoint2 ((t : ℝ) + 1) ((y.val : ℝ) + 1))
    {s₀ s : ℕ} {z x : Fin n} (hs₀s : s₀ < s)
    (hz_col₀ : z ∈ gridCol n A s₀) (hx_col : x ∈ gridCol n A s)
    (hz_not_col : ∀ r, s₀ < r → r ≤ s → z ∉ gridCol n A r) (hzx : z ≠ x) :
    ∃ (r : ℕ) (w : Fin n), s₀ < r ∧ r ≤ s ∧ min z x ≤ w ∧ w ≤ max z x ∧ w ≠ z ∧
      w ∈ gridCol n A r ∧ w ∈ gridCol n A s₀ := by
  classical
  let cands : Finset (ℕ × Fin n) :=
    ((Finset.Ioc s₀ s) ×ˢ (Finset.univ : Finset (Fin n))).filter fun p ↦
      min z x ≤ p.2 ∧ p.2 ≤ max z x ∧ p.2 ≠ z ∧ p.2 ∈ gridCol n A p.1
  have hmem_sx : (s, x) ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hs₀s, le_rfl⟩, Finset.mem_univ x⟩,
      min_le_right z x, le_max_right z x, hzx.symm, hx_col⟩
  have htimes_ne : (cands.image Prod.fst).Nonempty := ⟨s, Finset.mem_image_of_mem Prod.fst hmem_sx⟩
  let r_star := (cands.image Prod.fst).min' htimes_ne
  have hr_star_mem : r_star ∈ cands.image Prod.fst := Finset.min'_mem _ htimes_ne
  rcases Finset.mem_image.mp hr_star_mem with ⟨p₀, hp₀_mem, hp₀_fst⟩
  let cands_r := cands.filter fun p ↦ p.1 = r_star
  have hcr_ne : cands_r.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀_mem, hp₀_fst⟩⟩
  let zDist : ℕ × Fin n → ℕ := fun p ↦ Int.natAbs ((p.2.val : ℤ) - (z.val : ℤ))
  obtain ⟨p_star, hp_star_mem, hp_star_min⟩ := Finset.exists_mem_eq_inf' hcr_ne zDist
  have hp_star_cands : p_star ∈ cands := (Finset.mem_filter.mp hp_star_mem).1
  have hp_star_fst : p_star.1 = r_star := (Finset.mem_filter.mp hp_star_mem).2
  rcases Finset.mem_filter.mp hp_star_cands with ⟨hp_star_prod, hw_min, hw_max, hw_nez, hw_col⟩
  have hr_star_ioc := (Finset.mem_product.mp hp_star_prod).1
  have hr_star_gt : s₀ < r_star := hp_star_fst ▸ (Finset.mem_Ioc.mp hr_star_ioc).1
  have hr_star_le : r_star ≤ s := hp_star_fst ▸ (Finset.mem_Ioc.mp hr_star_ioc).2
  let w_star := p_star.2
  have hw_col_r : w_star ∈ gridCol n A r_star := hp_star_fst ▸ hw_col
  let tops : Finset (Fin n) := Finset.univ.filter fun u ↦
    min z w_star ≤ u ∧ u ≤ max z w_star ∧ u ∈ gridCol n A s₀
  have htops_ne : tops.Nonempty := ⟨z, Finset.mem_filter.mpr
    ⟨Finset.mem_univ z, min_le_left z w_star, le_max_left z w_star, hz_col₀⟩⟩
  let wDist : Fin n → ℕ := fun u ↦ Int.natAbs ((w_star.val : ℤ) - (u.val : ℤ))
  obtain ⟨w_top, hw_top_mem, hw_top_min⟩ := Finset.exists_mem_eq_inf' htops_ne wDist
  rcases Finset.mem_filter.mp hw_top_mem with ⟨_, hwt_lo, hwt_hi, hwt_col₀⟩
  have hwt_eq : w_top = w_star := by
    by_contra hwt_ne
    have hp₁ : mkPoint2 ((s₀ : ℝ) + 1) ((w_top.val : ℝ) + 1) ∈ A := mem_gridCol_iff.mp hwt_col₀
    have hp₂ : mkPoint2 ((r_star : ℝ) + 1) ((w_star.val : ℝ) + 1) ∈ A :=
      mem_gridCol_iff.mp hw_col_r
    rcases hsat _ hp₁ _ hp₂ with hx | hy | ⟨p₃, hp₃A, hp₃1, hp₃2, hx1, hx2, hy1, hy2⟩
    · simp only [xCoord_mkPoint2, add_left_inj, Nat.cast_inj] at hx; omega
    · simp only [yCoord_mkPoint2, add_left_inj, Nat.cast_inj, Fin.val_inj] at hy
      exact hwt_ne hy
    · rcases hA_grid p₃ hp₃A with ⟨r', w', rfl⟩
      simp only [xCoord_mkPoint2, yCoord_mkPoint2] at hx1 hx2 hy1 hy2
      have hxmin : min ((s₀ : ℝ) + 1) ((r_star : ℝ) + 1) = (s₀ : ℝ) + 1 :=
        min_eq_left (by exact_mod_cast Nat.succ_le_succ (le_of_lt hr_star_gt))
      have hxmax : max ((s₀ : ℝ) + 1) ((r_star : ℝ) + 1) = (r_star : ℝ) + 1 :=
        max_eq_right (by exact_mod_cast Nat.succ_le_succ (le_of_lt hr_star_gt))
      rw [hxmin] at hx1; rw [hxmax] at hx2
      have hr'_lo : s₀ ≤ r' := Nat.cast_le (α := ℝ).mp (by linarith)
      have hr'_hi : r' ≤ r_star := Nat.cast_le (α := ℝ).mp (by linarith)
      have hw'_lo : min w_top w_star ≤ w' := by
        rcases le_total w_top w_star with h | h
        · rw [min_eq_left h]
          have h1 : (w_top.val : ℝ) + 1 ≤ (w_star.val : ℝ) + 1 := by
            exact_mod_cast Nat.succ_le_succ h
          rw [min_eq_left h1] at hy1
          exact Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
        · rw [min_eq_right h]
          have h1 : (w_star.val : ℝ) + 1 ≤ (w_top.val : ℝ) + 1 := by
            exact_mod_cast Nat.succ_le_succ h
          rw [min_eq_right h1] at hy1
          exact Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
      have hw'_hi : w' ≤ max w_top w_star := by
        rcases le_total w_top w_star with h | h
        · rw [max_eq_right h]
          have h1 : (w_top.val : ℝ) + 1 ≤ (w_star.val : ℝ) + 1 := by
            exact_mod_cast Nat.succ_le_succ h
          rw [max_eq_right h1] at hy2
          exact Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
        · rw [max_eq_left h]
          have h1 : (w_star.val : ℝ) + 1 ≤ (w_top.val : ℝ) + 1 := by
            exact_mod_cast Nat.succ_le_succ h
          rw [max_eq_left h1] at hy2
          exact Fin.le_def.mpr (Nat.cast_le (α := ℝ).mp (by linarith))
      have hw'_zw : min z w_star ≤ w' ∧ w' ≤ max z w_star :=
        ⟨le_trans (le_min hwt_lo (min_le_right z w_star)) hw'_lo,
         le_trans hw'_hi (max_le hwt_hi (le_max_right z w_star))⟩
      have hw'_zx : min z x ≤ w' ∧ w' ≤ max z x :=
        ⟨le_trans (le_min (min_le_left z x) hw_min) hw'_zw.1,
         le_trans hw'_zw.2 (max_le (le_max_left z x) hw_max)⟩
      rcases eq_or_lt_of_le hr'_lo with hreq | hr'_gt
      · have hw'_ne : w' ≠ w_top := fun h ↦ hp₃1 (by simp [hreq, h])
        have hw'_tops : w' ∈ tops := Finset.mem_filter.mpr
          ⟨Finset.mem_univ w', hw'_zw.1, hw'_zw.2, mem_gridCol_iff.mpr (hreq ▸ hp₃A)⟩
        have hlt_dist : wDist w' < wDist w_top := by
          dsimp [wDist]
          rcases le_total w_top w_star with h | h
          · rw [min_eq_left h] at hw'_lo; rw [max_eq_right h] at hw'_hi
            have h1 : w_top.val ≤ w'.val := hw'_lo
            have h2 : w'.val ≤ w_star.val := hw'_hi
            have hne : w'.val ≠ w_top.val := fun heq ↦ hw'_ne (Fin.ext heq)
            omega
          · rw [min_eq_right h] at hw'_lo; rw [max_eq_left h] at hw'_hi
            have h1 : w_star.val ≤ w'.val := hw'_lo
            have h2 : w'.val ≤ w_top.val := hw'_hi
            have hne : w'.val ≠ w_top.val := fun heq ↦ hw'_ne (Fin.ext heq)
            omega
        have hle_min : wDist w_top ≤ wDist w' := hw_top_min ▸ Finset.inf'_le wDist hw'_tops
        omega
      · have hw'_nez : w' ≠ z := fun h ↦ hz_not_col r' hr'_gt (le_trans hr'_hi hr_star_le)
          (h ▸ mem_gridCol_iff.mpr hp₃A)
        rcases lt_or_eq_of_le hr'_hi with hr'_lt | hreq
        · have hcands : (r', w') ∈ cands := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Ioc.mpr ⟨hr'_gt, le_trans (le_of_lt hr'_lt) hr_star_le⟩,
               Finset.mem_univ w'⟩,
              hw'_zx.1, hw'_zx.2, hw'_nez, mem_gridCol_iff.mpr hp₃A⟩
          have hle_r : r_star ≤ r' := Finset.min'_le _ r' (Finset.mem_image_of_mem Prod.fst hcands)
          omega
        · have hw'_ne : w' ≠ w_star := fun h ↦ hp₃2 (by simp [hreq, h])
          have hcr : (r', w') ∈ cands_r := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hr'_gt, hreq ▸ hr_star_le⟩,
              Finset.mem_univ w'⟩,
              hw'_zx.1, hw'_zx.2, hw'_nez, mem_gridCol_iff.mpr hp₃A⟩, hreq⟩
          have hlt_dist : zDist (r', w') < zDist p_star := by
            dsimp [zDist, w_star]
            rcases le_total z p_star.2 with h | h
            · rw [min_eq_left h] at hw'_zw; rw [max_eq_right h] at hw'_zw
              have h1 : z.val ≤ w'.val := hw'_zw.1
              have h2 : w'.val ≤ p_star.2.val := hw'_zw.2
              have hne : w'.val ≠ p_star.2.val := fun heq ↦ hw'_ne (Fin.ext heq)
              omega
            · rw [min_eq_right h] at hw'_zw; rw [max_eq_left h] at hw'_zw
              have h1 : p_star.2.val ≤ w'.val := hw'_zw.1
              have h2 : w'.val ≤ z.val := hw'_zw.2
              have hne : w'.val ≠ p_star.2.val := fun heq ↦ hw'_ne (Fin.ext heq)
              omega
          have hle_min : zDist p_star ≤ zDist (r', w') := hp_star_min ▸ Finset.inf'_le zDist hcr
          omega
  exact ⟨r_star, w_star, hr_star_gt, hr_star_le, hw_min, hw_max, hw_nez, hw_col_r,
    hwt_eq ▸ hwt_col₀⟩

private theorem isTopSubtree_stateSeq_succ (n m : ℕ) (A : Finset Point2) (t : ℕ) :
    IsTopSubtree (stateSeq n m A (t + 1)).tree (touchedAt n A (stateSeq n m A t).tree t) := by
  rcases stateSeq_bst_keys n m A t with ⟨hbst, hkeys⟩
  have hall : ∀ k ∈ touchedAt n A (stateSeq n m A t).tree t, inOpenBounds none none k :=
    fun _ _ ↦ ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  have hnone : ∀ a ∈ (none : Option (Fin n)), ∀ b ∈ (none : Option (Fin n)), a < b :=
    fun _ h ↦ by simp at h
  exact isTopSubtree_graftAux _ _ hbst hkeys _ _ none none le_rfl hnone hall

private theorem touchedAt_eq_gridCol {n m : ℕ} {A : Finset Point2}
    (hsat : IsArborallySatisfied A)
    (hA_grid : ∀ p ∈ A, ∃ (t : ℕ) (y : Fin n), p = mkPoint2 ((t : ℝ) + 1) ((y.val : ℝ) + 1)) :
    ∀ (t : ℕ), t < m → touchedAt n A (stateSeq n m A t).tree t = gridCol n A t := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htm
    refine Finset.Subset.antisymm ?_ (gridCol_subset_touchedAt n m A t)
    intro u hu_touched
    by_contra hu_not_col
    rcases exists_prev_touch_of_not_mem_gridCol n m A t htm u hu_touched hu_not_col with
      ⟨r₀, hr₀_lt, hu_r₀⟩
    have hu_col_r₀ : u ∈ gridCol n A r₀ := by
      rwa [ih r₀ hr₀_lt (by omega)] at hu_r₀
    let Su := (Finset.range t).filter fun r ↦ u ∈ gridCol n A r
    have hSu : Su.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₀_lt, hu_col_r₀⟩⟩
    let s := Su.max' hSu
    have hs_mem := Finset.mem_filter.mp (Finset.max'_mem Su hSu)
    have hst : s < t := Finset.mem_range.mp hs_mem.1
    have hu_col_s : u ∈ gridCol n A s := hs_mem.2
    have hu_not_col_after : ∀ r, s < r → r ≤ t → u ∉ gridCol n A r := by
      intro r hr1 hr2 hr_col
      rcases lt_or_eq_of_le hr2 with hrt | rfl
      · exact not_lt.mpr (Finset.le_max' Su r
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrt, hr_col⟩)) hr1
      · exact hu_not_col hr_col
    have hu_not_mid : ∀ r, s < r → r < t → u ∉ touchedAt n A (stateSeq n m A r).tree r := by
      intro r hr1 hr2
      rw [ih r hr2 (by omega)]
      exact hu_not_col_after r hr1 (le_of_lt hr2)
    have hu_touched_copy := hu_touched
    simp only [touchedAt, Finset.mem_filter, Finset.mem_univ, true_and] at hu_touched_copy
    rcases hu_touched_copy with ⟨y, hy_col, huy_anc⟩
    have huy : u ≠ y := fun h ↦ hu_not_col (h ▸ hy_col)
    have hy_not_mid : ∀ r, s < r → r < t → y ∉ touchedAt n A (stateSeq n m A r).tree r := by
      intro r hr1 hr2 hy_r
      let Sy := (Finset.range t).filter fun q ↦
        s < q ∧ y ∈ touchedAt n A (stateSeq n m A q).tree q
      have hSy : Sy.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr2, hr1, hy_r⟩⟩
      let s_max := Sy.max' hSy
      have hs_max_mem := Finset.mem_filter.mp (Finset.max'_mem Sy hSy)
      have hs_max_lt : s_max < t := Finset.mem_range.mp hs_max_mem.1
      have hs_max_gt : s < s_max := hs_max_mem.2.1
      have hy_smax : y ∈ touchedAt n A (stateSeq n m A s_max).tree s_max := hs_max_mem.2.2
      have hno_bet : ∀ q, s_max < q → q < t →
          u ∉ touchedAt n A (stateSeq n m A q).tree q ∧
          y ∉ touchedAt n A (stateSeq n m A q).tree q := by
        intro q hq1 hq2
        refine ⟨hu_not_mid q (lt_trans hs_max_gt hq1) hq2, fun hy_q ↦
          not_lt.mpr (Finset.le_max' Sy q
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq2,
              lt_trans hs_max_gt hq1, hy_q⟩)) hq1⟩
      have hanc_smax1 : isAncestorIn u y (stateSeq n m A (s_max + 1)).tree := by
        have hback : ∀ d : ℕ, s_max + 1 + d ≤ t →
            isAncestorIn u y (stateSeq n m A (s_max + 1 + d)).tree →
            isAncestorIn u y (stateSeq n m A (s_max + 1)).tree := by
          intro d
          induction d with
          | zero => intro _ h; exact h
          | succ d ihd =>
            intro hle hanc_d
            rcases hno_bet (s_max + 1 + d) (by omega) (by omega) with ⟨hu_no, hy_no⟩
            have hstep_eq : s_max + 1 + (d + 1) = (s_max + 1 + d) + 1 := by omega
            rw [hstep_eq, isAncestorIn_stateSeq_succ_iff n m A _ hu_no hy_no] at hanc_d
            exact ihd (by omega) hanc_d
        obtain ⟨d, hd⟩ : ∃ d, s_max + 1 + d = t := ⟨t - (s_max + 1), by omega⟩
        exact hback d (by omega) (hd ▸ huy_anc)
      have hu_smax := mem_of_isTopSubtree_of_isAncestorIn
        (isTopSubtree_stateSeq_succ n m A s_max) hy_smax hanc_smax1
      exact hu_not_mid s_max hs_max_gt hs_max_lt hu_smax
    have hanc_s1 : isAncestorIn u y (stateSeq n m A (s + 1)).tree := by
      have hback : ∀ d : ℕ, s + 1 + d ≤ t →
          isAncestorIn u y (stateSeq n m A (s + 1 + d)).tree →
          isAncestorIn u y (stateSeq n m A (s + 1)).tree := by
        intro d
        induction d with
        | zero => intro _ h; exact h
        | succ d ihd =>
          intro hle hanc_d
          have hstep_eq : s + 1 + (d + 1) = (s + 1 + d) + 1 := by omega
          rw [hstep_eq, isAncestorIn_stateSeq_succ_iff n m A _
            (hu_not_mid (s + 1 + d) (by omega) (by omega))
            (hy_not_mid (s + 1 + d) (by omega) (by omega))] at hanc_d
          exact ihd (by omega) hanc_d
      obtain ⟨d, hd⟩ : ∃ d, s + 1 + d = t := ⟨t - (s + 1), by omega⟩
      exact hback d (by omega) (hd ▸ huy_anc)
    rcases exists_gridCol_cross_of_last hsat hA_grid hst hu_col_s hy_col hu_not_col_after huy with
      ⟨r, w, hr_gt, hr_le, hw_lo, hw_hi, _, hw_col_r, hw_col_s⟩
    have hanc_uw : isAncestorIn u w (stateSeq n m A (s + 1)).tree :=
      isAncestorIn_of_between _ u y w (stateSeq_bst_keys n m A (s + 1)).1
        (by rw [(stateSeq_bst_keys n m A (s + 1)).2]; exact Finset.mem_univ w)
        hanc_s1 hw_lo hw_hi
    have hnt_u : t + 1 ≤ nextTouch n m A (s + 1) u :=
      le_nextTouch_of_not_mem_range (by omega) fun q hq1 hq2 ↦
        hu_not_col_after q (by omega) (by omega)
    have hnt_w : nextTouch n m A (s + 1) w ≤ r :=
      nextTouch_le_of_mem_gridCol (by omega) (by omega) hw_col_r
    have hnt_le := nextTouch_le_of_isAncestorIn_graftTreap A s (by omega)
      (gridCol_subset_touchedAt n m A s hu_col_s)
      (gridCol_subset_touchedAt n m A s hw_col_s) hanc_uw
    omega

/-- **DHIKP Grid-to-BST Execution Lemma (General Sequence Version)** (Section 3.1): Any arborally
satisfied point set `A` on `{1, …, m} × {1, …, n}` containing the graph
`{ (t + 1, X(t) + 1) | t : Fin m }` of an access sequence `X : Fin m → Fin n` yields a valid BST
execution serving `X` of total cost equal to `A.card`. -/
theorem bstExecution_of_gridArborallySatisfied_seq {n m : ℕ} (X : Fin m → Fin n)
    {A : Finset Point2} (hsat : IsArborallySatisfied A)
    (hA_grid : ∀ p ∈ A, ∃ (t : Fin m) (y : Fin n), p = mkPoint2 ((t.val : ℝ) + 1) ((y.val : ℝ) + 1))
    (hX_sub : ∀ t : Fin m, mkPoint2 ((t.val : ℝ) + 1) (((X t).val : ℝ) + 1) ∈ A) :
    ∃ (T₀ : BinaryTree (Fin n)) (trees : Fin (m + 1) → BinaryTree (Fin n))
      (touched : Fin m → Finset (Fin n)),
      IsValidBSTExecution X T₀ trees touched ∧ ∑ t : Fin m, (touched t).card = A.card := by
  classical
  have hA_grid_nat :
      ∀ p ∈ A, ∃ (t : ℕ) (y : Fin n), p = mkPoint2 ((t : ℝ) + 1) ((y.val : ℝ) + 1) := by
    intro p hp; rcases hA_grid p hp with ⟨t, y, rfl⟩; exact ⟨t.val, y, rfl⟩
  let trees : Fin (m + 1) → BinaryTree (Fin n) := fun t ↦ (stateSeq n m A t.val).tree
  let touched : Fin m → Finset (Fin n) := fun t ↦ touchedAt n A (stateSeq n m A t.val).tree t.val
  refine ⟨trees 0, trees, touched, ⟨rfl, fun t ↦ ?_⟩, ?_⟩
  · rcases stateSeq_bst_keys n m A t.val with ⟨hbst0, hkeys0⟩
    rcases stateSeq_bst_keys n m A (t.val + 1) with ⟨hbst1, hkeys1⟩
    have hXt_col : X t ∈ gridCol n A t.val := mem_gridCol_iff.mpr (hX_sub t)
    have hXt_touched : X t ∈ touched t := gridCol_subset_touchedAt n m A t.val hXt_col
    have htop0 : IsTopSubtree (trees t.castSucc) (touched t) := isTopSubtree_touchedAt n m A t.val
    have htop1 : IsTopSubtree (trees t.succ) (touched t) := isTopSubtree_stateSeq_succ n m A t.val
    have hhang : hangingSubtrees (trees t.castSucc) (touched t) =
        hangingSubtrees (trees t.succ) (touched t) :=
      (hangingSubtrees_graftTreap _ _ _ hbst0 hkeys0 htop0).symm
    exact ⟨hbst0, hbst1, hkeys0, hkeys1, hXt_touched, htop0, htop1, hhang⟩
  · have htouched_eq : ∀ t : Fin m, touched t = gridCol n A t.val := fun t ↦
      touchedAt_eq_gridCol hsat hA_grid_nat t.val t.isLt
    let sig := (Finset.univ : Finset (Fin m)).sigma fun t ↦ gridCol n A t.val
    have hcard_sig : sig.card = ∑ t : Fin m, (touched t).card := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [htouched_eq t]
    have hinj : Set.InjOn (fun p : Σ _ : Fin m, Fin n ↦
        mkPoint2 ((p.1.val : ℝ) + 1) ((p.2.val : ℝ) + 1)) sig := by
      rintro ⟨t₁, y₁⟩ _ ⟨t₂, y₂⟩ _ heq
      simp only [mkPoint2_inj, add_left_inj, Nat.cast_inj, Fin.val_inj] at heq
      rcases heq with ⟨rfl, rfl⟩; rfl
    have hmap_eq : sig.image (fun p : Σ _ : Fin m, Fin n ↦
        mkPoint2 ((p.1.val : ℝ) + 1) ((p.2.val : ℝ) + 1)) = A := by
      ext q
      constructor
      · intro hq
        rcases Finset.mem_image.mp hq with ⟨⟨t, y⟩, hmem, rfl⟩
        exact mem_gridCol_iff.mp (Finset.mem_sigma.mp hmem).2
      · intro hq
        rcases hA_grid q hq with ⟨t, y, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨t, y⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ t, mem_gridCol_iff.mpr hq⟩, rfl⟩
    rw [← hcard_sig, ← Finset.card_image_of_injOn hinj, hmap_eq]

/-- **DHIKP Grid-to-BST Execution Lemma** (Section 3.1): Any arborally satisfied point set `A`
on `{1, …, n} × {1, …, n}` containing the graph `{ (t + 1, X(t) + 1) | t : Fin n }` of an access
sequence `X : Fin n → Fin n` yields a valid BST execution serving `X` of total cost equal to
`A.card`. -/
theorem bstExecution_of_gridArborallySatisfied {n : ℕ} (X : Fin n → Fin n)
    {A : Finset Point2} (hsat : IsArborallySatisfied A)
    (hA_grid : ∀ p ∈ A, ∃ (t y : Fin n), p = mkPoint2 ((t.val : ℝ) + 1) ((y.val : ℝ) + 1))
    (hX_sub : ∀ t : Fin n, mkPoint2 ((t.val : ℝ) + 1) (((X t).val : ℝ) + 1) ∈ A) :
    ∃ (T₀ : BinaryTree (Fin n)) (trees : Fin (n + 1) → BinaryTree (Fin n))
      (touched : Fin n → Finset (Fin n)),
      IsValidBSTExecution X T₀ trees touched ∧ ∑ t : Fin n, (touched t).card = A.card :=
  bstExecution_of_gridArborallySatisfied_seq X hsat hA_grid hX_sub

/-- **Demaine–Harmon–Iacono–Kane–Pătrașcu Geometric-to-BST Theorem** (Section 3.1):
Every arborally satisfied superset `A ⊇ permPointSet X` for a permutation `X : Equiv.Perm (Fin n)`
(`1 ≤ n`) yields a valid BST execution serving `X` of total cost at most `A.card`. -/
theorem bstExecution_of_arborallySatisfied {n : ℕ} (hn : 1 ≤ n) (X : Equiv.Perm (Fin n))
    {A : Finset Point2} (hsub : permPointSet X ⊆ A) (hsat : IsArborallySatisfied A) :
    ∃ (T₀ : BinaryTree (Fin n)) (trees : Fin (n + 1) → BinaryTree (Fin n))
      (touched : Fin n → Finset (Fin n)),
      IsValidBSTExecution X T₀ trees touched ∧ ∑ t : Fin n, (touched t).card ≤ A.card := by
  classical
  let A' := A.image (snapPoint n hn)
  have hsat' : IsArborallySatisfied A' := isArborallySatisfied_image_snapPoint hn hsat
  have hA'_grid : ∀ p ∈ A', ∃ (t y : Fin n), p = mkPoint2 ((t.val : ℝ) + 1) ((y.val : ℝ) + 1) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
    exact ⟨snapCoord n hn (xCoord q), snapCoord n hn (yCoord q), rfl⟩
  have hX_sub' : ∀ t : Fin n, mkPoint2 ((t.val : ℝ) + 1) (((X t).val : ℝ) + 1) ∈ A' := by
    intro t
    have hmem_perm : mkPoint2 ((t.val : ℝ) + 1) (((X t).val : ℝ) + 1) ∈ permPointSet X :=
      Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
    have hsnap : snapPoint n hn (mkPoint2 ((t.val : ℝ) + 1) (((X t).val : ℝ) + 1)) =
        mkPoint2 ((t.val : ℝ) + 1) (((X t).val : ℝ) + 1) := by
      simp [snapPoint_def, snapCoord_nat_add_one hn]
    exact hsnap ▸ Finset.mem_image.mpr ⟨_, hsub hmem_perm, rfl⟩
  rcases bstExecution_of_gridArborallySatisfied (⇑X) hsat' hA'_grid hX_sub' with
    ⟨T₀, trees, touched, hexec, hcost⟩
  exact ⟨T₀, trees, touched, hexec, hcost ▸ Finset.card_image_le⟩

/-- **Demaine–Harmon–Iacono–Kane–Pătrașcu Equivalence** (Section 3.1, Demaine et al. 2007):
A permutation access sequence `X : Equiv.Perm (Fin n)` (`1 ≤ n`) can be served by a valid BST
execution of total cost at most `C` if and only if `permPointSet X` admits an arborally satisfied
superset `A` of cardinality at most `C`. -/
theorem bstExecution_iff_arborallySatisfied {n : ℕ} (hn : 1 ≤ n) (X : Equiv.Perm (Fin n))
    (C : ℕ) :
    (∃ (T₀ : BinaryTree (Fin n)) (trees : Fin (n + 1) → BinaryTree (Fin n))
        (touched : Fin n → Finset (Fin n)),
      IsValidBSTExecution X T₀ trees touched ∧ ∑ t : Fin n, (touched t).card ≤ C) ↔
    (∃ A : Finset Point2, permPointSet X ⊆ A ∧ IsArborallySatisfied A ∧ A.card ≤ C) := by
  constructor
  · rintro ⟨T₀, trees, touched, hexec, hcost⟩
    rcases exists_arborallySatisfied_of_validBSTExecution (⇑X) hexec with
      ⟨A, hsat, hcardA, hX_sub⟩
    refine ⟨A, ?_, hsat, by omega⟩
    intro p hp
    rw [permPointSet_def] at hp
    rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
    exact hX_sub t
  · rintro ⟨A, hsub, hsat, hcardA⟩
    rcases bstExecution_of_arborallySatisfied hn X hsub hsat with
      ⟨T₀, trees, touched, hexec, hcost⟩
    exact ⟨T₀, trees, touched, hexec, le_trans hcost hcardA⟩

/-- **DHIKP Optimal Cost Equality** (Section 3.1, Demaine et al. 2007): For every permutation
access sequence `X : Equiv.Perm (Fin n)` (`1 ≤ n`), the offline optimal BST cost `bstOpt n n X`
equals the minimum cardinality of an arborally satisfied superset of `permPointSet X`. -/
theorem bstOpt_eq_minArborallySatisfied {n : ℕ} (hn : 1 ≤ n) (X : Equiv.Perm (Fin n)) :
    bstOpt n n X =
      sInf { c : ℕ | ∃ A : Finset Point2,
        permPointSet X ⊆ A ∧ IsArborallySatisfied A ∧ A.card = c } := by
  let S : Set ℕ := { c : ℕ | ∃ A : Finset Point2,
    permPointSet X ⊆ A ∧ IsArborallySatisfied A ∧ A.card = c }
  rcases exists_arborallySatisfied_superset_le_bstOpt X with ⟨A₀, hsub₀, hsat₀, hcard₀⟩
  have hS_ne : S.Nonempty := ⟨A₀.card, A₀, hsub₀, hsat₀, rfl⟩
  refine le_antisymm ?_ (le_trans (Nat.sInf_le ⟨A₀, hsub₀, hsat₀, rfl⟩) hcard₀)
  rcases Nat.sInf_mem hS_ne with ⟨A, hsub, hsat, hcardA⟩
  rcases bstExecution_of_arborallySatisfied hn X hsub hsat with
    ⟨T₀, trees, touched, hexec, hcost⟩
  have hmem : ∑ t : Fin n, (touched t).card ∈
      { c : ℕ | ∃ (T₀ : BinaryTree (Fin n)) (trees : Fin (n + 1) → BinaryTree (Fin n))
        (touched : Fin n → Finset (Fin n)),
        IsValidBSTExecution X T₀ trees touched ∧ ∑ t : Fin n, (touched t).card = c } :=
    ⟨T₀, trees, touched, hexec, rfl⟩
  exact le_trans (Nat.sInf_le hmem) (hcardA ▸ hcost)

/-- **Section 3.1 Permutation Corollary**: Every permutation access sequence
`X : Equiv.Perm (Fin n)` (`1 ≤ n`) avoiding a permutation pattern `π` of size `k ≥ 1` has offline
optimal BST cost `bstOpt n n X ≤ n + (n - 1) * (2 * (2 * ⌈5 * c_π⌉) + 4) ^ 2 = O(n * c_π^2)`. -/
theorem bstOpt_le_of_avoidsPattern {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin k)) {X : Equiv.Perm (Fin n)} (hav : PermAvoidsPattern X π) :
    bstOpt n n X ≤
      n + (n - 1) * (2 * (2 * Nat.ceil (5 * π.furediHajnalLimit)) + 4) ^ 2 := by
  have hav_pts : PointSetAvoidsPattern (permPointSet X) π := fun hcont ↦
    hav ((pointSetContainsPattern_permPointSet_iff X π).mp hcont)
  rcases exists_arborallySatisfied_superset_of_avoidsPattern hk π
    (inGeneralPosition_permPointSet X) hav_pts with ⟨A, hsub, hsat, hcardA⟩
  rw [card_permPointSet] at hcardA
  rcases bstExecution_of_arborallySatisfied hn X hsub hsat with
    ⟨T₀, trees, touched, hexec, hcost⟩
  have hmem : ∑ t : Fin n, (touched t).card ∈
      { c : ℕ | ∃ (T₀ : BinaryTree (Fin n)) (trees : Fin (n + 1) → BinaryTree (Fin n))
        (touched : Fin n → Finset (Fin n)),
        IsValidBSTExecution X T₀ trees touched ∧ ∑ t : Fin n, (touched t).card = c } :=
    ⟨T₀, trees, touched, hexec, rfl⟩
  exact le_trans (Nat.sInf_le hmem) (by omega)

/-- **Theorem 1 (General Access Sequence, Füredi–Hajnal Bound)** (Section 1 & Section 3.4):
Every BST access sequence `X : Fin m → Fin n` (`1 ≤ n`, `1 ≤ m`) avoiding a permutation pattern `π`
of size `k ≥ 1` has offline optimal BST cost bounded in terms of `m` and the Füredi–Hajnal limit
of `π[21]`. -/
theorem bstOpt_le_of_avoidsPattern_seq {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin k)) {X : Fin m → Fin n}
    (hav : SeqAvoidsPattern (fun t : Fin m ↦ ((X t).val : ℝ)) π) :
    bstOpt n m X ≤
      m + (m - 1) * (2 * (2 * Nat.ceil
        (5 * (permUniformInflation π (revPerm 2)).furediHajnalLimit)) + 4) ^ 2 := by
  classical
  let P_X : Finset Point2 :=
    Finset.univ.image fun t : Fin m ↦ mkPoint2 ((t.val : ℝ) + 1) (((X t).val : ℝ) + 1)
  have hPX_card : P_X.card ≤ m := by
    calc P_X.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  have hPX_av : PointSetAvoidsPattern P_X π := by
    rintro ⟨f, hfP, hfx, hfy⟩
    choose g hg_mem using fun i ↦ Finset.mem_image.mp (hfP i)
    have hg_mono : StrictMono g := by
      intro i j hij
      have hx := hfx i j hij
      rw [← (hg_mem i).2, ← (hg_mem j).2] at hx
      simp only [xCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt] at hx
      exact hx
    apply hav
    refine ⟨OrderEmbedding.ofStrictMono g hg_mono, fun i j ↦ ?_⟩
    have hy := hfy i j
    rw [← (hg_mem i).2, ← (hg_mem j).2] at hy
    simpa [OrderEmbedding.ofStrictMono, yCoord_mkPoint2] using hy
  rcases exists_smallPerturbation P_X with ⟨ε₀, hε₀_pos, hε₀_bd⟩
  let δ : ℝ := 1 / (2 * ((m : ℝ) + (n : ℝ) + 2))
  have hδ_pos : 0 < δ := by positivity
  let ε : ℝ := min ε₀ δ
  have hε_pos : 0 < ε := lt_min hε₀_pos hδ_pos
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le_δ : ε ≤ δ := min_le_right _ _
  have hε_small : IsSmallPerturbation P_X ε := by
    refine ⟨hε_pos, fun p hp q hq ↦ ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩⟩
    · have h1 := (hε₀_bd p hp q hq).1 hx
      have h2 : ε * |yCoord p - yCoord q| ≤ ε₀ * |yCoord p - yCoord q| :=
        mul_le_mul_of_nonneg_right hε_le_ε₀ (abs_nonneg _)
      linarith
    · have h1 := (hε₀_bd p hp q hq).2 hy
      have h2 : ε * |xCoord p - xCoord q| ≤ ε₀ * |xCoord p - xCoord q| :=
        mul_le_mul_of_nonneg_right hε_le_ε₀ (abs_nonneg _)
      linarith
  let Q := P_X.image (perturbPoint ε)
  have hQ_gp : InGeneralPosition Q := inGeneralPosition_image_perturbPoint hε_small
  have hQ_av : PointSetAvoidsPattern Q (permUniformInflation π (revPerm 2)) :=
    avoids_inflation_image_perturbPoint π hε_small hPX_av
  have hk2 : 1 ≤ k * 2 := by omega
  rcases exists_arborallySatisfied_superset_of_avoidsPattern hk2
      (permUniformInflation π (revPerm 2)) hQ_gp hQ_av with ⟨A_Q, hsub_Q, hsat_Q, hcard_Q⟩
  let A := A_Q.image (snapPointRect m n hm hn)
  have hsat_A : IsArborallySatisfied A := isArborallySatisfied_image_snapPointRect hm hn hsat_Q
  have hA_grid : ∀ p ∈ A, ∃ (t : Fin m) (y : Fin n),
      p = mkPoint2 ((t.val : ℝ) + 1) ((y.val : ℝ) + 1) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
    exact ⟨snapCoord m hm (xCoord q), snapCoord n hn (yCoord q), rfl⟩
  have hX_sub : ∀ t : Fin m, mkPoint2 ((t.val : ℝ) + 1) (((X t).val : ℝ) + 1) ∈ A := by
    intro t
    let pt := mkPoint2 ((t.val : ℝ) + 1) (((X t).val : ℝ) + 1)
    have hpt_PX : pt ∈ P_X := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
    have hpt_AQ : perturbPoint ε pt ∈ A_Q := hsub_Q (Finset.mem_image_of_mem _ hpt_PX)
    have hx_bounds : (t.val : ℝ) + 1 ≤ xCoord (perturbPoint ε pt) ∧
        xCoord (perturbPoint ε pt) < (t.val : ℝ) + 2 := by
      simp only [xCoord_perturbPoint, xCoord_mkPoint2, yCoord_mkPoint2, pt]
      have hy_pos : (0 : ℝ) < ((X t).val : ℝ) + 1 := by positivity
      have hy_lt : ((X t).val : ℝ) + 1 ≤ (n : ℝ) := by
        have := (X t).isLt
        exact_mod_cast (by omega : (X t).val + 1 ≤ n)
      have hmul_pos : 0 < ε * (((X t).val : ℝ) + 1) := mul_pos hε_pos hy_pos
      have hmul_lt : ε * (((X t).val : ℝ) + 1) < 1 := by
        calc ε * (((X t).val : ℝ) + 1)
            ≤ δ * (n : ℝ) := mul_le_mul hε_le_δ hy_lt (le_of_lt hy_pos) (le_of_lt hδ_pos)
          _ = (n : ℝ) / (2 * ((m : ℝ) + (n : ℝ) + 2)) := by dsimp [δ]; ring
          _ < 1 := by
            rw [div_lt_one (by positivity)]
            linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m,
                      show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      constructor <;> linarith
    have hy_bounds : ((X t).val : ℝ) + 1 ≤ yCoord (perturbPoint ε pt) ∧
        yCoord (perturbPoint ε pt) < ((X t).val : ℝ) + 2 := by
      simp only [yCoord_perturbPoint, xCoord_mkPoint2, yCoord_mkPoint2, pt]
      have ht_pos : (0 : ℝ) < (t.val : ℝ) + 1 := by positivity
      have ht_lt : (t.val : ℝ) + 1 ≤ (m : ℝ) := by
        have := t.isLt
        exact_mod_cast (by omega : t.val + 1 ≤ m)
      have hmul_pos : 0 < ε * ((t.val : ℝ) + 1) := mul_pos hε_pos ht_pos
      have hmul_lt : ε * ((t.val : ℝ) + 1) < 1 := by
        calc ε * ((t.val : ℝ) + 1)
            ≤ δ * (m : ℝ) := mul_le_mul hε_le_δ ht_lt (le_of_lt ht_pos) (le_of_lt hδ_pos)
          _ = (m : ℝ) / (2 * ((m : ℝ) + (n : ℝ) + 2)) := by dsimp [δ]; ring
          _ < 1 := by
            rw [div_lt_one (by positivity)]
            linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m,
                      show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      constructor <;> linarith
    have hsnap_pt : snapPointRect m n hm hn (perturbPoint ε pt) = pt := by
      simp only [snapPointRect_def,
        snapCoord_Ico_eq hm t hx_bounds.1 hx_bounds.2,
        snapCoord_Ico_eq hn (X t) hy_bounds.1 hy_bounds.2]
      rfl
    change pt ∈ A
    exact hsnap_pt ▸ Finset.mem_image_of_mem _ hpt_AQ
  rcases bstExecution_of_gridArborallySatisfied_seq X hsat_A hA_grid hX_sub with
    ⟨T₀, trees, touched, hexec, hcost⟩
  have hmem : ∑ t : Fin m, (touched t).card ∈
      { c : ℕ | ∃ (T₀ : BinaryTree (Fin n)) (trees : Fin (m + 1) → BinaryTree (Fin n))
        (touched : Fin m → Finset (Fin n)),
        IsValidBSTExecution X T₀ trees touched ∧ ∑ t : Fin m, (touched t).card = c } :=
    ⟨T₀, trees, touched, hexec, rfl⟩
  have hQ_card : Q.card ≤ m := le_trans Finset.card_image_le hPX_card
  have hA_card : A.card ≤ A_Q.card := Finset.card_image_le
  have hsub_le : Q.card - 1 ≤ m - 1 := Nat.sub_le_sub_right hQ_card 1
  have hmul_le : (Q.card - 1) * (2 * (2 * Nat.ceil
      (5 * (permUniformInflation π (revPerm 2)).furediHajnalLimit)) + 4) ^ 2 ≤
      (m - 1) * (2 * (2 * Nat.ceil
        (5 * (permUniformInflation π (revPerm 2)).furediHajnalLimit)) + 4) ^ 2 :=
    Nat.mul_le_mul_right _ hsub_le
  exact le_trans (Nat.sInf_le hmem) (by omega)

/-- **Theorem 1 (Unconditional `2^{O(k log k)} * m` Bound)**: Every BST access sequence
`X : Fin m → Fin n` (`1 ≤ n`, `1 ≤ m`) avoiding a permutation pattern `π` of size `k ≥ 1`
has offline optimal BST cost `bstOpt n m X ≤ 2 ^ (16 * k * (Nat.log 2 k + 2) + 16) * m`. -/
theorem bstOpt_le_of_avoidsPattern_seq_exp {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin k)) {X : Fin m → Fin n}
    (hav : SeqAvoidsPattern (fun t : Fin m ↦ ((X t).val : ℝ)) π) :
    bstOpt n m X ≤ 2 ^ (16 * k * (Nat.log 2 k + 2) + 16) * m := by
  have hbase := bstOpt_le_of_avoidsPattern_seq hn hm hk π hav
  set σ := permUniformInflation π (revPerm 2)
  have hk2 : 1 ≤ k * 2 := by omega
  have hfh := Equiv.Perm.furediHajnalLimit_le_two_pow_mul_log hk2 σ
  have hlog_2k : Nat.log 2 (k * 2) = Nat.log 2 k + 1 :=
    Nat.log_mul_base (by omega : 1 < 2) (by omega : k ≠ 0)
  rw [hlog_2k] at hfh
  set E := (2 * (k * 2) + 4) * (Nat.log 2 k + 2) + 1
  have hceil : Nat.ceil (5 * σ.furediHajnalLimit) ≤ 2 ^ (E + 3) := by
    refine Nat.ceil_le.mpr ?_
    have h5 : (5 : ℝ) * σ.furediHajnalLimit ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ E := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ E := by positivity
      linarith
    have hpow : (2 : ℝ) ^ 3 * (2 : ℝ) ^ E = ((2 ^ (E + 3) : ℕ) : ℝ) := by
      push_cast; rw [← pow_add]; ring_nf
    exact hpow ▸ h5
  have hlin : 2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4 ≤ 2 ^ (E + 6) := by
    calc 2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4
        ≤ 4 * 2 ^ (E + 3) + 4 := by omega
      _ = 2 ^ (E + 5) + 4 := by
          have : 4 * 2 ^ (E + 3) = 2 ^ (E + 5) := by
            rw [show E + 5 = (E + 3) + 2 by omega, pow_add]; ring
          linarith
      _ ≤ 2 ^ (E + 5) + 2 ^ (E + 5) := by
          have : 4 ≤ 2 ^ (E + 5) :=
            le_trans (by norm_num : 4 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
          omega
      _ = 2 ^ (E + 6) := by rw [pow_succ']; ring
  have hsq : (2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4) ^ 2 ≤ 2 ^ (2 * E + 12) := by
    calc (2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4) ^ 2
        ≤ (2 ^ (E + 6)) ^ 2 := Nat.pow_le_pow_left hlin 2
      _ = 2 ^ (2 * E + 12) := by rw [← pow_mul]; ring_nf
  have hm_bd : m + (m - 1) * (2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4) ^ 2 ≤
      2 ^ (2 * E + 13) * m := by
    have h1 : (m - 1) * (2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4) ^ 2 ≤
        m * 2 ^ (2 * E + 12) := Nat.mul_le_mul (Nat.sub_le m 1) hsq
    have h2 : m ≤ m * 2 ^ (2 * E + 12) :=
      Nat.le_mul_of_pos_right m (by positivity)
    have h3 : m * 2 ^ (2 * E + 12) + m * 2 ^ (2 * E + 12) = 2 ^ (2 * E + 13) * m := by
      rw [show 2 * E + 13 = (2 * E + 12) + 1 by omega, pow_succ']; ring
    omega
  have hexp : 2 * E + 13 ≤ 16 * k * (Nat.log 2 k + 2) + 16 := by
    have hE_eq : 2 * E + 13 = (8 * k + 8) * (Nat.log 2 k + 2) + 15 := by dsimp [E]; ring
    have hk_le : 8 * k + 8 ≤ 16 * k := by omega
    have hmul := Nat.mul_le_mul_right (Nat.log 2 k + 2) hk_le
    omega
  exact le_trans hbase (le_trans hm_bd (Nat.mul_le_mul_right m
    (Nat.pow_le_pow_right (by omega) hexp)))

/-- **Theorem 1 (Full `2^{O(k)} * m` Bound under Fox's Hypothesis)** (`arxiv.tex:227-229`,
`arXiv:1310.8378`): Assuming `Equiv.Perm.FurediHajnalExponentialBoundHypothesis`, there exists a
universal constant `C : ℕ` such that every BST access sequence `X : Fin m → Fin n`
(`1 ≤ n`, `1 ≤ m`) avoiding a permutation pattern `π` of size `k ≥ 1` has offline optimal BST
cost `bstOpt n m X ≤ 2 ^ (C * k) * m`. -/
theorem bstOpt_le_of_avoidsPattern_exp
    (hFox : Equiv.Perm.FurediHajnalExponentialBoundHypothesis) :
    ∃ C : ℕ, ∀ {n m k : ℕ}, 1 ≤ n → 1 ≤ m → 1 ≤ k →
      ∀ (π : Equiv.Perm (Fin k)) (X : Fin m → Fin n),
        SeqAvoidsPattern (fun t : Fin m ↦ ((X t).val : ℝ)) π →
        bstOpt n m X ≤ 2 ^ (C * k) * m := by
  rcases hFox with ⟨C₀, hC₀⟩
  refine ⟨4 * C₀ + 13, fun {n m k} hn hm hk π X hav ↦ ?_⟩
  have hbase := bstOpt_le_of_avoidsPattern_seq hn hm hk π hav
  set σ := permUniformInflation π (revPerm 2)
  have hk2 : 1 ≤ k * 2 := by omega
  have hfh := hC₀ (k * 2) hk2 σ
  have hceil : Nat.ceil (5 * σ.furediHajnalLimit) ≤ 2 ^ (2 * C₀ * k + 3) := by
    refine Nat.ceil_le.mpr ?_
    have h5 : (5 : ℝ) * σ.furediHajnalLimit ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ (C₀ * (k * 2)) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (C₀ * (k * 2)) := by positivity
      linarith
    have hpow : (2 : ℝ) ^ 3 * (2 : ℝ) ^ (C₀ * (k * 2)) = ((2 ^ (2 * C₀ * k + 3) : ℕ) : ℝ) := by
      push_cast; rw [← pow_add]; ring_nf
    exact hpow ▸ h5
  have hlin : 2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4 ≤ 2 ^ (2 * C₀ * k + 6) := by
    calc 2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4
        ≤ 4 * 2 ^ (2 * C₀ * k + 3) + 4 := by omega
      _ = 2 ^ (2 * C₀ * k + 5) + 4 := by
          have : 4 * 2 ^ (2 * C₀ * k + 3) = 2 ^ (2 * C₀ * k + 5) := by
            rw [show 2 * C₀ * k + 5 = (2 * C₀ * k + 3) + 2 by omega, pow_add]; ring
          linarith
      _ ≤ 2 ^ (2 * C₀ * k + 5) + 2 ^ (2 * C₀ * k + 5) := by
          have : 4 ≤ 2 ^ (2 * C₀ * k + 5) :=
            le_trans (by norm_num : 4 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
          omega
      _ = 2 ^ (2 * C₀ * k + 6) := by rw [pow_succ']; ring
  have hsq : (2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4) ^ 2 ≤
      2 ^ (4 * C₀ * k + 12) := by
    calc (2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4) ^ 2
        ≤ (2 ^ (2 * C₀ * k + 6)) ^ 2 := Nat.pow_le_pow_left hlin 2
      _ = 2 ^ (4 * C₀ * k + 12) := by rw [← pow_mul]; ring_nf
  have hm_bd : m + (m - 1) * (2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4) ^ 2 ≤
      2 ^ (4 * C₀ * k + 13) * m := by
    have h1 : (m - 1) * (2 * (2 * Nat.ceil (5 * σ.furediHajnalLimit)) + 4) ^ 2 ≤
        m * 2 ^ (4 * C₀ * k + 12) := Nat.mul_le_mul (Nat.sub_le m 1) hsq
    have h2 : m ≤ m * 2 ^ (4 * C₀ * k + 12) := Nat.le_mul_of_pos_right m (by positivity)
    have h3 : m * 2 ^ (4 * C₀ * k + 12) + m * 2 ^ (4 * C₀ * k + 12) =
        2 ^ (4 * C₀ * k + 13) * m := by
      rw [show 4 * C₀ * k + 13 = (4 * C₀ * k + 12) + 1 by omega, pow_succ']; ring
    omega
  have hexp : 4 * C₀ * k + 13 ≤ (4 * C₀ + 13) * k := by
    have : 13 ≤ 13 * k := by nlinarith
    nlinarith
  exact le_trans hbase (le_trans hm_bd (Nat.mul_le_mul_right m
    (Nat.pow_le_pow_right (by omega) hexp)))

end Papers.arxiv_2310_04236
