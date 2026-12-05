module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.WeightedMatchingShrink
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Edmonds' Weighted Matching: Blossom Rerooting (`rerootPass`)

Correctness of the flat top-down blossom rerooting pass (`rerootPass`) used during augmentation.

## Main results

* `Papers.arxiv_2311_17010.rerootPass_spec`: top-down rerooting preserves `EdmondsBaseInv`,
  blossom count, and blossom duals, while matching every vertex inside `markedTops`.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Inner Loop of `rerootStep` and `rerootPass` -/

private lemma reroot_inner_foldl {n N : ℕ} (blossoms : List Blossom)
    (subs' : List ℕ) (edges' : List (ℕ × ℕ))
    (hodd : Odd subs'.length)
    (hnd : subs'.Nodup)
    (hsub_lt : ∀ b ∈ subs', b < N)
    (hdisj : subs'.Pairwise fun b₁ b₂ =>
      ∀ x, x ∈ vertsOf n blossoms b₁ → x ∉ vertsOf n blossoms b₂)
    (hvlt : ∀ b ∈ subs', ∀ x ∈ vertsOf n blossoms b, x < n)
    (hedges : ∀ m < subs'.length,
      (edges'.getD m (0, 0)).1 ∈ vertsOf n blossoms (subs'.getD m 0) ∧
      (edges'.getD m (0, 0)).2 ∈ vertsOf n blossoms (subs'.getD ((m + 1) % subs'.length) 0))
    (mate : List (Option ℕ)) (need0 : List (Option ℕ))
    (hm_len : mate.length = n) (hn_len : need0.length = N) :
    let k := subs'.length / 2
    let res := (List.range k).foldl
      (fun (st : List (Option ℕ) × List (Option ℕ)) t =>
        let (m, nd) := st
        let s1 := subs'.getD (2 * t + 1) 0
        let s2 := subs'.getD (2 * t + 2) 0
        let (u, v) := edges'.getD (2 * t + 1) (0, 0)
        ((m.set u (some v)).set v (some u),
          (nd.set s1 (some u)).set s2 (some v)))
      (mate, need0)
    res.1.length = n ∧ res.2.length = N ∧
    (∀ t < k,
      let s1 := subs'.getD (2 * t + 1) 0
      let s2 := subs'.getD (2 * t + 2) 0
      let (u, v) := edges'.getD (2 * t + 1) (0, 0)
      res.1.getD u none = some v ∧ res.1.getD v none = some u ∧
      res.2.getD s1 none = some u ∧ res.2.getD s2 none = some v) ∧
    (∀ x, (∀ m, 1 ≤ m → m < 2 * k + 1 → x ∉ vertsOf n blossoms (subs'.getD m 0)) →
      res.1.getD x none = mate.getD x none) ∧
    (∀ b, (∀ m, 1 ≤ m → m < 2 * k + 1 → b ≠ subs'.getD m 0) →
      res.2.getD b none = need0.getD b none) := by
  set L := subs'.length
  set k := L / 2
  have hL_odd : L = 2 * k + 1 := by rcases hodd with ⟨m, hm⟩; omega
  have hsub_inj : ∀ i j, i < L → j < L → subs'.getD i 0 = subs'.getD j 0 → i = j := by
    intro i j hi hj heq
    rw [getD_eq_getElem_of_lt _ i 0 hi, getD_eq_getElem_of_lt _ j 0 hj] at heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  have hdisj_idx : ∀ i j, i < L → j < L → i ≠ j →
      ∀ x, x ∈ vertsOf n blossoms (subs'.getD i 0) → x ∉ vertsOf n blossoms (subs'.getD j 0) := by
    intro i j hi hj hne x hxi hxj
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hp := List.pairwise_iff_getElem.mp hdisj i j hi hj hlt
      rw [← getD_eq_getElem_of_lt _ i 0 hi, ← getD_eq_getElem_of_lt _ j 0 hj] at hp
      exact hp x hxi hxj
    · have hp := List.pairwise_iff_getElem.mp hdisj j i hj hi hgt
      rw [← getD_eq_getElem_of_lt _ j 0 hj, ← getD_eq_getElem_of_lt _ i 0 hi] at hp
      exact hp x hxj hxi
  have haux : ∀ m ≤ k,
      let res := (List.range m).foldl
        (fun (st : List (Option ℕ) × List (Option ℕ)) t =>
          let (mt, nd) := st
          let s1 := subs'.getD (2 * t + 1) 0
          let s2 := subs'.getD (2 * t + 2) 0
          let (u, v) := edges'.getD (2 * t + 1) (0, 0)
          ((mt.set u (some v)).set v (some u),
            (nd.set s1 (some u)).set s2 (some v)))
        (mate, need0)
      res.1.length = n ∧ res.2.length = N ∧
      (∀ t < m,
        let s1 := subs'.getD (2 * t + 1) 0
        let s2 := subs'.getD (2 * t + 2) 0
        let (u, v) := edges'.getD (2 * t + 1) (0, 0)
        res.1.getD u none = some v ∧ res.1.getD v none = some u ∧
        res.2.getD s1 none = some u ∧ res.2.getD s2 none = some v) ∧
      (∀ x, (∀ r, 1 ≤ r → r < 2 * m + 1 → x ∉ vertsOf n blossoms (subs'.getD r 0)) →
        res.1.getD x none = mate.getD x none) ∧
      (∀ b, (∀ r, 1 ≤ r → r < 2 * m + 1 → b ≠ subs'.getD r 0) →
        res.2.getD b none = need0.getD b none) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨hm_len, hn_len, fun _ ht => by omega, fun _ _ => rfl, fun _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨hml, hnl, hset, hm_keep, hn_keep⟩ := ih (by omega)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl
        (fun (st : List (Option ℕ) × List (Option ℕ)) t =>
          let (mt, nd) := st
          let s1 := subs'.getD (2 * t + 1) 0
          let s2 := subs'.getD (2 * t + 2) 0
          let (u, v) := edges'.getD (2 * t + 1) (0, 0)
          ((mt.set u (some v)).set v (some u),
            (nd.set s1 (some u)).set s2 (some v)))
        (mate, need0)
      have h2m1_lt : 2 * m + 1 < L := by omega
      have h2m2_lt : 2 * m + 2 < L := by omega
      set s1 := subs'.getD (2 * m + 1) 0
      set s2 := subs'.getD (2 * m + 2) 0
      set e := edges'.getD (2 * m + 1) (0, 0)
      have he := hedges (2 * m + 1) h2m1_lt
      rw [Nat.mod_eq_of_lt (by omega : 2 * m + 1 + 1 < L)] at he
      have hs1_mem : s1 ∈ subs' := by
        dsimp only [s1]; rw [getD_eq_getElem_of_lt _ _ 0 h2m1_lt]; exact List.getElem_mem _
      have hs2_mem : s2 ∈ subs' := by
        dsimp only [s2]; rw [getD_eq_getElem_of_lt _ _ 0 h2m2_lt]; exact List.getElem_mem _
      have hs1_lt : s1 < N := hsub_lt s1 hs1_mem
      have hs2_lt : s2 < N := hsub_lt s2 hs2_mem
      have he1_lt : e.1 < n := hvlt s1 hs1_mem e.1 he.1
      have he2_lt : e.2 < n := hvlt s2 hs2_mem e.2 he.2
      have hne_s : s2 ≠ s1 := fun heq => by
        have := hsub_inj (2 * m + 2) (2 * m + 1) h2m2_lt h2m1_lt heq; omega
      have hne_e : e.2 ≠ e.1 := fun heq =>
        hdisj_idx (2 * m + 1) (2 * m + 2) h2m1_lt h2m2_lt (by omega) e.1 he.1 (heq ▸ he.2)
      refine ⟨by simp only [List.length_set, hml], by simp only [List.length_set, hnl], ?_, ?_, ?_⟩
      · intro t ht
        by_cases htm : t = m
        · subst htm
          dsimp only
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [getD_set_ne _ _ _ hne_e, getD_set_eq _ _ _ _ (by rw [hml]; exact he1_lt)]
          · exact getD_set_eq _ _ _ _ (by simp only [List.length_set, hml]; exact he2_lt)
          · rw [getD_set_ne _ _ _ hne_s, getD_set_eq _ _ _ _ (by rw [hnl]; exact hs1_lt)]
          · exact getD_set_eq _ _ _ _ (by simp only [List.length_set, hnl]; exact hs2_lt)
        · have ht_lt : t < m := by omega
          have hp := hset t ht_lt
          have hte := hedges (2 * t + 1) (by omega)
          rw [Nat.mod_eq_of_lt (by omega : 2 * t + 1 + 1 < L)] at hte
          set et := edges'.getD (2 * t + 1) (0, 0)
          have hne_e11 : e.1 ≠ et.1 := fun heq =>
            hdisj_idx (2 * m + 1) (2 * t + 1) h2m1_lt (by omega) (by omega) e.1 he.1 (heq ▸ hte.1)
          have hne_e21 : e.2 ≠ et.1 := fun heq =>
            hdisj_idx (2 * m + 2) (2 * t + 1) h2m2_lt (by omega) (by omega) e.2 he.2 (heq ▸ hte.1)
          have hne_e12 : e.1 ≠ et.2 := fun heq =>
            hdisj_idx (2 * m + 1) (2 * t + 2) h2m1_lt (by omega) (by omega) e.1 he.1 (heq ▸ hte.2)
          have hne_e22 : e.2 ≠ et.2 := fun heq =>
            hdisj_idx (2 * m + 2) (2 * t + 2) h2m2_lt (by omega) (by omega) e.2 he.2 (heq ▸ hte.2)
          have hne_s11 : s1 ≠ subs'.getD (2 * t + 1) 0 := fun heq => by
            have := hsub_inj (2 * m + 1) (2 * t + 1) h2m1_lt (by omega) heq; omega
          have hne_s21 : s2 ≠ subs'.getD (2 * t + 1) 0 := fun heq => by
            have := hsub_inj (2 * m + 2) (2 * t + 1) h2m2_lt (by omega) heq; omega
          have hne_s12 : s1 ≠ subs'.getD (2 * t + 2) 0 := fun heq => by
            have := hsub_inj (2 * m + 1) (2 * t + 2) h2m1_lt (by omega) heq; omega
          have hne_s22 : s2 ≠ subs'.getD (2 * t + 2) 0 := fun heq => by
            have := hsub_inj (2 * m + 2) (2 * t + 2) h2m2_lt (by omega) heq; omega
          dsimp only at hp ⊢
          rw [getD_set_ne _ _ _ hne_e21, getD_set_ne _ _ _ hne_e11,
            getD_set_ne _ _ _ hne_e22, getD_set_ne _ _ _ hne_e12,
            getD_set_ne _ _ _ hne_s21, getD_set_ne _ _ _ hne_s11,
            getD_set_ne _ _ _ hne_s22, getD_set_ne _ _ _ hne_s12]
          exact hp
      · intro x hx
        have hne1 : e.1 ≠ x := fun heq => hx (2 * m + 1) (by omega) (by omega) (heq ▸ he.1)
        have hne2 : e.2 ≠ x := fun heq => hx (2 * m + 2) (by omega) (by omega) (heq ▸ he.2)
        dsimp only
        rw [getD_set_ne _ _ _ hne2, getD_set_ne _ _ _ hne1]
        exact hm_keep x fun r hr1 hr2 => hx r hr1 (by omega)
      · intro b hb
        have hne1 : s1 ≠ b := Ne.symm (hb (2 * m + 1) (by omega) (by omega))
        have hne2 : s2 ≠ b := Ne.symm (hb (2 * m + 2) (by omega) (by omega))
        dsimp only
        rw [getD_set_ne _ _ _ hne2, getD_set_ne _ _ _ hne1]
        exact hn_keep b fun r hr1 hr2 => hb r hr1 (by omega)
  exact haux k le_rfl

private lemma reverse_drop_range_succ (M k : ℕ) (hk : k < M) :
    ((List.range M).drop k).reverse = ((List.range M).drop (k + 1)).reverse ++ [k] := by
  have hk_lt : k < (List.range M).length := by simp [hk]
  rw [List.drop_eq_getElem_cons hk_lt, List.getElem_range, List.reverse_cons]

/-- Helper: given any `EdmondsBaseInv` state `s`, any active blossom `b` in `s`, and any `k` with
`k ≤ s.blossoms.length`, climbing unique active parents while `< k` locates a unique frontier
blossom `f < n + k` containing `vertsOf b` whose active parent (if any) has index `≥ k`. -/
private lemma exists_frontier_ancestor {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) (k : ℕ) (_hk : k ≤ s.blossoms.length) :
    ∀ b, b < n + k → IsActiveBlossom n s.blossoms b →
      ∃ f, f < n + k ∧ IsActiveBlossom n s.blossoms f ∧
        (∀ x ∈ vertsOf n s.blossoms b, x ∈ vertsOf n s.blossoms f) ∧
        (∀ j < s.blossoms.length, (s.blossoms.getD j defaultBlossom).active = true →
          f ∈ (s.blossoms.getD j defaultBlossom).subs → k ≤ j) := by
  intro b hb hact
  suffices ∀ d b, n + k - b = d → b < n + k → IsActiveBlossom n s.blossoms b →
      ∃ f, f < n + k ∧ IsActiveBlossom n s.blossoms f ∧
        (∀ x ∈ vertsOf n s.blossoms b, x ∈ vertsOf n s.blossoms f) ∧
        (∀ j < s.blossoms.length, (s.blossoms.getD j defaultBlossom).active = true →
          f ∈ (s.blossoms.getD j defaultBlossom).subs → k ≤ j) from
    this (n + k - b) b rfl hb hact
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro b hd hblt hbact
    rcases h.top_inv.2.2.2 b hbact with ⟨_, hno⟩ | ⟨_, j, hj, hj_uniq⟩
    · exact ⟨b, hblt, hbact, fun _ hx => hx, fun j' hj' hja' hmem => absurd hmem (hno j' hj' hja')⟩
    · by_cases hjk : j < k
      · have hbj : b < n + j := ((h.bloss_valid j hj.1 hj.2.1).2.2.2.2.1 b hj.2.2).1
        have hj_act : IsActiveBlossom n s.blossoms (n + j) :=
          Or.inr ⟨by omega, by omega, by simpa using hj.2.1⟩
        obtain ⟨f, hflt, hfact, hfsub, hftop⟩ :=
          ih (n + k - (n + j)) (by omega) (n + j) rfl (by omega) hj_act
        refine ⟨f, hflt, hfact, fun x hx => hfsub x ?_, hftop⟩
        rw [vertsOf_ge (by omega), show n + j - n = j by omega]
        exact ((h.bloss_valid j hj.1 hj.2.1).2.2.2.2.2.2.2.1 x).mpr ⟨b, hj.2.2, hx⟩
      · refine ⟨b, hblt, hbact, fun _ hx => hx, fun j' hj' hja' hmem => ?_⟩
        have hjeq := hj_uniq j' ⟨hj', hja', hmem⟩
        omega

/-- Two distinct frontier blossoms at level `k` have disjoint `vertsOf`. -/
private lemma frontier_disjoint {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsBaseInv n c s) (k : ℕ) :
    ∀ b₁ b₂,
      b₁ < n + k → IsActiveBlossom n s.blossoms b₁ →
      (∀ j < s.blossoms.length, (s.blossoms.getD j defaultBlossom).active = true →
        b₁ ∈ (s.blossoms.getD j defaultBlossom).subs → k ≤ j) →
      b₂ < n + k → IsActiveBlossom n s.blossoms b₂ →
      (∀ j < s.blossoms.length, (s.blossoms.getD j defaultBlossom).active = true →
        b₂ ∈ (s.blossoms.getD j defaultBlossom).subs → k ≤ j) →
      b₁ ≠ b₂ → ∀ x, x ∈ vertsOf n s.blossoms b₁ → x ∉ vertsOf n s.blossoms b₂ := by
  -- Prove by strong induction on `max b₁ b₂`: two active blossoms with a shared vertex must be
  -- nested (one is an ancestor of the other), which contradicts both being frontier at `k`!
  have hnest : ∀ m b₁ b₂, b₁ + b₂ = m →
      IsActiveBlossom n s.blossoms b₁ → IsActiveBlossom n s.blossoms b₂ →
      ∀ x, x ∈ vertsOf n s.blossoms b₁ → x ∈ vertsOf n s.blossoms b₂ →
      b₁ = b₂ ∨
      (b₁ < b₂ ∧ ∃ j < s.blossoms.length, (s.blossoms.getD j defaultBlossom).active = true ∧
        b₁ ∈ (s.blossoms.getD j defaultBlossom).subs ∧ n + j ≤ b₂) ∨
      (b₂ < b₁ ∧ ∃ j < s.blossoms.length, (s.blossoms.getD j defaultBlossom).active = true ∧
        b₂ ∈ (s.blossoms.getD j defaultBlossom).subs ∧ n + j ≤ b₁) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro b₁ b₂ hsum ha₁ ha₂ x hx₁ hx₂
      by_cases heq : b₁ = b₂
      · exact Or.inl heq
      · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
        · -- `b₁ < b₂`, so `b₂ ≥ n` (`b₂` is non-trivial):
          have hb₂_ge : n ≤ b₂ := by
            by_contra hlt2
            rw [vertsOf_lt (by omega)] at hx₂
            have hx_eq : x = b₂ := List.mem_singleton.mp hx₂
            have hb₁_lt : b₁ < n := by omega
            rw [vertsOf_lt hb₁_lt] at hx₁
            exact heq ((List.mem_singleton.mp hx₁).symm.trans hx_eq)
          have hb₂_lt : b₂ - n < s.blossoms.length := by
            rcases ha₂ with h1 | ⟨_, h2, _⟩ <;> omega
          have hb₂_act : (s.blossoms.getD (b₂ - n) defaultBlossom).active = true := by
            rcases ha₂ with h1 | ⟨_, _, hact⟩ <;> [omega; exact hact]
          rw [vertsOf_ge hb₂_ge] at hx₂
          have hbv := h.bloss_valid (b₂ - n) hb₂_lt hb₂_act
          obtain ⟨sub, hsub_mem, hx_sub⟩ := (hbv.2.2.2.2.2.2.2.1 x).mp hx₂
          have hsub_lt : sub < b₂ := by have := (hbv.2.2.2.2.1 sub hsub_mem).1; omega
          have hsub_act : IsActiveBlossom n s.blossoms sub := (hbv.2.2.2.2.1 sub hsub_mem).2
          rcases ih (b₁ + sub) (by omega) b₁ sub rfl ha₁ hsub_act x hx₁ hx_sub with
              rfl | ⟨_, j, hj, hja, hjm, hjle⟩ | ⟨_, j, hj, hja, hjm, hjle⟩
          · exact Or.inr (Or.inl ⟨hlt, b₂ - n, hb₂_lt, hb₂_act, hsub_mem, by omega⟩)
          · exact Or.inr (Or.inl ⟨hlt, j, hj, hja, hjm, by omega⟩)
          · -- `sub < b₁ < b₂`: impossible since `sub` has unique parent `b₂ - n`, so `n + j = b₂`!
            rcases h.top_inv.2.2.2 sub hsub_act with ⟨_, hno⟩ | ⟨_, j₀, hj₀, hj₀u⟩
            · exact absurd hsub_mem (hno (b₂ - n) hb₂_lt hb₂_act)
            · have heq1 := hj₀u (b₂ - n) ⟨hb₂_lt, hb₂_act, hsub_mem⟩
              have heq2 := hj₀u j ⟨hj, hja, hjm⟩
              omega
        · -- Symmetric: `b₂ < b₁`.
          have hb₁_ge : n ≤ b₁ := by
            by_contra hlt1
            rw [vertsOf_lt (by omega)] at hx₁
            have hx_eq : x = b₁ := List.mem_singleton.mp hx₁
            have hb₂_lt : b₂ < n := by omega
            rw [vertsOf_lt hb₂_lt] at hx₂
            exact heq (hx_eq.symm.trans (List.mem_singleton.mp hx₂))
          have hb₁_lt : b₁ - n < s.blossoms.length := by
            rcases ha₁ with h1 | ⟨_, h2, _⟩ <;> omega
          have hb₁_act : (s.blossoms.getD (b₁ - n) defaultBlossom).active = true := by
            rcases ha₁ with h1 | ⟨_, _, hact⟩ <;> [omega; exact hact]
          rw [vertsOf_ge hb₁_ge] at hx₁
          have hbv := h.bloss_valid (b₁ - n) hb₁_lt hb₁_act
          obtain ⟨sub, hsub_mem, hx_sub⟩ := (hbv.2.2.2.2.2.2.2.1 x).mp hx₁
          have hsub_lt : sub < b₁ := by have := (hbv.2.2.2.2.1 sub hsub_mem).1; omega
          have hsub_act : IsActiveBlossom n s.blossoms sub := (hbv.2.2.2.2.1 sub hsub_mem).2
          rcases ih (sub + b₂) (by omega) sub b₂ rfl hsub_act ha₂ x hx_sub hx₂ with
              rfl | ⟨_, j, hj, hja, hjm, hjle⟩ | ⟨_, j, hj, hja, hjm, hjle⟩
          · exact Or.inr (Or.inr ⟨hgt, b₁ - n, hb₁_lt, hb₁_act, hsub_mem, by omega⟩)
          · rcases h.top_inv.2.2.2 sub hsub_act with ⟨_, hno⟩ | ⟨_, j₀, hj₀, hj₀u⟩
            · exact absurd hsub_mem (hno (b₁ - n) hb₁_lt hb₁_act)
            · have heq1 := hj₀u (b₁ - n) ⟨hb₁_lt, hb₁_act, hsub_mem⟩
              have heq2 := hj₀u j ⟨hj, hja, hjm⟩
              omega
          · exact Or.inr (Or.inr ⟨hgt, j, hj, hja, hjm, by omega⟩)
  intro b₁ b₂ hb₁ ha₁ hf₁ hb₂ ha₂ hf₂ hne x hx₁ hx₂
  rcases hnest (b₁ + b₂) b₁ b₂ rfl ha₁ ha₂ x hx₁ hx₂ with
      rfl | ⟨_, j, hj, hja, hjm, hjle⟩ | ⟨_, j, hj, hja, hjm, hjle⟩
  · exact hne rfl
  · have := hf₁ j hj hja hjm; omega
  · have := hf₂ j hj hja hjm; omega

/-- Complete specification of `rerootPass` given valid initial frontier bases on `markedTops`. -/
theorem rerootPass_spec {n : ℕ} {c : ℕ → ℕ → ℤ}
    (hsym : ∀ x < n, ∀ z < n, c x z = c z x) {s : EdmondsState}
    (h : EdmondsBaseInv n c s)
    (markedTops : List ℕ)
    (hmt_top : ∀ b ∈ markedTops, isTopBlossom n s b = true)
    (mate0 : List (Option ℕ)) (need0 : List (Option ℕ))
    (hm0_len : mate0.length = n) (hn0_len : need0.length = n + s.blossoms.length)
    (hneed0_mem : ∀ b < n + s.blossoms.length,
      (b ∈ markedTops → ∃ x ∈ vertsOf n s.blossoms b, need0.getD b none = some x) ∧
      (b ∉ markedTops → need0.getD b none = none))
    (hmate0_out : ∀ v < n, s.top.getD v v ∉ markedTops →
      mate0.getD v none = s.mate.getD v none ∧
      ∀ w, s.mate.getD v none = some w → s.top.getD w w ∉ markedTops)
    (hmate0_bases : ∀ b ∈ markedTops, ∀ x, need0.getD b none = some x →
      ∃ b' ∈ markedTops, ∃ w, need0.getD b' none = some w ∧
        w ≠ x ∧ w < n ∧
        mate0.getD x none = some w ∧ mate0.getD w none = some x ∧
        reducedCost c s.y s.blossoms x w = 0) :
    let (mate', blossoms') := rerootPass n mate0 s.blossoms need0
    let s' : EdmondsState := { s with mate := mate', blossoms := blossoms', augmented := true }
    EdmondsBaseInv n c s' ∧
    blossoms'.length = s.blossoms.length ∧
    (∀ i < s.blossoms.length,
      (blossoms'.getD i defaultBlossom).dual = (s.blossoms.getD i defaultBlossom).dual) ∧
    (∀ v < n, (mate'.getD v none).isNone = true ↔
      (s.mate.getD v none).isNone = true ∧ s.top.getD v v ∉ markedTops) := by
  set M := s.blossoms.length
  set N := n + M
  let InMarked (b : ℕ) : Prop := ∀ v ∈ vertsOf n s.blossoms b, s.top.getD v v ∈ markedTops
  let IsFrontier (k b : ℕ) : Prop :=
    b < n + k ∧ IsActiveBlossom n s.blossoms b ∧ InMarked b ∧
    ∀ j < M, (s.blossoms.getD j defaultBlossom).active = true →
      b ∈ (s.blossoms.getD j defaultBlossom).subs → k ≤ j
  let IsAssigned (k : ℕ) (need : List (Option ℕ)) (v : ℕ) : Prop :=
    ∃ b, IsFrontier k b ∧ need.getD b none = some v
  -- Helper: any active blossom `b` in `s` with a vertex whose `s.top` is in `markedTops` satisfies
  -- `InMarked b` (all its vertices share the same `s.top`!).
  have hInMarked_of_mem : ∀ b, IsActiveBlossom n s.blossoms b →
      ∀ v ∈ vertsOf n s.blossoms b, s.top.getD v v ∈ markedTops → InMarked b := by
    intro b hb v hv hvt w hw
    obtain ⟨T, _, hT⟩ := active_contained_in_unique_top h b hb
    rw [hT w hw, ← hT v hv]; exact hvt
  -- Helper: if `n + j` is active and `sub ∈ B_j.subs`, then `InMarked sub ↔ InMarked (n + j)`:
  have hInMarked_sub : ∀ j < M, (s.blossoms.getD j defaultBlossom).active = true →
      ∀ sub ∈ (s.blossoms.getD j defaultBlossom).subs, InMarked sub ↔ InMarked (n + j) := by
    intro j hj hja sub hsub
    have hbv := h.bloss_valid j hj hja
    have hsub_act := (hbv.2.2.2.2.1 sub hsub).2
    have hsub_ne : ∃ v, v ∈ vertsOf n s.blossoms sub := by
      cases hvs : vertsOf n s.blossoms sub with
      | nil =>
        obtain ⟨r, hr⟩ := (active_verts_props h sub hsub_act).2.2
        rw [hvs] at hr; simp at hr
      | cons a _ => exact ⟨a, List.mem_cons_self⟩
    obtain ⟨v₀, hv₀⟩ := hsub_ne
    have hv₀_j : v₀ ∈ vertsOf n s.blossoms (n + j) := by
      rw [vertsOf_ge (by omega), show n + j - n = j by omega]
      exact (hbv.2.2.2.2.2.2.2.1 v₀).mpr ⟨sub, hsub, hv₀⟩
    constructor
    · intro hms
      exact hInMarked_of_mem (n + j) (Or.inr ⟨by omega, by omega, by simpa using hja⟩)
        v₀ hv₀_j (hms v₀ hv₀)
    · intro hmj
      exact hInMarked_of_mem sub hsub_act v₀ hv₀ (hmj v₀ hv₀_j)
  -- Downward invariant at `k ≤ M` for `rerootStep` fold over `(List.range M).drop k`:
  let Inv (k : ℕ) (st : List (Option ℕ) × List Blossom × List (Option ℕ)) : Prop :=
    let (mate, blossoms, need) := st
    mate.length = n ∧ blossoms.length = M ∧ need.length = N ∧
    (∀ i < M,
      (blossoms.getD i defaultBlossom).verts = (s.blossoms.getD i defaultBlossom).verts ∧
      (blossoms.getD i defaultBlossom).dual = (s.blossoms.getD i defaultBlossom).dual ∧
      (blossoms.getD i defaultBlossom).active = (s.blossoms.getD i defaultBlossom).active ∧
      (blossoms.getD i defaultBlossom).subs.Perm (s.blossoms.getD i defaultBlossom).subs) ∧
    (∀ i < k, blossoms.getD i defaultBlossom = s.blossoms.getD i defaultBlossom) ∧
    (∀ b < n + k,
      (IsFrontier k b → ∃ x ∈ vertsOf n s.blossoms b, need.getD b none = some x) ∧
      (¬ IsFrontier k b → need.getD b none = none)) ∧
    (∀ v < n, s.top.getD v v ∉ markedTops → mate.getD v none = s.mate.getD v none) ∧
    (∀ v < n, IsAssigned k need v →
      ∃ w < n, IsAssigned k need w ∧ w ≠ v ∧
        mate.getD v none = some w ∧ mate.getD w none = some v ∧
        reducedCost c s.y s.blossoms v w = 0) ∧
    (∀ i, k ≤ i → i < M → (blossoms.getD i defaultBlossom).active = true →
      BlossomValid n c { s with mate := mate, blossoms := blossoms, augmented := true } i ∧
      (InMarked (n + i) →
        ∀ t < (blossoms.getD i defaultBlossom).subs.length / 2,
          let e := (blossoms.getD i defaultBlossom).edges.getD (2 * t + 1) (0, 0)
          IsAssigned k need e.1 ∧ IsAssigned k need e.2))
  -- Prove `Inv k` for all `k ≤ M` by induction on `d = M - k`:
  have hinv_all : ∀ d, d ≤ M →
      Inv (M - d) (((List.range M).drop (M - d)).reverse.foldl (rerootStep n)
        (mate0, s.blossoms, need0)) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp), List.reverse_nil, List.foldl_nil]
      refine ⟨hm0_len, rfl, hn0_len, fun i _ => ⟨rfl, rfl, rfl, List.Perm.refl _⟩,
        fun _ _ => rfl, ?_, fun v hv hnt => (hmate0_out v hv hnt).1, ?_, fun i hi1 hi2 => by omega⟩
      · intro b hb
        have hfront_iff : IsFrontier M b ↔ b ∈ markedTops := by
          constructor
          · rintro ⟨_, hbact, hbm, hftop⟩
            rcases h.top_inv.2.2.2 b hbact with ⟨htop, _⟩ | ⟨_, j, hj, _⟩
            · obtain ⟨v, hv, hvb⟩ := isTopBlossom_eq_true_iff.mp htop
              have hvin : v ∈ vertsOf n s.blossoms b := hvb ▸ (h.top_inv.2.1 v hv).2
              have := hbm v hvin; rwa [hvb] at this
            · have := hftop j hj.1 hj.2.1 hj.2.2; omega
          · intro hbm
            have htop := hmt_top b hbm
            obtain ⟨v, hv, hvb⟩ := isTopBlossom_eq_true_iff.mp htop
            have hbact : IsActiveBlossom n s.blossoms b := hvb ▸ (h.top_inv.2.1 v hv).1
            refine ⟨hb, hbact, hInMarked_of_mem b hbact v (hvb ▸ (h.top_inv.2.1 v hv).2)
              (by rwa [hvb]), fun j hj hja hmem => ?_⟩
            rcases h.top_inv.2.2.2 b hbact with ⟨_, hno⟩ | ⟨hnt, _⟩
            · exact absurd hmem (hno j hj hja)
            · rw [htop] at hnt; cases hnt
        constructor
        · intro hf; exact (hneed0_mem b hb).1 (hfront_iff.mp hf)
        · intro hnf; exact (hneed0_mem b hb).2 (mt hfront_iff.mpr hnf)
      · intro v hv ⟨b, hfb, hnb⟩
        have hb_mt : b ∈ markedTops := by
          rcases h.top_inv.2.2.2 b hfb.2.1 with ⟨htop, _⟩ | ⟨_, j, hj, _⟩
          · obtain ⟨v₀, hv₀, hv₀b⟩ := isTopBlossom_eq_true_iff.mp htop
            have := hfb.2.2.1 v₀ (hv₀b ▸ (h.top_inv.2.1 v₀ hv₀).2); rwa [hv₀b] at this
          · have := hfb.2.2.2 j hj.1 hj.2.1 hj.2.2; omega
        obtain ⟨b', hb'_mt, w, hnb', hwne, hwlt, hmv, hmw, hrc⟩ := hmate0_bases b hb_mt v hnb
        have hb'_top := hmt_top b' hb'_mt
        obtain ⟨v₀, hv₀, hv₀b'⟩ := isTopBlossom_eq_true_iff.mp hb'_top
        have hb'_act : IsActiveBlossom n s.blossoms b' := hv₀b' ▸ (h.top_inv.2.1 v₀ hv₀).1
        have hb'_lt : b' < N := by rcases hb'_act with h1 | ⟨_, h2, _⟩ <;> omega
        have hb'_fr : IsFrontier M b' := by
          refine ⟨hb'_lt, hb'_act, hInMarked_of_mem b' hb'_act v₀
            (hv₀b' ▸ (h.top_inv.2.1 v₀ hv₀).2) (by rwa [hv₀b']), fun j hj hja hmem => ?_⟩
          rcases h.top_inv.2.2.2 b' hb'_act with ⟨_, hno⟩ | ⟨hnt, _⟩
          · exact absurd hmem (hno j hj hja)
          · rw [hb'_top] at hnt; cases hnt
        exact ⟨w, hwlt, ⟨b', hb'_fr, hnb'⟩, hwne, hmv, hmw, hrc⟩
    | succ d ih =>
      intro hd
      set k := M - (d + 1)
      have hk_lt : k < M := by omega
      have hsucc : M - d = k + 1 := by omega
      have hprev := ih (by omega)
      rw [hsucc] at hprev
      rw [reverse_drop_range_succ M k hk_lt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := ((List.range M).drop (k + 1)).reverse.foldl (rerootStep n)
        (mate0, s.blossoms, need0)
      rcases prev with ⟨mate, blossoms, need⟩
      obtain ⟨hm_len, hb_len, hn_len, hb_meta, hb_untouched, hneed_prev, hmate_out,
        hmate_ass, hbv_prev⟩ := hprev
      simp only [rerootStep_eq]
      -- Auxiliary facts about unchanged `vertsOf`, `IsActiveBlossom`, `reducedCost` in `blossoms`:
      have hverts_eq : ∀ b, vertsOf n blossoms b = vertsOf n s.blossoms b := by
        intro b
        by_cases hlt : b < n
        · rw [vertsOf_lt hlt, vertsOf_lt hlt]
        · rw [vertsOf_ge (by omega), vertsOf_ge (by omega)]
          by_cases hbl : b - n < M
          · exact (hb_meta (b - n) hbl).1
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      have hact_iff : ∀ b, IsActiveBlossom n blossoms b ↔ IsActiveBlossom n s.blossoms b := by
        intro b
        simp only [isActiveBlossom_iff]; rw [hb_len]
        constructor
        · rintro (h1 | ⟨hge, hlt, hact⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨hge, hlt, by rw [← (hb_meta (b - n) (by omega)).2.2.1]; exact hact⟩
        · rintro (h1 | ⟨hge, hlt, hact⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨hge, hlt, by rw [(hb_meta (b - n) (by omega)).2.2.1]; exact hact⟩
      have hrc_bloss : ∀ u v,
          reducedCost c s.y blossoms u v = reducedCost c s.y s.blossoms u v := by
        intro u v
        simp only [reducedCost_eq, blossomDualSum_eq_sum]
        congr 1
        have hsum_eq : ∀ L₁ L₂ : List Blossom, L₁.length = L₂.length →
            (∀ i < L₁.length,
              (L₁.getD i defaultBlossom).verts = (L₂.getD i defaultBlossom).verts ∧
              (L₁.getD i defaultBlossom).dual = (L₂.getD i defaultBlossom).dual ∧
              (L₁.getD i defaultBlossom).active = (L₂.getD i defaultBlossom).active) →
            (L₁.map fun B =>
              if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0).sum =
            (L₂.map fun B =>
              if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0).sum := by
          intro L₁
          induction L₁ with
          | nil => intro L₂ hlen _; cases L₂ with | nil => rfl | cons _ _ => simp at hlen
          | cons a rest₁ ihL =>
            intro L₂ hlen hall
            cases L₂ with
            | nil => simp at hlen
            | cons b rest₂ =>
              simp only [List.length_cons] at hlen
              have h0 := hall 0 (by simp)
              simp only [List.getD_cons_zero] at h0
              simp only [List.map_cons, List.sum_cons, h0.1, h0.2.1, h0.2.2]
              congr 1
              exact ihL rest₂ (by omega) fun i hi => by
                have := hall (i + 1) (by simp; omega)
                simpa only [List.getD_cons_succ] using this
        exact hsum_eq blossoms s.blossoms hb_len fun i hi =>
          let hm := hb_meta i (by omega)
          ⟨hm.1, hm.2.1, hm.2.2.1⟩
      cases hnk : need.getD (n + k) none with
      | none =>
        -- `n + k` is NOT frontier at `k + 1`: either inactive or `¬ InMarked (n + k)`!
        have hnk_nf : ¬ IsFrontier (k + 1) (n + k) := by
          intro hf
          obtain ⟨x, _, hsome⟩ := (hneed_prev (n + k) (by omega)).1 hf
          rw [hnk] at hsome; cases hsome
        have hfront_same : ∀ b < n + k, IsFrontier k b ↔ IsFrontier (k + 1) b := by
          intro b hb
          constructor
          · rintro ⟨_, hbact, hbm, hftop⟩
            refine ⟨by omega, hbact, hbm, fun j hj hja hmem => ?_⟩
            have hge := hftop j hj hja hmem
            by_cases hjk : j = k
            · rw [hjk] at hj hja hmem
              exfalso
              apply hnk_nf
              have hka : IsActiveBlossom n s.blossoms (n + k) :=
                Or.inr ⟨by omega, by omega, by simpa using hja⟩
              refine ⟨by omega, hka, (hInMarked_sub k hj hja b hmem).mp hbm,
                fun j' hj' hja' hmem' => ?_⟩
              have hlt := ((h.bloss_valid j' hj' hja').2.2.2.2.1 (n + k) hmem').1
              omega
            · omega
          · rintro ⟨_, hbact, hbm, hftop⟩
            exact ⟨hb, hbact, hbm, fun j hj hja hmem => by have := hftop j hj hja hmem; omega⟩
        have hass_iff : ∀ v, IsAssigned k need v ↔ IsAssigned (k + 1) need v := by
          intro v
          constructor
          · rintro ⟨b, hfb, hnb⟩
            exact ⟨b, (hfront_same b hfb.1).mp hfb, hnb⟩
          · rintro ⟨b, hfb, hnb⟩
            have hne : b ≠ n + k := fun heq => hnk_nf (heq ▸ hfb)
            exact ⟨b, (hfront_same b (by have := hfb.1; omega)).mpr hfb, hnb⟩
        refine ⟨hm_len, hb_len, hn_len, hb_meta, fun i hi => hb_untouched i (by omega), ?_,
          hmate_out, ?_, ?_⟩
        · intro b hb
          rw [hfront_same b hb]
          exact hneed_prev b (by omega)
        · intro v hv hva
          obtain ⟨w, hw, hwa, hne, hmv, hmw, hrc⟩ := hmate_ass v hv ((hass_iff v).mp hva)
          exact ⟨w, hw, (hass_iff w).mpr hwa, hne, hmv, hmw, hrc⟩
        · intro i hi1 hi2 hia
          by_cases hik : i = k
          · rw [hik] at hi1 hi2 hia ⊢
            have hbi_eq := hb_untouched k (by omega)
            rw [hbi_eq] at hia
            have hni_nm : ¬ InMarked (n + k) := by
              intro him
              apply hnk_nf
              refine ⟨by omega, Or.inr ⟨by omega, by omega, by simpa using hia⟩, him,
                fun j hj hja hmem => ?_⟩
              have hlt := ((h.bloss_valid j hj hja).2.2.2.2.1 (n + k) hmem).1
              omega
            refine ⟨?_, fun him => absurd him hni_nm⟩
            have hbv := h.bloss_valid k hi2 hia
            simp only [blossomValid_iff] at hbv ⊢
            rw [hbi_eq]
            refine ⟨hbv.1, hbv.2.1, hbv.2.2.1, hbv.2.2.2.1, ?_, ?_, hbv.2.2.2.2.2.2.1, ?_, ?_, ?_,
              hbv.2.2.2.2.2.2.2.2.2.2⟩
            · intro sub hsub
              have hs := hbv.2.2.2.2.1 sub hsub
              exact ⟨hs.1, (hact_iff sub).mpr hs.2⟩
            · refine hbv.2.2.2.2.2.1.imp fun hdisj x hx1 hx2 => ?_
              rw [hverts_eq] at hx1 hx2; exact hdisj x hx1 hx2
            · intro x; rw [hbv.2.2.2.2.2.2.2.1 x]
              constructor
              · rintro ⟨sub, hsub, hx⟩; exact ⟨sub, hsub, by rw [hverts_eq]; exact hx⟩
              · rintro ⟨sub, hsub, hx⟩; exact ⟨sub, hsub, by rwa [hverts_eq] at hx⟩
            · intro m hm
              have he := hbv.2.2.2.2.2.2.2.2.1 m hm
              rw [hverts_eq, hverts_eq, hrc_bloss]; exact he
            · intro t ht
              have hmt := hbv.2.2.2.2.2.2.2.2.2.1 t ht
              have he := hbv.2.2.2.2.2.2.2.2.1 (2 * t + 1) (by omega)
              set e := (s.blossoms.getD k defaultBlossom).edges.getD (2 * t + 1) (0, 0)
              have hs1_mem : (s.blossoms.getD k defaultBlossom).subs.getD (2 * t + 1) 0 ∈
                  (s.blossoms.getD k defaultBlossom).subs := by
                rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
              have hs2_mem : (s.blossoms.getD k defaultBlossom).subs.getD
                  ((2 * t + 1 + 1) % (s.blossoms.getD k defaultBlossom).subs.length) 0 ∈
                  (s.blossoms.getD k defaultBlossom).subs := by
                rw [getD_eq_getElem_of_lt _ _ 0 (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
              have he1_in : e.1 ∈ vertsOf n s.blossoms (n + k) := by
                rw [vertsOf_ge (by omega), show n + k - n = k by omega]
                exact (hbv.2.2.2.2.2.2.2.1 e.1).mpr ⟨_, hs1_mem, he.1⟩
              have he2_in : e.2 ∈ vertsOf n s.blossoms (n + k) := by
                rw [vertsOf_ge (by omega), show n + k - n = k by omega]
                exact (hbv.2.2.2.2.2.2.2.1 e.2).mpr ⟨_, hs2_mem, he.2.1⟩
              have hi_act : IsActiveBlossom n s.blossoms (n + k) :=
                Or.inr ⟨by omega, by omega, by simpa using hia⟩
              have he1_lt := (active_verts_props h _ hi_act).2.1 e.1 he1_in
              have he2_lt := (active_verts_props h _ hi_act).2.1 e.2 he2_in
              have he1_nm : s.top.getD e.1 e.1 ∉ markedTops := fun hm' =>
                hni_nm (hInMarked_of_mem (n + k) hi_act e.1 he1_in hm')
              have he2_nm : s.top.getD e.2 e.2 ∉ markedTops := fun hm' =>
                hni_nm (hInMarked_of_mem (n + k) hi_act e.2 he2_in hm')
              rw [hmate_out e.1 he1_lt he1_nm, hmate_out e.2 he2_lt he2_nm]
              exact hmt
          · obtain ⟨hbvi, hassi⟩ := hbv_prev i (by omega) hi2 hia
            refine ⟨hbvi, fun him t ht => ?_⟩
            have h1 := hassi him t ht
            exact ⟨(hass_iff _).mpr h1.1, (hass_iff _).mpr h1.2⟩
      | some x =>
        -- `n + k` IS frontier at `k + 1` with `need[n + k] = some x`!
        have hnk_fr : IsFrontier (k + 1) (n + k) := by
          by_contra hnf
          have := (hneed_prev (n + k) (by omega)).2 hnf
          rw [hnk] at this; cases this
        have hx_in_k : x ∈ vertsOf n s.blossoms (n + k) := by
          obtain ⟨x', hx', hsome⟩ := (hneed_prev (n + k) (by omega)).1 hnk_fr
          rw [hnk] at hsome; cases Option.some.inj hsome; exact hx'
        have hk_act : (s.blossoms.getD k defaultBlossom).active = true := by
          rcases hnk_fr.2.1 with h1 | ⟨_, _, hact⟩ <;> [omega; simpa using hact]
        have hBk_eq : blossoms.getD k defaultBlossom = s.blossoms.getD k defaultBlossom :=
          hb_untouched k (by omega)
        set B := blossoms.getD k defaultBlossom
        have hbv_k := h.bloss_valid k hk_lt hk_act
        simp only [blossomValid_iff] at hbv_k
        rw [← hBk_eq] at hbv_k
        have hx_ex : ∃ m < B.subs.length, x ∈ vertsOf n blossoms (B.subs.getD m 0) := by
          rw [vertsOf_ge (by omega), show n + k - n = k by omega, ← hBk_eq] at hx_in_k
          obtain ⟨sub, hs, hxs⟩ := (hbv_k.2.2.2.2.2.2.2.1 x).mp hx_in_k
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hs
          exact ⟨m, hm, by rw [hverts_eq, getD_eq_getElem_of_lt _ m 0 hm]; exact hxs⟩
        set j := findSubIdx n blossoms B.subs x
        have hj_spec := findSubIdx_spec hx_ex
        set subs' := rotateLeft B.subs j
        set edges' := rotateLeft B.edges j
        set B' : Blossom := { B with subs := subs', edges := edges' }
        set blossoms' := blossoms.set k B'
        have hsubs'_len : subs'.length = B.subs.length := length_rotateLeft B.subs j
        have hsubs'_perm : subs'.Perm B.subs := perm_rotateLeft B.subs j
        have hsubs'_nd : subs'.Nodup := nodup_rotateLeft hbv_k.2.2.2.1 j
        have hsubs'_ne : subs' ≠ [] := List.ne_nil_of_length_pos (by have := hbv_k.1; omega)
        have hsubs'_hd : subs'.head? = some (subs'.getD 0 0) := by
          cases hL : subs' with
          | nil => exact absurd hL hsubs'_ne
          | cons a _ => rfl
        have hsubs'_disj : subs'.Pairwise fun b₁ b₂ =>
            ∀ y, y ∈ vertsOf n blossoms b₁ → y ∉ vertsOf n blossoms b₂ := by
          refine hsubs'_nd.imp_of_mem fun {b₁ b₂} hb₁ hb₂ hne y hy₁ hy₂ => ?_
          have hb₁' : b₁ ∈ B.subs := hsubs'_perm.subset hb₁
          have hb₂' : b₂ ∈ B.subs := hsubs'_perm.subset hb₂
          obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hb₁'
          obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hb₂'
          have hne_i : i₁ ≠ i₂ := fun heq => hne (by subst heq; rfl)
          rw [hverts_eq] at hy₁ hy₂
          rcases Nat.lt_or_gt_of_ne hne_i with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hbv_k.2.2.2.2.2.1 i₁ i₂ hi₁ hi₂ hlt y hy₁ hy₂
          · exact List.pairwise_iff_getElem.mp hbv_k.2.2.2.2.2.1 i₂ i₁ hi₂ hi₁ hgt y hy₂ hy₁
        have hsubs'_edges : ∀ m < subs'.length,
            (edges'.getD m (0, 0)).1 ∈ vertsOf n blossoms (subs'.getD m 0) ∧
            (edges'.getD m (0, 0)).2 ∈ vertsOf n blossoms (subs'.getD ((m + 1) % subs'.length) 0) ∧
            reducedCost c s.y s.blossoms (edges'.getD m (0, 0)).1 (edges'.getD m (0, 0)).2 = 0 := by
          intro m hm
          have hL : B.subs.length = subs'.length := hsubs'_len.symm
          have hLe : B.edges.length = B.subs.length := hbv_k.2.2.1
          rw [getD_rotateLeft B.edges j m (0, 0) (by omega) (by omega),
            getD_rotateLeft B.subs j m 0 hj_spec.1 (by omega),
            getD_rotateLeft B.subs j ((m + 1) % subs'.length) 0 hj_spec.1
              (by rw [hL]; exact Nat.mod_lt _ (by omega)),
            hLe, hverts_eq, hverts_eq]
          have hidx_lt : (j + m) % B.subs.length < B.subs.length := Nat.mod_lt _ (by omega)
          have hmod_eq : (j + (m + 1) % subs'.length) % B.subs.length =
              ((j + m) % B.subs.length + 1) % B.subs.length := by
            rw [← hL, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              Nat.add_mod ((j + m) % B.subs.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [hmod_eq]
          exact hbv_k.2.2.2.2.2.2.2.2.1 ((j + m) % B.subs.length) hidx_lt
        have hsubs'_lt : ∀ b ∈ subs', b < N := fun b hb => by
          have := (hbv_k.2.2.2.2.1 b (hsubs'_perm.subset hb)).1; omega
        have hsubs'_vlt : ∀ b ∈ subs', ∀ y ∈ vertsOf n blossoms b, y < n := fun b hb y hy => by
          rw [hverts_eq] at hy
          exact (active_verts_props h b (hbv_k.2.2.2.2.1 b (hsubs'_perm.subset hb)).2).2.1 y hy
        set need0' := need.set (subs'.getD 0 0) (some x)
        have hhd_raw :
            (rotateLeft B.subs (findSubIdx n blossoms B.subs x)).head? = some (subs'.getD 0 0) :=
          hsubs'_hd
        dsimp only
        rw [hhd_raw]
        dsimp only
        have hinner := reroot_inner_foldl blossoms subs' edges'
          (by rw [hsubs'_len]; exact hbv_k.2.1)
          hsubs'_nd hsubs'_lt hsubs'_disj
          hsubs'_vlt (fun m hm => ⟨(hsubs'_edges m hm).1, (hsubs'_edges m hm).2.1⟩)
          mate need0' hm_len (by rw [List.length_set, hn_len])
        set res := (List.range (subs'.length / 2)).foldl
          (fun (st : List (Option ℕ) × List (Option ℕ)) t =>
            let (m, nd) := st
            let s1 := subs'.getD (2 * t + 1) 0
            let s2 := subs'.getD (2 * t + 2) 0
            let (u, v) := edges'.getD (2 * t + 1) (0, 0)
            ((m.set u (some v)).set v (some u),
              (nd.set s1 (some u)).set s2 (some v)))
          (mate, need0')
        -- Frontier characterization at `k`: `IsFrontier k b ↔ IsFrontier (k + 1) b ∨ b ∈ subs'`:
        have hfront_k_iff : ∀ b < n + k,
            IsFrontier k b ↔ IsFrontier (k + 1) b ∨ b ∈ subs' := by
          intro b hb
          constructor
          · rintro ⟨_, hbact, hbm, hftop⟩
            by_cases hbin : b ∈ B.subs
            · exact Or.inr (hsubs'_perm.symm.subset hbin)
            · left
              refine ⟨by omega, hbact, hbm, fun j' hj' hja' hmem' => ?_⟩
              have hge := hftop j' hj' hja' hmem'
              by_cases hjk : j' = k
              · subst hjk; rw [← hBk_eq] at hmem'; exact absurd hmem' hbin
              · omega
          · rintro (hprev_f | hbs)
            · exact ⟨hb, hprev_f.2.1, hprev_f.2.2.1, fun j' hj' hja' hmem' => by
                have := hprev_f.2.2.2 j' hj' hja' hmem'; omega⟩
            · have hbB : b ∈ B.subs := hsubs'_perm.subset hbs
              have hbB_s : b ∈ (s.blossoms.getD k defaultBlossom).subs := by rwa [← hBk_eq]
              have hb_info := hbv_k.2.2.2.2.1 b hbB
              refine ⟨by have := hb_info.1; omega, hb_info.2,
                (hInMarked_sub k hk_lt hk_act b hbB_s).mpr hnk_fr.2.2.1,
                fun j' hj' hja' hmem' => ?_⟩
              rcases h.top_inv.2.2.2 b hb_info.2 with ⟨_, hno⟩ | ⟨_, j₀, hj₀, hj₀u⟩
              · exact absurd hbB_s (hno k hk_lt hk_act)
              · have h1 := hj₀u k ⟨hk_lt, hk_act, hbB_s⟩
                have h2 := hj₀u j' ⟨hj', hja', hmem'⟩
                omega
        -- Notice `subs'` has odd length `2 * (subs'.length / 2) + 1`:
        have hsubs'_odd : 2 * (subs'.length / 2) + 1 = subs'.length := by
          rcases hbv_k.2.1 with ⟨r, hr⟩; omega
        -- `x ∈ vertsOf n s.blossoms (subs'.getD 0 0)`:
        have hx_in_s0 : x ∈ vertsOf n s.blossoms (subs'.getD 0 0) := by
          rw [getD_rotateLeft B.subs j 0 0 hj_spec.1 (by have := hbv_k.1; omega),
            add_zero, Nat.mod_eq_of_lt hj_spec.1, ← hverts_eq]
          exact hj_spec.2
        -- `res.2` values on every `b < n + k`:
        have hneed'_spec : ∀ b < n + k,
            (IsFrontier k b → ∃ y ∈ vertsOf n s.blossoms b, res.2.getD b none = some y) ∧
            (¬ IsFrontier k b → res.2.getD b none = none) := by
          intro b hb
          by_cases hbs : b ∈ subs'
          · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hbs
            have hfr_b : IsFrontier k (subs'[m]'hm) := (hfront_k_iff _ hb).mpr (Or.inr hbs)
            refine ⟨fun _ => ?_, fun hnf => absurd hfr_b hnf⟩
            rw [← getD_eq_getElem_of_lt subs' m 0 hm]
            by_cases hm0 : m = 0
            · subst hm0
              refine ⟨x, hx_in_s0, ?_⟩
              rw [hinner.2.2.2.2 (subs'.getD 0 0) fun r hr1 hr2 heq => by
                rw [getD_eq_getElem_of_lt subs' 0 0 (by omega),
                  getD_eq_getElem_of_lt subs' r 0 (by omega)] at heq
                have := (List.Nodup.getElem_inj_iff hsubs'_nd).mp heq; omega]
              exact getD_set_eq need (subs'.getD 0 0) (some x) none (by
                rw [hn_len]; exact hsubs'_lt _ (by
                  rw [getD_eq_getElem_of_lt subs' 0 0 hm]; exact List.getElem_mem _))
            · set t := (m - 1) / 2
              have ht_lt : t < subs'.length / 2 := by omega
              have hti := hinner.2.2.1 t ht_lt
              have hte := hsubs'_edges (2 * t + 1) (by omega)
              rw [Nat.mod_eq_of_lt (by omega : 2 * t + 1 + 1 < subs'.length)] at hte
              by_cases hmodd : m = 2 * t + 1
              · rw [hmodd]
                exact ⟨(edges'.getD (2 * t + 1) (0, 0)).1, by rw [← hverts_eq]; exact hte.1,
                  hti.2.2.1⟩
              · have hmev : m = 2 * t + 2 := by omega
                rw [hmev]
                exact ⟨(edges'.getD (2 * t + 1) (0, 0)).2, by rw [← hverts_eq]; exact hte.2.1,
                  hti.2.2.2⟩
          · -- `b ∉ subs'`: `res.2[b] = need[b]`!
            have hne_m : ∀ r, 1 ≤ r → r < 2 * (subs'.length / 2) + 1 → b ≠ subs'.getD r 0 :=
              fun r _ hr heq => hbs (by
                rw [heq, getD_eq_getElem_of_lt subs' r 0 (by omega)]; exact List.getElem_mem _)
            have hne_s0 : subs'.getD 0 0 ≠ b := fun heq => hbs (by
              rw [← heq, getD_eq_getElem_of_lt subs' 0 0 (by have := hbv_k.1; omega)]
              exact List.getElem_mem _)
            have hres2_eq : res.2.getD b none = need.getD b none := by
              rw [hinner.2.2.2.2 b hne_m, getD_set_ne need (some x) none hne_s0]
            rw [hfront_k_iff b hb, hres2_eq]
            have hiff : (IsFrontier (k + 1) b ∨ b ∈ subs') ↔ IsFrontier (k + 1) b :=
              ⟨fun h' => h'.resolve_right hbs, Or.inl⟩
            rw [hiff]
            exact hneed_prev b (by omega)
        -- Every vertex `y` with `IsAssigned (k + 1) need y` stays `IsAssigned k res.2 y`,
        -- AND `res.1.getD y none = mate.getD y none`!
        have hass_mono : ∀ y, IsAssigned (k + 1) need y →
            IsAssigned k res.2 y ∧ res.1.getD y none = mate.getD y none := by
          intro y ⟨b, hfb, hnb⟩
          -- First show `y ∉ vertsOf (subs'[r])` for `1 ≤ r < subs'.length`:
          have hy_not_inner : ∀ r, 1 ≤ r → r < 2 * (subs'.length / 2) + 1 →
              y ∉ vertsOf n blossoms (subs'.getD r 0) := by
            intro r hr1 hr2 hyr
            by_cases hbk : b = n + k
            · subst hbk
              rw [hnk] at hnb
              have hyx : y = x := Option.some.inj hnb.symm
              rw [hyx] at hyr
              have h0_lt : 0 < subs'.length := by have := hbv_k.1; omega
              have hne_0r : subs'.getD 0 0 ≠ subs'.getD r 0 := fun heq => by
                rw [getD_eq_getElem_of_lt subs' 0 0 h0_lt,
                  getD_eq_getElem_of_lt subs' r 0 (by omega)] at heq
                have := (List.Nodup.getElem_inj_iff hsubs'_nd).mp heq; omega
              have hdisj0r := List.pairwise_iff_getElem.mp hsubs'_disj 0 r h0_lt (by omega)
                (by omega)
              rw [← getD_eq_getElem_of_lt subs' 0 0 h0_lt,
                ← getD_eq_getElem_of_lt subs' r 0 (by omega)] at hdisj0r
              exact hdisj0r x (by rw [hverts_eq]; exact hx_in_s0) hyr
            · obtain ⟨y', hy'in, hsome⟩ := (hneed_prev b hfb.1).1 hfb
              rw [hnb] at hsome; cases Option.some.inj hsome
              have hsr_mem : subs'.getD r 0 ∈ B.subs := hsubs'_perm.subset (by
                rw [getD_eq_getElem_of_lt subs' r 0 (by omega)]; exact List.getElem_mem _)
              have hy_in_k : y ∈ vertsOf n s.blossoms (n + k) := by
                rw [vertsOf_ge (by omega), show n + k - n = k by omega, ← hBk_eq]
                exact (hbv_k.2.2.2.2.2.2.2.1 y).mpr ⟨_, hsr_mem, by rwa [hverts_eq] at hyr⟩
              exact frontier_disjoint h (k + 1) b (n + k) hfb.1 hfb.2.1 hfb.2.2.2
                hnk_fr.1 hnk_fr.2.1 hnk_fr.2.2.2 hbk y hy'in hy_in_k
          refine ⟨?_, hinner.2.2.2.1 y hy_not_inner⟩
          by_cases hbk : b = n + k
          · subst hbk
            rw [hnk] at hnb
            have hyx : y = x := Option.some.inj hnb.symm
            subst hyx
            have hs0_mem : subs'.getD 0 0 ∈ subs' := by
              rw [getD_eq_getElem_of_lt subs' 0 0 (by have := hbv_k.1; omega)]
              exact List.getElem_mem _
            have hs0_lt : subs'.getD 0 0 < n + k :=
              (hbv_k.2.2.2.2.1 _ (hsubs'_perm.subset hs0_mem)).1
            refine ⟨subs'.getD 0 0, (hfront_k_iff _ hs0_lt).mpr (Or.inr hs0_mem), ?_⟩
            rw [hinner.2.2.2.2 (subs'.getD 0 0) fun r hr1 hr2 heq => by
              rw [getD_eq_getElem_of_lt subs' 0 0 (by omega),
                getD_eq_getElem_of_lt subs' r 0 (by omega)] at heq
              have := (List.Nodup.getElem_inj_iff hsubs'_nd).mp heq; omega]
            exact getD_set_eq need (subs'.getD 0 0) (some y) none (by
              rw [hn_len]; exact hsubs'_lt _ hs0_mem)
          · have hb_lt : b < n + k := by have := hfb.1; omega
            have hb_not_sub : b ∉ subs' := fun hbs => by
              have hbB : b ∈ (s.blossoms.getD k defaultBlossom).subs := by
                rw [← hBk_eq]; exact hsubs'_perm.subset hbs
              have := hfb.2.2.2 k hk_lt hk_act hbB; omega
            have hne_m : ∀ r, 1 ≤ r → r < 2 * (subs'.length / 2) + 1 → b ≠ subs'.getD r 0 :=
              fun r _ hr heq => hb_not_sub (by
                rw [heq, getD_eq_getElem_of_lt subs' r 0 (by omega)]; exact List.getElem_mem _)
            have hne_s0 : subs'.getD 0 0 ≠ b := fun heq => hb_not_sub (by
              rw [← heq, getD_eq_getElem_of_lt subs' 0 0 (by have := hbv_k.1; omega)]
              exact List.getElem_mem _)
            refine ⟨b, (hfront_k_iff b hb_lt).mpr (Or.inl hfb), ?_⟩
            rw [hinner.2.2.2.2 b hne_m, getD_set_ne need (some x) none hne_s0, hnb]
        -- Metadata for `blossoms'`: `verts`, `dual`, `active`, and `subs.Perm` are preserved:
        have hb'_meta : ∀ i < M,
            (blossoms'.getD i defaultBlossom).verts = (s.blossoms.getD i defaultBlossom).verts ∧
            (blossoms'.getD i defaultBlossom).dual = (s.blossoms.getD i defaultBlossom).dual ∧
            (blossoms'.getD i defaultBlossom).active = (s.blossoms.getD i defaultBlossom).active ∧
            (blossoms'.getD i defaultBlossom).subs.Perm
              (s.blossoms.getD i defaultBlossom).subs := by
          intro i hi
          by_cases hik : i = k
          · subst hik
            rw [getD_set_eq blossoms k B' defaultBlossom (by omega)]
            dsimp only [B']
            rw [hBk_eq]
            exact ⟨rfl, rfl, rfl, by rw [← hBk_eq]; exact hsubs'_perm⟩
          · rw [getD_set_ne blossoms B' defaultBlossom (Ne.symm hik)]
            exact hb_meta i hi
        have hverts'_eq : ∀ b, vertsOf n blossoms' b = vertsOf n s.blossoms b := by
          intro b
          by_cases hlt : b < n
          · rw [vertsOf_lt hlt, vertsOf_lt hlt]
          · rw [vertsOf_ge (by omega), vertsOf_ge (by omega)]
            by_cases hbl : b - n < M
            · exact (hb'_meta (b - n) hbl).1
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by simp [blossoms', hb_len]; omega),
                List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        have hact'_iff : ∀ b, IsActiveBlossom n blossoms' b ↔ IsActiveBlossom n s.blossoms b := by
          intro b
          simp only [isActiveBlossom_iff]; simp only [blossoms', List.length_set, hb_len]
          constructor
          · rintro (h1 | ⟨hge, hlt, hact⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨hge, hlt, by rw [← (hb'_meta (b - n) (by omega)).2.2.1]; exact hact⟩
          · rintro (h1 | ⟨hge, hlt, hact⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨hge, hlt, by rw [(hb'_meta (b - n) (by omega)).2.2.1]; exact hact⟩
        have hrc_bloss' : ∀ u v,
            reducedCost c s.y blossoms' u v = reducedCost c s.y s.blossoms u v := by
          intro u v
          simp only [reducedCost_eq, blossomDualSum_eq_sum]
          congr 1
          have hsum_eq : ∀ L₁ L₂ : List Blossom, L₁.length = L₂.length →
              (∀ i < L₁.length,
                (L₁.getD i defaultBlossom).verts = (L₂.getD i defaultBlossom).verts ∧
                (L₁.getD i defaultBlossom).dual = (L₂.getD i defaultBlossom).dual ∧
                (L₁.getD i defaultBlossom).active = (L₂.getD i defaultBlossom).active) →
              (L₁.map fun B =>
                if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0).sum =
              (L₂.map fun B =>
                if B.active && B.verts.contains u && B.verts.contains v
                then B.dual else 0).sum := by
            intro L₁
            induction L₁ with
            | nil => intro L₂ hlen _; cases L₂ with | nil => rfl | cons _ _ => simp at hlen
            | cons a rest₁ ihL =>
              intro L₂ hlen hall
              cases L₂ with
              | nil => simp at hlen
              | cons b rest₂ =>
                simp only [List.length_cons] at hlen
                have h0 := hall 0 (by simp)
                simp only [List.getD_cons_zero] at h0
                simp only [List.map_cons, List.sum_cons, h0.1, h0.2.1, h0.2.2]
                congr 1
                exact ihL rest₂ (by omega) fun i hi => by
                  have := hall (i + 1) (by simp; omega)
                  simpa only [List.getD_cons_succ] using this
          exact hsum_eq blossoms' s.blossoms (by rw [List.length_set, hb_len]) fun i hi =>
            let hm := hb'_meta i (by rw [List.length_set, hb_len] at hi; exact hi)
            ⟨hm.1, hm.2.1, hm.2.2.1⟩
        refine ⟨hinner.1, by rw [List.length_set, hb_len], hinner.2.1, hb'_meta, ?_, hneed'_spec,
          ?_, ?_, ?_⟩
        · intro i hi
          rw [getD_set_ne blossoms B' defaultBlossom (by omega)]
          exact hb_untouched i (by omega)
        · -- `mate` unchanged on unmarked vertices `s.top[v] ∉ markedTops`:
          intro v hv hnt
          rw [hinner.2.2.2.1 v fun r hr1 hr2 hvr => ?_, hmate_out v hv hnt]
          have hsr_mem : subs'.getD r 0 ∈ B.subs := hsubs'_perm.subset (by
            rw [getD_eq_getElem_of_lt subs' r 0 (by omega)]; exact List.getElem_mem _)
          have hv_in_k : v ∈ vertsOf n s.blossoms (n + k) := by
            rw [vertsOf_ge (by omega), show n + k - n = k by omega, ← hBk_eq]
            exact (hbv_k.2.2.2.2.2.2.2.1 v).mpr ⟨_, hsr_mem, by rwa [hverts_eq] at hvr⟩
          exact hnt (hnk_fr.2.2.1 v hv_in_k)
        · -- `IsAssigned k res.2 v`:
          intro v hv ⟨b, hfb, hnb⟩
          by_cases hbs : b ∈ subs'
          · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hbs
            by_cases hm0 : m = 0
            · subst hm0
              have hs0_eq : subs'[0]'hm = subs'.getD 0 0 :=
                (getD_eq_getElem_of_lt subs' 0 0 hm).symm
              rw [hs0_eq] at hnb
              have hres2_0 : res.2.getD (subs'.getD 0 0) none = some x := by
                rw [hinner.2.2.2.2 (subs'.getD 0 0) fun r hr1 hr2 heq => by
                  rw [getD_eq_getElem_of_lt subs' 0 0 hm,
                    getD_eq_getElem_of_lt subs' r 0 (by omega)] at heq
                  have := (List.Nodup.getElem_inj_iff hsubs'_nd).mp heq; omega]
                exact getD_set_eq need (subs'.getD 0 0) (some x) none (by
                  rw [hn_len]; exact hsubs'_lt _ (by
                    rw [getD_eq_getElem_of_lt subs' 0 0 hm]; exact List.getElem_mem _))
              rw [hres2_0] at hnb
              have hvx : v = x := Option.some.inj hnb.symm
              subst hvx
              obtain ⟨w, hw, hwa, hne, hmv, hmw, hrc⟩ :=
                hmate_ass v hv ⟨n + k, hnk_fr, hnk⟩
              have hvm := hass_mono v ⟨n + k, hnk_fr, hnk⟩
              have hwm := hass_mono w hwa
              exact ⟨w, hw, hwm.1, hne, by rw [hvm.2]; exact hmv, by rw [hwm.2]; exact hmw, hrc⟩
            · -- `1 ≤ m < subs'.length`: `v` is one endpoint of `edges'[2*t + 1]`!
              set t := (m - 1) / 2
              have ht_lt : t < subs'.length / 2 := by omega
              have hti := hinner.2.2.1 t ht_lt
              have hte := hsubs'_edges (2 * t + 1) (by omega)
              rw [Nat.mod_eq_of_lt (by omega : 2 * t + 1 + 1 < subs'.length)] at hte
              set s1 := subs'.getD (2 * t + 1) 0
              set s2 := subs'.getD (2 * t + 2) 0
              set e := edges'.getD (2 * t + 1) (0, 0)
              have hs1_mem : s1 ∈ subs' := by
                dsimp only [s1]
                rw [getD_eq_getElem_of_lt subs' _ 0 (by omega)]; exact List.getElem_mem _
              have hs2_mem : s2 ∈ subs' := by
                dsimp only [s2]
                rw [getD_eq_getElem_of_lt subs' _ 0 (by omega)]; exact List.getElem_mem _
              have hs1_lt : s1 < n + k := (hbv_k.2.2.2.2.1 _ (hsubs'_perm.subset hs1_mem)).1
              have hs2_lt : s2 < n + k := (hbv_k.2.2.2.2.1 _ (hsubs'_perm.subset hs2_mem)).1
              have hs1_fr : IsFrontier k s1 := (hfront_k_iff s1 hs1_lt).mpr (Or.inr hs1_mem)
              have hs2_fr : IsFrontier k s2 := (hfront_k_iff s2 hs2_lt).mpr (Or.inr hs2_mem)
              have he1_lt : e.1 < n := hsubs'_vlt s1 hs1_mem e.1 hte.1
              have he2_lt : e.2 < n := hsubs'_vlt s2 hs2_mem e.2 hte.2.1
              have he_ne : e.2 ≠ e.1 := fun heq => by
                have hd := List.pairwise_iff_getElem.mp hsubs'_disj (2 * t + 1) (2 * t + 2)
                  (by omega) (by omega) (by omega)
                rw [← getD_eq_getElem_of_lt subs' (2 * t + 1) 0 (by omega),
                  ← getD_eq_getElem_of_lt subs' (2 * t + 2) 0 (by omega)] at hd
                exact hd e.1 hte.1 (heq ▸ hte.2.1)
              rw [← getD_eq_getElem_of_lt subs' m 0 hm] at hnb
              by_cases hmodd : m = 2 * t + 1
              · rw [hmodd] at hnb; rw [hti.2.2.1] at hnb
                have hve1 : v = e.1 := Option.some.inj hnb.symm
                subst hve1
                exact ⟨e.2, he2_lt, ⟨s2, hs2_fr, hti.2.2.2⟩, he_ne, hti.1, hti.2.1, hte.2.2⟩
              · have hmev : m = 2 * t + 2 := by omega
                rw [hmev] at hnb; rw [hti.2.2.2] at hnb
                have hve2 : v = e.2 := Option.some.inj hnb.symm
                subst hve2
                have hrc_sym : reducedCost c s.y s.blossoms e.2 e.1 = 0 := by
                  rw [reducedCost_symm (hsym e.2 he2_lt e.1 he1_lt)]; exact hte.2.2
                exact ⟨e.1, he1_lt, ⟨s1, hs1_fr, hti.2.2.1⟩, Ne.symm he_ne, hti.2.1, hti.1, hrc_sym⟩
          · -- `b ∉ subs'`: `b` was already frontier at `k + 1`!
            have hfb_prev : IsFrontier (k + 1) b :=
              ((hfront_k_iff b hfb.1).mp hfb).resolve_right hbs
            have hne_m : ∀ r, 1 ≤ r → r < 2 * (subs'.length / 2) + 1 → b ≠ subs'.getD r 0 :=
              fun r _ hr heq => hbs (by
                rw [heq, getD_eq_getElem_of_lt subs' r 0 (by omega)]; exact List.getElem_mem _)
            have hne_s0 : subs'.getD 0 0 ≠ b := fun heq => hbs (by
              rw [← heq, getD_eq_getElem_of_lt subs' 0 0 (by have := hbv_k.1; omega)]
              exact List.getElem_mem _)
            rw [hinner.2.2.2.2 b hne_m, getD_set_ne need (some x) none hne_s0] at hnb
            obtain ⟨w, hw, hwa, hne, hmv, hmw, hrc⟩ := hmate_ass v hv ⟨b, hfb_prev, hnb⟩
            have hvm := hass_mono v ⟨b, hfb_prev, hnb⟩
            have hwm := hass_mono w hwa
            exact ⟨w, hw, hwm.1, hne, by rw [hvm.2]; exact hmv, by rw [hwm.2]; exact hmw, hrc⟩
        · -- `BlossomValid` and `IsAssigned` for processed `i ≥ k`:
          intro i hi1 hi2 hia
          by_cases hik : i = k
          · subst hik
            constructor
            · simp only [blossomValid_iff]
              rw [getD_set_eq blossoms k B' defaultBlossom (by omega)]
              dsimp only [B']
              refine ⟨by omega, by rw [hsubs'_len]; exact hbv_k.2.1,
                by rw [length_rotateLeft, length_rotateLeft, hbv_k.2.2.1], hsubs'_nd, ?_, ?_,
                hbv_k.2.2.2.2.2.2.1, ?_, ?_, ?_, hbv_k.2.2.2.2.2.2.2.2.2.2⟩
              · intro sub hsub
                have hs := hbv_k.2.2.2.2.1 sub (hsubs'_perm.subset hsub)
                exact ⟨hs.1, (hact'_iff sub).mpr hs.2⟩
              · refine hsubs'_disj.imp fun hdisj y hy1 hy2 => ?_
                rw [hverts'_eq] at hy1 hy2; rw [← hverts_eq] at hy1 hy2
                exact hdisj y hy1 hy2
              · intro y
                rw [hbv_k.2.2.2.2.2.2.2.1 y]
                constructor
                · rintro ⟨sub, hsub, hy⟩
                  exact ⟨sub, hsubs'_perm.symm.subset hsub, by rw [hverts'_eq]; exact hy⟩
                · rintro ⟨sub, hsub, hy⟩
                  exact ⟨sub, hsubs'_perm.subset hsub, by rwa [hverts'_eq] at hy⟩
              · intro m hm
                have he := hsubs'_edges m hm
                rw [hverts'_eq, hverts'_eq, ← hverts_eq, ← hverts_eq, hrc_bloss']
                exact he
              · intro t ht
                have hti := hinner.2.2.1 t ht
                exact ⟨hti.1, hti.2.1⟩
            · rw [getD_set_eq blossoms k B' defaultBlossom (by omega)]
              dsimp only [B']
              intro _ t ht
              have hti := hinner.2.2.1 t ht
              have hs1_mem : subs'.getD (2 * t + 1) 0 ∈ subs' := by
                rw [getD_eq_getElem_of_lt subs' _ 0 (by omega)]; exact List.getElem_mem _
              have hs2_mem : subs'.getD (2 * t + 2) 0 ∈ subs' := by
                rw [getD_eq_getElem_of_lt subs' _ 0 (by omega)]; exact List.getElem_mem _
              have hs1_lt : subs'.getD (2 * t + 1) 0 < n + k :=
                (hbv_k.2.2.2.2.1 _ (hsubs'_perm.subset hs1_mem)).1
              have hs2_lt : subs'.getD (2 * t + 2) 0 < n + k :=
                (hbv_k.2.2.2.2.1 _ (hsubs'_perm.subset hs2_mem)).1
              exact ⟨⟨_, (hfront_k_iff _ hs1_lt).mpr (Or.inr hs1_mem), hti.2.2.1⟩,
                ⟨_, (hfront_k_iff _ hs2_lt).mpr (Or.inr hs2_mem), hti.2.2.2⟩⟩
          · rw [getD_set_ne blossoms B' defaultBlossom (Ne.symm hik)] at hia ⊢
            obtain ⟨hbvi, hassi⟩ := hbv_prev i (by omega) hi2 hia
            constructor
            · simp only [blossomValid_iff] at hbvi ⊢
              rw [getD_set_ne blossoms B' defaultBlossom (Ne.symm hik)]
              refine ⟨hbvi.1, hbvi.2.1, hbvi.2.2.1, hbvi.2.2.2.1, ?_, ?_, hbvi.2.2.2.2.2.2.1, ?_,
                ?_, ?_, hbvi.2.2.2.2.2.2.2.2.2.2⟩
              · intro sub hsub
                have hs := hbvi.2.2.2.2.1 sub hsub
                exact ⟨hs.1, (hact'_iff sub).mpr ((hact_iff sub).mp hs.2)⟩
              · refine hbvi.2.2.2.2.2.1.imp fun hdisj y hy1 hy2 => ?_
                rw [hverts'_eq, ← hverts_eq] at hy1 hy2
                exact hdisj y hy1 hy2
              · intro y
                rw [hbvi.2.2.2.2.2.2.2.1 y]
                constructor
                · rintro ⟨sub, hsub, hy⟩
                  exact ⟨sub, hsub, by rw [hverts'_eq, ← hverts_eq]; exact hy⟩
                · rintro ⟨sub, hsub, hy⟩
                  exact ⟨sub, hsub, by rwa [hverts'_eq, ← hverts_eq] at hy⟩
              · intro m hm
                have he := hbvi.2.2.2.2.2.2.2.2.1 m hm
                rw [hverts'_eq, hverts'_eq, ← hverts_eq, ← hverts_eq, hrc_bloss', ← hrc_bloss]
                exact he
              · intro t ht
                have hmt := hbvi.2.2.2.2.2.2.2.2.2.1 t ht
                by_cases him : InMarked (n + i)
                · have ha_t := hassi him t ht
                  rw [(hass_mono _ ha_t.1).2, (hass_mono _ ha_t.2).2]
                  exact hmt
                · -- Unmarked active blossom `i`: vertices of `i` are unmarked, so `res.1 = mate`!
                  have he := hbvi.2.2.2.2.2.2.2.2.1 (2 * t + 1) (by omega)
                  set Bi := blossoms.getD i defaultBlossom
                  set e := Bi.edges.getD (2 * t + 1) (0, 0)
                  have hs1_mem : Bi.subs.getD (2 * t + 1) 0 ∈ Bi.subs := by
                    rw [getD_eq_getElem_of_lt _ _ 0 (by omega)]; exact List.getElem_mem _
                  have hs2_mem : Bi.subs.getD ((2 * t + 1 + 1) % Bi.subs.length) 0 ∈ Bi.subs := by
                    rw [getD_eq_getElem_of_lt _ _ 0 (Nat.mod_lt _ (by omega))]
                    exact List.getElem_mem _
                  have he1_in : e.1 ∈ vertsOf n s.blossoms (n + i) := by
                    rw [vertsOf_ge (by omega), show n + i - n = i by omega, ← (hb_meta i hi2).1]
                    exact (hbvi.2.2.2.2.2.2.2.1 e.1).mpr ⟨_, hs1_mem, he.1⟩
                  have he2_in : e.2 ∈ vertsOf n s.blossoms (n + i) := by
                    rw [vertsOf_ge (by omega), show n + i - n = i by omega, ← (hb_meta i hi2).1]
                    exact (hbvi.2.2.2.2.2.2.2.1 e.2).mpr ⟨_, hs2_mem, he.2.1⟩
                  have hi_act : IsActiveBlossom n s.blossoms (n + i) :=
                    Or.inr ⟨by omega, by omega, by
                      rw [show n + i - n = i by omega, ← (hb_meta i hi2).2.2.1]; exact hia⟩
                  have hnot_in : ∀ y, y ∈ vertsOf n s.blossoms (n + i) →
                      ∀ r, 1 ≤ r → r < 2 * (subs'.length / 2) + 1 →
                        y ∉ vertsOf n blossoms (subs'.getD r 0) := by
                    intro y hyi r _ hr hyr
                    have hsr_mem : subs'.getD r 0 ∈ B.subs := hsubs'_perm.subset (by
                      rw [getD_eq_getElem_of_lt subs' r 0 (by omega)]; exact List.getElem_mem _)
                    have hyk : y ∈ vertsOf n s.blossoms (n + k) := by
                      rw [vertsOf_ge (by omega), show n + k - n = k by omega, ← hBk_eq]
                      exact (hbv_k.2.2.2.2.2.2.2.1 y).mpr ⟨_, hsr_mem, by rwa [hverts_eq] at hyr⟩
                    exact him (hInMarked_of_mem (n + i) hi_act y hyi (hnk_fr.2.2.1 y hyk))
                  rw [hinner.2.2.2.1 e.1 (hnot_in e.1 he1_in),
                    hinner.2.2.2.1 e.2 (hnot_in e.2 he2_in)]
                  exact hmt
            · intro him t ht
              have ha_t := hassi him t ht
              exact ⟨(hass_mono _ ha_t.1).1, (hass_mono _ ha_t.2).1⟩
  -- Specialize `hinv_all` to `d = M` (`M - M = 0`):
  have hfin := hinv_all M le_rfl
  rw [Nat.sub_self, List.drop_zero] at hfin
  set res := (List.range M).reverse.foldl (rerootStep n) (mate0, s.blossoms, need0)
  have hrr : rerootPass n mate0 s.blossoms need0 = (res.1, res.2.1) := rfl
  rw [hrr]
  obtain ⟨hm_len, hb_len, _, hb_meta, _, hneed0, hmate_out, hmate_ass, hbv_all⟩ := hfin
  -- At `k = 0`, `IsFrontier 0 v ↔ v < n ∧ s.top.getD v v ∈ markedTops`!
  have hfr0_of : ∀ v < n, s.top.getD v v ∈ markedTops → IsFrontier 0 v := by
    intro v hv hvm
    refine ⟨by omega, Or.inl hv, ?_, fun _ _ _ _ => Nat.zero_le _⟩
    intro x hx; rw [vertsOf_lt hv, List.mem_singleton] at hx; rwa [hx]
  have hass0_of : ∀ v < n, s.top.getD v v ∈ markedTops → IsAssigned 0 res.2.2 v := by
    intro v hv hvm
    have hfr := hfr0_of v hv hvm
    obtain ⟨x, hx, hnv⟩ := (hneed0 v (by omega)).1 hfr
    rw [vertsOf_lt hv, List.mem_singleton] at hx
    exact ⟨v, hfr, hx ▸ hnv⟩
  -- Auxiliary `vertsOf`, `IsActiveBlossom`, `reducedCost` equality for `res.2.1`:
  have hverts_fin : ∀ b, vertsOf n res.2.1 b = vertsOf n s.blossoms b := by
    intro b
    by_cases hlt : b < n
    · rw [vertsOf_lt hlt, vertsOf_lt hlt]
    · rw [vertsOf_ge (by omega), vertsOf_ge (by omega)]
      by_cases hbl : b - n < M
      · exact (hb_meta (b - n) hbl).1
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hb_len]; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  have hact_fin : ∀ b, IsActiveBlossom n res.2.1 b ↔ IsActiveBlossom n s.blossoms b := by
    intro b
    simp only [isActiveBlossom_iff]; rw [hb_len]
    constructor
    · rintro (h1 | ⟨hge, hlt, hact⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨hge, hlt, by rw [← (hb_meta (b - n) (by omega)).2.2.1]; exact hact⟩
    · rintro (h1 | ⟨hge, hlt, hact⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨hge, hlt, by rw [(hb_meta (b - n) (by omega)).2.2.1]; exact hact⟩
  have hrc_fin : ∀ u v, reducedCost c s.y res.2.1 u v = reducedCost c s.y s.blossoms u v := by
    intro u v
    simp only [reducedCost_eq, blossomDualSum_eq_sum]
    congr 1
    have hsum_eq : ∀ L₁ L₂ : List Blossom, L₁.length = L₂.length →
        (∀ i < L₁.length,
          (L₁.getD i defaultBlossom).verts = (L₂.getD i defaultBlossom).verts ∧
          (L₁.getD i defaultBlossom).dual = (L₂.getD i defaultBlossom).dual ∧
          (L₁.getD i defaultBlossom).active = (L₂.getD i defaultBlossom).active) →
        (L₁.map fun B =>
          if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0).sum =
        (L₂.map fun B =>
          if B.active && B.verts.contains u && B.verts.contains v then B.dual else 0).sum := by
      intro L₁
      induction L₁ with
      | nil => intro L₂ hlen _; cases L₂ with | nil => rfl | cons _ _ => simp at hlen
      | cons a rest₁ ihL =>
        intro L₂ hlen hall
        cases L₂ with
        | nil => simp at hlen
        | cons b rest₂ =>
          simp only [List.length_cons] at hlen
          have h0 := hall 0 (by simp)
          simp only [List.getD_cons_zero] at h0
          simp only [List.map_cons, List.sum_cons, h0.1, h0.2.1, h0.2.2]
          congr 1
          exact ihL rest₂ (by omega) fun i hi => by
            have := hall (i + 1) (by simp; omega)
            simpa only [List.getD_cons_succ] using this
    exact hsum_eq res.2.1 s.blossoms hb_len fun i hi =>
      let hm := hb_meta i (by rw [hb_len] at hi; exact hi)
      ⟨hm.1, hm.2.1, hm.2.2.1⟩
  have hbase' :
      EdmondsBaseInv n c { s with mate := res.1, blossoms := res.2.1, augmented := true } :=
    { mate_ok := ⟨hm_len, fun u hu w hmu => by
        by_cases hum : s.top.getD u u ∈ markedTops
        · obtain ⟨w', hw', _, hne, hmu', hmw', _⟩ := hmate_ass u hu (hass0_of u hu hum)
          rw [hmu] at hmu'; cases Option.some.inj hmu'
          exact ⟨hw', hne, hmw'⟩
        · rw [hmate_out u hu hum] at hmu
          have hok := h.mate_ok.2 u hu w hmu
          have hwm := (hmate0_out u hu hum).2 w hmu
          exact ⟨hok.1, hok.2.1, by rw [hmate_out w hok.1 hwm]; exact hok.2.2⟩⟩
      y_len := h.y_len
      lbl_len := by rw [hb_len]; exact h.lbl_len
      te_len := by rw [hb_len]; exact h.te_len
      bloss_valid := fun i hi hia =>
        (hbv_all i (Nat.zero_le i) (by rw [hb_len] at hi; exact hi) hia).1
      top_inv := by
        refine ⟨h.top_inv.1, ?_, ?_, ?_⟩
        · intro v hv
          rw [hact_fin, hverts_fin]; exact h.top_inv.2.1 v hv
        · intro v hv b htb hvb
          rw [hverts_fin] at hvb
          exact h.top_inv.2.2.1 v hv b htb hvb
        · intro b hb
          rcases h.top_inv.2.2.2 b ((hact_fin b).mp hb) with ⟨htb, hno⟩ | ⟨hnt, j₀, hj₀, hj₀u⟩
          · left
            refine ⟨htb, fun j hj hja hmem => ?_⟩
            rw [hb_len] at hj
            rw [(hb_meta j hj).2.2.1] at hja
            exact hno j hj hja ((hb_meta j hj).2.2.2.subset hmem)
          · right
            refine ⟨hnt, j₀, ⟨by rw [hb_len]; exact hj₀.1,
              by rw [(hb_meta j₀ hj₀.1).2.2.1]; exact hj₀.2.1,
              (hb_meta j₀ hj₀.1).2.2.2.symm.subset hj₀.2.2⟩, ?_⟩
            rintro j ⟨hj, hja, hmem⟩
            rw [hb_len] at hj
            rw [(hb_meta j hj).2.2.1] at hja
            exact hj₀u j ⟨hj, hja, (hb_meta j hj).2.2.2.subset hmem⟩
      dual_feas := fun u hu v hv huv => by rw [hrc_fin]; exact h.dual_feas u hu v hv huv
      mate_tight := fun u hu w hmu => by
        rw [hrc_fin]
        by_cases hum : s.top.getD u u ∈ markedTops
        · obtain ⟨w', _, _, _, hmu', _, hrc⟩ := hmate_ass u hu (hass0_of u hu hum)
          rw [hmu] at hmu'; cases Option.some.inj hmu'; exact hrc
        · rw [hmate_out u hu hum] at hmu
          exact h.mate_tight u hu w hmu
      unmatched_y_nonneg := fun u hu hmu => by
        by_cases hum : s.top.getD u u ∈ markedTops
        · obtain ⟨w', _, _, _, hmu', _, _⟩ := hmate_ass u hu (hass0_of u hu hum)
          rw [hmu] at hmu'; cases hmu'
        · rw [hmate_out u hu hum] at hmu
          exact h.unmatched_y_nonneg u hu hmu
      unmatched_parity := fun u hu v hv hmu hmv => by
        have hunm : ∀ x < n, res.1.getD x none = none → s.mate.getD x none = none := by
          intro x hx hmx
          by_cases hxm : s.top.getD x x ∈ markedTops
          · obtain ⟨w', _, _, _, hmx', _, _⟩ := hmate_ass x hx (hass0_of x hx hxm)
            rw [hmx] at hmx'; cases hmx'
          · rwa [hmate_out x hx hxm] at hmx
        exact h.unmatched_parity u hu v hv (hunm u hu hmu) (hunm v hv hmv) }
  refine ⟨hbase', hb_len, fun i hi => (hb_meta i hi).2.1, fun v hv => ?_⟩
  by_cases hvm : s.top.getD v v ∈ markedTops
  · obtain ⟨w', _, _, _, hmv', _, _⟩ := hmate_ass v hv (hass0_of v hv hvm)
    rw [hmv']
    simp only [Option.isNone_some, hvm, not_true_eq_false, and_false, Bool.false_eq_true]
  · rw [hmate_out v hv hvm]
    simp only [hvm, not_false_eq_true, and_true]


end Papers.arxiv_2311_17010
