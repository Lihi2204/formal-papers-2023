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

public import Papers.arxiv_2311_17010.WeightedMatchingInv
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' Weighted Matching: Grow, Dual Update, and Alternating-Tree Paths

Preservation and progress proofs for `growStep`, `computeDelta` / `applyDualUpdate`, and
structural properties of `pathToRoot` / `treeRoot` in Edmonds' primal-dual algorithm.

## Main results

* `Papers.arxiv_2311_17010.growStep_preserves`: `growStep` preserves `EdmondsPhaseInv`, keeps
  `activeBlossomCount` unchanged, and strictly increases `sVertCount`.
* `Papers.arxiv_2311_17010.applyDualUpdate_of_computeDelta`: when no tight edge or zero-dual
  `T`-blossom exists and `2 ≤ unmatchedCount n s`, `computeDelta` returns `some δ` with
  `0 < δ ≤ W`, `applyDualUpdate n s δ` preserves `EdmondsPhaseInv`, bounds dual changes by `δ`,
  and makes a tight edge or zero-dual `T`-blossom available.
* `Papers.arxiv_2311_17010.pathToRoot_spec`: `pathToRoot` terminates at an unmatched `S`-root
  with strictly alternating `S`/`T` labels, strictly decreasing depth, and `Nodup`.
* `Papers.arxiv_2311_17010.unique_tBlossom_child`: every top-level `T`-blossom has at most one
  child in the alternating forest.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Helper Lemmas on `findTightEdge`, `findZeroTBlossom`, and `sVertCount` -/

lemma findTightEdge_some_spec {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState} {u v : ℕ}
    (hres : findTightEdge n c s = some (u, v)) :
    u < n ∧ v < n ∧
    s.top.getD u u ≠ s.top.getD v v ∧
    s.label.getD (s.top.getD u u) 0 = 1 ∧
    (s.label.getD (s.top.getD v v) 0 = 0 ∨ s.label.getD (s.top.getD v v) 0 = 1) ∧
    c u v - s.y.getD u 0 - s.y.getD v 0 = 0 := by
  simp only [findTightEdge_eq] at hres
  obtain ⟨u', hu', hinner⟩ := List.exists_of_findSome?_eq_some hres
  rw [List.mem_range] at hu'
  split_ifs at hinner with hlu
  obtain ⟨v', hv', hcond⟩ := List.exists_of_findSome?_eq_some hinner
  rw [List.mem_range] at hv'
  split_ifs at hcond with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hcond
  rcases hcond with ⟨rfl, rfl⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hlu hc
  exact ⟨hu', hv', hc.1.1, hlu, hc.1.2, hc.2⟩

lemma findTightEdge_none_spec {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (hnone : findTightEdge n c s = none) :
    ∀ u < n, ∀ v < n,
      s.top.getD u u ≠ s.top.getD v v →
      s.label.getD (s.top.getD u u) 0 = 1 →
      (s.label.getD (s.top.getD v v) 0 = 0 ∨ s.label.getD (s.top.getD v v) 0 = 1) →
      c u v - s.y.getD u 0 - s.y.getD v 0 ≠ 0 := by
  intro u hu v hv hne hlu hlv hzero
  simp only [findTightEdge_eq] at hnone
  have hu_none := List.findSome?_eq_none_iff.mp hnone u (List.mem_range.mpr hu)
  have hlu_b : (s.label.getD (s.top.getD u u) 0 == 1) = true := beq_iff_eq.mpr hlu
  simp only [hlu_b, ↓reduceIte] at hu_none
  have hv_none := List.findSome?_eq_none_iff.mp hu_none v (List.mem_range.mpr hv)
  have hcond : ((s.top.getD u u != s.top.getD v v) &&
      (s.label.getD (s.top.getD v v) 0 == 0 || s.label.getD (s.top.getD v v) 0 == 1) &&
      (c u v - s.y.getD u 0 - s.y.getD v 0 == 0)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨hne, hlv⟩, hzero⟩
  simp only [hcond, ↓reduceIte] at hv_none
  cases hv_none

lemma findTightEdge_isSome_of_witness {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    {u v : ℕ} (hu : u < n) (hv : v < n) (hne : s.top.getD u u ≠ s.top.getD v v)
    (hlu : s.label.getD (s.top.getD u u) 0 = 1)
    (hlv : s.label.getD (s.top.getD v v) 0 = 0 ∨ s.label.getD (s.top.getD v v) 0 = 1)
    (hzero : c u v - s.y.getD u 0 - s.y.getD v 0 = 0) :
    (findTightEdge n c s).isSome = true := by
  cases hres : findTightEdge n c s with
  | some _ => rfl
  | none => exact absurd hzero (findTightEdge_none_spec hres u hu v hv hne hlu hlv)

lemma findZeroTBlossom_some_spec {n : ℕ} {s : EdmondsState} {idx : ℕ}
    (hres : findZeroTBlossom n s = some idx) :
    idx < s.blossoms.length ∧
    isTopBlossom n s (n + idx) = true ∧
    s.label.getD (n + idx) 0 = 2 ∧
    (s.blossoms.getD idx defaultBlossom).dual = 0 := by
  simp only [findZeroTBlossom_eq] at hres
  have hmem := List.mem_of_find?_eq_some hres
  have hpred := List.find?_some hres
  rw [List.mem_range] at hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  exact ⟨hmem, hpred.1.1, hpred.1.2, hpred.2⟩

lemma findZeroTBlossom_none_spec {n : ℕ} {s : EdmondsState}
    (hnone : findZeroTBlossom n s = none) :
    ∀ idx < s.blossoms.length,
      isTopBlossom n s (n + idx) = true →
      s.label.getD (n + idx) 0 = 2 →
      (s.blossoms.getD idx defaultBlossom).dual ≠ 0 := by
  intro idx hidx htop hlbl hzero
  simp only [findZeroTBlossom_eq] at hnone
  have h := List.find?_eq_none.mp hnone idx (List.mem_range.mpr hidx)
  apply h
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨htop, hlbl⟩, hzero⟩

lemma findZeroTBlossom_isSome_of_witness {n : ℕ} {s : EdmondsState} {idx : ℕ}
    (hidx : idx < s.blossoms.length) (htop : isTopBlossom n s (n + idx) = true)
    (hlbl : s.label.getD (n + idx) 0 = 2)
    (hzero : (s.blossoms.getD idx defaultBlossom).dual = 0) :
    (findZeroTBlossom n s).isSome = true := by
  cases hres : findZeroTBlossom n s with
  | some _ => rfl
  | none => exact absurd hzero (findZeroTBlossom_none_spec hres idx hidx htop hlbl)

lemma sVertCount_le_n (n : ℕ) (s : EdmondsState) : sVertCount n s ≤ n := by
  simp only [sVertCount_eq]
  exact (List.length_filter_le _ _).trans (by simp)

lemma sVertCount_mono_strict {n : ℕ} {s s' : EdmondsState}
    (hmono : ∀ v < n, s.label.getD (s.top.getD v v) 0 = 1 →
      s'.label.getD (s'.top.getD v v) 0 = 1)
    {w : ℕ} (hw : w < n) (hw0 : s.label.getD (s.top.getD w w) 0 ≠ 1)
    (hw1 : s'.label.getD (s'.top.getD w w) 0 = 1) :
    sVertCount n s + 1 ≤ sVertCount n s' := by
  simp only [sVertCount_eq]
  have hnd1 : ((List.range n).filter fun v => s.label.getD (s.top.getD v v) 0 == 1).Nodup :=
    List.nodup_range.filter _
  have hnd2 : ((List.range n).filter fun v => s'.label.getD (s'.top.getD v v) 0 == 1).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  have hssub :
      ((List.range n).filter fun v => s.label.getD (s.top.getD v v) 0 == 1).toFinset ⊂
      ((List.range n).filter fun v => s'.label.getD (s'.top.getD v v) 0 == 1).toFinset := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨w, ?_, ?_⟩
      · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
        exact ⟨hw, hw1⟩
      · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq, not_and]
        exact fun _ => hw0
    · intro x hx
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hx ⊢
      exact ⟨hx.1, hmono x hx.1 hx.2⟩
  exact Finset.card_lt_card hssub

/-! ### `growStep` Preservation & Progress -/

/-- **Grow Step Preservation**: growing on a tight `S`-`Free` edge `(u, v)` preserves
`EdmondsPhaseInv`, leaves `mate`/`y`/`blossoms`/`top` unchanged, and increases `sVertCount` by
at least `1`. -/
theorem growStep_preserves {n : ℕ} {c : ℕ → ℕ → ℤ}
    (hceven : ∀ u < n, ∀ v < n, Even (c u v))
    {s : EdmondsState} (h : EdmondsPhaseInv n c s)
    {u v : ℕ} (hu : u < n) (hv : v < n)
    (hne : s.top.getD u u ≠ s.top.getD v v)
    (hlu : s.label.getD (s.top.getD u u) 0 = 1)
    (hlv : s.label.getD (s.top.getD v v) 0 = 0)
    (hrc : c u v - s.y.getD u 0 - s.y.getD v 0 = 0) :
    let s' := growStep n s u v
    EdmondsPhaseInv n c s' ∧
    activeBlossomCount s' = activeBlossomCount s ∧
    sVertCount n s + 1 ≤ sVertCount n s' ∧
    s'.blossoms = s.blossoms ∧ s'.y = s.y ∧ s'.mate = s.mate := by
  set bv := s.top.getD v v
  have hbv_top : isTopBlossom n s bv = true := isTopBlossom_eq_true_iff.mpr ⟨v, hv, rfl⟩
  have hbv_act : IsActiveBlossom n s.blossoms bv := (h.base.top_inv.2.1 v hv).1
  have hbv_lt : bv < n + s.blossoms.length := by
    rcases hbv_act with hlt | ⟨_, hlt, _⟩ <;> omega
  obtain ⟨depth, hdepth⟩ := h.forest
  -- Since `bv` has label `0`, `findOutMatchedBase` cannot be `none` (otherwise `bv` has an
  -- unmatched base, contradicting `hdepth bv` which gives a matched base!).
  have hbv_f := hdepth bv hbv_top
  obtain ⟨hte_bv, baseV₀, w₀, hbase0_in, hbase0_mate, hw0_ne, hw0_lbl⟩ := hbv_f.2.1 hlv
  cases hfind : findOutMatchedBase n s bv with
  | none =>
    exfalso
    obtain ⟨base', hbase'_in, hbase'_none⟩ := (findOutMatchedBase_spec h.base hbv_top).2 hfind
    obtain ⟨base, hbase_in, hbase_out, hbase_in_m⟩ := blossom_near_perfect h.base bv hbv_act
    have h1 : base' = base := by
      by_contra hne'
      obtain ⟨_, _, hm⟩ := hbase_in_m base' hbase'_in hne'
      rw [hbase'_none] at hm; cases hm
    have h2 : baseV₀ = base := by
      by_contra hne'
      obtain ⟨z, hz_in, hm⟩ := hbase_in_m baseV₀ hbase0_in hne'
      have hzeq : z = w₀ := Option.some.inj (hm.symm.trans hbase0_mate)
      have hw0_lt : w₀ < n := (h.base.mate_ok.2 baseV₀
        ((active_verts_props h.base bv hbv_act).2.1 baseV₀ hbase0_in) w₀ hbase0_mate).1
      exact hw0_ne (h.base.top_inv.2.2.1 w₀ hw0_lt bv hbv_top (hzeq ▸ hz_in))
    rw [← h1] at h2
    rw [h2, hbase'_none] at hbase0_mate
    cases hbase0_mate
  | some bwPair =>
    rcases bwPair with ⟨baseV, w⟩
    obtain ⟨hbaseV_in, hbaseV_mate, hw_ne_bv⟩ :=
      (findOutMatchedBase_spec h.base hbv_top).1 baseV w hfind
    have hbaseV_lt : baseV < n := (active_verts_props h.base bv hbv_act).2.1 baseV hbaseV_in
    have hw_lt : w < n := (h.base.mate_ok.2 baseV hbaseV_lt w hbaseV_mate).1
    set bw := s.top.getD w w
    have hbw_top : isTopBlossom n s bw = true := isTopBlossom_eq_true_iff.mpr ⟨w, hw_lt, rfl⟩
    have hbw_act : IsActiveBlossom n s.blossoms bw := (h.base.top_inv.2.1 w hw_lt).1
    have hbw_lt : bw < n + s.blossoms.length := by
      rcases hbw_act with hlt | ⟨_, hlt, _⟩ <;> omega
    -- Show `baseV = baseV₀` and hence `w = w₀` and `label[bw] = 0`!
    have hbaseV_eq : baseV = baseV₀ := by
      obtain ⟨base, _, _, hbase_in_m⟩ := blossom_near_perfect h.base bv hbv_act
      have h1 : baseV = base := by
        by_contra hne'
        obtain ⟨z, hz_in, hm⟩ := hbase_in_m baseV hbaseV_in hne'
        have hzeq : z = w := Option.some.inj (hm.symm.trans hbaseV_mate)
        exact hw_ne_bv (h.base.top_inv.2.2.1 w hw_lt bv hbv_top (hzeq ▸ hz_in))
      have h2 : baseV₀ = base := by
        by_contra hne'
        obtain ⟨z, hz_in, hm⟩ := hbase_in_m baseV₀ hbase0_in hne'
        have hzeq : z = w₀ := Option.some.inj (hm.symm.trans hbase0_mate)
        have hw0_lt : w₀ < n := (h.base.mate_ok.2 baseV₀
          ((active_verts_props h.base bv hbv_act).2.1 baseV₀ hbase0_in) w₀ hbase0_mate).1
        exact hw0_ne (h.base.top_inv.2.2.1 w₀ hw0_lt bv hbv_top (hzeq ▸ hz_in))
      exact h1.trans h2.symm
    have hw_eq : w = w₀ := Option.some.inj (hbaseV_mate.symm.trans (hbaseV_eq ▸ hbase0_mate))
    have hlbw0 : s.label.getD bw 0 = 0 := by
      dsimp only [bw]
      rw [hw_eq]
      exact hw0_lbl
    have hne_bu_bw : s.top.getD u u ≠ bw := by
      intro hEq; rw [← hEq, hlu] at hlbw0; omega
    -- Characterize `s' := growStep n s u v`.
    have hs'_eq : growStep n s u v =
        { s with
          label := (s.label.set bv 2).set bw 1
          treeEdge := (s.treeEdge.set bv (some (u, v))).set bw (some (baseV, w)) } := by
      simp only [growStep_eq]
      simp only [bv, hfind, bw]
    rw [hs'_eq]
    dsimp only
    have hlbl_len' : ((s.label.set bv 2).set bw 1).length = n + s.blossoms.length := by
      simp [h.base.lbl_len]
    have hte_len' : ((s.treeEdge.set bv (some (u, v))).set bw (some (baseV, w))).length =
        n + s.blossoms.length := by
      simp [h.base.te_len]
    have hlbl_get : ∀ b, ((s.label.set bv 2).set bw 1).getD b 0 =
        if b = bw then 1 else if b = bv then 2 else s.label.getD b 0 := by
      intro b
      by_cases h1 : b = bw
      · subst h1
        rw [getD_set_eq _ _ _ _ (by rw [List.length_set, h.base.lbl_len]; exact hbw_lt)]
        simp
      · rw [getD_set_ne _ _ _ (Ne.symm h1)]
        by_cases h2 : b = bv
        · subst h2
          rw [getD_set_eq _ _ _ _ (by rw [h.base.lbl_len]; exact hbv_lt)]
          simp [h1]
        · rw [getD_set_ne _ _ _ (Ne.symm h2)]
          simp [h1, h2]
    have hte_get : ∀ b,
        ((s.treeEdge.set bv (some (u, v))).set bw (some (baseV, w))).getD b none =
        if b = bw then some (baseV, w) else if b = bv then some (u, v)
        else s.treeEdge.getD b none := by
      intro b
      by_cases h1 : b = bw
      · subst h1
        rw [getD_set_eq _ _ _ _ (by rw [List.length_set, h.base.te_len]; exact hbw_lt)]
        simp
      · rw [getD_set_ne _ _ _ (Ne.symm h1)]
        by_cases h2 : b = bv
        · subst h2
          rw [getD_set_eq _ _ _ _ (by rw [h.base.te_len]; exact hbv_lt)]
          simp [h1]
        · rw [getD_set_ne _ _ _ (Ne.symm h2)]
          simp [h1, h2]
    have hbase' : EdmondsBaseInv n c
        { s with
          label := (s.label.set bv 2).set bw 1
          treeEdge := (s.treeEdge.set bv (some (u, v))).set bw (some (baseV, w)) } :=
      { mate_ok := h.base.mate_ok
        y_len := h.base.y_len
        lbl_len := hlbl_len'
        te_len := hte_len'
        bloss_valid := h.base.bloss_valid
        top_inv := h.base.top_inv
        dual_feas := h.base.dual_feas
        mate_tight := h.base.mate_tight
        unmatched_y_nonneg := h.base.unmatched_y_nonneg
        unmatched_parity := h.base.unmatched_parity }
    -- Parity of any vertex in `bv` or `bw` equals parity of `u` (which is in `S`).
    have hpar_uv : Even (s.y.getD v 0 - s.y.getD u 0) := by
      obtain ⟨k, hk⟩ := hceven u hu v hv
      exact ⟨k - s.y.getD u 0, by linarith⟩
    have hpar_baseV_w : Even (s.y.getD w 0 - s.y.getD baseV 0) := by
      have hrc_mw := h.base.mate_tight baseV hbaseV_lt w hbaseV_mate
      rw [reducedCost_of_top_ne h.base (by
        have htbase : s.top.getD baseV baseV = bv :=
          h.base.top_inv.2.2.1 baseV hbaseV_lt bv hbv_top hbaseV_in
        rw [htbase]; exact hw_ne_bv.symm)] at hrc_mw
      obtain ⟨k, hk⟩ := hceven baseV hbaseV_lt w hw_lt
      exact ⟨k - s.y.getD baseV 0, by linarith⟩
    have hpar_to_u : ∀ x < n,
        (((s.label.set bv 2).set bw 1).getD (s.top.getD x x) 0 = 1 ∨
         ((s.label.set bv 2).set bw 1).getD (s.top.getD x x) 0 = 2) →
        Even (s.y.getD x 0 - s.y.getD u 0) := by
      intro x hx hlx
      rw [hlbl_get] at hlx
      by_cases h1 : s.top.getD x x = bw
      · have hxw : Even (s.y.getD x 0 - s.y.getD w 0) :=
          active_blossom_same_parity hceven h.base bw hbw_act x
            (h1 ▸ (h.base.top_inv.2.1 x hx).2) w (h.base.top_inv.2.1 w hw_lt).2
        have hbv_p : Even (s.y.getD baseV 0 - s.y.getD v 0) :=
          active_blossom_same_parity hceven h.base bv hbv_act baseV hbaseV_in
            v (h.base.top_inv.2.1 v hv).2
        obtain ⟨a1, ha1⟩ := hxw
        obtain ⟨a2, ha2⟩ := hpar_baseV_w
        obtain ⟨a3, ha3⟩ := hbv_p
        obtain ⟨a4, ha4⟩ := hpar_uv
        exact ⟨a1 + a2 + a3 + a4, by linarith⟩
      · by_cases h2 : s.top.getD x x = bv
        · have hxv : Even (s.y.getD x 0 - s.y.getD v 0) :=
            active_blossom_same_parity hceven h.base bv hbv_act x
              (h2 ▸ (h.base.top_inv.2.1 x hx).2) v (h.base.top_inv.2.1 v hv).2
          obtain ⟨a1, ha1⟩ := hxv
          obtain ⟨a2, ha2⟩ := hpar_uv
          exact ⟨a1 + a2, by linarith⟩
        · simp only [h1, h2, ↓reduceIte] at hlx
          exact h.st_parity x hx u hu hlx (Or.inl hlu)
    -- New depth function: `depth' bv = depth (top u) + 1`, `depth' bw = depth (top u) + 2`.
    let depth' : ℕ → ℕ := fun b =>
      if b = bw then depth (s.top.getD u u) + 2
      else if b = bv then depth (s.top.getD u u) + 1
      else depth b
    refine ⟨⟨hbase', h.not_aug, ?_, ⟨depth', ?_⟩⟩, rfl, ?_, rfl, rfl, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ hl₁ hl₂
      obtain ⟨a₁, ha₁⟩ := hpar_to_u x₁ hx₁ hl₁
      obtain ⟨a₂, ha₂⟩ := hpar_to_u x₂ hx₂ hl₂
      exact ⟨a₁ - a₂, by linarith⟩
    · intro b htop
      have htop_s : isTopBlossom n s b = true := htop
      have hbf := hdepth b htop_s
      dsimp only
      rw [hlbl_get b]
      by_cases h1 : b = bw
      · subst h1
        simp only [↓reduceIte]
        refine ⟨by simp, fun h0 => by omega, fun _ => Or.inr ?_, fun h2 => by omega⟩
        refine ⟨baseV, w, ?_, hbaseV_lt, (h.base.top_inv.2.1 w hw_lt).2, ?_, ?_, ?_, hbaseV_mate⟩
        · rw [hte_get bw]; simp
        · have htb := h.base.top_inv.2.2.1 baseV hbaseV_lt bv hbv_top hbaseV_in
          rw [htb]; exact hw_ne_bv.symm
        · have htb := h.base.top_inv.2.2.1 baseV hbaseV_lt bv hbv_top hbaseV_in
          rw [htb, hlbl_get bv]; simp [hw_ne_bv.symm]
        · have htb := h.base.top_inv.2.2.1 baseV hbaseV_lt bv hbv_top hbaseV_in
          rw [htb]
          dsimp only [depth']
          simp [hw_ne_bv.symm]
      · by_cases h2 : b = bv
        · subst h2
          simp only [h1, ↓reduceIte]
          refine ⟨by simp, fun h0 => by omega, fun h1' => by omega, fun _ => ⟨?_, ?_⟩⟩
          · refine ⟨u, v, ?_, hu, (h.base.top_inv.2.1 v hv).2, hne, ?_, ?_, ?_⟩
            · rw [hte_get bv]; simp only [h1, ↓reduceIte]
            · rw [hlbl_get]; simp only [hne_bu_bw, hne, ↓reduceIte, hlu]
            · dsimp only [depth']
              simp only [hne_bu_bw, hne, h1, ↓reduceIte]
              omega
            · rw [reducedCost_of_top_ne h.base hne]; exact hrc
          · refine ⟨baseV, w, hbaseV_in, hbaseV_mate, hw_ne_bv, ?_, ?_⟩
            · rw [hlbl_get bw]; simp only [↓reduceIte]
            · rw [hte_get bw]; simp only [↓reduceIte]
        · simp only [h1, h2, ↓reduceIte]
          refine ⟨hbf.1, ?_, ?_, ?_⟩
          · intro hl0
            obtain ⟨hte0, x, z, hxin, hxm, hzne, hzl0⟩ := hbf.2.1 hl0
            have hte0' : ((s.treeEdge.set bv (some (u, v))).set bw (some (baseV, w))).getD b
                none = none := by rw [hte_get b]; simp only [h1, h2, ↓reduceIte, hte0]
            have hz_ne_bv : s.top.getD z z ≠ bv := by
              intro hEq
              have hz_lt := (h.base.mate_ok.2 x
                ((active_verts_props h.base b
                  (by obtain ⟨v₀, hv₀n, hv₀b⟩ := isTopBlossom_eq_true_iff.mp htop_s
                      exact hv₀b ▸ (h.base.top_inv.2.1 v₀ hv₀n).1)).2.1 x hxin) z hxm).1
              have hz_in : z ∈ vertsOf n s.blossoms bv := hEq ▸ (h.base.top_inv.2.1 z hz_lt).2
              -- `z ∈ bv` is matched outside `bv` (to `x ∈ b`), so `z = baseV` and `x = w`,
              -- contradicting `b ≠ bw`!
              obtain ⟨base, _, _, hbase_in_m⟩ := blossom_near_perfect h.base bv hbv_act
              have hzb : z = base := by
                by_contra hne'
                obtain ⟨q, hqin, hmz⟩ := hbase_in_m z hz_in hne'
                have hzx := (h.base.mate_ok.2 x
                  ((active_verts_props h.base b
                    (by obtain ⟨v₀, hv₀n, hv₀b⟩ := isTopBlossom_eq_true_iff.mp htop_s
                        exact hv₀b ▸ (h.base.top_inv.2.1 v₀ hv₀n).1)).2.1 x hxin) z hxm).2.2
                have hqx : q = x := Option.some.inj (hmz.symm.trans hzx)
                have hxn := (active_verts_props h.base b
                  (by obtain ⟨v₀, hv₀n, hv₀b⟩ := isTopBlossom_eq_true_iff.mp htop_s
                      exact hv₀b ▸ (h.base.top_inv.2.1 v₀ hv₀n).1)).2.1 x hxin
                have hxb := h.base.top_inv.2.2.1 x hxn b htop_s hxin
                have hxbv := h.base.top_inv.2.2.1 x hxn bv hbv_top (hqx ▸ hqin)
                exact h2 (hxb.symm.trans hxbv)
              have hbb : baseV = base := by
                by_contra hne'
                obtain ⟨q, hqin, hmb⟩ := hbase_in_m baseV hbaseV_in hne'
                have hqw : q = w := Option.some.inj (hmb.symm.trans hbaseV_mate)
                exact hw_ne_bv (h.base.top_inv.2.2.1 w hw_lt bv hbv_top (hqw ▸ hqin))
              have hzbV : z = baseV := hzb.trans hbb.symm
              have hzx := (h.base.mate_ok.2 x
                ((active_verts_props h.base b
                  (by obtain ⟨v₀, hv₀n, hv₀b⟩ := isTopBlossom_eq_true_iff.mp htop_s
                      exact hv₀b ▸ (h.base.top_inv.2.1 v₀ hv₀n).1)).2.1 x hxin) z hxm).2.2
              have hxw : x = w := Option.some.inj (hzx.symm.trans (hzbV ▸ hbaseV_mate))
              have hxn := (active_verts_props h.base b
                (by obtain ⟨v₀, hv₀n, hv₀b⟩ := isTopBlossom_eq_true_iff.mp htop_s
                    exact hv₀b ▸ (h.base.top_inv.2.1 v₀ hv₀n).1)).2.1 x hxin
              have hxb := h.base.top_inv.2.2.1 x hxn b htop_s hxin
              exact h1 (hxb.symm.trans (hxw ▸ rfl))
            have hz_ne_bw : s.top.getD z z ≠ bw := by
              intro hEq
              -- Same argument: `z ∈ bw` matched outside `bw` to `x ∈ b` forces `z = w` and
              -- `x = baseV`, contradicting `b ≠ bv`.
              have hxn := (active_verts_props h.base b
                (by obtain ⟨v₀, hv₀n, hv₀b⟩ := isTopBlossom_eq_true_iff.mp htop_s
                    exact hv₀b ▸ (h.base.top_inv.2.1 v₀ hv₀n).1)).2.1 x hxin
              have hz_lt := (h.base.mate_ok.2 x hxn z hxm).1
              have hz_in : z ∈ vertsOf n s.blossoms bw :=
                hEq ▸ (h.base.top_inv.2.1 z hz_lt).2
              have hzx := (h.base.mate_ok.2 x hxn z hxm).2.2
              have hw_mate := (h.base.mate_ok.2 baseV hbaseV_lt w hbaseV_mate).2.2
              obtain ⟨base, _, _, hbase_in_m⟩ := blossom_near_perfect h.base bw hbw_act
              have hzb : z = base := by
                by_contra hne'
                obtain ⟨q, hqin, hmz⟩ := hbase_in_m z hz_in hne'
                have hqx : q = x := Option.some.inj (hmz.symm.trans hzx)
                have hxb := h.base.top_inv.2.2.1 x hxn b htop_s hxin
                have hxbw := h.base.top_inv.2.2.1 x hxn bw hbw_top (hqx ▸ hqin)
                exact h1 (hxb.symm.trans hxbw)
              have hwb : w = base := by
                by_contra hne'
                obtain ⟨q, hqin, hmw⟩ := hbase_in_m w (h.base.top_inv.2.1 w hw_lt).2 hne'
                have hqb : q = baseV := Option.some.inj (hmw.symm.trans hw_mate)
                have htb := h.base.top_inv.2.2.1 baseV hbaseV_lt bv hbv_top hbaseV_in
                have htbw := h.base.top_inv.2.2.1 baseV hbaseV_lt bw hbw_top (hqb ▸ hqin)
                exact hw_ne_bv (htbw.symm.trans htb)
              have hzw : z = w := hzb.trans hwb.symm
              have hxbV : x = baseV := Option.some.inj (hzx.symm.trans (hzw ▸ hw_mate))
              have hxb := h.base.top_inv.2.2.1 x hxn b htop_s hxin
              have htb := h.base.top_inv.2.2.1 baseV hbaseV_lt bv hbv_top hbaseV_in
              exact h2 (hxb.symm.trans (hxbV ▸ htb))
            refine ⟨hte0', x, z, hxin, hxm, hzne, ?_⟩
            rw [hlbl_get]; simp only [hz_ne_bw, hz_ne_bv, ↓reduceIte, hzl0]
          · intro hl1
            rcases hbf.2.2.1 hl1 with ⟨hte0, base, hbin, hbm⟩ |
                ⟨p, q, hte, hp, hq, hpne, hpl2, hdp, hpm⟩
            · exact Or.inl ⟨by rw [hte_get b]; simp only [h1, h2, ↓reduceIte, hte0],
                base, hbin, hbm⟩
            · have hp_ne_bw : s.top.getD p p ≠ bw := by
                intro hEq; rw [hEq] at hpl2; omega
              have hp_ne_bv : s.top.getD p p ≠ bv := by
                intro hEq; rw [hEq] at hpl2; omega
              refine Or.inr ⟨p, q, by rw [hte_get b]; simp only [h1, h2, ↓reduceIte, hte],
                hp, hq, hpne, ?_, ?_, hpm⟩
              · rw [hlbl_get]; simp only [hp_ne_bw, hp_ne_bv, ↓reduceIte, hpl2]
              · dsimp only [depth']; simp only [hp_ne_bw, hp_ne_bv, h1, h2, ↓reduceIte, hdp]
          · intro hl2
            obtain ⟨⟨p, q, hte, hp, hq, hpne, hpl1, hdp, hrcpq⟩,
                ⟨x, z, hxin, hxm, hzne, hzl1, htez⟩⟩ := hbf.2.2.2 hl2
            have hp_ne_bw : s.top.getD p p ≠ bw := by
              intro hEq; rw [hEq] at hpl1; omega
            have hp_ne_bv : s.top.getD p p ≠ bv := by
              intro hEq; rw [hEq] at hpl1; omega
            have hz_ne_bw : s.top.getD z z ≠ bw := by
              intro hEq; rw [hEq] at hzl1; omega
            have hz_ne_bv : s.top.getD z z ≠ bv := by
              intro hEq; rw [hEq] at hzl1; omega
            refine ⟨⟨p, q, by rw [hte_get b]; simp only [h1, h2, ↓reduceIte, hte],
                hp, hq, hpne, ?_, ?_, hrcpq⟩,
              ⟨x, z, hxin, hxm, hzne, ?_, ?_⟩⟩
            · rw [hlbl_get]; simp only [hp_ne_bw, hp_ne_bv, ↓reduceIte, hpl1]
            · dsimp only [depth']; simp only [hp_ne_bw, hp_ne_bv, h1, h2, ↓reduceIte, hdp]
            · rw [hlbl_get]; simp only [hz_ne_bw, hz_ne_bv, ↓reduceIte, hzl1]
            · rw [hte_get]; simp only [hz_ne_bw, hz_ne_bv, ↓reduceIte, htez]
    · refine sVertCount_mono_strict ?_ hw_lt (by rw [hlbw0]; omega)
        (by rw [hlbl_get bw]; simp only [↓reduceIte])
      intro x hx hlx
      rw [hlbl_get]
      by_cases h1 : s.top.getD x x = bw
      · simp only [h1, ↓reduceIte]
      · have h2 : s.top.getD x x ≠ bv := by intro hEq; rw [hEq] at hlx; omega
        simp only [h1, h2, ↓reduceIte, hlx]


/-! ### `pathToRoot`, `treeRoot`, and Unique Child of `T`-Blossoms -/

/-- Every top-level `T`-blossom has at most one child in the alternating forest (its unique
matched `S`-blossom). -/
theorem unique_tBlossom_child {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsPhaseInv n c s) {bT c₁ c₂ : ℕ}
    (hT_top : isTopBlossom n s bT = true) (hT_lbl : s.label.getD bT 0 = 2)
    (hc1_top : isTopBlossom n s c₁ = true) (hc2_top : isTopBlossom n s c₂ = true)
    {p₁ q₁ p₂ q₂ : ℕ}
    (he1 : s.treeEdge.getD c₁ none = some (p₁, q₁)) (hp1 : s.top.getD p₁ p₁ = bT)
    (he2 : s.treeEdge.getD c₂ none = some (p₂, q₂)) (hp2 : s.top.getD p₂ p₂ = bT) :
    c₁ = c₂ := by
  obtain ⟨depth, hdepth⟩ := h.forest
  have hbase_eq : ∀ c' p q, isTopBlossom n s c' = true →
      s.treeEdge.getD c' none = some (p, q) → s.top.getD p p = bT →
      p ∈ vertsOf n s.blossoms bT ∧ q ∈ vertsOf n s.blossoms c' ∧ s.mate.getD p none = some q ∧
        s.top.getD q q = c' := by
    intro c' p q hctop hte hp
    have hfc := hdepth c' hctop
    rcases hfc.1 with hl0 | hl1 | hl2
    · rw [(hfc.2.1 hl0).1] at hte; cases hte
    · rcases hfc.2.2.1 hl1 with ⟨hnone, _⟩ | ⟨p', q', hte', hp'lt, hq'in, _, _, _, hpm⟩
      · rw [hnone] at hte; cases hte
      · rw [hte] at hte'
        simp only [Option.some.injEq, Prod.mk.injEq] at hte'
        rcases hte' with ⟨rfl, rfl⟩
        have hqlt := (h.base.mate_ok.2 p hp'lt q hpm).1
        exact ⟨hp ▸ (h.base.top_inv.2.1 p hp'lt).2, hq'in, hpm,
          h.base.top_inv.2.2.1 q hqlt c' hctop hq'in⟩
    · obtain ⟨⟨p', q', hte', _, _, _, hpl1, _, _⟩, _⟩ := hfc.2.2.2 hl2
      rw [hte] at hte'
      simp only [Option.some.injEq, Prod.mk.injEq] at hte'
      rcases hte' with ⟨rfl, rfl⟩
      rw [hp, hT_lbl] at hpl1; omega
  obtain ⟨hp1_in, _, hm1, hq1_top⟩ := hbase_eq c₁ p₁ q₁ hc1_top he1 hp1
  obtain ⟨hp2_in, _, hm2, hq2_top⟩ := hbase_eq c₂ p₂ q₂ hc2_top he2 hp2
  obtain ⟨v₀, hv₀n, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp hT_top
  have hT_act := hv₀eq ▸ (h.base.top_inv.2.1 v₀ hv₀n).1
  obtain ⟨base, _, _, hbase_in⟩ := blossom_near_perfect h.base bT hT_act
  have hne1 : c₁ ≠ bT := by
    intro hEq
    have hfc := hdepth c₁ hc1_top
    rcases hfc.1 with hl0 | hl1 | hl2
    · rw [(hfc.2.1 hl0).1] at he1; cases he1
    · rcases hfc.2.2.1 hl1 with ⟨hnone, _⟩ | ⟨p', q', hte', _, _, hpne, _, _, _⟩
      · rw [hnone] at he1; cases he1
      · rw [he1] at hte'
        simp only [Option.some.injEq, Prod.mk.injEq] at hte'
        rcases hte' with ⟨rfl, rfl⟩
        exact hpne (hp1.trans hEq.symm)
    · obtain ⟨⟨p', q', hte', _, _, _, hpl1, _, _⟩, _⟩ := hfc.2.2.2 hl2
      rw [he1] at hte'
      simp only [Option.some.injEq, Prod.mk.injEq] at hte'
      rcases hte' with ⟨rfl, rfl⟩
      rw [hp1, hT_lbl] at hpl1; omega
  have hne2 : c₂ ≠ bT := by
    intro hEq
    have hfc := hdepth c₂ hc2_top
    rcases hfc.1 with hl0 | hl1 | hl2
    · rw [(hfc.2.1 hl0).1] at he2; cases he2
    · rcases hfc.2.2.1 hl1 with ⟨hnone, _⟩ | ⟨p', q', hte', _, _, hpne, _, _, _⟩
      · rw [hnone] at he2; cases he2
      · rw [he2] at hte'
        simp only [Option.some.injEq, Prod.mk.injEq] at hte'
        rcases hte' with ⟨rfl, rfl⟩
        exact hpne (hp2.trans hEq.symm)
    · obtain ⟨⟨p', q', hte', _, _, _, hpl1, _, _⟩, _⟩ := hfc.2.2.2 hl2
      rw [he2] at hte'
      simp only [Option.some.injEq, Prod.mk.injEq] at hte'
      rcases hte' with ⟨rfl, rfl⟩
      rw [hp2, hT_lbl] at hpl1; omega
  have hp1_base : p₁ = base := by
    by_contra hne'
    obtain ⟨z, hzin, hm⟩ := hbase_in p₁ hp1_in hne'
    have hzq : z = q₁ := Option.some.inj (hm.symm.trans hm1)
    have hp1_lt := (active_verts_props h.base bT hT_act).2.1 p₁ hp1_in
    have hq1_lt := (h.base.mate_ok.2 p₁ hp1_lt q₁ hm1).1
    exact hne1 (hq1_top.symm.trans (h.base.top_inv.2.2.1 q₁ hq1_lt bT hT_top (hzq ▸ hzin)))
  have hp2_base : p₂ = base := by
    by_contra hne'
    obtain ⟨z, hzin, hm⟩ := hbase_in p₂ hp2_in hne'
    have hzq : z = q₂ := Option.some.inj (hm.symm.trans hm2)
    have hp2_lt := (active_verts_props h.base bT hT_act).2.1 p₂ hp2_in
    have hq2_lt := (h.base.mate_ok.2 p₂ hp2_lt q₂ hm2).1
    exact hne2 (hq2_top.symm.trans (h.base.top_inv.2.2.1 q₂ hq2_lt bT hT_top (hzq ▸ hzin)))
  have hp12 : p₁ = p₂ := hp1_base.trans hp2_base.symm
  have hq12 : q₁ = q₂ := Option.some.inj (hm1.symm.trans (hp12 ▸ hm2))
  exact hq1_top.symm.trans (hq12 ▸ hq2_top)

private lemma getLastD_singleton {α : Type*} (a b : α) : [a].getLastD b = a := rfl

private lemma getLastD_cons_ne {α : Type*} (a : α) (l : List α) (hl : l ≠ []) (d₁ d₂ : α) :
    (a :: l).getLastD d₁ = l.getLastD d₂ := by
  induction l generalizing a with
  | nil => exact absurd rfl hl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y rest' =>
      simp only [List.getLastD_cons]

private lemma getLastD_eq_getLast {α : Type*} (l : List α) (hl : l ≠ []) (d : α) :
    l.getLastD d = l.getLast hl := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      rw [getLastD_cons_ne a (b :: rest') (by simp) d d, ih (by simp)]
      rfl

/-- Helper: any strictly depth-descending walk of top-level blossoms has length at most `n`
(since distinct top-level blossoms have distinct witness vertices in `0, …, n - 1`). -/
private lemma pathToRootAux_reaches_root {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (_h : EdmondsPhaseInv n c s) :
    ∀ {depth : ℕ → ℕ},
      (∀ b, isTopBlossom n s b = true →
        let lb := s.label.getD b 0
        (lb = 0 ∨ lb = 1 ∨ lb = 2) ∧
        (lb = 0 → s.treeEdge.getD b none = none ∧
          ∃ x w, x ∈ vertsOf n s.blossoms b ∧ s.mate.getD x none = some w ∧
            s.top.getD w w ≠ b ∧ s.label.getD (s.top.getD w w) 0 = 0) ∧
        (lb = 1 →
          (s.treeEdge.getD b none = none ∧
            ∃ base ∈ vertsOf n s.blossoms b, s.mate.getD base none = none) ∨
          (∃ p q, s.treeEdge.getD b none = some (p, q) ∧
            p < n ∧ q ∈ vertsOf n s.blossoms b ∧
            s.top.getD p p ≠ b ∧ s.label.getD (s.top.getD p p) 0 = 2 ∧
            depth (s.top.getD p p) < depth b ∧
            s.mate.getD p none = some q)) ∧
        (lb = 2 →
          (∃ p q, s.treeEdge.getD b none = some (p, q) ∧
            p < n ∧ q ∈ vertsOf n s.blossoms b ∧
            s.top.getD p p ≠ b ∧ s.label.getD (s.top.getD p p) 0 = 1 ∧
            depth (s.top.getD p p) < depth b ∧
            reducedCost c s.y s.blossoms p q = 0) ∧
          (∃ x w, x ∈ vertsOf n s.blossoms b ∧ s.mate.getD x none = some w ∧
            s.top.getD w w ≠ b ∧ s.label.getD (s.top.getD w w) 0 = 1 ∧
            s.treeEdge.getD (s.top.getD w w) none = some (x, w)))) →
      ∀ fuel b, isTopBlossom n s b = true →
        (s.label.getD b 0 = 1 ∨ s.label.getD b 0 = 2) →
        let L := pathToRootAux s.top s.treeEdge fuel b
        L.head? = some b ∧
        L.Nodup ∧
        (∀ x ∈ L, isTopBlossom n s x = true ∧ (s.label.getD x 0 = 1 ∨ s.label.getD x 0 = 2)) ∧
        (∀ x ∈ L, depth x ≤ depth b) ∧
        (∀ k, k + 1 < L.length →
          ∃ p q, s.treeEdge.getD (L.getD k 0) none = some (p, q) ∧
            p < n ∧ q ∈ vertsOf n s.blossoms (L.getD k 0) ∧
            s.top.getD p p = L.getD (k + 1) 0 ∧
            s.label.getD (L.getD k 0) 0 + s.label.getD (L.getD (k + 1) 0) 0 = 3 ∧
            depth (L.getD (k + 1) 0) < depth (L.getD k 0)) ∧
        (s.treeEdge.getD (L.getLastD b) none = none ∨ L.length = fuel + 1) := by
  intro depth hdepth fuel
  induction fuel with
  | zero =>
    intro b htop hlb
    simp only [pathToRootAux_zero, List.head?_cons, List.mem_singleton, List.length_singleton,
      getLastD_singleton]
    refine ⟨trivial, List.nodup_singleton b, fun x hx => by subst hx; exact ⟨htop, hlb⟩,
      fun x hx => by subst hx; exact le_rfl, fun k hk => by omega, Or.inr trivial⟩
  | succ fuel ih =>
    intro b htop hlb
    rw [pathToRootAux_succ]
    cases hte : s.treeEdge.getD b none with
    | none =>
      simp only [List.head?_cons, List.mem_singleton, List.length_singleton, getLastD_singleton]
      refine ⟨trivial, List.nodup_singleton b, fun x hx => by subst hx; exact ⟨htop, hlb⟩,
        fun x hx => by subst hx; exact le_rfl, fun k hk => by omega, Or.inl hte⟩
    | some pq =>
      rcases pq with ⟨p, q⟩
      have hbf := hdepth b htop
      have hstep : p < n ∧ q ∈ vertsOf n s.blossoms b ∧
          s.top.getD p p ≠ b ∧
          s.label.getD b 0 + s.label.getD (s.top.getD p p) 0 = 3 ∧
          (s.label.getD (s.top.getD p p) 0 = 1 ∨ s.label.getD (s.top.getD p p) 0 = 2) ∧
          depth (s.top.getD p p) < depth b := by
        rcases hlb with h1 | h2
        · rcases hbf.2.2.1 h1 with ⟨hn, _⟩ | ⟨p', q', hte', hpn, hqin, hpne, hpl2, hdp, _⟩
          · rw [hn] at hte; cases hte
          · rw [hte] at hte'
            simp only [Option.some.injEq, Prod.mk.injEq] at hte'
            rcases hte' with ⟨rfl, rfl⟩
            exact ⟨hpn, hqin, hpne, by omega, Or.inr hpl2, hdp⟩
        · obtain ⟨⟨p', q', hte', hpn, hqin, hpne, hpl1, hdp, _⟩, _⟩ := hbf.2.2.2 h2
          rw [hte] at hte'
          simp only [Option.some.injEq, Prod.mk.injEq] at hte'
          rcases hte' with ⟨rfl, rfl⟩
          exact ⟨hpn, hqin, hpne, by omega, Or.inl hpl1, hdp⟩
      set bp := s.top.getD p p
      have hbp_top : isTopBlossom n s bp = true := isTopBlossom_eq_true_iff.mpr ⟨p, hstep.1, rfl⟩
      obtain ⟨hhd, hnd, hall, hdle, hlinks, hend⟩ := ih bp hbp_top hstep.2.2.2.2.1
      have htail_ne : pathToRootAux s.top s.treeEdge fuel bp ≠ [] := by
        intro hnil; rw [hnil] at hhd; cases hhd
      have hb_not_mem : b ∉ pathToRootAux s.top s.treeEdge fuel bp := fun hmem => by
        have := hdle b hmem
        omega
      refine ⟨rfl, List.nodup_cons.mpr ⟨hb_not_mem, hnd⟩, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact ⟨htop, hlb⟩
        · exact hall x hxt
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact le_rfl
        · exact (hdle x hxt).trans (Nat.le_of_lt hstep.2.2.2.2.2)
      · intro k hk
        cases k with
        | zero =>
          have h0 : (b :: pathToRootAux s.top s.treeEdge fuel bp).getD 0 0 = b := rfl
          have h1 : (b :: pathToRootAux s.top s.treeEdge fuel bp).getD 1 0 = bp := by
            cases htail_eq : pathToRootAux s.top s.treeEdge fuel bp with
            | nil => exact absurd htail_eq htail_ne
            | cons a rest =>
              rw [htail_eq] at hhd
              simp only [List.head?_cons, Option.some.injEq] at hhd
              subst hhd; rfl
          rw [h0, h1]
          exact ⟨p, q, hte, hstep.1, hstep.2.1, rfl, hstep.2.2.2.1, hstep.2.2.2.2.2⟩
        | succ k' =>
          simp only [List.length_cons] at hk
          exact hlinks k' (Nat.lt_of_succ_lt_succ hk)
      · rw [getLastD_cons_ne b _ htail_ne b bp]
        rcases hend with hroot | hlen
        · exact Or.inl hroot
        · exact Or.inr (by rw [List.length_cons, hlen])

/-- Full specification of `pathToRoot n s b` for any top-level `S`- or `T`-blossom `b`. -/
theorem pathToRoot_spec {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsPhaseInv n c s) {b : ℕ}
    (htop : isTopBlossom n s b = true)
    (hlb : s.label.getD b 0 = 1 ∨ s.label.getD b 0 = 2) :
    let L := pathToRoot n s b
    L.head? = some b ∧
    L.Nodup ∧
    (∀ x ∈ L, isTopBlossom n s x = true ∧ (s.label.getD x 0 = 1 ∨ s.label.getD x 0 = 2)) ∧
    (∀ k, k + 1 < L.length →
      ∃ p q, s.treeEdge.getD (L.getD k 0) none = some (p, q) ∧
        p < n ∧ q ∈ vertsOf n s.blossoms (L.getD k 0) ∧
        s.top.getD p p = L.getD (k + 1) 0 ∧
        s.label.getD (L.getD k 0) 0 + s.label.getD (L.getD (k + 1) 0) 0 = 3) ∧
    s.treeEdge.getD (treeRoot n s b) none = none ∧
    isTopBlossom n s (treeRoot n s b) = true ∧
    s.label.getD (treeRoot n s b) 0 = 1 ∧
    (s.label.getD b 0 = 1 →
      Odd L.length ∧
      ∀ k < L.length, s.label.getD (L.getD k 0) 0 = if k % 2 = 0 then 1 else 2) := by
  obtain ⟨depth, hdepth⟩ := h.forest
  obtain ⟨hhd, hnd, hall, _, hlinks, hend⟩ := pathToRootAux_reaches_root h hdepth n b htop hlb
  have hlen_le_n : (pathToRoot n s b).length ≤ n := by
    have hsub : (pathToRoot n s b).toFinset ⊆
        ((List.range n).map fun v => s.top.getD v v).toFinset := by
      intro x hx
      have hxt := (hall x (List.mem_toFinset.mp hx)).1
      obtain ⟨v, hv, hvx⟩ := isTopBlossom_eq_true_iff.mp hxt
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, hvx⟩)
    calc (pathToRoot n s b).length = (pathToRoot n s b).toFinset.card :=
          (List.toFinset_card_of_nodup hnd).symm
      _ ≤ ((List.range n).map fun v => s.top.getD v v).toFinset.card := Finset.card_le_card hsub
      _ ≤ ((List.range n).map fun v => s.top.getD v v).length := List.toFinset_card_le _
      _ = n := by simp
  have hroot_none : s.treeEdge.getD (treeRoot n s b) none = none := by
    rcases hend with h0 | h1
    · exact h0
    · change (pathToRoot n s b).length = n + 1 at h1
      omega
  have hL_ne : pathToRoot n s b ≠ [] := by
    intro hnil; change (pathToRoot n s b).head? = some b at hhd; rw [hnil] at hhd; cases hhd
  have hroot_mem : treeRoot n s b ∈ pathToRoot n s b := by
    simp only [treeRoot_eq]
    rw [getLastD_eq_getLast _ hL_ne]
    exact List.getLast_mem hL_ne
  have hroot_top : isTopBlossom n s (treeRoot n s b) = true := (hall _ hroot_mem).1
  have hroot_lbl : s.label.getD (treeRoot n s b) 0 = 1 := by
    rcases (hall _ hroot_mem).2 with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨⟨_, _, hte, _, _, _, _, _, _⟩, _⟩ := (hdepth _ hroot_top).2.2.2 h2
      rw [hroot_none] at hte; cases hte
  refine ⟨hhd, hnd, hall, fun k hk => ?_, hroot_none, hroot_top, hroot_lbl, ?_⟩
  · obtain ⟨p, q, h1, h2, h3, h4, h5, _⟩ := hlinks k hk
    exact ⟨p, q, h1, h2, h3, h4, h5⟩
  · intro hb1
    have hL0 : (pathToRoot n s b).getD 0 0 = b := by
      cases hL : pathToRoot n s b with
      | nil => exact absurd hL hL_ne
      | cons a rest =>
        change (pathToRoot n s b).head? = some b at hhd
        rw [hL] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd; rfl
    have halt : ∀ k < (pathToRoot n s b).length,
        s.label.getD ((pathToRoot n s b).getD k 0) 0 = if k % 2 = 0 then 1 else 2 := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hL0]
        simpa using hb1
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        obtain ⟨_, _, _, _, _, _, hsum, _⟩ := hlinks k hk
        change s.label.getD ((pathToRoot n s b).getD k 0) 0 +
          s.label.getD ((pathToRoot n s b).getD (k + 1) 0) 0 = 3 at hsum
        by_cases hev : k % 2 = 0
        · simp only [hev, ↓reduceIte] at hprev
          have hodd : (k + 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte]; omega
        · simp only [hev, ↓reduceIte] at hprev
          have hev1 : (k + 1) % 2 = 0 := by omega
          simp only [hev1, ↓reduceIte]; omega
    refine ⟨?_, halt⟩
    have hpos : 0 < (pathToRoot n s b).length := List.length_pos_iff.mpr hL_ne
    have hlast_idx :
        (pathToRoot n s b).getD ((pathToRoot n s b).length - 1) 0 = treeRoot n s b := by
      simp only [treeRoot_eq]
      rw [getLastD_eq_getLast _ hL_ne, getD_eq_getElem_of_lt _ _ _ (by omega)]
      exact (List.getLast_eq_getElem hL_ne).symm
    have hlast_lbl := halt ((pathToRoot n s b).length - 1) (by omega)
    rw [hlast_idx, hroot_lbl] at hlast_lbl
    by_cases hev : ((pathToRoot n s b).length - 1) % 2 = 0
    · exact ⟨((pathToRoot n s b).length - 1) / 2, by omega⟩
    · simp only [hev, ↓reduceIte] at hlast_lbl; omega

/-- Any suffix of `pathToRoot n s b` starting at `x ∈ pathToRoot n s b` equals `pathToRoot n s x`,
so every node on `pathToRoot n s b` has the same `treeRoot`. -/
theorem treeRoot_eq_of_mem_pathToRoot {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsPhaseInv n c s) {b x : ℕ}
    (htop : isTopBlossom n s b = true)
    (hlb : s.label.getD b 0 = 1 ∨ s.label.getD b 0 = 2)
    (hx : x ∈ pathToRoot n s b) :
    treeRoot n s x = treeRoot n s b := by
  have hspec := pathToRoot_spec h htop hlb
  obtain ⟨k₀, hk₀, rfl⟩ := List.getElem_of_mem hx
  have hstep_root : ∀ a b', isTopBlossom n s a = true →
      (s.label.getD a 0 = 1 ∨ s.label.getD a 0 = 2) →
      (∃ p q, s.treeEdge.getD a none = some (p, q) ∧ s.top.getD p p = b') →
      isTopBlossom n s b' = true → (s.label.getD b' 0 = 1 ∨ s.label.getD b' 0 = 2) →
      treeRoot n s a = treeRoot n s b' := by
    intro a b' hat hla ⟨p, q, hte, hp⟩ hbt hlb'
    obtain ⟨depth, hdepth⟩ := h.forest
    have haux_eq : ∀ f₁ f₂ y, isTopBlossom n s y = true →
        (s.label.getD y 0 = 1 ∨ s.label.getD y 0 = 2) →
        s.treeEdge.getD ((pathToRootAux s.top s.treeEdge f₁ y).getLastD y) none = none →
        f₁ ≤ f₂ →
        pathToRootAux s.top s.treeEdge f₁ y = pathToRootAux s.top s.treeEdge f₂ y := by
      intro f₁
      induction f₁ with
      | zero =>
        intro f₂ y _ _ hr _
        simp only [pathToRootAux_zero, getLastD_singleton] at hr ⊢
        cases f₂ with
        | zero => rfl
        | succ f₂' => simp only [pathToRootAux_succ, hr]
      | succ f₁ ih =>
        intro f₂ y hyt hly hr hle
        cases f₂ with
        | zero => omega
        | succ f₂' =>
          simp only [pathToRootAux_succ] at hr ⊢
          cases htey : s.treeEdge.getD y none with
          | none => rfl
          | some pq =>
            rcases pq with ⟨p', q'⟩
            have hyf := hdepth y hyt
            have hnext : isTopBlossom n s (s.top.getD p' p') = true ∧
                (s.label.getD (s.top.getD p' p') 0 = 1 ∨
                 s.label.getD (s.top.getD p' p') 0 = 2) := by
              rcases hly with h1 | h2
              · rcases hyf.2.2.1 h1 with ⟨hn, _⟩ | ⟨p'', q'', hte'', hpn, _, _, hpl2, _, _⟩
                · rw [hn] at htey; cases htey
                · rw [htey] at hte''
                  simp only [Option.some.injEq, Prod.mk.injEq] at hte''
                  rcases hte'' with ⟨rfl, rfl⟩
                  exact ⟨isTopBlossom_eq_true_iff.mpr ⟨p', hpn, rfl⟩, Or.inr hpl2⟩
              · obtain ⟨⟨p'', q'', hte'', hpn, _, _, hpl1, _, _⟩, _⟩ := hyf.2.2.2 h2
                rw [htey] at hte''
                simp only [Option.some.injEq, Prod.mk.injEq] at hte''
                rcases hte'' with ⟨rfl, rfl⟩
                exact ⟨isTopBlossom_eq_true_iff.mpr ⟨p', hpn, rfl⟩, Or.inl hpl1⟩
            have htail_ne : pathToRootAux s.top s.treeEdge f₁ (s.top.getD p' p') ≠ [] := by
              have hhd' := (pathToRootAux_reaches_root h hdepth f₁ (s.top.getD p' p')
                hnext.1 hnext.2).1
              intro hnil; rw [hnil] at hhd'; cases hhd'
            have hr' : s.treeEdge.getD ((pathToRootAux s.top s.treeEdge f₁
                (s.top.getD p' p')).getLastD (s.top.getD p' p')) none = none := by
              rw [htey] at hr
              dsimp only at hr
              rwa [getLastD_cons_ne y _ htail_ne y (s.top.getD p' p')] at hr
            exact congrArg (y :: ·) (ih f₂' (s.top.getD p' p') hnext.1 hnext.2 hr' (by omega))
    have ha_root := (pathToRoot_spec h hat hla).2.2.2.2.1
    have hpath_eq : pathToRoot n s a = a :: pathToRoot n s b' := by
      simp only [pathToRoot_eq]
      rw [haux_eq n (n + 1) a hat hla ha_root (Nat.le_succ n)]
      simp only [pathToRootAux_succ, hte, hp]
    have hb'_ne : pathToRoot n s b' ≠ [] := by
      have hhd' := (pathToRoot_spec h hbt hlb').1
      intro hnil; change (pathToRoot n s b').head? = some b' at hhd'; rw [hnil] at hhd'; cases hhd'
    simp only [treeRoot_eq]
    rw [hpath_eq, getLastD_cons_ne a _ hb'_ne a b']
  -- Induction on `d = (pathToRoot n s b).length - 1 - k₀`:
  suffices ∀ d k (hk : k < (pathToRoot n s b).length),
      (pathToRoot n s b).length - 1 - k = d →
      treeRoot n s ((pathToRoot n s b)[k]'hk) = treeRoot n s b from
    this ((pathToRoot n s b).length - 1 - k₀) k₀ hk₀ rfl
  intro d
  induction d with
  | zero =>
    intro k hk hd
    have hL_ne : pathToRoot n s b ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : (pathToRoot n s b)[k]'hk = treeRoot n s b := by
      have hkeq : k = (pathToRoot n s b).length - 1 := by omega
      subst hkeq
      simp only [treeRoot_eq]
      rw [getLastD_eq_getLast _ hL_ne]
      exact (List.getLast_eq_getElem hL_ne).symm
    rw [hlast]
    set r := treeRoot n s b
    have hr0 : s.treeEdge.getD r none = none := hspec.2.2.2.2.1
    simp only [treeRoot_eq, pathToRoot_eq]
    cases n with
    | zero => rfl
    | succ n' => simp only [pathToRootAux_succ, hr0, getLastD_singleton]
  | succ d ih =>
    intro k hk hd
    have hk1 : k + 1 < (pathToRoot n s b).length := by omega
    obtain ⟨p, q, hte, _, _, hp, _⟩ := hspec.2.2.2.1 k hk1
    rw [getD_eq_getElem_of_lt (pathToRoot n s b) k 0 hk] at hte
    rw [getD_eq_getElem_of_lt (pathToRoot n s b) (k + 1) 0 hk1] at hp
    have ha := hspec.2.2.1 ((pathToRoot n s b)[k]'hk) (List.getElem_mem hk)
    have hb' := hspec.2.2.1 ((pathToRoot n s b)[k + 1]'hk1) (List.getElem_mem hk1)
    exact (hstep_root _ _ ha.1 ha.2 ⟨p, q, hte, hp⟩ hb'.1 hb'.2).trans
      (ih (k + 1) hk1 (by omega))

end Papers.arxiv_2311_17010
