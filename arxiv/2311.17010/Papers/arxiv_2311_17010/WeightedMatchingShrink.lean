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

public import Papers.arxiv_2311_17010.WeightedMatchingGrow
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' Weighted Matching: Blossom Shrinking (`shrinkStep`)

Preservation of `EdmondsPhaseInv` and strict increase of `sVertCount` under `shrinkStep` on a
tight `S`-`S` edge inside a single alternating tree.

## Main results

* `Papers.arxiv_2311_17010.reducedCost_symm`: symmetry of `reducedCost` for symmetric `c`.
* `Papers.arxiv_2311_17010.shrinkStep_preserves`: `shrinkStep` preserves `EdmondsPhaseInv`,
  appends one active zero-dual blossom, increases `activeBlossomCount` by `1`, and strictly
  increases `sVertCount`.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Auxiliary Lemmas -/

/-- Symmetry of `blossomDualSum` in its two vertex arguments. -/
lemma blossomDualSum_symm (blossoms : List Blossom) (u v : ℕ) :
    blossomDualSum blossoms u v = blossomDualSum blossoms v u := by
  simp only [blossomDualSum_eq_sum]
  congr 1
  apply List.map_congr_left
  intro B _
  cases B.active <;> cases B.verts.contains u <;> cases B.verts.contains v <;> rfl

/-- Symmetry of `reducedCost` whenever `c u v = c v u`. -/
lemma reducedCost_symm {c : ℕ → ℕ → ℤ} {y : List ℤ} {blossoms : List Blossom} {u v : ℕ}
    (hc : c u v = c v u) :
    reducedCost c y blossoms u v = reducedCost c y blossoms v u := by
  simp only [reducedCost_eq]
  rw [hc, blossomDualSum_symm]
  ring

/-- Appending a zero-dual blossom leaves `blossomDualSum` unchanged. -/
lemma blossomDualSum_append_zero_dual (blossoms : List Blossom) (B : Blossom) (h0 : B.dual = 0)
    (u v : ℕ) :
    blossomDualSum (blossoms ++ [B]) u v = blossomDualSum blossoms u v := by
  simp only [blossomDualSum_eq_sum]
  rw [List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, ite_self, add_zero]

/-- Appending a zero-dual blossom leaves `reducedCost` unchanged. -/
lemma reducedCost_append_zero_dual (c : ℕ → ℕ → ℤ) (y : List ℤ) (blossoms : List Blossom)
    (B : Blossom) (h0 : B.dual = 0) (u v : ℕ) :
    reducedCost c y (blossoms ++ [B]) u v = reducedCost c y blossoms u v := by
  simp only [reducedCost_eq]
  rw [blossomDualSum_append_zero_dual blossoms B h0 u v]

private lemma foldl_set_const {n : ℕ} (vs : List ℕ) (t : List ℕ) (val : ℕ) (hlen : t.length = n)
    (hvs : ∀ x ∈ vs, x < n) :
    (vs.foldl (fun acc x => acc.set x val) t).length = n ∧
    ∀ x < n, (vs.foldl (fun acc x => acc.set x val) t).getD x x =
      if x ∈ vs then val else t.getD x x := by
  induction vs generalizing t with
  | nil =>
    refine ⟨hlen, fun x _ => by simp⟩
  | cons a rest ih =>
    have ha : a < n := hvs a List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < n := fun x hx => hvs x (List.mem_cons_of_mem a hx)
    have hlen1 : (t.set a val).length = n := by rw [List.length_set, hlen]
    obtain ⟨hlen', hget'⟩ := ih (t.set a val) hlen1 hrest
    refine ⟨hlen', fun x hx => ?_⟩
    rw [List.foldl_cons, hget' x hx]
    by_cases hxr : x ∈ rest
    · simp only [hxr, List.mem_cons_of_mem a hxr, ↓reduceIte]
    · by_cases hxa : x = a
      · subst hxa
        simp only [hxr, List.mem_cons_self, ↓reduceIte]
        exact getD_set_eq t x val x (by omega)
      · have hnot : x ∉ a :: rest := by
          simp only [List.mem_cons, not_or]; exact ⟨hxa, hxr⟩
        simp only [hxr, hnot, ↓reduceIte]
        exact getD_set_ne t val x (Ne.symm hxa)

private lemma find?_contains_takeWhile {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (L M : List α) (hex : ∃ z, z ∈ L ∧ z ∈ M) :
    ∃ lca, L.find? (fun b => M.contains b) = some lca ∧
      lca ∈ L ∧ lca ∈ M ∧
      (∀ x ∈ L.takeWhile (fun b => decide (b ≠ lca)), x ∉ M ∧ x ≠ lca) ∧
      ∃ suf, L = L.takeWhile (fun b => decide (b ≠ lca)) ++ lca :: suf := by
  induction L with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hex; cases hmem
  | cons a rest ih =>
    by_cases ha : a ∈ M
    · have hca : M.contains a = true := List.contains_iff_mem.mpr ha
      refine ⟨a, by simp only [List.find?_cons, hca], List.mem_cons_self, ha, ?_, ?_⟩
      · intro x hx
        simp only [List.takeWhile_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hx
      · exact ⟨rest, by simp only [List.takeWhile_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.nil_append]⟩
    · have hca : M.contains a = false := Bool.eq_false_iff.mpr fun h =>
        ha (List.contains_iff_mem.mp h)
      have hex' : ∃ z, z ∈ rest ∧ z ∈ M := by
        obtain ⟨z, hzL, hzM⟩ := hex
        rcases List.mem_cons.mp hzL with rfl | hzr
        · exact absurd hzM ha
        · exact ⟨z, hzr, hzM⟩
      obtain ⟨lca, hfind, hlcaR, hlcaM, hpref, suf, hsplit⟩ := ih hex'
      have hne : a ≠ lca := fun heq => ha (heq ▸ hlcaM)
      have hdec : decide (a ≠ lca) = true := decide_eq_true hne
      refine ⟨lca, ?_, List.mem_cons_of_mem a hlcaR, hlcaM, ?_, ?_⟩
      · simp only [List.find?_cons, hca]; exact hfind
      · intro x hx
        simp only [List.takeWhile_cons, hdec, ↓reduceIte] at hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact ⟨ha, hne⟩
        · exact hpref x hxr
      · refine ⟨suf, ?_⟩
        simp only [List.takeWhile_cons, hdec, ↓reduceIte, List.cons_append]
        exact congrArg (a :: ·) hsplit

private lemma takeWhile_ne_of_mem {α : Type*} [DecidableEq α]
    {L : List α} {a : α} (ha : a ∈ L) :
    (∀ x ∈ L.takeWhile (fun b => decide (b ≠ a)), x ≠ a) ∧
    ∃ suf, L = L.takeWhile (fun b => decide (b ≠ a)) ++ a :: suf := by
  induction L with
  | nil => cases ha
  | cons x rest ih =>
    by_cases hxa : x = a
    · subst hxa
      refine ⟨fun y hy => by
        simp only [List.takeWhile_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hy,
        rest, by simp only [List.takeWhile_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.nil_append]⟩
    · have hdec : decide (x ≠ a) = true := decide_eq_true hxa
      have ha' : a ∈ rest := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      obtain ⟨hpref, suf, hsplit⟩ := ih ha'
      refine ⟨fun y hy => ?_, suf, ?_⟩
      · simp only [List.takeWhile_cons, hdec, ↓reduceIte] at hy
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact hxa
        · exact hpref y hyr
      · simp only [List.takeWhile_cons, hdec, ↓reduceIte, List.cons_append]
        exact congrArg (x :: ·) hsplit

private lemma getD_reverse_of_lt {α : Type*} (L : List α) (i : ℕ) (d : α) (hi : i < L.length) :
    L.reverse.getD i d = L.getD (L.length - 1 - i) d := by
  rw [getD_eq_getElem_of_lt L.reverse i d (by simpa using hi),
    getD_eq_getElem_of_lt L (L.length - 1 - i) d (by omega),
    List.getElem_reverse]

private lemma depth_strict_dec_on_path {n : ℕ} {c : ℕ → ℕ → ℤ} {s : EdmondsState}
    (h : EdmondsPhaseInv n c s) {depth : ℕ → ℕ}
    (hdepth : ∀ b, isTopBlossom n s b = true →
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
          s.treeEdge.getD (s.top.getD w w) none = some (x, w))))
    {b : ℕ} (htop : isTopBlossom n s b = true)
    (hlb : s.label.getD b 0 = 1 ∨ s.label.getD b 0 = 2) :
    let L := pathToRoot n s b
    ∀ k₁ k₂, k₁ < k₂ → k₂ < L.length → depth (L.getD k₂ 0) < depth (L.getD k₁ 0) := by
  set L := pathToRoot n s b with hL_def
  have hspec := pathToRoot_spec h htop hlb
  dsimp only at hspec
  rw [← hL_def] at hspec
  have hstep : ∀ k, k + 1 < L.length → depth (L.getD (k + 1) 0) < depth (L.getD k 0) := by
    intro k hk
    obtain ⟨p, q, hte, _, _, hp_eq, _⟩ := hspec.2.2.2.1 k hk
    have hmem : L.getD k 0 ∈ L := by
      rw [getD_eq_getElem_of_lt L k 0 (by omega)]; exact List.getElem_mem _
    obtain ⟨hkt, hkl⟩ := hspec.2.2.1 _ hmem
    have hfk := hdepth _ hkt
    rcases hkl with h1 | h2
    · rcases hfk.2.2.1 h1 with ⟨hn, _⟩ | ⟨p', q', hte', _, _, _, _, hdp, _⟩
      · rw [hn] at hte; cases hte
      · rw [hte] at hte'
        simp only [Option.some.injEq, Prod.mk.injEq] at hte'
        rcases hte' with ⟨rfl, rfl⟩
        rwa [← hp_eq]
    · obtain ⟨⟨p', q', hte', _, _, _, _, hdp, _⟩, _⟩ := hfk.2.2.2 h2
      rw [hte] at hte'
      simp only [Option.some.injEq, Prod.mk.injEq] at hte'
      rcases hte' with ⟨rfl, rfl⟩
      rwa [← hp_eq]
  dsimp only
  intro k₁ k₂ hlt hk₂
  suffices ∀ d : ℕ, k₁ + 1 + d < L.length → depth (L.getD (k₁ + 1 + d) 0) < depth (L.getD k₁ 0) from
    have heq : k₁ + 1 + (k₂ - k₁ - 1) = k₂ := by omega
    heq ▸ this (k₂ - k₁ - 1) (by omega)
  intro d
  induction d with
  | zero => intro hk; exact hstep k₁ hk
  | succ d ih =>
    intro hk
    have h1 := hstep (k₁ + 1 + d) (by omega)
    have h2 := ih (by omega)
    exact lt_trans h1 h2

/-! ### Preservation Theorem for `shrinkStep` -/

/-- `shrinkStep` on a tight `S`-`S` edge `(u, v)` within the same alternating tree preserves
`EdmondsPhaseInv`, appends one active zero-dual blossom, increases `activeBlossomCount` by `1`,
and strictly increases `sVertCount`. -/
theorem shrinkStep_preserves {n : ℕ} {c : ℕ → ℕ → ℤ}
    (hsym : ∀ x < n, ∀ z < n, c x z = c z x)
    {s : EdmondsState} (h : EdmondsPhaseInv n c s)
    {u v : ℕ} (hu : u < n) (hv : v < n)
    (hne_top : s.top.getD u u ≠ s.top.getD v v)
    (hlu : s.label.getD (s.top.getD u u) 0 = 1)
    (hlv : s.label.getD (s.top.getD v v) 0 = 1)
    (hrc_raw : c u v - s.y.getD u 0 - s.y.getD v 0 = 0)
    (hroot : treeRoot n s (s.top.getD u u) = treeRoot n s (s.top.getD v v)) :
    let s' := shrinkStep n s u v
    EdmondsPhaseInv n c s' ∧
    activeBlossomCount s' = activeBlossomCount s + 1 ∧
    sVertCount n s + 1 ≤ sVertCount n s' ∧
    s'.blossoms.length = s.blossoms.length + 1 ∧
    s'.y = s.y ∧
    s'.mate = s.mate ∧
    (∀ i < s.blossoms.length,
      (s'.blossoms.getD i defaultBlossom).dual = (s.blossoms.getD i defaultBlossom).dual) ∧
    (s'.blossoms.getD s.blossoms.length defaultBlossom).dual = 0 := by
  set bu := s.top.getD u u
  set bv := s.top.getD v v
  set pu := pathToRoot n s bu with hpu_def
  set pv := pathToRoot n s bv with hpv_def
  have hbu_top : isTopBlossom n s bu = true := isTopBlossom_eq_true_iff.mpr ⟨u, hu, rfl⟩
  have hbv_top : isTopBlossom n s bv = true := isTopBlossom_eq_true_iff.mpr ⟨v, hv, rfl⟩
  have hpu := pathToRoot_spec h hbu_top (Or.inl hlu)
  dsimp only at hpu
  rw [← hpu_def] at hpu
  have hpv := pathToRoot_spec h hbv_top (Or.inl hlv)
  dsimp only at hpv
  rw [← hpv_def] at hpv
  have hpu_ne : pu ≠ [] := by intro hnil; have := hpu.1; rw [hnil] at this; cases this
  have hpv_ne : pv ≠ [] := by intro hnil; have := hpv.1; rw [hnil] at this; cases this
  have hhead_getD : ∀ (L : List ℕ) (x : ℕ), L.head? = some x → L.getD 0 0 = x := by
    intro L x hh; cases L with | nil => cases hh | cons a _ => simpa using hh
  have hpu0 : pu.getD 0 0 = bu := hhead_getD pu bu hpu.1
  have hpv0 : pv.getD 0 0 = bv := hhead_getD pv bv hpv.1
  have hgetLastD_mem : ∀ (L : List ℕ) (hL : L ≠ []) (d : ℕ), L.getLastD d ∈ L := by
    intro L hL d
    have h1 : ∀ (M : List ℕ) (hM : M ≠ []) (d₀ : ℕ), M.getLastD d₀ = M.getLast hM := by
      intro M
      induction M with
      | nil => intro hM _; exact absurd rfl hM
      | cons a rest ih =>
        intro hM d₀
        cases rest with
        | nil => rfl
        | cons b rest' =>
          have hstep : (a :: b :: rest').getLastD d₀ = (b :: rest').getLastD a := rfl
          rw [hstep, ih (by simp) a]; rfl
    rw [h1 L hL d]; exact List.getLast_mem hL
  -- Common element `treeRoot n s bu = treeRoot n s bv` witnesses `lca`.
  have hroot_mem_pu : treeRoot n s bu ∈ pu := by
    change (pathToRoot n s bu).getLastD bu ∈ pu
    rw [← hpu_def]
    exact hgetLastD_mem pu hpu_ne bu
  have hroot_mem_pv : treeRoot n s bu ∈ pv := by
    rw [hroot]
    change (pathToRoot n s bv).getLastD bv ∈ pv
    rw [← hpv_def]
    exact hgetLastD_mem pv hpv_ne bv
  obtain ⟨lca, hlca_find, hlca_pu, hlca_pv, hprefU_props, sufU, hpu_split⟩ :=
    find?_contains_takeWhile pu pv ⟨treeRoot n s bu, hroot_mem_pu, hroot_mem_pv⟩
  obtain ⟨hprefV_props, sufV, hpv_split⟩ := takeWhile_ne_of_mem hlca_pv
  set prefU := pu.takeWhile (fun b => decide (b ≠ lca))
  set armU := prefU.reverse
  set armV := pv.takeWhile (fun b => decide (b ≠ lca))
  set a := armU.length
  set b := armV.length
  have ha_eq : prefU.length = a := by simp [a, armU]
  have ha_lt : a < pu.length := by
    have := congrArg List.length hpu_split
    simp only [List.length_append, List.length_cons] at this; omega
  have hb_lt : b < pv.length := by
    have := congrArg List.length hpv_split
    simp only [List.length_append, List.length_cons] at this; omega
  have hpu_a : pu.getD a 0 = lca := by
    rw [hpu_split, getD_append_right prefU (lca :: sufU) a 0 (by omega),
      show a - prefU.length = 0 by omega]; rfl
  have hpv_b : pv.getD b 0 = lca := by
    rw [hpv_split, getD_append_right armV (lca :: sufV) b 0 (by omega),
      show b - armV.length = 0 by omega]; rfl
  have hprefU_getD : ∀ i < a, prefU.getD i 0 = pu.getD i 0 := by
    intro i hi
    rw [hpu_split, getD_append_left prefU (lca :: sufU) i 0 (by omega)]
  have harmU_getD : ∀ i < a, armU.getD i 0 = pu.getD (a - 1 - i) 0 := by
    intro i hi
    have h1 : i < prefU.length := by omega
    rw [getD_reverse_of_lt prefU i 0 h1, ha_eq, hprefU_getD (a - 1 - i) (by omega)]
  have harmV_getD : ∀ i < b, armV.getD i 0 = pv.getD i 0 := by
    intro i hi
    rw [hpv_split, getD_append_left armV (lca :: sufV) i 0 (by omega)]
  have hlca_eq : (pu.find? fun x => pv.contains x).getD bu = lca := by
    rw [hlca_find]; rfl
  -- Prove `lca` is an `S`-blossom (`s.label.getD lca 0 = 1`) via `unique_tBlossom_child`!
  have hlca_S : s.label.getD lca 0 = 1 := by
    rcases (hpu.2.2.1 lca hlca_pu).2 with h1 | h2
    · exact h1
    · exfalso
      have ha_pos : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        have : bu = lca := by rw [← hpu0, ← hpu_a, ha0]
        rw [this] at hlu; omega
      have hb_pos : 0 < b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        have : bv = lca := by rw [← hpv0, ← hpv_b, hb0]
        rw [this] at hlv; omega
      obtain ⟨p₁, q₁, hte₁, hp₁n, hq₁in, hp₁top, _⟩ := hpu.2.2.2.1 (a - 1) (by omega)
      obtain ⟨p₂, q₂, hte₂, hp₂n, hq₂in, hp₂top, _⟩ := hpv.2.2.2.1 (b - 1) (by omega)
      rw [show a - 1 + 1 = a by omega, hpu_a] at hp₁top
      rw [show b - 1 + 1 = b by omega, hpv_b] at hp₂top
      have hc1_mem : pu.getD (a - 1) 0 ∈ pu := by
        rw [getD_eq_getElem_of_lt pu (a - 1) 0 (by omega)]; exact List.getElem_mem _
      have hc2_mem : pv.getD (b - 1) 0 ∈ pv := by
        rw [getD_eq_getElem_of_lt pv (b - 1) 0 (by omega)]; exact List.getElem_mem _
      have heq_child : pu.getD (a - 1) 0 = pv.getD (b - 1) 0 :=
        unique_tBlossom_child h (hpu.2.2.1 lca hlca_pu).1 h2
          (hpu.2.2.1 _ hc1_mem).1 (hpv.2.2.1 _ hc2_mem).1
          hte₁ hp₁top hte₂ hp₂top
      have hnot_pv : pu.getD (a - 1) 0 ∉ pv := by
        have hmem_pref : pu.getD (a - 1) 0 ∈ prefU := by
          rw [← hprefU_getD (a - 1) (by omega), getD_eq_getElem_of_lt prefU (a - 1) 0 (by omega)]
          exact List.getElem_mem _
        exact (hprefU_props _ hmem_pref).1
      exact hnot_pv (heq_child ▸ hc2_mem)
  -- `a` and `b` are BOTH even, and `a + b ≥ 2`!
  have ha_even : a % 2 = 0 := by
    have h1 := (hpu.2.2.2.2.2.2.2 hlu).2 a ha_lt
    rw [hpu_a, hlca_S] at h1
    by_cases he : a % 2 = 0
    · exact he
    · simp only [he, ↓reduceIte] at h1; omega
  have hb_even : b % 2 = 0 := by
    have h1 := (hpv.2.2.2.2.2.2.2 hlv).2 b hb_lt
    rw [hpv_b, hlca_S] at h1
    by_cases he : b % 2 = 0
    · exact he
    · simp only [he, ↓reduceIte] at h1; omega
  have hab_ge2 : 2 ≤ a + b := by
    by_contra hlt
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    have hbu_eq : bu = lca := by rw [← hpu0, ← hpu_a, ha0]
    have hbv_eq : bv = lca := by rw [← hpv0, ← hpv_b, hb0]
    exact hne_top (hbu_eq.trans hbv_eq.symm)
  -- Setup `subs`, `edges`, `verts`, `newB`, `newId`, `s'`.
  set subs := lca :: (armU ++ armV)
  set edgesU := armU.map fun x => (s.treeEdge.getD x none).getD (0, 0)
  set edgesV := armV.map fun x =>
    let e := (s.treeEdge.getD x none).getD (0, 0)
    (e.2, e.1)
  set edges := edgesU ++ [(u, v)] ++ edgesV
  set verts := subs.flatMap (vertsOf n s.blossoms)
  set newB : Blossom := { subs := subs, edges := edges, verts := verts, dual := 0, active := true }
  set newId := n + s.blossoms.length
  set s' := shrinkStep n s u v
  have hs'_eq : s' = { s with
      blossoms := s.blossoms ++ [newB]
      top := verts.foldl (fun t x => t.set x newId) s.top
      label := s.label ++ [1]
      treeEdge := s.treeEdge ++ [s.treeEdge.getD lca none] } := by
    simp only [s', shrinkStep_eq, bu, bv, pu, pv, hlca_eq, prefU, armU, armV, subs, edgesU, edgesV,
      edges, verts, newB, newId]
  have hs'_bloss : s'.blossoms = s.blossoms ++ [newB] := by rw [hs'_eq]
  have hs'_top_def : s'.top = verts.foldl (fun t x => t.set x newId) s.top := by rw [hs'_eq]
  have hs'_lbl : s'.label = s.label ++ [1] := by rw [hs'_eq]
  have hs'_te : s'.treeEdge = s.treeEdge ++ [s.treeEdge.getD lca none] := by rw [hs'_eq]
  have hs'_y : s'.y = s.y := by rw [hs'_eq]
  have hs'_mate : s'.mate = s.mate := by rw [hs'_eq]
  have hs'_aug : s'.augmented = s.augmented := by rw [hs'_eq]
  have hsubs_len : subs.length = 1 + a + b := by
    simp only [subs, List.length_cons, List.length_append, a, b]; omega
  have hedges_len : edges.length = subs.length := by
    simp only [edges, edgesU, edgesV, List.length_append, List.length_map, List.length_cons,
      List.length_nil, hsubs_len, a, b]; omega
  -- Membership and `Nodup` of `subs`:
  have hsubs_mem : ∀ x ∈ subs, isTopBlossom n s x = true ∧
      (s.label.getD x 0 = 1 ∨ s.label.getD x 0 = 2) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx_eq | hmem
    · rw [hx_eq]; exact hpu.2.2.1 lca hlca_pu
    · rcases List.mem_append.mp hmem with hxU | hxV
      · have hxP : x ∈ prefU := List.mem_reverse.mp hxU
        exact hpu.2.2.1 x (by rw [hpu_split]; exact List.mem_append_left _ hxP)
      · exact hpv.2.2.1 x (by rw [hpv_split]; exact List.mem_append_left _ hxV)
  have hsubs_act : ∀ x ∈ subs, x < newId ∧ IsActiveBlossom n s.blossoms x := by
    intro x hx
    obtain ⟨v₀, hv₀, hv₀x⟩ := isTopBlossom_eq_true_iff.mp (hsubs_mem x hx).1
    have hact : IsActiveBlossom n s.blossoms x := hv₀x ▸ (h.base.top_inv.2.1 v₀ hv₀).1
    have hlt : x < newId := by rcases hact with h1 | ⟨_, h2, _⟩ <;> omega
    exact ⟨hlt, hact⟩
  have hsubs_nodup : subs.Nodup := by
    have hprefU_nd : prefU.Nodup := by
      have hnd := hpu.2.1; rw [hpu_split, List.nodup_append] at hnd; exact hnd.1
    have harmU_nd : armU.Nodup := List.nodup_reverse.mpr hprefU_nd
    have harmV_nd : armV.Nodup := by
      have hnd := hpv.2.1; rw [hpv_split, List.nodup_append] at hnd; exact hnd.1
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_append.mpr ⟨harmU_nd, harmV_nd, ?_⟩⟩
    · intro hmem
      rcases List.mem_append.mp hmem with hU | hV
      · exact (hprefU_props lca (List.mem_reverse.mp hU)).2 rfl
      · exact hprefV_props lca hV rfl
    · intro x hxU y hyV hxy
      subst hxy
      have hx_not_pv := (hprefU_props x (List.mem_reverse.mp hxU)).1
      exact hx_not_pv (by rw [hpv_split]; exact List.mem_append_left _ hyV)
  -- Pairwise disjointness of `vertsOf` across distinct `subs` elements:
  have hsubs_disj : subs.Pairwise fun b₁ b₂ =>
      ∀ x, x ∈ vertsOf n s.blossoms b₁ → x ∉ vertsOf n s.blossoms b₂ := by
    refine hsubs_nodup.imp_of_mem fun {b₁ b₂} hb₁ hb₂ hne x hx₁ hx₂ => ?_
    have hxn := (active_verts_props h.base b₁ (hsubs_act b₁ hb₁).2).2.1 x hx₁
    have ht1 := h.base.top_inv.2.2.1 x hxn b₁ (hsubs_mem b₁ hb₁).1 hx₁
    have ht2 := h.base.top_inv.2.2.1 x hxn b₂ (hsubs_mem b₂ hb₂).1 hx₂
    exact hne (ht1.symm.trans ht2)
  have hverts_nodup : verts.Nodup := by
    rw [List.nodup_flatMap]
    exact ⟨fun sub hsub => (active_verts_props h.base sub (hsubs_act sub hsub).2).1, hsubs_disj⟩
  have hverts_mem : ∀ x, x ∈ verts ↔ ∃ sub ∈ subs, x ∈ vertsOf n s.blossoms sub := by
    intro x; exact List.mem_flatMap
  have hverts_lt : ∀ x ∈ verts, x < n := by
    intro x hx
    obtain ⟨sub, hsub, hxsub⟩ := (hverts_mem x).mp hx
    exact (active_verts_props h.base sub (hsubs_act sub hsub).2).2.1 x hxsub
  have hverts_iff_top : ∀ x < n, x ∈ verts ↔ s.top.getD x x ∈ subs := by
    intro x hx
    constructor
    · intro hxv
      obtain ⟨sub, hsub, hxsub⟩ := (hverts_mem x).mp hxv
      have htop_eq := h.base.top_inv.2.2.1 x hx sub (hsubs_mem sub hsub).1 hxsub
      rwa [htop_eq]
    · intro hts
      exact (hverts_mem x).mpr ⟨s.top.getD x x, hts, (h.base.top_inv.2.1 x hx).2⟩
  -- Properties of `s'.top`, `vertsOf` in `s'`, `IsActiveBlossom` in `s'`, `isTopBlossom` in `s'`:
  have htop'_props := foldl_set_const verts s.top newId h.base.top_inv.1 hverts_lt
  have hs'_top_len : s'.top.length = n := by rw [hs'_top_def]; exact htop'_props.1
  have hs'_top_getD : ∀ x < n, s'.top.getD x x =
      if s.top.getD x x ∈ subs then newId else s.top.getD x x := by
    intro x hx
    rw [hs'_top_def, htop'_props.2 x hx]
    by_cases hmem : x ∈ verts
    · simp only [hmem, (hverts_iff_top x hx).mp hmem, ↓reduceIte]
    · have hnot : s.top.getD x x ∉ subs := fun ht => hmem ((hverts_iff_top x hx).mpr ht)
      simp only [hmem, hnot, ↓reduceIte]
  have hs'_bloss_len : s'.blossoms.length = s.blossoms.length + 1 := by
    rw [hs'_bloss, List.length_append]; simp
  have hs'_bloss_old : ∀ i < s.blossoms.length,
      s'.blossoms.getD i defaultBlossom = s.blossoms.getD i defaultBlossom := by
    intro i hi
    rw [hs'_bloss, getD_append_left s.blossoms [newB] i defaultBlossom hi]
  have hs'_bloss_new : s'.blossoms.getD s.blossoms.length defaultBlossom = newB := by
    rw [hs'_bloss, getD_append_right s.blossoms [newB] s.blossoms.length defaultBlossom le_rfl,
      Nat.sub_self]; rfl
  have hvertsOf_old : ∀ x < newId, vertsOf n s'.blossoms x = vertsOf n s.blossoms x := by
    intro x hx
    by_cases hlt : x < n
    · rw [vertsOf_lt hlt, vertsOf_lt hlt]
    · rw [vertsOf_ge (by omega), vertsOf_ge (by omega), hs'_bloss_old (x - n) (by omega)]
  have hvertsOf_new : vertsOf n s'.blossoms newId = verts := by
    rw [vertsOf_ge (by omega), show newId - n = s.blossoms.length by omega, hs'_bloss_new]
  have hact'_iff : ∀ x, IsActiveBlossom n s'.blossoms x ↔
      x = newId ∨ IsActiveBlossom n s.blossoms x := by
    intro x
    simp only [isActiveBlossom_iff]
    rw [hs'_bloss_len]
    by_cases hlt : x < n
    · constructor
      · intro _; exact Or.inr (Or.inl hlt)
      · intro _; exact Or.inl hlt
    · by_cases heq : x = newId
      · subst heq
        constructor
        · intro _; exact Or.inl rfl
        · intro _
          right
          refine ⟨by omega, by omega, ?_⟩
          rw [show newId - n = s.blossoms.length by omega, hs'_bloss_new]
      · constructor
        · rintro (h1 | ⟨hge, hlt', hact⟩)
          · exact absurd h1 hlt
          · right; right
            have hlt_old : x - n < s.blossoms.length := by omega
            rw [hs'_bloss_old (x - n) hlt_old] at hact
            exact ⟨hge, by omega, hact⟩
        · rintro (rfl | h1 | ⟨hge, hlt', hact⟩)
          · exact absurd rfl heq
          · exact absurd h1 hlt
          · right
            refine ⟨hge, by omega, ?_⟩
            rw [hs'_bloss_old (x - n) (by omega)]
            exact hact
  have hnewId_top : isTopBlossom n s' newId = true := by
    obtain ⟨v₀, hv₀, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp (hsubs_mem lca List.mem_cons_self).1
    refine isTopBlossom_eq_true_iff.mpr ⟨v₀, hv₀, ?_⟩
    rw [hs'_top_getD v₀ hv₀, hv₀eq]
    simp only [subs, List.mem_cons_self, ↓reduceIte]
  have htop'_iff : ∀ x, isTopBlossom n s' x = true ↔
      x = newId ∨ (isTopBlossom n s x = true ∧ x ∉ subs) := by
    intro x
    constructor
    · intro htx
      obtain ⟨w, hw, hwx⟩ := isTopBlossom_eq_true_iff.mp htx
      rw [hs'_top_getD w hw] at hwx
      by_cases hmem : s.top.getD w w ∈ subs
      · simp only [hmem, ↓reduceIte] at hwx
        exact Or.inl hwx.symm
      · simp only [hmem, ↓reduceIte] at hwx
        exact Or.inr ⟨isTopBlossom_eq_true_iff.mpr ⟨w, hw, hwx⟩, hwx ▸ hmem⟩
    · rintro (rfl | ⟨htx, hnot⟩)
      · exact hnewId_top
      · obtain ⟨w, hw, hwx⟩ := isTopBlossom_eq_true_iff.mp htx
        refine isTopBlossom_eq_true_iff.mpr ⟨w, hw, ?_⟩
        rw [hs'_top_getD w hw, hwx]
        simp only [hnot, ↓reduceIte]
  -- `reducedCost` is unchanged in `s'` since `newB.dual = 0`:
  have hrc_eq : ∀ x z, reducedCost c s'.y s'.blossoms x z = reducedCost c s.y s.blossoms x z := by
    intro x z
    rw [hs'_y, hs'_bloss]
    exact reducedCost_append_zero_dual c s.y s.blossoms newB rfl x z
  -- `TopInv n s'`:
  have htop_inv' : TopInv n s' := by
    refine ⟨hs'_top_len, ?_, ?_, ?_⟩
    · intro x hx
      rw [hs'_top_getD x hx]
      by_cases hmem : s.top.getD x x ∈ subs
      · simp only [hmem, ↓reduceIte]
        exact ⟨(hact'_iff newId).mpr (Or.inl rfl),
          by rw [hvertsOf_new]; exact (hverts_iff_top x hx).mpr hmem⟩
      · simp only [hmem, ↓reduceIte]
        have hact := (h.base.top_inv.2.1 x hx).1
        have hlt : s.top.getD x x < newId := by rcases hact with h1 | ⟨_, h2, _⟩ <;> omega
        exact ⟨(hact'_iff _).mpr (Or.inr hact),
          by rw [hvertsOf_old _ hlt]; exact (h.base.top_inv.2.1 x hx).2⟩
    · intro x hx b' htb' hxb'
      rcases (htop'_iff b').mp htb' with rfl | ⟨htb_old, hnot_sub⟩
      · rw [hvertsOf_new] at hxb'
        rw [hs'_top_getD x hx]
        simp only [(hverts_iff_top x hx).mp hxb', ↓reduceIte]
      · obtain ⟨w, hw, hwb⟩ := isTopBlossom_eq_true_iff.mp htb_old
        have hact := hwb ▸ (h.base.top_inv.2.1 w hw).1
        have hlt : b' < newId := by rcases hact with h1 | ⟨_, h2, _⟩ <;> omega
        rw [hvertsOf_old b' hlt] at hxb'
        have hx_old := h.base.top_inv.2.2.1 x hx b' htb_old hxb'
        rw [hs'_top_getD x hx, hx_old]
        simp only [hnot_sub, ↓reduceIte]
    · intro x hx
      rcases (hact'_iff x).mp hx with rfl | hx_old
      · left
        refine ⟨hnewId_top, fun j hj hja hmem => ?_⟩
        rw [hs'_bloss_len] at hj
        by_cases hjl : j < s.blossoms.length
        · rw [hs'_bloss_old j hjl] at hja hmem
          have hlt := ((h.base.bloss_valid j hjl hja).2.2.2.2.1 newId hmem).1
          omega
        · have hjeq : j = s.blossoms.length := by omega
          subst hjeq
          rw [hs'_bloss_new] at hmem
          exact absurd (hsubs_act newId hmem).1 (Nat.lt_irrefl newId)
      · by_cases hxs : x ∈ subs
        · right
          have hnt : isTopBlossom n s' x = false := by
            rw [Bool.eq_false_iff]
            intro htx
            rcases (htop'_iff x).mp htx with rfl | ⟨_, hnot⟩
            · exact absurd (hsubs_act newId hxs).1 (Nat.lt_irrefl newId)
            · exact hnot hxs
          refine ⟨hnt, s.blossoms.length, ⟨by rw [hs'_bloss_len]; omega,
            by rw [hs'_bloss_new], by rw [hs'_bloss_new]; exact hxs⟩, ?_⟩
          rintro j ⟨hj, hja, hjmem⟩
          rw [hs'_bloss_len] at hj
          by_cases hjl : j < s.blossoms.length
          · exfalso
            rw [hs'_bloss_old j hjl] at hja hjmem
            rcases h.base.top_inv.2.2.2 x hx_old with ⟨_, hno⟩ | ⟨hnt_old, _⟩
            · exact hno j hjl hja hjmem
            · rw [(hsubs_mem x hxs).1] at hnt_old; cases hnt_old
          · omega
        · rcases h.base.top_inv.2.2.2 x hx_old with ⟨htx_old, hno⟩ | ⟨hnt_old, j₀, hj₀, hj₀u⟩
          · left
            refine ⟨(htop'_iff x).mpr (Or.inr ⟨htx_old, hxs⟩), fun j hj hja hmem => ?_⟩
            rw [hs'_bloss_len] at hj
            by_cases hjl : j < s.blossoms.length
            · rw [hs'_bloss_old j hjl] at hja hmem
              exact hno j hjl hja hmem
            · have hjeq : j = s.blossoms.length := by omega
              subst hjeq
              rw [hs'_bloss_new] at hmem
              exact hxs hmem
          · right
            have hnt' : isTopBlossom n s' x = false := by
              rw [Bool.eq_false_iff]
              intro htx
              rcases (htop'_iff x).mp htx with rfl | ⟨ht_old, _⟩
              · have hlt : newId < newId := by rcases hx_old with h1 | ⟨_, h2, _⟩ <;> omega
                exact Nat.lt_irrefl _ hlt
              · rw [ht_old] at hnt_old; cases hnt_old
            refine ⟨hnt', j₀, ⟨by rw [hs'_bloss_len]; omega,
              by rw [hs'_bloss_old j₀ hj₀.1]; exact hj₀.2.1,
              by rw [hs'_bloss_old j₀ hj₀.1]; exact hj₀.2.2⟩, ?_⟩
            rintro j ⟨hj, hja, hjmem⟩
            rw [hs'_bloss_len] at hj
            by_cases hjl : j < s.blossoms.length
            · rw [hs'_bloss_old j hjl] at hja hjmem
              exact hj₀u j ⟨hjl, hja, hjmem⟩
            · have hjeq : j = s.blossoms.length := by omega
              subst hjeq
              rw [hs'_bloss_new] at hjmem
              exact absurd hjmem hxs
  -- Indexing `subs` and proving `BlossomValid n c s' s.blossoms.length`:
  have hsubs_getD_0 : subs.getD 0 0 = lca := rfl
  have hsubs_getD_U : ∀ m, 1 ≤ m → m ≤ a → subs.getD m 0 = pu.getD (a - m) 0 := by
    intro m hm1 hma
    cases m with
    | zero => omega
    | succ m' =>
      change (armU ++ armV).getD m' 0 = pu.getD (a - (m' + 1)) 0
      rw [getD_append_left armU armV m' 0 (by omega), harmU_getD m' (by omega)]
      congr 1; omega
  have hsubs_getD_V : ∀ m, a + 1 ≤ m → m ≤ a + b → subs.getD m 0 = pv.getD (m - a - 1) 0 := by
    intro m hm1 hmb
    cases m with
    | zero => omega
    | succ m' =>
      change (armU ++ armV).getD m' 0 = pv.getD (m' + 1 - a - 1) 0
      rw [getD_append_right armU armV m' 0 (by omega), harmV_getD (m' - a) (by omega)]
      congr 1; omega
  obtain ⟨depth, hdepth⟩ := h.forest
  -- Helper extracting `treeEdge` properties for `pu.getD k 0` (`k < a`) or `pv.getD k 0` (`k < b`):
  have hpu_edge_spec : ∀ k < a,
      let (p, q) := (s.treeEdge.getD (pu.getD k 0) none).getD (0, 0)
      p ∈ vertsOf n s.blossoms (pu.getD (k + 1) 0) ∧
      q ∈ vertsOf n s.blossoms (pu.getD k 0) ∧
      reducedCost c s.y s.blossoms p q = 0 ∧
      (k % 2 = 0 → s.mate.getD p none = some q ∧ s.mate.getD q none = some p) := by
    intro k hk
    obtain ⟨p, q, hte, hpn, hqin, hptop, _⟩ := hpu.2.2.2.1 k (by omega)
    rw [hte]; dsimp only [Option.getD_some]
    have hpin : p ∈ vertsOf n s.blossoms (pu.getD (k + 1) 0) :=
      hptop ▸ (h.base.top_inv.2.1 p hpn).2
    have hmemk : pu.getD k 0 ∈ pu := by
      rw [getD_eq_getElem_of_lt pu k 0 (by omega)]; exact List.getElem_mem _
    have hfk := hdepth _ (hpu.2.2.1 _ hmemk).1
    have hlblk := (hpu.2.2.2.2.2.2.2 hlu).2 k (by omega)
    by_cases hev : k % 2 = 0
    · simp only [hev, ↓reduceIte] at hlblk
      rcases hfk.2.2.1 hlblk with ⟨hn, _⟩ | ⟨p', q', hte', _, _, _, _, _, hpm⟩
      · rw [hn] at hte; cases hte
      · rw [hte] at hte'
        simp only [Option.some.injEq, Prod.mk.injEq] at hte'
        rcases hte' with ⟨rfl, rfl⟩
        have hqm := (h.base.mate_ok.2 p hpn q hpm).2.2
        exact ⟨hpin, hqin, h.base.mate_tight p hpn q hpm, fun _ => ⟨hpm, hqm⟩⟩
    · simp only [hev, ↓reduceIte] at hlblk
      obtain ⟨⟨p', q', hte', _, _, _, _, _, hrcpq⟩, _⟩ := hfk.2.2.2 hlblk
      rw [hte] at hte'
      simp only [Option.some.injEq, Prod.mk.injEq] at hte'
      rcases hte' with ⟨rfl, rfl⟩
      exact ⟨hpin, hqin, hrcpq, fun h0 => absurd h0 hev⟩
  have hpv_edge_spec : ∀ k < b,
      let (p, q) := (s.treeEdge.getD (pv.getD k 0) none).getD (0, 0)
      p ∈ vertsOf n s.blossoms (pv.getD (k + 1) 0) ∧
      q ∈ vertsOf n s.blossoms (pv.getD k 0) ∧
      reducedCost c s.y s.blossoms q p = 0 ∧
      (k % 2 = 0 → s.mate.getD q none = some p ∧ s.mate.getD p none = some q) := by
    intro k hk
    obtain ⟨p, q, hte, hpn, hqin, hptop, _⟩ := hpv.2.2.2.1 k (by omega)
    rw [hte]; dsimp only [Option.getD_some]
    have hpin : p ∈ vertsOf n s.blossoms (pv.getD (k + 1) 0) :=
      hptop ▸ (h.base.top_inv.2.1 p hpn).2
    have hmemk : pv.getD k 0 ∈ pv := by
      rw [getD_eq_getElem_of_lt pv k 0 (by omega)]; exact List.getElem_mem _
    have hfk := hdepth _ (hpv.2.2.1 _ hmemk).1
    have hlblk := (hpv.2.2.2.2.2.2.2 hlv).2 k (by omega)
    have hqn : q < n := by
      obtain ⟨v₀, hv₀, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp (hpv.2.2.1 _ hmemk).1
      exact (active_verts_props h.base _ (hv₀eq ▸ (h.base.top_inv.2.1 v₀ hv₀).1)).2.1 q hqin
    by_cases hev : k % 2 = 0
    · simp only [hev, ↓reduceIte] at hlblk
      rcases hfk.2.2.1 hlblk with ⟨hn, _⟩ | ⟨p', q', hte', _, _, _, _, _, hpm⟩
      · rw [hn] at hte; cases hte
      · rw [hte] at hte'
        simp only [Option.some.injEq, Prod.mk.injEq] at hte'
        rcases hte' with ⟨rfl, rfl⟩
        have hqm := (h.base.mate_ok.2 p hpn q hpm).2.2
        exact ⟨hpin, hqin, h.base.mate_tight q hqn p hqm, fun _ => ⟨hqm, hpm⟩⟩
    · simp only [hev, ↓reduceIte] at hlblk
      obtain ⟨⟨p', q', hte', _, _, _, _, _, hrcpq⟩, _⟩ := hfk.2.2.2 hlblk
      rw [hte] at hte'
      simp only [Option.some.injEq, Prod.mk.injEq] at hte'
      rcases hte' with ⟨rfl, rfl⟩
      have hrcqp : reducedCost c s.y s.blossoms q p = 0 := by
        rw [reducedCost_symm (hsym q hqn p hpn)]; exact hrcpq
      exact ⟨hpin, hqin, hrcqp, fun h0 => absurd h0 hev⟩
  -- `edges.getD m (0, 0)` values in each segment:
  have hedgesU_len : edgesU.length = a := by simp [edgesU, a]
  have hedges_getD_U : ∀ m < a,
      edges.getD m (0, 0) = (s.treeEdge.getD (pu.getD (a - 1 - m) 0) none).getD (0, 0) := by
    intro m hm
    rw [show edges = (edgesU ++ [(u, v)]) ++ edgesV by rfl,
      getD_append_left (edgesU ++ [(u, v)]) edgesV m (0, 0) (by simp [hedgesU_len]; omega),
      getD_append_left edgesU [(u, v)] m (0, 0) (by omega),
      getD_eq_getElem_of_lt edgesU m (0, 0) (by omega)]
    dsimp only [edgesU]
    rw [List.getElem_map, ← getD_eq_getElem_of_lt armU m 0 hm, harmU_getD m hm]
  have hedges_getD_uv : edges.getD a (0, 0) = (u, v) := by
    rw [show edges = (edgesU ++ [(u, v)]) ++ edgesV by rfl,
      getD_append_left (edgesU ++ [(u, v)]) edgesV a (0, 0) (by simp [hedgesU_len]),
      getD_append_right edgesU [(u, v)] a (0, 0) (by omega),
      show a - edgesU.length = 0 by omega]; rfl
  have hedges_getD_V : ∀ m, a + 1 ≤ m → m < 1 + a + b →
      edges.getD m (0, 0) =
        let e := (s.treeEdge.getD (pv.getD (m - a - 1) 0) none).getD (0, 0)
        (e.2, e.1) := by
    intro m hm1 hm2
    rw [show edges = (edgesU ++ [(u, v)]) ++ edgesV by rfl,
      getD_append_right (edgesU ++ [(u, v)]) edgesV m (0, 0) (by simp [hedgesU_len]; omega)]
    have hidx_eq : m - (edgesU ++ [(u, v)]).length = m - a - 1 := by
      simp [hedgesU_len]; omega
    rw [hidx_eq, getD_eq_getElem_of_lt edgesV (m - a - 1) (0, 0) (by simp [edgesV]; omega)]
    dsimp only [edgesV]
    rw [List.getElem_map, ← getD_eq_getElem_of_lt armV (m - a - 1) 0 (by omega),
      harmV_getD (m - a - 1) (by omega)]
  have hrc_uv : reducedCost c s.y s.blossoms u v = 0 := by
    rw [reducedCost_of_top_ne h.base hne_top]; exact hrc_raw
  have hbloss_valid' : ∀ i < s'.blossoms.length,
      (s'.blossoms.getD i defaultBlossom).active = true → BlossomValid n c s' i := by
    intro i hi hia
    rw [hs'_bloss_len] at hi
    by_cases hil : i < s.blossoms.length
    · rw [hs'_bloss_old i hil] at hia
      have hbv := h.base.bloss_valid i hil hia
      simp only [blossomValid_iff] at hbv ⊢
      rw [hs'_bloss_old i hil, hs'_mate]
      set Bi := s.blossoms.getD i defaultBlossom
      refine ⟨hbv.1, hbv.2.1, hbv.2.2.1, hbv.2.2.2.1, ?_, ?_, hbv.2.2.2.2.2.2.1, ?_, ?_,
        hbv.2.2.2.2.2.2.2.2.2.1, hbv.2.2.2.2.2.2.2.2.2.2⟩
      · intro sub hsub
        have hs := hbv.2.2.2.2.1 sub hsub
        exact ⟨hs.1, (hact'_iff sub).mpr (Or.inr hs.2)⟩
      · refine hbv.2.2.2.2.2.1.imp_of_mem fun {b₁ b₂} hb₁ hb₂ hdisj x hx₁ hx₂ => ?_
        have hlt1 : b₁ < newId := by have := (hbv.2.2.2.2.1 b₁ hb₁).1; omega
        have hlt2 : b₂ < newId := by have := (hbv.2.2.2.2.1 b₂ hb₂).1; omega
        rw [hvertsOf_old b₁ hlt1] at hx₁
        rw [hvertsOf_old b₂ hlt2] at hx₂
        exact hdisj x hx₁ hx₂
      · intro x
        rw [hbv.2.2.2.2.2.2.2.1 x]
        constructor
        · rintro ⟨sub, hsub, hxsub⟩
          have hlt : sub < newId := by have := (hbv.2.2.2.2.1 sub hsub).1; omega
          exact ⟨sub, hsub, by rw [hvertsOf_old sub hlt]; exact hxsub⟩
        · rintro ⟨sub, hsub, hxsub⟩
          have hlt : sub < newId := by have := (hbv.2.2.2.2.1 sub hsub).1; omega
          exact ⟨sub, hsub, by rwa [hvertsOf_old sub hlt] at hxsub⟩
      · intro m hm
        have he := hbv.2.2.2.2.2.2.2.2.1 m hm
        have hsubm_mem : Bi.subs.getD m 0 ∈ Bi.subs := by
          rw [getD_eq_getElem_of_lt _ m 0 hm]; exact List.getElem_mem _
        have hsubn_mem : Bi.subs.getD ((m + 1) % Bi.subs.length) 0 ∈ Bi.subs := by
          rw [getD_eq_getElem_of_lt _ _ 0 (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
        have hltm : Bi.subs.getD m 0 < newId := by
          have := (hbv.2.2.2.2.1 _ hsubm_mem).1; omega
        have hltn : Bi.subs.getD ((m + 1) % Bi.subs.length) 0 < newId := by
          have := (hbv.2.2.2.2.1 _ hsubn_mem).1; omega
        rw [hvertsOf_old _ hltm, hvertsOf_old _ hltn, hrc_eq]
        exact he
    · have hieq : i = s.blossoms.length := by omega
      subst hieq
      simp only [blossomValid_iff]
      rw [hs'_bloss_new, hs'_mate]
      dsimp only [newB]
      refine ⟨by omega, ⟨(a + b) / 2, by omega⟩, hedges_len, hsubs_nodup, ?_, ?_,
        hverts_nodup, ?_, ?_, ?_, le_rfl, ⟨0, rfl⟩⟩
      · intro sub hsub
        have hs := hsubs_act sub hsub
        exact ⟨hs.1, (hact'_iff sub).mpr (Or.inr hs.2)⟩
      · refine hsubs_disj.imp_of_mem fun {b₁ b₂} hb₁ hb₂ hdisj x hx₁ hx₂ => ?_
        rw [hvertsOf_old b₁ (hsubs_act b₁ hb₁).1] at hx₁
        rw [hvertsOf_old b₂ (hsubs_act b₂ hb₂).1] at hx₂
        exact hdisj x hx₁ hx₂
      · intro x
        rw [hverts_mem x]
        constructor
        · rintro ⟨sub, hsub, hxsub⟩
          exact ⟨sub, hsub, by rw [hvertsOf_old sub (hsubs_act sub hsub).1]; exact hxsub⟩
        · rintro ⟨sub, hsub, hxsub⟩
          exact ⟨sub, hsub, by rwa [hvertsOf_old sub (hsubs_act sub hsub).1] at hxsub⟩
      · -- Cycle edge tightness and endpoints for `m < subs.length = 1 + a + b`:
        intro m hm
        have hm' : m < 1 + a + b := by omega
        have hsubm_lt : subs.getD m 0 < newId := (hsubs_act _ (by
          rw [getD_eq_getElem_of_lt subs m 0 hm]; exact List.getElem_mem _)).1
        have hsubn_lt : subs.getD ((m + 1) % subs.length) 0 < newId := (hsubs_act _ (by
          rw [getD_eq_getElem_of_lt subs _ 0 (Nat.mod_lt _ (by omega))]
          exact List.getElem_mem _)).1
        rw [hvertsOf_old _ hsubm_lt, hvertsOf_old _ hsubn_lt, hrc_eq]
        by_cases hma : m < a
        · rw [hedges_getD_U m hma]
          have hspec := hpu_edge_spec (a - 1 - m) (by omega)
          have hsub_cur : subs.getD m 0 = pu.getD (a - 1 - m + 1) 0 := by
            by_cases hm0 : m = 0
            · subst hm0; rw [hsubs_getD_0, show a - 1 - 0 + 1 = a by omega, hpu_a]
            · rw [hsubs_getD_U m (by omega) (by omega)]; congr 1; omega
          have hsub_nxt : subs.getD ((m + 1) % subs.length) 0 = pu.getD (a - 1 - m) 0 := by
            rw [Nat.mod_eq_of_lt (by omega), hsubs_getD_U (m + 1) (by omega) (by omega)]
            congr 1; omega
          rw [hsub_cur, hsub_nxt]
          exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
        · by_cases hmeqa : m = a
          · subst hmeqa
            rw [hedges_getD_uv]
            have hsub_cur : subs.getD a 0 = bu := by
              by_cases ha0 : a = 0
              · rw [ha0, hsubs_getD_0, ← hpu_a, ha0, hpu0]
              · rw [hsubs_getD_U a (by omega) le_rfl, Nat.sub_self, hpu0]
            have hsub_nxt : subs.getD ((a + 1) % subs.length) 0 = bv := by
              by_cases hb0 : b = 0
              · rw [show subs.length = a + 1 by omega, Nat.mod_self, hsubs_getD_0, ← hpv_b, hb0,
                  hpv0]
              · rw [Nat.mod_eq_of_lt (by omega), hsubs_getD_V (a + 1) le_rfl (by omega),
                  show a + 1 - a - 1 = 0 by omega, hpv0]
            rw [hsub_cur, hsub_nxt]
            exact ⟨(h.base.top_inv.2.1 u hu).2, (h.base.top_inv.2.1 v hv).2, hrc_uv⟩
          · have hm_ge : a + 1 ≤ m := by omega
            rw [hedges_getD_V m hm_ge hm']
            have hspec := hpv_edge_spec (m - a - 1) (by omega)
            have hsub_cur : subs.getD m 0 = pv.getD (m - a - 1) 0 :=
              hsubs_getD_V m hm_ge (by omega)
            have hsub_nxt : subs.getD ((m + 1) % subs.length) 0 = pv.getD (m - a - 1 + 1) 0 := by
              by_cases hlast : m + 1 = subs.length
              · rw [hlast, Nat.mod_self, hsubs_getD_0, show m - a - 1 + 1 = b by omega, hpv_b]
              · rw [Nat.mod_eq_of_lt (by omega), hsubs_getD_V (m + 1) (by omega) (by omega)]
                congr 1; omega
            rw [hsub_cur, hsub_nxt]
            exact ⟨hspec.2.1, hspec.1, hspec.2.2.1⟩
      · -- Matched odd-indexed cycle edges `2 * t + 1`:
        intro t ht
        have hm_lt : 2 * t + 1 < 1 + a + b := by omega
        by_cases hma : 2 * t + 1 < a
        · rw [hedges_getD_U (2 * t + 1) hma]
          have hspec := hpu_edge_spec (a - 1 - (2 * t + 1)) (by omega)
          exact hspec.2.2.2 (by omega)
        · have hm_ge : a + 1 ≤ 2 * t + 1 := by omega
          rw [hedges_getD_V (2 * t + 1) hm_ge hm_lt]
          have hspec := hpv_edge_spec (2 * t + 1 - a - 1) (by omega)
          exact hspec.2.2.2 (by omega)
  -- `EdmondsBaseInv n c s'`:
  have hbase' : EdmondsBaseInv n c s' :=
    { mate_ok := by rw [hs'_mate]; exact h.base.mate_ok
      y_len := by rw [hs'_y]; exact h.base.y_len
      lbl_len := by rw [hs'_lbl, hs'_bloss_len, List.length_append, h.base.lbl_len]; simp; omega
      te_len := by rw [hs'_te, hs'_bloss_len, List.length_append, h.base.te_len]; simp; omega
      bloss_valid := hbloss_valid'
      top_inv := htop_inv'
      dual_feas := fun x hx z hz hxz => by rw [hrc_eq]; exact h.base.dual_feas x hx z hz hxz
      mate_tight := fun x hx z hmz => by
        rw [hs'_mate] at hmz; rw [hrc_eq]; exact h.base.mate_tight x hx z hmz
      unmatched_y_nonneg := fun x hx hmx => by
        rw [hs'_mate] at hmx; rw [hs'_y]; exact h.base.unmatched_y_nonneg x hx hmx
      unmatched_parity := fun x hx z hz hmx hmz => by
        rw [hs'_mate] at hmx hmz; rw [hs'_y]; exact h.base.unmatched_parity x hx z hz hmx hmz }
  -- Helper lemmas for `s'.label` and `s'.treeEdge`:
  have hs'_lbl_old : ∀ x < newId, s'.label.getD x 0 = s.label.getD x 0 := by
    intro x hx
    rw [hs'_lbl, getD_append_left s.label [1] x 0 (by rw [h.base.lbl_len]; exact hx)]
  have hs'_lbl_new : s'.label.getD newId 0 = 1 := by
    rw [hs'_lbl, getD_append_right s.label [1] newId 0 (by rw [h.base.lbl_len]),
      show newId - s.label.length = 0 by rw [h.base.lbl_len]; omega]; rfl
  have hs'_te_old : ∀ x < newId, s'.treeEdge.getD x none = s.treeEdge.getD x none := by
    intro x hx
    rw [hs'_te, getD_append_left s.treeEdge _ x none (by rw [h.base.te_len]; exact hx)]
  have hs'_te_new : s'.treeEdge.getD newId none = s.treeEdge.getD lca none := by
    rw [hs'_te, getD_append_right s.treeEdge _ newId none (by rw [h.base.te_len]),
      show newId - s.treeEdge.length = 0 by rw [h.base.te_len]; omega]; rfl
  -- Depth bound: every `x ∈ subs` has `depth lca ≤ depth x`!
  have hdepth_subs : ∀ x ∈ subs, depth lca ≤ depth x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_rfl
    · rcases List.mem_append.mp hmem with hxU | hxV
      · have hxP : x ∈ prefU := List.mem_reverse.mp hxU
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxP
        have hku : pu.getD k 0 = x := by
          rw [← hprefU_getD k (by omega), getD_eq_getElem_of_lt prefU k 0 hk]; exact hkx
        have hlt := depth_strict_dec_on_path h hdepth hbu_top (Or.inl hlu) k a (by omega) ha_lt
        rw [hpu_a, hku] at hlt
        exact le_of_lt hlt
      · obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxV
        have hkv : pv.getD k 0 = x := by
          rw [← harmV_getD k (by omega), getD_eq_getElem_of_lt armV k 0 hk]; exact hkx
        have hlt := depth_strict_dec_on_path h hdepth hbv_top (Or.inl hlv) k b (by omega) hb_lt
        rw [hpv_b, hkv] at hlt
        exact le_of_lt hlt
  -- Every `T`-blossom in `subs` already has its unique `S`-child inside `subs`:
  have ht_child_in_subs : ∀ bT ∈ subs, s.label.getD bT 0 = 2 →
      ∀ c', isTopBlossom n s c' = true →
        (∃ p q, s.treeEdge.getD c' none = some (p, q) ∧ s.top.getD p p = bT) →
        c' ∈ subs := by
    intro bT hbT hbT2 c' hc'_top hparent
    rcases List.mem_cons.mp hbT with rfl | hmem
    · omega
    · rcases List.mem_append.mp hmem with hU | hV
      · have hxP : bT ∈ prefU := List.mem_reverse.mp hU
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxP
        have hku : pu.getD k 0 = bT := by
          rw [← hprefU_getD k (by omega), getD_eq_getElem_of_lt prefU k 0 hk]; exact hkx
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, hpu0] at hku; rw [← hku] at hbT2; omega
        obtain ⟨p₁, q₁, hte₁, _, _, hp₁top, _⟩ := hpu.2.2.2.1 (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega, hku] at hp₁top
        have hcmem : pu.getD (k - 1) 0 ∈ pu := by
          rw [getD_eq_getElem_of_lt pu (k - 1) 0 (by omega)]; exact List.getElem_mem _
        have hceq := unique_tBlossom_child h (hsubs_mem bT hbT).1 hbT2 hc'_top
          (hpu.2.2.1 _ hcmem).1 hparent.choose_spec.choose_spec.1 hparent.choose_spec.choose_spec.2
          hte₁ hp₁top
        rw [hceq]
        apply List.mem_cons_of_mem lca
        apply List.mem_append_left
        rw [List.mem_reverse, ← hprefU_getD (k - 1) (by omega),
          getD_eq_getElem_of_lt prefU (k - 1) 0 (by omega)]
        exact List.getElem_mem _
      · obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hV
        have hkv : pv.getD k 0 = bT := by
          rw [← harmV_getD k (by omega), getD_eq_getElem_of_lt armV k 0 hk]; exact hkx
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, hpv0] at hkv; rw [← hkv] at hbT2; omega
        obtain ⟨p₁, q₁, hte₁, _, _, hp₁top, _⟩ := hpv.2.2.2.1 (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega, hkv] at hp₁top
        have hcmem : pv.getD (k - 1) 0 ∈ pv := by
          rw [getD_eq_getElem_of_lt pv (k - 1) 0 (by omega)]; exact List.getElem_mem _
        have hceq := unique_tBlossom_child h (hsubs_mem bT hbT).1 hbT2 hc'_top
          (hpv.2.2.1 _ hcmem).1 hparent.choose_spec.choose_spec.1 hparent.choose_spec.choose_spec.2
          hte₁ hp₁top
        rw [hceq]
        apply List.mem_cons_of_mem lca
        apply List.mem_append_right
        rw [← harmV_getD (k - 1) (by omega), getD_eq_getElem_of_lt armV (k - 1) 0 (by omega)]
        exact List.getElem_mem _
  -- Every `S`-blossom in `armU ++ armV` has its `T`-parent ALSO inside `subs`:
  have hs_parent_in_subs : ∀ c' ∈ armU ++ armV, s.label.getD c' 0 = 1 →
      ∀ p q, s.treeEdge.getD c' none = some (p, q) → s.top.getD p p ∈ subs := by
    intro c' hc' hc'1 p q hte
    rcases List.mem_append.mp hc' with hU | hV
    · have hxP : c' ∈ prefU := List.mem_reverse.mp hU
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxP
      have hku : pu.getD k 0 = c' := by
        rw [← hprefU_getD k (by omega), getD_eq_getElem_of_lt prefU k 0 hk]; exact hkx
      obtain ⟨p', q', hte', _, _, hp'top, _⟩ := hpu.2.2.2.1 k (by omega)
      rw [hku, hte] at hte'
      simp only [Option.some.injEq, Prod.mk.injEq] at hte'
      rcases hte' with ⟨rfl, rfl⟩
      rw [hp'top]
      have hk_even : k % 2 = 0 := by
        have hl := (hpu.2.2.2.2.2.2.2 hlu).2 k (by omega)
        rw [hku, hc'1] at hl
        by_cases he : k % 2 = 0
        · exact he
        · simp only [he, ↓reduceIte] at hl; omega
      have hk1_lt : k + 1 < a := by omega
      apply List.mem_cons_of_mem lca
      apply List.mem_append_left
      rw [List.mem_reverse, ← hprefU_getD (k + 1) hk1_lt,
        getD_eq_getElem_of_lt prefU (k + 1) 0 (by omega)]
      exact List.getElem_mem _
    · obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hV
      have hkv : pv.getD k 0 = c' := by
        rw [← harmV_getD k (by omega), getD_eq_getElem_of_lt armV k 0 hk]; exact hkx
      obtain ⟨p', q', hte', _, _, hp'top, _⟩ := hpv.2.2.2.1 k (by omega)
      rw [hkv, hte] at hte'
      simp only [Option.some.injEq, Prod.mk.injEq] at hte'
      rcases hte' with ⟨rfl, rfl⟩
      rw [hp'top]
      have hk_even : k % 2 = 0 := by
        have hl := (hpv.2.2.2.2.2.2.2 hlv).2 k (by omega)
        rw [hkv, hc'1] at hl
        by_cases he : k % 2 = 0
        · exact he
        · simp only [he, ↓reduceIte] at hl; omega
      have hk1_lt : k + 1 < b := by omega
      apply List.mem_cons_of_mem lca
      apply List.mem_append_right
      rw [← harmV_getD (k + 1) hk1_lt, getD_eq_getElem_of_lt armV (k + 1) 0 (by omega)]
      exact List.getElem_mem _
  -- `EdmondsPhaseInv n c s'`:
  have hphase' : EdmondsPhaseInv n c s' := by
    refine ⟨hbase', by rw [hs'_aug]; exact h.not_aug, ?_, ?_⟩
    · -- `st_parity`: every vertex in `S' ∪ T'` was ALREADY in `S ∪ T` in `s`!
      intro x hx z hz hlx hlz
      rw [hs'_y]
      have hwas : ∀ w < n,
          (s'.label.getD (s'.top.getD w w) 0 = 1 ∨ s'.label.getD (s'.top.getD w w) 0 = 2) →
          (s.label.getD (s.top.getD w w) 0 = 1 ∨ s.label.getD (s.top.getD w w) 0 = 2) := by
        intro w hw hlw
        rw [hs'_top_getD w hw] at hlw
        by_cases hmem : s.top.getD w w ∈ subs
        · exact (hsubs_mem _ hmem).2
        · simp only [hmem, ↓reduceIte] at hlw
          have hlt : s.top.getD w w < newId := by
            rcases (h.base.top_inv.2.1 w hw).1 with h1 | ⟨_, h2, _⟩ <;> omega
          rwa [hs'_lbl_old _ hlt] at hlw
      exact h.st_parity x hx z hz (hwas x hx hlx) (hwas z hz hlz)
    · -- `forest` witnessed by `depth' b := if b = newId then depth lca else depth b`:
      refine ⟨fun x => if x = newId then depth lca else depth x, ?_⟩
      intro x htx
      rcases (htop'_iff x).mp htx with rfl | ⟨htx_old, hx_not_subs⟩
      · -- Case `x = newId`: `label = 1`, `treeEdge = s.treeEdge[lca]`.
        rw [hs'_lbl_new, hs'_te_new, hvertsOf_new, hs'_mate]
        refine ⟨Or.inr (Or.inl rfl), fun h0 => by omega, fun _ => ?_, fun h2 => by omega⟩
        have hflca := hdepth lca (hsubs_mem lca List.mem_cons_self).1
        rcases hflca.2.2.1 hlca_S with ⟨hte, base, hbin, hbm⟩ |
            ⟨p, q, hte, hpn, hqin, hpne, hpl2, hdp, hpm⟩
        · left
          exact ⟨hte, base, (hverts_mem base).mpr ⟨lca, List.mem_cons_self, hbin⟩, hbm⟩
        · right
          have hp_not_subs : s.top.getD p p ∉ subs := fun hmem =>
            not_le_of_gt hdp (hdepth_subs _ hmem)
          have hp_lt : s.top.getD p p < newId := by
            rcases (h.base.top_inv.2.1 p hpn).1 with h1 | ⟨_, h2, _⟩ <;> omega
          have hp_ne_new : s.top.getD p p ≠ newId := by omega
          refine ⟨p, q, hte, hpn, (hverts_mem q).mpr ⟨lca, List.mem_cons_self, hqin⟩, ?_, ?_, ?_,
            hpm⟩
          · rw [hs'_top_getD p hpn]; simp only [hp_not_subs, ↓reduceIte]; exact hp_ne_new
          · rw [hs'_top_getD p hpn]; simp only [hp_not_subs, ↓reduceIte]
            rw [hs'_lbl_old _ hp_lt]; exact hpl2
          · rw [hs'_top_getD p hpn]; simp only [hp_not_subs, ↓reduceIte]
            simp only [hp_ne_new, ↓reduceIte]; exact hdp
      · -- Case `x ≠ newId`: top-level in `s` and `x ∉ subs`.
        obtain ⟨w₀, hw₀, hw₀x⟩ := isTopBlossom_eq_true_iff.mp htx_old
        have hx_lt : x < newId := by
          rcases hw₀x ▸ (h.base.top_inv.2.1 w₀ hw₀).1 with h1 | ⟨_, h2, _⟩ <;> omega
        have hx_ne : x ≠ newId := by omega
        have hfx := hdepth x htx_old
        rw [hs'_lbl_old x hx_lt, hs'_te_old x hx_lt, hvertsOf_old x hx_lt, hs'_mate]
        refine ⟨hfx.1, ?_, ?_, ?_⟩
        · -- `label = 0` (`Free`):
          intro hl0
          obtain ⟨hte, a₀, w, hain, ham, hwne, hwl0⟩ := hfx.2.1 hl0
          have ha_lt := (active_verts_props h.base x
            (hw₀x ▸ (h.base.top_inv.2.1 w₀ hw₀).1)).2.1 a₀ hain
          have hw_lt := (h.base.mate_ok.2 a₀ ha_lt w ham).1
          have hw_not_subs : s.top.getD w w ∉ subs := fun hmem => by
            rcases (hsubs_mem _ hmem).2 with h1 | h2 <;> omega
          have hwt_lt : s.top.getD w w < newId := by
            rcases (h.base.top_inv.2.1 w hw_lt).1 with h1 | ⟨_, h2, _⟩ <;> omega
          refine ⟨hte, a₀, w, hain, ham, ?_, ?_⟩
          · rw [hs'_top_getD w hw_lt]; simp only [hw_not_subs, ↓reduceIte]; exact hwne
          · rw [hs'_top_getD w hw_lt]; simp only [hw_not_subs, ↓reduceIte]
            rw [hs'_lbl_old _ hwt_lt]; exact hwl0
        · -- `label = 1` (`S`):
          intro hl1
          rcases hfx.2.2.1 hl1 with ⟨hte, base, hbin, hbm⟩ |
              ⟨p, q, hte, hpn, hqin, hpne, hpl2, hdp, hpm⟩
          · exact Or.inl ⟨hte, base, hbin, hbm⟩
          · right
            have hp_not_subs : s.top.getD p p ∉ subs := fun hmem =>
              hx_not_subs (ht_child_in_subs _ hmem hpl2 x htx_old ⟨p, q, hte, rfl⟩)
            have hp_lt : s.top.getD p p < newId := by
              rcases (h.base.top_inv.2.1 p hpn).1 with h1 | ⟨_, h2, _⟩ <;> omega
            have hp_ne_new : s.top.getD p p ≠ newId := by omega
            refine ⟨p, q, hte, hpn, hqin, ?_, ?_, ?_, hpm⟩
            · rw [hs'_top_getD p hpn]; simp only [hp_not_subs, ↓reduceIte]; exact hpne
            · rw [hs'_top_getD p hpn]; simp only [hp_not_subs, ↓reduceIte]
              rw [hs'_lbl_old _ hp_lt]; exact hpl2
            · rw [hs'_top_getD p hpn]; simp only [hp_not_subs, ↓reduceIte]
              simp only [hp_ne_new, hx_ne, ↓reduceIte]; exact hdp
        · -- `label = 2` (`T`):
          intro hl2
          obtain ⟨⟨p, q, hte, hpn, hqin, hpne, hpl1, hdp, hrcpq⟩,
              ⟨a₀, w, hain, ham, hwne, hwl1, htew⟩⟩ := hfx.2.2.2 hl2
          have ha_lt := (active_verts_props h.base x
            (hw₀x ▸ (h.base.top_inv.2.1 w₀ hw₀).1)).2.1 a₀ hain
          have hw_lt := (h.base.mate_ok.2 a₀ ha_lt w ham).1
          constructor
          · -- Incoming `S`-parent edge `(p, q)`:
            refine ⟨p, q, hte, hpn, hqin, ?_, ?_, ?_, by rw [hrc_eq]; exact hrcpq⟩
            · rw [hs'_top_getD p hpn]
              by_cases hpm : s.top.getD p p ∈ subs
              · simp only [hpm, ↓reduceIte]; exact Ne.symm hx_ne
              · simp only [hpm, ↓reduceIte]; exact hpne
            · rw [hs'_top_getD p hpn]
              by_cases hpm : s.top.getD p p ∈ subs
              · simp only [hpm, ↓reduceIte]; exact hs'_lbl_new
              · simp only [hpm, ↓reduceIte]
                have hp_lt : s.top.getD p p < newId := by
                  rcases (h.base.top_inv.2.1 p hpn).1 with h1 | ⟨_, h2, _⟩ <;> omega
                rw [hs'_lbl_old _ hp_lt]; exact hpl1
            · rw [hs'_top_getD p hpn]
              by_cases hpm : s.top.getD p p ∈ subs
              · simp only [hpm, hx_ne, ↓reduceIte]
                exact lt_of_le_of_lt (hdepth_subs _ hpm) hdp
              · have hp_lt : s.top.getD p p < newId := by
                  rcases (h.base.top_inv.2.1 p hpn).1 with h1 | ⟨_, h2, _⟩ <;> omega
                have hp_ne_new : s.top.getD p p ≠ newId := by omega
                simp only [hpm, hp_ne_new, hx_ne, ↓reduceIte]; exact hdp
          · -- Outgoing matched `S`-child `(a₀, w)`:
            refine ⟨a₀, w, hain, ham, ?_, ?_, ?_⟩
            · rw [hs'_top_getD w hw_lt]
              by_cases hwm : s.top.getD w w ∈ subs
              · simp only [hwm, ↓reduceIte]; exact Ne.symm hx_ne
              · simp only [hwm, ↓reduceIte]; exact hwne
            · rw [hs'_top_getD w hw_lt]
              by_cases hwm : s.top.getD w w ∈ subs
              · simp only [hwm, ↓reduceIte]; exact hs'_lbl_new
              · simp only [hwm, ↓reduceIte]
                have hwt_lt : s.top.getD w w < newId := by
                  rcases (h.base.top_inv.2.1 w hw_lt).1 with h1 | ⟨_, h2, _⟩ <;> omega
                rw [hs'_lbl_old _ hwt_lt]; exact hwl1
            · rw [hs'_top_getD w hw_lt]
              by_cases hwm : s.top.getD w w ∈ subs
              · simp only [hwm, ↓reduceIte]
                -- `s.top[w]` must be `lca` (otherwise its `T`-parent `x` would be in `subs`!).
                have hwlca : s.top.getD w w = lca := by
                  rcases List.mem_cons.mp hwm with heq | hmem
                  · exact heq
                  · exfalso
                    have hax : s.top.getD a₀ a₀ = x :=
                      h.base.top_inv.2.2.1 a₀ ha_lt x htx_old hain
                    exact hx_not_subs (hax ▸ hs_parent_in_subs _ hmem hwl1 a₀ w htew)
                rw [hs'_te_new, ← hwlca]; exact htew
              · simp only [hwm, ↓reduceIte]
                have hwt_lt : s.top.getD w w < newId := by
                  rcases (h.base.top_inv.2.1 w hw_lt).1 with h1 | ⟨_, h2, _⟩ <;> omega
                rw [hs'_te_old _ hwt_lt]; exact htew
  -- `activeBlossomCount s' = activeBlossomCount s + 1`:
  have hact_cnt : activeBlossomCount s' = activeBlossomCount s + 1 := by
    simp only [activeBlossomCount_eq]
    rw [hs'_bloss, List.filter_append]
    simp only [List.filter_cons, newB, ↓reduceIte, List.filter_nil, List.length_append,
      List.length_singleton]
  -- `sVertCount n s + 1 ≤ sVertCount n s'`:
  -- Every previously `S` vertex remains `S`, and at least one `T`-blossom in `subs` turns `S`!
  have hs_inc : sVertCount n s + 1 ≤ sVertCount n s' := by
    -- Find a `T`-blossom in `subs`:
    have hexT : ∃ bT ∈ subs, s.label.getD bT 0 = 2 := by
      by_cases ha2 : 2 ≤ a
      · refine ⟨pu.getD 1 0, ?_, ?_⟩
        · apply List.mem_cons_of_mem lca; apply List.mem_append_left
          rw [List.mem_reverse, ← hprefU_getD 1 (by omega),
            getD_eq_getElem_of_lt prefU 1 0 (by omega)]
          exact List.getElem_mem _
        · have hl1 := (hpu.2.2.2.2.2.2.2 hlu).2 1 (by omega)
          simpa using hl1
      · have hb2 : 2 ≤ b := by omega
        refine ⟨pv.getD 1 0, ?_, ?_⟩
        · apply List.mem_cons_of_mem lca; apply List.mem_append_right
          rw [← harmV_getD 1 (by omega), getD_eq_getElem_of_lt armV 1 0 (by omega)]
          exact List.getElem_mem _
        · have hl1 := (hpv.2.2.2.2.2.2.2 hlv).2 1 (by omega)
          simpa using hl1
    obtain ⟨bT, hbT_sub, hbT_lbl⟩ := hexT
    obtain ⟨vT, hvT_lt, hvT_top⟩ := isTopBlossom_eq_true_iff.mp (hsubs_mem bT hbT_sub).1
    refine sVertCount_mono_strict (fun x hx hxS => ?_) hvT_lt (by rw [hvT_top, hbT_lbl]; omega) ?_
    · rw [hs'_top_getD x hx]
      by_cases hxm : s.top.getD x x ∈ subs
      · simp only [hxm, ↓reduceIte]; exact hs'_lbl_new
      · simp only [hxm, ↓reduceIte]
        have hlt : s.top.getD x x < newId := by
          rcases (h.base.top_inv.2.1 x hx).1 with h1 | ⟨_, h2, _⟩ <;> omega
        rw [hs'_lbl_old _ hlt]; exact hxS
    · rw [hs'_top_getD vT hvT_lt, hvT_top]
      simp only [hbT_sub, ↓reduceIte]
      exact hs'_lbl_new
  refine ⟨hphase', hact_cnt, hs_inc, hs'_bloss_len, hs'_y, hs'_mate, ?_, ?_⟩
  · intro i hi; rw [hs'_bloss_old i hi]
  · rw [hs'_bloss_new]

/-! ### Shared List / Sub-Blossom Helpers for `expandStep` and `rerootPass` -/

/-- If `x` belongs to `vertsOf n blossoms (subs.getD m 0)` for some `m < subs.length`, then
`j = findSubIdx n blossoms subs x` satisfies `j < subs.length` and
`x ∈ vertsOf n blossoms (subs.getD j 0)`. -/
theorem findSubIdx_spec {n : ℕ} {blossoms : List Blossom} {subs : List ℕ} {x : ℕ}
    (hex : ∃ m < subs.length, x ∈ vertsOf n blossoms (subs.getD m 0)) :
    let j := findSubIdx n blossoms subs x
    j < subs.length ∧ x ∈ vertsOf n blossoms (subs.getD j 0) := by
  simp only [findSubIdx_eq]
  have hsome :
      (subs.zipIdx.find? fun p => (vertsOf n blossoms p.1).contains x).isSome = true := by
    rw [List.find?_isSome]
    obtain ⟨m, hm, hxm⟩ := hex
    refine ⟨(subs[m]'hm, m), ?_, ?_⟩
    · have hlen : m < subs.zipIdx.length := by simpa using hm
      have heq : subs.zipIdx[m]'hlen = (subs[m]'hm, m) := by simp
      rw [← heq]
      exact List.getElem_mem hlen
    · rw [List.contains_iff_mem, ← getD_eq_getElem_of_lt subs m 0 hm]
      exact hxm
  obtain ⟨⟨b, j⟩, hfind⟩ := Option.isSome_iff_exists.mp hsome
  rw [hfind]
  dsimp only [Option.elim]
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
  have hk_lt : k < subs.length := by simpa using hk
  have hzip : subs.zipIdx[k]'hk = (subs[k]'hk_lt, k) := by simp
  rw [hzip, Prod.mk.injEq] at hkeq
  rcases hkeq with ⟨rfl, rfl⟩
  refine ⟨hk_lt, ?_⟩
  rw [getD_eq_getElem_of_lt subs k 0 hk_lt]
  exact List.contains_iff_mem.mp hpred

/-- Deactivating a zero-dual blossom leaves `blossomDualSum` unchanged. -/
lemma blossomDualSum_set_inactive_zero_dual (blossoms : List Blossom) (idx : ℕ)
    (hidx : idx < blossoms.length)
    (h0 : (blossoms.getD idx defaultBlossom).dual = 0) (u v : ℕ) :
    blossomDualSum
      (blossoms.set idx { blossoms.getD idx defaultBlossom with active := false }) u v =
    blossomDualSum blossoms u v := by
  simp only [blossomDualSum_eq_sum]
  induction blossoms generalizing idx with
  | nil => simp at hidx
  | cons B rest ih =>
    cases idx with
    | zero =>
      simp only [List.getD_cons_zero] at h0
      simp only [List.set_cons_zero, List.getD_cons_zero, List.map_cons, List.sum_cons,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, h0, ite_self]
    | succ idx' =>
      simp only [List.length_cons] at hidx
      simp only [List.getD_cons_succ] at h0
      simp only [List.set_cons_succ, List.getD_cons_succ, List.map_cons, List.sum_cons]
      rw [ih idx' (by omega) h0]

/-- Setting an active blossom's `active` flag to `false` decrements the active blossom count. -/
lemma filter_active_set_false (L : List Blossom) (idx : ℕ) (hidx : idx < L.length)
    (hact : (L.getD idx defaultBlossom).active = true) :
    ((L.set idx { L.getD idx defaultBlossom with active := false }).filter
      fun B => B.active).length + 1 =
    (L.filter fun B => B.active).length := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons B rest ih =>
    cases idx with
    | zero =>
      simp only [List.getD_cons_zero] at hact
      simp only [List.set_cons_zero, List.getD_cons_zero, List.filter_cons, Bool.false_eq_true,
        ↓reduceIte, hact, List.length_cons]
    | succ idx' =>
      simp only [List.length_cons] at hidx
      simp only [List.getD_cons_succ] at hact
      simp only [List.set_cons_succ, List.getD_cons_succ, List.filter_cons]
      have ih' := ih idx' (by omega) hact
      cases B.active
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
      · simp only [↓reduceIte, List.length_cons]
        have h1 : ∀ a b : ℕ, a + 1 = b → (a + 1) + 1 = b + 1 := fun _ _ h => congrArg (· + 1) h
        exact h1 _ _ ih'

/-- Folding constant `List.set` updates over an index list `xs` sets exactly the entries in `xs`. -/
lemma foldl_set_const_poly {α : Type*} (xs : List ℕ) (l : List α) (val d : α)
    (hxs : ∀ x ∈ xs, x < l.length) :
    (xs.foldl (fun acc x => acc.set x val) l).length = l.length ∧
    ∀ b < l.length, (xs.foldl (fun acc x => acc.set x val) l).getD b d =
      if b ∈ xs then val else l.getD b d := by
  induction xs generalizing l with
  | nil => exact ⟨rfl, fun _ _ => by simp⟩
  | cons a rest ih =>
    have ha : a < l.length := hxs a List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < (l.set a val).length := fun x hx => by
      rw [List.length_set]; exact hxs x (List.mem_cons_of_mem a hx)
    obtain ⟨hlen', hget'⟩ := ih (l.set a val) hrest
    refine ⟨by rw [List.foldl_cons, hlen', List.length_set], fun b hb => ?_⟩
    rw [List.foldl_cons, hget' b (by rw [List.length_set]; exact hb)]
    by_cases hbr : b ∈ rest
    · simp only [hbr, List.mem_cons_of_mem a hbr, ↓reduceIte]
    · by_cases hba : b = a
      · subst hba
        simp only [hbr, List.mem_cons_self, ↓reduceIte]
        exact getD_set_eq l b val d hb
      · have hnot : b ∉ a :: rest := by simp only [List.mem_cons, not_or]; exact ⟨hba, hbr⟩
        simp only [hbr, hnot, ↓reduceIte]
        exact getD_set_ne l val d (Ne.symm hba)

/-- Updating `top` across pairwise-disjoint sub-blossoms assigns each vertex in `vertsOf sub`
to `sub` and leaves all other vertices unchanged. -/
lemma foldl_set_subs_top {n : ℕ} (blossoms : List Blossom) (subs : List ℕ) (top0 : List ℕ)
    (hlen : top0.length = n)
    (hdisj : subs.Pairwise fun b₁ b₂ =>
      ∀ x, x ∈ vertsOf n blossoms b₁ → x ∉ vertsOf n blossoms b₂)
    (hlt : ∀ sub ∈ subs, ∀ x ∈ vertsOf n blossoms sub, x < n) :
    let top' := subs.foldl
      (fun t sub => (vertsOf n blossoms sub).foldl (fun t' x => t'.set x sub) t) top0
    top'.length = n ∧
    (∀ sub ∈ subs, ∀ x ∈ vertsOf n blossoms sub, top'.getD x x = sub) ∧
    (∀ x < n, (∀ sub ∈ subs, x ∉ vertsOf n blossoms sub) → top'.getD x x = top0.getD x x) := by
  induction subs generalizing top0 with
  | nil =>
    exact ⟨hlen, (fun _ h => by cases h), fun _ _ _ => rfl⟩
  | cons a rest ih =>
    rw [List.pairwise_cons] at hdisj
    have ha_lt : ∀ x ∈ vertsOf n blossoms a, x < top0.length := fun x hx => by
      rw [hlen]; exact hlt a List.mem_cons_self x hx
    obtain ⟨hlen1, _⟩ := foldl_set_const_poly (vertsOf n blossoms a) top0 a 0 ha_lt
    have hget1_x : ∀ x < n,
        ((vertsOf n blossoms a).foldl (fun t' y => t'.set y a) top0).getD x x =
        if x ∈ vertsOf n blossoms a then a else top0.getD x x := fun x hx =>
      (foldl_set_const_poly (vertsOf n blossoms a) top0 a x ha_lt).2 x (by omega)
    set top1 := (vertsOf n blossoms a).foldl (fun t' y => t'.set y a) top0
    have hrest_lt : ∀ sub ∈ rest, ∀ x ∈ vertsOf n blossoms sub, x < n := fun sub hs x hx =>
      hlt sub (List.mem_cons_of_mem a hs) x hx
    obtain ⟨hlen', hmem', hnot'⟩ := ih top1 (by omega) hdisj.2 hrest_lt
    refine ⟨hlen', ?_, ?_⟩
    · intro sub hsub x hx
      rcases List.mem_cons.mp hsub with hsub_eq | hs_rest
      · rw [hsub_eq] at hx ⊢
        have hnot_rest : ∀ s' ∈ rest, x ∉ vertsOf n blossoms s' := fun s' hs' =>
          hdisj.1 s' hs' x hx
        rw [List.foldl_cons, hnot' x (hlt a List.mem_cons_self x hx) hnot_rest,
          hget1_x x (hlt a List.mem_cons_self x hx)]
        simp only [hx, ↓reduceIte]
      · rw [List.foldl_cons]
        exact hmem' sub hs_rest x hx
    · intro x hx hnone
      rw [List.foldl_cons, hnot' x hx (fun s' hs' => hnone s' (List.mem_cons_of_mem a hs')),
        hget1_x x hx]
      have hna : x ∉ vertsOf n blossoms a := hnone a List.mem_cons_self
      simp only [hna, ↓reduceIte]

/-- For a duplicate-free list `L`, `L.idxOf (L.getD m d) = m` for all `m < L.length`. -/
lemma idxOf_getD_of_nodup {α : Type*} [BEq α] [LawfulBEq α]
    {L : List α} (hnd : L.Nodup) {m : ℕ} (hm : m < L.length) (d : α) :
    L.idxOf (L.getD m d) = m := by
  rw [getD_eq_getElem_of_lt L m d hm]
  exact hnd.idxOf_getElem m hm

end Papers.arxiv_2311_17010
