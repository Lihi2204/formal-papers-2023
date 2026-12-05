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

public import Papers.arxiv_2311_17010.WeightedMatchingReroot
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Edmonds' Weighted Matching: Path Augmentation (`augmentStep`)

Correctness of `collectPathAug` and `augmentStep` on a tight `S`-`S` edge connecting two distinct
alternating trees.

## Main results

* `Papers.arxiv_2311_17010.augmentStep_preserves`: `augmentStep` produces a state satisfying
  `EdmondsBaseInv` with `augmented = true`, decreases `unmatchedCount` by `2`, and preserves
  `blossoms.length`, `y`, and all blossom duals.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### `collectPathAug` and `augmentStep_preserves` -/

private lemma collectPathAug_spec {n : ℕ} {c : ℕ → ℕ → ℤ}
    (hsym : ∀ x < n, ∀ z < n, c x z = c z x)
    {s : EdmondsState} (h : EdmondsPhaseInv n c s)
    {b : ℕ} (htop : isTopBlossom n s b = true) (hlb : s.label.getD b 0 = 1)
    (need : List (Option ℕ)) (mate : List (Option ℕ))
    (hn_len : need.length = n + s.blossoms.length) (hm_len : mate.length = n) :
    let path := pathToRoot n s b
    let res := collectPathAug s path need mate
    res.1.length = n + s.blossoms.length ∧ res.2.length = n ∧
    (∀ t < path.length / 2,
      let aOdd := path.getD (2 * t + 1) 0
      let aNext := path.getD (2 * t + 2) 0
      ∃ p q, s.treeEdge.getD aOdd none = some (p, q) ∧
        p < n ∧ q < n ∧ p ≠ q ∧
        p ∈ vertsOf n s.blossoms aNext ∧ q ∈ vertsOf n s.blossoms aOdd ∧
        s.top.getD p p = aNext ∧ s.top.getD q q = aOdd ∧
        reducedCost c s.y s.blossoms p q = 0 ∧ reducedCost c s.y s.blossoms q p = 0 ∧
        res.1.getD aOdd none = some q ∧ res.1.getD aNext none = some p ∧
        res.2.getD p none = some q ∧ res.2.getD q none = some p) ∧
    (∀ x, (∀ m, 1 ≤ m → m < path.length → x ≠ path.getD m 0) →
      res.1.getD x none = need.getD x none) ∧
    (∀ v < n, (∀ m, 1 ≤ m → m < path.length → s.top.getD v v ≠ path.getD m 0) →
      res.2.getD v none = mate.getD v none) := by
  set path := pathToRoot n s b with hpath_def
  have hspec := pathToRoot_spec h htop (Or.inl hlb)
  dsimp only at hspec
  rw [← hpath_def] at hspec
  obtain ⟨hodd, halt⟩ := hspec.2.2.2.2.2.2.2 hlb
  set r := path.length / 2
  have hlen_eq : path.length = 2 * r + 1 := by rcases hodd with ⟨m, hm⟩; omega
  have hpath_inj : ∀ i j, i < path.length → j < path.length →
      path.getD i 0 = path.getD j 0 → i = j := by
    intro i j hi hj heq
    rw [getD_eq_getElem_of_lt path i 0 hi, getD_eq_getElem_of_lt path j 0 hj] at heq
    exact (List.Nodup.getElem_inj_iff hspec.2.1).mp heq
  obtain ⟨depth, hdepth⟩ := h.forest
  -- Extract edge properties for each odd step `t < r`:
  have hstep_edge : ∀ t < r,
      ∃ p q, s.treeEdge.getD (path.getD (2 * t + 1) 0) none = some (p, q) ∧
        p < n ∧ q < n ∧ p ≠ q ∧
        p ∈ vertsOf n s.blossoms (path.getD (2 * t + 2) 0) ∧
        q ∈ vertsOf n s.blossoms (path.getD (2 * t + 1) 0) ∧
        s.top.getD p p = path.getD (2 * t + 2) 0 ∧
        s.top.getD q q = path.getD (2 * t + 1) 0 ∧
        reducedCost c s.y s.blossoms p q = 0 ∧ reducedCost c s.y s.blossoms q p = 0 := by
    intro t ht
    obtain ⟨p, q, hte, hpn, hqin, hptop, _⟩ := hspec.2.2.2.1 (2 * t + 1) (by omega)
    have hodd_mem : path.getD (2 * t + 1) 0 ∈ path := by
      rw [getD_eq_getElem_of_lt path (2 * t + 1) 0 (by omega)]; exact List.getElem_mem _
    have hodd_top := (hspec.2.2.1 _ hodd_mem).1
    have hodd_lbl : s.label.getD (path.getD (2 * t + 1) 0) 0 = 2 := by
      have hl := halt (2 * t + 1) (by omega)
      have hne0 : (2 * t + 1) % 2 ≠ 0 := by omega
      simpa [hne0] using hl
    obtain ⟨⟨p', q', hte', _, _, hpne, _, _, hrcpq⟩, _⟩ := (hdepth _ hodd_top).2.2.2 hodd_lbl
    rw [hte] at hte'
    simp only [Option.some.injEq, Prod.mk.injEq] at hte'
    rcases hte' with ⟨rfl, rfl⟩
    obtain ⟨v₀, hv₀, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp hodd_top
    have hqn : q < n :=
      (active_verts_props h.base _ (hv₀eq ▸ (h.base.top_inv.2.1 v₀ hv₀).1)).2.1 q hqin
    have hqtop : s.top.getD q q = path.getD (2 * t + 1) 0 :=
      h.base.top_inv.2.2.1 q hqn _ hodd_top hqin
    have hne : p ≠ q := fun heq => hpne (heq ▸ hqtop)
    have hpin : p ∈ vertsOf n s.blossoms (path.getD (2 * t + 2) 0) :=
      hptop ▸ (h.base.top_inv.2.1 p hpn).2
    have hrcqp : reducedCost c s.y s.blossoms q p = 0 := by
      rw [reducedCost_symm (hsym q hqn p hpn)]; exact hrcpq
    exact ⟨p, q, hte, hpn, hqn, hne, hpin, hqin, hptop, hqtop, hrcpq, hrcqp⟩
  have haux : ∀ m ≤ r,
      let res := (List.range m).foldl
        (fun (acc : List (Option ℕ) × List (Option ℕ)) t =>
          let (nd, mt) := acc
          let aOdd := path.getD (2 * t + 1) 0
          let aNext := path.getD (2 * t + 2) 0
          match s.treeEdge.getD aOdd none with
          | none => (nd, mt)
          | some (p, q) =>
            ((nd.set aOdd (some q)).set aNext (some p),
              (mt.set p (some q)).set q (some p)))
        (need, mate)
      res.1.length = n + s.blossoms.length ∧ res.2.length = n ∧
      (∀ t < m,
        let aOdd := path.getD (2 * t + 1) 0
        let aNext := path.getD (2 * t + 2) 0
        ∃ p q, s.treeEdge.getD aOdd none = some (p, q) ∧
          p < n ∧ q < n ∧ p ≠ q ∧
          p ∈ vertsOf n s.blossoms aNext ∧ q ∈ vertsOf n s.blossoms aOdd ∧
          s.top.getD p p = aNext ∧ s.top.getD q q = aOdd ∧
          reducedCost c s.y s.blossoms p q = 0 ∧ reducedCost c s.y s.blossoms q p = 0 ∧
          res.1.getD aOdd none = some q ∧ res.1.getD aNext none = some p ∧
          res.2.getD p none = some q ∧ res.2.getD q none = some p) ∧
      (∀ x, (∀ k, 1 ≤ k → k < 2 * m + 1 → x ≠ path.getD k 0) →
        res.1.getD x none = need.getD x none) ∧
      (∀ v < n, (∀ k, 1 ≤ k → k < 2 * m + 1 → s.top.getD v v ≠ path.getD k 0) →
        res.2.getD v none = mate.getD v none) := by
    intro m hm
    induction m with
    | zero => exact ⟨hn_len, hm_len, fun _ ht => by omega, fun _ _ => rfl, fun _ _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨hnl, hml, hset, hn_keep, hm_keep⟩ := ih (by omega)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨p, q, hte, hpn, hqn, hpne, hpin, hqin, hptop, hqtop, hrcpq, hrcqp⟩ :=
        hstep_edge m (by omega)
      rw [hte]
      dsimp only
      set aOdd := path.getD (2 * m + 1) 0
      set aNext := path.getD (2 * m + 2) 0
      have haOdd_lt : aOdd < n + s.blossoms.length := by
        obtain ⟨v₀, hv₀, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp (hspec.2.2.1 aOdd (by
          dsimp only [aOdd]
          rw [getD_eq_getElem_of_lt path _ 0 (by omega)]; exact List.getElem_mem _)).1
        rcases hv₀eq ▸ (h.base.top_inv.2.1 v₀ hv₀).1 with h1 | ⟨_, h2, _⟩ <;> omega
      have haNext_lt : aNext < n + s.blossoms.length := by
        obtain ⟨v₀, hv₀, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp (hspec.2.2.1 aNext (by
          dsimp only [aNext]
          rw [getD_eq_getElem_of_lt path _ 0 (by omega)]; exact List.getElem_mem _)).1
        rcases hv₀eq ▸ (h.base.top_inv.2.1 v₀ hv₀).1 with h1 | ⟨_, h2, _⟩ <;> omega
      have hne_a : aNext ≠ aOdd := fun heq => by
        have := hpath_inj (2 * m + 2) (2 * m + 1) (by omega) (by omega) heq; omega
      refine ⟨by rw [List.length_set, List.length_set, hnl],
        by rw [List.length_set, List.length_set, hml], ?_, ?_, ?_⟩
      · intro t ht
        by_cases htm : t = m
        · subst htm
          refine ⟨p, q, hte, hpn, hqn, hpne, hpin, hqin, hptop, hqtop, hrcpq, hrcqp, ?_, ?_, ?_, ?_⟩
          · rw [getD_set_ne _ _ _ hne_a, getD_set_eq _ _ _ _ (by rw [hnl]; exact haOdd_lt)]
          · exact getD_set_eq _ _ _ _ (by rw [List.length_set, hnl]; exact haNext_lt)
          · rw [getD_set_ne _ _ _ (Ne.symm hpne), getD_set_eq _ _ _ _ (by rw [hml]; exact hpn)]
          · exact getD_set_eq _ _ _ _ (by rw [List.length_set, hml]; exact hqn)
        · obtain ⟨pt, qt, htet, hptn, hqtn, hptne, hptin, hqtin, hpttop, hqttop, hrc1, hrc2,
              hn1, hn2, hm1, hm2⟩ := hset t (by omega)
          have hne_a11 : aOdd ≠ path.getD (2 * t + 1) 0 := fun heq => by
            have := hpath_inj (2 * m + 1) (2 * t + 1) (by omega) (by omega) heq; omega
          have hne_a21 : aNext ≠ path.getD (2 * t + 1) 0 := fun heq => by
            have := hpath_inj (2 * m + 2) (2 * t + 1) (by omega) (by omega) heq; omega
          have hne_a12 : aOdd ≠ path.getD (2 * t + 2) 0 := fun heq => by
            have := hpath_inj (2 * m + 1) (2 * t + 2) (by omega) (by omega) heq; omega
          have hne_a22 : aNext ≠ path.getD (2 * t + 2) 0 := fun heq => by
            have := hpath_inj (2 * m + 2) (2 * t + 2) (by omega) (by omega) heq; omega
          have hne_pp : p ≠ pt := fun heq => hne_a22 (by rw [← hptop, heq, hpttop])
          have hne_qp : q ≠ pt := fun heq => hne_a12 (by rw [← hqtop, heq, hpttop])
          have hne_pq : p ≠ qt := fun heq => hne_a21 (by rw [← hptop, heq, hqttop])
          have hne_qq : q ≠ qt := fun heq => hne_a11 (by rw [← hqtop, heq, hqttop])
          refine ⟨pt, qt, htet, hptn, hqtn, hptne, hptin, hqtin, hpttop, hqttop, hrc1, hrc2,
            ?_, ?_, ?_, ?_⟩
          · rw [getD_set_ne _ _ _ hne_a21, getD_set_ne _ _ _ hne_a11]; exact hn1
          · rw [getD_set_ne _ _ _ hne_a22, getD_set_ne _ _ _ hne_a12]; exact hn2
          · rw [getD_set_ne _ _ _ hne_qp, getD_set_ne _ _ _ hne_pp]; exact hm1
          · rw [getD_set_ne _ _ _ hne_qq, getD_set_ne _ _ _ hne_pq]; exact hm2
      · intro x hx
        have h1 : aOdd ≠ x := Ne.symm (hx (2 * m + 1) (by omega) (by omega))
        have h2 : aNext ≠ x := Ne.symm (hx (2 * m + 2) (by omega) (by omega))
        rw [getD_set_ne _ _ _ h2, getD_set_ne _ _ _ h1]
        exact hn_keep x fun k hk1 hk2 => hx k hk1 (by omega)
      · intro v hv hvt
        have h1 : p ≠ v := fun heq =>
          hvt (2 * m + 2) (by omega) (by omega) (by rw [← heq, hptop])
        have h2 : q ≠ v := fun heq =>
          hvt (2 * m + 1) (by omega) (by omega) (by rw [← heq, hqtop])
        rw [getD_set_ne _ _ _ h2, getD_set_ne _ _ _ h1]
        exact hm_keep v hv fun k hk1 hk2 => hvt k hk1 (by omega)
  have hfin := haux r le_rfl
  rw [← hlen_eq] at hfin
  exact hfin

/-- Helper: filtering a duplicate-free list where two distinct elements drop from `true` to `false`
and all other elements stay unchanged decreases the filtered length by `2`. -/
private lemma filter_length_drop_two {α : Type*} (L : List α) (p q : α → Bool)
    (hnd : L.Nodup) {a b : α} (hab : a ≠ b) (haL : a ∈ L) (hbL : b ∈ L)
    (hpa : p a = true) (hpb : p b = true)
    (hqa : q a = false) (hqb : q b = false)
    (hother : ∀ x ∈ L, x ≠ a → x ≠ b → q x = p x) :
    (L.filter q).length + 2 = (L.filter p).length := by
  induction L with
  | nil => cases haL
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      have hbrest : b ∈ rest := (List.mem_cons.mp hbL).resolve_left (Ne.symm hab)
      have haux : ∀ M : List α, M.Nodup → b ∈ M → p b = true → q b = false →
          (∀ y ∈ M, y ≠ b → q y = p y) → (M.filter q).length + 1 = (M.filter p).length := by
        intro M
        induction M with
        | nil => intro _ hm; cases hm
        | cons z rs ihM =>
          intro hndM hbm hpb' hqb' hoth
          rw [List.nodup_cons] at hndM
          simp only [List.filter_cons]
          by_cases hzb : z = b
          · subst hzb
            simp only [hpb', hqb', Bool.false_eq_true, ↓reduceIte, List.length_cons]
            have hfeq : rs.filter q = rs.filter p := List.filter_congr fun y hy =>
              hoth y (List.mem_cons_of_mem z hy) (fun heq => hndM.1 (heq ▸ hy))
            rw [hfeq]
          · have hbrs : b ∈ rs := (List.mem_cons.mp hbm).resolve_left (Ne.symm hzb)
            have heq := hoth z List.mem_cons_self hzb
            have ih1 := ihM hndM.2 hbrs hpb' hqb' fun y hy => hoth y (List.mem_cons_of_mem z hy)
            rw [heq]
            cases p z <;> simp [List.length_cons] <;> omega
      have h1 := haux rest hnd.2 hbrest hpb hqb fun y hy hyb =>
        hother y (List.mem_cons_of_mem x hy) (fun heq => hnd.1 (heq ▸ hy)) hyb
      simp only [hpa, hqa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · by_cases hxb : x = b
      · subst hxb
        have harest : a ∈ rest := (List.mem_cons.mp haL).resolve_left hab
        have haux : ∀ M : List α, M.Nodup → a ∈ M → p a = true → q a = false →
            (∀ y ∈ M, y ≠ a → q y = p y) → (M.filter q).length + 1 = (M.filter p).length := by
          intro M
          induction M with
          | nil => intro _ hm; cases hm
          | cons z rs ihM =>
            intro hndM ham hpa' hqa' hoth
            rw [List.nodup_cons] at hndM
            simp only [List.filter_cons]
            by_cases hza : z = a
            · subst hza
              simp only [hpa', hqa', Bool.false_eq_true, ↓reduceIte, List.length_cons]
              have hfeq : rs.filter q = rs.filter p := List.filter_congr fun y hy =>
                hoth y (List.mem_cons_of_mem z hy) (fun heq => hndM.1 (heq ▸ hy))
              rw [hfeq]
            · have hars : a ∈ rs := (List.mem_cons.mp ham).resolve_left (Ne.symm hza)
              have heq := hoth z List.mem_cons_self hza
              have ih1 := ihM hndM.2 hars hpa' hqa' fun y hy => hoth y (List.mem_cons_of_mem z hy)
              rw [heq]
              cases p z <;> simp [List.length_cons] <;> omega
        have h1 := haux rest hnd.2 harest hpa hqa fun y hy hya =>
          hother y (List.mem_cons_of_mem x hy) hya (fun heq => hnd.1 (heq ▸ hy))
        simp only [hpb, hqb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have harest : a ∈ rest := (List.mem_cons.mp haL).resolve_left (Ne.symm hxa)
        have hbrest : b ∈ rest := (List.mem_cons.mp hbL).resolve_left (Ne.symm hxb)
        have ih1 := ih hnd.2 harest hbrest fun y hy => hother y (List.mem_cons_of_mem x hy)
        rw [hother x List.mem_cons_self hxa hxb]
        cases p x <;> simp [List.length_cons] <;> omega

/-- `augmentStep` on a tight `S`-`S` edge `(u, v)` between distinct alternating trees produces a
valid `EdmondsBaseInv` state with `augmented = true`, decreases `unmatchedCount` by `2`, and
leaves `blossoms.length`, `y`, and all blossom duals unchanged. -/
theorem augmentStep_preserves {n : ℕ} {c : ℕ → ℕ → ℤ}
    (hsym : ∀ x < n, ∀ z < n, c x z = c z x)
    {s : EdmondsState} (h : EdmondsPhaseInv n c s)
    {u v : ℕ} (hu : u < n) (hv : v < n)
    (hne_top : s.top.getD u u ≠ s.top.getD v v)
    (hlu : s.label.getD (s.top.getD u u) 0 = 1)
    (hlv : s.label.getD (s.top.getD v v) 0 = 1)
    (hrc_raw : c u v - s.y.getD u 0 - s.y.getD v 0 = 0)
    (hroot_ne : treeRoot n s (s.top.getD u u) ≠ treeRoot n s (s.top.getD v v)) :
    let s' := augmentStep n s u v
    EdmondsBaseInv n c s' ∧
    s'.augmented = true ∧
    unmatchedCount n s' + 2 = unmatchedCount n s ∧
    s'.blossoms.length = s.blossoms.length ∧
    s'.y = s.y ∧
    (∀ i < s.blossoms.length,
      (s'.blossoms.getD i defaultBlossom).dual = (s.blossoms.getD i defaultBlossom).dual) := by
  set bu := s.top.getD u u
  set bv := s.top.getD v v
  set pu := pathToRoot n s bu with hpu_def
  set pv := pathToRoot n s bv with hpv_def
  have hbu_top : isTopBlossom n s bu = true := isTopBlossom_eq_true_iff.mpr ⟨u, hu, rfl⟩
  have hbv_top : isTopBlossom n s bv = true := isTopBlossom_eq_true_iff.mpr ⟨v, hv, rfl⟩
  have hpu := pathToRoot_spec h hbu_top (Or.inl hlu)
  dsimp only at hpu; rw [← hpu_def] at hpu
  have hpv := pathToRoot_spec h hbv_top (Or.inl hlv)
  dsimp only at hpv; rw [← hpv_def] at hpv
  have hpu_disj_pv : ∀ x ∈ pu, x ∉ pv := fun x hxu hxv =>
    hroot_ne ((treeRoot_eq_of_mem_pathToRoot h hbu_top (Or.inl hlu) hxu).symm.trans
      (treeRoot_eq_of_mem_pathToRoot h hbv_top (Or.inl hlv) hxv))
  have hhead_getD : ∀ (L : List ℕ) (x : ℕ), L.head? = some x → L.getD 0 0 = x := by
    intro L x hh; cases L with | nil => cases hh | cons a _ => simpa using hh
  have hpu0 : pu.getD 0 0 = bu := hhead_getD pu bu hpu.1
  have hpv0 : pv.getD 0 0 = bv := hhead_getD pv bv hpv.1
  have hbu_lt : bu < n + s.blossoms.length := by
    rcases (h.base.top_inv.2.1 u hu).1 with h1 | ⟨_, h2, _⟩ <;> omega
  have hbv_lt : bv < n + s.blossoms.length := by
    rcases (h.base.top_inv.2.1 v hv).1 with h1 | ⟨_, h2, _⟩ <;> omega
  have huv_ne : u ≠ v := fun heq => hne_top (by dsimp only [bu, bv]; rw [heq])
  have hrc_uv : reducedCost c s.y s.blossoms u v = 0 := by
    rw [reducedCost_of_top_ne h.base hne_top]; exact hrc_raw
  have hrc_vu : reducedCost c s.y s.blossoms v u = 0 := by
    rw [reducedCost_symm (hsym v hv u hu)]; exact hrc_uv
  set need0 : List (Option ℕ) := List.replicate (n + s.blossoms.length) none
  set need1 := (need0.set bu (some u)).set bv (some v)
  set mate1 := (s.mate.set u (some v)).set v (some u)
  have hcolU := collectPathAug_spec hsym h hbu_top hlu need1 mate1
    (by simp [need1, need0]) (by simp [mate1, h.base.mate_ok.1])
  dsimp only at hcolU; rw [← hpu_def] at hcolU
  set pair2 := collectPathAug s pu need1 mate1
  have hcolV := collectPathAug_spec hsym h hbv_top hlv pair2.1 pair2.2 hcolU.1 hcolU.2.1
  dsimp only at hcolV; rw [← hpv_def] at hcolV
  set pair3 := collectPathAug s pv pair2.1 pair2.2
  set markedTops := pu ++ pv
  -- Helper: any member of `pu` is either `pu[0] = bu` or `pu[m]` for `1 ≤ m < pu.length`:
  have hpu_odd : 2 * (pu.length / 2) + 1 = pu.length := by
    rcases (hpu.2.2.2.2.2.2.2 hlu).1 with ⟨k, hk⟩; omega
  have hpv_odd : 2 * (pv.length / 2) + 1 = pv.length := by
    rcases (hpv.2.2.2.2.2.2.2 hlv).1 with ⟨k, hk⟩; omega
  have hmt_top : ∀ b ∈ markedTops, isTopBlossom n s b = true := by
    intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · exact (hpu.2.2.1 b h1).1
    · exact (hpv.2.2.1 b h2).1
  -- Exact values of `pair3.1` (`need3`) and `pair3.2` (`mate3`):
  have hbu_not_pu_tail : ∀ m, 1 ≤ m → m < pu.length → bu ≠ pu.getD m 0 := fun m hm1 hm2 heq => by
    rw [← hpu0, getD_eq_getElem_of_lt pu 0 0 (by omega), getD_eq_getElem_of_lt pu m 0 hm2] at heq
    have := (List.Nodup.getElem_inj_iff hpu.2.1).mp heq; omega
  have hbv_not_pv_tail : ∀ m, 1 ≤ m → m < pv.length → bv ≠ pv.getD m 0 := fun m hm1 hm2 heq => by
    rw [← hpv0, getD_eq_getElem_of_lt pv 0 0 (by omega), getD_eq_getElem_of_lt pv m 0 hm2] at heq
    have := (List.Nodup.getElem_inj_iff hpv.2.1).mp heq; omega
  have hpu_not_pv_tail : ∀ x ∈ pu, ∀ m, 1 ≤ m → m < pv.length → x ≠ pv.getD m 0 :=
    fun x hxu m _ hm heq => hpu_disj_pv x hxu (by
      rw [heq, getD_eq_getElem_of_lt pv m 0 hm]; exact List.getElem_mem _)
  have hpv_not_pu_tail : ∀ x ∈ pv, ∀ m, 1 ≤ m → m < pu.length → x ≠ pu.getD m 0 :=
    fun x hxv m _ hm heq => hpu_disj_pv x (by
      rw [heq, getD_eq_getElem_of_lt pu m 0 hm]; exact List.getElem_mem _) hxv
  have hbu_in_pu : bu ∈ pu := by
    rw [← hpu0, getD_eq_getElem_of_lt pu 0 0 (by omega)]; exact List.getElem_mem _
  have hbv_in_pv : bv ∈ pv := by
    rw [← hpv0, getD_eq_getElem_of_lt pv 0 0 (by omega)]; exact List.getElem_mem _
  have hneed3_bu : pair3.1.getD bu none = some u := by
    rw [hcolV.2.2.2.1 bu (hpu_not_pv_tail bu hbu_in_pu), hcolU.2.2.2.1 bu hbu_not_pu_tail,
      getD_set_ne _ _ _ (Ne.symm hne_top),
      getD_set_eq _ _ _ _ (by rw [List.length_replicate]; exact hbu_lt)]
  have hneed3_bv : pair3.1.getD bv none = some v := by
    rw [hcolV.2.2.2.1 bv hbv_not_pv_tail, hcolU.2.2.2.1 bv (hpv_not_pu_tail bv hbv_in_pv),
      getD_set_eq _ _ _ _ (by rw [List.length_set, List.length_replicate]; exact hbv_lt)]
  have hmate3_u : pair3.2.getD u none = some v := by
    rw [hcolV.2.2.2.2 u hu (hpu_not_pv_tail bu hbu_in_pu), hcolU.2.2.2.2 u hu hbu_not_pu_tail,
      getD_set_ne _ _ _ (Ne.symm huv_ne), getD_set_eq _ _ _ _ (by rw [h.base.mate_ok.1]; exact hu)]
  have hmate3_v : pair3.2.getD v none = some u := by
    rw [hcolV.2.2.2.2 v hv hbv_not_pv_tail, hcolU.2.2.2.2 v hv (hpv_not_pu_tail bv hbv_in_pv),
      getD_set_eq _ _ _ _ (by rw [List.length_set, h.base.mate_ok.1]; exact hv)]
  -- No edge of `s.mate` crosses between `markedTops` and `¬ markedTops`!
  obtain ⟨depth, hdepth⟩ := h.forest
  have hno_cross_mate : ∀ x < n, s.top.getD x x ∉ markedTops →
      ∀ w, s.mate.getD x none = some w → s.top.getD w w ∉ markedTops := by
    intro x hx hxn w hxw hwm
    have hw_ok := h.base.mate_ok.2 x hx w hxw
    have hwx := hw_ok.2.2
    have htw_act := (h.base.top_inv.2.1 w hw_ok.1).1
    have htw_top : isTopBlossom n s (s.top.getD w w) = true :=
      isTopBlossom_eq_true_iff.mpr ⟨w, hw_ok.1, rfl⟩
    obtain ⟨base, _, _, hbase_in⟩ := blossom_near_perfect h.base _ htw_act
    have hwb : w = base := by
      by_contra hne'
      obtain ⟨z, hzin, hmz⟩ := hbase_in w (h.base.top_inv.2.1 w hw_ok.1).2 hne'
      have hzx : z = x := Option.some.inj (hmz.symm.trans hwx)
      have hxt : s.top.getD x x = s.top.getD w w :=
        h.base.top_inv.2.2.1 x hx _ htw_top (hzx ▸ hzin)
      exact hxn (hxt ▸ hwm)
    -- Any `b ∈ pu` (or `pv`) has its base either unmatched or matched within `pu` (resp. `pv`):
    have hpath_closed : ∀ b₀, isTopBlossom n s b₀ = true → s.label.getD b₀ 0 = 1 →
        ∀ m < (pathToRoot n s b₀).length,
          s.top.getD w w = (pathToRoot n s b₀).getD m 0 →
          s.top.getD x x ∈ pathToRoot n s b₀ := by
      intro b₀ hb₀ hb₀1 m hm hweq
      have hsp := pathToRoot_spec h hb₀ (Or.inl hb₀1)
      have hodd0 := (hsp.2.2.2.2.2.2.2 hb₀1).1
      have halt0 := (hsp.2.2.2.2.2.2.2 hb₀1).2 m hm
      have hfw := hdepth _ htw_top
      rw [hweq] at hfw
      by_cases hmev : m % 2 = 0
      · simp only [hmev, ↓reduceIte] at halt0
        rcases hfw.2.2.1 halt0 with ⟨_, b', hb'in, hb'm⟩ |
            ⟨p', q', hte', hp'n, hq'in, hp'ne, _, _, hp'm⟩
        · -- Root `S`-blossom: `b' = base = w` is unmatched, contradicting `mate[w] = some x`:
          have hb'eq : b' = base := by
            by_contra hne'
            obtain ⟨_, _, hm'⟩ := hbase_in b' (hweq ▸ hb'in) hne'
            rw [hb'm] at hm'; cases hm'
          rw [← hwb] at hb'eq; rw [hb'eq, hwx] at hb'm; cases hb'm
        · -- Non-root `S`-blossom: `q' = base = w`, so `x = p'`, hence `top[x] = path[m + 1]`.
          have hq'm := (h.base.mate_ok.2 p' hp'n q' hp'm).2.2
          have hq'eq : q' = base := by
            by_contra hne'
            obtain ⟨z, hzin, hm'⟩ := hbase_in q' (hweq ▸ hq'in) hne'
            have hzp : z = p' := Option.some.inj (hm'.symm.trans hq'm)
            exact hp'ne (h.base.top_inv.2.2.1 p' hp'n _ (hweq ▸ htw_top) (hzp ▸ hweq ▸ hzin))
          have hpx : p' = x := Option.some.inj ((hq'eq.trans hwb.symm ▸ hq'm).symm.trans hwx)
          have hm1 : m + 1 < (pathToRoot n s b₀).length := by
            by_contra hlast
            have hml : m = (pathToRoot n s b₀).length - 1 := by omega
            have hLne : pathToRoot n s b₀ ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hlast_eq : (pathToRoot n s b₀).getD m 0 = treeRoot n s b₀ := by
              rw [hml, getD_eq_getElem_of_lt _ _ 0 (by omega)]
              simp only [treeRoot_eq]
              have h1 : ∀ (M : List ℕ) (hM : M ≠ []) (d : ℕ), M.getLastD d = M.getLast hM := by
                intro M; induction M with
                | nil => intro hM _; exact absurd rfl hM
                | cons a rs ih =>
                  intro _ d; cases rs with | nil => rfl | cons b rs' => exact ih (by simp) a
              rw [h1 _ hLne b₀, List.getLast_eq_getElem hLne]
            rw [hlast_eq, hsp.2.2.2.2.1] at hte'; cases hte'
          obtain ⟨p'', q'', hte'', _, _, hp''top, _⟩ := hsp.2.2.2.1 m hm1
          rw [hte'] at hte''
          simp only [Option.some.injEq, Prod.mk.injEq] at hte''
          rcases hte'' with ⟨rfl, rfl⟩
          rw [← hpx, hp''top, getD_eq_getElem_of_lt _ (m + 1) 0 hm1]
          exact List.getElem_mem _
      · -- `T`-blossom (`m` odd, `m ≥ 1`): unique `S`-child is `path[m - 1] ∈ path`!
        simp only [hmev, ↓reduceIte] at halt0
        obtain ⟨_, x', w', hx'in, hx'm, hw'ne, _, htew'⟩ := hfw.2.2.2 halt0
        have hx'eq : x' = base := by
          by_contra hne'
          obtain ⟨z, hzin, hm'⟩ := hbase_in x' (hweq ▸ hx'in) hne'
          have hzw : z = w' := Option.some.inj (hm'.symm.trans hx'm)
          have hx'lt := (active_verts_props h.base _ htw_act).2.1 x' (hweq ▸ hx'in)
          have hw'lt := (h.base.mate_ok.2 x' hx'lt w' hx'm).1
          exact hw'ne (h.base.top_inv.2.2.1 w' hw'lt _ (hweq ▸ htw_top) (hzw ▸ hweq ▸ hzin))
        have hwx' : w' = x := Option.some.inj ((hx'eq.trans hwb.symm ▸ hx'm).symm.trans hwx)
        obtain ⟨p₁, q₁, hte₁, _, _, hp₁top, _⟩ := hsp.2.2.2.1 (m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega] at hp₁top
        have hcmem : (pathToRoot n s b₀).getD (m - 1) 0 ∈ pathToRoot n s b₀ := by
          rw [getD_eq_getElem_of_lt _ (m - 1) 0 (by omega)]; exact List.getElem_mem _
        have hceq := unique_tBlossom_child h (hweq ▸ htw_top) halt0
          (isTopBlossom_eq_true_iff.mpr ⟨x, hx, rfl⟩) (hsp.2.2.1 _ hcmem).1
          (hwx' ▸ htew') (h.base.top_inv.2.2.1 x' ((active_verts_props h.base _ htw_act).2.1 x'
            (hweq ▸ hx'in)) _ (hweq ▸ htw_top) (hweq ▸ hx'in))
          hte₁ hp₁top
        rw [hceq]; exact hcmem
    rcases List.mem_append.mp hwm with hwu | hwv
    · obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hwu
      have hxin := hpath_closed bu hbu_top hlu m (by rw [← hpu_def]; exact hm) (by
        rw [← hpu_def, getD_eq_getElem_of_lt pu m 0 hm]; exact hmeq.symm)
      exact hxn (List.mem_append_left pv (by rwa [hpu_def]))
    · obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hwv
      have hxin := hpath_closed bv hbv_top hlv m (by rw [← hpv_def]; exact hm) (by
        rw [← hpv_def, getD_eq_getElem_of_lt pv m 0 hm]; exact hmeq.symm)
      exact hxn (List.mem_append_right pu (by rwa [hpv_def]))
  -- Verify the 3 preconditions of `rerootPass_spec` for `(pair3.2, pair3.1)`:
  have hneed3_mem : ∀ b < n + s.blossoms.length,
      (b ∈ markedTops → ∃ x ∈ vertsOf n s.blossoms b, pair3.1.getD b none = some x) ∧
      (b ∉ markedTops → pair3.1.getD b none = none) := by
    intro b hb
    constructor
    · intro hbm
      rcases List.mem_append.mp hbm with hbu' | hbv'
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hbu'
        rw [← getD_eq_getElem_of_lt pu m 0 hm]
        by_cases hm0 : m = 0
        · subst hm0; rw [hpu0, hneed3_bu]; exact ⟨u, (h.base.top_inv.2.1 u hu).2, rfl⟩
        · set t := (m - 1) / 2
          obtain ⟨p, q, _, _, _, _, hpin, hqin, _, _, _, _, hn1, hn2, _, _⟩ :=
            hcolU.2.2.1 t (by omega)
          have hnp : pair3.1.getD (pu.getD m 0) none = pair2.1.getD (pu.getD m 0) none :=
            hcolV.2.2.2.1 _ (hpu_not_pv_tail _ (by
              rw [getD_eq_getElem_of_lt pu m 0 hm]; exact List.getElem_mem _))
          rw [hnp]
          by_cases hmo : m = 2 * t + 1
          · rw [hmo]; exact ⟨q, hqin, hn1⟩
          · rw [show m = 2 * t + 2 by omega]; exact ⟨p, hpin, hn2⟩
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hbv'
        rw [← getD_eq_getElem_of_lt pv m 0 hm]
        by_cases hm0 : m = 0
        · subst hm0; rw [hpv0, hneed3_bv]; exact ⟨v, (h.base.top_inv.2.1 v hv).2, rfl⟩
        · set t := (m - 1) / 2
          obtain ⟨p, q, _, _, _, _, hpin, hqin, _, _, _, _, hn1, hn2, _, _⟩ :=
            hcolV.2.2.1 t (by omega)
          by_cases hmo : m = 2 * t + 1
          · rw [hmo]; exact ⟨q, hqin, hn1⟩
          · rw [show m = 2 * t + 2 by omega]; exact ⟨p, hpin, hn2⟩
    · intro hbnm
      have hnb_pu : ∀ m, 1 ≤ m → m < pu.length → b ≠ pu.getD m 0 := fun m _ hm heq =>
        hbnm (List.mem_append_left pv (by
          rw [heq, getD_eq_getElem_of_lt pu m 0 hm]; exact List.getElem_mem _))
      have hnb_pv : ∀ m, 1 ≤ m → m < pv.length → b ≠ pv.getD m 0 := fun m _ hm heq =>
        hbnm (List.mem_append_right pu (by
          rw [heq, getD_eq_getElem_of_lt pv m 0 hm]; exact List.getElem_mem _))
      have hne_bu : bu ≠ b := fun heq => hbnm (List.mem_append_left pv (heq ▸ hbu_in_pu))
      have hne_bv : bv ≠ b := fun heq => hbnm (List.mem_append_right pu (heq ▸ hbv_in_pv))
      rw [hcolV.2.2.2.1 b hnb_pv, hcolU.2.2.2.1 b hnb_pu,
        getD_set_ne _ _ _ hne_bv, getD_set_ne _ _ _ hne_bu, getD_replicate _ _ _ _ hb]
  have hmate3_out : ∀ x < n, s.top.getD x x ∉ markedTops →
      pair3.2.getD x none = s.mate.getD x none ∧
      ∀ w, s.mate.getD x none = some w → s.top.getD w w ∉ markedTops := by
    intro x hx hxn
    refine ⟨?_, hno_cross_mate x hx hxn⟩
    have hnx_pu : ∀ m, 1 ≤ m → m < pu.length → s.top.getD x x ≠ pu.getD m 0 := fun m _ hm heq =>
      hxn (List.mem_append_left pv (by
        rw [heq, getD_eq_getElem_of_lt pu m 0 hm]; exact List.getElem_mem _))
    have hnx_pv : ∀ m, 1 ≤ m → m < pv.length → s.top.getD x x ≠ pv.getD m 0 := fun m _ hm heq =>
      hxn (List.mem_append_right pu (by
        rw [heq, getD_eq_getElem_of_lt pv m 0 hm]; exact List.getElem_mem _))
    have hne_u : u ≠ x := fun heq => hxn (List.mem_append_left pv (heq ▸ hbu_in_pu))
    have hne_v : v ≠ x := fun heq => hxn (List.mem_append_right pu (heq ▸ hbv_in_pv))
    rw [hcolV.2.2.2.2 x hx hnx_pv, hcolU.2.2.2.2 x hx hnx_pu,
      getD_set_ne _ _ _ hne_v, getD_set_ne _ _ _ hne_u]
  have hmate3_bases : ∀ b ∈ markedTops, ∀ x, pair3.1.getD b none = some x →
      ∃ b' ∈ markedTops, ∃ w, pair3.1.getD b' none = some w ∧
        w ≠ x ∧ w < n ∧
        pair3.2.getD x none = some w ∧ pair3.2.getD w none = some x ∧
        reducedCost c s.y s.blossoms x w = 0 := by
    intro b hb x hnb
    rcases List.mem_append.mp hb with hbu' | hbv'
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hbu'
      rw [← getD_eq_getElem_of_lt pu m 0 hm] at hnb
      by_cases hm0 : m = 0
      · subst hm0; rw [hpu0, hneed3_bu] at hnb
        have hxu : x = u := Option.some.inj hnb.symm; subst hxu
        exact ⟨bv, List.mem_append_right pu hbv_in_pv, v, hneed3_bv, Ne.symm huv_ne, hv,
          hmate3_u, hmate3_v, hrc_uv⟩
      · set t := (m - 1) / 2
        obtain ⟨p, q, _, hpn, hqn, hpne, _, _, hptop, hqtop, hrcpq, hrcqp,
            hn1, hn2, hm1, hm2⟩ := hcolU.2.2.1 t (by omega)
        have haOdd_mem : pu.getD (2 * t + 1) 0 ∈ pu := by
          rw [getD_eq_getElem_of_lt pu _ 0 (by omega)]; exact List.getElem_mem _
        have haNext_mem : pu.getD (2 * t + 2) 0 ∈ pu := by
          rw [getD_eq_getElem_of_lt pu _ 0 (by omega)]; exact List.getElem_mem _
        have hn1' : pair3.1.getD (pu.getD (2 * t + 1) 0) none = some q := by
          rw [hcolV.2.2.2.1 _ (hpu_not_pv_tail _ haOdd_mem), hn1]
        have hn2' : pair3.1.getD (pu.getD (2 * t + 2) 0) none = some p := by
          rw [hcolV.2.2.2.1 _ (hpu_not_pv_tail _ haNext_mem), hn2]
        have hm1' : pair3.2.getD p none = some q := by
          rw [hcolV.2.2.2.2 p hpn (by rw [hptop]; exact hpu_not_pv_tail _ haNext_mem), hm1]
        have hm2' : pair3.2.getD q none = some p := by
          rw [hcolV.2.2.2.2 q hqn (by rw [hqtop]; exact hpu_not_pv_tail _ haOdd_mem), hm2]
        by_cases hmo : m = 2 * t + 1
        · rw [hmo, hn1'] at hnb; have hxq : x = q := Option.some.inj hnb.symm; subst hxq
          exact ⟨pu.getD (2 * t + 2) 0, List.mem_append_left pv haNext_mem, p, hn2', hpne, hpn,
            hm2', hm1', hrcqp⟩
        · rw [show m = 2 * t + 2 by omega, hn2'] at hnb
          have hxp : x = p := Option.some.inj hnb.symm; subst hxp
          exact ⟨pu.getD (2 * t + 1) 0, List.mem_append_left pv haOdd_mem, q, hn1', Ne.symm hpne,
            hqn, hm1', hm2', hrcpq⟩
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hbv'
      rw [← getD_eq_getElem_of_lt pv m 0 hm] at hnb
      by_cases hm0 : m = 0
      · subst hm0; rw [hpv0, hneed3_bv] at hnb
        have hxv : x = v := Option.some.inj hnb.symm; subst hxv
        exact ⟨bu, List.mem_append_left pv hbu_in_pu, u, hneed3_bu, huv_ne, hu,
          hmate3_v, hmate3_u, hrc_vu⟩
      · set t := (m - 1) / 2
        obtain ⟨p, q, _, hpn, hqn, hpne, _, _, _, _, hrcpq, hrcqp,
            hn1, hn2, hm1, hm2⟩ := hcolV.2.2.1 t (by omega)
        have haOdd_mem : pv.getD (2 * t + 1) 0 ∈ pv := by
          rw [getD_eq_getElem_of_lt pv _ 0 (by omega)]; exact List.getElem_mem _
        have haNext_mem : pv.getD (2 * t + 2) 0 ∈ pv := by
          rw [getD_eq_getElem_of_lt pv _ 0 (by omega)]; exact List.getElem_mem _
        by_cases hmo : m = 2 * t + 1
        · rw [hmo, hn1] at hnb; have hxq : x = q := Option.some.inj hnb.symm; subst hxq
          exact ⟨pv.getD (2 * t + 2) 0, List.mem_append_right pu haNext_mem, p, hn2, hpne, hpn,
            hm2, hm1, hrcqp⟩
        · rw [show m = 2 * t + 2 by omega, hn2] at hnb
          have hxp : x = p := Option.some.inj hnb.symm; subst hxp
          exact ⟨pv.getD (2 * t + 1) 0, List.mem_append_right pu haOdd_mem, q, hn1, Ne.symm hpne,
            hqn, hm1, hm2, hrcpq⟩
  -- Invoke `rerootPass_spec`:
  have hrr := rerootPass_spec hsym h.base markedTops hmt_top pair3.2 pair3.1 hcolV.2.1 hcolV.1
    hneed3_mem hmate3_out hmate3_bases
  -- Identify `augmentStep n s u v` with the rerooted state:
  set s' := augmentStep n s u v
  have hs'_eq : s' = { s with
      mate := (rerootPass n pair3.2 s.blossoms pair3.1).1
      blossoms := (rerootPass n pair3.2 s.blossoms pair3.1).2
      augmented := true } := by
    simp only [s', augmentStep_eq, bu, bv, pu, pv, need0, need1, mate1, pair2, pair3]
  -- Count drop: the two unmatched root bases `baseU ∈ root_u` and `baseV ∈ root_v` are the ONLY
  -- unmatched vertices of `s` whose `s.top ∈ markedTops`!
  have hget_root_base : ∀ b₀, isTopBlossom n s b₀ = true → s.label.getD b₀ 0 = 1 →
      ∃ base < n, s.top.getD base base = treeRoot n s b₀ ∧ s.mate.getD base none = none ∧
        treeRoot n s b₀ ∈ pathToRoot n s b₀ := by
    intro b₀ hb₀ hb₀1
    have hsp := pathToRoot_spec h hb₀ (Or.inl hb₀1)
    have hfr := hdepth _ hsp.2.2.2.2.2.1
    rcases hfr.2.2.1 hsp.2.2.2.2.2.2.1 with ⟨_, base, hbin, hbm⟩ | ⟨_, _, hte', _⟩
    · obtain ⟨v₀, hv₀, hv₀eq⟩ := isTopBlossom_eq_true_iff.mp hsp.2.2.2.2.2.1
      have hblt : base < n :=
        (active_verts_props h.base _ (hv₀eq ▸ (h.base.top_inv.2.1 v₀ hv₀).1)).2.1 base hbin
      have hbt : s.top.getD base base = treeRoot n s b₀ :=
        h.base.top_inv.2.2.1 base hblt _ hsp.2.2.2.2.2.1 hbin
      have hLne : pathToRoot n s b₀ ≠ [] := by
        intro hnil; have := hsp.1; rw [hnil] at this; cases this
      have hrmem : treeRoot n s b₀ ∈ pathToRoot n s b₀ := by
        simp only [treeRoot_eq]
        have h1 : ∀ (M : List ℕ) (hM : M ≠ []) (d : ℕ), M.getLastD d = M.getLast hM := by
          intro M; induction M with
          | nil => intro hM _; exact absurd rfl hM
          | cons a rs ih =>
            intro _ d; cases rs with | nil => rfl | cons b rs' => exact ih (by simp) a
        rw [h1 _ hLne b₀]; exact List.getLast_mem hLne
      exact ⟨base, hblt, hbt, hbm, hrmem⟩
    · rw [hsp.2.2.2.2.1] at hte'; cases hte'
  obtain ⟨baseU, hbaseU_lt, hbaseU_top, hbaseU_unm, hru_mem⟩ := hget_root_base bu hbu_top hlu
  obtain ⟨baseV, hbaseV_lt, hbaseV_top, hbaseV_unm, hrv_mem⟩ := hget_root_base bv hbv_top hlv
  have hbase_ne : baseU ≠ baseV := fun heq => hroot_ne (hbaseU_top.symm.trans (heq ▸ hbaseV_top))
  have hunm_only_roots : ∀ x < n, s.mate.getD x none = none → s.top.getD x x ∈ markedTops →
      x = baseU ∨ x = baseV := by
    intro x hx hxm hxmt
    have hxt : isTopBlossom n s (s.top.getD x x) = true :=
      isTopBlossom_eq_true_iff.mpr ⟨x, hx, rfl⟩
    have hact := (h.base.top_inv.2.1 x hx).1
    obtain ⟨base, _, _, hbase_in⟩ := blossom_near_perfect h.base _ hact
    have hxb : x = base := by
      by_contra hne'
      obtain ⟨_, _, hm'⟩ := hbase_in x (h.base.top_inv.2.1 x hx).2 hne'
      rw [hxm] at hm'; cases hm'
    have hfx := hdepth _ hxt
    -- `s.top[x]` must have `s.treeEdge[s.top[x]] = none` (cannot be non-root `S` or `T`!):
    have hte_none : s.treeEdge.getD (s.top.getD x x) none = none := by
      rcases hfx.1 with h0 | h1 | h2
      · exact (hfx.2.1 h0).1
      · rcases hfx.2.2.1 h1 with ⟨hn, _⟩ | ⟨p', q', _, hp'n, hq'in, hp'ne, _, _, hp'm⟩
        · exact hn
        · exfalso
          have hq'm := (h.base.mate_ok.2 p' hp'n q' hp'm).2.2
          have hq'b : q' = base := by
            by_contra hne'
            obtain ⟨z, hzin, hm'⟩ := hbase_in q' hq'in hne'
            have hzp := Option.some.inj (hm'.symm.trans hq'm)
            exact hp'ne (h.base.top_inv.2.2.1 p' hp'n _ hxt (hzp ▸ hzin))
          rw [← hxb] at hq'b; rw [hq'b, hxm] at hq'm; cases hq'm
      · exfalso
        obtain ⟨_, x', w', hx'in, hx'm, hw'ne, _, _⟩ := hfx.2.2.2 h2
        have hx'b : x' = base := by
          by_contra hne'
          obtain ⟨z, hzin, hm'⟩ := hbase_in x' hx'in hne'
          have hzw := Option.some.inj (hm'.symm.trans hx'm)
          have hx'lt := (active_verts_props h.base _ hact).2.1 x' hx'in
          have hw'lt := (h.base.mate_ok.2 x' hx'lt w' hx'm).1
          exact hw'ne (h.base.top_inv.2.2.1 w' hw'lt _ hxt (hzw ▸ hzin))
        rw [← hxb] at hx'b; rw [hx'b, hxm] at hx'm; cases hx'm
    -- Any node on `pu` (resp. `pv`) with `treeEdge = none` is `treeRoot bu` (resp. `treeRoot bv`):
    have huniq_in : ∀ base₀, base₀ < n → s.top.getD base₀ base₀ = s.top.getD x x →
        s.mate.getD base₀ none = none → x = base₀ := by
      intro base₀ hb₀lt hb₀top hb₀m
      have hb₀b : base₀ = base := by
        by_contra hne'
        obtain ⟨_, _, hm'⟩ := hbase_in base₀ (hb₀top ▸ (h.base.top_inv.2.1 base₀ hb₀lt).2) hne'
        rw [hb₀m] at hm'; cases hm'
      exact hxb.trans hb₀b.symm
    have htr_self : treeRoot n s (s.top.getD x x) = s.top.getD x x := by
      simp only [treeRoot_eq, pathToRoot_eq]
      cases n with
      | zero => omega
      | succ n' => simp only [pathToRootAux_succ, hte_none]; rfl
    rcases List.mem_append.mp hxmt with hxu | hxv
    · left
      have hroot_eq := htr_self.symm.trans
        (treeRoot_eq_of_mem_pathToRoot h hbu_top (Or.inl hlu) hxu)
      exact huniq_in baseU hbaseU_lt (hbaseU_top.trans hroot_eq.symm) hbaseU_unm
    · right
      have hroot_eq := htr_self.symm.trans
        (treeRoot_eq_of_mem_pathToRoot h hbv_top (Or.inl hlv) hxv)
      exact huniq_in baseV hbaseV_lt (hbaseV_top.trans hroot_eq.symm) hbaseV_unm
  have hunm_drop : unmatchedCount n s' + 2 = unmatchedCount n s := by
    simp only [unmatchedCount_eq]
    refine filter_length_drop_two (List.range n)
      (fun x => (s.mate.getD x none).isNone)
      (fun x => (s'.mate.getD x none).isNone)
      List.nodup_range hbase_ne (List.mem_range.mpr hbaseU_lt) (List.mem_range.mpr hbaseV_lt)
      (by rw [hbaseU_unm]; rfl) (by rw [hbaseV_unm]; rfl)
      ?_ ?_ ?_
    · rw [Bool.eq_false_iff, hs'_eq]
      intro hc
      have h1 := (hrr.2.2.2 baseU hbaseU_lt).mp hc
      exact h1.2 (List.mem_append_left pv (hbaseU_top ▸ hru_mem))
    · rw [Bool.eq_false_iff, hs'_eq]
      intro hc
      have h1 := (hrr.2.2.2 baseV hbaseV_lt).mp hc
      exact h1.2 (List.mem_append_right pu (hbaseV_top ▸ hrv_mem))
    · intro x hxL hxU hxV
      have hx := List.mem_range.mp hxL
      rw [hs'_eq]
      cases hq : ((rerootPass n pair3.2 s.blossoms pair3.1).1.getD x none).isNone with
      | true => exact ((hrr.2.2.2 x hx).mp hq).1.symm
      | false =>
        symm
        rw [Bool.eq_false_iff]
        intro hps
        have hxnm : s.top.getD x x ∉ markedTops := fun hxm => by
          rcases hunm_only_roots x hx (Option.isNone_iff_eq_none.mp hps) hxm with rfl | rfl
          · exact hxU rfl
          · exact hxV rfl
        have hqt := (hrr.2.2.2 x hx).mpr ⟨hps, hxnm⟩
        change ((rerootPass n pair3.2 s.blossoms pair3.1).1.getD x none).isNone = true at hqt
        rw [hq] at hqt; cases hqt
  refine ⟨by rw [hs'_eq]; exact hrr.1, by rw [hs'_eq], hunm_drop,
    by rw [hs'_eq]; exact hrr.2.1, by rw [hs'_eq], fun i hi => by rw [hs'_eq]; exact hrr.2.2.1 i hi⟩

end Papers.arxiv_2311_17010
