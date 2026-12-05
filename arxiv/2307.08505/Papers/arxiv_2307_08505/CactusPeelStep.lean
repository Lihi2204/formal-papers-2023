module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2307_08505.CactusPeelWalk

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
# Cactus Ear-Peeling Step Preservation (`arXiv:2307.08505`)

Proves `peelInv_step_leaf` and `peelInv_step_cycle`: both degree-1 leaf peeling and leaf-cycle
peeling preserve `PeelInv` and strictly decrease the number of active vertices.
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph

section CactusPeelStep

variable {n : ℕ}

lemma peelInv_step_leaf {adj : List (List Bool)} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hadj : MatchesAdjMatrix adj G) {r : ℕ}
    {active : List Bool} {tables : List DPTable}
    (hinv : PeelInv G r active tables)
    {uN pN : ℕ} (hfind : findLeafVertex adj active = some (uN, pN)) :
    let tU := tables.getD uN (initVertexTable r uN)
    let tP := tables.getD pN (initVertexTable r pN)
    let tP' := combinePointTable n r tP (shiftEdgeTable n r tU)
    PeelInv G r (active.set uN false) (tables.set pN tP') ∧
    (active.set uN false).count true < active.count true := by
  intro tU tP tP'
  rw [findLeafVertex_eq] at hfind
  obtain ⟨l₁, uN', l₂, hsplit, hsome, -⟩ := List.findSome?_eq_some_iff.mp hfind
  have hu_mem : uN' ∈ List.range adj.length := hsplit ▸ List.mem_append_right l₁ List.mem_cons_self
  have hu_lt : uN' < n := by rw [List.mem_range, hadj.1] at hu_mem; exact hu_mem
  split_ifs at hsome with hu_act
  dsimp only at hsome
  split_ifs at hsome with hdeg
  injection hsome with hpair
  injection hpair with hu_eq hp_eq
  subst uN'
  let u : Fin n := ⟨uN, hu_lt⟩
  obtain ⟨wN, hns⟩ : ∃ wN, activeNeighbors adj active uN = [wN] := by
    match h : activeNeighbors adj active uN with
    | [wN] => exact ⟨wN, rfl⟩
    | [] | _ :: _ :: _ => rw [h] at hdeg; simp at hdeg
  have hp_val : pN = wN := by rw [← hp_eq, hns]; rfl
  subst hp_val
  obtain ⟨hp_lt, hp_act, hadj_up⟩ :=
    (mem_activeNeighbors_iff hadj (u := u) (v := pN)).mp
      (by dsimp [u]; rw [hns]; exact List.mem_cons_self)
  let p : Fin n := ⟨pN, hp_lt⟩
  have hu_act' : u ∈ activeSet n active := mem_activeSet.mpr hu_act
  have hup : u ≠ p := hadj_up.ne
  have huniq_nbr : ∀ w ∈ activeSet n active, G.Adj u w → w = p := by
    intro w hw_act hadj_uw
    have hmem : w.val ∈ activeNeighbors adj active uN :=
      (mem_activeNeighbors_iff hadj (u := u) (v := w.val)).mpr ⟨w.isLt, hw_act, hadj_uw⟩
    rw [hns, List.mem_singleton] at hmem
    exact Fin.ext hmem
  obtain ⟨R, hvR, hdisj, hcov, hsep, htab⟩ := hinv.exists_regions
  have hA' : activeSet n (active.set uN false) = (activeSet n active).erase u :=
    activeSet_set_false hinv.active_len u
  have hp_in_A' : p ∈ activeSet n (active.set uN false) :=
    hA' ▸ Finset.mem_erase.mpr ⟨hup.symm, hp_act⟩
  have hcount_lt : (active.set uN false).count true < active.count true := by
    rw [← activeSet_card_eq_count (n := n) (by simp [hinv.active_len]),
      ← activeSet_card_eq_count (n := n) hinv.active_len, hA', Finset.card_erase_of_mem hu_act']
    have := Finset.card_pos.mpr ⟨u, hu_act'⟩
    omega
  refine ⟨⟨by simp [hinv.active_len], by simp [hinv.tables_len], ⟨p, hp_in_A'⟩, ?_, ?_⟩,
    hcount_lt⟩
  · -- Connectivity of `G.induce A'`: shortcut any walk in `G.induce A` around `u` via `p`!
    have : Nonempty (activeSet n (active.set uN false) : Set (Fin n)) := ⟨⟨p, hp_in_A'⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    have hxA : x ∈ activeSet n active := Finset.mem_of_mem_erase (hA' ▸ hx)
    have hyA : y ∈ activeSet n active := Finset.mem_of_mem_erase (hA' ▸ hy)
    have hx_ne : x ≠ u := (Finset.mem_erase.mp (hA' ▸ hx)).1
    have hy_ne : y ≠ u := (Finset.mem_erase.mp (hA' ▸ hy)).1
    obtain ⟨w⟩ := hinv.induce_conn.preconnected ⟨x, hxA⟩ ⟨y, hyA⟩
    -- Strong induction on `w.length`: shortcut any detour through `u` via `p`!
    suffices ∀ k, ∀ {a b : (activeSet n active : Set (Fin n))}
        (q : (G.induce (activeSet n active : Set (Fin n))).Walk a b),
        q.length ≤ k → (ha : a.1 ≠ u) → (hb : b.1 ≠ u) →
        (G.induce (activeSet n (active.set uN false) : Set (Fin n))).Reachable
          ⟨a.1, hA' ▸ Finset.mem_erase.mpr ⟨ha, a.2⟩⟩
          ⟨b.1, hA' ▸ Finset.mem_erase.mpr ⟨hb, b.2⟩⟩ by
      exact this w.length w le_rfl hx_ne hy_ne
    intro k
    induction k with
    | zero =>
      intro a b q hlen ha hb
      cases q with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro a b q hlen ha hb
      cases q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a c b hac rest =>
        by_cases hc : c.1 = u
        · -- `a — u — d — ... — b`: `a = p` and `d = p`, so shortcut directly to `rest'`!
          have hap : a.1 = p := huniq_nbr a.1 a.2 (hc ▸ hac.symm)
          cases rest with
          | nil => exact absurd hc hb
          | @cons _ d _ hcd rest' =>
            have hdp : d.1 = p := huniq_nbr d.1 d.2 (hc ▸ hcd)
            have hd_ne : d.1 ≠ u := hdp ▸ hup.symm
            have hrest_r := ih rest' (by simp only [Walk.length_cons] at hlen; omega) hd_ne hb
            have heq_ad : (⟨a.1, hA' ▸ Finset.mem_erase.mpr ⟨ha, a.2⟩⟩ :
                (activeSet n (active.set uN false) : Set (Fin n))) =
                ⟨d.1, hA' ▸ Finset.mem_erase.mpr ⟨hd_ne, d.2⟩⟩ :=
              Subtype.ext (hap.trans hdp.symm)
            exact heq_ad ▸ hrest_r
        · have hac' : (G.induce (activeSet n (active.set uN false) : Set (Fin n))).Adj
              ⟨a.1, hA' ▸ Finset.mem_erase.mpr ⟨ha, a.2⟩⟩
              ⟨c.1, hA' ▸ Finset.mem_erase.mpr ⟨hc, c.2⟩⟩ := hac
          exact hac'.reachable.trans
            (ih rest (by simp only [Walk.length_cons] at hlen; omega) hc hb)
  · -- New regions `R'`: merge `R u` into `R p`!
    let R' : Fin n → Finset (Fin n) := fun v ↦ if v = p then R p ∪ R u else R v
    have hsep_p : ∀ x ∈ R p ∪ R u, ∀ y : Fin n, y ∉ R p ∪ R u → Separates G p x y := by
      intro x hx y hy
      rcases Finset.mem_union.mp hx with hxp | hxu
      · exact hsep p hp_act x hxp y (fun h ↦ hy (Finset.mem_union_left _ h))
      · rw [separates_iff]
        intro q
        have hu_in : u ∈ q.support := (hsep u hu_act' x hxu y
          (fun h ↦ hy (Finset.mem_union_right _ h))).mem_support q
        have hwalk : ∀ {s t : Fin n} (w : G.Walk s t), s ∈ R u → t ∉ R p ∪ R u → p ∈ w.support := by
          intro s t w
          induction w with
          | nil => intro hs ht; exact absurd (Finset.mem_union_right _ hs) ht
          | @cons a b c hab rest ih =>
            intro ha hc
            by_cases hb : b ∈ R u
            · exact List.mem_cons_of_mem a (ih hb hc)
            · obtain ⟨v, hv_act, hbv⟩ := hcov b
              have hvu : v ≠ u := fun h ↦ hb (h ▸ hbv)
              obtain ⟨hav_eq, hbv_eq⟩ := edge_between_regions hvR hdisj hsep hu_act' hv_act hvu.symm
                ha hbv hab
              have hvp : v = p := huniq_nbr v hv_act (hav_eq ▸ hbv_eq ▸ hab)
              rw [← hvp, ← hbv_eq]
              exact List.mem_cons_of_mem a rest.start_mem_support
        exact Walk.support_dropUntil_subset_support q hu_in
          (hwalk (q.dropUntil u hu_in) (hvR u hu_act') hy)
    refine ⟨R', ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      dsimp [R']; split_ifs with hvp
      · subst hvp; exact Finset.mem_union_left _ (hvR p hp_act)
      · exact hvR v (Finset.mem_of_mem_erase (hA' ▸ hv))
    · intro a ha b hb hab
      have haA : a ∈ activeSet n active := Finset.mem_of_mem_erase (hA' ▸ ha)
      have hbA : b ∈ activeSet n active := Finset.mem_of_mem_erase (hA' ▸ hb)
      have ha_nu : a ≠ u := (Finset.mem_erase.mp (hA' ▸ ha)).1
      have hb_nu : b ≠ u := (Finset.mem_erase.mp (hA' ▸ hb)).1
      dsimp [R']
      by_cases hap : a = p <;> by_cases hbp : b = p <;> simp only [hap, hbp, ↓reduceIte]
      · exact absurd (hap.trans hbp.symm) hab
      · subst hap
        exact Finset.disjoint_union_left.mpr
          ⟨hdisj p haA b hbA hab, hdisj u hu_act' b hbA hb_nu.symm⟩
      · subst hbp
        exact Finset.disjoint_union_right.mpr
          ⟨hdisj a haA p hbA hab, hdisj a haA u hu_act' ha_nu⟩
      · exact hdisj a haA b hbA hab
    · intro w
      obtain ⟨v, hv_act, hwv⟩ := hcov w
      by_cases hvu : v = u
      · subst hvu
        exact ⟨p, hp_in_A', by dsimp [R']; simp [hwv]⟩
      · have hv' : v ∈ activeSet n (active.set uN false) :=
          hA' ▸ Finset.mem_erase.mpr ⟨hvu, hv_act⟩
        refine ⟨v, hv', ?_⟩
        dsimp [R']; split_ifs with hvp
        · subst hvp; exact Finset.mem_union_left _ hwv
        · exact hwv
    · intro v hv x hx y hy
      dsimp [R'] at hx hy
      split_ifs at hx hy with hvp
      · subst hvp; exact hsep_p x hx y hy
      · exact hsep v (Finset.mem_of_mem_erase (hA' ▸ hv)) x hx y hy
    · intro v hv
      have hvA : v ∈ activeSet n active := Finset.mem_of_mem_erase (hA' ▸ hv)
      have hget : (tables.set pN tP').getD v.val (initVertexTable r v.val) =
          if v = p then tP' else tables.getD v.val (initVertexTable r v.val) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
        by_cases hvp : v = p
        · subst hvp
          have hlt : pN < tables.length := hinv.tables_len.symm ▸ p.isLt
          simp [hlt, p]
        · have hne : pN ≠ v.val := fun h ↦ hvp (Fin.ext h.symm)
          simp [hne, hvp]
      rw [hget]
      dsimp [R']
      split_ifs with hvp
      · subst hvp
        have hsep_up : ∀ w ∈ R u, G.dist p w = G.dist u w + 1 := by
          intro w hw
          have hp_not : p ∉ R u := Finset.disjoint_right.mp (hdisj u hu_act' p hp_act hup)
            (hvR p hp_act)
          have hsp : Separates G u p w := (hsep u hu_act' w hw p hp_not).symm
          rw [dist_eq_add_of_separates hconn hsp]
          have hpu : G.dist p u = 1 :=
            le_antisymm (G.dist_le (Walk.cons hadj_up.symm Walk.nil))
              (Nat.succ_le_of_lt ((hconn.preconnected p u).pos_dist_of_ne hup.symm))
          omega
        have hsep_pu : ∀ x ∈ R p, ∀ y ∈ R u, G.dist x y = G.dist x p + G.dist p y := by
          intro x hx y hy
          have hy_not : y ∉ R p := Finset.disjoint_right.mp (hdisj p hp_act u hu_act' hup.symm) hy
          exact dist_eq_add_of_separates hconn (hsep p hp_act x hx y hy_not)
        exact tableExact_combinePoint hconn (htab p hp_act)
          (tableExact_shiftEdge (htab u hu_act') (hvR u hu_act') hsep_up)
          (hdisj p hp_act u hu_act' hup.symm) hsep_pu
      · exact htab v hvA

/-- Step preservation for Move 2 (peeling a leaf cycle `(p, vs)` into `p`). -/
lemma peelInv_step_cycle {adj : List (List Bool)} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hadj : MatchesAdjMatrix adj G) {r : ℕ}
    {active : List Bool} {tables : List DPTable}
    (hinv : PeelInv G r active tables)
    {pN : ℕ} {vs : List ℕ} (hfind : findLeafCycle adj active = some (pN, vs)) :
    let tC := peelCycleTable n r vs tables
    let tP := tables.getD pN (initVertexTable r pN)
    let tP' := combinePointTable n r tP tC
    PeelInv G r (deactivateList active vs) (tables.set pN tP') ∧
    (deactivateList active vs).count true < active.count true := by
  intro tC tP tP'
  classical
  rw [findLeafCycle_eq] at hfind
  obtain ⟨l₁, uN, l₂, hsplit, htrace, -⟩ := List.findSome?_eq_some_iff.mp hfind
  have hu_mem : uN ∈ List.range adj.length := hsplit ▸ List.mem_append_right l₁ List.mem_cons_self
  have hu_lt : uN < n := by rw [List.mem_range, hadj.1] at hu_mem; exact hu_mem
  obtain ⟨p, v, hp_val, hvs_eq, hcyc⟩ := traceLeafCycleFrom_sound hadj hu_lt htrace
  subst hp_val
  let m := vs.length
  have hm : 2 ≤ m := hcyc.hm
  obtain ⟨R, hvR, hdisj, hcov, hsep, htab⟩ := hinv.exists_regions
  let RC : Finset (Fin n) := prefixUnion (fun i : Fin m ↦ R (v i)) m
  have hmem_RC : ∀ x : Fin n, x ∈ RC ↔ ∃ i : Fin m, x ∈ R (v i) := by
    intro x; simp [RC, mem_prefixUnion]
  have hmem_vs : ∀ w : Fin n, w.val ∈ vs ↔ ∃ i : Fin m, w = v i := by
    intro w
    rw [hvs_eq, List.mem_map]
    constructor
    · rintro ⟨i, -, hi⟩; exact ⟨i, Fin.ext hi.symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, List.mem_finRange i, rfl⟩
  have hA' : activeSet n (deactivateList active vs) =
      (activeSet n active).filter fun w ↦ w.val ∉ vs :=
    activeSet_deactivateList hinv.active_len
  have hp_in_A' : p ∈ activeSet n (deactivateList active vs) := by
    rw [hA', Finset.mem_filter]
    exact ⟨hcyc.p_act, fun h ↦ by obtain ⟨i, hi⟩ := (hmem_vs p).mp h; exact hcyc.v_ne_p i hi.symm⟩
  have hv0_in_A : v ⟨0, by omega⟩ ∈ activeSet n active := hcyc.v_act ⟨0, by omega⟩
  have hv0_not_A' : v ⟨0, by omega⟩ ∉ activeSet n (deactivateList active vs) := by
    rw [hA', Finset.mem_filter]
    intro h; exact h.2 ((hmem_vs _).mpr ⟨⟨0, by omega⟩, rfl⟩)
  have hcount_lt : (deactivateList active vs).count true < active.count true := by
    rw [← activeSet_card_eq_count (by rw [length_deactivateList, hinv.active_len]),
      ← activeSet_card_eq_count hinv.active_len]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨by rw [hA']; exact Finset.filter_subset _ _, fun h ↦ hv0_not_A' (h ▸ hv0_in_A)⟩)
  -- Key separation: `p` separates `RC` from `V \ RC`!
  have hsep_RC : ∀ x ∈ RC, ∀ y : Fin n, y ∉ RC → Separates G p x y := by
    intro x hx y hy
    rw [separates_iff]
    intro q
    have hwalk : ∀ {s t : Fin n} (w : G.Walk s t), s ∈ RC → t ∉ RC → p ∈ w.support := by
      intro s t w
      induction w with
      | nil => intro hs ht; exact absurd hs ht
      | @cons a b c hab rest ih =>
        intro ha hc
        by_cases hb : b ∈ RC
        · exact List.mem_cons_of_mem a (ih hb hc)
        · obtain ⟨i, hai⟩ := (hmem_RC a).mp ha
          obtain ⟨u, hu_act, hbu⟩ := hcov b
          have huv : u ≠ v i := fun h ↦ hb ((hmem_RC b).mpr ⟨i, h ▸ hbu⟩)
          obtain ⟨hav, hbu_eq⟩ := edge_between_regions hvR hdisj hsep (hcyc.v_act i) hu_act huv.symm
            hai hbu hab
          have hu_nbr := leafCycleSpec_nbrs hcyc i hu_act (hav ▸ hbu_eq ▸ hab)
          rcases hu_nbr with ⟨rfl, _⟩ | ⟨j, rfl, _⟩
          · rw [← hbu_eq]; exact List.mem_cons_of_mem a rest.start_mem_support
          · exact absurd ((hmem_RC b).mpr ⟨j, hbu_eq ▸ hvR (v j) (hcyc.v_act j)⟩) hb
    exact hwalk q hx hy
  -- Exact distance from `p` to `x ∈ R (v i)` via the 1-Lipschitz potential `cycleIdx`!
  have hdist_p_vi : ∀ i : Fin m, G.dist p (v i) = min (i.val + 1) (m - i.val) := by
    intro i
    apply le_antisymm
    · refine le_min ?_ ?_
      · -- Walk forward `p → v 0 → v 1 → … → v i` of length `i.val + 1`:
        suffices ∀ k (hk : k < m), G.dist p (v ⟨k, hk⟩) ≤ k + 1 from this i.val i.isLt
        intro k
        induction k with
        | zero => intro hk; exact G.dist_le (Walk.cons hcyc.adj_p_first Walk.nil)
        | succ k ih =>
          intro hk
          have htri := hconn.dist_triangle (u := p) (v := v ⟨k, by omega⟩) (w := v ⟨k + 1, hk⟩)
          have h1 : G.dist (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) ≤ 1 := by
            simpa using G.dist_le (Walk.cons (hcyc.adj_step ⟨k, by omega⟩ hk) Walk.nil)
          have hih := ih (by omega)
          omega
      · -- Walk backward `p → v (m - 1) → … → v i` of length `m - i.val`:
        suffices ∀ d (hd : d < m), G.dist p (v ⟨m - 1 - d, by omega⟩) ≤ d + 1 by
          have h := this (m - 1 - i.val) (by omega)
          have heq : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          rw [heq] at h; omega
        intro d
        induction d with
        | zero =>
          intro hd
          have heq : (⟨m - 1 - 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext rfl
          rw [heq]
          exact G.dist_le (Walk.cons hcyc.adj_p_last Walk.nil)
        | succ d ih =>
          intro hd
          have htri := hconn.dist_triangle (u := p)
            (v := v ⟨m - 1 - d, by omega⟩) (w := v ⟨m - 1 - (d + 1), by omega⟩)
          have hadj_b : G.Adj (v ⟨m - 1 - d, by omega⟩) (v ⟨m - 1 - (d + 1), by omega⟩) := by
            have hst := hcyc.adj_step ⟨m - 1 - (d + 1), by omega⟩ (by dsimp; omega)
            have heq : (⟨(⟨m - 1 - (d + 1), by omega⟩ : Fin m).val + 1, by dsimp; omega⟩ : Fin m) =
                ⟨m - 1 - d, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at hst; exact hst.symm
          have h1 : G.dist (v ⟨m - 1 - d, by omega⟩) (v ⟨m - 1 - (d + 1), by omega⟩) ≤ 1 :=
            G.dist_le (Walk.cons hadj_b Walk.nil)
          have hih := ih (by omega)
          omega
    · -- Lower bound via 1-Lipschitz potential `cycleIdx` on ALL of `G`!
      classical
      let cycPot : Fin n → ℕ := fun z ↦
        if hz : ∃ k : Fin m, z ∈ R (v k) then min (hz.choose.val + 1) (m - hz.choose.val) else 0
      have hcycPot_eq : ∀ (k : Fin m) (z : Fin n), z ∈ R (v k) →
          cycPot z = min (k.val + 1) (m - k.val) := by
        intro k z hz
        have hex : ∃ j : Fin m, z ∈ R (v j) := ⟨k, hz⟩
        simp only [cycPot, hex, ↓reduceDIte]
        have hEq : hex.choose = k := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hdisj _ (hcyc.v_act _) _ (hcyc.v_act _)
              (fun h ↦ hne (hcyc.v_inj h))) hex.choose_spec hz
        rw [hEq]
      have hcycPot_out : ∀ z : Fin n, z ∉ RC → cycPot z = 0 := by
        intro z hz
        have hno : ¬ ∃ k : Fin m, z ∈ R (v k) := fun h ↦ hz ((hmem_RC z).mpr h)
        simp [cycPot, hno]
      have hlip : ∀ a b : Fin n, True → True → G.Adj a b →
          cycPot a ≤ cycPot b + 1 ∧ cycPot b ≤ cycPot a + 1 := by
        intro a b _ _ hab
        by_cases ha : a ∈ RC <;> by_cases hb : b ∈ RC
        · obtain ⟨ka, hka⟩ := (hmem_RC a).mp ha
          obtain ⟨kb, hkb⟩ := (hmem_RC b).mp hb
          rw [hcycPot_eq ka a hka, hcycPot_eq kb b hkb]
          by_cases heq : ka = kb
          · subst heq; omega
          · obtain ⟨ha_eq, hb_eq⟩ := edge_between_regions hvR hdisj hsep
              (hcyc.v_act ka) (hcyc.v_act kb) (fun h ↦ heq (hcyc.v_inj h)) hka hkb hab
            rcases leafCycleSpec_nbrs hcyc ka (hcyc.v_act kb) (ha_eq ▸ hb_eq ▸ hab) with
              ⟨hp_eq, _⟩ | ⟨j, hj_eq, hstep⟩
            · exact absurd hp_eq (hcyc.v_ne_p kb)
            · have hjk : kb = j := hcyc.v_inj hj_eq
              subst hjk; omega
        · obtain ⟨ka, hka⟩ := (hmem_RC a).mp ha
          rw [hcycPot_eq ka a hka, hcycPot_out b hb]
          obtain ⟨u, hu_act, hbu⟩ := hcov b
          have huv : u ≠ v ka := fun h ↦ hb ((hmem_RC b).mpr ⟨ka, h ▸ hbu⟩)
          obtain ⟨ha_eq, hb_eq⟩ := edge_between_regions hvR hdisj hsep
            (hcyc.v_act ka) hu_act huv.symm hka hbu hab
          rcases leafCycleSpec_nbrs hcyc ka hu_act (ha_eq ▸ hb_eq ▸ hab) with
            ⟨_, h0 | hl⟩ | ⟨j, rfl, _⟩
          · omega
          · omega
          · exact absurd ((hmem_RC b).mpr ⟨j, hb_eq ▸ hvR (v j) (hcyc.v_act j)⟩) hb
        · obtain ⟨kb, hkb⟩ := (hmem_RC b).mp hb
          rw [hcycPot_out a ha, hcycPot_eq kb b hkb]
          obtain ⟨u, hu_act, hau⟩ := hcov a
          have huv : u ≠ v kb := fun h ↦ ha ((hmem_RC a).mpr ⟨kb, h ▸ hau⟩)
          obtain ⟨hb_eq, ha_eq⟩ := edge_between_regions hvR hdisj hsep
            (hcyc.v_act kb) hu_act huv.symm hkb hau hab.symm
          rcases leafCycleSpec_nbrs hcyc kb hu_act (hb_eq ▸ ha_eq ▸ hab.symm) with
            ⟨_, h0 | hl⟩ | ⟨j, rfl, _⟩
          · omega
          · omega
          · exact absurd ((hmem_RC a).mpr ⟨j, ha_eq ▸ hvR (v j) (hcyc.v_act j)⟩) ha
        · rw [hcycPot_out a ha, hcycPot_out b hb]; omega
      obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist p (v i)
      have hdiff := abs_diff_le_walk_length cycPot hlip q (fun _ _ ↦ trivial)
      have hp_not_RC : p ∉ RC := by
        intro h; obtain ⟨k, hk⟩ := (hmem_RC p).mp h
        exact Finset.disjoint_left.mp
          (hdisj p hcyc.p_act (v k) (hcyc.v_act k) (hcyc.v_ne_p k).symm) (hvR p hcyc.p_act) hk
      rw [hcycPot_out p hp_not_RC, hcycPot_eq i (v i) (hvR (v i) (hcyc.v_act i)), hq] at hdiff
      omega
  have hdist_p : ∀ i : Fin m, ∀ x ∈ R (v i),
      G.dist p x = min ((i.val + 1) + G.dist (v i) x) ((m - i.val) + G.dist (v i) x) := by
    intro i x hx
    have hp_not : p ∉ R (v i) := Finset.disjoint_left.mp
      (hdisj p hcyc.p_act (v i) (hcyc.v_act i) (hcyc.v_ne_p i).symm) (hvR p hcyc.p_act)
    rw [dist_eq_add_of_separates hconn (hsep (v i) (hcyc.v_act i) x hx p hp_not).symm,
      hdist_p_vi i]
    omega
  -- Exact distance between `x ∈ R (v i)` and `y ∈ R (v j)` via 1-Lipschitz `idx` on `RC`!
  have hdist_xy : ∀ i j : Fin m, ∀ x ∈ R (v i), ∀ y ∈ R (v j),
      G.dist x y = min (openPathDist G v i j x y) (G.dist x p + G.dist p y) := by
    intro i j x hx y hy
    apply le_antisymm
    · refine le_min ?_ (hconn.dist_triangle)
      rw [openPathDist_eq_ite]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ↓reduceIte]
        have hopen_v : G.dist (v i) (v j) ≤
            if i.val ≤ j.val then j.val - i.val else i.val - j.val := by
          suffices ∀ a b : Fin m, a.val ≤ b.val → G.dist (v a) (v b) ≤ b.val - a.val by
            split_ifs with hle
            · exact this i j hle
            · rw [G.dist_comm]; exact this j i (by omega)
          intro a b hab
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
          induction d generalizing b with
          | zero =>
            have heq : b = a := Fin.ext (by omega)
            subst heq; simp
          | succ d ih =>
            let b' : Fin m := ⟨a.val + d, by omega⟩
            have htri := hconn.dist_triangle (u := v a) (v := v b') (w := v b)
            have hstep : G.Adj (v b') (v b) := by
              have hst := hcyc.adj_step b' (by dsimp [b']; omega)
              have heq : (⟨b'.val + 1, by dsimp [b']; omega⟩ : Fin m) = b :=
                Fin.ext (by dsimp [b']; omega)
              rwa [heq] at hst
            have h1 : G.dist (v b') (v b) ≤ 1 := G.dist_le (Walk.cons hstep Walk.nil)
            have hih := ih b' (by dsimp [b']; omega) rfl
            have hb'_val : b'.val = a.val + d := rfl
            omega
        have h1 := hconn.dist_triangle (u := x) (v := v i) (w := y)
        have h2 := hconn.dist_triangle (u := v i) (v := v j) (w := y)
        omega
    · obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist x y
      by_cases hp_in : p ∈ q.support
      · refine le_trans (min_le_right _ _) ?_
        have h1 : G.dist x p ≤ (q.takeUntil p hp_in).length := G.dist_le _
        have h2 : G.dist p y ≤ (q.dropUntil p hp_in).length := G.dist_le _
        have hlen : (q.takeUntil p hp_in).length + (q.dropUntil p hp_in).length = q.length := by
          rw [← Walk.length_append, q.take_spec hp_in]
        omega
      · refine le_trans (min_le_left _ _) ?_
        rw [openPathDist_eq_ite]
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, ↓reduceIte]
          -- Every vertex of `q` lies in `RC` (since `p ∉ q.support` and `p` separates `RC` from `V
          -- \ RC`).
          have hq_in_RC : ∀ z ∈ q.support, z ∈ RC := by
            intro z hz
            by_contra hz_out
            have hp_sub := (hsep_RC x ((hmem_RC x).mpr ⟨i, hx⟩) z hz_out).mem_support
              (q.takeUntil z hz)
            exact hp_in (Walk.support_takeUntil_subset_support q hz hp_sub)
          -- `q` passes through `v j` (separating `y` from `x`), and `q.takeUntil (v j)` passes
          -- through `v i`!
          have hx_not_j : x ∉ R (v j) := Finset.disjoint_left.mp
            (hdisj _ (hcyc.v_act i) _ (hcyc.v_act j) (fun h ↦ hij (hcyc.v_inj h))) hx
          have hvj_in : v j ∈ q.support :=
            (hsep (v j) (hcyc.v_act j) y hy x hx_not_j).symm.mem_support q
          have hvj_not_i : v j ∉ R (v i) := Finset.disjoint_right.mp
            (hdisj _ (hcyc.v_act i) _ (hcyc.v_act j) (fun h ↦ hij (hcyc.v_inj h)))
            (hvR (v j) (hcyc.v_act j))
          have hvi_in : v i ∈ (q.takeUntil (v j) hvj_in).support :=
            (hsep (v i) (hcyc.v_act i) x hx (v j) hvj_not_i).mem_support (q.takeUntil (v j) hvj_in)
          let q₁ := (q.takeUntil (v j) hvj_in).takeUntil (v i) hvi_in
          let q₂ := (q.takeUntil (v j) hvj_in).dropUntil (v i) hvi_in
          let q₃ := q.dropUntil (v j) hvj_in
          have hlen12 : q₁.length + q₂.length = (q.takeUntil (v j) hvj_in).length := by
            rw [← Walk.length_append, (q.takeUntil (v j) hvj_in).take_spec hvi_in]
          have hlen123 : (q.takeUntil (v j) hvj_in).length + q₃.length = q.length := by
            rw [← Walk.length_append, q.take_spec hvj_in]
          have hd1 : G.dist x (v i) ≤ q₁.length := G.dist_le q₁
          have hd3 : G.dist (v j) y ≤ q₃.length := G.dist_le q₃
          -- Bound `q₂.length` from below using the 1-Lipschitz index function `idx` on `RC`!
          classical
          let idxPot : Fin n → ℕ := fun z ↦
            if hz : ∃ k : Fin m, z ∈ R (v k) then hz.choose.val else 0
          have hidx_eq : ∀ (k : Fin m) (z : Fin n), z ∈ R (v k) → idxPot z = k.val := by
            intro k z hz
            have hex : ∃ l : Fin m, z ∈ R (v l) := ⟨k, hz⟩
            simp only [idxPot, hex, ↓reduceDIte]
            have hEq : hex.choose = k := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (hdisj _ (hcyc.v_act _) _ (hcyc.v_act _) (fun h ↦ hne (hcyc.v_inj h)))
                hex.choose_spec hz
            rw [hEq]
          have hlip_idx : ∀ a b : Fin n, a ∈ RC → b ∈ RC → G.Adj a b →
              idxPot a ≤ idxPot b + 1 ∧ idxPot b ≤ idxPot a + 1 := by
            intro a b ha hb hab
            obtain ⟨ka, hka⟩ := (hmem_RC a).mp ha
            obtain ⟨kb, hkb⟩ := (hmem_RC b).mp hb
            rw [hidx_eq ka a hka, hidx_eq kb b hkb]
            by_cases heq : ka = kb
            · subst heq; omega
            · obtain ⟨ha_eq, hb_eq⟩ := edge_between_regions hvR hdisj hsep
                (hcyc.v_act ka) (hcyc.v_act kb) (fun h ↦ heq (hcyc.v_inj h)) hka hkb hab
              rcases leafCycleSpec_nbrs hcyc ka (hcyc.v_act kb) (ha_eq ▸ hb_eq ▸ hab) with
                ⟨hp_eq, _⟩ | ⟨l, hl_eq, hstep⟩
              · exact absurd hp_eq (hcyc.v_ne_p kb)
              · have hlk : kb = l := hcyc.v_inj hl_eq
                subst hlk; omega
          have hq2_RC : ∀ z ∈ q₂.support, z ∈ RC := fun z hz ↦
            hq_in_RC z (Walk.support_takeUntil_subset_support q hvj_in
              (Walk.support_dropUntil_subset_support _ hvi_in hz))
          have hdiff := abs_diff_le_walk_length idxPot hlip_idx q₂ hq2_RC
          rw [hidx_eq i (v i) (hvR (v i) (hcyc.v_act i)),
            hidx_eq j (v j) (hvR (v j) (hcyc.v_act j))] at hdiff
          split_ifs <;> omega
  -- Assemble the new `PeelInv`:
  refine ⟨⟨by rw [length_deactivateList, hinv.active_len], by simp [hinv.tables_len],
    ⟨p, hp_in_A'⟩, ?_, ?_⟩, hcount_lt⟩
  · -- Connectivity of `G.induce A'`: shortcut any walk in `G.induce A` through `p`!
    have : Nonempty (activeSet n (deactivateList active vs) : Set (Fin n)) := ⟨⟨p, hp_in_A'⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    have hx' : x ∈ activeSet n (deactivateList active vs) := hx
    have hy' : y ∈ activeSet n (deactivateList active vs) := hy
    rw [hA', Finset.mem_filter] at hx' hy'
    have hxA : x ∈ activeSet n active := hx'.1
    have hyA : y ∈ activeSet n active := hy'.1
    have hx_nv : x.val ∉ vs := hx'.2
    have hy_nv : y.val ∉ vs := hy'.2
    obtain ⟨w⟩ := hinv.induce_conn.preconnected ⟨x, hxA⟩ ⟨y, hyA⟩
    -- Prove by strong induction on `w.length`!
    suffices ∀ k, ∀ {a b : (activeSet n active : Set (Fin n))}
        (q : (G.induce (activeSet n active : Set (Fin n))).Walk a b),
        q.length ≤ k → (ha : a.1.val ∉ vs) → (hb : b.1.val ∉ vs) →
        (G.induce (activeSet n (deactivateList active vs) : Set (Fin n))).Reachable
          ⟨a.1, hA' ▸ Finset.mem_filter.mpr ⟨a.2, ha⟩⟩
          ⟨b.1, hA' ▸ Finset.mem_filter.mpr ⟨b.2, hb⟩⟩ by
      exact this w.length w le_rfl hx_nv hy_nv
    intro k
    induction k with
    | zero =>
      intro a b q hlen ha hb
      cases q with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro a b q hlen ha hb
      cases q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a c b hac rest =>
        by_cases hc : c.1.val ∉ vs
        · have hac' : (G.induce (activeSet n (deactivateList active vs) : Set (Fin n))).Adj
              ⟨a.1, hA' ▸ Finset.mem_filter.mpr ⟨a.2, ha⟩⟩
              ⟨c.1, hA' ▸ Finset.mem_filter.mpr ⟨c.2, hc⟩⟩ := hac
          exact hac'.reachable.trans (ih rest (by simpa using hlen) hc hb)
        · push Not at hc
          obtain ⟨ic, hic⟩ := (hmem_vs c.1).mp hc
          -- `a` is an active neighbor of `c = v ic` outside `vs`, so `a = p`!
          have hap : a.1 = p := by
            rcases leafCycleSpec_nbrs hcyc ic a.2 (hic ▸ hac.symm) with ⟨h, _⟩ | ⟨j, hj, _⟩
            · exact h
            · exact absurd ((hmem_vs a.1).mpr ⟨j, hj⟩) ha
          -- On `rest` from `c ∈ vs` to `b ∉ vs`, `p` MUST appear (by `hsep_RC` lifted to `G`)!
          have hp_in_rest : (⟨p,
            hcyc.p_act⟩ : (activeSet n active : Set (Fin n))) ∈ rest.support := by
            have hb_not_RC : b.1 ∉ RC := by
              intro h; obtain ⟨j, hj⟩ := (hmem_RC b.1).mp h
              have hne : b.1 ≠ v j := fun hEq ↦ hb ((hmem_vs b.1).mpr ⟨j, hEq⟩)
              exact Finset.disjoint_left.mp (hdisj b.1 b.2 (v j) (hcyc.v_act j) hne)
                (hvR b.1 b.2) hj
            have hp_G : p ∈
                (rest.map (Embedding.induce (activeSet n active : Set (Fin n))).toHom).support :=
              (hsep_RC c.1 ((hmem_RC c.1).mpr ⟨ic,
                hic ▸ hvR (v ic) (hcyc.v_act ic)⟩) b.1 hb_not_RC).mem_support
                (rest.map (Embedding.induce (activeSet n active : Set (Fin n))).toHom)
            rw [Walk.support_map, List.mem_map] at hp_G
            obtain ⟨z, hz_sup, hz_eq⟩ := hp_G
            have : z = ⟨p, hcyc.p_act⟩ := Subtype.ext hz_eq
            rwa [← this]
          let rest' := rest.dropUntil ⟨p, hcyc.p_act⟩ hp_in_rest
          have hlen' : rest'.length ≤ k := by
            have h1 := Walk.length_dropUntil_le_length rest hp_in_rest
            simp only [Walk.length_cons] at hlen
            change (rest.dropUntil ⟨p, hcyc.p_act⟩ hp_in_rest).length ≤ k
            omega
          have hp_nv : p.val ∉ vs := by
            have hp' := hp_in_A'; rw [hA', Finset.mem_filter] at hp'; exact hp'.2
          have hreach := ih rest' hlen' hp_nv hb
          have heq_ap : (⟨a.1, hA' ▸ Finset.mem_filter.mpr ⟨a.2, ha⟩⟩ :
              (activeSet n (deactivateList active vs) : Set (Fin n))) =
              ⟨p, hp_in_A'⟩ := Subtype.ext hap
          exact heq_ap ▸ hreach
  · -- New regions `R'`: merge `RC` into `R p`!
    let R' : Fin n → Finset (Fin n) := fun w ↦ if w = p then R p ∪ RC else R w
    have hdisj_pC : Disjoint (R p) RC := by
      rw [Finset.disjoint_right]
      intro z hz hzp
      obtain ⟨i, hzi⟩ := (hmem_RC z).mp hz
      exact Finset.disjoint_left.mp
        (hdisj p hcyc.p_act (v i) (hcyc.v_act i) (hcyc.v_ne_p i).symm) hzp hzi
    refine ⟨R', ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      dsimp [R']; split_ifs with hwp
      · subst hwp; exact Finset.mem_union_left _ (hvR w hcyc.p_act)
      · exact hvR w (Finset.mem_filter.mp (hA' ▸ hw)).1
    · intro a ha b hb hab
      rw [hA', Finset.mem_filter] at ha hb
      have haA : a ∈ activeSet n active := ha.1
      have hbA : b ∈ activeSet n active := hb.1
      have ha_nv : ∀ i : Fin m, a ≠ v i := fun i h ↦ ha.2 ((hmem_vs a).mpr ⟨i, h⟩)
      have hb_nv : ∀ i : Fin m, b ≠ v i := fun i h ↦ hb.2 ((hmem_vs b).mpr ⟨i, h⟩)
      dsimp [R']
      by_cases hap : a = p <;> by_cases hbp : b = p <;> simp only [hap, hbp, ↓reduceIte]
      · exact absurd (hap.trans hbp.symm) hab
      · subst hap
        refine Finset.disjoint_union_left.mpr ⟨hdisj a haA b hbA hab, ?_⟩
        rw [Finset.disjoint_left]
        intro z hz hzb
        obtain ⟨i, hzi⟩ := (hmem_RC z).mp hz
        exact Finset.disjoint_left.mp (hdisj _ (hcyc.v_act i) b hbA (hb_nv i).symm) hzi hzb
      · subst hbp
        refine Finset.disjoint_union_right.mpr ⟨hdisj a haA b hbA hab, ?_⟩
        rw [Finset.disjoint_right]
        intro z hz hza
        obtain ⟨i, hzi⟩ := (hmem_RC z).mp hz
        exact Finset.disjoint_right.mp (hdisj a haA _ (hcyc.v_act i) (ha_nv i)) hzi hza
      · exact hdisj a haA b hbA hab
    · intro w
      obtain ⟨u, hu_act, hwu⟩ := hcov w
      by_cases hu_vs : u.val ∈ vs
      · obtain ⟨i, rfl⟩ := (hmem_vs u).mp hu_vs
        exact ⟨p, hp_in_A', by dsimp [R']; simp [(hmem_RC w).mpr ⟨i, hwu⟩]⟩
      · have hu' : u ∈ activeSet n (deactivateList active vs) :=
          hA' ▸ Finset.mem_filter.mpr ⟨hu_act, hu_vs⟩
        refine ⟨u, hu', ?_⟩
        dsimp [R']; split_ifs with hup
        · subst hup; exact Finset.mem_union_left _ hwu
        · exact hwu
    · intro w hw x hx y hy
      dsimp [R'] at hx hy
      split_ifs at hx hy with hwp
      · subst hwp
        rcases Finset.mem_union.mp hx with hxp | hxC
        · exact hsep w hcyc.p_act x hxp y (fun h ↦ hy (Finset.mem_union_left _ h))
        · exact hsep_RC x hxC y (fun h ↦ hy (Finset.mem_union_right _ h))
      · exact hsep w (Finset.mem_filter.mp (hA' ▸ hw)).1 x hx y hy
    · intro w hw
      have hwA : w ∈ activeSet n active := (Finset.mem_filter.mp (hA' ▸ hw)).1
      have hget : (tables.set p.val tP').getD w.val (initVertexTable r w.val) =
          if w = p then tP' else tables.getD w.val (initVertexTable r w.val) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
        by_cases hwp : w = p
        · subst hwp
          have hlt : w.val < tables.length := hinv.tables_len.symm ▸ w.isLt
          simp [hlt]
        · have hne : p.val ≠ w.val := fun h ↦ hwp (Fin.ext h.symm)
          simp [hne, hwp]
      rw [hget]
      dsimp [R']
      split_ifs with hwp
      · subst hwp
        have hpeel : TableExact G r w RC tC :=
          tableExact_peelCycle hconn hm hvs_eq
            (fun i j hij ↦ hdisj _ (hcyc.v_act i) _ (hcyc.v_act j) (fun h ↦ hij (hcyc.v_inj h)))
            (fun i ↦ hvR (v i) (hcyc.v_act i))
            (fun i ↦ htab (v i) (hcyc.v_act i)) hdist_p hdist_xy
        have hsep_pC : ∀ x ∈ R w, ∀ y ∈ RC, G.dist x y = G.dist x w + G.dist w y := by
          intro x hx y hy
          have hy_not : y ∉ R w := Finset.disjoint_right.mp hdisj_pC hy
          exact dist_eq_add_of_separates hconn (hsep w hcyc.p_act x hx y hy_not)
        exact tableExact_combinePoint hconn (htab w hcyc.p_act) hpeel hdisj_pC hsep_pC
      · exact htab w hwA

end CactusPeelStep

end Papers.arxiv_2307_08505
