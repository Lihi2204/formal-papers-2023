module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v4),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.CoS2ThreeInvolution
public import Papers.arxiv_2309_13774.NonsymmetrisedSum
import Mathlib.Tactic.Ring

/-!
# Evaluation and Complexity of the 3-State CoS-2 Layered DAG

Proves exact evaluation of the 3-state CoS-2 layered DAG `cos2ThreeGraph` over any commutative
ring (`cos2ThreeGraph_eval_eq_connected_sum`) and its `O(n^2 3^n)` node and `O(n^3 3^n)` edge
complexity bounds (`main.tex:102`, `Fig_FLOP.pdf` panel a) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_13774.cos2ThreeNextVert?`: Deterministic unvisited-endpoint selector for
  the lowest interaction line of count `1`.
- `Papers.arxiv_2309_13774.isCoS2ThreeWalk_nodup_connected`,
  `Papers.arxiv_2309_13774.cos2ThreePermCycles_spec`: Exact bijection between nodup 3-state
  CoS-2 walks and connected permutations under `P`.
- `Papers.arxiv_2309_13774.cos2ThreeGraph_eval_eq_connected_sum`: Exact connected-sum
  evaluation of `cos2ThreeGraph n P g` via `cos2ThreeInvolution` over arbitrary `[CommRing R]`.
- `Papers.arxiv_2309_13774.IsCoS2ThreeReachable`, `isCoS2ThreeReachable_inv`,
  `isCoS2ThreeReachable_of_nonzero_prefix`, `cos2ThreeGraph_reachable_nodes_le`,
  `cos2ThreeGraph_reachable_edges_le`: Reachability invariant and `4 * n^2 * 3^n` node /
  `16 * n^3 * 3^n` edge bounds.

## Source correspondence

- `main.tex` (`\label{subsec:approach2}`, line 102)
- `Fig_FLOP.pdf` (panel a)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Deterministic vertex selector and nodup walk bijection -/

/-- Selects an unvisited endpoint of `nextPair? (pairCount P hist)`, or `none` if no
interaction line currently has count `1`. -/
def cos2ThreeNextVert? {n : ℕ} (P : Pairing n) (hist : List (Fin (2 * n))) :
    Option (Fin (2 * n)) :=
  match nextPair? (pairCount P hist) with
  | none => none
  | some p => some (if (pairVerts P p).1 ∈ hist then (pairVerts P p).2 else (pairVerts P p).1)

theorem cos2ThreeNextVert?_def {n : ℕ} (P : Pairing n) (hist : List (Fin (2 * n))) :
    cos2ThreeNextVert? P hist =
      match nextPair? (pairCount P hist) with
      | none => none
      | some p =>
        some (if (pairVerts P p).1 ∈ hist then (pairVerts P p).2 else (pairVerts P p).1) := by
  rfl

theorem cos2ThreeNextVert?_eq_none_iff {n : ℕ} (P : Pairing n) (hist : List (Fin (2 * n))) :
    cos2ThreeNextVert? P hist = none ↔ ∀ p : Fin n, pairCount P hist p ≠ 1 := by
  rw [cos2ThreeNextVert?_def, ← nextPair?_eq_none_iff]
  cases nextPair? (pairCount P hist) <;> simp

theorem cos2ThreeNextVert?_eq_some_iff {n : ℕ} (P : Pairing n) (hist : List (Fin (2 * n)))
    (v : Fin (2 * n)) :
    cos2ThreeNextVert? P hist = some v ↔
      nextPair? (pairCount P hist) = some (pairIdx P v) ∧
        v = if (pairVerts P (pairIdx P v)).1 ∈ hist
            then (pairVerts P (pairIdx P v)).2 else (pairVerts P (pairIdx P v)).1 := by
  rw [cos2ThreeNextVert?_def]
  cases hnx : nextPair? (pairCount P hist) with
  | none => simp
  | some p =>
    simp only [Option.some.injEq]
    refine ⟨fun h ↦ ?_, fun ⟨hp, hv⟩ ↦ ?_⟩
    · have hp_eq : pairIdx P v = p := by
        rw [← h]; split_ifs <;> simp [pairIdx_pairVerts_fst, pairIdx_pairVerts_snd]
      rw [hp_eq]; exact ⟨rfl, h.symm⟩
    · rw [hp]; exact hv.symm

private lemma pairCount_eq_ite_of_nodup {n : ℕ} (P : Pairing n) :
    ∀ {l : List (Fin (2 * n))}, l.Nodup → ∀ p : Fin n,
      pairCount P l p =
        (if (pairVerts P p).1 ∈ l then 1 else 0) + (if (pairVerts P p).2 ∈ l then 1 else 0)
  | [], _, _ => by simp
  | v :: vs, hnd, p => by
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp hnd
    have ih := pairCount_eq_ite_of_nodup P hvs p
    rw [pairCount_cons, ih]
    have h12 := pairVerts_ne P p
    rcases eq_or_ne v (pairVerts P p).1 with rfl | hne1
    · simp [hv, h12.symm]
    · rcases eq_or_ne v (pairVerts P p).2 with rfl | hne2
      · simp [hv, h12]; omega
      · have hnp : pairIdx P v ≠ p := fun h ↦ by
          rcases (pairIdx_mem_iff P v p).mp h with h1 | h2
          · exact hne1 h1
          · exact hne2 h2
        simp [hnp, hne1.symm, hne2.symm]

/-- On any duplicate-free vertex list, every interaction line has `pairCount` at most `2`. -/
theorem pairCount_le_two_of_nodup {n : ℕ} (P : Pairing n) {l : List (Fin (2 * n))}
    (hnd : l.Nodup) (p : Fin n) : pairCount P l p ≤ 2 := by
  have h := pairCount_eq_ite_of_nodup P hnd p
  split_ifs at h <;> omega

private lemma pairVerts_bar_fst {n : ℕ} (P : Pairing n) (p : Fin n) :
    P.bar (pairVerts P p).1 = (pairVerts P p).2 := by
  have heq : pairIdx P (pairVerts P p).1 = pairIdx P (pairVerts P p).2 := by simp
  rcases (pairIdx_eq_pairIdx_iff P _ _).mp heq with h1 | h2
  · exact (pairVerts_ne P p h1).elim
  · have hb := congrArg P.bar h2; simpa using hb

private lemma pairCount_eq_one_iff_bar_notMem {n : ℕ} (P : Pairing n) {l : List (Fin (2 * n))}
    (hnd : l.Nodup) {u : Fin (2 * n)} (hu : u ∈ l) :
    pairCount P l (pairIdx P u) = 1 ↔ P.bar u ∉ l := by
  set p := pairIdx P u
  have h := pairCount_eq_ite_of_nodup P hnd p
  rcases (pairIdx_mem_iff P u p).mp rfl with hu1 | hu2
  · have hbar : (pairVerts P p).2 = P.bar u := by rw [hu1, pairVerts_bar_fst]
    rw [← hu1, hbar] at h; simp only [hu, ↓reduceIte] at h
    by_cases hb : P.bar u ∈ l <;> simp [hb, h]
  · have hbar : (pairVerts P p).1 = P.bar u := by rw [hu2, ← pairVerts_bar_fst, P.bar_bar]
    rw [← hu2, hbar] at h; simp only [hu, ↓reduceIte] at h
    by_cases hb : P.bar u ∈ l <;> simp [hb, h]

private lemma cos2ThreeNextVert?_not_mem_of_nodup {n : ℕ} (P : Pairing n)
    {hist : List (Fin (2 * n))} (hnd : hist.Nodup) {a : Fin (2 * n)}
    (ha : cos2ThreeNextVert? P hist = some a) : a ∉ hist := by
  obtain ⟨hnx, ha_eq⟩ := (cos2ThreeNextVert?_eq_some_iff P hist a).mp ha
  have h1 := ((nextPair?_eq_some_iff _ _).mp hnx).1
  have hite := pairCount_eq_ite_of_nodup P hnd (pairIdx P a)
  rw [h1] at hite; rw [ha_eq]
  by_cases h1m : (pairVerts P (pairIdx P a)).1 ∈ hist
  · simp only [h1m, ↓reduceIte] at hite ⊢
    by_contra h2m; simp [h2m] at hite
  · simp [h1m]

private lemma pairCount_eq_two_of_univ {n : ℕ} (P : Pairing n) {l : List (Fin (2 * n))}
    (hnd : l.Nodup) (huniv : ∀ x : Fin (2 * n), x ∈ l) (p : Fin n) : pairCount P l p = 2 := by
  rw [pairCount_eq_ite_of_nodup P hnd p]; simp [huniv]

/-- For a connected permutation `σ`, `cos2ThreeNextVert? P` always yields an unvisited vertex on
any proper non-empty `σ`-invariant duplicate-free prefix `hist`. -/
theorem cos2ThreeNextVert?_valid_of_connected {n : ℕ} (P : Pairing n)
    {σ : Equiv.Perm (Fin (2 * n))} (hconn : IsConnectedPerm P σ) :
    ∀ hist : List (Fin (2 * n)), hist ≠ [] → hist.Nodup → hist.toFinset ≠ Finset.univ →
      (∀ x, x ∈ hist ↔ σ x ∈ hist) → ∃ a, cos2ThreeNextVert? P hist = some a ∧ a ∉ hist :=
  fun hist hne hnd huniv hclosed ↦ by
    obtain ⟨u, hu, hbu⟩ := exists_cut_of_connected P hconn
      ⟨_, List.mem_toFinset.mpr (List.head_mem hne)⟩ huniv
      (fun x ↦ by simpa [List.mem_toFinset] using hclosed x)
    rw [List.mem_toFinset] at hu hbu
    have h1 := (pairCount_eq_one_iff_bar_notMem P hnd hu).mpr hbu
    cases hnx : nextPair? (pairCount P hist) with
    | none => exact ((nextPair?_eq_none_iff _).mp hnx (pairIdx P u) h1).elim
    | some p =>
      let a := if (pairVerts P p).1 ∈ hist then (pairVerts P p).2 else (pairVerts P p).1
      have ha : cos2ThreeNextVert? P hist = some a := by
        rw [cos2ThreeNextVert?_def, hnx]
      exact ⟨a, ha, cos2ThreeNextVert?_not_mem_of_nodup P hnd ha⟩

private lemma permPairRel_cycle_same {n : ℕ} (P : Pairing n) {cs : List (List (Fin (2 * n)))}
    (hnd : cs.flatten.Nodup) {cyc : List (Fin (2 * n))} (hc : cyc ∈ cs)
    {x y : Fin (2 * n)} (hx : x ∈ cyc) (hy : y ∈ cyc) :
    permPairRel P (cycleListPerm cs) x y := by
  have hpow_rel : ∀ (z : Fin (2 * n)) (m : ℕ),
      permPairRel P (cycleListPerm cs) z (((cycleListPerm cs) ^ m) z) := fun z m ↦ by
    induction m with
    | zero =>
      rw [pow_zero, Equiv.Perm.coe_one, id_eq, permPairRel_def]; exact Relation.EqvGen.refl _
    | succ m ih =>
      refine permPairRel_trans ih ?_
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]; exact permPairRel_step rfl
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hy
  have hpow := cycleListPerm_pow_cycle hnd hc hix (cyc.length - ix + iy)
  have hdiff : (ix + (cyc.length - ix + iy)) % cyc.length = iy := by
    rw [show ix + (cyc.length - ix + iy) = iy + cyc.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hiy]
  have hrel := hpow_rel (GetElem.getElem cyc ix hix) (cyc.length - ix + iy)
  rw [hpow] at hrel; simpa only [hdiff] using hrel

private lemma isCoS2ThreeTail_connected_and_build {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (cs_full : List (List (Fin (2 * n)))) (hnd_full : cs_full.flatten.Nodup) :
    ∀ (ds : List (List (Fin (2 * n)))) (hist : List (Fin (2 * n))),
      (∀ d ∈ ds, d ∈ cs_full) → (∀ d ∈ ds, d ≠ []) → (hist ++ ds.flatten).Nodup →
      (∀ p : Fin n, pairCount P (hist ++ ds.flatten) p = 2) →
      IsCoS2ThreeTail P (pairCount P hist) ds →
      (∀ z ∈ hist, permPairRel P (cycleListPerm cs_full) ⟨0, by omega⟩ z) →
      (∀ z ∈ hist ++ ds.flatten, permPairRel P (cycleListPerm cs_full) ⟨0, by omega⟩ z) ∧
        buildCyclesWith (cycleListPerm cs_full) (cos2ThreeNextVert? P) hist = ds
  | [], hist, _, _, _, htot, _, hrel => by
    refine ⟨by simpa using hrel, buildCyclesWith_none _ _ ?_⟩
    rw [cos2ThreeNextVert?_eq_none_iff]
    intro p; have := htot p; simp only [List.flatten_nil, List.append_nil] at this; omega
  | d :: ds, hist, hsub, hne, hnd, htot, htail, hrel => by
    obtain ⟨hd_ne, hnx, htail'⟩ := htail
    have hd_full : d ∈ cs_full := hsub d List.mem_cons_self
    have hnd_sp := List.nodup_append.mp hnd
    have hhd_not : d.head hd_ne ∉ hist := fun hm ↦
      hnd_sp.2.2 (d.head hd_ne) hm (d.head hd_ne)
        (List.mem_flatten.mpr ⟨d, List.mem_cons_self, List.head_mem hd_ne⟩) rfl
    have h1 := ((nextPair?_eq_some_iff _ _).mp hnx).1
    obtain ⟨u, hu, hup⟩ := (one_le_pairCount_iff P hist (pairIdx P (d.head hd_ne))).mp (by omega)
    have hbu : P.bar u = d.head hd_ne := by
      rcases (pairIdx_eq_pairIdx_iff P u (d.head hd_ne)).mp hup with rfl | h2
      · exact (hhd_not hu).elim
      · have hb := congrArg P.bar h2; simpa using hb
    have hrel_hd : permPairRel P (cycleListPerm cs_full) ⟨0, by omega⟩ (d.head hd_ne) :=
      permPairRel_trans (hrel u hu) (hbu ▸ permPairRel_bar u)
    have hrel' : ∀ z ∈ hist ++ d, permPairRel P (cycleListPerm cs_full) ⟨0, by omega⟩ z :=
      fun z hz ↦ (List.mem_append.mp hz).elim (hrel z) fun hzd ↦
        permPairRel_trans hrel_hd
          (permPairRel_cycle_same P hnd_full hd_full (List.head_mem hd_ne) hzd)
    have hnext_v : cos2ThreeNextVert? P hist = some (d.head hd_ne) := by
      rw [cos2ThreeNextVert?_eq_some_iff]; refine ⟨hnx, ?_⟩
      set p := pairIdx P (d.head hd_ne)
      have hite := pairCount_eq_ite_of_nodup P hnd_sp.1 p
      rw [h1] at hite
      rcases (pairIdx_mem_iff P (d.head hd_ne) p).mp rfl with h1m | h2m
      · have hn1 : (pairVerts P p).1 ∉ hist := h1m ▸ hhd_not
        rw [ite_eq_right_iff.mpr fun hm ↦ (hn1 hm).elim, h1m]
      · have hn2 : (pairVerts P p).2 ∉ hist := h2m ▸ hhd_not
        have hm1 : (pairVerts P p).1 ∈ hist := by
          by_contra hn1; simp [hn1, hn2] at hite
        rw [ite_eq_left_iff.mpr fun hm ↦ (hm hm1).elim, h2m]
    have htail_app : IsCoS2ThreeTail P (pairCount P (hist ++ d)) ds := by
      rwa [show pairCount P (hist ++ d) = fun p ↦ pairCount P hist p + pairCount P d p from
        funext fun p ↦ pairCount_append P hist d p]
    obtain ⟨ih_rel, ih_build⟩ := isCoS2ThreeTail_connected_and_build hn P cs_full hnd_full ds
      (hist ++ d) (fun e he ↦ hsub e (List.mem_cons_of_mem _ he))
      (fun e he ↦ hne e (List.mem_cons_of_mem _ he))
      (by simpa [List.flatten_cons, List.append_assoc] using hnd)
      (fun p ↦ by simpa [List.flatten_cons, List.append_assoc] using htot p)
      htail_app hrel'
    refine ⟨by simpa [List.flatten_cons, List.append_assoc] using ih_rel, ?_⟩
    rw [buildCyclesWith_some_not_mem _ _ hnext_v hhd_not,
      permOrbitCycle_cycleListPerm hnd_full hd_full hd_ne, ih_build]

/-- Every duplicate-free 3-state CoS-2 walk forms a cycle partition inducing a connected
permutation whose `cos2ThreeNextVert?` decomposition recovers the walk verbatim. -/
theorem isCoS2ThreeWalk_nodup_connected {n : ℕ} (hn : 0 < n) (P : Pairing n)
    {cs : List (List (Fin (2 * n)))} (hw : IsCoS2ThreeWalk hn P cs) (hnd : cs.flatten.Nodup) :
    IsCyclePartition n cs ∧ IsConnectedPerm P (cycleListPerm cs) ∧
      let c₀ := permOrbitCycle (cycleListPerm cs) ⟨0, by omega⟩
      c₀ :: buildCyclesWith (cycleListPerm cs) (cos2ThreeNextVert? P) c₀ = cs := by
  obtain ⟨hne, htot, hcs⟩ := hw
  cases cs with
  | nil => cases hcs
  | cons c₀ rest =>
    obtain ⟨⟨hc₀_ne, hc₀_hd⟩, htail⟩ := hcs
    have hlen : (c₀ :: rest).flatten.length = 2 * n := by
      have hsum := sum_pairCount P (c₀ :: rest).flatten
      simp_rw [htot] at hsum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega
    have hpart : IsCyclePartition n (c₀ :: rest) := (isCyclePartition_def n _).mpr ⟨hne, hnd, hlen⟩
    have huniv : ∀ x : Fin (2 * n), x ∈ (c₀ :: rest).flatten := fun x ↦
      List.mem_toFinset.mp ((isCyclePartition_univ hpart) ▸ Finset.mem_univ x)
    have hc₀_eq : permOrbitCycle (cycleListPerm (c₀ :: rest)) ⟨0, by omega⟩ = c₀ := by
      rw [← hc₀_hd]; exact permOrbitCycle_cycleListPerm hnd List.mem_cons_self hc₀_ne
    have hrel0 : ∀ z ∈ c₀, permPairRel P (cycleListPerm (c₀ :: rest)) ⟨0, by omega⟩ z :=
      fun z hz ↦ permPairRel_cycle_same P hnd List.mem_cons_self (hc₀_hd ▸ List.head_mem hc₀_ne) hz
    obtain ⟨hrel_all, hbuild⟩ := isCoS2ThreeTail_connected_and_build hn P (c₀ :: rest) hnd rest c₀
      (fun e he ↦ List.mem_cons_of_mem _ he) (fun e he ↦ hne e (List.mem_cons_of_mem _ he))
      (by simpa [List.flatten_cons] using hnd) (fun p ↦ by simpa [List.flatten_cons] using htot p)
      htail hrel0
    refine ⟨hpart, ?_, ?_⟩
    · rw [isConnectedPerm_def]; intro x y
      exact permPairRel_trans (permPairRel_symm (hrel_all x (by
        simpa [List.flatten_cons] using huniv x)))
        (hrel_all y (by simpa [List.flatten_cons] using huniv y))
    · dsimp only; rw [hc₀_eq, hbuild]

private lemma buildCyclesWith_isCoS2ThreeTail {n : ℕ} (P : Pairing n)
    (σ : Equiv.Perm (Fin (2 * n))) (hconn : IsConnectedPerm P σ) :
    ∀ (m : ℕ) (hist : List (Fin (2 * n))) (cnt : Fin n → ℕ),
      2 * n - hist.toFinset.card ≤ m → hist ≠ [] → hist.Nodup →
      (∀ x, x ∈ hist ↔ σ x ∈ hist) → (∀ p, cnt p = pairCount P hist p) →
      IsCoS2ThreeTail P cnt (buildCyclesWith σ (cos2ThreeNextVert? P) hist)
  | m, hist, cnt, hm, hne, hnd, hclosed, hcnt => by
    by_cases huniv : hist.toFinset = Finset.univ
    · have hc : ∀ x, x ∈ hist := fun x ↦ List.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)
      have hnone : cos2ThreeNextVert? P hist = none := (cos2ThreeNextVert?_eq_none_iff P hist).mpr
        fun p ↦ by rw [pairCount_eq_two_of_univ P hnd hc p]; omega
      rw [buildCyclesWith_none σ _ hnone]; trivial
    · obtain ⟨a, ha, ha_not⟩ :=
        cos2ThreeNextVert?_valid_of_connected P hconn hist hne hnd huniv hclosed
      rw [buildCyclesWith_some_not_mem σ _ ha ha_not]
      set c := permOrbitCycle σ a
      have hc_ne := permOrbitCycle_ne_nil σ a
      have hc_closed := permOrbitCycle_mem_inv σ a
      have hc_disj : ∀ x ∈ c, x ∉ hist := fun x hx hxh ↦
        permOrbitCycle_disjoint_of_closed (by simpa [List.mem_toFinset] using hclosed)
          (by simpa [List.mem_toFinset] using ha_not) x hx (List.mem_toFinset.mpr hxh)
      have hnd' : (hist ++ c).Nodup := List.nodup_append.mpr
        ⟨hnd, permOrbitCycle_nodup σ a, fun x hx y hy hxy ↦ hc_disj y hy (hxy ▸ hx)⟩
      have hcard_lt : hist.toFinset.card < (hist ++ c).toFinset.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx ↦ List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)),
            fun heq ↦ ha_not (List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr
              (List.mem_append_right _ (permOrbitCycle_mem_self σ a))))⟩)
      have hle : (hist ++ c).toFinset.card ≤ 2 * n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * n))
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hnx := ((cos2ThreeNextVert?_eq_some_iff P hist a).mp ha).1
      refine ⟨hc_ne, ?_, buildCyclesWith_isCoS2ThreeTail P σ hconn m' (hist ++ c)
        (fun p ↦ cnt p + pairCount P c p) (by omega) (by simp [hne]) hnd'
        (fun x ↦ by simp only [List.mem_append, hclosed x]; exact or_congr_right (hc_closed x))
        (fun p ↦ by rw [hcnt p, pairCount_append])⟩
      rw [show cnt = pairCount P hist from funext hcnt, hnx, permOrbitCycle_head]

/-- Conversely, for every permutation `σ` connected under `P`, `buildCyclesWith` with
`cos2ThreeNextVert? P` produces a duplicate-free 3-state CoS-2 walk whose cycle permutation is
`σ`. -/
theorem cos2ThreePermCycles_spec {n : ℕ} (hn : 0 < n) (P : Pairing n)
    {σ : Equiv.Perm (Fin (2 * n))} (hconn : IsConnectedPerm P σ) :
    let c₀ := permOrbitCycle σ ⟨0, by omega⟩
    let cs := c₀ :: buildCyclesWith σ (cos2ThreeNextVert? P) c₀
    IsCoS2ThreeWalk hn P cs ∧ cs.flatten.Nodup ∧ cycleListPerm cs = σ := by
  set c₀ := permOrbitCycle σ ⟨0, by omega⟩
  set rest := buildCyclesWith σ (cos2ThreeNextVert? P) c₀
  obtain ⟨hne_all, hnd_all, huniv_all, _, hperm⟩ :=
    buildCyclesWith_full hn σ (cos2ThreeNextVert? P) (cos2ThreeNextVert?_valid_of_connected P hconn)
  have htail : IsCoS2ThreeTail P (pairCount P c₀) rest :=
    buildCyclesWith_isCoS2ThreeTail P σ hconn (2 * n) c₀ (pairCount P c₀) (by omega)
      (permOrbitCycle_ne_nil σ _) (permOrbitCycle_nodup σ _) (permOrbitCycle_mem_inv σ _)
      (fun _ ↦ rfl)
  exact ⟨⟨hne_all, pairCount_eq_two_of_univ P hnd_all huniv_all,
    ⟨permOrbitCycle_ne_nil σ _, permOrbitCycle_head σ _⟩, htail⟩, hnd_all, hperm⟩

/-- Dynamic-programming evaluation of the 3-state CoS-2 layered DAG equals the sum over
connected permutations weighted by `sign(σ) * weight(g, σ)` over any commutative ring `R`. -/
theorem cos2ThreeGraph_eval_eq_connected_sum (n : ℕ) (P : Pairing n)
    [DecidablePred (IsConnectedPerm P)] {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (cos2ThreeGraph n P g).totalVal =
      ∑ σ ∈ Finset.univ.filter (IsConnectedPerm P),
        (Equiv.Perm.sign σ : R) * permWeight g σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htot : (cos2ThreeGraph 0 P g).totalVal = 1 := by
      rw [LayeredDAG.totalVal_def, show Fin.last (2 * 0) = 0 from rfl, Fintype.sum_option]
      simp [cos2ThreeGraph_init_def]
    have hfilt : (Finset.univ.filter (IsConnectedPerm P) : Finset (Equiv.Perm (Fin (2 * 0)))) =
        {1} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun _ ↦ Equiv.ext fun x ↦ Fin.elim0 x, fun h ↦ ?_⟩
      subst h; rw [isConnectedPerm_def]; intro x; exact Fin.elim0 x
    rw [htot, hfilt, Finset.sum_singleton, Equiv.Perm.sign_one, permWeight_def]; simp
  rw [cos2ThreeGraph_totalVal_eq_sum_walks hn P g]
  let S := Finset.univ.filter (fun w : WalkStepSeq n (2 * n - 1) ↦
    IsCoS2ThreeWalk hn P (walkCycles w))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w ↦ (walkCycles w).flatten.Nodup)]
  have hcancel : ∑ w ∈ S.filter (fun w ↦ ¬ (walkCycles w).flatten.Nodup),
      (-1 : R) ^ (walkCycles w).length * cycleListWeight g (walkCycles w) = 0 := by
    refine Finset.sum_involution (fun w _ ↦ cos2ThreeInvolution hn P w) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [cos2ThreeInvolution_weight hn P g w, ← add_mul]
      rcases cos2ThreeInvolution_length hn P w hw.1 hw.2 with hlen | hlen
      · rw [hlen, pow_succ]; ring
      · rw [← hlen, pow_succ]; ring
    · intro w hw _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact (cos2ThreeInvolution_fixed_iff hn P w hw.1).not.mpr hw.2
    · intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨cos2ThreeInvolution_isWalk hn P w hw.1, fun hnd ↦ ?_⟩
      have hfix := (cos2ThreeInvolution_fixed_iff hn P (cos2ThreeInvolution hn P w)
        (cos2ThreeInvolution_isWalk hn P w hw.1)).mpr hnd
      rw [cos2ThreeInvolution_involutive] at hfix
      exact hw.2 ((cos2ThreeInvolution_fixed_iff hn P w hw.1).mp hfix.symm)
    · intro w _; exact cos2ThreeInvolution_involutive hn P w
  rw [hcancel, add_zero]
  let inv : Equiv.Perm (Fin (2 * n)) → WalkStepSeq n (2 * n - 1) := fun σ ↦
    if hconn : IsConnectedPerm P σ then
      let c₀ := permOrbitCycle σ ⟨0, by omega⟩
      let cs := c₀ :: buildCyclesWith σ (cos2ThreeNextVert? P) c₀
      have hspec := cos2ThreePermCycles_spec hn P hconn
      have hlen : cs.flatten.length = 2 * n - 1 + 1 := by
        have hsum := sum_pairCount P cs.flatten
        have hp2 : ∀ p, pairCount P cs.flatten p = 2 := hspec.1.2.1
        simp_rw [hp2] at hsum
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
        omega
      (cyclesToWalkSeq (2 * n - 1) cs hspec.1.1 hlen).1
    else (⟨0, by omega⟩, fun _ ↦ (false, ⟨0, by omega⟩))
  refine Finset.sum_nbij' (fun w ↦ cycleListPerm (walkCycles w)) inv ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact (isCoS2ThreeWalk_nodup_connected hn P hw.1 hw.2).2.1
  · intro σ hσ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    dsimp only [inv]; simp only [hσ, ↓reduceDIte]
    rw [(cyclesToWalkSeq _ _ _ _).2]
    have hsp := cos2ThreePermCycles_spec hn P hσ
    exact ⟨hsp.1, hsp.2.1⟩
  · intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨_, hconn, hbuild⟩ := isCoS2ThreeWalk_nodup_connected hn P hw.1 hw.2
    dsimp only [inv]; simp only [hconn, ↓reduceDIte]
    exact walkCycles_inj (by rw [(cyclesToWalkSeq _ _ _ _).2, hbuild])
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    dsimp only [inv]; simp only [hσ, ↓reduceDIte]
    rw [(cyclesToWalkSeq _ _ _ _).2]
    exact (cos2ThreePermCycles_spec hn P hσ).2.2
  · intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hpart, _, _⟩ := isCoS2ThreeWalk_nodup_connected hn P hw.1 hw.2
    have hsign := sign_cycleListPerm hpart
    rw [show 2 * n + (walkCycles w).length = (walkCycles w).length + 2 * n by omega,
      pow_add, pow_mul] at hsign; norm_num at hsign
    have hsignR : (((-1 : ℤ) ^ (walkCycles w).length : ℤ) : R) =
        (Equiv.Perm.sign (cycleListPerm (walkCycles w)) : R) := congrArg Int.cast hsign.symm
    push_cast at hsignR
    rw [hsignR, permWeight_cycleListPerm g hpart]

/-! ### Reachability and `O(n^2 3^n)` node / `O(n^3 3^n)` edge complexity bounds -/

/-- Transition reachability for `cos2ThreeGraph`: `s` is reached from `s₀` in `l < 2 * n`
steps. -/
def IsCoS2ThreeReachable {n : ℕ} (P : Pairing n) : ℕ → CoS2ThreeState n → Prop
  | 0, s => ∃ hn : 0 < n,
      s = ⟨⟨0, by omega⟩, ⟨0, by omega⟩, Function.update (fun _ ↦ 0) (pairIdx P ⟨0, by omega⟩) 1⟩
  | l + 1, s' => l + 1 < 2 * n ∧
      ∃ s, IsCoS2ThreeReachable P l s ∧ ∃ b v, cos2ThreeStep P s b v = some s'

theorem isCoS2ThreeReachable_zero {n : ℕ} (P : Pairing n) (s : CoS2ThreeState n) :
    IsCoS2ThreeReachable P 0 s ↔ ∃ hn : 0 < n,
      s = ⟨⟨0, by omega⟩, ⟨0, by omega⟩,
        Function.update (fun _ ↦ 0) (pairIdx P ⟨0, by omega⟩) 1⟩ := by rfl

theorem isCoS2ThreeReachable_succ {n : ℕ} (P : Pairing n) (l : ℕ) (s' : CoS2ThreeState n) :
    IsCoS2ThreeReachable P (l + 1) s' ↔ l + 1 < 2 * n ∧
      ∃ s, IsCoS2ThreeReachable P l s ∧ ∃ b v, cos2ThreeStep P s b v = some s' := by rfl

instance instDecidableIsCoS2ThreeReachable {n : ℕ} (P : Pairing n) :
    ∀ (l : ℕ) (s : CoS2ThreeState n), Decidable (IsCoS2ThreeReachable P l s)
  | 0, s =>
    if h : 0 < n then
      decidable_of_iff
        (s = ⟨⟨0, by omega⟩, ⟨0, by omega⟩,
          Function.update (fun _ ↦ 0) (pairIdx P ⟨0, by omega⟩) 1⟩)
        (by rw [isCoS2ThreeReachable_zero]; exact ⟨fun hs ↦ ⟨h, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩)
    else isFalse (by rw [isCoS2ThreeReachable_zero]; exact fun ⟨hn, _⟩ ↦ h hn)
  | l + 1, s' =>
    have : ∀ s, Decidable (IsCoS2ThreeReachable P l s) := instDecidableIsCoS2ThreeReachable P l
    decidable_of_iff
      (l + 1 < 2 * n ∧ ∃ s, IsCoS2ThreeReachable P l s ∧ ∃ b v, cos2ThreeStep P s b v = some s')
      (isCoS2ThreeReachable_succ P l s').symm

/-- Reachability invariant: any state reachable at level `l` satisfies `l < 2 * n` and has total
visit count `∑ p, (s.visits p).val = l + 1`. -/
theorem isCoS2ThreeReachable_inv {n : ℕ} {P : Pairing n} :
    ∀ {l : ℕ} {s : CoS2ThreeState n}, IsCoS2ThreeReachable P l s →
      l < 2 * n ∧ (∑ p : Fin n, (s.visits p).val) = l + 1
  | 0, s, h => by
    obtain ⟨hn, rfl⟩ := (isCoS2ThreeReachable_zero P s).mp h
    refine ⟨by omega, ?_⟩
    rw [Finset.sum_eq_single (pairIdx P ⟨0, by omega⟩)]
    · simp [Function.update]
    · intro q _ hq; simp [Function.update, hq]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  | l + 1, s', h => by
    obtain ⟨hlt, s, hs, b, v, hstep⟩ := (isCoS2ThreeReachable_succ P l s').mp h
    obtain ⟨_, hsum⟩ := isCoS2ThreeReachable_inv hs
    have hvis : ∃ hv : (s.visits (pairIdx P v)).val < 2,
        s'.visits = Function.update s.visits (pairIdx P v)
          ⟨(s.visits (pairIdx P v)).val + 1, by omega⟩ := by
      cases b
      · obtain ⟨hv, rfl⟩ := (cos2ThreeStep_false_eq_some_iff P s v s').mp hstep; exact ⟨hv, rfl⟩
      · obtain ⟨hv, _, rfl⟩ := (cos2ThreeStep_true_eq_some_iff P s v s').mp hstep; exact ⟨hv, rfl⟩
    obtain ⟨hv, hupd⟩ := hvis
    refine ⟨hlt, ?_⟩
    set p₀ := pairIdx P v
    rw [← Finset.add_sum_erase Finset.univ (fun p ↦ (s'.visits p).val) (Finset.mem_univ p₀)]
    rw [← Finset.add_sum_erase Finset.univ (fun p ↦ (s.visits p).val) (Finset.mem_univ p₀)] at hsum
    have heq_p₀ : (s'.visits p₀).val = (s.visits p₀).val + 1 := by
      rw [hupd, Function.update_self]
    have heq_rest : (∑ p ∈ Finset.univ.erase p₀, (s'.visits p).val) =
        ∑ p ∈ Finset.univ.erase p₀, (s.visits p).val := Finset.sum_congr rfl fun p hp ↦ by
      rw [hupd, Function.update_of_ne (Finset.mem_erase.mp hp).1]
    rw [heq_p₀, heq_rest]; omega

/-- Any state reached along a nonzero path prefix in `cos2ThreeGraph` satisfies
`IsCoS2ThreeReachable`. -/
theorem isCoS2ThreeReachable_of_nonzero_prefix {n : ℕ} (P : Pairing n)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (p : Fin (2 * n + 1) → CoS2ThreeNode n) (hinit : (cos2ThreeGraph n P g).init (p 0) ≠ 0) :
    ∀ (k : ℕ) (hk : k < 2 * n),
      (∀ j : Fin (2 * n), j.val < k →
        (cos2ThreeGraph n P g).weight j (p j.castSucc) (p j.succ) ≠ 0) →
      ∀ s : CoS2ThreeState n, p ⟨k, by omega⟩ = some s → IsCoS2ThreeReachable P k s
  | 0, hk, _, s, hp0 => by
    have hn : 0 < n := by omega
    rw [show (⟨0, by omega⟩ : Fin (2 * n + 1)) = 0 from rfl] at hp0
    rw [cos2ThreeGraph_init_def] at hinit; simp only [hn, ↓reduceDIte, hp0] at hinit
    split_ifs at hinit with heq
    · rw [isCoS2ThreeReachable_zero]; exact ⟨hn, Option.some.inj heq⟩
    · exact (hinit rfl).elim
  | k + 1, hk, hstep, s', hpk => by
    let j : Fin (2 * n) := ⟨k, by omega⟩
    have hwt := hstep j (by dsimp [j]; omega)
    have hj_succ : p j.succ = some s' := hpk
    rw [cos2ThreeGraph_weight_def, hj_succ, ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)] at hwt
    cases hpj : p j.castSucc with
    | none => rw [hpj] at hwt; exact (hwt rfl).elim
    | some s =>
      rw [hpj] at hwt; rw [isCoS2ThreeReachable_succ]
      refine ⟨hk, s, isCoS2ThreeReachable_of_nonzero_prefix P g p hinit k (by omega)
        (fun i hi ↦ hstep i (by omega)) s hpj, ?_⟩
      by_cases hf : cos2ThreeStep P s false s'.curr = some s'
      · exact ⟨false, s'.curr, hf⟩
      · by_cases ht : cos2ThreeStep P s true s'.curr = some s'
        · exact ⟨true, s'.curr, ht⟩
        · simp [hf, ht] at hwt

private lemma card_cos2ThreeState (n : ℕ) :
    Fintype.card (CoS2ThreeState n) = 4 * n ^ 2 * 3 ^ n := by
  let e : CoS2ThreeState n ≃ Fin (2 * n) × Fin (2 * n) × (Fin n → Fin 3) :=
    { toFun := fun s ↦ ⟨s.head, s.curr, s.visits⟩
      invFun := fun ⟨h, c, v⟩ ↦ ⟨h, c, v⟩
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun]
  simp only [Fintype.card_fin]; ring

/-- Total reachable `(level, state)` pairs across all `2 * n` levels of `cos2ThreeGraph` is at
most `4 * n ^ 2 * 3 ^ n` (`O(n^2 3^n)`). -/
theorem cos2ThreeGraph_reachable_nodes_le (n : ℕ) (P : Pairing n) :
    (Finset.univ.filter (fun p : Fin (2 * n) × CoS2ThreeState n ↦
      IsCoS2ThreeReachable P p.1.val p.2)).card ≤ 4 * n ^ 2 * 3 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin (2 * 0) × CoS2ThreeState 0) := ⟨fun p ↦ Fin.elim0 p.1⟩; simp
  let f : CoS2ThreeState n → Fin (2 * n) × CoS2ThreeState n := fun s ↦
    (⟨min ((∑ p : Fin n, (s.visits p).val) - 1) (2 * n - 1), by omega⟩, s)
  have hsub : Finset.univ.filter (fun p : Fin (2 * n) × CoS2ThreeState n ↦
      IsCoS2ThreeReachable P p.1.val p.2) ⊆ Finset.univ.image f := by
    intro ⟨l, s⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hlt, hsum⟩ := isCoS2ThreeReachable_inv hp
    refine Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩
    ext <;> simp [f, hsum, Nat.min_eq_left (by omega : l.val ≤ 2 * n - 1)]
  calc (Finset.univ.filter _).card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (CoS2ThreeState n) := Finset.card_image_le.trans (by simp)
    _ = 4 * n ^ 2 * 3 ^ n := card_cos2ThreeState n

/-- Total nonzero directed edges from reachable nodes across all `2 * n` levels of
`cos2ThreeGraph n P g` is at most `16 * n ^ 3 * 3 ^ n` (`O(n^3 3^n)`). -/
theorem cos2ThreeGraph_reachable_edges_le (n : ℕ) (P : Pairing n) {R : Type*} [CommRing R]
    [DecidableEq R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (Finset.univ.filter (fun e : Fin (2 * n) × CoS2ThreeNode n × CoS2ThreeNode n ↦
      (∃ s, e.2.1 = some s ∧ IsCoS2ThreeReachable P e.1.val s) ∧
        (cos2ThreeGraph n P g).weight e.1 e.2.1 e.2.2 ≠ 0)).card ≤ 16 * n ^ 3 * 3 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin (2 * 0) × CoS2ThreeNode 0 × CoS2ThreeNode 0) :=
      ⟨fun e ↦ Fin.elim0 e.1⟩; simp
  let lOf : CoS2ThreeState n → Fin (2 * n) := fun s ↦
    ⟨min ((∑ p : Fin n, (s.visits p).val) - 1) (2 * n - 1), by omega⟩
  let f : CoS2ThreeState n × (Fin (2 * n) ⊕ Fin (2 * n)) →
      Fin (2 * n) × CoS2ThreeNode n × CoS2ThreeNode n := fun ⟨s, opt⟩ ↦
    let l := lOf s
    if l.val + 1 < 2 * n then
      match opt with
      | Sum.inl v => (l, some s, cos2ThreeStep P s false v)
      | Sum.inr v => (l, some s, cos2ThreeStep P s true v)
    else (l, some s, none)
  have hsub : Finset.univ.filter (fun e : Fin (2 * n) × CoS2ThreeNode n × CoS2ThreeNode n ↦
      (∃ s, e.2.1 = some s ∧ IsCoS2ThreeReachable P e.1.val s) ∧
        (cos2ThreeGraph n P g).weight e.1 e.2.1 e.2.2 ≠ 0) ⊆ Finset.univ.image f := by
    intro ⟨l, a, b⟩ he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨s, rfl, hreach⟩, hwt⟩ := he
    obtain ⟨hlt, hsum⟩ := isCoS2ThreeReachable_inv hreach
    have hl_eq : lOf s = l := by
      ext; simp [lOf, hsum, Nat.min_eq_left (by omega : l.val ≤ 2 * n - 1)]
    rw [cos2ThreeGraph_weight_def] at hwt; split_ifs at hwt with hlt2
    · cases b with
      | none => exact (hwt rfl).elim
      | some s' =>
        by_cases hf : cos2ThreeStep P s false s'.curr = some s'
        · refine Finset.mem_image.mpr ⟨(s, Sum.inl s'.curr), Finset.mem_univ _, ?_⟩
          dsimp only [f]; rw [hl_eq, ite_eq_left_iff.mpr fun h ↦ (h hlt2).elim, hf]
        · by_cases ht : cos2ThreeStep P s true s'.curr = some s'
          · refine Finset.mem_image.mpr ⟨(s, Sum.inr s'.curr), Finset.mem_univ _, ?_⟩
            dsimp only [f]; rw [hl_eq, ite_eq_left_iff.mpr fun h ↦ (h hlt2).elim, ht]
          · simp [hf, ht] at hwt
    · cases b with
      | some _ => exact (hwt rfl).elim
      | none =>
        refine Finset.mem_image.mpr ⟨(s, Sum.inl ⟨0, by omega⟩), Finset.mem_univ _, ?_⟩
        dsimp only [f]; rw [hl_eq, ite_eq_right_iff.mpr fun h ↦ (hlt2 h).elim]
  calc (Finset.univ.filter _).card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (CoS2ThreeState n × (Fin (2 * n) ⊕ Fin (2 * n))) :=
        Finset.card_image_le.trans (by simp)
    _ = 16 * n ^ 3 * 3 ^ n := by
        rw [Fintype.card_prod, card_cos2ThreeState, Fintype.card_sum, Fintype.card_fin]; ring

end

end Papers.arxiv_2309_13774
