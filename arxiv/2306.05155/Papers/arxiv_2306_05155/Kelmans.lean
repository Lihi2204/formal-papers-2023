module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "A note on
   the distance and distance signless Laplacian spectral radius of complements of trees",
   arXiv:2306.05155, https://arxiv.org/abs/2306.05155, DOI:
   https://doi.org/10.1016/j.laa.2023.06.029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.SpectralRadius
public import PaperLib.Combinatorics.DistanceSpectrum.DAlpha
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import Papers.arxiv_2306_05155.ComplTree

/-!
# Kelmans Transformation Invariants and Lin–Drury Theorems

Formalizes the Kelmans transformation invariants and the cited Lin–Drury (2017) theorems from
Section 1 of `arXiv:2306.05155` (`15-04-2023.tex`):

1. **Repaired Remark `\label{remark}` invariants**: `isTree_kelmans_of_adj`,
   `card_pendantFinset_kelmans_repaired`, `diam_kelmans_repaired`.
2. **Theorem `\label{transfom 1}` (Lin–Drury 2017, Theorem 2)**:
   `kelmans_eq_rotateEdges_sdiff_singleton_of_adj`, `distSpectralRadius_compl_kelmans_ge`.
3. **Theorem `\label{transfom 2}` (Lin–Drury 2017, Theorem 3)**: `edgeCollapsePendant` (with
   `_def` and `_adj_*` API), `edgeCollapsePendantIsoKelmans`, `isTree_edgeCollapsePendant`,
   `distSpectralRadius_compl_kelmans_gt`, `distSpectralRadius_compl_edgeCollapsePendant_gt`.

## Source correspondence

Corresponds to Section 1 of `15-04-2023.tex`:
- Remark `\label{remark}`: `isTree_kelmans_of_adj`, `card_pendantFinset_kelmans_repaired`,
  `diam_kelmans_repaired`.
- Theorem `\label{transfom 1}` (`\cite[Theorem 2]{Lin-Dist-comple}`):
  `distSpectralRadius_compl_kelmans_ge`.
- Theorem `\label{transfom 2}` (`\cite[Theorem 3]{Lin-Dist-comple}`): `edgeCollapsePendant`,
  `edgeCollapsePendantIsoKelmans`, `distSpectralRadius_compl_kelmans_gt`,
  `distSpectralRadius_compl_edgeCollapsePendant_gt`.

## Formalization Notes

Remark `\label{remark}` literally omits the hypotheses `T.Adj u v` (for tree preservation and
diameter bounds) and `¬ T.IsTerminalVertex u ∧ ¬ T.IsTerminalVertex v` (for the pendant count
increasing by `1`); see `Papers/arxiv_2306_05155/Counterexamples.lean` for the disproof on
`pathGraph 4`.
-/

public section

namespace Papers.arxiv_2306_05155

open SimpleGraph
open scoped Matrix

private lemma not_adj_of_adj_adj_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (huv : T.Adj u v) (huw : T.Adj u w) : ¬ T.Adj v w := fun hvw ↦ by
  classical
  exact hT.isAcyclic.cliqueFree_three {u, v, w} (is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩)

/-! ### 1. Remark `\label{remark}`: Repaired Tree, Pendant-Count, and Diameter Invariants -/

section RemarkInvariants

/-- Applying the Kelmans transformation along an edge `u ~ v` of a finite tree produces a tree. -/
theorem isTree_kelmans_of_adj {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) : (T.kelmans u v).IsTree := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let T' := T.kelmans u v
  have huv' : T'.Adj u v := (T.kelmans_adj_u_v u v).mpr huv
  have hhalf : ∀ a b : V, a = v → T.Adj a b → T'.Reachable a b := by
    rintro a b rfl hvb
    by_cases hbu : b = u
    · subst hbu; exact huv'.symm.reachable
    · have hub' : T'.Adj u b := by
        change b ∈ T'.neighborSet u; rw [kelmans_neighborSet_u]; exact Or.inr ⟨hvb, hbu⟩
      exact huv'.symm.reachable.trans hub'.reachable
  have hadj : ∀ a b : V, T.Adj a b → T'.Reachable a b := fun a b hab ↦ by
    by_cases hav : a = v
    · exact hhalf a b hav hab
    · by_cases hbv : b = v
      · exact (hhalf b a hbv hab.symm).symm
      · exact Adj.reachable ((kelmans_adj T u v a b).mpr (Or.inl ⟨hab, by simp [hav, hbv]⟩))
  have hwalk : ∀ {a b : V}, T.Walk a b → T'.Reachable a b := by
    intro a b p; induction p with
    | nil => exact .refl _
    | cons hxy _ ih => exact (hadj _ _ hxy).trans ih
  have hconn' : T'.Connected :=
    have : Nonempty V := hT.connected.nonempty
    ⟨fun a b ↦ hwalk (hT.connected a b).some⟩
  refine isTree_iff_connected_and_card.mpr ⟨hconn', ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, kelmans_card_edgeFinset, edgeFinset_card,
    ← Nat.card_eq_fintype_card]
  exact hT.ncard_edgeSet_add_one

/-- Applying the Kelmans transformation along a non-pendant edge `u ~ v` of a finite tree
increases the number of pendant vertices by exactly `1`. -/
theorem card_pendantFinset_kelmans_repaired {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v)
    (hu : ¬ T.IsTerminalVertex u) (hv : ¬ T.IsTerminalVertex v) :
    (pendantFinset (T.kelmans u v)).card = (pendantFinset T).card + 1 := by
  classical
  let T' := T.kelmans u v
  have hleaf_v : T'.IsTerminalVertex v := by
    refine (isTerminalVertex_iff_neighborSet_eq_singleton_of_adj
      ((T.kelmans_adj_u_v u v).mpr huv).symm).mpr ?_
    rw [kelmans_neighborSet_v]; ext w
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, by rintro rfl; exact ⟨huv.symm, Or.inl rfl⟩⟩
    rintro ⟨hvw, rfl | huw⟩
    · rfl
    · exact absurd hvw (not_adj_of_adj_adj_of_isTree hT huv huw)
  have hnot_u : ¬ T'.IsTerminalVertex u := by
    obtain ⟨y, hvy, hyu⟩ := exists_adj_ne_of_not_isTerminalVertex hv huv.symm
    have huy' : T'.Adj u y := by
      change y ∈ T'.neighborSet u; rw [kelmans_neighborSet_u]; exact Or.inr ⟨hvy, hyu⟩
    exact fun hlu ↦ hvy.ne (hlu.unique ((T.kelmans_adj_u_v u v).mpr huv) huy')
  have hleaf_eq : pendantFinset T' = insert v (pendantFinset T) := by
    ext w; simp only [mem_pendantFinset, Finset.mem_insert]
    by_cases hwv : w = v
    · subst hwv; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hleaf_v⟩
    · simp only [hwv, false_or]
      by_cases hwu : w = u
      · subst hwu; exact ⟨fun h ↦ absurd h hnot_u, fun h ↦ absurd h hu⟩
      · by_cases hvw : T.Adj v w
        · have hnuw : ¬ T.Adj u w := not_adj_of_adj_adj_of_isTree hT huv.symm hvw
          refine isTerminalVertex_iff_of_adj_equiv (Equiv.swap u v) fun z ↦ ?_
          by_cases hzu : z = u
          · rw [hzu, Equiv.swap_apply_left, T'.adj_comm, T.adj_comm]
            change w ∈ T'.neighborSet u ↔ T.Adj v w; rw [kelmans_neighborSet_u]; simp [hvw, hwu]
          · by_cases hzv : z = v
            · rw [hzv, Equiv.swap_apply_right, T'.adj_comm, T.adj_comm]
              change w ∈ T'.neighborSet v ↔ T.Adj u w; rw [kelmans_neighborSet_v]; simp [hnuw, hwu]
            · rw [Equiv.swap_apply_of_ne_of_ne hzu hzv]; exact kelmans_adj_of_ne T hwu hwv hzu hzv
        · refine isTerminalVertex_iff_of_adj_equiv (Equiv.refl V) fun z ↦ ?_
          change T'.Adj w z ↔ T.Adj w z
          by_cases hzu : z = u
          · rw [hzu, T'.adj_comm, T.adj_comm]
            change w ∈ T'.neighborSet u ↔ T.Adj u w; rw [kelmans_neighborSet_u]; simp [hvw, hwu]
          · by_cases hzv : z = v
            · rw [hzv, T'.adj_comm, T.adj_comm]
              change w ∈ T'.neighborSet v ↔ T.Adj v w; rw [kelmans_neighborSet_v]; simp [hvw, hwu]
            · exact kelmans_adj_of_ne T hwu hwv hzu hzv
  rw [hleaf_eq, Finset.card_insert_of_notMem (mem_pendantFinset.not.mpr hv)]

private lemma kelmans_walk_of_not_mem_support {V : Type*} {T : SimpleGraph V} (u v : V)
    {a b : V} (p : T.Walk a b) (hmem : v ∉ p.support) :
    ∃ q : (T.kelmans u v).Walk a b, q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y _ hxy rest ih =>
    have hx : x ≠ v := by rintro rfl; exact hmem (Walk.start_mem_support _)
    have hy : y ≠ v := by
      rintro rfl; exact hmem (List.mem_cons_of_mem x (Walk.start_mem_support rest))
    obtain ⟨q, hq⟩ := ih fun h ↦ hmem (List.mem_cons_of_mem x h)
    exact ⟨.cons ((kelmans_adj T u v x y).mpr (Or.inl ⟨hxy, by simp [hx, hy]⟩)) q, by simp [hq]⟩

private lemma orig_walk_of_not_mem_support {V : Type*} {T : SimpleGraph V} (u v : V)
    {a b : V} (q : (T.kelmans u v).Walk a b) (hmem : u ∉ q.support) :
    ∃ p : T.Walk a b, p.length = q.length := by
  induction q with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y _ hxy rest ih =>
    have hx : x ≠ u := by rintro rfl; exact hmem (Walk.start_mem_support _)
    have hy : y ≠ u := by
      rintro rfl; exact hmem (List.mem_cons_of_mem x (Walk.start_mem_support rest))
    obtain ⟨p, hp⟩ := ih fun h ↦ hmem (List.mem_cons_of_mem x h)
    have hxy' : T.Adj x y := by
      rcases (kelmans_adj T u v x y).mp hxy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hx
      · exact absurd h hy
    exact ⟨.cons hxy' p, by simp [hp]⟩

private lemma kelmans_dist_u_le_of_isPath_from_v {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v c : V} (huv : T.Adj u v) {r : T.Walk v c} (hr : r.IsPath)
    (hne : v ≠ c) :
    (T.kelmans u v).dist u c ≤ r.length ∧
      ((T.kelmans u v).dist v c ≤ r.length ∨ T.dist u c = r.length + 1) := by
  have hT' := isTree_kelmans_of_adj hT huv
  cases r with
  | nil => exact absurd rfl hne
  | @cons _ x _ hvx r' =>
    have hnsupp : v ∉ r'.support := fun hmem ↦ by
      have hnd := hr.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 hmem
    obtain ⟨q', hq'⟩ := kelmans_walk_of_not_mem_support u v r' hnsupp
    have hdist_xc : (T.kelmans u v).dist x c ≤ r'.length := hq' ▸ dist_le q'
    have huv' : (T.kelmans u v).Adj v u := ((T.kelmans_adj_u_v u v).mpr huv).symm
    by_cases hxu : x = u
    · subst x
      have htri := hT'.connected.dist_triangle (u := v) (v := u) (w := c)
      rw [dist_eq_one_iff_adj.mpr huv'] at htri
      simp only [Walk.length_cons]; exact ⟨by omega, Or.inl (by omega)⟩
    · have hux' : (T.kelmans u v).Adj u x := by
        change x ∈ (T.kelmans u v).neighborSet u
        rw [kelmans_neighborSet_u]; exact Or.inr ⟨hvx, hxu⟩
      have htri := hT'.connected.dist_triangle (u := u) (v := x) (w := c)
      rw [dist_eq_one_iff_adj.mpr hux'] at htri
      have husupp : u ∉ (Walk.cons hvx r').support := fun hmem ↦ by
        have heq := hT.isAcyclic.eq_snd_of_adj_start hr huv.symm hmem
        simp only [Walk.snd_cons] at heq; exact hxu heq.symm
      have hpath : (Walk.cons huv (Walk.cons hvx r')).IsPath := hr.cons husupp
      have hdist_orig : T.dist u c = (Walk.cons hvx r').length + 1 := by
        have huq := (hT.uniquePath_eq_of_isPath hpath).symm
        rw [← hT.uniquePath_length_eq_dist, huq, Walk.length_cons]
      simp only [Walk.length_cons] at hdist_orig ⊢; exact ⟨by omega, Or.inr hdist_orig⟩

private lemma kelmans_dist_v_le_diam {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (b : V) :
    (T.kelmans u v).dist v b ≤ T.diam := by
  have hT' := isTree_kelmans_of_adj hT huv
  have : Nonempty V := hT.connected.nonempty
  by_cases hbv : b = v
  · subst b; simp
  · obtain ⟨r, hr, hlr⟩ := hT.connected.exists_path_of_dist v b
    have hr_le : r.length ≤ T.diam :=
      hlr ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected)
    have hres := kelmans_dist_u_le_of_isPath_from_v hT huv hr (Ne.symm hbv)
    rcases hres.2 with hvc | huc
    · exact hvc.trans hr_le
    · have htri := hT'.connected.dist_triangle (u := v) (v := u) (w := b)
      rw [dist_eq_one_iff_adj.mpr ((T.kelmans_adj_u_v u v).mpr huv).symm] at htri
      have hle := dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected) (u := u) (v := b)
      omega

private lemma dist_u_or_v_le_of_kelmans_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v c : V} {q : (T.kelmans u v).Walk u c} (hq : q.IsPath) :
    T.dist u c ≤ q.length ∨ T.dist v c ≤ q.length := by
  cases q with
  | nil => simp
  | @cons _ x _ hux q' =>
    have hnsupp : u ∉ q'.support := fun hmem ↦ by
      have hnd := hq.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1 hmem
    obtain ⟨p', hp'⟩ := orig_walk_of_not_mem_support u v q' hnsupp
    have hdist_xc : T.dist x c ≤ q'.length := hp' ▸ dist_le p'
    have hux_mem : x ∈ (T.kelmans u v).neighborSet u := hux
    rw [kelmans_neighborSet_u] at hux_mem
    rcases hux_mem with hux_T | ⟨hvx_T, _⟩
    · have htri := hT.connected.dist_triangle (u := u) (v := x) (w := c)
      rw [dist_eq_one_iff_adj.mpr hux_T] at htri
      exact Or.inl (by simp only [Walk.length_cons]; omega)
    · have htri := hT.connected.dist_triangle (u := v) (v := x) (w := c)
      rw [dist_eq_one_iff_adj.mpr hvx_T] at htri
      exact Or.inr (by simp only [Walk.length_cons]; omega)

/-- Applying the Kelmans transformation along an edge `u ~ v` of a finite tree keeps the
diameter equal to `T.diam` or `T.diam - 1`. -/
theorem diam_kelmans_repaired {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) :
    (T.kelmans u v).diam = T.diam ∨ (T.kelmans u v).diam + 1 = T.diam := by
  classical
  let T' := T.kelmans u v
  have hT' := isTree_kelmans_of_adj hT huv
  have : Nonempty V := hT.connected.nonempty
  have hdiam_le : T'.diam ≤ T.diam := by
    obtain ⟨a, b, hab⟩ := exists_dist_eq_diam (G := T'); rw [← hab]
    by_cases hav : a = v
    · subst a; exact kelmans_dist_v_le_diam hT huv b
    · by_cases hbv : b = v
      · subst b; rw [T'.dist_comm]; exact kelmans_dist_v_le_diam hT huv a
      · obtain ⟨p, hp, hlp⟩ := hT.connected.exists_path_of_dist a b
        have hp_le : p.length ≤ T.diam :=
          hlp ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected)
        by_cases hvsupp : v ∉ p.support
        · obtain ⟨q, hq⟩ := kelmans_walk_of_not_mem_support u v p hvsupp
          exact ((dist_le q).trans_eq hq).trans hp_le
        · push Not at hvsupp
          have hplen :
              (p.takeUntil v hvsupp).length + (p.dropUntil v hvsupp).length = p.length := by
            rw [← Walk.length_append, Walk.take_spec]
          have h1 := (kelmans_dist_u_le_of_isPath_from_v hT huv
            (hp.takeUntil hvsupp).reverse (Ne.symm hav)).1
          have h2 := (kelmans_dist_u_le_of_isPath_from_v hT huv
            (hp.dropUntil hvsupp) (Ne.symm hbv)).1
          rw [Walk.length_reverse] at h1
          have htri := hT'.connected.dist_triangle (u := a) (v := u) (w := b)
          rw [T'.dist_comm (u := a) (v := u)] at htri
          dsimp only [T'] at htri ⊢; omega
  have hle_diam : T.diam ≤ T'.diam + 1 := by
    obtain ⟨a, b, hab⟩ := exists_dist_eq_diam (G := T); rw [← hab]
    obtain ⟨q, hq, hlq⟩ := hT'.connected.exists_path_of_dist a b
    have hq_le : q.length ≤ T'.diam :=
      hlq ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hT'.connected)
    by_cases husupp : u ∉ q.support
    · obtain ⟨p, hp⟩ := orig_walk_of_not_mem_support u v q husupp
      exact ((dist_le p).trans_eq hp).trans (hq_le.trans (Nat.le_succ _))
    · push Not at husupp
      have hqlen : (q.takeUntil u husupp).length + (q.dropUntil u husupp).length = q.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have h1 := dist_u_or_v_le_of_kelmans_isPath hT (hq.takeUntil husupp).reverse
      have h2 := dist_u_or_v_le_of_kelmans_isPath hT (hq.dropUntil husupp)
      rw [Walk.length_reverse] at h1
      have hduv : T.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
      have htri_u := hT.connected.dist_triangle (u := a) (v := u) (w := b)
      have htri_v := hT.connected.dist_triangle (u := a) (v := v) (w := b)
      have htri_ub := hT.connected.dist_triangle (u := u) (v := v) (w := b)
      have htri_vb := hT.connected.dist_triangle (u := v) (v := u) (w := b)
      rw [T.dist_comm (u := a) (v := u)] at htri_u
      rw [T.dist_comm (u := a) (v := v)] at htri_v
      rw [T.dist_comm (u := v) (v := u)] at htri_vb
      rcases h1 with ha_u | ha_v <;> rcases h2 with hb_u | hb_v <;> omega
  dsimp only [T'] at hdiam_le hle_diam; omega

end RemarkInvariants

/-! ### 2. Theorem `\label{transfom 1}` (Lin–Drury 2017, Theorem 2) -/

section LinDruryTheorem2

/-- Along an edge `u ~ v` of a tree `T`, no other neighbor of `v` is adjacent to `u`, so
`T.kelmans u v` equals `T.rotateEdges u v (T.neighborSet v \ {u})`. -/
theorem kelmans_eq_rotateEdges_sdiff_singleton_of_adj {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    T.kelmans u v = T.rotateEdges u v (T.neighborSet v \ {u}) := by
  rw [kelmans_def]
  congr 1
  ext w
  simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨fun ⟨hvw, hwu, _⟩ ↦ ⟨hvw, hwu⟩,
    fun ⟨hvw, hwu⟩ ↦ ⟨hvw, hwu, not_adj_of_adj_adj_of_isTree hT huv.symm hvw⟩⟩

/-- Distance spectral radius monotonicity under the Kelmans transformation (Lin–Drury 2017):
if `T` is a finite tree with `4 ≤ T.diam`, `T.Adj u v`, and the unit Perron vector `x` of `D(Tᶜ)`
satisfies `x v ≤ x u`, then `Tᶜ.distSpectralRadius ≤ (T.kelmans u v)ᶜ.distSpectralRadius`, with
equality if and only if `T.neighborSet v = {u}`. -/
theorem distSpectralRadius_compl_kelmans_ge {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hd : 4 ≤ T.diam) {u v : V} (huv : T.Adj u v)
    (hx : (connected_compl_of_three_le_diam hT (Nat.le_of_succ_le hd)).distAlphaPerronVec 0 v ≤
      (connected_compl_of_three_le_diam hT (Nat.le_of_succ_le hd)).distAlphaPerronVec 0 u) :
    Tᶜ.distSpectralRadius ≤ (T.kelmans u v)ᶜ.distSpectralRadius ∧
      ((T.kelmans u v)ᶜ.distSpectralRadius = Tᶜ.distSpectralRadius ↔ T.neighborSet v = {u}) := by
  classical
  let hconn := connected_compl_of_three_le_diam hT (Nat.le_of_succ_le hd)
  let x : V → ℝ := hconn.distAlphaPerronVec 0
  have hx_pos : ∀ w, 0 < x w := hconn.distAlphaPerronVec_pos (by norm_num) (by norm_num)
  have hx1 : x ⬝ᵥ x = 1 := hconn.distAlphaPerronVec_dotProduct_self (by norm_num) (by norm_num)
  have hx_eig0 : Tᶜ.distAlphaMatrix 0 *ᵥ x = Tᶜ.distAlphaSpectralRadius 0 • x :=
    hconn.distAlphaMatrix_mulVec_perronVec (by norm_num) (by norm_num)
  have hx_eig : Tᶜ.distanceMatrix ℝ *ᵥ x = Tᶜ.distSpectralRadius • x := by
    simpa [distAlphaMatrix_zero, distAlphaSpectralRadius_zero] using hx_eig0
  have : Nonempty V := hT.connected.nonempty
  have : Nontrivial V := nontrivial_of_diam_ne_zero (G := T) (by omega)
  have hlam_pos : 0 < Tᶜ.distSpectralRadius :=
    PaperLib.SimpleGraph.Connected.distSpectralRadius_pos hconn
  by_cases hNv : T.neighborSet v = {u}
  · have hkeq : T.kelmans u v = T :=
      (T.kelmans_eq_self_iff u v).mpr (hNv ▸ Set.singleton_subset_iff.mpr (Set.mem_insert u _))
    rw [hkeq]; exact ⟨le_rfl, ⟨fun _ ↦ hNv, fun _ ↦ rfl⟩⟩
  · have hv_nl : ¬ T.IsTerminalVertex v :=
      fun hl ↦ hNv ((isTerminalVertex_iff_neighborSet_eq_singleton_of_adj huv.symm).mp hl)
    obtain ⟨w₀, hvw₀, hw₀u⟩ := exists_adj_ne_of_not_isTerminalVertex hv_nl huv.symm
    let S : Finset V := Finset.univ.filter fun w : V ↦ T.Adj v w ∧ w ≠ u
    have hS_pos : 0 < ∑ w ∈ S, x w := lt_of_lt_of_le (hx_pos w₀)
      (Finset.single_le_sum (fun w _ ↦ (hx_pos w).le) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ w₀, hvw₀, hw₀u⟩))
    have hrow : ∀ a : V, Tᶜ.distSpectralRadius * x a =
        (∑ z ∈ T.neighborFinset a, x z) + ((∑ z : V, x z) - x a) := fun a ↦ by
      have hc := congrFun hx_eig a
      rw [Pi.smul_apply, smul_eq_mul, distanceMatrix_compl_eq_adjMatrix_add_of_four_le_diam hT hd,
        Matrix.mulVec, dotProduct] at hc
      simp_rw [Matrix.add_apply, adjMatrix_apply, Matrix.of_apply, add_mul,
        Finset.sum_add_distrib] at hc
      have h1 : (∑ z : V, (if T.Adj a z then (1 : ℝ) else 0) * x z) =
          ∑ z ∈ T.neighborFinset a, x z := by
        have h1' : ∀ z : V, (if T.Adj a z then (1 : ℝ) else 0) * x z =
            if z ∈ T.neighborFinset a then x z else 0 :=
          fun z ↦ by by_cases haz : T.Adj a z <;> simp [mem_neighborFinset, haz]
        simp_rw [h1', Finset.sum_ite_mem, Finset.univ_inter]
      have h2 : (∑ z : V, (if a = z then (0 : ℝ) else 1) * x z) = (∑ z : V, x z) - x a := by
        rw [← Finset.add_sum_erase Finset.univ (fun z ↦ (if a = z then (0 : ℝ) else 1) * x z)
            (Finset.mem_univ a), ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ a)]
        simp only [↓reduceIte, zero_mul, zero_add]
        have h3 : ∑ z ∈ Finset.univ.erase a, (if a = z then (0 : ℝ) else 1) * x z =
            ∑ z ∈ Finset.univ.erase a, x z :=
          Finset.sum_congr rfl fun z hz ↦ by simp [(Finset.mem_erase.mp hz).1.symm]
        rw [h3]; ring
      rw [h1, h2] at hc; exact hc.symm
    have hu_nl : ¬ T.IsTerminalVertex u := by
      intro hlu
      have hNu : T.neighborFinset u = {v} := by
        ext z; simp only [mem_neighborFinset, Finset.mem_singleton]
        exact ⟨fun huz ↦ hlu.unique huz huv, fun hzv ↦ hzv ▸ huv⟩
      have hNv_split : T.neighborFinset v = insert u S := by
        ext z; simp only [mem_neighborFinset, Finset.mem_insert, S, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun hvz ↦ if hzu : z = u then Or.inl hzu else Or.inr ⟨hvz, hzu⟩,
          fun h ↦ h.elim (fun hzu ↦ hzu ▸ huv.symm) And.left⟩
      have huS : u ∉ S := fun h ↦ (Finset.mem_filter.mp h).2.2 rfl
      have hru := hrow u; have hrv := hrow v
      rw [hNu, Finset.sum_singleton] at hru; rw [hNv_split, Finset.sum_insert huS] at hrv
      have hmul : (Tᶜ.distSpectralRadius + 2) * (x v - x u) = ∑ w ∈ S, x w := by linarith
      have hle0 : (Tᶜ.distSpectralRadius + 2) * (x v - x u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hx)
      linarith
    let T' := T.kelmans u v
    have hT' := isTree_kelmans_of_adj hT huv
    have hd'_ge : 3 ≤ T'.diam := by have := diam_kelmans_repaired hT huv; dsimp only [T']; omega
    have hconn' := connected_compl_of_three_le_diam hT' hd'_ge
    have hmat_le : ∀ a b : V, T'.adjMatrix ℝ a b - T.adjMatrix ℝ a b ≤
        T'ᶜ.distanceMatrix ℝ a b - Tᶜ.distanceMatrix ℝ a b := fun a b ↦ by
      have hTc :=
        congrFun (congrFun (distanceMatrix_compl_eq_adjMatrix_add_of_four_le_diam hT hd) a) b
      simp only [Matrix.add_apply, Matrix.of_apply] at hTc
      have hT'c : T'.adjMatrix ℝ a b + (if a = b then (0 : ℝ) else 1) ≤
          T'ᶜ.distanceMatrix ℝ a b := by
        by_cases hab : a = b
        · subst hab; simp
        · by_cases hadj' : T'.Adj a b
          · simp only [adjMatrix_apply, hadj', ↓reduceIte, hab, distanceMatrix_apply]
            have h2 := two_le_compl_dist_of_adj hT' hd'_ge hadj'; norm_cast
          · simp only [adjMatrix_apply, hadj', ↓reduceIte, hab, distanceMatrix_apply]
            rw [compl_dist_of_not_adj hab hadj']; norm_num
      linarith
    have hrot_nn : 0 ≤ x ⬝ᵥ ((T'.adjMatrix ℝ - T.adjMatrix ℝ) *ᵥ x) := by
      let Rset := T.neighborSet v \ insert u (T.neighborSet u)
      have hcongr : T'.adjMatrix ℝ = (T.rotateEdges u v Rset).adjMatrix ℝ := rfl
      rw [hcongr, dotProduct_adjMatrix_rotateEdges_sub_mulVec_self T u v Rset x]
      exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hx))
        (Finset.sum_nonneg fun w _ ↦ (hx_pos w).le)
    have hdiff_nn : 0 ≤ x ⬝ᵥ ((T'ᶜ.distanceMatrix ℝ - Tᶜ.distanceMatrix ℝ) *ᵥ x) := by
      refine hrot_nn.trans ?_
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hmat_le a b) (hx_pos b).le) (hx_pos a).le
    have hsub_ge := sub_distAlphaSpectralRadius_ge_dotProduct (G := Tᶜ) (G' := T'ᶜ) (α := 0)
      le_rfl zero_le_one hx1 hx_eig0
    simp only [distAlphaMatrix_zero, distAlphaSpectralRadius_zero] at hsub_ge
    have hle : Tᶜ.distSpectralRadius ≤ T'ᶜ.distSpectralRadius := by linarith
    have hlt : Tᶜ.distSpectralRadius < T'ᶜ.distSpectralRadius := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hzero := sub_distAlphaMatrix_mulVec_eq_zero_of_spectralRadius_eq (G := Tᶜ) (G' := T'ᶜ)
        (α := 0) le_rfl zero_le_one hx1 hx_eig0
        (by simpa [distAlphaMatrix_zero] using hdiff_nn)
        (by simpa [distAlphaSpectralRadius_zero] using heq.symm)
      simp only [distAlphaMatrix_zero] at hzero
      have hcoord_u := congrFun hzero u
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hcoord_u
      have hterm_nn : ∀ w : V,
          0 ≤ (T'ᶜ.distanceMatrix ℝ u w - Tᶜ.distanceMatrix ℝ u w) * x w := fun w ↦ by
        refine mul_nonneg ?_ (hx_pos w).le
        simp only [distanceMatrix_apply, sub_nonneg, Nat.cast_le]
        by_cases huw_eq : u = w
        · subst huw_eq; simp
        · by_cases huw : T.Adj u w
          · rw [compl_dist_eq_two_of_four_le_diam hT hd huw]
            have huw' : T'.Adj u w := by
              change w ∈ T'.neighborSet u; rw [kelmans_neighborSet_u]; exact Or.inl huw
            exact two_le_compl_dist_of_adj hT' hd'_ge huw'
          · rw [compl_dist_of_not_adj huw_eq huw]; exact hconn'.pos_dist_of_ne huw_eq
      have hnuw₀ : ¬ T.Adj u w₀ := not_adj_of_adj_adj_of_isTree hT huv.symm hvw₀
      have huw₀' : T'.Adj u w₀ := by
        change w₀ ∈ T'.neighborSet u; rw [kelmans_neighborSet_u]; exact Or.inr ⟨hvw₀, hw₀u⟩
      have hterm_pos : 0 < (T'ᶜ.distanceMatrix ℝ u w₀ - Tᶜ.distanceMatrix ℝ u w₀) * x w₀ := by
        have h1 : Tᶜ.dist u w₀ = 1 := compl_dist_of_not_adj (fun h ↦ hw₀u h.symm) hnuw₀
        have h2 : 2 ≤ T'ᶜ.dist u w₀ := two_le_compl_dist_of_adj hT' hd'_ge huw₀'
        have hdiff : (1 : ℝ) ≤ T'ᶜ.distanceMatrix ℝ u w₀ - Tᶜ.distanceMatrix ℝ u w₀ := by
          simp only [distanceMatrix_apply, h1, Nat.cast_one]
          have : (2 : ℝ) ≤ T'ᶜ.dist u w₀ := by exact_mod_cast h2
          linarith
        exact lt_of_lt_of_le (hx_pos w₀) (by nlinarith [hx_pos w₀])
      have hsum_pos : 0 < ∑ w : V, (T'ᶜ.distanceMatrix ℝ u w - Tᶜ.distanceMatrix ℝ u w) * x w :=
        lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun w _ ↦ hterm_nn w) (Finset.mem_univ w₀))
      simp only [Matrix.sub_apply] at hcoord_u; linarith
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne', fun h ↦ absurd h hNv⟩⟩

end LinDruryTheorem2

/-! ### 3. Theorem `\label{transfom 2}` (Lin–Drury 2017, Theorem 3) -/

section LinDruryTheorem3

/-- Collapsing the edge `s(u, v)` into `some ⟨u, _⟩` and attaching a pendant edge `{none, z}`. -/
def edgeCollapsePendant {V : Type*} (T : SimpleGraph V) (u v : V) :
    SimpleGraph (Option {x : V // x ≠ v}) where
  Adj a b := match a, b with
    | none, none => False
    | none, some y => y.1 = u
    | some x, none => x.1 = u
    | some x, some y =>
      x ≠ y ∧ (T.Adj x.1 y.1 ∨ (x.1 = u ∧ T.Adj v y.1) ∨ (y.1 = u ∧ T.Adj x.1 v))
  symm := ⟨fun a b h ↦ by
    rcases a with _ | x <;> rcases b with _ | y
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨hne, h | ⟨rfl, hvy⟩ | ⟨rfl, hxv⟩⟩
      · exact ⟨hne.symm, Or.inl h.symm⟩
      · exact ⟨hne.symm, Or.inr (Or.inr ⟨rfl, hvy.symm⟩)⟩
      · exact ⟨hne.symm, Or.inr (Or.inl ⟨rfl, hxv.symm⟩)⟩⟩
  loopless := ⟨fun a h ↦ by rcases a with _ | x <;> [exact h; exact h.1 rfl]⟩

/-- Definitional unfolding of `edgeCollapsePendant`. -/
theorem edgeCollapsePendant_def {V : Type*} (T : SimpleGraph V) (u v : V) :
    (edgeCollapsePendant T u v).Adj = fun a b ↦ match a, b with
      | none, none => False
      | none, some y => y.1 = u
      | some x, none => x.1 = u
      | some x, some y =>
        x ≠ y ∧ (T.Adj x.1 y.1 ∨ (x.1 = u ∧ T.Adj v y.1) ∨ (y.1 = u ∧ T.Adj x.1 v)) := by
  unfold edgeCollapsePendant; rfl

theorem edgeCollapsePendant_adj_none_none {V : Type*} (T : SimpleGraph V) (u v : V) :
    ¬ (edgeCollapsePendant T u v).Adj none none := by
  rw [edgeCollapsePendant_def]; exact id

@[simp, grind =]
theorem edgeCollapsePendant_adj_none_some {V : Type*} (T : SimpleGraph V) (u v : V)
    (y : {x : V // x ≠ v}) :
    (edgeCollapsePendant T u v).Adj none (some y) ↔ y.1 = u := by
  rw [edgeCollapsePendant_def]

@[simp, grind =]
theorem edgeCollapsePendant_adj_some_none {V : Type*} (T : SimpleGraph V) (u v : V)
    (x : {x : V // x ≠ v}) :
    (edgeCollapsePendant T u v).Adj (some x) none ↔ x.1 = u := by
  rw [edgeCollapsePendant_def]

@[simp, grind =]
theorem edgeCollapsePendant_adj_some_some {V : Type*} (T : SimpleGraph V) (u v : V)
    (x y : {x : V // x ≠ v}) :
    (edgeCollapsePendant T u v).Adj (some x) (some y) ↔
      x ≠ y ∧ (T.Adj x.1 y.1 ∨ (x.1 = u ∧ T.Adj v y.1) ∨ (y.1 = u ∧ T.Adj x.1 v)) := by
  rw [edgeCollapsePendant_def]

/-- Collapsing an edge `s(u, v)` of a tree `T` to `z` and attaching a pendant edge at `z` yields
a graph canonically isomorphic to `T.kelmans u v`. -/
noncomputable def edgeCollapsePendantIsoKelmans {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    edgeCollapsePendant T u v ≃g T.kelmans u v := by
  classical
  exact
    { toFun := fun | none => v | some x => x.1
      invFun := fun w ↦ if hw : w = v then none else some ⟨w, hw⟩
      left_inv := fun | none => by simp | some x => by simp [x.2]
      right_inv := fun w ↦ by by_cases hw : w = v <;> simp [hw]
      map_rel_iff' := fun {a b} ↦ by
        rcases a with _ | x <;> rcases b with _ | y
        · simp
        · change (T.kelmans u v).Adj v y.1 ↔ y.1 = u
          by_cases hyu : y.1 = u
          · rw [hyu]; simp only [iff_true]; exact ((T.kelmans_adj_u_v u v).mpr huv).symm
          · simp only [hyu, iff_false]; intro hadj
            have hmem : y.1 ∈ (T.kelmans u v).neighborSet v := hadj
            rw [kelmans_neighborSet_v] at hmem
            rcases hmem with ⟨hvy, h | huy⟩
            · exact hyu h
            · exact not_adj_of_adj_adj_of_isTree hT huv huy hvy
        · change (T.kelmans u v).Adj x.1 v ↔ x.1 = u
          rw [SimpleGraph.adj_comm (G := T.kelmans u v)]
          by_cases hxu : x.1 = u
          · rw [hxu]; simp only [iff_true]; exact ((T.kelmans_adj_u_v u v).mpr huv).symm
          · simp only [hxu, iff_false]; intro hadj
            have hmem : x.1 ∈ (T.kelmans u v).neighborSet v := hadj
            rw [kelmans_neighborSet_v] at hmem
            rcases hmem with ⟨hvx, h | hux⟩
            · exact hxu h
            · exact not_adj_of_adj_adj_of_isTree hT huv hux hvx
        · change (T.kelmans u v).Adj x.1 y.1 ↔
            x ≠ y ∧ (T.Adj x.1 y.1 ∨ (x.1 = u ∧ T.Adj v y.1) ∨ (y.1 = u ∧ T.Adj x.1 v))
          by_cases hxy : x = y
          · subst hxy; simp
          · have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
            simp only [hxy, ne_eq, not_false_eq_true, true_and]
            by_cases hxu : x.1 = u
            · have hyu : y.1 ≠ u := fun h ↦ hne (hxu.trans h.symm)
              have hadj_iff : (T.kelmans u v).Adj x.1 y.1 ↔ T.Adj x.1 y.1 ∨ T.Adj v y.1 := by
                rw [hxu]; change y.1 ∈ (T.kelmans u v).neighborSet u ↔ _
                rw [kelmans_neighborSet_u]; simp [hyu]
              rw [hadj_iff]
              exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ Or.inr (Or.inl ⟨hxu, h'⟩),
                fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun ⟨_, h⟩ ↦ Or.inr h)
                  fun ⟨h, _⟩ ↦ absurd h hyu)⟩
            · by_cases hyu : y.1 = u
              · have hadj_iff : (T.kelmans u v).Adj x.1 y.1 ↔ T.Adj y.1 x.1 ∨ T.Adj v x.1 := by
                  rw [SimpleGraph.adj_comm, hyu]; change x.1 ∈ (T.kelmans u v).neighborSet u ↔ _
                  rw [kelmans_neighborSet_u]; simp [hxu]
                rw [hadj_iff]
                exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inl h'.symm)
                    fun h' ↦ Or.inr (Or.inr ⟨hyu, h'.symm⟩),
                  fun h ↦ h.elim (fun h' ↦ Or.inl h'.symm) (fun h' ↦ h'.elim
                    (fun ⟨h, _⟩ ↦ absurd h hxu) fun ⟨_, h⟩ ↦ Or.inr h.symm)⟩
              · rw [kelmans_adj_of_ne T hxu x.2 hyu y.2]; simp [hxu, hyu] }

/-- Collapsing an edge `s(u, v)` of a finite tree `T` and attaching a pendant edge produces a
tree. -/
theorem isTree_edgeCollapsePendant {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) : (edgeCollapsePendant T u v).IsTree := by
  have hT' := isTree_kelmans_of_adj hT huv
  have e := edgeCollapsePendantIsoKelmans hT huv
  exact ⟨(e.connected_iff).mpr hT'.connected, fun a c hc ↦
    hT'.isAcyclic (c.map e.toHom) (hc.map e.injective)⟩

/-- Strict distance spectral radius monotonicity under a non-pendant Kelmans transformation
(Lin–Drury 2017): if `T` is a finite tree with `4 ≤ T.diam` and `s(u, v)` is a non-pendant edge
(`¬ T.IsTerminalVertex u ∧ ¬ T.IsTerminalVertex v`), then
`Tᶜ.distSpectralRadius < (T.kelmans u v)ᶜ.distSpectralRadius`. -/
theorem distSpectralRadius_compl_kelmans_gt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hd : 4 ≤ T.diam) {u v : V} (huv : T.Adj u v)
    (hu : ¬ T.IsTerminalVertex u) (hv : ¬ T.IsTerminalVertex v) :
    Tᶜ.distSpectralRadius < (T.kelmans u v)ᶜ.distSpectralRadius := by
  classical
  let hconn := connected_compl_of_three_le_diam hT (Nat.le_of_succ_le hd)
  let x : V → ℝ := hconn.distAlphaPerronVec 0
  rcases le_total (x v) (x u) with hvu | huv_x
  · obtain ⟨hle, heq⟩ := distSpectralRadius_compl_kelmans_ge hT hd huv hvu
    have hne : T.neighborSet v ≠ {u} :=
      fun h ↦ hv ((isTerminalVertex_iff_neighborSet_eq_singleton_of_adj huv.symm).mpr h)
    exact lt_of_le_of_ne hle (fun h ↦ hne (heq.mp h.symm))
  · obtain ⟨hle, heq⟩ := distSpectralRadius_compl_kelmans_ge hT hd huv.symm huv_x
    have hne : T.neighborSet u ≠ {v} :=
      fun h ↦ hu ((isTerminalVertex_iff_neighborSet_eq_singleton_of_adj huv).mpr h)
    have hlt : Tᶜ.distSpectralRadius < (T.kelmans v u)ᶜ.distSpectralRadius :=
      lt_of_le_of_ne hle (fun h ↦ hne (heq.mp h.symm))
    dsimp only [SimpleGraph.distSpectralRadius]
    rw [PaperLib.SimpleGraph.Iso.distSpectralRadius_eq (T.kelmansSymmIso u v).compl]; exact hlt

/-- Strict distance spectral radius monotonicity under edge collapse and pendant attachment
(Lin–Drury 2017): collapsing a non-pendant edge `s(u, v)` of a finite tree `T` with `4 ≤ T.diam`
and attaching a pendant edge at the merged vertex strictly increases the distance spectral radius of
the complement. -/
theorem distSpectralRadius_compl_edgeCollapsePendant_gt {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 4 ≤ T.diam) {u v : V} (huv : T.Adj u v)
    (hu : ¬ T.IsTerminalVertex u) (hv : ¬ T.IsTerminalVertex v) :
    Tᶜ.distSpectralRadius < (edgeCollapsePendant T u v)ᶜ.distSpectralRadius := by
  dsimp only [SimpleGraph.distSpectralRadius]
  rw [PaperLib.SimpleGraph.Iso.distSpectralRadius_eq
    (edgeCollapsePendantIsoKelmans hT huv).compl]
  exact distSpectralRadius_compl_kelmans_gt hT hd huv hu hv

end LinDruryTheorem3

end Papers.arxiv_2306_05155
