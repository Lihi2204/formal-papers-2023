module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar and Eva Zmazek,
   "Strong Edge Geodetic Problem on Complete Multipartite Graphs and some Extremal Graphs for the
   Problem", arXiv:2312.11199 (v1), https://arxiv.org/abs/2312.11199v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11199.Bipartite

import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal

/-!
# Strong Edge Geodetic Number of Complete Multipartite Graphs

Complete Lean 4 formalization (under standard Lean axioms) of the complete-multipartite theorem
and proof in Section 2 (`\label{sec:multipartite}`, lines 333–363) of Sandi Klavžar and Eva
Zmazek, *Strong Edge Geodetic Problem on Complete Multipartite Graphs and some Extremal Graphs for
the Problem* (`arXiv:2312.11199v1`), modeled on Mathlib's canonical
`completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2312_11199`:
* **Geodesic structure and induced bipartite restriction**:
  * `edist_completeMultipartiteGraph_of_fst_ne`, `dist_completeMultipartiteGraph_of_fst_ne`,
    `edist_completeMultipartiteGraph_same_part`, `dist_completeMultipartiteGraph_same_part`,
    `edist_completeMultipartiteGraph_le_two_of_reachable`,
    `length_le_two_of_isGeodesic_completeMultipartiteGraph`,
    `fst_eq_and_middle_fst_ne_of_isGeodesic_length_two`.
  * `multipartiteBipartiteHom`, `isStrongEdgeGeodeticSet_preimage_completeMultipartiteGraph`,
    `part_subset_or_part_subset_of_isStrongEdgeGeodeticSet`,
    `exists_part_forall_ne_part_subset_of_isStrongEdgeGeodeticSet`,
    `exists_finset_parts_subset_of_isStrongEdgeGeodeticSet`.
* **Glued upper-bound witness sets**:
  * `multipartiteTailParts`, `isStrongEdgeGeodeticSet_multipartiteTailParts`,
    `isStrongEdgeGeodeticSet_multipartiteTailParts_union_singleton`,
    `isStrongEdgeGeodeticSet_multipartiteTailParts_union_pair`.
* **Exact multipartite formula and concrete evaluations**:
  * `strongEdgeGeodeticNum_completeMultipartiteGraph_of_even`,
    `strongEdgeGeodeticNum_completeMultipartiteGraph_of_odd`,
    `strongEdgeGeodeticNum_completeMultipartiteGraph`.
  * `strongEdgeGeodeticNum_completeMultipartiteGraph_two_two_two`,
    `strongEdgeGeodeticNum_completeMultipartiteGraph_two_three_four`,
    `strongEdgeGeodeticNum_completeMultipartiteGraph_two_four_five`,
    `strongEdgeGeodeticNum_completeMultipartiteGraph_three_three_four`,
    `strongEdgeGeodeticNum_completeMultipartiteGraph_three_four_five`.

## Source correspondence

`main.tex` (Section 2, lines 333–363):
* `\label{thm:complete multipartite}` (lines 333–354):
  `strongEdgeGeodeticNum_completeMultipartiteGraph_of_even`,
  `strongEdgeGeodeticNum_completeMultipartiteGraph_of_odd`,
  `strongEdgeGeodeticNum_completeMultipartiteGraph`.
* Induced bipartite restriction and $(k - 1)$-part containment (lines 356–360):
  `length_le_two_of_isGeodesic_completeMultipartiteGraph`,
  `fst_eq_and_middle_fst_ne_of_isGeodesic_length_two`,
  `isStrongEdgeGeodeticSet_preimage_completeMultipartiteGraph`,
  `part_subset_or_part_subset_of_isStrongEdgeGeodeticSet`,
  `exists_part_forall_ne_part_subset_of_isStrongEdgeGeodeticSet`,
  `exists_finset_parts_subset_of_isStrongEdgeGeodeticSet`.
* Glued witness sets $W$, $W \cup \{u\}$, and $W \cup \{u, w\}$ (lines 359–362):
  `multipartiteTailParts`, `isStrongEdgeGeodeticSet_multipartiteTailParts`,
  `isStrongEdgeGeodeticSet_multipartiteTailParts_union_singleton`,
  `isStrongEdgeGeodeticSet_multipartiteTailParts_union_pair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_11199

open SimpleGraph

/-! ### 1. Geodesic Structure and Induced Bipartite Restriction -/

section GeodesicsAndRestriction

/-- Vertices in distinct parts of `completeMultipartiteGraph V` have extended distance `1`. -/
theorem edist_completeMultipartiteGraph_of_fst_ne {ι : Type*} {V : ι → Type*}
    {u v : Σ i, V i} (h : u.1 ≠ v.1) :
    (completeMultipartiteGraph V).edist u v = 1 :=
  edist_eq_one_iff_adj.mpr h

/-- Vertices in distinct parts of `completeMultipartiteGraph V` have shortest-walk distance `1`. -/
theorem dist_completeMultipartiteGraph_of_fst_ne {ι : Type*} {V : ι → Type*}
    {u v : Σ i, V i} (h : u.1 ≠ v.1) :
    (completeMultipartiteGraph V).dist u v = 1 :=
  dist_eq_one_iff_adj.mpr h

/-- In `completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))` with `2 ≤ k` and `∀ i, 1 ≤ n i`,
distinct vertices in the same part `r` have extended distance `2`. -/
theorem edist_completeMultipartiteGraph_same_part {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (hn : ∀ i, 1 ≤ n i) {r : Fin k} {x₁ x₂ : Fin (n r)} (hne : x₁ ≠ x₂) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).edist ⟨r, x₁⟩ ⟨r, x₂⟩ = 2 := by
  let s : Fin k := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hsr : s ≠ r := by
    intro h
    have hv : s.val = r.val := congrArg Fin.val h
    dsimp only [s] at hv
    split_ifs at hv with hr0 <;> simp only at hv <;> omega
  let y : Fin (n s) := ⟨0, hn s⟩
  let G := completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))
  let p : G.Walk ⟨r, x₁⟩ ⟨r, x₂⟩ :=
    @Walk.cons _ G ⟨r, x₁⟩ ⟨s, y⟩ ⟨r, x₂⟩ hsr.symm
      (@Walk.cons _ G ⟨s, y⟩ ⟨r, x₂⟩ ⟨r, x₂⟩ hsr Walk.nil)
  have hle : G.edist ⟨r, x₁⟩ ⟨r, x₂⟩ ≤ 2 := edist_le p
  have hne0 : G.edist ⟨r, x₁⟩ ⟨r, x₂⟩ ≠ 0 := by simp [G, edist_eq_zero_iff, hne]
  have hne1 : G.edist ⟨r, x₁⟩ ⟨r, x₂⟩ ≠ 1 := by simp [G, edist_eq_one_iff_adj]
  rcases ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hle) with ⟨d, hd⟩
  change G.edist ⟨r, x₁⟩ ⟨r, x₂⟩ = 2
  rw [← hd] at hle hne0 hne1 ⊢
  norm_cast at hle hne0 hne1 ⊢
  omega

/-- In `completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))` with `2 ≤ k` and `∀ i, 1 ≤ n i`,
distinct vertices in the same part `r` have shortest-walk distance `2`. -/
theorem dist_completeMultipartiteGraph_same_part {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (hn : ∀ i, 1 ≤ n i) {r : Fin k} {x₁ x₂ : Fin (n r)} (hne : x₁ ≠ x₂) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).dist ⟨r, x₁⟩ ⟨r, x₂⟩ = 2 := by
  rw [SimpleGraph.dist, edist_completeMultipartiteGraph_same_part hk hn hne]; rfl

/-- Every reachable pair of vertices in `completeMultipartiteGraph V` has extended distance at most
`2`. -/
theorem edist_completeMultipartiteGraph_le_two_of_reachable {ι : Type*} {V : ι → Type*}
    {u v : Σ i, V i} (h : (completeMultipartiteGraph V).Reachable u v) :
    (completeMultipartiteGraph V).edist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hfst : u.1 = v.1
    · obtain ⟨p⟩ := h
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ w _ hadj _ =>
        have hwv : (completeMultipartiteGraph V).Adj w v := fun hc ↦ hadj (hfst.trans hc.symm)
        exact edist_le (Walk.cons hadj (Walk.cons hwv Walk.nil))
    · rw [edist_completeMultipartiteGraph_of_fst_ne hfst]; norm_num

/-- Every geodesic walk in `completeMultipartiteGraph V` has length at most `2`. -/
theorem length_le_two_of_isGeodesic_completeMultipartiteGraph {ι : Type*} {V : ι → Type*}
    {u v : Σ i, V i} {p : (completeMultipartiteGraph V).Walk u v} (hp : p.IsGeodesic) :
    p.length ≤ 2 :=
  Nat.cast_le.mp <| by
    rw [(Walk.isGeodesic_iff_edist p).mp hp]
    exact edist_completeMultipartiteGraph_le_two_of_reachable ⟨p⟩

/-- Every length-`2` geodesic walk in `completeMultipartiteGraph V` has distinct endpoints in the
same part `u.1 = v.1` and middle vertex `p.getVert 1` in another part `(p.getVert 1).1 ≠ u.1`. -/
theorem fst_eq_and_middle_fst_ne_of_isGeodesic_length_two {ι : Type*} {V : ι → Type*}
    {u v : Σ i, V i} {p : (completeMultipartiteGraph V).Walk u v} (hp : p.IsGeodesic)
    (hlen : p.length = 2) :
    u.1 = v.1 ∧ u ≠ v ∧ (p.getVert 1).1 ≠ u.1 := by
  have hfst : u.1 = v.1 := by
    by_contra hne
    have h1 : p.length = 1 := hp.trans (dist_completeMultipartiteGraph_of_fst_ne hne)
    omega
  have huv : u ≠ v := by
    rintro rfl
    have h0 : p.length = 0 := hp.trans SimpleGraph.dist_self
    omega
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj q =>
    cases q with
    | nil => simp at hlen
    | cons _ _ => exact ⟨hfst, huv, Ne.symm hadj⟩

/-- Canonical graph homomorphism embedding `completeBipartiteGraph (Fin (n j)) (Fin (n i))` onto
parts `j` and `i` (`i ≠ j`) of `completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))`. -/
def multipartiteBipartiteHom {k : ℕ} (n : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) :
    completeBipartiteGraph (Fin (n j)) (Fin (n i)) →g
      completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r)) where
  toFun := Sum.elim (Sigma.mk j (β := fun r ↦ Fin (n r))) (Sigma.mk i (β := fun r ↦ Fin (n r)))
  map_rel' {a b} hab := by
    rcases a with x | y <;> rcases b with x' | y'
    · simp at hab
    · exact hij.symm
    · exact hij
    · simp at hab

@[simp] theorem multipartiteBipartiteHom_apply_inl {k : ℕ} (n : Fin k → ℕ) {i j : Fin k}
    (hij : i ≠ j) (x : Fin (n j)) :
    multipartiteBipartiteHom n hij (Sum.inl x) = ⟨j, x⟩ := by rfl
@[simp] theorem multipartiteBipartiteHom_apply_inr {k : ℕ} (n : Fin k → ℕ) {i j : Fin k}
    (hij : i ≠ j) (y : Fin (n i)) :
    multipartiteBipartiteHom n hij (Sum.inr y) = ⟨i, y⟩ := by rfl

private def bipOrient {a b : ℕ} (w₁ w₂ : Fin a ⊕ Fin b) : Prop :=
  match w₁, w₂ with
  | Sum.inl x₁, Sum.inl x₂ => x₁ < x₂
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr y₁, Sum.inr y₂ => y₁ < y₂

private lemma bipOrient_asymm {a b : ℕ} {w₁ w₂ : Fin a ⊕ Fin b} (h : bipOrient w₁ w₂) :
    ¬ bipOrient w₂ w₁ := by
  rcases w₁ with x₁ | y₁ <;> rcases w₂ with x₂ | y₂ <;> simp only [bipOrient] at h ⊢
  · exact lt_asymm h
  · exact id
  · exact lt_asymm h

private noncomputable def restrictWalkFn {k : ℕ} {n : Fin k → ℕ} (i j : Fin k)
    (P : ∀ u v : Σ r, Fin (n r),
      Option ((completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))).Walk u v))
    (w₁ w₂ : Fin (n j) ⊕ Fin (n i)) (hw : bipOrient w₁ w₂) :
    Option ((completeBipartiteGraph (Fin (n j)) (Fin (n i))).Walk w₁ w₂) := by
  classical
  exact match w₁, w₂, hw with
  | Sum.inl x₁, Sum.inl x₂, _ =>
    match P ⟨j, x₁⟩ ⟨j, x₂⟩ with
    | none => none
    | some p =>
      let m := p.getVert 1
      if hm : m.1 = i then some (bipartiteLeftTwoWalk x₁ (hm ▸ m.2) x₂) else none
  | Sum.inl x, Sum.inr y, _ =>
    match P ⟨j, x⟩ ⟨i, y⟩ with
    | none => none
    | some _ => some (Walk.cons (by simp) Walk.nil)
  | Sum.inr y₁, Sum.inr y₂, _ =>
    match P ⟨i, y₁⟩ ⟨i, y₂⟩ with
    | none => none
    | some p =>
      let m := p.getVert 1
      if hm : m.1 = j then some (bipartiteRightTwoWalk y₁ (hm ▸ m.2) y₂) else none

/-- **Induced bipartite restriction**: for any two distinct part indices `i ≠ j` in
`completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))`, restricting a strong edge geodetic set `U`
to parts `j` and `i` yields a strong edge geodetic set of
`completeBipartiteGraph (Fin (n j)) (Fin (n i))`. -/
theorem isStrongEdgeGeodeticSet_preimage_completeMultipartiteGraph {k : ℕ} {n : Fin k → ℕ}
    {i j : Fin k} (hij : i ≠ j) {U : Set (Σ r : Fin k, Fin (n r))}
    (hU : (completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))).IsStrongEdgeGeodeticSet U) :
    (completeBipartiteGraph (Fin (n j)) (Fin (n i))).IsStrongEdgeGeodeticSet
      {w : Fin (n j) ⊕ Fin (n i) | Sum.elim (Sigma.mk j) (Sigma.mk i) w ∈ U} := by
  classical
  let G := completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))
  obtain ⟨P, hP⟩ := isStrongEdgeGeodeticSet_iff.mp hU
  refine isStrongEdgeGeodeticSet_iff.mpr
    ⟨asymmWalkAssign bipOrient (fun _ _ ↦ bipOrient_asymm) (restrictWalkFn i j P), ?_⟩
  rw [isStrongEdgeGeodeticAssign_asymmWalkAssign]
  refine ⟨fun w₁ w₂ hw q hq ↦ ?_, fun e he ↦ ?_⟩
  · rcases w₁ with x₁ | y₁ <;> rcases w₂ with x₂ | y₂
    · dsimp only [restrictWalkFn] at hq
      cases hp : P ⟨j, x₁⟩ ⟨j, x₂⟩ with
      | none => simp [hp] at hq
      | some p =>
        simp only [hp] at hq; split_ifs at hq with hm; cases Option.some.inj hq
        exact ⟨hP.mem_left hp, hP.mem_right hp,
          isGeodesic_bipartiteLeftTwoWalk_iff.mpr (ne_of_lt hw)⟩
    · dsimp only [restrictWalkFn] at hq
      cases hp : P ⟨j, x₁⟩ ⟨i, y₂⟩ with
      | none => simp [hp] at hq
      | some p =>
        simp only [hp, Option.some.injEq] at hq; subst hq
        exact ⟨hP.mem_left hp, hP.mem_right hp, Walk.isGeodesic_cons_nil (by simp)⟩
    · cases hw
    · dsimp only [restrictWalkFn] at hq
      cases hp : P ⟨i, y₁⟩ ⟨i, y₂⟩ with
      | none => simp [hp] at hq
      | some p =>
        simp only [hp] at hq; split_ifs at hq with hm; cases Option.some.inj hq
        exact ⟨hP.mem_left hp, hP.mem_right hp,
          isGeodesic_bipartiteRightTwoWalk_iff.mpr (ne_of_lt hw)⟩
  · have hedge : ∀ (x : Fin (n j)) (y : Fin (n i)),
        ∃ w₁ w₂ hw q, restrictWalkFn i j P w₁ w₂ hw = some q ∧
          s(Sum.inl x, Sum.inr y) ∈ q.edges := by
      intro x y
      have hmem_edge : s((⟨j, x⟩ : Σ r, Fin (n r)), ⟨i, y⟩) ∈ G.edgeSet :=
        G.mem_edgeSet.mpr hij.symm
      obtain ⟨u, v, p, hp, hep⟩ := hP.exists_mem_edges hmem_edge
      have hgeo : p.IsGeodesic := hP.isGeodesic hp
      have hle2 := length_le_two_of_isGeodesic_completeMultipartiteGraph hgeo
      cases p with
      | nil => simp at hep
      | @cons _ z _ h₁ r =>
        cases r with
        | nil =>
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Sym2.eq_iff] at hep
          rcases hep with ⟨hu, hz⟩ | ⟨hz, hu⟩
          · subst hu; subst hz
            refine ⟨Sum.inl x, Sum.inr y, trivial, Walk.cons (by simp) Walk.nil, ?_, by simp⟩
            dsimp only [restrictWalkFn]; rw [hp]
          · subst hz; subst hu
            have hp' : P ⟨j, x⟩ ⟨i, y⟩ = some (Walk.cons h₁ Walk.nil).reverse := by
              rw [hP.symm_map ⟨i, y⟩ ⟨j, x⟩, hp]; rfl
            refine ⟨Sum.inl x, Sum.inr y, trivial, Walk.cons (by simp) Walk.nil, ?_, by simp⟩
            dsimp only [restrictWalkFn]; rw [hp']
        | @cons _ _ _ h₂ r' =>
          cases r' with
          | cons _ _ => simp at hle2
          | nil =>
            obtain ⟨hfst, huv, _⟩ := fst_eq_and_middle_fst_ne_of_isGeodesic_length_two hgeo rfl
            rcases u with ⟨r₁, a⟩
            rcases v with ⟨r₂, c⟩
            dsimp only at hfst
            subst hfst
            rcases z with ⟨s, b⟩
            have hac : a ≠ c := fun h ↦ huv (congrArg (Sigma.mk r₁) h)
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
              or_false, Sym2.eq_iff] at hep
            have hcases :
                r₁ = j ∧ s = i ∧ HEq b y ∧ (HEq a x ∨ HEq c x) ∨
                r₁ = i ∧ s = j ∧ HEq b x ∧ (HEq a y ∨ HEq c y) := by
              rcases hep with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.mp h1
                obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.mp h2
                exact Or.inl ⟨rfl, rfl, hb.symm, Or.inl ha.symm⟩
              · obtain ⟨rfl, hx_b⟩ := Sigma.mk.inj_iff.mp h1
                obtain ⟨rfl, hy_a⟩ := Sigma.mk.inj_iff.mp h2
                exact Or.inr ⟨rfl, rfl, hx_b.symm, Or.inl hy_a.symm⟩
              · obtain ⟨rfl, hx_b⟩ := Sigma.mk.inj_iff.mp h1
                obtain ⟨rfl, hy_c⟩ := Sigma.mk.inj_iff.mp h2
                exact Or.inr ⟨rfl, rfl, hx_b.symm, Or.inr hy_c.symm⟩
              · obtain ⟨rfl, hx_c⟩ := Sigma.mk.inj_iff.mp h1
                obtain ⟨rfl, hy_b⟩ := Sigma.mk.inj_iff.mp h2
                exact Or.inl ⟨rfl, rfl, hy_b.symm, Or.inr hx_c.symm⟩
            rcases hcases with ⟨rfl, rfl, hby, hax⟩ | ⟨rfl, rfl, hbx, hay⟩
            · cases eq_of_heq hby
              rcases lt_or_gt_of_ne hac with hlt | hgt
              · refine ⟨Sum.inl a, Sum.inl c, hlt, bipartiteLeftTwoWalk a b c, ?_, ?_⟩
                · dsimp only [restrictWalkFn]; rw [hp]; dsimp only
                  split_ifs with hm
                  · cases hm; rfl
                  · exact (hm rfl).elim
                · rcases hax with hax | hcx <;> [cases eq_of_heq hax; cases eq_of_heq hcx] <;>
                    simp [Sym2.eq_swap]
              · have hp_rev : P ⟨r₁, c⟩ ⟨r₁, a⟩ =
                    some (@Walk.cons _ G ⟨r₁, c⟩ ⟨s, b⟩ ⟨r₁, a⟩ h₂.symm
                      (@Walk.cons _ G ⟨s, b⟩ ⟨r₁, a⟩ ⟨r₁, a⟩ h₁.symm Walk.nil)) := by
                  rw [hP.symm_map ⟨r₁, a⟩ ⟨r₁, c⟩, hp]; rfl
                refine ⟨Sum.inl c, Sum.inl a, hgt, bipartiteLeftTwoWalk c b a, ?_, ?_⟩
                · dsimp only [restrictWalkFn]; rw [hp_rev]; dsimp only
                  split_ifs with hm
                  · cases hm; rfl
                  · exact (hm rfl).elim
                · rcases hax with hax | hcx <;> [cases eq_of_heq hax; cases eq_of_heq hcx] <;>
                    simp [Sym2.eq_swap]
            · cases eq_of_heq hbx
              rcases lt_or_gt_of_ne hac with hlt | hgt
              · refine ⟨Sum.inr a, Sum.inr c, hlt, bipartiteRightTwoWalk a b c, ?_, ?_⟩
                · dsimp only [restrictWalkFn]; rw [hp]; dsimp only
                  split_ifs with hm
                  · cases hm; rfl
                  · exact (hm rfl).elim
                · rcases hay with hay | hcy <;> [cases eq_of_heq hay; cases eq_of_heq hcy] <;>
                    simp [Sym2.eq_swap]
              · have hp_rev : P ⟨r₁, c⟩ ⟨r₁, a⟩ =
                    some (@Walk.cons _ G ⟨r₁, c⟩ ⟨s, b⟩ ⟨r₁, a⟩ h₂.symm
                      (@Walk.cons _ G ⟨s, b⟩ ⟨r₁, a⟩ ⟨r₁, a⟩ h₁.symm Walk.nil)) := by
                  rw [hP.symm_map ⟨r₁, a⟩ ⟨r₁, c⟩, hp]; rfl
                refine ⟨Sum.inr c, Sum.inr a, hgt, bipartiteRightTwoWalk c b a, ?_, ?_⟩
                · dsimp only [restrictWalkFn]; rw [hp_rev]; dsimp only
                  split_ifs with hm
                  · cases hm; rfl
                  · exact (hm rfl).elim
                · rcases hay with hay | hcy <;> [cases eq_of_heq hay; cases eq_of_heq hcy] <;>
                    simp [Sym2.eq_swap]
    induction e using Sym2.ind with
    | _ w₁ w₂ =>
      have hadj := (completeBipartiteGraph (Fin (n j)) (Fin (n i))).mem_edgeSet.mp he
      rcases w₁ with x | y <;> rcases w₂ with x' | y'
      · simp at hadj
      · exact hedge x y'
      · obtain ⟨a, b, hw, q, hq, heq⟩ := hedge x' y
        exact ⟨a, b, hw, q, hq, by rwa [Sym2.eq_swap]⟩
      · simp at hadj

/-- For any two distinct parts `i ≠ j` of `completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))`,
every strong edge geodetic set `U` contains either `Sigma.mk j '' Set.univ` or
`Sigma.mk i '' Set.univ`. -/
theorem part_subset_or_part_subset_of_isStrongEdgeGeodeticSet {k : ℕ} {n : Fin k → ℕ}
    {i j : Fin k} (hij : i ≠ j) {U : Set (Σ r : Fin k, Fin (n r))}
    (hU : (completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))).IsStrongEdgeGeodeticSet U) :
    Sigma.mk j '' Set.univ ⊆ U ∨ Sigma.mk i '' Set.univ ⊆ U := by
  rcases range_inl_subset_or_range_inr_subset_of_isStrongEdgeGeodeticSet
      (isStrongEdgeGeodeticSet_preimage_completeMultipartiteGraph hij hU) with hX | hY
  · exact Or.inl fun _ ⟨x, _, hx⟩ ↦ hx ▸ hX ⟨x, rfl⟩
  · exact Or.inr fun _ ⟨y, _, hy⟩ ↦ hy ▸ hY ⟨y, rfl⟩

/-- If `1 ≤ k` and `U` is a strong edge geodetic set of
`completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))`, then at most one part `i₀` is not
contained in `U` (`∀ j ≠ i₀, Sigma.mk j '' Set.univ ⊆ U`). -/
theorem exists_part_forall_ne_part_subset_of_isStrongEdgeGeodeticSet {k : ℕ} (hk : 1 ≤ k)
    {n : Fin k → ℕ} {U : Set (Σ r : Fin k, Fin (n r))}
    (hU : (completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))).IsStrongEdgeGeodeticSet U) :
    ∃ i₀ : Fin k, ∀ j : Fin k, j ≠ i₀ → Sigma.mk j '' Set.univ ⊆ U := by
  classical
  by_cases hall : ∀ i : Fin k, Sigma.mk i '' Set.univ ⊆ U
  · exact ⟨⟨0, hk⟩, fun j _ ↦ hall j⟩
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact ⟨i₀, fun j hj ↦
      (part_subset_or_part_subset_of_isStrongEdgeGeodeticSet hj.symm hU).resolve_right hi₀⟩

/-- At least `k - 1` of the `k` parts `Sigma.mk i '' Set.univ` are subsets of any strong edge
geodetic set `U` of `completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))`. -/
theorem exists_finset_parts_subset_of_isStrongEdgeGeodeticSet {k : ℕ} {n : Fin k → ℕ}
    {U : Set (Σ r : Fin k, Fin (n r))}
    (hU : (completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))).IsStrongEdgeGeodeticSet U) :
    ∃ S : Finset (Fin k), k - 1 ≤ S.card ∧ ∀ i ∈ S, Sigma.mk i '' Set.univ ⊆ U := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨∅, by simp, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
  · obtain ⟨i₀, hi₀⟩ := exists_part_forall_ne_part_subset_of_isStrongEdgeGeodeticSet hk hU
    exact ⟨Finset.univ.erase i₀, by simp [Finset.card_erase_of_mem],
      fun j hj ↦ hi₀ j (Finset.ne_of_mem_erase hj)⟩

end GeodesicsAndRestriction

/-! ### 2. Lower Bounds Across All Missing-Part Configurations -/

section MultipartiteLowerBounds

private def partInterCard {k : ℕ} {n : Fin k → ℕ} (U : Finset (Σ r : Fin k, Fin (n r)))
    (r : Fin k) : ℕ :=
  (Finset.univ.filter (fun x : Fin (n r) ↦ (⟨r, x⟩ : Σ i, Fin (n i)) ∈ U)).card

private lemma card_eq_sum_partInterCard {k : ℕ} {n : Fin k → ℕ}
    (U : Finset (Σ r : Fin k, Fin (n r))) :
    U.card = ∑ r : Fin k, partInterCard U r := by
  classical
  have hbij : U = Finset.univ.sigma
      (fun r : Fin k ↦ Finset.univ.filter (fun x : Fin (n r) ↦ (⟨r, x⟩ : Σ i, Fin (n i)) ∈ U)) := by
    ext ⟨r, x⟩; simp
  conv_lhs => rw [hbij]
  exact Finset.card_sigma _ _

private lemma partInterCard_eq_of_subset {k : ℕ} {n : Fin k → ℕ}
    {U : Finset (Σ r : Fin k, Fin (n r))} {r : Fin k}
    (h : Sigma.mk r '' Set.univ ⊆ (U : Set (Σ i, Fin (n i)))) :
    partInterCard U r = n r := by
  dsimp only [partInterCard]
  have hsub : Finset.univ.filter (fun x : Fin (n r) ↦ (⟨r, x⟩ : Σ i, Fin (n i)) ∈ U) =
      Finset.univ := by
    ext x; simp [Finset.mem_coe.mp (h ⟨x, trivial, rfl⟩)]
  simp [hsub]

private def inducedBipFinset {k : ℕ} {n : Fin k → ℕ} (j i : Fin k)
    (U : Finset (Σ r : Fin k, Fin (n r))) : Finset (Fin (n j) ⊕ Fin (n i)) :=
  (Finset.univ.filter fun x : Fin (n j) ↦ (⟨j, x⟩ : Σ r, Fin (n r)) ∈ U).disjSum
    (Finset.univ.filter fun y : Fin (n i) ↦ (⟨i, y⟩ : Σ r, Fin (n r)) ∈ U)

private lemma card_inducedBipFinset {k : ℕ} {n : Fin k → ℕ} (j i : Fin k)
    (U : Finset (Σ r : Fin k, Fin (n r))) :
    (inducedBipFinset j i U).card = partInterCard U j + partInterCard U i :=
  Finset.card_disjSum _ _

private lemma isStrongEdgeGeodeticSet_inducedBipFinset {k : ℕ} {n : Fin k → ℕ} {i j : Fin k}
    (hij : i ≠ j) {U : Finset (Σ r : Fin k, Fin (n r))}
    (hU : (completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))).IsStrongEdgeGeodeticSet
      (U : Set (Σ r : Fin k, Fin (n r)))) :
    (completeBipartiteGraph (Fin (n j)) (Fin (n i))).IsStrongEdgeGeodeticSet
      (inducedBipFinset j i U : Set (Fin (n j) ⊕ Fin (n i))) := by
  have hcoe : (inducedBipFinset j i U : Set (Fin (n j) ⊕ Fin (n i))) =
      {w : Fin (n j) ⊕ Fin (n i) | Sum.elim (Sigma.mk j) (Sigma.mk i) w ∈ U} := by
    ext (x | y) <;> simp [inducedBipFinset]
  rw [hcoe]
  exact isStrongEdgeGeodeticSet_preimage_completeMultipartiteGraph hij hU

private lemma lower_bound_completeMultipartiteGraph_of_even {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) (hmono : Monotone n)
    (heven : Even (n ⟨0, by omega⟩)) {U : Finset (Σ i : Fin k, Fin (n i))}
    (hU : (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsStrongEdgeGeodeticSet
      (U : Set (Σ i : Fin k, Fin (n i)))) :
    (if n ⟨1, by omega⟩ = n ⟨0, by omega⟩ ∨ n ⟨1, by omega⟩ = n ⟨0, by omega⟩ + 1 then
      (∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j) + 1
    else
      ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j) ≤ U.card := by
  classical
  let i₀_zero : Fin k := ⟨0, by omega⟩
  let i₁_one : Fin k := ⟨1, by omega⟩
  have h01 : i₀_zero ≠ i₁_one := fun h ↦ by cases Fin.ext_iff.mp h
  have hle0 : ∀ j : Fin k, i₀_zero ≤ j := fun j ↦ Nat.zero_le j.val
  obtain ⟨i₀, hi₀⟩ :=
    exists_part_forall_ne_part_subset_of_isStrongEdgeGeodeticSet (by omega : 1 ≤ k) hU
  rw [card_eq_sum_partInterCard U]
  by_cases hi₀_eq : i₀ = i₀_zero
  · subst hi₀_eq
    have hrest_eq :
        ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₁_one, partInterCard U r =
          ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₁_one, n r := by
      refine Finset.sum_congr rfl fun r hr ↦ partInterCard_eq_of_subset (hi₀ r ?_)
      exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
    have hsum_U :
        ∑ r : Fin k, partInterCard U r =
          partInterCard U i₁_one + partInterCard U i₀_zero +
            ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₁_one, n r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀_zero),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩), hrest_eq]
      ring
    have hsum_n :
        ∑ j ∈ Finset.univ.erase i₀_zero, n j =
          n i₁_one + ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₁_one, n r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
    have hbip_le :
        (completeBipartiteGraph (Fin (n i₁_one)) (Fin (n i₀_zero))).strongEdgeGeodeticNum ≤
          partInterCard U i₁_one + partInterCard U i₀_zero := by
      rw [← card_inducedBipFinset]
      exact strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet
        (isStrongEdgeGeodeticSet_inducedBipFinset h01 hU)
    rw [strongEdgeGeodeticNum_completeBipartiteGraph (hn i₀_zero) (hmono (hle0 i₁_one))] at hbip_le
    dsimp only [i₀_zero, i₁_one] at hbip_le hsum_U hsum_n
    rw [hsum_U, hsum_n]
    split_ifs with hcond
    · rcases hcond with h_eq | h_succ
      · rw [h_eq] at hbip_le
        simp only [heven, ↓reduceIte] at hbip_le
        omega
      · have hnot_ev1 : ¬ Even (n ⟨0, by omega⟩ + 1) := by
          obtain ⟨r, hr⟩ := heven; intro ⟨s, hs⟩; omega
        rw [h_succ] at hbip_le
        simp only [hnot_ev1, ↓reduceIte] at hbip_le
        split_ifs at hbip_le <;> omega
    · push Not at hcond
      have hge :
          n ⟨1, by omega⟩ ≤ partInterCard U ⟨1, by omega⟩ + partInterCard U ⟨0, by omega⟩ := by
        split_ifs at hbip_le <;> omega
      omega
  · have hmem_erase : i₀ ∈ Finset.univ.erase i₀_zero :=
      Finset.mem_erase.mpr ⟨hi₀_eq, Finset.mem_univ _⟩
    have h0_card : partInterCard U i₀_zero = n i₀_zero :=
      partInterCard_eq_of_subset (hi₀ i₀_zero (Ne.symm hi₀_eq))
    have hrest_eq :
        ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₀, partInterCard U r =
          ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₀, n r := by
      refine Finset.sum_congr rfl fun r hr ↦ partInterCard_eq_of_subset (hi₀ r ?_)
      exact Finset.ne_of_mem_erase hr
    have hsum_U :
        ∑ r : Fin k, partInterCard U r =
          partInterCard U i₀ + n i₀_zero +
            ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₀, n r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀_zero),
        ← Finset.add_sum_erase _ _ hmem_erase, h0_card, hrest_eq]
      ring
    have hsum_n :
        ∑ j ∈ Finset.univ.erase i₀_zero, n j =
          n i₀ + ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₀, n r := by
      rw [← Finset.add_sum_erase _ _ hmem_erase]
    have hY_bip : Set.range Sum.inr ⊆
        (inducedBipFinset i₀ i₀_zero U : Set (Fin (n i₀) ⊕ Fin (n i₀_zero))) := by
      rintro _ ⟨y, rfl⟩
      simp [inducedBipFinset, Finset.mem_coe.mp (hi₀ i₀_zero (Ne.symm hi₀_eq) ⟨y, trivial, rfl⟩)]
    have hlem23 := add_one_le_card_of_inr_subset_isStrongEdgeGeodeticSet
      (by have := hn i₀_zero; omega)
      (isStrongEdgeGeodeticSet_inducedBipFinset (Ne.symm hi₀_eq) hU) hY_bip
    rw [card_inducedBipFinset] at hlem23
    rw [hsum_U, hsum_n]
    split_ifs <;> omega

private lemma lower_bound_completeMultipartiteGraph_of_odd {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) (hmono : Monotone n)
    (hodd : Odd (n ⟨0, by omega⟩)) {U : Finset (Σ i : Fin k, Fin (n i))}
    (hU : (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsStrongEdgeGeodeticSet
      (U : Set (Σ i : Fin k, Fin (n i)))) :
    (if n ⟨1, by omega⟩ = n ⟨0, by omega⟩ then
      (∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j) + 2
    else
      ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j) ≤ U.card := by
  classical
  let i₀_zero : Fin k := ⟨0, by omega⟩
  let i₁_one : Fin k := ⟨1, by omega⟩
  have h01 : i₀_zero ≠ i₁_one := fun h ↦ by cases Fin.ext_iff.mp h
  have hle0 : ∀ j : Fin k, i₀_zero ≤ j := fun j ↦ Nat.zero_le j.val
  obtain ⟨i₀, hi₀⟩ :=
    exists_part_forall_ne_part_subset_of_isStrongEdgeGeodeticSet (by omega : 1 ≤ k) hU
  rw [card_eq_sum_partInterCard U]
  by_cases hi₀_eq : i₀ = i₀_zero
  · subst hi₀_eq
    have hrest_eq :
        ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₁_one, partInterCard U r =
          ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₁_one, n r := by
      refine Finset.sum_congr rfl fun r hr ↦ partInterCard_eq_of_subset (hi₀ r ?_)
      exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
    have hsum_U :
        ∑ r : Fin k, partInterCard U r =
          partInterCard U i₁_one + partInterCard U i₀_zero +
            ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₁_one, n r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀_zero),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩), hrest_eq]
      ring
    have hsum_n :
        ∑ j ∈ Finset.univ.erase i₀_zero, n j =
          n i₁_one + ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₁_one, n r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
    have hbip_le :
        (completeBipartiteGraph (Fin (n i₁_one)) (Fin (n i₀_zero))).strongEdgeGeodeticNum ≤
          partInterCard U i₁_one + partInterCard U i₀_zero := by
      rw [← card_inducedBipFinset]
      exact strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet
        (isStrongEdgeGeodeticSet_inducedBipFinset h01 hU)
    rw [strongEdgeGeodeticNum_completeBipartiteGraph (hn i₀_zero) (hmono (hle0 i₁_one))] at hbip_le
    dsimp only [i₀_zero, i₁_one] at hbip_le hsum_U hsum_n
    rw [hsum_U, hsum_n]
    split_ifs with h_eq
    · have hnot_ev0 : ¬ Even (n ⟨0, by omega⟩) := Nat.not_even_iff_odd.mpr hodd
      rw [h_eq] at hbip_le
      simp only [hnot_ev0, ↓reduceIte] at hbip_le
      omega
    · have hge :
          n ⟨1, by omega⟩ ≤ partInterCard U ⟨1, by omega⟩ + partInterCard U ⟨0, by omega⟩ := by
        split_ifs at hbip_le <;> omega
      omega
  · have hmem_erase : i₀ ∈ Finset.univ.erase i₀_zero :=
      Finset.mem_erase.mpr ⟨hi₀_eq, Finset.mem_univ _⟩
    have h0_card : partInterCard U i₀_zero = n i₀_zero :=
      partInterCard_eq_of_subset (hi₀ i₀_zero (Ne.symm hi₀_eq))
    have hrest_eq :
        ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₀, partInterCard U r =
          ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₀, n r := by
      refine Finset.sum_congr rfl fun r hr ↦ partInterCard_eq_of_subset (hi₀ r ?_)
      exact Finset.ne_of_mem_erase hr
    have hsum_U :
        ∑ r : Fin k, partInterCard U r =
          partInterCard U i₀ + n i₀_zero +
            ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₀, n r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀_zero),
        ← Finset.add_sum_erase _ _ hmem_erase, h0_card, hrest_eq]
      ring
    have hsum_n :
        ∑ j ∈ Finset.univ.erase i₀_zero, n j =
          n i₀ + ∑ r ∈ (Finset.univ.erase i₀_zero).erase i₀, n r := by
      rw [← Finset.add_sum_erase _ _ hmem_erase]
    let B := inducedBipFinset i₀_zero i₀ U
    have hB : (completeBipartiteGraph (Fin (n i₀_zero)) (Fin (n i₀))).IsStrongEdgeGeodeticSet
        (B : Set (Fin (n i₀_zero) ⊕ Fin (n i₀))) :=
      isStrongEdgeGeodeticSet_inducedBipFinset hi₀_eq hU
    have hpair := card_compl_inr_mul_le_choose_two_of_odd_of_isStrongEdgeGeodeticSet hodd hB
    set outCard := (Finset.univ.filter (fun y : Fin (n i₀) ↦ Sum.inr y ∉ B)).card
    have hout_eq : partInterCard U i₀ + outCard = n i₀ := by
      have heq_filt : Finset.univ.filter (fun y : Fin (n i₀) ↦ Sum.inr y ∉ B) =
          Finset.univ.filter (fun y : Fin (n i₀) ↦ (⟨i₀, y⟩ : Σ r, Fin (n r)) ∉ U) := by
        ext y; simp [B, inducedBipFinset]
      dsimp only [partInterCard, outCard]
      rw [heq_filt]
      exact (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n i₀))))
        (fun y : Fin (n i₀) ↦ (⟨i₀, y⟩ : Σ r, Fin (n r)) ∈ U)).trans (Finset.card_fin _)
    obtain ⟨t, ht⟩ := hodd
    have hhalf : 2 * ((n ⟨0, by omega⟩ + 1) / 2) = n ⟨0, by omega⟩ + 1 := by omega
    have hchoose : 2 * (n ⟨0, by omega⟩).choose 2 = n ⟨0, by omega⟩ * (n ⟨0, by omega⟩ - 1) := by
      rw [Nat.choose_two_right]
      obtain ⟨c, hc⟩ := Nat.even_mul_pred_self (n ⟨0, by omega⟩)
      omega
    have hmul : outCard * (n ⟨0, by omega⟩ + 1) ≤ n ⟨0, by omega⟩ * (n ⟨0, by omega⟩ - 1) := by
      calc
        outCard * (n ⟨0, by omega⟩ + 1) = outCard * (2 * ((n ⟨0, by omega⟩ + 1) / 2)) := by
          rw [hhalf]
        _ = 2 * (outCard * ((n ⟨0, by omega⟩ + 1) / 2)) := by ring
        _ ≤ 2 * (n ⟨0, by omega⟩).choose 2 := Nat.mul_le_mul_left 2 hpair
        _ = n ⟨0, by omega⟩ * (n ⟨0, by omega⟩ - 1) := hchoose
    have hn0_ge2 : 2 ≤ n ⟨0, by omega⟩ := hn ⟨0, by omega⟩
    have hout_le : outCard + 2 ≤ n ⟨0, by omega⟩ := by
      by_contra! hgt
      have hge1 : n ⟨0, by omega⟩ - 1 ≤ outCard := by omega
      have hprod_le :
          (n ⟨0, by omega⟩ - 1) * (n ⟨0, by omega⟩ + 1) ≤ outCard * (n ⟨0, by omega⟩ + 1) :=
        Nat.mul_le_mul_right _ hge1
      nlinarith
    have hsum_le : n i₀ + 2 ≤ partInterCard U i₀ + n ⟨0, by omega⟩ := by omega
    dsimp only [i₀_zero] at hsum_U hsum_n
    rw [hsum_U, hsum_n]
    split_ifs <;> omega

end MultipartiteLowerBounds

/-! ### 3. Glued Bipartite Assignments and Explicit Upper-Bound Witness Sets -/

section MultipartiteUpperBounds

/-- Union $W = \bigcup_{j \ne 0} X_j$ of all parts except part `0` in
`completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))`. -/
def multipartiteTailParts {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) :
    Set (Σ i : Fin k, Fin (n i)) :=
  {v | v.1 ≠ ⟨0, by omega⟩}

/-- Definitional expansion of `Papers.arxiv_2312_11199.multipartiteTailParts`. -/
theorem multipartiteTailParts_def {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) :
    multipartiteTailParts hk n = {v : Σ i : Fin k, Fin (n i) | v.1 ≠ ⟨0, by omega⟩} := by rfl

@[simp, grind =]
theorem mem_multipartiteTailParts_iff {k : ℕ} {hk : 2 ≤ k} {n : Fin k → ℕ}
    {v : Σ i : Fin k, Fin (n i)} :
    v ∈ multipartiteTailParts hk n ↔ v.1 ≠ ⟨0, by omega⟩ := by rfl

private def glueOrient {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (u v : Σ i : Fin k, Fin (n i)) : Prop :=
  (u.1 = v.1 ∧ u.1 ≠ ⟨0, by omega⟩ ∧ u.2.val < v.2.val) ∨
    (u.1 ≠ ⟨0, by omega⟩ ∧ v.1 = ⟨0, by omega⟩) ∨
    (u.1 ≠ ⟨0, by omega⟩ ∧ v.1 ≠ ⟨0, by omega⟩ ∧ u.1 < v.1)

private lemma glueOrient_asymm {k : ℕ} {hk : 2 ≤ k} {n : Fin k → ℕ}
    {u v : Σ i : Fin k, Fin (n i)} (h : glueOrient hk u v) : ¬ glueOrient hk v u := by
  dsimp only [glueOrient] at h ⊢
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rintro (⟨_, _, h3'⟩ | ⟨_, h2'⟩ | ⟨_, _, h3'⟩)
    · omega
    · exact h2 h2'
    · exact (ne_of_lt h3') h1.symm
  · rintro (⟨_, h2', _⟩ | ⟨h1', _⟩ | ⟨h1', _, _⟩)
    · exact h2' h2
    · exact h1' h2
    · exact h1' h2
  · rintro (⟨h1', _, _⟩ | ⟨_, h2'⟩ | ⟨_, _, h3'⟩)
    · exact (ne_of_lt h3) h1'.symm
    · exact h1 h2'
    · exact lt_asymm h3 h3'

private lemma glueOrient_fst_ne_zero {k : ℕ} {hk : 2 ≤ k} {n : Fin k → ℕ}
    {u v : Σ i : Fin k, Fin (n i)} (h : glueOrient hk u v) : u.1 ≠ ⟨0, by omega⟩ := by
  rcases h with ⟨_, h2, _⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩
  · exact h2
  · exact h1
  · exact h1

private noncomputable def glueWalkFn {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (PBip : ∀ (j : Fin k), j ≠ ⟨0, by omega⟩ →
      ∀ a b : Fin (n j) ⊕ Fin (n ⟨0, by omega⟩),
        Option ((completeBipartiteGraph (Fin (n j)) (Fin (n ⟨0, by omega⟩))).Walk a b))
    (u v : Σ i : Fin k, Fin (n i)) (huv : glueOrient hk u v) :
    Option ((completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).Walk u v) := by
  classical
  exact match u, v, huv with
  | ⟨r₁, x₁⟩, ⟨r₂, x₂⟩, huv =>
    if hrr : r₁ = r₂ then by
      subst hrr
      have hr₁ : r₁ ≠ ⟨0, by omega⟩ := glueOrient_fst_ne_zero huv
      exact (PBip r₁ hr₁ (Sum.inl x₁) (Sum.inl x₂)).map
        (Walk.map (multipartiteBipartiteHom n hr₁.symm))
    else if hr₂ : r₂ = ⟨0, by omega⟩ then by
      subst hr₂
      have hr₁ : r₁ ≠ ⟨0, by omega⟩ := glueOrient_fst_ne_zero huv
      exact (PBip r₁ hr₁ (Sum.inl x₁) (Sum.inr x₂)).map
        (Walk.map (multipartiteBipartiteHom n hr₁.symm))
    else
      some (@Walk.cons _ (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i)))
        ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ ⟨r₂, x₂⟩ hrr Walk.nil)

private lemma isGeodesic_map_multipartiteBipartiteHom {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (hn : ∀ i, 2 ≤ n i) {j : Fin k} (hj : j ≠ ⟨0, by omega⟩)
    {w₁ w₂ : Fin (n j) ⊕ Fin (n ⟨0, by omega⟩)}
    {q : (completeBipartiteGraph (Fin (n j)) (Fin (n ⟨0, by omega⟩))).Walk w₁ w₂}
    (hq : q.IsGeodesic) :
    (q.map (multipartiteBipartiteHom n hj.symm)).IsGeodesic := by
  have hn1 : ∀ i, 1 ≤ n i := fun i ↦ Nat.le_trans (by decide : 1 ≤ 2) (hn i)
  rw [Walk.isGeodesic_iff, Walk.length_map, Walk.isGeodesic_iff.mp hq]
  rcases w₁ with a | b <;> rcases w₂ with c | d
  · by_cases hac : a = c
    · subst hac; simp
    · have : Nonempty (Fin (n ⟨0, by omega⟩)) := ⟨⟨0, hn1 _⟩⟩
      rw [dist_completeBipartiteGraph_inl_inl hac, multipartiteBipartiteHom_apply_inl,
        multipartiteBipartiteHom_apply_inl, dist_completeMultipartiteGraph_same_part hk hn1 hac]
  · rw [dist_completeBipartiteGraph_inl_inr, multipartiteBipartiteHom_apply_inl,
      multipartiteBipartiteHom_apply_inr, dist_completeMultipartiteGraph_of_fst_ne hj]
  · rw [dist_completeBipartiteGraph_inr_inl, multipartiteBipartiteHom_apply_inr,
      multipartiteBipartiteHom_apply_inl, dist_completeMultipartiteGraph_of_fst_ne hj.symm]
  · by_cases hbd : b = d
    · subst hbd; simp
    · have : Nonempty (Fin (n j)) := ⟨⟨0, hn1 j⟩⟩
      rw [dist_completeBipartiteGraph_inr_inr hbd, multipartiteBipartiteHom_apply_inr,
        multipartiteBipartiteHom_apply_inr, dist_completeMultipartiteGraph_same_part hk hn1 hbd]

private lemma isStrongEdgeGeodeticSet_glued {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn : ∀ i, 2 ≤ n i) (S₀ : Set (Fin (n ⟨0, by omega⟩)))
    (hex : ∀ j : Fin k, j ≠ ⟨0, by omega⟩ →
      ∃ P : ∀ a b : Fin (n j) ⊕ Fin (n ⟨0, by omega⟩),
        Option ((completeBipartiteGraph (Fin (n j)) (Fin (n ⟨0, by omega⟩))).Walk a b),
        (completeBipartiteGraph (Fin (n j)) (Fin (n ⟨0, by omega⟩))).IsStrongEdgeGeodeticAssign
          (Set.range Sum.inl ∪ Sum.inr '' S₀) P ∧
        ∀ y₁ y₂ : Fin (n ⟨0, by omega⟩), P (Sum.inr y₁) (Sum.inr y₂) = none) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsStrongEdgeGeodeticSet
      (multipartiteTailParts hk n ∪ Sigma.mk ⟨0, by omega⟩ '' S₀) := by
  classical
  let PBip : ∀ (j : Fin k), j ≠ ⟨0, by omega⟩ →
      ∀ a b : Fin (n j) ⊕ Fin (n ⟨0, by omega⟩),
        Option ((completeBipartiteGraph (Fin (n j)) (Fin (n ⟨0, by omega⟩))).Walk a b) :=
    fun j hj ↦ (hex j hj).choose
  have hPBip : ∀ (j : Fin k) (hj : j ≠ ⟨0, by omega⟩),
      (completeBipartiteGraph (Fin (n j)) (Fin (n ⟨0, by omega⟩))).IsStrongEdgeGeodeticAssign
        (Set.range Sum.inl ∪ Sum.inr '' S₀) (PBip j hj) ∧
      ∀ y₁ y₂ : Fin (n ⟨0, by omega⟩), PBip j hj (Sum.inr y₁) (Sum.inr y₂) = none :=
    fun j hj ↦ (hex j hj).choose_spec
  refine isStrongEdgeGeodeticSet_iff.mpr
    ⟨asymmWalkAssign (glueOrient hk) (fun _ _ ↦ glueOrient_asymm) (glueWalkFn hk PBip), ?_⟩
  rw [isStrongEdgeGeodeticAssign_asymmWalkAssign]
  refine ⟨fun u v huv p hp ↦ ?_, fun e he ↦ ?_⟩
  · rcases u with ⟨r₁, x₁⟩
    rcases v with ⟨r₂, x₂⟩
    have hr₁ : r₁ ≠ ⟨0, by omega⟩ := glueOrient_fst_ne_zero huv
    dsimp only [glueWalkFn] at hp
    by_cases hrr : r₁ = r₂
    · subst hrr
      simp only [↓reduceDIte] at hp
      cases hq : PBip r₁ (glueOrient_fst_ne_zero huv) (Sum.inl x₁) (Sum.inl x₂) with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        have hp_eq : q.map (multipartiteBipartiteHom n (glueOrient_fst_ne_zero huv).symm) = p :=
          Option.some.inj hp
        rw [← hp_eq]
        exact ⟨Or.inl hr₁, Or.inl hr₁, isGeodesic_map_multipartiteBipartiteHom hk hn hr₁
          ((hPBip r₁ (glueOrient_fst_ne_zero huv)).1.isGeodesic hq)⟩
    · simp only [hrr, ↓reduceDIte] at hp
      by_cases hr₂ : r₂ = ⟨0, by omega⟩
      · subst hr₂
        simp only [↓reduceDIte] at hp
        cases hq : PBip r₁ (glueOrient_fst_ne_zero huv) (Sum.inl x₁) (Sum.inr x₂) with
        | none => rw [hq] at hp; cases hp
        | some q =>
          rw [hq] at hp
          have hp_eq : q.map (multipartiteBipartiteHom n (glueOrient_fst_ne_zero huv).symm) = p :=
            Option.some.inj hp
          have hmem_r : Sum.inr x₂ ∈ Set.range (Sum.inl : Fin (n r₁) → _) ∪ Sum.inr '' S₀ :=
            (hPBip r₁ (glueOrient_fst_ne_zero huv)).1.mem_right hq
          have hx₂ : x₂ ∈ S₀ := by
            rcases hmem_r with ⟨a, ha⟩ | ⟨s, hs, hsy⟩
            · cases ha
            · exact Sum.inr.inj hsy ▸ hs
          rw [← hp_eq]
          exact ⟨Or.inl hr₁, Or.inr ⟨x₂, hx₂, rfl⟩,
            isGeodesic_map_multipartiteBipartiteHom hk hn hr₁
              ((hPBip r₁ (glueOrient_fst_ne_zero huv)).1.isGeodesic hq)⟩
      · simp only [hr₂, ↓reduceDIte, Option.some.injEq] at hp
        subst hp
        exact ⟨Or.inl hr₁, Or.inl hr₂, Walk.isGeodesic_cons_nil hrr⟩
  · have hcov_zero : ∀ (j : Fin k) (hj : j ≠ ⟨0, Nat.zero_lt_of_lt hk⟩) (x : Fin (n j))
        (y : Fin (n ⟨0, Nat.zero_lt_of_lt hk⟩)),
        ∃ u v huv p, glueWalkFn hk PBip u v huv = some p ∧
          s(⟨j, x⟩, ⟨⟨0, Nat.zero_lt_of_lt hk⟩, y⟩) ∈ p.edges := by
      intro j hj x y
      obtain ⟨w₁, w₂, q, hq, heq⟩ := (hPBip j hj).1.exists_mem_edges
        ((completeBipartiteGraph (Fin (n j)) (Fin (n ⟨0, Nat.zero_lt_of_lt hk⟩))).mem_edgeSet.mpr
          (by simp : (completeBipartiteGraph _ _).Adj (Sum.inl x) (Sum.inr y)))
      have hedge_map : ∀ {a b : Fin (n j) ⊕ Fin (n ⟨0, Nat.zero_lt_of_lt hk⟩)}
          (r : (completeBipartiteGraph _ _).Walk a b),
          s(Sum.inl x, Sum.inr y) ∈ r.edges →
          s(⟨j, x⟩, ⟨⟨0, Nat.zero_lt_of_lt hk⟩, y⟩) ∈
            (r.map (multipartiteBipartiteHom n hj.symm)).edges := by
        intro a b r hr
        rw [Walk.edges_map, List.mem_map]
        exact ⟨s(Sum.inl x, Sum.inr y), hr, rfl⟩
      rcases w₁ with a₁ | b₁ <;> rcases w₂ with a₂ | b₂
      · have hne : a₁ ≠ a₂ := fun h ↦ by
          subst h
          have h0 : q.length = 0 := ((hPBip j hj).1.isGeodesic hq).trans SimpleGraph.dist_self
          rw [List.eq_nil_of_length_eq_zero (q.length_edges.trans h0)] at heq
          cases heq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have huv : glueOrient hk ⟨j, a₁⟩ ⟨j, a₂⟩ := Or.inl ⟨rfl, hj, hlt⟩
          refine ⟨⟨j, a₁⟩, ⟨j, a₂⟩, huv, q.map (multipartiteBipartiteHom n hj.symm), ?_,
            hedge_map q heq⟩
          dsimp only [glueWalkFn]; simp only [↓reduceDIte]; rw [hq]; rfl
        · have hq_rev : PBip j hj (Sum.inl a₂) (Sum.inl a₁) = some q.reverse := by
            rw [(hPBip j hj).1.symm_map (Sum.inl a₁) (Sum.inl a₂), hq]; rfl
          have huv : glueOrient hk ⟨j, a₂⟩ ⟨j, a₁⟩ := Or.inl ⟨rfl, hj, hgt⟩
          have heq_rev : s(Sum.inl x, Sum.inr y) ∈ q.reverse.edges := by
            rwa [Walk.edges_reverse, List.mem_reverse]
          refine ⟨⟨j, a₂⟩, ⟨j, a₁⟩, huv, q.reverse.map (multipartiteBipartiteHom n hj.symm), ?_,
            hedge_map q.reverse heq_rev⟩
          dsimp only [glueWalkFn]; simp only [↓reduceDIte]; rw [hq_rev]; rfl
      · have huv : glueOrient hk ⟨j, a₁⟩ ⟨⟨0, by omega⟩, b₂⟩ := Or.inr (Or.inl ⟨hj, rfl⟩)
        refine ⟨⟨j, a₁⟩, ⟨⟨0, by omega⟩, b₂⟩, huv, q.map (multipartiteBipartiteHom n hj.symm), ?_,
          hedge_map q heq⟩
        dsimp only [glueWalkFn]; simp only [hj, ↓reduceDIte]; rw [hq]; rfl
      · have hq_rev : PBip j hj (Sum.inl a₂) (Sum.inr b₁) = some q.reverse := by
          rw [(hPBip j hj).1.symm_map (Sum.inr b₁) (Sum.inl a₂), hq]; rfl
        have huv : glueOrient hk ⟨j, a₂⟩ ⟨⟨0, by omega⟩, b₁⟩ := Or.inr (Or.inl ⟨hj, rfl⟩)
        have heq_rev : s(Sum.inl x, Sum.inr y) ∈ q.reverse.edges := by
          rwa [Walk.edges_reverse, List.mem_reverse]
        refine ⟨⟨j, a₂⟩, ⟨⟨0, by omega⟩, b₁⟩, huv,
          q.reverse.map (multipartiteBipartiteHom n hj.symm), ?_, hedge_map q.reverse heq_rev⟩
        dsimp only [glueWalkFn]; simp only [hj, ↓reduceDIte]; rw [hq_rev]; rfl
      · rw [(hPBip j hj).2 b₁ b₂] at hq
        cases hq
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : a.1 ≠ b.1 :=
        (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).mem_edgeSet.mp he
      rcases a with ⟨r₁, x₁⟩
      rcases b with ⟨r₂, x₂⟩
      dsimp only at hadj
      by_cases hr₁ : r₁ = ⟨0, by omega⟩
      · subst hr₁
        obtain ⟨u, v, huv, p, hp, hep⟩ := hcov_zero r₂ hadj.symm x₂ x₁
        exact ⟨u, v, huv, p, hp, by rwa [Sym2.eq_swap]⟩
      · by_cases hr₂ : r₂ = ⟨0, by omega⟩
        · subst hr₂
          exact hcov_zero r₁ hr₁ x₁ x₂
        · rcases lt_or_gt_of_ne hadj with hlt | hgt
          · have huv : glueOrient hk ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ := Or.inr (Or.inr ⟨hr₁, hr₂, hlt⟩)
            have hne12 : ¬ r₁ = r₂ := hadj
            refine ⟨⟨r₁, x₁⟩, ⟨r₂, x₂⟩, huv,
              @Walk.cons _ (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i)))
                ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ ⟨r₂, x₂⟩ hadj Walk.nil, ?_, List.Mem.head []⟩
            dsimp only [glueWalkFn]; simp only [hne12, hr₂, ↓reduceDIte]
          · have huv : glueOrient hk ⟨r₂, x₂⟩ ⟨r₁, x₁⟩ := Or.inr (Or.inr ⟨hr₂, hr₁, hgt⟩)
            have hne21 : ¬ r₂ = r₁ := hadj.symm
            refine ⟨⟨r₂, x₂⟩, ⟨r₁, x₁⟩, huv,
              @Walk.cons _ (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i)))
                ⟨r₂, x₂⟩ ⟨r₁, x₁⟩ ⟨r₁, x₁⟩ hadj.symm Walk.nil, ?_,
              by rw [Sym2.eq_swap]; exact List.Mem.head []⟩
            dsimp only [glueWalkFn]; simp only [hne21, hr₁, ↓reduceDIte]

/-- When `n ⟨0, _⟩ + 2 ≤ n ⟨1, _⟩` (or `Odd (n ⟨0, _⟩)` and `n ⟨0, _⟩ + 1 ≤ n ⟨1, _⟩`) under
`Monotone n`, the tail union `multipartiteTailParts hk n` is a strong edge geodetic set of
`completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))`. -/
theorem isStrongEdgeGeodeticSet_multipartiteTailParts {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn : ∀ i, 2 ≤ n i) (hmono : Monotone n)
    (hgap : n ⟨0, by omega⟩ + 2 ≤ n ⟨1, by omega⟩ ∨
      Odd (n ⟨0, by omega⟩) ∧ n ⟨0, by omega⟩ + 1 ≤ n ⟨1, by omega⟩) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsStrongEdgeGeodeticSet
      (multipartiteTailParts hk n) := by
  have h := isStrongEdgeGeodeticSet_glued hk n hn ∅ fun j hj ↦ ?_
  · simpa using h
  · have hj_ge1 : (⟨1, by omega⟩ : Fin k) ≤ j := by
      change 1 ≤ j.val
      have : j.val ≠ 0 := fun hc ↦ hj (Fin.ext hc)
      omega
    have hnj : n ⟨1, by omega⟩ ≤ n j := hmono hj_ge1
    refine (exists_bipartiteAssign_range_inl ?_).imp fun P ⟨hP, hnone⟩ ↦ ⟨by simpa using hP, hnone⟩
    rcases Nat.even_or_odd (n j) with hev | hodd_j
    · refine Or.inl ⟨hev, ?_⟩
      rcases hgap with h2 | ⟨_, h1⟩ <;> omega
    · refine Or.inr ⟨hodd_j, ?_⟩
      rcases hgap with h2 | ⟨hodd0, h1⟩
      · omega
      · by_cases heq : n j = n ⟨0, by omega⟩ + 1
        · exfalso; obtain ⟨a, ha⟩ := hodd0; obtain ⟨b, hb⟩ := hodd_j; omega
        · omega

/-- Whenever `Even (n ⟨0, _⟩)` (or `n ⟨0, _⟩ + 1 ≤ n ⟨1, _⟩`),
`multipartiteTailParts hk n ∪ {⟨⟨0, _⟩, ⟨0, _⟩⟩}` is a strong edge geodetic set of
`completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))`. -/
theorem isStrongEdgeGeodeticSet_multipartiteTailParts_union_singleton {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) (hmono : Monotone n)
    (h : Even (n ⟨0, by omega⟩) ∨ n ⟨0, by omega⟩ + 1 ≤ n ⟨1, by omega⟩) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsStrongEdgeGeodeticSet
      (multipartiteTailParts hk n ∪ {⟨⟨0, by omega⟩, ⟨0, lt_of_lt_of_le (by decide) (hn _)⟩⟩}) := by
  let y₀ : Fin (n ⟨0, by omega⟩) := ⟨0, lt_of_lt_of_le (by decide) (hn _)⟩
  have hglued := isStrongEdgeGeodeticSet_glued hk n hn {y₀} fun j hj ↦ ?_
  · simpa [y₀] using hglued
  · have hj_ge1 : (⟨1, by omega⟩ : Fin k) ≤ j := by
      change 1 ≤ j.val
      have : j.val ≠ 0 := fun hc ↦ hj (Fin.ext hc)
      omega
    have hnj1 : n ⟨1, by omega⟩ ≤ n j := hmono hj_ge1
    have hnj0 : n ⟨0, by omega⟩ ≤ n j := hmono (Nat.zero_le j.val : (⟨0, by omega⟩ : Fin k) ≤ j)
    have hcond : Even (n j) ∨ n ⟨0, by omega⟩ + 1 ≤ n j := by
      rcases h with hev0 | h1
      · by_cases heq : n j = n ⟨0, by omega⟩
        · exact Or.inl (heq ▸ hev0)
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    simpa using exists_bipartiteAssign_range_inl_union_singleton (hn _) hnj0 hcond y₀

/-- For every `2 ≤ k` and `∀ i, 2 ≤ n i` with `Monotone n`,
`multipartiteTailParts hk n ∪ {⟨⟨0, _⟩, ⟨0, _⟩⟩, ⟨⟨0, _⟩, ⟨1, _⟩⟩}` is a strong edge geodetic set
of `completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))`. -/
theorem isStrongEdgeGeodeticSet_multipartiteTailParts_union_pair {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) (hmono : Monotone n) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsStrongEdgeGeodeticSet
      (multipartiteTailParts hk n ∪
        {⟨⟨0, by omega⟩, ⟨0, lt_of_lt_of_le (by decide) (hn _)⟩⟩,
          ⟨⟨0, by omega⟩, ⟨1, lt_of_lt_of_le (by decide) (hn _)⟩⟩}) := by
  let y₀ : Fin (n ⟨0, by omega⟩) := ⟨0, lt_of_lt_of_le (by decide) (hn _)⟩
  let y₁ : Fin (n ⟨0, by omega⟩) := ⟨1, lt_of_lt_of_le (by decide) (hn _)⟩
  have hy : y₀ ≠ y₁ := fun h ↦ by cases Fin.ext_iff.mp h
  have hglued := isStrongEdgeGeodeticSet_glued hk n hn {y₀, y₁} fun j _ ↦ ?_
  · simpa [Set.image_pair, y₀, y₁] using hglued
  · simpa [Set.image_pair] using exists_bipartiteAssign_range_inl_union_pair (hn _)
      (hmono (Nat.zero_le j.val : (⟨0, by omega⟩ : Fin k) ≤ j)) hy

end MultipartiteUpperBounds

/-! ### 4. Strong Edge Geodetic Number of $K_{n_1, \dots, n_k}$ and Concrete Evaluations -/

section MultipartiteMainTheorem

private lemma sge_multipartite_le_of_finset_zero {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (S₀ : Finset (Fin (n ⟨0, by omega⟩)))
    (hS : (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsStrongEdgeGeodeticSet
      (multipartiteTailParts hk n ∪ Sigma.mk ⟨0, by omega⟩ '' (S₀ : Set (Fin (n ⟨0, by omega⟩))))) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).strongEdgeGeodeticNum ≤
      (∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j) + S₀.card := by
  classical
  let idx0 : Fin k := ⟨0, by omega⟩
  let W : Finset (Σ i : Fin k, Fin (n i)) :=
    (Finset.univ.erase idx0).sigma fun j ↦ (Finset.univ : Finset (Fin (n j)))
  let Z : Finset (Σ i : Fin k, Fin (n i)) :=
    S₀.map ⟨Sigma.mk idx0, sigma_mk_injective⟩
  have hdisj : Disjoint W Z := by
    rw [Finset.disjoint_left]
    intro v hvW hvZ
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hvZ
    simp [W] at hvW
  let U : Finset (Σ i : Fin k, Fin (n i)) := W.disjUnion Z hdisj
  have hcoe : (U : Set (Σ i : Fin k, Fin (n i))) =
      multipartiteTailParts hk n ∪ Sigma.mk idx0 '' (S₀ : Set (Fin (n idx0))) := by
    ext ⟨r, x⟩; simp [U, W, Z, multipartiteTailParts, idx0]
  have hcard : U.card = (∑ j ∈ Finset.univ.erase idx0, n j) + S₀.card := by
    rw [Finset.card_disjUnion, Finset.card_sigma]; simp [Z]
  exact (strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet (hcoe.symm ▸ hS)).trans_eq hcard

/-- Exact strong edge geodetic number of `completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))`
for `2 ≤ k`, `∀ i, 2 ≤ n i`, and `Monotone n` when `n ⟨0, _⟩` is even. -/
theorem strongEdgeGeodeticNum_completeMultipartiteGraph_of_even {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) (hmono : Monotone n)
    (heven : Even (n ⟨0, by omega⟩)) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).strongEdgeGeodeticNum =
      if n ⟨1, by omega⟩ = n ⟨0, by omega⟩ ∨ n ⟨1, by omega⟩ = n ⟨0, by omega⟩ + 1 then
        (∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j) + 1
      else
        ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j := by
  classical
  refine le_antisymm ?_
    (le_strongEdgeGeodeticNum_iff.mpr fun U hU ↦
      lower_bound_completeMultipartiteGraph_of_even hk n hn hmono heven hU)
  split_ifs with hcond
  · let y₀ : Fin (n ⟨0, by omega⟩) := ⟨0, lt_of_lt_of_le (by decide) (hn _)⟩
    simpa using sge_multipartite_le_of_finset_zero hk n {y₀} (by
      simpa [y₀] using
        isStrongEdgeGeodeticSet_multipartiteTailParts_union_singleton hk n hn hmono (Or.inl heven))
  · have h2 : n ⟨0, by omega⟩ + 2 ≤ n ⟨1, by omega⟩ := by
      have := hmono (Fin.mk_le_mk.mpr (Nat.zero_le 1) : (⟨0, by omega⟩ : Fin k) ≤ ⟨1, by omega⟩)
      omega
    simpa using sge_multipartite_le_of_finset_zero hk n ∅ (by
      simpa using isStrongEdgeGeodeticSet_multipartiteTailParts hk n hn hmono (Or.inl h2))

/-- Exact strong edge geodetic number of `completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))`
for `2 ≤ k`, `∀ i, 2 ≤ n i`, and `Monotone n` when `n ⟨0, _⟩` is odd. -/
theorem strongEdgeGeodeticNum_completeMultipartiteGraph_of_odd {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) (hmono : Monotone n)
    (hodd : Odd (n ⟨0, by omega⟩)) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).strongEdgeGeodeticNum =
      if n ⟨1, by omega⟩ = n ⟨0, by omega⟩ then
        (∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j) + 2
      else
        ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j := by
  classical
  refine le_antisymm ?_
    (le_strongEdgeGeodeticNum_iff.mpr fun U hU ↦
      lower_bound_completeMultipartiteGraph_of_odd hk n hn hmono hodd hU)
  split_ifs with h_eq
  · let y₀ : Fin (n ⟨0, by omega⟩) := ⟨0, lt_of_lt_of_le (by decide) (hn _)⟩
    let y₁ : Fin (n ⟨0, by omega⟩) := ⟨1, lt_of_lt_of_le (by decide) (hn _)⟩
    have hy : y₀ ≠ y₁ := fun h ↦ by cases Fin.ext_iff.mp h
    have hle := sge_multipartite_le_of_finset_zero hk n ({y₀, y₁} : Finset _) (by
      simpa [Set.image_pair, y₀, y₁] using
        isStrongEdgeGeodeticSet_multipartiteTailParts_union_pair hk n hn hmono)
    rwa [Finset.card_pair hy] at hle
  · have h1 : n ⟨0, by omega⟩ + 1 ≤ n ⟨1, by omega⟩ := by
      have := hmono (Fin.mk_le_mk.mpr (Nat.zero_le 1) : (⟨0, by omega⟩ : Fin k) ≤ ⟨1, by omega⟩)
      omega
    simpa using sge_multipartite_le_of_finset_zero hk n ∅ (by
      simpa using isStrongEdgeGeodeticSet_multipartiteTailParts hk n hn hmono (Or.inr ⟨hodd, h1⟩))

/-- Unified formula for the strong edge geodetic number of
`completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))` for all `2 ≤ k` and `2 ≤ n 0 ≤ ⋯ ≤ n (k-1)`.
-/
theorem strongEdgeGeodeticNum_completeMultipartiteGraph {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) (hmono : Monotone n) :
    (completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).strongEdgeGeodeticNum =
      if Even (n ⟨0, by omega⟩) then
        if n ⟨1, by omega⟩ = n ⟨0, by omega⟩ ∨ n ⟨1, by omega⟩ = n ⟨0, by omega⟩ + 1 then
          (∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j) + 1
        else
          ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j
      else
        if n ⟨1, by omega⟩ = n ⟨0, by omega⟩ then
          (∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j) + 2
        else
          ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, n j := by
  by_cases heven : Even (n ⟨0, by omega⟩)
  · simp only [heven, ↓reduceIte]
    exact strongEdgeGeodeticNum_completeMultipartiteGraph_of_even hk n hn hmono heven
  · simp only [heven, ↓reduceIte]
    exact strongEdgeGeodeticNum_completeMultipartiteGraph_of_odd hk n hn hmono
      (Nat.not_even_iff_odd.mp heven)

/-- Concrete evaluation: $\mathrm{sg_e}(K_{2, 2, 2}) = 5$. -/
theorem strongEdgeGeodeticNum_completeMultipartiteGraph_two_two_two :
    (completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![2, 2, 2] i))).strongEdgeGeodeticNum = 5 := by
  rw [strongEdgeGeodeticNum_completeMultipartiteGraph (by decide) ![2, 2, 2]
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by revert hij; fin_cases i <;> fin_cases j <;> decide)]
  decide

/-- Concrete evaluation: $\mathrm{sg_e}(K_{2, 3, 4}) = 8$. -/
theorem strongEdgeGeodeticNum_completeMultipartiteGraph_two_three_four :
    (completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![2, 3, 4] i))).strongEdgeGeodeticNum = 8 := by
  rw [strongEdgeGeodeticNum_completeMultipartiteGraph (by decide) ![2, 3, 4]
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by revert hij; fin_cases i <;> fin_cases j <;> decide)]
  decide

/-- Concrete evaluation: $\mathrm{sg_e}(K_{2, 4, 5}) = 9$. -/
theorem strongEdgeGeodeticNum_completeMultipartiteGraph_two_four_five :
    (completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![2, 4, 5] i))).strongEdgeGeodeticNum = 9 := by
  rw [strongEdgeGeodeticNum_completeMultipartiteGraph (by decide) ![2, 4, 5]
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by revert hij; fin_cases i <;> fin_cases j <;> decide)]
  decide

/-- Concrete evaluation: $\mathrm{sg_e}(K_{3, 3, 4}) = 9$. -/
theorem strongEdgeGeodeticNum_completeMultipartiteGraph_three_three_four :
    (completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![3, 3, 4] i))).strongEdgeGeodeticNum = 9 := by
  rw [strongEdgeGeodeticNum_completeMultipartiteGraph (by decide) ![3, 3, 4]
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by revert hij; fin_cases i <;> fin_cases j <;> decide)]
  decide

/-- Concrete evaluation: $\mathrm{sg_e}(K_{3, 4, 5}) = 9$. -/
theorem strongEdgeGeodeticNum_completeMultipartiteGraph_three_four_five :
    (completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![3, 4, 5] i))).strongEdgeGeodeticNum = 9 := by
  rw [strongEdgeGeodeticNum_completeMultipartiteGraph (by decide) ![3, 4, 5]
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by revert hij; fin_cases i <;> fin_cases j <;> decide)]
  decide

end MultipartiteMainTheorem

end Papers.arxiv_2312_11199
