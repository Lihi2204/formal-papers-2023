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


public import Papers.arxiv_2311_17010.LocalComponentSolverDefs
import Papers.arxiv_2311_17010.Obstructions
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Exact Polynomial-Time Local Component Solver (`Lemma~\ref{lem:degree12edgecover}`)

Proves exact optimality and completeness of `optLocalCoverLadder` and `optLocalCover` for every
chain component (hexagons, short ladders, and arbitrary-length ladders via the `8`-state DP).

## Main results

* `Papers.arxiv_2311_17010.optLocalCoverLadder_spec`
* `Papers.arxiv_2311_17010.optLocalCover_none_iff`
* `Papers.arxiv_2311_17010.optLocalCover_some_spec`
-/

public section

namespace Papers.arxiv_2311_17010

private lemma foldl_betterOpt_spec {α : Type*} (inst : ObstructionCoverInstance 4)
    (P : Finset (Sym2 (Fin inst.n)) → Prop)
    (f : α → Option (Finset (Sym2 (Fin inst.n))))
    (L : List α) (hf : ∀ x ∈ L, ∀ F, f x = some F → P F) :
    let res := L.foldl (fun acc x => betterOptCover inst acc (f x)) none
    (∀ F, res = some F → P F) ∧
    (∀ x ∈ L, ∀ F', f x = some F' → ∃ F, res = some F ∧ coverCost inst F ≤ coverCost inst F') := by
  have haux : ∀ (M : List α) (init : Option (Finset (Sym2 (Fin inst.n)))),
      (∀ F, init = some F → P F) → (∀ x ∈ M, ∀ F, f x = some F → P F) →
      let res := M.foldl (fun acc x => betterOptCover inst acc (f x)) init
      (∀ F, res = some F → P F) ∧
      (∀ F₀, init = some F₀ → ∃ F, res = some F ∧ coverCost inst F ≤ coverCost inst F₀) ∧
      (∀ x ∈ M, ∀ F', f x = some F' →
        ∃ F, res = some F ∧ coverCost inst F ≤ coverCost inst F') := by
    intro M
    induction M with
    | nil =>
      intro init hinit _
      exact ⟨hinit, fun F₀ h0 => ⟨F₀, h0, le_rfl⟩, fun _ hx => by cases hx⟩
    | cons a rest ih =>
      intro init hinit hM
      rw [List.foldl_cons]
      have ha_ok : ∀ F, f a = some F → P F := hM a List.mem_cons_self
      have hbt := betterOptCover_spec inst P hinit ha_ok
      obtain ⟨hval, hmono, hhit⟩ := ih (betterOptCover inst init (f a))
        (fun F hF => (hbt.1 F hF).1) (fun x hx => hM x (List.mem_cons_of_mem a hx))
      refine ⟨hval, fun F₀ h0 => ?_, fun x hx F' hF' => ?_⟩
      · have hne : betterOptCover inst init (f a) ≠ none := fun hn => by
          rw [hbt.2] at hn; rw [h0] at hn; cases hn.1
        obtain ⟨M0, hM0⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨F, hF, hle⟩ := hmono M0 hM0
        exact ⟨F, hF, hle.trans ((hbt.1 M0 hM0).2.1 F₀ h0)⟩
      · rcases List.mem_cons.mp hx with rfl | hxr
        · have hne : betterOptCover inst init (f x) ≠ none := fun hn => by
            rw [hbt.2] at hn; rw [hF'] at hn; cases hn.2
          obtain ⟨M0, hM0⟩ := Option.ne_none_iff_exists'.mp hne
          obtain ⟨F, hF, hle⟩ := hmono M0 hM0
          exact ⟨F, hF, hle.trans ((hbt.1 M0 hM0).2.2 F' hF')⟩
        · exact hhit x hxr F' hF'
  obtain ⟨h1, -, h3⟩ := haux L none (fun _ h => by cases h) hf
  exact ⟨h1, h3⟩

private lemma foldl_tbl_spec {α : Type*} (inst : ObstructionCoverInstance 4)
    (P : Bool → Bool → Bool → Finset (Sym2 (Fin inst.n)) → Prop)
    (f : (Fin 8 → Option (Finset (Sym2 (Fin inst.n)))) → α →
      (Fin 8 → Option (Finset (Sym2 (Fin inst.n)))))
    (L : List α)
    (hf : ∀ acc x,
      (∀ a b d G, acc (stateIdx a b d) = some G → P a b d G) →
      (∀ a b d G, f acc x (stateIdx a b d) = some G → P a b d G) ∧
      (∀ s G, acc s = some G → ∃ G', f acc x s = some G' ∧ coverCost inst G' ≤ coverCost inst G)) :
    let tbl := L.foldl f (fun _ => none)
    (∀ a b d G, tbl (stateIdx a b d) = some G → P a b d G) ∧
    (∀ x ∈ L, ∀ s G,
      (∀ acc, (∀ a b d G', acc (stateIdx a b d) = some G' → P a b d G') →
        ∃ G', f acc x s = some G' ∧ coverCost inst G' ≤ coverCost inst G) →
      ∃ G', tbl s = some G' ∧ coverCost inst G' ≤ coverCost inst G) := by
  have haux : ∀ (M : List α) (init : Fin 8 → Option (Finset (Sym2 (Fin inst.n)))),
      (∀ a b d G, init (stateIdx a b d) = some G → P a b d G) →
      (∀ a b d G, M.foldl f init (stateIdx a b d) = some G → P a b d G) ∧
      (∀ s G, init s = some G →
        ∃ G', M.foldl f init s = some G' ∧ coverCost inst G' ≤ coverCost inst G) ∧
      (∀ x ∈ M, ∀ s G,
        (∀ acc, (∀ a b d G', acc (stateIdx a b d) = some G' → P a b d G') →
          ∃ G', f acc x s = some G' ∧ coverCost inst G' ≤ coverCost inst G) →
        ∃ G', M.foldl f init s = some G' ∧ coverCost inst G' ≤ coverCost inst G) := by
    intro M
    induction M with
    | nil =>
      intro init hinit
      exact ⟨hinit, fun s G hG => ⟨G, hG, le_rfl⟩, fun _ hx => by cases hx⟩
    | cons a rest ih =>
      intro init hinit
      rw [List.foldl_cons]
      obtain ⟨hfa, hma⟩ := hf init a hinit
      obtain ⟨hr1, hr2, hr3⟩ := ih (f init a) hfa
      refine ⟨hr1, fun s G hG => ?_, fun x hx s G hhit => ?_⟩
      · obtain ⟨G1, hG1, hle1⟩ := hma s G hG
        obtain ⟨G2, hG2, hle2⟩ := hr2 s G1 hG1
        exact ⟨G2, hG2, hle2.trans hle1⟩
      · rcases List.mem_cons.mp hx with rfl | hxr
        · obtain ⟨G1, hG1, hle1⟩ := hhit init hinit
          obtain ⟨G2, hG2, hle2⟩ := hr2 s G1 hG1
          exact ⟨G2, hG2, hle2.trans hle1⟩
        · exact hr3 x hxr s G hhit
  obtain ⟨h1, -, h3⟩ := haux L (fun _ => none) (fun _ _ _ _ h => by cases h)
  exact ⟨h1, h3⟩

/-- Exactness, optimality, and per-branch soundness of `optLocalCoverLadder`. -/
theorem optLocalCoverLadder_spec (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {verts : Finset (Fin inst.n)} {u v : List (Fin inst.n)}
    (hL : IsLadder inst.graph verts u v) (hge5 : 5 ≤ u.length) (S : Finset (Fin inst.n)) :
    let c := ChainComponent.ladder verts u v
    (optLocalCoverLadder inst c S u v hL.1 hL.2.1 = none ↔ ¬ ∃ F, IsLocalCompCover inst c S F) ∧
    (∀ F, optLocalCoverLadder inst c S u v hL.1 hL.2.1 = some F →
      IsLocalCompCover inst c S F ∧
      ∀ F', IsLocalCompCover inst c S F' → coverCost inst F ≤ coverCost inst F') ∧
    (∀ endList ∈ ladderEndLinkSubsets inst c u v hL.1 hL.2.1, ∀ b0 blast F,
      ladderDPBranch inst c S u v hL.1 hL.2.1 endList b0 blast = some F →
      IsLocalCompCover inst c S F) := by
  set c := ChainComponent.ladder verts u v
  have hstruct := isLadder_ge5_edges_and_squares inst.degree_le_three hL hge5
  obtain ⟨hr, hvlen, hnd, hmem, hsq⟩ := hL
  have hnd_u : u.Nodup := (List.nodup_append.mp hnd).1
  have hnd_v : v.Nodup := (List.nodup_append.mp hnd).2.1
  have hne_uv : ∀ (i j : ℕ) (hi : i < u.length) (hj : j < v.length), u[i]'hi ≠ v[j]'hj :=
    fun i j hi hj heq =>
      (List.nodup_append.mp hnd).2.2 _ (List.getElem_mem hi) _ (List.getElem_mem hj) heq
  set u0 := u[0]'(by omega); set v0 := v[0]'(by omega)
  set ur := u[u.length - 1]'(by omega); set vr := v[v.length - 1]'(by omega)
  set eR0 := s(u0, v0); set eRl := s(ur, vr)
  set links := internalLinks inst c
  let stepEdges : (i : ℕ) → (i + 1 < u.length) → Finset (Sym2 (Fin inst.n)) := fun i hi =>
    {s(u[i]'(by omega), u[i + 1]'hi), s(v[i]'(by omega), v[i + 1]'(by omega)),
     s(u[i + 1]'hi, v[i + 1]'(by omega))}
  let endCandSet : Finset (Sym2 (Fin inst.n)) := (ladderEndCandidates u v hr hvlen).toFinset
  let prefEdges : ℕ → Finset (Sym2 (Fin inst.n)) := fun k =>
    (endCandSet ∪ {eR0}) ∪ (Finset.range k).biUnion fun i =>
      if hi : i + 1 < u.length then stepEdges i hi else ∅
  -- Local incident edge set tracked by DP booleans `(covU, covV, hasRung)` at rung `k`:
  let localPref : (k : ℕ) → (k < u.length) → Finset (Sym2 (Fin inst.n)) := fun k hk =>
    match k with
    | 0 => endCandSet ∪ {eR0}
    | j + 1 => stepEdges j hk
  -- `stepEdges k` is disjoint from `prefEdges k`:
  have hstep_disj : ∀ (k : ℕ) (hk : k + 1 < u.length),
      Disjoint (prefEdges k) (stepEdges k hk) := by
    intro k hk
    rw [Finset.disjoint_left]
    intro e he_pref he_step
    simp only [stepEdges, Finset.mem_insert, Finset.mem_singleton] at he_step
    rcases Finset.mem_union.mp he_pref with hbase | hbi
    · rcases Finset.mem_union.mp hbase with hend | hr0
      · simp only [endCandSet, ladderEndCandidates_eq, List.mem_toFinset, List.mem_cons,
          List.not_mem_nil, or_false] at hend
        have hvf : v[v.length - 1]'(by omega) = v[u.length - 1]'(by omega) := by congr 1; omega
        rw [hvf] at hend
        rcases he_step with rfl | rfl | rfl <;>
          rcases hend with h | h | h | h <;> rw [Sym2.eq_iff] at h <;>
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
          | exact hne_uv _ _ _ _ h1 | exact hne_uv _ _ _ _ h1.symm
          | exact hne_uv _ _ _ _ h2 | exact hne_uv _ _ _ _ h2.symm
          | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1;
             have := (List.Nodup.getElem_inj_iff hnd_u).mp h2; omega)
          | (have := (List.Nodup.getElem_inj_iff hnd_v).mp h1;
             have := (List.Nodup.getElem_inj_iff hnd_v).mp h2; omega)
          | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1;
             have := (List.Nodup.getElem_inj_iff hnd_v).mp h2; omega)
      · rw [Finset.mem_singleton] at hr0
        rcases he_step with rfl | rfl | rfl <;> rw [Sym2.eq_iff] at hr0 <;>
          rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
          | exact hne_uv _ _ _ _ h1 | exact hne_uv _ _ _ _ h1.symm
          | exact hne_uv _ _ _ _ h2 | exact hne_uv _ _ _ _ h2.symm
          | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1; omega)
    · obtain ⟨i, hi_rng, hei⟩ := Finset.mem_biUnion.mp hbi
      have hik : i < k := Finset.mem_range.mp hi_rng
      have hi_lt : i + 1 < u.length := by omega
      simp only [hi_lt, ↓reduceDIte, stepEdges, Finset.mem_insert, Finset.mem_singleton] at hei
      rcases he_step with rfl | rfl | rfl <;> rcases hei with h | h | h <;>
        rw [Sym2.eq_iff] at h <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first
        | exact hne_uv _ _ _ _ h1 | exact hne_uv _ _ _ _ h1.symm
        | exact hne_uv _ _ _ _ h2 | exact hne_uv _ _ _ _ h2.symm
        | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1;
           have := (List.Nodup.getElem_inj_iff hnd_u).mp h2; omega)
        | (have := (List.Nodup.getElem_inj_iff hnd_v).mp h1;
           have := (List.Nodup.getElem_inj_iff hnd_v).mp h2; omega)
        | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1;
           have := (List.Nodup.getElem_inj_iff hnd_v).mp h2; omega)
  have hall_in_pref : links ⊆ prefEdges (u.length - 1) := by
    intro e he
    have he_link := (Finset.mem_filter.mp he).1
    have he_verts := (Finset.mem_filter.mp he).2
    have he_adj := inst.links_subset_edges e he_link
    revert he_adj he_verts
    refine Sym2.ind (fun x y hverts hadj => ?_) e
    rcases hstruct.1 x (hverts x (by simp)) y (hverts y (by simp)) hadj with
      ⟨i, hi, hvi, hEq⟩ | ⟨i, hi, hEq⟩ | ⟨i, hvi, hEq⟩ | hend
    · rw [hEq]
      cases i with
      | zero => exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [eR0, u0, v0]))
      | succ j =>
        refine Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩)
        simp only [show j + 1 < u.length by omega, ↓reduceDIte, stepEdges, Finset.mem_insert,
          Finset.mem_singleton]
        exact Or.inr (Or.inr trivial)
    · rw [hEq]
      refine Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩)
      simp only [hi, ↓reduceDIte, stepEdges, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl trivial
    · rw [hEq]
      refine Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩)
      simp only [show i + 1 < u.length by omega, ↓reduceDIte, stepEdges, Finset.mem_insert,
        Finset.mem_singleton]
      exact Or.inr (Or.inl trivial)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hend))
  -- Incident edges in `prefEdges (r - 1)` for `u[k]` and `v[k]`:
  have hu_inc_all : ∀ (k : ℕ) (hk : k < u.length) (e : Sym2 (Fin inst.n)),
      e ∈ prefEdges (u.length - 1) → u[k]'hk ∈ e →
      e ∈ localPref k hk ∨
      (∃ hk1 : k + 1 < u.length, e = s(u[k]'hk, u[k + 1]'hk1)) ∨
      (k = u.length - 1 ∧ e ∈ endCandSet) := by
    intro k hk e he hue
    rcases Finset.mem_union.mp he with hbase | hbi
    · rcases Finset.mem_union.mp hbase with hend | hr0
      · have hend0 : e ∈ endCandSet := hend
        simp only [endCandSet, ladderEndCandidates_eq, List.mem_toFinset, List.mem_cons,
          List.not_mem_nil, or_false] at hend
        have hk_end : k = 0 ∨ k = u.length - 1 := by
          rcases hend with rfl | rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hue <;>
            rcases hue with h | h <;>
            first
            | exact absurd h (hne_uv _ _ _ _)
            | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h; omega)
        rcases hk_end with rfl | hklast
        · exact Or.inl (Finset.mem_union_left _ hend0)
        · exact Or.inr (Or.inr ⟨hklast, hend0⟩)
      · rw [Finset.mem_singleton] at hr0; subst hr0
        rw [Sym2.mem_iff] at hue
        rcases hue with h | h
        · have hk0 : k = 0 := (List.Nodup.getElem_inj_iff hnd_u).mp h
          subst hk0; exact Or.inl (Finset.mem_union_right _ (by simp [eR0]))
        · exact absurd h (hne_uv _ _ _ _)
    · obtain ⟨j, hj_rng, hej⟩ := Finset.mem_biUnion.mp hbi
      have hjlt : j + 1 < u.length := by have := Finset.mem_range.mp hj_rng; omega
      simp only [hjlt, ↓reduceDIte, stepEdges, Finset.mem_insert, Finset.mem_singleton] at hej
      rcases hej with rfl | rfl | rfl
      · rw [Sym2.mem_iff] at hue
        rcases hue with h | h
        · have hkj : k = j := (List.Nodup.getElem_inj_iff hnd_u).mp h
          subst hkj; exact Or.inr (Or.inl ⟨hjlt, rfl⟩)
        · have hkj : k = j + 1 := (List.Nodup.getElem_inj_iff hnd_u).mp h
          subst hkj; exact Or.inl (by simp [localPref, stepEdges])
      · rw [Sym2.mem_iff] at hue
        rcases hue with h | h <;> exact absurd h (hne_uv _ _ _ _)
      · rw [Sym2.mem_iff] at hue
        rcases hue with h | h
        · have hkj : k = j + 1 := (List.Nodup.getElem_inj_iff hnd_u).mp h
          subst hkj; exact Or.inl (by simp [localPref, stepEdges])
        · exact absurd h (hne_uv _ _ _ _)
  have hv_inc_all : ∀ (k : ℕ) (hk : k < u.length) (e : Sym2 (Fin inst.n)),
      e ∈ prefEdges (u.length - 1) → v[k]'(by omega) ∈ e →
      e ∈ localPref k hk ∨
      (∃ hk1 : k + 1 < u.length, e = s(v[k]'(by omega), v[k + 1]'(by omega))) ∨
      (k = u.length - 1 ∧ e ∈ endCandSet) := by
    intro k hk e he hve
    rcases Finset.mem_union.mp he with hbase | hbi
    · rcases Finset.mem_union.mp hbase with hend | hr0
      · have hend0 : e ∈ endCandSet := hend
        simp only [endCandSet, ladderEndCandidates_eq, List.mem_toFinset, List.mem_cons,
          List.not_mem_nil, or_false] at hend
        have hvf : v[v.length - 1]'(by omega) = v[u.length - 1]'(by omega) := by congr 1; omega
        rw [hvf] at hend
        have hk_end : k = 0 ∨ k = u.length - 1 := by
          rcases hend with rfl | rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hve <;>
            rcases hve with h | h <;>
            first
            | exact absurd h.symm (hne_uv _ _ _ _)
            | (have := (List.Nodup.getElem_inj_iff hnd_v).mp h; omega)
        rcases hk_end with rfl | hklast
        · exact Or.inl (Finset.mem_union_left _ hend0)
        · exact Or.inr (Or.inr ⟨hklast, hend0⟩)
      · rw [Finset.mem_singleton] at hr0; subst hr0
        rw [Sym2.mem_iff] at hve
        rcases hve with h | h
        · exact absurd h.symm (hne_uv _ _ _ _)
        · have hk0 : k = 0 := (List.Nodup.getElem_inj_iff hnd_v).mp h
          subst hk0; exact Or.inl (Finset.mem_union_right _ (by simp [eR0]))
    · obtain ⟨j, hj_rng, hej⟩ := Finset.mem_biUnion.mp hbi
      have hjlt : j + 1 < u.length := by have := Finset.mem_range.mp hj_rng; omega
      simp only [hjlt, ↓reduceDIte, stepEdges, Finset.mem_insert, Finset.mem_singleton] at hej
      rcases hej with rfl | rfl | rfl
      · rw [Sym2.mem_iff] at hve
        rcases hve with h | h <;> exact absurd h.symm (hne_uv _ _ _ _)
      · rw [Sym2.mem_iff] at hve
        rcases hve with h | h
        · have hkj : k = j := (List.Nodup.getElem_inj_iff hnd_v).mp h
          subst hkj; exact Or.inr (Or.inl ⟨hjlt, rfl⟩)
        · have hkj : k = j + 1 := (List.Nodup.getElem_inj_iff hnd_v).mp h
          subst hkj; exact Or.inl (by simp [localPref, stepEdges])
      · rw [Sym2.mem_iff] at hve
        rcases hve with h | h
        · exact absurd h.symm (hne_uv _ _ _ _)
        · have hkj : k = j + 1 := (List.Nodup.getElem_inj_iff hnd_v).mp h
          subst hkj; exact Or.inl (by simp [localPref, stepEdges])
  -- Prefix-validity predicate for `Fk` stored at state `(covU, covV, hasRung)` at rung `k`:
  let IsPrefixValid (F_end : Finset (Sym2 (Fin inst.n))) (b0 blast : Bool)
      (k : ℕ) (hk : k < u.length) (covU covV hasRung : Bool)
      (Fk : Finset (Sym2 (Fin inst.n))) : Prop :=
    Fk ⊆ prefEdges k ∩ links ∧
    Fk ∩ endCandSet = F_end ∧
    (eR0 ∈ Fk ↔ b0 = true) ∧
    (k = u.length - 1 → (eRl ∈ Fk ↔ blast = true)) ∧
    (∀ (i : ℕ) (_ : i < k), (inst.graph.degree (u[i]'(by omega)) = 3 → u[i]'(by omega) ∉ S →
        ∃ e ∈ Fk, u[i]'(by omega) ∈ e) ∧
      (inst.graph.degree (v[i]'(by omega)) = 3 → v[i]'(by omega) ∉ S →
        ∃ e ∈ Fk, v[i]'(by omega) ∈ e) ∧
      (s(u[i]'(by omega), v[i]'(by omega)) ∈ Fk ∨
       s(v[i]'(by omega), v[i + 1]'(by omega)) ∈ Fk ∨
       s(v[i + 1]'(by omega), u[i + 1]'(by omega)) ∈ Fk ∨
       s(u[i + 1]'(by omega), u[i]'(by omega)) ∈ Fk)) ∧
    (covU = true → ∃ e ∈ Fk, u[k]'hk ∈ e) ∧
    (covV = true → ∃ e ∈ Fk, v[k]'(by omega) ∈ e) ∧
    (hasRung = true → s(u[k]'hk, v[k]'(by omega)) ∈ Fk)
  -- `ladderDPStep` preserves `IsPrefixValid` and witnesses every valid transition:
  have hstep_spec : ∀ (F_end : Finset (Sym2 (Fin inst.n))) (b0 blast : Bool)
      (k : ℕ) (hk : k + 1 < u.length)
      (tbl : Fin 8 → Option (Finset (Sym2 (Fin inst.n)))),
      (∀ cU cV hR Fk, tbl (stateIdx cU cV hR) = some Fk →
        IsPrefixValid F_end b0 blast k (by omega) cU cV hR Fk) →
      let tbl' := ladderDPStep inst c S u v hr hvlen blast k hk tbl
      (∀ cU cV hR Fk1, tbl' (stateIdx cU cV hR) = some Fk1 →
        IsPrefixValid F_end b0 blast (k + 1) hk cU cV hR Fk1) ∧
      (∀ cU cV hR Fk pTop pBot pRung,
        tbl (stateIdx cU cV hR) = some Fk →
        (pTop = true → s(u[k]'(by omega), u[k + 1]'hk) ∈ links) →
        (pBot = true → s(v[k]'(by omega), v[k + 1]'(by omega)) ∈ links) →
        (pRung = true → s(u[k + 1]'hk, v[k + 1]'(by omega)) ∈ links) →
        (k + 1 = u.length - 1 → pRung = blast) →
        (inst.graph.degree (u[k]'(by omega)) = 3 → u[k]'(by omega) ∉ S →
          cU = true ∨ pTop = true) →
        (inst.graph.degree (v[k]'(by omega)) = 3 → v[k]'(by omega) ∉ S →
          cV = true ∨ pBot = true) →
        (hR = true ∨ pTop = true ∨ pBot = true ∨ pRung = true) →
        ∃ Fk1, tbl' (stateIdx (pTop || pRung) (pBot || pRung) pRung) = some Fk1 ∧
          coverCost inst Fk1 ≤ coverCost inst
            ((if pRung then insert s(u[k + 1]'hk, v[k + 1]'(by omega)) else id)
              ((if pBot then insert s(v[k]'(by omega), v[k + 1]'(by omega)) else id)
                ((if pTop then insert s(u[k]'(by omega), u[k + 1]'hk) else id) Fk)))) := by
    intro F_end b0 blast k hk tbl htbl
    set eTop := s(u[k]'(by omega), u[k + 1]'hk)
    set eBot := s(v[k]'(by omega), v[k + 1]'(by omega))
    set eRung := s(u[k + 1]'hk, v[k + 1]'(by omega))
    have htrans_valid : ∀ cU cV hR Fk pTop pBot pRung,
        IsPrefixValid F_end b0 blast k (by omega) cU cV hR Fk →
        (pTop = true → eTop ∈ links) → (pBot = true → eBot ∈ links) →
        (pRung = true → eRung ∈ links) → (k + 1 = u.length - 1 → pRung = blast) →
        (inst.graph.degree (u[k]'(by omega)) = 3 → u[k]'(by omega) ∉ S →
          cU = true ∨ pTop = true) →
        (inst.graph.degree (v[k]'(by omega)) = 3 → v[k]'(by omega) ∉ S →
          cV = true ∨ pBot = true) →
        (hR = true ∨ pTop = true ∨ pBot = true ∨ pRung = true) →
        let F1 := if pTop then insert eTop Fk else Fk
        let F2 := if pBot then insert eBot F1 else F1
        let F3 := if pRung then insert eRung F2 else F2
        IsPrefixValid F_end b0 blast (k + 1) hk (pTop || pRung) (pBot || pRung) pRung F3 := by
      intro cU cV hR Fk pTop pBot pRung hV hpT hpB hpR hlast hdu hdv hsqk F1 F2 F3
      obtain ⟨hsub, hend_eq, hr0_iff, _, hprev, hcU, hcV, hhR⟩ := hV
      have hFk_sub : Fk ⊆ F3 := fun e he => by
        have h1 : e ∈ F1 := by
          dsimp only [F1]; split_ifs <;> [exact Finset.mem_insert_of_mem he; exact he]
        have h2 : e ∈ F2 := by
          dsimp only [F2]; split_ifs <;> [exact Finset.mem_insert_of_mem h1; exact h1]
        dsimp only [F3]; split_ifs <;> [exact Finset.mem_insert_of_mem h2; exact h2]
      have hF3_mem : ∀ e, e ∈ F3 ↔ e ∈ Fk ∨ (pTop = true ∧ e = eTop) ∨
          (pBot = true ∧ e = eBot) ∨ (pRung = true ∧ e = eRung) := by
        have h1m : ∀ e, e ∈ F1 ↔ e ∈ Fk ∨ (pTop = true ∧ e = eTop) := by
          intro e; dsimp only [F1]; cases pTop <;> simp [or_comm]
        have h2m : ∀ e, e ∈ F2 ↔ e ∈ F1 ∨ (pBot = true ∧ e = eBot) := by
          intro e; dsimp only [F2]; cases pBot <;> simp [or_comm]
        have h3m : ∀ e, e ∈ F3 ↔ e ∈ F2 ∨ (pRung = true ∧ e = eRung) := by
          intro e; dsimp only [F3]; cases pRung <;> simp [or_comm]
        intro e; rw [h3m, h2m, h1m]
        constructor
        · rintro (((h | h) | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro (h | h | h | h)
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      have hpref_sub : prefEdges k ⊆ prefEdges (k + 1) := fun e he => by
        rcases Finset.mem_union.mp he with h | h
        · exact Finset.mem_union_left _ h
        · obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp h
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), hei⟩)
      have hstep_sub : stepEdges k hk ⊆ prefEdges (k + 1) := fun e he =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_range.mpr (by omega), by simp [hk, he]⟩)
      have heTop_s : eTop ∈ stepEdges k hk := by simp [stepEdges, eTop]
      have heBot_s : eBot ∈ stepEdges k hk := by simp [stepEdges, eBot]
      have heRung_s : eRung ∈ stepEdges k hk := by simp [stepEdges, eRung]
      have hnot_pref : eTop ∉ prefEdges k ∧ eBot ∉ prefEdges k ∧ eRung ∉ prefEdges k :=
        ⟨Finset.disjoint_right.mp (hstep_disj k hk) heTop_s,
         Finset.disjoint_right.mp (hstep_disj k hk) heBot_s,
         Finset.disjoint_right.mp (hstep_disj k hk) heRung_s⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; rw [hF3_mem] at he
        rcases he with h | ⟨ht, rfl⟩ | ⟨hb, rfl⟩ | ⟨hr', rfl⟩
        · exact Finset.mem_inter.mpr ⟨hpref_sub (Finset.mem_inter.mp (hsub h)).1,
            (Finset.mem_inter.mp (hsub h)).2⟩
        · exact Finset.mem_inter.mpr ⟨hstep_sub heTop_s, hpT ht⟩
        · exact Finset.mem_inter.mpr ⟨hstep_sub heBot_s, hpB hb⟩
        · exact Finset.mem_inter.mpr ⟨hstep_sub heRung_s, hpR hr'⟩
      · ext e; rw [Finset.mem_inter, hF3_mem, ← hend_eq, Finset.mem_inter]
        constructor
        · rintro ⟨h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩, h2⟩
          · exact ⟨h1, h2⟩
          · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ h2)) hnot_pref.1
          · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ h2)) hnot_pref.2.1
          · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ h2)) hnot_pref.2.2
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
      · rw [hF3_mem, hr0_iff]
        have hr0_pref : eR0 ∈ prefEdges k :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
        constructor
        · rintro (h | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩)
          · exact h
          · exact absurd (heq ▸ hr0_pref) hnot_pref.1
          · exact absurd (heq ▸ hr0_pref) hnot_pref.2.1
          · exact absurd (heq ▸ hr0_pref) hnot_pref.2.2
        · exact Or.inl
      · intro hklast
        have heRl_eq : eRl = eRung := by
          unfold eRl ur vr; dsimp only [eRung]; congr 1 <;> [congr 1; congr 1] <;> omega
        rw [heRl_eq, hF3_mem]
        have hne_TR : eRung ≠ eTop := by
          rw [ne_eq, Sym2.eq_iff]
          rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact hne_uv _ _ _ _ h2.symm
        have hne_BR : eRung ≠ eBot := by
          rw [ne_eq, Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact hne_uv _ _ _ _ h1
        have hR_not_Fk : eRung ∉ Fk := fun hm => hnot_pref.2.2 (Finset.mem_inter.mp (hsub hm)).1
        rw [← hlast hklast]; simp [hR_not_Fk, hne_TR, hne_BR]
      · intro i hi
        by_cases hilt : i < k
        · obtain ⟨h1, h2, h3⟩ := hprev i hilt
          refine ⟨fun hd hn => let ⟨e, he, hme⟩ := h1 hd hn; ⟨e, hFk_sub he, hme⟩,
            fun hd hn => let ⟨e, he, hme⟩ := h2 hd hn; ⟨e, hFk_sub he, hme⟩, ?_⟩
          rcases h3 with h | h | h | h
          · exact Or.inl (hFk_sub h)
          · exact Or.inr (Or.inl (hFk_sub h))
          · exact Or.inr (Or.inr (Or.inl (hFk_sub h)))
          · exact Or.inr (Or.inr (Or.inr (hFk_sub h)))
        · have hik : i = k := by omega
          subst hik
          refine ⟨fun hd hn => ?_, fun hd hn => ?_, ?_⟩
          · rcases hdu hd hn with hc | hp
            · obtain ⟨e, he, hme⟩ := hcU hc; exact ⟨e, hFk_sub he, hme⟩
            · exact ⟨eTop, (hF3_mem _).mpr (Or.inr (Or.inl ⟨hp, rfl⟩)), by simp [eTop]⟩
          · rcases hdv hd hn with hc | hp
            · obtain ⟨e, he, hme⟩ := hcV hc; exact ⟨e, hFk_sub he, hme⟩
            · exact ⟨eBot, (hF3_mem _).mpr (Or.inr (Or.inr (Or.inl ⟨hp, rfl⟩))), by simp [eBot]⟩
          · rcases hsqk with h | h | h | h
            · exact Or.inl (hFk_sub (hhR h))
            · exact Or.inr (Or.inr (Or.inr ((hF3_mem _).mpr (Or.inr (Or.inl ⟨h, Sym2.eq_swap⟩)))))
            · exact Or.inr (Or.inl ((hF3_mem _).mpr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))))
            · exact Or.inr (Or.inr (Or.inl ((hF3_mem _).mpr
                (Or.inr (Or.inr (Or.inr ⟨h, Sym2.eq_swap⟩))))))
      · intro h; rcases Bool.or_eq_true_iff.mp h with h1 | h2
        · exact ⟨eTop, (hF3_mem _).mpr (Or.inr (Or.inl ⟨h1, rfl⟩)), by simp [eTop]⟩
        · exact ⟨eRung, (hF3_mem _).mpr (Or.inr (Or.inr (Or.inr ⟨h2, rfl⟩))), by simp [eRung]⟩
      · intro h; rcases Bool.or_eq_true_iff.mp h with h1 | h2
        · exact ⟨eBot, (hF3_mem _).mpr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))), by simp [eBot]⟩
        · exact ⟨eRung, (hF3_mem _).mpr (Or.inr (Or.inr (Or.inr ⟨h2, rfl⟩))), by simp [eRung]⟩
      · intro h; exact (hF3_mem _).mpr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))
    have hone : ∀ acc tr,
        (∀ a b d G, acc (stateIdx a b d) = some G →
          IsPrefixValid F_end b0 blast (k + 1) hk a b d G) →
        (∀ a b d G, ladderDPStepOne inst c S u v hr hvlen blast k hk tbl acc tr
            (stateIdx a b d) = some G →
          IsPrefixValid F_end b0 blast (k + 1) hk a b d G) ∧
        (∀ s G, acc s = some G →
          ∃ G', ladderDPStepOne inst c S u v hr hvlen blast k hk tbl acc tr s = some G' ∧
            coverCost inst G' ≤ coverCost inst G) := by
      intro acc ⟨⟨cU, cV, hR⟩, ⟨pTop, pBot, pRung⟩⟩ hacc
      rw [ladderDPStepOne_eq]
      dsimp only
      cases ht : tbl (stateIdx cU cV hR) with
      | none => exact ⟨hacc, fun s G hG => ⟨G, hG, le_rfl⟩⟩
      | some F_prev =>
        dsimp only
        by_cases hok :
            ladderTransOk inst c S u v hvlen blast k hk cU cV hR pTop pBot pRung = true
        · simp only [hok, ↓reduceIte]
          rw [ladderTransOk_eq] at hok
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_true_eq] at hok
          obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hok
          have hv3 := htrans_valid cU cV hR F_prev pTop pBot pRung (htbl cU cV hR F_prev ht)
            (fun h => h1.elim (fun h' => by rw [h] at h'; cases h') id)
            (fun h => h2.elim (fun h' => by rw [h] at h'; cases h') id)
            (fun h => h3.elim (fun h' => by rw [h] at h'; cases h') id)
            (fun hl => h4.elim (fun h' => absurd (decide_eq_true hl) (by rw [h']; decide)) id)
            (fun hd hn => by
              rcases h5 with (h' | h') | h'
              · exact absurd (decide_eq_true (And.intro hd hn)) (by rw [h']; decide)
              · exact Or.inl h'
              · exact Or.inr h')
            (fun hd hn => by
              rcases h6 with (h' | h') | h'
              · exact absurd (decide_eq_true (And.intro hd hn)) (by rw [h']; decide)
              · exact Or.inl h'
              · exact Or.inr h')
            (by
              rcases h7 with ((h | h) | h) | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr h)))
          refine ⟨fun a b d G hG => ?_, fun s G hG => ?_⟩
          · by_cases heq : stateIdx a b d = stateIdx (pTop || pRung) (pBot || pRung) pRung
            · simp only [heq, ↓reduceIte] at hG
              obtain ⟨rfl, rfl, rfl⟩ := stateIdx_inj heq
              exact ((betterOptCover_spec inst _ (hacc _ _ _)
                (fun _ h => by cases h; exact hv3)).1 G hG).1
            · simp only [heq, ↓reduceIte] at hG
              exact hacc a b d G hG
          · by_cases heq : s = stateIdx (pTop || pRung) (pBot || pRung) pRung
            · simp only [heq, ↓reduceIte]
              rw [← heq]
              have hne : ∀ x, betterOptCover inst (acc s) x ≠ none := fun x hn => by
                rw [(betterOptCover_spec inst (fun _ => True) (fun _ _ => trivial)
                  (fun _ _ => trivial)).2] at hn; rw [hG] at hn; cases hn.1
              obtain ⟨G', hG'⟩ := Option.ne_none_iff_exists'.mp (hne _)
              exact ⟨G', hG', ((betterOptCover_spec inst (fun _ => True) (fun _ _ => trivial)
                (fun _ _ => trivial)).1 G' hG').2.1 G hG⟩
            · simp only [heq, ↓reduceIte]
              exact ⟨G, hG, le_rfl⟩
        · simp only [hok]
          exact ⟨hacc, fun s G hG => ⟨G, hG, le_rfl⟩⟩
    obtain ⟨hval, hhit⟩ := foldl_tbl_spec inst (IsPrefixValid F_end b0 blast (k + 1) hk)
      (ladderDPStepOne inst c S u v hr hvlen blast k hk tbl) allTransitions hone
    refine ⟨hval, fun cU cV hR Fk pTop pBot pRung ht hpT hpB hpR hlast hdu hdv hsqk => ?_⟩
    have hok : ladderTransOk inst c S u v hvlen blast k hk cU cV hR pTop pBot pRung = true := by
      rw [ladderTransOk_eq]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · cases pTop <;> [exact Or.inl rfl; exact Or.inr (hpT rfl)]
      · cases pBot <;> [exact Or.inl rfl; exact Or.inr (hpB rfl)]
      · cases pRung <;> [exact Or.inl rfl; exact Or.inr (hpR rfl)]
      · by_cases h : k + 1 = u.length - 1
        · exact Or.inr (hlast h)
        · exact Or.inl (decide_eq_false h)
      · by_cases h : inst.graph.degree (u[k]'(by omega)) = 3 ∧ u[k]'(by omega) ∉ S
        · rcases hdu h.1 h.2 with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
        · exact Or.inl (Or.inl (decide_eq_false h))
      · by_cases h : inst.graph.degree (v[k]'(by omega)) = 3 ∧ v[k]'(by omega) ∉ S
        · rcases hdv h.1 h.2 with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
        · exact Or.inl (Or.inl (decide_eq_false h))
      · rcases hsqk with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    have hF3_eq : (if pRung then insert eRung (if pBot then insert eBot
        (if pTop then insert eTop Fk else Fk) else if pTop then insert eTop Fk else Fk)
        else if pBot then insert eBot (if pTop then insert eTop Fk else Fk)
        else if pTop then insert eTop Fk else Fk) =
      ((if pRung then insert eRung else id)
        ((if pBot then insert eBot else id)
          ((if pTop then insert eTop else id) Fk))) := by
      cases pTop <;> cases pBot <;> cases pRung <;> rfl
    refine hhit ((cU, cV, hR), (pTop, pBot, pRung)) (mem_allTransitions _ _)
      (stateIdx (pTop || pRung) (pBot || pRung) pRung) _ (fun acc _ => ?_)
    rw [ladderDPStepOne_eq]
    dsimp only
    rw [ht]; dsimp only
    simp only [hok, ↓reduceIte]
    rw [hF3_eq]
    have hne : betterOptCover inst (acc (stateIdx (pTop || pRung) (pBot || pRung) pRung))
        (some ((if pRung then insert eRung else id)
          ((if pBot then insert eBot else id)
            ((if pTop then insert eTop else id) Fk)))) ≠ none := by
      intro hn; rw [(betterOptCover_spec inst (fun _ => True) (fun _ _ => trivial)
        (fun _ _ => trivial)).2] at hn; cases hn.2
    obtain ⟨G', hG'⟩ := Option.ne_none_iff_exists'.mp hne
    exact ⟨G', hG', ((betterOptCover_spec inst (fun _ => True) (fun _ _ => trivial)
      (fun _ _ => trivial)).1 G' hG').2.2 _ rfl⟩
  -- Analyze `ladderDPBranch`:
  have hbranch_spec : ∀ (endList : List (Sym2 (Fin inst.n))) (b0 blast : Bool),
      (∀ e ∈ endList, e ∈ endCandSet ∩ links) →
      (∀ F, ladderDPBranch inst c S u v hr hvlen endList b0 blast = some F →
        IsLocalCompCover inst c S F) ∧
      (∀ F', IsLocalCompCover inst c S F' →
        F' ∩ endCandSet = endList.toFinset →
        (eR0 ∈ F' ↔ b0 = true) → (eRl ∈ F' ↔ blast = true) →
        ∃ F, ladderDPBranch inst c S u v hr hvlen endList b0 blast = some F ∧
          coverCost inst F ≤ coverCost inst F') := by
    intro endList b0 blast hend_ok
    set F_end := endList.toFinset
    -- Induction over `ladderDPBranchGo`:
    have hgo_spec : ∀ (rem : ℕ) (k : ℕ) (hk : k < u.length) (hrem : u.length - 1 - k = rem)
        (tbl : Fin 8 → Option (Finset (Sym2 (Fin inst.n)))),
        (∀ cU cV hR Fk, tbl (stateIdx cU cV hR) = some Fk →
          IsPrefixValid F_end b0 blast k hk cU cV hR Fk) →
        let tFin := ladderDPBranchGo inst c S u v hr hvlen blast k hk tbl
        (∀ cU cV hR Ff, tFin (stateIdx cU cV hR) = some Ff →
          IsPrefixValid F_end b0 blast (u.length - 1) (by omega) cU cV hR Ff) ∧
        (∀ F' : Finset (Sym2 (Fin inst.n)), IsLocalCompCover inst c S F' →
          F' ∩ endCandSet = F_end → (eR0 ∈ F' ↔ b0 = true) → (eRl ∈ F' ↔ blast = true) →
          ∀ cU cV hR Fk, tbl (stateIdx cU cV hR) = some Fk →
            coverCost inst Fk ≤ coverCost inst (F' ∩ prefEdges k) →
            (cU = true ↔ ∃ e ∈ F' ∩ localPref k hk, u[k]'hk ∈ e) →
            (cV = true ↔ ∃ e ∈ F' ∩ localPref k hk, v[k]'(by omega) ∈ e) →
            (hR = true ↔ s(u[k]'hk, v[k]'(by omega)) ∈ F' ∩ localPref k hk) →
            ∃ cU' cV' Ff, tFin (stateIdx cU' cV' blast) = some Ff ∧
              coverCost inst Ff ≤ coverCost inst (F' ∩ prefEdges (u.length - 1)) ∧
              (cU' = true ∨ blast = true ∨ (∃ e ∈ F_end, ur ∈ e) ↔ ∃ e ∈ F', ur ∈ e) ∧
              (cV' = true ∨ blast = true ∨ (∃ e ∈ F_end, vr ∈ e) ↔ ∃ e ∈ F', vr ∈ e)) := by
      intro rem
      induction rem with
      | zero =>
        intro k hk hrem tbl htbl
        have hkeq : k = u.length - 1 := by omega
        subst hkeq
        have hnot : ¬ (u.length - 1 + 1 < u.length) := by omega
        have hgo_eq : ladderDPBranchGo inst c S u v hr hvlen blast (u.length - 1) hk tbl =
          tbl := by
          rw [ladderDPBranchGo_eq]; simp only [hnot, ↓reduceDIte]
        rw [hgo_eq]
        refine ⟨htbl, fun F' hF' hFeq hr0' hrl' cU cV hR Fk hFk hle hcU' hcV' hhR' => ?_⟩
        have hveq : v[u.length - 1]'(by omega) = vr := by unfold vr; simp only [hvlen]
        have hhR_blast : hR = blast := by
          have heRl_loc : eRl ∈ localPref (u.length - 1) hk := by
            obtain ⟨j, hj⟩ : ∃ j, u.length - 1 = j.succ := ⟨u.length - 2, by omega⟩
            have hloc_eq : ∀ (m : ℕ) (hm : m < u.length), m = j.succ →
                localPref m hm = stepEdges j (by omega) := by
              intro m hm h; subst h; rfl
            rw [hloc_eq _ hk hj]
            simp only [stepEdges, Finset.mem_insert, Finset.mem_singleton]
            right; right
            have hu_eq : u[j + 1]'(by omega) = ur := by unfold ur; simp only [hj]
            have hv_eq : v[j + 1]'(by omega) = vr := by unfold vr; simp only [hvlen, hj]
            rw [hu_eq, hv_eq]
          have h1 : hR = true ↔ eRl ∈ F' := by
            rw [hhR', Finset.mem_inter]
            have : s(u[u.length - 1]'hk, v[u.length - 1]'(by omega)) = eRl := by
              rw [hveq]
            rw [this]; exact ⟨fun h => h.1, fun h => ⟨h, heRl_loc⟩⟩
          rw [hrl'] at h1
          cases hR <;> cases blast <;> simp at h1 ⊢
        subst hhR_blast
        refine ⟨cU, cV, Fk, hFk, hle, ?_, ?_⟩
        · constructor
          · rintro (h | h | ⟨e, he, hur⟩)
            · obtain ⟨e, he, hur⟩ := hcU'.mp h; exact ⟨e, (Finset.mem_inter.mp he).1, hur⟩
            · exact ⟨eRl, hrl'.mpr h, by simp [eRl]⟩
            · exact ⟨e, (Finset.mem_inter.mp (hFeq.symm ▸ he)).1, hur⟩
          · rintro ⟨e, heF', hur⟩
            rcases hu_inc_all (u.length - 1) hk e (hall_in_pref (hF'.1 heF')) hur with
              hloc | ⟨hlt, _⟩ | ⟨_, hend⟩
            · exact Or.inl (hcU'.mpr ⟨e, Finset.mem_inter.mpr ⟨heF', hloc⟩, hur⟩)
            · omega
            · exact Or.inr (Or.inr ⟨e, hFeq ▸ Finset.mem_inter.mpr ⟨heF', hend⟩, hur⟩)
        · constructor
          · rintro (h | h | ⟨e, he, hvr⟩)
            · obtain ⟨e, he, hvr⟩ := hcV'.mp h
              exact ⟨e, (Finset.mem_inter.mp he).1, hveq ▸ hvr⟩
            · exact ⟨eRl, hrl'.mpr h, by simp [eRl]⟩
            · exact ⟨e, (Finset.mem_inter.mp (hFeq.symm ▸ he)).1, hvr⟩
          · rintro ⟨e, heF', hvr⟩
            rcases hv_inc_all (u.length - 1) hk e (hall_in_pref (hF'.1 heF')) (hveq.symm ▸ hvr) with
              hloc | ⟨hlt, _⟩ | ⟨_, hend⟩
            · exact Or.inl (hcV'.mpr ⟨e, Finset.mem_inter.mpr ⟨heF', hloc⟩, hveq.symm ▸ hvr⟩)
            · omega
            · exact Or.inr (Or.inr ⟨e, hFeq ▸ Finset.mem_inter.mpr ⟨heF', hend⟩, hvr⟩)
      | succ rem ih =>
        intro k hk hrem tbl htbl
        have hlt : k + 1 < u.length := by omega
        have hgo_eq : ladderDPBranchGo inst c S u v hr hvlen blast k hk tbl =
            ladderDPBranchGo inst c S u v hr hvlen blast (k + 1) hlt
              (ladderDPStep inst c S u v hr hvlen blast k hlt tbl) := by
          conv_lhs => rw [ladderDPBranchGo_eq]
          simp only [hlt, ↓reduceDIte]
        rw [hgo_eq]
        obtain ⟨hstep_val, hstep_opt⟩ := hstep_spec F_end b0 blast k hlt tbl htbl
        obtain ⟨hfin_val, hfin_opt⟩ := ih (k + 1) hlt (by omega) _ hstep_val
        refine ⟨hfin_val, fun F' hF' hFeq hr0' hrl' cU cV hR Fk hFk hle hcU' hcV' hhR' => ?_⟩
        set eTop := s(u[k]'(by omega), u[k + 1]'hlt)
        set eBot := s(v[k]'(by omega), v[k + 1]'(by omega))
        set eRung := s(u[k + 1]'hlt, v[k + 1]'(by omega))
        let pTop := decide (eTop ∈ F')
        let pBot := decide (eBot ∈ F')
        let pRung := decide (eRung ∈ F')
        have hne_TB : eTop ≠ eBot := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact hne_uv _ _ _ _ h1
        have hne_TR : eTop ≠ eRung := by
          rw [ne_eq, Sym2.eq_iff]
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact hne_uv _ _ _ _ h2
          · exact hne_uv _ _ _ _ h1
        have hne_BR : eBot ≠ eRung := by
          rw [ne_eq, Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hne_uv _ _ _ _ h1.symm
          · exact hne_uv _ _ _ _ h2.symm
        have hstep_call := hstep_opt cU cV hR Fk pTop pBot pRung hFk
          (fun h => hF'.1 (of_decide_eq_true h))
          (fun h => hF'.1 (of_decide_eq_true h))
          (fun h => hF'.1 (of_decide_eq_true h))
          (fun hkl => by
            have heRl_eq : eRung = eRl := by
              unfold eRl ur vr; dsimp only [eRung]; congr 1; · congr 1
              · congr 1; omega
            rw [show pRung = decide (eRung ∈ F') from rfl, heRl_eq]
            cases hb : blast <;> simp [hrl', hb])
          (fun hd hn => by
            obtain ⟨e, heF', hue⟩ := hF'.2.1 (u[k]'hk)
              ((hmem _).mpr (List.mem_append_left _ (List.getElem_mem _))) hd hn
            rcases hu_inc_all k hk e (hall_in_pref (hF'.1 heF')) hue with hloc | ⟨_, rfl⟩ | ⟨hkl, _⟩
            · exact Or.inl (hcU'.mpr ⟨e, Finset.mem_inter.mpr ⟨heF', hloc⟩, hue⟩)
            · exact Or.inr (decide_eq_true heF')
            · omega)
          (fun hd hn => by
            obtain ⟨e, heF', hve⟩ := hF'.2.1 (v[k]'(by omega))
              ((hmem _).mpr (List.mem_append_right _ (List.getElem_mem _))) hd hn
            rcases hv_inc_all k hk e (hall_in_pref (hF'.1 heF')) hve with hloc | ⟨_, rfl⟩ | ⟨hkl, _⟩
            · exact Or.inl (hcV'.mpr ⟨e, Finset.mem_inter.mpr ⟨heF', hloc⟩, hve⟩)
            · exact Or.inr (decide_eq_true heF')
            · omega)
          (by
            have hsq_k := hF'.2.2 _ _ _ _ (hsq k hlt (by omega))
              ((hmem _).mpr (List.mem_append_left _ (List.getElem_mem _)))
              ((hmem _).mpr (List.mem_append_right _ (List.getElem_mem _)))
              ((hmem _).mpr (List.mem_append_right _ (List.getElem_mem _)))
              ((hmem _).mpr (List.mem_append_left _ (List.getElem_mem _)))
            rcases hsq_k with h1 | h2 | h3 | h4
            · refine Or.inl (hhR'.mpr (Finset.mem_inter.mpr ⟨h1, ?_⟩))
              cases k with
              | zero => exact Finset.mem_union_right _ (by simp [eR0, u0, v0])
              | succ j => simp [localPref, stepEdges]
            · exact Or.inr (Or.inr (Or.inl (decide_eq_true h2)))
            · exact Or.inr (Or.inr (Or.inr (decide_eq_true (by rwa [Sym2.eq_swap] at h3))))
            · exact Or.inr (Or.inl (decide_eq_true (by rwa [Sym2.eq_swap] at h4))))
        obtain ⟨Fk1, hFk1, hFk1_le⟩ := hstep_call
        have hcost_step : coverCost inst
            ((if pRung then insert eRung else id)
              ((if pBot then insert eBot else id)
                ((if pTop then insert eTop else id) Fk))) ≤
            coverCost inst (F' ∩ prefEdges (k + 1)) := by
          have hpref_next : prefEdges (k + 1) = prefEdges k ∪ stepEdges k hlt := by
            simp only [prefEdges, Finset.range_add_one, Finset.biUnion_insert, hlt, ↓reduceDIte]
            rw [Finset.union_comm (stepEdges k hlt), ← Finset.union_assoc]
          have hF'_split : F' ∩ prefEdges (k + 1) =
              (F' ∩ prefEdges k) ∪ (F' ∩ stepEdges k hlt) := by
            rw [hpref_next, Finset.inter_union_distrib_left]
          have hdisj_F' : Disjoint (F' ∩ prefEdges k) (F' ∩ stepEdges k hlt) :=
            (hstep_disj k hlt).mono Finset.inter_subset_right Finset.inter_subset_right
          have hFk_not : eTop ∉ Fk ∧ eBot ∉ Fk ∧ eRung ∉ Fk := by
            have hFk_sub := (htbl cU cV hR Fk hFk).1
            exact ⟨fun h => Finset.disjoint_right.mp (hstep_disj k hlt) (by simp [stepEdges, eTop])
                (Finset.mem_inter.mp (hFk_sub h)).1,
              fun h => Finset.disjoint_right.mp (hstep_disj k hlt) (by simp [stepEdges, eBot])
                (Finset.mem_inter.mp (hFk_sub h)).1,
              fun h => Finset.disjoint_right.mp (hstep_disj k hlt) (by simp [stepEdges, eRung])
                (Finset.mem_inter.mp (hFk_sub h)).1⟩
          have hstep_eq : F' ∩ stepEdges k hlt =
              ((if pRung then insert eRung else id)
                ((if pBot then insert eBot else id)
                  ((if pTop then insert eTop else id) ∅))) := by
            have hins : ∀ (e : Sym2 (Fin inst.n)) (s : Finset (Sym2 (Fin inst.n))) x,
                x ∈ (if decide (e ∈ F') then insert e else id) s ↔ (x ∈ F' ∧ x = e) ∨ x ∈ s := by
              intro e s x; by_cases h : e ∈ F'
              · simp only [h, decide_true, ↓reduceIte, Finset.mem_insert]
                exact ⟨fun h1 => h1.elim (fun heq => Or.inl ⟨heq ▸ h, heq⟩) Or.inr,
                  fun h1 => h1.elim (fun ⟨_, heq⟩ => Or.inl heq) Or.inr⟩
              · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, id_eq]
                exact ⟨Or.inr, fun h1 => h1.elim (fun ⟨hx, heq⟩ => absurd (heq ▸ hx) h) id⟩
            ext x
            simp only [Finset.mem_inter, stepEdges, Finset.mem_insert, Finset.mem_singleton,
              pRung, pBot, pTop, hins, Finset.notMem_empty, or_false]
            constructor
            · rintro ⟨hxF, rfl | rfl | rfl⟩
              · exact Or.inr (Or.inr ⟨hxF, rfl⟩)
              · exact Or.inr (Or.inl ⟨hxF, rfl⟩)
              · exact Or.inl ⟨hxF, rfl⟩
            · rintro (⟨hxF, rfl⟩ | ⟨hxF, rfl⟩ | ⟨hxF, rfl⟩)
              · exact ⟨hxF, Or.inr (Or.inr rfl)⟩
              · exact ⟨hxF, Or.inr (Or.inl rfl)⟩
              · exact ⟨hxF, Or.inl rfl⟩
          simp only [coverCost_eq_sum] at hle ⊢
          rw [hF'_split, Finset.sum_union hdisj_F', hstep_eq]
          cases pTop <;> cases pBot <;> cases pRung <;>
            simp [hFk_not.1, hFk_not.2.1, hFk_not.2.2, hne_TB.symm, hne_TR.symm, hne_BR.symm] <;>
            omega
        refine hfin_opt F' hF' hFeq hr0' hrl' (pTop || pRung) (pBot || pRung) pRung Fk1 hFk1
          (hFk1_le.trans hcost_step) ?_ ?_ ?_
        · simp only [localPref, stepEdges, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton]
          constructor
          · intro h; rcases Bool.or_eq_true_iff.mp h with h1 | h2
            · exact ⟨eTop, ⟨of_decide_eq_true h1, Or.inl rfl⟩, by simp [eTop]⟩
            · exact ⟨eRung, ⟨of_decide_eq_true h2, Or.inr (Or.inr rfl)⟩, by simp [eRung]⟩
          · rintro ⟨e, ⟨heF', rfl | rfl | rfl⟩, hue⟩
            · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true heF'))
            · rw [Sym2.mem_iff] at hue
              rcases hue with h | h <;> exact absurd h (hne_uv _ _ _ _)
            · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true heF'))
        · simp only [localPref, stepEdges, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton]
          constructor
          · intro h; rcases Bool.or_eq_true_iff.mp h with h1 | h2
            · exact ⟨eBot, ⟨of_decide_eq_true h1, Or.inr (Or.inl rfl)⟩, by simp [eBot]⟩
            · exact ⟨eRung, ⟨of_decide_eq_true h2, Or.inr (Or.inr rfl)⟩, by simp [eRung]⟩
          · rintro ⟨e, ⟨heF', rfl | rfl | rfl⟩, hve⟩
            · rw [Sym2.mem_iff] at hve
              rcases hve with h | h <;> exact absurd h.symm (hne_uv _ _ _ _)
            · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true heF'))
            · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true heF'))
        · simp only [localPref, stepEdges, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton,
            pRung, decide_eq_true_eq]
          exact ⟨fun h => ⟨h, Or.inr (Or.inr rfl)⟩, fun h => h.1⟩
    -- Combine `hgo_spec` with `closeOk` and the final fold inside `ladderDPBranch`:
    set F_init := if b0 then insert eR0 F_end else F_end
    set F_close := if blast then insert eRl F_init else F_init
    set ends4 := [u0, v0, ur, vr]
    set closeOk := ends4.all fun a => ends4.all fun b => ends4.all fun c' => ends4.all fun d =>
      if decide (a ≠ b ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d ∧ c' ≠ d ∧
          inst.graph.Adj a b ∧ inst.graph.Adj b c' ∧
          inst.graph.Adj c' d ∧ inst.graph.Adj d a) then
        decide (s(a, b) ∈ F_close ∨ s(b, c') ∈ F_close ∨ s(c', d) ∈ F_close ∨ s(d, a) ∈ F_close)
      else true
    set covU0 := b0 || endList.any (fun e => decide (u0 ∈ e))
    set covV0 := b0 || endList.any (fun e => decide (v0 ∈ e))
    set endCovU := blast || endList.any (fun e => decide (ur ∈ e))
    set endCovV := blast || endList.any (fun e => decide (vr ∈ e))
    set t0 : Fin 8 → Option (Finset (Sym2 (Fin inst.n))) :=
      fun s => if s = stateIdx covU0 covV0 b0 then some F_init else none
    set tFin := ladderDPBranchGo inst c S u v hr hvlen blast 0 (by omega) t0
    set needUr := decide (inst.graph.degree ur = 3 ∧ ur ∉ S)
    set needVr := decide (inst.graph.degree vr = 3 ∧ vr ∉ S)
    have hbr_def : ladderDPBranch inst c S u v hr hvlen endList b0 blast =
        if (b0 && !decide (eR0 ∈ links)) || (blast && !decide (eRl ∈ links)) then none
        else if !closeOk then none
        else allBools2.foldl
          (ladderDPFinalStep inst needUr needVr endCovU endCovV blast tFin) none := rfl
    rw [hbr_def]
    by_cases hbad : ((b0 && !decide (eR0 ∈ links)) || (blast && !decide (eRl ∈ links))) = true
    · simp only [hbad, ↓reduceIte]
      refine ⟨fun _ h => (by cases h), fun F' hF' _ hr0' hrl' => ?_⟩
      exfalso
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hbad
      rcases hbad with ⟨rfl, hnot⟩ | ⟨rfl, hnot⟩
      · exact hnot (hF'.1 (hr0'.mpr rfl))
      · exact hnot (hF'.1 (hrl'.mpr rfl))
    · have hbadf : ((b0 && !decide (eR0 ∈ links)) || (blast && !decide (eRl ∈ links))) = false :=
        Bool.eq_false_iff.mpr hbad
      simp only [hbadf, Bool.false_eq_true, ↓reduceIte]
      have hb0_link : b0 = true → eR0 ∈ links := by
        intro hb0; by_contra hn
        have : ((b0 && !decide (eR0 ∈ links)) || (blast && !decide (eRl ∈ links))) = true := by
          simp [hb0, hn]
        rw [hbadf] at this; cases this
      have hbl_link : blast = true → eRl ∈ links := by
        intro hbl; by_contra hn
        have : ((b0 && !decide (eR0 ∈ links)) || (blast && !decide (eRl ∈ links))) = true := by
          simp [hbl, hn]
        rw [hbadf] at this; cases this
      have hclose_iff : closeOk = true ↔
          ∀ a b c' d, a ∈ ends4 → b ∈ ends4 → c' ∈ ends4 → d ∈ ends4 →
            IsSquare inst.graph a b c' d →
            s(a, b) ∈ F_close ∨ s(b, c') ∈ F_close ∨ s(c', d) ∈ F_close ∨ s(d, a) ∈ F_close := by
        have hsq_eq : ∀ a b c' d : Fin inst.n,
            (a ≠ b ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d ∧ c' ≠ d ∧
              inst.graph.Adj a b ∧ inst.graph.Adj b c' ∧
              inst.graph.Adj c' d ∧ inst.graph.Adj d a) ↔ IsSquare inst.graph a b c' d := by
          intro a b c' d; simp only [isSquare_iff]
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
              ⟨⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩, h7, h8, h9, h10⟩,
            fun ⟨⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩, h7, h8, h9, h10⟩ =>
              ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩
        simp only [closeOk, List.all_eq_true]
        constructor
        · intro h a b c' d ha hb hc' hd hsqQ
          have h1 := h a ha b hb c' hc' d hd
          simp only [decide_eq_true ((hsq_eq a b c' d).mpr hsqQ), ↓reduceIte] at h1
          exact of_decide_eq_true h1
        · intro h a ha b hb c' hc' d hd
          split_ifs with hs
          · exact decide_eq_true (h a b c' d ha hb hc' hd
              ((hsq_eq a b c' d).mp (of_decide_eq_true hs)))
          · rfl
      by_cases hcl : closeOk = true
      · simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hr0_not_end : eR0 ∉ endCandSet := by
          simp only [endCandSet, ladderEndCandidates_eq, List.mem_toFinset, List.mem_cons,
            List.not_mem_nil, or_false, not_or]
          have hvf : v[v.length - 1]'(by omega) = v[u.length - 1]'(by omega) := by
            congr 1; omega
          rw [hvf]
          dsimp only [eR0, u0, v0]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Sym2.eq_iff] <;>
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
            first
            | exact hne_uv _ _ _ _ h1
            | exact hne_uv _ _ _ _ h2.symm
            | (have := (List.Nodup.getElem_inj_iff hnd_v).mp h2; omega)
            | (have := (List.Nodup.getElem_inj_iff hnd_u).mp h1; omega)
        have ht0_val : ∀ cU cV hR Fk, t0 (stateIdx cU cV hR) = some Fk →
            IsPrefixValid F_end b0 blast 0 (by omega) cU cV hR Fk := by
          intro cU cV hR Fk hFk
          dsimp only [t0] at hFk
          split_ifs at hFk with heq
          obtain ⟨hcU, hcV, hhR⟩ := stateIdx_inj heq
          rw [hcU, hcV, hhR]
          have heqF : Fk = F_init := (Option.some.inj hFk).symm
          subst heqF
          refine ⟨?_, ?_, ?_, fun h => by omega, fun i hi => by omega, ?_, ?_, ?_⟩
          · intro e he; dsimp only [F_init] at he
            by_cases hb0 : b0 = true
            · simp only [hb0, ↓reduceIte, Finset.mem_insert] at he
              rcases he with rfl | he
              · exact Finset.mem_inter.mpr
                  ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)), hb0_link hb0⟩
              · have := hend_ok e (List.mem_toFinset.mp he)
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp this).1),
                   (Finset.mem_inter.mp this).2⟩
            · simp only [Bool.eq_false_iff.mpr hb0, Bool.false_eq_true, ↓reduceIte] at he
              have := hend_ok e (List.mem_toFinset.mp he)
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp this).1),
                 (Finset.mem_inter.mp this).2⟩
          · ext e; rw [Finset.mem_inter]; dsimp only [F_init]
            cases b0 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, and_iff_left_iff_imp]
              exact fun he => (Finset.mem_inter.mp (hend_ok e (List.mem_toFinset.mp he))).1
            | true =>
              simp only [↓reduceIte, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | h, hend⟩
                · exact absurd hend hr0_not_end
                · exact h
              · exact fun he => ⟨Or.inr he,
                  (Finset.mem_inter.mp (hend_ok e (List.mem_toFinset.mp he))).1⟩
          · dsimp only [F_init]
            cases b0 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
              exact fun hm => hr0_not_end
                (Finset.mem_inter.mp (hend_ok eR0 (List.mem_toFinset.mp hm))).1
            | true => simp
          · intro h; rcases Bool.or_eq_true_iff.mp h with h1 | h2
            · exact ⟨eR0, by simp [F_init, h1], by simp [eR0, u0]⟩
            · obtain ⟨e, he, hue⟩ := List.any_eq_true.mp h2
              exact ⟨e, by dsimp only [F_init]; split_ifs <;>
                [exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr he);
                 exact List.mem_toFinset.mpr he], of_decide_eq_true hue⟩
          · intro h; rcases Bool.or_eq_true_iff.mp h with h1 | h2
            · exact ⟨eR0, by simp [F_init, h1], by simp [eR0, v0]⟩
            · obtain ⟨e, he, hve⟩ := List.any_eq_true.mp h2
              exact ⟨e, by dsimp only [F_init]; split_ifs <;>
                [exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr he);
                 exact List.mem_toFinset.mpr he], of_decide_eq_true hve⟩
          · intro h; simp [F_init, h, eR0, u0, v0]
        obtain ⟨hfin_val, hfin_opt⟩ := hgo_spec (u.length - 1) 0 (by omega) (by omega) t0 ht0_val
        -- Every accepted final state yields a valid `IsLocalCompCover inst c S`:
        have hfinal_ok : ∀ st ∈ allBools2, ∀ F,
            (if (!needUr || st.1 || endCovU) && (!needVr || st.2 || endCovV) then
              tFin (stateIdx st.1 st.2 blast) else none) = some F →
            IsLocalCompCover inst c S F := by
          intro ⟨cU, cV⟩ _ F hF
          split_ifs at hF with hok
          obtain ⟨hsub, hend_eq, hr0_iff, hrl_iff, hprev, hcU, hcV, _⟩ :=
            hfin_val cU cV blast F hF
          have hrl_f := hrl_iff rfl
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
          refine ⟨fun e he => (Finset.mem_inter.mp (hsub he)).2, fun x hx hd hnS => ?_,
            fun a b c' d hsqQ ha hb hc' hd' => ?_⟩
          · rcases List.mem_append.mp ((hmem x).mp hx) with hxu | hxv
            · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxu
              by_cases hlt : i < u.length - 1
              · exact (hprev i hlt).1 hd hnS
              · have hieq : i = u.length - 1 := by omega
                subst hieq
                have hor : cU = true ∨ endCovU = true := by
                  rcases hok.1 with (h1 | h2) | h3
                  · have h1' : decide (inst.graph.degree (u[u.length - 1]'(by omega)) = 3 ∧
                        u[u.length - 1]'(by omega) ∉ S) = false := h1
                    exact absurd (decide_eq_true (And.intro hd hnS)) (by rw [h1']; decide)
                  · exact Or.inl h2
                  · exact Or.inr h3
                rcases hor with hc | he
                · exact hcU hc
                · rcases Bool.or_eq_true_iff.mp he with hbl | hany
                  · exact ⟨eRl, hrl_f.mpr hbl, by simp [eRl, ur]⟩
                  · obtain ⟨e, heL, hme⟩ := List.any_eq_true.mp hany
                    have heF : e ∈ F := (Finset.mem_inter.mp (by
                      rw [hend_eq]; exact List.mem_toFinset.mpr heL)).1
                    exact ⟨e, heF, of_decide_eq_true hme⟩
            · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxv
              by_cases hlt : i < u.length - 1
              · exact (hprev i hlt).2.1 hd hnS
              · have hieq : i = u.length - 1 := by omega
                subst hieq
                have hveq : v[u.length - 1]'(by omega) = vr := by unfold vr; simp only [hvlen]
                have hor : cV = true ∨ endCovV = true := by
                  rcases hok.2 with (h1 | h2) | h3
                  · have h1' : decide (inst.graph.degree vr = 3 ∧ vr ∉ S) = false := h1
                    exact absurd (decide_eq_true (And.intro (hveq ▸ hd) (hveq ▸ hnS)))
                      (by rw [h1']; decide)
                  · exact Or.inl h2
                  · exact Or.inr h3
                rcases hor with hc | he
                · exact hcV hc
                · rcases Bool.or_eq_true_iff.mp he with hbl | hany
                  · exact ⟨eRl, hrl_f.mpr hbl, by simp [eRl, hveq]⟩
                  · obtain ⟨e, heL, hme⟩ := List.any_eq_true.mp hany
                    have heF : e ∈ F := (Finset.mem_inter.mp (by
                      rw [hend_eq]; exact List.mem_toFinset.mpr heL)).1
                    exact ⟨e, heF, hveq ▸ of_decide_eq_true hme⟩
          · rcases hstruct.2 a b c' d hsqQ ha hb hc' hd' with
              ⟨i, hi, hvi, hedge_eq⟩ | hclose_eq
            · have hcov_i := (hprev i (by omega)).2.2
              have hmem_e : ∀ e, e ∈ ({s(u[i]'(by omega), v[i]'(by omega)),
                  s(v[i]'(by omega), v[i + 1]'hvi),
                  s(v[i + 1]'hvi, u[i + 1]'hi),
                  s(u[i + 1]'hi, u[i]'(by omega))} : Finset _) →
                  e ∈ F → s(a, b) ∈ F ∨ s(b, c') ∈ F ∨ s(c', d) ∈ F ∨ s(d, a) ∈ F := by
                intro e he heF
                rw [← hedge_eq] at he
                simp only [Finset.mem_insert, Finset.mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl
                · exact Or.inl heF
                · exact Or.inr (Or.inl heF)
                · exact Or.inr (Or.inr (Or.inl heF))
                · exact Or.inr (Or.inr (Or.inr heF))
              rcases hcov_i with h | h | h | h
              · exact hmem_e _ (by simp) h
              · exact hmem_e _ (by simp) h
              · exact hmem_e _ (by simp) h
              · exact hmem_e _ (by simp) h
            · have hsub_cl : F_close ⊆ F := by
                intro e he; dsimp only [F_close, F_init] at he
                have hend_sub : F_end ⊆ F := fun x hx =>
                  (Finset.mem_inter.mp (hend_eq.symm ▸ hx)).1
                cases hb0 : b0 <;> cases hbl : blast <;>
                  simp only [hb0, hbl, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert] at he
                · exact hend_sub he
                · rcases he with rfl | h <;> [exact hrl_f.mpr hbl; exact hend_sub h]
                · rcases he with rfl | h <;> [exact hr0_iff.mpr hb0; exact hend_sub h]
                · rcases he with rfl | rfl | h
                  · exact hrl_f.mpr hbl
                  · exact hr0_iff.mpr hb0
                  · exact hend_sub h
              have hmem4 : ∀ z, z ∈ ({a, b, c', d} : Finset (Fin inst.n)) → z ∈ ends4 := by
                intro z hz; rw [hclose_eq] at hz
                simpa [ends4, u0, v0, ur, vr] using hz
              rcases (hclose_iff.mp hcl) a b c' d (hmem4 a (by simp)) (hmem4 b (by simp))
                (hmem4 c' (by simp)) (hmem4 d (by simp)) hsqQ with h | h | h | h
              · exact Or.inl (hsub_cl h)
              · exact Or.inr (Or.inl (hsub_cl h))
              · exact Or.inr (Or.inr (Or.inl (hsub_cl h)))
              · exact Or.inr (Or.inr (Or.inr (hsub_cl h)))
        have hfold_eq : allBools2.foldl
            (ladderDPFinalStep inst needUr needVr endCovU endCovV blast tFin) none =
            allBools2.foldl (fun acc st => betterOptCover inst acc
              (if (!needUr || st.1 || endCovU) && (!needVr || st.2 || endCovV) then
                tFin (stateIdx st.1 st.2 blast) else none)) none := by
          congr 1; funext acc st; rw [ladderDPFinalStep_eq]
          by_cases h : ((!needUr || st.1 || endCovU) && (!needVr || st.2 || endCovV)) = true
          · simp only [h, ↓reduceIte]
          · have hf := Bool.eq_false_iff.mpr h
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            cases acc with
            | none =>
              exact ((betterOptCover_spec inst (fun _ => True) (fun _ _ => trivial)
                (fun _ _ => trivial)).2.mpr ⟨rfl, rfl⟩).symm
            | some F =>
              have hne : betterOptCover inst (some F) none ≠ none := by
                intro hn; rw [(betterOptCover_spec inst (fun _ => True) (fun _ _ => trivial)
                  (fun _ _ => trivial)).2] at hn; cases hn.1
              obtain ⟨G, hG⟩ := Option.ne_none_iff_exists'.mp hne
              have hGF := ((betterOptCover_spec inst (fun X => X = F)
                (fun _ h => (Option.some.inj h).symm) (fun _ h => by cases h)).1 G hG).1
              rw [hG, hGF]
        rw [hfold_eq]
        obtain ⟨hres_val, hres_hit⟩ := foldl_betterOpt_spec inst (IsLocalCompCover inst c S) _
          allBools2 hfinal_ok
        refine ⟨hres_val, fun F' hF' hFeq hr0' hrl' => ?_⟩
        have hF'_init_eq : F' ∩ prefEdges 0 = F_init := by
          ext e; simp only [prefEdges, Finset.range_zero, Finset.biUnion_empty, Finset.union_empty,
            Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
          dsimp only [F_init]
          cases hb0 : b0 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ← hFeq, Finset.mem_inter]
            constructor
            · rintro ⟨he, h1 | rfl⟩
              · exact ⟨he, h1⟩
              · exact absurd (hr0'.mp he) (by simp [hb0])
            · rintro ⟨he, h1⟩; exact ⟨he, Or.inl h1⟩
          | true =>
            simp only [↓reduceIte, Finset.mem_insert, ← hFeq, Finset.mem_inter]
            constructor
            · rintro ⟨he, h1 | rfl⟩
              · exact Or.inr ⟨he, h1⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨he, h1⟩)
              · exact ⟨hr0'.mpr hb0, Or.inr rfl⟩
              · exact ⟨he, Or.inl h1⟩
        have hF'_loc0 : F' ∩ localPref 0 (by omega) = F_init := by
          simpa [prefEdges, localPref] using hF'_init_eq
        obtain ⟨cU', cV', Ff, hFf, hFf_le, hU_iff, hV_iff⟩ :=
          hfin_opt F' hF' hFeq hr0' hrl' covU0 covV0 b0 F_init (by simp [t0])
            (by rw [hF'_init_eq])
            (by
              rw [hF'_loc0]; dsimp only [covU0, F_init]
              cases hb0 : b0 <;> simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true,
                ↓reduceIte, List.any_eq_true, decide_eq_true_eq, true_iff, Finset.mem_insert]
              · exact ⟨fun ⟨e, he, hu⟩ => ⟨e, List.mem_toFinset.mpr he, hu⟩,
                  fun ⟨e, he, hu⟩ => ⟨e, List.mem_toFinset.mp he, hu⟩⟩
              · exact ⟨eR0, Or.inl rfl, by simp [eR0, u0]⟩)
            (by
              rw [hF'_loc0]; dsimp only [covV0, F_init]
              cases hb0 : b0 <;> simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true,
                ↓reduceIte, List.any_eq_true, decide_eq_true_eq, true_iff, Finset.mem_insert]
              · exact ⟨fun ⟨e, he, hv⟩ => ⟨e, List.mem_toFinset.mpr he, hv⟩,
                  fun ⟨e, he, hv⟩ => ⟨e, List.mem_toFinset.mp he, hv⟩⟩
              · exact ⟨eR0, Or.inl rfl, by simp [eR0, v0]⟩)
            (by
              rw [hF'_loc0]; dsimp only [F_init]
              cases hb0 : b0 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
                exact fun hm => hr0_not_end
                  (Finset.mem_inter.mp (hend_ok _ (List.mem_toFinset.mp hm))).1
              | true => simp [eR0, u0, v0])
        have hok_fin : ((!needUr || cU' || endCovU) && (!needVr || cV' || endCovV)) = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          constructor
          · by_cases hd : inst.graph.degree ur = 3 ∧ ur ∉ S
            · have hex := hF'.2.1 ur ((hmem _).mpr (List.mem_append_left _ (List.getElem_mem _)))
                hd.1 hd.2
              rcases hU_iff.mpr hex with h1 | h2 | ⟨e, he, hur⟩
              · exact Or.inl (Or.inr h1)
              · exact Or.inr (by simp [endCovU, h2])
              · exact Or.inr (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
                  ⟨e, List.mem_toFinset.mp he, decide_eq_true hur⟩)))
            · exact Or.inl (Or.inl (decide_eq_false hd))
          · by_cases hd : inst.graph.degree vr = 3 ∧ vr ∉ S
            · have hex := hF'.2.1 vr ((hmem _).mpr (List.mem_append_right _ (List.getElem_mem _)))
                hd.1 hd.2
              rcases hV_iff.mpr hex with h1 | h2 | ⟨e, he, hvr⟩
              · exact Or.inl (Or.inr h1)
              · exact Or.inr (by simp [endCovV, h2])
              · exact Or.inr (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
                  ⟨e, List.mem_toFinset.mp he, decide_eq_true hvr⟩)))
            · exact Or.inl (Or.inl (decide_eq_false hd))
        obtain ⟨F, hF, hFle⟩ := hres_hit (cU', cV') (mem_allBools2 cU' cV') Ff
          (by simp only [hok_fin, ↓reduceIte]; exact hFf)
        have hF'_eq : F' ∩ prefEdges (u.length - 1) = F' :=
          Finset.inter_eq_left.mpr (hF'.1.trans hall_in_pref)
        rw [hF'_eq] at hFf_le
        exact ⟨F, hF, hFle.trans hFf_le⟩
      · have hclf : closeOk = false := Bool.eq_false_iff.mpr hcl
        simp only [hclf, Bool.not_false, ↓reduceIte]
        refine ⟨fun _ h => (by cases h), fun F' hF' hFeq hr0' hrl' => ?_⟩
        exfalso; apply hcl; rw [hclose_iff]
        intro a b c' d ha hb hc' hd hsqQ
        have hmem_v : ∀ z ∈ ends4, z ∈ verts := fun z hz => (hmem z).mpr (by
          simp only [ends4, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl <;>
            [exact List.mem_append_left _ (List.getElem_mem _);
             exact List.mem_append_right _ (List.getElem_mem _);
             exact List.mem_append_left _ (List.getElem_mem _);
             exact List.mem_append_right _ (List.getElem_mem _)])
        have hin_close : ∀ x y, x ∈ ends4 → y ∈ ends4 → s(x, y) ∈ F' → s(x, y) ∈ F_close := by
          intro x y hx hy hxy
          have hxy_adj : inst.graph.Adj x y :=
            inst.links_subset_edges _ (Finset.mem_filter.mp (hF'.1 hxy)).1
          simp only [ends4, List.mem_cons, List.not_mem_nil, or_false] at hx hy
          have hcase : s(x, y) = eR0 ∨ s(x, y) = eRl ∨ s(x, y) ∈ endCandSet := by
            rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
              first
              | exact absurd hxy_adj (inst.graph.loopless.irrefl _)
              | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
              | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
              | exact Or.inr (Or.inr (by simp [endCandSet, ladderEndCandidates_eq, u0, v0, ur, vr]))
          dsimp only [F_close, F_init]
          rcases hcase with h1 | h2 | h3
          · rw [h1] at hxy ⊢; have hb0t := hr0'.mp hxy
            cases blast <;> simp [hb0t]
          · rw [h2] at hxy ⊢; have hblt := hrl'.mp hxy; simp [hblt]
          · have hm : s(x, y) ∈ F_end := hFeq ▸ Finset.mem_inter.mpr ⟨hxy, h3⟩
            cases b0 <;> cases blast <;> simp [hm]
        rcases hF'.2.2 a b c' d hsqQ (hmem_v a ha) (hmem_v b hb) (hmem_v c' hc') (hmem_v d hd) with
          h | h | h | h
        · exact Or.inl (hin_close a b ha hb h)
        · exact Or.inr (Or.inl (hin_close b c' hb hc' h))
        · exact Or.inr (Or.inr (Or.inl (hin_close c' d hc' hd h)))
        · exact Or.inr (Or.inr (Or.inr (hin_close d a hd ha h)))
  -- Outer fold over all branches `(endList, b0, blast)`:
  simp only [optLocalCoverLadder_eq]
  set branches := (ladderEndLinkSubsets inst c u v hr hvlen).flatMap fun endList =>
    allBools2.map fun p => (endList, p.1, p.2)
  have hbr_ok : ∀ br ∈ branches, ∀ F,
      ladderDPBranch inst c S u v hr hvlen br.1 br.2.1 br.2.2 = some F →
      IsLocalCompCover inst c S F := by
    intro ⟨endList, b0, blast⟩ hbr F hF
    simp only [branches, ladderEndLinkSubsets_eq, List.mem_flatMap, List.mem_map,
      Prod.mk.injEq] at hbr
    obtain ⟨eL, heL_sub, ⟨p1, p2⟩, _, rfl, rfl, rfl⟩ := hbr
    refine (hbranch_spec eL p1 p2 fun e he => ?_).1 F hF
    have hmem_f := (List.mem_sublists.mp heL_sub).subset he
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hmem_f
    exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h1, of_decide_eq_true h2⟩
  obtain ⟨hval, hhit⟩ := foldl_betterOpt_spec inst (IsLocalCompCover inst c S)
    (fun br => ladderDPBranch inst c S u v hr hvlen br.1 br.2.1 br.2.2) branches hbr_ok
  have hex_branch : ∀ F', IsLocalCompCover inst c S F' →
      ∃ F, branches.foldl (fun acc br =>
        betterOptCover inst acc (ladderDPBranch inst c S u v hr hvlen br.1 br.2.1 br.2.2)) none =
          some F ∧ coverCost inst F ≤ coverCost inst F' := by
    intro F' hF'
    let candLinks := (ladderEndCandidates u v hr hvlen).filter fun e => decide (e ∈ links)
    let endList := candLinks.filter fun e => decide (e ∈ F')
    have hend_sub : endList ∈ ladderEndLinkSubsets inst c u v hr hvlen :=
      List.mem_sublists.mpr List.filter_sublist
    have hend_ok : ∀ e ∈ endList, e ∈ endCandSet ∩ links := fun e he => by
      have h1 := List.mem_filter.mp (List.mem_filter.mp he).1
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h1.1, of_decide_eq_true h1.2⟩
    have hend_eq : F' ∩ endCandSet = endList.toFinset := by
      ext e; simp only [endList, candLinks, endCandSet, Finset.mem_inter, List.mem_toFinset,
        List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨heF', heC⟩ => ⟨⟨heC, hF'.1 heF'⟩, heF'⟩, fun ⟨⟨heC, _⟩, heF'⟩ => ⟨heF', heC⟩⟩
    let b0 := decide (eR0 ∈ F'); let blast := decide (eRl ∈ F')
    obtain ⟨F0, hF0, hF0_le⟩ := (hbranch_spec endList b0 blast hend_ok).2 F' hF' hend_eq
      (by simp [b0]) (by simp [blast])
    have hbr_mem : (endList, b0, blast) ∈ branches :=
      List.mem_flatMap.mpr ⟨endList, hend_sub,
        List.mem_map.mpr ⟨(b0, blast), mem_allBools2 b0 blast, rfl⟩⟩
    obtain ⟨F, hF, hFle⟩ := hhit (endList, b0, blast) hbr_mem F0 hF0
    exact ⟨F, hF, hFle.trans hF0_le⟩
  constructor
  · constructor
    · intro hnone ⟨F', hF'⟩
      obtain ⟨F, hF, _⟩ := hex_branch F' hF'
      rw [hnone] at hF; cases hF
    · intro hno
      cases hres : branches.foldl (fun acc br =>
          betterOptCover inst acc (ladderDPBranch inst c S u v hr hvlen br.1 br.2.1 br.2.2)) none
      · rfl
      · exact absurd ⟨_, hval _ hres⟩ hno
  · refine ⟨fun F hF => ?_, fun endList hend b0 blast F hF => ?_⟩
    · refine ⟨hval F hF, fun F' hF' => ?_⟩
      obtain ⟨F1, hF1, hF1_le⟩ := hex_branch F' hF'
      rw [hF] at hF1; cases hF1; exact hF1_le
    · exact hbr_ok (endList, b0, blast) (List.mem_flatMap.mpr
        ⟨endList, hend, List.mem_map.mpr ⟨(b0, blast), mem_allBools2 b0 blast, rfl⟩⟩) F hF

/-- `optLocalCover inst c S = none` iff `c` admits no local cover modulo `S`. -/
theorem optLocalCover_none_iff (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    {c : ChainComponent (Fin inst.n)} (hc : c.IsValid inst.graph) (S : Finset (Fin inst.n)) :
    optLocalCover inst c S = none ↔ ¬ ∃ F, IsLocalCompCover inst c S F := by
  cases c with
  | hexagon verts z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ =>
    rw [optLocalCover_eq]
    exact (optLocalCoverSmall_spec inst _ S).1
  | ladder verts u v =>
    rw [optLocalCover_eq]
    dsimp only
    split_ifs with h
    · exact (optLocalCoverLadder_spec inst hc h.1 S).1
    · exact (optLocalCoverSmall_spec inst (.ladder verts u v) S).1

/-- If `optLocalCover inst c S = some F`, then `F` is a minimum-cost local cover of `c` modulo
`S`. -/
theorem optLocalCover_some_spec (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    {c : ChainComponent (Fin inst.n)} (hc : c.IsValid inst.graph) (S : Finset (Fin inst.n))
    {F : Finset (Sym2 (Fin inst.n))} (h : optLocalCover inst c S = some F) :
    IsLocalCompCover inst c S F ∧
      ∀ F', IsLocalCompCover inst c S F' → coverCost inst F ≤ coverCost inst F' := by
  cases c with
  | hexagon verts z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ =>
    rw [optLocalCover_eq] at h
    exact (optLocalCoverSmall_spec inst _ S).2 F h
  | ladder verts u v =>
    rw [optLocalCover_eq] at h
    dsimp only at h
    split_ifs at h with hge
    · exact (optLocalCoverLadder_spec inst hc hge.1 S).2.1 F h
    · exact (optLocalCoverSmall_spec inst (.ladder verts u v) S).2 F h

end Papers.arxiv_2311_17010
