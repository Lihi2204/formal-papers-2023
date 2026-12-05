module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulle G. F. Borges, Rafael C. S. Schouery,
   Flávio K. Miyazawa, "Mathematical Models and Exact Algorithms for the Colored Bin Packing
   Problem", arXiv:2305.15291, https://arxiv.org/abs/2305.15291. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15291.ArcFlowDecompose

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of Color-Alternating Arc Flow (`AF_ca`) and CBPP

Proof that integer feasible solutions of `AF_ca` correspond bijectively in objective value to
feasible CBPP pattern and partition solutions (`lemma:decompose`, `lemma:decompose-back`, and the
modeling theorem of Section 3.2) from Yulle G. F. Borges, Rafael C. S. Schouery, and Flávio K.
Miyazawa, *"Mathematical Models and Exact Algorithms for the Colored Bin Packing Problem"*
(`arXiv:2305.15291`, 2023), under standard Lean axioms.

## Source correspondence

Compiled `tex/pseudo.tex`, lines 186–217:
- `ca_patternSolution_of_feasible`: converting a feasible `AF_ca` integer solution to a CBPP
  pattern solution via `ca_decompose_milp` (`lemma:decompose`).
- `ca_feasible_of_patternSolution`: converting a CBPP pattern solution to a feasible `AF_ca`
  integer solution (`lemma:decompose-back`, lines 202–210).
- `af_ca_models_cbpp`: Theorem (lines 214–216) that `AF_ca` models the CBPP.
-/

public section

namespace Papers.arxiv_2305_15291

open Finset

private lemma sum_map_cast {α : Type*} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℝ) = (l.map fun a ↦ (f a : ℝ)).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [Nat.cast_add, ih]


private noncomputable def caArcItem? {I : CBPPInstance} {i j : CAVertex I} :
    CAArc I i j → Option (Fin I.m)
  | .itemArc _ _ _ _ h => some h.choose | .lossArc _ _ _ => none

private theorem caArcItem?_eq_some_iff {I : CBPPInstance} {i j : CAVertex I}
    (e : CAArc I i j) (u : Fin I.m) :
    caArcItem? e = some u ↔ j.1 - i.1 = I.len u ∧ e.color = (I.color u).castSucc := by
  cases e with
  | itemArc _ q _ h =>
    have hc := h.choose_spec; constructor
    · intro hs; simp only [caArcItem?, Option.some.injEq] at hs; subst hs
      exact ⟨hc.1.symm, by simp [hc.2]⟩
    · rintro ⟨hl, hcol⟩; simp only [caArcItem?, Option.some.injEq]
      simp only [CAArc.color_itemArc] at hcol
      exact I.unique_len_color (Prod.ext (hc.1.trans hl)
        (hc.2.trans (Fin.castSucc_injective _ hcol)))
  | lossArc => simp [caArcItem?, (Fin.castSucc_ne_last (I.color u)).symm]

private noncomputable def caWalkToItemTypes {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) : List (Fin I.m) :=
  p.arrows.filterMap fun a ↦ caArcItem? a.2.2

private theorem caWalkToItemTypes_cons {I : CBPPInstance} {s u v : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s u) (e : CAArc I u v) :
    caWalkToItemTypes (p.cons e) = caWalkToItemTypes p ++
      (match caArcItem? e with | some w => [w] | none => []) := by
  simp only [caWalkToItemTypes, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append]
  cases hopt : caArcItem? e <;> simp [hopt]

private theorem caWalkToItemTypes_comp {I : CBPPInstance} {s t x : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) (p' : TauCeti.ArrowWalk (CAArc I) t x) :
    caWalkToItemTypes (p.comp p') = caWalkToItemTypes p ++ caWalkToItemTypes p' := by
  simp only [caWalkToItemTypes, TauCeti.ArrowWalk.arrows_comp, List.filterMap_append]

private theorem caWalkToItemTypes_ne_nil {I : CBPPInstance}
    {p : TauCeti.ArrowWalk (CAArc I) 0 (caSink I)} (hne : p.arrows ≠ []) :
    caWalkToItemTypes p ≠ [] := by
  have hsrc : ∀ n : ℕ, ∀ {t : CAVertex I} (p : TauCeti.ArrowWalk (CAArc I) 0 t),
      p.length = n → p.arrows ≠ [] →
      ∃ (j : CAVertex I) (e : CAArc I 0 j), ⟨0, j, e⟩ ∈ p.arrows := by
    intro n; induction n with
    | zero => intro t p hn hne; exact absurd (TauCeti.ArrowWalk.arrows_eq_nil_iff.2 hn) hne
    | succ k ih =>
      intro t p hn hne; obtain ⟨u, p₀, e, rfl, _⟩ := caWalk_eq_cons_of_length_pos p (by omega)
      by_cases h0 : p₀.arrows = []
      · obtain rfl : (0 : CAVertex I) = u := @Quiver.Path.eq_of_length_zero _ ⟨CAArc I⟩ _ _ p₀
          (TauCeti.ArrowWalk.arrows_eq_nil_iff.1 h0)
        exact ⟨t, e, by simp⟩
      · obtain ⟨j, e', he'⟩ := ih p₀ (by omega) h0; exact ⟨j, e', by simp [he']⟩
  obtain ⟨j, e, he⟩ := hsrc p.length p rfl hne
  cases e with
  | itemArc _ _ _ hex =>
    intro hnil
    have hmem : hex.choose ∈ caWalkToItemTypes p := List.mem_filterMap.2 ⟨⟨0, j, _⟩, he, rfl⟩
    simp [hnil] at hmem
  | lossArc hpos => simp at hpos

private theorem caWalkToItemTypes_len_sum {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) :
    ((caWalkToItemTypes p).map I.len).sum + s.1 ≤ t.1 := by
  induction p with
  | nil => simp [caWalkToItemTypes]
  | @cons u v p₀ e ih =>
    have he' : ((match caArcItem? e with | some w => [w] | none => []).map I.len).sum + u.1 ≤
        v.1 := by
      cases e with
      | itemArc _ q hlt hex =>
        have hlen := hex.choose_spec.1
        have hs : caArcItem? (CAArc.itemArc u v q hlt hex) = some hex.choose := rfl
        rw [hs]; simp [hlen]; omega
      | lossArc _ hlt =>
        have hn : caArcItem? (CAArc.lossArc u ‹_› hlt) = none := rfl
        rw [hn]; simp; omega
    rw [caWalkToItemTypes_cons p₀ e, List.map_append, List.sum_append]; omega

private theorem caWalkToItemTypes_map_castSucc {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) (ht : t.1 < I.L) :
    (caWalkToItemTypes p).map (fun u ↦ (I.color u).castSucc) =
      p.arrows.map (fun a ↦ a.2.2.color) := by
  induction p with
  | nil => simp [caWalkToItemTypes]
  | @cons u v p₀ e ih =>
    cases e with
    | itemArc _ q hlt hex =>
      have hs : caArcItem? (CAArc.itemArc u v q hlt hex) = some hex.choose := rfl
      rw [caWalkToItemTypes_cons p₀ (CAArc.itemArc u v q hlt hex),
        TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_append,
        ih (lt_trans hlt ht), hs]
      simp [hex.choose_spec.2]
    | lossArc => simp at ht

private theorem caWalkToItemTypes_colorAlt {I : CBPPInstance}
    {p : TauCeti.ArrowWalk (CAArc I) 0 (caSink I)}
    (hne : p.arrows ≠ []) (halt : IsColorAlternatingCAArcWalk I p) :
    ((caWalkToItemTypes p).map I.color).IsChain (· ≠ ·) := by
  obtain ⟨u, p₀, e, rfl, _⟩ := caWalk_eq_cons_of_length_pos p
    (Nat.pos_of_ne_zero fun h0 ↦ hne (TauCeti.ArrowWalk.arrows_eq_nil_iff.2 h0))
  have hu : u.1 < I.L := by simpa using e.lt
  have hchain_all : ((caWalkToItemTypes (p₀.cons e)).map (fun w ↦ (I.color w).castSucc)).IsChain
      (· ≠ ·) := by
    rw [isColorAlternatingCAArcWalk_def, TauCeti.ArrowWalk.arrows_cons, List.map_append] at halt
    rw [caWalkToItemTypes_cons p₀ e, List.map_append, caWalkToItemTypes_map_castSucc p₀ hu]
    cases hopt : caArcItem? e with
    | none => simp only [List.map_nil, List.append_nil]; exact (List.isChain_append.1 halt).1
    | some v =>
      have hcol : (I.color v).castSucc = e.color := ((caArcItem?_eq_some_iff e v).1 hopt).2.symm
      simpa [hcol] using halt
  rw [List.isChain_map] at hchain_all ⊢
  exact hchain_all.imp fun {_ _} h hc ↦ h (congrArg Fin.castSucc hc)

private theorem caDemandSum_single_one {I : CBPPInstance} {u v : CAVertex I} (e : CAArc I u v)
    (w : Fin I.m) :
    caDemandSum I (TauCeti.Assignment.single e (1 : ℝ)) w =
      if caArcItem? e = some w then 1 else 0 := by
  rw [caDemandSum_def, Finset.sum_eq_single_of_mem u (Finset.mem_univ u),
    Finset.sum_eq_single_of_mem v (Finset.mem_univ v),
    Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp [caArcItem?_eq_some_iff]
  · intro e' _ he'; rw [TauCeti.Assignment.single_apply_of_ne e 1 (by simpa using he')]; simp
  · intro j _ hj; refine Finset.sum_eq_zero fun e' _ ↦ ?_
    rw [TauCeti.Assignment.single_apply_of_ne e 1
      (fun h ↦ hj (congrArg (fun a : Σ x y, CAArc I x y ↦ a.2.1) h))]; simp
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun e' _ ↦ ?_
    rw [TauCeti.Assignment.single_apply_of_ne e 1 (fun h ↦ hi (congrArg Sigma.fst h))]; simp

private theorem caDemandSum_walkAssignment_one {I : CBPPInstance} {s t : CAVertex I}
    (p : TauCeti.ArrowWalk (CAArc I) s t) (w : Fin I.m) :
    caDemandSum I (TauCeti.walkAssignment p 1) w = ((caWalkToItemTypes p).count w : ℝ) := by
  induction p with
  | nil => simp [TauCeti.walkAssignment_nil, caWalkToItemTypes]
  | @cons u v p₀ e ih =>
    rw [TauCeti.walkAssignment_cons, caDemandSum_add, ih, caDemandSum_single_one,
      caWalkToItemTypes_cons p₀ e, List.count_append, Nat.cast_add]
    cases caArcItem? e with | none => simp | some a => by_cases ha : a = w <;> simp [ha]

private theorem caDemandSum_list_sum {I : CBPPInstance}
    (xs : List (TauCeti.Assignment (CAArc I) ℝ)) (u : Fin I.m) :
    caDemandSum I xs.sum u = (xs.map fun y ↦ caDemandSum I y u).sum := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih]

private def tagFlat (I : CBPPInstance) (pfx : List (Fin I.m)) :
    List (Fin I.m) → List I.CopyItem
  | [] => []
  | u :: rest =>
    ⟨u, ⟨pfx.count u % I.demand u, Nat.mod_lt _ (I.demand_pos u)⟩⟩ ::
      tagFlat I (pfx ++ [u]) rest

private theorem tagFlat_map_itemType (I : CBPPInstance) (pfx l : List (Fin I.m)) :
    (tagFlat I pfx l).map CBPPInstance.itemType = l := by
  induction l generalizing pfx with
  | nil => rfl
  | cons u rest ih => simp [tagFlat, ih (pfx ++ [u])]

private theorem tagFlat_append (I : CBPPInstance) (pfx l₁ l₂ : List (Fin I.m)) :
    tagFlat I pfx (l₁ ++ l₂) = tagFlat I pfx l₁ ++ tagFlat I (pfx ++ l₁) l₂ := by
  induction l₁ generalizing pfx with
  | nil => simp [tagFlat]
  | cons u rest ih => simpa [tagFlat, List.append_assoc] using ih (pfx ++ [u])

private theorem tagFlat_count (I : CBPPInstance) (pfx l : List (Fin I.m))
    (h : ∀ u, (pfx ++ l).count u ≤ I.demand u) (x : I.CopyItem) :
    (tagFlat I pfx l).count x =
      if pfx.count x.1 ≤ x.2.1 ∧ x.2.1 < pfx.count x.1 + l.count x.1 then 1 else 0 := by
  induction l generalizing pfx with
  | nil => simp [tagFlat]
  | cons u rest ih =>
    rcases x with ⟨v, k⟩
    have hrest : ∀ w, ((pfx ++ [u]) ++ rest).count w ≤ I.demand w :=
      fun w ↦ by simpa [List.append_assoc] using h w
    simp only [tagFlat, List.count_cons, ih (pfx ++ [u]) hrest]
    have hlt : pfx.count u < I.demand u := by
      have hu := h u; simp only [List.count_append, List.count_cons_self] at hu; omega
    have hmod : pfx.count u % I.demand u = pfx.count u := Nat.mod_eq_of_lt hlt
    by_cases hvu : v = u
    · subst hvu; have hcnt : (pfx ++ [v]).count v = pfx.count v + 1 := by simp
      by_cases hk : k.1 = pfx.count v
      · have heq : (⟨v, ⟨pfx.count v % I.demand v, Nat.mod_lt _ (I.demand_pos v)⟩⟩ :
            I.CopyItem) = ⟨v, k⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext (hmod.trans hk.symm)))
        simp [heq, hk, hcnt]
      · have hne : (⟨v, ⟨pfx.count v % I.demand v, Nat.mod_lt _ (I.demand_pos v)⟩⟩ :
            I.CopyItem) ≠ ⟨v, k⟩ := fun heq ↦
          hk (hmod.symm.trans (congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 heq).2))).symm
        simp only [beq_iff_eq, hne, ite_false, add_zero, hcnt]
        have hiff : (pfx.count v + 1 ≤ k.1 ∧ k.1 < pfx.count v + 1 + rest.count v) ↔
            (pfx.count v ≤ k.1 ∧ k.1 < pfx.count v + (rest.count v + 1)) := by omega
        split_ifs with h1 h2 h2 <;> simp_all
    · have hne : (⟨u, ⟨pfx.count u % I.demand u, Nat.mod_lt _ (I.demand_pos u)⟩⟩ :
          I.CopyItem) ≠ ⟨v, k⟩ := fun heq ↦ hvu (Sigma.ext_iff.1 heq).1.symm
      have hcnt : (pfx ++ [u]).count v = pfx.count v := by simp [List.count_append, Ne.symm hvu]
      simp [beq_iff_eq, hne, hcnt, Ne.symm hvu]

private def tagNested (I : CBPPInstance) (pfx : List (Fin I.m)) :
    List (List (Fin I.m)) → List (List I.CopyItem)
  | [] => []
  | l :: rest => tagFlat I pfx l :: tagNested I (pfx ++ l) rest

private theorem tagNested_length (I : CBPPInstance) (pfx : List (Fin I.m))
    (ls : List (List (Fin I.m))) : (tagNested I pfx ls).length = ls.length := by
  induction ls generalizing pfx with | nil => rfl | cons l rest ih => simp [tagNested, ih]

private theorem tagNested_flatten (I : CBPPInstance) (pfx : List (Fin I.m))
    (ls : List (List (Fin I.m))) : (tagNested I pfx ls).flatten = tagFlat I pfx ls.flatten := by
  induction ls generalizing pfx with
  | nil => rfl
  | cons l rest ih => simp only [tagNested, List.flatten_cons, ih, tagFlat_append]

private theorem tagNested_mem (I : CBPPInstance) (pfx : List (Fin I.m))
    (ls : List (List (Fin I.m))) {P : List I.CopyItem} (hP : P ∈ tagNested I pfx ls) :
    ∃ l ∈ ls, P.map CBPPInstance.itemType = l := by
  induction ls generalizing pfx with
  | nil => simp [tagNested] at hP
  | cons l rest ih =>
    simp only [tagNested, List.mem_cons] at hP; rcases hP with rfl | hP
    · exact ⟨l, List.mem_cons_self, tagFlat_map_itemType I pfx l⟩
    · obtain ⟨l', hl', hmap⟩ := ih (pfx ++ l) hP; exact ⟨l', List.mem_cons_of_mem l hl', hmap⟩

private theorem count_flatten_eq {α : Type*} [BEq α] (L : List (List α)) (a : α) :
    L.flatten.count a = (L.map fun l ↦ l.count a).sum := by
  induction L with | nil => simp | cons l t ih => simp [List.flatten_cons, List.count_append, ih]

/-- Every integer feasible solution `(x, zn)` of `AF_ca` induces a CBPP packing-pattern solution
with `zn` bins. -/
theorem ca_patternSolution_of_feasible {I : CBPPInstance}
    {x : TauCeti.Assignment (CAArc I) ℝ} {zn : ℕ} (h : IsCAAFFeasible I x (zn : ℝ)) :
    ∃ pat : CBPPPatternSolution I, pat.patterns.length = zn := by
  obtain ⟨paths, hlen, hvalid, hx_sum⟩ := ca_decompose_milp h
  let itemLists : List (List (Fin I.m)) := paths.map caWalkToItemTypes
  have hcnt : ∀ u : Fin I.m, itemLists.flatten.count u = I.demand u := by
    intro u
    have hdem := ((isCAAFLPRelaxFeasible_def _ _ _).1 ((isCAAFFeasible_def _ _ _).1 h).1).2 u
    rw [hx_sum, caDemandSum_list_sum, List.map_map] at hdem
    have hsum_eq : (paths.map fun p ↦ caDemandSum I (TauCeti.walkAssignment p 1) u).sum =
        ((itemLists.flatten.count u : ℕ) : ℝ) := by
      dsimp only [itemLists]; rw [count_flatten_eq, sum_map_cast, List.map_map]
      simp only [Function.comp_def]
      congr 1; exact List.map_congr_left fun p _ ↦ caDemandSum_walkAssignment_one p u
    simp only [Function.comp_def] at hdem; exact_mod_cast (hsum_eq.symm.trans hdem)
  let pats : List (List I.CopyItem) := tagNested I [] itemLists
  have hcovers : ∀ c : I.CopyItem, pats.flatten.count c = 1 := by
    intro c; rw [tagNested_flatten, tagFlat_count I [] _ (fun u ↦ by simp [hcnt u])]
    simp [hcnt c.1, c.2.2]
  have hp_nd : ∀ P ∈ pats, P.Nodup :=
    (List.nodup_flatten.1 (List.nodup_iff_count_le_one.2 fun c ↦ by rw [hcovers c])).1
  refine ⟨⟨pats, ?_, hcovers, ?_⟩, ?_⟩
  · intro P hP
    obtain ⟨l, hl, hmap⟩ := tagNested_mem I [] itemLists hP
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    rw [CBPPInstance.isPackingPattern_def]; refine ⟨hp_nd P hP, ?_, ?_⟩
    · have hlen_eq : (P.map I.copyLen).sum = ((caWalkToItemTypes p).map I.len).sum := by
        rw [← hmap, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun x _ ↦ by simp [I.itemType_def])
      rw [hlen_eq]; simpa using caWalkToItemTypes_len_sum p
    · rw [CBPPInstance.isColorAlternating_def, ← List.isChain_map]
      have hcomp : P.map I.copyColor = (P.map I.itemType).map I.color := by
        rw [List.map_map]; exact List.map_congr_left fun x _ ↦ by simp [I.itemType_def]
      rw [hcomp, hmap]; exact caWalkToItemTypes_colorAlt (hvalid p hp).1 (hvalid p hp).2
  · intro P hP hnil
    obtain ⟨l, hl, hmap⟩ := tagNested_mem I [] itemLists hP
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl; rw [hnil, List.map_nil] at hmap
    exact caWalkToItemTypes_ne_nil (hvalid p hp).1 hmap.symm
  · rw [tagNested_length, List.length_map, hlen]

private def caItemArc {I : CBPPInstance} (s : CAVertex I) (x : I.CopyItem)
    (hs : s.1 + I.copyLen x ≤ I.L) :
    CAArc I s ⟨s.1 + I.copyLen x, Nat.lt_succ_of_le hs⟩ :=
  CAArc.itemArc s ⟨s.1 + I.copyLen x, Nat.lt_succ_of_le hs⟩ (I.copyColor x)
    (by simpa using I.copyLen_pos x) ⟨x.1, by simp, (I.copyColor_def x).symm⟩

private theorem caItemArc_color {I : CBPPInstance} (s : CAVertex I) (x : I.CopyItem)
    (hs : s.1 + I.copyLen x ≤ I.L) :
    (caItemArc s x hs).color = (I.copyColor x).castSucc := by simp [caItemArc]

private theorem caItemArc_item? {I : CBPPInstance} (s : CAVertex I) (x : I.CopyItem)
    (hs : s.1 + I.copyLen x ≤ I.L) : caArcItem? (caItemArc s x hs) = some x.1 :=
  (caArcItem?_eq_some_iff _ x.1).2 ⟨by simp, by simp [caItemArc_color]⟩

private def walkOfItems (I : CBPPInstance) :
    ∀ (s : CAVertex I) (P : List I.CopyItem) (t : CAVertex I),
      t.1 = s.1 + (P.map I.copyLen).sum → TauCeti.ArrowWalk (CAArc I) s t
  | s, [], t, ht => (Fin.ext (by simpa using ht.symm) : s = t) ▸ TauCeti.ArrowWalk.nil s
  | s, x :: rest, t, ht =>
    have hs : s.1 + I.copyLen x ≤ I.L := by
      have htL := t.2; simp only [List.map_cons, List.sum_cons] at ht; omega
    ((TauCeti.ArrowWalk.nil s).cons (caItemArc s x hs)).comp
      (walkOfItems I ⟨s.1 + I.copyLen x, Nat.lt_succ_of_le hs⟩ rest t
        (by simp only [List.map_cons, List.sum_cons] at ht ⊢; omega))

private theorem walkOfItems_colors (I : CBPPInstance) :
    ∀ (s : CAVertex I) (P : List I.CopyItem) (t : CAVertex I)
      (ht : t.1 = s.1 + (P.map I.copyLen).sum),
      (walkOfItems I s P t ht).arrows.map (fun a ↦ a.2.2.color) =
        P.map (fun x ↦ (I.copyColor x).castSucc)
  | s, [], t, ht => by
    have hst : s = t := Fin.ext (by simpa using ht.symm); subst hst; simp [walkOfItems]
  | s, x :: rest, t, ht => by
    rw [walkOfItems, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.singleton_append, List.map_cons,
      List.map_cons, caItemArc_color]
    exact congrArg (_ :: ·) (walkOfItems_colors I _ rest t _)

private theorem caWalkToItemTypes_walkOfItems (I : CBPPInstance) :
    ∀ (s : CAVertex I) (P : List I.CopyItem) (t : CAVertex I)
      (ht : t.1 = s.1 + (P.map I.copyLen).sum),
      caWalkToItemTypes (walkOfItems I s P t ht) = P.map CBPPInstance.itemType
  | s, [], t, ht => by
    have hst : s = t := Fin.ext (by simpa using ht.symm); subst hst
    simp [walkOfItems, caWalkToItemTypes]
  | s, x :: rest, t, ht => by
    rw [walkOfItems, caWalkToItemTypes_comp, caWalkToItemTypes_cons, caWalkToItemTypes,
      TauCeti.ArrowWalk.arrows_nil, List.filterMap_nil, List.nil_append, caItemArc_item?,
      List.singleton_append, List.map_cons, caWalkToItemTypes_walkOfItems I _ rest t _,
      I.itemType_def]

private def caLossArc {I : CBPPInstance} (i : CAVertex I) (hpos : 0 < i.1) (hlt : i.1 < I.L) :
    CAArc I i (caSink I) := (caSink_def I).symm ▸ CAArc.lossArc i hpos hlt

private theorem caLossArc_color {I : CBPPInstance} (i : CAVertex I) (hpos : 0 < i.1)
    (hlt : i.1 < I.L) : (caLossArc i hpos hlt).color = Fin.last I.Q := by
  have h : ∀ (t : CAVertex I) (ht : t = ⟨I.L, Nat.lt_succ_self I.L⟩),
      (ht.symm ▸ CAArc.lossArc i hpos hlt : CAArc I i t).color = Fin.last I.Q := by
    rintro _ rfl; simp
  exact h (caSink I) (caSink_def I)

private theorem caLossArc_item? {I : CBPPInstance} (i : CAVertex I) (hpos : 0 < i.1)
    (hlt : i.1 < I.L) : caArcItem? (caLossArc i hpos hlt) = none := by
  have h : ∀ (t : CAVertex I) (ht : t = ⟨I.L, Nat.lt_succ_self I.L⟩),
      caArcItem? (ht.symm ▸ CAArc.lossArc i hpos hlt : CAArc I i t) = none := by
    rintro _ rfl; rfl
  exact h (caSink I) (caSink_def I)

private def walkOfPattern (I : CBPPInstance) (P : List I.CopyItem) (hne : P ≠ [])
    (hlen : (P.map I.copyLen).sum ≤ I.L) :
    TauCeti.ArrowWalk (CAArc I) 0 (caSink I) :=
  if hL : (P.map I.copyLen).sum = I.L then
    walkOfItems I 0 P (caSink I) (by simp [hL])
  else
    have hpos : 0 < (P.map I.copyLen).sum := by
      obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil P hne
      exact lt_of_lt_of_le (I.copyLen_pos x₀)
        (List.le_sum_of_mem (List.mem_map.2 ⟨x₀, hx₀, rfl⟩))
    TauCeti.ArrowWalk.cons
      (walkOfItems I 0 P ⟨(P.map I.copyLen).sum, lt_of_le_of_lt hlen (Nat.lt_succ_self I.L)⟩
        (by simp))
      (caLossArc ⟨(P.map I.copyLen).sum, lt_of_le_of_lt hlen (Nat.lt_succ_self I.L)⟩ hpos
        (lt_of_le_of_ne hlen hL))

private theorem walkOfPattern_colorAlt (I : CBPPInstance) (P : List I.CopyItem) (hne : P ≠ [])
    (hlen : (P.map I.copyLen).sum ≤ I.L) (halt : I.IsColorAlternating P) :
    IsColorAlternatingCAArcWalk I (walkOfPattern I P hne hlen) := by
  have hchain_P : (P.map fun x ↦ (I.copyColor x).castSucc).IsChain (· ≠ ·) := by
    rw [List.isChain_map]; rw [CBPPInstance.isColorAlternating_def] at halt
    exact halt.imp fun {_ _} h hc ↦ h (Fin.castSucc_injective _ hc)
  dsimp only [walkOfPattern]; split_ifs with hL
  · rw [isColorAlternatingCAArcWalk_def, walkOfItems_colors]; exact hchain_P
  · rw [isColorAlternatingCAArcWalk_def, TauCeti.ArrowWalk.arrows_cons, List.map_append,
      walkOfItems_colors]
    refine List.IsChain.append hchain_P (List.isChain_singleton _) fun a ha b hb ↦ ?_
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_getLast? ha)
    simp only [List.map_cons, List.map_nil, caLossArc_color, List.head?_cons,
      Option.mem_some_iff] at hb
    subst hb; exact Fin.castSucc_ne_last _

private theorem walkOfPattern_demand (I : CBPPInstance) (P : List I.CopyItem) (hne : P ≠ [])
    (hlen : (P.map I.copyLen).sum ≤ I.L) (u : Fin I.m) :
    caDemandSum I (TauCeti.walkAssignment (walkOfPattern I P hne hlen) 1) u =
      (((P.map I.itemType).count u : ℕ) : ℝ) := by
  rw [caDemandSum_walkAssignment_one]; dsimp only [walkOfPattern]; split_ifs with hL
  · rw [caWalkToItemTypes_walkOfItems]
  · rw [caWalkToItemTypes_cons, caWalkToItemTypes_walkOfItems, caLossArc_item?]; simp

private theorem isCAAFCore_list_sum {I : CBPPInstance}
    (walks : List (TauCeti.ArrowWalk (CAArc I) 0 (caSink I)))
    (halt : ∀ p ∈ walks, IsColorAlternatingCAArcWalk I p) :
    IsCAAFCore I (walks.map fun p ↦ TauCeti.walkAssignment p 1).sum (walks.length : ℝ) := by
  induction walks with
  | nil => simpa using isCAAFCore_zero I
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_comm (t.length : ℝ) 1]
    exact (ca_isCAAFCore_walkAssignment_one (halt p List.mem_cons_self)).add
      (ih fun q hq ↦ halt q (List.mem_cons_of_mem p hq))

private theorem list_sum_walkAssignment_int {I : CBPPInstance}
    (walks : List (TauCeti.ArrowWalk (CAArc I) 0 (caSink I))) (i j : CAVertex I)
    (e : CAArc I i j) :
    ∃ xn : ℕ, (walks.map fun p ↦ TauCeti.walkAssignment p (1 : ℝ)).sum e = xn := by
  induction walks with
  | nil => exact ⟨0, by simp⟩
  | cons p t ih =>
    obtain ⟨xn, hxn⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c : ℕ, TauCeti.walkAssignment p (1 : ℝ) e = c :=
      ⟨_, by rw [TauCeti.walkAssignment_apply, nsmul_eq_mul, mul_one]⟩
    exact ⟨c + xn, by
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, hc, hxn]; push_cast; rfl⟩

/-- Lemma `lemma:decompose-back`: every CBPP packing-pattern solution induces a feasible integer
solution to `AF_ca` with objective value equal to the number of patterns. -/
theorem ca_feasible_of_patternSolution {I : CBPPInstance} (pat : CBPPPatternSolution I) :
    ∃ x : TauCeti.Assignment (CAArc I) ℝ,
      IsCAAFFeasible I x (pat.patterns.length : ℝ) ∧
      IsCAIntegral I x (pat.patterns.length : ℝ) := by
  have hvalid : ∀ P ∈ pat.patterns,
      P.Nodup ∧ (P.map I.copyLen).sum ≤ I.L ∧ I.IsColorAlternating P :=
    fun P hP ↦ (I.isPackingPattern_def P).1 (pat.valid P hP)
  let walks : List (TauCeti.ArrowWalk (CAArc I) 0 (caSink I)) :=
    pat.patterns.attach.map fun p ↦
      walkOfPattern I p.1 (pat.nonempty_patterns p.1 p.2) (hvalid p.1 p.2).2.1
  let x : TauCeti.Assignment (CAArc I) ℝ := (walks.map fun p ↦ TauCeti.walkAssignment p 1).sum
  have hw_len : walks.length = pat.patterns.length := by simp [walks]
  have hw_alt : ∀ p ∈ walks, IsColorAlternatingCAArcWalk I p := by
    intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    exact walkOfPattern_colorAlt I q.1 (pat.nonempty_patterns q.1 q.2)
      (hvalid q.1 q.2).2.1 (hvalid q.1 q.2).2.2
  have hcore : IsCAAFCore I x (pat.patterns.length : ℝ) := by
    rw [← hw_len]; exact isCAAFCore_list_sum walks hw_alt
  have hdem : ∀ u : Fin I.m, caDemandSum I x u = (I.demand u : ℝ) := by
    intro u; rw [caDemandSum_list_sum, List.map_map]; simp only [Function.comp_def]
    have hmap : (walks.map fun p ↦ caDemandSum I (TauCeti.walkAssignment p 1) u) =
        pat.patterns.map fun P ↦ (((P.map I.itemType).count u : ℕ) : ℝ) := by
      dsimp only [walks]; rw [List.map_map]; simp only [Function.comp_def]
      rw [List.map_congr_left (g := fun p ↦ (((p.1.map I.itemType).count u : ℕ) : ℝ))
        fun p _ ↦ walkOfPattern_demand I p.1 _ _ u]
      simp
    have hcnt_flat : (pat.patterns.flatten.map I.itemType).count u = I.demand u := by
      have hnd : pat.patterns.flatten.Nodup :=
        List.nodup_iff_count_le_one.2 fun c ↦ by rw [pat.covers_once c]
      have hmem : ∀ c : I.CopyItem, c ∈ pat.patterns.flatten := fun c ↦
        List.count_pos_iff.1 (by rw [pat.covers_once c]; omega)
      have hperm : pat.patterns.flatten.Perm (Finset.univ : Finset I.CopyItem).toList :=
        (List.perm_ext_iff_of_nodup hnd Finset.univ.nodup_toList).2 fun c ↦ by simp [hmem c]
      rw [(hperm.map I.itemType).count_eq, List.count_eq_length_filter, List.filter_map,
        List.length_map, ← List.toFinset_card_of_nodup (Finset.univ.nodup_toList.filter _)]
      have hfin : ((Finset.univ : Finset I.CopyItem).toList.filter
          ((fun x ↦ x == u) ∘ I.itemType)).toFinset =
          (Finset.univ : Finset I.CopyItem).filter fun c ↦ c.1 = u := by
        ext c; simp [I.itemType_def]
      have hcard : (Finset.univ : Finset (Fin (I.demand u))).card =
          ((Finset.univ : Finset I.CopyItem).filter fun c ↦ c.1 = u).card :=
        Finset.card_bij (fun k _ ↦ (⟨u, k⟩ : I.CopyItem)) (fun k _ ↦ by simp)
          (fun _ _ _ _ h ↦ by simpa using (Sigma.ext_iff.1 h).2)
          fun ⟨v, k⟩ hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; subst hx
            exact ⟨k, Finset.mem_univ k, rfl⟩
      rw [hfin, ← hcard, Finset.card_univ, Fintype.card_fin]
    have hsum_nat : (pat.patterns.map fun P ↦ (P.map I.itemType).count u).sum =
        (pat.patterns.flatten.map I.itemType).count u := by
      have hm : (pat.patterns.map fun P ↦ (P.map I.itemType).count u) =
          (pat.patterns.map (List.map I.itemType)).map (fun l ↦ l.count u) := by
        simp [List.map_map, Function.comp_def]
      rw [hm, ← count_flatten_eq, ← List.map_flatten]
    rw [hmap, ← sum_map_cast, hsum_nat]; exact_mod_cast hcnt_flat
  have hint : IsCAIntegral I x (pat.patterns.length : ℝ) :=
    (isCAIntegral_def _ _ _).2 ⟨⟨pat.patterns.length, rfl⟩, list_sum_walkAssignment_int walks⟩
  exact ⟨x, (isCAAFFeasible_def _ _ _).2
    ⟨(isCAAFLPRelaxFeasible_def _ _ _).2 ⟨hcore, hdem⟩, hint⟩, hint⟩

/-- Main theorem of Section 3.2: formulation `AF_ca` models the Colored Bin Packing Problem. -/
theorem af_ca_models_cbpp (I : CBPPInstance) (k : ℕ) :
    (∃ sol : CBPPPartitionSolution I, sol.numBins = k) ↔
      ∃ x : TauCeti.Assignment (CAArc I) ℝ, IsCAAFFeasible I x (k : ℝ) := by
  constructor
  · rintro ⟨sol, hbins⟩
    obtain ⟨pat, hlen⟩ := CBPPInstance.CBPPPartitionSolution.exists_patternSolution sol
    obtain ⟨x, hx, _⟩ := ca_feasible_of_patternSolution pat
    exact ⟨x, hbins ▸ hlen ▸ hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨pat, hlen⟩ := ca_patternSolution_of_feasible hx
    obtain ⟨sol, hbins⟩ := CBPPInstance.CBPPPatternSolution.exists_partitionSolution pat
    exact ⟨sol, hbins.trans hlen⟩

end Papers.arxiv_2305_15291
