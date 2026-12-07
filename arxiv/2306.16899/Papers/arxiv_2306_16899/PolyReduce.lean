module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.PolyRules12
public import Papers.arxiv_2306_16899.PolyRule3
public import Papers.arxiv_2306_16899.PolyCombsPoly
public import Papers.arxiv_2306_16899.PolyCombsComplete
public import Papers.arxiv_2306_16899.Rule4
public import Papers.arxiv_2306_16899.Teeth

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD

/-!
# Executable Polynomial-Time Rules 4–5 and Exhaustive Reduction (Lemma 9)

This module implements executable, polynomial-time versions of **Rules 4 and 5** (`stepRule4`,
`stepRule5`) by enumerating shaft-endpoint triples `(x₀, x₁, x_{l-1}) ∈ vs³`, together with the
exhaustive reduction loop `reduceVerts` and **Lemma 9 (`lem_rulespoly`)**:

* `lem_rulespoly_polyTime`: `reduceVerts` is computable in polynomial time (`ComputableInPolyTime`),
* `lem_rulespoly`: `reduceVerts` preserves `HasKEditing`, `HasKDeletion`, and `HasKCompletion`, and
  produces an induced subgraph simultaneously reduced under Rules 1–5.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

attribute [local instance] fintypeMemList

/-! ### Executable Rules 4 and 5 -/

/-- All triples `((x0, x1), xlast) ∈ vs³`. -/
@[expose] def vertexTriples (vs : List ℕ) : List ((ℕ × ℕ) × ℕ) :=
  vs.flatMap fun x0 => vs.flatMap fun x1 => vs.map fun xlast => ((x0, x1), xlast)

/-- Trigger test for **Rule 4** on a triple `t = ((x0, x1), xlast)`. -/
@[expose] def rule4Triggers (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ)
    (t : (ℕ × ℕ) × ℕ) : Bool :=
  let Cparts := combCparts G vs t.1.1 t.1.2 t.2
  let Rparts := combRparts G vs t.1.1 t.1.2 t.2
  let Vp := combVp G vs t.1.1 t.1.2
  let Vf := combVf G vs t.1.1 t.1.2 t.2
  isValidComb G vs Cparts Rparts Vp Vf &&
  let pa := firstPrefixGe Cparts (2 * k_cap + 1)
  let pb := firstPrefixGe Cparts.reverse (2 * k_cap + 1)
  decide (pa + pb < Cparts.length)

/-- Vertices deleted by **Rule 4** on a triggering triple `t`. -/
@[expose] def rule4Del (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ)
    (t : (ℕ × ℕ) × ℕ) : List ℕ :=
  let Cparts := combCparts G vs t.1.1 t.1.2 t.2
  let pa := firstPrefixGe Cparts (2 * k_cap + 1)
  let pb := firstPrefixGe Cparts.reverse (2 * k_cap + 1)
  ((Cparts.drop pa).take (Cparts.length - pb - pa)).flatten

/-- One step of **Rule 4**. -/
@[expose] def stepRule4 (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ) : List ℕ :=
  match (vertexTriples vs).find? (rule4Triggers G k_cap vs) with
  | some t =>
    let del := rule4Del G k_cap vs t
    vs.filter fun v => !del.contains v
  | none => vs

/-- Trigger test for **Rule 5** on a triple `t = ((x0, x1), xlast)`. -/
@[expose] def rule5Triggers (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ)
    (t : (ℕ × ℕ) × ℕ) : Bool :=
  let Cparts := combCparts G vs t.1.1 t.1.2 t.2
  let Rparts := combRparts G vs t.1.1 t.1.2 t.2
  let Vp := combVp G vs t.1.1 t.1.2
  let Vf := combVf G vs t.1.1 t.1.2 t.2
  isValidComb G vs Cparts Rparts Vp Vf &&
  let pa := firstPrefixGe Rparts (2 * k_cap + 1)
  let pc := firstPrefixGe Rparts.reverse (2 * k_cap + 1)
  let pb := firstPrefixGe (Rparts.take (Rparts.length - pc)).reverse (2 * k_cap + 1)
  decide (pa + pb + pc < Rparts.length)

/-- Vertices deleted by **Rule 5** on a triggering triple `t`. -/
@[expose] def rule5Del (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ)
    (t : (ℕ × ℕ) × ℕ) : List ℕ :=
  let Rparts := combRparts G vs t.1.1 t.1.2 t.2
  let pa := firstPrefixGe Rparts (2 * k_cap + 1)
  let pc := firstPrefixGe Rparts.reverse (2 * k_cap + 1)
  let pb := firstPrefixGe (Rparts.take (Rparts.length - pc)).reverse (2 * k_cap + 1)
  ((Rparts.drop pa).take (Rparts.length - pc - pb - pa)).flatten

/-- One step of **Rule 5**. -/
@[expose] def stepRule5 (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ) : List ℕ :=
  match (vertexTriples vs).find? (rule5Triggers G k_cap vs) with
  | some t =>
    let del := rule5Del G k_cap vs t
    vs.filter fun v => !del.contains v
  | none => vs

theorem stepRule4_sublist (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ) :
    (stepRule4 G k_cap vs).Sublist vs := by
  unfold stepRule4
  cases (vertexTriples vs).find? (rule4Triggers G k_cap vs) with
  | none => exact List.Sublist.refl vs
  | some _ => exact List.filter_sublist

theorem stepRule5_sublist (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ) :
    (stepRule5 G k_cap vs).Sublist vs := by
  unfold stepRule5
  cases (vertexTriples vs).find? (rule5Triggers G k_cap vs) with
  | none => exact List.Sublist.refl vs
  | some _ => exact List.filter_sublist

/-- Helper: membership in `((parts.drop a).take (b - a)).flatten` equals existence of an index
`a ≤ i < b` (`b ≤ parts.length`). -/
private theorem mem_drop_take_flatten {parts : List (List ℕ)} {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ parts.length) (x : ℕ) :
    x ∈ ((parts.drop a).take (b - a)).flatten ↔
      ∃ i : Fin parts.length, a ≤ i.val ∧ i.val < b ∧ x ∈ parts.getD i.val [] := by
  simp only [List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hx⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hL
    have hj_lt : j < b - a := by
      simp only [List.length_take, List.length_drop] at hj; omega
    have hidx : a + j < parts.length := by omega
    refine ⟨⟨a + j, hidx⟩, by dsimp; omega, by dsimp; omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hidx]
    simpa [List.getElem_take, List.getElem_drop] using hx
  · rintro ⟨i, hai, hib, hx⟩
    refine ⟨parts[i.val], ?_, ?_⟩
    · refine List.mem_of_getElem (i := i.val - a) (h := by simp; omega) ?_
      simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega
    · rwa [List.getD_eq_getElem _ _ i.isLt] at hx

private theorem rule4Triggers_decomp {G : Cslib.Complexity.Graph} {k_cap : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) {t : (ℕ × ℕ) × ℕ} (htr : rule4Triggers G k_cap vs t = true) :
    let Cparts := combCparts G vs t.1.1 t.1.2 t.2
    let Rparts := combRparts G vs t.1.1 t.1.2 t.2
    let Cset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Cparts.flatten}
    let Rset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Rparts.flatten}
    ∃ D : CombDecomp (inducedVerts G vs) Cset Rset,
      D.l = Cparts.length ∧
      (∀ (i : Fin D.l) (x : {v : ℕ // v ∈ vs}), x ∈ D.Cpart i ↔ x.1 ∈ Cparts.getD i.val []) ∧
      Cparts.map List.length = D.Clist.map Finset.card ∧
      firstPrefixGe Cparts (2 * k_cap + 1) +
        firstPrefixGe Cparts.reverse (2 * k_cap + 1) < Cparts.length := by
  simp only [rule4Triggers, Bool.and_eq_true, decide_eq_true_eq] at htr
  obtain ⟨D, hDl, hCpart, _, hCmap, _⟩ := combDecomp_of_isValidComb G hnd
    (combCparts_sublist G vs t.1.1 t.1.2 t.2) (combRparts_sublist G vs t.1.1 t.1.2 t.2) htr.1
  exact ⟨D, hDl, hCpart, hCmap, htr.2⟩

theorem stepRule4_length_lt_of_ne (G : Cslib.Complexity.Graph) (k_cap : ℕ) {vs : List ℕ}
    (hnd : vs.Nodup) (hne : stepRule4 G k_cap vs ≠ vs) :
    (stepRule4 G k_cap vs).length < vs.length := by
  unfold stepRule4 at hne ⊢
  cases hfind : (vertexTriples vs).find? (rule4Triggers G k_cap vs) with
  | none => rw [hfind] at hne; exact (hne rfl).elim
  | some t =>
    obtain ⟨D, hDl, hCpart, _, hlt⟩ := rule4Triggers_decomp hnd (List.find?_some hfind)
    have hlt' : firstPrefixGe (combCparts G vs t.1.1 t.1.2 t.2) (2 * k_cap + 1) +
        firstPrefixGe (combCparts G vs t.1.1 t.1.2 t.2).reverse (2 * k_cap + 1) <
        (combCparts G vs t.1.1 t.1.2 t.2).length := hlt
    set pa := firstPrefixGe (combCparts G vs t.1.1 t.1.2 t.2) (2 * k_cap + 1)
    set pb := firstPrefixGe (combCparts G vs t.1.1 t.1.2 t.2).reverse (2 * k_cap + 1)
    obtain ⟨u, hu⟩ := (D.Cpart_crit ⟨pa, by omega⟩).1
    have hu_del : u.1 ∈ rule4Del G k_cap vs t := by
      change u.1 ∈ (((combCparts G vs t.1.1 t.1.2 t.2).drop pa).take
        ((combCparts G vs t.1.1 t.1.2 t.2).length - pb - pa)).flatten
      rw [mem_drop_take_flatten (by omega) (by omega)]
      exact ⟨⟨pa, by omega⟩, le_rfl, by dsimp; omega, (hCpart ⟨pa, by omega⟩ u).mp hu⟩
    exact length_filter_not_contains_lt u.2 hu_del

private theorem rule5Triggers_decomp {G : Cslib.Complexity.Graph} {k_cap : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) {t : (ℕ × ℕ) × ℕ} (htr : rule5Triggers G k_cap vs t = true) :
    let Cparts := combCparts G vs t.1.1 t.1.2 t.2
    let Rparts := combRparts G vs t.1.1 t.1.2 t.2
    let Cset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Cparts.flatten}
    let Rset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Rparts.flatten}
    ∃ D : CombDecomp (inducedVerts G vs) Cset Rset,
      Rparts.length = D.l ∧
      (∀ (i : Fin D.l) (x : {v : ℕ // v ∈ vs}), x ∈ D.Rpart i ↔ x.1 ∈ Rparts.getD i.val []) ∧
      Rparts.map List.length = D.Rlist.map Finset.card ∧
      let pc := firstPrefixGe Rparts.reverse (2 * k_cap + 1)
      firstPrefixGe Rparts (2 * k_cap + 1) +
        firstPrefixGe (Rparts.take (Rparts.length - pc)).reverse (2 * k_cap + 1) + pc <
        Rparts.length := by
  simp only [rule5Triggers, Bool.and_eq_true, decide_eq_true_eq] at htr
  obtain ⟨D, _, _, hRpart, _, hRmap⟩ := combDecomp_of_isValidComb G hnd
    (combCparts_sublist G vs t.1.1 t.1.2 t.2) (combRparts_sublist G vs t.1.1 t.1.2 t.2) htr.1
  have hRlen : (combRparts G vs t.1.1 t.1.2 t.2).length = D.l := by
    simpa only [List.length_map, D.length_Rlist] using congrArg List.length hRmap
  exact ⟨D, hRlen, hRpart, hRmap, htr.2⟩

private theorem rule5Del_nonempty_of_triggers {G : Cslib.Complexity.Graph} {k_cap : ℕ}
    {vs : List ℕ} (hnd : vs.Nodup) {t : (ℕ × ℕ) × ℕ} (htr : rule5Triggers G k_cap vs t = true) :
    ∃ u ∈ vs, u ∈ rule5Del G k_cap vs t := by
  obtain ⟨D, hRlen, hRpart, _, hlt⟩ := rule5Triggers_decomp hnd htr
  set pa := firstPrefixGe (combRparts G vs t.1.1 t.1.2 t.2) (2 * k_cap + 1)
  set pc := firstPrefixGe (combRparts G vs t.1.1 t.1.2 t.2).reverse (2 * k_cap + 1)
  set pb := firstPrefixGe ((combRparts G vs t.1.1 t.1.2 t.2).take
    ((combRparts G vs t.1.1 t.1.2 t.2).length - pc)).reverse (2 * k_cap + 1)
  have hlt' : pa + pb + pc < (combRparts G vs t.1.1 t.1.2 t.2).length := hlt
  obtain ⟨u, hu⟩ := D.Rpart_nonempty ⟨pa, by omega⟩
  refine ⟨u.1, u.2, ?_⟩
  change u.1 ∈ (((combRparts G vs t.1.1 t.1.2 t.2).drop pa).take
    ((combRparts G vs t.1.1 t.1.2 t.2).length - pc - pb - pa)).flatten
  rw [mem_drop_take_flatten (by omega) (by omega)]
  exact ⟨⟨pa, by omega⟩, le_rfl, by dsimp; omega, (hRpart ⟨pa, by omega⟩ u).mp hu⟩

theorem stepRule5_length_lt_of_ne (G : Cslib.Complexity.Graph) (k_cap : ℕ) {vs : List ℕ}
    (hnd : vs.Nodup) (hne : stepRule5 G k_cap vs ≠ vs) :
    (stepRule5 G k_cap vs).length < vs.length := by
  unfold stepRule5 at hne ⊢
  cases hfind : (vertexTriples vs).find? (rule5Triggers G k_cap vs) with
  | none => rw [hfind] at hne; exact (hne rfl).elim
  | some t =>
    obtain ⟨u, hu_vs, hu_del⟩ := rule5Del_nonempty_of_triggers hnd (List.find?_some hfind)
    exact length_filter_not_contains_lt hu_vs hu_del

private theorem rule4Triggers_packings {G : Cslib.Complexity.Graph} {n k : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) (hlen : vs.length ≤ n) {t : (ℕ × ℕ) × ℕ}
    (htr : rule4Triggers G (min n k) vs t = true) :
    let Cparts := combCparts G vs t.1.1 t.1.2 t.2
    let pa := firstPrefixGe Cparts (2 * min n k + 1)
    let pb := firstPrefixGe Cparts.reverse (2 * min n k + 1)
    let Cset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Cparts.flatten}
    let Rset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ (combRparts G vs t.1.1 t.1.2 t.2).flatten}
    ∃ D : CombDecomp (inducedVerts G vs) Cset Rset,
      D.l = Cparts.length ∧
      (∀ (i : Fin D.l) (x : {v : ℕ // v ∈ vs}), x ∈ D.Cpart i ↔ x.1 ∈ Cparts.getD i.val []) ∧
      IsRPacking D.Clist (2 * k + 1) pa ∧
      IsRPacking D.Clist.reverse (2 * k + 1) pb ∧
      pa + pb < Cparts.length := by
  let k_cap := min n k
  obtain ⟨D, hDl, hCpart, hCmap, hlt⟩ := rule4Triggers_decomp hnd htr
  let Cparts := combCparts G vs t.1.1 t.1.2 t.2
  let pa := firstPrefixGe Cparts (2 * k_cap + 1)
  let pb := firstPrefixGe Cparts.reverse (2 * k_cap + 1)
  have hDl' : D.l = Cparts.length := hDl
  have hlt' : pa + pb < Cparts.length := hlt
  have hpa_le : pa ≤ Cparts.length := by omega
  have hpb_le : pb ≤ Cparts.reverse.length := by simp only [List.length_reverse]; omega
  have hpa_spec := firstPrefixGe_spec Cparts (2 * k_cap + 1) hpa_le
  have hCsum_le : (Cparts.take pa).flatten.length ≤ vs.length := by
    have h1 : (Cparts.take pa).flatten.length = ((D.Clist.take pa).map Finset.card).sum := by
      rw [List.length_flatten, List.map_take, hCmap, ← List.map_take]
    rw [h1, D.sum_map_card_Clist_take pa (by omega)]
    have h2 : (⋃ (i : Fin D.l) (_ : i.val < pa), D.Cpart i).ncard ≤
        (Set.univ : Set {v : ℕ // v ∈ vs}).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, card_subtype_mem_list hnd] at h2
  have hpa_ge : 2 * k_cap + 1 ≤ (Cparts.take pa).flatten.length := hpa_spec.2.1
  have hk_eq : k_cap = k := by simp only [k_cap]; omega
  have hpa_pack : IsRPacking D.Clist (2 * k + 1) pa :=
    hk_eq ▸ isRPacking_of_firstPrefixGe D.Clist Cparts hCmap hpa_le
  have hpb_pack : IsRPacking D.Clist.reverse (2 * k + 1) pb := by
    have hrev : Cparts.reverse.map List.length = D.Clist.reverse.map Finset.card := by
      rw [List.map_reverse, List.map_reverse, hCmap]
    exact hk_eq ▸ isRPacking_of_firstPrefixGe D.Clist.reverse Cparts.reverse hrev hpb_le
  exact ⟨D, hDl, hCpart, hpa_pack, hpb_pack, hlt'⟩

theorem stepRule4_safe (G : Cslib.Complexity.Graph) {n k : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) (hlen : vs.length ≤ n) :
    let k_cap := min n k
    (HasKEditing (inducedVerts G vs) k ↔ HasKEditing (inducedVerts G (stepRule4 G k_cap vs)) k) ∧
    (HasKDeletion (inducedVerts G vs) k ↔ HasKDeletion (inducedVerts G (stepRule4 G k_cap vs)) k) ∧
    (HasKCompletion (inducedVerts G vs) k ↔
      HasKCompletion (inducedVerts G (stepRule4 G k_cap vs)) k) := by
  intro k_cap
  unfold stepRule4
  cases hfind : (vertexTriples vs).find? (rule4Triggers G k_cap vs) with
  | none => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | some t =>
    obtain ⟨D, hDl, hCpart, hpa_pack, hpb_pack, hlt⟩ :=
      rule4Triggers_packings hnd hlen (List.find?_some hfind)
    let Cparts := combCparts G vs t.1.1 t.1.2 t.2
    let pa := firstPrefixGe Cparts (2 * k_cap + 1)
    let pb := firstPrefixGe Cparts.reverse (2 * k_cap + 1)
    have hDl' : D.l = Cparts.length := hDl
    have hlt' : pa + pb < Cparts.length := hlt
    have hsafe := lem_shaft D hpa_pack hpb_pack (by omega)
    have hdel_eq : (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pb), D.Cpart i)ᶜ =
        ({x : {v : ℕ // v ∈ vs} | x.1 ∈ rule4Del G k_cap vs t}ᶜ) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, rule4Del]
      change (¬ ∃ i : Fin D.l, (pa ≤ i.val ∧ i.val < D.l - pb) ∧ x ∈ D.Cpart i) ↔
        x.1 ∉ ((Cparts.drop pa).take (Cparts.length - pb - pa)).flatten
      rw [mem_drop_take_flatten (by omega) (by omega)]
      constructor
      · rintro h ⟨i, hai, hib, hxi⟩
        exact h ⟨⟨i.val, hDl.symm ▸ i.isLt⟩, ⟨hai, by dsimp; omega⟩,
          (hCpart ⟨i.val, hDl.symm ▸ i.isLt⟩ x).mpr hxi⟩
      · rintro h ⟨i, ⟨hai, hib⟩, hxi⟩
        exact h ⟨⟨i.val, hDl ▸ i.isLt⟩, hai, by dsimp; omega, (hCpart i x).mp hxi⟩
    have hiso_rem : (inducedVerts G vs).induce
        (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pb), D.Cpart i)ᶜ ≃g
        inducedVerts G (vs.filter fun v => !(rule4Del G k_cap vs t).contains v) := by
      rw [hdel_eq]; exact isoInducedFilterNotContains G vs (rule4Del G k_cap vs t)
    have htr_iso := hasKProblems_iff_of_iso hiso_rem k
    exact ⟨hsafe.1.trans htr_iso.1, hsafe.2.1.trans htr_iso.2.1, hsafe.2.2.trans htr_iso.2.2⟩

private theorem rule5Triggers_packings {G : Cslib.Complexity.Graph} {n k : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) (hlen : vs.length ≤ n) {t : (ℕ × ℕ) × ℕ}
    (htr : rule5Triggers G (min n k) vs t = true) :
    let Rparts := combRparts G vs t.1.1 t.1.2 t.2
    let pa := firstPrefixGe Rparts (2 * min n k + 1)
    let pc := firstPrefixGe Rparts.reverse (2 * min n k + 1)
    let pb := firstPrefixGe (Rparts.take (Rparts.length - pc)).reverse (2 * min n k + 1)
    let Cset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ (combCparts G vs t.1.1 t.1.2 t.2).flatten}
    let Rset : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Rparts.flatten}
    ∃ D : CombDecomp (inducedVerts G vs) Cset Rset,
      Rparts.length = D.l ∧
      (∀ (i : Fin D.l) (x : {v : ℕ // v ∈ vs}), x ∈ D.Rpart i ↔ x.1 ∈ Rparts.getD i.val []) ∧
      IsRPacking D.Rlist (2 * k + 1) pa ∧
      IsRPacking D.Rlist.reverse (2 * k + 1) pc ∧
      IsRPacking (D.Rlist.take (D.l - pc)).reverse (2 * k + 1) pb ∧
      pa + pb + pc < Rparts.length := by
  let k_cap := min n k
  obtain ⟨D, hRlen, hRpart, hRmap, hlt⟩ := rule5Triggers_decomp hnd htr
  let Rparts := combRparts G vs t.1.1 t.1.2 t.2
  let pa := firstPrefixGe Rparts (2 * k_cap + 1)
  let pc := firstPrefixGe Rparts.reverse (2 * k_cap + 1)
  let pb := firstPrefixGe (Rparts.take (Rparts.length - pc)).reverse (2 * k_cap + 1)
  have hRlen' : Rparts.length = D.l := hRlen
  have hlt' : pa + pb + pc < Rparts.length := hlt
  have hpa_le : pa ≤ Rparts.length := by omega
  have hpc_le : pc ≤ Rparts.reverse.length := by simp only [List.length_reverse]; omega
  have hpb_le : pb ≤ (Rparts.take (Rparts.length - pc)).reverse.length := by
    simp only [List.length_reverse, List.length_take]; omega
  have hpa_spec := firstPrefixGe_spec Rparts (2 * k_cap + 1) hpa_le
  have hRsum_le : (Rparts.take pa).flatten.length ≤ vs.length := by
    have h1 : (Rparts.take pa).flatten.length = ((D.Rlist.take pa).map Finset.card).sum := by
      rw [List.length_flatten, List.map_take, hRmap, ← List.map_take]
    rw [h1, D.sum_map_card_Rlist_take pa (by omega)]
    have h2 : (⋃ (i : Fin D.l) (_ : i.val < pa), D.Rpart i).ncard ≤
        (Set.univ : Set {v : ℕ // v ∈ vs}).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, card_subtype_mem_list hnd] at h2
  have hpa_ge : 2 * k_cap + 1 ≤ (Rparts.take pa).flatten.length := hpa_spec.2.1
  have hk_eq : k_cap = k := by simp only [k_cap]; omega
  have hpa_pack : IsRPacking D.Rlist (2 * k + 1) pa :=
    hk_eq ▸ isRPacking_of_firstPrefixGe D.Rlist Rparts hRmap hpa_le
  have hpc_pack : IsRPacking D.Rlist.reverse (2 * k + 1) pc := by
    have hrev : Rparts.reverse.map List.length = D.Rlist.reverse.map Finset.card := by
      rw [List.map_reverse, List.map_reverse, hRmap]
    exact hk_eq ▸ isRPacking_of_firstPrefixGe D.Rlist.reverse Rparts.reverse hrev hpc_le
  have hpb_pack : IsRPacking (D.Rlist.take (D.l - pc)).reverse (2 * k + 1) pb := by
    have hmid : (Rparts.take (Rparts.length - pc)).reverse.map List.length =
        (D.Rlist.take (D.l - pc)).reverse.map Finset.card := by
      rw [hRlen, List.map_reverse, List.map_reverse, List.map_take, List.map_take, hRmap]
    exact hk_eq ▸ isRPacking_of_firstPrefixGe _ _ hmid hpb_le
  exact ⟨D, hRlen, hRpart, hpa_pack, hpc_pack, hpb_pack, hlt'⟩

theorem stepRule5_safe (G : Cslib.Complexity.Graph) {n k : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) (hlen : vs.length ≤ n) :
    let k_cap := min n k
    (HasKEditing (inducedVerts G vs) k ↔ HasKEditing (inducedVerts G (stepRule5 G k_cap vs)) k) ∧
    (HasKDeletion (inducedVerts G vs) k ↔ HasKDeletion (inducedVerts G (stepRule5 G k_cap vs)) k) ∧
    (HasKCompletion (inducedVerts G vs) k ↔
      HasKCompletion (inducedVerts G (stepRule5 G k_cap vs)) k) := by
  intro k_cap
  unfold stepRule5
  cases hfind : (vertexTriples vs).find? (rule5Triggers G k_cap vs) with
  | none => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | some t =>
    obtain ⟨D, hRlen, hRpart, hpa_pack, hpc_pack, hpb_pack, hlt⟩ :=
      rule5Triggers_packings hnd hlen (List.find?_some hfind)
    let Rparts := combRparts G vs t.1.1 t.1.2 t.2
    let pa := firstPrefixGe Rparts (2 * k_cap + 1)
    let pc := firstPrefixGe Rparts.reverse (2 * k_cap + 1)
    let pb := firstPrefixGe (Rparts.take (Rparts.length - pc)).reverse (2 * k_cap + 1)
    have hRlen' : Rparts.length = D.l := hRlen
    have hlt' : pa + pb + pc < Rparts.length := hlt
    have hsafe := lem_teeth D hpa_pack hpc_pack hpb_pack (by omega)
    have hdel_eq : (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pc - pb), D.Rpart i)ᶜ =
        ({x : {v : ℕ // v ∈ vs} | x.1 ∈ rule5Del G k_cap vs t}ᶜ) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, rule5Del]
      change (¬ ∃ i : Fin D.l, (pa ≤ i.val ∧ i.val < D.l - pc - pb) ∧ x ∈ D.Rpart i) ↔
        x.1 ∉ ((Rparts.drop pa).take (Rparts.length - pc - pb - pa)).flatten
      rw [mem_drop_take_flatten (by omega) (by omega)]
      constructor
      · rintro h ⟨i, hai, hib, hxi⟩
        exact h ⟨⟨i.val, hRlen ▸ i.isLt⟩, ⟨hai, by dsimp; omega⟩,
          (hRpart ⟨i.val, hRlen ▸ i.isLt⟩ x).mpr hxi⟩
      · rintro h ⟨i, ⟨hai, hib⟩, hxi⟩
        exact h ⟨⟨i.val, hRlen.symm ▸ i.isLt⟩, hai, by dsimp; omega, (hRpart i x).mp hxi⟩
    have hiso_rem : (inducedVerts G vs).induce
        (⋃ (i : Fin D.l) (_ : pa ≤ i.val ∧ i.val < D.l - pc - pb), D.Rpart i)ᶜ ≃g
        inducedVerts G (vs.filter fun v => !(rule5Del G k_cap vs t).contains v) := by
      rw [hdel_eq]; exact isoInducedFilterNotContains G vs (rule5Del G k_cap vs t)
    have htr_iso := hasKProblems_iff_of_iso hiso_rem k
    exact ⟨hsafe.1.trans htr_iso.1, hsafe.2.1.trans htr_iso.2.1, hsafe.2.2.trans htr_iso.2.2⟩

theorem stepRule4_fixed_iff (G : Cslib.Complexity.Graph) {n k : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) (hlen : vs.length ≤ n) :
    stepRule4 G (min n k) vs = vs ↔ ReducedRule4 (inducedVerts G vs) k := by
  classical
  set k_cap := min n k
  constructor
  · intro hfix C R D pa pb hpa hpb hle
    by_contra hne
    have hlt : pa + pb < D.l := lt_of_le_of_ne hle hne
    have hl3 : 3 ≤ D.l := by have := hpa.1; have := hpb.1; omega
    have hk_eq : k_cap = k := by
      have h1 : 2 * k + 1 ≤ ((D.Clist.take pa).map Finset.card).sum := hpa.2.2.1
      rw [D.sum_map_card_Clist_take pa (by omega)] at h1
      have h2 : (⋃ (i : Fin D.l) (_ : i.val < pa), D.Cpart i).ncard ≤
          (Set.univ : Set {v : ℕ // v ∈ vs}).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_subtype_mem_list hnd] at h2
      omega
    obtain ⟨x0, hx0, x1, hx1, xlast, hxlast, hval, hClen, _, hCmap, _, _⟩ :=
      combCandidate_complete G hnd D hl3
    have hCne : ∀ X ∈ D.Clist, 1 ≤ X.card := by
      intro X hX
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
      rw [D.card_getElem_Clist i hi]
      exact (Set.ncard_pos (Set.toFinite _)).mpr (D.Cpart_crit ⟨i, D.length_Clist ▸ hi⟩).1
    have hpa_eq : firstPrefixGe (combCparts G vs x0 x1 xlast) (2 * k_cap + 1) = pa :=
      hk_eq.symm ▸ firstPrefixGe_eq_of_isRPacking D.Clist _ hCmap hCne hpa
    have hpb_eq : firstPrefixGe (combCparts G vs x0 x1 xlast).reverse (2 * k_cap + 1) = pb := by
      have hrev : (combCparts G vs x0 x1 xlast).reverse.map List.length =
          D.Clist.reverse.map Finset.card := by
        rw [List.map_reverse, List.map_reverse, hCmap]
      exact hk_eq.symm ▸ firstPrefixGe_eq_of_isRPacking D.Clist.reverse _ hrev
        (fun X hX ↦ hCne X (List.mem_reverse.mp hX)) hpb
    have htrig : rule4Triggers G k_cap vs ((x0, x1), xlast) = true := by
      simp only [rule4Triggers, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hval, by rw [hpa_eq, hpb_eq, hClen]; exact hlt⟩
    have ht_mem : ((x0, x1), xlast) ∈ vertexTriples vs := by
      simp only [vertexTriples, List.mem_flatMap, List.mem_map]
      exact ⟨x0, hx0, x1, hx1, xlast, hxlast, rfl⟩
    have hsome := List.find?_isSome.mpr ⟨((x0, x1), xlast), ht_mem, htrig⟩
    cases hfind : (vertexTriples vs).find? (rule4Triggers G k_cap vs) with
    | none => simp [hfind] at hsome
    | some t =>
      have htr' := List.find?_some hfind
      simp only [rule4Triggers, Bool.and_eq_true, decide_eq_true_eq] at htr'
      obtain ⟨hval', hlt'⟩ := htr'
      set Cparts' := combCparts G vs t.1.1 t.1.2 t.2
      set pa' := firstPrefixGe Cparts' (2 * k_cap + 1)
      set pb' := firstPrefixGe Cparts'.reverse (2 * k_cap + 1)
      obtain ⟨D', hDl', hCpart', _, _, _⟩ := combDecomp_of_isValidComb G hnd
        (show ∀ Ci ∈ Cparts', Ci.Sublist vs from combCparts_sublist G vs t.1.1 t.1.2 t.2)
        (combRparts_sublist G vs t.1.1 t.1.2 t.2) hval'
      obtain ⟨u, hu⟩ := (D'.Cpart_crit ⟨pa', by omega⟩).1
      have hu_del : u.1 ∈ rule4Del G k_cap vs t := by
        change u.1 ∈ ((Cparts'.drop pa').take (Cparts'.length - pb' - pa')).flatten
        rw [mem_drop_take_flatten (by omega) (by omega)]
        exact ⟨⟨pa', by omega⟩, le_rfl, by dsimp; omega, (hCpart' ⟨pa', by omega⟩ u).mp hu⟩
      have hlt_len := length_filter_not_contains_lt u.2 hu_del
      have heq : vs.filter (fun v => !(rule4Del G k_cap vs t).contains v) = vs := by
        simpa [stepRule4, hfind] using hfix
      rw [heq] at hlt_len; omega
  · intro hR4
    unfold stepRule4
    cases hfind : (vertexTriples vs).find? (rule4Triggers G k_cap vs) with
    | none => rfl
    | some t =>
      exfalso
      obtain ⟨D, hDl, _, hpa_pack, hpb_pack, hlt⟩ :=
        rule4Triggers_packings hnd hlen (List.find?_some hfind)
      have heq := hR4 D _ _ hpa_pack hpb_pack (le_of_lt (hDl.symm ▸ hlt))
      exact ne_of_lt (hDl.symm ▸ hlt) heq

private theorem rev_take_sublist {α : Type*} (L : List α) {pb pc pc_star : ℕ}
    (hle : pc_star ≤ pc) (hpc : pc ≤ L.length) :
    ((L.take (L.length - pc)).reverse.take pb).Sublist
      ((L.take (L.length - pc_star)).reverse.take (pb + (pc - pc_star))) := by
  have hrev_take : ∀ (m : ℕ), m ≤ L.length →
      (L.take m).reverse = L.reverse.drop (L.length - m) := by
    intro m hm
    have h1 := (List.take_append_drop m L).symm
    have h2 := congrArg List.reverse h1
    rw [List.reverse_append] at h2
    have hlen_d : (L.drop m).reverse.length = L.length - m := by simp
    calc (L.take m).reverse
        = ((L.drop m).reverse ++ (L.take m).reverse).drop (L.length - m) := by
          rw [List.drop_append_of_le_length (by omega),
            List.drop_eq_nil_of_le (by omega), List.nil_append]
      _ = L.reverse.drop (L.length - m) := by rw [← h2]
  rw [hrev_take (L.length - pc) (by omega), hrev_take (L.length - pc_star) (by omega),
    show L.length - (L.length - pc) = pc by omega,
    show L.length - (L.length - pc_star) = pc_star by omega]
  have hdrop : (L.reverse.drop pc_star).drop (pc - pc_star) = L.reverse.drop pc := by
    rw [List.drop_drop, show pc_star + (pc - pc_star) = pc by omega]
  have hsplit : L.reverse.drop pc_star =
      ((L.reverse.drop pc_star).take (pc - pc_star)) ++ L.reverse.drop pc := by
    rw [← hdrop]
    exact (List.take_append_drop (pc - pc_star) (L.reverse.drop pc_star)).symm
  rw [hsplit, List.take_append]
  have htlen : ((L.reverse.drop pc_star).take (pc - pc_star)).length = pc - pc_star := by
    simp; omega
  rw [htlen, show pb + (pc - pc_star) - (pc - pc_star) = pb by omega]
  exact List.sublist_append_right _ _

private theorem firstPrefixGe_le_of_ge (parts : List (List ℕ)) (r q : ℕ)
    (hq1 : 1 ≤ q) (hq2 : q ≤ parts.length) (hge : r ≤ (parts.take q).flatten.length) :
    firstPrefixGe parts r ≤ q := by
  have hle_len : firstPrefixGe parts r ≤ parts.length := by
    let L := ((List.range parts.length).map (· + 1)).filter fun m =>
      decide (r ≤ (parts.take m).flatten.length)
    have hmem : q ∈ L := by
      simp only [L, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      exact ⟨⟨q - 1, by omega, by omega⟩, hge⟩
    cases hL : L with
    | nil => rw [hL] at hmem; cases hmem
    | cons a t =>
      have ha : a ∈ L := hL ▸ List.mem_cons_self
      simp only [L, List.mem_filter, List.mem_map, List.mem_range] at ha
      rcases ha.1 with ⟨i, hi, rfl⟩
      change L.headD (parts.length + 1) ≤ parts.length
      rw [hL]; simp; omega
  exact (firstPrefixGe_spec parts r hle_len).2.2 q hq1 hq2 hge

private theorem list_sum_le_of_getElem_le {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (hle : ∀ i (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] ≤ l₂[i]) : l₁.sum ≤ l₂.sum := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => exact le_rfl | cons _ _ => simp at hlen
  | cons a t ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b s =>
      simp only [List.sum_cons]
      have h0 : a ≤ b := hle 0 (by simp) (by simp)
      have hrest := ih (by simpa using hlen) fun i h1 h2 ↦
        hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      omega

theorem stepRule5_fixed_iff (G : Cslib.Complexity.Graph) {n k : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) (hlen : vs.length ≤ n) :
    stepRule5 G (min n k) vs = vs ↔ ReducedRule5 (inducedVerts G vs) k := by
  classical
  set k_cap := min n k
  constructor
  · intro hfix C R D pa pb pc hpa hpc hpb hle
    by_contra hne
    have hlt : pa + pb + pc < D.l := lt_of_le_of_ne hle hne
    have hl3 : 3 ≤ D.l := by have := hpa.1; have := hpb.1; have := hpc.1; omega
    have hk_eq : k_cap = k := by
      have h1 : 2 * k + 1 ≤ ((D.Rlist.take pa).map Finset.card).sum := hpa.2.2.1
      rw [D.sum_map_card_Rlist_take pa (by omega)] at h1
      have h2 : (⋃ (i : Fin D.l) (_ : i.val < pa), D.Rpart i).ncard ≤
          (Set.univ : Set {v : ℕ // v ∈ vs}).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_subtype_mem_list hnd] at h2
      omega
    obtain ⟨x0, hx0, x1, hx1, xlast, hxlast, hval, _, hRlen, _, hRinit_len, hRlast_ge⟩ :=
      combCandidate_complete G hnd D hl3
    set Rparts := combRparts G vs x0 x1 xlast
    have hlen_ge : ∀ i : Fin D.l, (D.Rpart i).ncard ≤
        (Rparts.getD i.val []).length := fun i ↦ by
      by_cases h : i.val < D.l - 1
      · rw [hRinit_len i h]
      · have heq : i = ⟨D.l - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]; exact hRlast_ge
    have htake_map_eq : ∀ q ≤ D.l - 1,
        (Rparts.take q).map List.length = (D.Rlist.take q).map Finset.card := by
      intro q hq
      refine List.ext_getElem (by simp [D.length_Rlist, hRlen]) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_map, List.getElem_take]
      have hi_lt : i < D.l - 1 := by simp [hRlen] at hi1; omega
      rw [D.card_getElem_Rlist i (by rw [D.length_Rlist]; omega)]
      have h1 := hRinit_len ⟨i, by omega⟩ hi_lt
      rwa [List.getD_eq_getElem _ _ (by omega)] at h1
    have htake_eq : ∀ q ≤ D.l - 1,
        (Rparts.take q).flatten.length = ((D.Rlist.take q).map Finset.card).sum := by
      intro q hq
      rw [List.length_flatten, htake_map_eq q hq]
    have hpa_star_le : firstPrefixGe Rparts (2 * k_cap + 1) ≤ pa := by
      have hge : 2 * k_cap + 1 ≤ (Rparts.take pa).flatten.length := by
        rw [htake_eq pa (by omega), hk_eq]; exact hpa.2.2.1
      exact firstPrefixGe_le_of_ge Rparts (2 * k_cap + 1) pa hpa.1 (by omega) hge
    have hrev_ge : ∀ q ≤ D.l,
        ((D.Rlist.reverse.take q).map Finset.card).sum ≤
          (Rparts.reverse.take q).flatten.length := by
      intro q hq
      rw [List.length_flatten]
      refine list_sum_le_of_getElem_le (by simp [D.length_Rlist, hRlen]) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_map, List.getElem_take, List.getElem_reverse]
      have hi_lt : i < D.l := by simp [D.length_Rlist] at hi1; omega
      have hidx : D.l - 1 - i < D.l := by omega
      rw [D.card_getElem_Rlist (D.Rlist.length - 1 - i) (by rw [D.length_Rlist]; omega)]
      have h1 := hlen_ge ⟨D.l - 1 - i, hidx⟩
      rw [List.getD_eq_getElem _ _ (by omega)] at h1
      simpa only [D.length_Rlist, hRlen] using h1
    set pc_star := firstPrefixGe Rparts.reverse (2 * k_cap + 1)
    have hpc_star_le : pc_star ≤ pc :=
      firstPrefixGe_le_of_ge Rparts.reverse (2 * k_cap + 1) pc hpc.1
        (by simp [hRlen]; omega) ((hk_eq ▸ hpc.2.2.1).trans (hrev_ge pc (by omega)))
    have hpc_star_pos : 1 ≤ pc_star :=
      (firstPrefixGe_spec Rparts.reverse (2 * k_cap + 1) (by simp [hRlen]; omega)).1
    set mid := (Rparts.take (Rparts.length - pc_star)).reverse
    set pb_star := firstPrefixGe mid (2 * k_cap + 1)
    have hpb_star_le : pb_star ≤ pb + (pc - pc_star) := by
      have hq_le : pb + (pc - pc_star) ≤ mid.length := by
        simp only [mid, List.length_reverse, List.length_take, hRlen]; omega
      have hge : 2 * k_cap + 1 ≤ (mid.take (pb + (pc - pc_star))).flatten.length := by
        have hmid_eq : mid = (Rparts.take (D.l - pc_star)).reverse := by
          dsimp only [mid]; rw [hRlen]
        have hmid_map : mid.map List.length =
            (D.Rlist.take (D.l - pc_star)).reverse.map Finset.card := by
          rw [hmid_eq, List.map_reverse, List.map_reverse, htake_map_eq (D.l - pc_star) (by omega)]
        rw [List.length_flatten, List.map_take, hmid_map, ← List.map_take]
        have hlenR : D.Rlist.length = D.l := D.length_Rlist
        have hsub_take := rev_take_sublist D.Rlist hpc_star_le (by omega) (pb := pb)
        rw [hlenR] at hsub_take
        exact (hk_eq ▸ hpb.2.2.1).trans (sublist_sum_le (hsub_take.map Finset.card))
      exact firstPrefixGe_le_of_ge mid (2 * k_cap + 1) (pb + (pc - pc_star))
        (by have := hpb.1; omega) hq_le hge
    have htrig : rule5Triggers G k_cap vs ((x0, x1), xlast) = true := by
      simp only [rule5Triggers, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hval, by
        change firstPrefixGe Rparts (2 * k_cap + 1) + pb_star + pc_star < Rparts.length; omega⟩
    have ht_mem : ((x0, x1), xlast) ∈ vertexTriples vs := by
      simp only [vertexTriples, List.mem_flatMap, List.mem_map]
      exact ⟨x0, hx0, x1, hx1, xlast, hxlast, rfl⟩
    have hsome := List.find?_isSome.mpr ⟨((x0, x1), xlast), ht_mem, htrig⟩
    cases hfind : (vertexTriples vs).find? (rule5Triggers G k_cap vs) with
    | none => simp [hfind] at hsome
    | some t =>
      obtain ⟨u, hu_vs, hu_del⟩ := rule5Del_nonempty_of_triggers hnd (List.find?_some hfind)
      have hlt_len := length_filter_not_contains_lt hu_vs hu_del
      have heq : vs.filter (fun v => !(rule5Del G k_cap vs t).contains v) = vs := by
        simpa [stepRule5, hfind] using hfix
      rw [heq] at hlt_len; omega
  · intro hR5
    unfold stepRule5
    cases hfind : (vertexTriples vs).find? (rule5Triggers G k_cap vs) with
    | none => rfl
    | some t =>
      exfalso
      obtain ⟨D, hRlen, _, hpa_pack, hpc_pack, hpb_pack, hlt⟩ :=
        rule5Triggers_packings hnd hlen (List.find?_some hfind)
      have heq := hR5 D _ _ _ hpa_pack hpc_pack hpb_pack (le_of_lt (hRlen ▸ hlt))
      exact ne_of_lt (hRlen ▸ hlt) heq

/-! ### Polynomial-time proofs for Rules 4 and 5 -/

private theorem computableInPolyTime_filterNotContains_pr :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.filter fun v => !p.2.contains v)
      (encPair (encList encNat) (encList encNat)) (encList encNat) :=
  ComputableInPolyTime.filterWith
    (encP := encList encNat) (encA := encNat)
    (par := fun p : List ℕ × List ℕ => p.2)
    (list := fun p : List ℕ × List ℕ => p.1)
    (test := fun q : List ℕ × ℕ => !q.1.contains q.2)
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains
        (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)))
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)

@[fun_prop]
theorem computableInPolyTime_vertexTriples :
    ComputableInPolyTime vertexTriples (encList encNat)
      (encList (encPair (encPair encNat encNat) encNat)) := by
  unfold vertexTriples
  have hinner : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × ℕ => q.1.1.map fun xlast => ((q.1.2, q.2), xlast))
      (encPair (encPair (encList encNat) encNat) encNat)
      (encList (encPair (encPair encNat encNat) encNat)) :=
    ComputableInPolyTime.mapWith
      (encP := encPair encNat encNat) (encA := encNat)
      (par := fun q : (List ℕ × ℕ) × ℕ => (q.1.2, q.2))
      (list := fun q : (List ℕ × ℕ) × ℕ => q.1.1)
      (f := fun r : (ℕ × ℕ) × ℕ => r)
      ComputableInPolyTime.id'
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hmid : ComputableInPolyTime
      (fun q : List ℕ × ℕ => q.1.flatMap fun x1 => q.1.map fun xlast => ((q.2, x1), xlast))
      (encPair (encList encNat) encNat)
      (encList (encPair (encPair encNat encNat) encNat)) :=
    ComputableInPolyTime.flatMapWith
      (encP := encPair (encList encNat) encNat) (encA := encNat)
      (par := fun q : List ℕ × ℕ => q)
      (list := fun q : List ℕ × ℕ => q.1)
      hinner ComputableInPolyTime.id' (ComputableInPolyTime.fst _ _)
  exact ComputableInPolyTime.flatMapWith
    (encP := encList encNat) (encA := encNat)
    (par := fun vs : List ℕ => vs) (list := fun vs : List ℕ => vs)
    hmid ComputableInPolyTime.id' ComputableInPolyTime.id'

private def rule4TriggersAux (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ)
    (Cparts Rparts : List (List ℕ)) (Vp Vf : List ℕ) : Bool :=
  isValidComb G vs Cparts Rparts Vp Vf &&
    let pa := firstPrefixGe Cparts (2 * k_cap + 1)
    let pb := firstPrefixGe Cparts.reverse (2 * k_cap + 1)
    decide (pa + pb < Cparts.length)

private theorem computableInPolyTime_rule4TriggersAux :
    ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × List ℕ) × ℕ) ×
          (List (List ℕ) × List (List ℕ))) × (List ℕ × List ℕ) =>
        rule4TriggersAux p.1.1.1.1 p.1.1.2 p.1.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encUnary)
        (encPair (encList (encList encNat)) (encList (encList encNat))))
        (encPair (encList encNat) (encList encNat))) encBool := by
  unfold rule4TriggersAux
  let encIn := encPair (encPair (encPair (encPair encGraph (encList encNat)) encUnary)
    (encPair (encList (encList encNat)) (encList (encList encNat))))
    (encPair (encList encNat) (encList encNat))
  let T := (((Cslib.Complexity.Graph × List ℕ) × ℕ) ×
    (List (List ℕ) × List (List ℕ))) × (List ℕ × List ℕ)
  have h11 : ComputableInPolyTime (fun p : T => p.1.1) encIn
      (encPair (encPair encGraph (encList encNat)) encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hGvs : ComputableInPolyTime (fun p : T => p.1.1.1) encIn
      (encPair encGraph (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp h11
  have hk : ComputableInPolyTime (fun p : T => p.1.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp h11
  have hCR : ComputableInPolyTime (fun p : T => p.1.2) encIn
      (encPair (encList (encList encNat)) (encList (encList encNat))) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hCp : ComputableInPolyTime (fun p : T => p.1.2.1) encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp hCR
  have hVV : ComputableInPolyTime (fun p : T => p.2) encIn
      (encPair (encList encNat) (encList encNat)) := ComputableInPolyTime.snd _ _
  have hval := computableInPolyTime_isValidComb.comp ((hGvs.prod hCR).prod hVV)
  have h2k1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
    (ComputableInPolyTime.const 1)
  have hpa := computableInPolyTime_firstPrefixGe.comp (hCp.prod h2k1)
  have hpb := computableInPolyTime_firstPrefixGe.comp
    (((ComputableInPolyTime.listReverse (encList encNat)).comp hCp).prod h2k1)
  have hlt := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.unary_add' hpa hpb)
    ((ComputableInPolyTime.length_list (encList encNat)).comp hCp)
  exact ComputableInPolyTime.bool_and.comp (hval.prod hlt)

private abbrev TripleArg := ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)

private abbrev encTripleArg :=
  encPair (encPair (encPair encGraph encUnary) (encList encNat))
    (encPair (encPair encNat encNat) encNat)

private theorem computableInPolyTime_tripleArg_Gvs :
    ComputableInPolyTime (fun p : TripleArg => (p.1.1.1, p.1.2))
      encTripleArg (encPair encGraph (encList encNat)) :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))

private theorem computableInPolyTime_tripleArg_k :
    ComputableInPolyTime (fun p : TripleArg => p.1.1.2) encTripleArg encUnary :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))

private theorem computableInPolyTime_tripleArg_Cparts :
    ComputableInPolyTime (fun p : TripleArg => combCparts p.1.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      encTripleArg (encList (encList encNat)) := by
  have h := computableInPolyTime_combCparts.comp
    (computableInPolyTime_tripleArg_Gvs.prod (ComputableInPolyTime.snd _ _))
  refine Eq.mp (congrArg (fun f => ComputableInPolyTime f encTripleArg (encList (encList encNat)))
    ?_) h
  funext p
  rw [Function.comp_apply]

private theorem computableInPolyTime_tripleArg_Rparts :
    ComputableInPolyTime (fun p : TripleArg => combRparts p.1.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      encTripleArg (encList (encList encNat)) := by
  have h := computableInPolyTime_combRparts.comp
    (computableInPolyTime_tripleArg_Gvs.prod (ComputableInPolyTime.snd _ _))
  refine Eq.mp (congrArg (fun f => ComputableInPolyTime f encTripleArg (encList (encList encNat)))
    ?_) h
  funext p
  rw [Function.comp_apply]

private theorem computableInPolyTime_tripleArg_bundle :
    ComputableInPolyTime (fun p : TripleArg =>
      ((((p.1.1.1, p.1.2), p.1.1.2),
        (combCparts p.1.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2,
         combRparts p.1.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)),
       (combVp p.1.1.1 p.1.2 p.2.1.1 p.2.1.2,
        combVf p.1.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)))
      encTripleArg
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encUnary)
        (encPair (encList (encList encNat)) (encList (encList encNat))))
        (encPair (encList encNat) (encList encNat))) := by
  have ht : ComputableInPolyTime (fun p : TripleArg => p.2) encTripleArg
      (encPair (encPair encNat encNat) encNat) := ComputableInPolyTime.snd _ _
  have hVp : ComputableInPolyTime (fun p : TripleArg => combVp p.1.1.1 p.1.2 p.2.1.1 p.2.1.2)
      encTripleArg (encList encNat) := by
    have h := computableInPolyTime_combVp.comp
      (computableInPolyTime_tripleArg_Gvs.prod ((ComputableInPolyTime.fst _ _).comp ht))
    refine Eq.mp (congrArg (fun f => ComputableInPolyTime f encTripleArg (encList encNat)) ?_) h
    funext p
    simp only [Function.comp_apply]
  have hVf : ComputableInPolyTime
      (fun p : TripleArg => combVf p.1.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      encTripleArg (encList encNat) := by
    have h := computableInPolyTime_combVf.comp (computableInPolyTime_tripleArg_Gvs.prod ht)
    refine Eq.mp (congrArg (fun f => ComputableInPolyTime f encTripleArg (encList encNat)) ?_) h
    funext p
    rw [Function.comp_apply]
  exact (((computableInPolyTime_tripleArg_Gvs.prod computableInPolyTime_tripleArg_k).prod
    (computableInPolyTime_tripleArg_Cparts.prod computableInPolyTime_tripleArg_Rparts)).prod
    (hVp.prod hVf))

@[fun_prop]
theorem computableInPolyTime_rule4Triggers :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
      rule4Triggers p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encUnary) (encList encNat))
        (encPair (encPair encNat encNat) encNat)) encBool := by
  have h := computableInPolyTime_rule4TriggersAux.comp computableInPolyTime_tripleArg_bundle
  refine Eq.mp (congrArg (fun f => ComputableInPolyTime f encTripleArg encBool) ?_) h
  funext p
  rw [Function.comp_apply, rule4Triggers, rule4TriggersAux]

private def rule4DelAux (k_cap : ℕ) (Cparts : List (List ℕ)) : List ℕ :=
  let pa := firstPrefixGe Cparts (2 * k_cap + 1)
  let pb := firstPrefixGe Cparts.reverse (2 * k_cap + 1)
  ((Cparts.drop pa).take (Cparts.length - pb - pa)).flatten

private theorem computableInPolyTime_rule4DelAux :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => rule4DelAux p.1 p.2)
      (encPair encUnary (encList (encList encNat))) (encList encNat) := by
  unfold rule4DelAux
  let encIn := encPair encUnary (encList (encList encNat))
  have hk : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hCp : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => p.2) encIn
      (encList (encList encNat)) := ComputableInPolyTime.snd _ _
  have h2k1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
    (ComputableInPolyTime.const 1)
  have hpa := computableInPolyTime_firstPrefixGe.comp (hCp.prod h2k1)
  have hpb := computableInPolyTime_firstPrefixGe.comp
    (((ComputableInPolyTime.listReverse (encList encNat)).comp hCp).prod h2k1)
  have hdrop := ComputableInPolyTime.listDropWithInput hCp hpa
  have hcnt := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_sub'
      ((ComputableInPolyTime.length_list (encList encNat)).comp hCp) hpb) hpa
  have htake := ComputableInPolyTime.listTakeWithInput hdrop hcnt
  exact (ComputableInPolyTime.flatten encNat).comp htake

@[fun_prop]
theorem computableInPolyTime_rule4Del :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
      rule4Del p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encUnary) (encList encNat))
        (encPair (encPair encNat encNat) encNat)) (encList encNat) := by
  have h := computableInPolyTime_rule4DelAux.comp
    (computableInPolyTime_tripleArg_k.prod computableInPolyTime_tripleArg_Cparts)
  refine Eq.mp (congrArg (fun f => ComputableInPolyTime f encTripleArg (encList encNat)) ?_) h
  funext p
  rw [Function.comp_apply, rule4Del, rule4DelAux]

private theorem stepRule4_eq_elim :
    (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        ((vertexTriples p.2).find? (fun t => rule4Triggers p.1.1 p.1.2 p.2 t)).elim p.2
          (fun t => p.2.filter fun v => !(rule4Del p.1.1 p.1.2 p.2 t).contains v)) =
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => stepRule4 p.1.1 p.1.2 p.2) := by
  funext p
  unfold stepRule4
  generalize (vertexTriples p.2).find? (rule4Triggers p.1.1 p.1.2 p.2) = opt
  cases opt <;> rfl

theorem computableInPolyTime_stepRule4 :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
      stepRule4 p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat) :=
  let hvs := ComputableInPolyTime.snd (encPair encGraph encUnary) (encList encNat)
  let htri := computableInPolyTime_vertexTriples.comp hvs
  let hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : (Cslib.Complexity.Graph × ℕ) × List ℕ) t =>
      rule4Triggers p.1.1 p.1.2 p.2 t)
    htri computableInPolyTime_rule4Triggers
  let hqvs := hvs.comp
    (ComputableInPolyTime.fst (encPair (encPair encGraph encUnary) (encList encNat))
      (encPair (encPair encNat encNat) encNat))
  let hbody := computableInPolyTime_filterNotContains_pr.comp
    (hqvs.prod computableInPolyTime_rule4Del)
  let hres := hfind.optionElimWithInput
    (body := fun (p : (Cslib.Complexity.Graph × ℕ) × List ℕ) t =>
      p.2.filter fun v => !(rule4Del p.1.1 p.1.2 p.2 t).contains v) hvs hbody
  Eq.mp (congrArg (fun f => ComputableInPolyTime f
    (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat))
    stepRule4_eq_elim) hres

private def rule5TriggersAux (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ)
    (Cparts Rparts : List (List ℕ)) (Vp Vf : List ℕ) : Bool :=
  isValidComb G vs Cparts Rparts Vp Vf &&
    let pa := firstPrefixGe Rparts (2 * k_cap + 1)
    let pc := firstPrefixGe Rparts.reverse (2 * k_cap + 1)
    let pb := firstPrefixGe (Rparts.take (Rparts.length - pc)).reverse (2 * k_cap + 1)
    decide (pa + pb + pc < Rparts.length)

private theorem computableInPolyTime_rule5TriggersAux :
    ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × List ℕ) × ℕ) ×
          (List (List ℕ) × List (List ℕ))) × (List ℕ × List ℕ) =>
        rule5TriggersAux p.1.1.1.1 p.1.1.2 p.1.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encUnary)
        (encPair (encList (encList encNat)) (encList (encList encNat))))
        (encPair (encList encNat) (encList encNat))) encBool := by
  unfold rule5TriggersAux
  let encIn := encPair (encPair (encPair (encPair encGraph (encList encNat)) encUnary)
    (encPair (encList (encList encNat)) (encList (encList encNat))))
    (encPair (encList encNat) (encList encNat))
  let T := (((Cslib.Complexity.Graph × List ℕ) × ℕ) ×
    (List (List ℕ) × List (List ℕ))) × (List ℕ × List ℕ)
  have h11 : ComputableInPolyTime (fun p : T => p.1.1) encIn
      (encPair (encPair encGraph (encList encNat)) encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hGvs : ComputableInPolyTime (fun p : T => p.1.1.1) encIn
      (encPair encGraph (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp h11
  have hk : ComputableInPolyTime (fun p : T => p.1.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp h11
  have hCR : ComputableInPolyTime (fun p : T => p.1.2) encIn
      (encPair (encList (encList encNat)) (encList (encList encNat))) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hRp : ComputableInPolyTime (fun p : T => p.1.2.2) encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.snd _ _).comp hCR
  have hVV : ComputableInPolyTime (fun p : T => p.2) encIn
      (encPair (encList encNat) (encList encNat)) := ComputableInPolyTime.snd _ _
  have hval := computableInPolyTime_isValidComb.comp ((hGvs.prod hCR).prod hVV)
  have h2k1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
    (ComputableInPolyTime.const 1)
  have hpa := computableInPolyTime_firstPrefixGe.comp (hRp.prod h2k1)
  have hpc := computableInPolyTime_firstPrefixGe.comp
    (((ComputableInPolyTime.listReverse (encList encNat)).comp hRp).prod h2k1)
  have hRlen := (ComputableInPolyTime.length_list (encList encNat)).comp hRp
  have hmid := (ComputableInPolyTime.listReverse (encList encNat)).comp
    (ComputableInPolyTime.listTakeWithInput hRp (ComputableInPolyTime.unary_sub' hRlen hpc))
  have hpb := computableInPolyTime_firstPrefixGe.comp (hmid.prod h2k1)
  have hlt := ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hpa hpb) hpc) hRlen
  exact ComputableInPolyTime.bool_and.comp (hval.prod hlt)

@[fun_prop]
theorem computableInPolyTime_rule5Triggers :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
      rule5Triggers p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encUnary) (encList encNat))
        (encPair (encPair encNat encNat) encNat)) encBool := by
  have h := computableInPolyTime_rule5TriggersAux.comp computableInPolyTime_tripleArg_bundle
  refine Eq.mp (congrArg (fun f => ComputableInPolyTime f encTripleArg encBool) ?_) h
  funext p
  rw [Function.comp_apply, rule5Triggers, rule5TriggersAux]

private def rule5DelAux (k_cap : ℕ) (Rparts : List (List ℕ)) : List ℕ :=
  let pa := firstPrefixGe Rparts (2 * k_cap + 1)
  let pc := firstPrefixGe Rparts.reverse (2 * k_cap + 1)
  let pb := firstPrefixGe (Rparts.take (Rparts.length - pc)).reverse (2 * k_cap + 1)
  ((Rparts.drop pa).take (Rparts.length - pc - pb - pa)).flatten

private theorem computableInPolyTime_rule5DelAux :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => rule5DelAux p.1 p.2)
      (encPair encUnary (encList (encList encNat))) (encList encNat) := by
  unfold rule5DelAux
  let encIn := encPair encUnary (encList (encList encNat))
  have hk : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hRp : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => p.2) encIn
      (encList (encList encNat)) := ComputableInPolyTime.snd _ _
  have h2k1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
    (ComputableInPolyTime.const 1)
  have hpa := computableInPolyTime_firstPrefixGe.comp (hRp.prod h2k1)
  have hpc := computableInPolyTime_firstPrefixGe.comp
    (((ComputableInPolyTime.listReverse (encList encNat)).comp hRp).prod h2k1)
  have hRlen := (ComputableInPolyTime.length_list (encList encNat)).comp hRp
  have hmid := (ComputableInPolyTime.listReverse (encList encNat)).comp
    (ComputableInPolyTime.listTakeWithInput hRp (ComputableInPolyTime.unary_sub' hRlen hpc))
  have hpb := computableInPolyTime_firstPrefixGe.comp (hmid.prod h2k1)
  have hdrop := ComputableInPolyTime.listDropWithInput hRp hpa
  have hcnt := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_sub' hRlen hpc) hpb) hpa
  have htake := ComputableInPolyTime.listTakeWithInput hdrop hcnt
  exact (ComputableInPolyTime.flatten encNat).comp htake

private theorem rule5Del_eq_aux :
    ((fun p : ℕ × List (List ℕ) => rule5DelAux p.1 p.2) ∘
      fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        (p.1.1.2, combRparts p.1.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)) =
    (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
      rule5Del p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  funext p
  rw [Function.comp_apply, rule5Del, rule5DelAux]

@[fun_prop]
theorem computableInPolyTime_rule5Del :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) =>
      rule5Del p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encUnary) (encList encNat))
        (encPair (encPair encNat encNat) encNat)) (encList encNat) :=
  Eq.mp (congrArg (fun f => ComputableInPolyTime f encTripleArg (encList encNat)) rule5Del_eq_aux)
    (computableInPolyTime_rule5DelAux.comp
      (computableInPolyTime_tripleArg_k.prod computableInPolyTime_tripleArg_Rparts))

private theorem stepRule5_eq_elim :
    (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        ((vertexTriples p.2).find? (fun t => rule5Triggers p.1.1 p.1.2 p.2 t)).elim p.2
          (fun t => p.2.filter fun v => !(rule5Del p.1.1 p.1.2 p.2 t).contains v)) =
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => stepRule5 p.1.1 p.1.2 p.2) := by
  funext p
  unfold stepRule5
  generalize (vertexTriples p.2).find? (rule5Triggers p.1.1 p.1.2 p.2) = opt
  cases opt <;> rfl

theorem computableInPolyTime_stepRule5 :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
      stepRule5 p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat) :=
  let hvs := ComputableInPolyTime.snd (encPair encGraph encUnary) (encList encNat)
  let htri := computableInPolyTime_vertexTriples.comp hvs
  let hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : (Cslib.Complexity.Graph × ℕ) × List ℕ) t =>
      rule5Triggers p.1.1 p.1.2 p.2 t)
    htri computableInPolyTime_rule5Triggers
  let hqvs := hvs.comp
    (ComputableInPolyTime.fst (encPair (encPair encGraph encUnary) (encList encNat))
      (encPair (encPair encNat encNat) encNat))
  let hbody := computableInPolyTime_filterNotContains_pr.comp
    (hqvs.prod computableInPolyTime_rule5Del)
  let hres := hfind.optionElimWithInput
    (body := fun (p : (Cslib.Complexity.Graph × ℕ) × List ℕ) t =>
      p.2.filter fun v => !(rule5Del p.1.1 p.1.2 p.2 t).contains v) hvs hbody
  Eq.mp (congrArg (fun f => ComputableInPolyTime f
    (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat))
    stepRule5_eq_elim) hres

/-! ### Combined reduction step and exhaustive reduction (`reduceVerts`, Lemma 9) -/

/-- One reduction step applying the first applicable rule among Rules 1–5. -/
@[expose] def stepAll (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ) : List ℕ :=
  let v1 := stepRule1 G vs
  if decide (v1.length < vs.length) then v1 else
  let v2 := stepRule2 G k_cap vs
  if decide (v2.length < vs.length) then v2 else
  let v3 := stepRule3 G k_cap vs
  if decide (v3.length < vs.length) then v3 else
  let v4 := stepRule4 G k_cap vs
  if decide (v4.length < vs.length) then v4 else
  stepRule5 G k_cap vs

theorem stepAll_sublist (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ) :
    (stepAll G k_cap vs).Sublist vs := by
  dsimp only [stepAll]
  split_ifs
  · exact stepRule1_sublist G vs
  · exact stepRule2_sublist G k_cap vs
  · exact stepRule3_sublist G k_cap vs
  · exact stepRule4_sublist G k_cap vs
  · exact stepRule5_sublist G k_cap vs

theorem stepAll_iter_sublist (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ) (t : ℕ) :
    ((stepAll G k_cap)^[t] vs).Sublist vs := by
  induction t generalizing vs with
  | zero => exact List.Sublist.refl vs
  | succ t ih => exact (ih _).trans (stepAll_sublist G k_cap vs)

theorem stepAll_length_lt_of_ne (G : Cslib.Complexity.Graph) (k_cap : ℕ) {vs : List ℕ}
    (hnd : vs.Nodup) (hne : stepAll G k_cap vs ≠ vs) :
    (stepAll G k_cap vs).length < vs.length := by
  dsimp only [stepAll] at hne ⊢
  split_ifs at hne ⊢ with h1 h2 h3 h4
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · exact stepRule5_length_lt_of_ne G k_cap hnd hne

theorem stepAll_safe (G : Cslib.Complexity.Graph) {n k : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) (hlen : vs.length ≤ n) :
    let k_cap := min n k
    (HasKEditing (inducedVerts G vs) k ↔ HasKEditing (inducedVerts G (stepAll G k_cap vs)) k) ∧
    (HasKDeletion (inducedVerts G vs) k ↔ HasKDeletion (inducedVerts G (stepAll G k_cap vs)) k) ∧
    (HasKCompletion (inducedVerts G vs) k ↔
      HasKCompletion (inducedVerts G (stepAll G k_cap vs)) k) := by
  intro k_cap
  by_cases h1 : (stepRule1 G vs).length < vs.length
  · rw [show stepAll G k_cap vs = stepRule1 G vs by simp [stepAll, h1]]
    exact stepRule1_safe G vs k
  · by_cases h2 : (stepRule2 G k_cap vs).length < vs.length
    · rw [show stepAll G k_cap vs = stepRule2 G k_cap vs by simp [stepAll, h1, h2]]
      exact stepRule2_safe G hnd hlen
    · by_cases h3 : (stepRule3 G k_cap vs).length < vs.length
      · rw [show stepAll G k_cap vs = stepRule3 G k_cap vs by simp [stepAll, h1, h2, h3]]
        exact stepRule3_safe G hlen
      · by_cases h4 : (stepRule4 G k_cap vs).length < vs.length
        · rw [show stepAll G k_cap vs = stepRule4 G k_cap vs by simp [stepAll, h1, h2, h3, h4]]
          exact stepRule4_safe G hnd hlen
        · rw [show stepAll G k_cap vs = stepRule5 G k_cap vs by simp [stepAll, h1, h2, h3, h4]]
          exact stepRule5_safe G hnd hlen

theorem stepAll_fixed_iff (G : Cslib.Complexity.Graph) {n k : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) (hlen : vs.length ≤ n) :
    stepAll G (min n k) vs = vs ↔
      ReducedRule1 (inducedVerts G vs) ∧
      ReducedRule2 (inducedVerts G vs) k ∧
      ReducedRule3 (inducedVerts G vs) k ∧
      ReducedRule4 (inducedVerts G vs) k ∧
      ReducedRule5 (inducedVerts G vs) k := by
  set k_cap := min n k
  rw [← stepRule1_fixed_iff G vs, ← stepRule2_fixed_iff G hnd hlen,
    ← stepRule3_fixed_iff G hnd hlen, ← stepRule4_fixed_iff G hnd hlen,
    ← stepRule5_fixed_iff G hnd hlen]
  constructor
  · intro hfix
    have h1 : stepRule1 G vs = vs := by
      by_contra hne
      have hlt := stepRule1_length_lt_of_ne G hne
      have : stepAll G k_cap vs = stepRule1 G vs := by simp [stepAll, hlt]
      rw [this] at hfix; exact hne hfix
    have h2 : stepRule2 G k_cap vs = vs := by
      by_contra hne
      have hlt := stepRule2_length_lt_of_ne G k_cap hne
      have : stepAll G k_cap vs = stepRule2 G k_cap vs := by simp [stepAll, h1, hlt]
      rw [this] at hfix; exact hne hfix
    have h3 : stepRule3 G k_cap vs = vs := by
      by_contra hne
      have hlt := stepRule3_length_lt_of_ne G k_cap hnd hne
      have : stepAll G k_cap vs = stepRule3 G k_cap vs := by simp [stepAll, h1, h2, hlt]
      rw [this] at hfix; exact hne hfix
    have h4 : stepRule4 G k_cap vs = vs := by
      by_contra hne
      have hlt := stepRule4_length_lt_of_ne G k_cap hnd hne
      have : stepAll G k_cap vs = stepRule4 G k_cap vs := by simp [stepAll, h1, h2, h3, hlt]
      rw [this] at hfix; exact hne hfix
    have h5 : stepRule5 G k_cap vs = vs := by
      have : stepAll G k_cap vs = stepRule5 G k_cap vs := by simp [stepAll, h1, h2, h3, h4]
      rw [← this]; exact hfix
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp [stepAll, k_cap, h1, h2, h3, h4, h5]

theorem computableInPolyTime_stepAll :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
      stepAll p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat) :=
  let hG := (ComputableInPolyTime.fst encGraph encUnary).comp
    (ComputableInPolyTime.fst (encPair encGraph encUnary) (encList encNat))
  let hvs := ComputableInPolyTime.snd (encPair encGraph encUnary) (encList encNat)
  let hlen := (ComputableInPolyTime.length_list encNat).comp hvs
  let hv1 := computableInPolyTime_stepRule1.comp (hG.prod hvs)
  let hv2 := computableInPolyTime_stepRule2
  let hv3 := computableInPolyTime_stepRule3
  let hv4 := computableInPolyTime_stepRule4
  let hv5 := computableInPolyTime_stepRule5
  let hc1 := ComputableInPolyTime.unary_lt'
    ((ComputableInPolyTime.length_list encNat).comp hv1) hlen
  let hc2 := ComputableInPolyTime.unary_lt'
    ((ComputableInPolyTime.length_list encNat).comp hv2) hlen
  let hc3 := ComputableInPolyTime.unary_lt'
    ((ComputableInPolyTime.length_list encNat).comp hv3) hlen
  let hc4 := ComputableInPolyTime.unary_lt'
    ((ComputableInPolyTime.length_list encNat).comp hv4) hlen
  hc1.ite hv1 (hc2.ite hv2 (hc3.ite hv3 (hc4.ite hv4 hv5)))

/-- Exhaustively apply Rules 1–5 to `G.distinctVertices` for `|V|` iterations, returning the
reduced vertex sublist. -/
@[expose] def reduceVerts (G : Cslib.Complexity.Graph) (k : ℕ) : List ℕ :=
  let vs0 := G.distinctVertices
  let k_cap := min vs0.length k
  (stepAll G k_cap)^[vs0.length] vs0

theorem reduceVerts_sublist (G : Cslib.Complexity.Graph) (k : ℕ) :
    (reduceVerts G k).Sublist G.distinctVertices :=
  stepAll_iter_sublist G _ G.distinctVertices G.distinctVertices.length

theorem reduceVerts_nodup (G : Cslib.Complexity.Graph) (k : ℕ) :
    (reduceVerts G k).Nodup :=
  (Graph.nodup_distinctVertices G).sublist (reduceVerts_sublist G k)

private theorem reduceVerts_eq_iter :
    (fun p : Cslib.Complexity.Graph × ℕ =>
      (fun vs => stepAll (p.1, min p.1.distinctVertices.length p.2).1
        (p.1, min p.1.distinctVertices.length p.2).2 vs)^[p.1.distinctVertices.length]
        p.1.distinctVertices) =
    (fun p : Cslib.Complexity.Graph × ℕ => reduceVerts p.1 p.2) :=
  funext fun _ => rfl

/-- **Lemma 9** (`lem:rulespoly`): Rules 1–5 can be exhaustively applied in polynomial time,
preserving `HasKEditing`, `HasKDeletion`, and `HasKCompletion`, and producing an induced subgraph
simultaneously reduced under Rules 1–5. -/
theorem lem_rulespoly_polyTime :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => reduceVerts p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1)
      (encPair encGraph encNat) encGraph := ComputableInPolyTime.fst _ _
  have hk : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2)
      (encPair encGraph encNat) encNat := ComputableInPolyTime.snd _ _
  have hvs0 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices)
      (encPair encGraph encNat) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hlen : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length)
      (encPair encGraph encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvs0
  have hcap : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => min p.1.distinctVertices.length p.2)
      (encPair encGraph encNat) encUnary :=
    ComputableInPolyTime.binary_min_unary' hlen hk
  have hiter := ComputableInPolyTime.iterateWith
    (encPar := encPair encGraph encUnary)
    (encState := encList encNat)
    (par := fun p : Cslib.Complexity.Graph × ℕ => (p.1, min p.1.distinctVertices.length p.2))
    (count := fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length)
    (init := fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices)
    (step := fun (q : Cslib.Complexity.Graph × ℕ) (vs : List ℕ) => stepAll q.1 q.2 vs)
    (hG.prod hcap) hlen hvs0 computableInPolyTime_stepAll
    (bound := fun p => (encList encNat p.1.distinctVertices).length)
    hvs0.polyBounded_length
    (fun p i _ => length_encList_sublist encNat (stepAll_iter_sublist p.1 _ p.1.distinctVertices i))
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f (encPair encGraph encNat) (encList encNat))
    reduceVerts_eq_iter) hiter

/-- **Lemma 9 (soundness and completeness)** (`lem:rulespoly`): `reduceVerts G k` preserves
`HasKEditing`, `HasKDeletion`, and `HasKCompletion`, and yields an induced subgraph reduced under
Rules 1–5. -/
theorem lem_rulespoly (G : Cslib.Complexity.Graph) (k : ℕ) :
    (HasKEditing G.induced k ↔ HasKEditing (inducedVerts G (reduceVerts G k)) k) ∧
    (HasKDeletion G.induced k ↔ HasKDeletion (inducedVerts G (reduceVerts G k)) k) ∧
    (HasKCompletion G.induced k ↔ HasKCompletion (inducedVerts G (reduceVerts G k)) k) ∧
    ReducedRule1 (inducedVerts G (reduceVerts G k)) ∧
    ReducedRule2 (inducedVerts G (reduceVerts G k)) k ∧
    ReducedRule3 (inducedVerts G (reduceVerts G k)) k ∧
    ReducedRule4 (inducedVerts G (reduceVerts G k)) k ∧
    ReducedRule5 (inducedVerts G (reduceVerts G k)) k := by
  let vs0 := G.distinctVertices
  let k_cap := min vs0.length k
  have hnd0 : vs0.Nodup := Graph.nodup_distinctVertices G
  have hsafe_iter : ∀ t : ℕ,
      (HasKEditing (inducedVerts G vs0) k ↔
        HasKEditing (inducedVerts G ((stepAll G k_cap)^[t] vs0)) k) ∧
      (HasKDeletion (inducedVerts G vs0) k ↔
        HasKDeletion (inducedVerts G ((stepAll G k_cap)^[t] vs0)) k) ∧
      (HasKCompletion (inducedVerts G vs0) k ↔
        HasKCompletion (inducedVerts G ((stepAll G k_cap)^[t] vs0)) k) := by
    intro t
    induction t with
    | zero => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hsub := stepAll_iter_sublist G k_cap vs0 t
      have hs := stepAll_safe G (hnd0.sublist hsub) hsub.length_le (k := k)
      exact ⟨ih.1.trans hs.1, ih.2.1.trans hs.2.1, ih.2.2.trans hs.2.2⟩
  have hfixed : stepAll G k_cap (reduceVerts G k) = reduceVerts G k := by
    by_contra hne
    have hstrict : ∀ t ≤ vs0.length,
        ((stepAll G k_cap)^[t] vs0).length + t ≤ vs0.length := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep_ne : stepAll G k_cap ((stepAll G k_cap)^[t] vs0) ≠
            (stepAll G k_cap)^[t] vs0 := by
          intro hfix_t
          have hstay : ∀ m : ℕ, (stepAll G k_cap)^[t + m] vs0 = (stepAll G k_cap)^[t] vs0 := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm =>
              rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm, hfix_t]
          have hred : reduceVerts G k = (stepAll G k_cap)^[t] vs0 := by
            change (stepAll G k_cap)^[vs0.length] vs0 = _
            rw [show vs0.length = t + (vs0.length - t) by omega, hstay]
          exact hne (by rw [hred, hfix_t])
        have hsub_t := stepAll_iter_sublist G k_cap vs0 t
        have hlt := stepAll_length_lt_of_ne G k_cap (hnd0.sublist hsub_t) hstep_ne
        rw [Function.iterate_succ_apply']
        have := ih (by omega); omega
    have hzero := hstrict vs0.length le_rfl
    have hred_nil : reduceVerts G k = [] := List.eq_nil_of_length_eq_zero (by
      change ((stepAll G k_cap)^[vs0.length] vs0).length = 0; omega)
    have hsub_nil := stepAll_sublist G k_cap (reduceVerts G k)
    rw [hred_nil] at hsub_nil
    exact hne (by rw [hred_nil]; exact List.sublist_nil.mp hsub_nil)
  have hiso0 := hasKProblems_iff_of_iso (isoInducedDistinctVertices G).symm k
  have hs_n := hsafe_iter vs0.length
  have hred_sub := reduceVerts_sublist G k
  have hreduced := (stepAll_fixed_iff G (hnd0.sublist hred_sub) hred_sub.length_le).mp hfixed
  exact ⟨hiso0.1.trans hs_n.1, hiso0.2.1.trans hs_n.2.1, hiso0.2.2.trans hs_n.2.2,
    hreduced.1, hreduced.2.1, hreduced.2.2.1, hreduced.2.2.2.1, hreduced.2.2.2.2⟩

end Papers.arxiv_2306_16899

end
